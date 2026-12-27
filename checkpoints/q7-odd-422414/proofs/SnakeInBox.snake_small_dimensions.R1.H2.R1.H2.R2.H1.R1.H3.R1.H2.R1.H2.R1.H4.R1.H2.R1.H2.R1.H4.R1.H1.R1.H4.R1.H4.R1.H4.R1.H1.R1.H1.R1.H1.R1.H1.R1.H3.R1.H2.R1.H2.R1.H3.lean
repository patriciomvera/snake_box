import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2577052 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119859250413626) (lf 90119) (lf 90119)) (lf 8633913991695816810658) (lf 14564368595) (lf 3383707)) (node (node (lf 2080514063) (lf 138553901154406) (lf 2080514063) (lf 2080514063)) (lf 133603213615283) (lf 105181121517887267174711324) (lf 3539279)) (node (lf 100615582834823) (lf 11953940565911115726914) (lf 7047274569) (lf 3539327)) (node (lf 53328528793617) (lf 14832771277) (lf 1666395641519816754) (lf 10604027934))) (node (node (node (lf 1543626759) (lf 1876163) (lf 1543626759) (lf 1543626759)) (lf 12685025453) (lf 14430134471) (lf 3178789)) (node (lf 711647915559436422) (lf 12282290327) (lf 6376087583) (lf 3440993)) (node (lf 118757524668552) (lf 56630687883271) (lf 129207851638955) (lf 133050571571216)) (node (lf 1384611) (lf 6510223433) (lf 8389566549) (lf 14362001443))) (node (node (node (lf 92918464454791) (lf 128657222615126) (lf 92918464454791) (lf 92918464454791)) (lf 792729753094504590) (lf 123709622395033) (lf 3522863)) (node (lf 1543675923) (lf 103366643826842) (lf 15101296848) (lf 3244397)) (node (lf 120409073901723) (lf 15638077641) (lf 139104396091627) (lf 15704719466)) (node (lf 127005338443943) (lf 123709085524113) (lf 958569) (lf 16241680498))) (node (node (node (lf 13624254603) (lf 131956428636256) (lf 13624254603) (lf 13624254603)) (lf 132503030849709) (lf 120410617757850) (lf 3547567)) (node (lf 14161436819) (lf 138551150149804) (lf 1908965) (lf 3375481)) (node (lf 18144022421519) (lf 981896882577490058) (lf 1657386792527921232) (lf 1875996)) (node (lf 32438747488267) (lf 120410953392339) (lf 139104597278908) (lf 138550143057966)))) (node (node (node (node (lf 1204359) (lf 128655343566906) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 16443449557) (lf 3162391)) (node (node (lf 3154239499) (lf 133057014022256) (lf 3154239499) (lf 3154239499)) (lf 8929043885775664726162) (lf 139103053766869) (lf 3293523)) (node (lf 118208171532435) (lf 1745097) (lf 132506789404841) (lf 10939924496)) (node (lf 6509830173) (lf 5436432455) (lf 16443662547) (lf 131951999451166))) (node (node (node (lf 4764917767) (lf 15705071722) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 5973401685) (lf 3309861)) (node (lf 44533509398543) (lf 33539064487963) (lf 1843297) (lf 3162467)) (node (lf 50029859676187) (lf 1035937878814244998) (lf 129758144315562) (lf 1245219)) (node (lf 1482921) (lf 6510223377) (lf 139104664330421) (lf 15033172003))) (node (node (node (lf 110512261243017) (lf 123159932829786) (lf 110512261243017) (lf 110512261243017)) (lf 96768768655502) (lf 52233044189267) (lf 3326259)) (node (lf 5570224147) (lf 4094124077) (lf 63229100089443) (lf 3375473)) (node (lf 981871590588432522) (lf 15638012041) (lf 139104127639725) (lf 10603446300)) (node (lf 127005338427527) (lf 1080978823225868432) (lf 2072701) (lf 102266258800686))) (node (node (node (lf 11476885643) (lf 15436914790) (lf 11476885643) (lf 11476885643)) (lf 132503030833297) (lf 68725987057755) (lf 3260741)) (node (lf 116560313385109) (lf 401441) (lf 57731273482279) (lf 3219847)) (node (lf 10551960966121102950414) (lf 5436448843) (lf 132507057856721) (lf 16241279004)) (node (lf 90067113590792198824411146) (lf 120410953375891) (lf 3129438) (lf 14362787926)))) (node (node (node (node (lf 1335435) (lf 14362001475) (lf 1335435) (lf 1335435)) (lf 4094042157) (lf 1761367) (lf 3375389)) (node (lf 3154370575) (lf 16443154611) (lf 1008927827197329612) (lf 3359067)) (node (lf 118209782145159) (lf 1876181) (lf 59930565173323) (lf 13087408144)) (node (lf 352291) (lf 1504253957957566534) (lf 16309313715) (lf 11678277678))) (node (node (node (lf 13355786375) (lf 16241942642) (lf 13355786375) (lf 13355786375)) (lf 25841409253391) (lf 6510288981) (lf 3260711)) (node (lf 114908697059465) (lf 1414163272302936090) (lf 12986944728738600517712) (lf 3424615)) (node (lf 50029859659795) (lf 5973352521) (lf 62129722712141) (lf 12483493946)) (node (lf 1876149) (lf 62128917192777) (lf 1990887) (lf 1876131))) (node (node (node (lf 1138699) (lf 128657491050586) (lf 1138699) (lf 1138699)) (lf 3288719377) (lf 12765570287955624935450) (lf 3277117)) (node (lf 10134659219) (lf 68723570860061) (lf 8929260084949279064226) (lf 3506545)) (node (lf 33537319477275) (lf 7181393995) (lf 9298240007368016167116) (lf 1490972)) (node (lf 11342766217) (lf 63228026200147) (lf 1711436585663037500) (lf 119858445107246))) (node (node (node (lf 112711552868493) (lf 16108003440) (lf 112711552868493) (lf 112711552868493)) (lf 1080961228892078224) (lf 68725718605853) (lf 3211591)) (node (lf 1252017190627065862) (lf 614467) (lf 1612345848116068390) (lf 3473789)) (node (lf 10671571094) (lf 7315529805) (lf 132506990739632) (lf 95668115193886)) (node (lf 129204361732267) (lf 1744981) (lf 3227907) (lf 1876150)))) (node (node (node (node (lf 873787397950750854) (lf 15033172035) (lf 873787397950750854) (lf 873787397950750854)) (lf 7315234829) (lf 12617996333166656897046) (lf 3408159)) (node (lf 96216999387271) (lf 1098981675319574676) (lf 794719) (lf 3342685)) (node (lf 972861642219094152) (lf 56630687899719) (lf 1630362445917470762) (lf 15369109520)) (node (lf 1400995) (lf 1712209) (lf 2007157) (lf 12483584058))) (node (node (node (lf 11208417415) (lf 123159664394326) (lf 11208417415) (lf 11208417415)) (lf 1360112928808026126) (lf 123709622509769) (lf 3326251)) (node (lf 936845489248256140) (lf 103916399583387) (lf 123709890961617) (lf 3359083)) (node (lf 102815008776339) (lf 14027399367) (lf 68727060930605) (lf 15033630816)) (node (lf 1324083581831888902) (lf 132506252353741) (lf 1892535) (lf 15704809578))) (node (node (node (lf 2885902347) (lf 15033213024) (lf 2885902347) (lf 2885902347)) (lf 7583703085) (lf 120410684874907) (lf 3440961)) (node (lf 12013723795) (lf 11658900734477227884572) (lf 860261) (lf 3424627)) (node (lf 85837127663781805736230924) (lf 99740291233316286277107722) (lf 1974385) (lf 14362001436)) (node (lf 1400875) (lf 63228026183699) (lf 139104664395965) (lf 126455514972206))) (node (node (node (lf 1140973579) (lf 16913309820) (lf 1140973579) (lf 1140973579)) (lf 1378164161560985618) (lf 53332555702301) (lf 3342667)) (node (lf 118207768879251) (lf 1663171) (lf 15504007335) (lf 3408255)) (node (lf 18144022470673) (lf 14027432139) (lf 1990771) (lf 13087522846)) (node (lf 129205167055019) (lf 7852466261) (lf 3350935) (lf 16241836146))))) (node (node (node (node (node (lf 548875) (lf 123157785346106) (lf 548875) (lf 548875)) (lf 8633859947400709554314) (lf 14832804051) (lf 3293449)) (node (node (lf 3154255887) (lf 131957099724906) (lf 3154255887) (lf 3154255887)) (lf 102816619585683) (lf 123709890978005) (lf 3211601)) (node (lf 118207768879239) (lf 1646787) (lf 7584161865) (lf 10201726992)) (node (lf 6509830175) (lf 15906513101) (lf 1666395641519685682) (lf 15369224222))) (node (node (node (lf 2617368583) (lf 15435874371) (lf 2617368583) (lf 2617368583)) (lf 11879686285) (lf 14430134423) (lf 3195173)) (node (lf 783705509597364358) (lf 100617260679318) (lf 778327) (lf 3490145)) (node (lf 1269787) (lf 98531217821732469624815622) (lf 129758144512202) (lf 138548129792016)) (node (lf 1417379) (lf 7583965257) (lf 13724936101522781798484) (lf 14362632278))) (node (node (node (lf 110511187370119) (lf 131955757547606) (lf 110511187370119) (lf 110511187370119)) (lf 96768768688294) (lf 1008925627905638600) (lf 3211569)) (node (lf 3422724115) (lf 103366643761306) (lf 15101264080) (lf 3309933)) (node (lf 120409073868947) (lf 14027399305) (lf 132507057873101) (lf 16107372656)) (node (lf 100616656707719) (lf 132505178546321) (lf 958553) (lf 16912449571))) (node (node (node (lf 10403045515) (lf 133055940280416) (lf 10403045515) (lf 10403045515)) (lf 97318524493969) (lf 1810525) (lf 3178821)) (node (lf 7748434236364146507923) (lf 499761) (lf 1941733) (lf 3424633)) (node (lf 17044242358287) (lf 1053954476615417994) (lf 1657386792527921200) (lf 15435874332)) (node (lf 58827831894059) (lf 133605361361107) (lf 139104060407996) (lf 12483739706)))) (node (node (node (node (lf 1335431) (lf 131953878499386) (lf 1335431) (lf 1335431)) (lf 4094009387) (lf 16443482325) (lf 3211543)) (node (node (lf 25840603750407) (lf 138554572243056) (lf 25840603750407) (lf 25840603750407)) (lf 8929061900174174208146) (lf 139103053766861) (lf 3342675)) (node (lf 100615985488007) (lf 1876169) (lf 132506789159081) (lf 95667175669776)) (node (lf 6509830161) (lf 5436432399) (lf 16443662515) (lf 133051511095326))) (node (node (node (lf 4765048839) (lf 16107044931) (lf 4765048839) (lf 4765048839)) (lf 26941189349415) (lf 53332287348809) (lf 3326245)) (node (lf 44533509398541) (lf 33539064422427) (lf 53332555800657) (lf 3309923)) (node (lf 50029725442067) (lf 1646665) (lf 129207784521898) (lf 1335448)) (node (lf 1876137) (lf 7583965201) (lf 1135041812513980596) (lf 15033720928))) (node (node (node (lf 900812294115631238) (lf 14630559834) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218677297294) (lf 51133398212635) (lf 3391803)) (node (lf 3422773267) (lf 4094124061) (lf 106993846205060452603936802) (lf 3408241)) (node (lf 981886983952621714) (lf 1663051) (lf 139104396091597) (lf 286748)) (node (lf 8486285992611741450374) (lf 1728595) (lf 68727329366109) (lf 11677491246))) (node (node (node (lf 13624369291) (lf 15704342629) (lf 13624369291) (lf 13624369291)) (lf 132503030800529) (lf 53332555816989) (lf 3293509)) (node (lf 1237015) (lf 175925887369248) (lf 56631493189671) (lf 3375485)) (node (lf 10551960965571011592206) (lf 6241755211) (lf 132507057856689) (lf 16912449564)) (node (lf 90068884478223274941366282) (lf 133605361344659) (lf 3162371) (lf 14631223386)))) (node (node (node (node (lf 1597579) (lf 14362894422) (lf 1597579) (lf 1597579)) (lf 3288702989) (lf 48934106587159) (lf 3490077)) (node (lf 87420906365067) (lf 12685058197) (lf 1135028616763703500) (lf 3391835)) (node (lf 7896026202252887867526) (lf 1026937276964864194) (lf 59930564976683) (lf 117657408552976)) (node (lf 417827) (lf 1504253957957566478) (lf 16309182643) (lf 1490979))) (node (node (node (lf 10134610055) (lf 16912449603) (lf 10134610055) (lf 10134610055)) (lf 1360113478899417126) (lf 6510288969) (lf 3162411)) (node (lf 114910844559497) (lf 1414162721943142426) (lf 12986944728738600517664) (lf 3457383)) (node (lf 32437673615371) (lf 7047094345) (lf 62129722712109) (lf 1597592)) (node (lf 1026919682631073954) (lf 53331750363153) (lf 1990871) (lf 15435874339))) (node (node (node (lf 1812062219) (lf 131956025983066) (lf 1812062219) (lf 1812062219)) (lf 7583703087) (lf 12765570287405265141786) (lf 3350935)) (node (lf 10403094675) (lf 4094009373) (lf 8929278099347788546210) (lf 3539313)) (node (lf 51129505521691) (lf 6107521035) (lf 8855504637150434525356) (lf 12482723868)) (node (lf 15637749927) (lf 63228026216531) (lf 1711436585662906428) (lf 123156980039726))) (node (node (node (lf 112161729912970) (lf 16241279077) (lf 112161729912970) (lf 112161729912970)) (lf 1466419) (lf 68725987057749) (lf 3424585)) (node (lf 1252047976952643590) (lf 680003) (lf 1612345298024710182) (lf 3539325)) (node (lf 10671571086) (lf 5436448781) (lf 132506990543024) (lf 12215107614)) (node (lf 102815948431499) (lf 5973385299) (lf 3260675) (lf 15436529766)))) (node (node (node (node (lf 1105927) (lf 15033983072) (lf 1105927) (lf 1105927)) (lf 11879686315) (lf 12617996333166656798742) (lf 3473695)) (node (lf 96217938927759) (lf 100617327796375) (lf 6510338079) (lf 3318163)) (node (lf 118757524684948) (lf 6912925767) (lf 1630362445917274154) (lf 126453501706256)) (node (lf 1466531) (lf 6510223437) (lf 8389566579) (lf 1597475))) (node (node (node (lf 7305658333200028598407) (lf 14362124374) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524510375) (lf 123709622509721) (lf 3359023)) (node (lf 936845489248256136) (lf 102816351084699) (lf 123709823844560) (lf 3391851)) (node (lf 120407194820755) (lf 14564270279) (lf 110016382146554406048989228) (lf 1245285)) (node (lf 1324114368157466630) (lf 123709085556881) (lf 1761463) (lf 16107044899))) (node (node (node (lf 5033385995) (lf 15369764960) (lf 5033385995) (lf 5033385995)) (lf 7583703057) (lf 120960977617098) (lf 3473729)) (node (lf 14161207443) (lf 139100906021045) (lf 893029) (lf 3309941)) (node (lf 1302559) (lf 129207314784459) (lf 62129722695761) (lf 14630469660)) (node (lf 32438747504683) (lf 102157552558725185994768402) (lf 139104127525053) (lf 128654538260526))) (node (node (node (lf 17043571204103) (lf 128658296356966) (lf 17043571204103) (lf 17043571204103)) (lf 102816619602099) (lf 68725987057693) (lf 3359055)) (node (lf 87421443301511) (lf 1728707) (lf 1044962122311188646) (lf 3441023)) (node (lf 2214846493) (lf 14832738507) (lf 64329148555347) (lf 117658348077086)) (node (lf 129204361715851) (lf 5973385237) (lf 3482023) (lf 16912924796))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483076154) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633913990596238000266) (lf 16443416787) (lf 3490065)) (node (node (lf 25840603750411) (lf 133056611369066) (lf 25840603750411) (lf 25840603750411)) (lf 133603213631667) (lf 123709890977997) (lf 3162451)) (node (lf 118209782161559) (lf 1679555) (lf 13282160193960349040712) (lf 9663905808)) (node (lf 2214830097) (lf 15906611405) (lf 1666395090623021106) (lf 126454441230366))) (node (node (node (lf 4764852231) (lf 15436636262) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 972895731106496662) (lf 3227941)) (node (lf 783713206178758790) (lf 1531963) (lf 6376054815) (lf 3514795)) (node (lf 17044376608779) (lf 1035945575462789314) (lf 129758144512170) (lf 1245212)) (node (lf 1482915) (lf 5436416017) (lf 139104664576213) (lf 14630469667))) (node (node (node (lf 92919001391241) (lf 133055269191766) (lf 92919001391241) (lf 92919001391241)) (lf 792729753094504590) (lf 977398781112287384) (lf 3162419)) (node (lf 1812127763) (lf 102816283967642) (lf 123709823844560) (lf 3342701)) (node (lf 120409073868939) (lf 15638143177) (lf 132507057873069) (lf 16241590386)) (node (lf 100617059360903) (lf 132506252353681) (lf 860249) (lf 16912769148))) (node (node (node (lf 11476787339) (lf 138553498501216) (lf 11476787339) (lf 11476787339)) (lf 132503030849705) (lf 53332555817045) (lf 3195205)) (node (lf 151738241949714) (lf 499745) (lf 2007269) (lf 3449251)) (node (lf 10551960966121102983190) (lf 1053962173196812426) (lf 1657386792527724592) (lf 15704342556)) (node (lf 58827026554891) (lf 120410819158163) (lf 1139544861982818492) (lf 1491011)))) (node (node (node (node (lf 1597575) (lf 133053390143546) (lf 1597575) (lf 1597575)) (lf 3020251149) (lf 14832803989) (lf 3277079)) (node (node (lf 2080497671) (lf 138554706460786) (lf 2080497671) (lf 2080497671)) (lf 12685058227) (lf 139103322218709) (lf 3424599)) (node (lf 118208171532423) (lf 1745101) (lf 1049465172316979368) (lf 12214992912)) (node (lf 1335331) (lf 5436399631) (lf 134706483716307) (lf 138549069316126))) (node (node (node (lf 9597689991) (lf 16107724912) (lf 9597689991) (lf 9597689991)) (lf 26941189349391) (lf 6510288983) (lf 3162407)) (node (lf 82209907429036952849072140) (lf 1414163272303001642) (lf 53332555735073) (lf 3342691)) (node (lf 50031738724379) (lf 5436416071) (lf 1941613) (lf 11678187566)) (node (lf 1482925) (lf 62128917192781) (lf 1103514964915290292) (lf 1876003))) (node (node (node (lf 900812294652502150) (lf 15369715802) (lf 900812294652502150) (lf 900812294652502150)) (lf 1450033) (lf 12765570287955625001034) (lf 3473723)) (node (lf 5570256915) (lf 8389107771) (lf 133606435250403) (lf 3457393)) (node (lf 981886983952621706) (lf 6107537483) (lf 139104396091565) (lf 1335324)) (node (lf 8486322021408760414342) (lf 50033618231379) (lf 68726792364093) (lf 13087653934))) (node (node (node (lf 13624500363) (lf 15705350250) (lf 13624500363) (lf 13624500363)) (lf 797232803100295312) (lf 68725718605909) (lf 3342661)) (node (lf 47830836371475) (lf 1597507) (lf 1612345848116297798) (lf 3391869)) (node (lf 87421510402190) (lf 7315497035) (lf 132507057660081) (lf 10603487262)) (node (lf 90068884532266470469812234) (lf 8929188018558074372242) (lf 3187075) (lf 15033876576)))) (node (node (node (node (lf 1335443) (lf 14630469699) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 47834326425623) (lf 3522845)) (node (lf 96216999387275) (lf 16443220149) (lf 6510338139) (lf 3490139)) (node (lf 119307280507017) (lf 5839069255) (lf 58830516477995) (lf 119856431841296)) (node (lf 811043) (lf 1504253957957533710) (lf 133605898215603) (lf 1491107))) (node (node (node (lf 11208351879) (lf 16913031292) (lf 11208351879) (lf 11208351879)) (lf 1360113478899417102) (lf 123709622509781) (lf 3244331)) (node (lf 936828446616682632) (lf 103916399648939) (lf 12986944728738600452128) (lf 3211625)) (node (lf 50029859659787) (lf 5973286921) (lf 68726792478765) (lf 14362542166)) (node (lf 1368103) (lf 62128917192721) (lf 1990839) (lf 15436374118))) (node (node (node (lf 2885804043) (lf 133055537627226) (lf 2885804043) (lf 2885804043)) (lf 62125695688721) (lf 121510733439131) (lf 3375425)) (node (lf 12013707411) (lf 8389107757) (lf 1876069) (lf 3359091)) (node (lf 85837127663781805736280084) (lf 7181262859) (lf 9298226494919463764140) (lf 548892)) (node (lf 15637815465) (lf 50033618214931) (lf 1711436585126035516) (lf 11677769774))) (node (node (node (lf 1171471) (lf 16242221170) (lf 1171471) (lf 1171471)) (lf 63225878437907) (lf 53332555767837) (lf 3244363)) (node (lf 87421443301523) (lf 811075) (lf 15638257891) (lf 3359103)) (node (lf 10671538318) (lf 7315628109) (lf 132506722107568) (lf 102265185058846)) (node (lf 129205167038635) (lf 6241820755) (lf 3293443) (lf 15704965226)))) (node (node (node (node (lf 1006706695) (lf 1876035) (lf 1006706695) (lf 1006706695)) (lf 12684992683) (lf 12617996332616565440534) (lf 3490079)) (node (lf 96217938911371) (lf 12282388647) (lf 6376087639) (lf 3375457)) (node (lf 972861642219094152) (lf 5839052807) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 1859747) (lf 7583965261) (lf 7852679253) (lf 1335363))) (node (node (node (lf 145140366778374) (lf 15369683030) (lf 145140366778374) (lf 145140366778374)) (lf 97318524510351) (lf 119311441666201) (lf 3457327)) (node (lf 936845489248239752) (lf 846779546229620890) (lf 123709823844560) (lf 3457387)) (node (lf 102815008776331) (lf 13490512009) (lf 110016824868412175078228012) (lf 1876120)) (node (lf 100617059377319) (lf 132505178579089) (lf 133056343752886) (lf 16107462768))) (node (node (node (lf 5033517067) (lf 126458870415456) (lf 5033517067) (lf 5033517067)) (lf 11216124826914795126800) (lf 120960977617050) (lf 3506497)) (node (lf 12013756563) (lf 139100906021037) (lf 958565) (lf 3342709)) (node (lf 18144022454295) (lf 129207314768011) (lf 62129722695729) (lf 15033171996)) (node (lf 58827026571307) (lf 102158438002440724053245970) (lf 139104597410012) (lf 131953073193006))) (node (node (node (lf 1140973575) (lf 131956831289446) (lf 1140973575) (lf 1140973575)) (lf 100617462112403) (lf 68725718556701) (lf 3457359)) (node (lf 100615985504407) (lf 1859779) (lf 1908841) (lf 3473791)) (node (lf 53328528793629) (lf 15906480331) (lf 64329148424243) (lf 119857371365406)) (node (lf 129205167022219) (lf 7852499029) (lf 3514795) (lf 13087752250))))) (node (node (node (node (node (lf 1138823) (lf 126456320278586) (lf 1138823) (lf 1138823)) (lf 8633913991695749628042) (lf 14832836821) (lf 3277077)) (node (node (lf 2080497675) (lf 138554169589866) (lf 2080497675) (lf 2080497675)) (lf 133603213598867) (lf 139103322218715) (lf 3277139)) (node (lf 100615985488019) (lf 1679561) (lf 132506789404873) (lf 86871082516496)) (node (lf 53328528777233) (lf 14832738445) (lf 16443662563) (lf 128653464518686))) (node (node (node (lf 2617434119) (lf 15704342595) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 1777753) (lf 3260709)) (node (lf 1187857) (lf 33539064487979) (lf 778271) (lf 3539297)) (node (lf 32437673631771) (lf 963880284776317062) (lf 1062978719843958954) (lf 10604445726)) (node (lf 1417385) (lf 7584096337) (lf 139104664576181) (lf 14631067738))) (node (node (node (lf 110511187435657) (lf 138552827412566) (lf 110511187435657) (lf 110511187435657)) (lf 96768768688270) (lf 1794139) (lf 3277107)) (node (lf 3422740499) (lf 1548349) (lf 1859683) (lf 3285391)) (node (lf 837756402512576650) (lf 14564270217) (lf 139104127639757) (lf 16912679036)) (node (lf 127005875364007) (lf 1008921229187940496) (lf 206715971502168) (lf 12215238702))) (node (node (node (lf 13624270987) (lf 15435874405) (lf 13624270987) (lf 13624270987)) (lf 132503030849681) (lf 53332555817037) (lf 3227973)) (node (lf 116560313360530) (lf 4094042145) (lf 1892455) (lf 3187075)) (node (lf 10551960966121102983182) (lf 1679437) (lf 1657386792259289136) (lf 16107044892)) (node (lf 58827831861259) (lf 133605361377491) (lf 1139544861982818492) (lf 1597622)))) (node (node (node (node (lf 1204363) (lf 138550948364346) (lf 1204363) (lf 1204363)) (lf 7315234859) (lf 16443416725) (lf 3293463)) (node (lf 3154239495) (lf 12148170901) (lf 139103322218701) (lf 3490135)) (node (lf 118209782210711) (lf 1876173) (lf 1925227) (lf 102264245534736)) (node (lf 319523) (lf 5033746447) (lf 16309313747) (lf 11677319203))) (node (node (node (lf 11208302727) (lf 16241279043) (lf 11208302727) (lf 11208302727)) (lf 26941189316623) (lf 5973401673) (lf 3211559)) (node (lf 82209907429036952849072136) (lf 1414163272303001626) (lf 53332287299617) (lf 3359079)) (node (lf 32437673615379) (lf 5973286983) (lf 68727060930667) (lf 1491096)) (node (lf 1876141) (lf 53331750395921) (lf 1135041811574325428) (lf 1335397))) (node (node (node (lf 900812294652559497) (lf 126458467762266) (lf 900812294652559497) (lf 900812294652559497)) (lf 3288719405) (lf 12765570287955625000986) (lf 3522875)) (node (lf 5570453523) (lf 68723570860077) (lf 8634112179769926238370) (lf 3482023)) (node (lf 981886983751221386) (lf 7181279307) (lf 139104127393965) (lf 11677319196)) (node (lf 11879653543) (lf 63227757764691) (lf 1711436585663037532) (lf 117659421818926))) (node (node (node (lf 95117487743115) (lf 16107044965) (lf 95117487743115) (lf 95117487743115)) (lf 1080961229026328744) (lf 68725718605901) (lf 3162439)) (node (lf 47830836371463) (lf 581699) (lf 1612345848116297766) (lf 3416479)) (node (lf 87421510402190) (lf 6241787981) (lf 132506990739664) (lf 10940039198)) (node (lf 102816082665643) (lf 8929206032956583854226) (lf 3195139) (lf 1491045)))) (node (node (node (node (lf 1597587) (lf 14631329882) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 12617996333166656897094) (lf 3359007)) (node (lf 87420906365063) (lf 16443154581) (lf 6510338135) (lf 3244381)) (node (lf 84122707067016) (lf 6912811079) (lf 1630362445917470794) (lf 123154966773776)) (node (lf 1368227) (lf 1504253957554880526) (lf 1099011914909499570) (lf 12482723875))) (node (node (node (lf 13355835527) (lf 119861129461846) (lf 13355835527) (lf 13355835527)) (lf 1360113478899384334) (lf 119311441764505) (lf 3309867)) (node (lf 7674638247921714299016) (lf 103916399648923) (lf 12986944728738332016672) (lf 3309929)) (node (lf 50031738740763) (lf 99135754527527676485877768) (lf 68727060930637) (lf 14630977626)) (node (lf 56628003266567) (lf 101553901350691461164236816) (lf 1892567) (lf 15704342563))) (node (node (node (lf 5033287691) (lf 138553095848026) (lf 5033287691) (lf 5033287691)) (lf 3288702993) (lf 121510733373595) (lf 3408193)) (node (lf 10403111059) (lf 8389107741) (lf 827491) (lf 3391859)) (node (lf 85837127663781805736280076) (lf 58829979607051) (lf 9298240007367613317292) (lf 1597468)) (node (lf 1044931881915957384) (lf 63227757748243) (lf 139104664527069) (lf 15369355310))) (node (node (node (lf 17043571204107) (lf 16912449637) (lf 17043571204107) (lf 17043571204107)) (lf 1378133375235407890) (lf 68725987057741) (lf 3293515)) (node (lf 100615582834835) (lf 1630403) (lf 15638257831) (lf 3383707)) (node (lf 87421510402190) (lf 7315496973) (lf 1085497268139327664) (lf 10603749406)) (node (lf 102816082649227) (lf 6241853525) (lf 3326211) (lf 16107618416)))) (node (node (node (node (lf 2617319431) (lf 1597541) (lf 2617319431) (lf 2617319431)) (lf 15906218155) (lf 14564384979) (lf 3522847)) (node (lf 96217938911367) (lf 12282388631) (lf 778331) (lf 3408225)) (node (lf 118757524684936) (lf 6912794631) (lf 130307900137643) (lf 131951059927056)) (node (lf 160535408902178) (lf 5436448785) (lf 68727329415253) (lf 1597603))) (node (node (node (lf 84122371432583) (lf 126458199326806) (lf 84122371432583) (lf 84122371432583)) (lf 96218744414351) (lf 123709622493337) (lf 3506479)) (node (lf 1204243) (lf 103366643826858) (lf 15101296856) (lf 3178861)) (node (lf 120407194820747) (lf 14564335817) (lf 110016824881924623227781164) (lf 15436284006)) (node (lf 96218610196615) (lf 132506252353737) (lf 7852597337) (lf 16241279011))) (node (node (node (lf 10403029131) (lf 128657893703776) (lf 10403029131) (lf 10403029131)) (lf 97318524526737) (lf 120960977551514) (lf 3522881)) (node (lf 14161240211) (lf 103916332548268) (lf 1876195) (lf 3252619)) (node (lf 18144022454287) (lf 1053962173263995074) (lf 62129722499121) (lf 827420)) (node (lf 58827831877675) (lf 102158438020455122562727954) (lf 139104597409980) (lf 133052584837166))) (node (node (node (lf 25840603766799) (lf 133056342933606) (lf 25840603766799) (lf 25840603766799)) (lf 102816485367955) (lf 68725718491165) (lf 3490127)) (node (lf 118208171548823) (lf 696397) (lf 7584161895) (lf 3506559)) (node (lf 2214846481) (lf 13758980237) (lf 1666395641519816786) (lf 123155906297886)) (node (lf 6862972516324592599178) (lf 7852433429) (lf 3547567) (lf 117660227125306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c2a447c4db0a79 0xe42448c25b04a6 0x13b2449c3a70932 0x13ba44ac2ef05ea) (w 0xc4a44bc18f032a 0x1bdc3574899867e 0x185e37b86168d5f 0x13fc42e489b8caa)) (q (w 0x227e37b8654913b 0x592450c89b05d5 0x17fc32f48a3826e 0x229637286e28cbf) (w 0xc4a453c1371005 0x1bdc31d48a9887a 0x1b8c37286a09157 0x60c24d84b68d43))) (q (q (w 0x22b627f85c68dc7 0x17a2457c6170d39 0x1a72300c6010dea 0x1bdc37a48b18dee) (w 0x22d62f4869d1167 0x17ec35948b7896e 0x1b8245dc4f31173 0x18ea459c5e91166)) (q (w 0xde444c463b913e 0x22fe37b86c8917b 0x17a42b388c18dea 0x187e2ff861e9187) (w 0x1894462c6df0d81 0x231433348c78a7a 0x181229ec3010a7a 0x7e412546058d4a)))) (q (q (q (w 0x214c2358766918b 0x232e37f85e89193 0x1d9a466c61d0bfa 0x7e43ba48cf8596) (w 0xbf429148d18ee2 0x4dc0b348d385f2 0x235e0f1823491ab 0x23660c1817f0e2d)) (q (w 0x12dc46dc5c50acd 0x6246ec69d0d92 0x191246fc19b050e 0x9e431086458dce) (w 0x43c0bb4279833e 0x91c033852891c3 0x23962a0856e91c7 0x12fc26084011179))) (q (q (w 0x148a473c45f08ba 0x226c0b448e98a82 0x110426148eb85d6 0x1bb4377869e91db) (w 0x23be07f81748d3f 0x1dc43e780ff02e1 0x3f407f87e891e3 0x1e8c00c48f382e2)) (q (w 0x27400c48f59026 0x23de3e387e70f2a 0x197447cc6a50d45 0x23f6367867c91f7) (w 0x19fa47fc3bf0985 0x18fe31f867f8d4a 0x1a74348c6f70d21 0x240e377864a9203))))) (q (q (q (q (w 0x1e9e40b87a70031 0x62348c6910dd5 0x62482c7c5106a 0x623d5c7ab1036) (w 0x17a23ccc7fd0f32 0x123418946fb8df6 0x10dc4544907891e 0x22a647d82ea886f)) (q (w 0x23ee24f84a3106d 0x20e231ec5fb0c79 0x52a484c4990946 0x51a0a5c14d001e) (w 0x1dea0a6c013002e 0x62485c4a70946 0x4fc00c47b18f62 0x204c3d188370276))) (q (q (w 0x116a486c49f0946 0x1772487c2f905f6 0x1a32488c4e309ca 0x1e5400c468d8dca) (w 0x1b3c37e47958fce 0x19062ff86409227 0x1fa248ac48b0625 0x1bb248bc7ed085a)) (q (w 0x17f430e49198dde 0x20f43d181b28bfb 0x1e8e33183008c3b 0x246e27184e50bbd) (w 0x1f1643c87c50365 0x17e60cf85f90c55 0x5ca315c3010cda 0x3d40b8491d813a)))) (q (q (q (w 0x1e9a490c139123f 0x248e0a0813d0272 0x5da492c1f90485 0x24a609e8927813a) (w 0x67a495c1f90a51 0x4ec0b848c7918e 0x24be37b867a925b 0xefc48349318d3a)) (q (w 0x1a4e37786929267 0x1fc43fd89330fed 0x23f430d49338fce 0x24d620680e68c37) (w 0xf4c42749378526 0xb2c3b5493990fe 0x227c37a493b859a 0xb5c44fc5e905d6))) (q (q (w 0x201c1658762927b 0x1da4165880c927f 0x1d3c16b87e09283 0x251627f84f09287) (w 0x1e463c887cd0031 0x1e1a49ac0d31269 0x25263c589478992 0x39a4a5c4c910bd)) (q (w 0x4a4424494d851e 0x7dc123494f8eba 0x72e0cb81ca92a3 0x15cc2b883410a19) (w 0x1e14093876292a7 0x1a9437f4955900e 0x255e46681688dff 0x256619f83450ae9)))))) (q (q (q (q (q (w 0x1f3a2fdc5fb0d99 0x11c442446cd885a 0x1ae24adc75d10ca 0x78c15846b98dee) (w 0x1b624afc2d112bb 0x1bdc36a46d98dca 0x1bde03281728dab 0x258617b82fb0849)) (q (w 0x15524b1c5731111 0x1b9c2f5496589c6 0x67c002862112cf 0x25ae0ee81e512d3) (w 0x50449180970e29 0x1b5e37786d692db 0x8e24b7c59b108d 0x16ec3f6497183c6))) (q (q (w 0x12a484c90912e7 0x166c3c64975868e 0x25e62da884492ef 0x16cc3fc497b8fd2) (w 0x25ee4bd897d8b76 0x25fe11a863b05d5 0x24224c0c2730545 0x17ac00249098932)) (q (w 0x246436545eb8bda 0x1b2e2cd85828bdb 0x8124c1c13b0f55 0x261612582490436) (w 0x261e0cb81990495 0x50422e4985930a 0x17fe2ff864e9313 0x193e0ce84df09a1)))) (q (q (q (w 0x262e034806b0a55 0x15c42b98341078d 0x194033852a931b 0x26462a08524931f) (w 0x177233dc8bf0cf5 0x15042ee48bf8b32 0x16d42dc84d09327 0x2456244891489a3)) (q (w 0x16b24cac0db02e1 0x14b445f49978812 0x17824ccc57f117f 0x50c22e499b8b32) (w 0x1af636786bc933b 0x267e2f182950bb9 0x268610f8225048d 0x268e10e8221048d))) (q (q (w 0x7324d2c1cf048d 0x91c12581cf0072 0x2614034824a934f 0x1aee37786ba9353) (w 0x178a4d5c40507d9 0x17fc15649ad8a5a 0x26c6283856e935f 0x5c24d9c1410589)) (q (w 0x102c2f149b58212 0xbe417d8460936f 0x26ee21181709373 0x198c342c6e70d09) (w 0x26fe18083db137b 0x1c7a4e0c3470179 0x94c4e1c7dd04a2 0x22444e149c58452))))) (q (q (q (q (w 0x270e29785d49123 0x15924e3c1d90589 0x1b9435849c98a5e 0x272e24283128d63) (w 0x9c24e6c4070625 0x7542864271835a 0xc4a4e7c56f0ae6 0xb7a4e8c4350872)) (q (w 0x274421249d38442 0x275e24189ca93ab 0x92a4ccc9990a2d 0x1af428d49d983f6) (w 0x277631e823493b7 0x1cac00c464d8c9a 0x259c331472b8e66 0x16ba331c301000a))) (q (q (w 0x622d7c5d9052a 0xefc18941a18342 0x259e04981728bb3 0x1cda4efc49f0fd5) (w 0xe0425f49e1893e 0xc3422289e38986 0x35c0ba49e5860e 0xa1416249e782e6)) (q (w 0x130419f84be93d3 0x27b620485dc93d7 0x12ca267c4df099d 0x1a9436848a99152) (w 0x122c1ad845e8da3 0x27c624385e093df 0xffc1bb82190c55 0x5540ab85d30baa)))) (q (q (q (w 0x12ca10cc6110dd6 0x11721bbc165115e 0x13021ffc46106f6 0x22d425949f38776) (w 0x27de34986f893eb 0x11a44fcc5e9089a 0xd4c33149fb892a 0x4a410c49fd869a)) (q (w 0xd8a10cc17b05ae 0x27fe22e845b00d6 0x171a2aac3850aa9 0x1fea500c4fd0b32) (w 0xf343314a03859a 0x10fc1894a0587aa 0xee42ec4a078882 0xd4409484508bb3))) (q (q (w 0x15bc11285549413 0xa5415f4a0b8aea 0x22bc25b4a0d8522 0x22be04083a902ce) (w 0x132507c12702c9 0x13605e80b9005a 0x12ca4d2c9a50495 0x148a480c44f1202)) (q (w 0x1b443514a118a8e 0x1b461d384b48d47 0xe42509c09302d9 0x17a250ac4b71262) (w 0x19f436786fd8dfa 0x592367c3970cfb 0xe9c2b04a17919a 0x286e1d084b69433))))))) (q (q (q (q (q (q (w 0x72a50ec46313e9 0x1bfc3474a1f839e 0x1be42f446ff8bd2 0x288e23d89f49443) (w 0x27d2512c46b0e9d 0x1bbc37c4a2788d2 0x173c376c5e90dda 0x19b633683008df3)) (q (w 0x1742514c11b0e59 0x244c3594a2b8dd6 0x1f7427f84ed0bd2 0x244e082872c8d67) (w 0x1bd637a88b10961 0x1f1a347c6a50d1d 0xe6426148b18b6a 0xacc2ff8700945b))) (q (q (w 0x19c0b942b38bd2 0x28c6168874e945f 0x5c2519c2d1055d 0x1bbc5104a3581d6) (w 0x28de1cc84c08ddf 0x22b251cc427097d 0xc6c20b4a3b9166 0xe141c184ba947b)) (q (w 0x230646085e8947f 0xc02520c4ff09d9 0x1bbc32546678cce 0x14a2377c2b10c97) (w 0x116a521c1d90696 0x5d2522c35b090a 0x4dc2284a4781d6 0x19ae33583009493)))) (q (q (q (w 0x292e276869b062e 0x171a526c2150a79 0x1bd42f446a18d42 0x293e0c4874e8deb) (w 0x1a524dec9bd0601 0x51423046958d4a 0x294e51d87dc94a3 0x1f62359c6b30fb1)) (q (w 0x12242ee4a5394a6 0x148c036836094ab 0x192c1574a578a4a 0x244e48987c694b3) (w 0x296e2d2848d0bb9 0x118c23485dd0fc1 0x22d645a84b494bb 0x27de2f489f7089d))) (q (q (w 0x297e26084070985 0xe42530c9070bb9 0xc6c4494a638636 0x299604081669127) (w 0x2532327c2fd0c9d 0x674267494d81aa 0xa2e0cd828a899f 0x134a2d6c4e50b59)) (q (w 0xbdc19244d3833a 0xc9e17b8326864b 0xfba144c19b0511 0x6640ff43ef85f6) (w 0x8060cc820083ff 0x80a102c1990409 0xbe41b042038332 0xfb617d83ec86c3))))) (q (q (q (q (w 0xca20e6c1970399 0x13942d542f785ee 0x81e0cc82068653 0xd8a2a9c4e30aa5) (w 0xbe41af436385f2 0xd9617c836486bf 0x155a2d5c2f91179 0x138c2a8455789c6)) (q (w 0x1436270850c8aa3 0x265a45ec2fb1355 0x674268499789ca 0x16be20585ae89a3) (w 0x14120f5c19103d5 0x13742d1450589b2 0xc8e17783228b47 0x7b21acc2f106b1))) (q (q (w 0x64c13b41ed8322 0x6e60c781b884ef 0x14ea29fc4db0a7d 0xbcc1ef453b89b6) (w 0xf6e17983da87bf 0x7a21eec2f307b9 0x63c0dd41e98322 0x132e0ca84ca8377)) (q (w 0x2762451c4a11145 0x261c4d349ab813a 0x9e60c98278930f 0x27f24b5c19112d5) (w 0x126450a42f185e2 0x22be25388ae934f 0x28124ecc495144d 0x125448049fd85e6)))) (q (q (q (w 0x17d62fa80049203 0x122fbc5f70009 0x17c400245ef8bde 0x162f980048be3) (w 0x67a2f9c621033d 0x18940cf46218c46 0x1896313819e8c47 0xc020cfc629033d)) (q (w 0x19a418046278cca 0xcde33983368603 0xcda2f4c7010bd1 0x1a9430943378dca) (w 0x185633086148c27 0x19ba314c6e70d51 0x1b9c30446618dce 0x18b6373862c8c13))) (q (q (w 0x17ba319c6e70c65 0x1ba431045ef8dd2 0x189e37486268c43 0x188a2f8c6df0be1) (w 0x1b7c33346238dbe 0x18c636386308ccb 0x1892002c6c70009 0x1b1c18046258d8e)) (q (w 0x180e34d86028603 0x19da307c69b0c1d 0x1a6c34446678d36 0x17d634d85f48cd3) (w 0x18e2335c69b0cd5 0x194c32446398ca6 0x17de32985f68c93 0x620cbc1970031)))))) (q (q (q (q (q (w 0x67400c41a5834a 0x6360c68018833b 0x620ccc1990031 0x68c00c419b8336) (w 0x194e3ce80188347 0x62337c7af0031 0x1ed400c46738ede 0x1a263e080188cef)) (q (w 0x6234dc7bd0031 0x1ee400c46a58e9a 0x6638480188d53 0x6ca005c00b0365) (w 0x540d940118022 0x6ce3cf81b2802b 0x132e26b82f50995 0x133a363c8210f61))) (q (q (w 0x137c26944cf85fa 0x134617e84d089a7 0x6722d7c4e50b5d 0x1e6c0c6419d85fa) (w 0x194e1768652831b 0x6ca337c81f0cdd 0x1de433941b39042 0x19de41286768ce7)) (q (w 0x1a6a344c8310d11 0x1d5c352469b905a 0x1aa641486a88d4b 0x22ba00cc7110031) (w 0x10a433541818302 0x58c1cb46df885e 0x1a3447e8453083a 0x288437d86fd0d26)))) (q (q (q (w 0x1b9e1a88a628dcb 0x8940d3850d0ae9 0x4b451946e992ca 0x158c17185d08e03) (w 0x1bf451085fb1232 0x44005819a8e13 0x1dbe23184c08e9b 0x28823cec35108a5)) (q (w 0xd444fc479f8d26 0x18aa3d8c4630f5f 0x140431547b58662 0x1ef601981128f73) (w 0x80a3e0ca310ba5 0x874101482180d2 0x37c457c2c50582 0x180432a49f9801e))) (q (q (w 0x114c155851a940b 0x1bac34986bb0ba2 0x273a50ac6011442 0x186c0b34a278a96) (w 0x5ca519c3970c37 0x1d43b88a638246 0x1a541c98a0908a2 0xd4437e88cb11fa)) (q (w 0x15d4112896494cf 0x89c2a94a698ade 0x3bc07685f694d7 0xb542fc4a6d82d2) (w 0x114c23789fc94df 0x1dc40b9812308a2 0xc5403a808100f2 0xe441c9870b063a))))) (q (q (q (q (w 0x1f542608399078a 0x23042b040798f1e 0x29ce2388a0894e3 0x1e4233ec67d0725) (w 0x1e4600880150016 0x159253ac31513f9 0x186c1c94a778756 0x29e6004814e8c37)) (q (w 0x186a53dc07502e9 0x117230dc0810756 0xde422d4a7d8796 0x2a0618f839494ff) (w 0xf641784a8380fa 0x127c2278451150b 0x2a2637685d2950f 0x118c24f89439286))) (q (q (w 0x1f7c2cd84830fa2 0xc4c24687e11162 0x113a545c7cd0fae 0x14b42b94a8d8d22) (w 0x4b454685d2951f 0xb445444a8d85a2 0x15fc28885ce9523 0x113a288c919089a)) (q (w 0x15f62e987010afa 0x155a380c4050bc1 0x244c5144a93843e 0x28a654584be9227) (w 0x65a545c52d0ac1 0x16e43e34a95806a 0x28a421f872c952f 0x28a63e687d70626)))) (q (q (q (w 0x2a6629d866b0d85 0x16dc3ec4a9b842e 0x188435a8504953b 0x2a861e484ba953f) (w 0x2a32551c09702e9 0x14dc3154a8d88e2 0x48c22f4aa58a72 0x11c4096857c954f)) (q (w 0x2aa618d84ec8afb 0x2aae0948471089d 0x16b2556c2950bc5 0x278c5144aaf852a) (w 0x13f445985c69563 0x22ce2cd85430ade 0x166c529ca9714a5 0x13043d887da9567))) (q (q (w 0xf4c55983b91166 0x1ec645887df1452 0x1f3c559c43b0e59 0x178a3d8c4270f62) (w 0xe0c557c5dd155e 0x1ec43f0848f0982 0x1f44514830d1162 0x1d41c947b19562)) (q (w 0x2ade1bd8522956b 0x2ae628b820f0a7d 0x1f5c3c84abb8a3a 0xf764de83dc8f23) (w 0x17da4dec8b10fbd 0x146c2298059018a 0x119c3368abd86a2 0x10642268315063a)))))))) (q (q (q (q (q (q (q (w 0x1a3434986bb082e 0xfc41a886fb1442 0x152c2a083130fb6 0x1f543eb87cd0a5a) (w 0xc8a55fc78f0f96 0x103c4894025804a 0x1bd2191ca5d155e 0x14142e3440f874e)) (q (w 0x2294264857b0a0b 0x1ad43608abb0df6 0x1ebc1e886270cca 0x1ad651086bb06a2) (w 0x145a37aca970fb1 0x1f6c55dc3510992 0x1f4a560c52d0a82 0x2a5c4e74ac3944a))) (q (q (w 0xe6c35a87db0a82 0x23e425883990742 0x1f2c3ea87d71196 0x1ad620787dd0fc2) (w 0x1f443e989bd1586 0xc8e2318322952f 0x177a0b7c07502dd 0xbac1638913052e)) (q (w 0x93413582690f22 0xe641d485730e16 0x293c25a4297896a 0x2a045434913874e) (w 0x23c4477812300ea 0xa5c0c184af0ee2 0x1f6448987dd1582 0x1aec33f88f90b6e)))) (q (q (q (w 0x2884465865f0d26 0x10cc3c787d50bd2 0x28943968431085a 0x1b3214bc6cd0fa2) (w 0x1f8414b87df0b66 0x103a14bc7d3152e 0x23be3ee87d3084e 0x1bd2478c5f90d89)) (q (w 0x1f4c1d3856109fe 0x28963ee86fd0bf6 0x14b452e8409155d 0x118c3e98579144a) (w 0x23be3f088ef137a 0x27d235ac4270d69 0x101c4f64a25949e 0x1ad635a87d293db))) (q (q (w 0x1e4613582690f21 0x1f4414b86b51379 0x293e5608a9c8d6b 0x293c3e783d3157d) (w 0x2aba52eca210d76 0x15e452e8a8193da 0x1ad423189bd084e 0x1f443e9829711de)) (q (w 0x19c401242978fc2 0x12ac31383930722 0x2a942e746718866 0x103c48c84330862) (w 0x103e234859b1442 0x159428182590c55 0x1bf42fd83a70ac2 0xa5a35ac46508ce))))) (q (q (q (q (w 0x1e3c20784470952 0x244a477c7d50f96 0x1ad2489c8cb11f2 0xc242bc8aaf0a5a) (w 0x1f84489846311de 0x1f543e5878f081e 0x14ee360853a881f 0x1b3435ac5bb0f8d)) (q (w 0x19c2489ca2511df 0x150456087db06a2 0x119423387cb0faa 0x19c621684690fc2) (w 0x109c23483230fc1 0x19fc35d86710d9a 0x244c2bc88cb1442 0x1f82191c40f0fba))) (q (q (w 0xc245574671949e 0x12a414bc297149f 0x15e422386710fc2 0x150455e87da8ce3) (w 0xa5c3c787cb0a5a 0x105c18e83150cda 0x19c43e783d30832 0x288434786950d76)) (q (w 0x12a43e587d51196 0x119c2318579088e 0x244c23487e108ca 0xa5e191840f0fba) (w 0xc8e2b983410ae1 0xe421a0c2d5033d 0xe5a012c393004a 0x103e18e841b0042)))) (q (q (q (w 0x171a338c4cd0a45 0x16c43ef45a38b46 0xa5e14b89bc9227 0x1f342a0854b13fd) (w 0x13c400e81b8937b 0xe842808337072a 0x1f2c3ea86310602 0x19ac1a0401d8d62)) (q (w 0x166c2e385d10a02 0x11dc00e868707be 0x1f5429689bd0fc2 0x118c3e8878f0f96) (w 0x19fc5108919114a 0x3241fa83cb1196 0x1bec34684170836 0xdac1c843378636))) (q (q (w 0x1e441e3434186de 0xc24186856f0ae2 0xa542e384fd155e 0xa562f185dd0b32) (w 0x1c2c02b807d0bed 0xe641e183950722 0x1f63c787cb0ade 0x139c3eb8399139d)) (q (w 0x15c01085f68c63 0x18c2385c3950722 0x105c064870b00fa 0x1f3c18d86cd0836) (w 0x140433687cb0f1e 0x1f842cd85c709fa 0x1a1c1ef8579052a 0x32419b8341003a)))))) (q (q (q (q (q (w 0x19fc20b841b07ea 0x1bec465868d114a 0x12a43e587d50636 0x1b343e78463052e) (w 0x106c06483de803b 0x7437a407d882e 0x106c1eb870a803b 0x1a643328315082e)) (q (w 0x1a2a14ac4810d2e 0x106c06483df0e16 0xdf41b14337882e 0x159410885d087bf) (w 0x140c335819f0a72 0x1bec452859b0b8e 0x1bf42fd8a211232 0x15842e585c68c63))) (q (q (w 0x1f5431889128d17 0x18c63ec878f0f96 0x1f7234cc2e90ac9 0x11cc34584ff0c62) (w 0x17ec37d88a508ee 0x18c63ee83a70dfa 0x62414a83750d31 0xe9c3c787cb0faa)) (q (w 0x17ec33f86fb0d1a 0x232c47c84b70dfa 0x18c43ee8913074e 0xa5c3e786cd003a) (w 0x199434b8480852b 0xa5614a87d88903 0x1acc20b857b066d 0xa54273831b115a)))) (q (q (q (w 0x1f3c14b878f0f96 0x229434683a70d9a 0x1f74465867f0df6 0xff45294295803a) (w 0x76366801d052a 0x16042bf80cf07b5 0x159c1ba8a4c852b 0x145a14bc4ff0ac2)) (q (w 0x7219bc37506d6 0x12ca00eca250d6a 0x18c62e9857b8d3e 0x117a00ec8ef0039) (w 0xb74101468b86ba 0x161c2924697858a 0x1ace1cc856e8d33 0xa2235ac62d0371))) (q (q (w 0xb14366c2c3051a 0xcfc1a288e48deb 0xd161a2856e867f 0x1c2e22f80df07d9) (w 0xc34242835b148a 0x1cb450384be8f23 0x743e987d70f9a 0x118c548874e8e5b)) (q (w 0x1f3447348ef8b36 0x37c00e87d30fae 0x23bc396491387da 0x1f7c00e87d30f22) (w 0x109c459472d8fc2 0x1f4c51483b91562 0x1ec43e948b3803a 0x176426048ef803a))))) (q (q (q (q (w 0x1f4c4f588ee937b 0xaa42e948ef803a 0x1a4c48c8583089e 0x118c37d8a210db2) (w 0x1cb43e883d311de 0x1f843ef859b0f9e 0x1f3418689bc8553 0x743e9872d8fae)) (q (w 0x27fc184891291df 0x1f4c3e688ef1452 0x28c42e848ef803a 0x166c47787dd0a5e) (w 0x1f6c51089190fbe 0x23bc23187c091df 0x288448c87df0b36 0x14bc03c87dc8f83))) (q (q (w 0xd443d78a1508c6 0x19fc3e087d107a6 0x1f6c51088cb0d26 0x1f3c00e87d30552) (w 0x1f243f087df0b36 0x1f5c3e689bc80f3 0xaa6184801d0fa6 0x227a03cc8b100f1)) (q (w 0x22cc3ef47c1859a 0x22ce29685768f93 0x1eba396c72d1451 0x118c24287d107a6) (w 0x28a43e487db0e5a 0x1f7c3e7801d0fa6 0x1f2623189428e5b 0x1cb43ef859b0552)))) (q (q (q (w 0x170c2e942a98fc2 0xaa645882a88e5b 0xfb210cc4710431 0xde422d845f0286) (w 0x28a418684850982 0x1e400e87d30f62 0x23be07089f880f3 0x1b7c529491387da)) (q (w 0x173c10b8537033e 0x1f544f584630ba6 0x1f743e7878f0f96 0x1f7c2cd8a211232) (w 0x743e980790fc2 0xc6c20d40798552 0x1e645880788553 0x174c2d0c5a11549))) (q (q (w 0x7d42ab47cb8baa 0x12fa4a1c52b0a46 0x12fa4fcc9bd086a 0x743e980791566) (w 0x1f843ef859b0f92 0x1ec421c88fe8f93 0x1f8627e88b28f63 0x1e603c85b30f91)) (q (w 0x1f26183850714d1 0x2aba459c34b08bd 0x13045148383061a 0xc741784a1593d6) (w 0x3ac20c841d0852 0x4a4095877102e2 0x1a4c227844d0246 0xf4c37d8a210d1a))))))) (q (q (q (q (q (q (w 0x4ae195878f0faa 0x17ec3ed8a8b14ad 0xe6427f86fd14ce 0x130c3ee87d90c9e) (w 0x1f3c21c87b10b6e 0x121c3a787d10256 0x28542318907091e 0x1f4c03c87d70f9a)) (q (w 0x2aba00ec7df003a 0xd8c22f40798a96 0xfb400780df0257 0x22c400e474f93fe) (w 0x48406880e6803b 0xe1454940d1823e 0x7aa3b8c5230a56 0x22d23c7c6230c6a))) (q (q (w 0x93417547b1874e 0xf2c1a589988f9b 0x10723e9c45d08be 0x22623eac3d701da) (w 0x15ba3ebc4070702 0x1c2c22d47d98a86 0x1f6e16682ea8e17 0x178a3eec35b1421)) (q (w 0xa2244cc54905ba 0x22c615f82c301ba 0x26662f9863303d1 0x284637d86d90afd) (w 0x16ae38585ab0981 0x2a1250ac5d911c9 0xf4c51e4a2587a2 0x1f662ec87d89453)))) (q (q (q (w 0x178237fc6ff1451 0x118c5534a31844e 0x294e2a685de949b 0xc4a2bec2d10af9) (w 0x87c0ff4a578a86 0x974310864294bb 0x59c0928a6c94cf 0xc4c2a38aae94d3)) (q (w 0xcfc4f6844294db 0x166c2e94a858a82 0x2a2e1848490950f 0x2732548c2590bf1) (w 0x27b41894a9386f6 0x110a54bc541067e 0x5ca221c307061a 0xdf43744a9d80d6))) (q (q (w 0xa1c16246e9939e 0x2ac615b845c954f 0x12da559c64704ed 0xccc2764abd885a) (w 0x2b0637085c6957f 0x1e2350c6a1096d 0xe0c5354079861a 0x154a535c5e10bba)) (q (w 0x1a8c2b34ac3861a 0x2b161e984188d47 0x5c2563c3d3082d 0x241c5364ac9820e) (w 0x9dc324866c94db 0x2b3648384be9597 0x12fa567c4870981 0x8942ef4ad1890e))))) (q (q (q (q (w 0x1a8e35184b695a7 0x159a56ac0fd02e9 0x113a56bc5fb074e 0x5cc3b94ad9825a) (w 0x11ec3fd4adb82f6 0x11ac3a84add8ea2 0x2b860fb82c295bf 0x84c1b983fb0c55)) (q (w 0x28a1b9c15702aa 0x7e416243fb8452 0x2b96034819895c7 0x1752573c2d70ff5) (w 0x7641234ae985a2 0x2bb61a8845095d7 0xb12577c5031549 0x93c2f94af183fa))) (q (q (w 0x4c409a85f495e7 0x2bde1b8853e95eb 0x118257cc24f033d 0xa341624afb8282) (w 0x1e5257fc2c315fb 0x2c063f880150022 0x123c581cae70ea1 0x2c1e2cd857e960b)) (q (w 0x2c02584c3a90e19 0x13dc1214b018016 0x2c3604c82489617 0xb0a587c267048d) (w 0x74c2864b1183f2 0x2c5613082469627 0x272a58bc28d0bc1 0x37c22d49cb880e)))) (q (q (q (w 0x8141214b1988be 0x2c7613382489637 0xffc23081f906c5 0xd4428e4b1f858a) (w 0x4f409c87949643 0x14941be83609647 0x1fc45804b258a56 0x2c9e14382c09603)) (q (w 0x90a594c1d30399 0x37415f4b2b8382 0x8842b94b2d8586 0x1f1c04d8b08965f) (w 0x2cc62d887f89613 0x2cce09484a102cd 0xa2259ac91508b9 0xcc0cd4b378522))) (q (q (w 0x9844a94b3981b2 0x8ac28c4b3b834e 0x22e435e856309de 0x190411a4b3d8bf6) (w 0x1bc659e86f0967f 0xb8259ec379078d 0x3640cd4b41851a 0x2d1629a85d09687)) (q (w 0x25a2496c1091259 0x7dc37a4b478416 0x2d2e0e289849693 0x2d360cc81970495) (w 0x2d3e165818505d5 0x155a4c1c13f1305 0x29742914b51870a 0x4243954a5d8a56)))))) (q (q (q (q (q (w 0xb2c3ac41098e6a 0x2d560db896896a7 0x14a25abc4c90afd 0x1b5c2c14b598a5a) (w 0x2d76320823296b7 0x147231dc63b0465 0x89c2ab4b5f8696 0x2d8e12887da96c3)) (q (w 0x2d96085810711e9 0x159234bc6970581 0x100c22f4b678732 0x44a5b4ca5107da) (w 0xfb25b5c007001e 0xf8c59a4b6d8806 0x1c0459a43e38626 0x12264dc83090912))) (q (q (w 0x5c2380c1b50465 0x153c2f14b6f81a6 0x15cc4ac8a568a9f 0x2dc6264858094af) (w 0x2dce292837d0a55 0x2dd604180910e0d 0x159a5bbc31b0729 0x2444ab4b798756)) (q (w 0x2df61d5871696f7 0x117a5bfc2d70eb9 0x1d9a5c0c35b090a 0x2e0e4058789024e) (w 0xe4a5c2c5450a49 0xc6c1cb4b87874e 0x2d841614b8990fa 0x17a25b0cb730a4a)))) (q (q (q (w 0x2e2e16689af935e 0x2e360f485f50c6d 0x21d4008800b0d11 0x2c0cc8242971f) (w 0x2c0cb81b30022 0x5d25c8c1b30022 0x2e5607d8b93813e 0x2825cbc13b123d)) (q (w 0x18c54a4b9980c6 0x240254ac2470486 0x4f4161490187a6 0x2e765968a949737) (w 0xb0a5c8c0151721 0xc6c3c24b9d973a 0x115420183ee973f 0x2c008867287df))) (q (q (w 0x2e863c180150f06 0x2e8e2ef840b0b59 0xeac3834ba58bc6 0x15d41c18964974f) (w 0x3f40b84ba98ae2 0x2eb607084609757 0x22625d7c4d11649 0x2e8e16e85491746)) (q (w 0xd8a5d8c2dd1161 0x3845d9c46107fe 0x26de4db85ac976b 0x177208cc0430231) (w 0x7c44c24a319462 0x153459d4bb78496 0x7c42a485249773 0x7bc4d182c29777))))) (q (q (q (q (w 0xca64db8328977b 0x26de234846b0ed5 0x200c09e81390f55 0x6bc2a28952977f) (w 0x2f0e1d384b69783 0x15d25e2c30d078d 0x15042b84bc78bb2 0x2f2e1a883909793)) (q (w 0x624dac1391369 0x2f3604f809b013a 0xb0a5e7c3e91765 0x11ec42b4bd18282) (w 0x1c824dbc9b70eb6 0xb0a5e9c7230b36 0x2f5609e817300ca 0x2f5e25f89e30925))) (q (q (w 0x2ce60b98b390581 0x2ce25ecc4c90fe5 0xd344fe4b3997aa 0xe142a9434d86a6) (w 0x2f6e16d82be97ab 0x2c925eec19b0589 0xc242494bdf83f2 0x26dc4ad4be1860e)) (q (w 0x2f865f089ea92b7 0x17825f1c52f0f0d 0x28e25eac5df17aa 0x6fc5864a3988c6) (w 0x7dc0cc8ba1161b 0x65a5f2c77903de 0x91c1218099012a 0x1df25f2c77917ca)))) (q (q (q (w 0x1de4231847111ce 0xf0418948e78f06 0xe41244be78776 0x9845d04be98066) (w 0x24542484beb84ca 0x2fb62058381120e 0x1ed25f7c1f11709 0x173c2b0821106de)) (q (w 0xf23dac5630ba2 0x67a00fc335003e 0x2bc106801f0c06 0xc245e2401f815a) (w 0x2b627f8562807b 0x9ac5d040af84a6 0x17643e4426984d2 0x264a19ac3090606))) (q (q (w 0x178a301c541155a 0x19f23e4c5df17da 0x91a33ec49f06a2 0x176425d4aad80ea) (w 0x28843498aec978b 0x2fc61a8877c97db 0x29c25f9c3c30625 0x78c28c4a718a5e)) (q (w 0x2fde234877c97eb 0x22ee26488bb0df9 0x2fe639785bb0e69 0x254a5fdc09b0791) (w 0x1ce25fec1af044e 0xc341e44bff885a 0x65a600c4bb0612 0xbda601c13b027e))))))))) (q (q (q (q (q (q (q (q (w 0x2ffc39a4c058612 0x301e1a8888697ff 0x90a604c5bb11e9 0x10b43bd4c0b80ca) (w 0x238a607c5bb181b 0x302c12448e383f6 0xc1c50388fe9817 0x304e1e28b749823)) (q (w 0x30560ea81d30491 0xa0c0bb823f0589 0x2744a84c17820e 0xb0c0fb8b429833) (w 0x62c3bf4c1b8582 0x1fda46cc8d90e0e 0x1840394c1d874e 0x30860ec8528983f))) (q (q (w 0x17da611c09102cd 0xc4a612c66d010a 0x10e44e54c278b52 0x3d407d87949397) (w 0x134e17e84d29853 0xfba268c4df09a1 0x138c2aa43ef81be 0x43e0878b648aab)) (q (w 0x30a2549c2f91525 0x169452a4b6581fa 0x29262508a488b4b 0x2b123a6c0150e99) (w 0x3ec5514a55893a 0x2ee60d78bb8958b 0x1b9a504c49f1411 0x128455546e7893e)))) (q (q (q (w 0x29962538a649557 0x2352539c49f14e5 0x127c51448d58942 0x129625287d49453) (w 0x2e8a3eac49b1195 0x243c4ff4ba3835a 0xf7617983dc9853 0x2e3237fc49f0dfd)) (q (w 0xc442444b8d8322 0x2f060d38bc08913 0x186a207c4a3081d 0x136c552461b894e) (w 0x2bbe26c8aee954b 0x2d522d0c4db0b41 0x13643dc4b55831e 0x1d3e487874e8f73))) (q (q (w 0xd82372c4a70dc9 0x30ae291852500da 0x2b1a3a6c1b30e99 0x12645c34ac7893a) (w 0x1b4624c86d0970f 0x2d2259dc1af1675 0x127c3d74b49801e 0x30b625186008f5f)) (q (w 0x154a617c2cb113d 0x240a34c31843e 0x2cc43f94147800e 0x30ce10b862a9663) (w 0x29e261ac4c909dd 0xea43914a79800e 0x30e61d48704986f 0x90c605821f0409))))) (q (q (q (q (w 0x259618389649877 0xd8261ec2a102ed 0x4ec5644c3f86f2 0x138427185709883) (w 0x311618d88809887 0x311e0d485b90395 0x31260e381bd12a5 0x2a524b2c9650a19)) (q (w 0x118c51b4c4b80d2 0x313e2358714989b 0x20fa628c5bb1071 0x100c5504c538b76) (w 0x7fa550c309061a 0x149462ac52300da 0x316631781b898af 0x2d3262dc31913f9))) (q (q (w 0x5d462ec1070216 0x318604d817498bf 0x2a1a631c5bb0ef5 0x7ec62f4c6585a2) (w 0x2dcc2ab4c5f847a 0x13fc43f4c678a4a 0x31ae27f887a98d3 0x2112636c0151699)) (q (w 0x1a442e9496f92de 0x6f41514c6f9556 0x31ce06b82c098e3 0x2406b81cb0545) (w 0x31de2a685e298eb 0x294a63cc3d30afd 0x178a194c54d0652 0x166c43c4a53890e)))) (q (q (q (w 0x166c5c7487990ea 0x2c0088015120a 0x7e4292487990f2 0x4400a819c971f) (w 0x1d3263dc4df0016 0x540cb4c7d84f6 0x32061d5872098ff 0x320e445859b1111)) (q (w 0xd8a328c6250ca1 0x1e2a642c4bb06f2 0x3841604c8792ee 0x522644c143133a) (w 0x322e59682c300d6 0x2eb60a18bad0581 0x14b4297892b0fe9 0x323e0fc8b9c991b))) (q (q (w 0xbf417c83051285 0x22ce459851a9287 0x2942643c5b5190d 0x17b44e44c9186ba) (w 0x26412545ed9386 0x324e14282be9393 0x2f545d28ac30b59 0x322e22b8c8a9587)) (q (w 0xb825e1c8f91785 0x1b5c2c04c9584f6 0x2b0c1128ba4992f 0x319c11285249933) (w 0x2e9e5d385669937 0x2ea264ec62118b1 0xd2c230496592ca 0x1bb63768a86993f)))))) (q (q (q (q (q (w 0x1a7e259869f150d 0x13ca650c1431529 0x10bc2e34ca38636 0x1742652caa515de) (w 0x14bc2cd84ff0de2 0x329e16d82c08de3 0x1182654c4c31211 0x434084813f145e)) (q (w 0x1cd4399873d13aa 0x42422a89ba8213 0xc4c19c84a70e4e 0x242439e84850906) (w 0x128c39a89e10e66 0x121439a89d11952 0x1cf448489e10946 0x7bc59641098e66))) (q (q (w 0x5400581989377 0x2354093875a93ab 0x132442749e182ce 0x32ae1a88848945f) (w 0x32b63f181e30fe9 0x1e9a1e3c381078d 0x32be35287ab08d6 0x91a658c1870e05)) (q (w 0x32ce0038035040a 0x32d609681370e91 0x1e725e5c49f1795 0x4a43a9479d893e) (w 0x32e60088018996f 0x4400a800b0ced 0x1934158486990d2 0x8d431f83928c9b)))) (q (q (q (w 0x2d765ae85e88c7f 0xe5a519c4a71465 0x28ca65dc31b0122 0x2443bf4a338636) (w 0x32fe12982ea997b 0x662660c4dd033d 0x12a07cc0f90206 0x21ea058c3430162)) (q (w 0xe541c9831b06a2 0xb5c2388c6e9987 0x331604d8b0e98df 0x5c2663c1bf0491) (w 0x8542e84cc9821e 0x3336239866a9997 0x30ca56bcad70df9 0x30ce2b38563075a))) (q (q (w 0x12d259ccb3902e1 0x10cc33683ad052e 0x10cc3354ccf8862 0x109c25e4cd18862) (w 0x14c466844bd88c6 0x1bf42fd8561116e 0x19b2298c19f074e 0x14aa668c47708e6)) (q (w 0x10cc50d4cd386ba 0x333623b8ccc9437 0x8cc11a80230375 0xbac16485f88047) (w 0x3341ee4cd584a6 0x158c2e085d099af 0x17cc316802299b3 0x8c1fe88ac99b7))))) (q (q (q (q (w 0x1904218862d13ea 0xb242f4866d0be6 0x8e17581e319aa 0x112622483f5137d) (w 0x5ca4dfc1d916bd 0xdd429e4b5f8136 0x33560fd82468a7b 0x14624a8c09512a1)) (q (w 0x10cc5524cdd8d7a 0x1cb44fa4cdf8862 0x3344396c6010dd6 0x180434e8a1b0bf2) (w 0xb144df845e99c3 0x165c2908460937f 0x4cc2f5452187d6 0x33961d388b699c7))) (q (q (w 0x15ca29dc6230a75 0xd6c2944623878a 0x96c5bc4ce78a86 0x33ae0c2875899d3) (w 0x1a447a4ced8e26 0x2745cb88f499df 0xea43894cf1813e 0x33d647d860099e7)) (q (w 0x35c1238be919dd 0x2bae03a8aea99df 0x233432581670562 0x243467881728c97) (w 0x912466cb9511f6 0x14245e4424583b2 0xd241a18574921b 0x33de191891499e3)))) (q (q (q (w 0x281a594c0351651 0x33bc0b94cf98706 0x33be389809b18c2 0x2f9a67dc4c11211) (w 0x33f625f84c1087e 0x22d23d8c46b0f61 0x94c3e04cff88d6 0x340e1de8c2a9a03)) (q (w 0xf1452f8a570985 0x94c12888430e26 0x295e409883d049a 0x15cc4ac83850625) (w 0x338e0978ce29a0b 0x174a683c4330961 0x78c4d74d0988d2 0x342e0c1877a935f))) (q (q (w 0x343604580850be9 0xf14687c5410ae5 0x94c12888430e26 0xf142604d11849a) (w 0xe6421384c29a27 0x345e2038d049a2b 0x130425f8cf91501 0x49c3ac4cf9890e)) (q (w 0x346e6088acc9a33 0x23d268ec5b50fd1 0x347e0b68a13012e 0x1d62690cccd15f1) (w 0x347442286ed08f6 0x211c16688391212 0x99c2b94d238ffe 0x86c11285289a4b))))))) (q (q (q (q (q (q (w 0x2fce1de8bf29a4f 0xac415680cb04f1 0xc5c1d083909a53 0x19e633c866d06b2) (w 0x59c064807b01e5 0xa9c1558585142e 0x13242c24d2b8a32 0x59c0148ce29a5b)) (q (w 0x91c03a85f302d2 0x6d40ec81df1176 0x254c2968c3b0a32 0x1aec2f4861f0352) (w 0x227a697c4c91442 0x1ffc1268d3196a6 0xe6455a8c149a67 0x34cc6878bc912a6))) (q (q (w 0x20f42a085230696 0x146255ac8cb0cfe 0x160445a82a715ee 0x177c2f1859908c6) (w 0x34aa699c2c70b92 0x1b143078d330a5a 0x1c4c16485f9033e 0x20ec1268267113e)) (q (w 0x17a430f88430f42 0x1ffc51086d70d76 0x2c6e6058b1a8c1f 0x34bc30e8d2b837a) (w 0x2ad442084c90c1e 0x13444bd883f1772 0x20ec408877b0b72 0x24243ff87a1107a)))) (q (q (q (w 0x183e42187e91072 0x2ad63f4881318bd 0xc8c60a809b1679 0x2ad46878bc912a6) (w 0x20f42a089910a46 0x2ad63f484d10b72 0x13bc2e28389116d 0x30ec28b81b51176)) (q (w 0x288435d84c90a5a 0x20fc42086fb0d62 0x6a416f87c8967b 0x2cf44a985730646) (w 0x2ad43ac8c2f049a 0x183c2dc897b1772 0x1fa43ff8813107a 0x210c69188391212))) (q (q (w 0x2ad6163889e8c1f 0x23d259ec60111b9 0xeb44634c1581ee 0x1b2446e82c9015a) (w 0x20ec62fc601113e 0x34be28787ff0f42 0x20445488ccf19c9 0x1a7428787a11076)) (q (w 0x20fc69786010d92 0x172441c89090b72 0x166451d4ccf8fd2 0x14b461985df0862) (w 0x237405682c70762 0x180436484ff113e 0x204412c85309867 0x242427f87a11076))))) (q (q (q (q (w 0x204441f8c331072 0x20e448487a11076 0x1fa466788410b72 0x14c63e7860f1a46) (w 0x34743278c551321 0x348c2a08229035a 0x874194460f8a62 0x2644291806d03fe)) (q (w 0x8a43078d1d0c9e 0x7fe69185410a62 0x7fa1e1c3c31361 0x20fa0ffc7e90b72) (w 0x1ffc3d0883b18be 0x143c2e488391212 0x7fc42182531a46 0x16e43f441ff8a62))) (q (q (w 0x14fa0ffc1ff0c1f 0x227c16488f191e2 0xfc418b86649867 0xef418986c109da) (w 0xc8c389853f09fa 0x94412785710ae6 0x14b41b68c33049a 0x21142648bf50a3a)) (q (w 0x20ec40885591a3a 0x172440987a1107a 0x288435d883f03c6 0x1ffc48486fb0d62) (w 0xeb41d88022877b 0xef4421825311ba 0x204430086550dc2 0x20e448487a11076)))) (q (q (q (w 0x7fc30788410ffe 0x14fa011c5311a46 0x14742fc836d0d8a 0x13fc46141ff97ea) (w 0x190453d88d6877b 0x288435d851c8a63 0x6243ac460f8992 0x14ea011c8390046)) (q (w 0x1bb42e88375042a 0x1bac2da884512de 0x20ec2ac87c10c02 0x1ffc42382cd0f42) (w 0x28ea461c50f0fd2 0x21144b786ed1472 0x8c46188430b6a 0x1fa43ff8847059a))) (q (q (w 0x1ee452548c3907e 0x15fc29a83f5033e 0x1bb426485d1066e 0x1ac468e884512de) (w 0x1bec37586bb0dae 0x230c42086011442 0x1e8441d8811107e 0x16e43ff8847059a)) (q (w 0x28e445648c38fd2 0x196448c88a5150e 0xcbc2e34a398cae 0x1ee42248a4b89da) (w 0xfd406783370a6a 0x2d5c5b88a870ba2 0x1ae436a8919114a 0x195432b86590d5e)))))) (q (q (q (q (q (w 0x233448544498992 0x1abe3e788c30e6a 0x315c292821b1781 0x197c52b87da8d73) (w 0x1ae429685d10de6 0x8a43ff82cd0046 0x28e43ed46b98c9e 0x20fc35c884304a6)) (q (w 0x1ffc42382cd0046 0x34744b788450d5e 0x130a35cc7e90b72 0xf142608a5f1a0a) (w 0x934466c7130de7 0x1bc43ed8b631086 0x20ec40884c90892 0xb3440987a1107a))) (q (q (w 0x1bc62dc883e8893 0x25bc35c88410892 0x1abc4618d1d108a 0x1fa43ff8023108e) (w 0x1abe04888d48893 0x48c531809d1991 0x151c1e446b98fd2 0x2d4c17548c38a82)) (q (w 0x934171864a9473 0x4dc67a86551472 0xd8252bc7ff106e 0x15cc29188e30772) (w 0x96c67748e38a82 0x9344718a639086 0x1dec30086551472 0x13443ff802314ae)))) (q (q (q (w 0x192a471c7e90892 0x9343ff82e31a32 0x298c54b84be8c97 0x28e4126864b0ef6) (w 0x121c3ee86010caa 0x204c41e84d111c6 0x1ffc3f484490046 0x6d418f88ba8c97)) (q (w 0x9d42f982430bd6 0xabc0ec81e703be 0x34c41268b530562 0x20ec4088a211206) (w 0x1ae437888e38f42 0x1ffc4228a570ef6 0x1fa42da864b1082 0x1f4c09188e28d73))) (q (q (w 0x132451086bb0dae 0x1ae424385b9107e 0x16d4422864b1082 0x112401187e90ffe) (w 0x8c6888d308c97 0x1ffc32587cf0892 0x34c46868af88d73 0xacc2fe827511aa)) (q (w 0x1e8441d88111196 0xc4a378c13703c6 0x1bc44bc48e38a16 0x1ae442087ff0fd2) (w 0x1cd2378c64b0f9e 0x1ffc46b807515aa 0x23344214a578fd2 0x295c126825304a2))))) (q (q (q (q (w 0x1bc43bd85e90c82 0x204c41e86b91082 0x1ae632587cf0046 0x1772378cd111471) (w 0x14b458c845b117a 0x13243078bf50696 0x16e4510883f0d76 0x78c3f485b5108a)) (q (w 0x281437888410ffe 0x1f3c35c8837090e 0x112401187ff0c96 0x33e439a464b91f6) (w 0x204c41e864b0b6a 0x112622480230fd2 0x1ffc16686ed12f1 0x1932325c4630fd2))) (q (q (w 0x33f439a464d83c6 0x204c41e8ceb0e26 0x1bc622480230d73 0x1cd43898be711d9) (w 0x12143ac8313030a 0x1f3e409883d0906 0x192e423864b0de1 0x23b2466c0671a4d)) (q (w 0x1cd438989798782 0x1bc44838759030a 0x8c409883d0c96 0x1f3c47d464b8892) (w 0x1124011864b0d72 0x1da42cd876a8047 0x192e1e986ca8893 0xb8235ccab50581)))) (q (q (q (w 0x1bc616082c5043a 0x723e7c399016d 0x1d40da822f0492 0x194416c4a05849a) (w 0x194603f88ea85b3 0x19424e4c1f91391 0x10b4259465184a2 0x295e61c8abc9473)) (q (w 0x295c23d8c371579 0x10b44fa4a639472 0xea41d3871e956b 0xdde0948376957b) (w 0x2a225a9c24d113d 0x2443b94a8988d2 0x2d8e1d4871496af 0x27525e0c253113d))) (q (q (w 0x5224eac1b30022 0x3092619c0150022 0xf641f983690116 0x187c22784511666) (w 0x17a44fa86930662 0x4a42358a21116a 0x118c4cd8582984b 0x209c3db8c249337)) (q (w 0x209e442876510d6 0x22ea1bbc46b06ed 0x20c3904c558636 0x31de16e8c7698bf) (w 0x28e651c846b14ad 0x295e17582510e19 0xf7a285c50b0ae9 0x31521efc06d0a3e)))))))) (q (q (q (q (q (q (q (w 0xd742944cc9836a 0x2fde5fb878c999f 0x19b2675c66b15f1 0x1bb223cc47908ea) (w 0x4dc50b4cef85ae 0x12cc1d0847899eb 0x17f447c8a690dc6 0x29a6196807c8dc7)) (q (w 0x34163b38d0f0ec9 0x344626e84d90b8d 0x227c33582c9033d 0x17e423c4d198766) (w 0x348e09886629a3b 0x2a6a693c5fd1665 0x173e2e785d306e2 0x1a4c54dc36908a1))) (q (q (w 0x34be2338a21116a 0x34c600380090291 0x20dc3ac8c251089 0x34ce408883b0f42) (w 0x34d60088c7d194d 0x32e600580151971 0x1f8a69bc2910e99 0x15046814d39826e)) (q (w 0x182c0794d039a1e 0x34ee16587048c17 0x343457a80ed142d 0x62c3824af58116) (w 0xc6c5204d3d8312 0x350607b86729a7f 0x113a683c3a11a0d 0x5b26a1c451144a)))) (q (q (q (w 0x1542fa416d812e 0x351e0c5889e9a8b 0x4400580150d49 0x2244509869a9a93) (w 0x30be0c48c2e9a97 0x353621583a1116d 0x4400580150d35 0x21bc415862a9a9f)) (q (w 0x89c5d44d518f76 0x11a44284d538ae2 0xf3c3314d55910e 0xd3c1d081b71aaf) (w 0x129445d841706aa 0xc6c2168cbb16ee 0x1bec34686fd11fa 0x17dc697866c9ab3))) (q (q (w 0x214045816102c6 0x106462d841a82c7 0x168e28085a298b7 0x17dc23286db0cda) (w 0x3b44ec89f515ea 0x22c0428c5b02c2 0x1a3430086e1085a 0x57c54d46db8df6)) (q (w 0x1b6c23389f50962 0x1804510869d0d26 0x11ac50446db885a 0x29540ae844e9537) (w 0xd5c2294af587a6 0x86c4ea4357826a 0x28a443d4c5b83aa 0x357609381669ab7))))) (q (q (q (q (w 0x186e1a881290c35 0x30e26afcb7b0f11 0x358645b8c371446 0x358e40581e31105) (w 0x359640788d50f19 0x6826b3c17d141d 0x1c9a6b4c2f906ba 0x21c46a74d6b8306)) (q (w 0x35b618d887c9a9f 0x35be40586af10a5 0x35c625a83a90e05 0x313e1d48c4f1871) (w 0x1c9238cc7191971 0x256c4fa4cb19962 0xe9c4384cb98952 0x35c423487469ae7))) (q (q (w 0x211c4b785d29aeb 0x35e62a08c569aef 0x215a6bacd750e6d 0xea43904d659aca) (w 0x112445687629af7 0x203c0f188869afb 0x36060fe852a9aff 0x440d9800b18fd)) (q (w 0x293e52789ce98ff 0xa2a569cad317a9 0x14245d44d838522 0x361e1d387889b0b) (w 0xe9c25b8c2d0d39 0x1d4c0948800985b 0x9544608b789b13 0x220c6418b7084ab)))) (q (q (q (w 0x228c3ad48c19112 0x13243e94d8b941e 0x1d9c61288528fa7 0x20ac3dd886f1112) (w 0x363e29786f89b1b 0x30e26a4c7611a91 0x5ca6c8cc3708f6 0x36560498d93827e)) (q (w 0x2a8a54ec0931539 0x166c51d4d978216 0x2c601680b09b33 0xcd2660c18f1981) (w 0x128c5bb43358616 0x126e24d8d6696ef 0x1f621abc4a106ad 0x36463944a1861e))) (q (q (w 0x30461818c108fb3 0x286a639c4a31975 0x310c4a94a1b8932 0xca60d6832892a7) (w 0x2662550c4011541 0x4e460b49998322 0x31d606e8c74982f 0x14ea54cc4db1531)) (q (w 0x136c29e453b89b6 0x19460bf86508a7b 0x23c230dc1790c35 0x127466148f189b6) (w 0xdde24a83769977 0xb0a5bdc4a716f5 0x127c3674c8b9916 0x125e24b8a628d9f)))))) (q (q (q (q (q (w 0x7a24ec49d15e9 0x1254612401f8322 0x128618284a094c7 0x341a57ac30b1821) (w 0x127c5764c118932 0x30966218d1695db 0xdda24ac4951511 0x127c6a1437782fa)) (q (w 0x126624c8678893f 0xe4a33cc17d14c5 0x19c5b44a638752 0x42c08381989513) (w 0x2306460887c9987 0xfb4201830d0255 0x2b1c408412b9766 0x2f72683c2ef105e))) (q (q (w 0x2b240198a891986 0x5044dc817302e2 0x345e056885297bb 0x32bc47a89010d11) (w 0x4f409184a91246 0xc1c1c089ce9203 0x178c2ef840b0922 0x132433b43818362)) (q (w 0x12462ce862a8817 0x24542f08079184d 0x6d4151462b8362 0x2a260078a88984f) (w 0x144634986d70a21 0x350e2b3867b16ed 0x27c44cb8c010b59 0x297c22245ad890e)))) (q (q (q (w 0xd842944c018986 0xa3462382a29acf 0x21944ad86ec988f 0x5e45994d9b90c6) (w 0x1c8442a876900fe 0x118c67e4d9d8f16 0x36862dc8c689b3f 0x12145f38a070985)) (q (w 0x26f26d1ccfd0906 0x213a6d2c4bf087e 0x369e20d8a550636 0x26e26d4c39916ed) (w 0x14bc056414d829a 0x36b61d58b769b57 0x13626189c10099 0x24924e0c22718cd))) (q (q (w 0xa0c0cd4daf837a 0x1ffc21688029b63 0x7e44a18b9c8fff 0x2ace0028ab29287) (w 0x221c4408c451175 0x25964b289529b67 0x17542e8847b0891 0x33c6678804a8893)) (q (w 0x36ce4468db3108d 0x203c4018a230ea5 0x219421688469b6b 0x2ff65fe89649b6f) (w 0x26626dcc4c9110d 0x13a45ae405d80ba 0x1ed655287b49333 0x1e326ddc127055d))))) (q (q (q (q (w 0x3576407876b1aba 0x213a632c47118c9 0x132469f4d179a2e 0x210c21688609a7f) (w 0x300e60181729b7b 0x202c4038d991019 0x25466a4dbf901e 0x37060cc8c6699ab)) (q (w 0x259a6e1c3a716ed 0x7440e54dc5827a 0x371e1638bc083a3 0x1d1c39f8d990e89) (w 0x36662548bff0e86 0xa0c0838c170545 0x37260c58bcc982f 0x36662dd85b51b31))) (q (q (w 0x1a6a5e1cbc30cb9 0x5d26e5cc171252 0x305c6e4c0fd1b92 0xb1c5e182ea9b9b) (w 0x18043708d7c9787 0x227a6e7cce50312 0x33446668a6f15f2 0x6243b34dd193ea)) (q (w 0x171c2808dd11ba7 0x21f464186010dc2 0x1eec415886f1116 0x1d9a6eac01d1b9e) (w 0x37343c44dd79446 0x373c4458dd70306 0x36f26e6cd991baa 0x2a943844dcf8b76)))) (q (q (q (w 0x204441f896f09fe 0x12a42dd8db70f42 0x373c2198431085a 0x37362da84a91b9a) (w 0xac43c481231755 0x16ec0114dd58306 0x17426ecc42d1baf 0xb343e0859b0abe)) (q (w 0x227a6edc88110fe 0x19b40cf8a910592 0x225c51d83fd0cd6 0x34446ed84ff112a) (w 0x1bac35883ad0762 0x1bec45b89f50dc2 0x6246be4ddb8c02 0x36fc3008ddb0dc2))) (q (q (w 0x375444f4d7d9b9a 0x17443dc8215041e 0x17fc23b84730b8e 0x17a437686e10dd6) (w 0x21f441587bb0c02 0x222c16688891906 0x11a42bd8d089bab 0x36fc6be8dd48af7)) (q (w 0x37346ec8d991b9a 0x2b5e27f8ad69a13 0x34d2684c5b51a11 0x148a6bec2c305ba) (w 0x34d26cccb190bb6 0x1cd269acd7d03e6 0x14b42f24d7d985a 0x16ec6be45e5815e))))))) (q (q (q (q (q (q (w 0x213c33c887e9afb 0x208c43387850ec6 0x10b45fc46798f66 0x6243924bf99afa) (w 0x2ba5fccbf91afb 0x1b2423582d9042e 0x1df430089f5113e 0xb6612987810eda)) (q (w 0x7f40f9827b1585 0x2ba0f9c2c30582 0x22942fd88ad117e 0x22a432c865b08c6) (w 0x7ca32dc2c705d6 0x74129889f058e 0x1a9245fcd090b6a 0x2d0c162437786ee))) (q (q (w 0x1e9c4dc81991b7f 0x3ac07b867306ee 0xec40b182349b9b 0x22dc32080ed07fa) (w 0x17a41bb8a3b13ea 0x19bc0c686530f4e 0xb040ec82831812 0x172416c865b0586)) (q (w 0x58e00e8253054a 0x58c33b82830d71 0x6620b1c01d04a6 0xb6616182c10506) (w 0x22fc0b189b91786 0x741298d091756 0x118c2f2416397f2 0x28ec4fa86c90b32)))) (q (q (q (w 0x371c1bbc01d0c02 0x4f40a285b50cf2 0x17960b18d09003a 0x1ae609c85bb1201) (w 0x1ae433c865b06ed 0xdde00e82530b6a 0xddc0a18c2d1811 0x58e68481630bca)) (q (w 0x1c021bbc1051829 0xbac32a82a31156 0xb6416282c703b2 0xddc60480170506) (w 0x2fe400e8253117e 0x1dea2f2c163085a 0x16d42dd865b9a66 0x1ae600e813d028a))) (q (q (w 0x16ec0a181390cb5 0x179435c85b51812 0x58e00e8163085a 0x6245fc8bab0e91) (w 0x1d222f2c1630306 0x3f46a046b9827a 0x22ae09c86a48e03 0x60c2f286b90e92)) (q (w 0x1d0c0b1c1630312 0x3ac07e8d5e8bcb 0xb1c6a346b9803a 0x284c6a5871f03e6) (w 0x16d46848163001e 0x22fe0488d5883e7 0x210c5b4835d1106 0x3c437882b0f76))))) (q (q (q (q (w 0x1e246c685bb1112 0x179435c85b503e6 0x7ce0b1887d003a 0x269a2f2c63b05d5) (w 0xd2c052831b0f9e 0x1cc2f289c51b32 0x24843c48d8d13de 0x13440da8a1f03a2)) (q (w 0x1d0c07b82a30b6a 0x36f416382dd03b2 0xb6434b82c51086 0x1a6c00b82830b76) (w 0x342400e84a903e6 0x3632052c16310fa 0x5140e8c7890b6a 0x7420f9c01d027a))) (q (q (w 0x7cc34d81430272 0x374c0b1801d014a 0x94c59e40a582c6 0x5c20b1c01d074e) (w 0x74639586730e02 0x2b5a0f9c0fd0e49 0x740c4876304a6 0x23244fa416382c6)) (q (w 0x10b447987428bcb 0x1ae620c80228c77 0xf2c0bb88e101d6 0x118c22f845d00ce) (w 0x1a3c31d89f50bca 0x8b4377463b9196 0x1d9c0b382cb185e 0x18ec3c48b830e03)))) (q (q (q (w 0x202c00e88cb0bfa 0x30ba31dc163014a 0x1d9c218843319d6 0x21bc41587bb0bca) (w 0x1f3e09188531a5e 0x724d3cd6f0f11 0x1e223e7c80b0f9e 0x17f43e7813f0e02)) (q (w 0x48c405801d1196 0x18ee05281630c76 0x269a380cdd913e9 0x1f3e46585fd1592) (w 0xd2c1f48c730045 0x27d4231845f08ba 0x1e246ec88cb0cfe 0x1f3e34d87cf1592))) (q (q (w 0x1e224d3c13b1191 0x27d42fe89a71846 0x1f3c6ec81231196 0x29400e863b0d36) (w 0x58c6e9816310fa 0x1d6423586d0814b 0x2a4423c4163906e 0x1e84408883b0da2)) (q (w 0x10b421985bb0eb2 0x227c300869d19ca 0x18ee0fb82c3058e 0x17e444f82170159) (w 0x28ec1fe866d1522 0x1b2427f8895112e 0x1b8468886fb0d62 0x376467247cf8c02)))))) (q (q (q (q (q (w 0x334a31dc63b1523 0x18ec0524ad783f6 0xeb41d887ce8c77 0x58a1d6c8b713ea) (w 0x1a741d6842d0b76 0x1ec442741638c02 0x2a440a281630ec6 0x31c400a41638c76)) (q (w 0xb641bb8ca705ba 0x204c39a883d0506 0x10b42dd863b91ea 0xec468e47b1875a) (w 0x227c45b89f504b2 0x1f3c2168c528f9f 0x5c16c82c70ec6 0x1ecc41188670cee))) (q (q (w 0x2946848a910f62 0xa0c16247b182c6 0x10b460447cf83f2 0x3ca59ec677075a) (w 0x285c3d180210c12 0x1d643bd8d2f1666 0x232c2fe88371076 0x10c421985bb01e7)) (q (w 0x1ac444a83ad085a 0x20fa1d6c4ff0df6 0x1d8c23585bb156a 0x50c09c83ad109e) (w 0x58c59e80bf0246 0x1d220b1ca910f62 0x7421d6c1890306 0x24741d647b18306)))) (q (q (q (w 0x2cf60c187849523 0xeb23d8ca910f61 0x58c05287b11592 0x3c6e48d7c8f63) (w 0x37243954a91875a 0x25d408b4bc3814a 0x26c65889758236 0x34c1518175037a)) (q (w 0x2a445e180dd01ae 0xeb405281630f62 0x36f4154416382c6 0x238434780eb1086) (w 0x12a404e88cb02ee 0x373c45b42a990fa 0x41c0bb809b157a 0x29425482a90d36))) (q (q (w 0x36f44fa42a982c6 0x2ac0ab47b18952 0x18046178cff0c22 0x3f4630871f0596) (w 0x1d9c42988c90e86 0x48c09e813f1016 0x4e44d387008157 0x29415480ab0d36)) (q (w 0x93460540ab82c6 0x34d416381bd113e 0x19b2154c1f70586 0x8407685f71a9a) (w 0x2a60548d188c23 0x1e8c01080c70bd5 0x126c23a816714b2 0x1eec3b38b830596))))) (q (q (q (q (w 0x17f43c4886f1056 0xdbc50d880b1196 0x1a7402889f5116e 0x12a41548dcf0c02) (w 0x36f46e6449b90e2 0x6f42dd87430546 0xa0c16d82dd1a9e 0x29468484a905b2)) (q (w 0x1c060b1869b002e 0xf2c1f48a3d1085 0x27d423185e508ba 0x1a6c6ec88cb0d1e) (w 0x294684849b0e02 0x2960b180ab10fa 0x51446485bb0f61 0x25a224dc0a502c6))) (q (q (w 0x296437780c70412 0x843b382cb185e 0x232c50b85fd02ce 0x1eec028849b1016) (w 0x2ac3c4886f1056 0x126e052812302c6 0x35122f2c1430bc9 0x59c380c19f0042)) (q (w 0x30bc37785fd0412 0x1d9c16588cb142e 0x2fc6e785e51016 0x1eec254849b0d36) (w 0x2ac3c4886f1056 0x374c052812302c6 0x347c67940a582c6 0x27d42168bff01fa)))) (q (q (q (w 0x2ae00784a9116a 0x1da40b1c42d0dfd 0x126e23587630eb2 0x232c3478a351b4d) (w 0x126c41b8855085a 0x1e2a055c5b50156 0x1e143be877b02c6 0x2ae2dd85b50156)) (q (w 0x34443a588bf0ed1 0x1a3c452846b1a0e 0x19e4413842d13ea 0x56c32d88cb0df6) (w 0xb0c5c28c9482c7 0x17960fe8991058a 0xaa20b1c1630039 0x19e623589b70ec2))) (q (q (w 0x1d6410c82a91b6d 0x1e84408883d1076 0x19e44fa842d0866 0x17940b184a90c02) (w 0x16120b1c5b50c9e 0x19b42fb8193032a 0x2b1c07780ed0632 0x2b2a10cc3d314aa)) (q (w 0x1be42c083d906e2 0x28846db896f0a22 0x20ec40886fb0db2 0x58c0524319908a) (w 0x22fc00e41638156 0x214451188570552 0x193c05285e50eb6 0x21343d2884b102a)))))))))) (q (q (q (q (q (w 0x2ac2da8855109e 0x2ae0b18837085a 0x2da0b1c095161d 0x16ec05542a9808a) (w 0x1d6c4ad8cee8157 0x132418c451190ae 0x10c4219883f1082 0x256c4fa88b5085a)) (q (w 0x2ad447a45e58952 0x211233cc4a9195e 0x256c2f289f5085a 0x12a433c82830d2e) (w 0xcb45654679854a 0x105c05f87b18b0a 0x220448284c907a6 0x119c6aa8847111a))) (q (q (w 0x27646838d1108ca 0x232c34789f5116e 0x209e37d86d9114a 0x11a426483191169) (w 0x36dc41f88451082 0x209c21684310866 0xf4c69643198952 0x2ac2dd8678904f)) (q (w 0xcb4675889e8cf3 0xf4c20b88bf858e 0x211c44687c305b2 0x34442328467106a) (w 0x27d445b89d91a0e 0x1bec45288cb0d1e 0x11a42e788b491c3 0x204441d896f134f)))) (q (q (q (w 0x10b421884331b6e 0x1bac00e84a911c2 0x93468248e18c02 0x22dc2358399113e) (w 0x248432d4a3593ea 0xb1c51a842d17fe 0x148c17c819905b2 0x143c47089910a82)) (q (w 0x193c05285590cf2 0x12a405585bb003a 0x14ac17c819a8cb7 0x19e63e781f9058a) (w 0x23863b486ff0ec5 0x28d64fa846b0eb2 0x28d431dc42d0c75 0x196c33c82a50632))) (q (q (w 0x16d42dd80ab0c9e 0x171c2808dd08cb7 0x28d637d88a50b36 0x215c34b8541149d) (w 0x22dc2318399146a 0x16ec41b842d13ea 0x212c40a80a50fa2 0x213c141884d0f4a)) (q (w 0x196c42a80ab0f4e 0x16042808aca8fa3 0x28f62cd84730b8e 0x1cdc0de80f70545) (w 0x215c5dc8ca7002a 0xa944fa8337147a 0x2fc426884b102a 0x1b6445284c90506))))) (q (q (q (q (w 0x213c51086bb0df6 0x10b42dd8836947b 0x1f4433c8851147a 0x1e9c052864f10aa) (w 0x2ae2da865b0156 0x1a3c4468c45158d 0x1abc5d587848cb7 0x1abe51488070e7e)) (q (w 0x2eac3c586db11a9 0x21fc40687bf0e8a 0x1a3c68385fd0d5e 0x1bec4528d111196) (w 0x2ac00e8023085a 0x85c22586ee8d5f 0x13245fa851d11e2 0x22346aa87c31102))) (q (q (w 0x288435d880f1afe 0x1b6e4fa846713b2 0x27f2357c5bb0d5d 0x10643df8321065a) (w 0x295443f8a550836 0x1f46514878a8643 0x1efc514c61111a9 0x1a3c2fe8219101a)) (q (w 0x119437d86d91196 0x1443e889f508ce 0x201a3e8c8cb0d1e 0x1f443c287b31452) (w 0x344419080eb124e 0x229423284671a0e 0x27d445b85fd0d1e 0x10b402888cb0df6)))) (q (q (w 0x1abc05585bb0046 0x64c15987968643 0x16d419042b38322 0x1f4651383128643) (w 0xe644c98a0111c9 0x27d445b88a508c6 0x1ec45634a018df6 0x1b64465868f07a6)) (q (w 0x182407847b18df6 0x2b1c014832d0f46 0x289e6838d1114aa 0x10b446589d90cb5) (w 0x264410e83288cb7 0xb342bd4a299af2 0x57b8b36 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,11677712430),(15,45195780318025012126042923592916803598),(17,14362820694),(18,827042477460491792596444201032),(30,123159598211216),(38,68009751991583457846370444),(46,3689686616602887684139),(60,1139543762806735053),(62,6937420966373282454330931436748870),(82,8855473083909187313758),(84,1115169305105029354649336339955677418265649167),(85,4665494007221046892250631831797792),(86,1657386792527913008),(87,1657386792527913007),(88,114910240563337),(104,972894079825420424),(121,2431072534600142788994483032414451372350717970),(124,7932973744041330139274),(132,14832304223),(135,824246153117778006),(140,7969898747490334834823),(149,73148646149317537614151818),(163,102265185853575),(165,119859250970779),(166,120409610993822),(177,1085463728873414795),(182,716157013214765191),(183,87421510402063),(192,436897544447148049),(198,80273610948643),(203,873790146729820294),(204,873792345753075846),(205,873796743799586950),(206,124804368777350),(207,222108060057634),(208,873791246241448070),(209,873793445264703622),(210,873797843311214726),(217,107214464712872),(220,161631296610310),(221,161635054706694),(229,1035923583082487942),(230,1035927981128999046),(232,6752201965593921896478),(244,10994520702001000833034),(245,10994736874783114616842),(246,10994736881380184383498),(249,100615985487900),(255,492749472607348386295151917373951203164194),(256,1053944579064430763),(257,1053937981860438154),(258,1053944578930204810),(259,1053944579064422538),(268,33801038947253083342561130401299748573454094557194),(290,792729752825872427),(298,508963938806128657),(308,8892141388778314014750),(312,1080963428250878096),(315,168229171781650),(316,513465336524537874),(324,1089971177462849682),(325,1089973376486105234),(330,916177787583101432530488442964),(331,500916249433730844048614312445708524388418),(340,62870636635067122243977356),(345,102260889903130),(364,58639839069354975732777094),(376,247615514018863101733507317766),(379,126457260597382),(384,14794739153262386675778),(396,23021349496673258332080553716020301215906568552480),(400,38219726897242530561439605494091833376),(401,132506990485680),(402,126458200129735),(403,117661167575174),(404,1139543762806472877),(410,9298244509318174744777),(411,1630361895557636173),(415,1139543212648243401),(416,1504253958830006342),(418,1085497267132694729),(422,247615514129579596624601300998),(427,12765628834200420605963),(428,12175328519691929477130),(431,128657491853515),(432,119860459298954),(433,128656552321162),(434,128657491845258),(441,25942769225122153660684405521167819130019365756954),(443,6752197464743073595478),(448,626470506366933354371870064821),(470,10603995169),(478,508963389050585136),(481,1085497268072161425),(483,1008927826593251472),(493,12470404365078758055954),(494,282280555275775397087943393298),(495,15906463915),(497,626471110534645705914879328410),(502,1089988771796639890),(503,133055739748507),(509,648596970684858415),(511,120410617782426),(517,69518621698681124309262435),(519,12619077197077225750535),(539,8412692696941886718105),(545,123159866687693),(548,114857251112342757760049212),(572,123314123386407213708361757),(576,2515266406971510306941989988876316),(580,1139531116543705242),(584,289712729499784032815606497314),(586,563013731606028348),(587,12987642814168969175072),(588,555396320233986056471815510634630354583562),(589,8929260077243972690011),(590,7018560508610361091499881717309471),(591,7017998479299053705291418459914246),(592,8892389116998885998797),(594,12618090908207934595091),(606,123709017530457),(613,194620672491619),(615,15705358563),(616,1859767),(617,16242262243),(642,113652309221987349571502152),(645,1085481872895901865),(646,128108541313192),(648,9298167939320630722650),(656,604188190085763263703031169171),(664,130872086713497819736834095),(669,4132561623149539852322),(670,307042076882487431396084695084),(671,13429788193594314162220),(679,1139531665762648237),(680,1135039063399416012),(681,1080994218401956012),(682,1135037413930541228),(683,1135039063399170220),(701,309519770017750728011864825888),(702,7708172398800109287982643586490397),(720,37783248910037095853604898),(721,931043344219136124505633226825),(722,1139544312226996437),(725,599231896087867832412541731028),(726,626470808745939689869910900880),(727,16443482301),(743,517249969260297448407461202620828797698114),(748,8892357587952331268290),(754,2810223327230622354990301118570772199448723488),(756,3539038),(757,14351864145614343323654),(758,37783101309053563100954672),(759,14499438098204019736582),(760,14647012050793696149510),(761,213311967035426),(762,14942159955973048975366),(763,15089733908562725388294),(764,224856839127074),(765,3481969),(766,3514655),(767,3547451),(768,3383390),(769,1139543212648267957),(770,3514641),(772,3186967),(773,1765458334472880134),(775,4243233078744483184682),(776,9135466947420898994633011450401913398487471480842),(777,3514653),(778,3547421),(779,3383583),(781,4169446095848346984465),(782,963869287847886934),(783,3547423),(784,216060746104866),(785,1085497267669303441),(786,220458792615970),(787,14499591248083033849922),(788,3187043),(789,626470808782806145974608036021),(790,3186983),(792,309520072249205632218914324512),(793,3186987),(796,3350827),(797,42041176265398035444087271106410192985),(798,3481903),(799,28412708573288342992797710),(800,3547439),(802,3186995),(804,3350835),(805,13651153627726515724338),(806,32340979549718945017839630),(807,16242229475),(808,3468258127675641741329),(809,80273610948675),(813,623994928297857518367631138848),(815,3547457),(816,3187015),(817,2028448957264014187361744988487686),(818,14647165200672710262850),(819,3318091),(820,3318099),(821,14942313105852063088706),(822,15052993570294320398402),(823,80273610948709),(824,1094504467595583690),(825,711649014735487006),(827,1035908187906162790),(828,581900129672843494267743715462),(829,3023183),(830,58829979648014),(831,3514703),(834,3187027),(836,1089951383434608754),(837,1058466873409224843),(838,3449175),(839,3514711),(840,3121499),(841,3416411),(842,3514715),(843,76473192009122789901680778),(844,1103515515208163498),(845,1080944184179867760),(847,309519770017750728561620647968),(848,35062686128492424460894240),(849,279805884528897659534250999840),(850,80273610948636),(852,1053922586415644778),(855,329431550906365681208290559994802880602144),(856,3449191),(857,132506990739537),(858,213858098929670),(860,103371053621235555769139222),(861,3416427),(862,3481963),(867,125903880405126),(869,1666400589322010674),(870,73146911988722182323912850),(871,50032745693198),(872,1585329197751697440),(874,3383667),(875,3416435),(876,3449203),(877,23021349496673258332011221214437419851519724216352),(879,14942313108601580388418),(881,4783645974150383252543388621231462175891234830),(882,3357699279667662995487),(883,12322906983029065572432),(884,623994626214575619725585899720),(886,563013181648896060),(887,423371354281426970),(888,1135009922515615898),(889,8892357587951123038353),(890,8929066404872709161106),(891,94018915745931),(892,563013732344250460),(893,3440734),(894,3473502),(895,517970588104065111),(896,247607956756606848324866293775),(900,4612208498113818460254),(901,8929215044004330766538),(908,810742502202146832),(917,83572682735750),(918,4612122919274463854624),(934,1026919683100868776),(935,73148646153823890047664332),(951,15101198429),(952,9298240006267967611082),(967,32040223775792190040850442),(968,8929282601297611768013),(970,100065357152390),(972,837749804301860922),(974,1558304301049856026),(975,2842718),(977,14315123807345938333762),(979,981864992377716826),(981,1008886590141939808),(983,58830046847058),(984,10505658188982099363621589636663612431569303060498),(986,4237642504136466491769223306672095225784582178),(988,31738103172507354574192674),(990,7896026202252887867535),(992,563001634427633696),(994,1135006073687965820),(996,76473265980763713637466300),(997,7707625168553300273467448931876898),(998,175933739204640),(999,8670811988390866796691),(1000,626470506145563411690359947458),(1001,7505387898412236316570225952514151),(1002,28723388447),(1003,1026942225639678146),(1004,103366643605651),(1005,1441220604195110944),(1006,1139539913509396685),(1008,1085481871217631337),(1023,1008923976758140986),(1040,1053937981860438171),(1043,111829881547431942942285874),(1076,1035926881885814886),(1084,9298248983227028275317),(1095,13429788191944845393964),(1096,131953073455153),(1097,12322934004627232448586),(1098,196819561537603),(1099,196819561537571),(1100,1139539913106481325),(1101,2629919),(1102,1035951067181686880),(1103,51681073430560),(1104,157783945510944),(1105,10551947470165694996502),(1106,3449209),(1107,8264979067335235330075),(1108,29319919527920163138961440),(1109,6899798441129537486876),(1110,1693417239149863000),(1111,8633918497494601515146),(1112,8929070911221921120426),(1113,109415904228889360551731242),(1114,436900847076114464),(1115,436900846807679008),(1116,3481959),(1117,4243233078744483151910),(1118,1103514963975757970),(1119,257270086648931290980131536631200166985760),(1120,916151800327122249307646722098),(1121,9335119983615363580048),(1122,1058448728514674830),(1123,37480722275698114281439266),(1124,1080983764853334109),(1125,3506270),(1126,1058443230822129803),(1127,131948912025659),(1128,8670739917045080899614),(1129,15839617219),(1130,10551947470165694996494),(1131,11142315338119512449038),(1132,123155906691105),(1133,1657386791252656176),(1134,124523528821368309623947296),(1135,8965991420966902775942),(1136,8929260009623403552796),(1137,72846377841457033391915177),(1138,1139543212648366288),(1139,68007907218073251628695581),(1140,1139543212648317130),(1141,28411970586423007132172302),(1142,123709018415257),(1143,1053958323832209555),(1144,4575296993366718644258),(1145,87421510426710),(1146,963850593868234838),(1147,6715330995444975190062),(1148,3514721),(1149,14631485535),(1150,3481935),(1151,132506252411081),(1152,329429556983252264406753929627447356751904),(1153,3416379),(1154,1134987379708313724),(1155,9335079445721964413122),(1156,1835103),(1157,14362591327),(1158,9335137998015349260457),(1159,14765744323),(1160,16980418780),(1161,73148646126798443791212718),(1162,9335079443522806939842),(1163,123159665098841),(1164,3416445),(1165,16980418748),(1166,96217939001483),(1167,87421510426771),(1168,102815008759955),(1169,842260551895662682),(1170,1058448728581857446),(1171,788217356300238987),(1172,842269348257251467),(1173,1062978718233223343),(1174,120410952949907),(1175,3383631),(1176,2892111),(1177,8302030243598127038576),(1178,121508115734677),(1179,121508719665298),(1180,8929260079443331440723),(1181,16911933499),(1182,563001633689305117),(1183,126456320278589),(1184,133053390143549),(1185,76171182131326297667141807),(1186,1612350795918393382),(1187,8633787858466026315806),(1188,8929278060856559296542),(1189,8634085096041432768608),(1190,14228545685),(1191,1008926169741123611),(1192,842269899086766219),(1193,1085497268004847784),(1194,1035930179480633371),(1195,423355959239426062),(1196,132505715417264),(1197,138553499271261),(1198,11585037196439035699226),(1199,94905289007684416478355482),(1200,118761685803158),(1201,8929287095548503801968),(1202,76171219020333934464827560),(1203,87421510361227),(1204,30225580658760535538483206),(1205,32342455320769489149247494),(1206,6899798441129872670736),(1207,1135040161366581334),(1208,11142315338119445266446),(1209,15034146912),(1210,6198795141982702403718),(1211,1134993975368638494),(1212,123708548259985),(1213,933974),(1214,1761394),(1215,2213825487468602064910),(1216,100616455241779),(1217,8265127720761850642528),(1218,8633913992245169733770),(1219,8486322025257252348046),(1220,990912328639144095),(1221,129207784136843),(1222,8892393616199057277072),(1223,129207784038539),(1224,1139543212648317098),(1225,1139544862318485724),(1226,116009148301459),(1227,134706416525492),(1228,31738103240071243381465130),(1229,111834973213594453799485490),(1230,990912328639144083),(1231,139104060407989),(1232,130303873360014),(1233,103915594293390),(1234,96218677321870),(1235,34712057841093482064723331943483897794360651563040),(1236,8633913992245169840270),(1237,1058442130840871051),(1238,139102986403949),(1239,3948026603128125538351),(1240,1085497268072218825),(1241,986391134678106271),(1242,118210050646163),(1243,138553095626845),(1244,14698438810),(1245,846779546028318867),(1246,8892357587952868163778),(1247,896335087443210298913547182178),(1248,76171182140359338062487722),(1249,14020088508102268911676),(1250,131951059410991),(1251,102816283836459),(1252,8670811983992216232071),(1253,68917073748282960992985282),(1254,8412710712439907877058),(1255,8892393619499203035336),(1256,8412728726839155589314),(1257,103916332548273),(1258,1026919682631098536),(1259,8412728729038447247554),(1260,563003285842886688),(1261,1914089222441615402),(1262,1914056233065988110),(1263,14631223391),(1264,86446239306232926069579790),(1265,15101264077),(1266,123709421101208),(1267,10671513742),(1268,1094477526070542490),(1269,15101296841),(1270,139104060383445),(1271,1139539913039519898),(1272,1139544861244612796),(1273,123709823754385),(1274,436900847076180000),(1275,423388948615282714),(1276,8892357587952868188354),(1277,563003285842837578),(1278,2028466291749516060052333485178886),(1279,8634067138824709439682),(1280,76473450479668068359012384),(1281,138550679412795),(1282,51680335159311),(1283,8412728726838417309849),(1284,12765628834750780399645),(1285,76171219020335037466517712),(1286,134702725243050),(1287,86441664356061815668711446),(1288,522480785271013458),(1289,716157013214765195),(1290,626470506330048875623198916802),(1291,423355959239458838),(1292,1657386792527921249),(1293,193520556646432),(1294,995348850271780896),(1295,1035925232752582790),(1296,3407966),(1297,4612122919274195189789),(1298,284756435538809090376894529542),(1299,34349102234134057675401911415474251966082929901586),(1300,76473487400253688703828142),(1301,1855551773738893372),(1302,15101263953),(1303,8486484121854260568154),(1304,139104597278893),(1305,31133049921829493402714126),(1306,170160293202244446401258935557591472029728),(1307,15101296721),(1308,106390785225281442734071840),(1309,522479686094930008),(1311,130307229155533),(1312,1612350795918622790),(1313,129758143275051),(1314,1058469622188753101),(1315,10671472663),(1316,12765561280205473407007),(1317,113652235435006656753975369),(1318,120410079993883),(1320,986403780672577675),(1321,1139540463198101692),(1322,12618090910408166268950),(1323,11806735941475158581280),(1324,423371354281492506),(1325,1139544312227045589),(1326,8670987639222433071242),(1327,15101239504),(1328,76473561164708137047490754),(1329,12322861942083848118286),(1330,1288047087694594065),(1331,33853612518726032263757840),(1332,56831352556529929865878990329846833225),(1333,9335151511563212128465),(1334,626470808561485763231843156162),(1335,1842040973782655010),(1336,4612194984016132948048),(1337,12765709907790410276893),(1338,2028466291749516060051783729364998),(1339,1657386792527462417),(1340,119859250946183),(1341,10671538191),(1342,120960977158227),(1343,990912328639324365),(1344,1139543762471190745),(1345,12322888963682014994439),(1346,9335137998014879834326),(1347,1711436585595797564),(1348,73148092724462484783751307),(1349,1008927827197264073),(1350,37783211930970660580843549),(1351,132505111232621),(1353,1026942225639629000),(1354,7158129430352400441490),(1355,76473450479740094625972418),(1356,277331515939597768003812868140),(1357,12765628837499559469085),(1358,111611101716619),(1359,33853797224887238302990370),(1360,1080987619922960528),(1361,87421241925767),(1362,37783101318056363772362786),(1363,1094477525197996179),(1364,1612345848116297815),(1365,12765709898993713274909),(1366,96768768688143),(1367,1139543762471190740),(1368,8117553796212002873523),(1369,19949416075656205592248326),(1371,1062978719844114637),(1372,7383693401798483610300883088785451),(1373,13355960682703672369243),(1374,131951059804241),(1375,13208332681419164295238),(1376,226507180802136),(1377,76473487395749536770457772),(1378,87421443252359),(1379,12618090910408166268998),(1380,100615985512595),(1382,9335079445721628868802),(1383,139103322202320),(1384,139103322202328),(1385,9335151511563211866289),(1386,100615985504398),(1387,1058470171944280203),(1388,104575551798932480008347677),(1389,819739804106498077),(1390,138550679707741),(1391,100062068449371),(1392,846779546028163211),(1393,1058448728716075162),(1394,873792346357121158),(1395,138550679412765),(1396,14020088505352482938909),(1397,96768767647759),(1398,1558304301117038618),(1399,37783101318067909449760802),(1400,1058448728715903115),(1401,1747451634289860642),(1402,132506252288153),(1403,13429788193594314203180),(1404,1819509228327788578),(1405,986403780672577695),(1406,851283146058317978),(1407,102816485294234),(1408,100067639132328),(1409,16912924733),(1410,1013431425952038973),(1411,1666400589322141778),(1412,6715330993792620306478),(1413,1049465718582927530),(1414,792729753027223687),(1415,1085463728873414798),(1416,1058449279075868826),(1417,128108541313191),(1418,1085463729074946190),(1419,1139544860908757171),(1420,120960977551507),(1421,8633913992795529773222),(1422,1085463728604979342),(1423,66196437098682903925309578),(1424,1630361895557619754),(1425,842273196547989638),(1426,1058470171877130378),(1427,1094478076094660755),(1428,1049465169229701263),(1429,1040428282691272873),(1430,103366643761299),(1431,1085497266528559277),(1432,12214747238),(1433,10551947455322220896270),(1434,76472970792326687394119834),(1435,1103514961828012178),(1436,873801694353547418),(1437,1085497268004839597),(1438,1035914782559707169),(1439,1950085030084952078),(1440,138551150141612),(1441,873796744135131270),(1442,14020088509751536091181),(1443,247607957383796146830655438854),(1444,8929066404873044705419),(1445,70729023460506175280332935),(1446,7158124910807975280774),(1447,1441184319573041169),(1448,1135039063399309484),(1449,97313087782944),(1450,255045873673460613462607675402),(1451,100066161713167),(1452,129206173646957),(1453,1878064824006098994),(1454,423364756406353958),(1455,96217939001489),(1456,76171182131347188388020378),(1457,981863890114265169),(1458,87421443301514),(1459,1657439569421631536),(1460,599229175598864247485581377675),(1461,963870386017198219),(1462,1089992620221554834),(1463,87421241958547),(1464,13651113095330943262770),(1465,129207784546474),(1466,86871082655759),(1467,1504258906229702670),(1468,1657386792259026961),(1469,25840670990358),(1470,1008885488952279121),(1471,123153691705405),(1472,1058469622188712090),(1473,1080966175754420251),(1474,1085496717980573866),(1475,1504264404458881038),(1476,827016490277817630130642173966),(1477,563001634427650090),(1478,163425616307353245215308726278),(1479,1062978719843836079),(1480,8412526042313250930856),(1481,96217938968711),(1482,96217938993287),(1483,120407194804371),(1484,711653962940539014),(1485,846779545692659851),(1486,7158183480145401471146),(1487,1035914781552861214),(1488,810742502202261534),(1489,1139543762403811501),(1490,1139543762470928564),(1491,111227005224253652019314718),(1492,9298244509318241452204),(1493,100615985512601),(1494,986399381686542483),(1495,8670996655217579475082),(1496,76473487157030168680571050),(1497,1053962723422060682),(1498,8634062613231090950282),(1499,6862977020473640075402),(1500,1139543212312354989),(1501,1139539913509036205),(1502,842269349196808334),(1503,8264857502583775559738),(1504,508958438966288416),(1506,72846193360509896266252482),(1507,72846340947976033335263408),(1508,1139543212648366256),(1509,1504261105521393734),(1510,788217355763310608),(1511,8634062633022300250250),(1512,986391685037899935),(1513,1135040156668960784),(1514,9335151511563211866284),(1515,1135030815786991828),(1516,1035927977571737699),(1517,1139513522210095274),(1518,8929210537654112149663),(1519,8670987648018593210506),(1520,138553566380233),(1521,8633787863964255625246),(1522,463043982848657011876903919646),(1523,8412728724089973784721),(1524,96768768532615),(1525,8892141388779454971934),(1526,481936843349909530),(1527,1085496717980590253),(1528,981871587366625310),(1529,8892357580805304238225),(1530,13355929156955920621615),(1531,9298140884736309698590),(1533,72543260834744847966658703),(1534,76171219020333935337275560),(1535,123159664853081),(1536,1013427577862815896),(1537,8080547694432385876102),(1538,126458133012614),(1539,1135035757280059467),(1540,824239005419749462),(1541,96768768655499),(1542,963857188186169374),(1543,824245599737683998),(1544,193520556802121),(1545,8892344068353730928655),(1547,842273747377578131),(1548,842269899086880907),(1549,58639839069350577686372486),(1550,131953609941073),(1551,112163810541709),(1552,129758144315435),(1554,8892326058356624605360),(1555,100617260548135),(1556,1053963273782313164),(1557,1062978719844090060),(1559,436900844861259805),(1560,1080994218401956011),(1561,68916815309192502525018267),(1562,13208386729564038815782),(1563,1134986279256858705),(1564,79171347423260),(1565,8744810635517526139046),(1566,824250551701291150),(1567,119860794843274),(1568,120408805466259),(1569,16175112368),(1570,1135033558256771143),(1571,6973693518111499796614),(1572,72846488521905530851418279),(1573,7158129430351393734795),(1574,15100256337),(1575,981863890114289745),(1576,123157584019542),(1578,4243233078744483291174),(1579,8707921672960638042284),(1580,215507366371334),(1581,1049464069583937707),(1582,58639654547857848767987850),(1583,1089950282311655439),(1584,96217938968721),(1585,100615917846558),(1586,14020088509200706527261),(1587,9298240006267967209642),(1588,1089997561312190569),(1589,1053968764226060393),(1590,4624869764775942602002249773301894),(1591,4612208486017445126173),(1593,12322888959833321889823),(1594,8486326528306989719699),(1595,1139543211641364653),(1596,13651113095330339184727),(1597,124806650757288),(1598,8412557571359201657000),(1599,1026919682631073959),(1600,1089950282312196177),(1601,1135040163111411824),(1602,8634089657373004750986),(1603,1135007722015465502),(1604,990912327162749075),(1605,8154375214670621786270),(1606,61057653792573688533360749),(1607,8670843516337842946223),(1608,1058466323049701515),(1609,1094478076094898346),(1611,1878064824006230066),(1612,76473487395749536770457777),(1613,9298240006267967250602),(1614,3689556004516642701318),(1615,120410617364555),(1616,66195846802871445708161179),(1617,1612345298024849446),(1618,7626495531045867648397989466619938),(1619,1139513522210095258),(1620,14497218655),(1621,1008926170479853643),(1622,1053944579600277547),(1623,8265123210014256840797),(1624,83572548182049),(1625,70729023428980979902242951),(1626,86867525984283),(1627,837719562362544155),(1628,9298140851201003683872),(1629,100953940049925980071526414),(1630,1008893184392421391),(1631,1441214007192444960),(1632,222109200908327),(1633,7158160953350030549130),(1634,1085463728873529489),(1635,792729753027199111),(1636,6161730493406922915927),(1637,14020088509748381884461),(1638,122408351372412926619615298),(1639,1062978719373934731),(1640,123315045737123898500644930),(1641,1058470171944239243),(1642,1058442681200550027),(1643,282280555275775397087943393307),(1644,114861530230040104903606320),(1645,747746615026334872448526532642),(1646,1914089222441812010),(1647,37783101318063511738794018),(1648,2535548817784235289859564826279968),(1649,117570471193471488694116358),(1650,508960090515767328),(1651,1085496717511073962),(1652,202317723664401),(1654,117657408552993),(1656,8892123369431062618246),(1658,3468397745861227175958),(1659,626470506366924345523415040176),(1660,76473487341701395520176281),(1661,14765654111),(1662,8412728728487013326993),(1663,3579091738697773875229),(1664,4612194976866287083552),(1665,76473450479738995181224081),(1667,12618662935181008764995),(1669,963857188186144801),(1670,122406174417886809864421391),(1671,1139543212648169648),(1672,25233760344),(1673,132506252443793),(1674,15100223569),(1675,111230030877649032968880176),(1677,76473450448213247899746457),(1680,2535548817784198423396314041933858),(1681,136128068440738034159215693611858126782470),(1682,1085497266528444561),(1683,15827716260403152658446),(1684,94904883147790148037869610),(1685,70729023460506727251017897),(1687,3579091738697572548634),(1688,119857371897991),(1690,76472970648196653763477643),(1691,1103507265045233832),(1692,837769592356200475),(1693,79168931323920),(1694,9664471073),(1695,13208386732862775025751),(1697,34155991790799201516257294),(1700,98967590600732),(1703,1080962878159519856),(1704,8854941604723439501356),(1705,9298244509318241558704),(1706,9298212975316300472413),(1707,156546505898354161178027518096747805097990),(1709,846821717517667809981486530647),(1710,708177871660773671217412702222),(1712,9297807584828578267168),(1713,8855491099955487432747),(1714,708177872841491411418101317646),(1715,8707921668563799457930),(1716,8670956114573656211590),(1717,86871619936289),(1718,1080990361923018823),(1720,106391080584857454042120224),(1721,131956764057681),(1722,871585958027008477619062292512),(1723,114857251112391684953653308),(1724,76473450479738993033724076),(1725,1089950282312065105),(1727,9298212957725321977899),(1728,1058470170803527819),(1729,1103514962096447634),(1730,76171219020334484220641449),(1731,1080950778497736734),(1732,981886977240719387),(1733,86446239306232926069579798),(1735,4612208498113751269468),(1736,1134986277444886609),(1737,120407194714251),(1738,120407194738827),(1739,100615985438855),(1741,76171255868779483171110972),(1742,86447125308449251264446511),(1743,8412728714190610636893),(1744,1089971722788937833),(1745,8412728727937257513105),(1746,8892357587952868016281),(1747,846820508149126330986011484182),(1748,1504317181419773966),(1749,13577366650333239762992),(1750,12322934004626560786446),(1751,8670811988390934077609),(1752,7158178974346951868550),(1753,623994928446030515680660144166),(1754,76170591614787873529085984),(1755,1135030265761988697),(1756,9298212923639857995875),(1757,11584825526706189361181),(1758,1080987070233444441),(1759,58639802099289691528446086),(1760,5111761502371808633840335143911558),(1761,12322934004627232448526),(1762,102815008694411),(1765,594267742891346064199224705136),(1768,20771215915288456306240349591134552096),(1771,12483747926),(1772,102266863099993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577052,get4 s2577052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a357c5b50d5d 0x13243d8465b8cb6 0x203440480bf0f63 0x1a2251ec8070f32) (w 0x293e21686770dfe 0x1ecc2f5835701e1 0x1e8c3048d5b0dfe 0x29545638029065a)) (q (w 0x182605f8d1107a6 0x1d40548b0f0e41 0x1d145d5878b11aa 0x28f452786090f7e) (w 0x11942338d111a0e 0x1b842fe868f0d2a 0x180446589f5116e 0x29432d8bb9040a))) (q (q (w 0xc843578023085a 0x15ec48240a98156 0x196a2bdc7990d12 0x1e41b046098156) (w 0xd8232dc5410a46 0x148c32d86af86f6 0x2a430485410cb7 0x2a632780a50642)) (q (w 0xc8630086eb134d 0x2a62da85bb0151 0xa2c148828d0bcd 0x15bc27e8aa88bcf) (w 0x132428c852d109e 0x1ac435d839903c6 0x1bec51088b710a2 0x205451a88571402)))) (q (q (q (w 0x200442787a51096 0x1ee2304c42d10aa 0x1f042e385d1042a 0x1b84239859b059a) (w 0x27d41b786010dd6 0x19ac66049a7916e 0x1ee438a84ef0766 0x14640ec81df02c6)) (q (w 0x16142c0852d079e 0x212c40a82730bce 0x1bec36c86b10f4a 0x13244008a210d76) (w 0x3ac6d344ef90aa 0xa8a2f3c8cb0d1e 0x13bc2f38a3d9992 0x269c42b8a0110a2))) (q (q (w 0x27d445b846306de 0x200442787a5102a 0x743d3842d10aa 0x13be05280230c12) (w 0x179e13281bd0485 0x179c00a827d1479 0x814428873701ee 0x269c42b8bb91402)) (q (w 0x213c42687a5102a 0x8c21688551002 0x182400e84ef001e 0x2ac05480a50046) (w 0x19a453440a98b76 0x1f042398af91ba2 0x1a3c21688b713ea 0xb8c4cc40ab9196))))) (q (q (q (q (w 0x166429685c717ea 0x10b416385e10bc6 0x288435d86010dc2 0xcb4278427d83c6) (w 0x2a62da80a89333 0x28f64c8821d1af1 0x293e036800f16d1 0x2da2534cae105b1)) (q (w 0x1f3c33c8a9186ba 0x20bc3df8ce08f9f 0x1efc6e84aa98b36 0x171c2c18333105e) (w 0x1bec36c88b71552 0x227c12786e11a22 0x311420b4ab58c02 0x9cc55a88471597))) (q (q (w 0x1b416182c5058e 0x241255ac8cb0d1e 0x6343298689146a 0xf2c4778ab50cee) (w 0x1b8422e845f1a22 0x744fa860108c6 0x1b45a98246956b 0x2b860078b6900ce)) (q (w 0x1f862e387e10ba1 0x1a2428d8283138d 0x1f842cd85cb110a 0x1b8437586bb049a) (w 0x1804510889f0732 0x117c1a589f5116e 0x26e453482c7014a 0x26fa4e3ca1d0152)))) (q (q (q (w 0xa0c26484630d76 0x223444389f51442 0x2b844e389051102 0x26e455a8a69058e) (w 0x293c16149bf8152 0x2a424e3c9b905b2 0x28d43444a4f801e 0x19bc33b818d0ca6)) (q (w 0x74c50f85709523 0x36c28f82a30396 0x18c4231845d08be 0x18c614182c50b36) (w 0x9341278aa90fc1 0x227c1cc86e10dd6 0x18c443988b70c02 0x2b2a318c01d1522))) (q (q (w 0x118c347845d0796 0x18c442389f51196 0x1f3c4e382c7149e 0x2a432780a5137e) (w 0x348444f46318b76 0x20ec4b782c70ba6 0x36dc4e387a11022 0x1bac219842d0952)) (q (w 0x2a400e85bb0c02 0x29f450849bf8c62 0x210437684c908c6 0x36dc41f884512de) (w 0x26fc53482c70b76 0x10b405489b90952 0x7e466946318c62 0x193c31889bf0cf2)))))) (q (q (q (q (q (w 0x106439a46318152 0x26fe0bb80eb01fa 0xbd426485f90931 0x1e2a24cc585032a) (w 0x126624c884518e6 0x1e143b180910dc5 0x12643d98823107e 0x1b41628273137e)) (q (w 0x19fc223805100ce 0x1a5a24cc34b0d1e 0xfc424c46e38336 0x1d1224cc3cb07da) (w 0x1242154c7210552 0x16142c1819505ea 0xf84189832b0552 0x93412782510932))) (q (q (w 0xb141638273113e 0x19c03680610586 0xf2c47786e31a6a 0x117c03c89111a22) (w 0xe6437086d908ba 0x232c37d846306de 0x26e44fa88b70c02 0x2940548631003a)) (q (w 0x18631880a51402 0x13241cc8d0f1081 0x1a1423c8295116a 0x1b642e18af30bf2) (w 0x227c37d824d049e 0x21143ac883b058e 0x271c41f87a11022 0x10cc218842d088e)))) (q (q (q (w 0x2a4030801d0b76 0x33da030c0a50c62 0x1e41b142a98bb6 0x310c154449188be) (w 0x118c454824d0933 0xb1c5708491058e 0x29a432785bb0f9e 0x2a431880611372)) (q (w 0x16ec570863b014a 0x18c40308a69058e 0x1ba2030c0a91372 0xe641f683110612) (w 0x29400785bb116e 0x1b2c0c98a348923 0x35fc30788868c63 0x34843ed460f8c62))) (q (q (w 0x18c63d988071102 0x203444687bf0155 0xbbc19686310c1e 0x22dc4fa8023082e) (w 0x1b64465868f0caa 0x18043708d110df6 0x183e54889048157 0xd2c24880ab07d2)) (q (w 0x118c22e845f0796 0x18400e844713ea 0xc6c31840ab8152 0xf2c20b82ef065a) (w 0x1a3c2318d1108ba 0x27d445b86550dc2 0x7401186011196 0xfa41ae860e8923))))) (q (q (q (q (w 0x124450e845d08be 0x2a4030801d0156 0x227a055c0611bb2 0x334453785f91996) (w 0xf2c508819505ea 0x171c688845d0666 0x22dc37086eb08c6 0xcce2cd860113ea)) (q (w 0x67c0da89991999 0x146c0ec81df0486 0x117c2e585c10696 0x1aec23183990fc2) (w 0x93437086eb0d62 0x1bec51089f5116e 0x221416687c10c02 0x21fc439882f0f7e))) (q (q (w 0x23c2248c333101a 0xd2c28e851703be 0x1aec231836f08be 0x28844fa88b70992) (w 0x1f0c446880f110e 0x12462ac84911102 0xcce1998a230ed1 0x24141f48acb0045)) (q (w 0x117422f83cb06ba 0x232c4fa868f08c6 0x18405584910666 0x1846ec80a50152) (w 0x1d143e987408157 0x41435c43338e7e 0x311c16f410581d6 0x22f42ee85e10a9a)))) (q (q (q (w 0x287c285449188c6 0xf9415187d10396 0xe642dd849101c2 0x2c5a0e5c4631222) (w 0x4140e542918522 0x118c22e83cb0666 0x2a44dc89f5116e 0x1bec36c88cb0d1e)) (q (w 0x193c5148a210d76 0x376403080a50156 0x249c1b1410580c2 0x17ac1f887a28397) (w 0xd8c007805107da 0xbbc3d9878501da 0xf2c20c84170052 0x3ac19681cb0636))) (q (q (w 0x1e41e58419082e 0xdbc688845d08be 0x22dc370868f08c6 0x18044658a0113ea) (w 0x2ac2dd8023085a 0x18405480a5020a 0xcec19e811c80c3 0x1862da80608153)) (q (w 0x10b441b85e51089 0x2ae15285bb1972 0x213c42a8a3510ad 0x1b8436d8d11102a) (w 0x741598dd90c02 0x48c05285590156 0x58c6b040ab80c2 0x2ac0308069020b))))))) (q (q (q (q (q (q (w 0x144442a4163814a 0x16ec15284a90632 0x1d6218cc1630397 0x10b42548db7127a) (w 0x1a454a824d0b76 0x2ac0308013001e 0x36ca055c1cb0632 0x37640b141cb93b2)) (q (w 0x15ec3d341638156 0xa8c0da81ca8633 0x58c18c80d701ba 0x20020b1c0610156) (w 0x213c42a8857134e 0x58a0e5c8150f4a 0x376405581cb0b76 0x11ec37640ab8156))) (q (q (w 0x1a94344890505ae 0x1d920b1c143028a 0x1bbc0f18d7f1446 0x72e2548db51276) (w 0x1a40e581050039 0x288c35241058246 0x269a18cc13b120a 0x24143298677031a)) (q (w 0x1f82199c7990d12 0x9e403a8d5d0b36 0x9340ec8209048e 0x24ec52c889f0dde) (w 0x1bac2fe83991a22 0x232c6da88b70dc2 0x72c00e84a90c02 0x41418c8333017e)))) (q (q (q (w 0x58c6ec81630246 0x2ae03080a50156 0x25bc408883b0641 0x10b42188433106e) (w 0x12a42dd8cb91b6e 0x2ac052850f0ab2 0x11ec216869e820b 0x1a2448288f505ae)) (q (w 0x4140a186a50b76 0x2ac32780611316 0x72e104827882c7 0x20cc3c68d0d1ab9) (w 0x14ec321844904ba 0x29c1048621033e 0x24ec6c886ef113e 0x1bac2fe836f1a22))) (q (q (w 0x27d445b8db50dc2 0x12a415986011196 0xccc05f813b0a1e 0x3764327898b0246) (w 0x15640558163020a 0x1d22055c061014a 0x1da43ac87630432 0x416232846b1a0e)) (q (w 0x285c0b384750c21 0x1e943be875b106e 0x1a3c2fe8105102a 0xdbc37d86d91196) (w 0x16ec082c9f5116e 0x4f430086e11a22 0x862028c12300a2 0x1a5436c846506ae))))) (q (q (q (q (w 0xf4c3398d2f0d1e 0x240446586fb13ea 0x19bc329867711ea 0x1aa43d385bb0d12) (w 0x146030812300a2 0x262c29182f90331 0x29402885411322 0x146055864f00c2)) (q (w 0x1d643b187b10ec9 0xdbc232846b0ed2 0x214462a883682c7 0xc0b1884f10aa) (w 0x16ec1518105036a 0x27d445b86e11a22 0xe05f82a50c02 0x264415c83811749))) (q (q (w 0x4e4001864f0a82 0x12a402880dd01ae 0x2ac0308123014a 0x1a54064844e8007) (w 0x232c079846b142e 0x20dc40887590ef6 0x302409e80518b76 0x10c421680610246)) (q (w 0x142079c0030866 0x18409180f30272 0xc2198431085a 0x66c0cb82a28007) (w 0x27d40758463121e 0x19cc604842d142e 0xc0a08143028a 0x13ba001c0610246)))) (q (q (q (w 0x27d42dd80030936 0x1da2028c0031bb2 0x18242358465144e 0x2d8a079c36f0046) (w 0x2ee41028cc51472 0x1b8434780f3003a 0x232c4fa88b70d3a 0x16ec0ad80230c02)) (q (w 0x2fc00780ab014a 0x52c00180511bb2 0x196a028c00300c2 0x18402885411316) (w 0x14605280ab0c9e 0x19dc0f1827d0ddd 0x22fa079c6a90f32 0xfc420b85e105de))) (q (q (w 0x116c38583cb117a 0xacc01180f300d6 0x232c34784630246 0x34444fa88b706de) (w 0x30ea079c6010dc2 0x227c12685751626 0x10144e785e1058e 0x743a78c290612)) (q (w 0xe6403c891101e6 0x1844fa88b708c6 0xc0558051014a 0x118c03c8c2881e7) (w 0x18407980df13ea 0x16ec0558051014a 0x178a06fc0031bb2 0x2cec22b860305be)))))) (q (q (q (q (q (w 0x37c2a08a290a46 0x193c055800300a2 0xe2da8061014a 0x14607e89671961) (w 0x1e2a030caed0f0d 0x60c3be87850dfe 0x742055cd0b085a 0x56c564817100a2)) (q (w 0x16ec00180ab00a3 0x4f40c488aa8157 0x5d40c481f281bf 0x23843ad40f380c6) (w 0x375c001842d0312 0xeb4055800301be 0x1a92055c5b50006 0x310402880f30312))) (q (q (w 0x37e2648b2080a3 0xc05580510759 0x1461eb8d568007 0x16d45ee84a30045) (w 0x2ae47d85bb1216 0x2982079c4ff19d1 0x2aa082c3070a8e 0x7dc16240ab8b76)) (q (w 0x58e14186968297 0x746007814516d1 0x1c2a0f9c4870aad 0x15ba10cc30d06fa) (w 0xb1212ec4e109c6 0xfa44ce427d853e 0xc6612985628567 0xc864e883831501)))) (q (q (q (w 0xcce05584a70ee5 0x291219eca7f13fd 0x2ce21bec9d1083e 0x61438143818282) (w 0xccc0868aa287af 0x27441f38a44821b 0xf9e21a891114da 0x242421d810919f5)) (q (w 0x10d649686c68833 0x318220cc4191951 0xfbc0b8444981fe 0x12464eb84c087df) (w 0x1c9224dc4a30fd1 0x68c6e043d787ae 0x4fc34544a7833a 0x2ec111807289df))) (q (q (w 0x14845534223816a 0x1446055849a8a17 0x96c53b44198832 0x128e25187348a43) (w 0x1fd43a8895f0fc5 0x1796674871c8af7 0x18263868ce90fed 0x12e419980ff0235)) (q (w 0x1092307c4191212 0x242425c833307de 0x2ac4ef43ef8832 0x242421d84be8973) (w 0x18c625f89088c23 0x18ee09c813d0d35 0x24241df89d713f1 0x4c3ca46438832))))) (q (q (q (q (w 0xcf2329c0ab001a 0x1fda19ec4bf083e 0x2ac49686530c86 0x2c02321c4b90666) (w 0x190c0d881ab035e 0x3fc08446438156 0x24244eb833907de 0xcf425c84190666)) (q (w 0xccc484892d0ca6 0xcf62d984b90832 0xccc6ca810d0869 0xcf4185830f0792) (w 0x12e420c86430ab2 0xdf4318410d8a22 0x243c48484a30e7a 0x42608484b9021a))) (q (q (w 0x4364c5898f02e5 0x692185c6110211 0x183c2128935006e 0x5d40b8806308aa) (w 0xccc07f8961172e 0x42418589090876 0xc2e2a08c2a8213 0x2ac24d81090971)) (q (w 0x1c12084c6010157 0x1e1a199c17f02f6 0x113a19ec77d0f5e 0x1df21bec0ab026e) (w 0x2ac3e041838306 0x1066055879e87df 0x5ec3ad443595da 0x1ce224dc77d08ab)))) (q (q (q (w 0x2ac39644a39962 0x60e0c188488973 0x14460558bed10bd 0x2bb2300c3c10985) (w 0x1e22307c9c30d22 0x2ac45a461197c6 0x190e0bd87248c63 0x1dfa329c0830031)) (q (w 0xeb61d6875d02f6 0x2a2a32dc5410645 0x61438a468b860e 0x1ae665a82ae8d23) (w 0x227a363c439120d 0x190c39346db8156 0x1cb60bd876a8dd3 0xd443b28aab0f0d))) (q (q (w 0x1d323cfc0ab089a 0x36123d8c28103de 0x1ec416047c1834e 0x10c466b47b18586) (w 0x1f4e46f88ae8f9f 0x331a3f0c43107b9 0x7dc0cc481584ca 0xe141bd892a907f)) (q (w 0x1bee05586fa908b 0x227e3a481850e0d 0x27da454c1090d39 0x2fc43c348b58156) (w 0x15043e489ce917f 0xccc44f48e19236 0x23ee26183c5113f 0x5a20b2c0ab02c9)))))))) (q (q (q (q (q (q (q (w 0x2ac20b41698156 0x12de05584b6882f 0x59a259c0ab0965 0x2ac0b541678156) (w 0x1146055845082d7 0x1132227c0ab089d 0x2ac25a444d8156 0x12c605584b0896b)) (q (w 0x107220dc0ab0835 0x2ac229441d8156 0x237605588dc88a7 0xe521c9c0ab0725) (w 0x2ac1c843958156 0xe5e05583968723 0x255a475c0ab11d5 0x2ac49e49018156))) (q (q (w 0x242e05589f49213 0x2a32493c0ab141d 0x2ac384492d8156 0x17a605585e88e13) (w 0x232a49ac0ab1441 0x2ac37e48cb8156 0x9605580248dfb 0x285a03ec0ab00f9)) (q (w 0x2ac2be493d8156 0x255e0558a828afb 0x721a0c0ab0681 0x2ac5c4401d8156) (w 0x22de05588b692bf 0x2b624b0c0ab1715 0x2ac538496f8156 0x22ee05588ba9333)))) (q (q (q (w 0x1a824d3c0ab1421 0x2ac51d46a18156 0x18fe055863e937f 0x278237cc0ab0df1) (w 0x2ac37649c78156 0x277e0558a588ddb 0x34024d7c0ab135d 0x2ac67f49e18156)) (q (w 0x27de0558b5c93eb 0x34ba500c0ab1409 0x2ac3774a058156 0x194605586508ddf) (w 0x30ba507c0ab1ae1 0x2ac5e04a118156 0x28760558d8e942f 0x366a12ac0ab04a9))) (q (q (w 0x2ac6d34a1f8156 0x289e0558a629443 0x35d251ac0ab1b15 0x2ac5114a398156) (w 0x1a8e05586a29447 0xa34fc0ab0d3d 0x2ac05240038156 0x28ee0558ce4814b)) (q (w 0x33d21dec0ab0779 0xcc12540ab8156 0x293e141829b0336 0x7252ccd271195) (w 0x1d40418a61848e 0x106e347841a94c7 0x732538c31b0839 0x91a53bc247006a))))) (q (q (q (q (w 0x210253ec2431652 0x20da53fc3511976 0x32da541c84f16ee 0x5a2451c1651146) (w 0x226c0b34a8b8102 0x130a44dc127169e 0x35ec25a4a8d984a 0x2a8e04883949523)) (q (w 0x2aa61cd84670969 0x2234555c2d70ed1 0x2b2e0938166956b 0x2d1a56cc3a7096d) (w 0x8d40628059004e 0x19040b48167046e 0x15345974ae18c3e 0x24c649884b49627))) (q (q (w 0x2c5e0f187db111d 0x2b8632f8ae105d5 0x2ca604b80930d11 0x1a22597c1890ed1) (w 0x13025a3c0fb01ea 0x187c2f44b53984a 0x2bc609e8af096bb 0x17545b1c1090dd5)) (q (w 0x614300872096d3 0x21d448387690882 0x2e2659788631062 0x2e2e39081850ed1) (w 0x4243758b5915d1 0x2154307880d110a 0x2a740918069027a 0xb5c23189671b2a)))) (q (q (q (w 0x2e244468b8b0ed2 0x8dc61387f8953b 0x1f7c12985e90c82 0x5c463080dd00ea) (w 0x2a745a3868902ea 0x1da254ecb8b158a 0x2a7654e878b02f6 0x2bd43fc85b9139d)) (q (w 0xf142618a07070a 0x2cbc4318a9d1112 0x2a765c588751062 0x312a574c1090ca9) (w 0x21d467e4b59801e 0x2a7459788631062 0x269254ec7451716 0x16dc17b4b2f83f2))) (q (q (w 0x8442fc42f7884a 0x2e2664585288423 0x2f7c494829f15e1 0x36c5d94b8b89a2) (w 0x23341254bc18286 0x7dc14d8c7d0486 0x2ef44d28010919b 0x15145b04bc383ee)) (q (w 0xf4c45a45458a4a 0x128428487d096c3 0x1f46183830d0772 0x2b1a50ac8e31429) (w 0xf4c2294bdd8d1e 0x440058c6c97c7 0x2fb64eb84be8023 0x7253bca770485)))))) (q (q (q (q (q (w 0x1afc29f4bf18496 0x80c03681d097f3 0x746243874e80db 0x2b3260ac48f00f1) (w 0x231400e4c238c02 0x23fe47f8acc985b 0x2b362a585411851 0x30be00980170031)) (q (w 0x2102036c06d0401 0xe641c9420187a6 0x4f469a4c3b8976 0x113e1e9844e9897) (w 0x2002629c3d30839 0x1f22451ca351146 0x30aa51ac54111a6 0x257262ac52306f2))) (q (q (w 0x17ec37e495d825a 0x31c603586ae98db 0x236a645c2c70db5 0x107246dc6fd0bf6) (w 0x266c19e4c958d1e 0x1e2c49a83d30dae 0x8046ce499b8ef6 0x22d434985fd15da)) (q (w 0xe4a100c9351196 0x2d6c49a4a7f94fe 0x114c1ab8d2296b7 0xc54349846f08da) (w 0x1b9449a87af063a 0x135c4d3431586a2 0x65428e431d89ba 0xbbc18a43578322)))) (q (q (q (w 0xd5c1e986e5063a 0xc561a889350d76 0x114c0b5838f0839 0xc7627c864e82d7) (w 0x1b6a1abc8fd0df9 0x2d8c4e1446f84a2 0x26401f80ba8dcb 0x2b146e288f48177)) (q (w 0x8c0bd877b1242 0x276c37e4b638e6a 0x33b45b1875893b7 0x32a6284857496c7) (w 0x242a658c09115c1 0x9ba65bc463084e 0xc9a137c1a9035a 0x2440b34037806e))) (q (q (w 0x32e635e86fc864f 0x14bc515c1091455 0x331e07082889977 0x241a658ccb10bd1) (w 0x24aa664ccfd12f2 0x177a1adc54706b6 0x26422a3c2db141a 0xce401b4a0d83f2)) (q (w 0x704654824909f6 0x198401240378a12 0xce60918450804b 0xafa27dc35113b5) (w 0x18c2284c2c11042 0x4e4050466188d2 0x20861238b59152a 0x1fd44edc3d30f39))))) (q (q (q (q (w 0x334e3fc8ccb8fd6 0x1df43c389db0f15 0x335e2b684c093b7 0x3241f980570cc5) (w 0x1a54502896f1492 0x232c2fe81670042 0x242c1988127127a 0x77c4b44a498c62)) (q (w 0x59c15880550042 0x240c46585fd127a 0xd5c37342b1926a 0xe8c1ce866c8dcf) (w 0x338623d863092d3 0x262c3f4841919a5 0x261c27c85b10b6e 0x48c09f80690496))) (q (q (w 0x279c3ca817302ea 0x261c07d872e930f 0xb2c36d498782ea 0x934672c18513cf) (w 0x1f8c04d870d0ea2 0x27c04e87950272 0x33943a84ceb930e 0x4e43f1809b0e1a)) (q (w 0x261c04f809d0f2a 0x23fc60a89d099db 0x33bc12d87f699df 0x33be3f387f10b7a) (w 0x1fdc1cc8b5311fd 0x15e44bd8dad16ee 0x19fc3f387f119de 0x1fd25a9c7f31196)))) (q (q (q (w 0x1144377852d1486 0x11c416885d515da 0x1a543758b530ff6 0x1fac09188cb0212) (w 0x2d4e2cd892c9487 0x13044f588c31501 0x334c4b78463097e 0x10643f587f907a6)) (q (w 0x1fa41e98b530ff6 0x290c2d885b70ff2 0x1f8c3f58ceb19da 0x1d4409181390276) (w 0x27c04e879500ea 0x230e4c3809b0e1a 0x106e18d841b1195 0x230c0b88b650e5d))) (q (q (w 0x232a461c987013a 0x2c843f5496f8d1e 0xfba521c4c9130f 0x364c3ca4b5384b6) (w 0x1cbc5cb8b9511ee 0x11ac5b04cd38452 0x33b6091875119d7 0x33b448e8b6502e1)) (q (w 0x334c3f588c30fda 0x27d43f54cd38e5e 0x23dc38681870276 0x5d463087511612) (w 0x8a447980ff172a 0x1cbc3f488c30fda 0x106c4bd48f399a6 0x16cc48b85b10fe6))))))) (q (q (q (q (q (q (w 0x23de46188f30ff2 0x1fb41148b0902e9 0x2c2647b80eb1186 0x23de47b80eb18c1) (w 0x1c3445b81870ea1 0x16cc48b8b0911ee 0x230c3f688f30ff2 0x1be62cd86f89187)) (q (w 0x24aa479c3bf13ad 0x95c2f948f78a82 0x27f420b4b0985d6 0xf9e21c83e693fb) (w 0x16042cc8ad31739 0x220c37d84c90db2 0x2224327806b0a56 0xafc649869b04e6))) (q (q (w 0x29a40e3887d165a 0x269a035c1c5105a 0x222442983d30992 0x16d42cc81431086) (w 0x220c5ea869b0b76 0x1ac0fc81ef03ee 0x20b453481c710fa 0xb746a7406b838a)) (q (w 0x1ae0de806b05b6 0x132407183cb134d 0x2b8c0fb88830d36 0x269a569c87d058a) (w 0x132445d893d082a 0x48c15c8c671106 0x372c3c4817b15a6 0x134442188891906)))) (q (q (q (w 0xa4c2dd87670b6a 0x6d44388c7d1a9e 0x21f403581c5037a 0x29644294415838e) (w 0x20b44d18ca100ea 0x1d9c0bd821d0442 0x10540e2863b0f12 0x2b4e14e82c49347)) (q (w 0x87620a821d1346 0x8740e2882d14d1 0x7bc14e82be882b 0x1a415f49a3843a) (w 0x210c5b088889927 0x11c4669c5bb0b6a 0x324c34d814310a6 0x6f443889a318fa))) (q (q (w 0x48c10e806b1116 0x1ae0e284150ece 0x1c7c534817f1915 0x254031824d0f12) (w 0x20b412582431252 0x8760fb800700d6 0x2b0c20ac6d91181 0x249412182b50df6)) (q (w 0x105437d48c184e6 0x5fc51944159932 0x27c091834b0f12 0x7e4588852b00ea) (w 0x193c43e8415118a 0x1e240bf86da924b 0xb1c15a824b013e 0x934131871f124a))))) (q (q (q (q (w 0x230613981a71182 0x88411285250829 0x23046a781ef0486 0x16e432785bb1086) (w 0x9ec139806b0b6a 0xa8c10e82830d36 0x18ec0a5406b80d6 0x1ac083810b0d36)) (q (w 0x1e240bd893c8297 0x52c16281230ece 0x23aa0a5c06b01d6 0x27438f878902fe) (w 0x293c03a8095049a 0x52c14d824b0486 0x1ac075882d058e 0x52c14f82be8297))) (q (q (w 0x5ec3b3414b80d6 0x92412686db043b 0x330c16387890542 0x1ac416814b03ee) (w 0x1a6c07b8742882b 0x1ac0fb84150066 0x4043a140f78296 0xa7c16080d70d36)) (q (w 0x52c07b806b03ee 0x3de0bd890880d7 0x52e44384710ec9 0x14ea20accb90a39) (w 0x7f436648c186ea 0x16bc22e46cd95e2 0x16be2c585890582 0x254a492c59b0b01)))) (q (q (q (w 0x8ca2a6c1a70a9a 0x994595423384a6 0x268e10a88c09253 0x3c0a188ef1765) (w 0x343c0ea88e491df 0x239612d8b6683ab 0x159a1bbc10106ed 0xd1c4e64a3398d2)) (q (w 0x30fa4e6c1170236 0x11045364a4f80ce 0x7f45cd4a6d887e 0x2e6e048839696cf) (w 0x2992526c34b1499 0x309261fc25b1142 0x9843a64c258fae 0x9ec2f382431927))) (q (q (w 0x2e9e5d387889933 0x217265ccd6b0e71 0xc6c629494b9296 0xdfe1bf8c1e99db) (w 0x153e24782dd0a9d 0x214260fcc6d0acd 0xf4c42a8b7196e2 0x7f45c445838b06)) (q (w 0x31b65fb877e9713 0x2af655e8b7d10c1 0x1e144a48c971269 0x229437d49498f16) (w 0x1dac565878c96fb 0x2d7446a4c97901e 0x2d761d5839491ab 0x2e42677c0810e19)))))) (q (q (q (q (q (w 0xae46504cf39a56 0xde132803699eb 0x2a4632e88f91521 0x2f1a5d8c1ad1761) (w 0x25645e248e391c6 0x27445e249598626 0x2ec42a94cf7890e 0x10b42594c319862)) (q (w 0x33fe21684b699f7 0x50404f810b02ed 0x4040e182a29a03 0x102419085aa9a0b) (w 0x462190c4bf159e 0x94c6b141038206 0x128618684a08813 0x2e122d5c13d1155))) (q (q (w 0x122c03c48ab83ea 0x2d660098b588917 0x862082c30f0209 0x3c5e04219870a) (w 0x58e0078162970b 0x282a5e0cc431849 0x9744e74a0b84ba 0x1f2648d87c8984b)) (q (w 0x1f4248dc1ab1429 0x6cc00847d1861e 0x6ce0c8878e8023 0x2a7a3c7c17b1135) (w 0x30c42a8489b89b2 0xbde07f82f68aa3 0x14250ac13d1785 0x3c366405185e6)))) (q (q (q (w 0x2a7e1078b168d9b 0x1f42082c3050209 0x5145444305860a 0x285604e8a148fa3) (w 0x2e222a2c1f90a89 0x22840b34a8996ce 0x165a450c07f04a2 0xb6c63d4b178b5e)) (q (w 0x93c44d4b8985ba 0xb3e1678b449137 0x8625a2c3e119ed 0x8662a985b50b76) (w 0xee42008a9713fd 0x2b3c4878911137a 0x2f0e500894493ff 0x251253fca7f1505))) (q (q (w 0x1dec3c48785173e 0x30c6325877c9507 0x36b2621c0830e3d 0xd5c53f4cf786ae) (w 0xd7e1bc835e9a0f 0xde645b8d911215 0x2d6c36b85831271 0x24e64c78b2e8b07)) (q (w 0x2f7a684c2910e99 0x155c61549399272 0x15cc62d856e8aaf 0x150e5b9854318aa) (w 0x29da3cec1370f39 0x36240b34c5b83e2 0x19c1b249c7938e 0x2400780a09a17))))) (q (q (q (q (w 0x301e60388569a23 0xf7268cc15f0725 0x29221eec0cd07e6 0x32d43774a4988d6) (w 0x150e2a1830a996b 0xc9e46585fd064d 0x34763c4825b0e0d 0x203a68fc0910f11)) (q (w 0x24ee49d875305ae 0x142a649c2651925 0x105a285c143050e 0x2db42304d218636) (w 0x10e425d4b6d88be 0x61438b4439984a 0x1fca691cd3d0eba 0x1fca693c4170636))) (q (q (w 0x1b6a695c7f7015a 0xe846684d2d9122 0x17ca697c4b3096e 0x34ce17585d5042a) (w 0x1ae269ac2090365 0xdca69ec7490596 0x84c0ac43738662 0x19b430385f901ca)) (q (w 0x98c5d040e58602 0x1e0c664415984be 0x84e37483ad0ef2 0x1bb2090c40d0241) (w 0x1e0c3c58cfd08c6 0x45a303c78d0ef2 0x2c9c3ec8d4181a6 0x1e343a482d70c0e)))) (q (q (q (w 0xb840ac8be5008a 0x84e10983ad034e 0x183c3c3884519f9 0x1df408d8471140e) (w 0x48c0a180d701a6 0x2f943c687790f06 0x1bb43c546078f12 0x7bc30388e7154e)) (q (w 0x188c5d08be50f1a 0x2e8416e8227058e 0x181e39383ad0e92 0x14b4311892b0c21) (w 0x1abc49a89190baa 0x33f44bc846313ae 0xb1c4a887790f06 0xeb430382db0f1a))) (q (q (w 0x1bc1b146078e4e 0x19ca037c37f00e2 0x25468589d71912 0x2ec05e80b9008e) (w 0x11e3bc8c8f0f06 0xd7c4eb843f097d 0x1bc02383c117ce 0x11e3bc8c8f0f06)) (q (w 0x1de43c183c117d9 0x1c623886e480df 0x1e3416b806f0efa 0xf1421f87891992) (w 0x323c3c3878317ce 0x14b45b440958ef2 0x11c437287890c46 0x323c3be878705ae))))))))) (q (q (q (q (q (q (q (q (w 0x33243c640b98ef2 0x2e63bc87830172 0x2e45d689510ce5 0x181c02380950176) (w 0x11e39383ad0e92 0x25639381a90425 0x1e0c05cc9790921 0x10fc03740bb8ef2)) (q (w 0x1c43be80bb17ce 0x1e243bc87830f0e 0x1602037c78d05ae 0x1e2c49a86d712ee) (w 0xafc26382730502 0x8a403788d118ce 0x97c1338cc9054a 0x1be3c1877902b2))) (q (q (w 0xae416388e70dc9 0x367a038c2db0f1a 0x1df205dc7790f06 0x17b430783990172) (w 0x1c416281230176 0x1e0c3bc8789049a 0x1e343c3828d058e 0x1c6133815905b6)) (q (w 0x234463384d10ee5 0x56403782db00e2 0xeb4023826704be 0x1c9c15282290e92) (w 0xb5c3764047812a 0x1d243c6846300df 0x1e2c3c18779120e 0x1c42da877280e3)))) (q (q (q (w 0x25627f8d4280e3 0x13b41a584c70ee1 0x2f647e88b90722 0x5663c1817b0ec1) (w 0x1fd2109c0811a75 0x1fdc3a8870d0c36 0xdfe1a8839286bf 0x241a248c52f0ac1)) (q (w 0x1d5a263c7610eae 0x2994386456182f6 0x181e46585fd0bdb 0x1bba307c25119c9) (w 0x132c4d3461b83c6 0x150452d891a8d5f 0x1dc60bf8c3e8dcb 0x1c823c1cd390fd5))) (q (q (w 0x314a422c88919d2 0x23463be878b173e 0x2962473c2651219 0x1d9c48dc09102f6) (w 0x1fda495c78910a6 0x26fc3b14a5b997e 0x22b43c24b698ece 0x22945b4817b0f12)) (q (w 0x8743c448ad8df6 0x2f961298564843b 0x6b45188997097d 0x7d45448d669463) (w 0x121c16e854f0a92 0x6b45d245499462 0x6dc512454f85ba 0x221443587b710f6))))) (q (q (q (q (w 0x22d45768451046e 0xeac1d1896d04a6 0x7468386950c82 0x1d409188cb0bd2) (w 0x214a4b6c5bb02ea 0x25b4421888916c2 0x16ec14f829d0486 0xafc59684630292)) (q (w 0x1d920a4c2c30246 0x332404886431666 0x1a4c100899b15da 0x345c46585fd126a) (w 0x742fd892b04a6 0x118c2dd89a10dfa 0x4c09182bf04e6 0x52462582c300c6))) (q (q (w 0x153c2968225043e 0xb7451884870a92 0x213a0a4c1a7035e 0x80642888371a7e) (w 0xb7419485b90291 0x12844e841498b6a 0x8340618278843f 0x30e30a815702aa)) (q (w 0x55e09682cb0ddd 0x8364858c4f116d 0x7e417e82f90a55 0x12865038ad0844b) (w 0x15261b483710a2d 0x153e39281890e71 0x185640484c9100d 0x22da321cbd90fe9)))) (q (q (q (w 0x3d4572492b885a 0x31845af8cc5172a 0x343c0ea826c92db 0x268646f8ae29337) (w 0xc2e2a08ab70615 0x2c8402c831f0cc5 0x152419683d907a2 0x1ebc2648aed072e)) (q (w 0x1af447e835106fe 0x28c646586950dfa 0x57c1ca832f0961 0x232c31888fd11f2) (w 0x9220afc3a10dfa 0x1fc5704a899892 0x2444684407f84a2 0x21cc63c883a956f))) (q (q (w 0x212e26e84d71096 0x192e38a864b0e45 0x24d2568cc310f19 0x36ac44245838b06) (w 0x1c72572c87f111a 0x2f6638a871b104e 0x17a261fcc7d0545 0x16d41454c4b80fe)) (q (w 0xe1c503428b8546 0x16821c3c4c319fa 0x1d9c5bb80af0746 0x19c44e78763115a) (w 0x1bf42fd87550e96 0x2e6c2078a748b43 0x1e7c5768351026a 0x127454e85a10eca)))))) (q (q (q (q (q (w 0x232c33f868f0d2a 0x1d2c3af81590122 0x130c213889f12f2 0x2fb22d0c3ad0dd2) (w 0x3464228467192f2 0x13fc18d80bc8f3f 0xd443b285b10ec6 0x1bf434988fd0f3e)) (q (w 0xeb43ab8cc9126a 0x1d2444f86e902b2 0x130c1cc876708c6 0x1ba40ac875719fa) (w 0xeb447d849b113e 0x1e7e0858146817b 0x22b65718b411621 0x9c24e7c3890a35))) (q (q (w 0x236c45b42718352 0x17143da4a7584a6 0x12c42ad86f88f6b 0x1742258c1090d3a) (w 0x1d2c3af855b14de 0x174410885648ab7 0x140c668855b15de 0x1d543a5875f0b8e)) (q (w 0x1b8436484730b36 0x1ed2108c1090dd6 0x1b2437582110866 0x1d543a5875f0212) (w 0x8463ae84730b36 0x42436486eb0f69 0x166c3aa874b0ebe 0x1d7421884330ab7)))) (q (q (q (w 0x4242588ac094df 0x166c3ae821114de 0xf3c2db87588423 0x17e435684cb134e) (w 0x1d7c37c853915de 0x166c50e87550e96 0x2df42cd89bf0b8e 0x12c62cd855916d2)) (q (w 0x140c19882e30acd 0x18a407984ca94df 0x2f5c33887050be6 0x1d2c3af87570ec2) (w 0xfc41f98725134e 0x1b2429c8a6f0ab6 0x109c08486ed0df2 0x166c2e48a1d0962))) (q (q (w 0x239438243f38422 0x1d5c3b08cfd0982 0x42436484630b9a 0x1d6c2368aee8963) (w 0x281c21d85c70f22 0x17443b284bf084e 0x1d5c3b084b11976 0x118c2bc87550e96)) (q (w 0xfcc08486eb0dc2 0x846392859b0422 0x27fa1f9c9c10a49 0x4b45f144b1890e) (w 0x7dc57e455b86a2 0xdfa2e6cc1b142a 0x1c72314c3ab0106 0x167c35748e584b6))))) (q (q (q (q (w 0xd442fa82f10d56 0x19ec5bc435386a6 0x65459087b68b3f 0x1ec671467b8322) (w 0x1a8203dc16902ca 0x157e2ae855f19be 0x2bb2350c13d0d11 0x326c4a144bd897a)) (q (w 0x5c21f9c1f907e6 0x1a840b946af9986 0x1a864908b29158a 0x2c924a1ca9711fd) (w 0x2e5c34449c183b2 0x2bd44eb8da493ff 0x28761718d28942b 0x1c82537ca8d0981))) (q (q (w 0x94c12888890de6 0x1f7c4188875049a 0x30545038d1a8de7 0x21d43b482d7111a) (w 0x2112546c7451062 0x20c443a8cc91b42 0x2a3455a88890e8a 0x17ec3fc86f30db6)) (q (w 0x114a379ca9d0dfa 0x32c2546c93d0192 0x21cc41787bf04a6 0x2a32560ca9d0fbe) (w 0x2a3646586950262 0x2e6c01485f515f1 0x392092c125018a 0x39616b85d307f2)))) (q (q (q (w 0x196c3fc85bb1225 0xe6c072888d122a 0x100c485863102be 0xd2c22f846108c6) (w 0x2b2c42a880d024a 0x48c06287690252 0x2dec5708167049a 0x17f433f89190122)) (q (w 0x232c49a85e90c26 0x21d4439882f0f7e 0x2a7443187df1062 0x39656088890de6) (w 0xd2c23189310725 0xca2092c46108ba 0x1da20afc99b1626 0x2a74431863108d6))) (q (q (w 0x27fa1fcc3990de6 0x1e2c3a28ac51b2a 0x3fc1f6491381ca 0x3fe5cb8171024a) (w 0x5044068ce50ed1 0x218c62f803d01fe 0x1e2c3a286f3153a 0x1c84128839901ca)) (q (w 0x1f7c1fc88551226 0x3fe2378720807b 0x49654e8aab0db5 0x1c841288a9105d5) (w 0x2aac54e87df1226 0x1bcc431876908f6 0x3384309837287f3 0x11be23d88cb1446))))))) (q (q (q (q (q (q (w 0x1c84350880d025a 0xfe442a812504a2 0x20bc3df8aab0ed2 0x2a7443187df10e6) (w 0x3943c587450de6 0x1da44ae880c824b 0x22142f485ff0d42 0x9341288d0f0e42)) (q (w 0xf4072878b0e8a 0x222442a8125111a 0x1b6c3ef8a9d142e 0x244c07f43f9953a) (w 0x3fe54e87df07f2 0xb1c09289ad1119 0x25ea1fcc46301fe 0x2a7445b8931885a))) (q (q (w 0x35ec379886312bb 0x244e37988631226 0x1e2c3a286a11281 0xdfa072c0ff01ca) (w 0x1bcc4318d7b18be 0x232c33f80e510aa 0x3fe44289130fbe 0x18c436483f917c9)) (q (w 0x57c44483b50212 0x2234072872101fe 0x218c54e803d024a 0x28ea01ec7df0de6) (w 0x16e43fc40e5885a 0x4961b888c681ff 0xf441888750b99 0x1d412688ea82bf)))) (q (q (q (w 0xb1c4668b2f1b5e 0x21d45888ae30dea 0xf40fb800f01d6 0xe401988c487f3) (w 0x2d0c06b8ae28073 0xf401c88310d12 0x17341fc878a8d43 0xf401c883110ea)) (q (w 0xc7446243f98d42 0x1a841fc80631316 0x24f218eca9d007a 0x1e2c09180eb153a) (w 0x2a2c3c543f9827a 0xf44a88c190e42 0x1a8614d87f88b9b 0x92c3508c8b0579))) (q (q (w 0x57c3c5890100ea 0x232c2fe85cd049a 0xfe401e81f701d6 0x20c46df415f953a) (w 0xaf60af868901ae 0xdfc1cc8c8112c5 0x232c27d867f0a5a 0x76406b8b5f110a)) (q (w 0x1a2418e8b8510aa 0xf411e807502be 0x1d4480878b057a 0x5ca15ec0eb153a) (w 0x4a43b440d781ae 0x59646585fd02ca 0x5943c582bd01ad 0x3ac54e8b8510aa))))) (q (q (q (q (w 0x35e0af8689063a 0x57e0038b470e89 0xb1c160829f0ff1 0xf45f4824d0db6) (w 0x1e2c075893d0246 0x35e54e80d702be 0x34920afc4f917dd 0xaa44c941658a5a)) (q (w 0xaa622b899e853f 0x15ca15ec65b1469 0x2ec218ec3230f92 0x188a1fcc1ef0292) (w 0x3b40b545cd84ce 0x6244fa416b87aa 0x2a7455a86da87ab 0x1b742d1887e8c47))) (q (q (w 0x67c2fc85b90cd6 0x21cc41787bf0ff2 0x11d416986fb114a 0x188c2e486db0ed2) (w 0x257454e890b06de 0x6a40d68d0885a7 0x4040e2828b0546 0x16e400144758012)) (q (w 0xb4e49882d28b47 0x8fc01a800314ed 0x91c0ec89ce847f 0x13dc43f84f1047e) (w 0x1bf435e803d03a6 0x15d427e85730a5a 0x1bec35883a71112 0x21fa11fc95d0732)))) (q (q (q (w 0xe2427884f781fe 0x8fc12181d90a36 0x14b437e86bd007a 0x13f468788850ae6) (w 0x1ac41d388890aea 0x9344ae83990df6 0x2646bd423f85a6 0x13dc27387f90006)) (q (w 0xf411f81b50492 0x8fe169824d12ba 0xf404c85a30ff1 0x19ac218890a8713) (w 0xecc1d7819f199a 0x71c00143af84ae 0x9243fc81c7838a 0x1c8401e824d0712))) (q (q (w 0xb4c11f888d075e 0x20bc4398a9d12ba 0xaf4687423f8f7e 0x57e0af824285a7) (w 0x57a1c4c1c91391 0x30544a1415f84c2 0x57e0f8815e875f 0x20c443a89071569)) (q (w 0x12421d9c23f10c6 0x12461cc80ff18d2 0x13c62ea87cd151d 0x1d1227bc56b14f9) (w 0x20c443a856b940e 0xaba311c23f10c6 0x250409681570186 0x17fc54e8873101a)))))) (q (q (q (q (q (w 0x1d12061c7690bd2 0x1d4040878b15aa 0x21fc465867f16ee 0x1fe44bd839901fe) (w 0x8fc43183c50e42 0x28cc5e18b768d13 0x1bec364867f0d62 0x1a2444481091196)) (q (w 0x21fc1cc897b0636 0x33243a246a181fe 0x20c443a84ff108a 0x3fc43f823f10c6) (w 0x42436486dd8ab2 0xc1c2a58c248de7 0x48c0b7878a8e8b 0x2bb4504831b072e))) (q (q (w 0xc2c442897b06a2 0x19fc07f887f0c9e 0x21543b484630d2a 0x35c11f8863090e) (w 0x35c36e888881af 0x118c24388550186 0x1a8411f88630976 0x35e08486c91196)) (q (w 0x3fc35087450c45 0x35e379888901ae 0x5be11f84c110c5 0x1b6c31183070765) (w 0x5bc5e0824d153a 0x2e3c44246a19062 0xecc42a89c30186 0xc1c24283850dd6)))) (q (q (q (w 0x1a8444486230212 0x218c01e816f08c6 0x223407f864f047e 0xfcc40640c381ae) (w 0x124412d888507de 0x4241dd86c90e42 0x2a7401e88890c46 0x3fc327823f10c6)) (q (w 0x5be06180d7111a 0x30c0b783b90ad5 0x8fc431883110ea 0x223454e84f08187) (w 0x424375865501ae 0x30c34484bb08c6 0x2234555823f10c6 0xfcc572416f81ae))) (q (q (w 0x2a7401e83ef101a 0x1b2406b888d0c9e 0x3fc0b788890212 0x31a451689988767) (w 0x218c01e83f3110a 0x35c446864f047e 0x5bc44480ff0186 0x1e2c56587688187)) (q (w 0x76412380750136 0x1c84061880d143a 0xecc126825b04b2 0x17f454e803d10e6) (w 0x22242f485ff1196 0x167c5ae403d82de 0x8542ae88f08187 0x1bf445c8c3513ee))))) (q (q (q (q (w 0x35e264841506da 0x3fe0a98151150d 0x32ea0a8c2d10dd9 0x16ec39741538b36) (w 0x8fe128870282df 0x159a168c3571795 0x96c38143b385d2 0xcfc4f684448773)) (q (w 0x4b421a43bb8a82 0x1cdc26084630e4a 0x5bc1dd8acf0e82 0x16c401e43bb8e86) (w 0x12bc1a68390890b 0xc6c20d841d0856 0xd36465868f0cfe 0x10ae23284670f45))) (q (q (w 0x1dfa233c3d30909 0xf4c39b4491916e 0x162c59b441d883a 0x1b1c4fc40dd81ba) (w 0x12c447f44af91fe 0x2a4018804a8963 0x34da018c425023a 0x121c22e40a989ca)) (q (w 0x1fd4321898689cb 0x1576243890e89e3 0xf22b5c22914b9 0x1a642ee45878b0e) (w 0x167e0408dac8b17 0x79e0f383550a39 0x269a2d8c13f1239 0x1af428b87af0b96)))) (q (q (q (w 0xb422e5c3510dfa 0x18d418f8665157e 0xd4420a81e9171a 0xf2311c6fb0d62) (w 0x87436d4635954e 0x368a344c80b119e 0x1a66374889f02b2 0x16cc5b1817b0179)) (q (w 0x56437485610ce2 0xeca05ec3ad113e 0x1f2c1d9c5030746 0xb5c08486c90dd6) (w 0x1e24664878d0176 0x1de43c087770eda 0x227c0ac80bd0e92 0x33f205dc3ad0dd2))) (q (q (w 0x5643bc80bd80e2 0xeb405d8441113e 0x1b241d945038dd2 0x2a9466c43b38212) (w 0xb943e5846d05d2 0x42436486eb0766 0x8743a587550ebe 0x1cb405c849b02f6)) (q (w 0x140c2b08cc917ce 0x227c0ac80bb087e 0x2f205cc3ad0dd2 0x56405dc77915ea) (w 0x2e437480bd913e 0x168400e42e9875a 0xd9c1c2857304ce 0x23ec2318a93140e)))))))) (q (q (q (q (q (q (q (w 0x126c5b18af519fa 0x332450a85b30ed6 0x564174856102f6 0xeb405c83c50dd2) (w 0x85429d40b9913e 0x1c0c0bf872682b3 0xba6635888282ff 0x5aa1b3c59b134d)) (q (w 0x2904403416b8262 0x109c51d43b39016 0x126e041870c88db 0xf2281c0910ef1) (w 0xa0401e45a18b6a 0x169e2d3803c8503 0xf22cbc5970079 0x237c01e44cd899a))) (q (q (w 0x134e2bc84d28b67 0xf22cac5950079 0x164401e458f8b1e 0x16362c6803c8b23) (w 0xfb2144c5790511 0xfac01e43ed8af2 0x164e2c9803c87d7 0xf22dac5790b79)) (q (w 0xa1401e45898b12 0xa1e143803c850b 0x193a2dec5791179 0x15e44cb464f8af2) (w 0x1a862bc8aae8ce3 0x1d3a2d2c5a50079 0x15e438546dd8af2 0x1c2e2bc87908de7)))) (q (q (q (w 0x1e2390c5791501 0xf8c01e40798af2 0x1cb62bc8b4887c7 0x2e8a3a2cb270079) (w 0x15e45e9474f8af2 0xca62bc83288eab 0x21e23b4c5791905 0x15e45d247778af2)) (q (w 0x1e462bc8ac28f17 0x35da3dfc57919f1 0x15e450f47c98af2 0x16b62bc85ac8f97) (w 0x1f42315c5790c55 0x15e451447cd8af2 0x122e2bc848a8fa3 0xf23d8c7b10079))) (q (q (w 0x15e460a47d38fa6 0x1fe64f4803c8fbf 0x4aa036c57900d9 0x15e40e8412b8af2) (w 0x20362bc88b083a3 0xf2417c579166d 0x15e44ed45af8b5e 0x1b362bc86cc9063)) (q (w 0x1bd22a8c5790aa1 0x15e419046f58af2 0x21162bc8a6c8643 0xf242ac5791291) (w 0x15e45d84863962e 0x21d62bc8b6c90e7 0xf2372c6e50079 0x15e4468450b8a16))))) (q (q (q (q (w 0x160e2bc858290f3 0xf2425c5791095 0x15e46c1487f9342 0x22262bc8cc6910b) (w 0xeba1fcc57907f1 0x162c01e43af8af2 0xf605c803c8af3 0x33a205cc8cf1015)) (q (w 0xd440a5458b913a 0x1d1441f82c28297 0x223623884348e8b 0x16dc4be840b0829) (w 0x16ec3ca440b83b2 0x22f62dd88c29163 0x231e37e84c919b9 0x1af427d8a2f0a31))) (q (q (w 0x19042f448cd8dfa 0x234627d87f4919f 0x30d246fc5b90fd5 0x28ec3f648eb89fe) (w 0x304424f48fb8fee 0x127e465869511f2 0x1fc43638cb70fd9 0x1b1c3f681890fce)) (q (w 0x1fea489c7e70fe2 0x1d44231891300de 0x1cbc21d87ec80df 0x244e3a884271446) (w 0x1e43f6846d0fed 0x1f9c3f884370876 0x5ec48987fb00de 0x1cbc3a888bd0ee6)))) (q (q (q (w 0x247621d816e88db 0x1f9c3f884370e5d 0x13fc1d386a2886f 0x10dc03c87f704a6) (w 0x1fb40c489130ff6 0x742db87f3123a 0x1d44213806f08da 0x10de23d815080df)) (q (w 0x2a1461484010db9 0x118c254806f0886 0x1fdc3a8846b0fd6 0x110e454842715b2) (w 0x2b145cb8d950f29 0x61c3b9872f0e1a 0x11ac3f5844302fa 0x62448541878ea2))) (q (q (w 0x61e3a88427030e 0x1482221ccc90e19 0x1f7c39087f70a5a 0x281c66489070e1a) (w 0x1b243f387f10882 0x1cbc0c387ed0212 0x116c20086f2830f 0x11b604f801c88b7)) (q (w 0x11f44de8ca50fed 0xb5c54385d108c6 0x1f943c9872f087e 0x1bac3a887e70fe2) (w 0x1fa42cd81090dc2 0x1a8e0c387fb00de 0x1dcc16383810fd5 0x3fc3768b610fc6)))))) (q (q (q (q (q (w 0x288c23d843702fa 0x1bac3a884270fce 0x1fa40c387fb0212 0x1a8c3f6406f80de) (w 0x25bc52a406f80de 0x59c02b8be281ff 0xcb421585eb026a 0x3b407788b71216)) (q (w 0x232c34a85fd01fe 0x3fe34e84b680af 0x1fb20c3c3bd1661 0x1fc40c481850886) (w 0xcb639787510fce 0x1f8c2bd8c210ddd 0x10344e643818ff6 0x94c0c3430d861a))) (q (q (w 0x48c1238b610f8e 0x1fa43fb8adb00d2 0xf1405980b116ca 0x297c18682f70732) (w 0x118c4bc84070806 0x1f9c6d187eb19fa 0x6243f6817b0ee6 0x1c3401f80450fe2)) (q (w 0x1163a8872f030a 0x1f1c0918b230701 0x17a463081710bfe 0x2f5c1bd8385022a) (w 0xb5c01f80450926 0x6243f68da319fa 0x1fc40c2870d0fce 0x1d440bd87730e5e)))) (q (q (q (w 0x45a022c32d0ff6 0x25c5b2879516de 0x614386872f0126 0x1143a8817b0ee6) (w 0x1f5c0908be680d3 0x2c41c380b48163 0x1c3467e804500d2 0x6240c287ed0e5e)) (q (w 0x1163f387f10ea2 0x12d2034caad0039 0x24543ab881b0312 0x30ba058c463090e) (w 0xc4c263800d030a 0x62440140b3891e 0xf4c3d741158ea6 0x69c0f78a768243))) (q (q (w 0x46e206811a830f 0x2d82123c5bb0089 0x17c0b942f78246 0x2b2202fc223016a) (w 0x17c049872b05ee 0x2f9c5b180451b2e 0x1ba439e8c23068e 0x27441eb854f0e66)) (q (w 0x1cf448387371846 0x1234243848f07ae 0x17e23187330a9e 0x2d638c81851a91) (w 0x2cc220804901a1 0x123402f80b50356 0x3f419640499a46 0x11044768343023e))))) (q (q (q (q (w 0x12424681b10166 0x342024c05f1a46 0x2cc22088ed0686 0x17c02481ad035e) (w 0x12644f8d23091a 0x25e4263817b00e1 0xeb4059c04900be 0x21740c48762816b)) (q (w 0x88e35b850481a3 0xbde1e783fd134d 0x1fbc666859b0445 0x11447d42238fca) (w 0xcb62dc88c2861b 0xd0e5f183510d51 0x21b2196c32d0039 0xc3c26f8c2b0dce))) (q (q (w 0x24421bdc84d09c6 0xb5c3b04381890e 0x6ac3e284630dda 0x2c021c3c1b1035e) (w 0x6c40d581af0b42 0x1fc21c3c387079f 0x1ed21fec83d0b76 0x24642fd8429085e)) (q (w 0x187449a86fd137e 0x16e42dd877710d2 0x1eb426a87f10b42 0x6bc0d587c5103a) (w 0xd2c1c844038362 0xdec18d88fd0de6 0x16842dc88690dfa 0xc440d781ab0362)))) (q (q (q (w 0x13842b78399070e 0x1044201887109c6 0x22f400e41ab8fe2 0x6ae0d583fc835f) (w 0x118c3d783d307f9 0x6ac1c0884d1222 0xc3c26f8c2b10da 0xf3c0d5838109c6)) (q (w 0x6c629788c68357 0x9740d58d7310b5 0x24ac1fe425d8732 0x97612e81ab10b6) (w 0x6ac42d81890ec1 0x109c2e341ab84ba 0x6ac2ae8cc884bb 0xc4664a88ca861f))) (q (q (w 0xdee2f4849b167d 0x241a189c1ab0625 0x6ac48a43818356 0xe460d589d0870f) (w 0x281a1e7c1ab0bb1 0x6ac00a43fd8356 0x2e0d5800a802b 0x26f2201c1ab152d)) (q (w 0x6ac3a644078356 0xf8e0d583e2886f 0x2f9a220c1ab1669 0x6ac5e244438356) (w 0x126e0d58bae891f 0x2e42263c1ab178d 0x6ac63e44d58356 0x13860d58c4889bf))))))) (q (q (q (q (q (w 0x33f2271c1ab0f7d 0x6ac61945058356 0x15ee0d589d48adf 0x1ec22ecc1ab0d8d) (w 0x6ac4eb461d8356 0x1ade0d58bf28d47 0x308a008c1ab0021 0x6ac47f46c78356)) (q (w 0x1c660d58cc88de7 0x23ca39ec1ab1399 0x6ac471474d8356 0x1dde0d58cf28ec3) (w 0x32623d6c1ab18fd 0x6ac19047b18356 0x1efe0d588448643 0x12823e2c1ab1689))) (q (q (w 0x6ac10f44a18356 0x1f1e0d58c92843f 0xaf22a1c1ab0a85 0x6ac54442bd8356) (w 0x1fc60d58a148faf 0xa7a40ec1ab187d 0x6ac257429f8356 0x20f60d58da2895f)) (q (w 0x11d2422c1ab12b1 0x6ac05d44758356 0x12c60d584b08177 0xb4a1d7c1ab075d) (w 0x6ac05842d38356 0x6ae0d589ca8163 0xd9e17982f506cd 0x1172426c357072d)))) (q (q (q (w 0x1f9242dc4870b26 0x25bc20b48698b42 0x123a436c2f305de 0xcfe1848487067e) (w 0x2042438c5bb0fc9 0x2044216887110da 0x36ea40cc81910e2 0x12bc408486d8596)) (q (w 0x29042df882b082e 0x1a3c3588833112a 0x232c4d386fb06ce 0xbcc17a82ed05de) (w 0x16e441188691032 0x50c0cb42ed8fca 0x71456b82250cf2 0xbce2eb84ba85df))) (q (q (w 0xbd6043813502cd 0x202a1b3c6b70ae5 0x24bc07f44af80d6 0x2cbc0e640ff8726) (w 0xa4414441cd918a 0x2ef457f80108523 0x178a33cc1f9165e 0x69c62d46b788ae)) (q (w 0x204668e8ba68fcb 0x206610a825311e1 0x296a411c9f30721 0x2b82415c1090caa) (w 0x24411b818f0fde 0xbb437e863d0bd2 0x141458283129067 0x21a61f887ed12f2))))) (q (q (q (w 0x13fc4b483a70c12 0x1fbc3f985f9077a 0x8d40c7820b0fce 0x1bf431e85fb046e) (w 0xbb439782531056 0xe8c434866a90e3 0xef40cf839d074e 0x1fbc69587f3042e)) (q (w 0x1bf42fd87e70f26 0x1c34176872f04a6 0x1fdc41588710106 0x14062808a4a877b) (w 0x1a82185c30b0c05 0xd0433146a187be 0x1b3c226845300a6 0xf4c217842905e2))) (q (w 0x328c3d9405385da 0xb420cac18f032a 0xbb4255842b065e 0xbc6185854285a3) (w 0x2e00584df17b5 0x118c2438cfb10c1 0x65f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,126456119214177),(2,14794586003383372562438),(5,76471457997162163891142791),(8,810744151738220686),(10,98967590600851),(12,657604719695413264),(14,1425454),(15,45195780318025012126042923592916803598),(17,14362820694),(18,117580358841978371581755464),(24,534855084482477764892679110800),(27,8892371099301103132841),(28,1058448728514551943),(30,10604134433),(34,1490977),(35,6899870500373311791134),(36,1139532211424223265),(38,68009751991583457846370444),(40,2332724718724998253256490438705158),(41,471006293420127573605149673968834426585094),(43,156546506101198067882503672122308911431711),(46,3689686616602887684139),(47,1139532211961094177),(48,104580717184511244448808986),(52,96768432128015),(53,1080966727188471920),(54,70730241085226080816947315),(55,14564114547),(56,1013431425616298014),(60,1139543211641512051),(61,7890565457472423925014783756255249),(62,846853145309220565352855535686),(63,1072086299601811589398001868817),(74,4169428079254102736910),(82,1080990366688133217),(84,134702188298408),(85,409860003831472150),(86,1657386792527913008),(87,1657386792527913007),(88,12987647360107982422096),(89,9335065932719830491169),(90,1139532212363747361),(92,131953878499389),(93,8892344040315849678878),(94,8892344040315848761374),(97,4169432573505733533710),(104,126458870415393),(107,2515303550009019421659707774124066),(110,134702389682331),(111,13355960682153648021546),(114,62128917241888),(121,202317723656209),(123,68722698215453),(124,7932973744041330139274),(127,3579064711052293046286),(129,7969961824273598414983),(130,1139544861915750605),(132,413),(134,129207784169611),(135,824246153117778006),(138,123157785034785),(140,7969898747490334834823),(141,995414279200120982),(144,517972787194454103),(146,37480722275698114616983586),(149,70730241085215083955568755),(163,102265185853575),(164,1139534413333717165),(165,1135035755199684683),(166,120409610993822),(168,563013181514407965),(169,563013182924087356),(171,50031738830877),(172,4132561623149539893282),(175,1085496718316134573),(177,76473192009125538680750227),(178,1085481871150817389),(179,1288047087694594062),(180,1288047087694561294),(181,104584702257691367991140371),(182,716157013214765191),(183,1761432),(191,86871620321313),(192,436897544447148049),(193,1008926173902356513),(195,8486344547104082747565),(198,80273610948643),(202,196828017123363),(203,873790146729820294),(204,873792345753075846),(205,873796743799586950),(206,124804368777350),(207,222108060057634),(208,873791246241448070),(209,873793445264703622),(210,873797843311214726),(213,8302030249098034733250),(215,14429708334),(216,4612203994514123972650),(217,3911160128880882573322),(220,161631296610310),(221,161635054706694),(227,100617059360865),(229,4206308036809350012946),(230,71032878246906568029356166),(232,626468390340871114055342456947),(234,1139543212648169641),(243,1630361895557357579),(244,10994520702001000833034),(245,10994736874783114616842),(246,10994736881380184383498),(249,72544293947000115701579948),(255,492749472607348386295151917373951203164194),(256,886435798775263908915116384346),(257,1053937981860438154),(258,1053944578930204810),(259,1053944579064422538),(262,981863890114248736),(264,68727195181084),(265,648551885405675535),(268,8855504637149830373548),(270,131951999451169),(271,72846451646454874437771458),(273,62477407509958681201685172551951253576),(274,129205704024239),(281,1360149213027319846),(287,83572547788847),(290,792729752825872427),(291,1761313),(298,62129386676241),(302,206722749595752),(308,8892141388778314014750),(311,131953543487662),(312,131953543487632),(315,168229171781650),(316,513465336524537874),(318,842273747041992855),(320,102816485367922),(322,102816619585650),(323,102816350888050),(324,819754100241612915),(325,6863013053118949802130),(328,9335043393282626437235),(330,916177787583101432530488442964),(331,500916249433730844048614312445708524388418),(335,626471413245788021328593789104),(340,9335115471219240378523),(344,17780452848009836216964170560007520274),(345,990912328974688403),(350,9335137998013872963760),(359,14020088509751536082989),(360,117269752556264099083411545),(361,1139543212648005808),(364,58639839069354975732777094),(372,1080992568865276009),(374,67),(375,71032730817071915745009831),(376,1139543212648317146),(377,9335156013512968044752),(378,1288079523354763275),(379,517967839459205205),(384,14794739153262386675778),(386,9335137998014946844841),(389,9335137998015014060213),(390,131956429209688),(391,1139534415480955025),(392,47834259308566),(393,116561924391106),(394,4612203991214515216415),(396,1657386792527921199),(398,9335137998562622144688),(400,76473598008652290116305011),(401,132506990485680),(402,126458200129735),(403,25840670990362),(404,1139543209493766259),(406,15503450158),(407,871586261070430910126557421600),(409,9663946783),(410,9298244509318174744777),(411,1630361895557636173),(412,1558330689396105290),(414,8634058098082430205982),(415,76473450479738445492723906),(416,183624683593798),(417,7018293122932747845498288541982746),(418,1085497267132694729),(422,2089335806503787954629580826001414),(425,1393953121746632990587090987503092396695109638),(427,335),(428,12175328519691929477130),(429,9335110967619747274927),(431,8855491097758612021279),(432,119860459298954),(433,128656552321162),(434,128657491845258),(435,8892393609601316421777),(441,3166841946426044148030950735705782375495737370),(443,824242854582894678),(444,1134986277444845600),(445,819734300240240682),(446,12765561280206010277919),(447,1504261105521393678),(448,1139534415615557826),(451,1139532216458084546),(452,8671010148973494280327),(456,1013429227600052418),(457,183623811153934),(458,183623811121166),(459,183623408467982),(470,15033679905),(471,9335137998014946754675),(473,108207716328594867174817850),(476,83572548313137),(477,76472860102853943148544059),(478,1080990366620311584),(481,1085497268072161425),(483,1008927826593251472),(487,1085491219483205826),(490,53332421509149),(491,10201727009),(493,12470404365078758055954),(494,282280555386464868729455443995),(495,15906463915),(497,76472638683373868250513522),(499,626468692572330524061378207938),(501,120410684416114),(502,963886882650996851),(503,68723436552224),(505,9298240006267967332527),(508,9335065914029274144883),(509,648596970684858415),(510,1013429226861772953),(511,120410617782426),(513,9335137998014409965762),(515,1085491220020101314),(516,8855491099951259574315),(517,64986072248360947698982986),(519,12619077197077225750535),(522,58830449360938),(523,1540279456911474758),(524,347),(525,56630755123222),(526,103371201042077302919839766),(533,117269494288334069109948482),(538,58830046847002),(539,98968060395688),(540,72846488530935822803460304),(544,9335038905077571535002),(545,1013426478418247825),(548,968370137823649937),(551,12765664863547799822362),(552,1558296054712582170),(553,1558295504352788506),(554,119852807495711),(557,8117553800061971415155),(563,126999700627539),(566,87420772081710),(567,20771215915279992792381778674554478618),(570,76472675495787875253035143),(572,123314123386407213708361757),(576,2515266406971510306941989988876316),(578,1892466),(580,1139531116543705242),(581,1139543211574403187),(583,8892344074404938547394),(584,8264852962146884255774),(586,563013731606028348),(587,12987642814168969175072),(588,76473450416684750496833712),(589,1058465771481809034),(590,7018560508610361091499881717309471),(591,284756435760210560451598303238),(592,9335065931623406518425),(593,123155504037921),(594,12618090908207934595091),(595,76171182131329593450250374),(599,1080964527627829306),(600,1139543211977171138),(601,1585320401323098144),(602,1585320401323032608),(603,1585320401054597152),(604,563003285909766176),(606,104580385368306145383096346),(611,8892375602350840627376),(613,194620672491619),(614,129208120270962),(615,15705358563),(616,1859767),(617,15705333875),(618,810744701695393960),(623,842273747646120104),(624,8892393593657189851303),(625,9335065931622735093875),(626,1139534415481421978),(631,1058466873409265803),(632,109416420787298209658462250),(635,72846525437937515333279914),(637,59380809293866),(640,13873563895874768879689),(641,107212987293711),(642,1013430875457790097),(644,8633923006042299809964),(645,9003069574291767058546),(646,128108541313192),(648,8634085085595334041626),(656,202317723697169),(664,130872086713497819736834095),(669,4132561623149539852322),(670,307042076882487431396084695084),(671,13429788193594314162220),(674,76170997623352613364146330),(675,1139540460647653546),(676,1630361895557537869),(678,1139543212312363181),(679,15033630753),(680,72544293987523164351414387),(681,1080994218401956012),(682,1135037413930541228),(683,76171182131347190468673708),(685,104576326629737570555617309),(686,139103322202307),(687,2535588436701749242423976902541344),(688,13086498847),(693,8670987639222432776239),(695,8043591158639566766235),(700,9335115480016474161266),(701,98967590625448),(702,940939013525403965817992208413),(705,70730646931578211273465906),(707,16443531378),(708,16443400306),(709,13577839589317411602449),(710,134705409843314),(711,15235440754),(712,15235178610),(713,14161436786),(714,124808731189362),(715,1099002567986659442),(719,12322934004626560901137),(720,1499250),(721,12282019937),(722,1139540462795399282),(723,139104664068210),(725,842260551895662620),(726,626470203729600521703305379955),(727,1103502317779632242),(728,120408268595339),(729,7158178972145177116786),(730,126458199982195),(734,1103499570611110003),(741,4612203991214985011282),(742,1085497267669295249),(743,517249969260297448407461202620828797698114),(748,9335065932723790733506),(754,13577857559735456055400),(755,1085468127255675049),(756,432),(757,14351864145614343323654),(758,10552357344461029892122),(759,14499438098204019736582),(760,14647012050793696149510),(761,213311967035426),(762,14942159955973048975366),(763,15089733908562725388294),(764,224856839127074),(765,3481969),(766,3514655),(767,3547451),(768,123709555286161),(769,1139543212648267957),(770,3514641),(771,819734299166367770),(772,1657456616482668648),(773,1765458334472880134),(775,32438747373585),(776,8855491084563197567006),(777,3514653),(778,8634112156672665083962),(779,3383583),(781,481918149437284378),(782,6936818041063652671602),(783,3547423),(784,216060746104866),(785,9774940824157369249809952844001855288899333668874),(786,220458792615970),(787,14499591248083033849922),(788,12322934006825852723217),(789,626470505739608931382236455027),(790,3186983),(792,53332488618016),(793,3186987),(794,842266599142613106),(796,3350827),(797,8855279415932480438384),(798,3481903),(799,2951812344557387202574),(800,3547439),(801,1053968768856645731),(802,3186995),(804,3350835),(805,916151799441246122774821748752),(806,32340979549718945017839630),(807,15436898419),(808,270241818246037521),(809,5387097863744825712655),(813,1139543212648112304),(815,3547457),(816,563003285842821152),(818,14647165200672710262850),(819,3318091),(820,3318099),(821,14942313105852063088706),(822,15052993570294320398402),(823,80273610948709),(824,134704738500723),(825,711649014735487006),(827,1035908187906162790),(828,1058448728514576526),(829,199027308847139),(830,58829979648014),(831,3514703),(834,3187027),(836,1080966175754420272),(837,123160135155913),(838,3449175),(839,3514711),(840,981863889644036125),(841,3416411),(842,3514715),(843,76473192009122789901680778),(844,1013430325702017057),(845,1080944184179867760),(847,37783175050993862202327072),(848,9335043409776911671411),(849,1013431426891710658),(850,80273610948636),(852,1053922586415644778),(855,7158160953350030573706),(856,3449191),(857,132506990739537),(858,213858098929670),(859,9335115471219240435867),(860,11585266897062529032242),(861,3416427),(862,3481963),(867,1139534415279964305),(869,1666400589322010674),(870,71031291804385585078034547),(871,50032745693198),(872,1585329197751697440),(874,3383667),(875,3416435),(876,3449203),(877,4026925088),(878,70730278001254219290083443),(879,14942313108601580388418),(881,5132029044302060292531397067882630),(882,626470506330017337229587062898),(883,481941791085092944),(884,10604445729),(886,68727195009084),(887,32989308600346),(888,1135009922515615898),(889,1139543211977146562),(890,6899902032168378056819),(891,94018915745931),(892,68727195140188),(893,420),(894,424),(895,517970588104065111),(896,247607956756606848324866293775),(900,563013732679909480),(901,8670983144970533838963),(908,1139534413803233425),(912,1139540462862540915),(917,83572682735750),(918,6899902034917157068915),(926,8154379721566502174868),(930,58639839069350577686233202),(934,8892344074954895663298),(935,1139539910891774067),(938,1134986278787244048),(944,72846082621489861283414185),(948,1135039055345377392),(951,15101198429),(952,508939745322287121),(955,70729023460508926341406892),(961,981886985562218523),(965,1139540460714754163),(967,2176931990524217401358),(968,76473413581726354863652979),(970,100065357152390),(972,837749804301860922),(974,12765628834200420835359),(975,837770146407964807),(977,14315123807345938333762),(979,981864992377716826),(981,1008886590141939808),(982,98967590600871),(983,58830046847058),(984,72844680538322124993282214),(986,517290344743221007295900143432810837327906),(988,31738103172507354574192674),(990,7896026202252887867535),(991,76473229073769164979773555),(992,9298244509318174343337),(994,626470505961055440206086897858),(995,1085466478256726191),(996,114857250986236469561704508),(997,9298167939320630739004),(998,8080637777418975797363),(999,2312442312143882537840047045541915),(1000,76473450479738993033724019),(1001,579414578187675272741955616882),(1002,28723388447),(1003,8892393593657189851278),(1004,103366643605651),(1005,1441220604195110944),(1006,1139539913509396685),(1007,1139543211977056371),(1008,2312442312143882537840047045541906),(1010,8671005642625155195053),(1016,1085491219952844953),(1020,842273747041992818),(1023,1008923976758140986),(1030,6936818044912748806259),(1032,13577884589031882031134),(1034,1085463728806281351),(1036,4575283464424082759714),(1038,6899906536868456743062),(1040,480377259018836667924221132934),(1041,8302025744398761345169),(1043,111829881547431942942285874),(1045,1080963970153963552),(1047,1103481976277581939),(1048,856725237389422654143160631322),(1049,819681523614875679),(1054,1013430325701976209),(1055,7158178969948368552070),(1058,72846082657523057020125360),(1061,1666451723256750181),(1062,4966629390),(1066,70730646661362233630933022),(1069,9335065931621728469106),(1073,68312389427989571186147442),(1078,1414162721943052317),(1081,9334894774494520754291),(1082,8080637785666051260531),(1084,846820508149319997314792931350),(1087,581890458266250536891381235826),(1090,1103484175300837491),(1092,950359589014364275),(1094,563008783400542234),(1095,13429788191944845393964),(1096,131953073455153),(1097,12322934004627232448586),(1099,196819561537571),(1100,1139539913106481325),(1101,33853797224871843596722210),(1102,1035951067181686880),(1103,10604380193),(1104,2213820975621899239441),(1105,10552519497137359413270),(1106,3449209),(1107,8264979067335235330075),(1109,1085496717980688557),(1110,9298217461878128738458),(1111,8633918497494601515146),(1112,118207299010694),(1113,109415904228889360551731242),(1114,50583642456090),(1115,53332220182560),(1116,3481959),(1117,517972787932479526),(1119,1053962170175938590),(1120,4132561623150680703010),(1121,12215247007),(1122,1058448728514674830),(1123,517973337956999210),(1124,1080983764853334109),(1125,428),(1126,8486484121854327742506),(1127,303),(1128,1053942375611326506),(1129,15839617219),(1130,409860003831472142),(1131,11142315338119512449038),(1132,123155906691105),(1133,62128380313648),(1134,15200626076826246447136),(1135,15503933530),(1136,76473450479741192996667580),(1138,1053921485226065969),(1139,9335137998015349252265),(1140,1139543212648317130),(1141,13208386732862775025702),(1143,1053962721878720659),(1146,963850593868234838),(1147,9335137998013403193519),(1148,3514721),(1150,3481935),(1152,17594266599438),(1153,3416379),(1154,1134987379708313724),(1156,68722698223645),(1157,53332488683552),(1158,9335137998015349260457),(1159,14765744323),(1163,123159665098841),(1164,3416445),(1165,50030933434397),(1167,87421510426771),(1168,102815008759955),(1169,842260551895662682),(1170,1666400589322141746),(1171,10551803340134145040406),(1172,1085494515534741673),(1173,53332153073696),(1174,4612208486017445355549),(1177,8302030243598127038576),(1178,416),(1179,121508719665298),(1180,8670987648018593210537),(1181,16912957501),(1182,17594266632214),(1183,126456320278589),(1186,1612350795918393382),(1187,8633787858466026315806),(1189,8634112177563386011744),(1190,14228545685),(1191,1008926169741123611),(1192,842269899086766219),(1193,1085497268004847784),(1194,1035930179480633371),(1195,1504258905759424519),(1197,138553499271261),(1199,100954161410866409458188302),(1200,68723436568618),(1202,76171219020333934464827560),(1203,87421510361227),(1205,32342455320769489149247494),(1206,8892204438073652748433),(1207,343),(1208,11142315338119445266446),(1209,15034146912),(1210,6198795141982702403718),(1211,1134993975368638494),(1212,123708548259985),(1214,1761394),(1215,2213825487468602064910),(1216,100616455241779),(1217,8265127720761850642528),(1218,8633913992245169733770),(1220,990912328639144095),(1221,129207784136843),(1222,8892393616199057277072),(1223,129207784038539),(1224,1139543212648317098),(1225,1139544862318485724),(1226,116009148301459),(1230,990912328639144083),(1231,139104060407989),(1233,4132561623150680743970),(1234,96218677321870),(1235,63779392733266),(1236,8633913992245169840270),(1237,1058442130840871051),(1239,481918149437308975),(1240,1085497268072218825),(1241,986391134678106271),(1242,118210050646163),(1243,138553095626845),(1244,14698438810),(1245,846779546028318867),(1247,63779258556504),(1248,1058470171876868139),(1250,131951059410991),(1251,10552519497137359413262),(1252,8670811983992216232071),(1257,103916332548273),(1260,563003285842886688),(1262,1914056233065988110),(1263,32989308665882),(1264,563012079788089376),(1265,15101264077),(1266,123709421101208),(1267,32438814507037),(1269,15101296841),(1271,1139539913039519898),(1272,1139544861244612796),(1277,563003285842837578),(1278,465522895143708307142464802077541291606022),(1280,3288653839),(1281,138550679412795),(1282,436899196801646618),(1285,9298244509318241820880),(1286,9335137998015013806255),(1287,12987192454206232166432),(1288,53330273763357),(1289,716157013214765195),(1291,62126433886240),(1292,1657386792527921249),(1293,193520556646432),(1296,103371644061172647422779414),(1298,284756435538809090376894529542),(1299,1504255606821888014),(1301,68727262249020),(1302,15101263953),(1304,2332742054721878788405403396096014),(1307,15101296721),(1308,106394770266968808303108128),(1309,62128917250080),(1310,76473450479738993235148974),(1311,130307229155533),(1312,1612350795918622790),(1313,109415830275258438956933162),(1314,1058469622188753101),(1315,10671472663),(1316,2028481148238286038349670804348957),(1318,120402764980251),(1319,119860794843279),(1320,986403780672577675),(1321,1139540463198101692),(1323,11806735941475158581280),(1324,409845160357371918),(1326,8670987639222433071242),(1327,15101239504),(1328,96768432914478),(1329,96768431890447),(1330,1288047087694594065),(1331,33853612518726032263757840),(1332,58639839069354977142194310),(1333,9335151511563212128465),(1335,1085491219214647472),(1336,1540287703248683030),(1337,12765709907790410276893),(1338,508960089575907360),(1339,8486322025807343861928),(1340,119859250946183),(1341,10671538191),(1342,8597218666330316988586),(1343,100953940049995807582715918),(1345,108207716328610264363876382),(1346,9335137998014879834326),(1347,1711436585595797564),(1350,409868250168680467),(1354,7158129430352400441490),(1356,277331515939597768003812868140),(1357,12765628837499559469085),(1359,7383589410300383433029353218596896),(1360,1080987619922960528),(1361,1504246260704862239),(1364,1585320401255899168),(1368,8117553796212002873523),(1369,19949416075656205592248326),(1371,1139531664017686696),(1372,7383693401798483610300883088785451),(1373,13355960682703672369243),(1374,131956428898385),(1378,87421443252359),(1379,12618090910408166268998),(1380,100615985512595),(1381,10551803340134145040398),(1382,9335137999114123043026),(1383,139103322202320),(1384,916151799441309173169604935710),(1385,842273747042099354),(1386,100615985504398),(1387,1058470171944280203),(1390,138550679707741),(1391,100062068449371),(1392,8782530966338077492384473463119886),(1393,1058448728716075162),(1395,138550679412765),(1396,321),(1397,96768767647759),(1398,1558304301117038618),(1400,1058448728715944075),(1401,1747451634289860642),(1402,132506252288153),(1403,13429788193594314203180),(1404,1819509228327788578),(1405,986403780672577695),(1407,102816485294234),(1408,100067639132328),(1409,16912924733),(1411,1666400589322141778),(1412,117277610869219154427379729),(1413,1049465718582927530),(1414,792729753027223687),(1415,1085463728873414798),(1416,1058449279075868826),(1418,1085463729074946190),(1420,120960977551507),(1421,8633913992795529773222),(1422,1085463728604979342),(1423,66196437098682903925309578),(1424,1630361895557619754),(1426,1058470171877130378),(1429,1040428282691272873),(1430,103366643761299),(1431,1058448728514699406),(1433,10551947455322220896270),(1436,873801694353547418),(1437,1085497268004839597),(1438,1035914782559707169),(1440,138551150141612),(1441,873796744135131270),(1445,70729023460506175280332935),(1446,7158124910807975280774),(1447,1441184319573041169),(1448,1135039063399309484),(1449,563012079787966481),(1450,255045873673460613462607675402),(1451,100066161713167),(1452,96768768565387),(1453,63779392602162),(1455,96217939001489),(1456,517964540790104090),(1457,14362001441),(1458,87421443301514),(1459,1058449279075737739),(1461,963870386017198219),(1464,916146359274931756155043266610),(1465,129207784546474),(1466,86871082655759),(1467,1504258906229702670),(1469,25840670990358),(1471,123153691705405),(1472,1058469622188712090),(1473,1080966175754420251),(1474,1053962721878532243),(1475,1504264404458881038),(1476,1139535512979595432),(1477,8670951602178875580575),(1478,163425616307353245215308726278),(1479,1062978719843836079),(1481,96217938968711),(1482,96217938993287),(1483,120407194804371),(1484,711653962940539014),(1485,1504242962169978911),(1486,7158183480145401471146),(1487,1035914781552861214),(1488,810742502202261534),(1492,9298244509318241452204),(1493,100615985512601),(1494,986399381686542483),(1497,1053962723422060682),(1498,8634062613231090950282),(1499,6862977020473640075402),(1500,1139543212312354989),(1501,1139539913509036205),(1502,842269349196808334),(1503,8264857502583775559738),(1508,1139543212648366256),(1510,788217355763310608),(1511,8634062633022300250250),(1512,986391685037899935),(1514,9335151511563211866284),(1516,7505070978810781671668024774901776),(1518,15827824379233628250182),(1519,8670987648018593210506),(1520,138553566380233),(1521,12765664862997775466522),(1522,1657386792527724591),(1524,96768768532615),(1525,8892141388779454971934),(1528,93469629595694),(1530,13355929156955920621615),(1531,9298140884736309698590),(1532,14315231909132372639788),(1533,72543260834744847966658703),(1534,76171219020333935337275560),(1535,123159664853081),(1536,1013427577862815896),(1537,8080547694432385876102),(1538,126458133012614),(1539,1135035763588563019),(1540,824239005419749462),(1541,96768768655499),(1542,963857188186169374),(1543,824245599737683998),(1544,193520556802121),(1545,8892344068353730928655),(1547,842273747377578131),(1550,131953609941073),(1551,62129386946608),(1552,129758144315435),(1554,1085497268005109960),(1555,100617260548135),(1556,1053963273782313164),(1558,1058448727910498350),(1559,107212048482320),(1560,916141521358084541188770512926),(1562,13208386729564038815782),(1563,1134986279256858705),(1564,79171347423260),(1565,12323438472114914017294),(1566,824250551701291150),(1568,120408805466259),(1569,1080943082922696719),(1570,1135033558256771143),(1571,6973693518111499796614),(1573,30225580672271335360290833),(1574,15100256337),(1576,123157584019542),(1578,1062978719844090065),(1579,8707921672960638042284),(1580,215507366371334),(1582,58639654547857848767987850),(1584,96217938968721),(1585,100615917846558),(1586,14020088509200706527261),(1590,9298167939323516395550),(1591,4612208486017445126173),(1592,121510666264731),(1593,12322888959833321889823),(1594,8486326528306989719699),(1595,1139543211641364653),(1597,124806650757288),(1602,8634089657373004750986),(1603,1135007722015465502),(1605,12683968544),(1606,61057653792573688533360749),(1607,8670843516337842946223),(1608,1058466323049701515),(1611,86447494099215536036773902),(1614,3689556004516642701318),(1615,120410617364555),(1616,66195846802871445708161179),(1617,1612345298024849446),(1618,7626495531045867648397989466619938),(1619,1139513522210095258),(1620,1085494517749383337),(1621,1008926170479853643),(1622,1053944579600277547),(1623,8265123210014256840797),(1625,70729023428980979902242951),(1626,711618772930617386),(1628,123155906756641),(1630,1008893184392421391),(1632,222109200908327),(1633,7158160953350030549130),(1634,1085463728873529489),(1637,104580717454776701725368346),(1638,122408351372412926619615298),(1639,1062978719373934731),(1641,8855261375691219492890),(1642,1058442681200550027),(1643,1085497817425477809),(1644,114861530230040104903606320),(1645,747746615026334872448526532642),(1649,117570471193471488694116358),(1650,32438814482449),(1651,1085496717511073962),(1652,202317723664401),(1653,4243188036150669582362),(1654,12618090917005437362198),(1655,100065222057999),(1656,8892123369431062618246),(1658,66195846811884692344004763),(1659,508963388580306958),(1661,1585320401323089952),(1663,1585320400987488288),(1664,8080516178032161185927),(1665,76473450479738995181224081),(1666,824256599686324359),(1667,8634112174271494750222),(1670,122406174417886809864421391),(1671,1139543212648169648),(1672,86871284777103),(1673,132506252443793),(1674,15100223569),(1675,111230030877649032968880176),(1679,1080950779504091151),(1680,1540287703315832914),(1681,15033565217),(1683,12618608874393092939858),(1686,1080959577744703520),(1687,1010265462141132823407404531744),(1688,119857371897991),(1689,7870515857365382719099762496520224),(1690,3911160130530284232714),(1694,11585266897062461849630),(1695,13208386732862775025751),(1696,698142064949485704),(1703,1080962878159519856),(1704,8854941604723439501356),(1705,9298244509318241558704),(1706,9298212975316300472413),(1714,708177872841491411418101317646),(1716,8670956114573656211590),(1718,1080990361923018823),(1724,76473450479738993033724076),(1727,9298212957725321977899),(1728,1058470170803527819),(1731,1080950778497736734),(1738,120407194738827),(1739,100615985438855),(1748,1504317181419773966),(1752,7158178974346951868550),(1755,1135030265761988697),(1756,9298212923639857995875),(1758,1080987070233444441),(1761,12322934004627232448526),(1771,12483747926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b2a1abc3571545 0x1c04565444d845a 0x1bbc34485fd0412 0x21bc3dd88cb127a) (w 0x2e43b3880b0f12 0x2fc2a1c2ed043a 0x198e0a1813b0246 0x5e4430883d0e3d)) (q (w 0x1d9c3c4874302fa 0x1a262dc87f682f3 0x1172380c06b115d 0x35433183ff0e7a) (w 0x2400780171686 0x1fda06ac74301c2 0xa0c38043ff8b76 0x2e0c2a14701801e))) (q (q (w 0x220c46788d68a87 0x198c06a82c08e7b 0x1bc4197899c90d3 0x38c14983ff1086) (w 0x21a43c48b7b01d6 0x21c633181090d3a 0xa4c206892101d1 0x1fda071c98901c6)) (q (w 0x21c44d980e31986 0x198c434800f002e 0x1d0c490817881c7 0x72071c01701c6) (w 0x198c00780e3163e 0x16e41a5895e81c7 0x19fc42187f708be 0x2b8c00e8d1f1196)))) (q (q (q (w 0x10360d482e081d3 0x5e41974871834e 0x42434e887101d2 0xfa4421801710d2) (w 0x1fda074c66301c6 0x36c4348009188e 0x7d4162417981c6 0x2b8c07481791a9e)) (q (w 0x1c043fb40e98cc6 0x36c0b8866301d2 0x35606a866301c6 0x150a071c4c91105) (w 0x35606a80e9817e 0x3520bcc5b90149 0x3563a18663123e 0x5c00487190145))) (q (q (w 0x334c42940a3801e 0xcbe48f812301aa 0xe0c0ab8c211a0d 0x2fec21d8399149e) (w 0x27ac2dc84bf0982 0x118c238888b0146 0x21840ba8075065e 0x202c07a885302f2)) (q (w 0x1d9c06a80090c76 0x28e3a187f7123e 0x3d61768c4b0039 0x210c1e9876918dd) (w 0x1d9c429888b07fe 0x35605180d50f12 0x3d2074c0a301d1 0x1c6438f80e900d6))))) (q (q (q (q (w 0x21bc3dd80170e86 0x28c3fb821d0f12 0x1fdc2d080d581aa 0xd4455c8b2081d3) (w 0x876176896a81eb 0x17c2197c2ed0dbd 0xbb4002438385da 0x10ee17685f4800b)) (q (w 0xa5a2f8c2ed0bed 0xbb4240429785da 0x17d617686648903 0x19aa180c2ed0601) (w 0xbb43d145f785da 0x198e176866c8c77 0x17aa313c2ed0c4d 0xbb42f745eb85da))) (q (q (w 0x19961768b8c8bdf 0x1ee2335c2ed16a9 0xbb454c466d85da 0x1c061768ca48dbf) (w 0x34323d1c2ed1999 0xbb467147b985da 0x14f6176853c90d3 0x173a23cc2ed08f1)) (q (w 0xbb457045cf85da 0xac617682b090e3 0xdca44ac2ed1491 0xbb4697437385da) (w 0x22f61768c4a9153 0x1ed2467c2ed1461 0xbb403f47b585da 0xd4e176835280ff)))) (q (q (q (w 0x2aca2afc2ed0abd 0xbb423748e385da 0x1ee176807a88df 0x10aa311c2ed0c45) (w 0xbb402b442b85da 0xbb62ae84b080af 0xcfa250c55d0941 0x1574271433f8aba)) (q (w 0x6ae0d583e68963 0x2c6a1f3c55d0f89 0x2eec2a244e39966 0x5f60be88948a8b) (w 0xaae17582ab0469 0x17f432f864102ce 0x1bba3e2c8cb0bd2 0x96c3864895824e))) (q (q (w 0xac444348ed8db6 0x18ea478c7c310ee 0x46c25f48f38bd6 0x145c10786648237) (w 0x7247dc3511642 0x20c11a48ff930a 0x48c193490784a2 0x244e43885e89223)) (q (w 0x24561d4892b108d 0x17ca48ec13d1275 0x1dea16ac6db05aa 0x26458e487990f2) (w 0x1c2688bde923f 0x1dd469e877c925f 0x9cc55b80b3138e 0xa8c2f485ff0c3e)))))) (q (q (q (q (q (w 0x201c2cf84ae8167 0x187c6b289611862 0x192c465867f0bd2 0x9cc44f86fb0db2) (w 0x26403a80b30546 0x7642dd8023013e 0x16e4003849b03e2 0x2ce4978033038a)) (q (w 0x2cc257c1a90515 0x24bc0048033038a 0x271c64385d08167 0x4243758d651276) (w 0x14b444f85e90c3e 0x2cc17884af12a6 0x1c327849b047a 0x26403a81c50012))) (q (q (w 0xcc49785b9013e 0x2a841f640b38b42 0xc6c4aa816687db 0xd2c24dc397173e) (w 0x19fc44f814710ea 0x242f488cb0c3e 0x260415744af8046 0x16ec25780b2855f)) (q (w 0x26404f85a10b72 0x1ec4151409f80ea 0x2ac42d644af838a 0x16ec1f983ed090e) (w 0x9c42dc82a30c9e 0x7e42d08243095e 0xcc04c80b3013e 0x1d1a04fc1c50012)))) (q (q (q (w 0x20f44f8873112c2 0x16841398885051a 0x92c0ec800d0546 0x24462828b04e2) (w 0x2ce0e2809f0492 0xc9401d803f13c9 0xa2c1388557060e 0x9240048007176e)) (q (w 0x23142dd84d10b72 0xfe05981c5013e 0xf4c398837d0e4d 0x232c36486951a2e) (w 0x177c231852d0212 0x8c01f8719156e 0x16ec2d08885051a 0x6a4126800d0546))) (q (q (w 0x2edc145827118c2 0x16e41248009000e 0x71404f88c50166 0xd1c19d803a807f) (w 0x1b6a059c4c31802 0x9340ba889f1276 0xfc4628249123e 0xa2c185809f038a)) (q (w 0xfc2d085b90c9e 0x71404f88c50012 0xc2e2438602851b 0x116c28f83451849) (w 0x1fc4027433b8976 0xcec1df83250076 0x247c0d4824b001a 0xa2c14685bb0b72))))) (q (q (q (q (w 0x71404f88c50012 0x462027c03f0b42 0x341fe82a3051e 0x1d3435180b3038a) (w 0x16ec146870b009e 0x24145803f0b42 0x71404f88c5001a 0x1cc41f78746807f)) (q (w 0x2ce2138a20809f 0x404124824d009d 0x71404f88c5007e 0xfc080810b0dd2) (w 0x1a3c4518878809f 0x92e2f488cb0c3e 0x322c2f085bd08ba 0x1ba43cf85b90012))) (q (q (w 0x42c0888101009e 0xfc124824d01d6 0xa360e2809f118a 0x16e414684870495) (w 0x444080804f0dd2 0x231401f80eb0216 0xfe2d081c5013e 0x26bc30d80cb0cd5)) (q (w 0x27e2f585f2809f 0x8a088ca5d040d 0x16e43f342078b6e 0x2d82146c1990497) (w 0x35c463432588c6 0xcee5238cec81af 0x1e9c37f8d1506ad 0x158448843458636)))) (q (q (q (w 0x30221bec9b9068f 0xd16339837d068a 0x94c3138683076d 0xe54483823506d2) (w 0x18f4214842f0d9e 0x1bf418d86ff0cfe 0x22c43d388f51196 0x19bc254834515f6)) (q (w 0x1eaa1a2c2f905f6 0x1e541a2837d8006 0x740ce82f90222 0x7640cc828d0cee) (w 0xf4c5238310868b 0x22c43d388f50636 0xd1403a850315f6 0xbe417d819d0222))) (q (q (w 0xa3433b801d0332 0xd162d087948223 0xb2c35241118222 0x1e6409b83958dde) (w 0x1af406f882903f2 0x4440cc81d90dfa 0xede3d3828d0cee 0xedc0cc85a10fcd)) (q (w 0x16ec19d88f4876f 0x1e54465868f00ea 0x19dc1db8779068a 0xd160cc87a7051a) (w 0x17aa1dbc5610ce5 0x554699893d0182 0x1954375812308c6 0x2ecc48782d70c26))))))) (q (q (q (q (q (q (w 0x241435288cb0212 0xbec337818d0aba 0xb5c23786da8183 0x20b40b2851a82ab) (w 0x2c436883990716 0x55441a890f08c6 0x232c37e88f90d7a 0x634352830303b2)) (q (w 0x3043d586a90cde 0x20438883b7044a 0x19cc04680870222 0x26e2058c199068a) (w 0x6641a280b10246 0x6640a683448163 0x48c1ca40b18162 0x2bec3cc81d91372))) (q (q (w 0xbe417d80b10183 0x302058c199068a 0x3060cc82f905f6 0x59a0b2c12302cd) (w 0x26e41a2c1230ac2 0x19cc05888cb0bfa 0x2132060c1990182 0x102c47a438b8636)) (q (w 0xa3433b83510716 0x66411286a90162 0x2c606087a70222 0x2c43cc81570d49) (w 0x2c60ec80c10f4e 0x2c20fdc1fb199d 0xdac318428d802e 0x232c33f839b0726)))) (q (q (q (w 0xe562f7860a86d7 0xede36385d91045 0xefe37684710421 0x8463b582110ecd) (w 0x62e38d818b10b9 0x27121f6cb3d10b9 0x72205c24d0ae6 0xb342e84429998a)) (q (w 0x17e4331442f8b36 0x11be133801c88b7 0x244a238c5610ef1 0x6243b244a984a6) (w 0xe0c33a83588313 0xe9c14b86d08707 0x24f2257c4330862 0x16c20a41318262))) (q (q (w 0x98400e451b80b2 0x7be0f7801c8aaf 0x722cfcbbd0039 0x133417845ad965e) (w 0x176633c801c899b 0x2f722f7c89b0b8d 0x1df202bc7d500ae 0x182e3bd87850dfe)) (q (w 0xe8403e86850c75 0x1a3447e834108e6 0x1bec37e890b116e 0x189e58a801c80fb) (w 0x21c0b3805b0715 0xd041d08d2100a2 0x3bc30f868d11fa 0x1bec37e890b116e))))) (q (q (q (q (w 0x14618d841b0bd2 0x2c221a0c8a71091 0x10ec2f5819f0592 0x187c0b480ef0ceb) (w 0x4bc09986a70cbe 0x1c341d48181096e 0x6063c987ef19de 0x1ffc402879700a1)) (q (w 0x21f44378050896f 0x1ac40ca80e5085a 0x2c429546798df6 0x1dd2341c01705f2) (w 0x61a25bc023096e 0x28ec43e418784c2 0x1eec02b885284c3 0xec61d888b68d0b))) (q (q (w 0x21c2346caf305a9 0x1c462f4801d138a 0x1e343c383d30b95 0x172e3bd89470efa) (w 0x1d363fa83150fd5 0x109c0ae83250989 0x232c3478ac70622 0x63c11c431187a6)) (q (w 0x245c18643258322 0x1e7e1e9892c898b 0x1fb43f1817d0ea1 0x5f63f587ef0f26) (w 0x1b6a3d5c25f0fc9 0x245c0c047d5849a 0x1f20c0c0230fc6 0x102411b407d8fde)))) (q (q (q (w 0x16e40be44098472 0x208e665820682fb 0x2e6a426c4310cc5 0x199c21d83590052) (w 0x2a342f54359833e 0x1fbc3fa863b06a2 0x199e46585fd05ea 0x33ba442c5b90fc5)) (q (w 0x4dc41185410b9a 0xc9c349801d0b72 0x4dc0be88d5126a 0x1fbc69a45cd910a) (w 0x208e49d86db196a 0x143c3fd874d0729 0x1ae4411819304ea 0x4dc19380ab1276))) (q (q (w 0x240c46a808d010e 0x17342dc815b126a 0x109c24e4137910a 0x130c349868f08c6) (w 0xf1449a88cb0982 0x4dc1238b63113e 0x1cba09bc17d02b6 0x1276677817d8e32)) (q (w 0x4de46f81370909 0x1f7c46984030de5 0x1c6438744038a82 0x1ae61328ca88b9b) (w 0x81a411c1370fed 0x208c103c3a71256 0x208e2dc87ed0b72 0x1fea09bc1370d11)))))) (q (q (q (q (q (w 0x1f9c24e8a03077e 0x16e43f1813711aa 0x237209bc8df1046 0x1fea1dac25b076a) (w 0x16e402246898e32 0x4de24281371047 0x158e26c84db0ac5 0xd6244dc1e319b5)) (q (w 0x232c33f8133025e 0x17a432083251202 0xd661b58327049e 0x228e1cd84770969) (w 0xc4c14f84050881 0xa7e24582d30cb6 0x14ea1acc87706b1 0x166c37685d108ee))) (q (q (w 0xaac1278359059a 0x17a4320865f064a 0x17421acc1090dd6 0x166c220c6ed1182) (w 0xd641278865059a 0x197c04883250556 0x42437585e90c82 0xa56265829486b3)) (q (w 0x110630c89190881 0x1fea30cc24d1065 0x10ec31b48a787de 0x16dc0c041eb83d6) (w 0xd6419341818b72 0x16e40c087ec86b3 0x2c0427a8bba8303 0x7413388e71792)))) (q (q (q (w 0x101422e8123064e 0xe1c18989930c06 0x53424585410786 0x1a1c14a431382b6) (w 0x1e8c180842d0d56 0x228c50d84730446 0x246445288f9150e 0x195c32c865d0daa)) (q (w 0x88e2cd87ef0caa 0x1f6c53382151455 0x1fec166859b0446 0x111c27387ef0f26) (w 0x143c22383590a1e 0x60405388850626 0x1fb409b85590b72 0x171450c41818b72))) (q (q (w 0x236c36482590a7a 0x18c408484330862 0x16e43fb83a71476 0x88e2e481810a1e) (w 0x1fea14ac3a714e9 0x170c3f787930f6a 0x10cc21886c90dd6 0x16e43fb8a3b0212)) (q (w 0x1fb20c0c2230302 0x8e20c0c1810b72 0x1212111c1bb00b2 0x24425441818302) (w 0x246454387fa8603 0x131c12682eb0cae 0x120c24385071276 0x1102189c4630d46))))) (q (q (q (q (w 0x1c340b3878f04ae 0x12ec2cd83c519de 0x49c3c9806f0ff6 0xbb42ac893b0ea2) (w 0x5342878313110a 0x16e40ad81370302 0x23b4282872e8627 0xd663a887f70596)) (q (w 0x6ce0d980871595 0x232c37782590bfa 0xc9c3f787f7114e 0x121c108893b024e) (w 0x56c0a68358880b 0x16e418987e3080a 0x12140c081370a1e 0x2443e241819046))) (q (q (w 0x1a7467d87ec8627 0x1fea202c0230212 0x16dc20244418dda 0x56c1d685b908c6) (w 0x24ec56e8440880b 0x1d441c68aca8883 0x24ac21684170fc6 0x30a41e585b70046)) (q (w 0x4dc3f684410916 0x232c34785fd080a 0x12a20c0c1810b72 0x136c50c4405997a) (w 0x81c3fb441789b2 0x6060c085b90fda 0x81e23982150dbd 0x22a20c0c8230301)))) (q (q (q (w 0x228c50d86630862 0x131e16587508883 0x10120c0c1810909 0x101642c87a902b6) (w 0x141e0c782330f75 0x1d460987d70039 0xc944348af28a7b 0x1d0a155c1670556)) (q (w 0x741298891061e 0xc845358ace8c07 0xc86243855d05da 0x202c40782e502a5) (w 0x20f467742e59012 0x1f8c39787511596 0x60409b88cb0bfa 0x4de2dc87e70b72))) (q (q (w 0xac20c0c1530ff5 0x249c3f78793018e 0x24ec3a8812710da 0x17a42ff88cb0bfa) (w 0x4de41181368c6f 0x2f8a288c5111091 0x2d2a32bc8491956 0x3fa32cc003000e)) (q (w 0x1c3c3ff80810752 0xc0e3891f0b76 0x1b6a07fc8030fc6 0x1f5c12682670426) (w 0x17f433f849b00ea 0xd2c09b815b1196 0x16ec01185410a46 0x84e09b864f0fa2)))))))) (q (q (q (q (q (q (q (w 0x1d44133c2cb1129 0x7641a580ff0426 0x15043e889910a46 0x12da07fc1370c9e) (w 0x84e3f188070b76 0x13a24dc15b1006 0x1d7c127897105c6 0x49c09987c50eca)) (q (w 0x56c193809112aa 0x13e2f48641026e 0x49c3af842d00a1 0x196225bc15b12aa) (w 0x65425b816700ea 0x1bec35888cb0bfa 0x12de09b85bb0046 0x279c5658a0109e5))) (q (q (w 0x252c42e875d0636 0x742dd8023096e 0x1ac446585fd009e 0x4dc07f849b0df6) (w 0x196616387d4896f 0x99c1048a6514cd 0x1d440278a11024e 0x1fbc3f688cb0bfa)) (q (w 0x3fc24d84b70f26 0x1d72027c559026e 0x28ec34240ff824e 0x1b64011884b085a) (w 0x12bc3fb449b8df6 0x16ec3f987ef061a 0x1a7402785c90936 0xc3609b81090d92)))) (q (q (q (w 0xf4c690831b00a5 0x25cc01144af81da 0x2354055808d095e 0x21243d4885910ba) (w 0x1a54347867f061a 0x8a055c1371196 0x4dc1ff830d8cf2 0xc362dd830c87ff)) (q (w 0x1b4450d8431052d 0xa5e20b83a71476 0x17241ff830d0fe6 0x1b2434e804f0a1e) (w 0x223a1ffc1370212 0x2b416486bf073a 0x280415785eb183e 0x59c07580ef010e))) (q (q (w 0x25140da80ff127a 0x16ec011831b094a 0x13fc3d4850f0b92 0x200c08486c910ba) (w 0x1ac4465868f0bfa 0x1fb42f485ff0df6 0x4dc1ff804f10c2 0x13c2dd849a855f)) (q (w 0xffe02787f6873b 0x964276831f1939 0x236c27f84c9031e 0xe9c51d87f311d6) (w 0x1f8c05583ff082e 0x424364839d077a 0x4dc02786fb0d62 0x17ac1e8863a8157))))) (q (q (q (q (w 0x1e7418b8337151a 0x1a542888cab03ce 0x1ea442f88491196 0x2904475802b10b2) (w 0x217c401885d10c2 0x1ac4055894b0682 0xabc49a86bb0df6 0x4aa055c137009e)) (q (w 0x1c00485bb028e 0x4dc157815b014a 0x3272055c0ab009e 0x307c52082590056) (w 0x1fbc32188eb074e 0x1ac427f88970fea 0xef43fb87f30df6 0x4dc02782af0156))) (q (q (w 0x219c3d9889a8157 0x934122414790f6 0xe3c00e85670a3a 0x4243648405071a) (w 0x22740b381b500ea 0x218407f8a4111d6 0x252c42f880310ba 0x17f435886bb0156)) (q (w 0xabc46586fb126a 0x84a027c137009e 0x8a055c13702b6 0xa8c2dd81b51946) (w 0x63e0ac85d081ff 0x247c0f3c9150e45 0x84e00181c70b76 0x84c00e80910555)))) (q (q (q (w 0x190446585fd10ee 0x19542f480030036 0x81c2e842458212 0x228c16683ef0ba6) (w 0x143c50d82450b36 0x424375869d0ab2 0x17443c98158840f 0x1fec2cd88a3059a)) (q (w 0x15640558207114e 0x13c08486eb0d3a 0x1742055c1370a1e 0xb341f785d31346) (w 0x200c3d488650b36 0x13c08486eb0156 0x173a055c5590a1e 0x19844ec84310866))) (q (q (w 0x81e08486eb08d2 0x10c4122c4330f69 0x4244df86c90dd6 0x202c40788070b36) (w 0xa5a155c8050f2e 0x222c084869d0d92 0xc32157c50f1102 0x912186c0ab026e)) (q (w 0x1fdc4df87ef0f26 0x1fcc36486eb08e6 0x166c16681090972 0x4dc15582af061a) (w 0x375a122c0ab009e 0x1fb437083f70e02 0xb3438481090dda 0x21942cd89bf09fe)))))) (q (q (q (q (q (w 0x200c3d4885d10c2 0x13c09b80ab048a 0x9dc32484408157 0x23e436c8581019e) (w 0x166c46589a70df6 0x916402880f0c2a 0x1f1435f824f0a7d 0xdb4193809110d2)) (q (w 0x746bf8bf5082a 0x1564001801b0426 0x220444384c90f86 0x9143fd89350d76) (w 0x84e09b804f0156 0xaae0ef85350a31 0x12e43758477031d 0x1edc166810907de))) (q (q (w 0x71c59d8b1a831f 0x4bc0c9809e855f 0x7430d89af0266 0x136c10a818f055e) (w 0x1bac12685d10a5a 0xc00d810907de 0x116a097c2cd0ab2 0x1fcc3f787930a02)) (q (w 0x11dc23982cf0c86 0x63c37086eb0d62 0xb3408486fb0972 0x84c2cd812f0b36) (w 0x13c05582450ab2 0x16ec6db412f826e 0x63e44587fb1476 0x64e44187b70abd)))) (q (q (q (w 0x3544109c4c90a01 0x8540c9815310fa 0x12e42e8847708e6 0x63c16683ef0b36) (w 0x1bec37086eb0d62 0x4dc122812f0212 0x116a097c0ab009e 0x1404167833707ea)) (q (w 0x1bac35886bb0dda 0x24d416689a70dc2 0x21942cd81090df6 0x200c3d4885910ba) (w 0x2ac097894b10be 0x1462027c137009e 0x3152055c1df042a 0x9340918d0f053e))) (q (q (w 0x150446986db0dde 0x13a097c99103b2 0x15469a418f8806 0x1dac64b8267045a) (w 0x232c2fe893b0db6 0x64e43b880f02b6 0x64a08ec3fd0239 0x123a0c7c50f031e)) (q (w 0x122c243848907fa 0x20453289c70246 0x17f438c870f0327 0x145a0efc7fd1196) (w 0x138429688c700ba 0x8a440488051636 0xb1c0ef873080bb 0x9161f38c2883bf))))) (q (q (q (q (w 0x172157c48b090e 0x22f412b801d1772 0x1cc412687190e1e 0x18540ef86db0fc6) (w 0x1ff44028797100e 0x24d435d818f009e 0x9c20d405d826e 0x22ec27681b90b8a)) (q (w 0x18bc0efc4c90636 0x1ca40b786210046 0x1bec35887410e76 0x1c12167c2290ec6) (w 0x64e3ab87190326 0x4dc46585fd059e 0xc3638c8704859f 0xb8c16783130039))) (q (q (w 0xb2416582c7009e 0x13240f181fe859f 0x1d943b1874b0ebe 0x1740c782ce83ff) (w 0x21b413a82b0859f 0x1d0439d8729024e 0xc4e2f485ff0e4a 0x33c4075854b0239)) (q (w 0xa4c2f9807b09c2 0x1c142718b1b0352 0x132438c87770156 0x1d2c3af87510326) (w 0x17f43b187650eae 0x1ee5dc824d1196 0x1ec1338aeb1595 0x1ee12688cb0bfa)))) (q (q (q (w 0x93c0ff844d04cd 0x1564189807b003a 0xb3c36d88cb0bfa 0x4dc49a86bb00ba) (w 0x23c202ec18f009e 0x1dac093886d04ea 0x203c2f485ff1276 0x49202ec18f00ba)) (q (w 0xb8c0568567042e 0x424364807b89fe 0x202c3cb8805024b 0x143c09b880700ba) (w 0x1cc412d85cc831f 0x32720c9c7fd0db6 0x2b43878533117a 0x1b2439882e30e32))) (q (q (w 0x1e5c40287fd0212 0x23ac1d9802b0326 0x64c0c788090c2a 0x17402788071016) (w 0x2b609b86fb0d62 0x1cec394807b0e7d 0x1d7c03d418f8e86 0x1d8c0c9c0b90e96)) (q (w 0x1b2416581ff8a1e 0x6cc13342178212 0x1c940d9c8cb0bfa 0x1d0c39d825304b2) (w 0x1d5c12d830c859f 0x9d40f5430d8ece 0x8b410480550042 0x249c565886d0322))))))) (q (q (q (q (q (q (w 0x17fc46585fd04ce 0xb3c18681eb8bd2 0x17428782170db6 0x85e056804f026e) (w 0x1c1431788bd0371 0x1c643108a410056 0x1d2c3af84c911d6 0x2e449f87650eae)) (q (w 0xb3e39286fb0d62 0xba617485671105 0xb3e16482cb059d 0x1884520802b18b1) (w 0x132447580ab04a6 0x1d0c39d87290e7e 0x23ac43340ab8e82 0x9042a182b1036a))) (q (q (w 0x76403a8275003a 0x21b40f5861b0322 0xc3409382671596 0x1ac446585fd02b6) (w 0x9342f485ff0df6 0xb3c36d80ab0db6 0x17402780ad042e 0x24d435d86fb0d62)) (q (w 0x49444040ab826e 0x143c44587c310ee 0x4960f58210815b 0x4dc28780ad0db6) (w 0x2b602e80ab101e 0x18bc43483270371 0x1f0c43b86210be6 0x23ac40782c90056)))) (q (q (q (w 0x220444384c91482 0x6e644586fb0d62 0x1b6c50b82591939 0x23ac520802b0372) (w 0x222c05688870992 0x2ac44088770f86 0x17409b86fb0d62 0x274c2a682de80bb)) (q (w 0x2ae19f830b11c2 0x1bb42e8847f02b1 0x1e5c49d87530db6 0x166c37585590b92) (w 0x2b602e81090a1e 0x15c429d84fd112d 0x14b410a83750ec6 0x1bb42e8824d03d6))) (q (q (w 0x166c05682cd07de 0x42437d86eb0d62 0x143c2ac805d026e 0x174429a8624815b) (w 0x172413b893b0c8e 0x16040678797100a 0x1bec4d386eb0db2 0x166c40486150212)) (q (w 0x6e63db853a82b3 0x15dc25d84fd04b9 0x2ddc4ab839483d7 0x1d8c3a587050266) (w 0x24045658167018a 0x4dc0ad86370a7a 0xe64465867f0bfa 0x8540dc81eb078a))))) (q (q (q (q (w 0x118c2e8852d06ea 0x1bb437086eb049a 0x15642e4810907de 0x2b40ac82cd0b36) (w 0x13e02e8137009e 0x14e40cf832f1bad 0x13fc38487e30a6e 0x1e5c403880b137e)) (q (w 0x492056c59b100a 0x3542092c3ef0b92 0x13244d3850107ea 0x854092852f10fa) (w 0x1bac35885d106ea 0x1bec1f786ed0dc2 0x2b4166859b0212 0x13e02e8137009e))) (q (q (w 0x2bdc21885f70d85 0x18c448585490662 0x49623285f480bb 0x1b92099c2490039) (w 0x1ec50b4159860a 0x13c2d087e28373 0x13c2d0875083d7 0xf8a10ac1eb024e)) (q (w 0x27f210bc9ef0cb6 0x1fb448b8a051436 0x1f9c38c831b010e 0x181c3f987ef0f26) (w 0x25f401187eb0e5e 0x8434781090d3a 0x24f446585fd02ce 0x90609b804f0b42)))) (q (q (q (w 0x168203bc0770ce9 0x8541204249809e 0x90412487fa8483 0x286c1fa88f28483) (w 0xdbc67d8d27010e 0x1fb448b892b19f6 0x1e4c03b870d061e 0x8c39780ed0fde)) (q (w 0x84347869d12fa 0x1f8c46585fd02ce 0x85449e81090caa 0x4dc02782410492) (w 0x7203bc2490ff6 0x2be416a40998132 0x21604287b90bd6 0xe5c1b4805b0705))) (q (q (w 0x926077824196ee 0x97626e84db0ba1 0x1bbc49e80c70395 0x1bac12e821513be) (w 0x7ac16683ef0212 0x14a027c04f00ee 0xc6c0b58ced01de 0x1a3c33f85fd0dfe)) (q (w 0x1d8a03bc8cb0d2a 0x4dc02781cb82f6 0x7ac03b845483d7 0x212c3588b63032a) (w 0x13c12386fb0db2 0xd441c54137826e 0x4dc0ad803c832b 0x1c64407403d809e)))))) (q (q (q (q (q (w 0x4de3fe870f0e62 0x7ae027815b0759 0x1a6210ac5a10089 0x7ac0ad825d88e2) (w 0x1f7201ec03d009e 0x13e52281050b1a 0x416320832510e1 0x9020adc31f1735)) (q (w 0x86c16941eb8cfe 0x86e51e89911af2 0x9062a087dd1319 0x12fc3fd86010701) (w 0x13044f583c88563 0x6260c4885e859f 0x2e1a16ac4330761 0x21e043816700b6))) (q (q (w 0xbf400680130d05 0x4fc1ae887485bf 0x361c4954305801e 0x361c63686308617) (w 0x9601282d0861b 0x1cda168cd870921 0x1052189c7250afa 0x1b642c283cb193e)) (q (w 0x11ec50743178df6 0x12fa197c7250e8e 0x2e5425341ab8356 0xcc65cb801d0b62) (w 0xcfe07d8043023d 0x720dec1bd0039 0x7e400e41f183e2 0x7160e2801c83f3)))) (q (q (q (w 0x720e4c1c90039 0x90c00e41bf837e 0x996132801c8487 0x9b2101c2290405) (w 0x7dc00e426d8452 0x27604e801c83ef 0x7204dc09b0039 0x70400e423d847a)) (q (w 0x98e131801c8383 0x7212fc25f0039 0x26a400e423b8476 0xda64d5801c8683) (w 0x721c1cb0b0039 0x1cb400e438d969a 0xe5e1148696871f 0x721cecb2b0039))) (q (q (w 0x2ee400e43b1972a 0xf9e5ce801c8767 0x721ffcbeb0039 0x2f7c00e4403952a) (w 0x10c626a801c880b 0x72219cbcd0039 0x317400e444d9816 0x1196587801c88b7)) (q (w 0x72234cc8d0039 0x8a463a447197d2 0x11de630801c88e7 0x72244c9bb0039) (w 0x8a462b44919942 0x12964d2801c8937 0x1f42257c9c90039 0x179c00e44b78452))))) (q (q (q (q (w 0x1356534801c8973 0x86a270c2290dc5 0x2b5c00e421b8452 0x13f666a801c89c7) (w 0x7228ccc170039 0x8a4457452f8c3a 0x14de11487d28a6b 0x7229cca7d0039)) (q (w 0x2e2c00e453d96be 0x1b6114806c8a7f 0x72008c0110039 0x2d6400e45439622) (w 0x152e571801c8a93 0x58a2a2c5450039 0x8a428441638452 0x1536461801c8a13))) (q (q (w 0x722afc8210039 0x2e3c00e406b80d6 0x15c65dd801c8acf 0x722bbca0d0039) (w 0x323c00e4037806e 0x163653b801c8afb 0x23ba2e6c8f70039 0x8a413745cf8452)) (q (w 0x1126224801c84df 0x722f3c8150039 0xd6c00e45f39252 0x17d6680801c86b7) (w 0x72300ccf50039 0x254400e46158f62 0x11e023801c8c3b 0x34b2310c9390039)))) (q (q (q (w 0x1f1c00e46258452 0x18de586801c8c5f 0x720afc15f0039 0x21fc00e463b92da) (w 0xfce1f9801c8c8f 0x72324c8ad0039 0xfe400e40398072 0x11d623a801c87f3)) (q (w 0x7227bc4f70039 0x89400e43898712 0x71e0e3801c844b 0x7232dc83f0039) (w 0x1d1400e4187830e 0xbbe177801c8cbb 0x720e6c1cd0039 0x8a438846618fca))) (q (q (w 0x7ee0fd801c8ceb 0x72088c2290221 0x2e4c00e4679923e 0xfe01f801c8d07) (w 0x180a342c6b90039 0x1eac00e42298452 0x762d8801c8c07 0xa3600680130519)) (q (w 0x2bb22d8c24716c5 0x1ef40b9468788d6 0x129a34bc24702e2 0x1aae5cb8d95158a) (w 0x1602189c3130e8d 0x12fa26ec4dd09ae 0x1ae63df87190092 0x1afe691863b0a9d))))))))) (q (q (q (q (q (q (q (q (w 0x1b0e3b581850e45 0x21ea348c6910eb5 0x1a7442f8883052e 0x21f236ac1090d92) (w 0xf44bb40e381c6 0x22045a9871a8dbf 0x21ec67b871c8dc7 0x1c0667487028dcb)) (q (w 0x141a384c09b1a45 0x144c1c941918322 0x241c29080830756 0x1c740c287648727) (w 0x144e373871a8a0f 0x144c0c286e70ec5 0x11bc53745138b62 0x144c3484521878a))) (q (q (w 0x221c47283ee8a27 0x1b6c10481b28e23 0x8ca0d9c2cb04ce 0xdcc2594233984e) (w 0x2844235812d07aa 0x232c47c86130596 0x1bb412788c084cf 0x219416687db085e)) (q (w 0xbce33882f286e7 0xc6460f8371153d 0x1b1426585810b82 0x336c2fc82a70d5a) (w 0x195436486410db2 0x4242f486fb0592 0x29ba153c253142e 0x24121b8c6db049a)))) (q (q (q (w 0x375a1eac69b13c2 0xf43b9877f0616 0xfde1fb84808617 0xed438684490e5d) (w 0xc2c3fb84c50212 0x16ec0728022876b 0x11b447f40e5876a 0x16e40528007038a)) (q (w 0x2af45628742885f 0x71c1b4869b1256 0x8c21780e50146 0x39618583b50b76) (w 0x1ce41dac0fd08ed 0x16e4217c58b0e2e 0x218408486c90fda 0x29d2072c0e50616))) (q (q (w 0x11263fb80e5183a 0x365c0bc446b8b76 0x11ac011892b157a 0xa9a224c30b0892) (w 0x1ce407e853100f6 0x94c3d488590fda 0x42436485e913c2 0x11244018861142e)) (q (w 0x10ba072c30b01ca 0x1fb4153c6fd0bf6 0x11242d087ec8617 0x2a1c15840e581ca) (w 0x1bac23182cb0c12 0xd643a884ff0d92 0x1fdc03787f30212 0xac607287e30fce))))) (q (q (q (q (w 0xd2c29181f31631 0x2804121838b03e2 0x1b6a0f8c1b5049a 0x7c403dc3ef00f6) (w 0x16ec0118a830e16 0x143c01f84e30ce6 0x1e043b6864f01ca 0x1e1408486c90f12)) (q (w 0x1bf445c803d0eea 0x34fc6eb41f18562 0x1e243c281f10f0e 0xac437e88b9007a) (w 0x1c6413a8ad083e3 0x9c18d872700a6 0x21e40118a830c16 0x3940f8877d0b76))) (q (q (w 0x1a4c3bc87810eda 0x22e447e89350dae 0xac4465868f0dfa 0x1b2427f8ce90e0e) (w 0x1e243ba87850212 0x12c439841f1807a 0x7ce07280ad101e 0x9d625084ff0e01)) (q (w 0xcc449d83b90db5 0x9d439f435985be 0x39438583590942 0xac42dd81090d92) (w 0x22e469f427583e2 0xc8437187110dfa 0x8c07281f304ea 0x1caa13ac2b10b76)))) (q (q (q (w 0xed40858107027e 0xac413a84770a7a 0x16ec158413f83e2 0x201c079870e84eb) (w 0x225c2fd807a81e7 0x1ee37e88b909fe 0x14c1b480bf0031 0x1bfc4a28027036a)) (q (w 0x96c38a831b19da 0x23f4287803f00f6 0x225c46586950d1e 0x14e37e88b909fe) (w 0x13fc0298d3f0bc9 0x11dc37e88b90bf6 0x96c49f86da80a7 0x11dc07980530e36))) (q (q (w 0x1cfa029c6fd0bf6 0x3f403dc41d0636 0x8c425805301d6 0x1bec34786d904ea) (w 0xac4072813f1196 0xfc34d405383e2 0x1a6a09fc0a3060a 0x28c226813308da)) (q (w 0x9d4138828a84eb 0x1d0a13ac0a308ee 0x22ec0da827501fa 0x8c6b6813f1106) (w 0x7c415880e50b76 0x5d209fc05310fa 0x7140cb828b813a 0x8c67680eb04ea)))))) (q (q (q (q (q (w 0x1a3c09f88530b76 0x20b4051887d1196 0x14e15881f100a6 0x1cba09fcced0f4d) (w 0x49c0cbc607107a 0x5343f187730ea2 0x49e02980e50b42 0x1cbc0d9888d0d11)) (q (w 0x1d4416587710e1a 0x1dcc3fb87eb0f06 0x3943f187ef0fce 0x1c42824127824e) (w 0x1c9c038c77912f2 0x49c02985a0829b 0x49c2d0854c824f 0x42c341405380a6))) (q (q (w 0x1d441658a16824f 0x14c0d9c7f70fc6 0x9d6038870683e3 0x1e2427f82550e4e) (w 0x14c072803d0f0a 0xf5438c872a8563 0x31046ca8d970f32 0x39402981f10562)) (q (w 0xee62dd81f086b3 0x51a1eacd3f0325 0x1b241f783d503fe 0x1bf445c863d0212) (w 0xb2c1dc80230592 0x7cc02989c50c4a 0x14c1ac86250172 0x4da05cc1f10b42)))) (q (q (q (w 0x24fa056c0e5015a 0x2b44f082cb07aa 0x7c450b85bb0046 0x22e42fd80a700a6) (w 0xcec01140a78dfa 0x214c34d85bb0126 0x1a3c05380a310fa 0xac46cb80b91196)) (q (w 0x29e0f885a103e2 0x24fc0c986290eb5 0x3cc4f082cb0e0a 0x1bf450b85fb11fa) (w 0x17ec0c940ad80a6 0x1bf43128ce50a1e 0x1c7c621873d07de 0x2714056880b10fa))) (q (q (w 0x29e05c8053014e 0x20b450b82cb0ead 0x14e02980a70ffa 0x29e01e87730b72) (w 0x2b601e85b90ee5 0x11dc29e854916c9 0x1b6c476824d0e5e 0x1f8c3fb87510596)) (q (w 0x6cc02980a70b72 0x1d0a029c0530b72 0x2022053c09315aa 0x1c1a05cc70f0726) (w 0xeb402940c38186 0x39401e814c81cb 0x394364881081cb 0xf43c284ff0212))))) (q (q (q (q (w 0x30e5ba80c281cb 0x396072882300a5 0x4440d3847302e1 0x1494086849b1986) (w 0x42436480af0a5a 0x168442e80450c9e 0x3946cb80a50616 0x252057c053008a)) (q (w 0x2b5403a870904a6 0x16c4251818b157a 0x153a088c053008a 0x17a4129853101fa) (w 0x29408a81890616 0x1140888d97015e 0xda2057c05301ca 0x26c23b845b0542))) (q (q (w 0x1b1c19080b28223 0xa841a040b38b62 0x11dc29e809b0222 0x446029804501ca) (w 0x1304296839917c9 0x1b1c38c805f0e42 0x7643558b24822b 0x2b5403a8063046a)) (q (w 0x31041b041379756 0x2794086856b094e 0x4dc0298045048e 0x1bf42fd863d022a) (w 0x14c0228d970c9e 0x44407280af04a6 0x43602980450b42 0xe6417485310e61)))) (q (q (q (w 0x17c05984c101d6 0x1bf42fd85e90e32 0x2ce02988cb0d1e 0x76c0f080bf013d) (w 0x102411a86a9036e 0x14c403a806310f6 0x11407e8bab15aa 0x241204fc19100a6)) (q (w 0x48c30d82cd123a 0x235c083807502e6 0xb9404f87410a62 0x17ec31e85630166) (w 0x1146cb86fd0bd2 0x394057825300a6 0x1142d0810d0222 0x1ae41eb409f80a6))) (q (q (w 0x2744e086ee8167 0x2eac56a83310246 0xf5c05986c3059a 0x193c37e85fb01e6) (w 0x114072809f015e 0x14c02285a100a6 0x144c0248a368167 0x1b92024c3210a0e)) (q (w 0x16c456a807502a6 0x4340a98740821b 0x3cc02486c3059a 0x14c02286fd0bf6) (w 0x39402280b30b42 0x12604f80af00a6 0x15ac5b98457059d 0x18c11a81d9164a))))))) (q (q (q (q (q (q (w 0x1145d58ad500ea 0x952059c9c500a6 0x2cc39f870309fe 0x27c32786fd0c7a) (w 0x85407280af0092 0x1d437240af80a6 0xf5c07e8ad50a62 0x17ec31e88fd0172)) (q (w 0x1142d886fd0bd2 0x12405789c500a6 0x1142dc80e5013e 0x29c34d404980a6) (w 0xf43c480a31b2e 0x1d9a04fc053008a 0x14c04f871f030a 0xf43bc40498092))) (q (q (w 0x5e440d409f8092 0x14b466c40a3801a 0x24d446985fb1232 0x193441a88290dfa) (w 0x48c0a780750aba 0x2eac56a82530596 0x20b43998757076a 0x27c05180170026)) (q (w 0x14c02280490ffa 0x33dc2dc88248147 0x30bc3998ad500ea 0x27c051800d0b62) (w 0x1240298045105a 0x14e0e386788093 0x2be204fcc0f116d 0xfbc1668a870f46)))) (q (q (q (w 0x14e02980028147 0x29e02980bb0efd 0x4bc3c381df1bad 0x1bf445c87850eea) (w 0x29c3838b090c5a 0x19543c080490ee6 0xf4393876d0212 0x84c33140af8c9e)) (q (w 0x174423f847d0a76 0x2bc3c686df02a2 0x24d448c87850ab2 0x1bec45286fd1172) (w 0x29c38382570bf2 0x1b6c02487730e4e 0x1dd416587810eda 0xf43b985a1007a))) (q (q (w 0xf43b987490b72 0x242c1cd884c815f 0x1dfc50d84790c62 0x93c38385f90176) (w 0x232c36d88f904a2 0xb2c3c0876d0092 0x1d24393803d0eea 0x11e2057c03d015e)) (q (w 0x29c44f40b38bf2 0x2bc01e87730092 0x32e4290817e814f 0x16e405340b98092) (w 0x2bc01e87730172 0xb9c02d86ee814f 0x78404482350716 0x324078860d000a))))) (q (q (q (q (w 0x106c34786411a42 0x6c2d888cb0bd2 0x1dcc3bf8003085a 0x2bc2d8876d0eea) (w 0x2f401e8785014e 0x1c9c057803d0092 0x1cc2002c0ad007a 0x4ec178893b0dde)) (q (w 0x330c05881770246 0x10a40ec864f09fa 0x4cc31d872f038a 0x12423780050136) (w 0x8142a48c3c8113 0x29e02481330766 0x11bc09981c51805 0x2b600280490136))) (q (q (w 0x24ec05680030f95 0x1cbc0e28089014e 0x26c31d846f0266 0x22602480050852) (w 0x99400882a902ed 0x7ec120823d1986 0x150417888e91322 0x26e02480050766)) (q (w 0x166c12b853b0ba1 0x1c5c175815108fe 0x200c3d4875d10ca 0x195434e86eb092e) (w 0x24ec02485590212 0x1534053c5bb0046 0x1534327809b0a1e 0x24aa04dc0050112)))) (q (q (q (w 0x2be38e80ad8752 0x33ec001846308e9 0x77a05cc1090d3a 0x1c5c1658b090c5a) (w 0x1ea43ae885d10be 0x8c05c880310b2 0x22e408486550b76 0x3fa05cc54d0dfa)) (q (w 0x49c00140bd84e6 0x26c05c854d0e72 0x125a05cc0050112 0x16ec01181090d3a) (w 0x19b427640e58a9a 0x2a1c155833705ee 0x252c42f82cd0636 0x200c3d4885d10ca))) (q (q (w 0x15342dd802301ca 0x1af445c81090dd6 0x22404d80b90dfa 0x20645084089800a) (w 0x2fd428e836d0ea2 0x12dc32187f5195a 0x1af450d80a30ff6 0x42437e869d0dd6)) (q (w 0x1f8c3c987ef0fda 0xa04dc64f0092 0x1ea41b940b99b2e 0x195402485591006) (w 0x29a072c1090dd6 0x12410d80e50172 0x22404d850f0c9e 0x20644f340a7800a)))))) (q (q (q (q (q (w 0x1ea440185c90eba 0x2be41fa85f681cb 0xb342e9857f0a02 0x394432859b07de) (w 0x2fd40f1851d069e 0x1ea442e894b10be 0x1bac370880310b2 0x1bf435e88b90212)) (q (w 0x22da072c6fb0db2 0xea44838237003e 0x2014387808304a2 0x17a432088cb0c0a) (w 0x1c743078764803f 0xb2c05e82ac81e3 0x241c38d87050992 0x17fc32080f103c6))) (q (q (w 0x2f637e88b90bd2 0x2e4001810b003e 0x4aa00fc09b01ca 0x29c00f409b8b76) (w 0x1200fc0050112 0x17ba044c01f065a 0xb1c2db82eb122e 0xe1c2ee85e30b32)) (q (w 0x139c2ac85410786 0x28c3fd86e1003e 0x195446588f91436 0x1fb404481090dd6) (w 0x1243f187930fde 0x2e62fb8af8814f 0x1b7426383f105d6 0x24ac67d836f08c6)))) (q (q (q (w 0x28c3fd848b0046 0x195446588f91436 0x1fb404481090dd6 0x1243f187930fde) (w 0x16e400f85b7014e 0x286c1fb40a3803e 0xfbc5a788b70c62 0xea432a869d06d6)) (q (w 0x1c34084808304a2 0x16e43f187ef0fda 0x22400f84470146 0x1fac13387508113) (w 0x1f8c3c987ef0fda 0x7e00f85b90112 0xf14176893b06e1 0x4843a040898092))) (q (q (w 0xedc1d787190046 0x28e0248d1308c6 0x28c49d8a87101d 0x12468984631002) (w 0x156438c83ba8147 0x1bac05183c50986 0x15ca051c0490212 0x24ec1c286db049a)) (q (w 0x22452f80a30926 0x7c02483c51a26 0x2ac2458c288113 0x171427640a38092) (w 0x1cfc18d84c91a42 0x28c01187410796 0x121c2dc85bb0156 0x7c02487f10e5e))))) (q (q (q (q (w 0x232c34786fd1172 0x11fc0ef853a8147 0x166c0a8862d0ba2 0x1d1c0118b0904ae) (w 0x1cec39f87290e06 0x16e439887250b76 0x22e4051893b0db6 0x42437e86550dd6)) (q (w 0x1fc439780890ab2 0x1b6a053c01f0092 0x224051893b047e 0x7c02487f1014e) (w 0x319449984c28147 0x4243a884bf0dd6 0x15643f1806f0fd6 0x10fc08d40a78092))) (q (q (w 0x2ae07e8a6f079e 0x93405583130e61 0x17fc178893b0db6 0x232c34a864f0bd2) (w 0x28c05381090dd6 0x3960028049003e 0x53c13280d312e9 0x2b541d8809d0156)) (q (w 0x12400280fd1756 0x1c942ad873681e7 0x1d0439885bb0046 0x1a5404480f301ca) (w 0x28c00f80a71196 0x7c05180a70b72 0x1c143cf872281cb 0x94438787150eaa)))) (q (q (q (w 0x652079c93b0db6 0x200440388090106 0x241c38140ff8e1e 0x3c405e81e301fa) (w 0x8c079821b01fe 0x224024864f0b76 0x1400f80a701ca 0x16e405185e90c82)) (q (w 0x7e00f80a3014e 0x1a941c681850865 0x76093801d1882 0x22600286bf0091) (w 0x9940a7804b1a81 0x2bd456a80ab013a 0x14841eb80fd1756 0x124093801d0112))) (q (q (w 0x7600f8045000a 0x7a025cbab0a9d 0x15ac0c440899046 0xe2c4c186570696) (w 0x16c432780d10006 0x1d40918d231b2e 0x153c5d58ad500c6 0x232c34a8089008a)) (q (w 0x22600e801f000a 0x24ec5b086ed10ad 0xfec689871908c6 0x2eac56a812300c6) (w 0x16c400280490fe2 0x22400e801f008a 0x31046ca8904803b 0x300449d8be10dda)))))))) (q (q (q (q (q (q (w 0x344c1e2846300be 0xf5c0248045048e 0x22400f8005003a 0x29e43f883d6803b) (w 0x1240858d9702e2 0x22400e8005008a 0x311445d401d803e 0x1200fc881110e)) (q (w 0x93c05940058a9a 0x22dc1d08a111216 0x1fbc3c9897d122e 0x1f8c3a887ed000a) (w 0x1fc43974005803a 0x8a002c0050092 0x25f406380cf14e2 0x277c347820904f2))) (q (q (w 0x55c09688cb0db6 0x1d4416580050fd6 0x743f187ef0fe6 0x1400e85a0800b) (w 0x7410a801d090a 0x1f9c00685a2800b 0x36a200ec0051036 0x23f4126857514c6)) (q (w 0xa343ab86fd19ca 0x8c41280490ffa 0x30bc00287e70b76 0x3401e87790852) (w 0xa343f384b90a1a 0x12600280490606 0x48c30d856b1051 0x157449d87331756)))) (q (q (q (w 0x743fe82f905fa 0x1f9c01e87790026 0x12024c049000a 0x2b54600405f85be) (w 0x1b9c1c5839900ea 0x205c02f882906a2 0x209400e83030092 0xf43bc85bb0046)) (q (w 0x1412580050fce 0x19ca00ec2a5000b 0x8e00286f502ca 0x1fb450c85c51475) (w 0xeb408486c90fee 0x1432785670a5a 0x1fdc14b87ec807b 0x1a7428785c9075a))) (q (q (w 0x1b6a024c1090d92 0xb1c300824d075a 0x140fc82bf058a 0x12602487f280bf) (w 0x17c024859107e5 0x2af201ec005007a 0x1b2426f856504c6 0x934035810900be)) (q (w 0x15c42968243000a 0x193c2b382ef07e6 0x1684002803d03f2 0x20bc5ea403d807a) (w 0x136c2998c9c8093 0x290444b802b1432 0x42436484ff11d6 0x1fcc26486fd1172))))) (q (q (q (q (w 0x172436a87ed0fee 0x1fca015c03d075a 0x84202fc7fb0362 0x2263fa818115ce) (w 0x1fda051cd3f07d9 0xae01e802b0112 0xb141c788891765 0x1e32044c00515fe)) (q (w 0x132444040a78362 0x2ce13d80048157 0x1205ec27f0009 0xb6c00240d18502) (w 0x3c60fa800481cb 0x12079c1fd0009 0x16cc00240ff83f2 0x4460a28004821b))) (q (q (w 0x1208ac1430009 0x4f4002411b8282 0x4b615d80048243 0x12097c2b70009) (w 0xafc00241378272 0x4ee16180048273 0x1209ec2c10009 0x740f64141858a)) (q (w 0x51600e82768287 0x120a3c01d03d1 0x7bc002414d850a 0x5460fb8004829f) (w 0x120abc2870009 0xad400241658506 0x62e16e800482ff 0x120c9c2b90009)))) (q (q (q (w 0x248c00241a79242 0x76e44c80048367 0x120efc6350009 0x294400241e1965a) (w 0x7a61c7800483c7 0x19920f6c3970009 0x2f4400241ef803a 0x7ce59c800483e3)) (q (w 0x120fac01d177d 0x101400241f787ce 0x7ee3a7800483f3 0x120fecc2d0009) (w 0x26d400241ff8b3e 0x84e26f8004840b 0x1210acc910009 0x2eb4002421b88d2))) (q (q (w 0x95665380048483 0x1212bc4890009 0x12bc00242678922 0x9e63e6800484ef) (w 0x1213dc4d50009 0xb64002427f89c2 0xa0e28c80048503 0x12142c5ab0009)) (q (w 0x1bc400242878a5e 0xa5e29a8004851b 0x12150c5370009 0x360400242a58a7e) (w 0xaae3fc80048553 0x12156c80d0009 0x2bc400242b18a86 0xade2a58004856b)))))) (q (q (q (q (q (w 0x1215cc5450009 0x9f400242bb970a 0x58e0b1800484fb 0x1215fc5470009) (w 0x157c00242c18a12 0x1ae03580048587 0x12162c5af0009 0x15dc00242c98ace)) (q (w 0xb362be80048597 0x1216cc5cd0009 0x173c00242db8b5a 0xb963ec800485bb) (w 0x12173cad30009 0xd6c00242e98d9a 0xbde2a8800485db 0x1217ecb670009))) (q (q (w 0x2bec00242b38566 0xc2e5c480048607 0x12189c5f50009 0x185400243318c02) (w 0xcee37a8004866f 0x121a0c8ab0009 0x21cc002434f90c6 0xd6e30e800486b3)) (q (w 0x12023c0470009 0x188400241498292 0xda6285800486c3 0x238a1b7c6470009) (w 0xfcc0024371803a 0xe1640e800486e7 0x121c3c6490009 0xe4002438f98ee)))) (q (q (q (w 0xe5e1fc80048073 0x121c4c3890009 0x7431143af95fe 0x89611280048763) (w 0x121dac65b0009 0x19740024187830e 0xbbe17780048773 0x121ddcdb10009)) (q (w 0x176400241cd839a 0x1600580048787 0x1b6a005c01d11f5 0x161200ec2090416) (w 0x82606380c90c86 0x1d9a00ec01d03dd 0x21bc430888b02aa 0xfac1a743d58f76))) (q (q (w 0x18da1f3c3b5021a 0x25f426243eb84c6 0x5543a8402b8056 0xfbe3c987ef0ff6) (w 0x29400481510135 0x24f45ff82d087e3 0x16ec15180eb0202 0x7141f88123025a)) (q (w 0x3142168c5a1014a 0xfc642f885d1a7e 0xb442d086fd1172 0xb46015806b007a) (w 0x2640b38abd013d 0x2fc42f4861f00ea 0x240e2809b0246 0x22e41f880a5000e))))) (q (q (q (q (w 0xb442d0806b0dfa 0xae1d6803d0056 0xf63f4842d1a4d 0xd8c132849908bd) (w 0x3fc072848b0af6 0x2c1c3fd409982a2 0x1f544b2409f8c86 0x26420680ff058e)) (q (w 0xb460158187027a 0x3e4021843d023d 0x10e31581510e5e 0x64c0a881150182) (w 0x1e1a07cc02b0b6a 0x1d40b38785118e 0x15ec3c585e70a5a 0x764015818701f2))) (q (q (w 0x45406085e90c3e 0x3fc091819302a2 0xb443f6812307de 0x1fb44b7803c81f3) (w 0x25f41a782d18796 0xd3e07f84cf01f2 0x99418e85d71599 0x25921f8c5a70af6)) (q (w 0xfc424b846f07d6 0x1fa401e83cb0b2e 0x42434e819312fa 0x45406088cb0d1e) (w 0x133c07c8151069e 0x1fb407f802b030e 0x5445da83b48183 0x3e607f80c1025a)))) (w 0x4ac144817f0085 0x3fc09681510012 0x87 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,126456119214177),(2,9334876754598251790471),(5,896300930824261701660527640582),(8,810742502202130478),(10,98967590600851),(12,657604719695413264),(14,1697294127158649765894),(15,76170960747844225811013670),(17,47523592668805978374303172069622546446),(18,3724370105957341653705348326808294437081923656),(21,72544035688078382950760494),(24,534855084482477764892679110800),(27,8892371099301103083566),(28,129202750808110),(30,12618608891991587299410),(31,1058469619772219438),(33,42041723969688821357824020670596407342),(34,1490977),(35,711648458804830238),(36,5132043911671826842771677682745459),(37,1008906932516503585),(38,68009751991583457846370444),(39,9335110970919221829746),(40,2332732150294759442171190384525343),(41,8892366572057344614446),(43,2332724721747608004249684594130975),(46,492749472607353340171003205864823172988960),(47,76170812957713906084438058),(48,104580717184511244448808986),(52,96768432128015),(53,131953677172782),(54,70730241085224981237751855),(55,14564114547),(56,1013396787845799966),(59,34760417793609769295298591),(60,1139543211641512051),(61,103371644061192990199832598),(62,3691708067332390294966706461261856),(63,130869909533786226404089873),(66,2535548802670448782249523002073094),(67,100955857984391784306040843),(68,70730240941108692509417518),(74,4169428079254102736910),(76,42041723969688821616046912506413604910),(77,70730240945603495507083379),(78,87420772114478),(79,111834936527335117130981458),(81,7261672158231044874222182295330849),(82,1080990366688133217),(83,623969536612966538943433883678),(84,134702188298408),(85,9298194909241348546659),(86,53332152680465),(87,8633724803123038052384),(88,94018043199622),(89,12282405043),(90,1139532212363747361),(92,30226244885683269959802914),(93,8892344040315849678878),(94,12148170899),(96,38219848680843926144823864670934122528),(97,391232577913118867024146456606),(104,12148170866),(106,1080987615492989040),(107,307043890308155357140560953378),(110,134702389682331),(111,13355960682153648021546),(113,8855491124144945102947),(114,16980091061),(116,131956496031856),(120,15772000427),(121,15771984011),(122,901329760961728956335557140556),(123,68722698215453),(124,38219848680843926144792332325106335776),(127,15771983918),(129,7969961824273598414983),(130,130869909538296972857040910),(132,413),(134,873796743262683250),(135,824246153117778006),(136,14698111115),(138,14698111123),(140,7969898747490334834823),(141,14698143899),(142,68009604498687414991224968),(144,10671579275),(146,119989577382466984753070152),(147,100615985356846),(149,70730241085215083955568755),(150,12013887643),(151,12685041819),(152,409845160357314579),(153,96768164479022),(155,10671579283),(156,12617924778),(157,12617859226),(158,12617924762),(159,6937123870436884031633703570169878),(160,11946770586),(161,1342130966025822218),(162,20535730194),(163,1342097980676988938),(164,139103321907373),(165,1135035755199684683),(166,12282388594),(167,11611234350),(168,11476754478),(169,563013182924087356),(170,37782621648639761320222746),(171,12013690994),(172,76473450479738443814740082),(173,12322888952684684238855),(175,1085496718316118062),(177,9335106444225487724591),(178,12282388627),(179,1288047087694594062),(180,1288047087694561294),(181,104584702257691367991140371),(182,716157013214765191),(183,1761432),(188,131953677353057),(190,1139534413803470993),(191,12685041835),(192,9297978731511298220092),(193,1008926173902356513),(195,1085493966248714286),(196,128657893703713),(197,16980091053),(198,80273610948643),(199,111230030877612750159036477),(200,166042362306595),(201,12684976283),(202,481941791085092878),(203,68010157901025561276571674),(204,873792345753075846),(205,873796743799586950),(206,124804368777350),(207,222108060057634),(208,873791246241448070),(209,873793445264703622),(210,873797843311214726),(211,10671562899),(213,76473229073770815925444802),(215,14429708334),(216,4612203994514123972650),(217,87421577379930),(220,7464233777429623068103404421398560),(221,161635054706694),(222,100616656707630),(223,92919940833326),(224,127004935774254),(226,100616522227758),(227,100616521916462),(228,127004801294382),(229,126450682568735),(230,8671005642622873157678),(232,626468390340871114055342456947),(234,1139543212648169641),(237,139103993299117),(239,93468824330354),(240,12617859219),(241,120410617757835),(243,9298122862643030794272),(244,819739803905843246),(245,583942155996585598118379497838247522975750),(246,9335106441476708581423),(247,1697298636805591089158),(248,120409141100703),(249,106665245663386),(250,1008893738108371040),(251,873801693615439918),(252,1058470171876868142),(253,139103992914035),(254,129203757498414),(255,95118091730990),(256,886435798775263908915116384346),(257,1053936882281431087),(258,14429708435),(259,309520072802662002024380063776),(260,111834272426507672301527059),(262,981863890114248736),(264,138554572169244),(265,100617327837352),(266,129207314825355),(267,626470506329990310133056618610),(268,8855504637149830373548),(269,7453304329637901213742),(270,3948053617577990176774),(271,72846451646454874437771458),(273,747804643539458836346993467398),(274,15772180526),(276,9335133488917357404207),(281,91280651690958685013925930),(285,97318256042030),(286,97318255845422),(287,83572547788847),(288,120410080772243),(289,96768433111086),(290,626470506293123857879939080396),(291,1761313),(292,3724368744993824620562818228358145883599159310),(293,1892547),(298,139100369076378),(299,103365704048686),(302,123709756260385),(303,97318390079534),(304,8855473039376483287072),(305,97318121644078),(306,132503030800430),(307,8080547699380926505006),(308,8892141388778314014750),(310,797231703320035375),(311,131953543487535),(312,131953543487632),(314,1013396787844857872),(315,1058437181629063214),(316,986405975736017011),(317,7158183477944901484590),(318,100616723710103),(319,626468389196880210121209200687),(320,7158183477944901517446),(321,100615985455150),(322,87421577379868),(323,846769099258085422),(324,819754100241612915),(325,87421241876526),(326,138550546153626),(328,9335043393282626437235),(330,62128916914208),(331,1053940179675463727),(335,626470506329990310133056618611),(336,70729318477786623937232943),(338,1058465771481718830),(339,69521499593432349992026158),(340,129207784521867),(341,100616723710066),(342,846776797584769139),(343,76473450475234845865468019),(344,129205233991726),(345,120960977658003),(346,129204562944139),(347,129204562903086),(348,1058470168857100334),(349,128657558528147),(350,9335137998013872963760),(351,139104060088490),(352,1053945678844493871),(353,58639396270920619204329518),(354,134704872505458),(356,129758144512046),(357,1139543212648316974),(358,1058452577677869102),(359,1080987620392665232),(360,1035951073960550582),(361,1139543212648005808),(362,62128917127200),(364,1139543212648120366),(365,129203958825006),(366,128657558495279),(367,1925315),(370,12617703571),(371,100616723816602),(372,8670789457197181001843),(374,1139539913039519790),(375,8670987648568080523310),(376,1139543212648317146),(377,76473598062698233685508211),(378,1288079523354763275),(379,8855504637148823732339),(382,129205234032779),(384,4169414546461900931103),(385,120410617757855),(386,8670956120620299018355),(389,139103456174248),(390,623994323614131752908215287838),(391,1139534415480955025),(392,557135886064202096774431907871),(393,986388934379495470),(394,4612203991214515216415),(395,66194370739048437453832234),(396,1657386792527921199),(398,9335137998562622144688),(400,1139539363686473843),(401,132506990485680),(402,166029410197518),(403,25840670990362),(404,1139543209493766259),(406,15503450158),(407,12987642818570169884704),(408,8080547706528154738734),(409,9663946783),(410,9298244509318174744777),(411,8892154900677513232430),(412,1558330689396105290),(413,819748601005752435),(414,8634058098082430205982),(415,972888031102181511),(416,132506923581613),(417,7018293122932747845498288541982746),(418,1288136706213797902),(419,107212785967135),(422,2089335806503787954629580826001414),(425,170160293181962034983775755310433935966214),(427,43985163116575),(428,1139510772894089331),(429,96766755168302),(431,8855491097758612021279),(432,1058470171877122094),(433,128656552321162),(434,128657491845258),(435,8892393609601316421777),(436,1099007516392710258),(437,53331481591822),(439,71031549932690281230909486),(440,229702273901608966),(441,1135039063265132590),(443,824242854582894678),(444,1134986277444845600),(445,819734300240240682),(446,8486511180838037700742),(447,1504261105521393678),(448,1139534415615557826),(449,1049465718582886446),(450,824253301084438678),(451,1135036310257614894),(452,1058472915756965934),(453,56630687907854),(454,7157994304219489812526),(455,139104395952301),(456,1013429227600052418),(457,111233499189736339107340305),(458,3172993115710965235718),(459,1139534412393635886),(462,1040428282355720238),(470,15033679905),(471,12148097178),(472,145657968881091017273216736961363590660106),(473,1139543212312338478),(474,873792345753042990),(475,1139534415212855441),(476,7158183462000640540718),(477,873798945037435014),(478,1080990366620311584),(479,563013182923956284),(481,129202952192046),(483,1008927826593251472),(487,1085491219483205826),(490,9298240000213001699354),(491,10201727009),(493,12470404365078758055954),(494,282280555386464868729455443995),(495,15906463915),(497,76472638683373868250513522),(499,4584366846801696243785426157846574),(501,92918464438318),(502,1035951070201561121),(503,1135007168165314586),(509,648596970684858415),(510,1013429226861772953),(511,8892141388778313203742),(513,7158129427602614665262),(515,1085491220020101314),(517,1062963870932803631),(518,138551150084265),(519,12619077197077225750535),(522,58830449360938),(523,202317723639905),(524,347),(525,56630755123222),(532,1085460979356147758),(533,14315123814493904920648),(536,810744701494034478),(538,58830046847002),(539,98968060395688),(540,72846488530935822803460304),(541,1823976541990764550),(544,15054128499942016950304),(545,1013426478418247825),(551,12765664863547799822362),(552,1558296054712582170),(553,1558295504352788506),(554,119852807495711),(562,1085460978416599086),(563,126999700627539),(566,87420772081710),(567,132503030603822),(568,96767157788718),(571,87421241925678),(578,1892466),(581,1139543211574403187),(583,8892344074404938547394),(586,563013731606028348),(587,12987642814168969175072),(590,9335065917878033440783),(591,284756435760210560451598303238),(593,123155504037921),(594,93469830922286),(595,76171182131329593450250374),(596,34155843964615892427595790),(602,1585320401323032608),(604,1085468126920122414),(606,104580385368306145383096346),(610,131956429471926),(614,9335137998015349604466),(615,15705358563),(616,1859767),(617,15705333875),(622,203417369485362),(625,1058470171943985198),(626,1139534415481421978),(631,1058466873409265803),(632,109416420787298209658462250),(635,72846525437937515333238830),(637,59380809293866),(641,107212987293711),(648,8634085152665811779610),(653,58830448975883),(656,1085491218274721838),(668,8597218666330316947502),(669,4132561623149539852322),(670,87421510361134),(678,12215115822),(679,15033630753),(681,1080994218401956012),(682,1135037413930541228),(683,132503030833198),(688,13086498847),(689,202317723639856),(695,8043591158639566766235),(700,9335115480016474161266),(701,98967590625448),(705,70730646931578211273465906),(707,16443531378),(708,16443400306),(710,8486322025807008301102),(711,15235440754),(712,15235178610),(713,14161436786),(714,124808731189362),(720,1499250),(721,12282019937),(722,1139540462795399282),(728,704545),(730,126458199982195),(734,1103499570611110003),(741,623992510004023387682637668382),(755,1085460428459401262),(756,432),(757,1751918947952836614),(758,10552357344461029892122),(759,7626473246915828768984949636587554),(760,1841990940500246534),(761,1085494515199189038),(763,1824012830304206920),(764,224856839127074),(766,3514655),(769,8671005642624953622574),(771,819734299166367770),(773,69521278372114504304230430),(776,8855491084563197567006),(779,3383583),(780,819752442114867231),(783,3547423),(786,1080943079433035808),(787,1085462629361762350),(789,626470505739608931382236455027),(790,3186983),(791,1085466478256726062),(792,53332488618016),(793,3186987),(796,3350827),(798,3481903),(799,2951812344557387202574),(800,3547439),(801,1053968768856645731),(802,3186995),(805,916151799441246122774821748752),(807,15436898419),(808,270241818246037521),(809,5387097863744825712655),(811,856722215074679958388804870170),(812,12685025312),(815,3547457),(816,8671005642625155178542),(817,1837523629186318408),(819,38883610500587131282834009228111503366),(820,3318099),(821,31133529415584817518624778),(823,80273610948709),(826,594254743876049161220111196174),(827,1035908187906162790),(828,1085458779393286190),(829,199027308847139),(830,58829979648014),(831,3514703),(834,1085494517749325870),(835,12765628837499559452698),(837,123160135155913),(838,14315236406130769149984),(839,3514711),(840,119856431841313),(841,3416411),(842,3514715),(843,6715330999843625779233),(844,1013430325702017057),(845,1080944184179867760),(847,37783175050993862202327072),(848,9335043409776911671411),(849,1013431426891710658),(852,1053922586415644778),(855,7158160953350030573706),(856,3449191),(857,132506990739537),(858,213858098929670),(859,9335115471219240435867),(860,76473229073756517844279329),(861,3416427),(862,3481963),(867,1139534415279964305),(869,1666400589322010674),(871,50032745693198),(872,1585329197751697440),(874,72544183289055314472419360),(876,3449203),(877,4026925088),(878,70730278001254219290083443),(883,481941791085092944),(884,10604445729),(886,68727195009084),(889,1139543211977146562),(891,94018915745931),(892,68727195140188),(893,420),(894,424),(895,517970588104065111),(900,1008893737302343713),(908,1139534413803233425),(912,1139540462862540915),(917,83572682735750),(934,70730204047595803461214239),(944,72846082621489861283414185),(948,1135039055345377392),(951,15101198429),(965,1139540460714754163),(968,76473413581726354863652979),(970,100065357152390),(982,98967590600871),(983,58830046847058),(991,76473229073769164979773555),(992,9298244509318174343337),(996,114857250986236469561704508),(997,9298167939320630739004),(999,2312442312143882537840047045541915),(1002,11878760480),(1007,1139543211977056371),(1008,2312442312143882537840047045541906),(1016,1085491219952844953),(1036,4575283464424082759714),(1043,111829881547431942942285874),(1045,1080963970153963552),(1048,856725237389422654143160631322),(1049,819681523614875679),(1054,1013430325701976209),(1058,72846082657523057020125360),(1061,1666451723256750181),(1066,70730646661362233630933022),(1069,9335065931621728469106),(1080,1072086298937728802744458010638),(1082,8080637785666051260531),(1094,563008783400542234),(1097,12322934004627232448586),(1103,10604380193),(1104,2213820975621899239441),(1112,118207299010694),(1113,109415904228889360551731242),(1114,50583642456090),(1116,3481959),(1117,517972787932479526),(1118,3689560502618242146321),(1119,1053962170175938590),(1123,517973337956999210),(1124,1080983764853334109),(1125,428),(1126,8486484121854327742506),(1127,284758551601791844287768707086),(1128,1053942375611326506),(1132,123155906691105),(1135,15503933530),(1140,1139543212648317130),(1142,819734304602423328),(1146,963850593868234838),(1148,3514721),(1150,3481935),(1152,17594266599438),(1154,1134987379708313724),(1155,166029410254865),(1156,68722698223645),(1157,53332488683552),(1158,9335137998015349260457),(1163,123159665098841),(1165,50030933434397),(1170,1666400589322141746),(1173,53332153073696),(1178,416),(1179,121508719665298),(1182,17594266632214),(1187,8633787858466026315806),(1189,8634112177563386011744),(1190,14228545685),(1191,1008926169741123611),(1193,1085497268004847784),(1197,138553499271261),(1202,76171219020333934464827560),(1203,87421510361227),(1211,1134993975368638494),(1214,1761394),(1215,2213825487468602064910),(1221,129207784136843),(1223,129207784038539),(1224,1139543212648317098),(1225,1139544862318485724),(1226,116009148301459),(1231,139104060407989),(1235,63779392733266),(1240,1085497268072218825),(1243,138553095626845),(1247,63779258556504),(1250,131951059410991),(1260,563003285842886688),(1262,1914056233065988110),(1265,15101264077),(1266,123709421101208),(1271,1139539913039519898),(1272,1139544861244612796),(1277,563003285842837578),(1285,9298244509318241820880),(1287,12987192454206232166432),(1289,716157013214765195),(1291,62126433886240),(1293,193520556646432),(1298,284756435538809090376894529542),(1299,1504255606821888014),(1302,15101263953),(1308,106394770266968808303108128),(1309,62128917250080),(1311,130307229155533),(1313,109415830275258438956933162),(1318,120402764980251),(1321,1139540463198101692),(1323,11806735941475158581280),(1324,409845160357371918),(1328,96768432914478),(1329,96768431890447),(1330,1288047087694594065),(1337,12765709907790410276893),(1338,508960089575907360),(1341,10671538191),(1343,100953940049995807582715918),(1346,9335137998014879834326),(1350,409868250168680467),(1357,12765628837499559469085),(1364,1585320401255899168),(1371,1139531664017686696),(1373,13355960682703672369243),(1374,131956428898385),(1378,87421443252359),(1380,100615985512595),(1386,100615985504398),(1391,100062068449371),(1396,321),(1398,1558304301117038618),(1401,1747451634289860642),(1402,132506252288153),(1403,13429788193594314203180),(1404,1819509228327788578),(1408,100067639132328),(1409,16912924733),(1412,117277610869219154427379729),(1426,1058470171877130378),(1433,10551947455322220896270),(1440,138551150141612),(1441,873796744135131270),(1448,1135039063399309484),(1451,100066161713167),(1453,63779392602162),(1456,517964540790104090),(1461,963870386017198219),(1464,916146359274931756155043266610),(1465,129207784546474),(1466,86871082655759),(1467,1504258906229702670),(1469,25840670990358),(1471,123153691705405),(1472,1058469622188712090),(1484,711653962940539014),(1485,1504242962169978911),(1487,1035914781552861214),(1488,810742502202261534),(1492,9298244509318241452204),(1493,100615985512601),(1497,1053962723422060682),(1511,8634062633022300250250),(1514,9335151511563211866284),(1516,7505070978810781671668024774901776),(1520,138553566380233),(1521,12765664862997775466522),(1528,93469629595694),(1531,9298140884736309698590),(1532,14315231909132372639788),(1534,76171219020333935337275560),(1535,123159664853081),(1536,1013427577862815896),(1538,126458133012614),(1539,1135035763588563019),(1542,963857188186169374),(1543,824245599737683998),(1544,193520556802121),(1550,131953609941073),(1554,1085497268005109960),(1556,1053963273782313164),(1559,107212048482320),(1562,13208386729564038815782),(1563,1134986279256858705),(1564,79171347423260),(1565,12323438472114914017294),(1574,15100256337),(1585,100615917846558),(1592,121510666264731),(1593,12322888959833321889823),(1597,124806650757288),(1602,8634089657373004750986),(1605,12683968544),(1621,1008926170479853643),(1623,8265123210014256840797),(1632,222109200908327),(1637,104580717454776701725368346),(1643,1085497817425477809),(1651,1085496717511073962),(1653,4243188036150669582362),(1654,12618090917005437362198),(1655,100065222057999),(1661,1585320401323089952),(1663,1585320400987488288),(1665,76473450479738995181224081),(1666,824256599686324359),(1667,8634112174271494750222),(1671,1139543212648169648),(1672,86871284777103),(1673,132506252443793),(1679,1080950779504091151),(1681,15033565217),(1683,12618608874393092939858),(1688,119857371897991),(1695,13208386732862775025751),(1705,9298244509318241558704),(1706,9298212975316300472413),(1716,8670956114573656211590),(1718,1080990361923018823),(1731,1080950778497736734),(1738,120407194738827),(1739,100615985438855),(1755,1135030265761988697),(1756,9298212923639857995875),(1758,1080987070233444441),(1761,12322934004627232448526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c2cd8db91101 0x1bec5ad86d90b0a 0xac07c8bb30796 0x4b4139815101fe) (w 0x25f416840438182 0x30409680431766 0xcc2021c0ff02a2 0x4e40a082c70faa)) (q (w 0xac41d782e08183 0x1a74018832e81f3 0xc61bc8109084e 0x187c3bf8a650e2d) (w 0xa3c2da85e90062 0xa2423782650072 0x45413384590336 0x14ac06080f90246))) (q (q (w 0x61c32782cb09c6 0x2642018c0430056 0x197c17540f98616 0x1a9c24b87ec8597) (w 0x3e44be87e90596 0xcc4126846f04ca 0xb4609c8141058e 0x35a410a858f0551)) (q (w 0x90c20181bf06de 0x3440ab862f086e 0xac0c3803105a2 0x196413340318086) (w 0x10c01880890553 0x283c213810285a3 0x118c084869d1216 0x61c55b862b0b6a)))) (q (q (q (w 0x66c3f683ef051e 0x9941688139055a 0x44408a826708de 0x10c01580890246) (w 0x164c0f140318062 0x29840df81a100ce 0x55c31784370486 0x10c01880c101a2)) (q (w 0xc6022802b030e 0x2192021c1e710c9 0x193c17740c196fe 0x3fc15b82ab066e) (w 0xe40e282a28207 0x4e407c82e1034a 0x45413385570426 0x3fc25c81030222))) (q (q (w 0xd8c120812a81f3 0x40e24581510132 0x16ec08182e70485 0xa8a0abc0f90766) (w 0xaec0dfc965037a 0x5442dd812b02ca 0x78e0ab80f9029e 0x9cc4a5892510c9)) (q (w 0x78c0a08243038e 0x3e437d86d902ae 0x84c645813c82af 0x55c126855704ca) (w 0xac1d681578b42 0x11c415141c78062 0x100c09683b5038a 0x78e01881c7022a))))) (q (q (q (q (w 0x3ac080893d0e4d 0x48c11d83b50546 0x84c0e38115075a 0xac0f182650aae) (w 0x4541be80050062 0x9942ab81c70222 0x406015803103c6 0xcbc24b83770709)) (q (w 0x1d720f3c1090d3a 0x4e207bc77f01ee 0x79c07b4241858e 0x9942dd81010086) (w 0x78c126855708de 0x4541be81c5075a 0xc401581c70222 0xc605e87908057))) (q (q (w 0x4ea07bc1810fed 0x4063fa80f7058e 0x1a743688adf0fd5 0xac1d687f70212) (w 0x16441b941818fda 0x78e52187f2838f 0x4e20f3c98b03f1 0x214a0f0c1e10092)) (q (w 0xf4c0f3828f8402 0xe408b42d18c9e 0x79c0f481f885cf 0xcbe546800a85df) (w 0x16442bc8c71056d 0x26442a082d90c9e 0x193c17742d981fe 0x27642e1820685df)))) (q (q (q (w 0x1fec3f787eb040f 0x60416c850f0ab2 0xcc61d687ed0056 0xcde0c385391751) (w 0x1fac3fa8a9b0ea1 0xcc401588cb0d2a 0x1b04092805c869f 0x2aa428b80f5041e)) (q (w 0x251c06f8a1b06a2 0x1e043c287870efa 0x1bf434e86bd069e 0x6042ac802b0212) (w 0x199a02ec5c90662 0x286c1a88aa9081e 0x1fa43c987f5122e 0x1a3c33f81090d3a))) (q (q (w 0xf43f583cd1196 0x25f43f488cb0d1e 0xcc4015805d0ee6 0x82c31c8146807b) (w 0x78c17a8441092a 0x1fbc3fa87fb0b36 0x1a742f4861f0fd6 0x1dcc37e86bd0212)) (q (w 0x176198802b007a 0x2a344fd842d0fc1 0xd445548a1b13b2 0x1fbc3fa87eb0ff6) (w 0x1f3a07ac1090d3a 0x242c67d8c111552 0x1df45fb833d00c2 0x1a5402e80f50f02)))))) (q (q (q (q (q (w 0xf408488cb0d3a 0xf63f683310056 0x221c60384c9065d 0xbd437e86bd1102) (w 0xf202ec5e90c3e 0x263c1e1403d808a 0xac32781f903ce 0x80207ac03d0b42)) (q (w 0x1ac37e88b90b76 0x21c546801c824b 0x17a430f835101be 0x1bf435e88cb0cfe) (w 0x76052801b00d6 0x1b441d3842d0049 0xb5400e826106a2 0x105c465867f0d3a))) (q (q (w 0x49408486c900d6 0x1e1469f8c62803b 0x22e42e486d5003a 0x1b42012c06b0dfa) (w 0x94186801d1aaa 0x7603581090d3a 0x742d880a30311 0x7637e88b900d6)) (q (w 0x20da012c0af1081 0x15a043c715015a 0xf443d74057885a 0x17c42f586630856) (w 0x2aa417a8a1b151a 0x9404383510cf6 0x1a742f4861f1096 0x1b6437e86bd0212)))) (q (q (q (w 0x303430540878df6 0x14c00d85bb010e 0x7402988d90006 0x7607a803d0056) (w 0x2c046831f0d9d 0x1dc2d88a8d05ea 0x212442f894b1956 0x1dfc42e88590f52)) (q (w 0x1bf430f86bd003a 0x168401580f50bd2 0x62c12b400b807a 0x1534005401d802a) (w 0xa1444681b28057 0x294153403d8246 0xc4c08d815700d6 0x5da029c02b0016))) (q (q (w 0xc043c10b08da 0x20dc34387588147 0x49c1be40a59082 0x28e0518121026e) (w 0x1bfc27685bf134d 0x168426488b907a6 0xc6c424885f0dfa 0xa94056c83910ba)) (q (w 0x2c0d780530146 0x2b542a740538056 0x2c01580530e12 0xae09f86768017) (w 0x48c0d98caf089d 0x1c52029c1370242 0x28e1d48737158a 0xed2057c05311e9))))) (q (q (q (q (w 0x1d8207ac0ff179e 0x13942418b5104c6 0xfa415980150142 0xf0c5b982c90572) (w 0x3d4044833b075e 0x193c00585b503d2 0x121c350845e8113 0xc5c36580aa81eb)) (q (w 0x3dc163813d04e6 0xf8407a81d90fea 0x1bec36c83cb0016 0xcec07f812b1766) (w 0x2ae044800903d2 0xd2411e823b0075 0x1a8c2aa8a0b0646 0x108405583cf091e))) (q (q (w 0x3d40a78423083e 0x3fc0958bb307c2 0x224004833b03d2 0x163c271403b8016) (w 0x8841c34089842a 0x2241b780350486 0xf0c15b82b110b6 0xf9a044c00b01fe)) (q (w 0x73c00840ab82a2 0xebc0ff8a6117e2 0x2ac2c981408023 0x3d601d8089099e) (w 0x1184092c0670021 0x77c0a0819b01ea 0xec04484cf0156 0x4fe642845e81eb)))) (q (q (q (w 0x109c23881190e5d 0x1fa4465868f1a4e 0x4fc35189370faa 0x232c3478d27084e) (w 0xf2c004813d058e 0x1fa404480071766 0xec07a800b12fa 0x3d40038bb30b26)) (q (w 0x1e4201dc03b0112 0x5f4476408982fe 0x1d820a3c2c701eb 0x55e3178425180a) (w 0x29e3c280a70f0d 0x213c42b81b110a1 0x25940e981328303 0x76427841899752))) (q (q (w 0xec17786fd0d7a 0x6060c088528363 0x1e143c380df0ef9 0x51e0a380e881bf) (w 0x2c0d8833b0276 0x6c401d82ef0202 0x3640ab801c839f 0x16d41c8800901c2)) (q (w 0x1f7c19d83af0282 0x33bc52c41578016 0x11bc3b987eb0ea2 0x6c40e78157066e) (w 0x23420abc03b05de 0x51c1da41b18436 0x34412a41478772 0xfac1af87ea839f))))))) (q (q (q (q (q (q (w 0x2c01d80ff028e 0x53c0ab81cf0af6 0x74e38c8726828f 0xbaa0a3c1470ee5) (w 0x77e3a887fb05ae 0x1fdc3f581b10ff5 0xec1b2814703b2 0x13ea0a3c15101fe)) (q (w 0x1e1c3c6877d0c22 0x78e12681de8363 0x1fac3a8849d1665 0xec3b988cb0bfa) (w 0x4a43a841f98016 0x232c2fe81670fd6 0x1e1445f838a8253 0x1fa40c480750252))) (q (q (w 0x994645828683ff 0x25f40fc81ff049a 0xec07f814f028e 0x16441b0414782ae) (w 0x5041d7818b086e 0x50401d81c70276 0x1fda0c5c157028e 0x7e616381c781ea)) (q (w 0x1fd43a88a730ff5 0x232c34a81ff8fd6 0x7e410dc7730403 0x4ec01d800b0316) (w 0xe64683418b828e 0x14e403a83610aea 0x442c6897d0b22 0xebc0a0818b0c5e)))) (q (q (q (w 0xee01d8157028e 0x17e3fa805f0fed 0x28fa053c0a70f11 0x121c2f182f700de) (w 0x78c0c4405f80be 0x42432a816700ea 0x51e3b988cb0bfa 0x2c02f85b5055e)) (q (w 0x64c0a781d90246 0x13c20abc0ff0076 0x3fc0ab86fd0d7a 0x6ac2da415783b2) (w 0x87c25d418b8016 0xdcc27b856d0b6a 0xb2413384570316 0x62e327800b0a56))) (q (q (w 0x16d20d5c1c70015 0xb1c0d587df048a 0x2c24382910272 0xec0ab818b022a) (w 0x3de07b87f48357 0x82c07b41e3858e 0x78c02f805503de 0x59c49e82090042)) (q (w 0x232c2fe81230016 0x55c0c586fb0db2 0x17e3b9803b0356 0x6ac02f8187028d) (w 0x55c01d81230316 0x7840fc800a80bf 0xbbc0ab800b072e 0xbbc100414780be))))) (q (q (q (q (w 0x51e3b9814700be 0x59c03a846519dd 0x62e46585fd0246 0x34c41e283ff0585) (w 0x2c2da8439133e 0x1a543be806108c6 0x145c29681231196 0x1af43c28947117e)) (q (w 0x6ae17787870dfa 0x172c21c83990cf9 0x83c1d880550356 0xdd41e883d90a5a) (w 0x251c229851708c6 0x1df445f80df00c2 0x62c3c087850f0e 0x1bf434a86bd028e))) (q (q (w 0x55c02f82ef1196 0x15601d81230016 0x1cba02fc27105c1 0x15941cc84bb07fa) (w 0x27c20a3c2cb0da6 0x51a06ec13901ba 0x15e429680dd058e 0x2c243804f0fee)) (q (w 0x3fc133824d00aa 0xb9c397404f8076 0x9c41498277005e 0x10da06ec22105c2) (w 0x77a0a3c60304c6 0x55e2f686170caa 0x37409c80d1028e 0x129c3b9824d01fe)))) (q (q (q (w 0x44408a8267009e 0x3fc02a803b0246 0x18c0be80a0809f 0x4e41858d3105b6) (w 0x3fc02a800b0b22 0x13e01d804f03ce 0x1632031c05512f9 0x3fc33082cd081a)) (q (w 0x51e57481de81bb 0x13e02780dd049a 0x14ac164845719ad 0x7f20bec0ff04ce) (w 0x1cba017c02d005e 0xe4149802f023a 0x16440ce8c7b0272 0x99c673826502fa))) (q (q (w 0x3fc01d8111022a 0x154005804f030e 0x34c45cc81cc805f 0xbc16c80dd08de) (w 0x65a017c03b009e 0x1dcc005803b0246 0x1cbc38c81fe8073 0x13e46586950c0e)) (q (w 0x1df40308c4d0dcd 0x1fa402787850f0e 0xe4465869500c6 0x2c01d8123005e) (w 0x91c2da402f808a 0xee18a88808073 0x4ca02ac521113d 0x11c44f406180ea)))))) (q (q (q (q (q (w 0xed41f5857a808f 0x172c3c24063829e 0x33b401d887a81bb 0x76409d403b8302) (w 0xbe2a6802e823b 0x2f8a099c11b03cd 0x263a0a5cb610296 0xadc15583bb0c9e)) (q (w 0xbc005803f0786 0xc3c395417d81fe 0x4441c684a70142 0xbc005803f022a) (w 0x193c2d0403f82fa 0x5f4017803f03ce 0x3e426881e6807f 0xfe017817d007e))) (q (q (w 0xba030c06102d1 0x1c842c440f98b76 0x117c09f83df0bba 0x5445d9800b090e) (w 0x1c8c0a9871c82d3 0x111409f4153907a 0x1bb400f413f8d46 0xc1c36e84630f92)) (q (w 0xa8c0da8153027e 0x1ac00586db04b6 0xeec07c81090dd6 0x2ecc1da83e50576) (w 0xbc13d82c702a2 0x1a6426780ab02d2 0x168200fc03f0016 0x54400f80090256)))) (q (q (q (w 0x7e01f80f9005e 0x59443a81250255 0x3e400f82ab0282 0x53200fc02f007e) (w 0x182044c0b30112 0x1b6c12682a301d6 0xcca030c8cb0bfa 0x184055c6e90e32)) (q (w 0x168437e86bd01be 0x954163857b037a 0xbc0058089027a 0x53c0ec801f007e) (w 0x2964046843a8113 0x1b6c12c8211033e 0x232c2fe806b05ea 0x60437e86bd0cf6))) (q (q (w 0xd4a046c2c703b2 0x114c1d18c0700ee 0x5840ae80ef1a0e 0x1a3c2d8803b07a6) (w 0x1af433d88cb0d2a 0x1b6442581810dfa 0x1ac046803b8df6 0x1bec36c884b03b2)) (q (w 0x714030408d8b42 0x2fc0b583b50b62 0x60409e82c7011a 0x232c34a868f0bfa) (w 0x23601785a103b2 0x341a05fc64b0e25 0xea092c0810756 0x17f40c085b102d6))))) (q (q (q (q (w 0xee46586950d1e 0x3e42d0808d01b9 0xfc017801f0112 0xeec1f580be811b) (w 0x49404682730426 0x168406e86fb0db2 0x53c0a8808901f2 0x7c017806b007e)) (q (w 0x2c05580468113 0x1b6c1268242811b 0xb1c10981bd011a 0x2c0a4813b0282) (w 0x84a055c02f0112 0xeea09fc26304be 0x4fc1ad8243038a 0x5041398125017e))) (q (q (w 0x1b6405585bb01ba 0x7c04482ab0df6 0x7e017806b007e 0x2260a482130281) (w 0x15ec16381bd00c1 0x2ae0a78255027a 0x75c2f0856905e5 0x1d842f3802d091a)) (q (w 0x84c1dd829d063a 0x2ac059862f02fe 0x1543ef816901be 0x7c2d086fd0d7a) (w 0x76401f802f0016 0xa8a055c151029e 0x36c0b281bf0476 0x168407c8bb30256)))) (q (q (q (w 0x2fe0a8814f005e 0x53c0de823b12c9 0x184163813c824b 0x214403b8840827f) (w 0x14b446687b710f6 0x1d468383990ae6 0x18bc26e81890b76 0x49409f82730166)) (q (w 0x53c05580bf01be 0x1bf435e805503b2 0x7c2d086fb0db2 0x2ae01f802f0016) (w 0xb1c36d824d17f9 0x12e4044813b017f 0x7c02a803f0156 0x294a00fc02f0016))) (q (q (w 0x53c01f802f0432 0x226005801f0326 0x22d419587a11449 0x118c1c0844f08a2) (w 0x26fa055c8cb0d2a 0x233451f887b084e 0x24f209fc52d0aa6 0x232c2fe81670042)) (q (w 0x178c05580b50043 0x16ec147884b027e 0x22e435e86d901be 0x76409186fd0df6) (w 0x2f542cc802f00d6 0x7c0c9814f007e 0xbc2d080890016 0x24f407582a28113)))))))) (q (q (q (q (q (q (q (w 0xed40e2825d0157 0x4b4091800b022a 0x76404480a7003e 0xefa05ac03f005e) (w 0x8402e821105ae 0x2d40c080f90076 0x7c0ec8123014e 0x22401f802f00d6)) (q (w 0x30a2010c02f0b42 0x45424389f10b7a 0x7c0c9803f0016 0x16a42eb88448077) (w 0xed418e80d30532 0x6f40e2823b0f5a 0x37c49e80eb0546 0x1f7c01d86fd0d7a))) (q (q (w 0x53c0ec8123007e 0x168402a8193025a 0x7c00580210b76 0x1ad4584403b805e) (w 0x1e1c38382d71176 0x1d243bd878d173e 0x2ac3b687810f0a 0x6c33c85e90cbe)) (q (w 0x4b40918115076a 0x7c2dd85a100aa 0x84005803b024a 0x37202ec02f007e) (w 0xec092805d0156 0x8402a85a10b76 0xbc01f800b025a 0x4e2010c01f0246)))) (q (q (q (w 0xee00f80210552 0x176059812f0f21 0x1ae01f83210015 0x1a54030883118c5) (w 0x15bc0de808d1196 0x4e416380e500d6 0x8400f812300ba 0x2c0178149007e)) (q (w 0xea02ec02f0b42 0x37201dc00b04ba 0x1a40b3406b8b76 0x17f436d824d00d6) (w 0x7c09182411196 0xfc02e803b0042 0x5ec108403b805e 0x17401d804700d3))) (q (q (w 0x59c03a8bf08077 0x2152023c8cb0bfa 0xa74023406b92ee 0x1ac00f80210246) (w 0xfc02e803b04e6 0x1b2c6034089805e 0x97414782d117c6 0x9cc04482470b62)) (q (w 0x1a5445c86d90076 0x2c46586fd0df6 0x17401f801f0246 0x18201dc02f0b42) (w 0xb1c0728ba10f5a 0x2fa02ec1490272 0x12e402e81390972 0xfc010803b00aa))))) (q (q (q (q (w 0x100a005c00b005e 0x2c05981650c5e 0x7c01780210076 0x21c14183b48017) (w 0x50400fc00b005e 0x27414d8bf08043 0x7c01083bb0516 0x7e005802f010e)) (q (w 0x860d9834311e9 0x4cc4658695024e 0x7c0918121026e 0x6bc01785a10c9e) (w 0xac087400b8016 0x131200fc0eb0216 0x3da015c00b0b6e 0xadc09e82c7038e))) (q (q (w 0x18c44f402f8056 0x1a40d8403b84aa 0x16dc095802f0076 0xadc0a881d90016) (w 0xee1aa843a805f 0xadc16380f501ed 0x4f4017802b01d2 0x5040058485008a)) (q (w 0xbe351845c8057 0x3fc0bf814f0091 0x3fc0bf814f0062 0xfe0ff81b08063) (w 0x232c34a85b70256 0x76407f81510062 0xfa024c00b0056 0xc402480e11766)))) (q (q (q (w 0x5440ec88cb0d2a 0x2a018c0ff0056 0x3442018c031090a 0x741ce803f84c6) (w 0xcec1d783c30016 0x13e4121401d8062 0xac400a82210093 0x741b9833b075e)) (q (w 0xe7200ac00b0062 0x24050801504c6 0x2c1e181e90676 0xebc21b40158062) (w 0xac080801d86b2 0x2fc200ac0150062 0x7041ce8289007e 0xac00580150352))) (q (q (w 0x5600584850062 0x245c3f6847b0d3d 0x1f02015c7fb0ea2 0x16dc095403184ca) (w 0xfe07f81510016 0x123a015c2c70055 0xac19a86a300de 0x26401f83e507d2)) (q (w 0x53c00a800b1766 0x15ea015c0ff02a2 0x53c12a85b7006e 0x1fa43a687fa80bb) (w 0x1dcc01580618b6e 0x3fc269805d027a 0x1faa015c00b002a 0x2a42ef852d11a2)))))) (q (q (q (q (q (w 0x2c2db80370206 0x134c0a781d9002a 0xde015817f01fe 0x15ec05e803f0435) (w 0x2c01580370062 0xae07f814f002a 0xac018c0550759 0x740a0402b802a)) (q (w 0xebc0af8436803b 0x2c00a85f3056e 0xac0a040378056 0x18bc1c18d52807f) (w 0x17cc00e813b075e 0xdc01f800b0056 0x560058485002a 0x16dc3b981970989))) (q (q (w 0xae00a81230016 0x1fa201bc5b70015 0x1a5401580371996 0xae00a81231196) (w 0x1dca01bc04501fe 0x72433c803f8c0e 0x48c0058115076a 0x1fb202ac037002a)) (q (w 0x1fa446f875119d6 0x2c2db8123009e 0x13e02a801501fe 0x1fa402784191061) (w 0x54091800b0b6e 0xdc018805501fe 0x1e52018c00b090a 0xde00a8111022a)))) (q (q (q (w 0x13e55e8cff0fd9 0x1a9c0278487059d 0x16dc16387e90596 0x9341768271055a) (w 0xc41c4801504ce 0x17a027c0370016 0x9c415640558442 0xdc1c4804f00aa)) (q (w 0xc400a800b04ce 0x13e27c81fc806f 0x48c3b984f9008d 0x54018803703ce) (w 0x3002015c02b0016 0xafc63d403797c2 0x1dca023c9910a82 0x11bc2ab804702ae))) (q (q (w 0x540918267049a 0x2c018802b0be6 0x11c02481e6808f 0x12600580150062) (w 0x1242378b99009d 0x2c00a804703ce 0x540238d310056 0x7dc0728430808f)) (q (w 0xfe237803e8093 0xac00a812304ce 0xfc024404f8062 0x17cc00a812306b2) (w 0x5600580310056 0x13c00a80610ee5 0x1214022800b008e 0x5600585b90016))))) (q (q (q (q (w 0x2e00a832d0015 0x564328b7f0f95 0x2a015c1a70e5d 0xfe0228031877a) (w 0x93452b829f1a05 0x2c08486db0caa 0x15043c582c70c9e 0x206436d403f807e)) (q (w 0x14b41b6878b058e 0x11e2e488c7082a 0x126118822b0209 0x240410480290439) (w 0x1fd437d86d9045a 0x17a43f7804909e6 0x1fcc37e88b90c86 0x190c3fa80471066))) (q (q (w 0x1dcc00587930fe6 0x17ac5fc403f807e 0x231c20a81b706da 0x12637e863d0472) (w 0x19ac275805b1735 0x1640a1404f8fde 0x5142c0804f0472 0x93c57986330c8a)) (q (w 0x24040b38105018a 0x17a43f787930a1e 0x18f4465867f0bfa 0x2d5c37d86d90dfa) (w 0x1fcc3b987fb0b36 0x15601f804f8016 0x22ea02dc0cf06e1 0x146c02d81b70052)))) (q (q (q (w 0x232c2fe890102ce 0x16e37d86d90b02 0x190c2cd87f516ae 0x1fcc3b9809f0ff6) (w 0x17637d86d90f26 0xe401f800b00aa 0xfe4ee86fc8073 0x7641268b570469)) (q (w 0x13c072899105a6 0x193c00586fd0c7a 0x19aa018c0310072 0x24040f281dd0412) (w 0x1bf431e803f046e 0x1fbc5ab86fb0db2 0xe63fa87730fe6 0x10ec335802909e5))) (q (q (w 0x24040b382090a36 0x1bf445c88cb0bfa 0x35a027c6fb0db2 0x13c02ac22f045a) (w 0x172401c824f15f2 0x1dcc32187f500ba 0xc43c987ef0fe6 0x1dca018c0450016)) (q (w 0x64c35b4039864e 0xbc44c8854111d2 0xe202ec64f009f 0xc600580310246) (w 0x1fac10e88191165 0xdac67d805708c6 0x1cbc07787190fda 0x24042e485b70fd2))))))) (q (q (q (q (q (q (w 0x4143c988bd0e1a 0x31400585e90fde 0x17f447c81670246 0x24d446589010d76) (w 0xe63fa87730062 0x2c3f787930951 0x2d5c01c40578fee 0x39458040398016)) (q (w 0x18644868d0f057a 0x2c5ab805703f6 0xe601880390ee6 0x17ba02fc21d0471) (w 0x16dc2cd89171436 0x42441988f90dc2 0x1fec3c984e71196 0x1863f685590016))) (q (q (w 0x182031c8bd0e19 0x15c094872f0fe2 0x1dcc018800b16ae 0xe62dc80318072) (w 0x15e06281350729 0xc02030c5bb0061 0x42436482530ac6 0x36f4028887c80d3)) (q (w 0x1a443788611086 0x2c2f486410322 0x922028c03900c2 0x210c43e80771ada) (w 0xc9c062806910de 0x232c33f809116f6 0x1842f486410322 0x18601c850f0016)))) (q (q (q (w 0xc43c48c0f1475 0x1c4061408780c2 0x13fc3bd8b9f0e4e 0x94c01c87850b76) (w 0x1dfc00580310f12 0x1a2030c061010e 0x2c2f486410322 0x21e38c874280d3)) (q (w 0x1da402dc05b134d 0x38c43e8675010e 0x1eec68f88830b72 0xc4028806910de) (w 0x29d2028c0610016 0x1443c4877f1b0e 0xe4c13a40698016 0x190433f86c90e4e))) (q (q (w 0x1a42f488cb0212 0x1443c480610f0e 0x6ec02f40518016 0x88a02fcaf30c5a) (w 0x2be4579843b0c5a 0x14542c04061864a 0x9c0a28b9b0472 0x2bcc02f86450052)) (q (w 0x17e0a182388053 0x1843198001004e 0x612780c515e6 0x1b64465867f0051) (w 0x17a432083250df6 0x32c36540278122 0x24040458085019a 0xa637d86d9127a))))) (q (q (q (q (w 0x18606380c916b5 0x4f2034c08b0109 0xe6416381d50426 0x764126863f12fe) (w 0x2644027829f0696 0xbc41a0800b11d2 0x21e2ce80b8810b 0x1dc07780ed03d5)) (q (w 0xc6c5bd83271196 0x21dc3e185bb108e 0x193c04880851102 0x952044c50f0016) (w 0x224018408b8426 0x26a044c03900a2 0x58c001808d800e 0x22ea04cc3270246))) (q (q (w 0x124335821d063e 0x21c4024c51b049e 0x216442f885d1296 0x190404883250132) (w 0x2dec19380c50bd2 0x15c5b8884e8133 0x137443880870b06 0x1c00d81ed04e6)) (q (w 0x23e4001836b1436 0x2dec37d86d91196 0x17a43208091064a 0x2644a783270246) (w 0xd2c61d4099864e 0x121c0e888750802 0x26e3ef82af09ca 0x276427891b0ec5)))) (q (q (q (w 0x27e4208abb106d 0x31cc077803b10a1 0x1b1457b809f00ee 0x21c41278af90bf2) (w 0x24d435d88cb0cfe 0x17a43208091064a 0x2c5bd8327018a 0x2742dd8a7f1096)) (q (w 0x19fc0b180990136 0x24437d86d91196 0x2c2ac83270246 0x21c426480488077) (w 0xec4408877110e 0x2dec1938325018a 0x17a432085590122 0x14401880890016))) (q (q (w 0x4438403b8072 0x6320832510ce 0x126062831b0491 0xbfc1fa853b0df1) (w 0x19140a286cb07b6 0x93c57c8af30cd2 0x226320832510e2 0x12404485bb1075)) (q (w 0x1bec36c88cb0cfe 0x17a43208091064a 0x2665bd8327018a 0x2bcc335863300bd) (w 0x19041928871049e 0x13b418f837080bf 0x17c26c84d709ba 0x314000809905ea)))))) (q (q (q (q (q (w 0x2445bd8327064a 0x190446585fd0ab2 0x1bec36c86b10bd2 0x171a000c50f0016) (w 0x1b2c2c0841309d2 0x19140448239028a 0x17c579813500b2 0x232c2fe816710e2)) (q (w 0x1b6408486e10c82 0xa403085e90df6 0x21ec01388708053 0x1904048832510ce) (w 0x2dec19380c50bd2 0xa4264805a804f 0x166c2f48641064a 0x146c0db83708053))) (q (q (w 0x135c43584dd186a 0x166c013802909b2 0x2dec1938325018a 0x1ac42f486410122) (w 0xec00086fb0db2 0x1564018800b0072 0x22c134400180a2 0x21414f8b7504d6)) (q (w 0x4018804f05e2 0xe432783410016 0x2ec393402780a2 0x1c1c2fc84410efe) (w 0x1e043b6824f04a2 0xa448487488053 0x232c47c80270f1a 0x9e000800b00a2)))) (q (q (q (w 0x121c3bf8c0f1215 0x269c1e58c2908c6 0x21a014c785128e 0x1dfa01dca1b06d6) (w 0x944383803b03a6 0x232c47c87810eda 0x9c028848b0052 0x2c01880010072)) (q (w 0x118c485877e8077 0xb1c2e185e113e2 0xa42cc803b0db6 0x401c80310916) (w 0x318a014c051004e 0xc401488bf0716 0x401c8785004e 0x17041188c348053))) (q (q (w 0x9cc0598855008e 0x1b6c16383290582 0x1443c6802900aa 0x251c3c380310eda) (w 0x2c01386fb0d62 0xa600080390f0a 0x33c0a286450d19 0x17242cd806b134e)) (q (w 0x1e1401389470052 0x43b687810072 0xc6443740018016 0x4c2013c4d909b6) (w 0x6e4430402981da 0xc608486c910ba 0x8ca01cc0d50d35 0x4e40ec819905ca))))) (q (q (q (q (w 0xeec0058a17058e 0xb0405987908077 0x11400040478292 0x1c6410840518b72) (w 0x40bd83330dd2 0x434c83ac80ab 0xfb403b818280b3 0x16c437d86d91096)) (q (w 0x64402a805b848e 0x2c02c85e90c82 0x1ba202ac00100a2 0x402a83ad0fe2) (w 0xc94188805a80ab 0x17a41ab86410732 0xc6c048805508aa 0x16c400580510396))) (q (q (w 0xeb400040518002 0x1ba4038889e80ab 0x6028800100aa 0xfea028c1990675) (w 0x1560b981710066 0x2c0b9809304fd 0xa240d6820280b3 0x5ca02dc2970676)) (q (w 0x1b44060405f812e 0x232c1ea88f9142e 0xec34d406192b6 0x2b1434a80528077) (w 0x46c691854f1196 0xa543f640538b62 0x2182035c00b0fee 0x3f4509407182f2)))) (q (q (q (w 0x217c1c987390e2e 0xb1c14082fd052a 0x285c33f86410d92 0x2c46585e90212) (w 0x1ac038806b0002 0xfc163811c80e3 0x5b44e280750c4a 0x2c038810b02ee)) (q (w 0xdf2038c06b0002 0x2af453a40778b72 0x21651d8bff158a 0x21441c86570061) (w 0x17240c880270b72 0x18434a86410d92 0x16ec46585e90212 0x4dc03b81230016))) (q (q (w 0x1c408d806b0242 0x232424f40278002 0x21bc3dd886110a6 0x6c08d8123004e) (w 0x1c4090813700ee 0x11400dc00100d6 0x6c00080530096 0x9e16b8c388037)) (q (w 0x24242ea852d0815 0x18c41cc8c3905ae 0xc608486eb12b6 0x12e00082e900a1) (w 0x419d86f700a1 0x24aa028c0010056 0xbc42a084f50d66 0x2b1402a40618036))))))))) (q (q (q (q (q (q (q (w 0x400580070e5e 0x1c62dd805180a2 0x1c6a042cac900ed 0x16e451387130716) (w 0xd2c03a88cb0cfe 0x42c0b6887502ee 0x1c418280850012 0x28e2004c0510002)) (q (w 0x168c02840719756 0x21e26882f0810b 0x5b446588f900e2 0x400480850216) (w 0x1ce2004c0510036 0x14400080091756 0x3f42d187388013 0x16ec095827902ee))) (q (q (w 0x2c16e808d05ba 0x1c600480510002 0x16e42dd80030159 0x1c5441387128007) (w 0x1b6401283a90e36 0x19fc53f80ad0df6 0x9cc03a85bb1196 0x42c0b6829702ee)) (q (w 0x2c2dc8003000e 0x1bb461b40038002 0x1c400140258c62 0x2f62001c0510012) (w 0x2bb4354400984a2 0x232c4828695009e 0x32bc337818d02aa 0x6cc14281f5033a)))) (q (q (q (w 0x46c09b81210246 0x940138c36809f 0x5425a872f158a 0x23e42db805d12b6) (w 0xc027811b1196 0x1fb2012c0010036 0x46c01287e900c2 0x52013c0010006)) (q (w 0x46c091802707de 0x1d6a013c0010006 0x21243d2885702aa 0x9c02e895b16c2) (w 0x1fa437d86d91096 0x46c091801b004a 0x1fd2012c0010006 0x1fb43a887eb0d0e))) (q (q (w 0x46c4658695004f 0x400180250246 0x36dc5628030804b 0x5448585bb17fe) (w 0x2c043895b00ee 0x46c09b81210036 0x5601280010006 0x2ba018c5bb0049)) (q (w 0x13e08d81370242 0x12d40528b610145 0x232c47c86950a22 0x10413580b680bb) (w 0xe64255820d012e 0x232c34a80a51256 0x217c32b88388083 0x1e4039804080c3))))) (q (q (q (q (w 0x26dc1c78203000a 0x13c02e846300c2 0x5401888cb0d2a 0x48c00d800b004a) (w 0x4001811b0242 0x56015804a8007 0x4aa00dc0930945 0xcea012c2dd04f2)) (q (w 0x6c03b402b80ca 0xcc0288ac91756 0x4001817102e6 0xe001800100a6) (w 0x6e02582050001 0x6a015c02b00b5 0x9bc026401b8b76 0xc62da81a91362))) (q (q (w 0xa34078851f00e6 0x110c0b88b430282 0xbc18484e51702 0xc1402589950606) (w 0x400580030036 0x6c182800b00aa 0x1abc0a040418002 0xc14020804d8776)) (q (w 0x1b1a00dc0010036 0x2020c00300de 0x259c0264015802a 0x322c17e404d8002) (w 0x27142f486410076 0xee000800b010e 0xeec027c1990281 0x14e13e817680a3)))) (q (q (q (w 0x2d04113852900ce 0x14407982b505fa 0xee02680010076 0x3c08383fb02ed) (w 0x6c00a804d0076 0x9f200ac0010016 0xac0bb401b81e6 0x54000816f0226)) (q (w 0x36414b403b8016 0x2c000800f02e2 0x14a01dc0150076 0x960a4802500da) (w 0xb1c13980090db5 0x5dc032813b0282 0x9439a807b01d6 0x1bec34786d90b72))) (q (q (w 0xc4b3800b1196 0x8fc48440098002 0x24012c7470e4a 0xec2dd872b12ce) (w 0x2b240058001002a 0x2a004c0010076 0x2402f800700aa 0x12c01540078002)) (q (w 0x5cc0d3817101f6 0x2600580011756 0xe4c3fb4007800e 0xcc0268040802b) (w 0xee000817102e6 0xb8428f83c10061 0x2e04230802f00e6 0x3c40f982470016)))))) (q (q (q (q (q (w 0xc4b38b430282 0xcc026869701b6 0x4003817102e6 0xfa017c03b0012) (w 0xda018c03904a6 0xec0178031078a 0x91c005814103b2 0x259c5a1800900ea)) (q (w 0x5c40b980330006 0x2d0c14b8001000e 0x5cc019800b12ce 0xba2004c00102e2) (w 0xcc00583fb0036 0x4004817102e6 0x91c13e8b6a8037 0x5c401983fb00ca))) (q (q (w 0x2c00081730012 0x2eac0154007800e 0x2c1fd800f000e 0x40b881730066) (w 0x4e2003c01b0012 0x68c0cc81a505c2 0x1c09b81210336 0x66459240098002)) (q (w 0x4dc007c121033a 0x6e00080070236 0x400d8d970e5d 0x4dc090872a8037) (w 0x4e41288c8a8057 0x2c0cd81990032 0x400381370242 0x1b240c786248033)))) (q (q (q (w 0x1cbc2dc80870212 0x143c08d800b0b92 0x6c000800707ae 0x2c00d83d7004a) (w 0x1aa401e89048037 0x1c82017c1370242 0x2d842318d1305ee 0xc64f287e90fd6)) (q (w 0x1a540188d970041 0x48c1db86c71196 0x1c08d81370242 0x8600080030036) (w 0x843978d970011 0xac00340218002 0x16742fb402b8002 0x82c66083a5073e))) (q (q (w 0x20c483823714fe 0xbac15182730b06 0x1cd4425870304a2 0x197c32086d90b76) (w 0x232c2f486fb0cfe 0x42c00281c30b72 0x1cbc0a482030056 0x6c08d81210006)) (q (w 0x1c01083d70016 0xf5c012401b8002 0x6e00580210036 0x130c00c833f0791) (w 0x1efc35c86f313c6 0xc000801b0e32 0x295c17181468033 0x114010c5e90cbe))))) (q (q (q (q (w 0xa8c21f894c804b 0x94015c11f022e 0x2b140ba802d006a 0x2c00c800901f6) (w 0x2600180010036 0x19fc3fa80150e19 0x1b242f486411196 0x1f7c1fe40158212)) (q (w 0x5200cc0030de6 0xc38c800b0012 0x1200ac01b0032 0x4bc0c983fb1a0a) (w 0x54023814915aa 0x48400587190032 0xc000801b000e 0x52c34840058012))) (q (q (w 0xbc56280210b62 0x46c09188cb0d2a 0x66562802e802b 0xfec01680350055) (w 0x5407e8ad50032 0x2c00d8009000a 0x400381210006 0xe08d800e8003)) (q (w 0x25f2002c0010b41 0x424240078002 0x42d0872e8013 0x1d4448d87ea801f) (w 0x6600483bc802b 0x94c60e80950fd1 0x25f43fb87f316ae 0x24000800b0fda)))) (q (q (q (w 0x9441b3870c8037 0x1694419800b049a 0x96000800b0a82 0xc6c012807d0ff5) (w 0x1dcc3f689170fe6 0x111c00080070fd2 0x42d0801b0012 0x96002806a8037)) (q (w 0xe2a015c0010999 0x245c48583270896 0x1fb43f587f316ae 0xac00580070fd2) (w 0xae3b980250036 0x1fb43f582070ff5 0x156400d850f0fde 0x6e002802b004a))) (q (q (w 0x9634080491141 0x15040ac826d12a5 0x3c38c80010016 0xeac04a402b8012) (w 0x2dd43f9870d0fee 0x76c004802b0452 0x1c644be84870fd2 0x6c00780010016)) (q (w 0x1fc01286508057 0x1d4416b883d0e1a 0x1fbc3fd87f316ae 0x111c007800b0f26) (w 0xac00480070fd2 0x2a00dc01b0a1e 0x16843b9801b002a 0x1402240158002))))))) (q (q (q (q (q (q (w 0x2d5c0ca4015802a 0x2934193401b8fd2 0x2c5ab890b0716 0x1fa400487f30fda) (w 0x96000897d122e 0x24041a8815b00ad 0x23f43c98b5702ce 0x1fac3fa84110dfa)) (q (w 0x17f400d800b0fe6 0x1fd43f587f31196 0x9400480150016 0x168402280050ee6) (w 0x1fbc03140058002 0x3c38c800b0f26 0x20aa00ac773000a 0x3c00587f11606))) (q (q (w 0x1a2002c015000a 0x1fbc3f587fb0052 0x1c3f481290f26 0x1dcc00a800b000a) (w 0x1600085a1008a 0x5601789670541 0x3c000800b158a 0x16542ed85268037)) (q (w 0x8541ae84ef01e6 0x2a012c2b505fa 0x13a00cc0450032 0x40018967021a) (w 0xe00781a7158a 0x2c08d8d950541 0xa60078ac50002 0x6cc3548caf0869)))) (q (q (q (w 0x2b1402c81230242 0x14014800f034e 0x40058003002a 0x56002800f158a) (w 0x9b40d080fb0231 0x177c1b480e70442 0x169410b81cf07c6 0x46c4f78025058a)) (q (w 0x1400780010016 0xf1c61240258a82 0xbc42c389930d16 0x1c2a08a85004a) (w 0xb5c3a840258002 0x10c38682510db6 0x5400c8025000e 0xdea003c0090016))) (q (q (w 0x17a432f8a5705c6 0x48c01340198016 0x640ec81f10276 0x1a4c32f8a57058e) (w 0x5400289350bd2 0x1e02280070016 0x1bcc1c0843f080d 0x2c00483bd15ea)) (q (w 0x82003c00f000e 0x1c002800b0006 0xc00d80208007 0x11400380050016) (w 0x34000c0010b42 0x1617d80008007 0x2003c0130001 0xbe40004009802e))))) (q (q (q (q (w 0x363cd80008017 0x2c2007c81f0001 0x4e00380030012 0x200ac24b0001) (w 0x32bc318401785be 0x1a6c2b083008033 0x3400780010ef2 0x6e0048003000e)) (q (w 0x168469f85bb1025 0x20a437d86b10fce 0x209434d801b044a 0x1c0048001002a) (w 0xc0c00c401b8006 0x1a6c00d881b074e 0x40048003000e 0xd3200cc00b000a))) (q (q (w 0x1d4047817501d6 0x19fc00c85b11b86 0x209434d881b1196 0x6c1818817002a) (w 0x14000800f001a 0x2400180070016 0x29ec5168b768033 0x168400f86ff084e)) (q (w 0x1a3c45887e71026 0x209400c88cb0cfe 0x6c1818817002a 0x140048003000e) (w 0x106a00cc00b0002 0x14f40758123097a 0xeac40d8c2f08ee 0x19fc34a88930732)))) (q (q (q (w 0x204c46583510dce 0x6411281af1052 0x209400d8303102e 0x4001869b002a) (w 0x1400580070012 0x662328c2e802b 0x17f42dd802312f9 0x2440985b11196)) (q (w 0x400180070026 0x1d404080188037 0x4c0018001002a 0xe2c12588248033) (w 0x6a00fc81706a2 0x1182010c0010a06 0x140008779068e 0x140c010801f0016))) (q (q (w 0x7e00080171052 0x1de400f80190035 0xd14230401b8002 0x8600580050002) (w 0x2f8c41a81230039 0x1a142dc8485062a 0xdfc1c58399104a 0x1a54010881706a2)) (q (w 0x6c46585fd0cfe 0x20a43bc801f0032 0x40098015002e 0x11441ee890a8033) (w 0x209465788cf0f5e 0x1a542d888130b6e 0x19fc1bf839b0742 0xc0c40b83511196)))))) (q (q (q (q (w 0x206c00b88290032 0xc003800d001e 0x2c00280010012 0xc0c6578cfa801b) (w 0x206c46588f90032 0x2400180070002 0x1eba007c00b000a 0x209400784ad08ce)) (q (w 0x19fc1bf800d0716 0xc0c40b83511196 0x206c00b88290032 0x360058001000a) (w 0x5cc0918caf15d9 0xc0c40b800d00ea 0x20a446586950032 0x240018007002e))) (q (q (w 0x3600580050002 0xc00480071161 0xf4c3b787ae801f 0x204c1c58825090a) (w 0xd441bf8399001e 0x19fc00c8303102e 0x3400b88291196 0x3e00580050002)) (q (w 0x344c0b984630671 0x3400780750ca6 0x205c1a888cb0d2a 0x5c41480190606) (w 0x240018007002a 0x1e00580050002 0x4e40918be301a1 0x61436d82c70022)))) (q (q (w 0x2fc412687ad0eae 0x1d45318627094a 0x204c4658695001e 0x1c21481af185e) (w 0x64181881706a2 0x4c00a80171052 0x1400580030002 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h39 h55 h59 h60 h61 h78 h80 h95 h96 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577052 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4055,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1071,(R u98 Z2145 98),Z3341⟩,⟨⟨(R u39 Z309 39),Z4157,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1268,Z2354,Z3688⟩,⟨Z546,(R u34 (R Z1729 u2 2) 34),(R u60 Z2655 60),Z3886⟩,⟨Z786,(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61),Z3973⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4090,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1113 82),(R u123 Z2210 123),Z3488⟩,⟨(R Z348 u103 103),(R u123 Z1387 123),(R u63 Z2398 63),Z3760⟩,⟨(R (R Z617 u80 80) u92 92),Z1766,Z2745,Z3915⟩,⟨(R u82 Z901 82),(R u39 Z2016 39),(R u60 Z2977 60),Z3995⟩⟩,⟨⟨⟨Z173,Z4119,Z173,Z173⟩,(R Z1176 u95 95),Z2267,Z3543⟩,⟨(R u1 Z408 1),(R (R Z1496 u95 95) u125 125),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3813⟩,⟨Z660,(R u98 Z1837 98),Z2781,(R Z3935 u12 12)⟩,⟨Z950,Z2055,(R u60 (R u28 Z3086 28) 60),Z4012⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4137,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1212,(R (R Z2328 u111 111) u125 125),Z3620⟩,⟨(R u65 Z452 65),(R (R Z1552 u78 78) u96 96),(R u98 (R u82 Z2583 82) 98),Z3858⟩,⟨Z729,(R Z1900 u103 103),(R (R Z2880 u55 55) u64 64),(R Z3954 u78 78)⟩,⟨Z1037,Z2091,(R (R Z3226 u125 125) u128 128),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1077 18),(R u98 Z2157 98),Z3422⟩,⟨⟨(R u39 Z316 39),Z4162,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1285,Z2361,Z3704⟩,⟨Z551,(R u98 Z1736 98),Z2680,Z3899⟩,⟨(R u32 Z793 32),(R u39 Z1959 39),(R u123 Z2941 123),Z3977⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4094,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,(R u60 Z2226 60),Z3495⟩,⟨Z363,Z1453,Z2435,Z3765⟩,⟨Z622,(R Z1795 u103 103),(R (R Z2750 u119 119) u125 125),(R Z3920 u12 12)⟩,⟨(R u82 Z907 82),(R u39 Z2020 39),Z3010,Z3999⟩⟩,⟨⟨⟨Z187,Z4124,Z187,Z187⟩,(R (R Z1180 u95 95) u119 119),Z2277,Z3561⟩,⟨(R u1 Z421 1),(R u32 Z1502 32),Z2499,Z3826⟩,⟨(R Z666 u78 78),(R u98 Z1841 98),Z2788,(R Z3940 u78 78)⟩,⟨Z962,(R Z2060 u103 103),Z3177,Z4018⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4142,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1224,Z2332,Z3637⟩,⟨(R (R Z511 u66 66) u78 78),(R u32 (R u28 Z1623 28) 32),Z2598,Z3868⟩,⟨(R Z749 u31 31),(R u34 Z1906 34),Z2897,(R Z3958 u78 78)⟩,⟨Z1044,Z2103,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4039 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4081,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1087 18),Z2170,Z3451⟩,⟨(R u39 Z320 39),(R u82 Z1323 82),(R Z2377 u78 78),Z3733⟩,⟨Z558,(R u98 Z1742 98),Z2706,Z3905⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R u39 Z1979 39) u55 55),(R u123 Z2953 123),Z3982⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4098,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1141,(R u60 Z2235 60),Z3503⟩,⟨Z386,(R (R Z1471 u31 31) u61 61),(R Z2456 u64 64),Z3787⟩,⟨Z631,(R u34 Z1810 34),Z2756,(R Z3924 u12 12)⟩,⟨(R u82 Z914 82),Z2028,(R u127 (R u123 Z3055 123) 127),Z4004⟩⟩,⟨⟨⟨Z194,Z4128,Z194,Z194⟩,(R u32 Z1190 32),(R Z2300 u61 61),Z3602⟩,⟨(R u65 Z434 65),Z1510,Z2538,Z3831⟩,⟨Z674,(R u39 Z1866 39),Z2800,(R (R Z3944 u27 27) u78 78)⟩,⟨(R u82 Z999 82),Z2070,(R (R Z3199 u61 61) u64 64),Z4024⟩⟩,⟨⟨⟨Z289,Z4146,Z289,Z289⟩,(R Z1234 u96 96),Z2339,Z3644⟩,⟨(R (R Z533 u12 12) u27 27),(R u34 (R u1 Z1666 1) 34),(R (R Z2619 u55 55) u59 59),Z3877⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u34 Z1917 34),(R (R Z2907 u119 119) u128 128),Z3963⟩,⟨Z1053,Z2117,Z3321,(R Z4043 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4085,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1095 18),(R Z2193 u59 59),Z3462⟩,⟨Z332,(R Z1337 u92 92),(R u63 (R u39 Z2390 39) 63),Z3749⟩,⟨(R Z613 u80 80),Z1754,(R (R Z2722 u55 55) u61 61),Z3911⟩,⟨(R u82 (R u65 Z862 65) 82),Z2011,Z2965,Z3986⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4115,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1155 u31 31) u55 55),Z2254,Z3525⟩,⟨(R Z403 u80 80),Z1481,Z2472,Z3801⟩,⟨Z656,(R u98 Z1826 98),Z2768,(R Z3931 u12 12)⟩,⟨(R (R Z938 u20 20) u27 27),Z2051,(R u127 (R u123 Z3062 123) 127),Z4008⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4133,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1197 32),Z2320,Z3616⟩,⟨(R u65 Z446 65),(R Z1525 u26 26),(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨Z697,Z1877,Z2859,(R Z3950 u78 78)⟩,⟨Z1023,Z2083,Z3222,Z4028⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4152,(R u39 Z304 39),(R u39 Z304 39)⟩,(R (R Z1259 u26 26) u27 27),Z2344,Z3670⟩,⟨Z542,(R u98 (R u65 Z1692 65) 98),(R u123 Z2635 123),Z3882⟩,⟨Z779,(R u98 Z1932 98),Z2912,Z3968⟩,⟨Z1064,(R u34 Z2131 34),Z3328,(R Z4047 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4056,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1072,(R u98 Z2148 98),Z3357⟩,⟨⟨(R u39 Z310 39),Z4158,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1273,Z2356,Z3690⟩,⟨Z547,(R u98 Z1730 98),(R u60 Z2664 60),(R Z3895 u12 12)⟩,⟨(R u32 Z787 32),(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61),Z3974⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4091,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1114 82),(R u123 Z2212 123),Z3489⟩,⟨(R Z349 u103 103),(R (R Z1388 u92 92) u95 95),(R u63 (R u39 Z2399 39) 63),Z3762⟩,⟨Z618,Z1770,(R (R Z2747 u119 119) u125 125),Z3917⟩,⟨(R u82 Z902 82),(R u39 Z2017 39),(R Z2990 u26 26),Z3996⟩⟩,⟨⟨⟨Z176,Z4120,Z176,Z176⟩,(R (R Z1177 u95 95) u119 119),(R Z2270 u124 124),Z3546⟩,⟨(R u1 Z414 1),(R (R Z1497 u95 95) u125 125),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3816⟩,⟨Z663,(R u98 Z1838 98),Z2782,(R Z3936 u12 12)⟩,⟨Z951,Z2056,(R u60 (R u28 Z3087 28) 60),Z4015⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4138,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1214,Z2329,Z3632⟩,⟨Z455,(R u32 (R u28 Z1617 28) 32),(R u98 (R u82 Z2586 82) 98),Z3860⟩,⟨Z735,(R Z1901 u103 103),(R (R Z2881 u55 55) u64 64),(R Z3955 u78 78)⟩,⟨Z1038,Z2096,(R (R Z3227 u125 125) u128 128),(R Z4034 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4061,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1081 18),(R u98 Z2160 98),Z3424⟩,⟨⟨Z317,Z4164,Z317,Z317⟩,Z1286,Z2363,Z3706⟩,⟨Z555,(R u98 Z1737 98),Z2692,Z3900⟩,⟨(R u32 Z797 32),(R u39 Z1962 39),(R u123 Z2942 123),Z3978⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4095,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1130,Z2228,Z3496⟩,⟨Z369,Z1455,Z2446,Z3773⟩,⟨Z625,Z1799,(R (R Z2752 u119 119) u125 125),(R Z3921 u12 12)⟩,⟨(R u82 Z909 82),(R u39 Z2021 39),(R Z3013 u124 124),Z4000⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4125,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z2285,Z3591⟩,⟨(R u1 Z423 1),(R u32 Z1503 32),Z2511,Z3827⟩,⟨(R Z667 u78 78),Z1852,Z2793,(R Z3941 u78 78)⟩,⟨Z966,Z2064,Z3194,Z4020⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4143,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1227,Z2333,Z3639⟩,⟨Z512,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2610,Z3873⟩,⟨(R Z750 u31 31),(R u34 Z1910 34),Z2898,(R Z3960 u78 78)⟩,⟨Z1046,Z2109,Z3317,(R Z4040 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4082,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1088 18),Z2174,Z3456⟩,⟨Z328,(R u82 Z1331 82),(R Z2380 u78 78),Z3735⟩,⟨Z562,(R u98 (R Z1745 u66 66) 98),Z2710,Z3907⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R u39 Z1982 39) u55 55),(R u123 Z2954 123),(R Z3983 u27 27)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4101,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1151 u31 31) u55 55),(R u60 Z2240 60),Z3517⟩,⟨Z398,(R (R Z1473 u31 31) u61 61),(R Z2458 u64 64),Z3789⟩,⟨Z632,(R u34 Z1811 34),Z2757,(R Z3927 u12 12)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2029,(R u127 (R u123 Z3056 123) 127),Z4005⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4129,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1191 32),(R Z2302 u61 61),Z3613⟩,⟨(R u65 Z437 65),(R u32 Z1514 32),Z2539,Z3832⟩,⟨Z675,(R u39 Z1867 39),Z2802,(R Z3945 u78 78)⟩,⟨(R u82 Z1000 82),Z2076,(R (R Z3200 u61 61) u64 64),Z4025⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z4147,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,Z1235,Z2341,Z3654⟩,⟨(R (R Z536 u12 12) u27 27),(R u34 (R u1 Z1668 1) 34),(R (R Z2620 u55 55) u59 59),Z3879⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u34 Z1918 34),(R (R Z2909 u119 119) u128 128),(R Z3964 u27 27)⟩,⟨Z1057,(R u34 Z2119 34),Z3323,(R Z4044 u27 27)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4086,Z88,Z88⟩,(R u82 Z1103 82),(R Z2195 u59 59),Z3464⟩,⟨Z334,Z1381,(R u63 Z2392 63),Z3756⟩,⟨(R (R Z614 u80 80) u92 92),(R u39 Z1763 39),(R (R Z2724 u55 55) u61 61),Z3912⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z2013 39),(R u60 Z2966 60),Z3990⟩⟩,⟨⟨⟨Z139,Z4116,Z139,Z139⟩,Z1156,Z2256,Z3536⟩,⟨(R Z404 u80 80),Z1490,(R (R Z2482 u111 111) u128 128),Z3803⟩,⟨Z657,(R u98 Z1827 98),Z2776,(R Z3932 u12 12)⟩,⟨(R (R Z941 u20 20) u27 27),Z2052,(R u127 (R u123 Z3063 123) 127),Z4009⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4134,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1202 32),(R (R Z2323 u111 111) u125 125),Z3617⟩,⟨(R u65 Z447 65),Z1533,(R u34 (R u18 Z2560 18) 34),Z3848⟩,⟨Z724,Z1886,Z2871,(R Z3951 u78 78)⟩,⟨Z1025,Z2086,Z3223,Z4029⟩⟩,⟨⟨⟨Z305,Z4153,Z305,Z305⟩,Z1262,Z2345,Z3680⟩,⟨Z543,(R u98 (R u65 Z1694 65) 98),(R Z2643 u119 119),Z3883⟩,⟨(R u32 Z780 32),(R u98 Z1936 98),Z2920,Z3970⟩,⟨Z1065,(R u34 Z2132 34),Z3335,(R Z4049 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4057,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1074,(R u98 Z2151 98),Z3397⟩,⟨⟨Z314,Z4159,Z314,Z314⟩,Z1274,Z2357,Z3697⟩,⟨Z548,(R u98 Z1731 98),(R Z2670 u20 20),(R Z3896 u78 78)⟩,⟨(R u32 Z791 32),(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61),Z3975⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4092,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1115 82),(R Z2218 u111 111),Z3491⟩,⟨(R Z352 u103 103),Z1447,(R u63 Z2401 63),Z3763⟩,⟨Z620,(R Z1793 u103 103),(R (R Z2748 u119 119) u125 125),(R (R Z3918 u12 12) u78 78)⟩,⟨(R u82 Z903 82),(R u39 Z2018 39),Z2997,Z3997⟩⟩,⟨⟨⟨Z184,Z4121,Z184,Z184⟩,(R Z1178 u119 119),(R Z2273 u124 124),Z3553⟩,⟨(R u1 Z417 1),(R (R Z1499 u95 95) u125 125),(R (R Z2487 u80 80) u128 128),Z3817⟩,⟨Z664,(R u98 Z1839 98),Z2783,(R Z3937 u12 12)⟩,⟨Z960,Z2057,(R u60 (R u28 Z3091 28) 60),Z4016⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4140,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1215,Z2330,Z3633⟩,⟨(R (R (R Z483 u2 2) u12 12) u26 26),(R u32 (R u28 Z1618 28) 32),(R u98 (R u82 Z2587 82) 98),Z3861⟩,⟨(R Z747 u31 31),(R Z1904 u103 103),(R (R Z2883 u55 55) u64 64),(R Z3956 u78 78)⟩,⟨Z1039,Z2097,(R Z3228 u125 125),(R Z4036 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4062,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1082 18),(R u98 Z2161 98),Z3427⟩,⟨⟨(R u39 Z318 39),Z4166,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u82 Z1319 82),Z2367,Z3719⟩,⟨Z556,(R u98 Z1739 98),(R Z2697 u124 124),(R Z3901 u27 27)⟩,⟨Z830,(R u39 Z1965 39),Z2946,Z3980⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4096,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1132,(R u60 Z2229 60),Z3498⟩,⟨Z377,(R (R Z1469 u31 31) u61 61),Z2450,Z3774⟩,⟨Z628,(R u34 Z1800 34),Z2753,(R Z3922 u12 12)⟩,⟨(R u82 Z910 82),Z2025,(R Z3015 u124 124),Z4002⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4126,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1182,(R Z2297 u61 61),Z3594⟩,⟨(R u1 Z424 1),(R u32 Z1504 32),Z2525,Z3829⟩,⟨(R Z668 u78 78),(R u39 Z1854 39),Z2794,(R Z3942 u78 78)⟩,⟨Z967,Z2065,Z3197,Z4021⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4144,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1229 u96 96),Z2335,Z3641⟩,⟨Z525,Z1659,(R (R Z2615 u55 55) u59 59),Z3874⟩,⟨(R (R Z771 u80 80) u95 95),(R u34 Z1911 34),Z2901,Z3961⟩,⟨Z1048,Z2114,Z3318,(R Z4041 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4083,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1089 18),Z2185,Z3458⟩,⟨Z329,(R u82 Z1332 82),(R u63 Z2385 63),Z3739⟩,⟨Z600,(R u39 Z1751 39),Z2719,Z3908⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u39 Z1983 39) u55 55),Z2958,(R Z3984 u27 27)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4102,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1153 u31 31) u55 55),Z2250,Z3521⟩,⟨(R Z401 u80 80),Z1478,(R Z2459 u64 64),Z3794⟩,⟨Z633,(R u34 Z1814 34),Z2762,(R Z3929 u12 12)⟩,⟨Z917,Z2031,(R u127 (R u123 Z3057 123) 127),Z4006⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4130,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1192,Z2309,Z3614⟩,⟨(R u65 Z440 65),(R u32 Z1515 32),Z2541,Z3833⟩,⟨Z694,(R u39 Z1868 39),Z2804,(R Z3947 u78 78)⟩,⟨(R u82 Z1009 82),Z2077,(R (R Z3201 u61 61) u64 64),Z4026⟩⟩,⟨⟨⟨Z300,Z4148,Z300,Z300⟩,Z1254,Z2342,Z3665⟩,⟨Z539,(R u34 (R u1 Z1669 1) 34),(R u123 Z2622 123),Z3880⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 Z1922 34),(R (R Z2910 u119 119) u128 128),Z3965⟩,⟨Z1058,(R u34 Z2122 34),Z3325,(R Z4045 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4088,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1107 82),(R Z2196 u59 59),Z3465⟩,⟨Z340,(R u123 Z1382 123),(R u63 Z2394 63),Z3758⟩,⟨(R Z615 u92 92),(R u39 Z1764 39),(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z2014 39),(R u60 Z2968 60),Z3991⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u12 12) u20 20),Z4117,(R (R (R Z165 u2 2) u12 12) u20 20),(R (R (R Z165 u2 2) u12 12) u20 20)⟩,Z1158,Z2258,Z3540⟩,⟨(R Z405 u80 80),(R Z1494 u95 95),(R (R Z2483 u80 80) u111 111),Z3806⟩,⟨Z658,(R u98 Z1829 98),Z2778,(R Z3933 u12 12)⟩,⟨Z948,Z2053,(R (R u123 Z3068 123) u124 124),Z4010⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4135,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1205 u20 20),(R (R Z2325 u111 111) u125 125),Z3618⟩,⟨(R u65 Z449 65),Z1535,(R u34 (R u18 Z2561 18) 34),Z3849⟩,⟨Z725,Z1898,Z2872,(R Z3952 u78 78)⟩,⟨Z1027,Z2088,(R (R Z3224 u125 125) u128 128),Z4030⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4154,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1264,Z2348,Z3684⟩,⟨Z544,(R u98 (R u65 Z1695 65) 98),Z2647,Z3884⟩,⟨Z781,(R u98 Z1937 98),Z2922,Z3971⟩,⟨Z1069,(R u34 Z2134 34),Z3337,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4059,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1075,(R u98 Z2154 98),Z3417⟩,⟨⟨(R u39 Z315 39),Z4161,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1280,Z2358,Z3703⟩,⟨Z550,(R u98 Z1735 98),Z2679,Z3897⟩,⟨Z792,(R u98 Z1949 98),(R u123 Z2940 123),Z3976⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),Z2223,Z3493⟩,⟨Z353,Z1452,(R u63 (R u39 Z2402 39) 63),Z3764⟩,⟨Z621,(R Z1794 u103 103),(R Z2749 u119 119),(R Z3919 u12 12)⟩,⟨(R u82 Z906 82),(R u39 Z2019 39),Z2998,Z3998⟩⟩,⟨⟨⟨Z185,Z4123,Z185,Z185⟩,(R (R Z1179 u95 95) u119 119),Z2276,Z3559⟩,⟨(R u1 Z420 1),Z1500,Z2488,Z3823⟩,⟨(R Z665 u78 78),(R u98 Z1840 98),Z2787,(R Z3939 u12 12)⟩,⟨Z961,(R Z2059 u103 103),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4141,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1218,Z2331,Z3635⟩,⟨(R (R Z510 u66 66) u78 78),(R u32 Z1620 32),Z2594,Z3866⟩,⟨(R Z748 u31 31),Z1905,(R (R Z2884 u55 55) u64 64),(R Z3957 u78 78)⟩,⟨Z1043,Z2102,(R Z3229 u128 128),(R Z4037 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4064,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1083 18),(R u98 Z2163 98),Z3428⟩,⟨(R u39 Z319 39),(R u82 Z1322 82),Z2369,Z3722⟩,⟨Z557,(R u98 Z1740 98),Z2700,Z3902⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1971 39),(R u123 Z2952 123),Z3981⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4097,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1135,(R u60 Z2231 60),Z3500⟩,⟨Z378,(R (R Z1470 u31 31) u61 61),Z2453,Z3784⟩,⟨Z630,(R u34 Z1801 34),Z2755,(R (R Z3923 u12 12) u27 27)⟩,⟨(R u82 Z912 82),Z2026,(R Z3017 u124 124),Z4003⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4127,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u32 Z1184 32),(R Z2299 u61 61),Z3596⟩,⟨(R u1 Z426 1),Z1509,Z2537,Z3830⟩,⟨(R Z669 u78 78),(R u39 Z1855 39),Z2799,(R Z3943 u78 78)⟩,⟨(R u82 Z997 82),Z2067,(R (R Z3198 u61 61) u64 64),Z4023⟩⟩,⟨⟨⟨Z276,Z4145,Z276,Z276⟩,(R Z1230 u96 96),Z2337,Z3642⟩,⟨Z530,(R u34 (R u1 Z1663 1) 34),(R (R Z2616 u55 55) u59 59),Z3875⟩,⟨(R (R Z772 u80 80) u111 111),(R u34 Z1916 34),(R (R Z2906 u119 119) u128 128),Z3962⟩,⟨Z1051,Z2115,Z3319,(R Z4042 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1094 18),(R Z2191 u59 59),Z3460⟩,⟨Z331,(R u82 Z1334 82),(R u63 Z2388 63),Z3745⟩,⟨(R (R Z612 u80 80) u92 92),(R u39 Z1752 39),(R (R Z2721 u55 55) u61 61),Z3909⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R u39 Z1984 39) u55 55),(R Z2963 u125 125),Z3985⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4114,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1154 u31 31) u55 55),Z2253,Z3524⟩,⟨Z402,Z1479,(R Z2460 u64 64),Z3799⟩,⟨Z634,Z1824,Z2767,(R Z3930 u12 12)⟩,⟨Z936,Z2037,(R u127 (R u123 Z3061 123) 127),Z4007⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4132,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1196 32),Z2311,Z3615⟩,⟨(R u65 Z443 65),(R u32 Z1516 32),(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨Z695,Z1872,Z2805,(R Z3948 u78 78)⟩,⟨(R Z1021 u92 92),Z2080,Z3220,Z4027⟩⟩,⟨⟨⟨Z302,Z4151,Z302,Z302⟩,(R (R Z1256 u26 26) u27 27),Z2343,Z3668⟩,⟨Z541,(R u98 (R u65 Z1689 65) 98),(R u123 Z2629 123),Z3881⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1924 34),(R Z2911 u128 128),Z3967⟩,⟨Z1063,(R u34 Z2128 34),Z3327,(R Z4046 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4089,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1109 82),(R u123 Z2199 123),Z3467⟩,⟨Z343,(R u123 Z1383 123),(R u63 (R u39 Z2396 39) 63),Z3759⟩,⟨(R (R Z616 u80 80) u92 92),(R u39 Z1765 39),Z2736,Z3914⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26),(R u39 Z2015 39),Z2971,Z3992⟩⟩,⟨⟨⟨Z172,Z4118,Z172,Z172⟩,Z1167,Z2262,Z3542⟩,⟨Z406,(R (R Z1495 u95 95) u125 125),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3810⟩,⟨Z659,(R u98 Z1836 98),Z2779,(R Z3934 u12 12)⟩,⟨Z949,Z2054,(R u60 Z3085 60),Z4011⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4136,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1211,(R (R Z2326 u111 111) u125 125),Z3619⟩,⟨(R u65 Z450 65),(R (R Z1547 u78 78) u96 96),(R u98 (R u82 Z2577 82) 98),Z3854⟩,⟨Z726,(R Z1899 u103 103),Z2875,(R Z3953 u78 78)⟩,⟨Z1032,Z2089,(R (R Z3225 u125 125) u128 128),Z4031⟩⟩,⟨⟨⟨Z308,Z4155,Z308,Z308⟩,Z1267,Z2349,Z3686⟩,⟨Z545,(R u34 Z1723 34),(R u60 Z2652 60),Z3885⟩,⟨(R u32 Z785 32),(R u98 Z1938 98),(R (R Z2933 u59 59) u61 61),Z3972⟩,⟨Z1070,(R u34 Z2137 34),Z3339,Z4054⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
