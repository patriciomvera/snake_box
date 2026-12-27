import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2577436 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126454038577176) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167038635) (lf 129207314768011) (lf 1695919)) (node (node (lf 113809185431691) (lf 138550143057966) (lf 113809185431691) (lf 113809185431691)) (lf 63225475784723) (lf 5973385299) (lf 136905573990584)) (node (node (lf 31337759301641) (lf 133054732320846) (lf 31337759301641) (lf 31337759301641)) (lf 106115288719513) (lf 120960977551514) (lf 3506487)) (node (lf 1400995) (lf 106115490054320) (lf 15503777959) (lf 3482023))) (node (node (node (lf 11208302727) (lf 126454307012636) (lf 11208302727) (lf 11208302727)) (lf 11611234445) (lf 15906480269) (lf 1666395641519816754)) (node (node (lf 1204243) (lf 113262180548666) (lf 1204243) (lf 1204243)) (lf 8929061901273753084066) (lf 48934106587207) (lf 139104597278908)) (node (node (lf 10537361555) (lf 131956025983066) (lf 10537361555) (lf 10537361555)) (lf 11584834534455804051498) (lf 139103053766813) (lf 3342661)) (node (lf 30239724216359) (lf 1876169) (lf 136905372803273) (lf 3473785))) (node (node (node (lf 2885902347) (lf 13825761358) (lf 2885902347) (lf 2885902347)) (lf 97318524510351) (lf 647185) (lf 68727597867093)) (node (node (lf 14161240211) (lf 1572965) (lf 14161240211) (lf 14161240211)) (lf 16443187381) (lf 48934106603545) (lf 3293443)) (node (node (lf 1286173) (lf 133056342933606) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 1585337443887579224) (lf 3391835)) (node (lf 8486285992611741450374) (lf 127008023109831) (lf 130307900137643) (lf 85771570872336))) (node (node (node (lf 24740957921293) (lf 16912769148) (lf 24740957921293) (lf 24740957921293)) (lf 106114751783057) (lf 102157552558725185994768402) (lf 9298262528114529304756)) (node (node (lf 100615582834835) (lf 15436636262) (lf 100615582834835) (lf 100615582834835)) (lf 828762948696850582) (lf 977398781112287384) (lf 3195173)) (node (lf 1286297) (lf 106115557073053) (lf 2007269) (lf 3506535)) (node (lf 15637815465) (lf 15638012041) (lf 139104396091597) (lf 133050571571216)))) (node (node (node (node (lf 1597575) (lf 136349643374616) (lf 1597575) (lf 1597575)) (lf 6862972516324592599178) (lf 1679437) (lf 62129722695729)) (node (node (lf 11745239183) (lf 13087719478) (lf 11745239183) (lf 11745239183)) (lf 92484965266054652776169490) (lf 7852499029) (lf 2072701)) (node (node (lf 12416393365) (lf 14362124374) (lf 12416393365) (lf 12416393365)) (lf 136901614297241) (lf 6241869909) (lf 3440955)) (node (lf 10773348927599370633250) (lf 680003) (lf 62129454243913) (lf 3424627))) (node (node (node (lf 13355835527) (lf 136349911810076) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 5302214671) (lf 134706483585203)) (node (node (lf 5570224147) (lf 15369453626) (lf 5570224147) (lf 5570224147)) (lf 3825639475) (lf 12617996332616565440534) (lf 1056831)) (node (node (lf 102814874558611) (lf 15436914790) (lf 102814874558611) (lf 102814874558611)) (lf 103916399648939) (lf 995415378645057692) (lf 3408207)) (node (lf 56628540203047) (lf 1630279) (lf 9150634525732254580904) (lf 3375485))) (node (node (node (lf 10403029131) (lf 14631067738) (lf 10403029131) (lf 10403029131)) (lf 11745452199) (lf 925769) (lf 112434676557187076642734132)) (node (node (lf 954848893111279762) (lf 16107700336) (lf 954848893111279762) (lf 954848893111279762)) (lf 9002857885867424759956) (lf 48934106505241) (lf 3482023)) (node (node (lf 10478164998020038606860) (lf 133056611369066) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 68723570810909) (lf 106994141352965631956762658) (lf 3318163)) (node (lf 3288670247) (lf 7896134315035445444742) (lf 1941613) (lf 102264245534736))) (node (node (node (lf 918820095555379338) (lf 11677491246) (lf 918820095555379338) (lf 918820095555379338)) (lf 132503030833297) (lf 133605092925651) (lf 66528305946681)) (node (node (lf 14429659287) (lf 16241942642) (lf 14429659287) (lf 14429659287)) (lf 101167352037526) (lf 51133398278171) (lf 3408175)) (node (lf 1581209) (lf 139100905906333) (lf 56631493189671) (lf 3359083)) (node (lf 8560118009301034123400) (lf 58829979623499) (lf 9298240007368016167116) (lf 10200834072)))) (node (node (node (node (lf 1335443) (lf 100066027552796) (lf 1335443) (lf 1335443)) (lf 8633913991695749628042) (lf 761933) (lf 16175177961)) (node (node (lf 11745222791) (lf 15369420854) (lf 11745222791) (lf 11745222791)) (lf 133602945179827) (lf 14295916693) (lf 14020102025498824769596)) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (lf 136902151184537) (lf 51133398294557) (lf 3162431)) (node (lf 1417385) (lf 1728707) (lf 66528037642313) (lf 3277173))) (node (node (node (lf 7305658333200028598407) (lf 12215148598) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 13893198023) (lf 1099011914909499570)) (node (node (lf 82814444134824463330082835) (lf 133053390143546) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7852204085) (lf 118211661586583) (lf 8658067569)) (node (node (lf 12550627475) (lf 16241279077) (lf 12550627475) (lf 12550627475)) (lf 846779546229620890) (lf 778331) (lf 3277139)) (node (lf 100616656707719) (lf 56630687948871) (lf 1630362445917470794) (lf 3359103))) (node (node (node (lf 11476787339) (lf 15436374118) (lf 11476787339) (lf 11476787339)) (lf 1450033) (lf 50033618231379) (lf 139104664576213)) (node (node (lf 1237015) (lf 13825065027) (lf 1237015) (lf 1237015)) (lf 11437260579666835947558) (lf 8120901705) (lf 3244301)) (node (node (lf 14832607389) (lf 136355548954736) (lf 14832607389) (lf 14832607389)) (lf 106115557187741) (lf 8929278099347788546210) (lf 3490145)) (node (lf 7046832169) (lf 598087) (lf 68726792478797) (lf 113259361976336))) (node (node (node (lf 1171471) (lf 119858445107246) (lf 1171471) (lf 1171471)) (lf 7084346957107568115856) (lf 133605092909203) (lf 13872528070710125068344)) (node (node (lf 118209782145171) (lf 16913031292) (lf 118209782145171) (lf 118209782145171)) (lf 31339772715033) (lf 12765570287955624935450) (lf 3522863)) (node (lf 12953264273) (lf 9298023808193998979228) (lf 1612345298024710182) (lf 3506539)) (node (lf 58827831877675) (lf 99739700883462732043010058) (lf 1974503) (lf 102264782405656)))) (node (node (node (node (lf 2617368583) (lf 113260167282716) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 14832738507) (lf 1990771)) (node (node (lf 26939175854093) (lf 138550679928886) (lf 26939175854093) (lf 26939175854093)) (lf 133603213631667) (lf 16443482325) (lf 139104664395965)) (node (node (lf 50031738724379) (lf 14630559834) (lf 50031738724379) (lf 50031738724379)) (lf 9150418326558640242840) (lf 139103053766869) (lf 3195205)) (node (lf 1876141) (lf 1679555) (lf 136905372803303) (lf 3375481))) (node (node (node (lf 900812294652502150) (lf 1573027) (lf 900812294652502150) (lf 900812294652502150)) (lf 11142112670088899674126) (lf 113813011087502) (lf 66528306159701)) (node (node (lf 10403111059) (lf 1597632) (lf 10403111059) (lf 10403111059)) (lf 12148170901) (lf 118761685827734) (lf 1056881)) (node (node (lf 14698373275) (lf 16912449637) (lf 14698373275) (lf 14698373275)) (lf 846779546229620890) (lf 6376087631) (lf 3473751)) (node (lf 127005338427527) (lf 98531217785703672605851654) (lf 15906726115) (lf 3473791))) (node (node (node (lf 13624500363) (lf 16241680498) (lf 13624500363) (lf 13624500363)) (lf 106114751783085) (lf 63228026216531) (lf 136905641074869)) (node (node (lf 47832447000599) (lf 14631329882) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957927) (lf 119311441764505) (lf 3391773)) (node (node (lf 1269903) (lf 138555109113976) (lf 1269903) (lf 1269903)) (lf 103916399599773) (lf 958565) (lf 3359079)) (node (lf 11342766217) (lf 15638012103) (lf 110016824881924623227781164) (lf 15369109520))) (node (node (node (lf 43433863536651) (lf 128654538260526) (lf 43433863536651) (lf 43433863536651)) (lf 1466419) (lf 8929188018558074372242) (lf 136905641107641)) (node (node (lf 118209782145159) (lf 15369617486) (lf 118209782145159) (lf 118209782145159)) (lf 106115288719541) (lf 121510733373595) (lf 3359031)) (node (lf 352291) (lf 1432179320012849198) (lf 15638257831) (lf 3342701)) (node (lf 58827831861259) (lf 120410282221707) (lf 1925327) (lf 117657945423896))))) (node (node (node (node (node (lf 1138823) (lf 128653061865496) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 8634004080183119200394) (lf 1080992568866095278)) (node (node (lf 9731956871) (lf 102266795671606) (lf 9731956871) (lf 9731956871)) (lf 32439284424723) (lf 6241820755) (lf 1121530463204868280)) (node (node (lf 48932092846103) (lf 136353267253326) (lf 48932092846103) (lf 48932092846103)) (lf 136902151184567) (lf 990912328639266970) (lf 3522871)) (node (lf 1466531) (lf 1597507) (lf 1044962122311188646) (lf 3539313))) (node (node (node (lf 13355786375) (lf 128653330300956) (lf 13355786375) (lf 13355786375)) (lf 15906218155) (lf 1062970472097464460) (lf 1666395641519685682)) (node (node (lf 3422724115) (lf 117660227125306) (lf 3422724115) (lf 3422724115)) (lf 8929043885775664726162) (lf 12617996333166656897094) (lf 139104060407996)) (node (node (lf 10537361547) (lf 133055537627226) (lf 10537361547) (lf 10537361547)) (lf 11584834534455804051482) (lf 139103053717661) (lf 3162439)) (node (lf 56628003282983) (lf 1745101) (lf 136905372803241) (lf 3506553))) (node (node (node (lf 5033385995) (lf 14362001443) (lf 5033385995) (lf 5033385995)) (lf 11879702699) (lf 7583948817) (lf 68727597867061)) (node (node (lf 14161436819) (lf 1876160) (lf 14161436819) (lf 14161436819)) (lf 12685058197) (lf 5973401673) (lf 3326211)) (node (node (lf 51131384569883) (lf 136354877866086) (lf 51131384569883) (lf 51131384569883)) (lf 33539064438813) (lf 1859683) (lf 3440987)) (node (lf 8486322021408760414342) (lf 118211393151111) (lf 15772442827) (lf 10939924496))) (node (node (node (lf 9887797121270329483274) (lf 100067235512366) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132504104607919) (lf 102158438002440724053245970) (lf 9298276040562678857908)) (node (node (lf 118207768879251) (lf 15705071722) (lf 118207768879251) (lf 118207768879251)) (lf 101167352135846) (lf 1117012018828214424) (lf 3309861)) (node (lf 1286289) (lf 139101174472877) (lf 1892455) (lf 3211625)) (node (lf 12416524425) (lf 1044953874296258696) (lf 139104396091565) (lf 136349106503696)))) (node (node (node (node (lf 1204363) (lf 138548666662936) (lf 1204363) (lf 1204363)) (lf 8633913991695816810658) (lf 630859) (lf 7584194609)) (node (node (lf 13892722831) (lf 113261912113206) (lf 13892722831) (lf 13892722831)) (lf 92487031319405306755432466) (lf 14564368595) (lf 68727329366077)) (node (node (lf 14564139161) (lf 15369683030) (lf 14564139161) (lf 14564139161)) (lf 136902151184565) (lf 6241869901) (lf 3473723)) (node (lf 1384611) (lf 811075) (lf 62129454243881) (lf 3473779))) (node (node (node (lf 11208417415) (lf 138548935098396) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 5302181903) (lf 134156727894226)) (node (node (lf 3422773267) (lf 126456320278586) (lf 3422773267) (lf 3422773267)) (lf 4094074931) (lf 119311441748167) (lf 778303)) (node (node (lf 120407060603027) (lf 15705350250) (lf 120407060603027) (lf 120407060603027)) (lf 103916399648923) (lf 1135028616763703452) (lf 3457359)) (node (lf 56628003266567) (lf 47834058006599) (lf 9150666052578913616040) (lf 3391869))) (node (node (node (lf 11476770955) (lf 1335397) (lf 11476770955) (lf 11476770955)) (lf 11745452175) (lf 598033) (lf 139104933028083)) (node (node (lf 954862087250813074) (lf 16241918066) (lf 954862087250813074) (lf 954862087250813074)) (lf 1499191) (lf 66526426882073) (lf 3514795)) (node (node (lf 10537361549) (lf 136355146301546) (lf 10537361549) (lf 10537361549)) (lf 68723570745373) (lf 133606435250403) (lf 3375457)) (node (lf 3825541159) (lf 8486430125394151096454) (lf 68727060930667) (lf 12886081552))) (node (node (node (lf 918828891648401546) (lf 13087653934) (lf 918828891648401546) (lf 918828891648401546)) (lf 132504104607913) (lf 133605361361107) (lf 66527500640313)) (node (node (lf 118209782161559) (lf 16643981379) (lf 118209782161559) (lf 118209782161559)) (lf 100617260679318) (lf 51133398212635) (lf 3440943)) (node (lf 1581201) (lf 7084401006900703232156) (lf 1612345848116297798) (lf 3391851)) (node (lf 1400875) (lf 58829979639883) (lf 8855504637150434525356) (lf 10939990040)))) (node (node (node (node (lf 1597587) (lf 102265050841116) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 893005) (lf 16175177905)) (node (node (lf 13892706439) (lf 126456051843126) (lf 13892706439) (lf 13892706439)) (lf 102816485367955) (lf 14832836821) (lf 14020102025498287898684)) (node (node (lf 32437539397651) (lf 133055269191766) (lf 32437539397651) (lf 32437539397651)) (lf 136901614182553) (lf 68725718605853) (lf 3350935)) (node (lf 1482921) (lf 1859779) (lf 66528037642281) (lf 3309941))) (node (node (node (lf 110512261177481) (lf 12482723875) (lf 110512261177481) (lf 110512261177481)) (lf 34637770711055) (lf 113813078204559) (lf 133605831098546)) (node (node (lf 10403094675) (lf 136351925076026) (lf 10403094675) (lf 10403094675)) (lf 7852236853) (lf 118761685926086) (lf 1056893)) (node (node (lf 14698111123) (lf 16242221170) (lf 14698111123) (lf 14698111123)) (lf 103366643826858) (lf 778327) (lf 3359063)) (node (lf 127005875314855) (lf 56630151012359) (lf 1630362445917470762) (lf 3383707))) (node (node (node (lf 13624270987) (lf 15704809578) (lf 13624270987) (lf 13624270987)) (lf 26941189365777) (lf 63227757764691) (lf 139104664576181)) (node (node (lf 30238247673875) (lf 13826023502) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579666835947542) (lf 5973286937) (lf 3490065)) (node (node (lf 121508719730837) (lf 138554572243056) (lf 121508719730837) (lf 121508719730837)) (lf 139101174472891) (lf 827491) (lf 3514795)) (node (lf 7046897705) (lf 7047028807) (lf 68726792478765) (lf 117657408552976))) (node (node (node (lf 25839664226315) (lf 11677769774) (lf 25839664226315) (lf 25839664226315)) (lf 8855301943827497320616) (lf 133605361344659) (lf 13872528070709319761976)) (node (node (lf 12282159239) (lf 117661569302606) (lf 12282159239) (lf 12282159239)) (lf 66524279136297) (lf 12765570287405265141786) (lf 3162419)) (node (lf 105563586494608) (lf 4228341815) (lf 15638257891) (lf 3539307)) (node (lf 32438747488267) (lf 120410416455883) (lf 1974479) (lf 12886147096)))) (node (node (node (node (lf 4764852231) (lf 117658213859356) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 15906480331) (lf 64329148555315)) (node (node (lf 3288473615) (lf 12886425658) (lf 3288473615) (lf 3288473615)) (lf 133602945163411) (lf 14832803989) (lf 139104127525053)) (node (node (lf 50031738707987) (lf 15369715802) (lf 50031738707987) (lf 50031738707987)) (lf 9150449853405299277976) (lf 121510733455517) (lf 3227973)) (node (lf 1876149) (lf 1745091) (lf 136904835915977) (lf 3408249))) (node (node (node (lf 900812294652559497) (lf 1597475) (lf 900812294652559497) (lf 900812294652559497)) (lf 11142112670088899641358) (lf 647245) (lf 66528306159669)) (node (node (lf 12013723795) (lf 13825998926) (lf 12013723795) (lf 12013723795)) (lf 16443154611) (lf 118211594469526) (lf 3162371)) (node (node (lf 120409073868947) (lf 16913309820) (lf 120409073868947) (lf 120409073868947)) (lf 102816283967642) (lf 6376054863) (lf 3490135)) (node (lf 127005875298439) (lf 118211393167559) (lf 15906726091) (lf 3506559))) (node (node (node (lf 7453250302387237781643) (lf 16643981347) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524526737) (lf 50033618214931) (lf 139104664330421)) (node (node (lf 47832446984211) (lf 1597541) (lf 47832446984211) (lf 47832446984211)) (lf 101717107957911) (lf 136903762043081) (lf 3490077)) (node (lf 1237135) (lf 139100906021037) (lf 1876195) (lf 3408231)) (node (lf 15637749927) (lf 13490512009) (lf 139104396091627) (lf 126453501706256))) (node (node (node (lf 43433863536647) (lf 131953073193006) (lf 43433863536647) (lf 43433863536647)) (lf 32439284441139) (lf 8929206032956583854226) (lf 136904835801273)) (node (node (lf 7896026202252887867526) (lf 126457662455886) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101717107974297) (lf 120410684874907) (lf 3408183)) (node (lf 417827) (lf 12953559225) (lf 15504007367) (lf 3285391)) (node (lf 90067113590792198824411146) (lf 129207314800843) (lf 1925295) (lf 119856968712216))))) (node (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 8634058123378647646346) (lf 1974385)) (node (node (lf 96216999387271) (lf 12886392886) (lf 96216999387271) (lf 96216999387271)) (lf 63225878470707) (lf 7852433491) (lf 136904768684216)) (node (node (lf 12416393367) (lf 138552290541646) (lf 12416393367) (lf 12416393367)) (lf 101717107875993) (lf 120410617757850) (lf 3359035)) (node (lf 1859747) (lf 581699) (lf 1908841) (lf 3359091))) (node (node (node (lf 10134610055) (lf 131951865233436) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 1695823) (lf 1666395090623021106)) (node (node (lf 1812127763) (lf 119859250413626) (lf 1812127763) (lf 1812127763)) (lf 8929061900174174208146) (lf 12617996333166656897046) (lf 1139544861982818492)) (node (node (lf 12550643867) (lf 136354072559706) (lf 12550643867) (lf 12550643867)) (lf 11584834534455803985946) (lf 139103053652125) (lf 3211591)) (node (lf 56628540153895) (lf 1876181) (lf 136904835670185) (lf 3187075))) (node (node (node (lf 5033517067) (lf 14362632278) (lf 5033517067) (lf 5033517067)) (lf 11879702695) (lf 925773) (lf 112434528969722038816768052)) (node (node (lf 7748434236364146507923) (lf 15436611686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443220149) (lf 8120901719) (lf 3350935)) (node (node (lf 10478164980977407000588) (lf 138553901154406) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 68723570860077) (lf 63229100089443) (lf 3473755)) (node (lf 8486322024707295297670) (lf 127008023044231) (lf 15772442795) (lf 95667175669776))) (node (node (node (lf 95117487743115) (lf 102266258800686) (lf 95117487743115) (lf 95117487743115)) (lf 106114751766673) (lf 102158438020455122562727954) (lf 2039929)) (node (node (lf 10268893319) (lf 16107044931) (lf 10268893319) (lf 10268893319)) (lf 101167352135830) (lf 1794139) (lf 3326245)) (node (lf 1581213) (lf 139101174472861) (lf 57731273482311) (lf 3309929)) (node (lf 15637881001) (lf 1663051) (lf 132507057627309) (lf 138548129792016)))) (node (node (node (node (lf 1335435) (lf 10940022812) (lf 1335435) (lf 1335435)) (lf 8633859947400709554314) (lf 6241755211) (lf 7584161841)) (node (node (lf 11745222795) (lf 117659958689846) (lf 11745222795) (lf 11745222795)) (lf 102816619602099) (lf 14832804051) (lf 14020102025498824900700)) (node (node (lf 119309428007049) (lf 126458199326806) (lf 119309428007049) (lf 119309428007049)) (lf 136901614280857) (lf 8389369947) (lf 3506491)) (node (lf 1417379) (lf 1630403) (lf 66527500755017) (lf 3506547))) (node (node (node (lf 13355901063) (lf 11677319203) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 43435743043599) (lf 134156727894194)) (node (node (lf 5570256915) (lf 128655343566906) (lf 5570256915) (lf 5570256915)) (lf 7852171315) (lf 119311441748119) (lf 210015311609918)) (node (node (lf 102814874558603) (lf 16107044965) (lf 102814874558603) (lf 102814874558603)) (lf 103916399583387) (lf 1135028616763637916) (lf 3490127)) (node (lf 56628540137479) (lf 56630151028807) (lf 1925227) (lf 3416479))) (node (node (node (lf 13624254603) (lf 1876131) (lf 13624254603) (lf 13624254603)) (lf 11745419407) (lf 925713) (lf 136905641320661)) (node (node (lf 954862087519248530) (lf 16644571256) (lf 954862087519248530) (lf 954862087519248530)) (lf 34638441930803) (lf 8120901717) (lf 3547567)) (node (node (lf 14832345243) (lf 138554169589866) (lf 14832345243) (lf 14832345243)) (lf 106115557187765) (lf 8634112179769926238370) (lf 3408225)) (node (lf 7046766631) (lf 8486466154191170060422) (lf 62129722712141) (lf 9664225296))) (node (node (node (lf 918828892453707914) (lf 113261375242286) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030800529) (lf 133605361377491) (lf 13872528070710125199448)) (node (node (lf 12282159251) (lf 16644595832) (lf 12282159251) (lf 12282159251)) (lf 1515577) (lf 12765570287955625001034) (lf 3457327)) (node (lf 12953297049) (lf 9298023808194401697948) (lf 1612345848116297766) (lf 3441003)) (node (lf 32438747504683) (lf 50033081278475) (lf 9298226494919463764140) (lf 95667712540696)))) (node (node (node (node (lf 873787397950750854) (lf 12886179868) (lf 873787397950750854) (lf 873787397950750854)) (lf 3288703019) (lf 630797) (lf 16175145137)) (node (node (lf 13892968591) (lf 131953610063926) (lf 13892968591) (lf 13892968591)) (lf 133603213615283) (lf 16443449557) (lf 139104664527069)) (node (node (lf 50029725442067) (lf 136353804124246) (lf 50029725442067) (lf 50029725442067)) (lf 7084382990303170461848) (lf 6241820701) (lf 3547567)) (node (lf 1876137) (lf 11953940565911115726914) (lf 108807456308923179341512744) (lf 3342709))) (node (node (node (lf 756688309946753158) (lf 12483584058) (lf 756688309946753158) (lf 756688309946753158)) (lf 11142112670088899674150) (lf 13893197967) (lf 2007157)) (node (node (lf 12013707411) (lf 138550948364346) (lf 12013707411) (lf 12013707411)) (lf 12416622771) (lf 972895731106496662) (lf 8658034801)) (node (node (lf 12550627467) (lf 16643981413) (lf 12550627467) (lf 12550627467)) (lf 103366643826842) (lf 778319) (lf 3408215)) (node (lf 100617059360903) (lf 56630687883271) (lf 1630362445917274154) (lf 3408255))) (node (node (node (lf 11476885643) (lf 16107044899) (lf 11476885643) (lf 11476885643)) (lf 62125695688745) (lf 63228026200147) (lf 139104933028053)) (node (node (lf 30238247673863) (lf 14362894422) (lf 30238247673863) (lf 30238247673863)) (lf 11437260579666835849238) (lf 8120901657) (lf 3522835)) (node (node (lf 8117414155484147122316) (lf 136355683172466) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399665309) (lf 860261) (lf 3539297)) (node (lf 11879653543) (lf 729161) (lf 68727060930637) (lf 119856431841296))) (node (node (node (lf 25839664226311) (lf 15369355310) (lf 25839664226311) (lf 25839664226311)) (lf 8855234388183685070992) (lf 8929206034056162730178) (lf 136905641238745)) (node (node (lf 14429642887) (lf 119860592590926) (lf 14429642887) (lf 14429642887)) (lf 66524279136281) (lf 121510733439179) (lf 3309875)) (node (lf 1335331) (lf 4228341807) (lf 128108608643271) (lf 3178861)) (node (lf 58827831894059) (lf 113813212455051) (lf 1974447) (lf 13087473688)))) (node (node (node (node (lf 4764917767) (lf 119857237147676) (lf 4764917767) (lf 4764917767)) (lf 11879686315) (lf 15906611405) (lf 64329148424243)) (node (node (lf 10035244958226898321416) (lf 12482797626) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 133603213598867) (lf 16443416725) (lf 139104597410012)) (node (node (lf 50031738707979) (lf 126458467762266) (lf 50031738707979) (lf 50031738707979)) (lf 1531963) (lf 139103053766861) (lf 3260741)) (node (lf 1026919682631073954) (lf 1679561) (lf 136904835915945) (lf 3424633))) (node (node (node (lf 1138699) (lf 1597603) (lf 1138699) (lf 1138699)) (lf 11142112669538808283150) (lf 647241) (lf 68727329415253)) (node (node (lf 14161207443) (lf 14362869846) (lf 14161207443) (lf 14161207443)) (lf 12685090997) (lf 1777753) (lf 3187075)) (node (node (lf 120409073868939) (lf 128658296356966) (lf 120409073868939) (lf 120409073868939)) (lf 1548349) (lf 761945) (lf 3539287)) (node (lf 6715398561535624495238) (lf 127008023060679) (lf 15906726059) (lf 3539327))) (node (node (node (lf 1155085) (lf 16644333688) (lf 1155085) (lf 1155085)) (lf 106114751783081) (lf 63227757748243) (lf 9298276040563618513076)) (node (node (lf 47832446984199) (lf 1876163) (lf 47832446984199) (lf 47832446984199)) (lf 101717107859607) (lf 119311441666201) (lf 3522845)) (node (lf 10403111055) (lf 139100906021021) (lf 1908965) (lf 3424615)) (node (lf 12416589993) (lf 15638143177) (lf 139104127639757) (lf 128652524994576))) (node (node (node (lf 9731956875) (lf 133052584837166) (lf 9731956875) (lf 9731956875)) (lf 63225610018867) (lf 8929206034056095482002) (lf 136905574121688)) (node (node (lf 1253401) (lf 128656685744206) (lf 1253401) (lf 1253401)) (lf 136901614297269) (lf 120960977617098) (lf 3424567)) (node (lf 811043) (lf 12953559217) (lf 15504007335) (lf 3375473)) (node (lf 102816082665643) (lf 120410416439435) (lf 1892559) (lf 10201374744))))) (node (node (node (node (node (lf 1335431) (lf 133051108442136) (lf 1335431) (lf 1335431)) (lf 129205167022219) (lf 8634058124478159274122) (lf 7584194665)) (node (node (lf 113809185431687) (lf 12214362166) (lf 113809185431687) (lf 113809185431687)) (lf 63225610002451) (lf 7852466261) (lf 1121530463204868280)) (node (node (lf 14563877015) (lf 119861129461846) (lf 14563877015) (lf 14563877015)) (lf 136901614297257) (lf 1810525) (lf 3391803)) (node (lf 434217) (lf 614467) (lf 66528037642343) (lf 3391859))) (node (node (node (lf 11208351879) (lf 133051376877596) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 5302214727) (lf 134706483716275)) (node (node (lf 3422740499) (lf 12483076154) (lf 3422740499) (lf 3422740499)) (lf 1482805) (lf 12617996333166656798742) (lf 1056863)) (node (node (lf 14698127515) (lf 138553095848026) (lf 14698127515) (lf 14698127515)) (lf 11584834533905444192282) (lf 1135028616763703500) (lf 3162443)) (node (lf 30239724199943) (lf 1026937276964864194) (lf 8855486620552901755048) (lf 3219847))) (node (node (node (lf 9597722763) (lf 14630469667) (lf 9597722763) (lf 9597722763)) (lf 96218744414351) (lf 630801) (lf 112434676543674628493180980)) (node (node (lf 15944596496403) (lf 15705047146) (lf 15944596496403) (lf 15944596496403)) (lf 16443154581) (lf 5973401625) (lf 3449251)) (node (node (lf 10478164998020038606868) (lf 131957099724906) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 68723570860061) (lf 106993846205060452603936802) (lf 3490139)) (node (lf 1384489) (lf 8486466157489772093634) (lf 1062978719843958954) (lf 100065222246416))) (node (node (node (lf 95118293049483) (lf 12886327342) (lf 95118293049483) (lf 95118293049483)) (lf 132504104607917) (lf 120410953392339) (lf 66528306077785)) (node (node (lf 12282175639) (lf 16107724912) (lf 12282175639) (lf 12282175639)) (lf 828762948696850582) (lf 51133398278219) (lf 3162411)) (node (lf 1253521) (lf 139100905971869) (lf 57731273482279) (lf 3342697)) (node (lf 15637749897) (lf 50033081294923) (lf 139104127393965) (lf 85772107743256)))) (node (node (node (node (lf 1597579) (lf 95667980976156) (lf 1597579) (lf 1597579)) (lf 8633913990596238000266) (lf 7315497035) (lf 13577380161132188991536)) (node (node (lf 13892706443) (lf 119858981978166) (lf 13892706443) (lf 13892706443)) (lf 100617462112403) (lf 16443416787) (lf 14020102025498824900668)) (node (node (lf 7969822186296669536392) (lf 128657222615126) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184553) (lf 6241869853) (lf 3522875)) (node (lf 1482915) (lf 1663171) (lf 66527500754985) (lf 3539315))) (node (node (node (lf 13356032135) (lf 11678277678) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488486540) (lf 12322848423038629232654) (lf 134156727763122)) (node (node (lf 5570453523) (lf 131953878499386) (lf 5570453523) (lf 5570453523)) (lf 4094107701) (lf 119311441649815) (lf 8658067577)) (node (node (lf 120409073885339) (lf 16108003440) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 1135028616360984732) (lf 3162451)) (node (lf 100617059377319) (lf 56630687899719) (lf 59930564976683) (lf 3539325))) (node (node (node (lf 10403045515) (lf 15435874339) (lf 10403045515) (lf 10403045515)) (lf 792729753094504590) (lf 1728595) (lf 136905641320629)) (node (node (lf 954862087519273109) (lf 16913006716) (lf 954862087519273109) (lf 954862087519273109)) (lf 31339772796951) (lf 5973385241) (lf 3383707)) (node (node (lf 12684861581) (lf 133057014022256) (lf 12684861581) (lf 12684861581)) (lf 106115557187757) (lf 8929260084949279064226) (lf 3440993)) (node (lf 3825606697) (lf 1646665) (lf 62129722712109) (lf 13087408144))) (node (node (node (lf 918828892453732493) (lf 117659421818926) (lf 918828892453732493) (lf 918828892453732493)) (lf 132504104607889) (lf 120410953375891) (lf 13872528070710125199416)) (node (node (lf 14429642899) (lf 16912449603) (lf 14429642899) (lf 14429642899)) (lf 31339772813337) (lf 12765570287955625000986) (lf 3506479)) (node (lf 12953297041) (lf 9298010295745849426076) (lf 1612345848116068390) (lf 3457387)) (node (lf 58827026571307) (lf 58829979607051) (lf 1974507) (lf 100065759117336)))) (node (node (node (node (lf 1105927) (lf 13087506460) (lf 1105927) (lf 1105927)) (lf 4094009387) (lf 7315628109) (lf 132506990739632)) (node (node (lf 7600842263877932630150) (lf 136351656640566) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 102816619585683) (lf 14564368533) (lf 139104664527037)) (node (node (lf 32437539397643) (lf 138552827412566) (lf 32437539397643) (lf 32437539397643)) (lf 9150449853405433594024) (lf 8389369885) (lf 3178821)) (node (lf 1482925) (lf 1646787) (lf 108807751488355205353373736) (lf 3252619))) (node (node (node (lf 900803498022609030) (lf 1572899) (lf 900803498022609030) (lf 900803498022609030)) (lf 11142049619144025096206) (lf 13893165199) (lf 68727597867123)) (node (node (lf 14161191059) (lf 1572931) (lf 14161191059) (lf 14161191059)) (lf 12685058227) (lf 118761685926038) (lf 1056889)) (node (node (lf 14698111115) (lf 16644874360) (lf 14698111115) (lf 14698111115)) (lf 103366643761306) (lf 6376087639) (lf 3424599)) (node (lf 127005875364007) (lf 98530627489893313900199942) (lf 1630361895557480490) (lf 3441023))) (node (node (node (lf 13624369291) (lf 16107462768) (lf 13624369291) (lf 13624369291)) (lf 62125695688721) (lf 63227623530515) (lf 139104933028021)) (node (node (lf 47830433718279) (lf 14630469699) (lf 47830433718279) (lf 47830433718279)) (lf 11437260579116744491030) (lf 136903762043093) (lf 3244315)) (node (node (lf 1269911) (lf 138554706460786) (lf 1269911) (lf 1269911)) (lf 139100906021045) (lf 893029) (lf 3342691)) (node (lf 12416524455) (lf 14564270279) (lf 68727060930605) (lf 9664503824))) (node (node (node (lf 43433863553039) (lf 126455514972206) (lf 43433863553039) (lf 43433863553039)) (lf 8855301943827363070096) (lf 8043744303020015894674) (lf 136905641238713)) (node (node (lf 14429905047) (lf 13825253454) (lf 14429905047) (lf 14429905047)) (lf 66524279021593) (lf 121510733439131) (lf 3326259)) (node (lf 319523) (lf 4228309039) (lf 15638257863) (lf 3244397)) (node (lf 58827026554891) (lf 129207314784459) (lf 1925351) (lf 113259898847256)))) (node (node (node (node (lf 4765048839) (lf 15369207836) (lf 4765048839) (lf 4765048839)) (lf 12684992683) (lf 14832738445) (lf 1666395641519816786)) (node (node (lf 792713258540826760) (lf 13087752250) (lf 792713258540826760) (lf 792713258540826760)) (lf 6863008549520194945170) (lf 1761367) (lf 139104597409980)) (node (node (lf 10404224881745549475850) (lf 128657491050586) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 32439015923739) (lf 121510733389981) (lf 3293509)) (node (lf 1368103) (lf 1745097) (lf 128108608430249) (lf 3449251))) (node (node (node (lf 5033287691) (lf 13825064995) (lf 5033287691) (lf 5033287691)) (lf 97318524510375) (lf 925775) (lf 68727329415221)) (node (node (lf 12013756563) (lf 14631305306) (lf 12013756563) (lf 12013756563)) (lf 12416622741) (lf 5973401685) (lf 3227907)) (node (node (lf 8043618171440365453450) (lf 131956831289446) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 33539064504349) (lf 1056861) (lf 3359067)) (node (lf 8486322024707362447522) (lf 118210990497927) (lf 130307900334251) (lf 83572547584016))) (node (node (node (lf 15944059559947) (lf 16912449571) (lf 15944059559947) (lf 15944059559947)) (lf 97318524493969) (lf 63228026183699) (lf 9150688575524852891828)) (node (node (lf 10268893331) (lf 15435874371) (lf 10268893331) (lf 10268893331)) (lf 100617327796375) (lf 136903762043033) (lf 3178789)) (node (lf 10335993998) (lf 139101174472885) (lf 1941733) (lf 3457383)) (node (lf 11879653513) (lf 14564270217) (lf 139104127639725) (lf 131951059927056))) (node (node (node (lf 96216999387275) (lf 136351119769646) (lf 96216999387275) (lf 96216999387275)) (lf 63225878454323) (lf 1744981) (lf 136905574121656)) (node (node (lf 31337759301653) (lf 131955220676686) (lf 31337759301653) (lf 31337759301653)) (lf 106115288719529) (lf 120960977617050) (lf 3473719)) (node (lf 1368227) (lf 12953526449) (lf 127008828350631) (lf 3457393)) (node (lf 102815948431499) (lf 129206509461643) (lf 1892527) (lf 15369175064))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219a4adc46d0965 0x240a4aec7cb04ae 0xe2c2b5495f887e 0x5f42b64961870a) (w 0xea4259496382ee 0x1d663d9875892cb 0x1d744b3c79f0dd5 0x25ae26a880092d3)) (q (w 0x25b64a884d51009 0x1e724b5c96b1285 0x13741d3496f8f3e 0x25c63cf874e89bb) (w 0x161c336479d8f3a 0x1b3c3d886ac92e7 0x25de3d9879892eb 0x1d2c3d8c7b30f61))) (q (q (w 0x1ecc38249798d5a 0x24fc22687da8e0b 0x1c7c3a486e292f7 0x1d7a4bec3950312) (w 0x26062b8897f8d92 0x1e624c1c1d705c9 0x261635687b18f62 0x25dc37c498792e6)) (q (w 0x26261fd84fc92ef 0x1f724c5c2ed05c9 0x108c1d3498d889a 0x1b4e3a986d2931f) (w 0x1f8a4c8c1a90469 0x26564a88993889a 0x265e490850f1049 0x1f2a4ccc7bb0d59)))) (q (q (q (w 0xdd4433499b889a 0x24fc0d98894933b 0x26860fa8238933f 0x268e0c1829d0029) (w 0x57a379c7a50de5 0xb0433149a581ee 0x190c1a0868e934f 0x164c30749a98d5e)) (q (w 0x160425c425584aa 0x26b615a829e9357 0x26be10f82230d3d 0x22d24d8c64b0c5d) (w 0x226a1a8c8cf06a2 0xd461a8836506ba 0x26ce3d587ad0e99 0x524dac5a10cf9))) (q (q (w 0x1ea24dbc8d5108a 0x1d4c3a849b98d9e 0x1cae3c0872a8ea3 0x1bf2396c7530e59) (w 0x1ecc39f46c78d8e 0x1c324dec74b1377 0x1eb438346cb8d96 0x1b2e3658746937f)) (q (w 0x212646c88490029 0x524e0c9bb0f51 0x524e1c86111e2 0x524e2c8b91072) (w 0x1ab241ac89f106a 0xff445d47b78f6e 0x14741f98500938f 0x136626c84dc9393))))) (q (q (q (q (w 0x1376424808f11e9 0x22f24e5c6c90dd9 0x180443349cd8a66 0x213400a49cf9176) (w 0x4cc09b8014909b 0xe3c1c884fc93a3 0x1be63d986f893a7 0x27562af85610d39)) (q (w 0x1cca4ebc79f0e6d 0x20c400a47338f66 0x1e043dc48319112 0x1bb635686ed13b3) (w 0xe9a378c6cd0de1 0x131444b49db8a3a 0x1ccc3a5488d911a 0x277e3d687aa93bb))) (q (q (w 0x57a4f0c1db0339 0x9640ce49e3812a 0x279649d88611102 0x27964f2825d1101) (w 0x211648588450339 0x1a7a485c7170729 0x6724f3c55f0ac2 0x1b92430c93b10c2)) (q (w 0x1402362c1890d8a 0x192c34046e587fa 0xe0410e833293d3 0x193c4f049eb869e) (w 0x5fc34086850ac2 0x27b62b0862c93c3 0xcea4f7c3530669 0x14c442449f180a2)))) (q (q (q (w 0x27d609c815e93e7 0x27124fbc46f096d 0x60c17549f9811e 0x4c442449fb82fe) (w 0x57a4fec139026a 0x2340af49ff820a 0x27e445d4a01826a 0xe341c884ba93f3)) (q (w 0x28161bb88669407 0x281e45d8885012a 0x1bea131c2630701 0x192c3164a09937e) (w 0x1d063d687409417 0x19f2506c4ef0e6a 0x1adc4664a0f8c96 0x284e35b88969423))) (q (q (w 0x1a0237ec9670df9 0x54c066496785da 0xf320a9c2c30936 0xff427e42c3871a) (w 0x250422c891c879b 0x285e2c3856e942b 0x2866417886b0029 0x27ee50189fb0029)) (q (w 0x210646988410029 0x250a15cc2b90199 0x15843154a1b8d6e 0x5fc0e04a1d8ab6) (w 0x1eee3a987ba8383 0x287e35c86b712a1 0x28861a6828d0665 0x288e2ae85610cfd)))))) (q (q (q (q (q (w 0x384512c29705c9 0x1dfe364877e944f 0x28a643784c510fd 0x1da2515c6370ce1) (w 0x7d419247698f66 0x65c18c4a2d868e 0x113c2824a2f8322 0x1e7c3c44a3187ca)) (q (w 0x188451ac7091467 0x1ece3d98784946f 0x28e60c88197062d 0x9c251dc6cd0f1d) (w 0x75c0df427183ba 0x28f622687d4837f 0x28fe44781a91239 0x1bea520c7b30ef9))) (q (q (w 0x1e12521c7870f5a 0x1e6433947859372 0x291622689109373 0x291e07a80ef0029) (w 0xcd22f6c55f0bd9 0x1e6a524c2b5057a 0x19bc346879b93be 0x8f437e82d09497)) (q (w 0x293e37e823c949b 0x1aac14281f51499 0x294e3d286ba94a3 0x29560c480010dbe) (w 0x19c252bc1ef03ee 0x13543384a598c72 0x297619e833494b7 0xb4252fc7ad0f0d)))) (q (q (q (w 0x1ecc3cc4a6192ee 0x8f2532c62114c7 0x67c2b84a6783ea 0x1e1c3d6875a94d3) (w 0x22ec0b487f694d7 0x29be1f285b094db 0x1aee35e86bb0001 0x19ca35ec9bf0eb5)) (q (w 0x1ba24bbc2d512ee 0x1c1e3838a718f5a 0xe02539c1510a5d 0x29de1358a7586de) (w 0x21fa53cc1910326 0x240253dc8b303ea 0x14d44454a7d8a6a 0x2a0629a890294ff))) (q (q (w 0x13fa541c5351209 0x14d447a4a858272 0x6a416a4a878a62 0x1aac14283269513) (w 0x2a360d4823c9517 0x1a42366c6cd0e1d 0xbd452d470f8c6e 0x2a3e068815e94b7)) (q (w 0x153a548c1a90ae1 0x1ea22a7c1850ab6 0x145c3464a938e0a 0x1b2636486fe952b) (w 0x290e1688a430c45 0x1f4254bc53311e5 0x113447f4a99889a 0x26e62c389b89537))))) (q (q (q (q (w 0x1a7254ec5870ce5 0x11344024a9f8c6a 0x291652287d29543 0x13f44edc51913b5) (w 0x2a9654c88fe9547 0x2a92553c53511a5 0x14d454b4aa982d6 0x2a363558a8c952f)) (q (w 0x2942555c4950cbd 0xaec3504a518352 0x1e1e5388786955b 0x29c630f85c9153d) (w 0x1a8254fc4f7066d 0x2ac62838aaf8c6a 0x276a559c13b09fd 0x1e043b74ab58776))) (q (q (w 0x16dc55cc70b156f 0x1a8c162869c9577 0x1b26364875e957b 0x2afe2b886bd1515) (w 0x2b062a281a903ea 0x1daa561c1f50b69 0x2b1637d876b8f5a 0x16ca563c5351081)) (q (w 0x11e255cc3251572 0xbfc1c04ac9891e 0x2b362a285b69597 0x1db2567c5c90d45) (w 0x16c43c4c7890f3e 0x1b341904ad18c3e 0x2b5621983e295a7 0x137256bc5351141)))) (q (q (q (w 0x2a1c21280930a62 0x2b660d482d089bb 0x247256dc5311149 0x14c448f4add8a62) (w 0x2b8624c86a295bf 0x2b8e1c783910a09 0x29b2572c53511f5 0x29b654082f50a6a)) (q (w 0x1c5c397c7a50e5d 0x1c5c3d2872695cf 0x24121f8c39507e2 0x25450c47278c6e) (w 0xfec2824ae98126 0x2bb61a986a095d7 0x1a4a54ec6a71539 0x4dc4e24aef8b96))) (q (q (w 0x2bce2fc88ba95e3 0x233257ac27905c9 0x125c0674af785ea 0x2322067c0c5057e) (w 0x2be62f782bf8886 0x141257dc5351175 0x1e7c3ae4afd88da 0x1e7e4c181c08ebb)) (q (w 0x20524c1c531117d 0xbc25d4aff868e 0x124c1d34b018056 0x9c01784389607) (w 0x1c0c51d8624960b 0x27e251dc2d70a8a 0x12e24fcc8bb0126 0x1e1c3124b07805e))))))) (q (q (q (q (q (q (w 0x2c2e22187ca9613 0x2322586c3d7096d 0x4cc0af4b0f9616 0x14d44e388be9623) (w 0xf7c1d34b138a62 0x12ec4e64b15892a 0x30425d88bc962f 0x2c6645f813f0a6e)) (q (w 0x15c58c84fb162d 0x2c5c2188afa962f 0x2c5e112836a8863 0x260a58cc3c30975) (w 0x4e44c14b1b824e 0x10c60af8b1b0862 0x10c258dc6fd0469 0x9e41754431886a))) (q (q (w 0x22fc23789f8963b 0x17c415f4b1f8a62 0x2c860c8831a857f 0x2bea591c41909fd) (w 0x298c31144318862 0x226a531c6370ce2 0x27e421c4afb83ea 0x12ec29a846f1176)) (q (w 0x2c964c18431139a 0x19f434282c10cc1 0x2ca62658670964f 0x141255cc6ab1571) (w 0xf0c4e8815f163e 0x22fc21888b91072 0x2c9429a88bb0a62 0x12c421c4431939a)))) (q (q (q (w 0x291c589808f163f 0x14d445d88391172 0x2c4c09b85050862 0x10c441c88b9148e) (w 0x23142a288c68863 0x20e445c8a469627 0x29c653885b09073 0x19f2592c6c905a9)) (q (w 0xad418a4b2b8c6a 0x2cbe1fa8438965b 0x169a218c4311305 0x260e33e868103ca) (w 0x16d2218c4311399 0x22c21c49cd956e 0x2cce0eb81c09663 0x5259ac79f05d5))) (q (q (w 0x1a4a3f5c7f50fd6 0x1c5a367c6cf0f52 0x1c5e1ca800114a6 0x294e2ff85fb0a99) (w 0x2cde13d828314a9 0x2ce634c82c50cc5 0x2c9a0c5c18b0029 0xbaa59dc67d0ac2)) (q (w 0x161433f4b3d8532 0x2d0614c833a967f 0x1a8a5a1c34f066d 0x125434e4b45867a) (w 0x2c6e58d82d6968f 0x19f25a4c1a90d56 0xb141b84b4b8b4a 0x156c2a64b4d8d32))))) (q (q (q (q (w 0x65401983a68a9b 0x2d3e29a88fc8067 0x233a5a8c53510d9 0xf5c1e44b538d66) (w 0x14ac1d1852c8793 0x14b623684b68a57 0x2d5628e83f70a01 0x19f25abc4990c55)) (q (w 0x1a025acc5a509b6 0x12ea5adc67d03ca 0x107c04f4b0d961a 0x2c8e591850496bb) (w 0x19c25afc2990c65 0x18dc3d8c6ad0f62 0x2d8e4bc854096c3 0x13b45b2c7410f69))) (q (q (w 0x1acc2868b678d5a 0xfb438b4b698a62 0x15c2014b6b87ce 0x197a5b6c4ff09fa) (w 0xcd25b7c2bb0c52 0xc7c3124b718272 0x1b3c39f431f8b6e 0x172c2d846cf89da)) (q (w 0x8c1ed80388e7f 0x114438b4b7383c6 0x1e043a2445188b6 0x116e2db84ed0ede) (w 0x1dbe15d82c50665 0x114e229827d12f9 0x15023c0c3c10975 0x1e325bac4ef137a)))) (q (q (q (w 0x2dde3a3861f0ea6 0x18b25bcc44d0f89 0x11043e24b7b8532 0x1cdc4b8854096fb) (w 0x25c62878b628e6f 0xe525bfc2071681 0x15025c0c721087a 0x141c5b14b8389aa)) (q (w 0x2e1e0ea81c0970b 0x1eee35687bb0e75 0x2d8a5c4c7b50d59 0xd744074b8b8a2e) (w 0x2e36286850f1102 0x2e3e3d587ad1711 0x14345b14b918d1a 0x1eac3d687b49727))) (q (q (w 0x1c8639083948f6b 0x1eac3d6874d0a81 0x1ab44ec875e8f57 0x1d7e43d85870ad6) (w 0x19fa4ecc08f02bd 0x1d4c39d4b958b46 0x1ab43da86928e77 0x2e5e01b81e88f6b)) (q (w 0xc9c5ccc6cd0f79 0x1ea43464b9b8d5a 0x2e7e21f886c973b 0x1ef4381c7150e05) (w 0xbd45d0c6ad05a6 0x20bc4e84ba381b2 0xb425b49d190d6 0xd1c1914ba58966)))))) (q (q (q (q (q (w 0x2ea61358380974f 0x12ca5cfc5f9173d 0x12f45d5cba50796 0x2ebe25e84b2975b) (w 0x7025cfcb9f10f5 0x2ec617182e50056 0x2ece226816b0f89 0xba25dac5870ad5)) (q (w 0x275c2524bb783ba 0xbfc1714bb98e9e 0x193c148862c9777 0x1c6e38d8394977b) (w 0x19f25dfc2c50669 0xc0c1744bc18b32 0x2f16325869c9787 0x20be435882f148d))) (q (q (w 0x169a523c67905c9 0x3ac2714bc783b6 0xe525e4c4b30976 0xaec331471f8e3e) (w 0x1ab25e5c62b0c66 0x7342cb47b98f72 0x2e7a0e6c56b0ae2 0x2b9c1ca4b9f8bde)) (q (w 0x1d1e3a9874695cf 0x14125e6c49309f9 0x2e643564bcf827a 0x2f464c3887a9733) (w 0x21da3afc75f10ed 0xdcc4324bd197a2 0x2e665cc832297a7 0x13ba5eac33d0701)))) (q (q (q (w 0xe025b2c6ad16ca 0xf042594bd783ca 0x2f6e0cf856c97b3 0x1a025eec0f50971) (w 0xe4c2a74bdf8606 0x2d605a82b88a9f 0xa9215cc1850a99 0x5fc0de42a58306)) (q (w 0x7160bf81c4837b 0x197a23bc39108ed 0x1584330454d8ac2 0x15460c285508cbf) (w 0xa8a1e3c38d078d 0xe4423d42a38306 0x8260c0820888f7 0x83a105c1810415))) (q (q (w 0x604106420f8302 0x11d61c88474841b 0x11f223cc39108f1 0x5fc0e1447d8722) (w 0xf2e1c683ca8387 0xa8232ec5610cb9 0x60c14f42a18306 0x19862b089a6853f)) (q (w 0x842331c5610cc5 0xe3c20242118302 0x17ae2af85ea880b 0x101a201c38f0805) (w 0x15742d34407871e 0x16ae2ae85aa8b4f 0x16a22f4c55f0bd1 0x60c4d645a98aba))))) (q (q (q (q (w 0x26b60478ae8934f 0x2c520dfc17f037d 0xe445644ae98ac2 0x2aae2b08aaa9593) (w 0xf22529c18514a5 0x15845b743c9871a 0x2ce624c8b38962b 0x16524b9c6b512e5)) (q (w 0x156432345958aaa 0x165e2aa85968c8f 0x1912324c5590c91 0x5ec14546458ab2) (w 0xa260bd82888517 0x11922ecc5570bb1 0xe2423044658712 0x118e1c4846288c3))) (q (q (w 0xee20fdc17903f5 0xe141db43b9870a 0x15260be8548876f 0x296a2a3c17d0a8d) (w 0x1ad412a4a5b8d6e 0x295e0bc8a5684ab 0x2e4a1c3c38716d5 0xe242284b6b8a62)) (q (w 0x2dbe2988b7488a3 0x2229c38908a5 0x1b0c00046c18d82 0x635f80008d87) (w 0x622058c6d50161 0x1b840c446bf8dbe 0x62637181888dab 0xe521bcc71106f1)))) (q (q (q (w 0x1c741ca46df8e32 0x1ab63de86ac872b 0x1b6a36cc7ad0db1 0x1c5436e46db8ea6) (w 0x2c638a80b08dbb 0x1b9a370c7a50e45 0x1e941bc46e38f4a 0x1b563d386d486f3)) (q (w 0x236fc7a70dbd 0x1e5c38d40018f2e 0xe563bd83948dcf 0x1c7a360c7490d81) (w 0x1c4c37b47118e92 0x1b0e38986c28def 0x520bfc17f0029 0x61400a418f831e))) (q (q (w 0x5d60ba8014830b 0x520c0c1810029 0x63400a41838306 0x1c4e4258014831b) (w 0x5238ac8510029 0x215c00a471990b2 0x1c7640680148e37 0x5238fc85d0029)) (q (w 0x1f0c00a472390a6 0x1e003819c802b 0x672006c00d0339 0x20f40ce40118022) (w 0x15261c58548833b 0x15222a3c38b0a8d 0x154c2a345498aa6 0x1d2646e884c8a8f)))))))) (q (q (q (q (q (q (q (w 0x15423a9c3930571 0x156c52945518ab6 0x1e5e2478b148ef7 0x6123d2c5611671) (w 0x20ec0ba41858726 0x1c4e46d871282eb 0x1c520cec8dd0339 0x23a438c471591c2)) (q (w 0x1c6e473871a8e33 0x1c7a38ec8170e39 0x238c391471f91da 0x563e780148e47) (w 0x2daa3d3c3751459 0x5ec22947ad8d66 0x1ca63a0872888a7 0x269a3dec119174d))) (q (q (w 0x9c17547c385b6 0x3400381828f9f 0x20f63a08b88901b 0x18b2425c3eb16cd) (w 0x25f2426c4770186 0x163c4be485187aa 0x19dc1c0458d8b1a 0xb8c0798b8690a7)) (q (w 0x154106485785ca 0x217659982ea90b3 0x237600280bd1669 0xcd4474c21f0419) (w 0x304516c33b11db 0xea421c4a538016 0x2ce636086f4962b 0x2d9e09c83f90a01)))) (q (q (q (w 0x18ca5abc48d16ad 0x21b25b5c62d091e 0x2adc3dc4b758bfa 0x2e4e43c887b0e7e) (w 0x2e9e350822b0bd5 0x13c25f0c1250669 0x2f423b49c19382 0x2f962a1863297c7)) (q (w 0x28625f3c0510419 0x2fa60068011000e 0x2fae13c844f0c5d 0x2f925f6c005027d) (w 0x1ed25f2c279089e 0x1ed643c887b0b96 0xc925f7c83d09e1 0xb92549c6931526))) (q (q (w 0x21ea5f8c29b01da 0xd4c3514bf38b96 0xa644768b4097eb 0x2fde23884ba91db) (w 0x1a425fcc3c50975 0x117c1c34bfb93be 0x1ca639484ec97fb 0x13ba3adc9df0eb5)) (q (w 0x1d825ffc78d0e8e 0xec42b584ed0e8e 0xc3c5f4476187d6 0x2e22600c8750616) (w 0x300e1a38bfb97f6 0x1a82602c72b085d 0x3642524c07891e 0x302e31a861e9813))))) (q (q (q (q (w 0x1d9a3b2c7110ec9 0x297c30f47678d86 0x16c455b8738981b 0xfac1d885450946) (w 0x15c50c4c0f88b2 0x2e9427e84ff0172 0x17544be4c11896e 0x2e9c34e45d58bae)) (q (w 0x304e32a869c8baf 0x1a0260ac44f096d 0x30661768c178c6a 0x153246ec0c311b9) (w 0x9e419a4c1b858a 0x2ddc2764c1d8222 0x307e1d484ba96ef 0x1a8a610c0290975))) (q (q (w 0x2fa260dc69d1836 0x2b9c2314be990ea 0x308e1f584ec88c7 0x2e362838b8d0d45) (w 0x12da0e9c1d30b29 0x14941d34c2581d2 0x113c6124c278a46 0x1de636287789853)) (q (w 0x13ca5a3c493168d 0x172c346431f863e 0x12cc05e847a9857 0x59c3e24c2d8972) (w 0x30c607484b8985f 0xac633982b10c8d 0x30ce32884690c55 0x219a158c2b10cd9)))) (q (q (q (w 0x219a61ac6a106ca 0x18b261bc7c502de 0x2a42324c398ca6 0x100a232c4a3094e) (w 0x123c60d4c3b8836 0x2b9c2324c3d8d3a 0x19b40e9867095cf 0xb3e167828883a7)) (q (w 0x188430f80af08c1 0x118607c8bf8815f 0x16c25fcc3a90971 0x3042206c417081a) (w 0xef4259441788da 0x1eae3d586909823 0x1402615c6371855 0x43a61fc13d0802))) (q (q (w 0xd6c10640b5816a 0xd4c19b4c418676 0x2ee65dc85409887 0xa8a622c3c50971) (w 0x312619b8c47856e 0x9e41694c4b8676 0x313e4d1833a989b 0x11e2628c12d066d)) (q (w 0xb92629c5010182 0x172430b4c55817e 0x31661d884a298af 0x11e462dc0c314a5) (w 0xcd410e885898bb 0xd3c100833698bf 0x318e2c28c5698c3 0x319613c844f0c45)))))) (q (q (q (q (q (w 0x304633c4030a01 0x31a65b684790016 0x2fa2635c29905c5 0x146c1d34c6d86b6) (w 0xefc25c451b8a3e 0x31c6181838098df 0x1a4a639c16b10cd 0x31cc3e249b39366)) (q (w 0x178434e4c738882 0x113c1f28a7098eb 0xa92538c4ff0a02 0x31de17582e9056a) (w 0x1fb263cc0f30376 0x1a0263dc8670622 0x135c1d34c7d897a 0x3e46224c7f89b6))) (q (q (w 0xe7c2d08b269903 0x321632f86809907 0x6f2629cc5309f9 0x160c01581d705ba) (w 0x1a8a16ec6850972 0x1a82643c5df06b6 0x27a644c65706ae 0x2fc151406d80da)) (q (w 0x153a645c333066e 0x1b8c0fd4c8d8bee 0x28cc30f41fb8d7e 0xa5c17546e38f6e) (w 0x32462c2856e991f 0x1a12649c2c50cbd 0x325e2ce8c95860e 0x197a64cc1dd0d09)))) (q (q (q (w 0x171a64dc5a70326 0xda45f44c9d87ca 0x117c361436786ce 0x1c84432831f03f2) (w 0x21cc2858509171a 0x17242db882d10d2 0x11545fe431f8b62 0x15044de84f0971b)) (q (w 0x316622c8c5897fb 0x316264fc4bd16c5 0x291c31647bb8f76 0x17941348616948f) (w 0x316611586a08bcb 0x328620e841b09f9 0x31fa651c51d1789 0xcd2650c46d1942))) (q (q (w 0xa543174ca58532 0x32846514ca78c9e 0xd742944ca198fe 0x328e3258bc50d3e) (w 0x31b2654c5e30d3d 0x17845e24c6d857a 0x11ae23589db074e 0xe02426c84d0c55)) (q (w 0xa645d84cab869e 0x32be1bf8616995b 0x169a658c0f70971 0x18d433f4cb383c2) (w 0x18f402283f0996b 0x314a1f8c68d0b66 0x15142b54c5387e6 0x7244be4cb78752))))) (q (q (q (q (w 0x102c10b863d0c7e 0x16cc346860f0892 0x15142e58b930ada 0x21e443b887b0f6a) (w 0x1dac2fc85fd0be6 0x2e243be87a90eba 0x21a443989750f6e 0x21f4639886d105a)) (q (w 0x196434042178b0a 0x85e10b88808cb3 0x17e42f98bf310f1 0x21b44ba87a90d1a) (w 0x19f431a888118e6 0x19544c14217842e 0x6b443147b5873e 0x219c1f783030d86))) (q (q (w 0x117c39086070b62 0x18d4342861f08aa 0x260c2c285890812 0xeec2b58571074e) (w 0x15143da8c2d0752 0x17cc43c887710f6 0x28cc3b585f90bfa 0x21ac3db8b890eba)) (q (w 0x20b4434887310ea 0x21f42728c7310da 0x20450c41ad842e 0x327c0d64217810e) (w 0x168c2cc81c0835b 0x16141da856a97e7 0x18d4055867d0d76 0x32e62a2861f0c4a)))) (q (q (q (w 0x187c31282ad0c91 0x32f632a83a69977 0x21dc1f48cb91215 0x10c2fc85fd10f2) (w 0x1d7451984ed09de 0x1edc26184bf0e8e 0x21a44398b631332 0x1164639886d105a)) (q (w 0x177c34f4cb990fa 0x6b465c886e997f 0x31cc5ba41ad993e 0x1264247898896eb) (w 0x30262638c089973 0xfc2629c3a318a5 0x21a44398b930b96 0x1dac4ba87a918e6))) (q (q (w 0xfc643d88791712 0x85c21c83fd105d 0xea425984b908de 0x21bc639886d0ad6) (w 0x13f2417c7b70eba 0x187c22784b3156a 0x19f42d8863507ca 0x220441785850c0e)) (q (w 0x112422687c507e2 0x1dac2f9887b088a 0x15143db8b891466 0x21ac43785f910f2) (w 0x21c4639886d10ea 0x304c1d343f190fa 0xc44433482f93b6 0x22c5bc4ab58d02))))))) (q (q (q (q (q (q (w 0xea4639886d0872 0x1fb42638b6296f3 0x6942294ab5956a 0x188413c82e310c6) (w 0x2ad431a86770c3e 0xf942d885cd0b9e 0x15b41d7819f16f2 0x151443985850ad6)) (q (w 0x1dac3db8a330eba 0x31ea229c87d1712 0x114c3428b63098e 0x17e443c85f310f6) (w 0x31cc436887707e2 0x6b664f81ad16ea 0x1294251801d0771 0xee65148b62803b))) (q (q (w 0xfc61cf83bb1859 0x30c2229c79d0a81 0x21dc2a2875f0752 0x13543f684bd10fa) (w 0x31cc4368b630be6 0x8542d9475f90fe 0x72c0c485cf0c1e 0x18ec339856d0e22)) (q (w 0x161c22484450c72 0x21a4439887b17a2 0x1e643be8545105a 0x1dac3db875d12ea) (w 0xee20c4c8771712 0x1c920e5c8790ebe 0x2dd40e542158dbe 0x2fa20d6c1ad173e)))) (q (q (q (w 0x14a20e5c36306be 0x1e4c32243b9873e 0x2e9c5e246458e22 0x1c9632583f309ea) (w 0xace15984870c89 0x1124349868d088a 0x11c407884b68ebf 0x11a4326862a8f3b)) (q (w 0x1a4c159868c956b 0x25d43d4875e8567 0x22045cf88790b96 0x6b430c886910e6) (w 0x21c23afcb6310f6 0x10e41f2872509da 0x1d1c22687c5042e 0x21ec639886d1332))) (q (q (w 0x18ac31680c3089e 0x2dd44c182b907b2 0x1d7c325867d173e 0x6b443a886b10fe) (w 0x30ba0d6cb63097a 0x2d8c26a87ed089a 0x12da0d6c1ad10f6 0xadc14f421788e2)) (q (w 0x1d7e14e833a8e4b 0x31cc43685f30359 0x26164c28672835b 0x21ea5bcc7110f25) (w 0x203c61b8b93889a 0x17cc44081ad0a2e 0x11ea5d3cc7310da 0x2f45ec4c138916))))) (q (q (q (q (w 0x15aa617c3c10972 0xc7c303856d003e 0x62465d84e70b62 0x1d1c43b86890a8a) (w 0x2e2452f876b1332 0x1c443c987b70eba 0x21a4439887b0892 0xc7e0d6850b0a12)) (q (w 0x2e9c18f8b9f10f1 0x21c443e8b750be6 0x6b218fcc7310da 0xc7e18f84e78a7a) (w 0x306a388c73b0f19 0x219261bc3a30bc2 0x11741a986c303f2 0x18d400f80af10ce))) (q (q (w 0x1a8c34e856b0ada 0x16dc2d885c90c0e 0x1c8448583e50e5e 0x21cc227848309fa) (w 0x1394283882d10d2 0x32ea00fc545081a 0x7c30f848916f2 0x1d7420681890892)) (q (w 0x2e243db876b14be 0x17cc43c887b0a8a 0x6b443488730bf2 0x21b418f8ba70d12) (w 0x21f45ba887718e6 0x21fa00fc1ad0a7a 0x62631a864b17a2 0x203c5d385071869)))) (q (q (q (w 0x6220fcc1ad0a1e 0xc7e00f8ba709ce 0x7e2273c3a30bd5 0x21b42fe85f3063e) (w 0x12ea0fcc87118e6 0x2fc1dd8a1901ea 0xae4619863309c6 0x26241f984d90bfa)) (q (w 0x328427e83cd09fe 0x21d4435841708da 0x2e9c00f81ad0a0e 0xc7e639886d03f2) (w 0xc44636822b06d5 0x1fb43508367061a 0x192c5e28b5b0d02 0x21bc25e8a29098e))) (q (q (w 0xcac5cc886486cf 0x9e42f589c90222 0x1a84316833d0456 0x624639886d0d3a) (w 0xd9c5cf82b90be6 0x7c0fc831f16ea 0x31cc436886b174e 0x129200fc1ad0a0e)) (q (w 0x1364618418988b2 0x7e622c84a2835b 0x26e215cc9a30669 0x1b2c192431f92ea) (w 0x105e13c82e286cf 0x1a7a4dcc6950cf9 0x19d41d381cb083a 0x21d443583dd0b46)))))) (q (q (q (q (q (w 0x178465e4a298926 0x168c0e586a30d42 0x21ae43a886b0b42 0x1a7a43ac6970701) (w 0x184430a81cb10a6 0x195c33f41cb8b46 0x99c1358c0117d2 0x300443a867e90a7)) (q (w 0x214c30b88530bc6 0x21ec44081cb10a7 0x1ae4359886710fe 0x303439a41cb8d6e) (w 0x72e0e5801e90eb 0x21ea5bac6cd0649 0x21ac4294b9f8be6 0x21ac514885290d7))) (q (q (w 0x21ec35b887f10ce 0x7c35988810d72 0x214e0618478803f 0x1a7a435c30f0d09) (w 0x2ecc43d4a29844e 0x145c4d98540974f 0x2ece24a865e9367 0x3b41524bd18cfe)) (q (w 0x1eaa606c2e305d2 0x5ac13a4c318a2e 0xa2261ac193032e 0x187c3108457059a) (w 0x1afc3ab86f30a8e 0x164c2c885d50d8a 0x25cc1a58349068e 0x30ac34686710cda)))) (q (q (q (w 0x1ecc35486370d22 0x25bc3a689df0e96 0x46427742cd8e9e 0xac05e817e8a8f) (w 0x164e07a815e8b23 0x222a615c5170e1d 0xf0c25c4c6d8882 0x31ee22687c698e7)) (q (w 0x222a64fc203066d 0x10cc2824cbb887e 0x1fba219c46f0976 0x225c44684d501d2) (w 0x33061a38692997b 0x225265dccbb1129 0x81c19d4cc398f6 0x331e09c8504998b))) (q (q (w 0x332619b82b70675 0x2244008800d1061 0x333609783369997 0x332a667c50f16dd) (w 0x122c3154ccb800e 0xd7419b4cd1892a 0x335631b866c99a7 0x335e09980df02bd)) (q (w 0x1a8266cc48b08ed 0x11645064cdb856e 0x30427e4a0d83f2 0x11043e34cdd8a02) (w 0x2f8e2458be299bf 0x26f62a089bd09d9 0xac2670c2950665 0x224466542b196f2))))) (q (q (q (q (w 0x2de614e83349123 0x18b2665c2270d45 0x31ea671c2950c9e 0x339e4428ce582d6) (w 0x2254674c5f318d9 0x22140b587c719ce 0xccc09a820c99cf 0xcdc05f833299d7)) (q (w 0x33be3598b6299db 0x100a678c1190f4d 0x276c28e850515aa 0x78c01d4ad589fe) (w 0xd4c218410d821a 0x1a845198c0a99e7 0x10e2605c33d0eda 0x13fa67ac3c3010e))) (q (q (w 0x326c4c14cf793b6 0x29ac30f4b27964e 0x326e15d82a294d7 0x33e625985910971) (w 0x12dc67dc49309fd 0x15c267ec0bb017e 0x1bc411c46c98d92 0x33ee67d83a699ff)) (q (w 0xdc2588c0ef1621 0x340e1128d01856e 0x12e2682c2df0675 0xf0c58c8d079826) (w 0x342e05d81829a13 0x18cc31582bb053d 0xc241bf81729a1b 0x34462e9868e9a1f)))) (q (q (q (w 0x12dc689c3d70795 0x11b43194d158976 0x18ac15d86329a2f 0xa7c3194d1988da) (w 0x138a68dc46d1a32 0x19e41df8d1d8216 0x18ac25d84b7092a 0xbac17482a508da)) (q (w 0x5ac54c4d1f81ea 0x17d454cc8ff0862 0x4cc5634d218a6a 0x33ea691ca87026e) (w 0x29b45154cfb9646 0x1354515c6a71502 0x18046904d259502 0x151436482d69a43))) (q (q (w 0x3d407788488d93 0x2c6424584b89a4f 0xbac53f4d298786 0xa8a695c279050a) (w 0x34b619b833b069a 0x8e4383c7070641 0xba417c82a49a5f 0x3bc3f54d3185d6)) (q (w 0x169c33f4d338ff2 0x7d42a28abe9a6b 0x2afe0d485f90e46 0x12ec519844f0c49) (w 0x2afc54583a90e12 0x1c8c38a81f50a8a 0x20c414285f90bfa 0x27ec68d871913f6))))))))) (q (q (q (q (q (q (q (q (w 0x4cc4e88185106a 0x27460888139026e 0x75c55fc2a505c9 0x34de63b81c10326) (w 0x14c4218816b1479 0x34e60b58430947b 0x14c42f98a3d1241 0x34840ab89d11a77)) (q (w 0x6ac0d18a5493a3 0x1a7c20e85289a7b 0x18b41958d3f8d42 0xc9451a861e9a83) (w 0x350e12b87c8946b 0x1a7419e86351469 0x10e251ac6ab0d46 0x2c6469d8d4589f6))) (q (q (w 0x27460ab89d10786 0x10e269dccf30d45 0x288c49b4d4787ca 0xe1410a83b69a93) (w 0xede2c2856c842b 0x352e1fe8b1f0a09 0x57c07780f51062 0x27444d28531111e)) (q (w 0x353e52f86229a9b 0x8d26a8c9d11a95 0x14c43ea4d538de2 0x28f66a88a3c9aab) (w 0x2d226a8c53110e1 0x1c8c38c828503ea 0x17e468d883504ae 0x342c0b5833b002a)))) (q (q (q (w 0x27cc57184310302 0x3d451e8a19030a 0x269469080d101de 0xb424f9cd4d13a2) (w 0x27cc0af4a19850a 0xaec34f49f393a2 0x17f46a58714947b 0x27440af8b1101ea)) (q (w 0x14c44474b4993e6 0x35466908d509a9b 0x27cc5a485fd15b9 0x2d26298892093e7) (w 0x29526abc5311245 0x2aea6acc38b0aa6 0x99c6554abb8a8a 0x27cc2f98b489ab7))) (q (q (w 0x17cc6a5871a9abb 0x27444f980ef01ea 0x27464e8815f1aba 0x12e24f9c53511f1) (w 0x20626a5c3dd07b2 0x29f26aec7f702c2 0x17bc5a74d5f9a36 0x138c2e18bcc9ac3)) (q (w 0x42c3a984310606 0x12dc2308d1f077e 0xba423682910976 0x10c22e1cc7705d6) (w 0x34843014bcd85f2 0xc0c54e8a809a3f 0xc94384843112de 0x2a0c172834705da))))) (q (q (q (q (w 0x87c0cb86a3054a 0x348435582090b7a 0x145c1a38a928413 0x336a549c6ab0d4e) (w 0x31fc5e682e50f2e 0x2f362ef85dd000e 0x171c2e48a93120a 0x2b940d889f30412)) (q (w 0x2a9c0178cf9097a 0x11b42a78d1f11fe 0x22842e181bb1602 0x2f32104ca870a6a) (w 0x18a5e6c9f3154e 0x28c22680010da2 0x5240a38323082a 0x1a4c3d786dd0d9a))) (q (q (w 0x2f345418517068e 0x7b40f985c70b92 0x23fc68f820903d6 0x34845a886ab0d4e) (w 0x6c441f88d1002e 0x153c553802f19f2 0x170c0dd8b0108da 0x18e54385351142)) (q (w 0x16cc55c8c0b1209 0x1f42051c5351526 0x94404c805d013e 0x1b6c11a823d0292) (w 0x1e9c385870d1396 0x28d45418517068e 0x7d42a280a30b92 0x29f403185ef169e)))) (q (q (q (w 0x113c27d84f708da 0x840dd8b0115ca 0x2d4435585c3033e 0x4dc69181111a42) (w 0x14d440c81391142 0x2744543815f024e 0x18e2f88ae480bb 0x1c2451986250a8a)) (q (w 0x34845a881f51516 0x11b453e8d61050a 0x357a04cca87089e 0x17bc5a787531582) (w 0x12ec1d483c515ca 0x34845a88a870132 0x26653f85351142 0x2a045368a611539))) (q (q (w 0x26454c40a38d56 0x348c543813900ba 0x274429a815f0222 0x1764e88a871622) (w 0xe9c25e83bd12b5 0x18bc31a84990ce2 0x2a0453682d304f2 0x27cc55386ab0d4e)) (q (w 0x13fc07b8a7f01a2 0x55c4e88a871646 0x269c341409980ba 0xef41d384990c5e) (w 0x26463f895b0aea 0x1dcc3b6870312de 0x346c2a187530b6e 0x13fc07b89f3154e)))))) (q (q (q (q (q (w 0x7d418e83e51646 0x10045a78d2116a2 0x3d456381570a0a 0x2744543805d01de) (w 0x51e29a87f68133 0xc842e583471049 0x1bec55b89bf0b6a 0x12644b382d30dfe)) (q (w 0xe9c28d8a830be2 0x2a1c35583bd19ee 0x2d440fa815701a2 0x29fc53e82851a42) (w 0x31fc259805d01ee 0x5264e88aa713e6 0x52457281a90d91 0x1aac63f84b30752))) (q (q (w 0x27cc6908b51154e 0x29fc53e828501a2 0x5264e8805d01ee 0x2a1c67b8d251505) (w 0x2a0a104c9f3154e 0x19c451586350d3e 0x8241de84b3097a 0x17242a2833d15ca)) (q (w 0x1e642da85b70642 0x1bec37c8ab7137e 0x2a0453682d30dfe 0x26453e82850292) (w 0x2d4435586a703ea 0x3dc53f80d11a42 0x2c8c27f80e9028e 0x14142008b4f07ca)))) (q (q (q (w 0x3bc07a8ac702ae 0x2664e88a8700ba 0x2d5c4ad857b0ea5 0x10c41a9852f0926) (w 0xcdc15b81510546 0x16404c8ad70676 0x141427f8b230802 0x2b1c07b8157150e)) (q (w 0x274402e80ef01ea 0x1bec31b8d4e8133 0x29b434f82d31506 0x17c42cd85eb1502) (w 0x29fc06886ab0b06 0x174258844f01ee 0xe9c236855114fa 0x2a1c04c846713e6))) (q (q (w 0x28ea0a4c9d1154e 0x16aa104c6ab0352 0x5242f8839d0d02 0x15441048ae50b06) (w 0x6f419b8207169e 0x65c15b82b50576 0x2a9c13c82a30326 0x55c0688d2116a2)) (q (w 0x3d456380f714fe 0x12c4256844f01de 0x2642368a7d00ba 0x2a0a0a4c9d1150e) (w 0x277c21883530e1e 0x105619e86a70df6 0x276c1ab859f0019 0x1c3c3cd866e8b3f))))) (q (q (q (q (w 0x16142cf8a830c6e 0x105416a819f0b06 0x1aac3538a8114da 0xcf44f98aa7150e) (w 0xdec18a459f8a0e 0x170e3408b5b057a 0x2b92364c6991925 0x29b42cf84151512)) (q (w 0x34845a886ab1502 0x140436485c30a0e 0x81c02c81ff0aa2 0x2a9c0a4833b066a) (w 0x29fc0ab80e901a2 0x3bc07a8ac701ee 0x119c02e84b1095a 0x2a1c04c846d14fa))) (q (q (w 0xd8c037414993a2 0x7ac541805b0a3a 0x26fc4ef83210e1e 0x2a0453682d30df6) (w 0x141c27a86c90b86 0x59454386ab0d4e 0xa1419e843102d6 0x170a20aca7f14fa)) (q (w 0xb4c3118a6d0c6a 0xc8438486c71466 0x14042008b4f03ea 0x2a1c355833d082a) (w 0xa142278d2116a2 0xb7220aca7f14fa 0x306c54142dd8b36 0xc8431185c90d16)))) (q (q (q (w 0x2adc4df8a5f0b6a 0x29b416986ff0df6 0x7d41048ae505ba 0x10041d38b4f0aa2) (w 0x1aac28083e507f2 0x27cc6908b51154e 0x3d4563815701a2 0x12c4256844f01de)) (q (w 0x52456b828508ce 0x2a1c04c846d14fa 0x274402e80f714fe 0x88c116805a85bb) (w 0x17ac1048062845b 0x14746908b51169e 0x297c31186371506 0x34453682d30df6))) (q (q (w 0x2b5c142844f0d56 0x2a0407b8a7f0292 0x13d4116846d14fa 0x2b1c543809905ba) (w 0x55c07789d101ea 0x34e4037406380ba 0x8b403185bd00b6 0x12b423384150d3e)) (q (w 0x55c07780f5158e 0x147431a84f501d2 0x188c31b8a830a42 0x29b416986fb14be) (w 0xa1422786ab01a2 0x3dc53f814915ae 0x11b453e8a8100ba 0xb744e88a870132))))))) (q (q (q (q (q (q (w 0xb4c60c862280c7 0x1be35586c71466 0xd1c104c5351031 0x107c02d81eb0642) (w 0x2a0c21881650a5e 0x166c572459f8d56 0xb5c17681a90d0a 0x34845a886ab05a6)) (q (w 0x3418584308da3 0x1a045ad869f045a 0x1bec52f86230c6a 0x1c242cf89db0da2) (w 0xb7427a806300de 0x52456b8285082a 0x12b4236846714fa 0x2a9c5438099089e))) (q (q (w 0x29fc0ab80d113e6 0x3bc07a8ac701ee 0x1764e8805d01d2 0x822031c53511fd) (w 0x1be1a3843102ca 0x266540867b0c2d 0x18dc1748063096e 0x67c2e485cb089e)) (q (w 0x16cc312862104a2 0x2adc5198239047a 0xc8438587091396 0x1740ad80710d56) (w 0x1bc6908b5103ea 0x34ac0138b348293 0x56c690814904f2 0x526572854500ba)))) (q (q (q (w 0x29fc54682850e0d 0x1aac0fa806f0292 0x34845a8805d00e2 0x28c4312414995ca) (w 0x1ba43b58a5f0b6e 0x29ca104c545151a 0x11bc5598cfd1646 0xcec19b82b70546)) (q (w 0x1c453f820903d6 0x34845a8805d02b2 0x344a116ca8714fa 0xb7625d84b70052) (w 0xd3c1bd8b950019 0xf2c25c84df02e6 0x2bbc1ce8a8100c6 0x141c0a8852f0e1e))) (q (q (w 0x2b1c03e80530a02 0x119c4f981590d4e 0x2b5c02e815b05ba 0xcf45438a830292) (w 0xba41bd8430882b 0xa346498415004e 0x56419d8337052e 0x2b5c1168a8708ce)) (q (w 0x1ecc3d48a830292 0x56c16e844f0c4a 0x29f4572854500ba 0x10c41818a80882b) (w 0x1b46353870f0b3f 0x1b4434586710131 0x12e41768507097a 0xa4174850100c6))))) (q (q (q (q (w 0x8740cf83e50b96 0x16dc2d98ac70446 0x7ac028820d047a 0x2adc3cc87a9082a) (w 0x1e3c3c587b30de2 0x1aac353822d0c4a 0x34845a8815900e2 0x56c16e846f089e)) (q (w 0x2b942a285ad00ba 0x2a0c53e814915ae 0x1444744099950e 0x26413c833b066a) (w 0x348453e814915ae 0x16b4541805d02b2 0x186c1db867e8133 0x141c218869106f6))) (q (q (w 0x28ac63f83f70a02 0x1bac4ef896f0eba 0x12f40d48a8d0dd2 0xa417584b914fe) (w 0xcf46498ac7004e 0xcec19a81eb00a2 0x56403886a704f2 0x27cc6908b511406)) (q (w 0x29f4237846715ca 0x11b404c8b4f1506 0x2a1c02e815b05ba 0x16241e8856e8293) (w 0xbc428386930baa 0xfdc03181470a02 0x18fc63f85ef09be 0x5f41c585530c7a)))) (q (q (q (w 0x18943118a2b05a2 0x277c4b786c70eba 0x2a3437486eb14be 0xbac19e8a7f0352) (w 0x1c435586a7066a 0x34845a88a0302b2 0x29f42278ae513e6 0x11b404c8b4f1506)) (q (w 0x12f401381eb0292 0x14456380290972 0x56c54382dd08de 0x17bc69a414780ba) (w 0x1bac4b78a2b09b6 0x2a340c982b50576 0x2d440388a7f0546 0x29f42378ae51a42))) (q (q (w 0x11b404c8b4f1506 0x2a1c02e815b05ba 0x298c540422d897a 0xa341768007060e) (w 0x12f40a3822d05d2 0x2b1c01380290972 0x1a9c0f580510402 0x29f4237844f13e6)) (q (w 0x11b404c8b4f1506 0x2a1c02e815b05ba 0x12f44b941478292 0x17bc01480630972) (w 0x1c3c2838c3f158e 0x188c3d987990f52 0x113c57286a70c6e 0x5245418a7d08de)))))) (q (q (q (q (q (w 0x2d3c0a38337067a 0x56c16e846d0132 0x52602e8159150e 0xfdc280841d0b8d) (w 0x31fc6a58b3a845b 0x2a04116c22d074e 0x280c0ac81470292 0x2d3c2a7846713e6)) (q (w 0x56c16e846d0132 0x2d3a0a3ca8700ba 0x11b42a78099045a 0xb7423389f302b2) (w 0x1740ad8a03150e 0xa145368a428133 0x34845a886ab0352 0x34dc0138c768293))) (q (q (w 0x2a0431b8148845b 0xede383823c8293 0xa140a4809903d6 0x1bc1168a7f0352) (w 0x1aac541814715ae 0x2b946908b5100e2 0x11b453e846f089e 0x2a1c02e815b05ba)) (q (w 0x51e25e8bf88133 0x18c2c380a30ade 0x2d3c37f897f0bde 0x2a045368a5105a2) (w 0x2b940d480710d56 0x8b453f828516a2 0x11b453e8d2108de 0x2a1c02e815b05ba)))) (q (q (q (w 0x352c59540a395ae 0x297c1d38c7f0c46 0xb445a786fb16aa 0x56403886ab14a2) (w 0x119c22789f31406 0xa145a88ae50352 0x3484237822d14fe 0x56c16e846d14fa)) (q (w 0x28c56b8a8700ba 0x352c34241498132 0xfde50183a718fe 0x2d3c104c1f50411) (w 0x52417683f716aa 0x8b453f82850146 0x2d440ac807115ae 0x119c57289f31a42))) (q (q (w 0xb742368a7d08de 0x2a1c04c805d02b6 0x14742f08d3a8147 0x1b2419b4149950e) (w 0x2b1c02980510a02 0x352c25c867d0052 0x280c0ac83a718fe 0x11b4237846713e6)) (q (w 0x2a1c02e815b05ba 0x524301422d8146 0x564690822d16aa 0x28c543809900ba) (w 0x147461b86028293 0x11b4690815916aa 0x26402e815b05ba 0x5ca116c149150e))))) (q (q (q (q (w 0x100c0d685010a42 0x56400180830052 0x27cc02e815b1406 0xfde1168a870132) (w 0xcd42de87970d3d 0x347c6798415866e 0x524051809902b2 0x10c602e815b05ba)) (q (w 0x136413881df021d 0xd6c0b98617001a 0x14840a9869b056e 0x144280833b066e) (w 0xfdc563807d00a6 0x28c23781591a42 0xe9c6a584310bde 0xb7423389f3045a))) (q (q (w 0x1740ad8a03150e 0x1e5c4d7422d8132 0xcdc19a8051041a 0x10c42f7822d06a6) (w 0xb7404c80a30292 0x1740ad81591a42 0x28e31b866e8133 0x2620a4c5350fa1)) (q (w 0xef467d422d8be2 0x9c650184bb096e 0x17403e844d0291 0x34ba1dec22d00c6) (w 0x17dc5a743f78d56 0x1bc69583f703ea 0x9c2368a7d00e2 0x2b1c041814904ae)))) (q (q (q (w 0x27cc04c827108de 0xef4543815902b6 0x2d44116806300ba 0x167c174406f9a42) (w 0xadc31182a30c6e 0x7ac19d833704f2 0x1df437887b30472 0x160c2c2860f0f06)) (q (w 0x17dc5a785510b96 0x1a9c541806f15ae 0x113c50180710d56 0xa4013846d14fa) (w 0x2b1c041814904ae 0x27cc04c827108de 0xef4543815902b6 0x2d44116806300ba))) (q (q (w 0x19d434e40639a42 0x276c280841b1836 0x15442c18d4b074e 0x311401480271406) (w 0x11bc56380630bee 0xef4138846d08ce 0x56454389f30132 0x8ea031c05d02b6)) (q (w 0x2b6c0d482851612 0x2cd452985451a9a 0x11c406182571aae 0x13746aa8adf15ba) (w 0x34843558d511692 0x17cc049808b00e2 0x10dc25d844f0bfa 0x1be02e815b00c6)))))))) (q (q (q (q (q (q (q (w 0x82204cc44d0e35 0xcec41a4149850a 0x20c439187150292 0x27ec0c18181135a) (w 0x1bc57e84330e32 0x1c42fc85fd086a 0x23c0ad8a0302b2 0x17602e80630126)) (q (w 0x12ea031c4e3096d 0x2cd4061806f886e 0x4cc05e815e8293 0x8b6325862a8413) (w 0x9c609385210a01 0xef607980ed136d 0x1f4a1fbcc410669 0x14cc02e844d1a72))) (q (q (w 0x13762fe87528863 0x2f3c23c848d0a01 0x3ea2cfc3fd0a6b 0x57a07dc0030016) (w 0x2b3c2da45d5877a 0xc840cf84168c37 0x1a9e37886cd046a 0xba417180f31a15)) (q (w 0x1b6e3cd868e8da3 0x244236ec48d08f1 0x10c6218805d0a66 0xe7c28c8c0719ed) (w 0x75453a470795c6 0x7040c9870d8322 0x1e0e17282e301e6 0x17454b85f30861)))) (q (q (q (w 0x9ec1a0832080bb 0x15142d9427b86e6 0x10c648f834183ea 0xb0a3cdc19f1639) (w 0x172c34747a787b2 0xb0e1eb82c28f5f 0x17e02f806114a9 0x2dea030c5450c41)) (q (w 0xca414f48e98c96 0x1a7c20c82b70b8e 0x171a2eec5dd0d3a 0x1a7434f84f50652) (w 0x274634d8a9e92cf 0x1a844f9c32b0a01 0x259c2dd85bd13a2 0xf74426867f134e))) (q (q (w 0x17741c883a718fe 0x192c316862b0186 0x259c65145bb99a2 0x16ec0cd855f053e) (w 0x18ac06185dd19a2 0x1a7a2ddc64b0c5a 0x157440685df06b6 0x2d6c33e89a7056a)) (q (w 0xe4406185bb0d02 0x16ee325862d0c56 0x1f7a2eec43f1175 0x274647f89678882) (w 0x28ae226843f0fa1 0x8f21e3c3c70061 0x281444246ed8dda 0x28c621f88c8940b))))) (q (q (q (q (w 0x222a51ac7ad117d 0x290e1bb8a3b99be 0x29464a98b8b1049 0x7a529c5dd1191) (w 0x145c2a0401f95b2 0x29860ee867e94ab 0xcda531c0e90629 0x2b4c3564a6d8272)) (q (w 0x34003871894e7 0x9640034a759266 0x9644064a7d84ba 0x1c41a4a7f84ba) (w 0xcea540c8a9001a 0xddc5e94a838272 0x93c2ff81c2950f 0x2a263a8878c8387))) (q (q (w 0x2dba545c4c516dd 0x11043e44a8d88b2 0x445404a939142 0x2a6609a8336952f) (w 0x2a7627b848d08f5 0x2a7e34f84990a99 0x1aa41f589c115dd 0x299433749c18d56)) (q (w 0x1aa436d866e94cb 0x2a9e00889c48db7 0x230c0fe8203000e 0x1c0068aa69573) (w 0x161c36d4aa79186 0x2dac33046db8b96 0x2444e24ac18c5a 0x2cf40b0836c958f)))) (q (q (q (w 0x1ea4615436d81ce 0xbac13c86210f66 0x18dc073833d0d52 0xdd444d8359102a) (w 0x1b6c46485f510ce 0xdb446586370a8a 0x233419e88c50d12 0x11043e5436d954e)) (q (w 0x22ec569c167159f 0x1b6c46485f315af 0xb6456088cb0c6e 0x1a24176830506da) (w 0xcf42d68753118a 0xdb60b488cd057a 0xdb451c816106e1 0xdb60b482bd0d12))) (q (q (w 0x4e445f850d1381 0x273c0af88c90222 0xcf404880e50bea 0x17d458749c18462) (w 0x27040e18089140e 0xdcc10f82251136 0xc4c5028885154e 0x5a415e836d0612)) (q (w 0x23240b38b0a8387 0xdb611885f5139e 0x4c40af49c1940a 0x5a44e04a0781be) (w 0x18dc2898a4a9473 0x172c2c388bf102a 0x232409c81251196 0x1aa42fa83351582)))))) (q (q (q (q (q (w 0x1d4c462868905da 0x5a446681c30b5a 0x161c2fa88c89497 0x18843d987990cde) (w 0xa6c46586370a8a 0x231417686a904f2 0x5a451c8309119a 0x226c1ba886705d6)) (q (w 0x5a451c80e7191e 0x2b1e0468ac695b3 0x22ea56dc0e705d5 0x2b7e3e58add8882) (w 0x39c0af8ad313f1 0x188c2898bfe95cb 0x49446588bf102a 0x4443558b3d0272))) (q (q (w 0x26ec2e58b9c9613 0x17d428684ef1192 0xdd42368867117e 0x113c584889b18ee) (w 0x12f426288bd184a 0x44407386ab0d52 0x1b6c0b08afe9613 0xdd443385f51192)) (q (w 0x2cf403088ca963b 0x1e643d98b1d1136 0x39c3548b090ce2 0x59c4cd4ae595ca) (w 0x219a58ec8c91613 0x2cee44d837506da 0x2b9431b88cb167a 0x42c6124ae581ce)))) (q (q (q (w 0x2b6c13c8ae49693 0x28e418488cd15b2 0x28e60b488c505da 0x199434482d91581) (w 0x2b660b486371196 0x2b6418b82b51581 0x5a434486371196 0x28e40eb85ad0ea6)) (q (w 0x292c44d4ad98cca 0x221418b8373056a 0x28e40eb8169140a 0x5a456943178cca) (w 0x114e22986709497 0x309428988bd098a 0x1aa40b0810b102a 0x2b4e0b482ed0d56))) (q (q (w 0x2b6e01380950381 0x163c223834912f9 0x25bc3d4866f0d22 0x1d0c4dd84d1099a) (w 0x57c08884ef16de 0x1f2c227851315b6 0x5840b38ad3102a 0x1aac3548a4b1176)) (q (w 0x20dc46088b705da 0xbec553821301ce 0x2b6451c831703ae 0x219a268c169118a) (w 0x226c4e28375036a 0x335c0af8139026e 0x131445e458f81ce 0x3141a3846f1862))))) (q (q (q (q (w 0x584084889b102a 0x91c56381330662 0x22fc2c780270382 0xc5c07382d909a2) (w 0x5a435586a915b2 0x31651c81d70386 0x31446683091381 0x4d44e240c582d2)) (q (w 0x22456741098262 0x4241ba889a8387 0xc5e0db81bb10ce 0x6e41b981091135) (w 0x6e618b8a05110a 0x22ea18bc99d1135 0x1f2c22084d18bfa 0x316062816902ce))) (q (q (w 0x31446385ef1639 0xec445e40c582d2 0x1134464458f918a 0x270615e8332933b) (w 0xd6c2ef8a9f190d 0xd6c19982991473 0xc1444d8aa70402 0x28141ba82fb0612)) (q (w 0x31446785fb10ce 0x116454542fb82d2 0xd6c6454a4b8d52 0x2a7e24684769517) (w 0x141459180950805 0x281c1258a0495a7 0x2b842a64ad9852e 0x2a9c4d7822315c3)))) (q (q (q (w 0x2b641518309060a 0x3144678337066a 0x17f44624ad982d2 0x19bc1f585871176) (w 0x1ecc3a3879909e6 0x178c31188c90f1a 0x126445e86a308b2 0x1e5c2a68aab184a)) (q (w 0x232c35586a90c6a 0x22f2572c8cd04f2 0x141c2498c251496 0x1a7c54e85e70a52) (w 0x23345538ae50d42 0xbb41518309060a 0xbec46380c5119e 0x5a445f81111196))) (q (q (w 0x10742fa85ea8bcf 0x26bc350869f041a 0x17ac2fa820c95cb 0xe8c24c86a30446) (w 0x2ae45024b4f95ca 0x2d3c2a683090626 0x4942f3833315ca 0x2b6409a81390262)) (q (w 0xbec0b480c5119e 0xccc09a8ae48627 0xc4c15a82c1066a 0xbec0b480c5119e) (w 0xcb4048824e8627 0x22458545e78212 0x232411889cf049e 0x75c1828a050bea))))))) (q (q (q (q (q (q (w 0x233c1ad8aa703ba 0x5a418982bd018a 0x57c07289c49573 0x2b661258203140e) (w 0x75c50285e71572 0xd6c55381dd060a 0x3144678313057a 0x1440af40c582d2)) (q (w 0x2b6450280e711da 0x281456389fe8627 0x5a4189875f1682 0x11da189c0c505f6) (w 0x2d7c5b5810b0972 0x2cf40dc802f0ea6 0x3941b68a050532 0xc4c08481390262))) (q (q (w 0x3160b482fb018a 0x2cea17dcc590d39 0x2282062c169018a 0x80462d43138882) (w 0x2440af436d8676 0x1d7e5be886c8bcf 0x222a4e0c2b51381 0x93a4ffc4410c02)) (q (w 0x197255cc1dd03ae 0x110454d465d95c2 0x2b6622687c09537 0x143c4154ae1904a) (w 0x11343e44b0b8a1a 0x2a4a5a8c8af1677 0x4c45494b55826a 0x2e56220884096fb)))) (q (q (q (w 0x2d545be8b9d802a 0xbc0858cf896ab 0x4c4197818105d6 0x2df60738a0300aa) (w 0xbac0db86010795 0x12ec25b83d7017e 0x2f3607b89fb0182 0x2f342c0c5811669)) (q (w 0x30425d80bf05d6 0x25a5e6c0f713f6 0x2b6a5e9c2dd036e 0x6e459a4adb8f02) (w 0x1dec3164bf981ee 0x301e3548cce97ff 0x22fc40a844f097a 0x233417e8aa69817))) (q (q (w 0x301c04f84d504b6 0x302c25c8b7302e6 0x3143f98815117e 0x4dc02481230222) (w 0x113c0eb8bcd009e 0xb645fc81b71a2a 0xb645fc860101ee 0x209421f881896e7)) (q (w 0x302e21f892097f3 0x2fe46038c1991ea 0x30ae08885f51837 0xdd44388c07101d) (w 0x12ac21c8c2b16aa 0x4dc0918111097a 0x30fe0278057089e 0x22cc620c4d5180d))))) (q (q (q (q (w 0xdd43f88813114a 0x44459a85fd0ebe 0x257a62cc0f702d6 0x1d144bf856f0b0e) (w 0x1f9a4afc6ab09de 0x257a643c82909aa 0x13543fd495f8a1e 0x321c4af8c93924a)) (q (w 0x17d4615896b12da 0xea462c81b70c02 0x3142278c3f0972 0x67c09b81230222) (w 0x2dcc0b5830305b2 0x34524afc0f7179a 0x160407b81b70c02 0x3dc16c895f0976))) (q (q (w 0x257e1ba875e8b03 0x31043f64b7396aa 0x30ae43f8871101e 0x2dce18b816b16e5) (w 0xfa432086430b19 0x13c43388673116a 0x22bc4dd896f0bc6 0x1504226874b0e9e)) (q (w 0x13542878213045e 0x1f244598a81115a 0x1fc440988a51156 0x1aa444e88a71066) (w 0x190606282ed0d56 0xdd43e2844d173d 0x2dcc2fe85f90c82 0xbfc1bf816b06f6)))) (q (q (q (w 0x15408883170606 0x2c09b80490246 0x160417582b5179a 0x96c0b9404981ee) (w 0x2ae4127837f154e 0x160417582b50092 0x2f3402780550246 0x16a2024c0f7018a)) (q (w 0x934175425b9a96 0x27ec04a82dd0186 0x1244d280f7011a 0x93622188a0812b) (w 0x301a04ac5ff0129 0x203c3f684d50232 0x16061ba887f10e2 0x26b43c0846f089e))) (q (q (w 0x1104436464186ea 0x26b432081488c87 0x3dc062837512be 0x17cc18941498606) (w 0xc4e3e4844d115e 0xc5c0b2816b0292 0x12602489a5012a 0xc6c0da82b505d5)) (q (w 0xc4a04ac0c5062e 0x12407b809502d6 0x93c2fd820e8293 0x7740eb83170122) (w 0xc4e001819105fe 0x12ec24a83bf09c5 0x1dec236862b096e 0x280c048815f027e)))))) (q (q (q (q (w 0x1602320c0050006 0x190a2c0c44f08da 0x19043e285811632 0x5240b2816b06ea) (w 0xc4c04a8d31018a 0x1606024800501ee 0x190a320cb930f89 0x1f1432086438be6)) (q (w 0x6d40a4816b06ea 0xc4c07b80950b02 0x136c08640958092 0x263a0a4c4b90062) (w 0x83c20381990446 0x17ec3bd8601156a 0x101c4c7420f849e 0x89c2fd877b156a))) (q (q (w 0xefc10782770332 0x5240a681270296 0x57c0018a0302e6 0x19e4315414b8122) (w 0x58c0a5420f896e 0x1dec107846d027e 0x31dc0af85f50c02 0xc0c18b81b50122)) (q (w 0xc0028313012a 0x31407b8a030092 0x226c1b988848093 0x52e2878812812b) (w 0x2540b589ff0f8d 0x1241b9837510c6 0x1b143ab854884ef 0x22bc300824c8627)))) (q (q (w 0x1244418a870bea 0x5ac3e4424d84ee 0x12404a8277049a 0x22404680148093) (w 0xbc68340958122 0x17d4529424d9602 0x10fc3ef42778c02 0x18043e885f506e7)) (w 0x12da13bc27702d6 0x2c8c20140cf819e 0x3d42f343bf8a0a 0xa93)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,6937391252185562137352696987500616),(15,6288084295701141292350960977764402),(25,7822338328240803946633),(36,118209983750207),(46,95),(47,16616688715103144019930474951534026758),(48,13651113095330943262770),(49,74961333870937287085457558),(54,505132735110880798464608911496),(55,968389382498336911),(74,96217066496016),(76,1080944184179867665),(81,113643749973274493660758072),(87,916177787583101432530488442964),(88,130869245464505973024653331),(90,534854176828931903333271257224),(98,12416393279),(103,4361238055520995901577171056115859),(125,963870386017198219),(132,105565666893958),(134,977391082718494857),(163,118207567044679),(164,5050852365374812762992500056113287),(165,837755298839748666),(169,121508719665298),(186,80273610948643),(191,873790146729820294),(192,873792345753075846),(193,873796743799586950),(194,124804368777350),(196,103367400751576146292432918),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(206,107214464712872),(214,8412683683694915371161),(220,1040437078247301183),(222,819750800968704134),(223,1035929631336022183),(224,1035923583082487942),(225,105564861489231),(226,1035927981531652230),(229,95663820357678),(230,7302553858654636807934968194465862),(233,7627077366491404415415201427030088),(252,103367400751576146292432966),(253,2028384577127457100133599765872650),(260,120410684416142),(261,1053944579064430763),(262,1053937981860438154),(263,75264598406562216347639958),(264,1053944579064422538),(266,247614002861602096447494873094),(267,1094493471136465043),(278,1139547611231699154),(294,73148055835466941607329927),(298,13577348635934796931113),(301,9150634525731381903510),(305,1085473625686343855),(312,139102919409821),(315,1433616),(317,11585118260682304167978),(324,11289668611578937106450),(325,11289920815357093109778),(335,837769598330101906),(336,1089973376620331187),(337,1089971177462849682),(338,1089973376486105234),(344,4192714342501109059612010883309064809450373186),(345,4237315833064303522959802078134545244209348674),(348,73449401725068866288173190),(351,127006478557201),(353,1035947225669755014),(358,3936251688831021646868733900778557884997058589),(359,92484965279565451658190866),(366,8486470663288824971407),(381,139104597278893),(393,282281160255261575416230772770),(395,105565599940671),(399,316949224232528776009641082936),(416,109412029912708484048576559),(424,103914385932346),(435,12802319643320634392602),(438,63777736868691659132715155),(441,131951059656720),(444,1751934893556154414),(451,2028466290842674116885172300431366),(458,14794739153262386675778),(475,153522700935622380045549748238),(476,995415378108162204),(478,963870935705796694),(479,8634062630277010899082),(483,4665484109443757495728421985124487),(484,977398780709625990),(485,1035941177416278150),(486,990912328639307915),(504,8929206035155875651785),(507,76473192009122789901680778),(513,1053955576194228362),(514,1053962173263995018),(515,1053962173398212746),(518,1630361895557636173),(522,76473708734147778764562586),(523,101167352037427),(536,7342811698350990658017191619158063),(537,66196621656182437750923407),(552,2028466291749516060052333485178886),(553,38690090862203211298308152),(557,264948790558054204299589271594),(560,1040449725516931207),(561,2312442308819152052944432278290450),(562,6937420966373282454330931436748870),(565,5132066197314572635808930431828162),(570,1089990970954121427),(571,981902380739747986),(572,1089988771796639890),(573,1089990970819895442),(574,1089990970954113170),(616,15503720526),(620,8412692696941886718105),(622,15705333967),(627,1080994218402029740),(653,8412710713539151020189),(661,138553297944732),(662,1094495120471548054),(666,599229175598864247485581377675),(675,104575551798932480008347677),(676,118209245298823),(678,1117027414004367540),(679,16242229475),(680,133056612294850),(710,20106703344301110340738612848971055138),(711,1035945574924935239),(712,950366185211486346),(713,118207835914375),(714,13282160193960348811304),(715,13282196226605859799080),(719,599229175598886765483718230155),(723,1080992019110232232),(724,1117020816129196200),(725,1117024664621220008),(733,9335174031210683580598),(737,9187577545776375971992),(746,7896030706951422820438),(747,9335151511563212128460),(748,13429788193594314162220),(750,13825998961),(754,1085495067303846033),(756,1135039063399416012),(757,1080994218401956012),(758,1135037413930401964),(781,109417121718520516639801386),(801,132502828466193),(802,2434178864865468816033824912195636),(803,13724936101522781667380),(804,13724936103172250435636),(812,1121515068766748853),(814,9150688575525389566132),(815,1135041812513849524),(816,1135043461982617785),(817,1135043461982617780),(851,8782738975626274227393163868626986),(854,237503102304318),(861,14351864145614343323654),(862,2941243),(863,14315123789751604543522),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,3449143),(868,1103514964445528253),(869,2842939),(870,3547451),(871,2596457946921700691196017059119164),(872,873799495061913738),(873,3514641),(874,14499591230488700059682),(876,3416349),(877,2535600817008984079946625629782072),(878,1089992620221554834),(879,14499591248083033849922),(880,3187015),(881,38689906390261073732845630),(882,990912328437547147),(883,14647165200672710262850),(886,38689094494803009225408526),(888,3547439),(889,3186995),(891,3350835),(892,3383607),(894,2548015),(897,3547447),(898,3383611),(899,9335079442422892560538),(902,623980117333645621125616820380),(903,114852675792889122835365948),(904,3039575),(905,80273610948709),(906,1035908187906162790),(907,2028448957264014187361744988487686),(908,1089951383434608754),(909,1080944184179867760),(910,702641815480746012),(911,1116972981198831736),(912,15052993570294320398402),(913,1053922586415644778),(914,851282596369686674),(915,9298086821201158496334),(916,12359741918334014865482),(917,3481935),(918,3514703),(919,3187027),(921,3383639),(923,1544805047241244760),(925,3514711),(927,13356005721448725102666),(928,3416411),(931,3514715),(932,125903880405126),(936,3514721),(937,15705358563),(940,3383655),(941,3121511),(942,3449191),(943,113261375782958),(944,17780534069267299817583672046115242063),(946,13318999627365622546498),(947,13318846477486608433158),(948,3383659),(949,3416427),(951,134702725243050),(956,13466573562360965169186),(957,15235301551),(959,3481969),(960,1040449725517127830),(961,5111736730875826035725387250909340),(962,3121523),(963,3039535),(964,3039595),(971,136355885244595),(973,100615380688935),(974,1094493471136735379),(975,69519986937908557633470598),(978,136355885326525),(979,1049465171377447046),(981,38690238436155800974721084),(982,68725584363582),(983,114852675792886373922201660),(984,38690090862203211029659704),(985,3383667),(986,76473745650164372365574357),(987,230906032537662),(988,233105055793214),(989,2596433186609757704566984049025086),(990,94905288935628472513347613),(993,837771247530205330),(999,824256598411174023),(1013,684627416971264024),(1030,68915929865480813025755282),(1047,626472924218563573681246240962),(1048,819735405792378934),(1050,837749804301860922),(1052,118210386124938),(1054,190773858123838),(1056,927821796849270862),(1058,963869287847886934),(1060,981864992377716826),(1061,316944992291134308760995618878),(1062,9003105606939157643476),(1064,2028461339082406254356239355281442),(1065,1089988771796639923),(1067,8486331036855090684078),(1068,1053937981860438171),(1070,69520060747405050101547142),(1072,1135006073687965820),(1077,1121523865061171369),(1082,1544798451580813394),(1094,1117010367546597430),(1096,819754099772031030),(1134,1035943925054292115),(1140,9335174031210079281335),(1142,73450877460088965743984778),(1157,14315123807345938333762),(1197,1094495120471548102),(1198,864786795631353905),(1200,196819561537603),(1201,196819561537571),(1202,118761685925959),(1203,131951059927119),(1204,2941231),(1205,1117019161626460249),(1206,1117024659184681049),(1207,3449209),(1208,4722789871268303192093),(1209,13872496542763753201752),(1210,227057741840446),(1211,2596448042192239092483072089964566),(1212,194072393007166),(1213,131956831551590),(1214,2028448957264014187371642338213922),(1215,3481959),(1216,1914086473058533414),(1217,75264635363109006095352008),(1218,38690090808160015501213752),(1219,316949224343254281396377288766),(1220,1058466873409683663),(1221,100617260548153),(1222,128652525052010),(1224,91277699689437103546294314),(1225,136349106503793),(1226,136355549151352),(1227,1080983767806247005),(1228,235304079048766),(1229,12886081649),(1230,16107700241),(1231,8855198355534348337206),(1232,91277847263391892245962766),(1233,8965991420966902775942),(1234,118209782169742),(1235,837771247731761298),(1236,14020088512500382261301),(1237,1040450275608158358),(1238,113809252540462),(1239,139104596893867),(1240,1139547611231568050),(1241,38690238400127003687092253),(1242,1121530463808848073),(1243,963850593868234838),(1244,9335174027911947329752),(1245,3383643),(1246,38689094629935190389702730),(1247,3416379),(1248,102816753819818),(1249,1134987379708313724),(1250,105562915291270),(1251,986399931710398542),(1252,1139531116141191322),(1253,3481903),(1254,1914089222441615402),(1255,12885540910),(1256,131955220938864),(1257,14765744323),(1258,16980418780),(1259,3449175),(1260,113809789468811),(1261,9335079443522806939842),(1262,2892119),(1263,3416445),(1264,9187573042176412975271),(1265,113811198787734),(1266,9298028306845622304814),(1267,16980418748),(1268,1139547611231617208),(1269,869297544769192109),(1270,133606032556210),(1271,1139516821147631770),(1272,842270997189091467),(1273,8117553791813956362419),(1274,120409073827982),(1275,986407080079573139),(1276,105562915332174),(1277,7932924192900087103622),(1278,102814740168794),(1280,102816082477195),(1281,14430003350),(1282,105565331505215),(1283,102814606057614),(1284,2580791),(1285,1139547611231699122),(1286,284754622187009192525403045914),(1287,1139547611231748312),(1288,16644571265),(1289,136351656714294),(1290,8929260079443331440723),(1291,13208413754460270542886),(1292,93695994050526330485137446),(1293,136354877939814),(1294,16309330130),(1295,16644964481),(1296,869297544702107818),(1297,16711983288),(1298,842274297670189203),(1299,842274297670213779),(1300,1139544858761240749),(1301,13825605745),(1302,8633918497494601515146),(1303,1116994424628682904),(1304,16107700303),(1305,3449203),(1306,981890280272363582),(1307,1418697662014439474),(1308,76473708765686170228523181),(1309,113261912653878),(1310,1139540460714762419),(1311,8486484158686758821927),(1312,3039601),(1313,927841588460642351),(1314,131955757809750),(1315,75264598406563314047271062),(1316,102816753819802),(1317,36574249208860685067870234),(1318,153521491862228812826698629134),(1319,11474154062865580212238),(1320,623994321104969209628284616766),(1321,16107815104),(1322,12987084357369613451293),(1323,2170465435547780508135207559380998),(1324,113643749955256794804297784),(1325,1693419988129865753),(1326,102816283836477),(1327,3416435),(1328,1121530463204548777),(1329,64986847187276621310918807),(1330,316949224343263289145656016946),(1331,91277847263391892178780174),(1332,1612380482732572742),(1333,1616856045618741330),(1334,120409141239978),(1335,1630414672786972770),(1336,7505387898412236316570225952514146),(1337,38689094494810157191938090),(1338,8929034874177625145458),(1339,5111763965556690314089785361506460),(1340,76171218835662161023672476),(1341,9150422825756194070571),(1342,8412584591307564245127),(1343,564559297937638673671957897362),(1345,120409074057386),(1346,120960977617083),(1347,102266258841655),(1348,3039585),(1349,76473487157030168680571050),(1350,38689869393186286190911514),(1351,10335928343),(1352,13208332681418425950255),(1353,113262181089338),(1354,14020102025498824900637),(1355,8412553066109837049914),(1356,103366643761291),(1357,16107814929),(1358,1089992620019769490),(1359,995415378779332754),(1360,131951596077073),(1361,76472970792326687528386754),(1362,131955220938830),(1363,105565197271208),(1364,131955221340238),(1365,1117027414004408500),(1366,1139531664621740211),(1367,139102986403957),(1368,139100838338653),(1369,990912328639144083),(1370,1121529913046393045),(1371,3481963),(1373,11621966739224950030378),(1374,139104060407989),(1375,73146875104243433853862034),(1376,9298276039463032791218),(1377,13355929156954310008879),(1378,2974007),(1379,105564861513871),(1380,1103514963975757970),(1381,869298094457880745),(1382,13355960682153647882282),(1383,12886081615),(1384,35063092006408789468790858),(1385,70730241067212230855090314),(1386,2821362810461798635241289924951682925940785288),(1387,13825999001),(1388,85771571568668),(1389,64987511369134769202970767),(1390,13825998865),(1391,13825998992),(1392,131951865495580),(1393,14698438810),(1394,9335151508261589835914),(1395,3813582614325309221811945441273082303073534018),(1396,1103501219409182857),(1397,1058466323049865370),(1398,1139544860908855483),(1399,114852675792884724251983932),(1400,986393881913475206),(1401,15772155982),(1402,101167351906355),(1403,1116998264529805337),(1404,129205501812753),(1405,864793390217551915),(1406,1094495120404332698),(1407,864776898751209531),(1408,118211594215559),(1409,8412710712439907877058),(1410,113813010833543),(1411,972895728220422279),(1412,12886155377),(1413,138548934844507),(1414,118211594494102),(1415,131954281414735),(1416,120410952851598),(1417,1053968769527734371),(1418,113813010628679),(1419,7084401006900703273116),(1420,968389382498336903),(1421,153521189446297461233054695446),(1422,16107700377),(1423,7933050325029493072014),(1424,9150449853405299318936),(1425,120410617782426),(1426,13245041498890371907606),(1427,5111783787408652626005325860470984),(1428,113643749955257344492765209),(1429,136904768684149),(1430,7084382990303103352984),(1431,932357836096258187),(1432,113813011087505),(1433,1035929630799093894),(1434,8486326530506415587462),(1435,16616688732438838669006218255830958086),(1436,11326598117525976858630),(1437,102264245985338),(1438,1094477526070509718),(1439,136905573728361),(1440,1094477526070542490),(1441,869297544030929050),(1442,139104060407869),(1443,139104060383445),(1444,118211594363033),(1445,1121530462131003561),(1446,9039899997201130422428),(1447,9335106460720444039306),(1448,131953878761530),(1449,16913006721),(1450,927826745054249018),(1451,133605831188693),(1452,1121530462063894697),(1453,136905573990569),(1454,8154384215269987958920),(1455,1094498968359362743),(1456,316950433453550339013697060920),(1457,576512435524665406),(1458,38689094629935189986885658),(1459,990912328303599755),(1460,562999986703908926),(1461,133605831123122),(1462,70730278001252019864174786),(1463,4722780864069048614938),(1464,120409141239986),(1466,15975159623998677270554),(1467,287236849347507371761057022026),(1468,1094478076094660755),(1469,1099011914909311159),(1470,64986662719836433367130265),(1471,8966176068551893532811),(1472,15052993570294521757762),(1473,12987084355170590228505),(1474,995365892702011454),(1475,1035925232752582790),(1476,228707009282110),(1477,4722929484506019119133),(1478,2332724719933924086383570313297926),(1479,209465555796030),(1480,38690238436163497690366014),(1482,927821796849270801),(1483,4706014259679983407852216439144582),(1484,38689094494810157191938074),(1485,38689094494809606832078874),(1486,927821797251956870),(1488,38689094494807957900247062),(1489,316949223531480426020239458329),(1490,118761685926023),(1491,131954348769326),(1492,1085473625686343849),(1493,69521204589670402503540930),(1494,69521167673662057521627225),(1495,118211594469465),(1496,8486331036855090659496),(1497,1135041812513890484),(1498,13208413754460270772294),(1499,824256049930616982),(1500,38689094629933541055152150),(1501,869295345343209638),(1502,1121529913046130869),(1503,1103484725191131290),(1504,1121530463808970968),(1505,1121502422369616022),(1506,1139547611231781084),(1507,8855486620552901755047),(1508,74961333870937287085834423),(1509,76171477315282266889027794),(1511,986403780672577675),(1512,76171514204269013099806900),(1513,35727262202822991638791025948517023878),(1514,106115221553213),(1515,1049444828667314345),(1516,1040450275608510671),(1517,1612380482799722594),(1518,118761685827719),(1519,1121530462130938039),(1520,103366643826845),(1521,981904030141407383),(1522,133597307232307),(1523,1053937981860438159),(1524,810743601982406702),(1525,134156726722611),(1526,8043618171440365387911),(1527,38689094629935189450014746),(1528,133603012305043),(1529,9187564044322335940742),(1530,1139540462862344379),(1531,1094492920239800467),(1532,131955221037084),(1533,38690238436155800974508092),(1534,38689094629935190389637146),(1535,1099011912761753775),(1536,9187347845151943131182),(1537,316950433268988321583170281501),(1538,15680155844453767626766),(1539,3357703783266551832602),(1540,12617996332616565317657),(1541,131956025802831),(1542,8929061902373466046630),(1543,2332744531810993868252225357930575),(1544,1040450275608510665),(1545,1089990971155439762),(1546,118761685434451),(1547,136903694680181),(1548,131956026753114),(1549,594277112914912697535821242394),(1550,103366642786331),(1551,118211594076231),(1552,968389378673074311),(1553,104576031423286146071412815),(1554,118761685926041),(1555,9335079443521531822237),(1556,118761685459027),(1557,5030577376156771912918368382205978),(1558,8929206035155875692742),(1559,1040450275608486035),(1560,38690238436155800706056221),(1561,1139544311555875029),(1562,1080970025589153966),(1563,9335169527061703000269),(1564,1139544311555596466),(1565,1067481768373346442),(1566,9335169527061367455955),(1569,1139516821147566234),(1570,1040450275608019079),(1571,1089975025887764626),(1572,73146911988722182323912850),(1573,8929066404872709161106),(1574,11437787504121840328726),(1575,73449401720555920811966598),(1576,846779545692643467),(1577,8929215044004330725581),(1578,828762947153215635),(1579,132506721845357),(1581,1053958323832209555),(1582,73148646126798443791212718),(1583,70729097265498520244568235),(1584,1058452027854921882),(1585,132502963200105),(1586,1666447872617250931),(1587,70730278001249820706291850),(1588,4908922546521090517159659309727938),(1589,1094477526137757862),(1590,113261911916561),(1591,972895730502123655),(1592,1121502422705299632),(1593,972895730904776839),(1594,1139544862318362829),(1595,8929061901822569136274),(1596,8929264565456209068167),(1597,100065222729782),(1598,136905573728345),(1599,9187505488733838868674),(1600,1040450275608289415),(1601,76171514204273961640591561),(1602,76171514204260216671240372),(1603,1116978479696125980),(1604,1139547609687875765),(1605,8929070911221921120426),(1606,16242270435),(1607,842273746773524627),(1608,1612416766616059942),(1609,1117012564556595289),(1610,1121523865061089449),(1611,1121523315305275561),(1612,1121523865061040297),(1613,1103514961828012178),(1614,1062978719843696715),(1615,846779546028163211),(1616,626472924476817990714052501698),(1617,626472924476854018960980017339),(1618,1094478076094898330),(1619,1121529911972421813),(1620,1139544862318100653),(1621,869297544769175725),(1622,73450729886136926427529384),(1623,1085497268139204793),(1624,118761685827767),(1625,1080992019110232241),(1626,136904768422005),(1627,13208765036330985783399),(1628,1103511116020621519),(1629,131955221250102),(1630,1116992773280178230),(1631,1139544861915447469),(1632,114852675792881974466011165),(1633,131953610326070),(1634,1058448728715903115),(1635,120410617757883),(1636,102816485294234),(1637,1139531664621707437),(1638,986391685037899933),(1639,4722776358819750715418),(1640,133605831155925),(1641,1139513521471725722),(1642,113643749973274493660758104),(1644,981904030141407378),(1646,120960977551507),(1648,1094478076094881962),(1649,1121529913046163637),(1650,106115086819382),(1651,1490998),(1652,132503365402641),(1653,70729097265498520043225243),(1654,103366643761299),(1655,563001636642553918),(1656,94905289007702009469853725),(1658,968387732895309959),(1659,76472970792326687394119834),(1660,7969961822627082592394),(1661,68916852369334729025536154),(1663,15975159617400802197518),(1664,9298023808193931870364),(1665,9298023808193931911324),(1666,6899906535768877908119),(1667,73148055835491134084399250),(1668,73148055835488931839885447),(1669,873796744135131270),(1670,8966135548799832473746),(1671,9187311815255613735056),(1672,114852675792886373519163437),(1674,8486470663288824971398),(1675,1094498968963571890),(1676,1094498968963571893),(1677,73450582456316567458594962),(1678,1117012018828214457),(1683,981902926401323098),(1684,968391031765778567),(1686,73147133372170714242826386),(1689,5608490317826732245016),(1691,599232499111764944048062873734),(1694,17115838850114959986196219847254360074),(1695,9335151499467107565724),(1696,5132053817913626334644123978662043),(1697,6862837375892594237487),(1698,8080624277618901082254),(1699,113812742193227),(1700,15369437304),(1701,128107534688406),(1703,1878064824006098994),(1705,15975159617400802197542),(1708,245127845437653925773738852358),(1709,1085473625619234989),(1710,113254932381720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577436,get4 s2577436 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577436 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6042378ad31621 0x80c09c8ae30a92 0x11344a34581840a 0x135431b84528bcf) (w 0x143422087f71206 0x31417686ab0d52 0xea460287448c83 0x3dc4fd475789da)) (q (w 0x257e0da82ea90c7 0x12e401883df0219 0x17d43008a9a821b 0x333c40a427784ee) (w 0x113c25c84bd117e 0x4944fd8b01005e 0x44409a81390262 0x12435482d90676))) (q (q (w 0xf7e13b8a0501ee 0x3dc03e808313f5 0x1f2c22089f8931f 0x2a06544862293ff) (w 0x2ae60af898f13fd 0x3dc64782eb0656 0x2b4e13b8a050092 0x231c2f784491191)) (q (w 0x26ec27883eb171a 0x143c60385410e96 0x22fc40a88bb1196 0x1aac35488c1106e) (w 0x5c25b8b19097a 0x2e362f788c896e7 0x18942a2843f118e 0x143c27787431466)))) (q (q (q (w 0x205445d88cb118a 0x34a464086ab117e 0x2dcc227847b0916 0x4d409c812513f6) (w 0x323c59e89a50222 0xf7c17582790092 0x2dce13b8a0501ee 0x4d4023815502e5)) (q (w 0x123425c802913f6 0x263c07b848b0922 0x2a644fd404788f6 0x29b402384bb0052) (w 0x2cf46478ad316e6 0x3dc062804907be 0x27ea023c277140a 0xbaa1efc0510052))) (q (q (w 0x4d419789fb1602 0x3dc25d83df134a 0x2b6c0b18bd28923 0x323c067815f03ae) (w 0x140058131052e 0x2a9a067c0f70922 0x281414b836d1492 0x3dc0988c8f03ae)) (q (w 0x9dc5028047019e 0x5521b6c0c50092 0x136c0cc82210a36 0x31418d8aa702e6) (w 0x150431b8a808923 0x1aa446588cf119a 0x55428385210d56 0x12f4271839d00d6))))) (q (q (q (q (w 0x12440c8830702e6 0x11ec13c82b50196 0x122c59e82eb15a6 0xf7c4fd84b9004e) (w 0x280c0af8051131e 0x11c067844f01ee 0x3140248277140a 0x1714316406b86da)) (q (w 0xc6c0cb82c1041a 0x8043a943df818a 0xf7c17e8a47154e 0xbc25c848b08f6) (w 0x27ec17581bb03ae 0x1ac09a8139065e 0x3dc02380cf06da 0x9dc02480c5140a))) (q (q (w 0x22441bb8c00808f 0x1ae187830b0606 0x4d40ac810d0305 0x8046308ced0666) (w 0x5ac18185f7037e 0x290c5d3410d86f6 0x5240df85fd0be2 0xc0c0988159031a)) (q (w 0xe4425684ab02d6 0x12413b804700d6 0x1d7a0a4c049026a 0x24c0dfca3b06ee) (w 0x316c02883910302 0x4340a4815f066e 0xc0c02484ad0956 0xdec0b5827700d6)))) (q (q (q (w 0x57a086c391008e 0x3d425c81498052 0x8040ff8c5b0302 0x6fa1b6c391066e) (w 0x4c425c818d0786 0x4341b68157026a 0x9dc03583030092 0xe44023837b02d6)) (q (w 0xdb61518334821b 0xf0c21b8d0b02bd 0x25c0af43df871a 0x3d40a444919a16) (w 0xe341ef84910293 0xa8c0c2862a87bf 0x12cc07780f50cf2 0xcd40ff83df0976))) (q (q (w 0xc2c1818049066e 0xdec0b5827700d6 0x6fa1efc10d008e 0x4c4501818d1632) (w 0x4341ef8157026a 0x1ac181804902d6 0x18a035c277008e 0x18e1ce83a308f6)) (q (w 0x4363558729085d 0xfac0dfc4410fb9 0x2412086c10d07bf 0x4343e889010c82) (w 0x11043ea410d9616 0x7fc19b451b91ea 0x28bc07b89fb026a 0xdec0358049018a)))))) (q (q (q (q (q (w 0x29241b64641808e 0x223a394c46d06db 0x60251dc87106ee 0x2b8c2828a6d00b2) (w 0xbfc17c800c9487 0x291e424891b1476 0x60402889a50e51 0x291c5718a6d1486)) (q (w 0x11c13b804913fa 0x12dc5a0847a8e53 0xe944d284e300a2 0x27ec00681350742) (w 0x290e07b82ff05f2 0x190e3e28643174d 0x190c523c37719cd 0x290c13b864382d6))) (q (q (w 0x1ca4062806b09ca 0x124023837b0c82 0x1ca62f98ba68c83 0x290e09882970669) (w 0x25c5218a470e51 0x2c09880ef02be 0x5ac13b80490c82 0x28ea320c04706f6)) (q (w 0x113c23682991846 0x21e43a9862b0c5a 0x17c42f985ef10da 0x19c431a863710fa) (w 0x1d2c3a789bb12de 0x2e9c28b84d50a82 0x1fb4407888110fe 0x31417686ab0d52)))) (q (q (q (w 0x59403582770092 0x17143a94a43808e 0xccc56081bb1503 0x341a569c299167a) (w 0xcd4580802f0272 0x2b6e07a800505d6 0x2dce26a843f0fed 0x240c5c9c4410fc5)) (q (w 0x249a5b9cb73173f 0x2dcc4b64bcd8a2e 0x2f3440e4b739836 0x110447a4b0b9616) (w 0x199c3118806979b 0x28cc2b78b9f09aa 0x1d143a1823312fe 0x2dbc277810d12d6))) (q (q (w 0x2dcc2f78b0b0a36 0x12e41d481490222 0x1aa423d848b188a 0x140b580c50d56) (w 0x3d45698adb04f2 0x1ac0b28a43148e 0x124023837b0c82 0x3184201410d889e)) (q (w 0xe8429780070a02 0x52425c84e3073a 0x314086813908ce 0xbfc32080f50006) (w 0x5945218a4705f2 0x436023804900d6 0x19c41ef87271201 0x23fa1efc6a9173e))))) (q (q (q (q (w 0x24044818905059a 0x2512333c83f11ee 0x18dc31d885f0b1a 0x11343f0463b8aaa) (w 0x19c431d894f0e4f 0x265417686a90ce6 0x17bc5fc866707ce 0x26ec4b784f107be)) (q (w 0x1d2c3a783890426 0x11fc2a08b6f000e 0x2c2c088851b074a 0xf5c536833709c6) (w 0x33c25d8461097a 0x1aac354810d174a 0xbfc0b580c505da 0x290c5238ad305f2))) (q (q (w 0xdec32080f502ca 0x33e024806b008e 0x1f82086c6371291 0x11041efc7e50c6e) (w 0x1aac354845288c3 0x18ee26a863708a7 0x34a44d2813908f5 0x2b4c0678b190126)) (q (w 0x1ac0248a43148e 0x3d4002804706f6 0x124c35040cf8c82 0x2cf41eb8aab09c6) (w 0x199e5808ba50976 0x14a4003822317e9 0xa641ce83a10666 0x14245847b09c6)))) (q (q (q (w 0x2a743cb86a08e8b 0x5240178b3d05d6 0xbe433387450972 0x199e07a800505fe) (w 0x44419b84150419 0x14a23a2c44f1856 0x1a845d2841d0926 0x114c31a87450d3e)) (q (w 0x203c43f84d50a1e 0x28bc51d8a470fda 0x9dc06282ed0cce 0x11c1bd816500d6) (w 0x12406786410006 0x10543cb8ae48ccf 0x29b40a483350976 0x3d406786670272))) (q (q (w 0x1241bd86410006 0x1d4a023c06b008e 0x1ae2f780498be2 0x21ea067c2a30675) (w 0x1a7a0a4c89506ee 0x1cdc0c444158c96 0x1aac3548bb88c83 0x1f141bb87c68ccf)) (q (w 0x1d1622687be8e6f 0xf9e1f683e708a1 0x1f2a42fc41d0bd5 0x11043e94949933a) (w 0xdcc3e84a3b91e6 0x217c35043739536 0xf745e3485f8d3e 0x1a12521c67f0d02))))))) (q (q (q (q (q (q (w 0x197c24a839f178e 0x10444284a479486 0x1a3410c81cf055e 0x73e358860f0d1e) (w 0x333210cc5870c1d 0x29c167468d86ba 0xd4c1c042a98552 0x21462d08616859f)) (q (w 0x16a630b85f10b51 0x2a6e32b83570d3d 0x732569ca330c49 0xc3c1674adb8942) (w 0x2dce1f584f09603 0x15aa5e9c12f09fd 0x141e54a6b94d6 0x33625fcc47b185a))) (q (q (w 0xf742d54c0198fe 0x16ca0f2c67b03ca 0x1bcc35f4c0583ea 0x306e1818caa8de7) (w 0x308e35986b712b1 0x1a9661383690d49 0x1ee2615c30305c5 0x2fba4c0c5451302)) (q (w 0x1a125f7c3750232 0x5fc3684c3f8606 0x131426388089883 0x1fe626a87f898b3) (w 0x18a4630c0c30549 0x4dc0bf4c818576 0x1fe448a4ccd8266 0x131c47947f998b2)))) (q (q (q (w 0xaec1714c598fee 0x335e4fd89b6999f 0x2eaa3c2c7850d1d 0x15b266dc4b307b2) (w 0x131c401475b8eb6 0x339e3a9863299bf 0x33ce12c83630701 0x11640c487110c49)) (q (w 0x4d40988cd699fb 0x1a12689c0f7134a 0x1f7268fc4b307b2 0x3b45124d218bce) (w 0x57c0b58b54944b 0x1efa691c31d0c02 0x138433e4aa19542 0xe842b083a50aba))) (q (q (w 0x34ae084815e9a4b 0x18044204d239a46 0x34c611889ce9a5f 0xcd419b82031a15) (w 0x37c07288309a6b 0x15461c9855081bf 0x16423bdc3930ef5 0x12b45f145918722)) (q (w 0x1b2624c86c897c7 0x2f1a54ec0c11539 0x3dc1de4bc78aba 0x37e07380de877b) (w 0x1c3a406c0111019 0x1ac4577470f8d5e 0x62629b818895df 0x257a69ccac71409))))) (q (q (q (q (w 0xe84641495f81f2 0x17564d285d49907 0x30020bec17d1ab1 0x65c51c4c018722) (w 0x347e26d8d1e9473 0x2f2a69dc9d316d9 0xe242314bcb943a 0x1ed61d287b488c7)) (q (w 0x191263cc00518f1 0xe4423546458ab2 0x1eee29c87ba88d7 0x290a383c3a50e0d) (w 0x6643524a439446 0x261e35a89868d4b 0x30c25b0c6af16c1 0x5dc69e4d4d8d66))) (q (q (w 0x16362aa858c9a7b 0x31a26a8c10b02e5 0x2b8c67d4c6993a6 0x1d8629d876099f7) (w 0x2032353c3750d4d 0x14cc604480d833a 0x7e629b81f88a67 0x212a1f8c4db07e1)) (q (w 0x14dc506484b8a72 0x302629d8c0e941b 0x2ce2607c2230bd5 0x35c15682890086) (w 0x187c27784ed014a 0x151422c81890c4a 0x28bc65540a58d56 0x15c27c84049673)))) (q (q (q (w 0x22a64548a969aab 0x2a5e5b586630c59 0x301a610c0251841 0x1c45474d5788b2) (w 0x357e28384fe9ab3 0x358628781191519 0x2fb26b1c5450ad9 0x28bc1c04bed8006)) (q (w 0x359e67288949acb 0x1d7e2fa85f30ebd 0x1e8c28b87510a81 0x1aac35489b28f47) (w 0x241422087e49367 0x1f0422088189ad3 0xdd40b5875e9ad7 0x35be17c83809adb))) (q (q (w 0xc5a6b8c3b10add 0xc746b68d738bea 0xa9400281c09adb 0x24141d889449aeb) (w 0x35e615b82e49aef 0xba26bdc3cb0971 0x1aa46184d7d804a 0x6dc5214c318d56)) (q (w 0x35fe0b1899a836f 0x2e9c6c0c60106e5 0x360e6b6816b06ea 0x273a6c2c1b705d1) (w 0xdd46c188c9087e 0x3b40c043759ada 0x360e22089029adb 0x25624e8c16b13a1)))))) (q (q (q (q (q (w 0x2526c3c9450b0e 0x18dc6a640998132 0x362e2be862c9b13 0x19fa6c6c5990cfd) (w 0xebc2284d8f8c2a 0x1b440da817e875f 0x2ff62878bfc9b23 0x364e4a0858712a9)) (q (w 0x29f400680110e29 0x1c7a53ec25d04b2 0x24dc003800d0022 0x31560768c549b2b) (w 0x280a6cbc15705d1 0x366600489b7077a 0x366e4898637122d 0x2ff26cec3eb0b6d))) (q (q (w 0xb925fec6ab0d52 0x13542294d9f808e 0x368e24784b69b43 0x2a4a01cc3e10071) (w 0x99c60d43e186ea 0x369605c83349837 0x65c51088590669 0x9ac5654859869a)) (q (w 0x369e07582e49597 0x1a8a6d4c2991581 0x6cc3a94dab8bc6 0x116430f4dad952e) (w 0x178c32e8ca89b5f 0x36ce2c286169b63 0x36d626a851708a5 0x172c2a2875b0d1d)))) (q (q (q (w 0x754635475b8d52 0x18dc49d4cad995a 0x29d249bc9371266 0x4438f89c30c6e) (w 0x24de49b8007001a 0x1a62f48069045d 0x24ee12782d90665 0x1c00680110309)) (q (w 0xa34406455b8ab6 0x34008817e9b6f 0x9646554db9833a 0x36f6247865e9b77) (w 0x36fe4a98637129d 0x370641485131249 0xd34510823f0701 0x1884520860e9443))) (q (q (w 0x290635485450b0e 0x370e187825d0701 0x18aa6e2c5870cdd 0x11b45d24dc788da) (w 0x372e0d882e09b93 0xcec19b83591b6d 0x323664685c69b9b 0xcca6e7c2cd0a81)) (q (w 0x4a41984dd18532 0x31ac01582e49ba7 0x36dc1724dd58532 0x1a7a015c02b0362) (w 0x1aa45324dd78cba 0x1aac3548b8294cb 0x280c1eb8b028d57 0x28e2581c4b70976))))) (q (q (q (q (w 0x28e61a782011ba2 0x15326ecc4cb0311 0x139e42f8dd709ce 0x376e32a84930d01) (w 0x197a6bec0271af9 0xb9232fc299051a 0x377614b83310172 0x1d6e31b85870eb5)) (q (w 0x377e27382271bad 0xb9265accb50c41 0x113c6af4de181e2 0xba40d98db69abf) (w 0xca41c04de385ca 0x1abc5c7870e9bcb 0x2e3e5e88c3e8e1f 0x2ecc3424de78b46))) (q (q (w 0xc3c2ce8de98cfe 0x132c06c89769bd7 0xc3c33f497785ea 0x1e163c286209bdb) (w 0x19fc6f6830b0ab5 0xbf4183855a9bdb 0x37c62de820c9bdf 0x2dea6f9c3570669)) (q (w 0x1cb42174bbf977e 0x16457e4df59332 0xc543404df780aa 0x127c07a8d329bf3) (w 0x3b407987ea9a67 0x3400887ea9bf7 0x1ffe3ff80070ffe 0x1c8a6fecc5b0c5d)))) (q (q (q (w 0x24ac008800d000e 0x37fe0fe8cec9257 0x380600880070301 0xc0c17f855b152d) (w 0x3400388409c07 0x222a702c8f90022 0x2192703c8fb0352 0x1382432c1cb06ea)) (q (w 0x34dc0838e0981ee 0x30143c486209c17 0x383614287898a8a 0x1e1e31087870469) (w 0x1c70284410029 0x19fc32b8011001a 0x99c30a85f31a92 0x19945d4838104de))) (q (q (w 0x15c421685b69753 0x272c4bf8ab7047a 0x6a40fa83210e16 0x1c544958e050a8a) (w 0x17c42f785f317d2 0xcf414283750bea 0x282c53a83531152 0x34003855b101a)) (q (w 0xd8c3328d490022 0x2242707cba906be 0x1c0bf8e0f05c6 0x3524006880d0022) (w 0xd7c1b1819d0cca 0x1a5c30b4e0f9752 0x9ac5d485a30cfe 0x192c33f4ba99c1e)))))))) (q (q (q (q (q (q (q (w 0x38461bd8ba89c1f 0x384465786770d3d 0x2b141684caf9752 0x2fa2562c1a9180a) (w 0xc3c18585e30bea 0x15145624be99752 0xcca562c28506ee 0x2b144548e1186a6)) (q (w 0x6045f485f10e2a 0x1c4958a0b0e32 0x674006880d0022 0x176c2f188910ab6) (w 0xc2c176855f0b92 0x22465d4830f0606 0x165c20784850ec9 0x189431083d303a2))) (q (q (w 0x8d42b685710b6e 0x272c2a281f5158a 0x297c37f8ab712fe 0x6a414282d10df6) (w 0xd4c34f448586ee 0x1d964488cae8df7 0x1fc435b84d516c5 0x143c424489180ba)) (q (w 0xdd450c4ac58e3a 0x4400387149433 0x29d25d4c929001a 0x354c3564a758022) (w 0x225c0d4894297d3 0x2c8c58184fe912f 0xf744ad4caf88da 0x1ac43dc4d5387b2)))) (q (q (q (w 0xdd45cc4e1386ea 0x385614a8c389733 0xb5a70bc2011ba1 0x195c50842838506) (w 0x3b46c84e1996a6 0x31f631a8c7c9c37 0x38762b0855d0cf9 0x9ca70fc95d1191)) (q (w 0x172c602427383ba 0xe441cd8bca9c43 0x7fc6e84e238726 0xa643174e25869e) (w 0x1dec2e2820c9c4f 0x2c860cb8b209c53 0xa2a1b3c36709e1 0x1bcc14440a7814e))) (q (q (w 0xa2e6db82e28513 0x1882379cab70b65 0xdd44ba4a899512 0x172c3798e129c57) (w 0x2dd65ba86ac9c5b 0x11da2c6c58d0ad9 0x13c2717c63316d6 0x384a718c6930b5e)) (q (w 0xc2c3404e338efe 0x11044794e358c9e 0x151a71bc9110be6 0x4445cc4e398a1e) (w 0x38f632586a09c77 0x2d8a71fc2851731 0xd0c35f4e4186ea 0x15c41e985969c87))))) (q (q (q (q (w 0x172460245978ada 0xbcc0d082d09c8b 0x1f4c2268e3685e7 0x29ca71bc8bd02d6) (w 0x16ea539c37503ea 0x16746f6454b8a96 0x391e061829e9bdb 0x160a724c6510d41)) (q (w 0x57a725c5f70aa2 0x7d41904e3b9c76 0x38b62a28e2c9c9b 0x393e52182bb148d) (w 0x394616082bd0d3d 0x32ca729c5450c49 0x32ce4f48e0f07ba 0x383c71e83dd184d))) (q (q (w 0xa4461c4e5593d2 0x1de63bc85d89caf 0x15145c4876b0b6d 0xadc15e82e29cb3) (w 0x2b0e1f58ac29cb7 0x20ae41386371055 0xcda72eca35119d 0x13146c14d039a06)) (q (w 0x397e22c86229b07 0x3732628c20318a1 0x11344a9412d825a 0x398e11081549cc3) (w 0xdc26c1cd830a81 0x399619a833b043e 0x399e1c283890951 0x188a734c3b11521)))) (q (q (q (w 0x13143f14c7d98fa 0x35a26c1cd830a82 0x360c735cd6b0a2e 0x39b622087e09b07) (w 0x126432f4e6f9202 0x39ce26387f29ce3 0x39d62a0850d1799 0x39de5b1844118b1)) (q (w 0x19fc24983dd09c1 0x14343204e798d02 0x2fee2868bfa9cf7 0x380257bcaf70fe5) (w 0x1a7a700c19d001a 0x192c4264e7d8abe 0xe9c2f086a29cff 0x9b44064e81984e))) (q (q (w 0x13144b84e8384d2 0x6a41d8898092e3 0x24ce4998a749d0b 0x2d1253ac35b1b55) (w 0x170461d4b458a0e 0x1dc3e54c3b80b2 0x13144664e879176 0x2cc24e80cc9d13)) (q (w 0x254c2868920819b 0x1f9428687d49d17 0x36ae1b48daa9d1b 0x3a3e47a81191031) (w 0x23f2748c1b31819 0x19b2749c8ff0bde 0x29722aac5590aaa 0x14f42774a5d84f2)))))) (q (q (q (q (q (w 0x3a5e2cc86849d2b 0x2ec274cc1851c5d 0x36dc6f94e9b9b6e 0x4ec4204e9d801a) (w 0x10941b94e9f827a 0x3a8e22087c09d43 0x252a752c1db1819 0xc1e54a7b94f6)) (q (w 0x3aa61ad8e169d4f 0x47a527ca4f05ad 0x208a000c0010dae 0x10fc457411f87d6) (w 0x1d4c0dd81848daf 0x35c60d48d709d57 0x240448184c519a9 0x3ab621f882499ab))) (q (q (w 0x3400380110e39 0x1c008871a9d5f 0x23944be4eb1801a 0x269a759c855125a) (w 0x3ad6315862d0186 0x1b0275bc43f1081 0x203208dc11b023a 0x193c33f411d86b6)) (q (w 0x189e313867e8c9f 0xebe25283af094d 0x1a8a75cc50f1029 0x8747004ebb8a52) (w 0x3afe0d48d629d7b 0x279c273826b1019 0xd8c6d84ec186a6 0x6fe0df88fc9d87)))) (q (q (q (w 0x25344a387651295 0x3b1e26287b09d8b 0x24f44a38dc51295 0x22bc6e288b29d93) (w 0x99c6ca4dc59156 0xd8c1af855a9d97 0xd8c1af8d949d9b 0x65c1af885e9d9f)) (q (w 0x35a45c58d6a9da3 0x1ae435989529da7 0x22bc0fa89469dab 0x3ac05a8da69daf) (w 0x64c0cb8274816b 0xede0fa83b69b4f 0x2d26a1cd43115d 0xd044104ed9873e))) (q (q (w 0x3b760f082ce9db7 0x212276fc2670701 0x3b86008800d000e 0x240a758c92f1d61) (w 0x10fc771c7f709aa 0x246c7704ee592da 0x3b8626a88b29237 0x11043f184d50f7d)) (q (w 0x3842771c5411dc6 0x279c6db8ee79c02 0x202c26a89589dd3 0x3bb65858b629dd7) (w 0x20a2770cee10fe1 0x145c4824eef8a2e 0x14346b44ef19032 0x145c4124ef38a82))))) (q (q (q (q (w 0x11347454ef592a6 0x11043ec4e8b9d1a 0x3b8c2868eea9def 0x202c26389169df3) (w 0x3bbe77789589df7 0x2e3a779cef91de5 0x64c0ea81e118d6 0x3b942a04ef985fe)) (q (w 0x3bf621f8e049dcb 0x1dc3ea4eff9d62 0x5ac1b94f0191ea 0x3c165b089329e07) (w 0x3032783c125066d 0x355c4804f099cb6 0x3c2e479881911ea 0x211c49082cd1245))) (q (q (w 0x235c492881d124e 0x24546cd8690859b 0x2ef44064847922e 0x235e2f8806b1762) (w 0x282a48bcd491019 0x33444264f0d901a 0x33442d284e0909b 0x23b2787ce0f13d2)) (q (w 0x3b346684f118b8a 0x39e41ee8e3d09c2 0x3c4e3258e0f13d2 0x10444b784890561) (w 0x1edc2c389870892 0x65c7614f1596c6 0x3c5e1a78e169d87 0x253a78cc0251679)))) (q (q (q (w 0x39ee4a989211cf6 0x2f4c19a870710a5 0x3452429c12f0a42 0x3c6e17484bb005e) (w 0x30ac78ec57d0c65 0x189e2b986269e3f 0x3c8661f857712b5 0x19d416f84af0b05)) (q (w 0x3c7c3138dc71e42 0x3c74171462788da 0x2f2e6688bca9e3b 0x19841cf84951755) (w 0xe8c24c8d3a9e3f 0x32e43304f218cc2 0x32e665c86628cc3 0x108c0e08003080d))) (q (q (w 0x12b4600852b05d2 0x2f7c1b082290456 0x2ec41338c810702 0xc0c51185f111ae) (w 0x15e461f436188e2 0xc0c1728c2b17c6 0x12b42bc82e8880f 0x101c6408bdf0cfe)) (q (w 0xd8618183610c06 0x3a344938c931ce9 0x380a203cee31de6 0x18c2211c2f9101a) (w 0x3a2c2a048d7892a 0x3a2e032809e9ceb 0x2eea746c3a309c5 0x380a6d6c1931b5a))))))) (q (q (q (q (q (q (w 0x15f43a94e0385f2 0x2cf41818da91de7 0x612791c29905ca 0x3652792c0f101f2) (w 0x1354782c8611e0a 0x2d844a74f279b2a 0x10fc7784f2992a6 0x145c6c34f2b8a82)) (q (w 0x25bc3d886731056 0x7d44a6482b8f6e 0x20ac7944f2d916a 0x2542415c5411dde) (w 0x250c4a58a7b1c5a 0x38b6459895912aa 0x237463b802f1a6d 0x3a460c98e909e5f))) (q (q (w 0x1f943e485cb0681 0x3cc63ee87df0fc2 0xc0c5118c1b1d35 0xbc2718cf89d37) (w 0x7041d083a50006 0xa346db819d108a 0x3a6c5d88d5b05d2 0x21661468858833b)) (q (w 0xc0c42c8579171d 0x7942c14f338bee 0x7fc66b83c5188a 0xcd419b829705b2) (w 0x3116794895083cb 0x169c1cf83dd1909 0xc0c5d8828d171e 0x1f7c1ef8972990b)))) (q (q (q (w 0x379a4b9c7e312f6 0x3caa6f3c2ff0326 0xf0425c497992f2 0x3b7e1b18ede9e6b) (w 0x3cde2f182670c2d 0x3ce640680071669 0x96c0358e571e6e 0x2f8a79bc5f10eca)) (q (w 0x3c4c174862b0c4e 0x27a42ce85790ae6 0x217a2bcc64b1c1e 0x2f8c31546279452) (w 0x32fa514c64b13d2 0xf5c2714cbf86c6 0x290a79dc4b70976 0x10145824f3d8c96))) (q (q (w 0xf0c67c84e3073a 0xbac59a8f3f8006 0x2e143504f419406 0xa941af8aac9e87) (w 0x177c32e8cbe955b 0x14152465d86c6 0x30340ed81c11762 0x3d1661f86810cae)) (q (w 0x206c0d585150429 0x181c0b7856d0ad6 0x11342228c050fa6 0x1514224876b0eba) (w 0x243c5c487b716c6 0x244c48689111146 0x52c45241ab9212 0x2aac6d1854c8297))))) (q (q (q (q (w 0xbfc6ea81809227 0x2d7c700839111ba 0x180c78b85c51cae 0xa6419a805513ce) (w 0x36da555c3531ba2 0xb3c17282e903aa 0x3ce26d1c35313ce 0x3a9430b4f1785fe)) (q (w 0x3d1e6f38e9a9d4b 0x3d2670b87531b51 0xf227a5c44d0fc9 0x9d27a6c02d095e) (w 0x11343ec4275844e 0x3d462cc8c3e9e9f 0x3d4e6d382c518e1 0xdca7aac5fd06e5))) (q (q (w 0x291c6064f578bf2 0xbc0e04f599446 0x2ec46ba8c0c9eb7 0x1f2453987dc9aeb) (w 0x251c6df80609ebb 0x172c0864f5f929e 0x24f431b87ae821b 0x1ebe49f89451282)) (q (w 0x29c27b0c4bd1709 0x7d45664f638a8a 0x342c84acd87ca 0x35244f588591e3a) (w 0x6cc14c82e50bee 0x3cac528459198d6 0x2e42528c9750e96 0x15f454b4f1d8b96)))) (q (q (q (w 0x17dc14c8c6b10b2 0x3b6676c83ca9e57 0x25d43a58d831475 0x207e40f8eae9b07) (w 0x2d8c4b9844d1de9 0x2912757c9750f32 0x29163328eaf098a 0x243431b84c51a99)) (q (w 0x3bd64a289411042 0xdca7b2c0611251 0x11b41b04f6787f6 0x3bc21b0c0f71e36) (w 0xd847ae8e770882 0x31c419e82790be6 0xa44332891704ce 0x8c42f781650f06))) (q (q (w 0x4fc2ea43618be2 0x11b40e080031afa 0x127c07b8f1b05d2 0x17cc6c185d597e2) (w 0x17c40b2823106c2 0x29de0c88a7686c3 0xdd473bc5f31525 0xa4453b83611de3)) (q (w 0x8c42f881650f06 0xe3c1fe8c4086c3 0xe0415d8d8e94ef 0x1e0c53c8d75056e) (w 0x321a53cc23102ca 0x3b8c6c7ceeb0a2e 0x3b4e4ba874b1da6 0x2a243554f698be6)))))) (q (q (q (q (q (w 0x22cc2a285170c6e 0x22b445588131162 0x3da41ba87f1116a 0x5943c1827914f2) (w 0x17c42f783610462 0x29e61ba8b5086c3 0x2a2640284c71221 0x1f927b5c3611ea9)) (q (w 0x337c4874e619cc2 0x3db61b08f5699bf 0x3dbe3f884c71145 0x39847b8cb8b15c1) (w 0x14f46018ae09ee7 0x1f9c263881a9807 0x1a0431a8c029eeb 0x3dcc25e8efb1ede))) (q (q (w 0x2c6438681c09807 0x3dc1748a431902 0xa441b083731806 0x3dac11881650f06) (w 0x300e3fc8f728e1b 0x3cb44a9825717d1 0x1b2c3de4f6f8fca 0x113c2368c931c72)) (q (w 0x3dc425e8c87096e 0xba40cf8f6f16a2 0xd843868c0301ee 0x8c40b2878304f2) (w 0xd8453c8f6d1ed6 0x369c15b83808d97 0x1d12386cf590f06 0x1e0e4ca896d09aa)))) (q (q (q (w 0x8c42fb870d1d5e 0x3d660b286cb06c2 0x2e3e5c78f530cfd 0x25b455b844d1e61) (w 0x1c3475787b912d6 0x59453c8f591ed6 0xd8611883610d96 0xd82365c08f06e5)) (q (w 0x6ec368436182d6 0x18dc4c3470d9882 0x3cc61a38b98930f 0x2b021b0c16906c1) (w 0xc0c2f785f10ea6 0x29e47b84f5386c2 0xb6c3fc8f531cc2 0xc040b2830301ee))) (q (q (w 0x15fc46b4f5386c2 0x2e2a2bfc4bb1e76 0x270c38e84d506ea 0xa6c3f5871f106a) (w 0x8c42f881c105d6 0xc040b282ff0606 0x20d246bcf5306c2 0xbac7b8829b06ea)) (q (w 0x1fe47aa81c11cc2 0x59417f83030462 0x2cd27acc3610602 0x11c43ce82eb0afe) (w 0x235c7ac89fb0536 0xd8418183010462 0x17cc6c1457f9ea6 0xd840b283031de2))))) (q (q (q (q (w 0x208c561881891af 0x2b0c4824ef1903a 0x3bc4660894d124e 0x1d344ef874b0ed2) (w 0x11b42f98f1e9587 0x3bc62f787531b8e 0x101c561cc571585 0xc042f98b0b04b6)) (q (w 0x3d4c17f85ef06fe 0x3c46b85f11de2 0x5941b083030afe 0x224644888b298af) (w 0x17c47788b0b18ae 0x59418188d7008e 0x15fc00783610602 0x4dc50e8cae91af))) (q (q (w 0x235c7aa4c5788da 0x3d661ba8f729e3f 0x3d647758f31190d 0x180c04789a50222) (w 0x2d441ba8c031eae 0x3c7c0e082eb04f2 0x8c47a9857f11ae 0xc040b282ff0606)) (q (w 0x17c47aa457f86c2 0xf861f08d8291af 0x2c2c2038ac31525 0x17cc1f08ef104b6) (w 0x3c8212dc0090bde 0xf862368dc71632 0x57c561c0930c05 0x3d5c3a983e1027e)))) (q (q (q (w 0x96c5a883751806 0xc00280f311ae 0xc04118837f0afe 0x5941b082ff0606) (w 0x388c0c6842284b7 0xf863a482ff0606 0x36d212dc16b04b5 0x22c445988130c6e)) (q (w 0x108e1ba87f1116a 0xbb418081651ed2 0x15fe1b0830304b6 0x108c2bf87831ee5) (w 0xc0c18082ed02ca 0x96e0b5825b06c2 0xe742bfc5ed0c2d 0x168c4f0874989c2))) (q (q (w 0x3a6c60d8c2b195a 0x2dac07b80e70606 0x21640358f23152e 0x1e0e14c85f10bde) (w 0x240a46bc5f11e8d 0x3682601c7e300ee 0x32b63ff8d95126e 0x1fac38f863b1385)) (q (w 0xec477a463b8e32 0x7a42c28cd51726 0xdf46db82df006e 0xcec1cf83a5067a) (w 0x2c8c02c852f14da 0x35dc227850509fe 0x1ccc0798667094e 0x15043a7896f0e96))))))))) (q (q (q (q (q (q (q (q (w 0x3440ab825b1cd6 0xde0b487f902ca 0x2114423826b17a9 0x15043a689df006e) (w 0x2b8c42c8c411cd6 0x5942f985ef1ed2 0x5a446b87f90be2 0x55c07680f31ab6)) (q (w 0xde118825b0f06 0x1fdc41f80a511e9 0x28541d888fd1202 0x199e33384a71cce) (w 0x1ecc4dd87331476 0x355241fc5410e96 0x79c01c4a3b8832 0x33616380cc8073))) (q (q (w 0x2812163c0f71b3d 0x8c470f4d559a62 0x34ce0748d329aef 0xc8a6cfc0e71bf5) (w 0xdd4192432386ea 0xc9e1ba8326864b 0xde2190c3750641 0xdd43de437986ea)) (q (w 0x36660078d988f7b 0x29f24d0c3751341 0x127c6894a7d9252 0x36862988e389a27) (w 0x19726fdc7651d85 0x2ec6d2465d832e 0x37ae0c98dea9b4b 0x2a525dfc28d177d)))) (q (q (q (w 0x1ad410c4a958d66 0x379e3b28de68433 0x36c26bcc2bd1af1 0x5e40fd4db1832e) (w 0xd9e1ba836683f7 0x1de26fec29d1bf9 0xdd45cd47798aae 0x2cde0bd8b369737)) (q (w 0x2dd25fdc6b317f5 0x14c43204b7586ea 0x14ee29d8e848c83 0x214a527c377149d) (w 0xdd45aa485386ba 0x291e5118a4696ab 0x393a6fac5391be9 0x24641664e1f9446))) (q (q (w 0xebe29b83ae859b 0x292158c5550561 0x4c6cc40a586ea 0xbce1bb82f29b33) (w 0x393229cc53916e5 0xbe45104b7386ea 0x14de29b8cfc9443 0x14ea298c53117f5)) (q (w 0x2c2c41f453b86ee 0x17bc01b85f31ed2 0x5942f8831d0596 0x1e0c46b87f902d6) (w 0x3440b4823104b6 0x1c7c6c489c2806f 0xcd241fc7190e3a 0x55c01b837b05b6))))) (q (q (q (q (w 0x159c494403784b6 0x380431082370cda 0x7ac4998d95126e 0x9441358279051a) (w 0x356c1c08335066e 0x1d2c3d987550de2 0x35a211bc74f12de 0x335448245678d26)) (q (w 0x19b41ef84411b36 0x24a6735854087bf 0x60a5fdc0530a69 0xcec14b8bfb1afa) (w 0x57c57185ef17ce 0xdc11887830272 0xf7a66ac25b1ab6 0x25bc5cf856718c6))) (q (q (w 0x15043a689df0e9e 0x23c41f43df9616 0xcec14b83df0126 0xcf41be85ef17ce) (w 0x17c40af8071046e 0x15046ad803702d6 0x1fe40b28cd51616 0x8c412d878311ae)) (q (w 0x24dc7b2423782d2 0x9e4406892b1266 0x356c1c0833304d6 0xf7c19582e487bf) (w 0x4d42f78859041a 0x15043a587b3046e 0x17c46ad8cd51616 0x1e0c46b87f902ca)))) (q (q (q (w 0xdc0b4823104b6 0x2e7c6d98672846f 0x24a4111874f12de 0xcdc2f785f317ce) (w 0x1fe40b5816502be 0x8c412d878311ae 0xdfc176803702d2 0x114a01bc23706f6)) (q (w 0x2c2c7858b9f08c2 0x4e45858b630be6 0x8dc17680370222 0x235c3fc816b02ca) (w 0x5a4118825b0f06 0x14bc20e8616806f 0x15fa11bc4670a02 0x62c029823700c6))) (q (q (w 0x9ac0ed8b551a26 0xba40ce8f1b0362 0xb1c02382971ab6 0x235c2f885f31ed2) (w 0x3dc0b4816b02ca 0x8c43c1849f1b32 0xde12d80370bde 0x1640cec4390c05)) (q (w 0xe5c1eb8c4116fe 0x1644521864d09c2 0x31ac6ea866513c2 0xa6419a834f0676) (w 0x3cac5408a96846f 0xcd419d834d046e 0xb945f8815b02ae 0x3c8a11bc29902d2)))))) (q (q (q (q (q (w 0xdec70b833502ae 0x8de14c82371c06 0xf7e655821d1685 0xa2e6f58f330515) (w 0x2b8c53b85351881 0x1186577898c88a7 0x277c2308e7b1221 0x11867308e750e9a)) (q (w 0x1f843e98e5f0fa9 0x1a443d487b3089a 0x3bec54489830c6a 0x114c5858461097a) (w 0x3b413c8f570c06 0xb8c19e80d101e6 0x76c2d28c7105d2 0xf7c1458c851df2))) (q (q (w 0x5ac0b28d25171e 0x96c01b823702d2 0x172c54a428b8462 0x3ac44308937103e) (w 0xdc1b944619256 0x3d522c8c16b0acf 0x20fe01b878382d6 0x159a46bc44d0029)) (q (w 0x35b22b3c16b0bf2 0x24c1b9492981e6 0x1a4c0868dbe9503 0x24fa086c9950d22) (w 0x25ca54ac9511ebe 0x2d5654a8973889a 0x43419e833504f2 0x1d3c3d989df12de)))) (q (q (q (w 0x2c2c73a874b0e9a 0x114c2c8410d9cc2 0x1fe441f8567021a 0x8c411b828b02d2) (w 0x96c01b816502d6 0x60a2c8c0ed01e6 0x35f43018297011e 0xe8c6334b8f85ca)) (q (w 0x318e1df8479091a 0x2b8c2c88b8f02bd 0x5ac0b28567021a 0x8c412d8037046e) (w 0x20fc0b4828b0ff2 0x1ecc4b78b54821b 0x1fe42a0874b0e9e 0xb9417482791c3e))) (q (q (w 0x55c11b816902d6 0x59412d81391616 0x3d540868231006e 0x13c2145c03702d6) (w 0x7544dd8275193a 0xe043fc874b059a 0xcbc70f84071b06 0xb9417485f90656)) (q (w 0x17dc2a78b0b0222 0x4340ab81390516 0x8dc0b4816b02ca 0x436118825b006e) (w 0x244449f80a5128d 0x2a0431d428b90aa 0x16aa203cf731616 0xefc2c18479073e))))) (q (q (q (q (w 0x63404980290c06 0x2f9c028840715c6 0xa5c16c82db02be 0x5ac0b28335066e) (w 0x1fe41bd82ff05da 0x8dc2a8830302d2 0x434118825b006e 0x1d3c4b78972880f)) (q (w 0x253c14588048a9f 0x1ccc3fc8f730a9e 0xa2e3a587b31376 0x17f478585391a41) (w 0x26ec5b783890516 0x2c2c73a874b059a 0x3dcc16581110272 0x5ac0b284070ff2))) (q (q (w 0x96c01b823702d2 0x3d5c08683030462 0x5fa086c03702d6 0xb9414b8d7d0d96) (w 0x127c6cc80f705d2 0x344a11bc16b134a 0x3dc0ac8139049a 0xb9414b8237049b)) (q (w 0x27ea11bc0f705d2 0x14414b81e51586 0x127c19b833517ce 0x15440f2c9a501ee) (w 0x3c9c3ff428b8462 0x18c175832f00d2 0x4e409a8131049a 0x5ac0b280f70516)))) (q (q (q (w 0xbe417f82ed02d2 0xdec181804706fe 0x18c2fc8ed280c7 0x5a411b80470606) (w 0xdc12d816502d6 0xa46834037821a 0x4c41f040639842 0x38947a483350376)) (q (w 0xb947018303069e 0x3dc01b8299167a 0x375a01bc25b021a 0x8741468ec10b7a) (w 0xdc1a98c43066a 0x8347608332821b 0xd4c42c8dd7044e 0x1f5428787c0846f))) (q (q (w 0x2d8c4cb844d04b7 0x8dc51c8da28517 0x8c40868157026a 0x3aea086c037059e) (w 0x81c02c8c0f0a0a 0x13841cb839d0da2 0x19fc3428ac90caa 0x380414b81d503c2)) (q (w 0x279c621833507be 0xb3c0b4816506a6 0x2c1430142378eca 0x10640c1870d191a) (w 0x1a8c6ed85290732 0xba41728227043a 0x4e409a81311b46 0x1d946d3823702ae))))))) (q (q (q (q (q (q (w 0xd4c11882cf021a 0x4360b58165006e 0x1c6211bc2231c01 0x27f456289b7151a) (w 0x1f8a166c1350222 0x1f843e987d51496 0x24446ab882487c3 0xf82203c94f1242)) (q (w 0x11343ea87c10a1e 0x4442f1828b080e 0xccc53683371b6e 0xc0c6eb87f9046e) (w 0x5a408682ff05f2 0xd4c4f3816502d6 0x2034773410d806e 0x101e6d38dde87c3))) (q (q (w 0x24cc40f8d611151 0x2ec22a7c91b108a 0x208a2b3c69f0576 0x248a2c8c8271db6) (w 0x1644287891d0862 0x153c30985668863 0x164611884070be2 0x22a42a683751e85)) (q (w 0x184c11885668da3 0x9ac2c887070da2 0x8c42038edf0be2 0x5a43fc816b02ca) (w 0x159e08680370702 0x1c1c283854d0d41 0x2d441ba828b16c6 0x159c2f78da70a9b)))) (q (q (q (w 0x43401b82310702 0x5a43fc816b02ca 0x1c3653c828a8acf 0x30f23f0ca7916c5) (w 0x13fc1b989c90bd6 0x209e38687e10a0e 0x1ccc4dd87b30149 0x22940a586ab0e96)) (q (w 0x22c441988b30fe2 0x22b4451889d1156 0x10c2052c7f906ea 0x52c3b58ea50b92) (w 0xb2c0528b631712 0x2432218c5f10ff2 0x344252890f1ec6 0x237473781b11a6e))) (q (q (w 0x113c2f885f3181a 0x275c519876b09fe 0x2d8c3db8b890a0e 0x8c42188e7706ea) (w 0xd7c1b1882706fa 0x5ac0b487f90ace 0x1aae01b810d02ca 0x1c41fc5450e29)) (q (w 0x27545388011001a 0x2e242838a330ed6 0xdd42f88b630f6e 0x153c45489331256) (w 0x59408688270d56 0xd7c0b487f902d6 0x4601b856706c6 0x39042838f670a01))))) (q (q (q (q (w 0x17bc5a883750516 0x1aae6d888a88acf 0x36c42a787070da1 0xbfc17c837b0a9a) (w 0x43401b85670022 0x5a43fc816b02ca 0xa946e5818a8023 0x4dc099850713a6)) (q (w 0x15360c9870d0fc2 0xdcc55685fd1761 0xa2c5b181330a0e 0xdc118854d14f2) (w 0x1fe40b58165021a 0x1536008815702d2 0x25522b3c5f91dfd 0x3b1c7648c050a8a))) (q (q (w 0x2d444bd86350b92 0x17f435086a30356 0x25bc3b58373084a 0x2d8c3db8b890a0e) (w 0x5ac086803714f2 0xdec17681690ff2 0x19742b341ab8a9a 0x153417f82f90356)) (q (w 0x4cc55f41ab806e 0x5940c9826b0862 0x17bc008815702d2 0x35ba218c10d0356) (w 0x5942a7835f0b22 0x17bc0b487f902d6 0xdc0d58edf021a 0x2754003454d8862)))) (q (q (q (w 0xb845b181c10a0e 0x153e45482a506ea 0x30dc32d85f318d1 0xdd45b185070d42) (w 0x17c42a7835f1cee 0x1fe40b5854d0266 0x17bc008815702d2 0x6ac76f810d0462)) (q (w 0x3b1a008c431006e 0x36c46ca8845155e 0x1aac1ba8b630a0e 0xbb417f82f906f6) (w 0x5a43fc81ab0022 0x29da008c10d006e 0x333428084ff11ba 0x180c5a883750516))) (q (q (w 0x31c42708699072e 0x7540d88655097a 0x3a446068a431e8a 0x5ac18181650326) (w 0x1e0a0d5c76502d2 0x4340d58d750eca 0xdc00883030462 0xd7c6d38d6e821b)) (q (w 0x6ac7ab810c8357 0x443b2823102d6 0x17147794011806e 0x4e409882eb1c5e) (w 0xa646e8833502ae 0x16c620410d86a6 0x10840ad815701e6 0x17ac17483990836)))))) (q (q (q (q (q (w 0x2fc41c086a303aa 0x179c7ae428b8322 0x29dc280442194e6 0xb94717815701e6) (w 0xa2c19e842104f2 0x82c5f887e10a0e 0x8c430187530322 0x5ac0b487f916a2)) (q (w 0x3d5401b8011021a 0x332c1c0428b82d6 0x2754210880d067a 0x9e45a887e10a0e) (w 0x4340b582311762 0x5a43fc80370022 0xa2e0b58f550516 0x1a8431a86711329))) (q (q (w 0x1f843db850712de 0xdec3fc8b5106ea 0x4340b5828b05da 0xa2e0b480370022) (w 0x1f4421e83b115cd 0x10443e987cd0fb6 0x10c64cc873b16c6 0x9e430b86970c59)) (q (w 0xcf41be8e9314e6 0x3914351454d8c0a 0x11942a688fd0aca 0xac41ca85850e62) (w 0x112c47988fb11a2 0x2e7c2aa84310882 0x1dac283850f0a2a 0x10446b587990e76)))) (q (q (q (w 0x25d44cc8b8916c6 0x2a4c1ba86190d12 0x5942f885f300d6 0xdc008810d02d6) (w 0xa2a218c1690ff2 0xdc11884310356 0x17bc1b9428b82d6 0xa2e0b5828b0bf2)) (q (w 0x2f14218c5b90ea5 0x192c7898e791e1e 0x5a414583030af2 0x832008c0370022) (w 0x2a74581428b843a 0x1a841c0841d03ca 0x244c2038dd70aa2 0xd4c4f381ab01ee))) (q (q (w 0x6ec79f860283cb 0x2d3c09c813113f6 0x2cf46e8833500aa 0x3dc1a981e50532) (w 0x5a40b5849f1b32 0xdec57a842083cb 0x2d4428386a1067a 0x6ac07b89130fc2)) (q (w 0xdc00881e502d6 0x1e0424844078462 0xa9400580bf0186 0x10844d582ea8843) (w 0x12e425b8f2f18f2 0x366407b8407097a 0x7940b581ab093e 0x101e11880370022))))) (q (q (q (q (w 0x3cfc4fd808f1c75 0x34fc19e837b05d2 0x11c47a082790c52 0x180c6198f3b08da) (w 0x366407b875316a2 0x5a40b58165093e 0x44203823103ca 0x7960b58f55006e)) (q (w 0x792203cf171b45 0x101a0f2c16b1eae 0x36c2203c35313ce 0x17c420381911e6e) (w 0x17bc1a989e710b2 0xb946308f1a880f 0xdec73e8f388843 0x1086489842105fe))) (q (q (w 0x35bc17286131479 0x37ec21082f906be 0x208a210c4070be6 0x112e5398b990232) (w 0x112c48f8f01076d 0x34fc19e8a9306ea 0xba413c8629033e 0x11b43a98c3305ca)) (q (w 0x3cdc2b08d3e8897 0x11b422582ff06f6 0x108461985f31e76 0x5a40b581650ea6) (w 0x3dc0f284070bde 0x17c411880370022 0x9341ef41e583ca 0xba41728da3052e)))) (q (q (q (w 0x1bc248442181ee 0x2c05f80c3134a 0x366421082a5000a 0x3dc18182e5093e) (w 0x1be0b587650356 0xba403785791e79 0x5a40f283030eca 0x4407b80370462)) (q (w 0xde43a84a28023 0xb3a037c00b17f5 0x8dc1118ec105fe 0x375c4f38c43066a) (w 0xe4431541e586a6 0x3b5c12b87dc8843 0x151429b444b83ea 0x26145b08d868a9b))) (q (q (w 0x1ffc26588448a9f 0x113c5e945679e0a 0xbe42b38d948af3 0xec448e456785da) (w 0x8622c8c4a70312 0x154c18945e78b96 0x172c71082551352 0xc4e12e8ba684ab)) (q (w 0xca432dc15b049d 0x6bc60682e305d2 0xc4c1c08193174e 0x1e12189c2ff0022) (w 0x172c2a2819f082e 0x21dc20bc75b0c6e 0x72c43f88791102 0x211a32ec87d10f6)))))))) (q (q (q (q (q (q (q (w 0x26ec3d989df0cce 0x3b943a5874d0e66 0x1a5e16f83308ccf 0x1a5a355cd97066d) (w 0x1aac0da8d2302ae 0x2540488b948d2f 0x90c6ee8697011a 0xb2c052837f0c02)) (q (w 0x5ac757816902ca 0x2560b487f902ca 0xe64121c2970305 0x56404880690662) (w 0x1a60fe893b011a 0x2461768cad0acd 0x24403480a51d5d 0xb2c04a8d6f0702))) (q (q (w 0x5ac0088ba70626 0x5a43fc81651616 0x2962268eb0812b 0x80c120892913e9) (w 0x2d4409c8a6d15c6 0x9840b28a4506ea 0x445d38381012a 0x2e9c1c08261132a)) (q (w 0x1f6470042418022 0x1a453680a5814a 0x159e1768a450846 0x4bc19b81fd0149) (w 0x25ca052c37516a2 0x2944ba8f290f32 0x2963fc82ed0ace 0x24ec03f80850c75)))) (q (q (q (w 0xbb404881fd1bfe 0x207a048c30105f2 0x24dc43087ff1b6a 0x1fc042818c8acf) (w 0x159c0fe8dff1276 0x108c048850713a6 0x1fe18082f905da 0x1fc4ba874b1055)) (q (w 0xbe417680a502de 0x1fe18087f906fe 0x25ca042c1fd14d9 0x2d8c3cc8eef02de) (w 0x21445983751c56 0x1fe403f89511b2a 0x25412082f90602 0x17fc0088ba70626))) (q (q (w 0x248203fc011174e 0x39843cc850d12e6 0x1fa042c97516c6 0x1fe0088ba70bf6) (w 0x2464c2854f1b25 0x24dc4308c311489 0xcf41a6834f103e 0x29e452240958ff2)) (q (w 0x172c4d94095812a 0x25444a588291d5e 0x5ac3fc809512b2 0x17ec19e816502d2) (w 0xc4c0088ba70bfe 0xbdc6da407f80fe 0x21cc41686370d7e 0x2561a4834b10fa))))) (q (q (q (q (w 0x18dc6a681cb06f2 0x21f444087ed101e 0x17d443f82cb0bea 0x5a43fc816902ca) (w 0x219203fc01100fe 0x24462240a58bea 0x2a5c5108c6a8123 0x2e9c3bd8da90483)) (q (w 0x1e8c40942f78532 0x2d442c3816f0ce6 0x22cc45a88af1156 0x25ec0b788208627) (w 0x1804450434b9716 0x153e4578423887e 0x4417b886506ea 0x5ac7b942f780fe))) (q (q (w 0x20922b3c7f902ca 0xd2c4a2463b82ca 0x5a417b85668697 0x159e78a894485ef) (w 0x36a42fa8dad1761 0x19ce2f787530532 0x1fc17b8011014a 0xb8a03fc2f70be2)) (q (w 0x9e43ac80a597b6 0x172c3078a410efa 0x21e42c386370a8a 0x21fc440887710fa) (w 0xdfc008887b0396 0x2f5432e42f784a2 0x440e580470c1f 0x2e9a32ec07f05ee)))) (q (q (q (w 0x95c3ed46978022 0x2346894257927e 0xa5c1748d91036a 0x366407b82c7008e) (w 0x6bc23046ab893e 0x36ec17282e9051a 0xdec03484608da3 0x1b4417c82ff06fe)) (q (w 0x1ea407b816502d6 0x1a5c03f86ab12ea 0xe341cd8bc880d3 0x24ac2f38eb088c3) (w 0x96412e825114fa 0x36a414c82408bcf 0x1a5c2fd875300d2 0xbdc008860e80d3))) (q (q (w 0x30340ea8d748483 0x3ac471985e685ef 0x97411888a913ca 0x25ac1a545e784b2) (w 0x3dc1228c768697 0x1a42f3807f051e 0xa3e07b82e4848b 0x91603f8241048a)) (q (w 0x110c2f3c6011205 0x98412289510fc6 0x105c45542418482 0xdd445888af115a) (w 0x30c60f856e848b 0x3034152819f05be 0x161c1478261856e 0xcf412287b70eba)))))) (q (q (q (q (q (w 0x120c0cf858c854b 0x9e413f86e305c6 0x1a3c2e885d30a8a 0x251c54a88af0e1e) (w 0x253c42a88e51b7e 0x297c3ae87af054a 0x25d45c487b70f52 0x292122c33d048a)) (q (w 0xdd43db875d04c2 0x25146c388b50a8a 0x2964ab8953129a 0x15b42c5858912f9) (w 0x10340f88f09033e 0x1a4c2d9863f0c7a 0x1ea44bf8ab70d1e 0x38ac70985cb0a8a))) (q (q (w 0x25444a188b31296 0x255442d88eb126a 0xe0419e80a5048a 0x296120807f00d2) (w 0x8640e4804503f5 0x1dfc2b685b10b66 0x1e8415587590ed2 0x84c6e28a650f32)) (q (w 0x161c2e585450db6 0x22b445588a90c6e 0x22d445888af114e 0x1354403404586ea) (w 0x1e6433780910c6e 0xea465841c992ea 0x255c4a68545176a 0xc0403f85870392)))) (q (q (q (w 0x24425e87b70eba 0xbfc32e8231008a 0x294176806905f2 0x114048896b12da) (w 0xbb4034865d0462 0x29417f830105f2 0x122431f897c808b 0xd1c660868f081a)) (q (w 0x20a40b789928393 0x216c2c585890392 0x15142e5893511d6 0x2adc71587a90426) (w 0x109c2f341c99c26 0x2adc2d881c90ad6 0x384c2e5854512fe 0x22cc4a58e2d1b2a))) (q (q (w 0x25544ac89511286 0x29417c82ff008a 0x44432404580d2 0x7261ba8422814b) (w 0x2bba0fdc069014a 0x371c0b2833d1616 0xe0419e868f0c6a 0x1fc2e5821904a2)) (q (w 0x906148828e8433 0x5a449c8eeb1e29 0x161c3db875d12c2 0x13545c542458c32) (w 0x9840b4880284c3 0x208c0b7898c84c3 0x1ea4122821904c2 0x1d4c0fd89750efa))))) (q (q (q (q (w 0xd1435341fb808a 0x29f210cc1f504aa 0x94410c81cb0482 0x8661ba884f0c32) (w 0x18d46e3850d1239 0xe0419e8aef0d1e 0x1dfc55b87a90432 0x384c2e586ad12ea)) (q (w 0x2514455893d06ea 0x1a43a9807f03f6 0x18d46e341fb808a 0x25b40b88d808433) (w 0x254c1b08b8b10f6 0x59441288af06ea 0xc4a0b8c06903f6 0x5c418082ed1dc2))) (q (q (w 0x330464341fb80d2 0x371c2e581651616 0x1e643d4866f0c6a 0x7ec1ba8975063e) (w 0xbb4022875300fe 0x7ee2c381710602 0x200c1ba84d5063d 0xbb403481fb115a)) (q (w 0xc7a0fdc1710602 0x7ec45a83751dd6 0x5c418082ed00d2 0x22ac1ba834a83f7) (w 0x5c4180806903f6 0x11b43008f2083f7 0x345c49042419b8e 0xd1c5398cf104f2)))) (q (q (q (w 0x4647188b74848b 0x21ec12089210a26 0x251c4a98347048a 0x25d43d486ad0d9a) (w 0x18ec1ba8b890e82 0x1fc0b881fb115e 0x5c602280690ea6 0x330434782191b81)) (q (w 0x26520fdc829068e 0x25d43d481fb02de 0x172c459837500fe 0x5c44ac89511296) (w 0x1160348753008a 0x1142fd80690149 0xc8c5f58546808b 0x1a5a034c7051376))) (q (q (w 0x116022807f8bfe 0x21fa0b8cc11074d 0x12f460a41fb8022 0x135404a8d4c8433) (w 0x21f43f683790c6e 0x5a400881cb101e 0x4444040958596 0x2560fd8165012a)) (q (w 0x25402286730149 0x1142fa80450be2 0x3ba42f78858808b 0x2561a98acb1b62) (w 0x60407984070219 0x18cc02a839111ba 0xa646e88753066a 0xd4c34b80950bde))))))) (q (q (q (q (w 0x56449d4095808a 0xbfc6eb81e5046e 0xd4c4f382cf1ade 0x28840ab82e0821b) (w 0x9746ef8db71be6 0x279c086837f04b2 0x3adc38d410d86a6 0x254086804483cb)) (q (w 0x3ba2086c0950bf6 0x30e412481fd1776 0x17ec14c8dd10ea6 0xd4c04a85f5021a) (w 0x7d45cd4045808a 0x11602280a4812b 0x296022816b1b01 0xea4312879b0ae1))) (q (q (w 0x43625b84b9089e 0x11605285f50089 0x1fe02285f100fe 0x373a052c2971bc1) (w 0xe4423041fb8a2e 0x161c0514241872e 0x3bac4b68799100e 0x2444ba84d512d6)) (q (w 0x18bc24a8f3a8123 0x11c43ce829b01e2 0x91607889f68147 0x95609a81631a05) (w 0x233c46581fb1029 0x22dc46088371192 0xa3e4a4826182c6 0x27f4042845306e5)))) (w 0x1fe473087ad0ff2 0x29442cf8b0a810b 0xa4609a816316c6 0xecc1d90381)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(6,1026919682631073931),(8,869295341987151919),(10,657604719695413264),(14,6937391252185562137352696987500616),(15,6288084295701141292350960977764402),(21,68915671629080378624761991),(25,7822338328240803946633),(27,287236849347507369561765331014),(28,128103306305670),(34,9150620994589386866782),(35,14429921343),(36,16175153379),(46,95),(47,16616688715103144019930474951534026758),(48,13651113095330943262770),(49,73148055835457595490033799),(52,68626344792006845190309010120823250970),(53,1974499),(54,505132735110880798464608911496),(55,73148092724462484783751307),(63,1116998822741934174),(66,12656157515223911342925612289862811959753207073409766689325118),(72,343045836833112708384545862004141753614392),(74,38689574254270711356317722),(76,8855225365589321138310),(81,9150679553479170785427),(82,968376736571383955),(83,11289920815357093109783),(87,916177787583101432530488442964),(88,130869245464505973024653331),(90,534855084556336815274632355976),(98,12416393279),(102,134700644655253),(103,73146911988722732079726738),(111,84122774093878),(125,963870386017198219),(132,105565666893958),(134,7505377983709173572520184189345890),(141,122407096840672632358789126),(142,76472970657206052846985384),(143,8633778838071021232156),(150,68915671624569631903293579),(163,118207567044679),(164,1080963977804906559),(165,981886983817895994),(169,121508719665298),(184,571997214891525551191091675330),(186,80273610948643),(190,29922832695026112912244742),(191,873790146729820294),(192,873792345753075846),(193,873796743799586950),(194,124804368777350),(196,12618090910408166268950),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(206,72544183289043224811126926),(213,76473413397076021429518480),(214,8412683683694915371161),(219,75264635363083714307678375),(220,1040437078247301183),(222,819750800968704134),(223,128656686055530),(224,1035923583082487942),(225,105564861489231),(226,1035927981531652230),(228,102266326360127),(229,95663820357678),(230,7302553858654636807934968194465862),(231,34714767393885933500583382057903757640672481845282),(233,7627077366491404415415201427030088),(236,1035923583015133318),(242,1080977170065604742),(252,12618090910408166268998),(253,1427417853996326543445965668892593510412468253),(260,120410684416142),(261,1053944579064430763),(262,1053937981860438154),(263,75264598406562216347639958),(264,1053944579064422538),(266,247614002861602096447494873094),(267,1094493471136465043),(268,118207567044691),(278,1139547611231699154),(283,1067478468093370536),(288,136353871847607),(289,7158178974346951868550),(290,986407080079843475),(294,73147945028910507017592978),(298,623979815139061685968404881547),(299,8855473062466562695215),(301,981870490338172944),(304,41875590804618186347168860440443420735),(305,1085473625686343855),(312,139102919409821),(313,8855301948225745174700),(314,8855504605810728960144),(315,175),(317,11585118260682304167978),(321,93694038682141518159069203),(324,2028384577732141402395546015252498),(325,1053939631262097546),(327,5111766455641868374017092516249663),(328,2810223328227218756502496528888632897744601150),(335,837769598330101906),(336,1089973376620331187),(337,1089971177462849682),(340,1378133375638200343),(344,511805950012342414503419243233543486767170),(345,4237315833064303522959802078134545244209348674),(348,73449401725068866288173190),(351,127006478557201),(353,1035947225669755014),(355,118209782366271),(358,40213568967682161071784614857968451672),(359,1139516821147680944),(366,8486470663288824971407),(377,11437526291494759424041),(379,599232499111769452597506089134),(381,139104597278893),(395,105565599940671),(399,316949224232528776009641082936),(400,1414163272303001642),(402,1414163272302936090),(403,1414162721943142426),(416,109412029912708484048576559),(424,103914385932346),(435,232760536037143348928926007322),(438,73146948904731627220058258),(441,16107815056),(442,516155),(451,2028466290842674116885172300431366),(458,14794739153262386675778),(471,465523393786755840861655188370248951742470),(475,264937908971150434294726705166),(476,995415378108162204),(478,100615448510550),(479,8634062630277010899082),(483,4665484109443757495728421985124487),(484,977398780709625990),(485,1035941177416278150),(486,990912328639307915),(495,869297544769151130),(496,76472970675220451356410024),(499,2028466291749516073564784185065478),(504,9187568539678377894089),(507,76473192009122789901680778),(513,1053955576194228362),(514,1053962173263995018),(522,1139547611231781052),(528,134156727894211),(536,15906685155),(537,66196621656182437750923407),(549,594281947880267333963476230187),(552,2028466291749516060052333485178886),(557,264948790558054204299589271594),(561,282280555275775397087943393298),(562,6937420966373282454330931436748870),(565,626472924476876542457144828104),(570,1089990970954121427),(571,981902380739747986),(572,1089988771796639890),(573,1089990970819895442),(574,1089990970954113170),(578,163354646046384696539016463816118745096239),(584,510089935692546072168654520454),(616,15503720526),(620,8412692696941886718105),(622,15705333967),(627,626472622208523650349258932396),(653,119860593033306),(661,138553297944732),(662,1094495120471548054),(664,563013731203137596),(665,1540278906819895321),(666,599229175598864247485581377675),(667,34760233285634986286137366),(668,12765628834750780792858),(669,316947410622438421332469669935),(675,104575551798932480008347677),(676,118209245298823),(677,9335174031210683621558),(678,284758551601751309691830812694),(679,131953879015482),(680,16242262243),(682,1693423836756484184),(685,124806650757288),(691,2810206976062589030185341642921628961268580414),(700,990912327095394387),(703,76171219020335035855536300),(704,986406528444915883),(711,1035945574924935239),(712,6937153602757642903437406078885910),(713,118207835914375),(714,13282160193960348811304),(715,891425031574052344718489354278),(723,1080992019110232232),(724,9150670557825929183400),(725,1117024664621220008),(733,9335174031210683580598),(737,9187577545776375971992),(746,40379965858552142959091877301313667228),(747,9335151511563212128460),(748,13429788193594314162220),(750,13825998961),(754,1085495067303846033),(756,1135039063399416012),(757,1080994218401956012),(758,1135037413930401964),(781,109417121718520516639801386),(787,9335151511563211866289),(797,131954348261404),(800,38689869393186286190911510),(801,106115087319103),(802,297140974714950986839901093940),(803,13724936101522781667380),(804,13724936103172250435636),(807,1121529913448792245),(812,1121515068766748853),(813,792729753094504599),(815,9298262511619103187123),(816,76171477324293313964662969),(817,1135043461982617780),(819,6957796175476649155420729162715466863817656560736616514776177842894323734),(838,1139531114798727325),(850,76473561164692741804105885),(854,237503102304318),(861,14351864145614343323654),(862,2941243),(863,14315123789751604543522),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,3449143),(868,134706416558269),(869,131951060181131),(870,3547451),(871,2596457946921700691196017059119164),(873,3514641),(874,14499591230488700059682),(875,131953878229050),(876,3416349),(878,1089992620221554834),(879,14499591248083033849922),(880,3187015),(881,38689906390261073732845630),(882,990912328437547147),(883,14647165200672710262850),(886,38689094494803009225408526),(888,3547439),(889,1914089222441812010),(891,3350835),(892,3383607),(893,1139544861982597307),(894,2548015),(897,3547447),(898,3383611),(903,37783396492988639789695036),(904,3039575),(905,80273610948709),(906,1035908187906162790),(907,2028448957264014187361744988487686),(908,1089951383434608754),(909,1080944184179867760),(910,702641815480746012),(911,1116972981198831736),(912,15052993570294320398402),(913,1053922586415644778),(914,851282596369686674),(915,133050571571313),(916,113812406911022),(917,3481935),(918,3514703),(919,3187027),(921,3383639),(923,819750799357239312),(925,3514711),(927,13356005721448725102666),(928,3416411),(930,83572548313112),(931,3514715),(932,41875570507365394138988525701561680024),(936,3514721),(937,15705358563),(939,492728548786953075409384194062),(942,3449191),(943,16174415918),(944,2170475350252355925755882562535503),(946,139104932995265),(947,13318846477486608433158),(948,3383659),(949,3416427),(951,134702725243050),(956,307042983687456028022492430370),(957,1859759),(960,1040449725517127830),(961,16108019905),(963,2353044269853599608671035514503206),(964,287236849716500806075570077743),(971,136355885244595),(975,69519986937908557633470598),(978,136355885326525),(979,1049465171377447046),(981,38690238436155800974721084),(982,68725584363582),(984,38690090862203211029659704),(985,3383667),(986,9335174029561080512725),(987,230906032537662),(988,233105055793214),(989,316947410474810426097557692478),(990,11585118278274758623261),(993,837771247530205330),(999,824256598411174023),(1013,684627416971264024),(1020,136353804386393),(1030,1026919683100868776),(1047,626472924218563573681246240962),(1048,819735405792378934),(1050,837749804301860922),(1052,118210386124938),(1054,190773858123838),(1055,69518621698681124309262435),(1056,927821796849270862),(1060,981864992377716826),(1061,38689574245281106435366974),(1062,9003105606939157668054),(1064,1121528814205739184),(1065,9335142492817742848157),(1067,8486331036855090684078),(1068,8633945524040772264110),(1070,69520060747405050101547142),(1071,9335151511563211866284),(1072,1135006073687965820),(1073,968374534997622918),(1074,102266259095598),(1077,1121523865061171369),(1094,1117010367546597430),(1096,9150422813659686748218),(1099,9150620988537844391975),(1108,837768498281513018),(1131,657604719695413361),(1134,1035943925054292115),(1140,9335174031210079281335),(1142,73450877460088965743984778),(1157,14315123807345938333762),(1163,6789212565475876470904),(1172,873798944500670602),(1188,16107700368),(1197,1094495120471548102),(1198,864786795631353905),(1199,968374537145409671),(1200,196819561537603),(1201,196819561537571),(1202,118761685925959),(1203,131951059927119),(1204,2941231),(1205,1117019161626460249),(1206,1117024659184681049),(1207,3449209),(1208,38690090763122369892958237),(1210,227057741840446),(1211,316949223900415307494430392345),(1212,623984045235502485830055428158),(1213,131956831551590),(1214,2028448957264014187371642338213922),(1215,3481959),(1216,316947410622438425180156444710),(1217,75264635363109006095352008),(1218,38690090808160015501213752),(1219,309521584070648511599563440190),(1220,1058466873409683663),(1221,100617260548153),(1223,968374534997680271),(1224,91277699689437103546294314),(1227,1080983767806247005),(1228,235304079048766),(1229,12886081649),(1230,16107700241),(1231,8855198355534348337206),(1232,11142315338119512449038),(1233,8965991420966902775942),(1234,118209782169742),(1235,837771247731761298),(1238,113809252540462),(1239,139104596893867),(1240,1139547611231568050),(1242,1121530463808848073),(1243,963850593868234838),(1244,9335174027911947329752),(1245,3383643),(1246,38689094629935190389702730),(1247,3416379),(1248,102816753819818),(1249,1134987379708313724),(1250,105562915291270),(1251,986399931710398542),(1252,1139531116141191322),(1253,3481903),(1254,1914089222441615402),(1255,12885540910),(1256,131955221340272),(1258,16980418780),(1259,3449175),(1260,113809789468811),(1261,9335079443522806939842),(1262,2892119),(1263,3416445),(1264,9187573042176412975271),(1265,113811198787734),(1267,16980418748),(1268,1139547611231617208),(1269,869297544769192109),(1270,133606032556210),(1271,1139516821147631770),(1272,842270997189091467),(1273,8117553791813956362419),(1274,120409073827982),(1276,105562915332174),(1277,7932924192900087103622),(1278,102814740168794),(1279,105562915340431),(1280,102816082477195),(1281,14430003350),(1282,105565331505215),(1283,102814606057614),(1284,2580791),(1285,1139547611231699122),(1286,34760011924706101771681818),(1287,1139547611231748312),(1288,16644571265),(1289,136351656714294),(1290,8929260079443331440723),(1291,13208413754460270542886),(1292,11437499272096421175334),(1293,136354877939814),(1294,16309330130),(1295,16644964481),(1297,16711983288),(1298,102816686727315),(1299,842274297670213779),(1300,76473745663672971553079447),(1301,13825605745),(1302,8633918497494601515146),(1303,1116994424628682904),(1304,16107700303),(1305,3449203),(1306,981890280272363582),(1307,1418697662014439474),(1309,128657693171867),(1311,8486484158686758821927),(1313,9187577558973266985127),(1315,623997044361407791257462669479),(1316,102816753819802),(1318,153521491862228812826698629134),(1319,16624574905800796888285198),(1320,623994322949769726584899174462),(1321,16107815104),(1322,12987084357369613451293),(1323,2170465435547780508135207559380998),(1324,113643749955256794804297784),(1325,1693419988129865753),(1326,102814672461875),(1327,3416435),(1328,1121530463204548777),(1329,64986847187276621310918807),(1331,91277847263391892178780174),(1332,1612380482732572742),(1333,35063091988392191936053318),(1334,120409141239978),(1335,1630414672786972770),(1336,7505387898412236316570225952514146),(1337,38689574254271261716135983),(1338,1139543211641364653),(1341,9150639005139001606187),(1343,564559297937638673671957897362),(1345,120409074057386),(1346,120960977617083),(1347,102266258841655),(1348,1080981568514555993),(1349,76473487157030168680571050),(1351,10335928343),(1352,13208332681418425950255),(1353,113262181089338),(1355,9298276039463032750258),(1356,103366643761291),(1357,1139547610761617589),(1358,133055739748507),(1359,995415378779332754),(1360,131951597060120),(1361,76472970792326687528386754),(1362,131955220938830),(1363,105565197271208),(1364,131955221340238),(1365,5132051341127000919071551087108270),(1368,139100838338653),(1369,990912328639144083),(1370,1121529913046393045),(1371,3481963),(1372,7932964743439212265618),(1373,11621966739224950030378),(1374,139104060407989),(1376,9298276039463032791218),(1378,8043483057952845250653),(1379,105564861513871),(1380,1103514963975757970),(1381,1085473625686335657),(1382,109415276571190654321254447),(1383,12886081615),(1384,35063092006408789468790858),(1385,1896078671618916402),(1386,2821362810461798635241289924951682925940785288),(1387,13825999001),(1388,85771571568668),(1389,490066093753129244513101901416082075967560),(1390,13825998865),(1391,13825998992),(1392,131951865495580),(1393,14698438810),(1394,9335151508261589835914),(1396,1103501219409182857),(1397,1058466323049865370),(1398,1139544860908855483),(1400,986393881913475206),(1401,15772155982),(1403,1116998270905163831),(1404,129205501812753),(1405,864793390217551915),(1406,1094495120404332698),(1407,864776898751209531),(1408,9335174003719671251113),(1409,8412710711340798935190),(1410,113813010833543),(1411,972895728220422279),(1412,12886155377),(1413,138553096110173),(1414,118211594494102),(1415,131954281414735),(1416,120410952851598),(1417,1053968769527734371),(1418,113813010628679),(1419,7084401006900703273116),(1420,968389382498336903),(1421,153521189446297461233054695446),(1422,16107700377),(1423,7933050325029493072014),(1424,1116998273120706712),(1425,120410617782426),(1426,13245041498890371907606),(1427,5111783787408652626005325860470984),(1428,113643749955257344492765209),(1429,136904768684149),(1430,7084382990303103352984),(1431,932357836096258187),(1432,113813011087505),(1433,1035929630799093894),(1434,8486326530506415587462),(1435,2028404386284037923462673126735878),(1436,74960522101592658407694488),(1437,102264245985338),(1438,1094477526070509718),(1439,136905573728361),(1440,1094477526070542490),(1441,869297544030929050),(1442,139104059367485),(1443,139104060383445),(1444,118211594363033),(1445,1121530462131003561),(1446,9039899997201130422428),(1448,131953878761530),(1449,16913006721),(1451,133605831188693),(1452,1121530462063894697),(1453,136905573990569),(1454,8154384215269987958920),(1455,1094498968359362743),(1456,37783396492988639521259576),(1457,576512435524665406),(1458,38689094629935189986885658),(1459,990912328303599755),(1460,562999986703908926),(1461,133605831123122),(1462,70730278001252019864174786),(1463,4722780864069048614938),(1464,120409141239986),(1465,11585037196439035723823),(1466,4722789854223926640666),(1467,287236849347507371761057022026),(1468,1094478076094660755),(1469,1099011914909311159),(1470,64986662719836433367130265),(1471,8966176068551893532811),(1472,15052993570294521757762),(1473,12987084355170590228505),(1474,995365892702011454),(1475,1035925232752582790),(1476,228707009282110),(1477,4722929484506019119133),(1478,15772156016),(1480,38690238436163497690366014),(1481,136349106503759),(1483,4706014259679983407852216439144582),(1485,4722789853673566847002),(1486,927821797251956870),(1488,38689094494807957900247062),(1489,316949223531480426020239458329),(1490,118761685926023),(1491,131954348769326),(1492,1035926881885814886),(1493,69521204589670402503540930),(1494,69521167673662057521627225),(1495,118211594469465),(1497,1135041812513890484),(1498,13208413754460270772294),(1499,824256049930616982),(1500,38689094629933541055152150),(1502,1121529913046130869),(1503,8966135536155247419546),(1504,1121530463808970968),(1505,1121502422369616022),(1506,1139547611231781084),(1507,1080992019110232231),(1509,9298276039463033053394),(1510,119860592590865),(1511,986403780672577675),(1512,76171514204269013099806900),(1513,990912328639144093),(1515,1049444828667314345),(1516,1040450275608510671),(1518,118761685827719),(1519,1121530462130938039),(1520,103366643826845),(1521,119861331779735),(1522,133597307232307),(1523,1053937981860438159),(1524,38689094494803559316799526),(1526,981886983818403975),(1527,316941063208429071974319644701),(1529,9187564044322335940742),(1530,1139540462862344379),(1531,1094492920239800467),(1532,4908912642396202648349303235002568),(1533,599229175598796675348692066443),(1534,3357703778868505321498),(1535,1099011912761753775),(1536,75264044968212307621019794),(1537,9150512881256066572303),(1538,13355929156955920621615),(1539,3357703783266551832602),(1540,284758853980834210783664201807),(1541,131956025802831),(1542,8929061902373466046630),(1543,1080994218401956011),(1545,1089990971155439762),(1547,136903694680181),(1548,131956026753114),(1549,9187564022332975931565),(1550,103366642786331),(1552,118211594018951),(1553,16913465473),(1554,118761685926041),(1555,9335079443521531822237),(1556,118761685459027),(1557,1121502422369714342),(1558,8929206035155875692742),(1559,1040450275608486035),(1560,4612208484366902853661),(1561,1139544311555875029),(1562,1080970025589153966),(1564,1139544311555596466),(1565,130305953980587),(1567,1121523865061171383),(1568,7158165463545855164550),(1569,1139516821147566234),(1571,1089975025887764626),(1572,73146911988722182323912850),(1573,8929066404872709161106),(1574,11437787504121840328726),(1575,73449401720555920811966598),(1576,846779546028187787),(1577,8929215044004330725581),(1578,101167351947411),(1579,1094495120403906699),(1580,963883580156223566),(1581,1053958323832209555),(1582,73148646126798443791212718),(1583,70729097265498520244568235),(1585,599233709255209296722970951818),(1586,1666447872617250931),(1588,599233709292125307270466224332),(1589,1094477526137757862),(1590,113261911916561),(1591,972895730502123655),(1592,1121502422705299632),(1593,972895730904776839),(1594,1139544862318362829),(1595,8929061901822569136274),(1597,100065222729782),(1598,111834825621627465345155122),(1599,9187505488733838868674),(1600,134704335896755),(1601,9298280542513911234761),(1603,1116978479696125980),(1604,1139547609687875765),(1605,8929070911221921120426),(1606,1090000867967975594),(1607,842273746773524627),(1608,1612416766616059942),(1609,1117012564556595289),(1610,1121523865061089449),(1611,1121523315305275561),(1612,1121523865061040297),(1613,1103514961828012178),(1615,846779546028163211),(1616,626472924476817990714052501698),(1617,626472924476854018960980017339),(1618,1094478076094898330),(1619,1121529911972421813),(1620,1139544862318100653),(1621,869297544769175725),(1623,8966144560948835467414),(1625,76473745663680668939780273),(1626,111834825837838182355058738),(1627,13208765036330985783399),(1628,76171477324293313964662964),(1629,131955221250102),(1630,1116992773280178230),(1631,1139544861915488429),(1632,114852675792881974466011165),(1633,131953610326070),(1634,1058448728715903115),(1635,120410617757883),(1636,102816485294234),(1639,1103483076057931942),(1640,133605831155925),(1641,1139513521471725722),(1643,6752183951195412414550),(1644,981904030141407378),(1645,70428415467721786926940354),(1646,120960977551507),(1647,1053959970750283865),(1648,1094478076094881962),(1649,1121529913046163637),(1650,106115086819382),(1651,1094503367748239538),(1652,132503365402641),(1653,70729097265498520043225243),(1654,103366643761299),(1655,563001636642553918),(1656,94905289007702009469853725),(1657,1139516820946280621),(1658,968387732895309959),(1659,76472970792326687394119834),(1660,7969961822627082592394),(1661,8412701705241055789210),(1663,15975159617400802197518),(1664,9298023808193931870364),(1666,6899906535768877908119),(1668,73148055835488931839885447),(1669,873796744135131270),(1670,8966135548799832473746),(1671,9187311815255613735056),(1672,114852675792886373519163437),(1673,968376736503939206),(1674,8486470663288824971398),(1675,1094498968963571890),(1676,1094498968963571893),(1677,73450582456316567458594962),(1678,1117012018828214457),(1679,1121514518809747640),(1683,981902926401323098),(1684,968391031765778567),(1685,864793942859825286),(1686,73147133372170714242826386),(1687,788210208400785486),(1688,12886335566),(1689,118207634554904),(1690,58639839069350577686372486),(1691,599232499111764944048062873734),(1692,864791193812328511),(1693,8634067138824709456076),(1694,2089335797133173826439968242941962),(1695,9335151499467107565724),(1696,5132053817913626334644123978662043),(1697,8855274904080005603375),(1698,8080624277618901082254),(1699,113812742193227),(1700,15369437304),(1701,128107534688406),(1703,1878064824006098994),(1704,977386684672082064),(1705,1094502817254269129),(1706,105565330718783),(1707,34759975017706604103704602),(1708,10334953487),(1710,113254932381720),(1711,120406858768467),(1713,13208386729564038815782),(1714,74960522106096258035064984),(1715,131954348834870),(1716,138552290705532),(1717,113260167823388),(1719,869298094457921712),(1720,108202698242195238399959087),(1721,132504037572671),(1722,599232499111769452597506064552),(1723,1080969473349263407),(1724,103916131229846),(1725,69521204589668203077222534),(1726,101167351849095),(1727,12886188145),(1728,16107561104),(1730,75264635363083714307678358),(1733,1099011915244781735),(1734,1121530463808970936),(1735,9298275991629310173273),(1736,7158165463547801387146),(1738,1116991675178483832),(1740,13087727702),(1742,13355924648408021327914),(1743,100615448510488),(1744,1558295504352665629),(1745,76471679376112044857458838),(1746,103366643605651),(1747,1080963428250927248),(1748,76171477315281164759933111),(1749,1139543211641249949),(1751,13651113095330339184727),(1752,9335169527061702738093),(1753,132506990280809),(1755,8412557571359201657000),(1756,8412526040113757872262),(1757,869297544769167533),(1758,1135041812513841332),(1761,1121502422705234089),(1763,1099011914909573335),(1764,1094495120471548039),(1766,68915671624569631903293594),(1768,1094478076094898346),(1769,6936818042713054355603),(1770,1094477526137757831),(1771,9335169527061367193780),(1772,103367622207080622914215958),(1777,69823878640316744065187990),(1778,7121285486749288890539),(1779,9187568552321285021865),(1780,9298280542513306992820),(1781,9298280542513239957673),(1782,75264635322574957832405161),(1783,1121521114201645228),(1784,1067448780742549642),(1786,38688983890914605919617038),(1787,1094495120404078731),(1788,616567892008974100318041473176),(1789,1139543762806513837),(1790,9003105611335123452051),(1792,1026919682631098536),(1794,927840490828922958),(1795,8486430115490425069607),(1796,8006841801074392891543),(1797,40213812364032602537367685725259186310),(1798,287236849716500806075570118703),(1799,1139547611231748280),(1800,1139516821147631786),(1802,1139544311555645621),(1803,8966176069101918019757),(1804,134703060787329),(1805,7158165463547801428106),(1806,16711983320),(1807,623997044361407791257462661287),(1809,138555110088899),(1811,1099011913835569335),(1812,124806113878154),(1813,227057741840443),(1815,8966135553199758000274),(1816,517286689427102108695301729244003095109658),(1818,1121529912375124149),(1819,1753174),(1822,1139547611231649980),(1823,38689869402176441069002778),(1824,576512435524665403),(1825,960671695881713977011655163933),(1827,950361788171845811),(1828,1139544311153205436),(1829,1089998668676251814),(1832,139104060121269),(1833,13651108587333000773682),(1834,626472924476817976968210743453),(1835,1139544311555612853),(1836,316947410622438425180424880170),(1837,103916131229862),(1838,1135026965750415422),(1840,138554572406908),(1841,66497856833793073716871316),(1842,76169411027718040785748122),(1844,108202661326189092844003375),(1845,1135020366265188445),(1846,133050571571279),(1848,9298262516566905512115),(1849,105563317542999),(1852,9187577548526832779416),(1855,76473745663672971553325268),(1856,626470506071704371203474423965),(1857,8892357563211104788625),(1859,927847086018650127),(1860,136352327475287),(1861,6494033116405420875912),(1862,1117012018358452376),(1863,8043708243427744768027),(1866,12765570287405734969370),(1867,1121528813870317752),(1868,73450287285873046319087750),(1869,616566985831122729758635704488),(1870,626466575550026989830371754123),(1871,8080601748622762098766),(1872,16107307087),(1873,85771571290140),(1875,1035941177416278155),(1876,9335147005211651268781),(1877,8634098644228005576842),(1878,131951864963100),(1880,1080962878159519856),(1881,594245071879327059109264850984),(1882,9003105606937009922230),(1884,105563586011227),(1886,1026919682966642856),(1887,108203104088588605979025455),(1890,8633945489401927565418),(1891,38690090862203210962550840),(1893,74962293016044232844312696),(1894,1139535513248047272),(1895,9335169500120178032760),(1896,9335151511563211907253),(1898,16913399937),(1899,8855491099955487432747),(1900,313095671084377735347016511341202330681478),(1902,9335101946125633388713),(1903,1139543209829400749),(1904,1116994972370542650),(1905,871584748658467005222938722396),(1906,871584749913088801013112750172),(1909,1135043455740772441),(1910,76170370118769692293922878),(1915,15369109583),(1917,1135024764043100249),(1918,927840490828922993),(1921,16107815105),(1923,103366643761309),(1924,8929075414271926919334),(1926,626472924476817994559859818664),(1928,601707472532864481774808547466),(1930,174245177351909006016041879818898118295614),(1932,8965959893569615552647),(1933,69521167673662056447795350),(1934,316950433269073898224575283262),(1938,1022435325195247754),(1942,9298212957725321977899),(1943,599232500034174211926862971030),(1946,1040450275608486038),(1947,42041764588987667476736490867946487958),(1949,9150553451042148909206),(1950,76473745663680668939780263),(1957,138548129792113),(1958,119310837670039),(1959,15369109617),(1960,9187564043225643098295),(1962,16108019856),(1963,16108052624),(1965,1035937327380496551),(1968,995414823251198014),(1969,7505387898412236316570225952514151),(1978,963856092365529116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577436 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9646789871195 0xa3c04282911389 0x216512807f0ff2 0xa461fe81370a01) (w 0x141c0b18a511616 0xa9446442ab96c6 0xb8618b82a5918a 0xbb4048807f051d)) (q (w 0x1fe403f82e1010a 0x398428688be810b 0xcf42fd86010cce 0x1fe403f82cb066e) (w 0x4d40af80d1063a 0x1fc4e28203011a 0xff451542f9810a 0xbe446b81390a6a))) (q (q (w 0x14d41fe83728603 0xbe409c83010e36 0x9863fc826085f3 0x93a166c1250599) (w 0x80c19d82df04aa 0xbe212ac08902be 0xdca130c07f04c2 0x4c40af89e30112)) (q (w 0x21413082f981da 0xc066c0808484c3 0xdc204cc08d0131 0x95469a818d031e) (w 0xc040b18eed15c6 0x26413087f902be 0xb3204cc07f010a 0xbe43fc80990272)))) (q (q (q (w 0x58c4094085810a 0x22c45a8809983f6 0x22bc453889d1066 0x2143fc8375116a) (w 0x21603f87f9054a 0x2a5c63582490edd 0xa643bd8bff1b52 0x2efc54b41fb9c46)) (q (w 0x92614c8b7f0ea6 0x95614c879f1679 0x9864e281350491 0x2e45af8f111681) (w 0x954130800b11ba 0x986042807f03f6 0x1fc1ba854f062d 0x2324155899a85f3))) (q (q (w 0x28d447785668557 0xc064ba87990aaa 0xc4e20083fd0c05 0x98417c807f0555) (w 0x2e1427f42ab8ff2 0x64c0e0432388e6 0x25e43308cb905ce 0x1d4c19180b90256)) (q (w 0xa6c239862f0c66 0x232418082ab138a 0x98417c807f0c32 0x34c2042c7f9010a) (w 0x1fc042812b887e 0x1b2a042c07f1192 0x1354147426180fa 0x2cd2147c07f0fe6))))) (q (q (q (q (w 0x1fca155c29701e2 0x1fc15282e789aa 0x172c0e7428f851e 0x25844b187fd1006) (w 0x13344b58eeb12da 0x1d74335866909aa 0x244152877d0f52 0x2cd2048c9750f6e)) (q (w 0xa3c14c81fb01ee 0x26459d41cf810a 0x227441988b11dc2 0xdd445a88af114e) (w 0x17ec17382e08133 0x24603f80990122 0x13fc27e80571389 0xc04283846d0146))) (q (q (w 0x186403f88c916c6 0x73c042809105f2 0x1c6a042c07f05ce 0x212048ca251402) (w 0x323a042c07f163a 0x2660708a271666 0x3ac25b8c651669 0x233c46588bd0c6e)) (q (w 0x335a0e7c4c5097a 0x36a462041fb81d6 0x3ae2147ce23030a 0x22f432082a582c6) (w 0x323a170c0d101ee 0x2714173c2970f3e 0x14d217cc15f00fa 0xc0645f843f138e)))) (q (q (q (w 0x3dc07682e1138a 0x424465894905f2 0x76476c42f980fe 0x27ec1748161011e) (w 0x3ac68984b9008e 0x135445e87f30132 0x1fc17c84bd098a 0x38bc34c85008133)) (q (w 0xcec3a9805916f6 0x4d417ccb7f066a 0x95416380ed138a 0x21403f80990532) (w 0xcdc1ad8e9c8133 0xd2e28786408647 0x93c300825f1df9 0xd5c1ad82df02e6))) (q (q (w 0x23469a833b06ba 0x3c1018a01026a 0xde621f8d2e86c3 0xd74044c08902e5) (w 0x3b4098833502be 0xd861b08379052e 0x2894500816711ad 0x2641b080c501ce)) (q (w 0xc5a04cc08500fe 0x232403f80990392 0xd2c180409980fe 0xbe20e4c8bd1196) (w 0x20540e482f98532 0x3b407b89c502c6 0x11343e580d10212 0x57a0e4c7f309aa)))))) (q (q (q (q (q (w 0x57a180c10900fa 0x10fc45d81090116 0x72622687cb0392 0x54e26c8153021d) (w 0xc8e19181ff1d39 0x21403f8b090391 0xbe600582f88393 0x1f40288cd302e5)) (q (w 0x27241d3436182be 0xa5c0c043798776 0x1c72203c337066a 0x103609a8131024a) (w 0x72420bc07f1191 0x4d4098871a8393 0x22dc1708f148847 0x231422687cb1182))) (q (q (w 0x22ec28386e485c3 0xb8445f843f16c6 0x1fc07b87f90d12 0x2ee2170c099010a) (w 0x1414280844f0a0e 0xb8607382e0884f 0x986170826102bd 0x1774170c08b1335)) (q (w 0x1fc4e280ed02be 0x32dc463426184c2 0x10fc45d85f90872 0x161c46088b71e2a) (w 0x34da221c7b70eba 0x113c74a88bf08da 0x22f43f980eb096e 0x110c25e84c509aa)))) (q (q (q (w 0x231434489990e8e 0x44402b804f0016 0x143c0908814809f 0x337456688c68243) (w 0x22ec09088bf1312 0x2d8c78a843f0a0e 0x30446088b70d12 0x22f2090cb890ed6)) (q (w 0x110e25e84c5096e 0x271405c80c10242 0x231444d81cb009e 0x21404c81c904c2) (w 0xef44fd404f80fe 0x13c20b40858266 0x13c03f812a809f 0x266234862e809f))) (q (q (w 0x1faa090c0f1191d 0xa5c19d412b83f6 0x63c07e831a8393 0x9040958c410316) (w 0x3ae445f40fd893e 0x101a0fdcb630257 0x13c20b424186ba 0x98603f88cc809f)) (q (w 0x2344d2404f809e 0x114e07689e2882f 0x118614d84730c65 0x1d1c5b1821909dd) (w 0xbe412444699332 0xc044ff815e8907 0x232c005834b01a2 0x17cc56e4489917e))))) (q (q (q (q (w 0x20540b184cd8f96 0x122645e84c50912 0x55226cc0e702e5 0xec4480449d893a) (w 0x13c03f84888a9f 0x122c6bd44838906 0xb74244c47b073e 0x105c07b808f04aa)) (q (w 0x105e241800b134a 0x120e45e89711029 0x73e26a81cf0fe5 0x1fc4e280ed05cd) (w 0x159e15580fc85cf 0xb9a2b7c4591ca5 0x143c41042e7882e 0x232c4c088c6882f))) (q (q (w 0x17d41734589918a 0x153c4a042e7809e 0x34dc0688189094e 0x3dc69b454f8be6) (w 0x12262448d148b1b 0x20ca2cfc1611005 0x17760bc817b1736 0x177422883b51189)) (q (w 0x129c25283d109d2 0x1f456f4451917a 0x114406885f302be 0x1edc4b785550a16) (w 0xc5c4cc873b16c6 0x114601e88bd098a 0x2e6c19e84eb0c35 0x13a628381f514e6)))) (q (q (q (w 0x226a228c07f08a1 0x13a446345dd80fe 0x233c07b8b3504f2 0x1dac3d68b630bba) (w 0xb9c18b88651712 0x14f442545dd80fe 0x179e45685f31142 0x3baa307c9f91349)) (q (w 0x212c307461b82c2 0x167c411463d80fe 0x1d1c6d0863d0b3f 0x186c585463d9332) (w 0x167a30dc63d0a1a 0x1d1c6d08d5d1096 0x13a42cf463d9332 0x368430d85f30c7a))) (q (q (w 0x2cd422782790bce 0x2c26a80f70886 0x26643a3804f08a2 0xc5c4328b890ed6) (w 0x11442ee807f05ce 0x13c2fa82e7009e 0x13a62f7804e88a3 0x17cc68a445188a2)) (q (w 0x120a2cfc0f111ba 0x120e0af809702c6 0x22f42f9854f01da 0x114418b89990e76) (w 0x153e03f82e7009e 0x11442a7859f01f9 0x110a2a7c07f009e 0x22f407b84b91e5e))))))) (q (q (q (q (q (q (w 0x1fc2a784bd098a 0x2374319444385ce 0x3b44e2454f8536 0x13c18b85f30906) (w 0xb9e03f82e708a2 0xb9c241c54f01f9 0x1fc221875308a2 0x13c2fa804f0bde)) (q (w 0x110e2fa804e85cf 0xb9c228c07f117d 0x167e2f788c685cf 0x101c02c800b0a69) (w 0x271a2eecae314da 0x316c01b89c50762 0x141c5e98501089e 0xcf461887ab102a))) (q (q (w 0x232c46385450bba 0x327c2034037917a 0xde2fa8036880f 0x1b8c40a85070af1) (w 0x2b3a2bccb8b16c6 0x159c07b860f0602 0xdc2fa807f0556 0x13c46385450af2)) (q (w 0xde03f88cb118a 0xda180c4010a69 0x18dc173804f0bde 0xba201bc07f1196) (w 0x1e2c062897f14d2 0x231c2a2861f0dc6 0xea422785ef118a 0x1fcc07584b9096e)))) (q (q (q (w 0x12f426284d5117a 0x232c4678637006e 0xc0201bc04f00fe 0x1444d243018016) (w 0x28cc0864567866e 0x29c2086c5450eba 0xcc55b8a5f0a32 0x9b404f87390e6a)) (q (w 0x39c2c78173094e 0x1340af88bb01a2 0x14d45fd83fd07f2 0x23142a28ae30016) (w 0xce42988bd1196 0x15e61fb82971389 0x14040ec851d02a5 0x14c1748361066e))) (q (q (w 0x11c4d280f700a2 0x15e400583230066 0x17bc4618ae3118e 0x1dac7b188c68067) (w 0x2e242f785071466 0x23144658b630f6e 0x7660c183f682a7 0xb9c01b803302a5)) (q (w 0xf2a019c07f009e 0x12e42f980b507b6 0x3140b08c2508ce 0x12f43f988bd01d6) (w 0x3ac08687b6806f 0x232c45e87f30b3e 0x135401b84bd118a 0xb9c03f8033098a))))) (q (q (q (q (w 0xce02785f5009e 0x100445e846f1389 0x15142b288c70946 0x13fc280844f0dc6) (w 0x18dc5b1866d0a0e 0x1cec44d8e2b0f32 0x232c46781cf1332 0xc5c46287b71466)) (q (w 0x17d403f82e70066 0x54c1734037809e 0xcc18b804f006e 0x9142c6403780fe) (w 0xdc26288bd097a 0x17d4173803300fe 0x9241474033809e 0x22ec1fe89c4806f))) (q (q (w 0x266439d84a30b1e 0x2d618b88bd098a 0x2d2075c58f1175 0x11cc23680370886) (w 0x1fc27f8501089e 0x389a05ac2e70066 0xdc19a84730f4a 0x3dc25b40378532)) (q (w 0x12f426288bd08da 0xb9c019810d96c6 0xc5c03f80b50a0e 0xcc05a803700fe) (w 0xde02785f505ce 0x17bc1fb8df705f1 0x57a05ac2991682 0x1294068850100a6)))) (q (q (q (w 0x11b44cc873b117a 0x113c03f80b5062e 0x22f426289c509fe 0xdc27f847308da) (w 0x1fc02782e70066 0x54c283810c82a7 0xdc02780b5062e 0x17d403f82e70066)) (q (w 0x145c40a4033809e 0x4dc0424037919e 0x4d407e82cc810b 0xcc098803300fe) (w 0x43607e89b6816b 0x1314019807f026a 0x4e40198131016a 0x17cc24440b58066))) (q (q (w 0x35cc0fd415381ee 0x73e03f80b5009e 0xdd43dd85f31081 0x20d438c8715021a) (w 0x1fc0e781231092 0x2d605a804f0066 0x2d426281531179 0x315205ac07f009e)) (q (w 0x2e405f85f510ba 0x2d601980b5009e 0x1fc05a8af10065 0x2d605a80330266) (w 0x232a042c49f0109 0x231c462889b0682 0x11dc09a80fc82a7 0xa645af8b6b0182)))))) (q (q (q (q (q (w 0x1d4c05a803300fe 0x52c04a8822839f 0x38bc04ac2790246 0x143c0888753138a) (w 0xc5c43288bf16c6 0x3b1a0fdc8bd098a 0x30431886351316 0xc5c0fd80bf0172)) (q (w 0x1fc2fa88bd0ea6 0x73c05a8033009e 0x120c04a8b3483f7 0x1d4c088807f01ee) (w 0x3dc234850f10ca 0xc5c0fd80330222 0x73c05a845100fe 0x18ca04ac04f0bea))) (q (q (w 0x2520e7c0bf0182 0x25603f803315e2 0x7ee227850709f9 0x2d43a981cf0129) (w 0x3672019c4e90066 0x231c04ac8bb0a8a 0x98205ac8cb117e 0x159c2ee42458066)) (q (w 0x98613f8d3c8493 0x375213fc00518ed 0x14684428f9b52 0x18e0028062859b) (w 0x2762173c08f0871 0x80c19d4317826e 0x26632880988683 0xf6e14d84710c65)))) (q (q (q (w 0xfda200c5f90ea5 0x4f429a4443852e 0x113c5d744518016 0xfe427e44698752) (w 0xe441c684b28907 0x11bc02989fa89d3 0x21468a815f0a02 0x39c18d408581ee)) (q (w 0x5fc0c18c4105d6 0x396a29ac18f0316 0x7fc1b88b4d1b16 0xa644768b41066a) (w 0x159609c85f70bfe 0x15440c28f2517ed 0x120e2418d3a8acf 0x344c14c813513e1))) (q (q (w 0x16361fe84508af3 0x85a2f3c48b1a75 0x3ec0af421781de 0x186e74783248c1f) (w 0x18b21e1c3c317b9 0x18c63408b5b165a 0x66c0ca83151445 0x18f6125833a8c6f)) (q (w 0xe4c1c880131a19 0x2de05b80ca8ca3 0x221232ec05d12e9 0x1abc4a9466195ee) (w 0x14e449346678d6a 0x12e2334c94d120a 0x2542335c029004a 0xf2a336c6af0d62))))) (q (q (q (q (w 0x3dc4d284b90cd6 0x19be02e883c8797 0x17408c834706cd 0xdd47b0467387d6) (w 0x1a9e25e8e408d2f 0x13b2355c0f51a15 0x7d45b985b717ca 0x1da44dd870507d6)) (q (w 0x58c3e546af80ba 0x14ac368c4410d97 0xfac1b346db9176 0x14ac0b286da8dcb) (w 0x1740d486ec8a57 0x1bb62d18c948db7 0xa7a0b8ca1d02e1 0x3b5c372470588e2))) (q (q (w 0x1b9602e831d128e 0x260a383c0bb0f85 0x15d4315470d9c3a 0xc2c38247358cfa) (w 0x2f7c340862b0c5a 0x1cd639a84b28e9b 0x138a333c66712b1 0x1dc00a475982da)) (q (w 0x212c2a388228eb7 0x34323bec05d06ea 0x1dfe10b84b701ee 0xdd45c487410ef9) (w 0x2c5c34f477d80ba 0x1df445f47858c2e 0x17c43a9877f089e 0x12e23cdc8bb0a0e)))) (q (q (q (w 0xf2c07b813f1d4e 0xc74508879a827f 0x252c5c188028797 0x1744cc884b0ea2) (w 0x1746498b628f37 0x22fc283879a8f3b 0x113c45d81611422 0xf2c2f887530efe)) (q (w 0x3b921e5c31d06ea 0x1741ba89990ea2 0x113c3be479f9422 0x22ec508879f184a) (w 0x20623cfc8bb1816 0x1e7a3d0c8f51b42 0x3b923cfc3cb0a0e 0x1d4402e87a382c2))) (q (q (w 0x28441ba85071332 0xf2e3cf83cb00ba 0x12dc68680bb0c65 0x10fc2f788248f3f) (w 0x2e243a088bb0a8e 0xdd42838bab089e 0xee23d5c05d1422 0x17bc60543b9873a)) (q (w 0x17dc1dc87ab11ea 0x17bc3d147ab8796 0x284428389990ea2 0x10fc5c647a380ba) (w 0xdd43d147af9176 0x31ba1e5c7ab0796 0x3ab43d047a381f2 0xdd44cc87470a8e)))))))) (q (q (q (q (q (q (q (w 0x15dc25c47ab80ba 0xaf4531457781ee 0x2642ba8d3f0972 0x27a42bb89a71416) (w 0x85c3258b5b0cfa 0x4fc4d3862c8aef 0x192c10b85770ea6 0xf2c18e83b913d2)) (q (w 0x11c43e145778a56 0x352c3a98cdb0c5a 0xc742bb8c270b36 0x192c33e8e1d13d2) (w 0x39422bbc52b0796 0x3dc2dd83150b72 0xee42f7870c8b73 0x23223e1c5f70c96))) (q (q (w 0x6b42dc47d98d72 0x149461383d91a96 0x38744f485770f86 0xf2c325867d16b6) (w 0x4fc14f41ad8a56 0x18b46198d3f06be 0x17c43a9862b08e2 0xee429581ad063a)) (q (w 0x12cc2bd877e827f 0x6b409f8f028797 0x2ffc382862a827f 0x6b21ecc5ff0ea6) (w 0x4fe09f857782ca 0x223c52d81690ff5 0x1d1c3d0877d124a 0xdd44ba89990f32)))) (q (q (q (w 0x1adc48145b980ba 0x16a45eb86168e0b 0x1dfe35b8d948efb 0x16e43be826b04ce) (w 0x1e7c22783b90a0e 0x1e9434a863500d6 0x6b4295813f0ca6 0x3dc79b45b9863a)) (q (w 0x6b42fa85b91596 0x14ac09f87a50ac2 0xf2e1e58baa827f 0x1741ba883d0f41) (w 0x5a43cd879c8b73 0x287c1e5844f0b72 0x4fc18e83750a0e 0x29ea09fc3b9035a))) (q (q (w 0x16e618e83cb8d6e 0x1eaa09fc577027d 0x2eac2278c19143e 0x141c2f783b90bee) (w 0x4fe0d68165027e 0x15d41d3848d0965 0x10543a9841d0b36 0xc2c2ad8ecd197e)) (q (w 0x387433e8b5b0e9a 0x6b409f864b13d2 0x1a9a09fc52b063a 0x17409f85071422) (w 0x15d602e8b62835b 0x15de02e8697027d 0x1df4329826b1d95 0xfac1b3833d1a7e))))) (q (q (q (q (w 0x1c14414894b0232 0x17d42bb86b70b72 0xee429581ad0a0e 0x4fc2498529083a) (w 0x174720457780ba 0x12f42838577143e 0x6b60d68165027e 0x17bc02e8a1f16c5)) (q (w 0x4fc25e83750a0e 0x1adc34b41ad835a 0x17409f81ad124a 0x168c2fa85d4835b) (w 0x11c43c2829f0cf6 0x1d4c505862b056e 0x192c69f831d0be2 0x124c294841d0a56))) (q (q (w 0x186a2bbc13f035a 0x1d543a586cd0d5e 0x1f642a045b983ea 0x16e446345d580ba) (w 0x13b408f87a08c37 0x1d4c315844f0a8e 0x26ec30d88650bfe 0x12f42bb85d50e96)) (q (w 0x124c69f833d063a 0x14ac09f81ad0c96 0x1a208fc05d0a0e 0x16e441180698232) (w 0x15022a3c05d0e96 0x464372454180ba 0x150435c88ff104a 0x28a46c245478a8e)))) (q (q (q (w 0xf642ff83030ea6 0x219432587651da2 0x141c08f87650a8e 0x34fc19e84bd063a) (w 0x6b4295864b0926 0x22fc08fc05d027e 0x151e3b28c0a87b3 0x6b408f88f507b2)) (q (w 0xd94461411f8a56 0x47c1eccc2713ce 0x4fc0d684db0a56 0x205402e8068823f) (w 0x12f42f785d50e96 0x3c0a034c33d0c96 0x22fc034c0690eca 0x47c32584931a7e))) (q (q (w 0x4fc0d685070a56 0x34fc03488f50a8e 0x14ac32584930a0e 0xf6408f813f035a) (w 0x14ac09f81ad09b6 0xe641cd852680d3 0x1a46cc8650823f 0x22ea034c49f063a)) (q (w 0x1a444d413f961e 0x2cf45838254835b 0x149e336866687b3 0x151e61f85a31d35) (w 0x127c07b857919ad 0x1f6c0d487c68aef 0xae662882b88b73 0x2d8c42584bd1851)))))) (q (q (q (q (q (w 0x17445088ad1122 0x186e4d18a2c8bab 0x12dc25c844f0ead 0x3e459e466780ba) (w 0x58c56f466d8376 0x1a9e35989048d2f 0xcca357c1eb0671 0xae44d181290302)) (q (w 0x6cc171412998a2 0xc6215cc2991bde 0x4942c9416d82da 0x152609285488b27) (w 0x2eaa372c5ef0dad 0x389a3a6c48d0926 0x22823aac48d0932 0x6a444a47578dca))) (q (q (w 0x2d6c6fc4785927e 0x1e6e2468499194e 0x22942ff8a870ba9 0x175645986b71106) (w 0x138c00280e31a29 0x1b5a071cbab1a1a 0x113c4258a870bea 0x17543a9874d01c6)) (q (w 0x228445288ad0a0e 0x1a445986b71106 0x5bc3e440e38772 0x1a445080e30882) (w 0x1d9436b40e3835a 0x38c03488a10a56 0x38e0348757035a 0x31322eac05d0f6d)))) (q (q (q (w 0x2c0c319870301a2 0x141c425844f0d5a 0x17c452946d780ba 0x2d8c2278bac8eaf) (w 0x141c463805d1096 0xee445d88bf1422 0x28c46aa47a18eae 0x1e843d5ca050bea)) (q (w 0x12f40b847a18f5e 0x231c425844f16c6 0x22fc2fb805d1176 0x1b5c0b08af682e3) (w 0x22ec4618753118e 0x149428381710f5e 0x221445f8a110a46 0x4a20b8c52b0f42))) (q (q (w 0xd740b88a050a92 0x4a6071852b0f42 0x5c609485f51e05 0xd4c42f86271671) (w 0x4a42f88f028a93 0x9ac13383e08daf 0x3854294841d0efa 0x279c3a9874d0c06)) (q (w 0x1b5c3bec52b06a6 0xee4071812902e2 0x1b5e02e8b6482e3 0x4a40b885ef1e05) (w 0x522094c12902ca 0x2240af4171887e 0x1e860ee8cb28113 0x1c3426f8be30111))))) (q (q (q (q (w 0x1d4c619862b1a82 0x192c07185f50bfe 0x22629581290772 0x20340c5808302e5) (w 0x2f8c1ad815f06c2 0x18ac6a086311a7e 0x1ac3a68a0b19c6 0x18dc1dc864b0be2)) (q (w 0x1ede295812901c6 0x62a3cdc4930f35 0x27c03e87c38106 0x156c707827303c6) (w 0xd843e142738ae6 0x35044068be302be 0x170c1398a0b0c56 0xd6c1ab863702e6))) (q (q (w 0x1edc301864b1a7e 0x107c32580891bfa 0x4a4071879b0a52 0x47469f40898a56) (w 0x38c3a9874d1416 0xee429581290c96 0x9ce2ad8f0c823b 0x1cd42468d3f06b6)) (q (w 0x27a45ad830d023a 0x38c04484df1c3a 0x22629581290c96 0x1f40ac8083189d) (w 0x79c08ec13f16ba 0x383c0f1811c827f 0x17bc3d085c5027e 0xd5c1ad855b0a52)))) (q (q (q (w 0x17dc1dc874d1a7e 0x192c04485bb01c6 0x1cd2044c1290a56 0xee469f870d091a) (w 0x1bec4f3841d18fe 0x38c044876506a6 0x22629581290c96 0x1d4c31881051a95)) (q (w 0x31fc33e859b1caa 0x476325835d13ce 0x156c14a814d0671 0x4742dd85df0b7e) (w 0x309c325852516b2 0x310a08ec35d13ce 0x4741858237029a 0x279c6138e5516b2))) (q (q (w 0x1494291835d1946 0x38c094864b0112 0x2df459040898a56 0x15407e820d1baa) (w 0x2dec3d28ca51ba2 0x38e2fa806b07b6 0x15665280551ba1 0x2240d6866d0aed)) (q (w 0x1e9402a810c81fb 0x1d4c3018b7b12be 0x38c14c849f01fa 0x3452071c089035a) (w 0x3841ed85670af6 0x1400580a308e2 0x1b94051c08901c6 0xb92070c0691142))))))) (q (q (q (q (q (q (w 0xa6407b83d91a3a 0x1d541dc85f70bf6 0x28e04480e10146 0x28c1ae81251949) (w 0x28e295808901c2 0x17445986b700fd 0x38603480890146 0x17c42fa83b90ef9)) (q (w 0x224070807f143e 0xcd40a6805d0146 0x3841a980890532 0x2aaa071c52b0146) (w 0x384410285ef0bee 0x28c07080e30532 0x156a051c0890a56 0x1541ab835b0572))) (q (q (w 0x11c4474866d030a 0xb92070c64b1c4e 0x3aa46f789e917c6 0xa6471380e10ea6) (w 0x1d4a070c64b11d2 0x36142ff8a290bf6 0x22bc35c801110ca 0x3840d683030eca)) (q (w 0x14ac04480a30c96 0x14a2044c05d00d2 0xe6c1cb84e90eb2 0x18ac32588b90732) (w 0x2241c98391023e 0x28e02e84a28113 0x13ba070c05d09e1 0x17427640e380ba)))) (q (q (q (w 0x43602e84a681fb 0x129208ec05d0951 0x174279411f80ba 0x4fe02e842e8253) (w 0x2d820d6c05d0d9d 0x1745d041e780ba 0xc3602e8ba2852b 0x1ab21b0c05d0f61)) (q (w 0x1745c443d980ba 0x107e02e899887b7 0x2dda217c05d0f71 0x1745cd44a380ba) (w 0x119602e8464894b 0x116a0e5c05d0395 0x17400e445b80ba 0x7e02e801e803b))) (q (q (w 0x2602253c05d17dd 0x17437144a980ba 0x13be02e8b9089db 0x1c3a278c05d10c9) (w 0x1741b344f380ba 0x14ae02e8e3086cf 0x39622b3c05d14e5 0x174677457780ba)) (q (w 0x170e02e8be88b37 0x3b8a2e2c05d16e9 0x17471f45df80ba 0x18de02e8f148c63) (w 0xc7a008c05d0021 0x17478e431f80ba 0x164602e85908cdb 0x2612356c05d14a9))))) (q (q (q (q (w 0x1745c546cf80ba 0x1fe02e807e8dc7 0x1622019c05d0065 0x174022458980ba) (w 0x13e02e804e808b 0x26f2213c05d084d 0x17412246e580ba 0x9162d089b880bb)) (q (w 0x1acc4a7876512ad 0x168c435470f8d72 0x196618586588e6b 0x168c1878bd10e69) (w 0x10823aac7650326 0x17841d383938726 0x10864ea8bc50c96 0x18aa3acc73b0219))) (q (q (w 0xec018477d80d6 0xee09c85008063 0x10823cdc1a9149d 0x2d6a210c64b136a) (w 0xd1c5b9464d8c9a 0x233c46388151136 0xd9e08c83668f63 0xb3c1a9830b1915)) (q (w 0x18e01280628f6f 0x1c8626784d30e41 0x1a023dcc2c10629 0x160a3e1c2fd199e) (w 0xf262ce8c970792 0x93a3e4c0f918e5 0x1f86101813d1a0a 0x374a3fecd4b0b4d)))) (q (q (q (w 0x4bc6e647ff852e 0x1446e8d14825f 0x203e09a8cc4900f 0x1292409c65d0f51) (w 0x1c3c4aa481f83ea 0x334340470f8d6e 0x22f46ab84bd021e 0x444084824d0042)) (q (w 0x289c17489f902be 0x31440a83751136 0xd2c45e40cd81ce 0x1f2a087c0d101ee) (w 0x39ca152c441054a 0x1d0c4eb80a302ce 0xec41f582a501fa 0x17e43d742a5959e))) (q (q (w 0x1f3e3e78b349047 0x59c3f984c71aad 0x4444658add0f96 0xf9a413c8bf117a) (w 0x131c5b78bfd087a 0x20dc4608139117e 0x4441ba889b0d52 0x59c3f94017802e)) (q (w 0x22fa00bc01707cf 0x113c713482b8312 0xa5c05c833a905b 0x4ec05e83be8173) (w 0x20f622c82a49067 0x1ffa422c0331199 0x17ec46347ff86b2 0x211e45d8459054a)))))) (q (q (q (q (q (w 0x22fc50288c50c02 0x213e4658a050bfe 0x20ca429c77b0c65 0x213c19d82050c02) (w 0x2ec098800b10a6 0x226c0768a05017a 0x17d4518420586ea 0x5442804833940a)) (q (w 0x1d4c17c8e2f06e2 0x22fa17ccca50532 0x271424f883d08a2 0x208c463820501e6) (w 0x232c1ba889b0f56 0x1f2c15f88c486e3 0x14c4fc807d06e2 0x4245a08205138a))) (q (q (w 0xdd444d87ab01e6 0x2334265810e909f 0x1fcc35485fd0792 0x208c2a888cb01ce) (w 0x114445f833b05be 0x53c40a849f1682 0x213c10289c500b6 0x1eac0798109066e)) (q (w 0x14da087c3751136 0x23142a2814f898e 0x127c22888bf021e 0x1fcc10289c501a2) (w 0x232c41188c701ce 0x42419d82791682 0xdd444d87ab01e6 0x16340a788be821f)))) (q (q (q (w 0x8144e280d1093e 0x2d0446580e70fe6 0x3cc084833b04f2 0x214e3d583751136) (w 0x2d6c56486c916d9 0x217624f88b9097a 0x232411985f510cd 0x25fc21f813f0ae2)) (q (w 0x217408687390e56 0x3ac41e88bf07f2 0x34424f88531176 0xf9419b8205138a) (w 0x232c4628545021e 0x231c07981091682 0xdd444d87ab1046 0x1eac07986a9108a))) (q (q (w 0x8ce2fe8a52821f 0x43e08783f98be2 0x43239cc5f11461 0x1aa426386ad13ba) (w 0x34424f875701d6 0x205446780e70fe6 0x230c0878dcd0646 0x27141ba889b0212)) (q (w 0x1d5e10287ab01e6 0x172c22c850d0359 0x17cc2c688c9117e 0x8a402d83e50eae) (w 0x43c1918db7119e 0xcdc465833d109e 0x1aa44618b410676 0x3cc4e28109093e))))) (q (q (q (q (w 0x1eac41188c7040a 0xbe202dc3751136 0x1a4a087c753177e 0x28cc3d4862514ba) (w 0x16cc286876d0ed2 0xdd444d86a90b96 0x12f431a8b5a835b 0x37640c4861f119a)) (q (w 0x1fcc06889d71466 0x6b4467832301ce 0x151422888bf08b2 0x17f408788cb118a) (w 0x232424f805903fe 0x231c02d81eb0be6 0x230c10289c51046 0x226c3d580f30212))) (q (q (w 0xab4144422986ea 0xa261ba86250c3e 0x130426483b50e2d 0x1e3439d8189023a) (w 0x53a144c4590512 0xfa407182890156 0x22dc41b88c108b6 0x39c3f982cb01a2)) (q (w 0x233c19181c7007a 0x114445f8459035a 0x16cc2e787431186 0x232c2a282290eda) (w 0x271402c81ff021e 0x127c10280f30212 0x16c0f585fd118a 0x208c46385f31192)))) (q (q (q (w 0x116e1ba889b0f56 0x62414084c912f9 0x31c288873b0162 0x187c40a878f0f1a) (w 0x1a74351863506a2 0x173428384eb0512 0x17242e7845b0b6e 0x71c114876d0b66)) (q (w 0x11640d688cf0646 0x232c2288545117e 0x17f446488c5021e 0x20dc46088c30be6) (w 0xb2c068849f116e 0x208c46380e70fe6 0x7fc02c81eb007a 0x42410289c500b6))) (q (q (w 0xdd444d87ab01e6 0xdc439c88c48163 0x271402d80590c32 0x22ec10287ab01e6) (w 0x18d441640c78162 0x23342658b29023e 0xbb46f7896f13ae 0x15f46ce8c6b0eda)) (q (w 0x1aa42728e2f0a86 0x231c07387f301a2 0xa6405888bb03d6 0x7fc06388cb021e) (w 0x4244e2805b00b2 0x8143d5882301e6 0x2c61ba889b093e 0xc8c15c8e89084d))))))))) (q (q (q (q (q (q (q (q (w 0x5445a685650c5a 0x43c05888bf0a02 0x31c4658299194a 0x271402d805903fe) (w 0x1eac07988230212 0x1aa446180d1040a 0x16e24f83751136 0x6cc6bc821f154d)) (q (w 0x2c659e8b41194a 0x1094063c5f718c5 0x6cc64789f917f6 0x230c6f18a49154e) (w 0x4e40af80b1093e 0x43e1ba889b00b6 0xc0028093018d 0x2fec0c140c78272))) (q (q (w 0x177410f833b052e 0x2c408780c7035b 0x4e40af849f1172 0x31e02d83751136) (w 0x1f2a087c1390359 0x20c4fc8c6315f2 0xc00281ad8126 0x57c24f88b9021e)) (q (w 0xdd444d813900b6 0x16c0d6815e821f 0xdd444d81390006 0x27120d6c49f000a) (w 0xc1c172420597f6 0x35e455388450453 0x6b42ee8205052e 0x57c24f86a9021e)))) (q (q (q (w 0xdd444d813900b6 0x91c3e7410f818e 0x43c14c8b3d1682 0x226c09c815f018e) (w 0x2812063c05b06ea 0x4e40af80c70c7a 0x43e02d83751136 0x43c06185fb077d)) (q (w 0x278c0af808d1a72 0x4e402d80c7140a 0x31e45f83751136 0x188a087c5f11189) (w 0x296431c86f50552 0x1aa41ba83870d82 0x25bc0fc83ab07da 0x1d2c3a787330f66))) (q (q (w 0x45406b86e50a82 0x20541a58d570a1e 0x59c0b187f3098a 0x1aa445b88371182) (w 0x23120d6c0c708b2 0x2b3a102c0c7108e 0x131460341ad835a 0x57c0888125102a)) (q (w 0x16c1ba889b0126 0x292418d4289818e 0x323c17281b3018a 0x21140af89f9052e) (w 0x180450282890212 0x1aa433281ad1176 0x116402d83751136 0xfbc00041ad818e))))) (q (q (q (q (w 0x19043728b6f01ae 0x233c100850d118e 0x131c0a082410ffe 0xbf43f98173154e) (w 0xa5c1728229018a 0x24c047808b0142 0x20dc45c815f13f2 0x16c1ba889b116e)) (q (w 0x281435480c708b2 0x17dc4634001884a 0x1fcc26386e507d6 0x31c40a850f0d52) (w 0x17f445d869715ae 0x231a062c0c708b2 0x445d883d1046 0x606288c5018e))) (q (q (w 0x355c15280cd1ce5 0x4944118815118e 0x31446280010222 0x18641ba889b140a) (w 0x209a000c0c708b2 0x31c272849f084a 0x226c09288150c32 0x3160008d3106ea)) (q (w 0x3144f185ff0409 0x6b4466805b0002 0x3160d983c88003 0xa643e781b90161) (w 0xdd444d8a05167a 0x208c3a98e2e8163 0x2c40af81310372 0x127c5028299167a)))) (q (q (q (w 0x226c06384e500b6 0x5c56740cd86ea 0x5e09288150a1e 0x31c00b805b02bd) (w 0x226c69583751136 0x3340e1805b06ea 0x355400bc0011196 0x38bc0dc8400819b)) (q (w 0x4c40668299167a 0x226c06384e5093e 0x232c00b88bb06ea 0x57a063c05b0002) (w 0x22ec06389e30162 0x16c00088cb002e 0x10e42fc8a3a8003 0x22f407b87aa802f))) (q (q (w 0x32844f4405b8002 0x93455c40b19452 0x29414c805b05d2 0x22f41ba889b008e) (w 0x3552023c7ab0002 0x445e8047058e 0x11c163883280b7 0x602d8001117a)) (q (w 0x47a023c4590dad 0x1c4408e405b93ae 0x3362a28760818f 0x72a06bc5f31175) (w 0x121444241418476 0x22dc46288c71196 0x66455341ad9182 0x2a9a0cdc19b032a)))))) (q (q (q (q (q (w 0x2d4c54d869f06b6 0x70e2f987d88373 0x2052102c5a30371 0x2704645422986ce) (w 0x9361838aa68483 0x14e2144c1ad05fa 0x4643b882a58e8e 0x149440a88bb016a)) (q (w 0x70c5a98c7f00d2 0x22fc45c819b1422 0x1a646381f50a0e 0x1d9a05ac1c31175) (w 0x640bb838908ba 0x8d405181cd00f2 0x1bc44eb875d1342 0x7d40a987730eda))) (q (q (w 0x181450886650d52 0x151418e88c10fb2 0x23141d888c71196 0x192c4264019816a) (w 0x2d4c45f8c091196 0x22f405a8a11097a 0x5de02c845082a7 0x1a5463442a9841a)) (q (w 0xc1c4d342b98c96 0x18ac15a80c3154e 0xb1e5088b531416 0x199433f82ed0512) (w 0x17bc2f886051422 0x1f642fa81cb00d6 0x2b92144c89b0d52 0x934645417782ee)))) (q (q (q (w 0x31a434d81771382 0x1f642f782b90bc6 0x5de5a981c31422 0x1cf4381801f1109) (w 0x2dec13c844f0146 0xbb40bb8a0b0c56 0x178c15c867f0512 0x12f40e18b530d52)) (q (w 0x17d403585ef1422 0x17c446288bd0762 0x6e20bbc0b50fb2 0x29b20dcca1114c2) (w 0x17d42f781910552 0x874536424d8fb2 0x31a434c824d154e 0x2d4c54d81b90c96))) (q (q (w 0x1f642f78a110386 0x894144424d82ee 0x6432584150573 0x185c128824d1136) (w 0x136c45e815302ee 0xe741cf83cf07ba 0x1ac50884bd16a6 0x17bc46385f1118a)) (q (w 0x1aa43ec85f50396 0xbec30882888033 0x1f645a989db0d3a 0x31d20bbc8b90336) (w 0x5dc0a98c7f00d2 0x22e40cd8a1116a6 0x231c2f888c500d6 0x1f642fa81cb0bde))))) (q (q (q (q (w 0x2212034c89b0d52 0x1e2430b827910ae 0xe9c46585e11c1a 0x195432586750cf2) (w 0x2d4c44d80690c6a 0x231445c819b1422 0x72c2f788c70be2 0x6435487d90bea)) (q (w 0x1ec1d6871680d3 0x8d411d857103ee 0x1db422a86f10eba 0xfac2d88ad10ee6) (w 0x28b20bbc5450d52 0x22fc4ed8b670272 0x22e40cd88b702ee 0x17c446288c1016a))) (q (q (w 0x17d40e585ef118e 0x2d4c3ec84090d52 0x6a40bd828704a2 0x17d40e585f1118a) (w 0x16c20bbc6a90fb2 0x2adc11d8571085a 0x1e3c3c586f112fe 0x22140d481770c42)) (q (w 0x17d40e580b510ae 0x17c446285450d52 0x9443ec85ef118e 0x276c4f986a282ef) (w 0x16c41f283eb117e 0x9e4310878b156e 0x17842a2861702ee 0x19d433c83a71196)))) (q (q (q (w 0x2d4c31a86550c96 0x2d445c819b1422 0x17bc46385f1118a 0x5de03480190fb2) (w 0x1f6430a86130371 0x2844102861682f7 0x124c2f341b98fb2 0x178463f83a702a6)) (q (w 0x1a40bb817b0372 0x28440e18b530032 0x231403588b90336 0x1f642f788c70be2) (w 0x7d41f582288033 0x149428e889b117e 0x6e41d3833d0a0e 0x19d41ee869f0d3a))) (q (q (w 0x22e40cd8a110c2e 0x72c2f788c7016a 0x2d1c35487d90bea 0x1a65a980190b92) (w 0x2d4c0bd82b90d3d 0x1e1a0a9c7d90c2a 0x5de35481a9050a 0x7d40bb82f71109)) (q (w 0x94435481cb1136 0x5de46288cb0a8a 0x1e3c3788e870471 0x1aa413c8e830c42) (w 0x9440cd87d90386 0x22f426d8aa282f7 0x39a41f288bf089e 0x1d742db8d9d0c3e))))))) (q (q (q (q (q (q (w 0x1ba4375876b14be 0x215c44281a9046a 0x2d445c819b02f6 0x94435485f50396) (w 0x151433c86570c6a 0x1a40a9864b1196 0x28445a980190b92 0x17bc46385f1118a)) (q (w 0x104c3bc417b8fb2 0x1814344862104fa 0x5e446288cb0a8a 0x221435481cb03de) (w 0x7ac5458aa7038e 0x192c33c817702f6 0x17d42f788c70c6a 0x54c32b87d90be2))) (q (q (w 0x284400c85c900d2 0x3a1c11d417996a6 0x9b40bc878f0de2 0x221454581a9154e) (w 0x1aa40e588c50386 0x192c33c817704a2 0x18d45a98a110cae 0x1a400c85c902a6)) (q (w 0x17c42fa85ef118e 0x5de0bd81eb0fb2 0x22f20bcc1c31d0d 0x67c1d882e901ee) (w 0x1cac0bc823b027e 0x18843c7878b0de2 0x5dc42b82791d06 0x232c2a2817b0b5e)))) (q (q (q (w 0x18d432b864b0cf2 0x1724034825102a6 0x231446381cb0032 0x1aa42f885ef0bea) (w 0x66c3ec8a1116a6 0x7d44634019816a 0x1f6419e85ef064a 0x36444240699136)) (q (w 0x15cc3a941538fe6 0x5e627488d482ef 0x347c2b882ed1649 0x23145d581a90a8a) (w 0x72c0e188c70be2 0x34425983a90d52 0x5ee2f78019096e 0x12dc07b88851422))) (q (q (w 0x642fa8179117a 0x5e622c844f0fb2 0x6e65e08cdb0cf9 0x13a444285f502f5) (w 0x5ee00c84b701ee 0x2d4c465864b0ef9 0x113c0bc8a1103df 0x2aec03441798fb2)) (q (w 0x7d421086a31196 0x231c46283a30bc2 0x70c2f785f11a76 0x44427e83e50032) (w 0x7de44d8b5309fe 0x8162f085db1a75 0x2a142fa81f70395 0x9a468741f78d52))))) (q (q (q (q (w 0x100c02c804d045e 0xbc01083e2809b 0x4dc0c680f304fe 0x2a9c02685050266) (w 0x1a6417681ad0dda 0x19f434281cb0cae 0x1aa42f885ef0bea 0x147433286050386)) (q (w 0x276c2d08a0f0a42 0x6445c819b03ee 0x1a1a010c89b16a6 0x645a98e191ca2) (w 0x284401088be809b 0x8a63ec844f02f2 0x29b402c8201077d 0x8be09c850506b6))) (q (q (w 0x33e0058059019d 0x1bb406785ef077d 0x4e4282822f154e 0x283c0e1804d0452) (w 0x66c0fb89db0b42 0x284400c88bf1172 0x2d4c3ec844f02f2 0x7dc4ed85a11372)) (q (w 0x28440cd88b9117e 0x645a9844f02f2 0x6412241798fb2 0x276c0108b531422) (w 0x1f6445c819b03ee 0x141409c8b531422 0x9162f787d88453 0x863ec80211421)))) (q (q (q (w 0x8bc06786ed154d 0x276c2d08a0f0386 0x2d4c00c88b90336 0x8450881f709f2) (w 0x66c4ed85a1009a 0x147412284031172 0x2d4c3ec8a1103ee 0x16844dc82290386)) (q (w 0x645a981f713b6 0x22e40cd8a110fb2 0x18d42a28ad08043 0x17242f8867d118a) (w 0x6450788cb118e 0x2d4c2ed83e51422 0x284400c867c83ef 0x221470681ca8453))) (q (q (w 0x1bb444d85f5118a 0x1a54553803b0be2 0x7dc11486350cae 0x643548a0f1196) (w 0x231c2f185c91422 0x1f643088b530bb6 0x10c13041f782f2 0xc842b685b70156)) (q (w 0x1b344bf8ab700d2 0x7d41c2878f0f16 0x226c0e58a6b0c3e 0xd6c2fa85450426) (w 0x18d44638aa7067a 0x17bc55e86a31196 0x276c23588c518ea 0x16842d18599105e)))))) (q (q (q (q (q (w 0x66c50886a90b0a 0x10e5a988c11172 0x1a635182250c2d 0x2d4a055cb530a3a) (w 0x1a6433e406980d2 0x269407b87ce8453 0xbb40d688dd08f2 0x17bc2fa86850396)) (q (w 0x199430286a90be2 0x2d4c5088019141e 0x8a434f8c81035b 0x20bc1cf8069153a) (w 0x283c45c819b0156 0x226c5a98a110032 0x146454e81ac8157 0x2a9c37682a11136))) (q (q (w 0x13400c8a0f0156 0x6b2114ca1116a6 0x1a8c32a836b024e 0x1bb415082290d3a) (w 0x13444d80ab154e 0x840fb8043141e 0x284400c87d902f2 0x326c51640ab96a6)) (q (w 0x33c2f785f518b6 0x1a401d8aa70dda 0x13400c8a0f0d3a 0x1f640bc80210086) (w 0x4e45088b5303ee 0x1e8c0c1404d8156 0xdb419a86ed0646 0x1a1462d8c5d0d32)))) (q (q (q (w 0x283c2f785f50cfa 0x4e402689db0a32 0x840fb80430156 0x5e43ec801916a6) (w 0x8645c819b1422 0x17bc0d68a2d1135 0x11ec00580c30bea 0x64507848d153a)) (q (w 0x226a021cb531422 0x30c0608c5b035a 0x17d434e865508f6 0x284400c8a0f0bde) (w 0x843ec804316a6 0x1365fc84748087 0x2d4c5e2869d0caa 0x168401080190386))) (q (q (w 0x28443ec80430b32 0x2240358e7e80d3 0x1664034848d009a 0x70c5a980430b42) (w 0x8450887d90032 0x2d4c16389e88087 0x46a026ca110032 0x258c4b081290766)) (q (w 0x1d743a387930ad6 0x2b443b687710c92 0x13446585450b62 0x12341538c891136) (w 0x23143a9847f0caa 0x168c2cc83a7154e 0x2d4c34485850b42 0x199445c819b0fb2))))) (q (q (q (q (w 0x13646383eb1422 0xfac2a28b2b15a1 0x284400c8a0f1196 0x134087806996a6) (w 0x178c2f085db118e 0x1f645a980430b92 0x10e01088bf02f2 0x29aa026c5f10fb1)) (q (w 0x2a9c1d882251b66 0x1a7455e88bd0c6a 0x5e45a9817b0d46 0x23142f788c70a8a) (w 0x284402181ef009a 0x326430b40ab8fb2 0x284400c80ab0b46 0x161433e40ab8fb2))) (q (q (w 0x128c45e8635019a 0x1514055850702f6 0x642f788c707d6 0x13446288bf02f2) (w 0x84508804303de 0x6e445e40ab8fb2 0x1db43ae856b0762 0x2b442d885850c6a)) (q (w 0x231c1f5854500d2 0x231405585c90bb6 0x22fc02181ef009a 0x2d4c50888b90042) (w 0x5e43ec80190386 0x862f788e28033 0x10e00780130029 0x82a026c9b90c2d)))) (q (q (q (w 0x6405a40698552 0x2ae09a83228033 0x72a05ac4590239 0x3cc63b40cd940a) (w 0x28cc2ea40cf800a 0x1cec08e411b8c42 0x49e409868e823b 0x10ba094cd4f07b5)) (q (w 0x14342a04179939a 0x6b6185864e82f7 0x70e33e87b90d09 0x10ba0f7c30b0701) (w 0x17fc10641f7956e 0x8a6668864c8417 0x49e2e586b1024d 0x30c151422f8c6a))) (q (q (w 0x65c32b885e848b 0xd5c3b7869e849b 0x9fe17a836084c3 0xa266c68bb31d2d) (w 0xcd20bcc3eb02f1 0x30423b42a999d6 0x350a15cc48d09ee 0xb1e11d823d0896)) (q (w 0x107a17bcbb51189 0x13a1a5c3b10eb2 0xaf404843718bfe 0xe260da81af1d62) (w 0xe261c4834f1191 0x7f419882d90121 0x57a048c389036a 0x2446db8331048e)))))))) (q (q (q (q (q (q (w 0x108c1c481af125e 0x287c03f4091836a 0x24646480911786 0x3cc38d84230681) (w 0x24416d809101da 0x1141a9852683fb 0x640798370808b 0x11604885ff008a)) (q (w 0x2e40228a991b21 0x1160fe809111ce 0x239c02282031251 0x239c70d40458122) (w 0x6da1a0c1fd0122 0xcc41918a47058a 0x24449782df035e 0x108c5a0804503fa))) (q (q (w 0xd0410185ff0006 0x14dc241892086e3 0x19fc25e8ac90d92 0x89475881e10d0a) (w 0x251c3008545066e 0x17ec1278279051a 0x253c49f837105c6 0x2344888b410bfe)) (q (w 0x24406880f70846 0x2c001804503fa 0x16da022c3410406 0x81c624409183ee) (w 0x5a418c41f7901e 0xd0614284a483fb 0xdc63df82f50fc5 0x2c09d8c5b077d)))) (q (q (q (w 0xeae1ae8f068713 0x2a621d6c35d17c1 0x124c69f43e3840e 0xfbe519862087db) (w 0x32d208dc5450235 0x20fc39144019466 0x3a6a201c5fb0bfe 0x17c44e284099bce)) (q (w 0xa5c0c1843f11ce 0x9e40a744218532 0x23644fe8504829f 0x1c543918545029e) (w 0x108446985fd0bf2 0xe4414c871901a2 0x367c14b8183071e 0x31c312414f877a))) (q (q (w 0xec4663884908b2 0x9e42ff84030e2a 0x60c1c7839101a2 0x1c643008841077a) (w 0x31e0a78299052e 0x23f447d856f11e5 0x39e20a7c8f51202 0x122c34044039ce2)) (q (w 0x1b8a210cdbd08f2 0x131c3df444b898e 0x15d46af811e88b7 0x93a22ec5d513ae) (w 0x2d2235ca7f1bca 0x20ac45e40b58762 0x31a23fc8cb08eb 0x178430b40c781e6))))) (q (q (q (q (w 0x247a0f4c1e915d2 0x197a030c92300c2 0x55224ece71093a 0x19c2708403092e) (w 0x4d407380f706b2 0x168c40685a1018e 0xb6c51182991bd2 0x3a0c04f4497851a)) (q (w 0x39c146815b02e6 0x17d420480e70072 0x288c6f480c70006 0xa6416d828d0512) (w 0x153443844a3892e 0x21f4437887910ee 0x1f6c1a587d2894b 0xd2c50a811e8983))) (q (q (w 0x275c519814f117a 0x5ca264c0010baa 0x39c24b84a300ca 0x203406385f50812) (w 0xa245118de90b46 0x19614c82db051a 0xa242fa840909b1 0xa2616d8299051a)) (q (w 0x19e1ac80670939 0xe4741807d1d15 0xa34406800301ce 0x19434080670512) (w 0xa646f485a3101a 0x4d416d8a23051a 0x642644065818e 0x3d3472585ef150a)))) (q (q (q (w 0xcdc1d58b4d0be6 0x12f43b280f701a2 0xa2603b84c080cf 0x8e414485f3029d) (w 0x17541ec8a330de2 0x17c42ee84a50002 0x19c0f58329040e 0x7a4564825104da)) (q (w 0x1bb400c867f097a 0x2ac3b281910b46 0x17d407b813500ca 0xa5c14c82791446) (w 0xc16f82db01a2 0x11fa032c0c7001e 0x6400085d513ae 0x153449f4067897a))) (q (q (w 0x1ae448889471242 0x9e403380110e1e 0x12f414c806501a2 0x3b54008406781ee) (w 0x11fc144cc4303d3 0x4d4047843900b2 0x19c34287a700ca 0xa640688601094a)) (q (w 0x31c00182db04f2 0x420f440981ee 0xb3c76a44978032 0xf7c48b801103c2) (w 0x1a14204873b092e 0x9e433284a500ce 0x4d416d80d1051a 0x3dc03280c70c02)))))) (q (q (w 0x3b7405540678532 0xb6c61f8a2303d2 0x19b20f4c065018e 0x102600c80010a7a) (w 0x1ed42d28b2f074d 0x3c2048efb0156 0x1e9c66f84bd011e 0x1a14544855d0006)) (q (w 0x7a425e8c17097a 0x19406380e705b6 0x7a603384bd01ee 0x7a43f684c710dd) (w 0x180407380f700ce 0xcf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1572927),(3,1026919682631073927),(6,1026919682631073931),(8,106115154051119),(10,657604719695413264),(11,995409330391179406),(12,1572993),(14,846849518089030855946956030024),(15,767588415002580706571346960434),(16,16174833770),(21,68915671629080378624761991),(24,4056972195766900522854823616430215),(25,9150620989088540393593),(27,138551351279709),(28,128103306305670),(29,120960977551547),(33,107212048482320),(34,1080966727188471920),(35,38689869393186286123597850),(36,16175153379),(38,76473745654669071034810544),(39,9150666050926625734784),(42,1094478076094898315),(45,1896063827473743894),(46,1117019163707097216),(47,16616688715103144019930474951534026758),(48,916148777717326163483845935154),(49,1089990971020664967),(50,9187564019034172579991),(51,5050899416768929834136772755742871),(52,73148646149317538956542123),(53,1974499),(54,505132735110880798464608911496),(55,73148092724462484783751307),(63,136352395354240),(66,69521352181640139468365958),(68,1094496220117393614),(72,4722848421910810181674),(74,896330855206393169521863778346),(76,1139544310817661106),(81,1540279456911474758),(82,968376736571383955),(83,11289920815357093109783),(85,9335079424828693086347),(87,916177787583101432530488442964),(88,5132066197314093011453614564507799),(90,103367400792108542871592982),(91,954879131560116373),(92,842273747041968275),(98,616563963369094326633557729414),(99,9187320822455002652810),(102,105565331505198),(103,1089973376687325319),(107,16174809166),(111,84122774093878),(112,1558296054712582170),(113,1558296054712647706),(117,1035945575865385031),(125,963870386017198219),(126,1558296054712647754),(132,105565666893958),(134,1540279456911376406),(135,16174809190),(141,38689906390266022138986546),(142,1932092074401251350),(143,1540279456911474710),(144,968376736504135827),(147,4612208498113751007292),(148,4722888963653842223154),(149,119859653607517),(150,68915671624569631903293579),(151,68916852234211894783967389),(159,1504245711217672206),(160,11142617080943813640206),(163,118207567044679),(164,1080963977804906559),(165,981886983817895994),(167,7505090787060779112545627602010162),(169,864791194214522903),(182,74960522092585459421347997),(184,1080963977804636223),(186,80273610948643),(187,15705383139),(188,38689611206323248063561770),(189,1585337445967945816),(190,29922832695026112912244742),(191,873790146729820294),(192,873792345753075846),(193,873796743799586950),(194,124804368777350),(196,12618090910408166268950),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(205,1876160),(206,72544183289043224811126926),(213,76473413397076021429518480),(214,1121529913448865973),(219,75264635363083714307678375),(220,616567892931419408538531381442),(222,819750800968704134),(223,128656686055530),(224,1035923583082487942),(225,75264192533143952200892568),(226,1035927981531652230),(228,842273747041992851),(229,11677450286),(230,7302553858654636807934968194465862),(231,133605830647955),(233,7627077366491404415415201427030088),(236,5132029044302060292531397067882630),(242,1080977170065604742),(243,4612231017210124419128),(247,1121502422705283248),(251,73148682898672904771354763),(252,12618090910408166268998),(253,120410079993939),(254,9150454357005060964520),(258,76473450488742895968469198),(260,120410684416142),(261,1053969317941829770),(262,1053937981860438154),(263,75264598406562216347639958),(264,1053944579064422538),(266,247614002861602096447494873094),(267,133605160050835),(268,118207567044691),(276,1121529913046376617),(278,1139547611231699154),(279,9039467608200689729596),(281,16108019904),(283,1067478468093370536),(288,8929070911222122463402),(289,7158178974346951868550),(290,1089987120515678387),(292,599229174639565999459250823302),(294,9335174029561348718773),(298,73450729886136376067539078),(299,8855473062466562695215),(301,981870490338172944),(304,1139540460647653546),(305,1085473625686343855),(312,139102919409821),(313,76473745663674068514472104),(314,8855504605810728960144),(315,175),(317,11585118260682304167978),(319,38690090862199910749888537),(321,93694038682141518159069203),(324,72542670462363949411287087),(325,1053939631262097546),(327,76171477315281164759916679),(328,120960977592459),(330,4722645736836559159318),(335,837769598330101906),(336,1089973376620331187),(337,1089971177462849682),(338,15827788350986566361114),(340,8633923006042299809964),(341,69521167570066619963170950),(344,511805950012342414503419243233543486767170),(345,4237315833064303522959802078134545244209348674),(348,121510397894811),(351,127006478557201),(353,1035947225669755014),(355,6125881982250684735367682497757198),(358,8929206034605582499975),(359,1139516821147680944),(366,8486470663288824971407),(368,113812339548273),(371,113813011087499),(377,11437526291494759424041),(379,108207347222540874022666310),(380,22199165617246654666798821398578661615708828483723),(381,139104597278893),(384,73148683042805687247913099),(390,38690090731581227435180057),(393,8855473103705027756171),(395,120410416005259),(399,38690090848697359949873208),(400,1414163272303001642),(401,76472970648196653763477643),(402,1414163272302936090),(403,1414162721943142426),(416,4722884429266077171738),(421,38689426653311919024750614),(424,103914385932346),(432,4722911482202137542712),(435,27808651491857247890653213),(438,73146948904731627220058258),(440,9150269686871960772624),(441,16107815056),(442,516155),(444,5132014196578408429393584810639514),(451,2028466290842674116885172300431366),(452,8634062628076712738963),(457,16376553667),(458,14794739153262386675778),(469,139100771664029),(470,139100771729565),(471,465523393786755840861655188370248951742470),(475,264937908971150434294726705166),(476,121510666248348),(478,100615448510550),(479,8634062630277010899082),(481,118761685901447),(483,4665484109443757495728421985124487),(484,5050891987919620723782104919621766),(485,9150639005139001679915),(486,990912328639307915),(492,28992077886),(493,27918336062),(495,869297544769151130),(496,76472970675220451356410024),(497,129205234262155),(499,12886089752),(502,76473561097148644541825180),(503,1896079222515712050),(504,9187568539678377894089),(507,76473192009122789901680778),(508,1892544),(512,127248630037924704332562482),(513,5111783781060832648657714348974232),(514,1053962173263995018),(515,58639839069354977142194310),(518,102814740168732),(522,1139547611231781052),(523,1035913683048046683),(527,28723642430),(528,623997044361290687221790572690),(529,1080966725309087856),(531,66196141802131443239542806),(535,28455206974),(536,15906685155),(537,66196621656182437750923407),(545,626468388938756412872705859722),(549,4722929480655983321113),(552,8929210537655118815371),(553,932345739924947091),(557,684626314170916880),(558,66194370797584786511085590),(560,1094498968963309715),(561,282280555275775397087943393298),(562,846853145309220565352855535686),(564,118203473354823),(565,310369756325761761585210019723645360947342),(570,103371201321342812893675542),(571,981902380739747986),(572,1089988771796639890),(573,1089990970819895442),(574,1089990970954113170),(575,103372086783084849256923158),(577,8634067138824709456011),(578,163354646046384696539016463816118745096239),(580,599232500292500697545736077446),(584,510089935692546072168654520454),(587,3506368),(595,38689020838445948128845853),(596,38689869460746876463071270),(614,16174809232),(616,15503720526),(622,15705333967),(627,626472622208523650349258932396),(628,14497276099),(630,4722888963654916128830),(631,4722929496601989447742),(632,12483674158),(633,4612231017210392854588),(653,119860593033306),(661,63145347830456800377835441619514777626),(662,1094495120471548054),(664,563013731203137596),(665,1540278906819895321),(666,74960559017599351705911430),(668,12765628834750780792858),(669,316947410622438421332469669935),(672,193522637176920),(675,616566985831226315848868618414),(676,5132063721736688653471193010454680),(677,9335174031210683621558),(679,8966153571994233585811),(680,16242262243),(682,1693423836756484184),(685,124806650757288),(691,4722848401019082522671),(695,111829881547431942942285874),(698,70374918914110),(699,38689869460746876731506730),(700,8966085996559346000006),(703,76171219020335035855536300),(704,986406528444915883),(708,599233709660938544266187620390),(710,8929210537655454359691),(711,1035945574924935239),(712,846820508149126327687409426454),(713,968376734759108743),(714,13282160193960348811304),(715,891425031574052344718489354278),(717,68725651472446),(719,16174809194),(723,1080992019110232232),(724,9150670557825929183400),(725,1117024664621220008),(732,8486322008206566809616),(733,9335174031210683580598),(737,4722645732437975711782),(738,576493741612023834),(746,28186771518),(747,9335151511563212128460),(748,13429788193594314162220),(750,599229175598801197092744413318),(751,106394622638973023098503260),(754,1085495067303846033),(756,1135039063399416012),(757,1080994218401956012),(758,1135037413930401964),(775,7896026203352466571403),(781,601709588411321238805166506118),(787,9335151511563211866289),(792,4722884429816101527578),(795,21270163250965454835942612282177503294),(797,131954348261404),(801,106115087319103),(802,297140974714950986839901093940),(803,13724936101522781667380),(804,13724936103172250435636),(808,133603750527158),(812,1121515068766822581),(813,792729753094504599),(814,27717009470),(816,1116998272919207993),(817,1135043461982617780),(819,534855082268526168386226962446),(820,856730678146176996341057290266),(821,118761685377159),(822,38690238436166247341850686),(823,23287824446),(825,309517351981630540618521722909),(838,1139531114798727325),(850,76473561164692741804105885),(851,138552290582606),(853,968380584526274698),(854,1585337445967921181),(855,846779546229489707),(861,14351864145614343323654),(862,2941243),(863,14315123789751604543522),(865,15089733908562725388294),(866,15089887040847405711394),(867,3449143),(868,134706416558269),(869,12886188048),(870,3547451),(871,4722911475605067776056),(872,12886188111),(873,3514641),(874,14499591230488700059682),(875,4722780864068645797914),(876,3416349),(877,38689426536200734379425806),(878,1089992620221554834),(879,14499591248083033849922),(880,3187015),(881,576529477686247453),(883,14647165200672710262850),(886,1121528812863414441),(888,3547439),(889,1914089222441812010),(891,3350835),(892,3383607),(893,1139544861982597307),(894,2548015),(897,3547447),(898,136353267327054),(899,102266997989527),(902,9187577558973267247304),(905,80273610948709),(906,1035908187906162790),(907,2028448957264014187361744988487686),(909,1080944184179867760),(910,702641815480746012),(911,1116972981198831736),(912,15052993573043099418649),(913,1053922586415644778),(914,851282596369686674),(915,133050571571313),(916,113812406911022),(917,3481935),(918,3514703),(919,3187027),(921,3383639),(922,1121528812863496361),(923,819750799357239312),(925,3514711),(927,13356005721448725102666),(928,3416411),(930,83572548313112),(931,3514715),(932,41875570507365394138988525701561680024),(934,69521389057112788866498754),(936,3514721),(937,15705358563),(938,1121529364297031849),(940,1932092624492609558),(941,44131105699797614385815567),(942,3449191),(943,16174415918),(946,139104932995265),(949,3416427),(956,307042983687456028022492430370),(957,1859759),(959,1116991675178483841),(960,1040449725517127830),(961,16108019905),(962,8855473083357954695207),(971,136355885244595),(973,31131869222130632009891854),(974,74961444281140664475533374),(975,73450582442805770187129014),(976,76473745663680668939722921),(977,972895730502393991),(978,136355885326525),(979,1049465171377447046),(982,68725584363582),(983,15772270784),(984,777502515631795554164232568879),(986,9335174029561080512725),(987,626472924439766858985140256938),(989,316947410474810426097557692478),(990,11585118278274758623261),(993,1121515066753458342),(996,972895730905047175),(1008,542274261241364605049249054859),(1013,684627416971264024),(1020,136353804386393),(1022,8855486620552029077654),(1027,69521167655635012883234963),(1030,1026919683100868776),(1031,129205167079563),(1039,4722848400468722704410),(1047,626472924218563573681246240962),(1048,819735405792378934),(1050,837749804301860922),(1052,118210386124938),(1056,927821796849270862),(1058,9150620994039631102080),(1060,981864992377716826),(1061,38689574245281106435366974),(1064,1121528814205739184),(1067,8486331036855090684078),(1068,8633945524040772264110),(1071,9335151511563211866284),(1072,1135006073687965820),(1073,968374534997622918),(1094,1117010367546597430),(1099,9150620988537844391975),(1108,837768498281513018),(1134,1035943925054292115),(1140,9335174031210079281335),(1157,14315123807345938333762),(1163,6789212565475876470904),(1188,16107700368),(1197,1094495120471548102),(1198,864786795631353905),(1202,118761685925959),(1203,131951059927119),(1204,2941231),(1205,1117019161626460249),(1206,1117024659184681049),(1207,3449209),(1211,316949223900415307494430392345),(1213,131956831551590),(1215,3481959),(1223,968374534997680271),(1224,91277699689437103546294314),(1227,1080983767806247005),(1229,12886081649),(1230,16107700241),(1231,8855198355534348337206),(1232,11142315338119512449038),(1233,8965991420966902775942),(1234,118209782169742),(1235,837771247731761298),(1238,113809252540462),(1239,139104596893867),(1240,1139547611231568050),(1243,963850593868234838),(1247,3416379),(1248,102816753819818),(1249,1134987379708313724),(1250,105562915291270),(1252,1139531116141191322),(1253,3481903),(1255,12885540910),(1256,131955221340272),(1259,3449175),(1260,113809789468811),(1261,9335079443522806939842),(1263,3416445),(1264,9187573042176412975271),(1265,113811198787734),(1267,16980418748),(1268,1139547611231617208),(1269,869297544769192109),(1270,133606032556210),(1271,1139516821147631770),(1274,120409073827982),(1276,105562915332174),(1278,102814740168794),(1281,14430003350),(1283,102814606057614),(1284,2580791),(1285,1139547611231699122),(1286,34760011924706101771681818),(1287,1139547611231748312),(1289,136351656714294),(1290,8929260079443331440723),(1291,13208413754460270542886),(1292,11437499272096421175334),(1293,136354877939814),(1295,16644964481),(1297,16711983288),(1302,8633918497494601515146),(1303,1116994424628682904),(1305,3449203),(1307,1418697662014439474),(1311,8486484158686758821927),(1313,9187577558973266985127),(1316,102816753819802),(1318,153521491862228812826698629134),(1321,16107815104),(1323,2170465435547780508135207559380998),(1325,1693419988129865753),(1327,3416435),(1331,91277847263391892178780174),(1334,120409141239978),(1335,1630414672786972770),(1338,1139543211641364653),(1343,564559297937638673671957897362),(1345,120409074057386),(1346,120960977617083),(1348,1080981568514555993),(1349,76473487157030168680571050),(1351,10335928343),(1352,13208332681418425950255),(1353,113262181089338),(1355,9298276039463032750258),(1358,133055739748507),(1359,995415378779332754),(1360,131951597060120),(1362,131955220938830),(1363,105565197271208),(1364,131955221340238),(1368,139100838338653),(1369,990912328639144083),(1370,1121529913046393045),(1371,3481963),(1376,9298276039463032791218),(1378,8043483057952845250653),(1379,105564861513871),(1383,12886081615),(1385,1896078671618916402),(1386,2821362810461798635241289924951682925940785288),(1388,85771571568668),(1389,490066093753129244513101901416082075967560),(1390,13825998865),(1391,13825998992),(1392,131951865495580),(1393,14698438810),(1397,1058466323049865370),(1398,1139544860908855483),(1401,15772155982),(1405,864793390217551915),(1406,1094495120404332698),(1407,864776898751209531),(1408,9335174003719671251113),(1409,8412710711340798935190),(1410,113813010833543),(1413,138553096110173),(1414,118211594494102),(1416,120410952851598),(1417,1053968769527734371),(1418,113813010628679),(1420,968389382498336903),(1421,153521189446297461233054695446),(1422,16107700377),(1423,7933050325029493072014),(1424,1116998273120706712),(1425,120410617782426),(1427,5111783787408652626005325860470984),(1432,113813011087505),(1433,1035929630799093894),(1434,8486326530506415587462),(1435,2028404386284037923462673126735878),(1437,102264245985338),(1438,1094477526070509718),(1439,136905573728361),(1440,1094477526070542490),(1441,869297544030929050),(1442,139104059367485),(1444,118211594363033),(1445,1121530462131003561),(1448,131953878761530),(1451,133605831188693),(1452,1121530462063894697),(1453,136905573990569),(1455,1094498968359362743),(1460,562999986703908926),(1461,133605831123122),(1464,120409141239986),(1465,11585037196439035723823),(1468,1094478076094660755),(1470,64986662719836433367130265),(1472,15052993570294521757762),(1475,1035925232752582790),(1481,136349106503759),(1483,4706014259679983407852216439144582),(1486,927821797251956870),(1490,118761685926023),(1491,131954348769326),(1492,1035926881885814886),(1493,69521204589670402503540930),(1499,824256049930616982),(1502,1121529913046130869),(1506,1139547611231781084),(1507,1080992019110232231),(1509,9298276039463033053394),(1510,119860592590865),(1511,986403780672577675),(1516,1040450275608510671),(1521,119861331779735),(1523,1053937981860438159),(1526,981886983818403975),(1529,9187564044322335940742),(1530,1139540462862344379),(1533,599229175598796675348692066443),(1535,1099011912761753775),(1536,75264044968212307621019794),(1537,9150512881256066572303),(1538,13355929156955920621615),(1542,8929061902373466046630),(1543,1080994218401956011),(1545,1089990971155439762),(1548,131956026753114),(1549,9187564022332975931565),(1550,103366642786331),(1552,118211594018951),(1553,16913465473),(1555,9335079443521531822237),(1557,1121502422369714342),(1558,8929206035155875692742),(1559,1040450275608486035),(1561,1139544311555875029),(1562,1080970025589153966),(1564,1139544311555596466),(1565,130305953980587),(1568,7158165463545855164550),(1569,1139516821147566234),(1571,1089975025887764626),(1573,8929066404872709161106),(1577,8929215044004330725581),(1579,1094495120403906699),(1580,963883580156223566),(1581,1053958323832209555),(1582,73148646126798443791212718),(1583,70729097265498520244568235),(1585,599233709255209296722970951818),(1590,113261911916561),(1592,1121502422705299632),(1594,1139544862318362829),(1595,8929061901822569136274),(1597,100065222729782),(1598,111834825621627465345155122),(1599,9187505488733838868674),(1600,134704335896755),(1601,9298280542513911234761),(1603,1116978479696125980),(1604,1139547609687875765),(1605,8929070911221921120426),(1606,1090000867967975594),(1607,842273746773524627),(1608,1612416766616059942),(1609,1117012564556595289),(1610,1121523865061089449),(1613,1103514961828012178),(1616,626472924476817990714052501698),(1618,1094478076094898330),(1620,1139544862318100653),(1621,869297544769175725),(1623,8966144560948835467414),(1625,76473745663680668939780273),(1629,131955221250102),(1630,1116992773280178230),(1631,1139544861915488429),(1632,114852675792881974466011165),(1633,131953610326070),(1635,120410617757883),(1636,102816485294234),(1640,133605831155925),(1643,6752183951195412414550),(1644,981904030141407378),(1647,1053959970750283865),(1648,1094478076094881962),(1649,1121529913046163637),(1650,106115086819382),(1651,1094503367748239538),(1652,132503365402641),(1654,103366643761299),(1656,94905289007702009469853725),(1657,1139516820946280621),(1658,968387732895309959),(1659,76472970792326687394119834),(1660,7969961822627082592394),(1661,8412701705241055789210),(1663,15975159617400802197518),(1664,9298023808193931870364),(1666,6899906535768877908119),(1669,873796744135131270),(1670,8966135548799832473746),(1672,114852675792886373519163437),(1674,8486470663288824971398),(1675,1094498968963571890),(1676,1094498968963571893),(1677,73450582456316567458594962),(1683,981902926401323098),(1684,968391031765778567),(1686,73147133372170714242826386),(1689,118207634554904),(1693,8634067138824709456076),(1695,9335151499467107565724),(1698,8080624277618901082254),(1699,113812742193227),(1700,15369437304),(1701,128107534688406),(1704,977386684672082064),(1705,1094502817254269129),(1708,10334953487),(1713,13208386729564038815782),(1714,74960522106096258035064984),(1715,131954348834870),(1716,138552290705532),(1717,113260167823388),(1719,869298094457921712),(1720,108202698242195238399959087),(1722,599232499111769452597506064552),(1723,1080969473349263407),(1726,101167351849095),(1727,12886188145),(1728,16107561104),(1730,75264635363083714307678358),(1733,1099011915244781735),(1734,1121530463808970936),(1735,9298275991629310173273),(1742,13355924648408021327914),(1744,1558295504352665629),(1745,76471679376112044857458838),(1746,103366643605651),(1747,1080963428250927248),(1749,1139543211641249949),(1751,13651113095330339184727),(1752,9335169527061702738093),(1755,8412557571359201657000),(1756,8412526040113757872262),(1757,869297544769167533),(1758,1135041812513841332),(1761,1121502422705234089),(1763,1099011914909573335),(1764,1094495120471548039),(1768,1094478076094898346),(1771,9335169527061367193780),(1777,69823878640316744065187990),(1779,9187568552321285021865),(1780,9298280542513306992820),(1781,9298280542513239957673),(1782,75264635322574957832405161),(1784,1067448780742549642),(1786,38688983890914605919617038),(1787,1094495120404078731),(1789,1139543762806513837),(1790,9003105611335123452051),(1792,1026919682631098536),(1794,927840490828922958),(1795,8486430115490425069607),(1796,8006841801074392891543),(1797,40213812364032602537367685725259186310),(1799,1139547611231748280),(1800,1139516821147631786),(1803,8966176069101918019757),(1806,16711983320),(1807,623997044361407791257462661287),(1812,124806113878154),(1815,8966135553199758000274),(1818,1121529912375124149),(1819,1753174),(1822,1139547611231649980),(1825,960671695881713977011655163933),(1827,950361788171845811),(1828,1139544311153205436),(1832,139104060121269),(1835,1139544311555612853),(1837,103916131229862),(1838,1135026965750415422),(1841,66497856833793073716871316),(1842,76169411027718040785748122),(1844,108202661326189092844003375),(1845,1135020366265188445),(1846,133050571571279),(1849,105563317542999),(1855,76473745663672971553325268),(1856,626470506071704371203474423965),(1857,8892357563211104788625),(1859,927847086018650127),(1860,136352327475287),(1862,1117012018358452376),(1867,1121528813870317752),(1868,73450287285873046319087750),(1871,8080601748622762098766),(1872,16107307087),(1873,85771571290140),(1877,8634098644228005576842),(1880,1080962878159519856),(1881,594245071879327059109264850984),(1882,9003105606937009922230),(1886,1026919682966642856),(1887,108203104088588605979025455),(1890,8633945489401927565418),(1895,9335169500120178032760),(1896,9335151511563211907253),(1898,16913399937),(1899,8855491099955487432747),(1903,1139543209829400749),(1904,1116994972370542650),(1915,15369109583),(1917,1135024764043100249),(1921,16107815105),(1924,8929075414271926919334),(1932,8965959893569615552647),(1933,69521167673662056447795350),(1942,9298212957725321977899),(1946,1040450275608486038),(1949,9150553451042148909206),(1950,76473745663680668939780263),(1957,138548129792113),(1959,15369109617),(1960,9187564043225643098295),(1962,16108019856),(1963,16108052624),(1965,1035937327380496551),(1978,963856092365529116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577436 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a0f4c759092d 0xf7c40640678bfa 0x31c09a82db051a 0x56c23586028813) (w 0xb7c16d828d052e 0x10240628065001e 0xa642a880c70006 0x10fc54440c581ee)) (q (w 0x42ba440998b2 0x4b42048b0b0032 0xf24055880d03fe 0x39c07b80030c06) (w 0x19403380c50aa2 0xa6414682df018e 0x37a41d58172825b 0x89440681e104be))) (q (q (w 0x234127840704bf 0xa64062812d0406 0xc16f82db051a 0x31c09a80e7001e) (w 0x1384341406780ce 0xe842b083a50aba 0x39c07b82db00ce 0x188c22c806080cf)) (q (w 0x2362c888f480c3 0x1cec5198c7d08fd 0x22fc22c84970baa 0x644658001117a) (w 0x4b41448ba6825b 0x9e403382070bf6 0x19416d80d10532 0x19e063813501ee)))) (q (q (q (w 0xc0416d8a230189 0xa6407b858d026a 0x2a12062c0c700ce 0xf2405584210806) (w 0xa3414b8a230626 0x19400182df05b6 0x4d4180855101ce 0xa6407b858d08a2)) (q (w 0x1f82032c0c700ce 0x314511806504be 0x19c2ee832917f6 0xa6407b80e7026a) (w 0xc16d828d052e 0x123c23d4065818e 0x37a2033cc130d02 0x387a062c3070b46))) (q (q (w 0xc1c06282e91bc6 0x1941468299101a 0x1c143b286a6818b 0x75c5248e00818f) (w 0x80e2f888e6825b 0x81e26380d90219 0x93e2fa8aa90001 0x17cc0a4425f8c02)) (q (w 0x5ac3e2844d0293 0xddc43680010596 0x16417c425f84be 0x21b439480008513) (w 0x4354801085f3 0x467281488603 0x97c17c83011116 0x97e2f98d668293))))) (q (q (q (q (w 0x522180c6010291 0xb0a0a4c301049e 0x6bc6db424f895e 0xc0617482e51b76) (w 0x3d6c5fa8d7d002d 0xf7c0ea8227170e 0x241409388fc8627 0xcf42fd860111fe)) (q (w 0x245c12c8cf30702 0x36140d786350576 0x19940a482e905ca 0x196a093c07f0606) (w 0x8bc0db42df85be 0x17ec47e82df1856 0xe04482833d043e 0xc0c0a4825919e6))) (q (q (w 0x8be47f812700fe 0x23cc3fb844b1031 0x241407b80e702ca 0x6bc0db8e050cae) (w 0x49c03f83030292 0x17fc2d341b7845e 0x1f0c15d867f07ba 0xc0c511825d14fe)) (q (w 0x1fc61580bb11a6 0xdbc0b78aa484b3 0x113c02d85d482df 0x192c47984bd0c56) (w 0x1d4c0b780b113d2 0xe0472d8f090bf6 0x8bc0db82590bfe 0xc0c511814911a6)))) (q (q (q (w 0x180409380d100fe 0x49e00881ca80b7 0x49a0b7c64b0c4d 0x138202dc14900b6) (w 0x17e43a980b10452 0x16743258393032a 0x383c4f4810707ba 0x6de35c805a832b)) (q (w 0x64c17481951819 0xf941b3419585fe 0xf5c49089970872 0x3104705815b0522) (w 0x3b441288e7115e 0x9e451b8b7282b7 0x253c2a2815b05ca 0xd9431a86990caa))) (q (q (w 0x3cf464a8ed7067a 0x267c0e583811486 0x6c40ea81b303b6 0x17e44a38195035e) (w 0x5240db88ff115e 0x16a0adc2ff0596 0x16c50f815b1daa 0x65650f805a82b7)) (q (w 0x35d41b18cb318e1 0x17f476a81ab1d62 0x5ac02d88ff0c02 0x1ae40ca830302b6) (w 0x195c768405b80b6 0x56e1818cf31c0a 0x16a0cacc2300fd 0x31c00841ab8be6)))))) (q (q (q (q (q (w 0x16c0a481cb0356 0x56a02dc05b0bea 0x180435c807f1b86 0x16c1a980450bf6) (w 0x6ae0a4812702b7 0x19417483131b45 0x1ae447f85fd10ae 0x6ac50f830318e2)) (q (w 0x56e02d835302b6 0x56c76a8149024d 0x8fc0ab8330824f 0x6d46dc834d1ade) (w 0xc0406282e3035e 0xc0c51181271b76 0x49e02d815b032a 0x30ac0adc06505d1))) (q (q (w 0x31c22e41958606 0x2f8c2568e9f11e6 0x5242f9806b16be 0x31417280d10056) (w 0x278425e8a230eca 0x16c0938c1b032a 0x98c42c41ab8606 0x379c6dc834d0bde)) (q (w 0x65460d802b0356 0x49c02d83031446 0x49c2f980c680b7 0x35c02dc05b00fe) (w 0x11c407884ba824f 0xb459e41958782 0x9c78c41ab805e 0x2e410f8da4835f)))) (q (q (q (w 0x4b42ad89ec836f 0x75c14c8b41043e 0xe445af41db857a 0x3694114c181030a) (w 0x38a45af422f9ba2 0x2c05c80bd036e 0xbac0ed8ca48173 0x9520dbc29905ca)) (q (w 0x6dc0e7877b0afa 0xa6400280b905d6 0x15f457987528173 0x76e14c82eb00b6) (w 0x38bc27d85c70339 0x8ac14786790972 0x6dc05c832d06b6 0x6ec0d781ab16be))) (q (q (w 0x18b41608561000e 0xa6417582e503ae 0x2d7c6a28e2e833b 0x8fe0d781ab0532) (w 0x1f2433c8b7d0635 0x374470b8603047e 0x2e40dd8007033a 0x158417581d7036e)) (q (w 0xa64172862d0582 0x5fe09a817e833b 0x2e4093805b033a 0x2d7c1c882eb036e) (w 0x5fa093c29903b6 0x2d7c1c88127036a 0xa6417581b703b6 0x3dc74c41278172))))) (q (q (q (q (w 0x399409a813901e6 0x16c0cb835b06b2 0x7020bfc0b90532 0x396c1c98bff1b16) (w 0xa220dac193058a 0x6ee5a08299101e 0x8a20ebc05b09a1 0x3a620ddcb410376)) (q (w 0x75c0dd81350272 0x16c07980f7036a 0x49c0bf80b90532 0x154079822e8173) (w 0x22fa05cc1270172 0x231445e88cb0ade 0x46c4654127918e 0x46e00c88c7118a))) (q (q (w 0x2a2a0bfc51d18a5 0x303c2f581b5832e 0x75e26285408377 0x57a0adc15b05c5) (w 0x119c67b41db8126 0x31fc3d1422f873e 0xc1c0ad423f874e 0x36940af42558362)) (q (w 0x8de2af823684b3 0x35a12ec2f90395 0x31c00c42638eca 0xa2635986ac818f) (w 0x2642147c0050555 0x1acc0bd42ab86ee 0xb162748cf882f7 0xeda16fc4410291)))) (q (q (q (w 0x1adc01942e386ea 0xbe61e684828067 0x19ca17fc0030af1 0x2c22143018a26) (w 0x8be1d2822e8627 0x1622196c4e91755 0xe341bc43318002 0xd9e7a8854686cb)) (q (w 0x21121b7c39f0e99 0x30c25b43758032 0x6ee0dd85e886f3 0x1b8a1d0c6b10cd9) (w 0x4d412443a58d66 0x7de00581f68493 0x2c9a08dc0010235 0xb412743b79c3a))) (q (q (w 0xce3328032805b 0xcc2127c6b5063d 0xddc36d431f8032 0xdbe1cd836e8663) (w 0x1ba1bcc0bb06f1 0x3c4403406f827a 0xe6e30081ca81e3 0xcd457682b90c5d)) (q (w 0x18d457643c186a6 0xf3651789ea8793 0x2f9c028866b0319 0xf7e1a28d1087af) (w 0x1f8a03fc6b700fd 0x100e35b844102d6 0x101e0b58b9300b5 0x101a210c3b90b51))))))) (q (q (q (q (q (q (w 0x279c1f0407f80fe 0x3a8402d43e186a6 0x110e6408a42880f 0x185a203c16b080d) (w 0xe742f885ed10ae 0x1fc20387650606 0x11462fa84068897 0x19fc22584951c11)) (q (w 0x11441b38bf3020e 0xac2f780c505ca 0x19946a4815b1836 0x101c03f87650606) (w 0x1dc0b587e4818b 0x463598010820f 0x1094008816b1ad1 0x1fc02d84070eca))) (q (q (w 0x442fa84f08023 0x15d2008c407018a 0x18450a405b9cd6 0x18ca030c12914be) (w 0x2eda03fc471053a 0x120423140c583aa 0x14341d0429d815a 0x38f41158bc48607)) (q (w 0x101e1d880a286cf 0x112e28086dd0a09 0x114609b81331389 0x11ae39d87f9023d) (w 0x47c44980d91001 0x372471b447b880e 0xa5223fc4bd098a 0x654673448381a2)))) (q (q (q (w 0x4fa0cac29b08e2 0x2d6a24ec42f0e56 0x7d42e244a38c96 0x12be2518272894b) (w 0x11640238c1d0251 0x35ac287851a8253 0x151423144c18aea 0x14e43b18115039a)) (q (w 0x13543a3897f0dbe 0x10f421584cf098e 0x2da420f842f0876 0x18142f887db0aea) (w 0x1acc3eb87cd1d42 0x7363df83eb0a2e 0x4fa264c6191905 0x131c39687d312ca))) (q (q (w 0x7342ba841f097a 0x145c35980fd089e 0x1acc33787bf07d6 0x17d439b41cd82d2) (w 0x7367508011039a 0x13460f980790661 0x16c206dc0db0505 0x9ca141c40b0826)) (q (w 0x27a42518e1d057a 0x148c72442739c7a 0x102e75a8680857b 0x5f2209c6b309dd) (w 0x23a41b544d981aa 0xdae72b83671c7a 0x13a64a7816b0e4d 0xcdc27b814d1a7d))))) (q (q (q (q (w 0x282c24680c3134e 0x13a41b3864b045a 0x65c2188315145e 0x8ac11185e30322) (w 0x123427b85288863 0xaaa275c6a10c56 0x10dc68a44ef83ea 0x18c19d80c30976)) (q (w 0x13de30c815f09ca 0x13dc4e289d90911 0x57c272861900c6 0x13e6396813e89ef) (w 0x231227bc3f909ed 0x92c0e5833107f2 0x6444284f703d6 0x92e0af80710002))) (q (q (w 0x2cca096c2010259 0x294090824707f2 0x18c45c80510302 0x57c27286190496) (w 0x12ec1d48df48243 0xfac28686671826 0x231c0008019117e 0x64415f81c0848f)) (q (w 0x1f2c56389f9004e 0x92e4d281c9131e 0x276c6f18b5906e9 0x1b2468082d91b6e) (w 0xec124833b02a2 0x3dc0db88b91186 0xdd64d28053004e 0x91c0d98323119d)))) (q (q (q (w 0x276412583750912 0x9c0e489c513f2 0x1c407b81b71186 0xafc24441b3934a) (w 0x27e421280f700c6 0x5ca031c98f0f96 0xd441ad8db7060a 0x72618e88c3119e)) (q (w 0x23343f984d503cd 0xbb40008307060a 0x2334184817283cf 0x14c01d850709e6) (w 0x4bc6a8866b138a 0x29b419e81c903ce 0xbac174898f00c6 0x230c00081b3191e))) (q (q (w 0x3dc0db88cb134a 0x16b42cf899c80c7 0x3dc647898f0f96 0x8ac6f141b3934a) (w 0x10940298489191a 0xa5c16c89f9138a 0x22fc090833b066e 0x3dc0db88cb1186)) (q (w 0x7264d281b3004e 0xdd41f1822b1919 0x6dc4d2805100a6 0x7260e481b301ee) (w 0x29414b812d0675 0x6cc01381c9138a 0x552013c9a51186 0x2c84065823f0a3e)))))) (q (q (q (q (q (w 0x35f40858d510916 0x263c4e283d71842 0xa5c14683290442 0x22fc2c08a2d17ce) (w 0x9c03180510242 0x3dc4d281b71196 0x1272013c8b91186 0x18e00080190b1e)) (q (w 0x18a052c36704e5 0x32e45f88c707d6 0x367402083b30e2d 0xa0c1e8845f08aa) (w 0x212c2a28539027e 0x10bc55b872b07d6 0x3afa020c41f0e8e 0xd3467041218b0e))) (q (q (w 0x20343d08b00825b 0x55632583c1025a 0x358c3038a6f0871 0x2adc017897f033e) (w 0x642128149085e 0x231c46488cb0a8a 0x39ca017c0870022 0x12f400886850612)) (q (w 0x1cfc3ca86488367 0x10e410983e50d8a 0x121c3868b4b154e 0x13b43128635055a) (w 0x15ac0d183a90942 0x1f0c0d985851ac6 0x21c41b88c10cca 0x15142f988c9139e)))) (q (q (q (w 0x232c2fe88c5118e 0x297c2178ab712fe 0x10940a485f907b6 0x3a2425e80110032) (w 0x4e409540878022 0x3cc0b180cf03b6 0x4400c85750022 0xbc04384250292)) (q (w 0x17e42fe85f3118a 0xbe00888bd138a 0x9e440f811103b5 0x16d2043c0f305d6) (w 0x2c142e183e50c16 0x7d42f988c9033e 0x2adc4e7889b118e 0x10940a485f9085e))) (q (q (w 0x226c00c80870032 0x2e42fc88c7139e 0x20520d1c011084a 0x68c01741b382c6) (w 0x21a017c011138a 0x17cc6bb85c3033e 0x64212814903ea 0x231c44d80878022)) (q (w 0x271421289cf0022 0x3cc0ed41a38022 0x68e2fc81a28393 0x68c4e281390391) (w 0x11a0f3c011005e 0x72408881250256 0x22f445f80190292 0x4421280b91196))))) (q (q (q (q (w 0xbc0d189c503ce 0x36bc484402f8022 0x15642a989191262 0xc002802e8347) (w 0x18603083da8393 0xb920f3c73b023d 0x3e458c82e90886 0x4aa110c5f30bfa)) (q (w 0x106c0038e5d0d4a 0xbf4183867907e6 0x15d4043822119ea 0x5240e580191136) (w 0x136c25e8601084a 0x2446187c918fe 0x231c0018005005e 0x1f2a043c0110bf2))) (q (q (w 0xb341f9844d19ea 0x17e43a98087033a 0x17f42f988c90c02 0x230c3e48c7f01f2) (w 0x1401780090022 0x3e458c40878006 0x30405e81b6833b 0x30614c8b5f1c5e)) (q (w 0x6435b86b31d89 0x8ae5e58ba48443 0x8fe07a80ef0e3d 0x4123c0110c85) (w 0x7343ee424b8bf6 0x40b5824b0292 0x52475181490882 0x736000816502d6)))) (q (q (q (w 0x92e480816b1cd9 0x92e12585f309d1 0x1c842ba85091701 0x92c46542738876) (w 0xec4262810c8497 0xb6661d86a2857f 0x9a174c5070ae9 0x7a2013c0110212)) (q (w 0x46440a41e98996 0xc166bb89a085d7 0x1b9c14084570c49 0x1de43ba87770d76) (w 0x86c0e886090bb2 0x170c1e9803f0036 0xf643788d63047a 0xf6c52f842f12fe))) (q (q (w 0x6e2a28091081e 0x1fda01fc0110a91 0x17cc044421b8be6 0x25c617828e8503) (w 0xc2624f866b19ae 0xd46284850b1215 0x20121bacd170495 0x1adc35c88090eca)) (q (w 0xf4e359880b0783 0xae615c862915d9 0x25ea1ebc6b91129 0x3641e943e38f36) (w 0x2b5403083d707c6 0x9740af85fd00e2 0x92c00884250292 0x36940b5803506e6)))))))) (q (q (q (q (q (q (q (w 0xdb413c80050026 0x7ac71b819113de 0x279c31a8dfb03fe 0x375c18886790cee) (w 0xd4c10e8381032e 0x88c5fa849918ba 0x440da8201135e 0x37ec781403584ee)) (q (w 0x131c506892080c3 0x81a12ec3c10d72 0x107c3fd888f0e76 0x5c1d4825d0252) (w 0x10940a481590272 0x92c01a811100c2 0x141c31a8dfb1c6e 0x375c18889af17ea))) (q (q (w 0x8741c081970446 0x5e1a98011036a 0x26bc10e864b1ac9 0x359201ac3530022) (w 0x445fa8e3d04ea 0x1cda030c19106a6 0x1fe450f857505be 0x89c03084150a0e)) (q (w 0x441678edf04ca 0xd4c00b816904ee 0x4a60b8814880c3 0x6142bd857d0061) (w 0x4d40ac81570772 0x33b40c8816b14da 0x32fc3a98b43029a 0xc6471e864b045a)))) (q (q (q (w 0x2d0c19982b900c2 0x64400b8169006a 0x5e1a98011032e 0x152c2dd85bf02a9) (w 0x44325841510be 0x1d9400b835313ce 0x126c05980c88063 0x2ce18582c880c3)) (q (w 0x7740f084930d0d 0x2cc1f08d3f1602 0x59419a8b7100c2 0x331c1f6406186a6) (w 0x7740f085c10d0e 0xf8464582451602 0x217c37d81650022 0x9d2059c76506a6))) (q (q (w 0x64c15a82cf02d6 0x1d9437d80610166 0x2ce575849080c3 0x2cc1dc84e10d09) (w 0x14009800b041a 0x126464d8245065e 0x17e41e381808193 0x14a41dc85f70732)) (q (w 0x203c098815902ae 0x32419a82a916e2 0x7840ea81df02d6 0xf846458b0103ba) (w 0x59403086570932 0x5c13b83530022 0x16f415440618062 0x322c5fa8277002e))))) (q (q (q (q (w 0xc400880611912 0x2c6f840c986a6 0x322464580c91936 0xc40308aed17ea) (w 0x5c13b83530022 0x27042de885e8063 0x5c1a982c11ca2 0x18461a82ce80c3)) (q (w 0x23c30d406184ee 0x106c21c809302b2 0x17e427385eb0732 0x5c13b835317ea) (w 0x18450f87f905d2 0xdc416a40618062 0x44672844d0352 0x265c2a0409382d6))) (q (q (w 0x1ccc381874b0126 0xea4086897b0e7a 0x72c50f87f900c2 0x59471b803104ee) (w 0xff4106406182d6 0x4e4536842707f6 0x1fe400b835300c2 0x38dc0188277143e)) (q (w 0x60c0618aea80c3 0x2b8c18b81db041a 0x24e09c8b7114da 0x32640280d91129) (w 0x3243a280d918f5 0x5ac0088e3700c2 0x44094816b06e6 0x143c2ba406184ee)))) (q (q (q (w 0x1fdc04987fb0253 0x1efc3f383c10882 0xc43fc8247002e 0xd4c0b280d104ee) (w 0x4a4447415582d6 0x5c220888b0126 0x441a981651022 0x36450987c704ee)) (q (w 0xc43fc824702aa 0x5ac06882771c6e 0x11041b840178022 0x43439e870305aa) (w 0x240a049c1a90762 0xf22086c2f50be6 0x240c2a086710a0e 0x1d443cc85f30e0a))) (q (q (w 0x43416a87010df2 0x91c0e581a90126 0x38dc01887f900c2 0x4360b5801704ee) (w 0x1f6c2f9844111f5 0x436030816b021a 0x5c0b580930435 0x91c0e5810d1002)) (q (w 0x38dc01887f900c2 0x33a43e3401784ee 0x44030801702d6 0x1502018c5f1002f) (w 0x5a030c44d04b6 0x5e018816b1eaa 0xf84154832f04c1 0xd4c13585ef0c26)))))) (q (q (q (q (q (w 0x5e0b480168063 0xf2c3b286b91dad 0x1ae4110409389e2 0x24c3598f2c821b) (w 0x2182049c2310032 0x5dc50741298d66 0x10740a68c7f09d6 0x192c20a8e3d0726)) (q (w 0x310c12689e71916 0x3b5450f8353002e 0x7ac0a6c0190022 0x15142cb41558126) (w 0x5c6359894482b3 0x1f920dac1a90be2 0xd3409441d58d66 0x554133803083bb))) (q (q (w 0x7ac6118c430462 0x3cea018c0190126 0x2246198aed0f2e 0xb3c12085f300d6) (w 0x310c53681570062 0x5a41a980171c22 0x5540f580111846 0x57a018c0190126)) (q (w 0x7145cb409385ba 0x136c314809301ea 0xdec2d187350cfe 0x445a183370252) (w 0x17c40b581690eca 0x4b600c85f3025a 0x646648b430251 0x19fc24a8748838b)))) (q (q (q (w 0x7141bd85a30e6a 0x643b283371686 0x17cc22086a6838b 0x1d940efc16b03aa) (w 0xc600c81550062 0x55600c834f03b9 0xb5a0eec3d30031 0x25a475f42079ab2)) (q (w 0x1acc44c421b8556 0x86a10ec0190022 0x18540d6421b967e 0x5c410e821b0496) (w 0x4a418582bb1b1a 0x99c13582511846 0x4440a241298032 0x274038853f151e))) (q (q (w 0x40407f82f100be 0x216c41480d301aa 0x7741b888eb126a 0xb440b281690d6e) (w 0x1bbc36c86c70da6 0x1aa411a86e90dd6 0x1d94509826f04a2 0x17e00c82a70022)) (q (w 0x2760d485f11435 0x1d94509827900be 0x44018810d0252 0x4a43b2877f0032) (w 0x9ac1338031021a 0x1aa458d405f8032 0x1d94509805f013a 0xc4008810d0252))))) (q (q (q (q (w 0x17e00c825104f2 0x2c145409d9daa 0x189c1268c8b1936 0x34e0b780190022) (w 0x5bc0698c350541 0x8c400c8011143e 0xa0202fc09d00be 0x1adc601409d92b6)) (q (w 0x1bfc4e5823d02d6 0x17cc50d81a905a2 0x4450986a90be2 0x9e401887650032) (w 0x17c00c838105da 0x38dc63f84b681a7 0x1dcc38182d301b2 0x30c11685430b66))) (q (q (w 0x8dc0a68707134e 0x279c1c9841d0b92 0x1aa43258e3d082a 0x43415a82ed04f2) (w 0x774187801107ae 0x35600c8a1f0622 0x36944d78679096d 0x91400b87b707c2)) (q (w 0xc3c06a82a10546 0xc400880d3143e 0x17c00c8381056a 0x3561d48d4681a7) (w 0x1dc35385f31da9 0x34c00c816b03aa 0x6d43548a4c81ff 0xbb476a821d01fe)))) (q (q (q (w 0x9e401880190702 0x22ca02fc0d300be 0x1acc45a40d38d6e 0x1d4c6f6855a81ff) (w 0xa84061864b045a 0x3b541a983630e4a 0xadc00c8011143e 0x4a610382e28203)) (q (w 0x1b1c2f88a1b0352 0x34c05f83210e12 0xd4c3b287251426 0xcf413c80110d52) (w 0x1aa409440d38032 0x3fc05f83211412 0x9e400c80110e4a 0x71207fc21d067a))) (q (q (w 0x9ac0b48755025a 0x3fc194832b02aa 0x8742f881710352 0x43408080d31846) (w 0xc4118801900be 0x34e0ef801880bf 0x234a07fc6330495 0x5b476f41018be6)) (q (w 0x1d9400881970322 0x358c35e83208253 0xd4c154412d850a 0x31e2f980c6828b) (w 0x620a6cdfb0551 0x34c3b280c70806 0x11b469f40c78032 0x38dc04c864b1362))))))) (q (q (q (q (q (q (w 0xb5450c80c90496 0x441eb8a1f0d52 0x3d543c240998032 0x640b580c70022) (w 0xb1c37e809881a7 0x5ac35c88af01a6 0xc44176805f0d52 0x641c080c7143e)) (q (w 0x12da04cc01902ca 0x19e454e80d382ae 0x88c4d780350d46 0x5c70889ef0552) (w 0xe0450f83110132 0x31c02f82310032 0x26662f8e10806b 0xdca0aac6b9115d))) (q (q (w 0x2a3c71b84bb086e 0x441eb80d101b2 0x1ae4412416d8032 0x45c1a1817c82e3) (w 0x69c157816502e2 0x1b1c16b82d30342 0x4406383d70dd6 0x26fc19083270032)) (q (w 0xc435482390dd2 0x5ac0b681dc82e3 0x5c4088801902d2 0x1884311844f015a) (w 0x92c0aa8285064e 0x4450f83d702de 0x26fc06386270c6a 0x94411c86e914be)))) (q (q (q (w 0xd404c80310d52 0xd600c823100be 0xd404cc0c71da9 0x282c0bb8e0e806b) (w 0x5be35c8eb082db 0x8e40b58f5504ad 0xb8c38581a91396 0x5b412582850642)) (q (w 0xf5c0aa816f061e 0xc400886a9021a 0xd4c19e80c700be 0xd404c835f06c6) (w 0x31c50f40358032 0x6201ac0350133 0x55c166416d82d6 0x5c4f78b710846))) (q (q (w 0x282c1258485115e 0x23fc2fe8753127e 0x24b447287df00ee 0x17c1c082ed0cca) (w 0x441eb810d006a 0x6476a86b902da 0x1c220abc0c70132 0x4b419085850802)) (q (w 0xd4c1bd8155050a 0xf5c0188157067a 0x92c2a280110f0a 0x43402f87531416) (w 0x1dc47f85fd127e 0x6476a816d0fbe 0x1ae406380350132 0x16dc06a8570825b))))) (q (q (q (q (w 0x1ba4375876b0eba 0x15140968251046a 0x1e1449f8a0b0496 0x1dc47f85fd0ea6) (w 0x3b540b686b90fbe 0xd40388099021a 0xc400c80110d52 0x3b42018c0c700be)) (q (w 0xad41c040358ca6 0x31e4d8824a80bf 0xdca086c5ef0061 0x43401885f902da) (w 0x4360b58f568063 0x1aa40188d810395 0x640b580990eca 0xc40e585f51daa))) (q (q (w 0x10a407040198d52 0x26617b88c88063 0x120a096c75b1081 0x1dc70341558032) (w 0x324434241578b72 0x8540ab88fb02db 0x131c3ae84471d2e 0x175425e84cf09a6)) (q (w 0x1fdc47b8149074a 0x241400c87d100ea 0x59418580111032 0x1f6a0b7c1690eca) (w 0x10ac74b815702da 0xe942ea84bd0eba 0x1dc08387370f82 0xc2c008823102de)))) (q (q (q (w 0x369c00c876502ca 0x15d203bc16b0462 0x6426a827f1562 0x5be236824a820f) (w 0x92a0b8c62d0495 0x18bc12541778c56 0x6d64d1824a835b 0x15020e2c6190545)) (q (w 0x192c12541d58032 0x77e30c847883bb 0x92a10ac61908f9 0x11c4125421b88e6) (w 0x886314824a843b 0x1a42111c0190d25 0xa6412542278032 0x8de30c82a0846b))) (q (q (w 0x92a120c29b0495 0x642ba424595fa 0x96e00c8294848f 0xc3212ecb3d0495) (w 0x186461642658032 0x9be619824a84d7 0xd8213ac0190cb9 0x640e942818032)) (q (w 0xa2e00c83d883a7 0xf6a14ac0190ba9 0x6420f42998032 0xa8600c842e8537) (w 0x92a151c0191095 0x2dac12542a796ae 0xabe55a824a8557 0x92a159c0190565)))))) (q (q (q (q (q (w 0x643dd42b99942 0xb4e668824a8593 0x92a16fc61907e1 0x346412542e39a36) (w 0xbde30c8c7685d3 0x92a186c619076d 0x1864696431999c6 0xac600c82b0864f)) (q (w 0x92a1afc6190d91 0x64253420f841e 0xdb600c84a886c3 0x13b21bdcb790495) (w 0x2b0412543b78032 0xf1e505824a8783 0x92a1e4ca970495 0x18646d843cb9b8e))) (q (q (w 0xf5e20a824a87a7 0x25da1eccc390495 0x18646f543db8032 0xf8e707824a87c3) (w 0x92a1f6cd0d0495 0x32bc12543f19bee 0x10066fe824a87f3 0x14aa201cd530495)) (q (w 0x642b3440f8032 0x107671e824a882b 0x92a20fc9e90495 0x38bc1254429977a) (w 0x10be00c85768857 0x155221bc0190b85 0x6429d44438032 0x115600c85de888f)))) (q (q (q (w 0x18da22bc0190c61 0x18646fd445f8032 0x11c600c86ce88db 0x92a239c0191981) (w 0x1864037447998ae 0xc7e30c831e80df 0x13a23ec54f0495 0x1184125404f8032)) (q (w 0x109e00c842688c3 0x1222166c6190599 0x6402e44838c32 0x92630c824880bb) (w 0x92a17fc2ff0495 0x22412541cf839e 0xcc600c83308113 0x92a242c0190f39))) (q (q (w 0x15412544878f3e 0x122630c8c4680ab 0x92a248c0190dad 0x85c12544938ca2) (w 0x125630d824a842f 0x33a24cc6190ea9 0x6402340cf8c32 0x1a630c8068808f)) (q (w 0x322a24dc61918c5 0x39fc125449d8c32 0x8b6116824a8943 0x92a1c9c3930495) (w 0x2c412544a7941e 0x12a671a824a8163 0xd02270c6191b79 0x641a543418032))))) (q (q (q (q (w 0x24600c80908697 0x7da0bcc01902f1 0x640eb41f78c32 0x117600c845c83af) (w 0x92a0ddc6190375 0x186409340b98172 0x139e30c8de8824f 0x53a033c61900cd)) (q (w 0x186408d414f8c32 0x8a6114824a8237 0x5fa0dbc1b70495 0x1864625417f8c32) (w 0x13ae30c8c1289d3 0x92a02dc01900b5 0x641ef41af835e 0x6ae0d5824a87bf))) (q (q (w 0x92a225c6190895 0x64260436786ce 0x12be257824a8983 0x9fa276c019103d) (w 0x128c125427f8032 0x11fe23f824a8947 0x92a0cac1950495 0x64268407f80fe)) (q (w 0xaf615e824a89a3 0x102252c0190949 0x18640d140418032 0x9ce00c82728347) (w 0x92a052c0a50495 0x102c12544f18a5a 0x8ae115824a8817 0x92a1b5c36b0495)))) (q (q (q (w 0x6400d40c18182 0x6600c80608037 0x532030c09d0495 0xd4125409d8c32) (w 0x5064ae8140806b 0x22fa0a6c6c70529 0x14e204ac8c5012a 0xa9414d424b8256)) (q (w 0xefa0e6c1cd0a26 0x218c41842a582de 0xd1c207832489ef 0xdca192c1190a26) (w 0x1514379440f82ce 0x1bc414544fd8542 0x22ec18088148a13 0x36844144301918e))) (q (q (w 0x14462c38d628a17 0x220a289c1670fa9 0x146645688ab1d7e 0x146e44282850235) (w 0x91a291cebf1109 0x148c463414b8296 0xa142764523918a 0x149e08c80468a4b)) (q (w 0x3a32294c1eb0121 0x275c14a439d873a 0x131412341898312 0x99c466852b8002) (w 0x25fc150452d8a0e 0x185c2c28d710a6f 0x21fc4a183771206 0x17c42fa85f31c6e))))))))) (q (q (q (q (q (q (q (q (w 0x7f476f453b8bc6 0x14ac1658191032e 0x141c71b852d0a76 0xfb475e8a6c83fb) (w 0xdd405d86170f4a 0x5bc58184030796 0xb2c4ed806b03fa 0x178c0cc8191032e)) (q (w 0x331c24941fd8a3a 0xb2c0fe8391071e 0xfb40e784fe83fb 0x38dc07580a287db) (w 0x1314000829513ae 0x113c0b788cd1c6e 0xd8c2f9806b07da 0x7f435182cb14ea))) (q (q (w 0x20ba0fec5f10bc6 0x14741c9822510a2 0x7f41b381dd07ae 0x276a0fec5e30332) (w 0x8942f1819910a2 0x44428243ed9952 0xe441c7889f08ae 0x32a419e835b07da)) (q (w 0x2b6c05743ed83fa 0xe5436f87310ec6 0x2adc1db82830902 0x91c1ea875d1466) (w 0x238414a82a10a8a 0xe0c46d82030042 0x1f2a057c6650c0a 0x1684220861704d2)))) (q (q (q (w 0x2bc4ed82630507 0x139428383ed0c6a 0x11b400085e30332 0x44422b40af83fa) (w 0xe441c7889f0a06 0x4442278cf68707 0x146414284570c46 0x16142d085f5019a)) (q (w 0x1d7431a81990596 0x11b400082951466 0xbec2f885ef0706 0x29d42f186a3067a) (w 0x89430b81fd015e 0x2be2f180af0d46 0x226c1428415118d 0xb2c2fa85ef019a))) (q (q (w 0xf4c1ad833d08da 0xfba057c1fd015e 0x227c2a28295050a 0x1814101802111c2) (w 0xa0a0fec7650002 0x80e13187650bc6 0x151408886af0121 0x7f40e283eb0a72)) (q (w 0x4c46c802111c2 0x1a7c31a8203184e 0xb2c2f882990e82 0x1d940008199032e) (w 0x2bc1b485e307ae 0x861318dab0a0e 0x7f6010836907a5 0x38dc04483bb00c1))))) (q (q (q (q (w 0x3a0412381d7097a 0x1d2c15e81991172 0x7f4351850704ea 0x405783690bc6) (w 0x860948021119a 0x178c0c884210d45 0x2bc1b182670eca 0x142c49240618042)) (q (w 0x36740f5849c8253 0xd6c2a280d7118e 0x17bc45f889b118e 0xa8455b81970596) (w 0x231405780610002 0x18d428d419980c2 0x115c19e85ef0d3e 0x178c16588bf0232))) (q (q (w 0x20540cc80af00c2 0x22fa0ccc0610042 0x17c40cc41fd85d6 0x91c25e840a8333) (w 0xd9c28381dd00d6 0x8405781fc8407 0x12942cf422580c2 0x18416585f5019a)) (q (w 0x9a421040cd844a 0x2b741ad86a30f96 0x17cc2f181911136 0x3340308021015e) (w 0xf5c1ad8202819b 0x42f182cb019a 0x32a066c19900c2 0x1332101c8bb1d0e)))) (q (q (q (w 0x6442d4806104d2 0x8435180af0772 0x178c066833d07ae 0x2ec1fc40218332) (w 0x1861718375039e 0x1efa00ec4590039 0x143c29340af8882 0x2ee3f387fb0fe2)) (q (w 0x22fc066c4590a65 0x47608e829a8333 0x3bea0e7c16901f5 0x89666f8a890742) (w 0x13f2131caff119d 0x3e416642678b96 0x3d3c0b5819a81f3 0x5ac77b4269925e))) (q (q (w 0x17cc47c419b8336 0x109a0cdc2690336 0x20c43f583bd098e 0x1c4068833101be) (w 0x37e4d6808f004a 0x7d406f85fd1751 0xcec45485f90e46 0x6040c6818f0316)) (q (w 0x9404789ad1a16 0x9627a80bd0722 0x1d4c20f82db078d 0x20421c40df809e) (w 0x10940a4829a8103 0x10940a4811c84d3 0x8340cb81c48507 0x226a15ec4e9145a)))))) (q (q (q (q (q (w 0x131444b426384c6 0x13143d482b285b7 0xe9413a85cb0a2e 0x11343e687d70fca) (w 0x2b8422687dd088a 0x223416d82d685c7 0x9e439d8703023e 0x1d4c155829b0516)) (q (w 0x17f42fc870d0396 0x38dc21281490c02 0xa1456942ab873e 0x1c5441a8545052a) (w 0xbae41882db8e46 0x7a63f981e91199 0x11dc1cf848f0e19 0x91a17dc0bd17c6))) (q (q (w 0x37c33e8635044a 0x10e4283802d0f4e 0xff409b82910896 0x39c2fe804f05f6) (w 0x23c212814901e6 0xbc2fc80bd01ee 0xa0a016c0f7017a 0xb206fc44f01a2)) (q (w 0x13d454f402d8be6 0xe4403380b0844b 0x2da4467819b017a 0xb5445f82ed0cc2) (w 0x2312058c44f01a2 0x1b1c44280b10352 0x5243a9839b052a 0xffc2fe802d084a)))) (q (q (q (w 0x2c61f2883907fa 0x52471b8e7308b9 0x101427d80d1084a 0x3ee01680b101f6) (w 0xa0e1d183f308ed 0x2c414185f901f5 0x1c3423540b1817a 0x123c2f985fd0536)) (q (w 0x10940a4839f0916 0x3ee71b844f01a2 0x1fe408f873b04d1 0x9a671b844f01a2) (w 0x12f454480a505c5 0x9a414d873b023e 0x77c2f983a7079e 0x17e40b2816b01f6))) (q (q (w 0x52471b82250506 0x113c1c880d1084a 0x3ee0cd80b1017a 0x18044188a2d05b5) (w 0xff427d85fd0d56 0xe44212814902de 0x3d401680bd089e 0x29452d8ece83bf)) (q (w 0xa544e1896f0d46 0x106420d863516d2 0x6142028d2702e2 0x1aac69988310316) (w 0x113c1c884250292 0x3d41f2802d017a 0x22ca112c1df095a 0x296c55041298252))))) (q (q (q (q (w 0xe8449341298252 0x2c2c07e891f1242 0xcec31a8129014a 0xa6c3a3875302e2) (w 0x3f2094c29512de 0xb5c51f81a9082e 0xa6c3a3812904f2 0x72c66182950d8e)) (q (w 0x17f421281490c02 0xe9c0b581650772 0x89402b83f500b2 0x113c1c880d10be6) (w 0x12c413583e5005a 0x2c407d81df095a 0x3f424240578336 0x17cc2eb870d1616))) (q (q (w 0x5942fe829b0e8e 0xe7c1d1848f091a 0x10940a481df00ae 0x12b405883e5089e) (w 0x249202bc5f901f6 0x131429e80fd0d02 0x125c39d8747023e 0x5a40828e3707ca)) (q (w 0x123c5f1844f01a2 0x2f402b80e908ee 0xff40b489c48163 0x15c05e80e50162) (w 0x472058cb1f00af 0x38dc2128149162a 0x15c22780d10162 0x9602b8501004a)))) (q (q (q (w 0x940ae80570871 0x12c408e8e36804b 0x10940a480250752 0x37a012c44f01a2) (w 0x2c62588e370752 0xbb420f83031385 0x1b1c52d82d5047e 0x34cc31a829512de)) (q (w 0x10ac0b887230e36 0x1c540d485f90be6 0x21246858831030a 0xb405e839101a2) (w 0x18040e5802517c6 0x37e2fe84250292 0x12bc18a84310df5 0x77420f84a30632))) (q (q (w 0x2c417340fb8336 0x123c155410580ae 0x37c07a85f308ee 0x2f422780d1020a) (w 0x37e0128be3005a 0x57404782bd05d5 0x5242fe85f90872 0x1804016844f084a)) (q (w 0x85407a80570162 0x9605e802501be 0xb62dc844d0f09 0x1c5439181a906d9) (w 0x11342dc40579062 0xa2c0ab8cfe811f 0x66c1d340b1886e 0x4160cd89da81bf))))))) (q (q (q (q (q (q (w 0x1a006c19b0019 0x66c63f40078336 0x47e0cd82b8823b 0x33da094c19b19f5) (w 0x66c60041578336 0xae0cd802a82bb 0x38020efc19b07f1 0x66c19142158336)) (q (w 0x8fe0cd8364844b 0x4ba134c19b1d05 0x66c055412f8336 0x9ae0cd8ebc8157) (w 0x390a030c19b00c1 0x44c20a86bb067e 0x69c2928285022e 0xac0ad41178342))) (q (q (w 0x572015c19705fa 0xb0a0aec3fd07ea 0x9479a419b8956 0x14dc2b841a197b2) (w 0xe2c1c281a78352 0x21a41bb81a68507 0xe142f888df0bea 0xddc14141a78716)) (q (w 0x17f421f88d08507 0x69c472828311be 0x22da0d3c27710d2 0x69e0d388870022) (w 0x7740528c750239 0xa462978d3a8507 0x16b40008b130121 0xd845a284a48557)))) (q (q (q (w 0x7f6272881503fa 0x3a1c09f856914cd 0x17240fe82b982c6 0x2440bc872d0de2) (w 0x109400084970516 0xb0e1f581f5118a 0xae2141c0890505 0xa2c048872d0de2)) (q (w 0xb0c4678301092e 0x23142d684250002 0x5f215cc3eb03ea 0xfac0fe417d83a2) (w 0x16b40fa8301119e 0x17240bc41d1884a 0x7460fa800103a2 0x57a003c255000d))) (q (q (w 0x3d40ed40838106 0x91c2878c1883fb 0x1ec03c86ba8587 0x4446442e3834e) (w 0x442fa864285cf 0x5242128f0285d7 0x1a000c00105d6 0x18d40b840078056)) (q (w 0x5320a4c2790057 0x110422d414d8002 0xa6a175c00100b6 0x414542fb8002) (w 0x33b42a285288603 0x109a181c00106f6 0xc5624f80c91512 0x72c13c878505a1))))) (q (q (q (q (w 0x22541a785fb0666 0x1c6a100c0010402 0x2cd209dc13b027a 0x11451643238462) (w 0x4cc07781de808b 0x324544845c8667 0x419989110266 0xd860b488c88667)) (q (w 0x413a43338666 0xcce173833286c7 0x4a212dc00104b5 0x254433f868107ba) (w 0x30c13c813304ca 0x24442078895100a 0x41998237056a 0x12f40ea412985ce))) (q (q (w 0x4fc0388b10846f 0x141c11b84b50752 0x23fc28284ff07ca 0xa6c3a5872d0266) (w 0x4c685812904ea 0x406180050016 0x3b5c4f181ca8253 0x4c685893f085e)) (q (w 0x2bac4a380050016 0x30c28283e50666 0x4a42fe80010266 0x4fe09989e28253) (w 0x24fc3c2876302b1 0x174c31f83e10daa 0x13cc111822712a2 0x8340e3849d067a)))) (q (q (q (w 0x1ea449688551d62 0x251c4a981cb04ea 0x56600082a112fe 0xd3c18185fd127d) (w 0x251c199800b02b2 0x1bec4f1813315d6 0x2c0098d0b0376 0x2acc2838b23000a)) (q (w 0xa4c28283e5052e 0x30c0998aeb0252 0x2ca094c8c90666 0x14005801302d6) (w 0xefc2fd81330186 0x232409980c30016 0x278c62d40b38252 0xa5c02240c3817a))) (q (q (w 0x114c0e540458016 0x24fc2a280911dae 0xccc0998aeb128e 0xf9402285fd0002) (w 0x1160998aeb0a0a 0xc52048c0bd027d 0xfec464801102d2 0x11bc48881330186)) (q (w 0x30e0388208817b 0x72c4a385091341 0x72c6bb85f90002 0x30c05e88af0122) (w 0x45c31d41298002 0x251c15089cb14ce 0x4a400888950bf2 0x72c49688550186)))))) (q (q (q (q (q (w 0xccc05e88af0122 0x822048c001034e 0x114048c0910116 0x2f60b288c8808b) (w 0x209408b820714cd 0x11444a8285017a 0xa8414a89cb0d8e 0xccc49688550396)) (q (w 0x4cc0488aeb128e 0x18040d38001115e 0x30e0008298808b 0x29b41af80b31459) (w 0x17f449f842f03d6 0xf9455989470016 0x2bac30080450a0a 0x419981330122))) (q (q (w 0x2460b18966808b 0xdca059c16b1191 0x116464816b008a 0x11a094c001048d) (w 0x265c0ea40478002 0x40c46481650267 0x17f43c28a1905ae 0xa141b088050396)) (q (w 0xa2c38182750e96 0x18040008045112a 0x17e40ca410385ce 0x7b40f984d8827f) (w 0xbbc19882d70ae2 0x7c038878505e2 0x2fc4f1815f0396 0xd8440280a104f2)))) (q (q (q (w 0x12ec1d4893f042e 0x25fc1458703112a 0x8743c0813f0542 0x254a00fc0010206) (w 0x9fc4a881dd0f5a 0x201400f81ad0c6a 0x225410b84bd06c2 0x2484081821d027e)) (q (w 0x2cda00fc001008a 0x13bc039807504a6 0x1f7c2fc8947058e 0xb5c17888c902d6) (w 0xc74496878505aa 0x69c06c82cb127e 0xd84402839b0002 0xa2c38186f11222))) (q (q (w 0x225200fc001003e 0x7e2fe801f05ce 0x2f4039ca890265 0x3bc13a874b06c2) (w 0x7e0008045003e 0x1d61e383d90635 0x24600f809111fd 0x1cc09982191b41)) (q (w 0xb0a039c8251242 0x1ca05ec0011512 0x9d414d874b0e8e 0x209405e80ef0002) (w 0xd84022801f0122 0x140598096803f 0x3bc098815f0016 0x1ce00f88af04ee))))) (q (q (q (q (w 0x12f42fc83791459 0x1cc46481650266 0x11400582750e96 0x7c45782770262) (w 0xeb44cb40738002 0x2463d6824712a6 0x22bc0228921052e 0xd840398a89003e)) (q (w 0x6d404840b38002 0x2a2405980c90312 0x4c00280731222 0xd8402289210016) (w 0x7e000801f115e 0x8e2022c0010475 0x411e40738002 0x2ce00082d48123))) (q (q (w 0xb5a05ec00105a1 0x69c52b40c98002 0x4fe00087ac8207 0xa520acc0010501) (w 0x415041958002 0x6ee00082a2836b 0xe520e3c1a70d85 0x69c48541ed834e)) (q (w 0x81e0d386de83e7 0x1912104c1a70565 0x41644217834e 0x72e00081ca8433) (w 0xdb210ec1a70561 0x41ed42238002 0x8e60008412846f 0x166a11dc001085d)))) (q (q (q (w 0x4298423d8002 0x69c000845e848f 0x93e000824e84a7 0x11c2132c0010741) (w 0x41d242758002 0xa2e0008e5c8503 0x1c8214ac0010921 0x41a54297834e)) (q (w 0x5e600081788533 0x16a14dc00108b9 0x4260405b8002 0x9fe000827e8543) (w 0x10206dc00101b5 0x9ca020c001034e 0x6a139c1a70002 0xd4200dc1a70002))) (q (q (w 0x40aa42a3834e 0x506000814082ab 0x15a083c001020d 0x405840578002) (w 0x99e00082668163 0x622158c00105b5 0x40a541898002 0x2ee00080ba8297)) (q (w 0x299a159c00109f9 0x69c08b40018002 0x69e1a988c8822f 0x1074161c5070251) (w 0x69e09f8953034e 0x254c1c0833d048d 0x2d6c251830f0c6a 0x2f405380b2858f)))))))) (q (q (q (q (q (q (w 0x18ea053ceb3034a 0xa5c37b80a70692 0x24b412382390ba2 0x134c2678011112a) (w 0x29e28683010e06 0x19f413c81551a95 0x29c31a81710e1a 0x251c3a980fb12a6)) (q (w 0x24fc18087030402 0x84c0088895063a 0x69c544880505da 0x2742053ccab0622) (w 0x29e05380fb8bfa 0x12a405382c71d61 0x29c25e81a6814f 0x5a40698a88814f))) (q (q (w 0x8841be826b066e 0x1a140f08eb113d6 0x12f41bf86810952 0x2ca053c0a7034e) (w 0x72c3c283010e06 0x29c4a840d3912a 0x4444a80d305ea 0x14ba069c2771242)) (q (w 0x2c8c62183fd06de 0x5bc1f88bcf09fe 0x1c6c40280fb01a6 0x7c0b2842301d2) (w 0x4ec0ef40d381a2 0x265c4b6812881f7 0x24840b28169014e 0x4ca069c0d301f6)))) (q (q (q (w 0x59449080a712da 0x5a409c82fb0ea2 0x7f404182a081f7 0x29c4b6816501ea) (w 0x5a4069892101f6 0x29c07a81de814f 0x29e46480d301f6 0xc9a069c6010395)) (q (w 0x441b540fb8022 0x15612480548277 0xf320aac0110a69 0xd4c04e41a58022) (w 0xc5c0128504813b 0x88c3ed41a787fa 0x69a0f0c7dd0b72 0x5bc27f4137826e))) (q (q (w 0x80603f8060834f 0x51e1278147142d 0x96c17d861d03cd 0x79e17a80d904fe) (w 0x84e25384a30ff9 0x5e2123cafb118d 0x2a3c06442498b96 0x17fc2fb8210849f)) (q (w 0x9ae00889c48423 0x82e2fb81970415 0x6440de85ab0b05 0x17dc2ff85f1041a) (w 0x6041c68397030a 0x141c070419184d6 0xfac10f81110d46 0x21041068a2d0e8e))))) (q (q (q (q (w 0x303c2fe85ff05f6 0x8b40e285f70e46 0x61442481910be2 0x9ac0c083990722) (w 0xe44663820b0422 0x6461088181071e 0x27f20dec0d10191 0x172c42082bd02f2)) (q (w 0x2122105c9c30e46 0x3fc19783bf02f2 0x1c8c38d85cb0416 0x17dc2ff85f11082) (w 0x9ac0c889c30bfa 0xe440c281eb0422 0x1c412741798302 0x65436383310352))) (q (q (w 0x2104124871a8323 0x17ec30085f50e46 0x2b8c42481910396 0x22400b88b88417) (w 0x17d43008c0f0d46 0x2b8c19483990bf6 0x9e4197820b11e2 0x1c54114883101fe)) (q (w 0x6141c881eb02f2 0x6440e5420b8302 0x20c413c832f0416 0x6140f5822901fe) (w 0x5e438a81810722 0x4b40b588b881ff 0x6c159420b8bf2 0x82c39180570423)))) (q (q (q (w 0xb2c38981750d12 0x1c540e581a90662 0x239c216810082eb 0x15c2a282670b6e) (w 0x1c540da8ab70e46 0xcc40ba89c30416 0x5e438a81eb0596 0x3fe0c080ff0396)) (q (w 0x60407f826b1111 0x18042fa81e481ff 0x124a07fc0ff0203 0x4440c8417584d6) (w 0x9ac41882850682 0x20d408081cb02ea 0x1c540c081eb01fe 0x12fc1c340ff82f2))) (q (q (w 0xec427c82fa8203 0x5e60cf831e82eb 0x1f8c1b884d504e9 0x82e0d480b28323) (w 0x6b616082b50359 0x2ca10fc1a904ad 0x51e0d4814701a2 0x8a60c281830791)) (q (w 0x92625c84eb0975 0x37a0e8c1d1118d 0x72a127ca03161a 0xb8c35f426b8bea) (w 0x1a140f181c284eb 0x3bc25b40398072 0xea40b641e388de 0x9405984b305da)))))) (q (q (q (q (q (w 0x5ac3ee416d81a2 0x17cc4a3844d052f 0x23f422082968567 0x4f411242978566) (w 0x223c10c8892827b 0xa6446242259116 0x7437082a28567 0x4a439d81f907a2)) (q (w 0x624046401d85f6 0x65406c89d7011b 0x13141294189844a 0x896221893483f3) (w 0x5c2151c33d0949 0x18d42d982bd8a86 0x7c60f883df0ba6 0xbec3a3850f0061))) (q (q (w 0x6740c183748063 0x676230813702de 0x11fc0eb81fb080d 0x168402641fb8066) (w 0x119c26b832c809b 0xb1e26d84c88583 0x5bc0ee811f0371 0x23f41928818823f)) (q (w 0x5ee0bd8c188373 0x277c3a089bf0371 0x82622282088373 0x12dc3da84e10e19) (w 0x40a164c39f0cb2 0xb22081c28704fa 0x6e4482416d82da 0x26c19841b991ea)))) (q (q (q (w 0x6c548409b89de 0x26e0fa809a8037 0x301213ec1a912f5 0x9d4000401b8036) (w 0x45c19f83430226 0x1bc414284150a4a 0x94405841138602 0x52e770814a822f)) (q (w 0x1820dcc1b91141 0x6409940498092 0x38dc26380ba8033 0x1f943de87d48177) (w 0x254c3de89208267 0x2d441428133089a 0x4ce18086cd15c2 0x9d625e81a112d5))) (q (q (w 0x13ba164c51708e5 0x72c6028ebf0c12 0xc0437885450c02 0x30c3b581950eba) (w 0x113c07a8b1885a3 0xb44312801f0e36 0xa5c2fe897b0a8a 0xa1409b81951466)) (q (w 0xb560b585f916a2 0x18842a285fd12f5 0x4a428385d70c6a 0xa1416a817f0ff2) (w 0x5ac0b4829716a2 0xb562fc81951466 0x78c259844f0561 0x8bc0fe811d047e))))) (q (q (q (q (w 0x149408889c915c6 0x8be09b80d30bfa 0x18d409485070bad 0x151416886211512) (w 0x8bc0bf85fd12f6 0xa5c16a8b51050a 0x654519816b02d2 0x1494069417f8bf2)) (q (w 0x52c6498c870232 0x18842a2897a8233 0xb7c0d0870d0c6a 0xa1405d81951466) (w 0x6425e811916a2 0xa5c17d875102fe 0x5940b581690bf2 0x4662e582c88177))) (q (q (w 0x46438e414b9e96 0x4dc0f183c31386 0x2b8428b87e482ff 0x5fc25e8129089a) (w 0xf0a0bfc3630f52 0x254c38d8281097a 0x4dc0bf801f104a 0x254c544828082ff)) (q (w 0x2d440bf8ae10296 0xd8c05d87a90266 0x5ac0b485f9052e 0x105205dcf0302ca) (w 0x4ce0e585250286 0x1f8c3df85870321 0xa020a1c97b089a 0x50c412895312da)))) (q (q (q (w 0x324c2278da08287 0x12f43fc8061090e 0x25ec12987e282ff 0x1e640bf844d044a) (w 0x2b6417d83630e8e 0x4343a980111676 0x1a240b2816b02d2 0xac13f41918176)) (q (w 0x20144b68951053e 0x4401a8191003e 0x5a408687530176 0x5a40b581650286) (w 0x1ea40a5402b8f06 0x391c116414386c6 0x1e0c3a9414b878e 0x43400880350296))) (q (w 0x2b62015c0bb0056 0x18449040358286 0x254c14083251512 0x5945a88035104a) (w 0x1b343d4816902d6 0xbec18083630e8e 0xac3c180110ea6 0xae08682970176))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,11142315338119445266446),(3,1121499123834781831),(6,98967590600843),(8,1581239),(10,657604719695413264),(11,139102583791803),(12,12987588811659330846808),(13,270913261951396899402534614981561110813514900795867170),(14,34760380900121621943738446),(15,16107331696),(16,139104395567159),(18,14161666199),(19,118210050842758),(21,131954348867639),(22,8855473083360102178855),(23,963884131992879242),(24,409870998746382351),(25,126456119214201),(27,138551351279709),(28,75263602129241702866690182),(29,120960977551547),(31,626472622282310626644432740504),(32,2332742054721878788405404268511246),(33,107212048482320),(34,1360113478899384334),(35,517964540790104090),(36,72846414694414432224067698),(38,76473745654663023385190576),(39,1117024664419754118),(42,8080520683831348519046),(43,4746653354684074017435684610555951),(45,1135020366265188440),(46,136354878382214),(47,869298094323687600),(48,8338914727845095194738),(49,8486466149785069502478),(50,1121499123834839191),(51,9187460449436949430387),(52,70730241085226080816947315),(53,1974499),(54,505132735110880798464608911496),(55,8080637777418975797363),(57,1360113478899417102),(58,626465971271593633750669525106),(59,75263233198863280224198671),(63,1017931725836279922),(64,932356186828841099),(65,84672462856327),(66,69521352181640139468365958),(67,136903090692231),(68,995415378846400626),(70,846820508149536170096974290966),(71,8486322008210996060199),(72,1360112928808026126),(73,8486470663288825004182),(74,896338109720951423425949032490),(76,108207716328598167253434438),(77,91277847448039477437915153),(78,626470506292979724547169566835),(81,1540279456911474758),(82,1139547609688113266),(83,1080982120619196528),(85,1139513522344231051),(87,83572548034584),(88,69520835506133846121111594),(89,1396146674501730326),(90,103367400792108542871592982),(91,954879131560116373),(92,102816619053134),(94,1396146674501828646),(96,8338910223695779127410),(97,416),(98,100617193595030),(99,1139547609016713330),(100,1396146124410372118),(101,70730646931632092510543886),(102,12618090910408098897945),(103,837770147146031219),(105,1695790),(106,113808983547975),(107,16174809166),(109,11437373171306787553299),(111,116561924391106),(112,1558296054712582170),(113,1558296054712647706),(117,1035945575865385031),(120,8486470661088258408595),(124,8043748803868984664179),(125,7121285479051029528691),(126,1558296054712647754),(127,94018043199622),(128,16617195866965004757603847772827697158),(129,2332742053813524032056022133964806),(130,1139532216458084546),(131,1139514067938369561),(132,105565666893958),(134,16108052673),(135,16174809190),(137,19109822904847642720704557271883202589),(139,69520835506151994505420842),(140,14020088508102268641309),(141,8634112159971267207218),(142,1121515618656944322),(143,626472924402990479822806335602),(144,886401642377635721902182293551),(147,916146359718113035517862764594),(148,753752),(149,119859653607517),(150,62265066808017147323080719),(151,8080516178031825715357),(153,430837894236648355232141951005),(155,14698537099),(157,76473745587108477003858034),(158,9335038892432046751883),(159,8389353560),(160,91280983714334314741415950),(162,76473192036149335736828076),(163,7261870225915882372859095769604143),(164,124252666609715),(165,76473745587089785239273586),(166,311),(167,7505070978810781986970028349177906),(169,864791194214522903),(170,9150458859502760444038),(171,9335038905077571535002),(172,66528238829624),(173,1121499123901980838),(174,75263639108311990523805835),(182,267915723487197954048095905206639392147542422250250278),(183,120410953375858),(184,134155586650226),(186,463918595677175822),(187,134155586912370),(188,8634112159974689759302),(189,12987588811662686134360),(190,259997331082647404038888439814),(191,57494141414884436640258211438244880413),(192,873792345753075846),(193,873796743799586950),(194,124804368777350),(196,569518312129322200471960215577),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(202,420),(204,103371201222221288014536729),(205,1035947225468428422),(206,68312389450518565513257074),(209,1666451723256750181),(210,9150454358104304099480),(211,990912328974418034),(213,896319142465953906),(214,115461137539186),(215,842273745229897842),(217,12886089756),(218,424),(219,842273745968218226),(220,1032518163724700995380894203982),(221,481935743771099215),(222,1396198901304148006),(223,128656686055530),(224,1035923583082487942),(225,75264192533143952200892568),(226,819754100241612915),(227,1841990940500246534),(228,117661637206151),(229,1425454),(230,4612167953620597448730),(231,963876435344416907),(232,70729244699791686139076655),(233,931039717331005828323848421448),(234,23623073880),(235,193522167414871),(236,5132029044302060292531397067882630),(237,113809789468807),(238,139104933027954),(239,986406526230118514),(240,579425458335449234233570484240),(242,1080977170065604742),(243,4464630028179209642009),(244,9150449835257115492374),(246,1805998431794724936),(247,1121502422705283248),(248,940943844211168035737010921517),(249,1747451636638908488),(251,8670811987839701573747),(252,37481165033591828967620695),(253,479174401786997649344595222952015244746831),(254,118211392782471),(256,8338914727844826472562),(257,579425459663930109550541275183),(258,76473450488742895968469198),(259,1769969634775760968),(260,63140865398124028405534716076866871368),(261,11437445227251558113302),(262,1053937981860438154),(263,75263971167721363864731762),(264,20605366676720917908702815054700265506),(265,626472924366146531821647741042),(266,98967590625448),(267,36272091640008665385730100),(268,4243215057748501389391),(269,120410684416114),(270,7626493056676983223126425174900808),(271,72544035327700243075948583),(272,134704335839346),(273,517972787932479526),(275,1711436585662906428),(276,623996740358795194363834056818),(277,76171477238713925323776114),(278,1139547610090717298),(281,16108019904),(282,102816619585650),(283,4464580488031405129753),(284,68727262249052),(285,517972787932512298),(286,8389361752),(288,100617327632498),(289,7158178974346951868550),(290,986406529451376754),(291,1053947878403596331),(292,8043748798918967836787),(293,856720400726904492196532707354),(294,9335174029561348718773),(295,968390482211733654),(297,37481165033591828967620696),(298,1121499123834757255),(299,8855473062466562695215),(300,846779544618819726),(301,30790016974870),(302,842273746773524594),(303,113812406976566),(304,1139540460647653546),(305,1135012671697158205),(306,563013732679901276),(307,4612203994514123972650),(308,1085466478256726161),(309,1974318),(311,1139534964968824946),(312,139102919409821),(313,1837523629656104985),(314,9150553448289477115993),(315,175),(317,11585118260682304167978),(318,8855473062463408562215),(320,8389328925),(321,626472924402985976223178965106),(324,193522435817501),(325,138553096405080),(327,8486470650642897944723),(328,623992510040907897224212086940),(330,50583642456090),(331,15705055338),(332,463919145969901590),(333,986372986695770134),(334,282280555386464868729455443995),(336,981897978934591576),(337,851239157404917786),(338,70730241089747271422132338),(339,124259646742642),(340,8633923006042299809964),(341,8486367028263948730410),(343,1121520566459342962),(345,8486367013419199619094),(348,69520318659500675223216175),(350,134152364900451),(351,12618117938602933084182),(352,75264118759691102709203144),(353,1810520),(354,972895730300936330),(355,9298280541962410467443),(358,8043748803866770071667),(359,1139516821147680944),(361,124259378307186),(364,9335043406478376927403),(366,8486470663288824971407),(367,9187460451637516640371),(368,113812339548273),(369,14351922699557398528015),(372,1017933926738862194),(373,76169927396925120759652431),(377,11437526291494759424041),(379,6863013045421294633075),(380,1053963273782313099),(381,428),(383,968376736503914610),(384,432),(386,747788326361744865268194467854),(388,4381532845129687884114512713998474),(390,623997044287575771271648575603),(393,76473192009125538680750227),(396,1121520564580032626),(399,8634112159971199729702),(400,1414163272303001642),(401,8486326530504804843567),(402,940939013525403961419945697309),(406,8486475169637500305608),(408,463901001343385614),(433,413),(441,16107815056),(442,1017933926738837618),(452,8634062628076712738963),(457,16376160370),(462,136354006147224),(469,139100771664029),(470,139100771729565),(471,465523393786755840861655188370248951742470),(478,100615448510550),(479,8634062630277010899082),(480,9298276030114432434290),(481,118761685901447),(483,1139547610090455154),(485,1099002568590942322),(491,1139547610761625714),(497,1139547610493157490),(499,12886089752),(504,986406527370879090),(507,76473192009122789901680778),(512,9003065053099081228402),(516,1080981572138762329),(518,102814740168732),(522,481918149437308975),(529,1080966725309087856),(532,1121520564311597170),(533,8338910223695174844530),(537,66196621656182437750923407),(547,34760565381070958293868591),(549,8080637785666051260531),(552,120409409413254),(554,12987624833859011608668),(561,282280555275775397087943393298),(562,846853145309220565352855535686),(564,118203473354823),(566,1139543209829310579),(570,103371201321342812893675542),(572,986406525961592946),(573,846820506821127387566534443087),(574,8486520188039171563634),(577,569518312461471699435135221875),(579,68312278770055771986509938),(580,851280397144834163),(586,579414578187675272741955616882),(587,3506368),(588,1121528811319795827),(589,579422134970316159343226077299),(592,76473745587107379573063794),(612,9298280541962477576307),(616,3800385095994014294027),(622,15705333967),(627,9298280537012527595635),(628,6899902032168378056819),(630,481917599077490714),(631,91277847448039477437923375),(632,986407080079573106),(635,968354193495605302),(648,108203325485551235583762470),(649,119857035821072),(657,886435798775146797732618633263),(665,1540278906819895321),(668,12765628834750780792858),(695,111829881547431942942285874),(703,76171219020335035855536300),(713,968376734759108743),(714,13282160193960348811304),(719,16174809194),(754,1085495067303846033),(775,7896026203352466571403),(803,13724936101522781667380),(816,1116998272919207993),(817,1135043461982617780),(820,856730678146176996341057290266),(821,118761685377159),(838,1139531114798727325),(867,3449143),(869,12886188048),(870,3547451),(872,12886188111),(886,1121528812863414441),(888,3547439),(897,3547447),(906,1035908187906162790),(909,1080944184179867760),(913,1053922586415644778),(919,3187027),(922,1121528812863496361),(925,3514711),(928,3416411),(930,83572548313112),(931,3514715),(936,3514721),(937,15705358563),(942,3449191),(943,16174415918),(946,139104932995265),(949,3416427),(961,16108019905),(983,15772270784),(984,777502515631795554164232568879),(986,9335174029561080512725),(1020,136353804386393),(1052,118210386124938),(1056,927821796849270862),(1060,981864992377716826),(1072,1135006073687965820),(1073,968374534997622918),(1134,1035943925054292115),(1188,16107700368),(1202,118761685925959),(1205,1117019161626460249),(1206,1117024659184681049),(1213,131956831551590),(1229,12886081649),(1234,118209782169742),(1243,963850593868234838),(1249,1134987379708313724),(1250,105562915291270),(1253,3481903),(1260,113809789468811),(1269,869297544769192109),(1271,1139516821147631770),(1274,120409073827982),(1276,105562915332174),(1278,102814740168794),(1283,102814606057614),(1292,11437499272096421175334),(1302,8633918497494601515146),(1305,3449203),(1321,16107815104),(1334,120409141239978),(1345,120409074057386),(1346,120960977617083),(1348,1080981568514555993),(1351,10335928343),(1352,13208332681418425950255),(1353,113262181089338),(1359,995415378779332754),(1371,3481963),(1378,8043483057952845250653),(1383,12886081615),(1391,13825998992),(1413,138553096110173),(1416,120410952851598),(1417,1053968769527734371),(1422,16107700377),(1424,1116998273120706712),(1425,120410617782426),(1432,113813011087505),(1444,118211594363033),(1486,927821797251956870),(1490,118761685926023),(1507,1080992019110232231),(1510,119860592590865),(1526,981886983818403975),(1529,9187564044322335940742),(1530,1139540462862344379),(1538,13355929156955920621615),(1569,1139516821147566234),(1580,963883580156223566),(1581,1053958323832209555),(1590,113261911916561),(1610,1121523865061089449),(1629,131955221250102),(1630,1116992773280178230),(1633,131953610326070),(1635,120410617757883),(1644,981904030141407378),(1652,132503365402641),(1656,94905289007702009469853725),(1666,6899906535768877908119),(1669,873796744135131270),(1674,8486470663288824971398),(1684,968391031765778567),(1695,9335151499467107565724),(1701,128107534688406),(1716,138552290705532),(1717,113260167823388),(1720,108202698242195238399959087),(1723,1080969473349263407),(1726,101167351849095),(1727,12886188145),(1735,9298275991629310173273),(1744,1558295504352665629),(1794,927840490828922958),(1795,8486430115490425069607),(1800,1139516821147631786),(1819,1753174),(1841,66497856833793073716871316),(1844,108202661326189092844003375),(1877,8634098644228005576842),(1887,108203104088588605979025455),(1896,9335151511563211907253),(1921,16107815105),(1933,69521167673662056447795350),(1949,9150553451042148909206),(1957,138548129792113),(1978,963856092365529116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577436 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xd602d8d8f08a9 0x2ee40580cd124d 0x33602d82eb18b1 0x17bc01541439c6e) (w 0x6862f9802a8323 0x1f943e083250fa9 0xa142fa813283c7 0xbec3a88455052e)) (q (w 0xac3b28d6b1526 0x6440b4816b02ca 0x11ec3fb41338342 0xa8c3af42258a66) (w 0x81427f86a30222 0x18471b8225089e 0x35ac099817f0542 0x1d4422a85071526))) (q (q (w 0x4417d873b0e8e 0x6440d08753052e 0x1d940b2816b02d2 0x113c19641338056) (w 0x3dd42a282c70c4a 0x35a20bfc4bd1042 0xc043668321068e 0x7d41354205850a)) (q (w 0xa14102817e844b 0x16e0ca8a3300b6 0x30c0f184410371 0xd8c3d483010d9a) (w 0x1840a1417f9526 0xd4112805b02fe 0xbec3a387511526 0x5a40b581650266)))) (q (q (q (w 0xac00887530342 0x1fda02dc191052e 0x17c402d40af815e 0x1d4401a402b8056) (w 0x1d740a3405b85f6 0x4ce18081950e06 0x8da0a1c4cb03cd 0x8c404b41478b0e)) (q (w 0x5fe118820c812f 0x7020c8c2310c05 0x8c462d41a18462 0x70611888dc8373) (w 0x2fca0f1c23107ed 0x8c420041e78462 0x836118847c840b 0x762112c231051d))) (q (q (w 0x8c451641d98462 0x8de1188494845f 0x3c2034c23100d1 0x8c418940f18462) (w 0x9fe11882a8847f 0x272147c2310711 0x8c40a2409d8462 0xa7e1188308828b)) (q (w 0x72a0a0c2310281 0x9e420a41cb84ee 0x97a0f8c34503e2 0x1f1c63680110056) (w 0xae008802b02d6 0x17bc2fc823194a6 0x9de1f387ca84bf 0x226a151c72f08c9))))) (q (q (q (q (w 0x52405e42a98056 0x15642a98620817b 0xac636588148293 0x47426482c101bd) (w 0x22fc262801c81bf 0x1c0c05e401d919a 0x8c205ec30102b2 0x1824602415981a6)) (q (w 0x231c589852309de 0x226c16588c51192 0x1d7418086f10056 0x97c061876b032a) (w 0x566015823302b2 0x932160c1611029 0xb2c1e3814b056e 0x2052164c15904be))) (q (q (w 0x22fc22781611b42 0x135403084870fe6 0x7e41298e37097a 0xac46088c5119a) (w 0x1d4c17d87470d12 0x97c0ac82a90596 0xac119802b1192 0x56426e82c882b3)) (q (w 0x5660158a5304be 0x46440a802b1afd 0x232415483630f52 0x564467825f118e) (w 0x7e613581598056 0xb02129c5f302b1 0x20dc12988bb0226 0xc0438182f31182)))) (q (q (q (w 0x7e444d8285119a 0x44e015825f118e 0x198450c81a9021d 0x1c0c44d82cb0226) (w 0xac0ac81f90602 0x231c15c80d6821f 0xb2c02485f1117e 0x97c0fc889b02b2)) (q (w 0x1f2a024c02b021e 0x191a06bc09b02ce 0x1d8c2ca81d3030e 0x7b4103821d0f22) (w 0x23142fe88bb087a 0x75c208851501ae 0x20540248e37098a 0x226c344860502c2))) (q (q (w 0x125c3a888cd1182 0xc0437883630f32 0x97c0ac88c703f2 0x2f2024c02b021e) (w 0x17c43a988c50352 0x19843f984d5017b 0x2334165810f0092 0xac12f815903f2)) (q (w 0x301413c82bc8093 0x1a7419e85c9082a 0x47c14140d78d42 0x7d40d4801a821f) (w 0x20dc46388c51626 0x524061876b0eba 0x6e0ca8a33050a 0xaa4344825f0056)))))) (q (q (q (q (q (w 0x18441f1411383f2 0x52c15b82b507ae 0xb2c3a98113078e 0x126024815904be) (w 0x1dac46382c301ad 0x17c402440d78186 0x1a2c602404982b2 0x46c589801b082a)) (q (w 0xa14061876b118e 0x97c01581f90552 0x39a403d817c8037 0x17cc45d84d11ae2) (w 0x1840f88e3701b6 0xd8c3d487530596 0x1dac0ca875d0e06 0x6a437884ef0186))) (q (q (w 0x233c18086cd04f6 0xaa446381f50662 0x97c024802b118a 0x6e00d815903f2) (w 0x22fc678809b0561 0x231446786cd0036 0x7e4154802b118e 0x97c02483010de2)) (q (w 0x14e200dc1590be2 0x1260dd8463015a 0x2212030c4490411 0x2fb204dc01b0056) (w 0x2b6079808302c6 0x2324226804f0f96 0x35404c404f8056 0x233458981f50476)))) (q (q (q (w 0xac44d88c7118a 0x34c0ca875d0bf2 0x35601582468133 0x1c40458d7700e6) (w 0x1bc42fc802b0132 0x13b204cc0d30602 0x36e191811104f2 0x57a089c0f7134a)) (q (w 0xfa42da40db81b6 0x132c45f83af0b9a 0x1fcc1da803d026e 0x3b407381e9138a) (w 0x44c71b80db01a2 0x232446088371136 0x35446688c5118e 0x1dac17d873b0bf2))) (q (q (w 0x26c069802b0186 0x1c404583048237 0xbc0ce804e823f 0x47c08d8003000a) (w 0x22e446383010de2 0x1d4c069802b1136 0x17cc04c809b0bf2 0xb4c3da402f8bfa)) (q (w 0x66c0ae8080809f 0x21c11680250426 0x336454f80a48133 0x90410d80c6814b) (w 0x6140c18170818f 0xe4c0438137018e 0x13c25040c783ba 0x131c23a404f818e))))) (q (q (q (q (w 0x39c4e287f3026e 0x36c71b80d101da 0xac463811f0226 0x1bc417d873b010e) (w 0x26c01780d30602 0x5ca063c2a90bf2 0x276404c84df0246 0x83407b84f70426)) (q (w 0x34c00d802b009e 0x252200dc02f010e 0x231c46781190366 0x1ea4015889b1192) (w 0x1d4c04d801b06c6 0x9da00dc0c70bf2 0xbe14584c7089a 0x11a00dc5fd0035))) (q (q (w 0x17cc00d404f8256 0x13da04cc2310037 0x55c280846f00a6 0xb8c0f94053820a) (w 0x212405a8840818f 0x13e02788be81a7 0x26206dc5f10131 0x42cf411384d6)) (q (w 0x26407b82f7033e 0x2b7a000c02b1136 0x200208cc01b0056 0x2d63fb87fb016a) (w 0x23617d873b0119 0x5e208cc1630231 0x3c400082f7085a 0xac00d88bb01ee)))) (q (q (q (w 0x14140e0844a8003 0xc7c0cf80cf08a2 0x2541f2800101d6 0xac06a88c70556) (w 0x6d455b83010de2 0x26c089825f0036 0x1b2000c0990be2 0x5cc1ce8b21018a)) (q (w 0x6b40118b490636 0x3c6c68a84bb05ba 0x3dc278816f08f2 0x400d809b0056) (w 0x31c03140238232 0x10ec1f285150152 0x13140eb82bf0146 0x2314075843d03f6))) (q (q (w 0x230445d88cd102a 0x38dc00d802b106e 0xbec39d83630e96 0x8c08c809904d6) (w 0x2b3a011c0010136 0x22ec4668033015a 0x6c04d80230056 0x74445f402381b6)) (q (w 0x6c015889b1176 0x5bc1078f1a80c7 0x12f4026406d81ee 0xf1c06b810504d2) (w 0x10a444d81dd0276 0x44c22087cb0232 0xac2f7801b1176 0x8c000809b00d6))))))) (q (q (q (q (q (q (w 0xab410b404d8132 0x10ec11384c3097e 0xdc13187b10502 0x46440a804d119e) (w 0xd8c18087a90d9a 0x44c2f788bb0cca 0x1ac0368e370056 0x8c04d80990be2)) (q (w 0x18a000c01b0002 0x22ec08980010da2 0x2642f7801b0056 0x6e052822c8003) (w 0x6000802b1171 0xa4c0004023851a 0xde1a680008057 0x2026c3570001))) (q (q (w 0x4e4000406386aa 0x1b609a800080d7 0x204cc32f0001 0x494000409b8656) (w 0x29609880008147 0x2054c3370001 0xcd400040ad8672 0x33e1ae8000818f)) (q (w 0x206ac33b0001 0xd4c00040d7846a 0x3c61a7800081b7 0x2082c1ff0001) (w 0xd64000411386b6 0x46e4fe80008233 0x208fc9eb0001 0x6e4000412384ba)))) (q (q (q (w 0x4ae4fa8000824b 0x2098cbf50001 0x3ec00041358632 0x4e6621800081f7) (w 0x209dc1e30001 0xb3c000414994da 0x42608480008297 0x20abca070001)) (q (w 0x384400041598d1a 0x586102800082bb 0x2037c06f0001 0x7640004171844a) (w 0x5f6206800082f3 0x20c2c5930001 0x108c000403f807e 0x66e1178000830f))) (q (q (w 0x20cec2370001 0x4bc00041ad950a 0xee01d8000825f 0x20d9c23f0001) (w 0x98400040ab8156 0x7061d580008373 0x20e8c27f0001 0x7dc00041d3851e)) (q (w 0x766663800083af 0x205cc0b90001 0x95400041a5834a 0x56e0ad800083c7) (w 0x2032c0650001 0x6dc00041e984b2 0x7b62748000836f 0x20f8c3ad0001))))) (q (q (q (q (w 0x6ac00041af835e 0x1fe03f80008357 0x20fac9ef0001 0x5c00040c18182) (w 0x27604e8000802f 0x20fbc2ff0001 0x2a0c0004027804e 0x15602a800083f3)) (q (w 0x20a2c1450001 0x90c00041fb853e 0x1e003800083ff 0x2102cd050001) (w 0x4f400040a7814e 0x9c429082d88003 0x8ac11440cf819e 0x4f60b7820105d2))) (q (q (w 0x4f433182a705f1 0x4f617483cb02de 0x8062ac85570471 0x11a103c287038d) (w 0x143c29c42098a1e 0x46c0e68840841b 0x294036811102fa 0x23cc106881a82fb)) (q (w 0x2062106c90f120e 0x562104c8f50412 0x131c0c440cf819e 0x32e06588ba82b3) (w 0x2d2069c0d30e29 0x144c3fd40b582b2 0x46410a41898882 0x231a031c12f00c6)))) (q (q (q (w 0x17c0e24095812a 0x3c4054405f8912 0x7b40f580948233 0x3cc06983bc812b) (w 0x12f44b240d381a2 0x22140a980c8841f 0x221409088c68427 0x40a090c8c5119a)) (q (w 0x88c2c580c9076a 0x231c29181a904ce 0x40e46288c1119e 0x7142f7800b02fd) (w 0x85e09c81f508da 0x65c0a282bb1da1 0x6d44e580728437 0xde01b81ee80e7))) (q (q (w 0x6e20dac07100e5 0x2640e2805f0c26 0x88a04cc09d017e 0x3c406340bf8422) (w 0x94401b805f042a 0x74c07d81eb00e6 0x56c2d28bc680e7 0x932063c307192a)) (q (w 0x64c273404d809a 0x64e0ad81e70342 0x72c09b81ff0335 0x6e608280688343) (w 0x61a0f3c18103d9 0x9220c3c841087e 0x1f430741ef878a 0x72c0bc81ff82ce)))))) (q (q (q (q (q (w 0x7a40f581b48423 0x65c0bf40a98152 0x5fe0cd81ed038a 0x10240bd4197800a) (w 0x1d4439d8cbb0176 0x1b40c340bb9c6e 0x20c1b9417b814a 0x22145898a90830f)) (q (w 0x5cc04083a9118a 0x294c4ec81cb01d2 0x20611981950eba 0x7c404082111291) (w 0x7b40268059038a 0x294c0e585f902f2 0x94107828a809b 0x27640eb8137063e))) (q (q (w 0x231444289c50352 0x3fc0c180ac8103 0x294c04081ca815b 0x266a026c04d0466) (w 0x13446489c503fe 0x1bc40478140809b 0x57c038808b0602 0x49a040c01f01de)) (q (w 0x57c51984350a0a 0x49413c8d0b032a 0x2c0e585f90276 0x17e40a981028117) (w 0x7c442899b02ce 0x6543ae83010e06 0x72c0408e370116 0x136026823314a6)))) (q (q (q (w 0x1fcc263829b0331 0x221417d873b02a6 0x76c0fe80e51c6e 0xb32026ca53009a) (w 0x444027408181ea 0x4240408e370146 0x136529804d00d6 0x294c040804f1c6d)) (q (w 0x42403580a30222 0x218c2fe8170809f 0x21c0e580f713b2 0x31c25e84748117) (w 0x2764055873b01a2 0x6cc0d0817905f6 0x21c0e585f90bfa 0x23e529804d0116))) (q (q (w 0x2322063c5f90341 0x31c04588bd005e 0x134529808f010e 0x218c02389b6805f) (w 0x28c052811b158a 0xbc088806d00d6 0xbe529804d010e 0x2c0b3809702ad)) (q (w 0x21e2198b10809b 0x57a045c5fd0241 0x22c0eb883905c2 0xbc0e581950eba) (w 0x1fca045c8c914a6 0x38dc4428143163a 0x13c01788cd0116 0x10fc063801c809f))))) (q (q (q (q (w 0x17445e856314a6 0xbc01388c11192 0x76c0c3401d809e 0x76027801d01e6) (w 0x55452980f90391 0x74036806b014a 0x70a00ec02f009e 0xbe04f826d0c2a)) (q (w 0x17c4067851f01bd 0x13c0178172809f 0x57c25680e90072 0x14422585050076) (w 0x7b40f380590096 0x81c139402f803a 0x2a443f980c90766 0x1d744628b130352))) (q (q (w 0x22fc18081950e06 0x20dc46088851176 0x17c424180d101d2 0x72c4e2803d03ae) (w 0x80a01cc02f003a 0x79c0eb81ff0be2 0x740e5802f0072 0x24c2f78124805f)) (q (w 0x74a01cc0ef0be2 0x72c00e802f0bde 0x143408080fc807b 0x37421e821908b2) (w 0x1fdc40087fb1016 0x56405a87e90fde 0x12e17d87470e76 0x1fbc40084471005)))) (q (q (q (w 0x28cc0a781590117 0x12a047ce37032a 0x17c404782790276 0x65451981a30bde) (w 0x13401c8e37007a 0x72c017800b0142 0x82c4b5402f803a 0x1c0c0688129197a)) (q (w 0x3a433085f10602 0x112c01d815f0a0e 0x7b40f3805900a2 0x79a01ec01d0396) (w 0x17c400e408f83ae 0x1dac04780948127 0x24c017803d0186 0x56404587f6805f))) (q (q (w 0x38dc04985ef03a6 0xbc026801d0072 0x17bc00e402f8396 0xc0e5817f0073) (w 0x185a017c02f000a 0x14c062869b1a96 0xb2c07b89a5010a 0xa6c48a403d8be2)) (q (w 0x19402e40338066 0x1bc034815f03f2 0x1540008113007a 0x17c40e581d302f2) (w 0x5cc0858d7c8003 0x20c24d815f03f6 0x33c000800301e6 0xe40e9802f003a)))))))) (q (q (q (q (q (q (q (w 0x17c401940018396 0x34407380650ff2 0x1bc02c815f03f2 0x74c013849b0896) (w 0x18c731812e8067 0xf60f18007009e 0x2c846a580c50afd 0xf41ce84e30636)) (q (w 0x35f40858173016e 0x57c0fd84670046 0x20c1df849b0336 0x4019800301e6) (w 0xbc00e81cb03a6 0x3dc24140018072 0x243c05f890c8047 0x81404681eb1086))) (q (q (w 0x65451981a301a2 0x7041504033833e 0xcc0af807d00a2 0x1bb418384bd02b6) (w 0x1742f880ab0d12 0x72c0d981790046 0x15bc3e940238be2 0x6fc22087db0faa)) (q (w 0x9240ca8a33029e 0x66c0af82790052 0x8c00180f30106 0x8e0e581b30be2) (w 0xce07b85f10905 0x72c01985f102e1 0xce0178001003a 0x34c006810501a9)))) (q (q (q (w 0xbec39d80ed00ca 0xc8c13c8126807b 0xc1c0ca8a33007a 0x72c2f8819305fa) (w 0xbc01c80010046 0x172011c033003a 0x7401780230be2 0x9242f880ca8047)) (q (w 0x3cc0af80710052 0xe40008023000a 0x72000c01d005e 0x66a000c0010be6) (w 0x8e0e581371a16 0x3d4052806b03dd 0x22fc12588c68053 0xe417d87471176))) (q (q (w 0x403580a30222 0x82426381888003 0x1d1c0ea820d008e 0x2017c2fb0ea2) (w 0x3c0c000c01d0be6 0x7d2019c5ef003b 0xe6008821b038a 0x45a01ec5f10039)) (q (w 0x4e402f81eb02d6 0x13e00881cb013a 0x41410a8077006d 0x72c07d807303ce) (w 0x94401b40518022 0x7ac08282150162 0x12f411e40378022 0xc2c0338d69065a))))) (q (q (q (q (w 0x2c2c01b8119001a 0x12640288b9d02ca 0x740b5804f058e 0x72c000803d0066) (w 0x1d440b28034801b 0x5ac006800105f6 0xcc01e801d009e 0x25a006c00102d2)) (q (w 0x2c077815f02d6 0x2e00081cb001a 0x3600881ff03c9 0x72c07d81b903cd) (w 0x341b9401d8022 0x5640b480ae801b 0x74006816b0be2 0xcc008800b1c6e))) (q (q (w 0x17c4025400d8002 0x1340e981a30176 0x654519800d0142 0x2c00b8e3705f6) (w 0x400881cb0066 0x14019817e8017 0x440e5800b0006 0x17bc14b40038002)) (q (w 0x574430817b02fa 0x6040c5818f031a 0x29403680010306 0x2640c8400b8006) (w 0xa545e6400d8022 0x12dc1d4844f03c2 0x19a411e84bd0492 0x5ac019800d1616)))) (q (q (q (w 0xa407a82fb0e8e 0x44400080110396 0xc03580a50146 0x5643fd400b8016) (w 0x17dc017400d808e 0x38dc5858169001a 0x1ac051800b002e 0x400880030222)) (q (w 0xe2005c5f90007 0x87c661400d8be6 0xac03882170122 0x5ac00681e90152) (w 0x36c09c81f503d6 0x72c18086f10006 0x60a006c0010022 0x4dc011819b010e))) (q (q (w 0xc3200ec1fd0396 0x6425e897b02da 0xc0438182fb0ea2 0xb416f81950eba) (w 0x1f8a011c0111986 0x9d44b6844d0a22 0x1d4401680230032 0xa5c0ca875d05f6)) (q (w 0x17f4006801d0022 0x5ac00581690396 0x36000800302ca 0x3600685f30005) (w 0x11412b860d1d7d 0x1bc400f8cc3005a 0x17cc0ca875d0602 0x4a200cc15f00e2)))))) (q (q (q (q (q (w 0x2b1402b829508d2 0x28c03681110236 0x2042fe806b014a 0x72c006806b0016) (w 0x3600180010022 0x7e00881cf13b1 0x44005817f0395 0x4001800d003e)) (q (w 0xa62fe80028047 0x5ac0cd8d0b0031 0xa5c0118003003e 0x44006800b0396) (w 0x7c0cb80290002 0x400881cb0016 0xa22001c00d0006 0x249c40e87fb098e))) (q (q (w 0x5a41b180470e96 0x44403580a31616 0x3400b8e370006 0x5f44e140018002) (w 0xe052806d0e46 0xdd40ef82790379 0x134c024400b80d6 0x22fc145850d099e)) (q (w 0x1d1c381843b0016 0x23140d482fb0602 0x43c2f888cf0ea6 0x43d788c714a6) (w 0x127c0e588bb1182 0x1ebc05e8a52801b 0x3433088cd09aa 0x22143f981cb0002)))) (q (q (q (w 0x294c2f882b2801b 0x38dc26381531176 0x294a006c7f3001a 0x19ec08e81730bca) (w 0x6ac0038185058a 0x9c09182e5035e 0x3406b81f701ee 0x1ac0db40078002)) (q (w 0x1d4c14c80c101a2 0x294c2f785f1118a 0x400388bd098e 0x1e00687f31176) (w 0x6c475580750781 0x9c09182e5000a 0x1606b81f701ee 0x14540f980eb0545))) (q (q (w 0x10f42f8843b0a1e 0x58c40a8a530252 0xbec220873b0f96 0x13543d78005117a) (w 0x22ec4608007119a 0x16000800d0fe6 0x16414881510291 0x9140d382a51646)) (q (w 0xa92003c06b02de 0x36035814907e2 0x88412d80d1049d 0x1a840e885e104f2) (w 0x72c010826f0d46 0x6a40a340198002 0x221446488c5119a 0x17f400240218fe6))))) (q (q (q (q (w 0x254c09f89208047 0x17e400240279512 0x6c6948d3e8053 0x4ac05181090136) (w 0x58401289f902be 0x72c0ee83c7045a 0x6e3a98001084a 0x66c71b82790425)) (q (w 0x72c03581370016 0x1421280b9110a 0x1434030400b8002 0x1ea446080010516) (w 0x231c2e588bf06c6 0x6c33288c9119e 0x6a40a6800a8037 0x2e444288c50036))) (q (q (w 0xa43a981cb084a 0x400285f30046 0x23240998e368017 0x2e444286610042) (w 0x23340008005084a 0x72c01188c50016 0x250a002c0050be6 0x512005c801020e)) (q (w 0x6e00281cb034a 0x9e4176811f03a1 0x860e580c90166 0x8e00285ef0219) (w 0x5c0b2816b0199 0xae00280299c6e 0xbe00285f10f05 0x36c0ee83cb1a7d)))) (q (q (q (w 0x740034033855e 0x118a003c00100d6 0x6ec0e684cf022a 0x110421d87d50f7e) (w 0x19ac547401d87aa 0x4640828021015a 0x747038e0501e2 0x5ac6b48d6b0402)) (q (w 0x4a436384bd0e6a 0x4d414b8011032a 0x1c585807f093e 0x5943a98033055e) (w 0xbc00080050322 0x23d2010c0230396 0x113c100801d01c6 0x5ac5d286691ad6))) (q (q (w 0x4a40018741097a 0x84088849f0186 0xabc0038b0b052e 0x8c01787530066) (w 0xe000800502ca 0x5dc31a82651e95 0x5ac0ce89d9004a 0x1d4c0e5829703fa)) (q (w 0x405381651616 0xf0c0b58014803b 0x1fc094844d097a 0x1d4c00e806d0002) (w 0x405381651616 0x1c00185f3002b 0x40b282af0066 0x8c0178753000a))))))) (q (q (q (q (q (w 0x1e00280290007 0x9e4068827d0191 0x5ac0ce819b03b6 0x1b1c0358137003b) (w 0x72c011802f032a 0x400280070be6 0x72c00f801c8043 0x3643a2401d8002)) (q (w 0x9e40b5802d0192 0x9c00e80a50856 0x1b1c00385f30042 0xc00b8e37032a) (w 0x44000802f0ea6 0xe0e580050046 0x4f2003cf030009 0x44000800d01b6))) (q (q (w 0x184c176814a801b 0x6606d81310032 0x22400c816b00b5 0x140b28007001a) (w 0x8c001802f0ea6 0x6a40de40078002 0x2c13c82211e76 0x36c00d803f04de)) (q (w 0x1d4c0e581950d8e 0x17cc0118003005e 0x2e0008005000e 0x17cc005813d0029) (w 0x40178753000e 0x1401180030022 0xff40ed819c800f 0xec035802b004a)))) (q (q (q (w 0x4a42838b0b035a 0xc00380170ff2 0x40b281cb0046 0x33a40534003800a) (w 0x40b587c7089a 0x600180050022 0x38dc44c84c70501 0x20443f78001002e)) (q (w 0x1400881650006 0x2001cb1d0003 0xc2f98adf02ce 0xc0b480008007) (w 0x2001c0090003 0xe3400040058722 0x260078000800f 0x2005c0130001))) (q (q (w 0x20ec000400d871e 0x4646d8000801f 0x2c469843f0e35 0x4e00480010006) (w 0x6ec070829d0251 0x58c4708ac50082 0x10ec21e87470be2 0xfac17d84410086)) (q (w 0x17bc47181d911b2 0x3c00888d30026 0x400580030012 0x238200ac00d000a) (w 0xfac00a81750be2 0x238c46981d911b2 0x400280130bde 0x4540e34015801a))))) (q (q (w 0x1fd440b82730062 0x2364469816702c6 0x4008800f03b2 0x1e403d800d000a) (w 0x244698015025a 0x9ac000800b0006 0x1c59880058026 0x17cc4734007801a)) (w 0x140038043089a 0x30002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h32 h40 h48 h55 h59 h61 h79 h80 h95 h111 h112 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577436 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3934,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1058,Z1898,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z330,Z4033,Z330,Z330⟩,Z1245,(R u34 Z2119 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z573,Z4111,Z573,Z573⟩,Z1426,(R (R Z2326 u111 111) u125 125),Z3578⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1654 u95 95) u128 128),(R u119 Z2639 119),Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3955,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1108 82),(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z406,Z4053,Z406,Z406⟩,Z1283,Z2172,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u79 Z645 79),Z4129,(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z1469 u61 61),Z2365,Z3641⟩,⟨Z922,(R u98 Z1737 98),Z2690,Z3862⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3994,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1158,(R u48 (R u40 Z2020 40) 48),Z2977⟩,⟨⟨(R u65 Z450 65),(R Z4071 u32 32),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1329 82),Z2227,Z3325⟩,⟨⟨Z671,Z4155,Z671,Z671⟩,Z1507,(R u48 (R Z2458 u16 16) 48),Z3735⟩,⟨Z966,Z1789,Z2736,Z3896⟩⟩,⟨⟨⟨Z261,Z4016,Z261,Z261⟩,Z1216,Z2086,Z3016⟩,⟨⟨Z541,Z4092,Z541,Z541⟩,(R Z1388 u95 95),(R Z2271 u112 112),Z3489⟩,⟨(R u80 (R u79 Z804 79) 80),Z1540,(R u98 (R u82 Z2587 82) 98),Z3791⟩,⟨(R u82 Z1009 82),(R u98 Z1841 98),Z2793,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3938,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1070,Z1905,Z2872⟩,⟨⟨(R u79 Z334 79),Z4037,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1256,(R u34 Z2134 34),Z3177⟩,⟨⟨(R u80 Z603 80),Z4116,(R u80 Z603 80),(R u80 Z603 80)⟩,Z1430,(R u48 Z2330 48),Z3593⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1668 1) 34),Z2653,Z3837⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3959,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1119 82),(R u40 Z1962 40),Z2948⟩,⟨⟨(R u1 Z421 1),Z4058,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1290 18),(R Z2196 u59 59),(R u63 Z3236 63)⟩,⟨⟨Z650,Z4142,Z650,Z650⟩,Z1478,(R Z2377 u112 112),Z3682⟩,⟨Z935,Z1746,Z2697,Z3873⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3998,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u119 Z1168 119),(R u48 (R u40 Z2028 40) 48),Z2991⟩,⟨⟨(R Z507 u66 66),(R Z4075 u32 32),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1337,Z2232,Z3335⟩,⟨⟨(R Z695 u16 16),Z4159,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1519,Z2512,Z3756⟩,⟨(R u18 Z971 18),Z1794,Z2753,Z3902⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4020,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1224,Z2093,Z3087⟩,⟨⟨(R u79 Z545 79),Z4098,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1392 u95 95) u123 123),Z2283,Z3538⟩,⟨(R u80 (R u79 Z809 79) 80),Z1546,Z2610,Z3801⟩,⟨Z1021,Z1860,Z2800,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3944,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1075,(R u40 (R u34 Z1916 34) 40),(R u119 Z2886 119)⟩,⟨⟨(R u79 Z343 79),Z4043,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1265,(R u98 Z2152 98),(R Z3200 u61 61)⟩,⟨⟨Z618,Z4120,Z618,Z618⟩,Z1439,Z2336,Z3606⟩,⟨(R u82 Z906 82),(R u98 (R u65 Z1694 65) 98),Z2664,Z3847⟩⟩,⟨⟨⟨Z139,Z3984,Z139,Z139⟩,Z1129,(R u119 Z1996 119),(R Z2962 u123 123)⟩,⟨⟨Z429,Z4062,Z429,Z429⟩,(R u18 Z1303 18),Z2211,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z656 79),Z4147,(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z1494 u95 95),(R u63 (R u48 Z2385 48) 63),Z3703⟩,⟨Z951,Z1763,(R (R Z2721 u55 55) u61 61),Z3880⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4006,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1182,Z2065,Z2997⟩,⟨⟨Z512,Z4079,Z512,Z512⟩,(R Z1363 u59 59),(R u48 Z2240 48),Z3375⟩,⟨⟨(R u80 Z713 80),Z4163,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1529,Z2539,Z3762⟩,⟨(R u18 Z983 18),(R u40 (R u34 Z1800 34) 40),Z2761,Z3906⟩⟩,⟨⟨⟨Z300,Z4024,Z300,Z300⟩,Z1229,Z2106,(R Z3094 u59 59)⟩,⟨⟨Z554,Z4102,Z554,Z554⟩,Z1402,(R Z2300 u61 61),Z3543⟩,⟨(R u80 Z820 80),Z1552,(R (R Z2620 u55 55) u59 59),Z3808⟩,⟨Z1032,Z1874,(R u127 (R u119 Z2837 119) 127),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3949,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1087 18),(R u98 Z1936 98),Z2912⟩,⟨⟨Z356,Z4049,Z356,Z356⟩,Z1274,(R u98 Z2160 98),Z3222⟩,⟨⟨Z628,Z4125,Z628,Z628⟩,Z1444,Z2361,Z3633⟩,⟨(R u82 Z912 82),(R u98 Z1731 98),Z2678,Z3858⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3988 u32 32),(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1153 u55 55),(R (R Z2006 u104 104) u111 111),Z2968⟩,⟨⟨(R u65 Z443 65),(R Z4066 u32 32),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1322 82),(R (R Z2221 u111 111) u123 123),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u79 Z660 79),Z4151,(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z1498 u125 125),(R u63 Z2396 63),Z3721⟩,⟨Z962,Z1769,(R u119 Z2727 119),Z3884⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4012,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1210,Z2076,Z3007⟩,⟨⟨Z522,Z4084,Z522,Z522⟩,Z1369,Z2253,Z3452⟩,⟨⟨(R u80 (R u79 Z752 79) 80),Z4167,(R u80 (R u79 Z752 79) 80),(R u80 (R u79 Z752 79) 80)⟩,Z1534,(R u34 (R u18 Z2561 18) 34),Z3784⟩,⟨(R u82 Z999 82),(R u98 Z1828 98),Z2779,Z3911⟩⟩,⟨⟨⟨Z316,Z4029,Z316,Z316⟩,Z1235,Z2114,Z3113⟩,⟨⟨Z558,Z4107,Z558,Z558⟩,Z1421,Z2311,Z3572⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1574 u15 15) u32 32),(R u119 Z2627 119),Z3817⟩,⟨Z1043,Z1887,(R u127 (R u119 Z2846 119) 127),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3935,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,Z1901,(R u119 Z2855 119)⟩,⟨⟨(R u79 Z331 79),Z4034,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1247,(R u34 Z2122 34),(R Z3121 u123 123)⟩,⟨⟨Z575,Z4112,Z575,Z575⟩,Z1427,(R Z2327 u125 125),Z3579⟩,⟨(R u82 (R u65 Z864 65) 82),Z1659,(R Z2644 u123 123),Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3956,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1109 82),(R Z1955 u104 104),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z414 1),Z4054,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1285,(R Z2191 u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u79 Z646 79),Z4130,(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z1470 u61 61),Z2374,Z3642⟩,⟨Z924,(R u98 Z1739 98),Z2691,Z3863⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3995,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u119 Z1159 119),(R u40 Z2021 40),Z2978⟩,⟨⟨(R u65 Z452 65),(R Z4072 u32 32),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1331 82),(R u48 Z2228 48),Z3327⟩,⟨⟨Z681,Z4156,Z681,Z681⟩,Z1508,Z2488,Z3737⟩,⟨Z967,Z1790,(R u119 Z2738 119),Z3899⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4017,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1217,Z2088,Z3017⟩,⟨⟨Z542,Z4094,Z542,Z542⟩,(R (R Z1389 u95 95) u123 123),(R Z2275 u112 112),Z3495⟩,⟨(R u80 (R u79 Z805 79) 80),Z1541,Z2594,Z3794⟩,⟨(R u82 Z1010 82),(R Z1850 u104 104),Z2794,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3939,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1071,(R u40 (R u34 Z1906 34) 40),(R u40 Z2875 40)⟩,⟨⟨(R u79 Z335 79),Z4038,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1260,(R u98 Z2145 98),Z3195⟩,⟨⟨(R u80 Z610 80),Z4117,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1433,(R u48 Z2331 48),Z3594⟩,⟨(R u82 Z901 82),(R u34 (R u1 Z1669 1) 34),Z2654,Z3839⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3960,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1120 82),(R u40 Z1965 40),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4059,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1293 18),Z2198,(R u63 Z3246 63)⟩,⟨⟨Z651,Z4144,Z651,Z651⟩,Z1479,(R Z2378 u112 112),Z3684⟩,⟨Z936,Z1751,Z2699,Z3874⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4003,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u119 Z1171 119),(R u48 (R u40 Z2029 40) 48),Z2992⟩,⟨⟨(R Z509 u66 66),(R Z4076 u32 32),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1341,Z2233,Z3337⟩,⟨⟨(R u80 Z699 80),Z4160,(R u80 Z699 80),(R u80 Z699 80)⟩,Z1520,Z2525,Z3758⟩,⟨(R u18 Z972 18),Z1795,Z2755,(R Z3903 u32 32)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4021,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1226,Z2096,Z3091⟩,⟨⟨Z548,Z4099,Z548,Z548⟩,(R (R Z1393 u95 95) u123 123),Z2285,Z3539⟩,⟨(R u80 (R u79 Z811 79) 80),Z1547,(R (R Z2615 u55 55) u59 59),Z3803⟩,⟨Z1023,Z1866,Z2802,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3945,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,(R u40 (R u34 Z1917 34) 40),(R u119 Z2889 119)⟩,⟨⟨(R u79 Z344 79),Z4044,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1267,(R u98 Z2154 98),(R Z3201 u61 61)⟩,⟨⟨Z624,Z4121,Z624,Z624⟩,Z1440,Z2339,Z3613⟩,⟨(R u82 Z907 82),(R u98 (R u65 Z1695 65) 98),Z2665,Z3848⟩⟩,⟨⟨⟨Z186,Z3985,Z186,Z186⟩,Z1146,Z1997,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z437 65),Z4063,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1306 18),(R (R Z2217 u111 111) u123 123),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u79 Z657 79),Z4148,(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R Z1495 u95 95) u125 125),(R u63 (R u48 Z2388 48) 63),Z3716⟩,⟨Z952,Z1765,(R (R Z2722 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4008,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1185,Z2067,Z2998⟩,⟨⟨Z515,Z4080,Z515,Z515⟩,(R Z1364 u59 59),(R u48 Z2241 48),Z3397⟩,⟨⟨Z716,Z4164,Z716,Z716⟩,Z1530,(R u34 (R u18 Z2551 18) 34),Z3763⟩,⟨(R u18 Z985 18),(R u34 Z1802 34),Z2762,Z3907⟩⟩,⟨⟨⟨Z303,Z4026,Z303,Z303⟩,Z1230,Z2109,(R Z3096 u59 59)⟩,⟨⟨(R u79 Z555 79),Z4103,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1403,(R Z2302 u61 61),Z3553⟩,⟨(R (R u80 Z829 80) u112 112),(R u63 Z1566 63),(R u119 Z2621 119),Z3809⟩,⟨Z1037,Z1880,(R u127 (R u119 Z2840 119) 127),(R Z3925 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3950,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1089 18),(R u98 Z1937 98),Z2921⟩,⟨⟨(R u40 Z363 40),(R Z4050 u32 32),(R u40 Z363 40),(R u40 Z363 40)⟩,Z1277,(R u98 Z2161 98),Z3223⟩,⟨⟨Z637,Z4126,Z637,Z637⟩,Z1446,Z2362,Z3635⟩,⟨(R u82 Z914 82),(R u98 Z1732 98),Z2681,Z3859⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3990,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1154 u55 55),(R u48 (R u40 Z2013 40) 48),Z2969⟩,⟨⟨(R u65 Z446 65),(R Z4067 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),Z3317⟩,⟨⟨Z663,Z4152,Z663,Z663⟩,(R (R Z1499 u95 95) u125 125),(R u63 Z2399 63),Z3722⟩,⟨Z963,Z1777,(R u119 Z2729 119),Z3885⟩⟩,⟨⟨⟨Z244,Z4013,Z244,Z244⟩,Z1211,Z2077,Z3010⟩,⟨⟨Z528,Z4089,Z528,Z528⟩,Z1370,Z2257,Z3456⟩,⟨(R u80 (R u79 Z755 79) 80),Z1535,(R u98 (R u82 Z2577 82) 98),Z3786⟩,⟨(R u82 Z1000 82),(R u98 Z1829 98),Z2781,Z3912⟩⟩,⟨⟨⟨Z319,Z4030,Z319,Z319⟩,Z1236,Z2115,Z3117⟩,⟨⟨Z562,Z4108,Z562,Z562⟩,Z1423,Z2320,Z3574⟩,⟨(R u18 (R u1 Z838 1) 18),(R u80 Z1644 80),(R u119 Z2632 119),Z3823⟩,⟨Z1044,Z1892,(R u127 (R u119 Z2847 119) 127),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,Z1903,Z2859⟩,⟨⟨Z332,(R Z4035 u32 32),Z332,Z332⟩,Z1248,(R u34 Z2125 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u80 Z597 80),Z4113,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1428,(R (R Z2328 u111 111) u125 125),Z3589⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1663 1) 34),Z2647,Z3833⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3957,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1113 82),Z1958,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4055,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1286,(R Z2193 u59 59),(R Z3229 u128 128)⟩,⟨⟨(R u79 Z647 79),Z4131,(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1471 u61 61),Z2375,Z3644⟩,⟨Z926,(R u98 Z1742 98),Z2693,Z3866⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3996,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u119 Z1162 119),(R u48 (R u40 Z2025 40) 48),Z2989⟩,⟨⟨Z455,(R Z4073 u32 32),Z455,Z455⟩,(R u82 Z1332 82),(R u48 Z2229 48),Z3328⟩,⟨⟨(R Z693 u16 16),Z4157,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1509,Z2499,Z3738⟩,⟨Z969,Z1792,(R u119 Z2739 119),Z3900⟩⟩,⟨⟨⟨Z276,Z4018,Z276,Z276⟩,Z1222,Z2089,Z3071⟩,⟨⟨(R u79 Z543 79),Z4095,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1390 u95 95) u123 123),Z2276,Z3496⟩,⟨(R u80 (R u79 Z806 79) 80),Z1542,Z2597,Z3799⟩,⟨(R u82 Z1011 82),Z1852,Z2795,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3942,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1072,(R u34 Z1910 34),(R u40 Z2878 40)⟩,⟨⟨(R u79 Z340 79),Z4039,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1262,(R u98 Z2148 98),(R Z3198 u61 61)⟩,⟨⟨Z611,Z4118,Z611,Z611⟩,Z1436,(R u48 Z2332 48),Z3595⟩,⟨(R u82 Z902 82),(R u98 (R u65 Z1689 65) 98),Z2655,Z3840⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3981,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1121 82),Z1971,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),Z4060,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1297 18),Z2200,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z652,Z4145,Z652,Z652⟩,Z1481,(R Z2379 u112 112),Z3686⟩,⟨Z937,Z1752,Z2700,Z3875⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4004,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u119 Z1174 119),(R u48 (R u40 Z2031 40) 48),Z2994⟩,⟨⟨(R Z510 u66 66),(R Z4077 u32 32),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1342,(R u48 Z2235 48),Z3339⟩,⟨⟨(R u80 Z701 80),Z4161,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1527,Z2537,Z3759⟩,⟨(R u18 Z974 18),Z1796,Z2756,Z3904⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4022,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1227,Z2102,(R Z3092 u59 59)⟩,⟨⟨(R u79 Z550 79),Z4100,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1394,(R Z2297 u61 61),Z3540⟩,⟨(R u80 Z815 80),Z1549,(R (R Z2616 u55 55) u59 59),Z3805⟩,⟨Z1025,Z1867,Z2804,Z3922⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3946 u32 32),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1077 18),(R u40 (R u34 Z1918 34) 40),(R u119 Z2892 119)⟩,⟨⟨(R u79 Z346 79),Z4046,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1268,(R u98 Z2157 98),Z3220⟩,⟨⟨Z625,Z4122,Z625,Z625⟩,Z1441,(R u48 Z2342 48),Z3620⟩,⟨(R u82 Z909 82),(R u34 (R Z1729 u2 2) 34),Z2670,Z3849⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3986,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1151 u55 55),(R u119 Z2000 119),Z2965⟩,⟨⟨(R u65 Z440 65),Z4064,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1316 82),(R Z2218 u111 111),(R u63 Z3269 63)⟩,⟨⟨(R u79 Z658 79),Z4149,(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R Z1496 u95 95) u125 125),(R u63 (R u48 Z2390 48) 63),Z3718⟩,⟨Z960,Z1766,(R (R Z2724 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4009,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1189,Z2070,Z3003⟩,⟨⟨Z520,Z4082,Z520,Z520⟩,(R Z1366 u59 59),(R u48 Z2242 48),Z3410⟩,⟨⟨Z722,Z4165,Z722,Z722⟩,Z1532,(R u34 (R u18 Z2557 18) 34),Z3764⟩,⟨(R u82 Z997 82),(R u40 (R u34 Z1810 34) 40),Z2767,Z3908⟩⟩,⟨⟨⟨Z306,Z4027,Z306,Z306⟩,Z1231,Z2111,Z3111⟩,⟨⟨(R u79 Z556 79),Z4104,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1404,Z2307,Z3560⟩,⟨Z830,(R u63 Z1568 63),Z2623,Z3810⟩,⟨Z1038,Z1882,(R u127 (R u119 Z2841 119) 127),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3951,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1103 82),(R u98 Z1948 98),Z2922⟩,⟨⟨(R Z374 u16 16),Z4051,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1280,(R u98 Z2163 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z638,Z4127,Z638,Z638⟩,Z1447,Z2363,Z3637⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1735 98),Z2682,Z3860⟩⟩,⟨⟨⟨Z194,Z3992,Z194,Z194⟩,(R Z1155 u55 55),(R u48 (R u40 Z2016 40) 48),Z2971⟩,⟨⟨(R u65 Z447 65),(R Z4068 u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1325 82),Z2223,Z3318⟩,⟨⟨Z664,Z4153,Z664,Z664⟩,Z1500,(R u48 (R u40 Z2446 40) 48),Z3724⟩,⟨Z964,Z1780,(R u119 Z2730 119),Z3886⟩⟩,⟨⟨⟨Z247,Z4014,Z247,Z247⟩,Z1213,Z2080,Z3013⟩,⟨⟨Z532,Z4090,Z532,Z532⟩,Z1375,Z2258,Z3458⟩,⟨(R u79 Z761 79),Z1536,(R u98 (R u82 Z2583 82) 98),Z3787⟩,⟨(R u82 Z1007 82),(R u98 Z1839 98),Z2787,Z3913⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4031,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1239,Z2116,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z565,Z4109,Z565,Z565⟩,Z1424,(R (R Z2323 u111 111) u125 125),Z3575⟩,⟨(R u18 (R u1 Z840 1) 18),(R u80 Z1646 80),(R u119 Z2633 119),Z3826⟩,⟨Z1051,Z1893,(R u127 (R u119 Z2849 119) 127),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3937,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1069,Z1904,(R u40 Z2871 40)⟩,⟨⟨Z333,Z4036,Z333,Z333⟩,Z1251,(R u34 Z2131 34),(R Z3123 u128 128)⟩,⟨⟨(R u80 Z598 80),Z4114,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1429,Z2329,Z3591⟩,⟨(R u18 Z891 18),(R u34 (R u1 Z1666 1) 34),Z2652,Z3835⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3958,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1115 82),(R u40 Z1959 40),Z2947⟩,⟨⟨(R u1 Z420 1),Z4057,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1288,(R Z2195 u59 59),(R u63 Z3235 63)⟩,⟨⟨(R u79 Z648 79),Z4132,(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z1473 u61 61),(R Z2376 u112 112),Z3661⟩,⟨Z934,(R u98 (R Z1745 u66 66) 98),Z2696,Z3868⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3997,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1167,(R u48 (R u40 Z2026 40) 48),Z2990⟩,⟨⟨Z460,(R Z4074 u32 32),Z460,Z460⟩,(R u82 Z1334 82),(R u48 Z2230 48),Z3333⟩,⟨⟨(R Z694 u16 16),Z4158,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1510,Z2511,Z3739⟩,⟨Z970,Z1793,(R Z2751 u125 125),Z3901⟩⟩,⟨⟨⟨Z281,(R Z4019 u32 32),Z281,Z281⟩,Z1223,Z2091,Z3085⟩,⟨⟨(R u79 Z544 79),Z4096,(R u79 Z544 79),(R u79 Z544 79)⟩,(R Z1391 u123 123),Z2281,Z3517⟩,⟨(R u80 (R u79 Z808 79) 80),Z1545,Z2598,Z3800⟩,⟨(R u82 Z1012 82),Z1854,Z2799,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3943,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1074,(R u34 Z1911 34),(R Z2881 u55 55)⟩,⟨⟨(R u79 Z341 79),Z4040,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1264,(R u98 Z2151 98),(R Z3199 u61 61)⟩,⟨⟨Z615,Z4119,Z615,Z615⟩,Z1438,(R u48 Z2333 48),Z3596⟩,⟨(R u82 Z903 82),(R u98 (R u65 Z1692 65) 98),Z2656,Z3841⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3982,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1126,(R Z1984 u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4061,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1299 18),Z2205,(R u63 Z3265 63)⟩,⟨⟨Z654,Z4146,Z654,Z654⟩,Z1490,(R Z2381 u112 112),Z3697⟩,⟨Z948,Z1754,Z2710,Z3879⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4005,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1176 u95 95),Z2064,Z2995⟩,⟨⟨(R Z511 u66 66),(R Z4078 u32 32),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1344,(R u48 Z2236 48),Z3341⟩,⟨⟨(R u80 Z711 80),Z4162,(R u80 Z711 80),(R u80 Z711 80)⟩,Z1528,Z2538,Z3760⟩,⟨(R u18 Z981 18),Z1799,Z2757,Z3905⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4023,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1228,Z2103,(R Z3093 u59 59)⟩,⟨⟨(R u79 Z551 79),Z4101,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1397,(R Z2299 u61 61),Z3542⟩,⟨(R u80 Z817 80),Z1551,(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨Z1027,Z1872,(R u127 (R u119 Z2834 119) 127),Z3923⟩⟩⟩,⟨⟨⟨⟨Z88,Z3948,Z88,Z88⟩,(R u18 Z1081 18),(R u34 Z1922 34),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z349,Z4048,Z349,Z349⟩,Z1273,(R u98 Z2158 98),Z3221⟩,⟨⟨Z626,Z4123,Z626,Z626⟩,Z1442,(R u48 Z2345 48),Z3632⟩,⟨(R u82 Z910 82),(R u98 Z1730 98),Z2673,Z3854⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z3987 u32 32),(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1152 u55 55),(R u119 Z2003 119),Z2966⟩,⟨⟨(R u65 Z441 65),(R Z4065 u32 32),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1319 82),(R (R Z2219 u111 111) u123 123),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u79 Z659 79),Z4150,(R u79 Z659 79),(R u79 Z659 79)⟩,(R (R Z1497 u95 95) u125 125),(R u63 Z2394 63),Z3719⟩,⟨Z961,Z1768,(R (R Z2726 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4010,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1192,Z2074,Z3004⟩,⟨⟨Z521,Z4083,Z521,Z521⟩,(R Z1367 u59 59),Z2252,Z3445⟩,⟨⟨(R u80 (R u79 Z751 79) 80),Z4166,(R u80 (R u79 Z751 79) 80),(R u80 (R u79 Z751 79) 80)⟩,Z1533,(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨(R u82 Z998 82),(R u98 Z1827 98),Z2768,Z3910⟩⟩,⟨⟨⟨Z310,Z4028,Z310,Z310⟩,Z1234,Z2112,Z3112⟩,⟨⟨(R u79 Z557 79),Z4106,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1414,Z2309,Z3561⟩,⟨(R u18 (R u1 Z833 1) 18),(R u63 Z1571 63),(R u119 Z2626 119),Z3813⟩,⟨Z1039,Z1886,(R u127 (R u119 Z2843 119) 127),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3954,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1107 82),(R u98 Z1949 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z402 u104 104),Z4052,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1282,Z2170,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z639 u15 15),Z4128,(R Z639 u15 15),(R Z639 u15 15)⟩,Z1464,Z2364,Z3639⟩,⟨Z917,(R u98 Z1736 98),Z2683,Z3861⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3993,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1156,(R u48 (R u40 Z2019 40) 48),Z2972⟩,⟨⟨(R u65 Z449 65),(R Z4069 u32 32),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1328 82),(R u48 Z2224 48),Z3321⟩,⟨⟨Z669,Z4154,Z669,Z669⟩,Z1506,(R u48 (R u40 Z2449 40) 48),Z3733⟩,⟨Z965,Z1781,Z2733,Z3895⟩⟩,⟨⟨⟨Z249,Z4015,Z249,Z249⟩,Z1214,Z2083,Z3015⟩,⟨⟨(R u79 Z539 79),Z4091,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1381,Z2259,Z3488⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1539,(R u98 (R u82 Z2586 82) 98),Z3789⟩,⟨(R u82 Z1008 82),(R u98 Z1840 98),Z2788,Z3914⟩⟩,⟨⟨⟨Z329,Z4032,Z329,Z329⟩,Z1242,Z2117,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z568,Z4110,Z568,Z568⟩,Z1425,(R (R Z2325 u111 111) u125 125),Z3577⟩,⟨(R u82 (R u65 Z859 65) 82),(R u80 Z1649 80),Z2636,Z3829⟩,⟨Z1057,Z1894,(R u127 (R u119 Z2850 119) 127),Z3933⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
