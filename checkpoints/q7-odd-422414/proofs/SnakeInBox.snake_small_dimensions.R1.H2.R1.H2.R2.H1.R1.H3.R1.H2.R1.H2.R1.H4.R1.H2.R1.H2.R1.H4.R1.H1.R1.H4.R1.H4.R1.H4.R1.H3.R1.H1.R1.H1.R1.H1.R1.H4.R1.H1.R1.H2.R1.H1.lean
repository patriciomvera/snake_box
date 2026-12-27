import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11879702701) (lf 14564384919) (lf 3383707)) (node (lf 96217938911367) (lf 102816283967642) (lf 123709890977949) (lf 3359067)) (node (lf 120407194837147) (lf 15638143177) (lf 132506789404873) (lf 133050571571216)) (node (lf 1384489) (lf 53331750395921) (lf 134706483716275) (lf 119861129461846))) (node (node (lf 13355901063) (lf 63225878454323) (lf 6510288921) (lf 3309861)) (node (lf 10403094675) (lf 139100906021037) (lf 6376087639) (lf 3457383)) (node (lf 1286173) (lf 129207314800843) (lf 129207784521898) (lf 102265050841116)) (node (lf 58827831894059) (lf 132506252353737) (lf 139104664330421) (lf 133055940280416))) (node (node (lf 10403045515) (lf 12148170901) (lf 12765570287955625001034) (lf 3391803)) (node (lf 47830836387863) (lf 47834058006599) (lf 123709823844560) (lf 3391859)) (node (lf 87421510402190) (lf 14832738507) (lf 139104396091597) (lf 123155906297886)) (node (lf 7315234859) (lf 120410953392339) (lf 14020102025498824900668) (lf 7315234859))) (node (node (lf 25840603750411) (lf 33539064487963) (lf 68725987057755) (lf 3195211)) (node (lf 7969822186296669536392) (lf 963883583378350214) (lf 15638257863) (lf 3408255)) (node (lf 1008893188419813520) (lf 114912858300559) (lf 132506789224625) (lf 1966192)) (node (lf 1360113478899384334) (lf 16443416787) (lf 1056881) (lf 1360113478899384334)))) (node (node (node (lf 9799024774) (lf 132503030849705) (lf 972895731106496662) (lf 3211543)) (node (lf 6420178585566483398790) (lf 33539064438813) (lf 121510733389981) (lf 3244381)) (node (lf 120407060603019) (lf 50033081294923) (lf 131957033337000) (lf 1245208)) (node (lf 7046897705) (lf 62128917192721) (lf 133605898215603) (lf 131955757547606))) (node (node (lf 92918464454791) (lf 133603213615283) (lf 123709622509769) (lf 3309867)) (node (lf 14161207443) (lf 139100905971869) (lf 6376054815) (lf 3391851)) (node (lf 14832607389) (lf 981897982156300426) (lf 68726792478797) (lf 123155772080156)) (node (lf 129204361732267) (lf 8855378520966094717072) (lf 1990887) (lf 138553901154406))) (node (node (lf 13624369291) (lf 16443220149) (lf 121510733439179) (lf 3350935)) (node (lf 87421443301523) (lf 56630151012359) (lf 15705358563) (lf 3375481)) (node (lf 1302681) (lf 15906513101) (lf 1080994218401956012) (lf 133051511095326)) (node (lf 11879686315) (lf 133605361344659) (lf 139104664395965) (lf 11879686315))) (node (node (lf 43433863667727) (lf 1414163272303001626) (lf 68725718605853) (lf 3440975)) (node (lf 32437673631771) (lf 5436416071) (lf 15504007335) (lf 3539327)) (node (lf 1482925) (lf 936862535504150670) (lf 132506722107568) (lf 117660227125306)) (node (lf 97318524477583) (lf 9003002018649834406036) (lf 3187075) (lf 97318524477583)))) (node (node (node (lf 4764917767) (lf 11879686289) (lf 6510288983) (lf 3359007)) (node (lf 14026940559) (lf 68723570745373) (lf 139103053717661) (lf 3440993)) (node (lf 102815008776331) (lf 58829979607051) (lf 1630362445917274154) (lf 123155503644696)) (node (lf 11879653513) (lf 123709085573321) (lf 7852679253) (lf 126458467762266))) (node (node (lf 1138699) (lf 1482805) (lf 123709622395033) (lf 3506479)) (node (lf 46731190542357) (lf 1515697) (lf 12986944728738600517712) (lf 3309933)) (node (lf 10551960965571011592206) (lf 5436448843) (lf 68726792233005) (lf 133051376877596)) (node (lf 129205167055019) (lf 63227757764691) (lf 7852597337) (lf 133057014022256))) (node (node (lf 42333143965709) (lf 3825639449) (lf 120960977617098) (lf 3227973)) (node (lf 118208171532435) (lf 118211393167559) (lf 57731273482311) (lf 3539321)) (node (lf 10537345169) (lf 44535523139655) (lf 62129722499121) (lf 133052584837166)) (node (lf 15906250925) (lf 1744981) (lf 139104597278908) (lf 15906250925))) (node (node (lf 96216999387271) (lf 103916399648923) (lf 53332555702301) (lf 3162451)) (node (lf 32437673615379) (lf 7047094345) (lf 1908841) (lf 1179664)) (node (lf 56628003266567) (lf 1712209) (lf 63228563054643) (lf 117661569302606)) (node (lf 96768768688270) (lf 47834326425623) (lf 3293443) (lf 96768768688270)))) (node (node (node (lf 10134610055) (lf 132503030800529) (lf 53332287332377) (lf 3490079)) (node (lf 3422740499) (lf 12685107357) (lf 6510338139) (lf 3539297)) (node (lf 120409073868939) (lf 120410416455883) (lf 129207851638955) (lf 133051108442136)) (node (lf 15637749897) (lf 123709085573265) (lf 13724936101522781667380) (lf 138553095848026))) (node (node (lf 2885902347) (lf 7852204085) (lf 1008925627905540248) (lf 3211577)) (node (lf 1237015) (lf 1745097) (lf 12987084341976316444752) (lf 3457393)) (node (lf 10551960965571011592206) (lf 7315529805) (lf 132507057873101) (lf 102265185058846)) (node (lf 1053944579064430763) (lf 63227757748243) (lf 1693423835615526968) (lf 1053944579064430763))) (node (node (lf 17043571204107) (lf 12416524441) (lf 120410617757850) (lf 3162439)) (node (lf 1253401) (lf 127007083520135) (lf 1612345848116297766) (lf 3391869)) (node (lf 1253521) (lf 12322848423588720623630) (lf 13577380161132188794928) (lf 1785946)) (node (lf 26941189349391) (lf 7852499029) (lf 25636634718) (lf 26941189349391))) (node (node (lf 113811198713999) (lf 103366643826858) (lf 105181121517887267174711324) (lf 3359063)) (node (lf 50031738740763) (lf 13490512009) (lf 7047274569) (lf 123154966773776)) (node (lf 127005338427527) (lf 62128917192783) (lf 1666395090623021106) (lf 128656685744206)) (node (lf 26941189365777) (lf 12617996332616565440534) (lf 3449251) (lf 26941189365777))))) (node (node (node (node (lf 1138823) (lf 132503030849709) (lf 14430134471) (lf 3391755)) (node (lf 113810124955783) (lf 1548349) (lf 139103053766869) (lf 3391835)) (node (lf 102814874558611) (lf 14564270217) (lf 132506789404841) (lf 138548129792016)) (node (lf 3288670247) (lf 62127843418129) (lf 16309313747) (lf 123159664394326))) (node (node (lf 13356032135) (lf 1378133375302656018) (lf 5973286937) (lf 3326245)) (node (lf 12013707411) (lf 16980091061) (lf 6376087631) (lf 3178857)) (node (lf 10478020865789331144716) (lf 120410416439435) (lf 1941613) (lf 113260167282716)) (node (lf 58827831861259) (lf 132505178546321) (lf 138554908754100) (lf 138553498501216))) (node (node (lf 11476787339) (lf 16443154611) (lf 12765570287955625000986) (lf 3473723)) (node (lf 47830836371475) (lf 56630687899719) (lf 1859683) (lf 3424627)) (node (lf 10671595673) (lf 15906480331) (lf 139104396091565) (lf 126454441230366)) (node (lf 4094042157) (lf 133605361361107) (lf 14020102025498824769596) (lf 4094042157))) (node (node (lf 43432789794827) (lf 33539064422427) (lf 53332555816989) (lf 3342667)) (node (lf 1269787) (lf 1035941177416278150) (lf 15638257831) (lf 3441023)) (node (lf 160532187676712) (lf 114912858267791) (lf 132506990739664) (lf 1982578)) (node (lf 1360112928808026126) (lf 14832836821) (lf 1056865) (lf 1360112928808026126)))) (node (node (node (lf 1105927) (lf 11879702673) (lf 1777753) (lf 3424537)) (node (lf 7600770206283894702214) (lf 68723570860077) (lf 139103053766813) (lf 3318163)) (node (lf 120409073885339) (lf 58829979623499) (lf 1925227) (lf 113259898847256)) (node (lf 11879653543) (lf 123709085573325) (lf 1099011914909499570) (lf 133055269191766))) (node (node (lf 756688309946753158) (lf 133603213598867) (lf 123709622509721) (lf 3359023)) (node (lf 12013756563) (lf 139100905906333) (lf 6375989279) (lf 3441003)) (node (lf 8117414155484147122316) (lf 1053955576194228362) (lf 68726792478765) (lf 126454307012636)) (node (lf 102815948431499) (lf 8855446076609772716176) (lf 1990871) (lf 131957099724906))) (node (node (lf 13624500363) (lf 16443154581) (lf 121510733439131) (lf 3547567)) (node (lf 118207768879251) (lf 56630687883271) (lf 16242229475) (lf 3408249)) (node (lf 15100797081) (lf 15906611405) (lf 1135037413930401964) (lf 138549069316126)) (node (lf 12684992683) (lf 981902380739747986) (lf 139104127525053) (lf 12684992683))) (node (node (lf 81605370723237347941498886) (lf 1414163272302936090) (lf 68725987057749) (lf 3457359)) (node (lf 50029859676187) (lf 5973286983) (lf 127008828350631) (lf 83572547584016)) (node (lf 12081004712) (lf 114363102478478) (lf 1085497268139327664) (lf 119859250413626)) (node (lf 96218744414351) (lf 1761367) (lf 3195139) (lf 96218744414351)))) (node (node (node (lf 4765048839) (lf 16174686381) (lf 53332287348761) (lf 3408159)) (node (lf 14027202705) (lf 11658900734476825231388) (lf 139103053652125) (lf 3473761)) (node (lf 120407194820747) (lf 12175256455500821782538) (lf 1630361895557480490) (lf 126454038577176)) (node (lf 15637815465) (lf 132505178595529) (lf 7852679221) (lf 128657491050586))) (node (node (lf 1812062219) (lf 4094074931) (lf 1008925627905638600) (lf 3522863)) (node (lf 117108257235091) (lf 12617973936) (lf 12987084341976450695256) (lf 3285391)) (node (lf 1288081172555055126) (lf 6241755211) (lf 13429734148749316948012) (lf 138548935098396)) (node (lf 129204361715851) (lf 63228026200147) (lf 1693423836420964440) (lf 138554572243056))) (node (node (lf 918828891648401546) (lf 3825541145) (lf 120960977617050) (lf 3260741)) (node (lf 118208171532423) (lf 127007486189767) (lf 57731273482279) (lf 3187075)) (node (lf 1286297) (lf 44535523106831) (lf 62129454063665) (lf 1523770)) (node (lf 15906349229) (lf 5973385299) (lf 139104060407996) (lf 15906349229))) (node (node (lf 113809185431687) (lf 103916399583387) (lf 68725987057693) (lf 3277139)) (node (lf 50029859659795) (lf 14027399367) (lf 7584161895) (lf 113259361976336)) (node (lf 1324083581899038726) (lf 53331750412365) (lf 1666395641519816786) (lf 119860592590926)) (node (lf 96768768655502) (lf 12617996333166656897094) (lf 3326211) (lf 96768768655502)))) (node (node (node (lf 11208351879) (lf 16174686353) (lf 5973385241) (lf 3522847)) (node (lf 5570224147) (lf 16980091067) (lf 6510338135) (lf 3162467)) (node (lf 6862900449933387776138) (lf 129206509478091) (lf 129758144512202) (lf 138548666662936)) (node (lf 1400875) (lf 132505178595473) (lf 139104664576213) (lf 126458870415456))) (node (node (lf 5033385995) (lf 7852236853) (lf 1008925627771322520) (lf 3309881)) (node (lf 17044108140563) (lf 1745101) (lf 15101305049) (lf 3482023)) (node (lf 10671579287) (lf 7315628109) (lf 132507057873069) (lf 113260301500446)) (node (lf 1053937981860438154) (lf 63228026183699) (lf 2072701) (lf 1053937981860438154))) (node (node (lf 25840603766799) (lf 101716906541208) (lf 1810525) (lf 3211591)) (node (lf 31337759301653) (lf 127008023109831) (lf 1612345848116068390) (lf 3416479)) (node (lf 15100747921) (lf 12322848423588720590862) (lf 13577380161131920359472) (lf 1835104)) (node (lf 26941189316623) (lf 102762974726248130400632852) (lf 1056893) (lf 26941189316623))) (node (node (lf 96217938911371) (lf 103366643826842) (lf 123709890978005) (lf 3408215)) (node (lf 87421711769747) (lf 14564335817) (lf 7047274537) (lf 126453501706256)) (node (lf 95668787273862) (lf 53331750412305) (lf 16443662563) (lf 131955220676686)) (node (lf 62125695688749) (lf 119311441748167) (lf 3482023) (lf 62125695688749))))) (node (node (node (node (lf 1204359) (lf 11879702697) (lf 14430134423) (lf 3211535)) (node (lf 113811198697607) (lf 33539064504349) (lf 121510733455517) (lf 3473755)) (node (lf 120407060603027) (lf 8560262142083443769480) (lf 132506789159081) (lf 85772107743256)) (node (lf 7046766631) (lf 62128917192777) (lf 16309313715) (lf 126458199326806))) (node (node (lf 7305658333200028598407) (lf 1378164161628233746) (lf 123709622509781) (lf 3309863)) (node (lf 10403111059) (lf 16980091053) (lf 6376087583) (lf 3309929)) (node (lf 12684861595) (lf 129206509461643) (lf 68727060930667) (lf 117658213859356)) (node (lf 10994520702001000833034) (lf 132506252353681) (lf 134706416484532) (lf 131956831289446))) (node (node (lf 13624270987) (lf 12685090997) (lf 12765570287955624935450) (lf 3522875)) (node (lf 47830836371463) (lf 56630687948871) (lf 63229100089443) (lf 3309941)) (node (lf 1302685) (lf 13758980237) (lf 139104127393965) (lf 128653464518686)) (node (lf 7315267629) (lf 120410819158163) (lf 14020102025498287898684) (lf 7315267629))) (node (node (lf 25840603750407) (lf 32439015923739) (lf 68725718605909) (lf 3457357)) (node (lf 17044376608787) (lf 1035945575462789254) (lf 128108608413863) (lf 3473791)) (node (lf 1417385) (lf 113813078204559) (lf 132506990739632) (lf 2064508)) (node (lf 97318524510375) (lf 16443449557) (lf 8657969249) (lf 97318524510375)))) (node (node (node (lf 1543626759) (lf 16174686383) (lf 53332287348821) (lf 3522841)) (node (lf 7600842263877932630150) (lf 68723570860061) (lf 139103322218709) (lf 3375457)) (node (lf 102815008776339) (lf 58829979639883) (lf 1630362445917470794) (lf 117657945423896)) (node (lf 12416524455) (lf 132505178595533) (lf 2007157) (lf 138552827412566))) (node (node (lf 900812294115631238) (lf 102266662445202) (lf 119311441666201) (lf 3408175)) (node (lf 14161240211) (lf 9298010295745849426076) (lf 1843297) (lf 3457387)) (node (lf 1302559) (lf 1053962173263995018) (lf 68727060930637) (lf 128653330300956)) (node (lf 129205167038635) (lf 1728595) (lf 1892567) (lf 133056611369066))) (node (node (lf 15944059559947) (lf 9002857885867424759956) (lf 121510733373595) (lf 3178821)) (node (lf 87421443301511) (lf 12027664488512367419398) (lf 16242262243) (lf 3424633)) (node (lf 1302673) (lf 15906480269) (lf 1135039063399170220) (lf 1425454)) (node (lf 15906218155) (lf 1089988771796639890) (lf 139104597410012) (lf 15906218155))) (node (node (lf 113809185431691) (lf 1414162721943142426) (lf 53332555767837) (lf 3490127)) (node (lf 50029725442059) (lf 7047028807) (lf 15503777959) (lf 85771570872336)) (node (lf 1368103) (lf 114363102445710) (lf 1990771) (lf 123157785346106)) (node (lf 792729753094504590) (lf 48934106587159) (lf 3227907) (lf 792729753094504590)))) (node (node (node (lf 9597689991) (lf 11879653521) (lf 5973401625) (lf 3440927)) (node (lf 7674638247921714299016) (lf 12685107381) (lf 8265136760400524181660) (lf 3490145)) (node (lf 120409073901723) (lf 12175328513094859710474) (lf 130307900334251) (lf 128653061865496)) (node (lf 12416524425) (lf 114912858284177) (lf 8389566549) (lf 131956025983066))) (node (node (lf 2885804043) (lf 7852171315) (lf 1008925627905638552) (lf 3277107)) (node (lf 954848893111279762) (lf 178126521466952) (lf 12987084341976450695248) (lf 3375473)) (node (lf 1288081172555055118) (lf 7315497035) (lf 13429788191944845393964) (lf 95668115193886)) (node (lf 129205167022219) (lf 63228026216531) (lf 1693423836420964408) (lf 129205167022219))) (node (node (lf 918828892453707914) (lf 1405154423310975000) (lf 120960977551514) (lf 3293509)) (node (lf 963853893275631750) (lf 113812943986823) (lf 57731273252903) (lf 3219847)) (node (lf 1286289) (lf 43435743043599) (lf 13577380161132188991568) (lf 1687630)) (node (lf 15906218125) (lf 6241820755) (lf 1139544861982818492) (lf 15906218125))) (node (node (lf 96217938927759) (lf 102816351084699) (lf 68725718556701) (lf 3342675)) (node (lf 32437673615371) (lf 14564270279) (lf 62129454243913) (lf 117657408552976)) (node (lf 96218610196615) (lf 44535523155985) (lf 1666395641519816754) (lf 123159127523406)) (node (lf 96218677297294) (lf 12617996333166656897046) (lf 3350935) (lf 96218677297294)))) (node (node (node (lf 13355835527) (lf 8855234388183685070992) (lf 6510288969) (lf 3178789)) (node (lf 5570256915) (lf 103916399665309) (lf 6510338127) (lf 3408231)) (node (lf 8043492070650799079562) (lf 129207314784459) (lf 129758144512170) (lf 86871887822876)) (node (lf 25841543503883) (lf 132506252353741) (lf 139104664576181) (lf 128657893703776))) (node (node (lf 80396297311661228071944203) (lf 12416622771) (lf 1794139) (lf 3326265)) (node (lf 47830433718291) (lf 14228750536) (lf 15101305041) (lf 3506545)) (node (lf 10671579279) (lf 100344827939109294114947084) (lf 139104127639757) (lf 117658348077086)) (node (lf 1053944578930204810) (lf 12470404365078758055954) (lf 68727329366109) (lf 1053944578930204810))) (node (node (lf 43432789811215) (lf 1531963) (lf 53332555817045) (lf 3342663)) (node (lf 48932092846103) (lf 118211393151111) (lf 1612345298024710182) (lf 3359103)) (node (lf 1843353) (lf 12322848423038629232654) (lf 132507057856689) (lf 1884262)) (node (lf 25841409253391) (lf 14564368595) (lf 8658067569) (lf 25841409253391))) (node (node (lf 113810124955787) (lf 103366643761306) (lf 123709890977997) (lf 3424599)) (node (lf 87421711769739) (lf 15638077641) (lf 7584161865) (lf 128652524994576)) (node (lf 126455515512999) (lf 62127843434513) (lf 16443662547) (lf 133054732320846)) (node (lf 62125695688721) (lf 14564384979) (lf 3514795) (lf 62125695688721))))) (node (node (node (node (lf 1204363) (lf 97318524493969) (lf 14430036119) (lf 3244303)) (node (lf 113811198828687) (lf 68723570860085) (lf 139103053766861) (lf 3490139)) (node (lf 102814874558603) (lf 1663051) (lf 128108541313192) (lf 86871619387416)) (node (lf 3825606697) (lf 53331750363153) (lf 16309182643) (lf 128657222615126))) (node (node (lf 22541666230281) (lf 102816485367955) (lf 119311441764505) (lf 3244331)) (node (lf 12013723795) (lf 16980091037) (lf 6376054863) (lf 3359083)) (node (lf 14832345243) (lf 129207314768011) (lf 62129722712141) (lf 119857237147676)) (node (lf 102816082665643) (lf 8265082710607389065360) (lf 138554908508340) (lf 133056342933606))) (node (node (lf 11476885643) (lf 16443187381) (lf 12765570287405265141786) (lf 3309885)) (node (lf 10256777027746147745798) (lf 47834057990151) (lf 194620672491619) (lf 3252619)) (node (lf 10671562897) (lf 14832771277) (lf 1135039063399416012) (lf 131951999451166)) (node (lf 7315365933) (lf 120410953375891) (lf 139104664527069) (lf 7315365933))) (node (node (lf 43432789794823) (lf 1414163272303001642) (lf 68725718605901) (lf 3359055)) (node (lf 17044376608779) (lf 1646665) (lf 15504007367) (lf 3506559)) (node (lf 1482921) (lf 114363102478534) (lf 132506990543024) (lf 113262180548666)) (node (lf 97318524510351) (lf 16443482325) (lf 3162371) (lf 97318524510351)))) (node (node (node (lf 4764852231) (lf 132503030849681) (lf 53332287348809) (lf 3375389)) (node (lf 7600842271574514024582) (lf 68723570810909) (lf 139103322218701) (lf 3408225)) (node (lf 120407194820755) (lf 50033081278475) (lf 1630362445917470762) (lf 119856968712216)) (node (lf 15637749927) (lf 114912858316945) (lf 8389566579) (lf 123159932829786))) (node (node (lf 900812294652559497) (lf 133052988022930) (lf 123709622493337) (lf 3457327)) (node (lf 14161436819) (lf 1548465) (lf 53332690051161) (lf 3244397)) (node (lf 17044242358287) (lf 1679437) (lf 68727060930605) (lf 131951865233436)) (node (lf 102816082649227) (lf 50033618231379) (lf 16242229462) (lf 138554169589866))) (node (node (lf 24740957921293) (lf 1515577) (lf 120410684874907) (lf 3195205)) (node (lf 118207768879239) (lf 12027736546106405347334) (lf 1892455) (lf 3449251)) (node (lf 1843359) (lf 1695823) (lf 1974385) (lf 123156980039726)) (node (lf 12685025453) (lf 1089990970819895442) (lf 139104597409980) (lf 12685025453))) (node (node (lf 87420906365063) (lf 103916399648939) (lf 68725987057741) (lf 3539279)) (node (lf 50031738724379) (lf 5973352521) (lf 1044962122311188646) (lf 86871082516496)) (node (lf 56628003282983) (lf 113813011087502) (lf 64329148424243) (lf 133053390143546)) (node (lf 96768768688294) (lf 48934106488855) (lf 3260675) (lf 96768768688294)))) (node (node (node (lf 13355786375) (lf 16174686377) (lf 6510288981) (lf 3473695)) (node (lf 1812127763) (lf 12685107373) (lf 9298167940976408625308) (lf 3514795)) (node (lf 120409073868947) (lf 12175328519691929477130) (lf 130307900137643) (lf 131951596797976)) (node (lf 15637881001) (lf 132506252353743) (lf 8389566517) (lf 133055537627226))) (node (node (lf 5033287691) (lf 4094107701) (lf 977398781112287384) (lf 3309875)) (node (lf 954862087519248530) (lf 1679561) (lf 12987084341976450662480) (lf 3441009)) (node (lf 1288081172555022350) (lf 6241787981) (lf 139104396091627) (lf 1294366)) (node (lf 837765199746654346) (lf 50033618214931) (lf 1693423836420833336) (lf 837765199746654346))) (node (node (lf 1171471) (lf 12416622745) (lf 990912328639266970) (lf 3342661)) (node (lf 963857191810515078) (lf 118210990497927) (lf 1612345848116297798) (lf 3375485)) (node (lf 1843357) (lf 12322848423588720623686) (lf 13577380161132188991536) (lf 1753174)) (node (lf 1433647) (lf 7852433491) (lf 1056863) (lf 1433647))) (node (node (lf 113810124972175) (lf 846779546229620890) (lf 68725718491165) (lf 3424597)) (node (lf 50029859659787) (lf 15638012103) (lf 62129454243881) (lf 119856431841296)) (node (lf 127005338443943) (lf 53331750412361) (lf 1666395641519685682) (lf 126457662455886)) (node (lf 1450033) (lf 12617996333166656798742) (lf 3416479) (lf 1450033)))) (node (node (node (lf 11208417415) (lf 1466419) (lf 53332287234073) (lf 3195173)) (node (lf 5570453523) (lf 139100906021045) (lf 6510338079) (lf 3424615)) (node (lf 8043618171440365453450) (lf 120410282221707) (lf 129758144315562) (lf 1277980)) (node (lf 58827831877675) (lf 132505178579089) (lf 134706483601589) (lf 131956428636256))) (node (node (lf 13624254603) (lf 12685058227) (lf 51133398278171) (lf 3359035)) (node (lf 17044108140551) (lf 1630279) (lf 15101272273) (lf 3359091)) (node (lf 10671546511) (lf 14027432139) (lf 139104127639725) (lf 119857371365406)) (node (lf 3288703019) (lf 12470512453668838203410) (lf 14020102025498824900700) (lf 3288703019))) (node (node (lf 43433863553039) (lf 33539064487979) (lf 53332555817037) (lf 3162443)) (node (lf 10330573028832560988168) (lf 127007486173319) (lf 15638257891) (lf 3383707)) (node (lf 1843345) (lf 114912858300615) (lf 132507057660081) (lf 1917034)) (node (lf 1360113478899417102) (lf 14832804051) (lf 8658067553) (lf 1360113478899417102))) (node (node (lf 113811198697611) (lf 846779546229620890) (lf 139103322218715) (lf 3490135)) (node (lf 102815008792731) (lf 14027399305) (lf 13282160193960348811304) (lf 131951059927056)) (node (lf 126455112851590) (lf 62128917192781) (lf 16443662515) (lf 138552290541646)) (node (lf 62125695672337) (lf 14564384967) (lf 3547567) (lf 62125695672337))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ed637c81fd0e9d 0x1ede1bc849d06ad 0xdaa3dcc2fb0579 0xbcc1b547bb86e2) (w 0xafc26b47bd86de 0x1f0602d81de8f7f 0x1c4a3e1c6df0c21 0x1f1627987138842)) (q (w 0x1f1e3cf84210e2d 0x9ea3e4c0430111 0xe3c1b547cb814a 0x1c4e389879a8f9b) (w 0x1ada3e7c6cf0d99 0xaf235bc6cd0d9e 0x1b7c315442d885a 0x1f4e36786908fa3))) (q (q (w 0x16dc25b87d58d9a 0x1f6624f84b68faf 0x1a323edc4f30b65 0x1b9c2ec47dd8f86) (w 0x1f8630c85fd0fbf 0x1b742ec47e3826e 0x1f9e36487e58c02 0x1b723ecc7dd0fb1)) (q (w 0x1fa62ec868d0dbe 0x1b7c31f47eb896e 0x1e941c486fa8fdb 0x1d1c1c486ee8fdf) (w 0x195434586208fe3 0x16da3f9c2b502c6 0x17ec35047f58fce 0x4ca3fbc4dd0d43)))) (q (q (q (w 0x1f9c3ed47d98fb2 0x1fee36485b48ff3 0x1ee23fec32108a1 0xe5415e47ff867e) (w 0x17fc30d438f871e 0x194436386ae8c37 0x7d229ac2b50a6a 0x1f4435a46af8362)) (q (w 0x1e54231872e9003 0x18bc35d86169007 0x1cd40d88738900b 0x20261c484b6900f) (w 0x202e24c849b0f01 0x202c3c184a10f1d 0x203e07c8134901b 0x1ce4408c1a103bd))) (q (q (w 0x50c39247358e6a 0x10843c0870d08c6 0x1e0625b84b50822 0x141a409c22b0011) (w 0x1702272c2f709ca 0x20562ed8597050e 0xbcc171838d0579 0x20664028134902f)) (q (w 0x206e0e581cd0b9d 0x146a40ec5370ac5 0x95c0b5481f8a6e 0x1b6436d868e9043) (w 0x1d52412c4b51047 0x1b5a413c74d010e 0x1a5c34a48298c02 0x20b635d866a9057))))) (q (q (q (q (w 0x1842336c6970cd9 0x42400446119052 0x1b7c3404105820a 0x1902414c68d0d03) (w 0x20c6309882f8db6 0xd9a419c3910579 0x11f4419483585b6 0x20de1e380089067)) (q (w 0xaf2371c6e30bb1 0x208241cc48f091a 0x109c216425984b2 0x2403e8772884f) (w 0x18be2fd862e885b 0x2086004807d0ee9 0x1dc441dc07d0011 0x1e0a41ec8210936))) (q (q (w 0x20f441fc49d094e 0x1dd4043874e907b 0x20de41b84589083 0x1dc2421c38b0579) (w 0x1cf2422c73b0952 0x129e42284ab094e 0x211608781130011 0x1854423c6cf0cf9)) (q (w 0x19e2425c3f71093 0x29406b46798dbe 0x18ce2ff8632909b 0xd6c1fb88470cd1) (w 0x214624382bc909f 0x214e3ad84110ead 0x1b6242ac6790d19 0x17f430c48578db6)))) (q (q (q (w 0x216604381408bfb 0x7c242dc20102d5 0x193415a485d810e 0x58c2fa862290bf) (w 0x188e19184548beb 0x216a430c0a908a5 0xa6c13d485b840a 0x9ec023827890c7)) (q (w 0x219e3f484b490cb 0x4540a048698e82 0x1db424d876890d7 0x44408680088ed3) (w 0x44403d814090db 0x21c60d8851e90df 0x114a439c20d0565 0x1b7c333487588fe))) (q (q (w 0x21de1d088388ccf 0x19ec43cc6db0d05 0x21ee168836c8cf7 0x21de3b288770ec1) (w 0x1d0243ec82d0c2d 0x178c3ad487f8bc6 0xd9c02280889103 0x212c09b488386da)) (q (w 0x19a63678668910b 0x213e39e884f0e75 0x136a443c32308a1 0xd6c3b844db89e6) (w 0x17ec33e866b07ee 0x4dc30a86170bf2 0x13143a2484f909e 0x222e262879c9113)))))) (q (q (q (q (q (w 0x15a2446c1af03e1 0xbf42834817902e 0x1b9a447c5670aca 0x186630c86e78d2e) (w 0x22462f085e30f3d 0x224e17d83010ad1 0xdbc17d833f0755 0x17ec35c489586da)) (q (w 0x1e8c234878e912f 0x140418248998e52 0xaec1d5489b8726 0x126c3ad489d8572) (w 0x1a9e36f86a6913f 0x1adc2dc48a18d92 0xb7c1b648a38aaa 0x229e0d0826a914b))) (q (q (w 0x5a412d48a9851a 0xeb420448ab82ca 0x2ac11748ad857e 0x1b0a457c27904fa) (w 0x1b7c35f46c38d9e 0x22ce29185649163 0x15a42b283490a95 0xdb245bc197116b)) (q (w 0xd0419548b985ba 0x21c45dc45308b2 0x22fe16e8024917b 0xc641b284270811) (w 0x23061e380cb08b2 0x24461c2dd06dd 0x231e24f8736918b 0x20c41d48c98eb6)))) (q (q (q (w 0x1022465c8c91077 0xc641b2849707c6 0x43c1e3845908a6 0x1d6c24c875901a2) (w 0x23240a288c91196 0x12743aa889f0eae 0x12743aa48cb8eb6 0x233e0688008919b)) (q (w 0x50419188d181a6 0xdc41b648d388b2 0xdc42b387ee91ab 0x11cc2df84b90a46) (w 0x1e22395c5d70e56 0x148c29283710ace 0x1c9423985bf0972 0xa343a948d78bae))) (q (q (w 0x11cc46985c3022a 0x13142b9871f075a 0x175c46b85ad0e56 0xe242b387aa8e57) (w 0x16fc25c852306e2 0x175c39686fd08e6 0xdc42b387b08e5b 0x16fc25c85230a4a)) (q (w 0x1cac2d5873108e6 0x1b64348872d11ae 0x18042fb85f90d7e 0x16dc36486cb0d9a) (w 0x16ac3d845f98bae 0x16ac37a46bf8f12 0x138428346cd8e02 0x1afc45b856905ee))))) (q (q (q (q (w 0x1bd61b8836d0712 0x15a42b2838d0a95 0x16b42d587a68e03 0x1e142d4878a8e57) (w 0x13cc451472b8e56 0x152a396c5d70a4a 0x141c4478731856e 0x1eb2380c8b70e02)) (q (w 0x1afc39687870b56 0x1bd439584cf0e02 0x22ac2fc858f0d9a 0x5341588145049e) (w 0x227c3ad88cb119a 0x1d6c21085f99192 0x8f4122827a8d7f 0x16fc42b86ca8d9b))) (q (q (w 0x1f1c3e285250b6a 0xac42fc8701095e 0x16ac45587190b1e 0x1afc38687150b5a) (w 0x1d6c466824f0bae 0x1d644648149113e 0x12be3b2875b0932 0x17e60a0840511a5)) (q (w 0x1afe44a844f0811 0xa04365c1cb0375 0x10c36546f584f6 0x1e3a365c27b0502) (w 0x179a380c7750946 0x430e87158da6 0x1b6c360472d82c6 0x1e161e388ba8d83)))) (q (q (q (w 0x2043c78009021e 0xd3c251883f00f6 0x78a3a7c8410e9e 0x15b42d747878342) (w 0x20fe2c7874a8f8b 0x1d5c420c5ab0ec5 0x17a42f380009147 0x17a617982e48bcf)) (q (w 0x234e001800701a9 0x7cc0fa82010379 0x2366469814091af 0x218608788610281) (w 0x15da46dc89f0ead 0x17a41b548dd8b1e 0x7240de45e986de 0x238636d862c91bf))) (q (q (w 0x125a094c129092d 0x72c15948e387be 0x237e25781bd11be 0x7c4049820d1129) (w 0xdb4227840911be 0x43c00482dd06de 0x17e409d8113022a 0xba09dc8db1196)) (q (w 0x5f60be88bf05fe 0x59c10b82ad0565 0xe6c0be42ad82ca 0xb741b682ad01a6) (w 0x44c08a810f0012 0x4ec46d85ad095e 0x17e209dc8cb028a 0x1afa257c8db1196))))))) (q (q (q (q (q (q (w 0x34c16e836f029a 0x44c087813b0012 0x52446d88cb095e 0x12be466875a8277) (w 0x12ba35fc11508a5 0x12743b9413b8276 0x1d62380c7010932 0x22fe3ad88958932)) (q (w 0xc641b7413b8276 0x4ee09d88c89197 0x1534466c3930579 0x100c1e0834b06ce) (w 0x191246fc45908aa 0x163c2e145ff8bfe 0x11cc14685c28c8b 0x20c41b48e58bae))) (q (q (w 0x130c28d48378642 0x2404388c291cf 0x454023810f036e 0xc8428d81cd11be) (w 0x16b43aa88e98996 0x4ec2b687590eae 0x231c24d849d0932 0xdac041883c91d7)) (q (w 0xd2c2a682bd0726 0xf0c2c1851b039a 0xc8422c84550792 0x239c26b483d8276) (w 0x23942e285b10a46 0x1a3436b869d0972 0x18fc32086010bee 0xdac13582bf06e2)))) (q (q (q (w 0x20c239828d06de 0x4043b480090e4a 0x38c08a8047021e 0x1dc43c58321107a) (w 0x127409d85d70f1a 0x23ac395819b118e 0x23a43be45b18936 0x127409d85b10b56)) (q (w 0x23ac39584cf118e 0x16ac3cb45b18936 0x126447585b1101a 0x18fe24d88a28b63) (w 0x12ba34ec49b0ead 0x132c29087258642 0x16c42b6869d0b5a 0x1b5a09dc63f0276))) (q (q (w 0x11cc2df45b18fda 0x126409d87588c7f 0x11c02485208277 0x4ee09d875a8d3b) (w 0x237a395c32106dd 0xc84290851b039a 0x1da62d685ab0996 0x15942b382fd074d)) (q (w 0x10c02285208ee3 0x1e2e3ea85b88efb 0x1e5e1c481fd0ab5 0x13cc2dc47ed8bae) (w 0x20f629b851c901b 0x7c2392c725117d 0xa6c13c48c78362 0x239614185d091bf))))) (q (q (q (q (w 0x941818191005d 0xe242ad419187fe 0x239e29b85cc8607 0x20de2fc807d106d) (w 0x44c087813d1189 0x126c3ab8755106e 0x2324392875b093a 0xb441d54725917e)) (q (w 0x214241bc36f06d6 0x23a622888518906 0x100c16b884508b1 0x45c1e38458908b) (w 0x23b61f285a491d7 0x32e21380cb0811 0x1742477c07902c1 0xa7c11748f18486))) (q (q (w 0x114a365c6cb04fa 0xb7400448f3822e 0xb44428888691eb 0x23de191836f0806) (w 0xdbc22882d110a1 0x23ee35d86ac91f3 0x9242e648fd8c86 0x7440f848ff8ba6)) (q (w 0x73c0f84901839a 0x24042e989038396 0x24160c581f09203 0x23e2483c2430b49) (w 0x24261b788f98806 0x22fa485c04703e9 0xaf247cc13b11f2 0x11442418487108a)))) (q (q (q (w 0x232409d88f90e02 0x9242d248458806 0xd0c47cc5d30b9a 0xcac22682bb121b) (w 0x16ac392813b0e02 0xd04486490f8092 0x1c9409d832d0576 0x23d4487490d8b56)) (q (w 0x2114024890d021e 0x211646484070282 0x68428888fd04d5 0x157c0f8875111eb) (w 0x148c0e98549037a 0xf942e885cd0506 0x1dbc46884090ffe 0x38c2d587250f5a))) (q (q (w 0xc6409d88c9022a 0x1134227890f06da 0x21141838049121a 0x1d3432188a68ea3) (w 0x157c35681f10bf6 0x74c2a4850d037a 0x17442e682830a46 0x131420487ff07ca)) (q (w 0x1d7c3ae875311a2 0x243c18c836d0ea2 0x243408a844d089e 0x1c9409d80e30092) (w 0xc1c42285ad1192 0x1d6c2fc88948bf7 0x1aa22fcc8c9095e 0x17ec2fc46438db6)))))) (q (q (q (q (q (w 0x50420284588bf3 0x17e41b784ae880b 0xac42b445f9908a 0x8b611f822c8bf7) (w 0xf84356c29b0ba1 0xf841e64751879a 0x1eb61c9836c8edf 0x8ba3ffc29b0b9d)) (q (w 0x157c2a448458486 0x17e62fc88da912b 0x33606680c90011 0x158a133c5ff04cd) (w 0x20040ef48a78a02 0x13cc0fe87ed1003 0x234647086a88fdb 0x9f246dc51303be))) (q (q (w 0x1d4c43688e18536 0x23f6464813b000a 0x1b2a257c83b095d 0x12743b646cb8b56) (w 0x10403e86cb0ece 0x2324392813b0012 0x454140483b8bf2 0x208424c842c921b)) (q (w 0x10b6380834f0106 0x20ec24e80830ecd 0x1c062fc88c90eda 0x10b438081150d95) (w 0x17e446487250276 0x6843ab81d711fa 0x10b6392875f0336 0x158a365c7250ebd)))) (q (q (q (w 0x12e428887ef0a46 0x18042fb868d0d52 0x12e62eb862b0c5a 0x7dc0fe85690f49) (w 0x214418084b903be 0x17e402b813b0df6 0x15a225cc40b08b6 0xc0446d876103ee)) (q (w 0x1bc421d84c50fda 0x15c25c81491146 0x120c183842d0b5a 0x10241b080770276) (w 0x114c1a0832b06ca 0x11642fc80070e4a 0x1d5c1e388c901a2 0x1de45f86cb0eb6))) (q (q (w 0x232403b810f117d 0x4ee1f385d280ef 0x17e44648077095d 0x10b6369867080ef) (w 0x1dc3a7849d104d 0x1de2fc88c90e4a 0x1da241c6d30cbd 0x11ec4194077913e)) (q (w 0x12e61cb84c0895f 0x15622fbc32108b1 0x14942e245f983ee 0x20c00f81408c03) (w 0x197e29285588c57 0xdba338c6cf0d3d 0x1041b546a985b6 0x1c0623e82bc8d97))))) (q (q (q (q (w 0xdaa392c47d08a1 0xb441b3474f810e 0x1db61a084528ecf 0x141a3f6c10f0281) (w 0x1fbe2b185670326 0x208621284290579 0x1c02413c3970acd 0x10542db470188f6)) (q (w 0x20ee0d981f49067 0x15621c8c3911085 0xe5c1b348019002 0x438a864c9087) (w 0x9242d3464d856a 0xe8415e45a78b92 0x172614b827c8743 0x114238ac3e50b99))) (q (q (w 0x1a5c35e489f87ba 0x22fe19083668d7b 0x1bc2464c47f0ba1 0x23f63a688db80b6) (w 0x4ca3b6c76d08b1 0x132a487c4a90182 0x1b6c30944eb89d6 0x244e2c787f49223)) (q (w 0x1b8248ac7e90965 0x1764220891790f2 0x12642ef84611233 0x9c12980de9237) (w 0x16ac2d684ca804f 0xc24187864c81bf 0x1144024832a923b 0xd2c2a5491f88a6)))) (q (q (q (w 0x248e08a827a9243 0x1432492c2170ac9 0x244434149278a4a 0xedc1d7864c8d07) (w 0x10c421782bc875f 0xe861ce83a0885f 0x10c618680eb0889 0x15a42b181d11241)) (q (w 0x90c12482789223 0x24a607481329243 0x7d2495c4610889 0x1243654905920a) (w 0x110c41484b28d97 0x176430c81349053 0x17cc32486628c33 0x146a496c001062a))) (q (q (w 0x24c618d892f8a7a 0x155234ac6bd0d29 0x4ca27ac4f5070a 0x1743f146bd8fc2) (w 0x19f43e984b28fc3 0xfd442481368cfb 0x212e42581328fa7 0x1af2499c377096d)) (q (w 0x1b9c33f493581f2 0x1b842ec46e78bb2 0x24e62398914926f 0x1b8249dc4611229) (w 0x1b662ec86d90db6 0x195c15a46e18b7e 0x24f603e81408caf 0x1aec372c6e50bb1)))))))) (q (q (q (q (q (q (q (w 0x1b7c34684b4927f 0x1a5c33f46dd8dba 0x9b42ff86e88cff 0x51408f46df8bb2) (w 0xdac00e83669283 0x1ae649f86b89287 0xe5c4a149458aaa 0x252636d8936928f)) (q (w 0xb924a5c3790969 0x17124a6c3671286 0xd242604825904a 0x13cc26b494f8696) (w 0x1a4442383f492a3 0x194632882b492a7 0x9ac320c9490c81 0x24ee24c893a9293))) (q (q (w 0x1c92136c0f904d9 0x3e42224725863a 0x195632a82b492ab 0x14d24abc4a50bb1) (w 0x1a5c34341c5838a 0x1a5e08c84588d0f 0x9a2335c93f0cd5 0x12c19446418c82)) (q (w 0x1a7a49fc51d0a36 0x1b744ab46698cd2 0x245c221469f88c2 0x11ec3fe46dd8bb2) (w 0x255e14c827a922f 0x4d22d8c5b10b85 0xf9c2d3495980ba 0x1f6e2f087da8b4f)))) (q (q (q (w 0x24aa44dc2d31135 0x1794404492b8932 0x1e0640587809013 0x1f620c8c4010321) (w 0x12644144401893e 0x127e24f869e8fb3 0x2253c4a7109d 0x17cc00045f18be2)) (q (w 0x17ae2f580008be7 0x22f6c5ed0001 0x180c01e40018bde 0x17be30e8162807b) (w 0x58a301c61f02c5 0x193c15a41638c42 0xad632982b48c3b 0xf6a19ec6650679))) (q (q (w 0x1ba42ec43db8cee 0xf636d803c8bb3 0xf6a305c6cf0c15 0x1aec19e43db8d9e) (w 0x1836325860c867b 0x196230fc6d30d35 0x1b5433046218da6 0x17ae36a85ea8c97)) (q (w 0x1872301c6d50c05 0x1b1c2f6461d8daa 0x193e36386508bdb 0xad2000c6b30001) (w 0x1a2c2f842b58d66 0x194634586548be3 0x17ca31ec6490c79 0x63c27245f38c92))))) (q (q (q (q (w 0x19261a4889489cb 0x24ea329c5e30f01 0x177c24f46558bbe 0xfe4097835c893f) (w 0x21e4423882d088e 0x196649b86e30dca 0x7440b285070ad1 0x19963f786618a96)) (q (w 0x159a33bc30d1231 0xbbc3f9468b8696 0x13e427d87f28d37 0x1a7e02381ba89f7) (w 0x1ace00380ad0de9 0x253235cc6b90ab1 0x21f409a46bb8632 0x1b3e022832c8d8f))) (q (q (w 0x152a369c36d06ce 0x1b562b1856903a2 0x1b6e2e881d30a91 0x1ba606280c30be5) (w 0x11a42184781826e 0x19ae33583589017 0xd62414c0430375 0x1b1e02e837d0d8e)) (q (w 0x1ae2427c29b0ba5 0xeb422946b98a4a 0x22561dd891c90fb 0x304221867b07e9) (w 0xdb233dc3b5082a 0xcb4022800305ca 0x24ee2b785c29233 0x15322fcc5230bf1)))) (q (q (q (w 0x146c290895b839a 0x257e00d800892bb 0x258620a80c10fa5 0x71c29986510d61) (w 0x186602e86188a67 0x249a358c32108a9 0x163c26287db1142 0x1b2c4a180089143)) (q (w 0x33c00446cb889e 0x14bc29687f2819f 0x14a429587f28a5f 0x2596292855492c7) (w 0x19762f9865d059d 0x257236dc6db0b99 0x11a422149678642 0x9242e9496981d6))) (q (q (w 0x25ae1a0851a8493 0xaf227fc18909fd 0x1c52248c4910926 0x1c5647c849387c6) (w 0x158a4b6c5250b7d 0x15924b7c2f705e6 0x15a24b8c56705fa 0x8e42cc49738436)) (q (w 0x247a11cc5b30b72 0xd5a2ccc5370a82 0x17ca4bac3370666 0xd6c1ab8037001a) (w 0xfdc04d83be92ef 0xd0c19543bf87e6 0x16cc27f85b692f3 0x193c344847889ff)))))) (q (q (q (q (q (w 0x1a261bc87ea88f3 0x15d42b9809f0779 0x14e418e851a92f7 0xd5c01b831692fb) (w 0xcec0e2431786b6 0x71627985550ab6 0x9ea4bfc58f12d9 0x254c2594981889a)) (q (w 0x260e2bd851c92a7 0x8ba4c2c4730965 0x262613e8987847e 0xc0440e498b8502) (w 0x41c13e430185f6 0x115405683cc931b 0x11f418e8725131f 0xb141f949918576))) (q (q (w 0x1ace05786b29327 0x265614b81ad04f9 0x1b524cbc52d0aa9 0x11524ccc2b70a02) (w 0x150447c499b860e 0x267e1958454933b 0x207449f85010995 0x11cc25a49a18a6e)) (q (w 0x122424282bc9347 0x14841a5895a890b 0xa3441244898a36 0x30c1fc482588e6) (w 0xd1c3dc495b8772 0x14e42b147b987c6 0x263e4c78450934b 0x24ba4d3c2a70ba5)))) (q (q (q (w 0x17cc331492f863a 0xd6c18b806300ce 0x15ca4adc2c512b6 0x22524d4c6e30d86) (w 0xdc42b448958766 0x264e1da89929357 0x264a4d2c3a11349 0x74c2e846e78dce)) (q (w 0x26b61a382bc9327 0x9f24b2c37912c9 0x150c2e749af822a 0x26ce14b82b29363) (w 0x259c24482bb131d 0x26de1ee87fc936b 0x6da4dcc319131d 0x1b400449bb839a))) (q (q (w 0x120c18a49bd80e6 0xf843fe49bf90be 0xaec4dc49c187ce 0x26d619089b49373) (w 0x11524e1c6950ab1 0x4416749c5890a 0x23e2167c3f507e6 0x10ca4e3c2bd0a7a)) (q (w 0x10ce29b83010926 0xd9a4dbc3e3136d 0x2b436549c985a6 0x1b2e19087fd08aa) (w 0x196a3eac7d50965 0xa8c0b549cb8c3a 0x12524e7c2a5139b 0x45c22c49d18572))))) (q (q (q (q (w 0xc6c3e649d38792 0x27561a185628f9b 0x1d9a1c6c38d1199 0x124c15e48cd8726) (w 0xdb2180c5370602 0x124e16d88350d9e 0x1b52330c3430cc1 0x19843f746cf93aa)) (q (w 0x249628189248cc3 0x6ea4eac22b0501 0x9ec13e857f1036 0x88e31a822293af) (w 0x12da31ac6510d89 0x13c436a49d98822 0x277617884d693b7 0x114a4efc2bf11a9))) (q (q (w 0xaec4ce49e1878a 0x278e18885f2933b 0x15224f2c18b02f5 0x9c411649e78576) (w 0x1a542ad422d8156 0xdb2138c3891012 0xed41fa49e985aa 0x27b61da83f293d7)) (q (w 0x1f4a4f7c81304f5 0x271a3e9c0c1076a 0x1f9c2dc49c79072 0x1f9e2ce85d08b73) (w 0x27c615e834b0ac5 0x20224f9c1d10b9d 0x14a4e1c3891386 0x3bc2214053868a)))) (q (q (q (w 0x214c24d880893eb 0x3ec00449f78eae 0x27e60d8828081f7 0x3ea4fdc4210ca9) (w 0x6d414040fb81fa 0x3c407a85f281fb 0x27fe08a845893fb 0x280613e823f0501)) (q (w 0x15ca501c48d0ba5 0x42c13e4a058b1e 0x6c0f489e4940f 0x279610681ee83d3) (w 0x7ba3ecc4630fb1 0x1c40f94a0989c6 0x28360d8827c9417 0x7c22b0c56103e5))) (q (q (w 0x138c2b04a0f8406 0x158603f836e89c7 0x2846482817f03e9 0x7d2496c0371259) (w 0x15b42754a138046 0x1154056845089d7 0x285e0de81ee942b 0x114a442c0c11109)) (q (w 0xdb250cc3e307ba 0x12ec3ad4a1b810e 0x287e19f832c943b 0x9e2510ca1b06de) (w 0xd0c1944a238452 0x10e2512c5210a3a 0x8e221ac4350572 0x8ac13d44398c6a))))))) (q (q (q (q (q (q (w 0x289e2d688528c6b 0x352514c4ed02fd 0x5fa06ac021080e 0x5dc0f74407831e) (w 0xa5c14a816a9457 0x9f40558278945b 0x3ac2528134945f 0x15f41f085a49463)) (q (w 0x28d60b681f49467 0x28de16e807306d9 0xd9a51cc85108a5 0x18cc0ef4a3b8726) (w 0x28fe49387a2947b 0x223f6c0d10fd9 0xf7c4d64a41814e 0xbcc4d6c45908aa))) (q (q (w 0x287e50f836c9487 0x1532522c1af1315 0x26ec28d4a478696 0x234428849bb8a42) (w 0xdbc521836a91a3 0x292619085209487 0x5be0b8816f0e59 0x17442e7834b0929)) (q (w 0x15ce26285729497 0xeaa4e5c9cb0599 0x1b042bb4a4d868e 0x1b0610989b28aef) (w 0x502527c1d30a99 0x1152054c10f0152 0x294634b83cd07be 0x1eb2529c3df0799)))) (q (q (q (w 0xbdc1b647ad85aa 0x1b561c986d514ab 0x174a52bc0831149 0xbdc1724a598a8a) (w 0x134027872c94b7 0x29762628574809f 0x297e28e83430a41 0x298602f80690ddd)) (q (w 0x298439d805b0de5 0x298e1be855a94c3 0x1472532c0690fc5 0xde41ac4a678a76) (w 0x1474527827c94d3 0x99c2ec4a4f94be 0x6942f8862884cf 0x148c22d884e8c53))) (q (q (w 0x7bc020895e94d7 0x174c3b2495f83e2 0x257a536c45b08d2 0xf3a537c27d145e) (w 0x1692538c44b07be 0x29ce2e985cf07ce 0x326064810d0281 0x11623eac7d50b6d)) (q (w 0x91413c4a75815e 0x29e615088ae94ef 0x16921e5c3df0795 0x206c0e6813b8276) (w 0x264e4c985cc94f7 0x29f60d4853f0a39 0x9f253fc0810281 0x29da481c1a71206))))) (q (q (q (q (w 0x4ec2d14a77847a 0xdec1c4877a8277 0x118423187328b47 0x1c1621087049503) (w 0x15a2541c4210e1d 0x118c38f4a858742 0x2a263338358950f 0x5fa545c5370ac9)) (q (w 0xc341ab4a8d831a 0x29fe0698a7e951f 0x241e388bd0fd9 0x6c40d7811514fe) (w 0x1b34117827a8fdb 0x1c9c2398798917b 0xb143aa4a819502 0x19f633e89ea9523))) (q (q (w 0x2a4e16285a90eb9 0xeba54ac4c50eb9 0x1522184c30f0612 0x173c0d8830f8696) (w 0x89c13b4a978ba2 0x804102816b052a 0x6c4512427783ce 0x2a660d88520944b)) (q (w 0x132244cca811131 0x28bc2c581b10b52 0x1d1254dc635015a 0xc3c2e84a9d8a4a) (w 0x2a7e123830f8b9e 0x2a860f781b11169 0x162c2d5844b0795 0x112e0ba8a0a8797)))) (q (q (q (w 0x282e00c801f03e5 0x2a8e104820302d5 0xd1c41c88510929 0x299a552c3e70922) (w 0xcdc34d4aa78352 0x15540e18187046e 0x17742ab85c10b7e 0x1a6e15d83a68387)) (q (w 0xaca554c4f30aad 0xe844cc4aab8536 0x92447349998572 0x2a942e942498a6e) (w 0xc343354aa58b9e 0xe84260466b8946 0x2abe29b85ce955b 0x1112558c30d0e7d))) (q (q (w 0xe8c15e4ab3861a 0x2ade0858452956b 0x25162ee85251289 0xdaa55cc1a10a1d) (w 0x178c3d14abb8642 0x1fdc3724abd8bb6 0x53c3ad47f7898a 0x2b0620a8708957f)) (q (w 0x1c42561c1d3111d 0x1c32388c411082a 0x1c3638887830842 0x7ba388c30d0f5d) (w 0xdc426047838086 0x1c741c489a2958b 0x268e0ac81530dde 0x5aa3c1c78303e5)))))) (q (q (q (q (q (w 0x2982563c2170426 0x7ca564c397074a 0x1b52565c193031e 0x3440a046d5856e) (w 0xadc19687bc959b 0x223603d888c959f 0x2b4622d84531131 0x1d52569c1b11241)) (q (w 0x15256ac76106f2 0x3a438f4ad7807e 0x2b6e034875495b3 0x2b7632b80610be5) (w 0x192256fc5a10579 0x2b4538464983a2 0x14e01f805294e3 0x2552514c0231451))) (q (q (w 0x177432f4955894a 0x19162ed86448cbf 0x27aa300c5dd0c01 0x128c21849eb8942) (w 0x25a625289688863 0x202a4acc4ab12b1 0x1294407480b8946 0x252e2f2894a901f)) (q (w 0x259233dc4a10cf5 0x128c37349658bca 0x1fe62f087f88dcf 0x1aea489c5db1225) (w 0x12ac36346bb856e 0x258625489608d8f 0x1f4a4e1c5e51385 0x12a444247d3894a)))) (q (q (q (w 0x1e062548780910b 0x19624d1c5e51345 0x12ac4ad46598956 0x13d62f284f492b7) (w 0x29a24f6c4a113d9 0x12744a54a69893a 0x2a6e1158a9a9297 0x29124bfc5e112fd)) (q (w 0x128c33b4a45800e 0x20962ef88248cef 0x28824d0c2b71341 0x5244d14a21810e) (w 0x7162f081c49347 0x1aa570c1cd0a91 0x132a571c5ed0c0e 0x26ca572c4e90b0a))) (q (q (w 0x15fc4834ae79156 0x124226832c920f 0x2bae22d845295d3 0x1362549ca930ec5) (w 0xc845214aed898a 0x2bc645582b295df 0x53c37883890eb5 0xdec3814af3829a)) (q (w 0xdec3914af58efe 0x7340de4af78dda 0x2bee28b804b15f3 0x2be60f7878315f1) (w 0xb92398c7310a0d 0x12c2f44afd959e 0x2c06023895e95ff 0xdf43a0815f0ddd))))) (q (q (q (q (w 0x18e412a4b0386f2 0x13cc3d446038c06 0xf7c1d484c08c73 0x6da1d4c2b90576) (w 0x6de28e851b0096 0x1dd2582c2c3075d 0x22583c6f906fa 0xc843de4b0980fe)) (q (w 0x147452f854c9617 0x1e9e27987a6961b 0x2c3e00183250bd1 0xb8a588c30d0a25) (w 0x29408e42e38572 0x2c5614188729627 0x58258bc33f0cc1 0x15258cc39b072e))) (q (q (w 0x13941b64055869a 0x19ec3c74b1b83e6 0x159c1b0851a963b 0x2c8634f827a963f) (w 0x213a591c2530fe5 0x14dc4274b2588fe 0x2ca62a185d2964f 0x4ee2a1813b1361)) (q (w 0x19ee07584690cf5 0x1472595c29102c5 0x8044d94b2d8362 0x1ecc2c787b09367) (w 0x2cc62c78762965f 0x28bc13e80490239 0x2cd656087569667 0x9ea59bc4f30b69)))) (q (q (q (w 0x29ba53ac11714ea 0x2fc2f94b398362 0x2cee0858454817f 0x7c259ec3270d2d) (w 0x5a454f4b3f841e 0x1fce2cb87f2953f 0xadc1238ae10b9d 0x2d060cb850904b6)) (q (w 0xc3c53989e70b49 0x2d0e2268b3293cf 0x14725a2c2d506d1 0x1bba5a3cb0d03a2) (w 0x1cc445a4b4983fa 0x2d2e18384588e63 0xdaa575c3ad15d5 0x1912021c0430096))) (q (q (w 0x191236cc5db0db2 0x209a411c4b31046 0x8145154827842e 0x2d3e08b895e969b) (w 0x24525a8c2c50e75 0x1d242d5873d0822 0x177c03b82830db2 0xa6c3a5874108e6)) (q (w 0x2d325a9c2990e3a 0xa7c13d4b558362 0x2d66074872696af 0x20425adc135101e) (w 0xdba468c1a111a2 0xc343c74b5d81aa 0x3e45ac4b5f8eea 0x1d4c0d0875e96b3))))))))) (q (q (q (q (q (q (q (q (w 0x2d8e2f1886696c3 0x7c25b2c5e30fd5 0x2d9e001801b037a 0x2da607780f90e39) (w 0x2dae38480c10ead 0x2db60ef8805101d 0x2dbe29183070a21 0x2db60d0805b16d9)) (q (w 0x1b925b8c39b0ad1 0xd342a64b738bba 0x15360348136869b 0x2cfa408c8110ebd) (w 0x86c2b3407580ea 0x5d40f94b758a6e 0x2de62ed85c496ef 0x265a5bdc46b0ca1))) (q (q (w 0x74c537499786fe 0x11bc235865696fb 0x2e06193852096ff 0x2dea499c41d1265) (w 0x42c3584b7b88de 0x14d619d85348d63 0x143a5c1c1790011 0x118425a450f91f6)) (q (w 0x2e1e1908a14970b 0xdaa5c4c3211285 0x179a5c5c06d0646 0xc844a34b8d81ea) (w 0x14942878b72928f 0x22ce27888b296e7 0x2daa5c7c35109ad 0xe2c35d4b9182ba)))) (q (q (q (w 0x9ac41881389727 0x17741c48b848273 0x8fc11e88729063 0x2e562818a8a970b) (w 0x10c64ac86830861 0x101a5cbc97110a1 0xe442604b998036 0x8fe11f88f09737)) (q (w 0x23c63de8a4d06d5 0xaf2526c5e1166d 0x2cde2b388930696 0x2e325cec21b16e1) (w 0x11842e14b8d81e2 0x99e0d08266973f 0x2e8603280610be1 0x159a2fac5930be9))) (q (q (w 0xf8c59b4ba38a6e 0x162c05683ca966f 0xf2e1cb8568815b 0x290a402c80503bd) (w 0x2e96290877d008e 0x147e0e481d10a3d 0x173a1cfc39f1569 0x285a55ac247048a)) (q (w 0xe8c2b447838f06 0x190c28943a38a02 0xaf250bc4c5126e 0x19543ac4ba78a0a) (w 0x2eae0d388b49753 0x12ca4c6c1af1319 0x140c5b84bad8822 0x2ec61b88094975f))))) (q (q (q (q (w 0x1d325d9c08503e5 0x5b40ed8bb583e6 0xda20edc1f700ae 0x102c0704bb7857e) (w 0x2eee04281f49773 0x27625decaf713b1 0x2eb45de847315ea 0x1bcc1bc86fe93b3)) (q (w 0xed44b445a38b46 0x11841bd87728de7 0x1cda4b4c4b3096e 0x2ea43b24adb95b6) (w 0x299e0d68a669753 0xfb634383ed0885 0xf4c198806515b9 0x110c2228a310776))) (q (q (w 0x245443c82ef0c36 0x118c49b88670bb2 0xfb435e4add81d6 0xfd21f6c9150fbe) (w 0x245435e867f087e 0x2c8413c443f8fbe 0x12c28b89789643 0x1c0c23086f692f3)) (q (w 0x2ef6020811c975b 0xfb224fc37b093d 0x17f451843ed81f2 0x170c19c8532977f) (w 0xcc422245338b7e 0x117c49b886710f2 0xc002811c8b7f 0x2f0e07c87529783)))) (q (q (q (w 0x31a5e2c03b0629 0x8645d740c78c12 0x1826114827a8433 0x2ebe3bc85250ef5) (w 0x2f1e2b281d31169 0x115a4d0c59d1341 0xec43264457875a 0xfd458283f69793)) (q (w 0x9b60d0826c960b 0x2f2e07b8311088d 0x2f360c981c902d5 0x1b1a5e7c2a50275) (w 0xc3a363c30d01d6 0x1d1a5e8c1690546 0x5a410e4b499692 0x3a44ac4bd382ce))) (q (q (w 0x66c291880097ab 0x2f5e19380089003 0x47613d88650239 0x10fa432c2130565) (w 0x1c2a21fc4130182 0x1084375470b8842 0x12cc25a870b06f6 0x2f6e210871a97b3)) (q (w 0x2f7639184730efd 0x12dc259846115e9 0x1ecc239872e97bf 0x2f642308bda8e5f) (w 0x1c6c209878c97c3 0x2f7e5f08bde8e37 0x12d438583790f8d 0x1c2e3f484ad0966)))))) (q (q (q (q (q (w 0x2aca3f4cbaf0efd 0x26ea5d7c1350d06 0xf6421c49bb8642 0x1fe41c283370f9e) (w 0x2d9448a86e309e6 0x2f3e0b48bce8873 0x12220dbc537036d 0x162622a84590b12)) (q (w 0x2eb43cc8a8312d1 0x10ea4b4cbd917be 0xde4397443b8576 0x1ecc48987b08e5f) (w 0x1a341bd8a8897c3 0x2f8e0da85209513 0xc3a432c2a510c9 0x13cc2dc49f393e6))) (q (q (w 0x2f9e28188b497cb 0x8725f4c165042e 0x13cc3cb4beb83a2 0x1bfc2928aa88f2f) (w 0x297237ec7030dfa 0x1eae3d887ab165e 0x11623d8c81903bd 0x263a40cc45511c6)) (q (w 0xc7615d831d0912 0x238e57a847315ed 0x152574c34115d1 0x7541a6405583aa) (w 0xd361228a9e83ab 0x2f2a547c4a3151d 0x29c3e54a9f894a 0x265e2ee89968f97)))) (q (q (q (w 0x18fa24ec49d1265 0x1784554463f8bbe 0x20c624c88309267 0x4ea3cbc5e10f2d) (w 0xf741d4413b82d2 0x1f5e2f187d68753 0x2992138c5e504e1 0x126433e4a658956)) (q (w 0x2aa65a1827c8cfb 0x276230cc4ab0c31 0x1284582449b8936 0x126624c8adc8943) (w 0x2e7a24ec5e30939 0x128c55949d98bbe 0x1ae62ee86b88947 0xd6218ec97d0639))) (q (q (w 0xae434d4ab386f6 0x1eae3d587a48d37 0xf341ef82bb133d 0x7340b543df9176) (w 0x1f6607787d8933f 0x21442e8899d15bd 0x2bde0e481ba95bb 0x1e4437b87970f29)) (q (w 0x2c16292879c8def 0x2b125a1cb510e85 0x244c31c4ac588b6 0x226436c46398b72) (w 0x28c23d0c7a10f46 0x1c0c3cc873300b6 0xa6450347338e96 0x1f7c2fe8b5a96a3))))) (q (q (q (q (w 0x74e0e98b0c96b7 0x1ade49986b70fb5 0x1e9a000c0010445 0x16d2111c5b90c72) (w 0x1cc444745b98386 0x88e1118be08c73 0x1cc63d184110f19 0x21cc1568ac30c71)) (q (w 0x1ed43cf478d841a 0x136400989ca8f4f 0x1e940fe86fa8f6b 0x1f6e1c48bac8df7) (w 0xdaa394c7050e51 0x256437f4ac383ce 0x1cd639a8744973f 0x1e7a5e5c8390ba5))) (q (q (w 0x11423c4c7890822 0x69c0b54be188fe 0x13cc18186fc97db 0x1bf61b88bb68607) (w 0x2ede19084891429 0x254a5f7c4630cf9 0x116422a83ad08b6 0x2e060d98b8092a7)) (q (w 0x4ea5f8c48b08a5 0x2fce0db883d0396 0xd9c15b83430fdd 0x72c0db4bf58da6) (w 0x172c5cb41cb907a 0xbd417c80e0972f 0x2fde1c6836685f3 0x2fe602480410bd1)))) (q (q (q (w 0x1cea5fdc3610651 0x2c425fec7450946 0xee45e44bff898a 0x2e2e1cd8b8a8773) (w 0x26b619089ad117d 0x2322182c4bb0609 0x24f2092c9c1024a 0x1b5c2dc48c98226)) (q (w 0x1aac35387cf0d6a 0x175c45089270836 0x16e6262852509e6 0x175e003811914a1) (w 0x1da2b9c3ad0ae5 0x43c4f046ab8976 0xaec1a1898e9143 0xc7c08c845493c3))) (q (q (w 0x29461e388f2863f 0x2f2641083490e29 0x12ae39b84ab0ea9 0xff641083fd0e49) (w 0x1dc392c3191041 0x11441fd83669803 0x1dc26084ab1802 0x1cdc254875687f7)) (q (w 0x1da1fdc3fb0953 0x55c08d4c019042 0x1d72601c0a500ee 0x1d8c3848b310b72) (w 0x16e63b0875f0eca 0x2940678077072e 0x1144183835f0812 0xe2c600888708a6))))))) (q (q (q (q (q (q (w 0x12ac03b83fb0b5a 0x33e1e08390814b 0x12ac03b83fb014a 0x29406787fc814b) (w 0x29603b84ab07f6 0x213c3248af10a91 0x221c601815d0536 0x10241c58397122e)) (q (w 0x114c5e4845106be 0xfec05283910782 0x29625484ab00ee 0x33e39b84a50eb1) (w 0xc6c41040a5814a 0x1fbc29c88208717 0x12e4214838b106a 0x12a42d580a487f7))) (q (q (w 0x21cc516878c814b 0x22252c15f0112 0x102400c85b90196 0xdb418384490646) (w 0x11ec15e82d106ce 0x244428284a48197 0x292240c48108fe 0xac431c44a58d56)) (q (w 0x1dc23f84811156 0x11ec23e82bd014a 0x16b40ae8077014a 0x11fc45f86cf0a0a) (w 0x1124204836d0032 0x233419184a505a2 0x29423d847d057a 0x32a224c4ab00ee)))) (q (q (q (w 0x112423f80df12ce 0x11f425284ab0b5a 0x12f42d580a500ee 0x29625480a500ee) (w 0x33a065c2d11071 0x2ccc29040a5814a 0x1dc0a780a4819f 0x2961ff8bf480ef)) (q (w 0x9ec5ab82a102d5 0x112640e8bf30a0a 0x1d4a23eca410281 0x12063af871f1152) (w 0x235c0de81651451 0x12a60d78a10894b 0x502255c87d11b9 0x1aae06985b98106))) (q (q (w 0x1e360d88b47118d 0x146a41ac537127d 0x176c3d943498692 0x2be42b3487d8bc2) (w 0x22a60698a40910f 0xdec02f8a890969 0xd1c345491180ee 0x245e54e87468d17)) (q (w 0x1e7a433c07710cd 0xde43ca4a29960a 0x1dc48a4a898ee6 0x1f9603b87e4953b) (w 0x1dc3c78a831229 0x2c1610781f2922b 0x27425abc53712e1 0x17843bd49d1856e))))) (q (q (q (q (w 0x2fce2f087949793 0x20e2600c5e10e8d 0x178c48a4c038852 0x1dc25949158f1e) (w 0x10c607584308967 0x2f9a5f6c22917d9 0x26344f74be782ca 0x21a603b886893df)) (q (w 0x2fb613e8bed04f5 0x2eba602c1030011 0x8245bb4baf80ee 0x263460289ee980f) (w 0x27be51487a2931b 0x22514c0ff14fd 0x19543ad4c05835e 0x1dc5b14c098eca))) (q (q (w 0x1b8e03b86e296c7 0x2b9a385c0770e15 0x2b9e14d830f13e6 0x1b72605c7e50d19) (w 0x2ac43a246dd80ee 0x1f5603b87d49563 0x4da099c0770265 0x1dc1f9413780ee)) (q (w 0x12de03b84b687e7 0x4c209ac0770269 0x1dc404413180ee 0x111603b84449013) (w 0x1102221c0770885 0x1dc25a444180ee 0x12c603b84b0896b 0xfe21fbc07707ed)))) (q (q (q (w 0x1dc1fa43f980ee 0x111e03b844687eb 0xd6a1acc07706b1 0x1dc1ab435b80ee) (w 0xd7603b835c86af 0x244a3f1c0770fc5 0x1dc494491380ee 0x1fd603b87f49253)) (q (w 0x24da2ecc0770bb1 0x1dc3ef493780ee 0x1b9603b86e48fbf 0x25da18bc077062d) (w 0x1dc36f497780ee 0xefe03b83be8dbf 0x25d235ec0770d79 0x1dc412497580ee))) (q (q (w 0x270e03b89c2904b 0x1faa167c077059d 0x1dc4fa47eb80ee 0x251603b894493eb) (w 0x26a23fbc0770fed 0x1dc3eb49a980ee 0x1fe603b87f88faf 0x1b824d1c0771345)) (q (w 0x1dc36c46e180ee 0x9c603b82708db3 0x2d92320c0770c81 0x1dc5b94b6580ee) (w 0x99e03b826696e7 0x4e235cc0770d71 0x1dc50b413980ee 0xfb603b83ec942f)))))) (q (q (q (q (q (w 0x25222dfc0770b7d 0x1dc3f0494980ee 0x2f6603b8bd88fc3 0x10fa5efc07717bd) (w 0x1dc21c443f80ee 0x1ec603b87b08873 0x2f92111c0770445 0x1dc3d04be580ee)) (q (w 0x2d6e03b8b5a8f43 0x2612559c0771565 0x1dc4b4498580ee 0x24e603b893892d3) (w 0x1a22411c0771045 0x1dc425468980ee 0x24d603b89349097 0x254a2a6c0770a99))) (q (q (w 0x2efc3ef407780ee 0x2efe34387de92a7 0x159c4a683431231 0x7c43a64c0d872e) (w 0x304633f83f6981f 0x17ea609cb6b0e6d 0x6c0bf45fb897e 0x2e640f84c1583e2)) (q (w 0x17409b4b9983de 0x30660d880ce982f 0x106620c841f0cad 0x12d2036c06d06d9) (w 0x4d220fc37308be 0x2ec2f94c1b81d2 0x20164028136983b 0x1a3425b4c1f80b6)))) (q (q (q (w 0x15341bc8c218f86 0xf5404e864c9847 0x309630d85d8813b 0x44407e4c278262) (w 0x30a642b893681fb 0x1b7a580c0071601 0xcfc5fd4c2b8342 0x30b621084b297f7)) (q (w 0xbee17d82f5117d 0x1f0221fc5e5087d 0x2eec58447c183fa 0x287e50f836e9613) (w 0x30be60685050795 0x253a618c1b11421 0x240c0b54c33886e 0x2a3a61ac1af120a))) (q (q (w 0x19a61be89510cd2 0x14ee28e853b149d 0x2f2a61bc3b50db9 0x111a5e5c53716ae) (w 0x9142e84c39876a 0xf3605483cc848b 0x4d2194c3410651 0x152337c66f0c36)) (q (w 0xfe1b58095007e 0x10c1968ac30375 0x1fc57f4ac38392 0x2bfe0dc81bd0006) (w 0x7ba61dca77115d 0x29c4c34c15982a 0x30fe0fa874c987b 0x175a620c6870945))))) (q (q (q (q (w 0x9aa2ebc1bb0096 0x26720e3c1c70382 0x2b141ac4c43891e 0x18c443c866d0946) (w 0x128a316c30d0c5a 0x19bc1ac4ac588b6 0x28e418380e30cdf 0x175c0dc4a3988a2)) (q (w 0x13041b883588373 0x2ebc30b845b105a 0x4d22ebc30d026a 0x20443a9405b80b6) (w 0x2ebe1da84429023 0x228615e88511141 0x2a92622c0e30d79 0xcfc49f4c478a6e))) (q (q (w 0x225c372493f8a36 0x312e02483289893 0x313620a80c107e9 0x1702627c67f07f1) (w 0x17f409a4c519852 0x24da629c0690fbe 0xd541fc45778aee 0x1b921aac4470262)) (q (w 0xe6c2b34c55905a 0x316623084b298af 0x236262dc5030ad1 0x29ba414c1bb1052) (w 0x23660d382970402 0x1b9262ec01d05c1 0x17746284c5f91f6 0x2bc11745dd8a4a)))) (q (q (q (w 0x31861c484b498a3 0x30ea631c15b1825 0x5646094a7b94f6 0x319e0bc8bba98cb) (w 0xe246308a6b0ab1 0x31a61d58a1a94d7 0x279a635c5230ffd 0x69c636c30f0486)) (q (w 0x15a41b184ee98df 0x24842e7436383e6 0x6c441e4c71853e 0x31d612386ac98e7) (w 0x2a1263bc4ed06dd 0x31e641c848d0a02 0x7cc27782f318b9 0x3176281817718b6))) (q (q (w 0x2df62b28b7d1169 0x21c51084e503e5 0x1fee3f287fa98f7 0x1ffa242c4850d61) (w 0x14dc34f46b18b42 0x1a7e55a8a770d9a 0x304a53bc20d0e99 0x31f60ae8ab5829e)) (q (w 0x22a5becbab16f9 0x7c4580895f021a 0x95e12b88729603 0x2eae1da830d088d) (w 0x31fe3ac87550ebe 0x1cfc3a28bab0e91 0x268456347498e76 0x2f2c41c847f10ee)))))))) (q (q (q (q (q (q (q (w 0x1d8429b85cf0ba6 0x18b439a49a18eca 0x53c25d8b6916da 0x2c84378875300be) (w 0x834109821b0e9a 0x21dc3ac856703ee 0x174c501890708fe 0x176c3b281570b9e)) (q (w 0x1d7c44085e10ec2 0x1bc421887368427 0x55c38f815f029e 0x10c623f875908b6) (w 0x1cdc442820d11f9 0x53c3ab8b35102e 0xb4c16a82f702be 0x20e415f82d10e12))) (q (q (w 0x10c43aa86d302ba 0x2204246847f10ee 0x176c3b285410ebe 0x1d4a16ac5e10ec2) (w 0x1d34590830711a2 0x7dc1068bf711fa 0x53c44982f50e6e 0x12e41f282bd120e)) (q (w 0x148c3af888102be 0x17843b085410a86 0x176c3b282d50ba2 0x1cdc07487b08863) (w 0x17c3a9814f0342 0x8fc3a68b210de2 0x7dc563820d0436 0x150c3af81570e3e)))) (q (q (q (w 0x1d6407585d6891b 0x1740cb891f0bf6 0x1bc439b816b1466 0xacc0af814f048e) (w 0x17442188755091a 0x1c7c2a1854105aa 0x1d842ed876502ae 0xb563af88810bc2)) (q (w 0x1d54369896f1071 0x84c23f848f10ee 0x1d8444082d50ba6 0x84e2ed87650bc2) (w 0x220c2658bc10891 0x25bc453859d029e 0x241c5ba8ac7041a 0xe5c5e5883908fe))) (q (q (w 0x26842e785d31406 0x1d940ab82130a6e 0x22042f087610bb6 0x20d402e8a388427) (w 0xf840a784cb0e6e 0x1d5437888e70b36 0xe941ce8877057a 0x2d5c5ca882706e2)) (q (w 0x1d843b285371746 0x1742eb875885ab 0x28cc39b891f01d2 0x1bc42e6814f097e) (w 0xe941ce88770eaa 0x55c38f8567104e 0xb543af829b0ea6 0xa8c56382a502d6))))) (q (q (q (q (w 0x176c3b087650426 0x175a1cec8810bc2 0x1bc439b84bf00ba 0x63c0af814f0ad2) (w 0x3bc47a874d15f2 0x1d4c0ab871f061a 0x4e2077c5230ebe 0x304c56481a101d2)) (q (w 0x31740a7874d0e6e 0xf0c1e084cd0b5e 0x1d4c0ab871f0742 0x1d6448f875f02ba) (w 0xa0c14d875501de 0xb541ce85410b96 0xa8c56382a502d6 0x176c3b087650426))) (q (q (w 0x10da09cc8810bc2 0x13041ee88931042 0x3bc3ac891f0272 0x57414d82830eaa) (w 0x2b1c152816b05aa 0x1d842a088810546 0x1d941ce85cb0bc2 0x23d2077c2130bb6)) (q (w 0xc1c50c874d01c6 0x253415e8c0d15f2 0x224c4108c5b031e 0x3bc25c83970ad2) (w 0xe7429185410b96 0x2b1c0b582d50ebe 0xa6c15182a50ea6 0x1d843b282130506)))) (q (q (q (w 0x3be44085e10bb6 0x29209ccc290b89 0x2f5438f40a58b5a 0x57c0ab87370de2) (w 0xd0448c4213829e 0xdc32642a5929a 0x27d44aa809b07a6 0x4d400686870b7e)) (q (w 0x3a435e87df0bfa 0xb564338a9d05de 0x1cb21cec3310625 0x9ac01a800d033e) (w 0x1f7c2fe86bd026a 0x195a1d0c937105e 0x1d721e9c40d081e 0x2a721eec5e1101a))) (q (q (w 0x116c3ad83e181de 0x234a218c14f144e 0x7c52044378292 0x1dc2224c6af13f2) (w 0x1924505448d8a2e 0xdb41b7851713ae 0x19e41fb82c50eaa 0x1ab422d84b30d1a)) (q (w 0x15fc3ae80ef0b9e 0x8447080b90b52 0x640a7875b0826 0x9ec45487571482) (w 0x12ee06687090536 0x5a44148b8513e5 0x112429b8bd28baf 0x211455585cf0bae)))))) (q (q (q (q (q (w 0x12ec45488bd045e 0xa6c13d80a711c2 0x175e2318a9c8977 0x10143ac85fb81de) (w 0x238425d804b11a6 0x51438f814d027e 0x1c240a7875b0842 0x29743af44058292)) (q (w 0x9f413d81b5043e 0x1d7459886450506 0xfac2d685ab1146 0x2e1463444bb91a6) (w 0x1db40b488291176 0x1d3448887548c5b 0xae431684490642 0x1db435f8307092e))) (q (q (w 0xfd43ac83ad08b2 0x22a406a87570cfa 0x4fc05c80a7045e 0x12ec33c814d0de2) (w 0x1a34458868f10ae 0x177c3848421130a 0x1c7c0a7875b08e6 0x5242028765028a)) (q (w 0xa0c41140a78ec6 0x108423980a704f6 0x1d6c2ef81490e12 0x1d8c0a2871f029e) (w 0x9f2053c4050eca 0x29e0538281187a 0x148c28e89630ebd 0x170c2e285950b2e)))) (q (q (q (w 0xa0413e85850506 0x16cc1e887f28893 0x134424b852b0a52 0xcb428986bf0a22) (w 0x1d6c3b285df0ebe 0x165c41944d1860e 0xcf4298816304a2 0x3b42f884a100a2)) (q (w 0xc843ac892b076e 0xc1c224819b09a2 0xdb41b78371067e 0x9c1d682bf0eaa) (w 0xfdc16582c50586 0x16a4451875d07ea 0x1f3c25d80a70ada 0x1a0435388b110ae))) (q (q (w 0x1a3c348860d0cf2 0x261434c868d0d26 0x10143b284730bbe 0x534378813f0172) (w 0x1d6c21081450e3e 0x1460a48709029e 0x1084053c0ef0965 0x4fe21083e081db)) (q (w 0x1d6c0a482c38e12 0x208425c42cb829e 0x1460288858867b 0x1334277440590da) (w 0x21544f544498b52 0x1c7a250c413096e 0x51415782cb14da 0x235c39585170eb2))))) (q (q (q (q (w 0x282c5dd836f00a2 0x21c42c862b0042 0xc4a040518006 0x21c3578051000a) (w 0x15f42c3824c8977 0x227422883cd016a 0x52442d82b111e2 0x24c10682af029e)) (q (w 0x4043958abb05ba 0x140f984bb0642 0x2d1a05ac08700a2 0x248457284950d5a) (w 0x83442d8279113a 0x47c0d888c7145a 0xc0a2814f029a 0x1cac18d8175000a))) (q (q (w 0x2d4011836f1436 0x219a05ac08700a2 0x23fa08fc5df08e6 0x24040b58b670c92) (w 0x93600188d702ea 0xf363b2811f157d 0xdc4080871f049a 0xdbc50d8a1f089a)) (q (w 0x14400188d70046 0xf32080c0b5010e 0x2b3c1b88649154a 0x21c0f980ff0e3e) (w 0x28840118bbb04e6 0x40405a8003022a 0x19843b0424d80a2 0x1a1447d85110a4a)))) (q (q (q (w 0x174c53684450eca 0xdac1528343060e 0x66c139824d1586 0xb7c0118bbb03e6) (w 0x2884567871f05ba 0x40408a80ff0eb2 0x14407180b50ebe 0x7d2028c0870006)) (q (w 0x2d60438a1109da 0xdac05a804b0949 0x352080c08706da 0x1c023893d0292) (w 0x101404380b5094a 0x10c40bf40d580a2 0x235c196816510c2 0xcfc02581bd0012))) (q (q (w 0x40404380d506de 0x2182126c051080a 0xf36004832d0862 0x1c7c3ad8a270fb1) (w 0x1d640a1814b076a 0x12449e832311a6 0x1d8c0778757079a 0x93450885a90b5a)) (q (w 0x40406a836f067e 0x1442028753010e 0x1c242508abe8093 0x1d8c42c80b9019a) (w 0x16b43ab80ef0b52 0x2844395875906e2 0x2d41b783251436 0x3360288049010e))))))) (q (q (q (q (q (q (w 0x1a043468653157d 0xed406680e3088e 0x1d5c18383710eb2 0xdbc50d872b0ec6) (w 0x284405a85a90b5a 0x2d60248051010e 0x43c3ac846316c5 0x6cc00480fb0e3e)) (q (w 0x2afc0288049016a 0x2a1c165405186e2 0x2bbc05ac759028a 0x21c028814f0eb6) (w 0x2d43ad40518092 0x12404380511576 0xc1441c4049829e 0x30443ef4051897a))) (q (q (w 0x22ea066c2c5016b 0x52438440d58792 0x1fac0a7875b0842 0x1d6c07dc0ef06f6) (w 0x1260248755029e 0x126024814d0de1 0x1b82080cbbf0945 0x14dc438410f8b1e)) (q (w 0xe041c3885e8287 0xa3c14885ee8297 0xb2e20a87f4849b 0x144a182c34d13cd) (w 0x6d44c4432598be 0x169c22940fd81fa 0xd362bf857d04f6 0x223a1e6cc150e99)))) (q (q (q (w 0x13ba202c1650a86 0x82451542d985b2 0x1ffc28a88de8863 0x16a42bd85850992) (w 0x1296612880e8947 0xe3442889c111cd 0xc845d243938726 0x45c35988ba8977)) (q (w 0x64c40e44bd800e 0x62c35744d19746 0x2ef2294c1b103e2 0x1145fd452b8156) (w 0x1a6034835c8a63 0x1bba2a1c7b9166d 0x1e6a2bdc74714c6 0x25943a5457d9116))) (q (q (w 0x16563a2873b0e8e 0xfd22cbc4130dd5 0x1b8c4238a9d15d6 0x1d2c48b855687eb) (w 0xd1456b45a78e8e 0x11fc247832c868b 0x123c1508a588b8b 0x168c583879e891f)) (q (w 0x18362c787fa8b47 0x19ba315c5e30fa9 0x18b63ba879d061a 0x5aa1f6c46107d9) (w 0x1122326c18d0d9a 0x140c51584ef0a2a 0x287a329c92502ee 0xc5fc466f8046))))) (q (q (q (q (w 0x8fc0938aa88cf3 0x19f614d88df11c2 0xdac342c6491549 0xd0c570468f8f7a) (w 0x9ec3478ae9109e 0xc3c0f9885b0486 0x1a3e14d88d90362 0xcfe1b7833f06d9)) (q (w 0x2d3a349c4871371 0x5a453c46a784e6 0x1bae5d38a848d7f 0x2ab2243c4871339) (w 0x1522395c47f1042 0x232a39acae10d7e 0x12ca3b8c08505ba 0x1f2c0a047d58822))) (q (q (w 0x1b603688828fb3 0x261215dc2bb1349 0x179463047f38bbe 0x1fee2ef8c588feb) (w 0x352406c34b13c1 0x24bc18e40d5800e 0xfee1cb83fa863b 0x151a34fc1690d3d)) (q (w 0xc03645478e6a 0x177e2ef893880db 0x308a39ac5db1045 0x44461a480f8bca) (w 0x208e1048c5c902f 0x29ea07ec00701f9 0x178c18148278542 0x88e43e82228607)))) (q (q (q (w 0x2f92414c1b118dd 0x176c087482f8bc2 0x176e2f28688821f 0x14ea344c07b102d) (w 0x5a4413453b8362 0x12662f18498902f 0x162a413c1590e05 0x2145bb434d869a)) (q (w 0xcb61a1832c90ab 0x9ec35684a30159 0x104431540ad8536 0x1cae1e0872a90af) (w 0x1bfa430c1cd111d 0xa8c3f346ff8bc2 0xde429288248fcf 0x1fac4718a9c904b))) (q (q (w 0x1d0443f8c2c90e3 0x21f63be852890ef 0x2892441c23f02d5 0x1e2c3fd487d90fa) (w 0x110c34181348f17 0x1a0e5a381f08887 0x24fc2b38bcd0ac5 0x1d2a29cca5f0a72)) (q (w 0x1c1c39f874113f6 0x3840ac802c8ac7 0x223e0d48c149117 0x229e00280070115) (w 0x1e62454c0eb0e3d 0xdec43347118e22 0x1d9424f86f09163 0x127e3aa87370eb2)))))) (q (q (q (q (q (w 0x17e62e985f90565 0x17e216ac46305a9 0x14e441a48cb9892 0x1d04316878e8a73) (w 0x17f42f187de8c5b 0xbcc1d348d1826a 0x15942b48541073e 0xe7e610813485e7)) (q (w 0x4721d3c4610efd 0x47611482951536 0xfca1d3c3a70ee5 0x2c240fa4773858a) (w 0x238e16e8a1e91a7 0x156c2ab83790fd1 0x1154529845891cf 0xb3c31086a291e3))) (q (q (w 0x23d611b8b2a8d47 0x106c21182511645 0x1fbc21484c09203 0x43401180088fdf) (w 0x1ee44f849078d5e 0x19c09b47b987c6 0xfcc548875c9223 0x1d84499875c922f)) (q (w 0x12dc1bb8b7e9233 0x105406649258966 0x24e6383873d1826 0x1c7c37886c70ebd) (w 0xc50f46c78ec2 0x9f42958278927f 0x3ac5b487208a57 0x1d22390cb590ed6)))) (q (q (q (w 0x1dae3ef86870d7a 0x17f43aa89590de1 0x6844a449418fbe 0x259610b8c5a92c7) (w 0x262a4c2cbc30eb1 0x1c7a4c4c0051782 0x1054383499d9462 0xaee15d88209343)) (q (w 0x9123dac7b509ad 0xce42864245848e 0x2a543af43318662 0x2844011893e8673) (w 0xaf249fc08703ea 0x148217dc9b705f6 0x16c413549a581be 0xd76336835c8b63))) (q (q (w 0x20d24e0c81313f1 0x182241ac53712d6 0xa545114609852a 0x146c400852092d7) (w 0x275e623881c9003 0x1faa4f0c41116c9 0x13c43df49f186f6 0xed407c84468f7f)) (q (w 0x1e742be8a3e93e7 0x75428d49f58f3e 0x1fc254405380a6 0xd2c2b541d58006) (w 0x1a1c2224347868e 0x12a6208882e8697 0x1d1a0e9c1d30a39 0x132a2b5c74b128a))))) (q (q (q (q (w 0x83442d868312d6 0x14aa341c1b1118e 0x283c455814902a6 0x22d40d389b3052e) (w 0x28b412b816a905f 0xa5c2958a0e928b 0x10f40a98149034e 0x2d4c612899c852f)) (q (w 0x65c565887300ae 0x54c55e8297128a 0x16ec21e882f0292 0x25162d68c12852f) (w 0x2af461280e30266 0x65c45586390ac6 0x96c5c28957087a 0xa644398197052e))) (q (q (w 0x26762dd843d105e 0x2f7a3c5c4210f15 0x5824d9c5bb1816 0x1d6a4cec297133a) (w 0x26744468c7b1366 0x16ec21e882f157a 0x183438c4297852e 0x91c08e875b0f16)) (q (w 0x554278816b157a 0x93c14b8159029a 0x16ec21e882f032e 0x47614b81591156) (w 0x2442b385230271 0xa0c5168acb157a 0x55444c811d10e6 0x10f42dd882f052e)))) (q (q (q (w 0x1e740808774823b 0x4e64308b988203 0x2a745b2838516fd 0x74c5a38b38852f) (w 0x66c60f460d8362 0x1e2e20887f28e33 0x26ea417c10b12ad 0xa8459448618976)) (q (w 0x11741bb8656911b 0x107c20c8a9d0fd6 0x29a220fc7df1056 0x111a3f5c45b1336) (w 0x1a1c07986bd0136 0x66c402499b8fbe 0x20165d1883d03ee 0x22ba4cec3071255))) (q (q (w 0x26ce0d88a990cfa 0xd8a4ddc20d03e5 0x5de28181770412 0x1aba08ec20d0239) (w 0x2a9a00cc01f0032 0xde408f401f89d2 0x140e5ab8c4686c7 0x25c64b88aa50acd)) (q (w 0x1e0e0b2818f0f05 0xd524fdc1a70d7d 0x287a1aac3b70186 0x10621dbc36f0096) (w 0x140c5d14a03983a 0xb74042836e8a07 0x2c6c2b44a0f8642 0x288e1698a3a9437)))))))))) (q (q (q (q (q (q (w 0x1a341fb89df096d 0x277e30a87c3108e 0x6a4101801f03dd 0x53c14d89b2803f) (w 0x289e2ae8b988353 0x179c22d824d0c89 0x39400783ad08a6 0x4dc62680e301ce)) (q (w 0x186c33f82530266 0x1f7c05a89130dae 0x1d6438f87e50bb2 0xa3436c4a2b8816) (w 0x17762c785dc9463 0x1d8a51ccc55151d 0x117c42f4a3f8b52 0x1a34535445f88ba))) (q (q (w 0x29663f28a538d6a 0x279c0bb85ad1045 0x205e266881704b6 0x4f4040881310c5) (w 0x18b44688b4294bb 0xbcc0858653094e 0x2441c681610e1a 0x65c2b48a8506e2)) (q (w 0x2b4123859b04b6 0xacc2d587571826 0x29bc13a80e300ae 0x20ca179c29b1672) (w 0x129e30a87cf1122 0x18b62a482b71865 0x14415f841507ed 0x93c253862d109e)))) (q (q (q (w 0x166c2c68a6f1682 0xc3c123825b032a 0x23643ab8b3905e6 0x4c430a88470566) (w 0x304c02b80e30536 0x14460082ca80a3 0x1634159824f0eae 0x236459c82f3061e)) (q (w 0x178461340518536 0xbcc02887170e0e 0x15c2d58c1301c6 0xa6c2bf830e80a3) (w 0x2214162875c8263 0x1c2456081310ca6 0x1d5439b85ab0eae 0x2fb44098bb3003a))) (q (q (w 0x15c0f5805110c6 0x236453781af1672 0x167405640518536 0x19340c6827502d6) (w 0x7cc52e80508263 0x236453781af0262 0x1d52028c29b0566 0x142098c6f100ba)) (q (w 0xa6c15988d904b2 0x25ac2ce8a96831b 0x834102820102d6 0xdb20c6c29b031a) (w 0x4f4525889d120e 0x2a644d9844d0652 0x2834093869d0352 0x234a0d4c6ad0536))))) (q (q (q (q (w 0x20ea165c1b115ca 0x9e4506804115ca 0xe7a179c29b0362 0x1d02253c75b0816) (w 0x129c37787471386 0x168c07088910816 0x544c4847f02c2 0x5e43578057027a)) (q (w 0xb2c17980090032 0x28bc12081a90996 0x6c4071812704f2 0x1ab41878523141a) (w 0x7dc0c6829b0ffe 0x8140b582b10416 0x2d943a042cb841a 0x250443442f39282))) (q (q (w 0x129e071845b0092 0x12417988cb0f11 0x82c2d18891094e 0x90c13d80e30562) (w 0x5ac165820d0536 0x10543ab42b1840a 0x2f2402e87d285e7 0x1dac60086ff17e6)) (q (w 0x304c59282f30ec6 0x53c0ae862d0e12 0x82c3ab818d0562 0x38c2d08ad3041a) (w 0x5ac165824304f6 0x794347829b040a 0x5ac165892103ce 0x7ca02ec20d040a)))) (q (q (q (w 0x4f447742b198ee 0x1ab457481270562 0x16bc40b86cd048e 0xacc61d81b104b2) (w 0xac614d818d00ba 0x16bc0b58c7918e9 0xc1415883cb032e 0x1741598c3b0362)) (q (w 0x1ab2158c29b031a 0x178c58e42cb98f2 0xe8c56e876b10fe 0x1d8c3ab8c1302c2) (w 0x4345c181f285e7 0x49c16582f3027a 0x91c07186ad08b6 0x1c240d788170d9a))) (q (q (w 0x30ec0d8830504b2 0xa6c0c6805d0566 0x27ec0c685af0562 0x724578405d831a) (w 0x17843b0413d8536 0x38c60987370d7a 0x2bc209ec13d0b92 0x59414d884f17d6)) (q (w 0x4f445586c0831b 0x1d6a09ec14f02ba 0x23f409a42b190ae 0x1fc4368861b0597) (w 0x116c3eb85b7111a 0x1d6c15885e30822 0x213c22d82b085e7 0xbcc3ab42b1839a)))))) (q (q (q (q (q (w 0x5640a4813d00ba 0xac447042f3849e 0x4f43ab82f301c6 0x270c3a342b1849e) (w 0x186c1658b490dde 0x1d6c3ea84110d32 0x116c44885c901c6 0x1ab44d8881b0a46)) (q (w 0x1d5c158858d0ffe 0x1743a6813d0536 0x3092158c1590292 0x219a179c2cb1122) (w 0x224417987410fe2 0x172442780e308b6 0x2aac43281c903a2 0x1740a481590562))) (q (q (w 0x2a743ad41d1827a 0x116c38688910563 0x2aac4328211031a 0x96c0e8813d00ba) (w 0x4f60b4816503a2 0x63637c8c1f0e81 0x22bc61d8bd31555 0x163463541d18536)) (q (w 0x1f3c44b85b30aae 0x17840fe86150c2e 0x1d843ae813709e6 0x1cdc56088fd0de2) (w 0x1d5c0a7874d1826 0x15fc356421180ba 0x128c4028b210b8a 0x2c6442185af00da)))) (q (q (q (w 0x221415f82c50eaa 0x2b0447e87090eba 0x84409e829b0eae 0x304c02e874d02ae) (w 0x57c0a78737029e 0x846622827a80db 0x2b2158c45b0561 0x1ab2179c59d0452)) (q (w 0x1c342d7857f0562 0x16ba158c06d1122 0xac410843a38afe 0x224414d8c130e6e) (w 0x2bc2fb421180da 0x23242dc81bb0012 0xac608a8923135e 0x31243ae87970de1))) (q (q (w 0x1d343ad88910ec2 0x8440a6806d00ba 0x129e036875a8423 0xacc0cb869f02d5) (w 0x155e14d821b173a 0xdc4356845b0961 0x65c59085690afe 0x5ac10b82b30a06)) (q (w 0x17414d85af05e6 0x129c4408c0b027a 0x1b6036870d0422 0x26bc03b83210371) (w 0x1d8c5f78759022a 0xa6c0a2871f0b52 0x1d5c560813d00ba 0x2c82108c5e300da))))) (q (w 0xdc459389651106 0x12cc25b876108b6 0x4dc3e1868d1012 0x1bc4108873711fa) (w 0x1b409e805d0536 0x178c3aa87571582 0x26f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2140056527769685803014),(12,1058448728514551943),(15,1085496718316134573),(19,10330573020586223779857),(30,126033247002113479417102347),(31,586846450401634976841080094856),(33,114363102224523),(36,1433759),(39,15717511525130361974661126),(40,9335146978822633939096),(41,76171182131347187381174413),(42,130302598029450),(45,1288055334031802385),(46,139102583742639),(52,12322780866295170981919),(54,1139537163924758680),(58,1085463728873529489),(59,542278793643060787966204633110),(78,28110587807869520008265734),(82,72846414689911934054695119),(83,193520556802136),(84,986404327542382734),(86,1139544862452310194),(90,576509136654090262),(95,15089576277628300705802),(99,14462634676551925514246),(100,842260551761551502),(101,9335065932723656450247),(102,4722830402015615115286),(103,581900130816564151434016440476),(106,8966171582545995710611),(111,1859799),(118,193520556802073),(119,129),(125,87417684615185),(126,8929282580402863816843),(128,579423645832091459789945266202),(130,120407060603014),(135,68727195140188),(142,72846414716917036459466843),(143,68725986951197),(146,626468692572326017162544390299),(148,9298167940976408625341),(152,113259361591311),(153,157232243359766),(154,157232243359758),(155,626462344309518711641883656214),(156,72846377850444439491027112),(157,1139543762806472877),(158,139102583742637),(159,6510313497),(161,9335137998013403193519),(165,1747449987371507729),(177,222104838832168),(183,31131758528153741401669642),(187,8892371099300633370793),(190,313095504809186272934324138565507451306119),(198,554644895482819806191220506646),(200,537330963343554408828233695367),(212,5132053817611911465143420799279248),(219,76473450479738993033724076),(220,73148646149317538956542123),(225,63145794036037720617211347521329856569),(226,7464233777429623068099558614106184),(227,1414190210337841178),(229,76473450479738993235148974),(232,76473487395723697307598992),(233,9298240006267967348906),(234,1035941726299480203),(237,3288653839),(244,11879637135),(264,626462345047546108827252039702),(265,157245262913595),(268,1085494517682217105),(273,9298249016216268767288),(278,12685041819),(284,931043344366755119139971072084),(287,139102986346675),(290,139102986379445),(292,1139543212648267957),(294,1747465378990456861),(299,1085470876437438617),(300,12416549017),(307,4722848401019082522671),(310,94904624852840169098043423),(312,4169432588351825117201),(315,6899879516919020281999),(331,15053119693626358374488),(338,579425459774628592790428836040),(342,9298244482926741102748),(344,542280306054979657979772788886),(346,220457719136328),(349,8892389116998886039767),(353,10201342044),(357,1288125160603508762),(359,846849518089030855946956030024),(362,4722803382065238892573),(364,8560329705973458714759),(369,1035945026109628550),(377,139104529899701),(380,7416487435122425118868),(381,1058466323519627468),(384,1139543212648243404),(385,7464550728467797449355859845718064),(386,76473487395749536770498732),(388,27506272503543844001349638),(391,9335151511563211866284),(395,827043686533867342118183862342),(398,8929282601847367581901),(399,990912328303599755),(402,576519582752784426),(404,995415378242396298),(406,1067481769178652810),(408,1630361895557537869),(412,128658296430691),(414,8892344074404871397580),(415,113813212414094),(418,111611974221965),(419,1085495068377850032),(420,1058470171273437386),(421,1932094823784333338),(422,73450582456313818746601626),(426,7018560560291902968517781446934547),(427,1504246261309063238),(428,1504246261309063182),(429,1504246261309030414),(430,1932087675817869326),(433,563012082338488349),(453,8670983143871089336523),(454,132505379938511),(455,116562259992721),(456,123709286916303),(457,9335137998014544224463),(462,12175256457150223441930),(463,38689205292379182997913614),(464,2596413366571885129873384861286418),(465,134705611194547),(467,9298140911124588765262),(468,8855450582408893153424),(471,27506272503542194532073478),(475,8634058125027579355278),(476,34759827421229969580310534),(479,846853145309220565352855535686),(485,1085495068646301872),(486,1035924682728341550),(489,1837521980254511180),(493,127243722573444371188432916),(494,1693479911312523320),(495,599233709255209296722970951818),(496,6510313560),(502,38690238350585758451458079),(505,1540279456911474758),(506,66194370797589734380724246),(507,1540279456911376406),(508,1540278906820018198),(509,8892389113150259781839),(510,1058469622188810455),(512,38689205292379182997913622),(514,1139543212312363181),(515,128108541042822),(524,1837521980254421017),(527,15053119678231719043097),(531,119311441690777),(534,3187027),(535,123709622419609),(536,1085494515534741673),(537,9335137998014879834326),(538,123159866687640),(539,117658415718539),(540,38690201533670900399611992),(541,1008925627301560472),(543,4169401059855831392281),(544,1558296054712647754),(545,3394610782210705539086),(546,1558296054712582170),(547,1558295504352788506),(548,1053969871657287846),(549,792729753027223687),(555,990912328102002771),(559,1747449987975569480),(572,37480131907821365445066780),(574,6604650535400697315462),(576,94909310753730187271462938),(577,3187019),(578,8670956116774760177821),(579,1139543762806726861),(580,9298240006267967611082),(582,4888642614005963576724028493488272),(583,1139534414541709485),(584,139103053611165),(585,70730683825120790760251596),(588,4243188036147985244189),(589,871585957584304634250622935127),(590,193520556695625),(591,9298140911128682823777),(592,316947410253449496662817054742),(593,139104530227387),(594,576510784042164238),(596,508963389251969080),(597,111833755868118620042059826),(599,1013431426891784399),(602,1585337444088905808),(603,1585337444088873040),(604,1085491220020134095),(605,1058470171944542347),(606,8634062628076712738963),(616,1139543212648169641),(621,1612350795918393382),(625,8892380109248801398926),(626,15637995687),(629,124807925784691),(634,13577312604388663763017),(637,3874280172425214066732),(639,931039717589260245355782144072),(641,1139543212648005808),(647,1914089222441812010),(655,129206173704365),(660,1058448728514699406),(661,65893393987035604224016527),(663,37783101318056363772248104),(664,119860794843279),(665,63140926257732844179407098236942032968),(666,37480722275694266527842348),(668,76473450479738995181469876),(669,76170997623352613364146330),(673,132505983983792),(675,8929305125893824938171),(678,1288072927291629590),(683,76473450353616762185285777),(688,932356186829086859),(689,9298167939323516878878),(693,76171181784504590567866398),(697,13651540937845836177511),(699,576524531696025650),(701,7464520993120554812133553014702110),(702,8634112177563386011744),(708,623995230898868868974619549850),(714,7464550728467797728603775821422622),(715,5608458770086332391440),(716,76473450488742895968469198),(721,1080987069696835665),(723,7464550728467797512414501032820766),(728,316950433268979296791528030234),(735,576514084724908058),(747,576514084724998173),(748,3539072),(749,62128917250127),(750,563013182924087356),(751,68725987016733),(755,213856219643910),(756,8486466158039661658246),(757,216055242899462),(758,218254266155014),(759,213308745809960),(760,222652312666118),(761,224851335921670),(762,1842036576742637608),(764,911200341589544677946864574544),(765,53332421574685),(766,3514655),(767,3547451),(768,14020088508102268911676),(769,256733769015558168),(772,133603213615258),(773,3449113),(774,9298240006267967332527),(776,3121439),(780,576504185093308433),(781,3547423),(782,216059672625224),(783,3187043),(784,3187015),(785,990912328437547147),(788,17531121683048928624328710),(789,522470889263661112),(791,3481903),(793,3547439),(794,1094478076094660755),(796,76171219020333934464827560),(798,3350841),(799,14020088509751603503133),(800,576493741612089370),(801,3416427),(802,1711436585595797564),(804,130307833077937),(805,3219787),(807,218258695880776),(808,222656742391880),(810,68725987041368),(811,224306009833544),(812,316940156329556390618482655263),(814,30830486416546749686562822),(815,13577366650333239574576),(816,76171219020333936612565192),(818,76171219020333936612573384),(819,3383631),(820,279806791444641315438356643857),(821,4722848418062922276878),(822,3514703),(823,70730204160208885702017159),(824,3449191),(827,4722848418613416312911),(828,1035945575932190859),(829,37783175023969511833575449),(830,9334966834837874622622),(831,3514711),(832,3383643),(833,9298217485518434066574),(834,9335106458522226229425),(835,3514715),(836,842272098110136459),(837,132505983885488),(839,626470203065373612714256285838),(841,9335142492817743012045),(842,3023201),(843,986403780672577675),(845,1008923428546789520),(846,129207784136843),(847,9335137971623983227054),(848,3481959),(849,893896075285153764909821575240),(851,8080525187430506422427),(852,1040449725315760270),(853,968387730009702535),(854,139104597278907),(856,1139540462392533173),(857,1053958323832209555),(859,4280153591239049674800),(860,563012083009585200),(861,8486488679886492393677),(862,70370824765462),(863,1139543759182471338),(864,132503702012077),(865,3449203),(867,72544182955744959367077919),(869,1058466873409667279),(870,102816753819802),(871,9298244509318241714379),(873,8634058125577939419334),(874,9298244509316563935374),(876,68727195009084),(877,9335151511563212128460),(878,576511335945879578),(879,576493191252230170),(880,576529479565672540),(881,3440768),(882,3473536),(883,38689869442725882091987023),(884,1842020078430904330),(885,8892344070006086434985),(889,104576695600647841765384221),(890,8633918497494601515146),(891,911196412949700897872745807919),(893,8855473062466562695215),(894,932356183070220359),(896,123709890977992),(898,702645111263797276),(901,8855364980475297538140),(902,123159664853081),(904,9298212975317508284491),(905,1035951069798907993),(906,1139543762471190745),(908,6309002671831384244241),(909,9298122867041077305433),(912,8043618172539943247899),(914,8302021240799134081227),(916,1008892088639234076),(917,76473450434699150415782092),(918,1918659564040838266886),(919,76171181775491893016797263),(920,1135030265761988697),(921,708177872841365309530366246959),(922,4612203985717024194620),(932,7018312956572696246439134701535258),(935,936862535503962271),(936,76473487305666550650331282),(947,968388282987135177),(948,9298217479472999424154),(950,120410617782426),(951,1103514963975757970),(952,8080642292017880490119),(953,12618036865563303231567),(958,129207784038539),(960,15090724729618677481482),(961,8634125667475641458857),(962,70730241089747271422206090),(963,11142315338119445266446),(965,1585335794821423133),(966,76171182131347188388061326),(976,76171255868779487197659196),(979,8855446057364291846193),(981,916151800327122249307646722098),(982,1085481323139809415),(984,1771099123350428139534),(986,7261360160768925175141195976376392),(987,12322934001327489499206),(988,1085495068377948360),(989,113813010628689),(990,113813011112078),(991,1612416773058781282),(992,11142342353119804121105),(993,3383583),(994,15436791923),(995,1080987066072694873),(996,6420237140058287759494),(997,103366643605651),(998,1058459725644046478),(999,3449209),(1000,3383599),(1001,34759975017706601956188174),(1002,1585337444088905815),(1004,6936818032266620067982),(1005,76170370064718250629636177),(1006,2892063),(1007,3506304),(1008,576504185093275665),(1009,70370824732686),(1010,3383424),(1011,139104530170037),(1012,9298240005716868702286),(1013,827010140613364059372920627214),(1014,8080642281020750913695),(1015,72846488530935822803460304),(1016,8855148803293056737310),(1017,1585335794821431325),(1018,1585329197751697425),(1019,4722884455657577693222),(1020,63779258556504),(1021,1585335794821455960),(1022,1058466873409683663),(1023,139104597409979),(1024,4766925866811376307484243003826190),(1025,8855419025868775497821),(1027,8670739917045080899614),(1028,1585329197751664657),(1029,104576695564619044209549341),(1030,1090001416650145997),(1031,34155733468823774910734358),(1032,11142887365091176865806),(1033,1094477525801844870),(1034,1711436585125765173),(1036,76170591763467142023053466),(1038,1139543212648366288),(1039,1139543212648317130),(1040,123709622509772),(1041,72846304045474638944657577),(1042,37783101309056311812907037),(1043,138548733771792),(1044,626470808745773039090908127403),(1045,3514721),(1046,3481935),(1047,120409074057373),(1048,12987070839973862924305),(1050,76473450479738995382894798),(1051,594278926635913260167079264398),(1052,139103322218696),(1054,1139543212648317098),(1055,1134993975368638494),(1056,1761394),(1057,1085491219147604166),(1058,134706416214162),(1059,3449175),(1060,2810143),(1061,3247018808625449877526),(1062,963857192078991494),(1063,139104060407995),(1064,139103053766856),(1065,15034138713),(1066,932341891634372743),(1067,522470889263652920),(1068,932341340804694166),(1069,12081045679),(1070,932341891634380959),(1071,213310893555784),(1072,8670987648569691291822),(1073,139100771729562),(1077,986391133402873998),(1078,102815008776326),(1079,842269348257251467),(1080,76169927396920721639481432),(1081,132503769120943),(1082,1139534415481421978),(1083,12987516721075648184345),(1084,3416411),(1085,968388282987126926),(1086,71032730812578761746538665),(1087,123155906568222),(1088,1835137),(1089,1139531664017686696),(1090,3247018808625449869326),(1091,72846414644858892733243558),(1092,8633787858466026315806),(1093,534850550051423518200377278598),(1095,8671005639326553186472),(1096,16107962497),(1097,132505715417264),(1098,34759974995184208725999622),(1099,3481969),(1100,1135030266030686301),(1101,8892371093803075444872),(1103,990912329109119178),(1104,9335038901779036364947),(1105,933974),(1106,1040445877024571527),(1107,927828394523099279),(1108,85768014127131),(1110,972895727079022663),(1111,1089974476467503274),(1112,576514084792033297),(1113,132502963200105),(1114,9298244509318241452204),(1115,76171219020309195453202601),(1116,968388282986643591),(1117,8634062630277010899082),(1118,8929070911222122234002),(1119,1058466322915647686),(1120,66196621656182437952249999),(1121,968387732895285383),(1122,7933032307878446350474),(1123,1058448728581857422),(1126,1085485721589465289),(1127,968361341193633926),(1129,932341341542989970),(1130,113812742193233),(1131,8633913992245169733770),(1132,12550791341),(1133,79167991570447),(1134,1666400589322010674),(1135,139100771729578),(1136,139100771664026),(1137,70730204196259672953536647),(1138,139104597278781),(1139,61149599567608198992587028488545640496),(1140,1139531116342493384),(1141,986406529451647123),(1142,134706416525492),(1144,8929210537655118545042),(1145,990912328639144083),(1146,14905532195049669197853),(1147,9335038907826819940491),(1148,1139543762471190740),(1149,3481963),(1150,95667175546895),(1151,139104060407989),(1152,400862152103395353),(1153,842269349196808334),(1154,96218677321870),(1156,9335038907826820432014),(1157,788221204657979531),(1158,986391134678106271),(1159,1288077324264357913),(1160,1288072926217814023),(1161,68727194976312),(1162,1008926173499719770),(1163,12618608887587232473170),(1164,1657456619703599152),(1165,563003285842837578),(1166,27506161805062804009533446),(1167,8634067138824709456076),(1168,134702725243050),(1170,123323420685049545634807887),(1171,13356005721448725102666),(1172,1288061931101593622),(1173,12765709902292852490266),(1174,32039412254177976394047494),(1175,1139539913509396685),(1176,1139539913509298381),(1177,1657386792527913008),(1178,576510784042164246),(1179,3408000),(1180,64683361205127472082444318),(1181,940873120095320660024565923891),(1182,932332544376094859),(1183,70730646931628243079741599),(1184,927820696665710618),(1185,114363102478471),(1186,127004197453847),(1187,8892389113150192607367),(1188,576493741612023834),(1189,1585329197751697487),(1190,8486466158589753508040),(1191,130307229155533),(1192,1612350795918622790),(1193,576510782163099662),(1194,12765561280205473407007),(1195,102816283861146),(1196,1288072926217846801),(1197,465561775549407417097021457150760446427167),(1198,9298240006267967471818),(1199,792729753094414482),(1200,391858249638551566),(1201,4722848401019082498074),(1202,132506654998697),(1203,76171182131347190535807180),(1204,871585958027251676400141205601),(1205,133603213615274),(1206,114852675792886373922201692),(1207,132506990485703),(1208,1139543212715114672),(1209,132506722107537),(1210,1504253408134668358),(1211,123624987840968476690931730),(1212,130305953980587),(1213,916177787583101432530488442964),(1214,1085496717980950733),(1215,14020088509202183315548),(1216,8154447280511064170674),(1217,1103515515208163498),(1218,119859249930267),(1219,133053592002706),(1221,1089973925570625682),(1222,8965964399368870273158),(1223,8929215044004330766538),(1224,8929282601297611768013),(1225,139104597278893),(1226,129205167038618),(1227,13577366650333038387277),(1228,9298244509318174744777),(1229,576510785048797203),(1230,12766061198457352970266),(1231,130304208887976),(1232,711652309981650974),(1233,12987196947361572855838),(1234,129207046324394),(1235,139104060407965),(1236,576524531696156754),(1237,132506721845329),(1238,8670956116774760267930),(1242,623994928667413969166757707983),(1243,1058466323519676623),(1244,8929215044004330725581),(1245,132502896558222),(1246,113809252556943),(1247,32039633624114613744893962),(1248,73450914353572713774268550),(1250,986399382491603098),(1251,9335142501614574272712),(1252,1040445877025063113),(1253,25995004526041467670028294),(1254,139100905898152),(1255,16980091048),(1256,1008927827197239452),(1257,1094495119531794579),(1258,1094477525197996179),(1259,9335137998015416565948),(1260,14020088509750865256508),(1261,9298244509316631068777),(1262,13208332681419164295238),(1263,710640149700425165869924671510),(1264,6510272592),(1265,15089918587487354241030),(1266,132502896591014),(1267,76473487395749536770457772),(1268,936862535436583047),(1269,12618090910408166268950),(1270,12618090910408166268998),(1271,9298240005718076661856),(1272,576514084523597841),(1273,104576326557677776622018591),(1274,7342856270845887814182767992504394),(1275,12987516751863383597073),(1276,1058448728716075162),(1277,1139543759182487725),(1278,1842004685268148230),(1279,986403780672577695),(1280,102816485294234),(1281,240187269024894923367306575878),(1282,1666400589322141778),(1283,986391685037899933),(1284,1049465718582927530),(1285,96768768532615),(1286,1058449279075868826),(1287,8670956121173276352647),(1288,1035924132972314758),(1289,896312544523829383),(1290,120960977551507),(1291,4722884455657577725994),(1292,120411087610010),(1293,8892267506061763010702),(1294,14832836704),(1295,8634058125027579117706),(1296,70730204160225930347012234),(1297,1085494517682487497),(1298,71032730812578761746538634),(1299,8892398124748231794858),(1300,7932942221043364503687),(1301,36058473758514445945178718567686938646),(1302,12685107368),(1303,103366643761299),(1304,563013181514407965),(1305,16443400372),(1306,96218677100583),(1307,968388282986668167),(1308,4722848418062922276934),(1309,1085481323207401670),(1310,1950085030084952078),(1311,1892466),(1312,98416425255046),(1313,986402131404865678),(1314,1089973925906169995),(1315,1135039063399309484),(1316,1058470171944542378),(1317,76473561110659443088392348),(1318,1693417239149862968),(1319,76171182131347188388020378),(1320,990912328974688403),(1321,1020139063828902778260771176465),(1322,1049453076279795854),(1323,1040445877024710791),(1324,76471457749431743892815889),(1325,1049465171377447046),(1327,129207784546474),(1328,927828394320977935),(1330,576504186167091222),(1331,1085496717980688557),(1332,12322934001327489499150),(1335,846779546095444138),(1336,133055739748507),(1337,1139543762470928564),(1338,986399381686542483),(1339,16174686254),(1342,1139539913509036205),(1343,968370137823658119),(1344,1135026963334570077),(1345,981868288160776281),(1348,8855419053355559501905),(1349,1139543212648366256),(1350,126456253702278),(1353,62678001901639),(1356,1058470170803527855),(1359,12765628834200420605963),(1360,623994626140594960057253593254),(1361,132503232192687),(1364,66800641758581733673123996),(1365,139100771778736),(1367,1139544862318485692),(1368,8634058098081557733406),(1369,12322861933837510909966),(1370,123709420666903),(1371,990912328639144093),(1372,13355929156955920621615),(1373,1058466322915647630),(1375,1302624),(1376,10201276503),(1378,12766142253354638237722),(1379,16174710961),(1381,128104850071694),(1382,968361341395034254),(1383,8634058125027780444298),(1384,9298167934925336166493),(1385,1103511113872875695),(1386,131955220553809),(1388,85765866643483),(1389,113260301246479),(1390,76473487400244890865991861),(1391,1139545409590984885),(1393,23575750664013640577925126),(1395,9335151511563211858072),(1396,128657693171867),(1398,13208386729564038815782),(1401,10671235153),(1402,9298086833846011830353),(1403,1053939631262097546),(1405,130305752514731),(1406,4746653365566915461945481910894726),(1407,70730646913613845308473515),(1408,510087819961685794521800114310),(1409,711630868967972894),(1410,1085463728604979342),(1413,1058466322848489614),(1414,9298240006267967209642),(1415,8671005660219421343883),(1416,13355924648408021327914),(1417,8043492070650799120522),(1418,132503500611645),(1419,76171219020333936411238600),(1420,8892272009660182266008),(1423,72846488553454369823391887),(1424,8633923006042299809964),(1430,1062978719843836079),(1431,1135040163111411824),(1433,65893947393870761792094364),(1436,1058449279075877039),(1437,990912328102273181),(1438,1058466323049701515),(1439,1085463728873414798),(1442,7674777890850203615367),(1444,8855148803289835233310),(1445,120410617364555),(1446,127005338452137),(1447,8080516174183870578843),(1448,120409073991837),(1449,1008910232930467870),(1450,1058472918575866025),(1453,8043483048051938156558),(1454,7637861857213501554830),(1455,8265123242997524987979),(1456,128655343083563),(1457,6510313552),(1458,6510280784),(1461,117657944973335),(1463,1630433370859986986),(1464,1085495067438088337),(1465,563012083009732650),(1467,792729753027199111),(1468,1711436585126035516),(1469,1824026575072108616),(1470,76171219020335034714685615),(1471,1837537373954220104),(1472,1058470171944280203),(1474,132503299317935),(1475,1058466873409659027),(1476,1058466322915647623),(1477,1085487920612253835),(1478,1751932692720738310),(1479,108202698242201285848326219),(1480,123709419675671),(1481,8486515704233438339277),(1483,9335137990317962666160),(1484,1049465168827113642),(1485,1013430876934668495),(1486,132506722099345),(1487,86447051188181290870628378),(1488,1823983689688825871),(1489,1139543212648169648),(1492,138553095626840),(1494,9298140877039728304144),(1495,12765664863547799822362),(1496,6493907013966452818001),(1497,932341891634348167),(1498,96768164479022),(1499,76171182131347190535807123),(1500,6789090952341407989849),(1501,932341341542989959),(1504,981871590655615111),(1506,12175328513094859710491),(1507,9298244509318241558704),(1511,139104463233197),(1512,1139544862251368629),(1513,1080963428250927248),(1515,1058466322579603590),(1516,106393072869272052497653852),(1517,1134990677303369817),(1518,9298086840441269624910),(1520,1139534415481422026),(1521,1058470170803527819),(1523,9298244509318174343337),(1524,1135039612953878697),(1526,8965964399368870363290),(1528,1139531116342124698),(1530,72846414743955678869184710),(1531,1085484072322023622),(1534,856725236946700783730016108570),(1535,109412029908202684592807978),(1537,1139534415615697111),(1538,842269349062525062),(1539,1085463728806281351),(1540,138553498230872),(1543,96768432914478),(1545,117658348617751),(1546,1035924683063902376),(1547,1288072926217814033),(1548,581900130816564151434351984796),(1549,1288061931101593614),(1554,2351232),(1557,4722848400468722704410),(1559,4888640139939974774716667597815977),(1560,8671005645373866885254),(1563,4722884447410435317786),(1564,12765664862997775466522),(1565,1089974476467544234),(1567,93469629595694),(1568,15827788350986566361114),(1569,1139543762806776013),(1573,995415378242396315),(1574,1540278906819698713),(1575,1932092074401251350),(1576,133055068405939),(1577,576504186167091226),(1579,1085497266461343889),(1585,1013427574506922007),(1586,117658348560407),(1587,1040445325121503367),(1590,76473487395749536770449580),(1592,1139540460647653546),(1593,9335137998015013806255),(1598,15101247511),(1599,104580717454789895864901658)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ca253cc6d1641 0x29d407189bd13be 0x16a4253832100ee 0x84439b843f0eb2) (w 0x1c243ab8ac10536 0x155c3b085e300da 0x17409e8755026e 0x74438c8736826f)) (q (w 0x1d343b0814f03fa 0x6e433e41fd8de2 0xafc3ac8843117e 0x5ac47e88850fa6) (w 0xe5c0a789650e6e 0x2b0409e805d03fa 0x16a43b187090eae 0x1d5409b875b00da))) (q (q (w 0x4de09b875b02be 0x3bc0a785d70eb5 0xac40a287590e3e 0x1d5409b80b91826) (w 0x1d5c560813d0536 0x29d4478413780ba 0x16441ed41fd822a 0x2f41f8891d0162)) (q (w 0x118c25082c70582 0x1d5c3b181fd0eb2 0x16a418384b70d22 0x12dc346866706b6) (w 0x12dc34686671566 0x1c7c3ad888106f6 0x1b414d8145029e 0x17c38487571582)))) (q (q (q (w 0x2c609b805d0e9a 0x1d6a05ec5e3096d 0xc243ac80bd17c2 0xb1c160830706a2) (w 0x6740b141fd875a 0x1944073804d007a 0x5ac1d883b90462 0x1d842d489650ec6)) (q (w 0xdd41be81570e3e 0x2acc1ac875b06e2 0x20b4346802703fa 0x1f0c16082c70c16) (w 0x258430986150c2e 0x304c39b8c17110a 0x2b04036813d0162 0x1d3402f87090eae))) (q (q (w 0x9e378813700ba 0xdc434f896502d5 0x1a3410d84b70566 0x153440787c30ec2) (w 0x1d6c4408c130e6e 0x4dc013815f029a 0xa6c3ab8ac10e9a 0x9e036813d00ba)) (q (w 0x125201ec5170cf9 0x1ac41a082431302 0xa6c01e884f0b9e 0xed420a870e807b) (w 0x21fa026c3f707f2 0x18bc2fe86e5026a 0x146a036c1e10c62 0x1b2058c537007a))))) (q (q (q (q (w 0x2f0456e87ad14c2 0x5ac10e817b05e6 0x54c0b681e90316 0x57455581f70e9a) (w 0x4f412c814902b2 0x38c013805d0536 0x2f0416c8adc80db 0xbe43dc888a826f)) (q (w 0x15742778137109a 0x9d411f824118e2 0xbcc2d780b11642 0x2aac0a9821702d6) (w 0x964036814902ba 0x9c02e829b027a 0xb841d5836a8163 0x13bc29e85170f92))) (q (q (w 0x4de2d784a7115e 0x145c3d888010e8d 0x2f5c06741638336 0x29840b18a2f0a42) (w 0x2241d5836d0b46 0x38c3a6869d0a7a 0x2c841d1830e819f 0x4dc2d482e5019e)) (q (w 0x29840b140cf9122 0x145c17c836f0b46 0x2240048a2f0142 0x33c15b85490d3a) (w 0x2134071874d1122 0x8740c98bd303ee 0x21443a888e88143 0x33e00285af05b2)))) (q (q (q (w 0x2b451985c708a1 0x2f4c13a8517019e 0x2845e0821d0326 0x5740ac814900da) (w 0x96405881531556 0x9c02e829b027a 0x15fc55486ac80db 0x1b413c88af0a42)) (q (w 0x2c45e9814902a6 0x9640ac8aab00ba 0x1b6013829b027a 0x2c84187857f094d) (w 0x17414d813d00da 0x15fc422406d8162 0x274415e40a18156 0x2c8428d844d0682))) (q (q (w 0x213c2e783e70142 0x4f40ae815300da 0x1b6013805d0536 0x63425a87b110fd) (w 0xdc434c80e10172 0x20745308a3d05fe 0x2fdc0cd843313ae 0x24841258bd3007a)) (q (w 0x173c539845b07ce 0x7dc3a68153109e 0x5240ac815d1556 0x17414d813d04b2) (w 0x14540e8403d804e 0x137c273803d0a6e 0x1b425184cd0996 0x38c013805d02b2)))))) (q (q (q (q (q (w 0x1f043e88a52807b 0x179452c406d8bca 0x1bbc3a38741015b 0x1d3403686f08163) (w 0x1d6c3b088e10336 0x222a036c1f70162 0x12544e880d707c6 0x150457b81b90006)) (q (w 0x89c12087ff155e 0x2b1c44182f30486 0x2384431806d042e 0x5740ac8149007a) (w 0x9c0a982591556 0x9e14d805d027a 0xb201ec15d0e11 0x102407082f9002e))) (q (q (w 0xb6183836e802f 0xdaa02ec14f0e6d 0xa6c590406d872e 0x33e2788b9c8163) (w 0x29ca06bcbcf1641 0x55c38f40e18ada 0xa141108268826f 0x58e11e82b2827b)) (q (w 0x315a0bdc5ad004d 0x260c2e6418b8436 0x64e052894e831b 0x6762a583431085) (w 0x17620e8c0ef1849 0x16f44d441e181de 0x1b9447d850d0cee 0x28e20f4c0ef061a)))) (q (q (q (w 0x189c164864f13ba 0xc3419281a50c52 0x69607786e30ce2 0x24320fec0ef0c31) (w 0x1d8a108c8bb015e 0x3bc3f1421793aa 0x1b7436b893a843b 0x8c607787e50c82)) (q (w 0x26a211ec0ef18a5 0x92e07783b50b1e 0xc5c4ba83350dc1 0xdc03385f30cc6) (w 0x1f7c336835706b6 0x14b4370428581de 0xd52160c0ef08ce 0x17c3aa42c781e6))) (q (q (w 0x53456d42c98de2 0x8a43b142e18592 0xb962cf87628453 0x1d8a179c59d0ec5) (w 0x15b42d242f98b16 0xc26409876285ff 0x1d8a18bc56d0999 0x160c3b143518b02)) (q (w 0xd5e2c2876286ab 0xf3a117c56d045d 0x3bc2d9435b8ada 0xdf607785b486eb) (w 0x1d8a1d1c3c30ec5 0x161c3b143b18792 0xf2607785588787 0x17021e7c0ef0aa9))))) (q (q (q (q (w 0x3bc25a43db81de 0xfde07785c287c7 0x156a115c22b0ec5 0x15b43b743f981de) (w 0x10fe2b684ca882b 0x1002233c56d11d9 0x15b447c440181de 0x12860778658892b)) (q (w 0x13fa251c0ef0fc9 0x3bc37144b181de 0x12d607789368967 0x1b9225bc0ef0fbd) (w 0x3bc11c44cb81de 0x133607786de8473 0x263a26fc0ef0d79 0x274c3b144ff8ada))) (q (q (w 0x14b62b689908a2b 0x271a2a6c0ef0dcd 0x15b438a45558ada 0x15662b689b48aaf) (w 0x29122adc56d1315 0x15b4538455d8ada 0x1606077866a8aff 0x1d8a2c1c0ef0fed)) (q (w 0x15b445e45858c6a 0x162e07789a88b0f 0x2cba09dc56d0275 0x15b44f345918ada) (w 0x99e07782668b37 0x14ca2cec0ef142d 0x3bc532453381de 0x169607785be8b3f)))) (q (q (q (w 0x1f822d4c0ef1291 0x3bc24d45ab81de 0x16be0778bd88937 0x10e22d9c56d115d) (w 0x15b4111443981de 0x16d62b687a08447 0x2b722dbc0ef16b5 0x16243b145b98ada)) (q (w 0x16f62b68bce8b13 0x1eaa2dfc0ef12d1 0x15b418e45c18ada 0x170e0778934863b) (w 0x203203bc0ef00ed 0x15b424345c58ada 0x17264c68762890f 0x261a2e6cbed0ec5))) (q (q (w 0x3bc36e45d78ada 0x17862b68c428bb3 0x6e22f1c0ef186d 0x15b41ef41b98ada) (w 0x17962b68c3a87bf 0xe822fbc56d1089 0x3543b143a181de 0x33607780cc81ab)) (q (w 0xc92305c0ef12a5 0x15b43a4432581de 0xb5607782d48c27 0x3f230ac56d1051) (w 0x15b44dc40fd8ada 0x186607787d48c2f 0x151a1fac0ef07e9 0x3bc05a45478ada))))))) (q (q (q (q (q (q (w 0xfb607783ec816b 0x169a2bdc0ef0af5 0x15b434945a781de 0x18b607788708c4f) (w 0x1d8a2bbc0ef0aed 0x15b435f434d869a 0x18d62b688f08c63 0x25021cfc0ef073d)) (q (w 0x3bc385464181de 0x193e3f387628c9b 0x30aa329c0ef1271 0x3bc4b6465981de) (w 0x129607784a48cd7 0x239a33bc0ef1249 0x3bc2fc469381de 0x182630487628bf3))) (q (q (w 0x258a34fc96b0ec5 0x3bc08046af81de 0x1af607788b08203 0x107a2d8c0ef0b61) (w 0x27043b1441f81de 0x1b462b68c508d7f 0xa5a36ec0ef13e1 0x3bc4cd429781de)) (q (w 0x1b862b689fa8dbf 0xc12077c0ef1455 0x1443b143058ada 0x6a62b681a880a3) (w 0x35a253c56d094d 0x6343b140d78ada 0x15b635b8760831b 0x1ade48a8b630201)))) (q (q (q (w 0x1b8e00182dd1441 0x1ab42bf85430811 0x1440b58aab048e 0x52453f820d0c72) (w 0x8c46c817502f2 0x226435b405181a6 0x38c15983050dcb 0x257c1398841022a)) (q (w 0x1446c8a290292 0x1b8c0a680510b46 0x1b9e0a78a7f022a 0x9e40508ae70dc9) (w 0x168c37382af03ca 0x1b8c0a680e300a2 0x53c0a48a7f022a 0xae41ad40519452))) (q (q (w 0x140128409005e 0xbe2d186e4804b 0xae637c857d0cd1 0x1dd21adc5a30d6d) (w 0x1e6c3cf879d0572 0x128c35a42b98f1e 0x148c15c88030792 0xbc1ad845b0ba6)) (q (w 0x21040c88025057e 0x7dc10285a30b5a 0x7d40f989bb04e6 0x38c51486e300a2) (w 0x5240a78a7f022a 0x9604080d3029a 0x37c3c680a10351 0xabc10682791082))))) (q (q (q (q (w 0x53401281b1118e 0x22012ca7f0102 0x10fc35f402f8222 0x23640b5868916aa) (w 0x1460d8886d1402 0x15a4528869b092d 0x53c0048407144a 0x2794344885d0b5a)) (q (w 0x297c306820d00ea 0x21b44708a0100a2 0x14601281b1028a 0x16fc03ac4a30d19) (w 0x21c3f688410b6a 0x2f1c5f48acb1732 0x5141068283145a 0x1440a4814d029e))) (q (q (w 0x6460b288b68143 0x96a0d4cbdb0f45 0x28443981910d9a 0x28610680510292) (w 0x15a434d82ff1495 0x3440a7819710b2 0x161c0a687ed02d6 0xa6c55584050d9a)) (q (w 0x21042d6814511c2 0x2102050c20d0142 0x238414d88630c2a 0x301413e41f58142) (w 0x2d7c4fa425b8b0a 0x132c47d864d0f3a 0x21640ea88ce855f 0x157410842b9804a)))) (q (q (q (w 0x84602887ed0ab6 0xae41088899055d 0x5140fa80a100a2 0x53c2d688410292) (w 0x11a462084b680a3 0x434012802e8143 0x21e425a402580a2 0x1ec0d98a10805f)) (q (w 0x150456f40518006 0x143a03dc5d30ba2 0x1de40d9c4cb098a 0x10443c741f58eee) (w 0xabe1278b148423 0x235215cc4f315d9 0x116c1f0435b80ae 0x101e0aa871e880b))) (q (q (w 0x143e3b085db0ea9 0x1506204857f1081 0x15f638f85df0ec9 0x102c20245858816) (w 0x2872202cc030eb6 0x102c20287650bbe 0x16b43ae44058e3e 0x2b4c0cd875f0366)) (q (w 0x213c23385231242 0x194447a46698d5a 0x177427e847708ea 0x22d223ac1890cd6) (w 0x11d43b0820d0d82 0x13c412787650ebe 0xa0c29183da88eb 0x834439856508ef)))))) (q (q (q (q (q (w 0x87c516827889fb 0x130c21f857516aa 0x11d40d884fd0c1a 0x1b5c361837509e2) (w 0x128c259824f0d92 0x19a43b2858f1226 0x11d6202871f0816 0xdb227ec40b07c1)) (q (w 0x1d5437882db137a 0xb6e1b885db0712 0x1d64528831f0011 0x53c39b88fd0c16) (w 0x1784253431f82be 0x123e2aa848f0536 0x15d407380e50001 0xaec39b833900b6))) (q (q (w 0x1d841ba84f1029e 0x94436485fd0d86 0x128c25b84b30ff2 0x123c3b2858f1226) (w 0x57c18f86f10016 0x10ac21484250e12 0x97438f840b1042 0x1d7423a874d080a)) (q (w 0x102c2ef400b8b5a 0x151405840e58e3e 0xc042b642518a7a 0x5a45558b2103ee) (w 0x90c291824704a2 0x1ab4427858d08ce 0x102c07287650536 0x16b43ae800b0eb6)))) (q (q (q (w 0xc92005c40508ea 0x28443af83390336 0xdac16e83070636 0x15c47e85ad067e) (w 0x84c39b87551836 0x17f40af84bf029e 0x1d4c38f8821096e 0xadc21d40e58016)) (q (w 0xe7427d8b8e848f 0x14340d1819f0b26 0x1d7419c81b312f6 0x23ec25986c30ce2) (w 0x120c15a86730996 0x1d82128c50b10be 0x16b412842b58bb6 0xb9c2058b6507d6))) (q (q (w 0xc0445f850e8637 0xdc417a831b0ebe 0xbd63ac840b16ca 0x102c4db83010a1d) (w 0x14344b283388637 0x5ac18d875f0db6 0x264c47482a3060e 0xaf41f283c10ba2)) (q (w 0x155c291824705ea 0x11c423683710eb2 0x23ec3b2845b08c6 0x132c2ef83e116ca) (w 0x36400587530816 0xbd638f80e50eb6 0x29a18dc4731461 0x3943ad840b08b6))))) (q (q (q (q (w 0x94218fc4a30d1a 0x28545b282db070a 0x148c29e83430ebe 0x1d6424387610aae) (w 0xc7c053846308da 0x128c346831b0eca 0xbd43848427065e 0x2c3a980e50eb6)) (q (w 0x2e38f840b07d6 0x1b6c1f285490929 0x3940b482fe81cb 0x185c17d86db07ca) (w 0x116c2a785db0eaa 0x102c38f84630eb2 0x28242b440e58016 0x2d8419c874d041a))) (q (q (w 0xc1c57d85110a1a 0x13fa128c5230ebe 0x132c47d8251113e 0x10cc2ab800b004e) (w 0x12b400580e50ec2 0x1c7c231875908b6 0x1d420580bd06e2 0x31f44f540e589fa)) (q (w 0x102c3ac84b70cfe 0x3943ad800b0eae 0x17142178ab484a3 0x1d6c128847f0aae) (w 0x172128c00b01ca 0x17f401387531252 0x3943ad871f096e 0x31f2072c2510016)))) (q (q (q (w 0x3942c242518016 0x1c2217acabf05b7 0x1d6c12889eb01de 0x1d9425b867f05b6) (w 0x2c3ab840b01ca 0x1d6c0ae82f50e6e 0x3960ab800b85b6 0x27ac077c8470965)) (q (w 0xb6e01b8c3884a3 0x2d8a17ac68d0179 0xd0c1b442ff88c2 0x2dc462b84e50a96) (w 0xc6e03c81f30736 0x4ea18fc6a10995 0x69c60a413b8556 0x116c2fc42ab82ca))) (q (q (w 0xcbe2658b63112e 0x1cda19fc025004d 0xd0e3a98759094a 0x18c1df88490269) (w 0x217c4fe85f3085a 0xdcc06180c50cae 0x10f442989e1093a 0x20ac25688410eae)) (q (w 0xf543b94369896e 0x1d5c42983690c32 0x20ac33f84ad1082 0x1d4c51f875d096e) (w 0x1d6c4208b9086d3 0x21043ab8a9306d2 0x163c4ed837486d3 0x12cc3e785bb0816)))))))) (q (q (q (q (q (q (q (w 0xefe35284b0873b 0x1d6c205837116c9 0x8dc12a43e581ca 0x18ec35284b10bba) (w 0xdd417881890ca2 0x102c235858f1226 0x8de19b80e50eb6 0x1d5c167c3b5059d)) (q (w 0x10f426787550926 0x2dec2c783be880b 0xf5435184b0877f 0x1884202442587b2) (w 0x1d5c212847910be 0x1f3c42383370b5a 0xf842598b6507ca 0x133c20585bb0602))) (q (q (w 0x3943ad800b0242 0x1f3c1df44058a9e 0x10143b283e10966 0x1d6c267840b0a9e) (w 0x36421a440581ca 0xbec3af85ad046e 0x1d5426786550eb2 0x1d6c2058b6507c2)) (q (w 0x36625987cf01ca 0xe2437881510869 0x1d6c3b0800b16ca 0x5462d6840b01ca) (w 0x27b415485b90eb1 0x16b410c875702d6 0xe1c174813b0de2 0x211c3b2840505ce)))) (q (q (q (w 0x12cc5b280d902a2 0x1d6c005840b0eaa 0xc0405240d981ca 0xe241bd87610eaa) (w 0x54c0aa84350de2 0x1d941f28b650016 0x1d64072875b0caa 0xf542c5413b8816)) (q (w 0xce41ce847907b2 0x1d843aa80d905f6 0x1bc41c4837b070e 0x10f4005812102aa) (w 0x2d9419b83e50276 0x102c072875b07c2 0x364072824681b3 0x5aa06cc00b02a6))) (q (q (w 0xad43ad40e59596 0x1b0c259413b8eaa 0x8662cb86f882a3 0x1d3211bcc4f096d) (w 0x14940d94025804a 0xf041c8836c848f 0x197c34a8830856b 0x1c7c23187f485cf)) (q (w 0x1d6c3b086f10eb2 0xe765b1875a8603 0x28f2173c38905cd 0x1d6a164c1e10592) (w 0x27bc0d943d59752 0x6460c8863887b3 0x15d21f2c11f0e95 0x130c41f821f02a2))))) (q (q (q (q (w 0x201c306869f04f2 0x75c3a586b90e8a 0x2b439c82950e8e 0x1d1c3f8816b0dde) (w 0x834102820b0402 0x2b63a0873903ee 0x5ca0a8c7010971 0x3dc09a4173830a)) (q (w 0x2ec05f418580c6 0x135c4568578817f 0xc841a48b88880b 0x1bc0a0434992ce) (w 0x199c17a406f81a6 0xc8448442f586b2 0x115450a811a884b 0xaf41e088e88237))) (q (q (w 0x8fe11f822e884f 0x14a44818a0102d5 0x21dc38344298362 0x10b60b2888e8857) (w 0xcc079800f0cb9 0x87426f8237081e 0xdd2007c3b504a2 0xce27c84d705d6)) (q (w 0x92211bc841004d 0x6d441e4249906a 0x10be4bc849484a3 0x2f2219c4110179) (w 0x92429c44358826 0x10ee10485688493 0x1862233c61116f1 0x2d9203ac45b00ea)))) (q (q (q (w 0x1c821a9c0b506a6 0x29f429d4475825a 0x35e14d80d688f3 0xc0a247c29b0c29) (w 0xc8c52143038a9e 0x5960b2817e8927 0xc8c35480471421 0xc8c521807f0006)) (q (w 0x242c521417f80fe 0x5fc2f4856109da 0x1fe191800300fe 0x1d843ad87f50de1) (w 0x129e1b88b6282ff 0x15c39b8c7d0439 0x12bc3b3849300fa 0x124e19186230e02))) (q (q (w 0x116c1b383710739 0x100c249832308aa 0xf821cec32308b2 0x116c1ce849310a6) (w 0x124c3ad832308aa 0xc8c4d28b0e873b 0x11e1ce8041008e 0xf963a083e50e39)) (q (w 0x17f41f2805b0de1 0xe341e088e9096e 0x1ef41b585e906e2 0xc8c0018b8b00da) (w 0x44c020810901c6 0xf9603f874d073a 0xb2e25b85fd0595 0x100e1ce88410cf1)))))) (q (q (q (q (q (w 0xc9433185270625 0x2d843a985f31572 0x30c19c875f0ec2 0x1d92249c4b50c86) (w 0x424071848111ee 0x4640f085ff0082 0x1fc3a68047073a 0x4d400684930eae)) (q (w 0x100c25b84df0bfa 0x38c018843d069e 0x11c1f2807f0e9a 0x44c39b839d0232) (w 0x11e51f8031873a 0x2d843a988e50b51 0x1c4748851082a 0x1ef4071807f0e9a))) (q (q (w 0x10419180310d52 0x11e1ce8119008e 0x1d4c3b2828d0b51 0x44e3a68b610e3e) (w 0x424071807f008e 0x12ea023c39d0232 0xc41b7804709ce 0xc6191839d0082)) (q (w 0x1060188b870011 0x18a2023c5db0f65 0xc34588850d0382 0x17e02f82f480ff) (w 0x2532084c31f15d9 0x1c458242f59476 0xdf43e784b2861b 0xc8e22d84a6863f)))) (q (q (q (w 0x1284207840d1239 0xb142a683b5058e 0x12dc343867f0bfa 0x6f40b288d6858f) (w 0xb141ae84b682cb 0xeec4f18656837b 0x17642d28445001a 0x1a1c075860b09be)) (q (w 0x124403d435d896e 0x3cc2f9407b8552 0x2fc10e84df00ce 0x12dc2fe8185083e) (w 0xd641998b6281e7 0xaa625b866d06e6 0x43a1cec5eb018d 0x11a438f43e588c2))) (q (q (w 0xa6459c44038db2 0x1056239810e881f 0x1d320f6c1ed0e99 0x83c3a6441f80f2) (w 0x47608e874c841f 0x2bfa222c0e307e9 0x4e65cc87830272 0xc9207bc0f7137d)) (q (w 0x25da01cc0390076 0x1d32240c0c307de 0x69c3a6449191b2 0x124e481874c834f) (w 0x15ea250c5290e99 0xd4c10e44a789e2 0x16f44e6850286a7 0x10a6214874c895b))))) (q (q (q (q (w 0x137a258c0cd0eb9 0x12ee0ab87591152 0xba4167862108bd 0xf845b2867f13da) (w 0x80421642cf896e 0x4d401d81bc8403 0xddc3b983b900c6 0x186c423882d12ea)) (q (w 0x132c1f08b65018a 0xb1406681e10966 0xba654c874c8077 0x169461c892d0269) (w 0xdde25b86870bfa 0xde4162897512b5 0x104432a42c59296 0x169437483d2885b))) (q (q (w 0x115a167c2cf001e 0x80c155445788b6 0xaae1c28b648407 0x5b40d988b30211) (w 0xed40f4445f8336 0x222439f874b0e8a 0x1bcc38f41e98e7a 0x129225fc1570eb2)) (q (w 0x1d4c4c282cf05b6 0x1d5c25b86870eb6 0xb6e0a9871e859f 0x10e2272c8530275) (w 0x10e2276c41107da 0x10e43ae44fb8822 0x1d7c41287608873 0x13f63aa87530e3e)))) (q (q (q (w 0x12c2287c3690ea9 0x12c63ab875510a6 0x1d62240c48107a5 0xb563a9871f05aa) (w 0x2e8431b45298eb6 0x15c1cf4225844a 0xdcc23783e2873f 0x1a344fe83d306e7)) (q (w 0xd4c25184df00ce 0x21443654353843a 0x288c0a843e38726 0x1154092811a82a3) (w 0xc4190847f1736 0x1c0425789c8824b 0x195c20b86768a73 0xdd229dc373093a))) (q (q (w 0x137a1dfc3bf05e2 0x306a222c411088a 0x4043c745458262 0x109e46684268203) (w 0xcc3da4549860e 0x133422e85710ade 0xdc01a8955088e 0x12dc34384a30d92)) (q (w 0xc522a6c4b30ce2 0x1ac36f86050c96 0xccc496431595c6 0x342f189f30186) (w 0x127420b81c48667 0x7161bc85db1296 0x195420b841d0a65 0x128c36b846105fe))))))) (q (q (q (q (q (q (w 0x14ce02c8134893b 0x121c23f872b123d 0xcc429383ce8aab 0x149e51a81088663) (w 0xf6c22d82610955 0x986071858f021e 0x1d6a255c19b0b61 0x21ec15e455782ae)) (q (w 0xcb42e9438f871e 0x158641c8b9a865b 0x116c2b6c3710d95 0x1d32219c6190866) (w 0x1984036407180e2 0x1da036c3970daa 0x228a2b7c13301c6 0x256437c457189f6))) (q (q (w 0x27f405f89108af7 0x3c40b7458581ea 0x122422a416f81ea 0x6dc0e485028b27) (w 0xea0dbc1cb107a 0xc1c03441c987a6 0xd4c1b984808397 0x1d4c3b2813b15aa)) (q (w 0x19b4251868d0eaa 0x17f41094353896e 0xdce3aa8753096e 0x120605e87fb1511) (w 0x4c22cbc1590e11 0x3cc252870902b2 0x1d6c3ac87550ea6 0xdec0ac86f08bb7)))) (q (q (q (w 0x16b43ab8c1313c2 0x1d541b9875b025a 0x24a4203813086f7 0x12dc2fe837b043a) (w 0xd6c5b2437b8ea6 0x1f742b7435b843a 0x1d640ae82ce880f 0x56402c86f0859f)) (q (w 0x16341ba82f10772 0xfcc1e280b307d2 0xc6415f82d3057a 0x22941b5836d0012) (w 0xdc401880d900ae 0x2cc60d82da8167 0x278430c845b066e 0xb3c0ae875b10a6))) (q (q (w 0x133c09680c5128a 0x128c364868d069e 0x12dc33f85fd0ea6 0x2ce1bd85ad0eae) (w 0x214c05a82bf06b5 0x24a438f81570eb6 0x12dc2fe87530166 0x28fc1bd85ad0eae)) (q (w 0x1c7c22285568167 0x1d5c26f898501d2 0x54c16a40b58ea6 0x10cc2088406859f) (w 0x2dcc3b242d38642 0xce43af876116c2 0xb6e24589a685ab 0x46c384845b027d))))) (q (q (q (q (w 0xc1c37882db02b2 0x6cc28987c10a46 0x1d7419c875b0ec2 0x190c0f086330342) (w 0x4b405982d5096a 0x1c7a08dc75f0062 0x6cc60d852305b6 0x684096875d15b6)) (q (w 0xb5425b85fd0236 0x191a08dc0b30ebe 0x26411082930be2 0x1abc0e3806500c2) (w 0x6cc09085c304da 0x14a43ac89850686 0x17fc0d0812d0eba 0x16ec08d80b303c2))) (q (q (w 0x46e3af80b305aa 0xe5400489bd1689 0xc422c89c50762 0x55456c81128243) (w 0x6843b087c10de2 0x784319874d0ebe 0x44c2dd84fa8227 0x1d5c3ae875b0ec2)) (q (w 0x2cc3a6811b1082 0xb6c5b784548227 0x115c300411b8916 0x99413183070af2) (w 0x1d7419c8247124e 0x1e0414b41c781c6 0x1d5c05a8853025e 0x1d7c07a81c71082)))) (q (q (q (w 0x128c36b87610eb6 0x12cc36184b70bfa 0x1d9405984b50c86 0xdbc5098a10838f) (w 0x4c40aa84fc84c7 0x249c0cd830704c6 0x1d6c3af8339048e 0x190c3b0875d0226)) (q (w 0x9b602b80b3096a 0xa5c0c3863d04a9 0x214c48c84a9102a 0x9b44208757121e) (w 0x1d9429281c7026a 0x1d843ae875b0ebe 0x17f425186d70d6a 0x27da0c3c0b3096e))) (q (q (w 0x163437885771082 0x17440aa83ad04ca 0x122c1538bf10236 0x1a3407180e90e3e) (w 0x71e25a86430946 0x17cc22d83d307c1 0xcd414180370ba6 0x6cc2d4859d0a46)) (q (w 0x15e41f8895084ab 0xf4c1388ae284db 0x42419881830392 0x9b411085ef09ee) (w 0x68c0cf85e70be6 0x128c35a80c304aa 0x190c25986c30ce2 0x17f409a800d096a)))))) (q (q (q (q (q (w 0xf82084c4df096e 0x174c1ce845b1406 0xcd404c8283006e 0x13342d485130a46) (w 0x3425a86430366 0x137c25b85fd026a 0x8ec27b872c8307 0x15e42ba84050136)) (q (w 0x12cc361867104d2 0x26e05c81e10bfe 0x97c1d084f70a4d 0x67c04d80990442) (w 0x1d5c0c1819b0346 0x75c19c80d90212 0x3402b80b30eba 0x137c25b85fd026a))) (q (q (w 0x61c2dd81c70ae2 0x1d74089875b0ebe 0x1c2204dc7610166 0x202402c8a0302a6) (w 0x1a3400681550de2 0x14a41a185c30b4a 0x1d843ad812d0946 0x26e04d89850eb2)) (q (w 0x15e42ba83d70779 0x252c3fa806a8213 0x17b42f9860716fe 0x44e19a831280d7) (w 0x19c3db82eb00d5 0xc843aa813b14d2 0x26143b28593060e 0x12dc346866d0ec2)))) (q (q (q (w 0x75c059843f0946 0x3c407a80e30136 0x1d5c21984e480d7 0x128c34689851082) (w 0xd62035c09b00d6 0xc841c487550262 0x55422a86f1060e 0x38c3b0871f0916)) (q (w 0x1ac25b866d01d2 0x1ae07c87590136 0x4ee3b088530871 0x31a035c06b0eb5) (w 0x105c480841d0c3a 0x13cc1ba8a4d132e 0x15641a940c78b1e 0x26414580c707d6))) (q (q (w 0x1d940cd84cd0b52 0x1ad421f8201161a 0x1d7400684a30d92 0x12dc2fe81350ec2) (w 0x26c03580b309be 0x10940e28754818f 0x60e2dd850b0eae 0x56458583ab1575)) (q (w 0xfac1628c130eaa 0x1d84063892f0306 0x19fc09a80570eba 0x1a3435a85fd0cda) (w 0x10fc25184b709be 0x26c28580b3025a 0x143a063c43d00d6 0x1a3442087570866))))) (q (q (q (q (w 0x1ac06384a309be 0x14d2063c75b0136 0xf3c22e841d03fe 0x20c43fa880907f2) (w 0xd3c2a683150712 0x1ad434685db09e6 0x16943ae800d0946 0x17f409a875b0eb2)) (q (w 0x75c05984df096e 0xb1c1bb41838a16 0x1d843ac81830186 0x4d4006875d0eb6) (w 0x2cc25b84df0bfa 0x31c035809b0a16 0x1d6427688a280d7 0x31c059875d0ec2))) (q (q (w 0x252a035c75b00d6 0x21843aa8adb0fd6 0x1d3409680e3130a 0x60e20e82aa818f) (w 0x195c4df86df0be5 0x1d5c1c783d10306 0x21843ac85a50666 0x15c03280610f9a)) (q (w 0x137c09a87550de2 0x1a1c063823d00b6 0x12dc34685fd0cda 0x1d34285843f0946) (w 0x5fa063c7610166 0x48422a818388b6 0x143c2cf41218642 0x128c34681210eaa)))) (q (q (q (w 0x38c07489850e3e 0x128c34684328243 0xda43ab8755030f 0x31c420419f9082) (w 0x68e04d806b0eb6 0x68c3ab83ed0275 0x1d6c063819f0eb2 0x137c059809b00d6)) (q (w 0x26c3ad80c70242 0x1062035c06b0e9a 0x4c415486dd0b0a 0x12dc2fe86f10eaa) (w 0x6cc08983248137 0x198c33a810904ca 0x12cc36180c1017e 0x2fe07880f501f2))) (q (q (w 0x66c011802d0649 0x15c0f881f302ca 0xd3c01880bf043a 0x1c7c0a987090136) (w 0x1d7410680e9130a 0x272a011c0b30672 0xf4419a82ed07de 0xc942c18aed16ca)) (q (w 0x5b41b8838d0366 0x7c40f98a1b0336 0x256402b800d0262 0x19c401184df026a) (w 0x1bc425b84b30bfa 0x1d7c059875d0672 0x2d2011c06b041a 0x1c7c42081531826))))))))) (q (q (q (q (q (q (q (q (w 0x2782016c12d01d2 0x21043ab81391356 0x7f43aa80b3041a 0x1ac01186f1005a) (w 0x2c1422f8b3e8047 0x55438f8c1b00ae 0x2cc3ae84b70bfa 0x1e450d40bf841a)) (q (w 0x210463240798736 0x2fc01684df025a 0x8e3af806b0046 0x2bb456d80cf11f9) (w 0xb63a6812d0f0e 0x19dc0e48a030739 0x46c18987650b3e 0x26144fe871f0cc6))) (q (q (w 0x3a407c80f501e2 0xcd4251868d01c6 0x190c0d0875d0366 0x1d5205fc0b3096a) (w 0x2fc11e82cb0316 0x19c4319802d02e2 0x12cc0f083250a46 0x1d340d083390366)) (q (w 0x2d92016c0b30eba 0x11ac237814b07a6 0xa1c133823507ee 0x7e4062816f171a) (w 0x204410e87870f02 0x1d743a686f111fa 0x17f425186d701ea 0x5540f08633096e)))) (q (q (q (w 0x12d4321811b0eca 0x261438f88410eae 0x68405980e301d2 0x4d205fc02d0e9a) (w 0x17f404c8233044a 0x12dc32c86af09be 0x8c3a6802d017e 0x1da2011c06b0ebe)) (q (w 0xb64be8321084e 0x15a417a8afb1731 0x55404d40bf8ace 0x54c38480e3005a) (w 0x1d5204dc0e90e3e 0x304c01d80770642 0x4b421f809b0eae 0x108407180b30eba))) (q (q (w 0x3a438f81530e12 0xb4c258403b930a 0xec42088a31826 0x3a44c2871f02a6) (w 0x1ac01180b3025a 0x140c29d87648077 0x9ac04c82830be6 0x18c0f8819b099a)) (q (w 0x17fc09a8057001a 0x12dc0f0868d0bfa 0xa342d840638946 0x1c7c3b2845b0b1e) (w 0x41440f80410336 0xb41908a0f1492 0x1d5403184de805b 0x127a016c20d005a))))) (q (q (q (q (w 0x1d5412480f30b2e 0x1d64059843f025a 0x1cd4157862a80c7 0xa342558c1480ef) (w 0x54c12c871f055a 0x163c03b84210e12 0x2cc106876508c2 0x2a2c58f8aca80ef)) (q (w 0x1dc1068537095a 0x1ac016875900c6 0x10fc01d80230402 0xb605987c50166) (w 0x4b460981530af9 0xdc41cf80e480c7 0x18c5458ba30546 0x4b4609825910e6))) (q (q (w 0x18e0598201041a 0xafc1b880bf0ea9 0x18c4258401019a 0xb442088a310a6) (w 0x2cc106875d0076 0x146a016c06b0046 0x27f429180110396 0x1d542cf853b04c2)) (q (w 0x1b5c346898510c2 0x10fc0db87650946 0x12cc36184b70cda 0x26741b540638e9a) (w 0x15c430839b0eb2 0x16c09a87550de2 0x17f43438063047a 0x10fc0db84b70eca)))) (q (q (q (w 0xb442080638e9a 0x1de01180b300d6 0x137c609819f059d 0xb4031803b00ee) (w 0x1ac059812d0046 0x1762011c7530eb6 0x118427a830b075e 0x128c35a85251256)) (q (w 0x14ca016c4b70d0e 0x76c1fc403b81ce 0x4944a7896680c7 0x1f12035c3210a36) (w 0x8c096806b07fa 0x18a035c0b3087e 0xb3442f84db0706 0x18e27984230836))) (q (q (w 0x13c2f782890245 0x18c1ee825301b6 0x1642f385eb0cb6 0x1c240af80bb0de2) (w 0x34199813d02ba 0x1b2434386710bfe 0x7842db860f0d6a 0x1c7c25184b70966)) (q (w 0x1d840ab8759130a 0x1d4c28580230eba 0x13e03580b3069e 0x1ac027898509bd) (w 0x16dc0af88fc809f 0x2e44011405982ae 0x13e0278841016a 0x18e38f815f0a89)))))) (q (q (q (q (q (w 0x12dc2fe82130ea9 0x13e02787530046 0xf2a035c1570045 0x57c17b8089041a) (w 0x2aec45f86cb0e02 0xdcc1cb8031128e 0x1de0968023009e 0x129410680571435)) (q (w 0x1dc3ac839700b2 0x166011804f0ea6 0x8c2044c8730e99 0x1c7c3b2828d08d2) (w 0x1d4c0ab8759130a 0x2cc21f82490046 0x13e027805900ee 0x8c027884118f9))) (q (q (w 0x1dc3a987590b86 0x235c0b682b8809f 0x306c60980571082 0x1d7c3b0871f1252) (w 0x4b4018815d0eba 0x12cc33884b70bfa 0x1d4c011804f0166 0x1d4c035806300d6)) (q (w 0x16601184b70bfa 0x2d84031c7c10de1 0x784319815f0ec2 0x1643a6804f0046) (w 0x286c0f58b9880b3 0x2cc10688870796 0x1de0118397009e 0x1d4c38f88fd1835)))) (q (q (q (w 0x12dc2fe815f02ae 0xdcc011805900ee 0xc50840598046 0x135a03bca1f076e) (w 0x189419c858302e6 0x1dc2f88841057e 0x15c00688fd0176 0x1bc4384805b0076)) (q (w 0x1d743af83430e3e 0x137c2fe867118fa 0x13c05984b70966 0x57c0ae812d08ea) (w 0xee02c806b0046 0x1d4c3ac81310949 0x8c02c815f0076 0xee4f087568047))) (q (q (w 0x1d2a027c58f0939 0x1cfc37787471062 0x14dc4b788be80b3 0x144a035c39307c6) (w 0xce424387c50a92 0x1044240804680ef 0xb22023c619074e 0x16b4389409983ee)) (q (w 0x2ce38689128137 0x2f6a05ac74f0e99 0x226205dcb65023e 0x29c5b2845b0ada) (w 0xc92053c4b71056 0x1b0c2bc83ad1696 0x1b7439140bf8966 0x16ba063c6ed0e52))))) (q (q (q (q (w 0x18b40638bdb08e6 0x1c32066c82b018f 0x574329409b8136 0x13cc581856a819f) (w 0x1d1c3a187450e76 0x396105874c81b7 0x1d32074c1b10e99 0x5e43a64085810a)) (q (w 0x3ce0ba874c81e3 0x232040c0810e99 0x75c3e4408d83ae 0x3e60f7874c81eb) (w 0x6ea082c2090e99 0x6bc3a6410983ae 0x46e102874c8227 0x23a08fc1eb0e99))) (q (q (w 0x21c3a6408f83ae 0x4860f3874c810f 0x1d32091c2070e99 0x75c0be412583ca) (w 0x4e6482874c825b 0x1d3209dc1d70d65 0x138c3a6413d9412 0x5be508874c82cb)) (q (w 0x1d320b9ca210e99 0x216c3a641758aba 0x5f6537874c82f3 0x1d320c5caa10e99) (w 0x257c3a6419f9546 0x68e512874c8343 0x1d320d7c2770e99 0x2cfc3a641b190b2)))) (q (q (q (w 0x6ee505874c836f 0x1d320e2cacb0e99 0x2d3c3a641c796ee 0x72e5c2874c8393) (w 0x2f4a0edcbbb0e99 0x75c43041e583ae 0x7ae5c0874c83cf 0x1d320f7c86f0e99)) (q (w 0x17343a641f18b92 0x7e60eb86f483e7 0x6e20fecb990e99 0x30643a641b983ae) (w 0x816506874c83ff 0x1d32103c9f90e99 0x95c3a6420988f2 0x126024874c8417))) (q (q (w 0x1d32106cb010e99 0x31cc3a64213965a 0x896411874c8443 0x1d32118cb390e99) (w 0x50c3a6423596fa 0x8ee0eb84bc8287 0x1d32129c48f0e99 0x10c43a64255980e)) (q (w 0x97e633874c84af 0x1d32130c6a70e99 0x1dc43a642658d1e 0x9a642a874c84cf) (w 0x1d32135c87d0e99 0x112c3a6426d91a6 0x5de0bb874c84e3 0x1d3200fc01f0e99))))))) (q (q (q (q (q (q (w 0x1afc3a64277927e 0x7560ea874c850f 0x1d32144c60d0e99 0x2ecc3a6428b8d06) (w 0x6600c874c851b 0x35a149c6e10e99 0x289c3a640d783ae 0xa8e50d874c852f)) (q (w 0x2c2153c1d70561 0x30143a640b183ae 0x80e101874c8553 0x1d32155c31b0e99) (w 0x1443a6425b84b6 0xab619f874c80a3 0x1d32056c0ad0e99 0x10ec3a642af9862))) (q (q (w 0x75e0eb87a68563 0x1d32162cb4d0e99 0x8043a642c7861a 0xb2e207874c8403) (w 0x1d3203cc0790e99 0x2bcc01d426384c6 0x1ac0f3876101be 0x8c39b80490eb6)) (q (w 0x1ae07d87548077 0x1cdc0a686f10076 0xee3af875b0046 0x37e3ad8421014d) (w 0x11cc06f86bd0ea9 0x1c7c3ad803b0eca 0x1c240a686f1028a 0x1d7c01187370292)))) (q (q (q (w 0x37e231813e8077 0x1c2401d80fb8eb2 0x51438f875b0292 0x15a201dc0230e6e) (w 0x8e432784f1158e 0x1d8432886c500ee 0x11c42368371070e 0x2d8405e880908b6)) (q (w 0x1d6c024842101da 0x53437881450e3e 0x8c39b81490e12 0x128c364868d0b76) (w 0xec28584b50c86 0x51438f875b01f6 0x8c39b81490e12 0xac44d88a08077))) (q (q (w 0x1d8452b89650012 0xc4313880906e2 0x1d5c3ac8413086a 0x128c2d680df0d1a) (w 0x1d6c01d8a3f0016 0x53437881450e3e 0x8c39b81490e12 0xae239813e8017)) (q (w 0x51438f800b0eca 0x8c39b81490e12 0x534378806b0eb6 0x2e3ad80230e6e) (w 0x2a01dca7701f1 0x102005c02300ba 0x8e19083490912 0x542020c20f00f1))))) (q (q (q (q (w 0x16b4296832105f6 0x1ae57e8a1e80bb 0x1de44c8b630b69 0x1d6203cc6cf06d5) (w 0x2a05ec76505fe 0x7dc0e440df84ba 0x1dec3bb893311c2 0xc8410985230512)) (q (w 0x3b600580e90a42 0x2451785cb14a1 0xabc02b81bd0eae 0x148418381eb0426) (w 0x3ee00580e9087e 0x156c226823f11bd 0x148414480fb000a 0x2c21f80ed01d2))) (q (q (w 0xde42f2832e81f7 0x3ec3d2879b0536 0xa2425186b501da 0x3b600580e9087e) (w 0x237c055844d047d 0x2a07dc00b11c2 0xc9c2c4413f846e 0x7240798287040e)) (q (w 0x1a7c0b5811b01f2 0x4fc00580e90922 0x21400440ed81da 0xc84131851502a3) (w 0x10fc00580e903aa 0x79e005832105d2 0x1dea07dc0fb0a41 0x2b42d1832f173e)))) (q (q (q (w 0x484072812504ca 0xc144318aab01c6 0xa6c3ad81a704a6 0xc3a056c00b01be) (w 0x237c51781258bee 0x2c14d80ad0c62 0x151c2268494846f 0xb74042826706de)) (q (w 0xc3c2cd80090b42 0x44c0d38273022e 0x186c11b42398016 0x996076825d83c2) (w 0x144422d83071675 0x13143d48525021e 0x20bc10f85c1017e 0x1b0c26588fb0216))) (q (q (w 0x542133c00b0966 0xc1c15f836f11d6 0x1a84262832512a2 0x2c089819b0996) (w 0x1ea4292841482a3 0x1e2c3b2415182a2 0x128c34681510eae 0x1d6c133871f0ec2)) (q (w 0x1d920a8c19b0ebe 0xd8c3bb42af848e 0x1d8415782cd8f52 0x1d6c133871f059f) (w 0x5460a8819b0ebe 0xc0a133c3d90f35 0x30fc07c841f03ee 0x1c7a16ac2b902da)))))) (q (q (q (q (q (w 0x177431f8283140e 0xb543d485250b1e 0x1b5c35a87610016 0xb6e26586a10946) (w 0x18a2174cb510015 0x4d410e80970072 0x7dc0df81ed00ae 0x1654349816d0026)) (q (w 0x131427982b912a2 0x78430d84a30d6a 0xb3406f84cb0d42 0x1c7c009c761059e) (w 0x1d7c3ad82db05d2 0x3b6076826502a2 0xa040ba86d11175 0x1d2a0a8c00b1402))) (q (q (w 0x99c3ce41bf848e 0x89e113800a83db 0x2a114c2290015 0xa7c0054265852a) (w 0xa5614e800a84cf 0x2a0d6c1ad0015 0x3a400541b5836a 0xa76184800a81d3)) (q (w 0x2a08cc1190015 0x42c0054117822e 0x45608a800a8217 0x2a088c1110015) (w 0x41c005427584ea 0x3fe07f800a820f 0x2a086c10d0015 0x40c00542998532)))) (q (q (q (w 0x9e613c800a8207 0x2a13ec27d0015 0x9ec005427f84fe 0xa06140800a84f7) (w 0x2a0d3c1a70015 0xa6c00541138226 0x8ae115800a8537 0x2a137c26f0015)) (q (w 0xa8400541ab8356 0x9ce139800a853f 0x2a150c86d0015 0x4ec00542cd8d9a) (w 0xb3e4ca800a8277 0x2a16dc86b0015 0x85c00542e991e6 0xbae517800a842f))) (q (q (w 0x2a176ca4f0015 0x156c00542f18d2e 0x5d60ba800a85eb 0x2a17bc8e10015) (w 0x5f400542fb9556 0x62e0c5800a82fb 0x2a064c0c90015 0x68c00543098b0e)) (q (w 0xc2e249800a8347 0x2a186cab70015 0x2cf400541af835e 0xc563e5800a8627) (w 0x2a18dcb330015 0x29d40054325945a 0xcbe3ff800a864f 0x2a198cb530015))))) (q (q (q (q (w 0x724005433391be 0x7be0f7800a8393 0x2a0f8c1f10015 0x7e400541f383e6) (w 0xcd65f1800a83f3 0x2a19bc5e50015 0x7fc005433f8b66 0x816102800a83ff)) (q (w 0x2a103c2070015 0x31c400542098412 0xd264ab800a8687 0x2a1a9c4850015) (w 0x84c005420d841a 0x886110800a8427 0x2a118c2310015 0x50c0054235846a))) (q (q (w 0xd66250800a8287 0x2a11dc23b0015 0x1244005425384a6 0x3f607e800a86b7) (w 0x2a1b4c6b10015 0x294400543738a8e 0xde64ff800a86ef 0x2a130c2610015)) (q (w 0x299c005437b8fb2 0xd361a6800a8707 0x2a1c3c67d0015 0x9ac00543898c62) (w 0xe4e295800a84d7 0x2a1cac6090015 0x218c005439f8d3e 0x47608e800a8743)))) (q (q (q (w 0x2a143c2870015 0x37c00041d583aa 0xa26144800a8003 0x2a145c28b0015) (w 0x9c00540198032 0xa4e149800a804f 0x2a06bc0d70015 0x37c0d243a79402)) (q (w 0xa9e153800a834b 0x2a058c0b10015 0x80c00542a98552 0x96e12d800a8407) (w 0x2a012c0250015 0x5ec00542ad855a 0xeae475800a82f7 0x2a1d7c4290015))) (q (q (w 0x37c03f425184a2 0x2e165800a80ff 0xc2c06fc13902d5 0x98a165c3a70273) (w 0x3b409f4263860e 0x7cc0bc82688617 0x42c14c81f1072a 0xa741d8834c83e3)) (q (w 0x46c13483b98552 0x44c0d3839502d6 0x1d943c5871e877b 0xf5e4208757078b) (w 0x128c346875b03e2 0x9c20f8c30b01da 0x210427242718246 0x712076c0ed03e2)))))))) (q (q (q (q (q (q (q (w 0x22d43e281611182 0xa6c1a483250556 0xaa413d820314ee 0x114a0f8c0e901da) (w 0xb741e0836d0646 0x9a608282688557 0xc6415e82ab0f89 0x7c404287ad1486)) (q (w 0x104448b41f181da 0x2e5c22a42ab8eae 0x121c0b5832b020a 0x99e08980e904ce) (w 0x14144e28b170579 0xa540b58105046a 0x44c07488bb0782 0xa56101827b04ce))) (q (q (w 0xc2e19c8a050ec9 0x2ee218cc26502d5 0x18b40638259002a 0x9c405b81c70376) (w 0xa5418c8167020a 0xf1c1e0800904ce 0x12dc346867f0556 0x7c445d83ad0946)) (q (w 0x3b4101827b0eb6 0x18e200ac0e90226 0x5ac2dc80b794ee 0x80c04282690f5a) (w 0x150412241f181da 0x29dc04481bb1126 0x45c00485b905ae 0x3b43e282730226)))) (q (q (q (w 0x1d0c0d98744848b 0x9542918057026a 0x80c122816b01c2 0x78430d819b01da) (w 0x9cc08981170012 0x1d12122c0e901c6 0x10243a1883f0ae6 0x743ab840b026a)) (q (w 0x6ec24d862d00ae 0x1a340828271038e 0x1b0c0f0861b0946 0x80c12280b70966) (w 0x45c00481f101da 0x38c139810b0226 0x5600a875b01d2 0xe343d686bb0579))) (q (q (w 0x3bc15541bb810a 0xe8c3ad80090376 0x3b41a683ad0762 0x132400a88410226) (w 0xb9417c41f181d2 0x9a40dd816b0746 0x171c2cc41bb9082 0xbcc0b5810512e2)) (q (w 0x83c1388638848b 0xeb417c82450936 0x9cc42087570556 0x19fc251868d0216) (w 0x45c00481bb096e 0x132400a811303e2 0x1d6c07480ed0406 0xd941af82a2802b))))) (q (q (q (q (w 0xba20ddc5430812 0x1d6c3ab80af00ea 0xba445d819f0376 0x29040578227064e) (w 0x9d408980ed0552 0x1d6074801504de 0x140ddc1cb045d 0x1d6076801500ea)) (q (w 0xeb407782ab0eb5 0x7cc13488bb1082 0x9d41378075053a 0x3b40748113002a) (w 0xa0453b8260802b 0x2444b9407584f2 0x7c61d782f5114e 0x102c3468017018d))) (q (q (w 0x1dd200bc62d0946 0x5c30d87410af6 0x6412087c503c2 0x8bc19b820f020a) (w 0x8b40e4844f0012 0x7c4071810b022e 0x7ac290829700ea 0x3b421f82130442)) (q (w 0xcd200bc1e7002a 0xa1c5eb831306aa 0x5ac07c81a101e6 0x1d4114822b033e) (w 0x540768203002e 0x7f41b082b0802f 0x67c0b580df08b2 0x5441d38281015e)))) (q (q (q (w 0x72200cc20305ea 0x54076801914ee 0xd1c0944017802e 0xbc422a83a3172e) (w 0x7f40798009008a 0x3e40d0817d181e 0x8a4115819f02d6 0x80c00a801700ea)) (q (w 0x3a417b401581da 0x9bc113859a802f 0x5e00b825c8033 0x1d6042866f0519) (w 0x1e6420e841706b9 0x2a0438f864507c2 0xa0c19880ed8532 0x6a2079c4a30dae))) (q (q (w 0x1f6a04dc09b048e 0x26c5b283e102aa 0x209c04d412982a6 0x2a041f0897f0fea) (w 0x128c36b868d0252 0x17040cd875f03da 0x12cc361827b043e 0x1d7c079843f0512)) (q (w 0xa240cd81ed002a 0x25fc38140f3887e 0x5c0794129975a 0x96404d87c681e7) (w 0x26e0cd824f0446 0x4a43c882e70f51 0x7dc07287610606 0x1ad43af809b0566)))))) (q (q (q (q (q (w 0x7b40d384a30dae 0x26e21f82890336 0x1e443d4852507c9 0x6a6157875c8253) (w 0x7c60a981550b7d 0xb5409441f38e3e 0x87c141827e8253 0x16442e087b313b2)) (q (w 0x1d7c3ad81290f2a 0x1b5c35a843f0512 0x1b0c26586a10946 0x4c0f9420f8966) (w 0xa24009c4a30d1a 0xa243af875b087e 0x5c079820f087e 0x3ce09f8017802a))) (q (q (w 0x1d412d829907ad 0x541ca816b0236 0x7ce07481a703aa 0x3cc251868d002e) (w 0x240428138841f 0x1d6a09cc217074e 0x5c0ea8139041e 0x2f656a80bc841f)) (q (w 0x5c023c0471145 0x5407984a30d1a 0x97200bc75b041e 0x9cc00a809b01d2) (w 0x104421c409b802e 0x4fa079c8410eae 0xb43ae420f8136 0x14443ab87590622)))) (q (q (q (w 0x3cc00685251082 0x186c0cd813509be 0x3626588fb03c2 0x342b189a30e95) (w 0x128c34680e3002a 0x1d7c107809b002e 0xcfa006c76101d2 0xa24290829b070e)) (q (w 0x4a43b0402d887e 0x78430d875f046e 0x132c35084a30d6a 0x26e00a800d005a) (w 0x15c20f813500b1 0xe7c09f835b01be 0x9b4042866e80b3 0x3ce13c82eb053a))) (q (q (w 0x128c30d868d00b1 0x38c00a809b03c2 0x2f2006c00d002e 0x540f0861b015a) (w 0x1d5202cc0e9001a 0x26e3ae875917fe 0x4a056c69d0345 0x78430d875f046e)) (q (w 0x3421f80ad00b2 0x9e2009c015002e 0x11a00bc2eb024a 0x54251868d027e) (w 0x363ad8013001a 0x12dc3438c390eb1 0xf4c40440138eae 0x1d8457185f30b4a))))) (q (q (q (q (w 0xdc3ac80c3018a 0x1d5c0098133026a 0x128c34681e10c36 0x2b40ba81a28027) (w 0x11e36f807e806f 0x134202cc7e903e9 0xd0c0b580df0a62 0x1fe07485370286)) (q (w 0x29dc14585310ad1 0x10fc28e8521052e 0x2f6074820300fe 0x4d4495805704c5) (w 0x1a64346861b0d02 0x118442087570c32 0x4e407187590eca 0x80c03f81d5017a))) (q (q (w 0x30e0748015001a 0x30c53b83310461 0x119c09a40c3801a 0x15c14188990a46) (w 0x8c40fe800b0aca 0x38c0748a770516 0x3a40ea80bd0272 0x1d04101807f0f46)) (q (w 0x2e00a800d0186 0xd5c0c68c4b040d 0x20f429b8143087e 0x10fc01b407f81d2) (w 0xd5c1068206806f 0x15a400d826b0122 0xec14581fd079a 0xdc03f80e914ee)))) (q (q (q (w 0x2e00680150016 0x148c0cd81b30eb9 0x4fc3af897102fa 0x340058a770536) (w 0x1d6442985fa8077 0xa0c076407f8e3e 0x29dc3af81910112 0x24610184a30dae)) (q (w 0x2f610181fd1169 0x24439f811d0e95 0x54005803b001a 0x22413981f28123) (w 0x80c53b8191017a 0x128c3468091001a 0x2e3ad800b0076 0x1a340f8884100fd))) (q (q (w 0x5401d80910946 0x11a005c75b0016 0x1ea43d78711098a 0x186c0c284cb11f6) (w 0x1efc1b6400d83c2 0x4bc3c0401580f2 0xee2f183d3153e 0x16fa023c4630bc5)) (q (w 0x1f1203cc149029a 0xeba03fc00b004a 0x24602882870102 0x132401883bd0271) (w 0x2c03f81150122 0x7bc04080088187 0x10441fa80b905b6 0x1d5c061811501aa))))))) (q (q (w 0x2c08a8091004a 0xa2a061c75b00fe 0x3160058087055a 0x14fc28f83290ba9) (w 0x9e4114835102d6 0x2041ac828b139e 0x68406280ad0012 0x3a40288091021a)) (w 0x146061807f0016 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,234215219377815558),(5,126458870874158),(6,343043510440676668138320233016916871208966),(7,284757040223115861970487861270),(9,4868318111415303864958858266140698),(10,7261726632733512488302100442046562),(11,76473413581726354326765683),(12,626470204061461762248285511795),(15,1085496718316118062),(17,9298240006267967594703),(18,14429708334),(19,2072790),(21,68725986533401),(22,72544220182513777359347758),(23,347),(24,14698537099),(25,13873563895874768879689),(27,8671005662418377269294),(28,58830448975883),(29,31608162070391834660960780585941866483451020173335),(30,1843224),(31,586846450401634976841080094856),(32,132505043869742),(33,114363102224523),(35,4243188036150669582362),(36,1302574),(38,103371201042077302919839766),(39,4612203993964301000795),(40,129208053137454),(41,76171182131347187381174413),(42,130302598029450),(44,623994323983120703967422169130),(45,1288055334031802385),(46,72846451641951274944553075),(47,29319698112943136233086993),(49,11142482000992471957535),(52,12322780866295170981919),(53,579425459663930110096941596806),(54,76171219020333937753448590),(55,968361341395017863),(56,79724190687278),(58,70730204160213833235882030),(59,76170591758937148277522492),(60,12987642854858214858849),(61,1139543210299138205),(66,113809051148334),(67,113810124955694),(68,132503769120814),(70,7600707155339020124207),(71,7600770205733803311151),(76,927838839681441834),(77,109416273159295822887477290),(78,28110587807869520008265734),(80,4612167953620597448730),(82,72846414689911934054695119),(83,76170997614356407949992024),(84,986404327542382734),(88,1139539360531972143),(89,8265105198913409671224),(90,936862535503831086),(91,76171219020333934196359214),(93,1134990675491291165),(94,76171219020333934464811054),(95,66194370739048437453832234),(97,126458871373870),(99,871585958248612607484216082529),(100,87421443268750),(101,9335065932723656450247),(102,1062228724298561169818681213025),(103,8301998690357886967838),(107,9335137997462036176943),(108,1777779),(109,76171182126845789058875422),(112,1139540460714754163),(114,11879456814),(116,15771983918),(119,343),(120,127004801294382),(121,579421832480525782656261963822),(122,6309498121124226056239),(123,2150160748464547250445959834099739),(124,96768433111086),(125,9335110971468977356915),(126,1058433333942378611),(127,10671595675),(128,70730425570698803507068954),(129,10537361555),(130,132503030800430),(131,10537361547),(132,1053936882281431087),(133,14698127515),(134,10671579283),(135,68727195140188),(136,10671579275),(137,11476754478),(138,14698143899),(139,14698111123),(140,14698111115),(141,11879653422),(143,94019452526638),(144,97318255845422),(145,97318121644078),(146,626470204061502298493289644147),(150,313095504809186271120345104322707059695663),(152,113259361591311),(154,157232243359758),(155,1843228),(156,7637717743124064649262),(157,128657021624367),(158,1049465718582886446),(159,2072690),(165,1747449987371507729),(168,70730241049195083566309422),(177,103366241181872),(178,8892380109248801128494),(183,1035921382314131502),(185,70730204160225929273098286),(186,84671724412974),(187,8892371099300633321518),(188,12081045550),(189,2072807),(190,103365905563694),(191,1585399025263312988),(193,1585399025263943824),(195,1058466322847637591),(197,76171219011297048127651886),(201,4888647568789136306613495990444237),(206,623994626325274096917018099884),(207,132503232192558),(210,145657968840508864789558749023282349096970),(211,11611234350),(212,9298194904293412003882),(213,11611234443),(214,15772000427),(215,797221806306091054),(216,932332544376094766),(218,15771984011),(219,1085460978416599086),(220,70730241085224981237751855),(221,1085465926285811758),(222,463918595677175822),(223,623969536612966538943433883678),(225,63145794036037720617211347521329856569),(226,128104447197230),(227,792726452680319022),(228,986385086827159598),(229,132503299317806),(232,287),(233,9298240006267967348906),(234,126457729867822),(235,8855446040868395819055),(237,932338592495231022),(240,432),(242,1080963428250681391),(243,1058472370967797806),(244,5111746641952959591896167779786782),(245,1058470171943985198),(246,623994323983120713863026966570),(252,1053940179675463727),(254,1049465168827072558),(255,71032730812568864195575854),(256,129208052719662),(258,129205233991726),(259,129204562903086),(260,1058470168857100334),(261,1085470876437258286),(262,62266173729764506728448046),(264,1008926169338945623),(265,129758144512046),(267,93468824330354),(268,8264825971336050040848),(270,2080555022),(274,72846304045474638944608302),(275,12148170899),(279,98968060182643),(282,9298244509318241452078),(284,42041703724424975888698806058399719470),(285,1053962723153567791),(286,43433863667738),(287,1139531664017473651),(291,4612203994514123972650),(292,9335137998015014060238),(293,563013181917323351),(294,1747465378990456861),(296,1139543212648317067),(297,9335133463625369280558),(299,1085494515199189038),(303,1040445324785672238),(306,1548469),(309,8670987648019868229678),(310,932338592495321134),(311,12685041835),(313,12684976283),(314,12013887643),(315,70730646931628242744107054),(317,12617924762),(318,12617859226),(320,11946770586),(322,2535588434585428005269529453387794),(323,8670663344861400154158),(324,1135039063265132590),(325,1135036314149830702),(329,139099831689262),(331,8892398124748231753774),(332,1548445),(333,2072765),(335,16980091053),(336,10671579270),(338,579425459774628592790428836040),(339,66196326422718761686712367),(340,94018043166766),(342,16979845166),(344,1085495067505139758),(346,68010157995617108115374222),(348,13208386732862775025702),(349,8892389116998886039767),(352,563013732679770189),(353,10201342044),(354,127005002899502),(355,1085458779393286190),(356,927820691297132586),(357,93468824289326),(358,12416622746),(359,15772000410),(361,71032472508562203815960598),(364,8560329705973458714759),(368,13824811023),(369,1035945026109628550),(370,134704470073458),(373,12617859219),(374,9298240006267967193242),(378,93468824322163),(379,16979935386),(380,1099002567986659442),(381,16980050096),(383,68725987041360),(384,12987588814962026578064),(386,76473413581726355199197299),(388,846778445107183731),(389,13651725650309461991506),(390,120960977617053),(391,9335151511563211866284),(393,129207314825355),(394,12617703571),(395,15705333875),(396,12684984488),(397,8043694750227223527580),(398,8670987648570161209459),(399,7785480248),(402,1548456),(403,120410080772243),(404,995415378242396298),(406,76473192157763569783898250),(407,16980541676),(408,123157987180574),(409,16980000938),(412,128658296430691),(414,8892344074404871397580),(415,103366173999219),(417,139104060088490),(418,111611974221965),(420,11946664090),(421,1932094823784333338),(425,1058466322848481437),(426,15235440754),(427,15235178610),(429,1417262),(433,563012082338488349),(436,139104060350645),(441,1080994218401955955),(442,206715971502168),(443,120960977658003),(444,120410617757855),(445,846764151456030862),(446,206715971502136),(449,132506923581613),(452,139099832139891),(453,8670983143871089336523),(454,132505379938511),(455,7933054828629254611086),(456,123709286916303),(457,8043627186336402997391),(458,12147966066),(462,3172948079714691530758),(463,12148097138),(464,16980000922),(465,120410819158130),(467,12148097178),(468,8855450582408893153424),(469,120410953302163),(471,129202952192046),(475,8634058125027579355278),(476,559615092755095888628296859694),(479,62476251390328352349334162610443714641),(481,14161436786),(482,1585405617769291863),(484,1657386792527724592),(485,1085495068646301872),(486,1035924682728341550),(487,1657386792527921232),(490,138553499271256),(493,1711436585663037500),(495,579422134970316159343226077299),(496,6510313560),(509,8892389113150259781839),(513,702630269064798268),(533,12987516721079675224094),(534,68725987041367),(535,76472675612894111827583091),(537,12987566294214371975255),(539,117658415718539),(543,15436898419),(544,1558296054712647754),(545,3394610782210705539086),(546,986341650546810902),(547,1558295504352788506),(548,1053969871657287846),(571,1711498163213279348),(574,6604650535400697315462),(577,3187019),(582,4888642614005963576724028493488272),(588,4243188036147985244189),(590,4612208497563928371291),(593,413),(595,911196413060111146336152584222),(599,1013431426891784399),(601,420),(602,416),(603,428),(604,1085491220020134095),(605,123709688111126),(607,104580385413352038872047647),(613,424),(621,1612350795918393382),(623,2080587798),(626,131956429471950),(629,124807925784691),(639,8117553798412569755763),(641,1139543212648005808),(663,37783101318056363772248104),(664,119860794843279),(668,8523409193480704614602),(682,626470506293123857329914757235),(688,9335065929974676054216),(693,76171181784504590567866398),(703,121510196109427),(704,481935193277063182),(705,517972787932479526),(709,63779392733266),(717,76473413581726354863652979),(719,43433863667734),(723,911200040096166688525549699102),(725,43432789852177),(727,12987435652987310841948),(730,76170591758937148277653564),(732,76473450407667105478910067),(734,139104395567219),(738,1067473522573025395),(747,103915862507635),(750,563013182924087356),(751,68725987016733),(752,1139543211977056371),(753,517964540790104090),(761,224851335921670),(762,1842036576742637608),(763,134702188085363),(766,3514655),(769,256733769015558168),(773,50029859676174),(777,7018293144695921463842028973703194),(780,193520556802135),(781,3547423),(783,3187043),(791,3481903),(794,8080637785666051260531),(796,76171219020333934464827560),(800,113259361591322),(801,3416427),(802,1711436585595797564),(804,130307833077937),(806,1080977170467922012),(810,68725987041368),(811,224306009833544),(818,76171219020333936612573384),(822,3514703),(823,70730204160208885702017159),(824,3449191),(829,37783175023969511833575449),(831,3514711),(834,9335106458522226229425),(835,3514715),(837,132505983885488),(846,129207784136843),(848,3481959),(853,968387730009702535),(865,3449203),(867,72544182955744959367077919),(872,116010557792371),(873,8634058125577939419334),(876,68727195009084),(885,8892344070006086434985),(891,911196412949700897872745807919),(893,8855473062466562695215),(894,932356183070220359),(896,123709890977992),(898,702645111263797276),(902,123159664853081),(909,9298122867041077305433),(914,8302021240799134081227),(919,76171181775491893016797263),(920,1135030265761988697),(921,708177872841365309530366246959),(922,4612203985717024194620),(948,9298217479472999424154),(950,120410617782426),(958,129207784038539),(962,70730241089747271422206090),(986,7261360160768925175141195976376392),(989,113813010628689),(992,11142342353119804121105),(994,15436791923),(998,1058459725644046478),(999,3449209),(1015,72846488530935822803460304),(1017,1585335794821431325),(1020,63779258556504),(1022,1058466873409683663),(1029,104576695564619044209549341),(1036,76170591763467142023053466),(1039,1139543212648317130),(1040,123709622509772),(1045,3514721),(1051,594278926635913260167079264398),(1054,1139543212648317098),(1055,1134993975368638494),(1056,1761394),(1059,3449175),(1065,15034138713),(1067,522470889263652920),(1082,1139534415481421978),(1092,8633787858466026315806),(1098,34759974995184208725999622),(1100,1135030266030686301),(1114,9298244509318241452204),(1116,968388282986643591),(1117,8634062630277010899082),(1121,968387732895285383),(1122,7933032307878446350474),(1133,79167991570447),(1134,1666400589322010674),(1137,70730204196259672953536647),(1149,3481963),(1151,139104060407989),(1162,1008926173499719770),(1163,12618608887587232473170),(1165,563003285842837578),(1171,13356005721448725102666),(1173,12765709902292852490266),(1176,1139539913509298381),(1182,932332544376094859),(1185,114363102478471),(1186,127004197453847),(1191,130307229155533),(1198,9298240006267967471818),(1207,132506990485703),(1214,1085496717980950733),(1215,14020088509202183315548),(1228,9298244509318174744777),(1230,12766061198457352970266),(1231,130304208887976),(1232,711652309981650974),(1235,139104060407965),(1238,8670956116774760267930),(1264,6510272592),(1268,936862535436583047),(1292,120411087610010),(1295,8634058125027579117706),(1297,1085494517682487497),(1307,968388282986668167),(1311,1892466),(1312,98416425255046),(1315,1135039063399309484),(1318,1693417239149862968),(1322,1049453076279795854),(1325,1049465171377447046),(1327,129207784546474),(1339,16174686254),(1345,981868288160776281),(1350,126456253702278),(1368,8634058098081557733406),(1378,12766142253354638237722),(1379,16174710961),(1382,968361341395034254),(1383,8634058125027780444298),(1384,9298167934925336166493),(1389,113260301246479),(1396,128657693171867),(1402,9298086833846011830353),(1417,8043492070650799120522),(1420,8892272009660182266008),(1444,8855148803289835233310),(1454,7637861857213501554830),(1457,6510313552),(1458,6510280784),(1461,117657944973335),(1464,1085495067438088337),(1468,1711436585126035516),(1471,1837537373954220104),(1481,8486515704233438339277),(1486,132506722099345),(1495,12765664863547799822362),(1496,6493907013966452818001),(1498,96768164479022),(1499,76171182131347190535807123),(1504,981871590655615111),(1506,12175328513094859710491),(1507,9298244509318241558704),(1512,1139544862251368629),(1517,1134990677303369817),(1518,9298086840441269624910),(1523,9298244509318174343337),(1524,1135039612953878697),(1530,72846414743955678869184710),(1534,856725236946700783730016108570),(1535,109412029908202684592807978),(1540,138553498230872),(1545,117658348617751),(1559,4888640139939974774716667597815977),(1567,93469629595694),(1574,1540278906819698713),(1579,1085497266461343889),(1585,1013427574506922007),(1599,104580717454789895864901658)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x9405a82a50659 0x2b3c3428087159e 0x94043806b00ea 0x1cc44ce80b480ff) (w 0xf841b886870422 0x226401289e1096e 0x1fc07f80e30eae 0x1ac01081b104e6)) (q (w 0x9dc0b98025010e 0x2c061805103aa 0xab400540218eb6 0x128c3468078804b) (w 0x2c0618021004a 0x8743a5400b8eb6 0x2e418a82830db2 0xb441b6840900ae))) (q (q (w 0x1c9422d84af0e02 0xf1c1d5837710ea 0x8615487c50016 0x1b5c22d86450ec9) (w 0x1b44251845310ea 0xe9c19f82810506 0x114a010c00b0042 0xb741b682b5095e)) (q (w 0x2c01080850f8a 0x3a43c282a88043 0x291c09186ea804b 0x5ac045887508f6) (w 0x84c10483c706ee 0xbd41d383af14be 0x1f140ba802502a2 0x96010843f0016)))) (q (q (q (w 0x14623f842f08a9 0x1e60b58179038d 0x2c1e080510615 0x22ec25986c3075a) (w 0x5d417a80e907be 0x8601280050042 0x961c889e90579 0x14623d83a308a5)) (q (w 0xee45c980850049 0x79c09c84c91082 0x14600580510062 0x1fe189835503d5) (w 0xa1c00d817901f1 0x3a41d783a700fe 0x1fe08983b88037 0x1fc040c3c30501))) (q (q (w 0x21e010801b0992 0x21c22c80450595 0x132403f82170012 0x1e2022c0210036) (w 0x8402281a7072a 0x304c10e89a080ff 0x3bc48b815d0eae 0x22ec1d6807f00ae)) (q (w 0x1d5c00d80450006 0x2c01080511082 0x11400188bb0102 0x6e01080510036) (w 0x172c260838b0f89 0x1160fe83ca8043 0x14c40108289033e 0x8142908213074e))))) (q (q (q (q (w 0x10fc0748037075e 0x2240cb82b08043 0x89c129816b072e 0x2c0d3829b0742) (w 0xcf406586d280a3 0xeda03fc3970bc2 0x144154808505ba 0x2c00d80210f8a)) (q (w 0x6600c83a080a3 0x67c20482e30dd5 0x89c0578a4102d6 0x17843e288210742) (w 0x2c01082a90032 0x49200cc113034e 0xe82040c3a10bae 0x6400280810376))) (q (q (w 0x2c00d802100a2 0x136c3ae4019834e 0xedc5da82bf02da 0x182c3ac40518236) (w 0x1d0c0df87448103 0x20402b8050810f 0x99414c816b0e3e 0x21c26586a1034e)) (q (w 0x146010827b0336 0x2461598a8d1769 0x1e443cc82470f25 0x24402b860a815b) (w 0x2c0ab811b0e3e 0x144113826f02d6 0xaa43b08087015a 0x8400c81a70336)))) (q (q (q (w 0x132028c01b0016 0xb740ae87571826 0x14404283b7057e 0x6c01084b70cfe) (w 0x64c2a5404d8016 0x4840c5856714b6 0x1b45fa8085023e 0x6c010804d072e)) (q (w 0x13600c81a70016 0x182c03384030019 0x9ec1a482830e3e 0x840cd80ad010e) (w 0x1460ab86c6801b 0x21c026805902be 0x66c00c8761015a 0x19e00d800b0042))) (q (q (w 0x57c45a808b0389 0x2ed2043ca77016e 0x22e45a8639031e 0x44c0d3808700cd) (w 0x2c010804d0032 0x2b43ca40678036 0x175c0b1822e810f 0x24400687608123)) (q (w 0x394028400d800a 0x66c0438059001a 0x1c7a006c02101b6 0x2ffc39f40518102) (w 0x1663a187450e76 0x55c045805700a1 0x19c006805914ee 0x6402684cb11f6)))))) (q (q (q (q (q (w 0x6c010819b034e 0xae43a2400d8016 0x1d840ab80510e86 0x132c35080f902da) (w 0x660b780570016 0x5bc00c81af0011 0x19bc0ed401983aa 0x75400c8085009b)) (q (w 0x55c09880508033 0xe9c0b5406782be 0x1460ab80508103 0xbdc00c806701b5) (w 0x6c0058021001a 0x19e53b80bc8033 0x84006801905ee 0x1cda006c01b0016))) (q (q (w 0x1ac6098057043a 0x44c074884100ea 0x210460984ba8033 0x46c0ae801901b6) (w 0x3a40d3839502d6 0x2c00d800d027e 0x86006813e8033 0x1d0c39d8ab10379)) (q (w 0x22c617805700a2 0x29dc3ab800b0c72 0x69c00c88410042 0x66006801b01d2) (w 0xd5c135877d0271 0xa041d3829f02d6 0xa22010c3af04fa 0xa0400d802106ae)))) (q (q (q (w 0x4e2010c00d0032 0x202c3aa405183aa 0x55c3af871f0eca 0x2c25b86870eb2) (w 0xbdc06d805100eb 0x64028801b0042 0x9c11a4021801a 0x21041ab81fd04d6)) (q (w 0x144010819f079a 0x3400c83a70502 0x17141b9400d8036 0x3a423f85d30472) (w 0x6a43b0401984e6 0x2c00c801b8ebe 0x66074819b001a 0x287c56783ff0ac1))) (q (q (w 0xbea010c11301d2 0x16843e280210242 0x2c18783050b36 0x3a40068273034e) (w 0x3a400d40198032 0x22e200cc0190336 0x1a2c3324021810a 0x1b416884b90242)) (q (w 0x45c03f8bf5014a 0xe5c3e280210552 0x34074800b0032 0xdcc06c894e8033) (w 0x14600d847f0ba6 0x4d402b8a770115 0x155439b84b70bfa 0x38c00580510f8a))))) (q (q (q (q (w 0x3413981a70336 0x1d7a028c0e90032 0x132c47d80510136 0x660cd80e90032) (w 0x1302028c43f01f5 0xa5c2af87c50576 0x72422680510512 0x10fc00585210426)) (q (w 0x11fc11f833280a3 0x3400c81170016 0x1d7c15c8760810f 0x15c61f816d0eba) (w 0x1a8425b85fd026a 0x13cc2d3408b8996 0x1ad404587430e8e 0x7240fb8a770946))) (q (q (w 0x3400c805101c6 0x17743b04051810e 0xa0c043c75f0eca 0xd9458984088117) (w 0xfec0b7857f024e 0xa5c3e280210576 0x1484109802d072e 0x860ea843f0016)) (q (w 0xb60ea88e302dd 0x214004829b05d5 0xb60ea87c5005a 0x1360ea804d02dd) (w 0xcc12584650f69 0x2224279897f0582 0x1d2c41f87470e7e 0xb409a87430e8a)))) (q (q (q (w 0x1b2436b85fd0d42 0xd3c25184b70996 0x1f12016c04d00ae 0xb4033800b00fe) (w 0x6400680e30042 0xa6c00b402180a2 0x8401b80190526 0xdc03a401780a2)) (q (w 0x36c00b80510042 0x1440108037002e 0x15c0db8130802f 0x12dc2fe80e3026a) (w 0xe940cf820c805b 0x269c3f788ff1782 0x2ff422d800b0f8a 0x38c25b86870e7e))) (q (q (w 0x1cec558850d0a46 0x132c47d87431112 0x1602033c0370e8a 0x19c0f487ef06e2) (w 0x148c0e081a5006a 0x116c19d83b30776 0x2ff444484470a1a 0x1cec39f8ab100b2)) (q (w 0x5c01687430e8a 0x12dc265868711f6 0x640288021006e 0x5e00680e30016) (w 0x15c1454019827e 0x3400c80e3026a 0x46c0b5402183a2 0x5b4100839f01f2))))))) (q (q (q (q (q (q (w 0x13cc26586a109b2 0x130c01087430e8e 0x3a400b80190512 0x8653b80448033) (w 0x6600580e90032 0x15c0ab8bc100d5 0xb60ea80e3026a 0xe8c17c82e500f1)) (q (w 0x2e4c1548085004a 0x69c26481171082 0x3400b801904ea 0x210401640258016) (w 0x1cdc25b85fd0016 0x640068017004a 0x7241cf8178804b 0xb60128017001a))) (q (q (w 0x1c742a8846916f1 0xa642b585a70e96 0x1d1439f84f3027e 0x1b5c3b081350e86) (w 0x128c02b85fd0d6a 0x3cc0268283096e 0x5c00680e3005a 0x84012801903aa)) (q (w 0x137a00cc00b004a 0x1cea010c64118c6 0x38c0108743019e 0x3400b80191082) (w 0x66c13e400d8016 0x340a7800a802f 0xa0c0bd80868017 0x3613d82070016)))) (q (q (q (w 0x13bc17e81c50a11 0x3c416f808506da 0x2c0068a3e8033 0xed42298758801b) (w 0x25fc46e845b075a 0x1b0c3b0875f0eca 0x87c25184b30dae 0x16b43ab817b001a)) (q (w 0x2c51f80e90016 0xe9c1ad816a801b 0x36006800b058a 0x9ea012c3890101) (w 0x2fa40b583250396 0x69c006800b02f6 0x5941b6402d81d2 0x3c416f808509de))) (q (q (w 0xde1e2875a806b 0x214c3ad84730e69 0x2f9a022c7650e3e 0x3ac050404d820a) (w 0x1d943aa87590e3e 0x1c0a028c7370ebe 0x1663a5877f0b56 0x5aa033c50105b1)) (q (w 0x3412b83a7003e 0x2f1a00fc02d0016 0x9f41d3819f027a 0x2c0068257004a) (w 0x2c51f801f005a 0x7e0bd800a801b 0x137a009c0130eb5 0x4e009815d1826))))) (q (q (q (q (w 0x1cfc3a584690bc5 0xd3c00f871f0026 0x641548103022e 0xc5c00585ad0eae) (w 0x4e00680e301d2 0xea200cc02109c9 0xc1c22884ff02be 0x25fc288875b08b6)) (q (w 0x5ec3a5852506c6 0x1d1c3a2873b0e3a 0x2c08585ad0032 0x128c36b819b01c6) (w 0x3400984cb11f6 0x16b4005402581d2 0xb463f8756805b 0x12dc343802500d7))) (q (q (w 0x3a400680e30026 0x1642c7831e8027 0x8d41278c1309e2 0xb1c53b80890416) (w 0x16b4112816b0b72 0x19c13981a7006a 0x3408b82a901e2 0x2c00980e9062e)) (q (w 0x1c7c023875a804b 0x672023c7570eb2 0x8d42b3816109c2 0x2c53b820b1632) (w 0x5ac1548103003e 0x2c0208177006a 0xc5c0068273034e 0x19a01ac01301d2)))) (q (q (q (w 0x40c03d82a901e2 0x8402340418016 0x8940b5804101c6 0x69c00580350b5a) (w 0x3407483170026 0xbc3094021804a 0x2c2d687570042 0x94074800d01c6)) (q (w 0x2cc02c4021806a 0x304c028815502ae 0x9cc044820b049e 0x4c026816b001a) (w 0x8401681a70016 0x28fc0748035004a 0x46400440138016 0x41c0044021822e))) (q (q (w 0x13ac1b740258206 0xbac1c9831b04da 0xb1418c402d83fe 0x74c27480f9039e) (w 0x84012802d003e 0x4c006800b04be 0x16b400c87368043 0x8400680e30016)) (q (w 0x9612f80088043 0x6422484a70e75 0x16b461f801d00e2 0x128c35a800901e2) (w 0x4640e481f7004a 0x34071800b022e 0x9200cc0210026 0x43a00ec103020e)))))) (q (q (q (q (q (w 0x1d943ac852508d2 0x7c38f87610ebe 0x4c006800b003a 0x1aa00ec0190042) (w 0x1a1c00c800d01c6 0x36010801d096e 0x3412b832502f9 0x3453b800b0026)) (q (w 0x2e024800b147e 0x2d9438284631505 0x17d41be400d96c6 0xe140fd85530cae) (w 0xaf43b083d106fe 0xd9c02b82d103be 0x93c006837106d6 0x55410a875b05f6))) (q (q (w 0x1b240c0802702b2 0x2c265862f0946 0x4c07a88368027 0x4e013819b0016) (w 0xf241e784f30df5 0x57c07a836b06e2 0x1ad400280130ec2 0x2c14d83270946)) (q (w 0x340ca8bb08027 0x8543ad805505f6 0x1d82006c15902aa 0x18bc1648b4900c6) (w 0x57c00640198996 0xc9c009808f0032 0x73408485170a7a 0x2c0708523133e)))) (q (q (q (w 0x1c002829b0336 0x252006c3a1045e 0x4e0148073042a 0x1ccc37b80eb1255) (w 0x250c18383450026 0x16d444c8b6306e2 0x17f4141871f0662 0x128c35a84b70d0e)) (q (w 0x761cc8a368027 0x7e32284690eb1 0x1f1400e80218e66 0x128c2fe86d70026) (w 0x5ac38f8283096e 0x8c1a4800904f6 0x2c21f81b5035a 0x1da009c22f001a))) (q (q (w 0x10c01883710732 0x9ec141829903f2 0x1c7c0188020803b 0x17f4141829903f2) (w 0x7425186d7096e 0x2c117801304f6 0x126448a4013801a 0x55438f88990856)) (q (w 0x56425b882b0eb6 0x7621f8bb702be 0xa0c14c80210e3d 0x128c36b84b70bfa) (w 0x20ac0c1812a8043 0x22640bf4025896e 0x9625b882b004a 0x106c211852f0385))))) (q (q (q (q (w 0x131c3fc8a4d09e6 0xa3c2ba824d0c3e 0x1c7c399801f0b1e 0x943b08157007a) (w 0x8413d821f0146 0x1b5c361801d00a6 0x12cc2fe86b50d92 0x5ac0c084b70946)) (q (w 0x10fc28581ad176e 0x66c00580130036 0x1cbc5ee4013801a 0x5643ad864d0176) (w 0x6200ec15f0e3e 0x6200fc19b02aa 0x4c00f819b003a 0xbb2006c00b001a))) (q (q (w 0x4e00682f7087e 0x3417b808b067d 0x7342cd400d8026 0x1c084401381c2) (w 0x16f4563822f0a06 0x6617b83a10536 0xfa00ec00d0016 0x315c0b5801f8332)) (q (w 0x860aa8b710736 0x9628e847704f9 0x127430581370eb5 0x163c28587690eb2) (w 0xdc414240298eca 0x142c27884d50ad2 0xa64073871e805b 0x93c06e82b3073a)))) (q (q (q (w 0xbe04b837d06ea 0xb42c5889500d1 0xbc27c84d309aa 0x1b2425b866d02e2) (w 0x78c3aa80970946 0x153c10e81350052 0x17f43b2858f07d6 0xa6265862f096e)) (q (w 0x15c56d802111b5 0x1b5c012819b0052 0x2b1c3b2858f0946 0xe0c00e800b0eba) (w 0x1cdc00687c5087e 0xf6c19d809c8043 0x27c00082330db2 0x5c40088582804b))) (q (q (w 0x87409a8039004a 0x15d436b84b70bfa 0x1a8401984b30d86 0x4625186c90996) (w 0x1d6c1198b7f0db1 0x2b6c03680010be6 0x4402b806500c2 0x1d7c2ba8033013e)) (q (w 0xc2c3b283390b1e 0x1a84361875d0e6e 0x128c26584b30d92 0x74006800b0042) (w 0x24c51b82e08003 0xbec0fb81e503be 0x1c7a006c19b004e 0x554384875b0056)))))))) (q (q (q (q (q (q (q (w 0x343b2815902be 0x89c3e080090de2 0xb3413d819b036a 0x132c3178265074e) (w 0x2c00087370ec2 0x2c41218bd0801b 0x5c00d401182d2 0x2c00682650022)) (q (w 0x18bc0ef400d8002 0x236c0ef40178996 0xb340cd82b30436 0x18bc39b826504fa) (w 0xb34159401d8996 0x3400e81f704ca 0x141a000c0010016 0x15c5ce839b14aa))) (q (q (w 0x17f402d81350de2 0x1cdc11e84b70eaa 0x59c00080e30016 0xe6c00f8c56801b) (w 0x1d543788b9d02aa 0x4d402b816b158e 0x4071823d00b6 0x17f4006843f0706)) (q (w 0x3639b800b096e 0xc1c495815f0eb5 0x8c3e6875912ba 0x15c3b287550de2) (w 0x17f4343805b026a 0x38c21f84b7047a 0x1cdc005800d0002 0x7602b8016801b)))) (q (q (q (w 0xaf41c6896f06da 0xd0419483e703ee 0x174c2e78503089a 0x94440f819b04e6) (w 0x10fc005883d0a6e 0x14840aa831a803f 0xc8446240218536 0x382011c69d022e)) (q (w 0xf3a012c29b06d2 0x9429185170f76 0x8c1c7802109e6 0x7c3b0875d004e) (w 0x15c21f89310002 0x1ad402d81350de2 0x12dc25187550bfa 0x2c39b80e3047a))) (q (q (w 0xb82006c001001a 0xd0c574864906d6 0x9d4117823f0122 0x7e02b80d70156) (w 0xa6c0088013067d 0x186c09a801f0027 0x38c005873703c2 0x137200fc00d0002)) (q (w 0x7641e483070dfa 0x6c292892703ba 0x19c425186b50ec2 0xce425a86430966) (w 0x1d9402b875f0eba 0x6c1cd80148037 0x1bc43aa8057003e 0x1d7402d823d026a))))) (q (q (q (q (w 0x186c33883390e6e 0x3407181e10966 0x5ec000c00b0002 0x560c48374801b) (w 0x20ac3ad81530789 0x16b45b58757096e 0x57400587550b3e 0x1d542cf85ad16d6)) (q (w 0x3439b80010016 0x103407b84408037 0xed4177837f0bc6 0x1d6417f84610caa) (w 0x1a1c1a78737030e 0x6c2d68757096e 0x142c00687650002 0x1c241d68c4c803f))) (q (q (w 0xc8429c815d0ffa 0x1cdc00f875b097e 0x1d5c25b86870cfe 0x1d94000801b0b5a) (w 0x54c4a2401f801a 0x20ac39b8037088a 0x1d6c2d68757096e 0x3c1bf803a8043)) (q (w 0xbfc6048461076a 0x133c3ad80210eb2 0x1a1c2fe834f0e6e 0x16b43ab8761096e) (w 0x872007c75f0eca 0x57c0ae88db16d6 0x2c3b0801f001e 0x6c2d6800d0e6e)))) (q (q (q (w 0x54301400f8002 0xa4414787cf10ae 0x114060869108e6 0xd4c16984330e3e) (w 0xc84511858f10a6 0x1d6c2d687570eca 0x542168758802b 0x16b43ab87650eb6)) (q (w 0x110c0ad88da802b 0x19ec07583b50e12 0x12e438f875908b6 0x2c00a815700ba) (w 0x3642d687570eca 0x27841df8618802b 0x163c3ab875b10a6 0x12e438084be803f))) (q (q (w 0x1b24343801f1332 0x5425184b70d1a 0x16b43ab800f0a9e 0x36439b87650036) (w 0x600084cf001a 0x11f2006c1ab0371 0x72007c00b011a 0x5613e837b0336)) (q (w 0xbd411781690211 0x2b34004401b83f2 0x407e800b011a 0x51c04680c8803b) (w 0x3f4004401f800e 0x2bd402f40218002 0x8e398877f0e06 0x7e2012c70d07a9)))))) (q (q (q (q (q (w 0xa600580311482 0x76000814d0039 0xc1c36c80230f45 0x2a41418ad106f2) (w 0x534007808d04f6 0x5ec012814501fa 0x4010801f003a 0x3e00e87c50016)) (q (w 0x46008822f0741 0x7b200ec14d0001 0xbd40a2819b018e 0x12dc41580010292) (w 0x3c00e800b0022 0x53404c40118b5a 0x35c17b80910336 0x1d6a00ec0010016))) (q (q (w 0x40a28023818e 0x740a684b71056 0x40a4800f0022 0x5040a6808c8023) (w 0x2c008800701a2 0x3400440078002 0x92006c00b05ea 0x9c00080118292)) (q (w 0x360078007001a 0x3400f823b0049 0x2c0078007004e 0x79411740078002) (w 0xa6c1d083090566 0x12dc06681d6801b 0x514037800d002e 0x50402b82f50336)))) (q (q (q (w 0x524005800501a6 0xcba006c001000e 0x3e29b83a10bee 0x764be848d1031) (w 0x3c25b882b0045 0x1bc0a2801b001a 0xc000800b0292 0x5a006c007000a)) (q (w 0x146400e81f705c2 0x66c01380250c6a 0x140a282f509ca 0x1c0a68149001a) (w 0x1400d80010016 0xe00580070006 0x10fc07f82490601 0x16b408a84b71056))) (q (q (w 0x16000814d0006 0x22640a485af0eb5 0x12dc41580ff000a 0x40a68003022a) (w 0x1d645628754800b 0x38c00980d7047e 0x16ba003c4b70d0e 0x1c44c81010292)) (q (w 0x20ac0a680050ebe 0x3fc071800b096e 0x40018115021a 0x140138010800b) (w 0xe0008003022a 0x1625b882b0601 0xe8415382270032 0xeaa003c14d0536))))) (q (q (q (q (w 0x13c5ed400d8642 0x226448a850b014e 0x34002854f0eb6 0x514068814d000e) (w 0x5240058021059e 0x1600080030d56 0x542de84c50df5 0xa400482a7017e)) (q (w 0xbdc0cd800b0062 0xa6c0a683a1043e 0x12c5ae40078002 0xbdc004893d00fa) (w 0x89c00c8300801b 0xe840a68007001a 0x20ac0018001028a 0x1e005875f096e))) (q (q (w 0x125c1b28a190811 0x4ec1bb83ab0eda 0xa40a280090282 0x26355800b0062) (w 0x51444c82c30eb5 0x142d680070012 0xc00081490d56 0x1e1508000800b)) (q (w 0xa6c199851701c1 0x12dc1a589148013 0x59c11780091132 0x230c1b68307025a) (w 0x34c16e814d0292 0x2c00380830b5a 0x43407f80e30006 0x1e0008005022a)))) (q (q (q (w 0x1c150808311c5 0x40028111022a 0x139c21f40058006 0x206415b831d135a) (w 0x1d6a003c0270642 0x2f1448d4009814e 0x52c1da8baf0906 0x104c20683810e1e)) (q (w 0x12dc3438b630e36 0xd3c00482190eb6 0x52444c850b0eae 0x5340028027000e) (w 0x1e00081450006 0x2a004c4371279 0x1400480070036 0x1c22001c0010006))) (q (q (w 0x1d6c3ab83e10826 0x9c0a2813b15a2 0x52400280070016 0x1fca001c0010006) (w 0x1e64393870f0826 0x128c2f1868d0f1e 0x45407f88990292 0x9c3ab800301c6)) (q (w 0x40a78001000a 0x4fa001c8410003 0x57c46d40058002 0x1d5a003cc13043a) (w 0xc3442083ad189a 0x195422d871f0eb2 0x211c21083e10bbe 0x210400340098966))))))) (q (q (w 0x1c243b280090eb6 0x400580050e6e 0x1d9420985de800f 0x1d6c00180270eae) (w 0x1c0a2871f0e12 0x54c001c007029e 0x214c2ef871e800f 0x442080050eca)) (q (w 0xc0ae875b000e 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h31 h55 h59 h60 h61 h80 h91 h95 h96 h123 h124 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u96 Z1210 96),(R u123 Z2206 123),Z3341⟩,⟨Z343,(R (R Z1499 u95 95) u125 125),Z2359,Z3733⟩,⟨Z648,(R u98 Z1839 98),Z2679,Z3915⟩,⟨Z970,Z2026,Z2947,Z4114⟩⟩,⟨⟨(R u65 Z129 65),Z1242,(R u60 Z2242 60),Z3495⟩,⟨(R u65 Z437 65),Z1535,(R u63 Z2394 63),Z3789⟩,⟨Z671,Z1892,(R (R Z2752 u119 119) u125 125),Z3945⟩,⟨Z1038,Z2054,Z3010,Z4138⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1322 82),(R Z2297 u61 61),Z3591⟩,⟨Z519,Z1751,(R (R Z2482 u111 111) u128 128),Z3835⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1936 98),Z2793,Z3972⟩,⟨(R u18 Z1083 18),Z2091,(R Z3199 u61 61),(R u18 Z1083 18)⟩⟩,⟨⟨Z314,Z1453,Z2332,Z3663⟩,⟨Z615,(R Z1794 u97 97),(R u123 Z2628 123),Z3882⟩,⟨(R u80 Z825 80),Z1988,Z2904,(R (R Z4046 u27 27) u91 91)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),(R u63 (R u60 Z3269 60) 63),(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1215,(R Z2218 u111 111),Z3424⟩,⟨Z347,Z1508,Z2364,Z3745⟩,⟨Z653,Z1854,(R (R Z2699 u114 114) u124 124),(R (R Z3923 u27 27) u91 91)⟩,⟨(R u18 Z985 18),Z2031,Z2958,Z4120⟩⟩,⟨⟨Z173,Z1268,Z2254,Z3524⟩,⟨(R u65 Z447 65),Z1545,(R u63 Z2401 63),Z3803⟩,⟨(R u80 Z713 80),(R Z1900 u97 97),Z2761,Z3952⟩,⟨Z1053,Z2060,(R u127 (R u123 Z3055 123) 127),Z4157⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),Z2307,Z3613⟩,⟨Z539,Z1765,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3858⟩,⟨(R u96 (R u80 Z809 80) 96),(R u98 Z1943 98),(R Z2802 u114 114),Z3978⟩,⟨(R u82 Z1103 82),Z2109,Z3222,(R u82 Z1103 82)⟩⟩,⟨⟨Z320,(R (R Z1470 u31 31) u61 61),Z2339,Z3683⟩,⟨Z621,(R u34 Z1800 34),(R u123 Z2635 123),Z3886⟩,⟨(R u82 Z910 82),(R Z2006 u111 111),(R (R Z2910 u119 119) u128 128),Z4054⟩,⟨Z1161,Z2166,Z3318,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 Z1222 96),(R u60 Z2229 60),Z3460⟩,⟨(R u80 Z388 80),Z1520,Z2374,Z3760⟩,⟨Z658,Z1872,(R (R Z2724 u55 55) u61 61),Z3931⟩,⟨(R u82 Z1008 82),Z2042,(R u60 Z2968 60),Z4127⟩⟩,⟨⟨Z194,Z1288,Z2267,Z3542⟩,⟨Z472,(R u96 (R u80 Z1649 80) 96),(R Z2457 u16 16),Z3816⟩,⟨(R Z746 u16 16),(R u34 Z1906 34),Z2773,Z3958⟩,⟨Z1064,Z2067,(R u60 Z3085 60),Z4162⟩⟩,⟨⟨Z262,(R u60 Z1410 60),(R (R Z2323 u111 111) u125 125),Z3635⟩,⟨Z551,Z1777,Z2597,Z3864⟩,⟨(R u80 Z814 80),Z1959,Z2875,Z4031⟩,⟨(R u82 Z1115 82),Z2117,(R (R Z3226 u125 125) u128 128),(R u82 Z1115 82)⟩⟩,⟨⟨Z332,Z1479,Z2344,Z3697⟩,⟨Z630,(R u34 Z1811 34),Z2647,(R (R Z3901 u27 27) u91 91)⟩,⟨Z936,Z2011,Z2932,Z4103⟩,⟨(R (R Z1179 u95 95) u119 119),Z2185,Z3325,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1227,Z2236,Z3465⟩,⟨(R u1 Z420 1),(R u96 Z1529 96),(R u63 Z2385 63),Z3764⟩,⟨Z664,Z1880,Z2745,Z3937⟩,⟨(R u82 Z1012 82),Z2046,(R Z2990 u50 50),Z4132⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1303 18),(R Z2274 u124 124),Z3582⟩,⟨Z512,(R u98 Z1736 98),(R Z2461 u16 16),Z3829⟩,⟨(R Z750 u31 31),(R u34 Z1917 34),Z2782,Z3965⟩,⟨(R Z1071 u81 81),Z2080,(R u60 (R Z3096 u59 59) 60),(R Z1071 u81 81)⟩⟩,⟨⟨Z302,(R u96 Z1437 96),(R (R Z2328 u111 111) u125 125),Z3642⟩,⟨Z565,Z1782,(R (R Z2616 u55 55) u59 59),Z3874⟩,⟨(R u96 (R u80 Z820 80) 96),(R Z1982 u55 55),(R Z2883 u55 55),(R (R Z4040 u27 27) u91 91)⟩,⟨Z1132,(R u34 Z2134 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z1132⟩⟩,⟨⟨Z336,(R (R Z1495 u95 95) u125 125),Z2354,Z3716⟩,⟨Z634,(R u98 Z1829 98),(R u60 Z2655 60),Z3909⟩,⟨Z962,Z2019,(R (R Z2938 u59 59) u61 61),Z4109⟩,⟨Z1185,(R Z2196 u59 59),Z3333,Z1185⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1212,(R u123 Z2210 123),Z3363⟩,⟨Z344,Z1500,Z2361,Z3735⟩,⟨Z650,(R u98 Z1840 98),Z2680,Z3917⟩,⟨(R u18 Z971 18),Z2027,(R u123 Z2952 123),Z4115⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1256 u17 17) u27 27),(R u60 Z2243 60),Z3496⟩,⟨(R u65 Z440 65),(R u96 Z1539 96),(R u63 Z2396 63),Z3793⟩,⟨(R Z692 u16 16),Z1893,Z2753,Z3949⟩,⟨Z1043,Z2056,(R (R Z3013 u114 114) u124 124),Z4140⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1323 82),(R Z2299 u61 61),Z3594⟩,⟨Z525,Z1754,Z2488,Z3837⟩,⟨(R u80 Z804 80),(R u98 Z1937 98),Z2794,Z3975⟩,⟨(R u18 Z1087 18),Z2096,(R Z3200 u61 61),(R u18 Z1087 18)⟩⟩,⟨⟨Z315,Z1455,Z2333,Z3670⟩,⟨Z618,(R Z1795 u97 97),(R u123 Z2629 123),Z3883⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1991,(R (R Z2906 u119 119) u128 128),(R (R Z4047 u27 27) u91 91)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2154 98),(R u63 (R u60 Z3270 60) 63),(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1216 96),Z2223,Z3434⟩,⟨Z348,Z1509,Z2365,Z3756⟩,⟨Z654,Z1860,Z2700,Z3928⟩,⟨(R u82 Z997 82),Z2039,(R Z2963 u125 125),Z4121⟩⟩,⟨⟨(R Z188 u66 66),Z1280,Z2256,Z3536⟩,⟨(R u65 Z449 65),Z1546,(R u63 Z2402 63),Z3805⟩,⟨Z722,(R Z1901 u97 97),Z2762,Z3955⟩,⟨Z1057,Z2063,(R u127 (R u123 Z3056 123) 127),Z4158⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1334 82),Z2309,Z3620⟩,⟨Z542,Z1766,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3859⟩,⟨(R u80 Z810 80),(R u98 Z1948 98),(R Z2804 u114 114),Z3980⟩,⟨(R u82 Z1107 82),(R Z2112 u97 97),Z3223,(R u82 Z1107 82)⟩⟩,⟨⟨Z323,(R (R Z1471 u31 31) u61 61),Z2341,Z3684⟩,⟨Z622,(R u34 Z1801 34),Z2636,Z3895⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2008 u111 111) u119 119),(R Z2911 u128 128),Z4055⟩,⟨Z1167,Z2170,Z3319,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u96 Z1223 96),Z2230,Z3462⟩,⟨(R u80 Z399 80),(R Z1526 u32 32),Z2375,Z3761⟩,⟨Z659,(R Z1874 u33 33),(R (R Z2726 u55 55) u61 61),Z3934⟩,⟨(R u82 Z1009 82),Z2043,(R u60 Z2969 60),Z4128⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1293 18),(R Z2270 u124 124),Z3543⟩,⟨Z489,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z2458 u16 16),Z3823⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 Z1910 34),(R Z2776 u50 50),Z3960⟩,⟨Z1065,Z2070,(R u60 (R Z3092 u59 59) 60),Z4164⟩⟩,⟨⟨(R Z296 u66 66),(R u60 Z1414 60),(R (R Z2325 u111 111) u125 125),Z3637⟩,⟨Z556,Z1778,Z2598,Z3866⟩,⟨(R u96 (R u80 Z815 80) 96),Z1965,Z2878,(R (R Z4034 u27 27) u91 91)⟩,⟨(R u82 Z1120 82),(R u34 Z2119 34),(R (R Z3227 u125 125) u128 128),(R u82 Z1120 82)⟩⟩,⟨⟨Z333,Z1481,Z2345,Z3703⟩,⟨Z631,(R u98 Z1826 98),(R u60 Z2652 60),Z3906⟩,⟨(R (R Z938 u17 17) u27 27),Z2013,(R (R Z2933 u59 59) u61 61),Z4104⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2191 u59 59),Z3327,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 Z1228 96),(R u60 Z2239 60),Z3467⟩,⟨(R u1 Z421 1),(R u96 Z1530 96),(R u63 Z2388 63),Z3765⟩,⟨Z665,Z1881,(R (R Z2747 u119 119) u125 125),Z3939⟩,⟨Z1023,Z2047,Z2997,Z4135⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1306 18),(R Z2275 u124 124),Z3586⟩,⟨Z513,(R u98 Z1739 98),(R u80 Z2474 80),Z3830⟩,⟨(R u80 Z751 80),(R u34 Z1922 34),Z2783,Z3969⟩,⟨(R Z1072 u81 81),Z2083,Z3177,(R Z1072 u81 81)⟩⟩,⟨⟨Z308,(R (R Z1444 u91 91) u124 124),Z2329,Z3644⟩,⟨Z568,Z1789,(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨(R u80 Z821 80),(R Z1983 u55 55),(R Z2884 u55 55),(R (R Z4041 u27 27) u91 91)⟩,⟨Z1135,Z2140,(R u63 (R u60 Z3265 60) 63),Z1135⟩⟩,⟨⟨Z340,(R (R Z1496 u95 95) u125 125),Z2356,Z3718⟩,⟨Z645,(R u98 Z1836 98),(R u60 Z2656 60),Z3912⟩,⟨(R (R Z964 u81 81) u91 91),Z2020,(R u123 Z2940 123),Z4110⟩,⟨Z1186,Z2198,Z3335,Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1213 96),(R u123 Z2212 123),Z3384⟩,⟨Z345,Z1506,Z2362,Z3738⟩,⟨Z651,Z1850,Z2692,Z3918⟩,⟨(R u18 Z974 18),Z2028,(R u123 Z2953 123),Z4118⟩⟩,⟨⟨Z139,(R (R Z1259 u17 17) u27 27),Z2250,Z3505⟩,⟨(R u65 Z443 65),(R u96 Z1541 96),(R u63 Z2398 63),Z3799⟩,⟨(R u80 Z700 80),Z1894,Z2755,Z3950⟩,⟨(R Z1044 u17 17),Z2057,(R (R Z3015 u114 114) u124 124),Z4154⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1325 82),(R Z2300 u61 61),Z3596⟩,⟨Z530,Z1763,Z2499,Z3848⟩,⟨(R u96 (R u80 Z806 80) 96),(R u98 Z1938 98),Z2799,Z3976⟩,⟨(R u18 Z1089 18),Z2097,(R Z3201 u61 61),(R u18 Z1089 18)⟩⟩,⟨⟨Z317,Z1464,Z2335,Z3675⟩,⟨Z619,(R Z1796 u97 97),Z2630,Z3884⟩,⟨(R u82 Z906 82),Z1997,(R (R Z2907 u119 119) u128 128),(R (R Z4049 u27 27) u91 91)⟩,⟨Z1156,(R u98 Z2157 98),(R u63 Z3272 63),Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1217 96),Z2224,Z3439⟩,⟨Z349,Z1510,Z2367,Z3758⟩,⟨Z656,Z1866,(R (R Z2721 u55 55) u61 61),Z3929⟩,⟨(R u82 Z998 82),Z2040,Z2965,Z4123⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1282 u81 81) u91 91),Z2258,Z3538⟩,⟨(R u65 Z450 65),Z1551,Z2435,Z3806⟩,⟨Z724,(R Z1903 u97 97),Z2767,Z3956⟩,⟨Z1058,Z2064,(R u127 (R u123 Z3061 123) 127),Z4159⟩⟩,⟨⟨Z249,Z1337,Z2311,Z3632⟩,⟨Z543,(R Z1768 u33 33),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3860⟩,⟨(R u96 (R u80 Z811 80) 96),(R u98 Z1950 98),(R Z2805 u114 114),(R (R Z4017 u27 27) u91 91)⟩,⟨(R u82 Z1109 82),(R Z2114 u97 97),(R (R Z3224 u125 125) u128 128),(R u82 Z1109 82)⟩⟩,⟨⟨Z330,(R (R Z1473 u31 31) u61 61),Z2342,Z3686⟩,⟨Z627,(R u34 Z1802 34),(R u123 Z2640 123),Z3896⟩,⟨Z917,(R (R Z2009 u111 111) u119 119),Z2912,Z4056⟩,⟨(R Z1176 u95 95),Z2174,Z3321,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1225 96),(R u60 Z2233 60),Z3463⟩,⟨Z402,(R u96 Z1527 96),Z2377,Z3762⟩,⟨Z660,(R Z1875 u33 33),Z2733,Z3935⟩,⟨(R u82 Z1010 82),Z2044,(R u60 Z2977 60),Z4129⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1297 18),(R Z2272 u124 124),Z3559⟩,⟨(R Z507 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2459 u16 16),Z3826⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 Z1911 34),(R Z2778 u50 50),Z3963⟩,⟨Z1069,Z2076,(R u60 (R Z3093 u59 59) 60),Z1069⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1415 u27 27) u32 32),(R (R Z2326 u111 111) u125 125),Z3639⟩,⟨(R Z562 u91 91),Z1779,Z2604,Z3868⟩,⟨(R u96 (R u80 Z817 80) 96),Z1971,(R Z2880 u55 55),(R (R Z4038 u27 27) u91 91)⟩,⟨(R u82 Z1121 82),(R u34 Z2122 34),(R Z3228 u125 125),(R u82 Z1121 82)⟩⟩,⟨⟨Z334,Z1490,Z2348,Z3706⟩,⟨Z632,(R u98 Z1827 98),Z2653,Z3907⟩,⟨Z949,Z2015,(R (R Z2934 u59 59) u61 61),Z4105⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2193 u59 59),Z3328,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1231,(R u60 Z2240 60),Z3488⟩,⟨(R u1 Z424 1),Z1532,(R u63 Z2390 63),Z3786⟩,⟨Z666,Z1886,(R (R Z2748 u119 119) u125 125),Z3940⟩,⟨Z1026,Z2051,Z2998,Z4136⟩⟩,⟨⟨Z218,(R u82 Z1316 82),Z2276,Z3587⟩,⟨Z516,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u80 Z2476 80),Z3831⟩,⟨(R u80 Z752 80),Z1929,Z2787,Z3970⟩,⟨(R Z1074 u81 81),(R Z2086 u33 33),Z3194,(R Z1074 u81 81)⟩⟩,⟨⟨Z309,Z1447,Z2330,Z3651⟩,⟨Z575,Z1790,(R (R Z2620 u55 55) u59 59),Z3880⟩,⟨(R u96 (R u80 Z822 80) 96),(R Z1984 u55 55),Z2898,(R (R Z4044 u27 27) u91 91)⟩,⟨Z1141,(R u98 Z2145 98),(R u63 Z3266 63),Z1141⟩⟩,⟨⟨Z341,(R (R Z1497 u95 95) u125 125),Z2357,Z3719⟩,⟨Z646,(R u98 Z1837 98),(R u60 Z2664 60),Z3913⟩,⟨(R (R Z965 u81 81) u91 91),Z2021,(R u123 Z2941 123),Z4111⟩,⟨Z1192,(R u123 Z2199 123),Z3337,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1214,(R u123 Z2216 123),Z3385⟩,⟨Z346,Z1507,Z2363,Z3739⟩,⟨Z652,Z1852,(R (R Z2697 u114 114) u124 124),Z3919⟩,⟨(R u18 Z981 18),Z2029,(R u123 Z2954 123),Z4119⟩⟩,⟨⟨Z158,Z1267,Z2253,Z3521⟩,⟨(R u65 Z446 65),(R u96 Z1542 96),(R u63 Z2399 63),Z3801⟩,⟨(R u80 Z701 80),Z1898,Z2756,Z3951⟩,⟨Z1051,Z2059,(R (R Z3017 u114 114) u124 124),Z4155⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1329 82),(R Z2302 u61 61),Z3603⟩,⟨(R Z536 u27 27),Z1764,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3854⟩,⟨(R u80 Z808 80),(R u98 Z1942 98),(R Z2800 u114 114),Z3977⟩,⟨(R u18 Z1094 18),Z2103,Z3220,(R u18 Z1094 18)⟩⟩,⟨⟨Z318,(R (R Z1469 u31 31) u61 61),Z2337,Z3680⟩,⟨Z620,Z1799,(R u123 Z2634 123),Z3885⟩,⟨(R u82 Z907 82),(R (R Z2005 u111 111) u119 119),(R (R Z2909 u119 119) u128 128),Z4053⟩,⟨Z1158,(R u98 Z2160 98),Z3317,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1218,Z2228,Z3451⟩,⟨Z352,Z1519,Z2369,Z3759⟩,⟨Z657,Z1867,(R (R Z2722 u55 55) u61 61),Z3930⟩,⟨(R u82 Z1000 82),Z2041,(R u60 Z2966 60),Z4124⟩⟩,⟨⟨(R Z193 u66 66),(R (R Z1285 u81 81) u91 91),Z2262,Z3540⟩,⟨(R u65 Z452 65),(R u96 (R u80 Z1646 80) 96),Z2436,Z3813⟩,⟨Z735,Z1905,Z2768,Z3957⟩,⟨Z1063,Z2065,(R (R u123 (R Z3068 u91 91) 123) u124 124),Z4161⟩⟩,⟨⟨Z261,Z1394,Z2320,Z3633⟩,⟨Z547,(R Z1769 u33 33),Z2594,Z3861⟩,⟨(R u96 (R u80 Z813 80) 96),Z1958,Z2859,Z4025⟩,⟨(R u82 Z1113 82),(R Z2115 u97 97),(R (R Z3225 u125 125) u128 128),(R u82 Z1113 82)⟩⟩,⟨⟨Z331,Z1478,Z2343,Z3688⟩,⟨Z628,(R u34 Z1810 34),(R Z2643 u119 119),Z3897⟩,⟨Z924,(R (R Z2010 u111 111) u119 119),Z2922,Z4062⟩,⟨(R (R Z1177 u95 95) u119 119),Z2179,Z3323,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z1226 96),(R u60 Z2235 60),Z3464⟩,⟨(R u1 Z417 1),(R u96 Z1528 96),Z2381,Z3763⟩,⟨Z663,(R Z1877 u33 33),Z2736,Z3936⟩,⟨(R u82 Z1011 82),Z2045,(R u60 Z2978 60),Z4130⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1299 18),(R Z2273 u124 124),Z3560⟩,⟨(R Z510 u66 66),(R u98 Z1735 98),(R Z2460 u16 16),Z3828⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 Z1916 34),Z2781,(R (R Z3964 u27 27) u91 91)⟩,⟨(R Z1070 u81 81),Z2077,(R u60 (R Z3094 u59 59) 60),(R Z1070 u81 81)⟩⟩,⟨⟨Z300,(R u96 Z1432 96),(R Z2327 u125 125),Z3641⟩,⟨(R Z564 u91 91),Z1781,(R (R Z2615 u55 55) u59 59),Z3873⟩,⟨(R u96 (R u80 Z819 80) 96),(R Z1979 u55 55),(R Z2881 u55 55),(R (R Z4039 u27 27) u91 91)⟩,⟨Z1129,(R u34 Z2125 34),(R u63 Z3235 63),Z1129⟩⟩,⟨⟨Z335,(R Z1494 u95 95),Z2349,Z3710⟩,⟨Z633,(R u98 Z1828 98),Z2654,Z3908⟩,⟨Z950,Z2016,(R (R Z2935 u59 59) u61 61),Z4108⟩,⟨Z1182,(R Z2195 u59 59),Z3331,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1235,Z2241,Z3489⟩,⟨(R u1 Z426 1),Z1533,(R u63 Z2392 63),Z3787⟩,⟨Z669,Z1887,(R (R Z2750 u119 119) u125 125),(R (R Z3944 u27 27) u91 91)⟩,⟨Z1032,Z2053,Z3001,Z4137⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1319 82),Z2283,Z3589⟩,⟨Z517,Z1746,(R u80 Z2479 80),Z3833⟩,⟨(R u80 Z755 80),(R u98 Z1932 98),Z2788,Z3971⟩,⟨(R u18 Z1077 18),(R Z2089 u33 33),(R Z3198 u61 61),(R u18 Z1077 18)⟩⟩,⟨⟨Z310,Z1452,Z2331,Z3661⟩,⟨(R Z590 u16 16),Z1791,(R u123 Z2622 123),Z3881⟩,⟨(R u96 (R u80 Z823 80) 96),Z1985,Z2901,(R (R Z4045 u27 27) u91 91)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),(R u63 Z3267 63),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z342,(R Z1498 u125 125),Z2358,Z3722⟩,⟨Z647,(R u98 Z1838 98),(R Z2670 u50 50),Z3914⟩,⟨(R (R Z967 u81 81) u91 91),Z2025,(R u123 Z2942 123),Z4113⟩,⟨Z1198,(R u123 Z2204 123),Z3339,Z1198⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
