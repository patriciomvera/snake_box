import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 119858981978166) (lf 141838208024582) (lf 141838208024582)) (lf 12684992683) (lf 1089988771796639890) (lf 134706483585203)) (node (lf 1187857) (lf 12685090997) (lf 136904298930329) (lf 1056831)) (node (lf 101715094462613) (lf 11658900734476825231388) (lf 1843297) (lf 3293509)) (node (lf 1368103) (lf 1679437) (lf 1630362445917470794) (lf 3424627))) (node (node (node (lf 13355901063) (lf 1753174) (lf 13355901063) (lf 13355901063)) (lf 11879702671) (lf 14832803989) (lf 13724936101522781667380)) (node (lf 3422740499) (lf 101717107859607) (lf 121510733373595) (lf 3416479)) (node (lf 10537361555) (lf 1745101) (lf 63229100089443) (lf 3539287)) (node (lf 127005338427527) (lf 15906480269) (lf 68727060930637) (lf 3416479))) (node (node (node (lf 13624254603) (lf 123159932829786) (lf 13624254603) (lf 13624254603)) (lf 1080961229026328744) (lf 118761685827734) (lf 13872528070710125199448)) (node (lf 29139004497941) (lf 136901614297257) (lf 68725987057749) (lf 3227941)) (node (lf 1286173) (lf 1646665) (lf 1612345298024710182) (lf 3539297)) (node (lf 12416589993) (lf 62128917192777) (lf 1974503) (lf 128652524994576))) (node (node (node (lf 112711552966797) (lf 138553901154406) (lf 112711552966797) (lf 112711552966797)) (lf 133602945163411) (lf 66526426767385) (lf 68727329366077)) (node (lf 14429659287) (lf 103916399648939) (lf 139103322218701) (lf 3408183)) (node (lf 1261718) (lf 15638012041) (lf 66528037642281) (lf 3441003)) (node (lf 96218878664843) (lf 63228026216531) (lf 13577380161131920359472) (lf 102265050841116)))) (node (node (node (node (lf 9799024774) (lf 131953610063926) (lf 9799024774) (lf 9799024774)) (lf 12684992653) (lf 7852433491) (lf 134156727763122)) (node (lf 44533509398543) (lf 16443220149) (lf 9150562459341049888920) (lf 8658067569)) (node (lf 972861642219094152) (lf 139100906021037) (lf 53332287299617) (lf 3408207)) (node (lf 30239724199943) (lf 6241787981) (lf 15906726115) (lf 3277173))) (node (node (node (lf 110511187370119) (lf 1917034) (lf 110511187370119) (lf 110511187370119)) (lf 11745419407) (lf 47834326425623) (lf 136905641320629)) (node (lf 5570453523) (lf 101167352135830) (lf 120960977617050) (lf 3547567)) (node (lf 102814874558611) (lf 6912811079) (lf 133606435250403) (lf 3440987)) (node (lf 1035927981128999046) (lf 1504253957957566478) (lf 139104396091627) (lf 3441023))) (node (node (node (lf 11476885643) (lf 133055537627226) (lf 11476885643) (lf 11476885643)) (lf 63225878454323) (lf 48934106603545) (lf 136905641238745)) (node (lf 954862087519248530) (lf 833265998702641304) (lf 105181121517887267174711324) (lf 3211559)) (node (lf 85837127663781805736280084) (lf 5973352521) (lf 15504007367) (lf 3309923)) (node (lf 15637881001) (lf 132505178579089) (lf 1892527) (lf 85772107743256))) (node (node (node (lf 1171471) (lf 133057014022256) (lf 1171471) (lf 1171471)) (lf 1089971177462849682) (lf 119311441764505) (lf 14020102025498824769596)) (node (lf 12282159251) (lf 103366643826858) (lf 139103053652125) (lf 3359035)) (node (lf 18143888220177) (lf 7181279307) (lf 136905372803303) (lf 3178861)) (node (lf 129205167022219) (lf 12470512451469814947858) (lf 16175145169) (lf 126454307012636)))) (node (node (node (node (lf 4764852231) (lf 119859250413626) (lf 4764852231) (lf 4764852231)) (lf 1433647) (lf 14564368595) (lf 68727597867123)) (node (lf 792713258540826760) (lf 31339772796951) (lf 51133398278171) (lf 8657969249)) (node (lf 32437539397651) (lf 851282596235411612) (lf 106390194929471083827036192) (lf 3539279)) (node (lf 10847144912192706764806) (lf 14832738507) (lf 15772442795) (lf 3375481))) (node (node (node (lf 900812294652502150) (lf 2064508) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688745) (lf 12617996332616565440534) (lf 139104933028021)) (node (lf 14161191059) (lf 66524279136309) (lf 1810525) (lf 3244315)) (node (lf 12550627475) (lf 56630687883271) (lf 1892455) (lf 3244381)) (node (lf 7046766631) (lf 6510223437) (lf 139104396091565) (lf 83572547584016))) (node (node (node (lf 15944059559947) (lf 128657893703776) (lf 15944059559947) (lf 15944059559947)) (lf 63225610002451) (lf 48934106505241) (lf 136905574121688)) (node (lf 47832447000599) (lf 33539064487963) (lf 123709890977949) (lf 3359023)) (node (lf 846763051944411276) (lf 14564270279) (lf 1044962122311188646) (lf 3424615)) (node (lf 58827026571307) (lf 132506252353681) (lf 62129722695761) (lf 119856968712216))) (node (node (node (lf 3154239495) (lf 138555109113976) (lf 3154239495) (lf 3154239495)) (lf 7852171315) (lf 136903762043081) (lf 139104127525053)) (node (lf 14429642887) (lf 1548349) (lf 9298167940976811278492) (lf 3522875)) (node (lf 1297054836503805968) (lf 7181262859) (lf 136905372803241) (lf 3375473)) (node (lf 1053944579064422538) (lf 118211795902611) (lf 1990771) (lf 138548935098396)))) (node (node (node (node (lf 10134610055) (lf 131953878499386) (lf 10134610055) (lf 10134610055)) (lf 11142112670088899641358) (lf 14832836821) (lf 68727329415221)) (node (lf 936845489248256136) (lf 11437260579666835849238) (lf 12765570287955624935450) (lf 3227907)) (node (lf 50031738724379) (lf 4228309039) (lf 15101296848) (lf 3408215)) (node (lf 127005875314855) (lf 15906513101) (lf 68727060930667) (lf 3187075))) (node (node (node (lf 2885902347) (lf 128657222615126) (lf 2885902347) (lf 2885902347)) (lf 132503030849709) (lf 118211661586583) (lf 1135041812513849524)) (node (lf 12013756563) (lf 66524279021593) (lf 53332555816989) (lf 3244321)) (node (lf 14698373275) (lf 127008023044231) (lf 56631493189671) (lf 3440993)) (node (lf 11879653543) (lf 6510223377) (lf 1080994218401956012) (lf 117657408552976))) (node (node (node (lf 112710479093899) (lf 128658296356966) (lf 112710479093899) (lf 112710479093899)) (lf 133602945179827) (lf 66526426865689) (lf 136904768684216)) (node (lf 100615582834835) (lf 11584834534455804051482) (lf 121510733389981) (lf 3506479)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 62129454243881) (lf 3309929)) (node (lf 58827026554891) (lf 50033618231379) (lf 13577380161132188991568) (lf 131951596797976))) (node (node (lf 11745239183) (lf 12416622771) (lf 123709622493337) (lf 139104060407996)) (node (lf 1253401) (lf 68723570860077) (lf 794719) (lf 3178821)) (node (lf 1417385) (lf 129207314768011) (lf 1117024664621220008) (lf 3506545)) (node (lf 7315267629) (lf 133605092909203) (lf 1666395641519816754) (lf 133052584837166))))) (node (node (node (node (node (lf 1138823) (lf 123157516910646) (lf 1138823) (lf 1138823)) (lf 15906218155) (lf 1089990970819895442) (lf 133605898215603)) (node (lf 44531361898509) (lf 12416622741) (lf 136903761928345) (lf 778303)) (node (lf 119307280507029) (lf 103916399665309) (lf 53332555800657) (lf 3342661)) (node (lf 30239724216359) (lf 5436448843) (lf 1630362445917470762) (lf 3473779))) (node (node (node (lf 13356032135) (lf 1785946) (lf 13356032135) (lf 13356032135)) (lf 96218744414351) (lf 1761367) (lf 13724936103172250435636)) (node (lf 5570224147) (lf 100617327796375) (lf 120410684874907) (lf 3449251)) (node (lf 10537361547) (lf 14228750536) (lf 194620672491619) (lf 3178841)) (node (lf 127005875298439) (lf 5436432399) (lf 68727060930605) (lf 3359103))) (node (node (node (lf 10403045515) (lf 126458467762266) (lf 10403045515) (lf 10403045515)) (lf 1466419) (lf 118211594469526) (lf 13872528070710125199416)) (node (lf 86321931657363) (lf 136901614297241) (lf 53332555767837) (lf 3260709)) (node (lf 33537319477275) (lf 5436416071) (lf 15638257891) (lf 3162467)) (node (lf 11879653513) (lf 62128917192721) (lf 1974447) (lf 131951059927056))) (node (node (node (lf 918820095555379338) (lf 131957099724906) (lf 918820095555379338) (lf 918820095555379338)) (lf 133603213598867) (lf 103972048137830297449857048) (lf 68727329235005)) (node (lf 100615582834823) (lf 103916399648923) (lf 123709890863261) (lf 3424567)) (node (lf 1261710) (lf 8560262142083443769480) (lf 13282160193960348811304) (lf 3457387)) (node (lf 102815948431499) (lf 50033618214931) (lf 16175177961) (lf 1277980)))) (node (node (node (node (lf 1105927) (lf 136351656640566) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 6241853525) (lf 1099011914909499570)) (node (lf 44533509529617) (lf 1499191) (lf 9150593986187708924056) (lf 8658067553)) (node (lf 972878684850667668) (lf 139100906021021) (lf 106390194929471084095537232) (lf 3440975)) (node (lf 56628540203047) (lf 7315529805) (lf 15906726091) (lf 3309941))) (node (node (node (lf 92919001391241) (lf 1966192) (lf 92919001391241) (lf 92919001391241)) (lf 792729753094504590) (lf 12617996333166656897094) (lf 139104664576213)) (node (lf 10134659219) (lf 101167352037526) (lf 120960977551514) (lf 3383707)) (node (lf 102814874558603) (lf 6912925767) (lf 15705358563) (lf 3473755)) (node (lf 1035927981531652230) (lf 1504253957957533710) (lf 139104127639757) (lf 3473791))) (node (node (node (lf 13624369291) (lf 136354072559706) (lf 13624369291) (lf 13624369291)) (lf 63225475784723) (lf 53332287348809) (lf 136905641238713)) (node (lf 1237015) (lf 1116994424628740264) (lf 123709890978005) (lf 3326247)) (node (lf 85837127663781805736280076) (lf 7047094345) (lf 15504007335) (lf 3342691)) (node (lf 15637749897) (lf 132506252353737) (lf 131957100691630) (lf 100065759117336))) (node (node (node (lf 1140973575) (lf 136355548954736) (lf 1140973575) (lf 1140973575)) (lf 1089973376486105234) (lf 123709622509769) (lf 14020102025498287898684)) (node (lf 14429642899) (lf 103366643826842) (lf 9298167940976811344076) (lf 3391803)) (node (lf 53328528777241) (lf 58829979623499) (lf 136904835915977) (lf 3244397)) (node (lf 837765199746654346) (lf 12470512453668838203410) (lf 16175145137) (lf 128653330300956)))) (node (node (node (node (lf 4765048839) (lf 123157785346106) (lf 4765048839) (lf 4765048839)) (lf 11142112670088899674150) (lf 14832804051) (lf 66528306159701)) (node (lf 936828446616682632) (lf 30239992635415) (lf 51133398212635) (lf 3162371)) (node (lf 50029725442067) (lf 1135011022027194524) (lf 123709890961617) (lf 3162451)) (node (lf 100617059377319) (lf 15906480331) (lf 15772246187) (lf 3408249))) (node (node (node (lf 1138699) (lf 119861129461846) (lf 1138699) (lf 1138699)) (lf 62125695688721) (lf 119311441748167) (lf 1135043461982863572)) (node (lf 10403111059) (lf 66524279136297) (lf 53332555817045) (lf 3522845)) (node (lf 14698111123) (lf 127008023060679) (lf 57731273482311) (lf 3318163)) (node (lf 3825606697) (lf 7583965261) (lf 132507057627309) (lf 85771570872336))) (node (node (node (lf 24740957921293) (lf 131956428636256) (lf 24740957921293) (lf 24740957921293)) (lf 11289668611578937106450) (lf 66526426882073) (lf 136905574121656)) (node (lf 47832446984211) (lf 33539064422427) (lf 139103053766869) (lf 3408175)) (node (lf 990878240020267148) (lf 15638012103) (lf 1908841) (lf 3457383)) (node (lf 58827831877675) (lf 1008921229187940496) (lf 62129722695729) (lf 123155503644696))) (node (node (lf 9731956875) (lf 4094107701) (lf 119311441666201) (lf 139104597410012)) (node (lf 14429905047) (lf 33539064504349) (lf 9298154428528259072156) (lf 3309885)) (node (lf 368681) (lf 12175328519691929477130) (lf 136904835670185) (lf 3408241)) (node (lf 1417261) (lf 133605361361107) (lf 64329148424243) (lf 1425454)))) (node (node (node (node (lf 11208351879) (lf 133053390143546) (lf 11208351879) (lf 11208351879)) (lf 11142112669538808283150) (lf 16443449557) (lf 68727597867093)) (node (lf 936845489248239752) (lf 11437260579116744491030) (lf 12765570287405265141786) (lf 3293443)) (node (lf 50031738707987) (lf 178126521466952) (lf 15101264080) (lf 3424599)) (node (lf 127004935774343) (lf 14027432077) (lf 62129722712141) (lf 3219847))) (node (node (node (lf 5033385995) (lf 131955757547606) (lf 5033385995) (lf 5033385995)) (lf 97318524493969) (lf 118761685926086) (lf 1135043461982617780)) (node (lf 14161240211) (lf 101717107974297) (lf 51133398294557) (lf 3293473)) (node (lf 120409073868947) (lf 126458200129735) (lf 1612345848116297798) (lf 3473761)) (node (lf 12416524455) (lf 7583965201) (lf 1135037413930401964) (lf 119856431841296))) (node (node (node (lf 95118293082253) (lf 131956831289446) (lf 95118293082253) (lf 95118293082253)) (lf 133603213615283) (lf 66526963769417) (lf 1121530463204868280)) (node (lf 118207768879251) (lf 11584834534455803985946) (lf 139103053766813) (lf 3522863)) (node (lf 990895282651824268) (lf 14027399305) (lf 66527500755017) (lf 3342697)) (node (lf 58827831861259) (lf 63227757764691) (lf 13577380161132188991536) (lf 133051108442136))) (node (node (lf 11745222795) (lf 12685058227) (lf 136903762026649) (lf 1139544861982818492)) (node (lf 48929945346069) (lf 68723570860061) (lf 6376087639) (lf 3195205)) (node (lf 1482921) (lf 128657491853515) (lf 1925227) (lf 3539313)) (node (lf 7315365933) (lf 133605361344659) (lf 1666395641519685682) (lf 102266795671606))))) (node (node (node (node (node (lf 1204359) (lf 126456051843126) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 1744981) (lf 134156727894226)) (node (lf 26940249612303) (lf 16443187381) (lf 9150593986187843240136) (lf 210015311609918)) (node (lf 119309428007049) (lf 139100906021045) (lf 53332555800609) (lf 3162443)) (node (lf 56628003282983) (lf 6241755211) (lf 1630362445917274154) (lf 3506547))) (node (node (node (lf 13745036271623) (lf 1835104) (lf 13745036271623) (lf 13745036271623)) (lf 11745452199) (lf 48934106587159) (lf 139104933028083)) (node (lf 3422773267) (lf 828762948696850582) (lf 120960977617098) (lf 3482023)) (node (lf 12550643867) (lf 1630279) (lf 194621209362531) (lf 3359067)) (node (lf 819750800968704134) (lf 5033746447) (lf 13429788191944845393964) (lf 3383707))) (node (node (node (lf 11476787339) (lf 128657491050586) (lf 11476787339) (lf 11476787339)) (lf 32439284441139) (lf 1777753) (lf 13872528070710125068344)) (node (lf 99516339658901) (lf 136901614280857) (lf 68725987057741) (lf 3309861)) (node (lf 51131384569883) (lf 5973286983) (lf 128108608643271) (lf 3228003)) (node (lf 15637815465) (lf 132506252353741) (lf 1925351) (lf 136349106503696))) (node (node (node (lf 918828891648401546) (lf 136355146301546) (lf 918828891648401546) (lf 918828891648401546)) (lf 837769598330101906) (lf 123709622509781) (lf 14020102025498824900700)) (node (lf 118207768879239) (lf 103916399583387) (lf 139103322218653) (lf 3473719)) (node (lf 1228942) (lf 1663051) (lf 13282196222757367775272) (lf 3506539)) (node (lf 129205167038635) (lf 63227757748243) (lf 16175177937) (lf 119857237147676)))) (node (node (node (node (lf 1543626759) (lf 1523770) (lf 1543626759) (lf 1543626759)) (lf 15906218125) (lf 7852466261) (lf 133605831098546)) (node (lf 82209907429036952849072136) (lf 34638441930803) (lf 1794139) (lf 8658034801)) (node (lf 972878684850667656) (lf 139100905971869) (lf 106390194929471084095537184) (lf 3457359)) (node (lf 56628003266567) (lf 7315628109) (lf 15906726059) (lf 3342709))) (node (node (node (lf 110511187435657) (lf 1982578) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 12617996333166656897046) (lf 139104664576181)) (node (lf 10403094675) (lf 100617260679318) (lf 990912328639266970) (lf 3522823)) (node (lf 120407060603019) (lf 5839052807) (lf 16242229475) (lf 3490139)) (node (lf 1384489) (lf 1504253957554880526) (lf 139104127639725) (lf 3506559))) (node (node (node (lf 13624500363) (lf 138553095848026) (lf 13624500363) (lf 13624500363)) (lf 32439284424723) (lf 66526963769431) (lf 136905641107641)) (node (lf 47830433718291) (lf 1116994424494424216) (lf 123709890977997) (lf 3309867)) (node (lf 121506572230805) (lf 7047159881) (lf 127008828350631) (lf 3359079)) (node (lf 1400875) (lf 123709085524113) (lf 1974385) (lf 1245208))) (node (node (node (lf 3154255887) (lf 138554572243056) (lf 3154255887) (lf 3154255887)) (lf 1482805) (lf 136904298930391) (lf 139104664527069)) (node (lf 118209782145171) (lf 103366643761306) (lf 8265136760400524181660) (lf 3473723)) (node (lf 53328528777233) (lf 7181393995) (lf 136904835915945) (lf 3342701)) (node (lf 1053937981860438154) (lf 120410953392339) (lf 132506789224625) (lf 131951865233436)))) (node (node (node (node (lf 79187223900077411688054791) (lf 126456320278586) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11142049619144025096206) (lf 16443416787) (lf 66528306159669)) (node (lf 7674638247921714299016) (lf 11437260579666835947558) (lf 12765570287955625001034) (lf 3187075)) (node (lf 32437539397643) (lf 4228341815) (lf 123709823844560) (lf 3342675)) (node (lf 96218610196615) (lf 13758980237) (lf 1062978719843958954) (lf 3424633))) (node (node (node (lf 1812062219) (lf 123159664394326) (lf 1812062219) (lf 1812062219)) (lf 62125695639569) (lf 119311441748119) (lf 1135043461982863540)) (node (lf 12013723795) (lf 66524279136281) (lf 53332555817037) (lf 3178785)) (node (lf 12550627467) (lf 118210990497927) (lf 57731273482279) (lf 3375457)) (node (lf 7046832169) (lf 6510223433) (lf 139104127393965) (lf 100065222246416))) (node (node (node (lf 95117487743115) (lf 136354475212896) (lf 95117487743115) (lf 95117487743115)) (lf 102816619602099) (lf 66526963769429) (lf 136905573990584)) (node (lf 47832446984199) (lf 32439015923739) (lf 121510733455517) (lf 3440943)) (node (lf 990895282651873428) (lf 13490512009) (lf 66528037642343) (lf 3506535)) (node (lf 32438747488267) (lf 1080978823225868432) (lf 70926084186193) (lf 126454038577176))) (node (node (lf 9731956871) (lf 7852204085) (lf 136903762043033) (lf 139104597409980)) (node (lf 118209782145159) (lf 68723570860085) (lf 6510338139) (lf 3350935)) (node (lf 434217) (lf 129207314784459) (lf 1080992019110232232) (lf 3457393)) (node (lf 7315234859) (lf 133605361377491) (lf 63228563054643) (lf 119858445107246)))) (node (node (node (node (lf 13355835527) (lf 136351925076026) (lf 13355835527) (lf 13355835527)) (lf 97318524477583) (lf 14564368533) (lf 68727597867061)) (node (lf 1204243) (lf 101717107957927) (lf 121510733439179) (lf 3326211)) (node (lf 50031738707979) (lf 1679561) (lf 123709823844560) (lf 3473751)) (node (lf 100617059360903) (lf 15906611405) (lf 62129722712109) (lf 3375485))) (node (node (node (lf 9597722763) (lf 136353804124246) (lf 9597722763) (lf 9597722763)) (lf 132503030833297) (lf 118761685926038) (lf 2039929)) (node (lf 14161436819) (lf 136901614297269) (lf 51133398229021) (lf 3178789)) (node (lf 120409073868939) (lf 117661167575174) (lf 1612345848116297766) (lf 3490145)) (node (lf 11342766217) (lf 62128917192781) (lf 1135039063399170220) (lf 123154966773776))) (node (node (node (lf 112710479126669) (lf 133056342933606) (lf 112710479126669) (lf 112710479126669)) (lf 102816619585683) (lf 53332287234073) (lf 2072701)) (node (lf 10268893319) (lf 11584825526706189451290) (lf 139103322218709) (lf 3162419)) (node (lf 10335993998) (lf 15638143177) (lf 66527500754985) (lf 3359083)) (node (lf 10994520702001000833034) (lf 63228026200147) (lf 13577312604388730732592) (lf 136349643374616))) (node (node (lf 11745222791) (lf 12148170901) (lf 136904298930377) (lf 1139544861982818492)) (node (lf 48930482233367) (lf 68723570810909) (lf 778331) (lf 3227973)) (node (lf 1482925) (lf 119860459298954) (lf 59930565173323) (lf 3359091)) (node (lf 90673421238059478307651596) (lf 1089990970954121427) (lf 1666395090623021106) (lf 1490998))))) (node (node (node (node (node (lf 1204363) (lf 128655075131446) (lf 1204363) (lf 1204363)) (lf 15906250925) (lf 6241820755) (lf 134156727894194)) (node (lf 44532435656719) (lf 12685058197) (lf 8265118743802991411352) (lf 8658067577)) (node (lf 828746454143238280) (lf 103916399599773) (lf 53332555735073) (lf 3359055)) (node (lf 56628540153895) (lf 7315497035) (lf 1630361895557480490) (lf 3539315))) (node (node (node (lf 84122371432583) (lf 1884262) (lf 84122371432583) (lf 84122371432583)) (lf 11745452175) (lf 48934106488855) (lf 136905641320661)) (node (lf 5570256915) (lf 101167352135846) (lf 990912328639266970) (lf 3514795)) (node (lf 14698127515) (lf 5839069255) (lf 194621209395299) (lf 3391835)) (node (lf 1035923583082487942) (lf 1504253957957566534) (lf 13429788193594314162220) (lf 3408255))) (node (node (node (lf 13624270987) (lf 131956025983066) (lf 13624270987) (lf 13624270987)) (lf 63225610018867) (lf 53332287348821) (lf 13872528070709319761976)) (node (lf 954862087250813074) (lf 136901614182553) (lf 68725987057693) (lf 3326245)) (node (lf 85837127537679366701088780) (lf 7047028807) (lf 15638257863) (lf 3260771)) (node (lf 12416524425) (lf 123709085556881) (lf 1925295) (lf 138548129792016))) (node (node (node (lf 918828892453707914) (lf 138554169589866) (lf 918828892453707914) (lf 918828892453707914)) (lf 1089973376620331187) (lf 136903762043093) (lf 14020102025498824900668)) (node (lf 118209782161559) (lf 102816351084699) (lf 139103053717661) (lf 3522871)) (node (lf 10335993998) (lf 6107537483) (lf 13282196226605859799080) (lf 3539307)) (node (lf 102816082649227) (lf 63228026183699) (lf 16175177905) (lf 123155772080156)))) (node (node (node (node (lf 2617368583) (lf 117660227125306) (lf 2617368583) (lf 2617368583)) (lf 8707709976289488486540) (lf 7852499029) (lf 2007157)) (node (lf 114908697059469) (lf 31339772796967) (lf 51133398278219) (lf 8658034785)) (node (lf 1269787) (lf 139100905906333) (lf 106390194929471084095471648) (lf 3490127)) (node (lf 10846928735012546469894) (lf 14027432139) (lf 130307900334251) (lf 3252619))) (node (node (node (lf 900812294115631238) (lf 2031736) (lf 900812294115631238) (lf 900812294115631238)) (lf 62125695688749) (lf 12617996333166656798742) (lf 139104933028053)) (node (lf 12013707411) (lf 1515577) (lf 120410617757850) (lf 3522833)) (node (lf 120409073885339) (lf 6912794631) (lf 16242262243) (lf 3539291)) (node (lf 3825541159) (lf 1712209) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 7453250302387237781643) (lf 126458870415456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225878470707) (lf 53332287348761) (lf 136904835801273)) (node (lf 47830433718279) (lf 1531963) (lf 139103322218715) (lf 3457325)) (node (lf 121508719730843) (lf 14027399367) (lf 15503777959) (lf 3408231)) (node (lf 32438747504683) (lf 132505178546321) (lf 70926084186217) (lf 117657945423896))) (node (node (node (lf 3154239499) (lf 136355683172466) (lf 3154239499) (lf 3154239499)) (lf 4094074931) (lf 123709622509721) (lf 139104664395965)) (node (lf 12282159239) (lf 102816283967642) (lf 9298167940976811344028) (lf 3506491)) (node (lf 53328528744465) (lf 6107521035) (lf 136905372803273) (lf 3285391)) (node (lf 1053944578930204810) (lf 133605092925651) (lf 1085497268139327664) (lf 136349911810076)))) (node (node (node (node (lf 9597689991) (lf 128655343566906) (lf 9597689991) (lf 9597689991)) (lf 11142112670088899674126) (lf 14295916693) (lf 68727329415253)) (node (lf 936845489248256140) (lf 11437260579666835947542) (lf 12765570287955625000986) (lf 3195139)) (node (lf 50029725442059) (lf 4228341807) (lf 15101296856) (lf 3359063)) (node (lf 100616656707719) (lf 14832771277) (lf 1941613) (lf 3449251))) (node (node (node (lf 5033287691) (lf 126458199326806) (lf 5033287691) (lf 5033287691)) (lf 97318524526737) (lf 119311441649815) (lf 1117027414004367540)) (node (lf 14161207443) (lf 66524279119897) (lf 68725987057755) (lf 3211553)) (node (lf 14698111115) (lf 127007083520135) (lf 57731273252903) (lf 3408225)) (node (lf 7046897705) (lf 7584096337) (lf 1135039063399416012) (lf 1179664))) (node (node (node (lf 112709673787531) (lf 138553498501216) (lf 112709673787531) (lf 112709673787531)) (lf 100617462112403) (lf 53332287332377) (lf 1121530463204868280)) (node (lf 10268893331) (lf 11584834534455804051498) (lf 139103053766861) (lf 3457327)) (node (lf 990895282651873420) (lf 14564335817) (lf 62129454243913) (lf 3211625)) (node (lf 58827831894059) (lf 1728595) (lf 62129722499121) (lf 128653061865496))) (node (node (lf 96216999387271) (lf 7852236853) (lf 136904298930389) (lf 139104597278908)) (node (lf 7896026202252887867526) (lf 33539064438813) (lf 6510338135) (lf 3547567)) (node (lf 160532187676712) (lf 120410282221707) (lf 1117020816129196200) (lf 3482023)) (node (lf 4094042157) (lf 120410953375891) (lf 1666395641519816786) (lf 126455514972206)))) (node (node (node (node (lf 11208417415) (lf 138550948364346) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 16443482325) (lf 13724918087124272185396)) (node (lf 1812127763) (lf 101717107957911) (lf 121510733439131) (lf 3350935)) (node (lf 10404224881745549475850) (lf 1745097) (lf 1859683) (lf 3490135)) (node (lf 127005875364007) (lf 14832738445) (lf 68726792478765) (lf 3391869))) (node (node (node (lf 10403029131) (lf 138552827412566) (lf 10403029131) (lf 10403029131)) (lf 132503030800529) (lf 972895731106496662) (lf 66528306077785)) (node (lf 15944596496403) (lf 101717107875993) (lf 68725718605853) (lf 3195173)) (node (lf 8043618171440365453450) (lf 126457260597382) (lf 1612345848116068390) (lf 3514795)) (node (lf 15637749927) (lf 53331750395921) (lf 1974507) (lf 126453501706256))) (node (node (node (lf 112711552868493) (lf 136354877866086) (lf 112711552868493) (lf 112711552868493)) (lf 133603213631667) (lf 66526963769369) (lf 68727329366109)) (node (lf 12282175639) (lf 11584834533905444192282) (lf 123709890928797) (lf 3359031)) (node (lf 10335993998) (lf 14564270217) (lf 66528037642313) (lf 3391851)) (node (lf 102816082665643) (lf 63227623530515) (lf 13577380161132188794928) (lf 138548666662936))) (node (node (lf 783705509597364358) (lf 16443154611) (lf 123709622395033) (lf 1056863)) (node (lf 48929945346057) (lf 68723570745373) (lf 778327) (lf 3260741)) (node (lf 12081004712) (lf 128656552321162) (lf 59930564976683) (lf 3391859)) (node (lf 11879686315) (lf 981902380739747986) (lf 134706483716307) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fca439c3f50875 0xe9a43ac7b70466 0xc8a43bc3b709f2 0xc9421d487986ae) (w 0x21f643a85e090f7 0x1b5243fc7a50e99 0x117c3ea48818f2e 0x214c22f87d89107)) (q (w 0x220c427488590d6 0x1e5c3ca488390be 0x22262398322910f 0x1ce2445c7a50da1) (w 0x14443ca888d8f2e 0x1902447c6450f2b 0x1e8c34248918aaa 0x1e9439a48938d56))) (q (q (w 0x225e3d287a2912b 0x144444cc6850e6a 0x1ba63d286e89137 0x150444ec6a50ea5) (w 0x225e44b8790913f 0xabc15448a18d0a 0x22961c788789147 0x1e8c453c7a50ee1)) (q (w 0x1bf43c7876a9153 0x84a455c31b0b4a 0x222c3b848ad8316 0x211c25c87ec9117) (w 0x22c63d68684915f 0x22ce34286a90f5d 0x110245ac3170fe5 0x155443e40e581ca)))) (q (q (q (w 0x22de0eb821690fb 0x1b7245cc2630011 0x3cc0b346dd8f32 0x22f6142863a9177) (w 0x1a1c30e82f50ccd 0x8c42b085da917f 0xd3c1ab84409183 0x1764453874c9187)) (q (w 0x1a1c2cc85550a7e 0x231e2a78440918b 0x19d2464c27904c9 0x20c2465c2010406) (w 0x23364118825099e 0x145c28c84111149 0x1822467c4ab0952 0x11fc28d48d18c4a))) (q (q (w 0x20c4185880c91a7 0x1e7c3d0873691ab 0x23662b7865091af 0x58246dc0e102c9) (w 0x38408448dd81c2 0x1ec00448df88de 0x238e355879c91c3 0x1c32472c73f0e79)) (q (w 0xf2c28d48e78eee 0x1c3e39f870e91d3 0x1a8c37146d98db2 0x23b63d2872491d7) (w 0x1a9c37748ef8e6a 0x1bbe3d086ea8d4f 0x22353c6a70e59 0x1e72478c1290256))))) (q (q (q (q (w 0x48c00448f391da 0xc6c34f870291eb 0x1ea434248f78d8e 0x22ce45986e68f53) (w 0x23e627084dd0645 0x1b5a444c4691111 0x4dc00448fb8d4a 0x1b7a47fc13311fb)) (q (w 0x1e5c38d49018f4a 0x1c5e3d287169207 0x1aa43bd49058f22 0x1ddc3d5477b8bc2) (w 0x86436bc6850dae 0x242635486da920f 0x1c2a485c7210432 0x243e217890d9206))) (q (q (w 0x135c19149118756 0x245638b87349227 0xc6a48bc7a10f3d 0x1a7c36349198df2) (w 0x1ec0b1469f82ee 0x4d448dc7f30d8f 0x1ff40048319123b 0x35c0b0491f901a)) (q (w 0x247c491c1311243 0x189432a491f901a 0x249e4918008924b 0x59a494c04505dd) (w 0x79c004492b8272 0x24be1fb843c925b 0x4d4498c1310011 0x24d603d81669267)))) (q (q (q (w 0xc643f94937826a 0x24ee31286069273 0x5840b180eb11c1 0x24fe0998160927b) (w 0x1cd44a0c7a50e0d 0x25161e588f89287 0x1c644a3c7a10e4d 0x20ba4a5c4971293)) (q (w 0xf1428a494d8d0e 0x18bc2b788f90646 0x14fa4a7c6550cb2 0x189432849518ea2) (w 0x2556346882e92a7 0x20ba351c6a312a1 0x1b8a4a8c8250d1e 0x1b8e14c82191102))) (q (q (w 0x210a440c7970e15 0x20b24abc85d07c2 0x256e411895987c2 0x3224aec5550a7d) (w 0x5360568421029a 0x5624afc52110a1 0x10f24b0c4e9061e 0x1cfc3d643f187e2)) (q (w 0x258e12e82a88f5b 0x21023bac6a50ee9 0x25963f38857097e 0x1e024b3c7a50eb9) (w 0x1e943be49698f2e 0x20040c588428f4b 0x25b64b3879c92d7 0x1b824b7c7a50ee1)))))) (q (q (q (q (q (w 0x1df24b8c77f0f42 0xbec2fc866911c6 0x191a471c67f049e 0x3ac00449738f22) (w 0xa04175497581e2 0x245c3c9497784f2 0x25e63cc86928f27 0x25ee0bb80010d7a)) (q (w 0x1dfa4bec1d103b2 0x25c414b497f8f42 0x86a4b8c6830bf2 0x1e843a7498183ae) (w 0xd7c017474f8efe 0x260e12182a4805f 0x1a4e34a86930001 0x1a5607780e90011))) (q (q (w 0x224c2c6110bf5 0x1e8436949878266 0x262e09c84a89313 0x1502354c6a90de1) (w 0x1a9437246f18316 0x263644582188d4b 0x1c1a4c7c5550c8d 0x183c3394707914e)) (q (w 0x26460228162914f 0x1294489c4d31225 0x265605b81609327 0x1dfa4cbc41b0c6d) (w 0x165c453477f9312 0x127c17648a78bee 0x266609d84a89313 0x1bb43b1c7770ec5)))) (q (q (q (w 0x19ca4cdc5870ddb 0x1d4a4cec6790512 0xa2431b46a58d4a 0x16123a9c6790ce6) (w 0x1e843af499f83ae 0x160a4d0c6e10ebf 0x19e2376c2db0dda 0x1e5c3b049a38b2e)) (q (w 0x17dc2c087818f02 0x269e35482d6934b 0xa52445c88b042d 0x107c33c49a98316) (w 0x1c4e3cc87129357 0x1e6438249ad8df2 0x26be2cc866a8e0b 0x129425580bb11f9))) (q (q (w 0x26ce2a986509363 0x21f643e85e1105e 0x20ba4dac5991061 0x13fc41049b7856a) (w 0x26ee1a8833e9373 0x23fc0b049bd887a 0x26e427e882301e6 0x27062518166937f)) (q (w 0x270e00d801f02c9 0x177a4e2c3f5095d 0x270c4df49c78b32 0x1e5e3cb8750937f) (w 0x1f8a4e1c4cd0645 0x1240b149c985f6 0x7c01184429397 0x273e20c8322939b))))) (q (q (q (q (w 0x12ba4e8c5210a81 0x13f441189cd11fe 0x13f441149d39372 0x274c4dc83ed13ab) (w 0x24f647f893c93af 0xad443a806d0dc5 0x1f34417882b0f6e 0x32c32b83cb079a)) (q (w 0x18e4064836311be 0x6ec0df81bd0882 0x6ac0d2833302f6 0xc8c235893d0fe6) (w 0x26c426684d1099e 0x26fc3fe81810d06 0x208c1fa83f713ae 0x3264dc89d309fa))) (q (q (w 0x184417886771061 0x1bac32282d90c1e 0x1b8435586a10f22 0x203412782950dbe) (w 0x1334255810f0272 0x1f344178323056a 0x1114237846d08d6 0x1ff40c086830cfe)) (q (w 0xfd441689d7137e 0x26e44e984fd1046 0x32400f80230882 0x13e441240c99372) (w 0x20ba064c0c9037b 0xd8e30786110ca2 0x23343db83bb1189 0x1044178515012a)))) (q (q (q (w 0xdfc4158659104a 0x6ec27c84fd1052 0xd4c10f85c70b86 0xc741a8834f06aa) (w 0x209c19f81ab0352 0x3244df81810a9e 0x10f20d5c023064a 0xfdc4de465786a2)) (q (w 0x1a8601180470012 0xc8c36fc3910951 0x1a84199843d08ca 0x208c4ba813307ee) (w 0x2427c84fd104a 0x26e401181ab008e 0x3ac22141ab8192 0x27540d589b907ee))) (q (q (w 0x127446746a18012 0x2094411846b0876 0x12c0d584f909fa 0x1b8e4dc80c90d42) (w 0xc8c1f684650875 0x26e427e882306ee 0x13e441286e30356 0x27320d5c0c90d42)) (q (w 0x6c06489b91382 0x13f441181ab003e 0x6ae20d83228193 0x2752350c4431041) (w 0x11ac19146e386ea 0x208421e88df88ca 0x13e427f84a3104a 0x128e371804b06fa))))))) (q (q (q (q (q (q (w 0x1ff2371c2050621 0x24f615782b50556 0xe4427c85191049 0x128c025837f071e) (w 0x11f419144a382ce 0x270612182ac937f 0x20c24e9c1790599 0x275e30786110ce6)) (q (w 0x1274452c8a50a31 0x209422184410822 0x208427e882309f2 0x1b7c46f49d989fe) (w 0x23fc00483f7087a 0x128c02389d9003a 0x13f441184f9104a 0x1102251c4ff1042))) (q (q (w 0x75c40649d991be 0x16542e2852c93b7 0x7340eb882913bb 0x1e444eb864493bf) (w 0x277c10b86d10d56 0x24f440687f310ea 0x12ac4d8813900fa 0x128c06486830cfe)) (q (w 0xf1c4158069105a 0x59428c83c50732 0x11bc3e6844507ea 0x2764220846d105e) (w 0x27540de89b90886 0x275e2098322927b 0x209441184cd13b1 0x26e449e84f909fa)))) (q (q (q (w 0x19641428638927b 0x11400449d98ca2 0xbac176801d017a 0x203409c84af02ce) (w 0x26e24efc2f105f6 0x10f44dc49e187ea 0x224f1c93d06a2 0x93c1fb880d1252)) (q (w 0x90c15687fd1042 0x1e74355877d0bf6 0x741b1866909fe 0x127c4f08167105a) (w 0xd4c4ef89e307ae 0x13343f1832306a2 0x12c446684d10996 0x24f425180c90cfe))) (q (q (w 0x26e24efc8230a02 0x277c28a84a50866 0x277e411893d0946 0x270a4f0c4a30949) (w 0x13f44ef49e38996 0x2796175880c93bf 0x21f24f3c4530c89 0x1bb243ec8750cfe)) (q (w 0x154c1b146ed8d06 0x1d343be853b0bee 0x8b42ef87710d56 0x166437681cd0456) (w 0x1484064867f05f6 0x814100822a8ddb 0x19cc33c82890622 0x20a42e586ed1062))))) (q (q (q (q (w 0x209c3f1880d0192 0x1dc443e46ed9056 0x19e436886390d56 0x1b40be8201042e) (w 0x1fcc43a81cd03d6 0x20ac37685c70b2a 0xe641e383c50f6e 0xfb4416852d0646)) (q (w 0x27841eb83f50866 0x49c00e8339104e 0x43c09b88ff0272 0xebc19284a30d06) (w 0x208c49e89df069e 0x12ac27f882109fa 0x7ae25184fd1046 0xe5c19184cb13a9))) (q (q (w 0x24f44ef834f03d6 0x90c17741eb837a 0x32c4718971101a 0x263443e443383d6) (w 0x147c2a888270316 0x18cc43a82b50866 0x27641b1882b105e 0x146c1d783590796)) (q (w 0x1fcc41680c90d06 0x18ce29088288947 0x11425146d1904e 0x58c034807300f6) (w 0x2334258843907ea 0x1f8c2678501091a 0x237c265832309a2 0x3cc3fe81bd099a)))) (q (q (q (w 0x3843e68975026e 0x18cc21944a383d6 0xad4257804d06f2 0x20b41b189d9105e) (w 0x140424688cd0962 0x13443f184cf0996 0x5e41644433826e 0x18ec17686590626)) (q (w 0x1834302827f04ca 0x271402683790a56 0xd4c19988270866 0x4dc3e684a30876) (w 0x25d407580e10ffa 0x133419188df01e6 0x7ac26884cb099e 0x12c4ba4433837a))) (q (q (w 0x7ac1fa84a50952 0x25d40f544a38866 0x4dc21984a88c67 0x25bc2ef46338c66) (w 0x19fc1b185990bee 0x18c40e082c886c7 0x165c41786730cb2 0x19fc2f085df0aaa)) (q (w 0x229c2c0467f845a 0x1aac3ae877d0ddb 0xd8c418867f0ee2 0x3242e5822b045a) (w 0x209c290882b075e 0xd641e585511052 0x3cc07085150192 0x11c1bc83230a5e)))))) (q (q (q (q (q (w 0x12ac1b28377009a 0x20b421981bd026e 0x10d421c83d70946 0x25d431983ed03d6) (w 0x1a9414c40c983d6 0x7ae3078650837b 0x9e416443638aa6 0x19540e485748867)) (q (w 0x3244ea44398ca2 0x128e3b185848193 0x1b6a064c0c91371 0x6ec0d346338ef6) (w 0xab4352c2a90cff 0x3a40b080b90db7 0x1aac3ce866a8e9b 0x44bc86f88d57))) (q (q (w 0x171c29546f98636 0x25ea3bdc5c90ebb 0x18ea3bec245049a 0x229e337887d8512) (w 0x58a471c3cb0645 0x97c156493d80e6 0x146c1cb851692e3 0xc74190848912f3)) (q (w 0x58c0598164931b 0x275612f82ee9373 0x145a47bc8f702ed 0x19e24efc51906ae) (w 0x106c33949e185e2 0xf142f2832313d3 0x27b6312867293d7 0xcf24f7c68b1061)))) (q (q (q (w 0xc8427849f186a2 0xf0c28844ef89de 0x1de639f877889e3 0x3924f9c3f50879) (w 0x107c30240e59112 0x27de267867693eb 0x27e62b984710ca1 0x27ee32881c90ca9)) (q (w 0x2232bc6570885 0x12ba4fec0ed01ea 0x97c30646df8dbe 0x280612b82a893ff) (w 0x1912501c3c70a31 0x184444bc685112e 0x281e44c850c940b 0x1254504c9470f4d))) (q (q (w 0x1a2c25b8a0b8d0a 0xdbc37c4a0d89ea 0x11b421e436786ce 0x1294025837e941f) (w 0x82c0bf4a118952 0x9fc30086369427 0x285e09c82ea942b 0x28662c382d50bf9)) (q (w 0x1aae24a86ab0e49 0x1442392c5990b01 0x1be250dc42f122a 0x63a50ec3e307b2) (w 0x11e4191418f8ab2 0x11dc4df455988fe 0x238e1e288e2937f 0x287e13f828905d1))))) (q (q (q (q (w 0x155422f87950c8d 0x25c00b80308f2b 0x23bc2864a218136 0x1cfc3c248ef892e) (w 0x1cf2511c72d0bee 0x97c303473d8ef2 0x155c1e085d88ef3 0x289e0938162944b)) (q (w 0xa5a514c3b70a1d 0x28ae12188b39166 0x1a12516c07302b9 0x1c343bb87ab8f56) (w 0x1c6c446850c8e1b 0x22361db85d88e37 0x1442517c1e913a9 0x6e40d34a31876a))) (q (q (w 0x1a143d6871e9467 0x28d63d386848f5b 0x281a51bc4c7140d 0x1e843d34a39896e) (w 0x28ee342879f8f3e 0x1c0c18d4a3d8cca 0x28fe11f817e8e07 0x142a520c79d0ccd)) (q (w 0x1c7a3d1c7a3112a 0x1e7c335471f8e7e 0x7a445c479f8d0a 0xb7c35487ae912b) (w 0xcfc21d4a438d0a 0x1b9e37b86e6948b 0x22ca523c04702c5 0x10f2524c0d1056a)))) (q (q (q (w 0xb62525c43b0042 0x292c5224a4d85f6 0x293e1608658948b 0x1452528c46d0871) (w 0x22844484a5388da 0x295600f81a69143 0x295252bc2a70552 0x295615382a902f6)) (q (w 0x10aa52cc4150871 0xe6428a4a5b8656 0xe6428c4a5d873a 0x22a6454868494bf) (w 0xaa2530c5550a75 0x9643034a63816e 0x1bf418d4a658c52 0x1bac3d08a348dfb))) (q (q (w 0xbaa533c2db0dd7 0xb841324a698512 0x29b62b4865094d7 0x2912537c4150ca1) (w 0x19341544a7188da 0x29d6065816494e7 0x146a53bc10f0931 0x29d42174a79888a)) (q (w 0xdd426684a494f7 0x6fe0df857494fb 0x29fe21c860f0cd1 0x142a540c3af0a39) (w 0x39c2454915922a 0xc6a541c43b0886 0x9fc31d47018e02 0x22aa542c6050c1a)))))))) (q (q (q (q (q (q (q (w 0x6c42b348ab83f2 0x1a120d8c53b0a82 0xf641b347a38f46 0x26b418d43e387c6) (w 0x2a1e23d8654935b 0x12ba396c73f0e59 0x134c339473f827a 0x2a2e2328a449513)) (q (w 0x1d42375c6eb05b1 0x137433947519102 0x143a546c62b1103 0x282424b48999132) (w 0x106428d4a098d0a 0x23e43394a8f8a32 0x2a4e19583a69523 0x58254ac32b10ed))) (q (q (w 0x1c9c24b8a97821e 0x1c9e34287a70f42 0x5843d0c04302c9 0x2a6603f81668f4f) (w 0x229a54dc3250755 0x1a3444848a7883e 0x18603089609123 0x13c2460c68d1181)) (q (w 0x13dc50d44f18d22 0x144e28989ea92c3 0x23ba4f5c4f51471 0x1a3c3ca48ef89ea) (w 0x1a6e34d80008f2b 0x234ec69d0001 0x1a6400046978d2e 0x5635680148003)))) (q (q (q (w 0x5da34cc6bd02ed 0x1b040bb46ad8d7e 0x1afe36181768d7b 0x7f20bbc6c502ed) (w 0x1bec18d41fd8d9e 0xc6e37f831a8d83 0x7f2342c7af0d09 0x1bdc35741fd8eee)) (q (w 0x1ace37b86b28d5f 0x1d0a00ac6f70029 0x1e6c34b46c38f32 0x1ab63cd86ac8d2f) (w 0x1d12360c79b0d81 0x1e3c00046c58f1e 0x1af63c786bc8003 0x1d1a367c78f0df9))) (q (q (w 0x1dbc35f46f78ede 0xc6e3b7831a8d7f 0x1a6a35dc7330d75 0x1ccc380469b8e66) (w 0x1b2e37a86ca8df7 0x285234ec6f50d39 0xf2c28946f5882a 0x1bf634589ea8a27)) (q (w 0x2a4a37fc20102fd 0x251c384470186da 0x1d0e08c8a4c8e67 0x181a3a2c29f1191) (w 0x6c1564747817a 0x18143a383fe8edf 0x1dde25885188e8f 0x28d23c7c36d0935))))) (q (q (q (q (w 0xdb45054799928e 0x1ebe1a488f68f37 0x156e2ad855d11ed 0x28ca4f5c01901ed) (w 0x282e15482a701de 0x1b6a50ac04903d9 0x7b250dc005016e 0xbbc519c2eb0402)) (q (w 0x293600380bb1473 0x1612549c8a90bbd 0xddc2554a9d85a6 0xeb2550c139153f) (w 0x104c4fa4aa3921a 0x181c20a860c93eb 0x2a964a4849a882b 0x2a9e034810f02c5))) (q (q (w 0x16e2554c5490875 0x2ab633b8aab8416 0x49417548819102 0x23ce4798498955f) (w 0xbec25f81190cd6 0x2ace3138a6c9563 0x2ad619683270df1 0x176255bc1a30011)) (q (w 0x2dc1ff4ab99152 0x2af628f860c9577 0x55c0558287018d 0xea2055c16102a6) (w 0x138c50142878e1a 0x2afe02281ec8e1b 0x90c560c3d70c11 0x297e52f89ec9587)))) (q (q (q (w 0x2af2562c005027d 0x1e7a55ec24307ae 0x1e6424c479f8b32 0x98407482a8958f) (w 0x2ac61b68ab09593 0x22549c5991525 0xf5c2544acb8672 0x28cc4ea4acd821e)) (q (w 0xe3c2524a3384be 0x2b3e2668a5307ea 0x110a568c3f90885 0x2b560788ad38672) (w 0x1c2a56bc4771565 0xeaa56cc5f712d2 0x1252035c06b065e 0x1cb424b4adb8e66))) (q (q (w 0xdb43554add8f0a 0x1cb43aa46ab8b32 0xdb4195853b092a 0x1d0c2f984968eab) (w 0x34421647438cd2 0x2b86193836695bf 0x1bec3ac4ae3865a 0x2b9e34e875a95cb)) (q (w 0x10ac2c087630e39 0xf841b6832b0a42 0x2bae1ea851495d3 0x12aa576c07502c9) (w 0x2cc0044aef8272 0x168c2d088f695e3 0x2bce2cc85d88b47 0x19ca57ac5e914dd)))))) (q (q (q (q (q (w 0x2bde3178aad955a 0x10f257cc62f0ce5 0x4643a14afb87ae 0x2f450d4743897e) (w 0x43c12182ea9437 0x2bfe4b4872895fb 0x110a511ca230929 0x26b41f44b01803a)) (q (w 0x26b61db87a287d3 0x10f20dbc1b70ac5 0x13a41914b0381c2 0x1a40af4b0589ce) (w 0xf5c24a4b07821e 0x1db634f876c9613 0x5fa4f4c41913d1 0x1d4a585c23f047a))) (q (q (w 0x6cc3214b0d93d2 0x1992587c5610bc2 0x2dc2014b118b32 0x1102589c4410876) (w 0x2c5e1928b1581c2 0xcb4217800d0759 0x191c13a86209633 0x18ac1f7860484eb)) (q (w 0x9d613a86409637 0xe9a58ec62d0c0d 0x1a7258fc389070a 0xeac1d38037001a) (w 0x10bc05183ea9643 0x2c8438a4b238856 0x10ac21780a307d6 0x19040db864487d7)))) (q (q (q (w 0x1b3c39884c8836f 0xe9c01b83728993 0x3d456943738756 0x1cc61fb80088e2b) (w 0x17642f0838d1155 0xc942204ad38aaa 0xe341c28580964b 0x1d6e34f875a871b)) (q (w 0x2c42593c3330875 0x68c1564b118c22 0x2cae09c81609653 0x22596c3790955) (w 0xc240f64b2f8032 0x19bc1754b3185de 0x22f452a4b338c12 0xce42204a558c76))) (q (q (w 0x2cde13d8268966b 0x2cee1778b3985da 0xa5a59ec2e30cf1 0x22e41774b3f8486) (w 0x2d0e09582ec9683 0x2d1625580bb0801 0xc84266837514fa 0x2d2605c82a8968f)) (q (w 0x146a5a5c8e30a31 0x2f45264b4d86ba 0x17625a7c401149b 0xece1d98b518b42) (w 0x2d4e5a584650a2d 0x2d5618f834f1625 0x2d5e18f83331625 0x90c5acc3d70bf5))))) (q (q (q (q (w 0x2d761bf84aa96b7 0x284420080070176 0x2d8612f82a696bf 0xc8a5b1c30902fd) (w 0x2cd226ac4d909aa 0x1c1448c44d981e2 0xcd4220437386e6 0x2d9657285648e0b)) (q (w 0x19aa5b3c12702c1 0x131c17d850f11ae 0x2da62d7867291af 0x12ac1eb83650dd9) (w 0x9e413546ed8952 0x68c5b5c2ad0556 0x111432a4b6d81de 0x11040348a9a96df))) (q (q (w 0x119c1914a9b82ce 0x3d459a4b7188e2 0x1304223850a96e7 0x120c23d832296eb) (w 0x2dde20f89d888f7 0x21e620c839710f1 0x2de618f856f13b1 0x5fa5a2cb450949)) (q (w 0xa840d24b7b8502 0x11042a8801f0376 0x260e1578982834b 0x2df631882bd0ca5) (w 0x2dfe19981a50cb1 0x2e062d683090cf1 0x2e0e31883050ced 0xba417680b904d1)))) (q (q (q (w 0xc7c1ac89d8970b 0x2e262678516970f 0x2e2e3d489690bed 0x22945a24b8d8a42) (w 0x2d1612e82ac914b 0xc3c33c4b8f81da 0xb040bf4b918b5a 0x2e562b68a4e9727)) (q (w 0x18e25cbc1c10cb1 0x296a5ccc57502f6 0x1eb63d68a5b87c2 0xba2539ca730c0d) (w 0x17ba5cdc25f03ca 0x16ce2d98b9d847a 0x12925cfc20b0ced 0x27b25d0c39d0726))) (q (q (w 0x23943b24ba389ae 0xfd45d08b70974b 0x2ea61cb8322974f 0x2bca5d5c25f05d5) (w 0x96c3044af3876e 0x2e9c5d14bad8c52 0xc2c2764ba396e2 0x2e9e31289ed0cea)) (q (w 0x27b25d7c5b10ce9 0x244c5d8c3230b5e 0x97c52b4bb387e6 0x2ed61a7851a94af) (w 0x1d0a5dbc4b10a2d 0x7142ba474385f6 0xc7c3178438838b 0x15c42b481a69773))))))) (q (q (q (q (q (q (w 0x2b7e2278ade9777 0x194257bcaf70645 0x2efe3368bbd86b2 0x2be64898af90645) (w 0x12aa5e0c60f0cb5 0x184433444d589aa 0x2f1618f84ec9787 0x61e2ae81870a79)) (q (w 0x187a5e3c5f3052d 0x10f25e4c6fb0f16 0x18125e5c3f901da 0xfe421e4bcd8c4e) (w 0xc741908484979f 0x2f4613d8264890b 0x19425e9c26305dd 0x1bec3c54bd58ad6))) (q (q (w 0x2f66208840297af 0x1d4a5edc71f0f09 0x2aaa5eec3210b5e 0x2aae33b86730732) (w 0x2f7e2b682c10ca5 0x17825f0c3210b71 0xf0c2788be38e7a 0x2f9e1f0842c97cb)) (q (w 0x10aa58ac8891629 0x15542f04be987c2 0x2fb645c82ea97d7 0xb6a5f7c0e902c1) (w 0x18c432a46a78d4e 0x2fce20f832297e3 0x2fd633988790ca1 0x146c28c847d11f1)))) (q (q (q (w 0xdb456d870097ef 0x2fee336865097f3 0xb225fec70f0ec9 0x1b9c14c4bff81e6) (w 0x300e2088a109803 0x18e2602c4cf0a31 0xa2432946398836 0xaac074826a980f)) (q (w 0x37c0b24c09854e 0xf7c14682529817 0x1b7429185f70bf2 0x168c34f86990e96) (w 0x187430d85a284a7 0x15842af8252851b 0x224417f82fd05f6 0x2c4433286450c82))) (q (q (w 0x1e9434086110cd2 0x221c39b89170e6a 0x46424b42538e72 0xbfe078816685fb) (w 0x1102291c1210011 0x84403f456188de 0x1b7602480088c8b 0x126239bc2fb0cd5)) (q (w 0x7a4177473986da 0x138c26f8322981b 0x304609c84ae981f 0x304e176827b05dd) (w 0x181260ac4b911dd 0x59a60bc41b0822 0xffa60cc13301ae 0x9ec33b4c1b8822))))) (q (q (q (q (w 0x2fa41f0894a983b 0x270e20c89c29297 0x2aea60fc12502c5 0xdb42c34abb8822) (w 0xcac5518a5a9843 0xf845528a5a9547 0x126c4a4842a954b 0x9d65eb82749293)) (q (w 0x250427f870107d5 0x98c1754bd78e2e 0x72c1b08a209847 0x81c33c4a218136) (w 0x96c3148606984b 0x30a631f8664984f 0x1102615c3690b09 0xba2616c165003a))) (q (q (w 0x192617c2ed0172 0x1960a981550412 0x1942618c9130951 0x2e6421c4b7796ee) (w 0x1d3c2fb4b9993b2 0x9a2619c5410e9f 0x2d45974c3584fe 0x30de4848216965f)) (q (w 0x222a319c6330431 0xf4a445c9c703ae 0xa8c1774c39871e 0x30ee5ec84408547) (w 0x2ea261ec0b50011 0x2ea625784ab0826 0x1834302827f04c9 0x31062cf8666987f)))) (q (q (q (w 0x110a49fc0eb127d 0x310e1fb89bd937a 0x1832622c3f50c19 0x311e1fa860504fe) (w 0xfd462382650c19 0x312e0f38b3a9893 0x161a626c0f102c9 0xe742de4c4f8a3e)) (q (w 0x314607581608b7b 0xc8a629c3250a81 0x9ac1544c558666 0x69c0bd81bb18af) (w 0x6144bd4c5996d6 0xe742764185831a 0xb8c62dc6770cea 0x93c2fd4c5d8c0e))) (q (q (w 0x3186222865098bf 0x84a631c97f0bf5 0x93c14a4c659212 0x266e290899a98cf) (w 0x31a61ae83530881 0x110c21e801d1375 0x316400d8b6a98d7 0x2c962228b2498db)) (q (w 0x59a637c6110c85 0xbaa638c133016e 0x104c2554b319662 0x3da639c73f0802) (w 0x59a63ac003000e 0x3bc61e4c778d2a 0x199a63cc2ab054e 0x104c20047938f26)))))) (q (q (q (q (q (w 0x31f60c5884e98f7 0x30c619183f31861 0xc5412282f505ad 0x32062da867898ff) (w 0x64634b86c90321 0x146028805312f5 0x1de2029c5210bf1 0x29ac2ca46978c4a)) (q (w 0x19cc33a839104f6 0xb842ca46c98b56 0xb863398675093a 0x12aa4c4c6711311) (w 0x262433b8a6b85c6 0x2324170858b0b1a 0x2dc41ae87470ca6 0x181405e86c90646))) (q (q (w 0xb8660b86250c0e 0x5fc2d683090ce9 0x19544fd88c904f2 0x181c30280bd05c2) (w 0xcac1d542e18c4a 0x16361dd85e08b17 0x1ff2364c6d70435 0x62c48346d79272)) (q (w 0x24e637e8822920f 0x1ef24c4cc7d1005 0x28dc3f64c7d8776 0x13342554c8390da) (w 0x26a43f9437586ea 0x32160e086529353 0xb22643c6890bb1 0xcac1d64c8981c2)))) (q (q (q (w 0x1a444464c8b90b6 0x323609c82ec911b 0x1b324d3c9a70d09 0xbba0eec1dd0d36) (w 0x1f40b246cd8272 0x2482648c0dd191f 0x17240d44c938266 0x1ccc1d441a98456)) (q (w 0x325e3418499192b 0xbb2477c44d11dd 0x104c2014c99826a 0xea264ec49f1937) (w 0xeec1b689c70e0e 0x19d420f8636993f 0x328e36185269943 0x1a041b688f3135d))) (q (q (w 0x1e4c32148f38d06 0x77c0bf47938d02 0x1a0c3408c9e994b 0x16642aa8792993f) (w 0x181c20a88bc8f27 0x32a603e8008994f 0xc5c3f9822b0f4e 0x25c4156880d04c2)) (q (w 0xb8c0b04cab81be 0xc5c40680df055a 0x1e4c41585c30fe6 0x209c655882d0c22) (w 0x814100882f05e2 0x6c0b24cab82fe 0x20ac2e181a7195b 0x329c41686110f26))))) (q (q (q (q (w 0xafc06f8cab053a 0x14ac413865d055e 0x20bc14082f10af6 0xc54648891e8f27) (w 0x1e4e3c986d70ffa 0x32440d4807b124d 0xc541008205101a 0xb1c36b87fd02fe)) (q (w 0x6a614087930586 0x4d43c9cc910011 0x203436b8c2f05da 0x3294493c7fd062a) (w 0x1ff418a880d0dae 0x35c09881669957 0x79c1138793195f 0x203436b81a9124e))) (q (q (w 0x32a23c9c7fd062a 0x170c415492780f6 0x1e943c886430aaa 0x20b430885210bf2) (w 0xabc340824304c2 0x1e4c161882f104e 0x203418b87f3055a 0x1e963c980df168a)) (q (w 0xab2654c0b90559 0x11344124cb181be 0x32d606f81609967 0x1f8c2fd84bf15b9) (w 0x4e4092882d1046 0x2b76087868312e2 0x12fc2fc8aff0931 0x1f8c308852106da)))) (q (q (q (w 0x4e4092882d1046 0x1fcc18b880d12e2 0x302c0878683124e 0x37c161882f196a) (w 0x1e4c3d28cb10486 0x2ec49347a5904e 0x329a658c16102ca 0x20b431e865d053a)) (q (w 0x9e46534cb78c22 0x18444168cb70596 0x6ec2bd852b0cba 0x30ca65bc63d0f4a) (w 0x20aa619c32b07c2 0x20943b18b530e4a 0x17dc25884b70f06 0x2c0a65cc6831446))) (q (q (w 0xf5c22189cd1376 0x148461988211972 0x26ee1b68181104e 0x26ec619cca71059) (w 0x1e4c14e80df0c7a 0x15ec2958cb70f4a 0x6743f949bb8cba 0x4dc4068009062e)) (q (w 0x37c60c81670272 0x69c64989269833 0x26ec4118c190036 0x1e4e3d281bb0f26) (w 0x20bc16182c51955 0x6a43d281bb0f26 0x1e4e09a80088353 0xc5413c828113c9))))))))) (q (q (q (q (q (q (q (q (w 0xbaa3d2c7fd0596 0xc5c40682ef0402 0xa740cf817f0fe6 0x1e960dd87a50576) (w 0x1ff40d08315123d 0xc5c40649bb8dae 0x67c0d187f31266 0xc54499880c93cb)) (q (w 0x279436b87fd0342 0x26ee4dd81a88343 0x6844dd82c30f49 0x22d440647a58352) (w 0x27962e487f29377 0xf844104c19862e 0x2b7463488231957 0x17040b085790272))) (q (q (w 0x184415682430aa2 0x32de4178971105a 0x7465cc93302c1 0xafc4b8852f196e) (w 0x6a43d2857b0586 0x1b5c03e891e8f4b 0x2fba3d2c80d0f4a 0x1e9248fc2ad0172)) (q (w 0x1b5a3d2c1a91832 0x249c36b4c198b92 0x1e9406f80d7196f 0x59406f8c188f4b) (w 0x1b5a0d4c1a90f4a 0x24cc17747a59816 0x1a8260cc29d0036 0x208c00e83d707c2)))) (q (q (q (w 0x20b409c893315ba 0x584156824312e2 0x20bc4b8882d0c22 0x7943d28c190586) (w 0xaec0bf81a91052 0xc5c40686d7057e 0xcac41046a18fe6 0x171c35047a5904e)) (q (w 0x20a2350c1a91052 0x171c36b4add8b8e 0x6a441486a101be 0x1a8614082e88353) (w 0xc242d68ca11701 0x79418482e904be 0xb0c15f880d02fe 0x1fcc36b83170576))) (q (q (w 0x30660d488310b8e 0xf5c650c60d1059 0x1a041f088ee9977 0x32f644f872a91df) (w 0xffa65fc3091709 0x1b7c1bf4cc18826 0x89c36b4cc3895e 0x18da662c25d195e)) (q (w 0x232c10189ab9356 0x9a416182bf02fe 0x20c417682eb198a 0x1cb43c74cc58352) (w 0x20841f085fb0f0a 0x183c37a89971606 0x1e16121882d0d06 0x2094410816d11dd))))) (q (q (q (q (w 0x12c420c84dd1606 0x1564014810891df 0x16d447784ed0646 0x19dc33a814d193a) (w 0xafc417817f0f0a 0x6a441882690586 0x43c4168c191052 0x2bb43db87e31046)) (q (w 0x170c2dc402981ba 0x19dc33a81ed073a 0x170c0f645b59196 0x107c33c82030b72) (w 0x1b5a3c2c5b50642 0x18dc16182c7194a 0xa417485b50f0a 0x4d409c8131024a))) (q (q (w 0x6a44188cc51266 0x4d42da40299832 0x9e414282eb05d2 0x30640d488310052) (w 0xb9403e822a8053 0x248c13442e59266 0xafc36b82e505de 0xc240bf81c10376)) (q (w 0xa414081a91062 0x59c06e80088f0b 0x23be11381e7195e 0x6ec36b82e50f0a) (w 0xc240bf81c1057e 0x6a441880290502 0x28cc02281668053 0x6a647786d701be)))) (q (q (q (w 0x1b5c15fc92702c5 0x6a45e989d505cb 0x25c20d4c0291832 0x37464886d7195a) (w 0xa601481a91266 0x32a20d4cb9f0ce5 0x32440b280090452 0x37c18b87f30f4e)) (q (w 0xa440683150ffa 0xc543fe80df02c2 0x2932014c029101a 0x1a823c2c2ef03ca) (w 0x6ec11546a184f2 0x26ac31a48ef8382 0x12dc25c87f08c6b 0x2e7e49988129357))) (q (q (w 0xab260cc71518d5 0x4c41738009195a 0x4fa662c0df0092 0x67c19f4cc787ea) (w 0x10f41a880b9055a 0x3cc00480bb0886 0x332e1db85109993 0xab4664854f0db5)) (q (w 0x2405d84430172 0x1dec3034cc981e6 0x30563408c14999b 0x1f42667c32107a5) (w 0x3322668c84b08be 0x3cc0b080f30f42 0x67413c82ac8f43 0x332601489bb059a)))))) (q (q (q (q (q (w 0x1f411585c703dd 0x5e40e081bb1376 0x1812664ccc90006 0x26ea669c43d0c9a) (w 0x335607987a1191e 0x203418ac3150ff9 0x204c25c87e099af 0x336e4a083a899b3)) (q (w 0x337634f874b0a49 0x314266fc36d074d 0xfe44de4ce18242 0x335666a8cd699c7) (w 0x59a628c13118a1 0xab2672c0f100fa 0xee42884ce7833a 0x58c078893299d3))) (q (q (w 0x33ae628892702ca 0x3352676c13502c1 0x32b40044cef99d6 0xa7417781350262) (w 0x33bc36b80f319aa 0x33ce03a800899e3 0x30ec60c4cf580e6 0x4d409c8009003a)) (q (w 0x33c45a2897102c2 0x335467786d701e6 0x33bc36b80f302ca 0x11400e800899e3) (w 0x244e682ac99ef 0x33dc45d813505ce 0x33de62880f30886 0x9743c2897702fd)))) (q (q (q (w 0x4c45a281bb0dae 0x1b5c6788cf701e6 0x5823c2ccd519de 0x33bc36b8cf981e6) (w 0x7b42c8860699f7 0xa4166817d050a 0x5fc0f2852a99fb 0x100c67e82bd14e6)) (q (w 0x6ec01184410822 0xb9c00482ad0346 0x1e1467d81350272 0x1b5c0798cf119ee) (w 0xbaa3c2ccef19aa 0x30f454c4cd584d2 0x1a0c56d83ac9533 0x33564bb8cd495b7))) (q (q (w 0x26ac3f284c71099 0x58c02282ec9357 0x17042954cf1826a 0xbba67dc5bf19ef) (w 0x25e42794cfd84d2 0x2cbc1754cff8a2e 0x189433a4b2f82c6 0xeec03689109a03)) (q (w 0x2582488c6830656 0x1c6c5f34d038656 0x2cbe6788b2e8e37 0x1f32678c0471389) (w 0x16e2682c6d71922 0xc141744d07873a 0xae01580989a13 0x32bc004813502c5))))) (q (q (q (q (w 0x32bc4918cb6995f 0xb92657cd050f9a 0x29e44124cb7824a 0xe9c43b842f075e) (w 0x1cac39488e71206 0x243c3804a798932 0x145c28c8445075e 0x1a0c25884b9104a)) (q (w 0xcac53c890f8656 0x1724415882706da 0x32bc06886830b86 0x33ac41081391046) (w 0x2b7436b810f0ffa 0xb9465b86d70fc6 0x29e63078ac085cb 0x32be172813102c5))) (q (q (w 0x2fe265bc6091059 0x2084411882d07c2 0x89c1774d058d06 0x1b5c65782e50262) (w 0x1c4ca8cc2995f 0xc7418f84f29a17 0x32bc05a81609a1b 0x2592172c2e50262)) (q (w 0x34344ef49659356 0x19d46838676995f 0x1de03b822a9a0f 0xc8a0cac23b032a) (w 0x13b2687c3c7079a 0x2c141cb88f91226 0xd740df4d11883e 0x1eba0dfc6530caa)))) (q (q (q (w 0x7dc0d982730712 0x176c33386650bb2 0xc7c66742738d12 0x1ebe2aa85da8ccf) (w 0x333e215890d074d 0x19e2689c56f0bdd 0xa1a688c6751a22 0x15da143c4fd06da)) (q (w 0x19d22bbc5ef0b82 0x145268ac631060a 0xf3c1914d1791c6 0x1d463a8853a9a33) (w 0xcfa3a7c74f0a75 0x346e2018b13000a 0x2ae634485991571 0x15e268ec30d0ced))) (q (q (w 0x72632781c906ba 0x8622bcc1d70b05 0x15ac1914d1f8db2 0x27be4f788249a43) (w 0x348e582830f0cf9 0x227e290889f0f55 0xc5e18b8119158d 0x1f2a563c0290215)) (q (w 0x1f4a692c80b08a6 0x2152693c44d08a6 0x349e69387dd089e 0x1f3e41a845f0f9d) (w 0x15cc694c9790645 0x209432a8a4f0c4e 0x2084229844f105e 0xa9c07480f304d6))))))) (q (q (q (q (q (q (w 0x34ae0bd84450556 0xb044108453105d 0x34ae0c98d2b19de 0x4dc68283ff0c19) (w 0x58c414852b053e 0x2449385c702ca 0x247a696c82719de 0xc7c6964d2f81d2)) (q (w 0x8ac2e4823707aa 0x594077800903c2 0xebc69789270b86 0x33c012801483c3) (w 0x325c1d583670e22 0x2743db88230656 0x249c03c810f0266 0x209c0b2816100d2))) (q (q (w 0x7840c0819f0542 0x25e428b83af0962 0x209415e817f0a36 0x11242278451105e) (w 0x1114677882108a6 0xd645f940158d06 0x9628d89790a2e 0x7860798cb10879)) (q (w 0x9632a80250cb1 0x114c227882f104a 0x34ac00a81e11042 0xc5416784450f9a) (w 0x180405e826a802b 0x23cc41441e184fe 0x171c41584bf05f6 0x43c2e188231062)))) (q (q (q (w 0x9ac0b381370c4a 0x9fc16789270012 0x23ce195853e8543 0x2fce18f832107a9) (w 0x34145fc83d70c19 0x325e41188210d06 0x1f3e69387cf1079 0xa9a658c36d10cd)) (q (w 0x1dc42ec4cef84fe 0x13341bb84a69a0b 0x10ec1a98a449a4f 0x13742dc867c9a57) (w 0xcfc2204d2d8642 0xb3c00a89ba9a63 0x59405788e0802b 0xaac154819d158e))) (q (q (w 0xa42228cd701be 0x5600a82cf1376 0x156618e855911d1 0xf845f38bdb0bf9) (w 0x2b1e49988ba91c3 0x2f6e21d83530cb1 0x5724b1c0e912c5 0x32f424d4cd79266)) (q (w 0x32f6341836d0a42 0x19a5b2c32716c9 0x134446740418082 0x233e46f851a80cf) (w 0x121a4e1c46b1385 0x2aea699c31d0642 0x2ec64e4abb886a 0x2a263158a88993b))))) (q (q (q (q (w 0x271a2d9c3c90b65 0x1a1c5e149c78d12 0x26be34489ae9787 0x2bb25f3c4fb17cd) (w 0x3d46734d3581ba 0x1c0627e870099cf 0x2d525bac4f716e9 0x13f452d4b5586ae)) (q (w 0x28a63488a2894b7 0x2db25edc47117b5 0x1a445794b6d800a 0x1eb627e87ac95e7) (w 0x342a60cc0191831 0xcac5b24d0b8266 0x228634688a096cb 0x2c62502c6871409))) (q (q (w 0x1a444d64b1989fe 0x2c3e3468b0e935b 0x2522552c4fd1549 0x13fc667494989f6) (w 0x1d5627f8754999f 0x2dd2512c6911449 0x1a241d94b758d16 0x2b7e27b8ade8767)) (q (w 0x28a25f4c4fb17d1 0x1a345884a2989f2 0x312e0038c4a9623 0x1e6a4d6c4f91359) (w 0x1a2c46b479b89fa 0x252e27d894a91af 0x2fe2551c4ff1545 0x13fc5744bf989fe)))) (q (q (q (w 0x222e344888a95d3 0x16e2569c68d15a5 0x1b41d54d378406 0x13de27b832b0772) (w 0x34e620a863b0c0d 0x2daa580c0191601 0xf8460a4d3b833a 0x34f625884a8982b)) (q (w 0x2b1269fc5210a79 0x1f1a562c1670006 0xee43d94d418772 0x35162e189ba9a87) (w 0xe3c1be4d47859e 0x208c1b68aa29a93 0x20a40b380691986 0x353613d82a89a97))) (q (q (w 0x2fba6a7c0190555 0x67c0df4d518242 0x354e05d860c837f 0x20b26aac22902c9) (w 0xaaa6a5c0b91a96 0xf8465e4d57837e 0x43c47f882d1046 0x67414e81670c0e)) (q (w 0x1dec18a81810452 0x208419585c71052 0x26ec2e488270f0a 0x2f46a54cbd859e) (w 0x352e493807b04c2 0x1f8c6acc1271045 0xb742c282fb06da 0x1c8438e86a90ec6)))))) (q (q (q (q (q (w 0x18142cc83d70856 0x734465826b1062 0x59c115810f0172 0xab419582431a96) (w 0xb0465e882102fe 0x1a0c6ab8785057a 0x351c4158315002a 0x20a42e488270ef6)) (q (w 0xb7616789bb0b8e 0x1e144108d4b02c9 0xc5400a82ab055a 0x26ec2e385c9104e) (w 0x48c3f14cbd859e 0x67405c80090542 0xa8616789bb062a 0xcac5528cbb1291))) (q (q (w 0xa8415487851042 0x43c47f882306da 0x32f4114819d02ce 0x1dec18a801505ba) (w 0x171c41485c9104e 0x1262150c2cf1376 0x1f8c411836d121e 0x1a0c0878123026e)) (q (w 0x1c644a381630196 0x249c004832b085e 0x3bc07980e91042 0x209c41482a10196) (w 0x1a0c4dd85c90b8e 0xa8618a8015059e 0x60415786c718f1 0x22743c8853f0c8e)))) (q (q (q (w 0xf5c215871d0e2e 0x543418681095e 0x209c1958555062a 0xdb441183650b92) (w 0xb3c4dd85c71052 0x3bc6648c7885bb 0x4dc0998009033a 0xdb441182dd0c8f)) (q (w 0x171c414882f062a 0xc5216ec2cf1376 0x191e16789bb0c8e 0x249c3c8871714f5) (w 0x183430780b91122 0x252441683d70c0a 0x43c3238823154a 0x1dec41780150d06))) (q (q (w 0x26ec2e488270656 0xafa16ec2dd059e 0xb3c4dd831501d2 0x8a46a582ac857f) (w 0x5416e82bf02ce 0x172441385c7062a 0xaaa114c2cf1376 0x20843c280f31aaa)) (q (w 0xb3c4dd83150452 0xb760b587e28453 0xa846a382291055 0x191e3408d028543) (w 0x191a4a4c57d14c1 0x15544384647876e 0x2d245f7486190c2 0x48c0b14a7b81d2))))) (q (q (q (q (w 0x59265dc07b1693 0x12e43dd4cbd80f2 0x30c44898a9e9993 0xc842098aea9863) (w 0x1d6c2b24aeb863e 0x340e31b86748eb7 0x69c00280ef18ad 0x2262bcc090372)) (q (w 0x226a3cc79033a 0x5944dc8d4b81de 0x249c10e8d2e9373 0x22d415083151372) (w 0xc41af851a9373 0xeec3db823b0126 0x58c0b2803f01be 0x209403d8003075e))) (q (q (w 0x22d41db82a1062a 0x155443749b99372 0x101c332486f90ba 0x2f5c48b842b0812) (w 0x16643b887730e2e 0xcac4148831138e 0x2dac2e385f11a02 0x1a04004819d01de)) (q (w 0xc5400a82cf0d06 0x81c10289b9045a 0x2b72203c8b50542 0x208c17d84bf135e) (w 0x245c09181370fc6 0xafc0b346658ee6 0x340452d882c857f 0x4dc33288231062)))) (q (q (q (w 0x543b88717057e 0x209c2038207040a 0x5fc45a89270b92 0xa840e08315057a) (w 0x26d2332c7851042 0x171c5b588291a02 0x81445a82cf043e 0xc5415e817f040e)) (q (w 0x26e433285df0382 0x199634082a1045a 0x1f8c411890f192d 0x20a415f8123026e) (w 0x32c14f85c70ef6 0x172441384070cca 0x20844dc88b5124e 0xc5415e817f0f0a))) (q (q (w 0x59a15fc2a10382 0x3a4110821f1952 0xa8418a882f057e 0x18946ab4221916a) (w 0x10bc4e380cb1062 0xf844818771105a 0x1c04667870b1282 0xc5400a86830656)) (q (w 0x173445a82a1045a 0x6fa00ac36d1372 0xaac0ce89bd03c2 0xc5416780f30552) (w 0x2b720dfc5cd116a 0x14c40df8821002a 0x209a00ac823116a 0x22d400a81bf8b92)))))))) (q (q (q (q (q (q (q (w 0x23fc0748166802b 0x87663c8009043a 0x87610e80051a8d 0x1ec15fc13702c5) (w 0x5410e88b5080f 0x22d41508315105e 0x2f9c41a40158442 0x18f4114421d9082)) (q (w 0xcac42e4015802a 0x170c00a882a8443 0xd840184015916a 0xa8605982ea8453) (w 0x23da18aca1505d5 0x97c65342b98572 0x19962d8867886c3 0x1a0e2d88635175d))) (q (q (w 0x271a3b9c4e311bd 0x154c2a848b58776 0x295c0dc8b60921f 0x8ac14e82e8936b) (w 0x26e612a817e8457 0x295e436861110d1 0x1ffa5ebc5c90a55 0x107c5cc47ff9a4a)) (q (w 0x325e2aa86429733 0x52405f80c100a1 0xfd430240518296 0x3061fa8a4a817f) (w 0x14320a4c3790e7d 0x97c174414b84a6 0x2d8400f82a884a7 0x26e4154473f84be)))) (q (q (q (w 0x19d2653c01f032e 0xd444e746358c6a 0x2f9a654c43d0886 0x127c1ff4d2588a6) (w 0x18d45f08636893f 0x6c6a74be19a0e 0xd641ab86589a9f 0x355e1f087549aab)) (q (w 0x34f26adc0ed0551 0x28ec5e14d3d87ae 0x29e43344a3b8d0e 0x1cb43ce8a79892e) (w 0x13f45e1c8b11126 0xfae19583ea9abb 0x18e632986390cb1 0x2e4a14bc24f052d))) (q (q (w 0xc141754d5f857a 0x29a653487789ac3 0x2716024804d1389 0x18226b1c2c90ca9) (w 0x77c6174d65949a 0x15e43c085f89acf 0x35a612787818a42 0x1dfe2fc877f0425)) (q (w 0x21026b5c6250ca5 0x268414a4d6d86da 0xc64290818b0af2 0x102457249a1849e) (w 0xd1c0da8567070e 0x15042c385fd0bf2 0x75c4d082130a7a 0x1d8c44e88fb0a42))))) (q (q (q (q (w 0xa54370897f0dca 0x159e18c818b049e 0x2262370c64b175d 0x5ac3d846e58d1e) (w 0x1a3c44d49a182da 0x2ebe00a8c6695cb 0x142a633c4fd19bd 0xea266fc45f0d1e)) (q (w 0x1a126b7c2170db2 0x32a42544c6598ca 0x21ca6b8c3f50dbe 0x21ca6b9c35306ba) (w 0x1eaa6bac34f06ae 0x1baa6bbc0150d12 0x106c45e46eb802a 0x35e600c8160917b))) (q (q (w 0x25426bdc24d0535 0x13aa6bec9ef0c62 0x1760aa815100ba 0x9262fc3e118bd) (w 0x183c5b740258902 0xcac1b6885896df 0x20aa6bfc3ab0752 0x62c42c4d8190ea)) (q (w 0x201e10c88b7100e 0x15e2120c1c10481 0x97c3044d838b32 0x1dec2c881ec9b0b) (w 0x274e0be89d29b0f 0x362634483bb1525 0x572353c6a70931 0x1bea6c5c07d01ba)))) (q (q (q (w 0x2cbc0b04d8d8982 0x2d426c7c125165f 0x13043814b51877a 0x116c51844c1898a) (w 0x36362628d8c9463 0x142a6c8c1cf0d3d 0xac434f4c299852 0x4a40044d938566)) (q (w 0x248609089209b2b 0x160a6cbc07902c5 0x12dc2874d998ec6 0x3676091893c9b37) (w 0x224a6cfc01b12e1 0xedc44d4da1802a 0x16646cc8d769b47 0x145c26f8d0e9b4b))) (q (q (w 0x183420a83fe9b4f 0x19ac2bf84989b53 0x245c4a38a789b57 0x1a241e18d9a94f3) (w 0x36b6687851a9b37 0xbf2168c2d11165 0x183c5ac4daf8972 0x2d2c23b851696b3)) (q (w 0x36ce20e815a9b63 0x145c28c84791a1d 0x36de31286769b6b 0x1a626dcc24f0dd5) (w 0x1a3464b4dbb85ee 0x5425c8898992f 0x288651085ee9b7b 0x36fe15981830529)))))) (q (q (q (q (q (w 0x269a6e0c45b0a15 0x26fa4d3c01503ae 0x370e28c851b09c6 0x19da6e2c59d0af1) (w 0x2f41324dc79226 0x176c1a585649b93 0x7de0fb81fb0bbe 0x19e20fdc3d10a31)) (q (w 0xd6447c434b89ca 0x23e428b456597ee 0x171429785509b97 0x31862a98c609b9b) (w 0xb5a68cc3c91a31 0xa0433a4dcf83ae 0x14842fe4dd1850a 0x37563e78da29ba7))) (q (q (w 0x24946b5835d0389 0x36dc1ae8b04838b 0x19526ebc9251ad6 0x2df4318857506ba) (w 0x376e12c8b1c9bb3 0xb7a3b6c76d0b4d 0x6040ae810f1382 0x5445b821300d2)) (q (w 0x270648486a903ae 0x377613d8281054d 0x30224cfc36d133d 0x26fc6d34ddf8326) (w 0x145a6f0c70d1b86 0x14641e38de3937e 0x37941e688f89bcb 0x238c6e14de797ee)))) (q (q (q (w 0xf344694de989be 0x24e649c88309bd7 0x37b643884b71095 0xc4a5a1c1e71685) (w 0xc4e17582ef0402 0x1bc26f7ca2910d5 0x2dbc2fd4df18656 0xee41db87c296df)) (q (w 0x10641ae84869be7 0x1f326fac6550ca6 0x18943a349b7936e 0x62c195889e9bef) (w 0xc5618a82e89bf3 0x27826fdc3090cc9 0xedc41549e18962 0x37fe03687b69bfb))) (q (q (w 0x296c3fb4e018432 0x1e6a3fac7f50ff2 0x2f8c51447f7896e 0x12dc3dd47f9876e) (w 0x29c3494be38f8e 0x1bc1d18499092a 0x347c2c543a380e2 0x90c37544998316)) (q (w 0x199618786649a3f 0x380e0bf89b91ac1 0x1962702c62f0ca9 0x41a703c3230ade) (w 0xc19f4e09818a 0x38361848b9a9c17 0x47a515c0cb1455 0x1faa707c0010d62))))) (q (q (q (q (w 0xcac5304e1186da 0x2ade55b852a9c27 0x23ca6e0c3b51b81 0x268c2c248f38316) (w 0x57603a815c9347 0x194a0a9c87902a5 0x226a70ac2c70ada 0x211270bc44b076a)) (q (w 0x232270cc867096e 0x386e3028607017a 0x1a6e08d811d0d35 0x12b270ec23d0f6d) (w 0xf6c37c44ad87ae 0x388625c87e29c3f 0x34fa1aac3550219 0x113444b4e238316))) (q (q (w 0xa2614486069c4b 0x1782713c3d70f35 0x1e744d74e2996ca 0x38b629085789c57) (w 0xee43e2845f0f61 0x2fc23d8c50d0a1e 0x33246a14bf1857a 0x5bc3d94cc98772)) (q (w 0x31a3d9c9a10f92 0x14a441647c9815e 0x1f7c22f88709343 0x143425b8d409a87) (w 0x12dc6a14d418a22 0x113c41f4e2f8f62 0x38bc6a0483f8fbe 0x143c1db88849a83)))) (q (q (q (w 0x1f52717c5010a1a 0x12dc4d64e31889e 0x1f4425b87de9c67 0x37cc3d18be302de) (w 0x1fb271ac5010f9e 0x26b471bc7d902d6 0x38ee09282ec9c73 0x31a604cddd1811)) (q (w 0x31e0a881570842 0x221c51e85d10c81 0x305c3a341578f52 0x305c2b984868ba3) (w 0x28ca243cd6b124a 0x103c13a45738b22 0x377600c89709467 0xaac22180231379))) (q (q (w 0x305e60b8a849c7b 0x35045f18cd119d1 0xc8424547b18f62 0x21b4502886897c7) (w 0x2dac0118c5899a3 0x10f42208ce99436 0x3346668886a9a83 0x336e39a83b919b5)) (q (w 0x122a4b9c89312e5 0xd4621e844306a2 0x204271fc55512e5 0x197c6824cd999b2) (w 0x155445089ad1126 0x55c285465f876e 0x28ca0abc8b111ca 0x22843c883bd0782))))))) (q (q (q (q (q (q (w 0x15544498ae5140e 0x8421b89f08783 0x184425b81568043 0x1f743ec87db0fa2) (w 0x36450041578fbe 0x27c66f98ae48fbb 0x22a611988a90b19 0x15541e182330bc1)) (q (w 0x28ce1198be49403 0x320a376c5210dd9 0x2f9644987351996 0x2251ec5991479) (w 0x4fc63b4c8383d2 0xfd40d380031a9e 0x2b240798e3d0556 0x332e001813e98ef))) (q (q (w 0x1f663ec844f1075 0x34166f98e351135 0x48c71acd4f0011 0x2b246a5816102ca) (w 0x390603982be9a97 0x390e00481a318f1 0x2282722c0ef15d9 0x3cc0b24e478c22)) (q (w 0x281a725ccf51c93 0x4dc6b84e399c72 0x393e30185509c9b 0x2fba728c04300fd) (w 0xd6c0184e538266 0x582048c091012e 0x39440b2435b8246 0x592728c0f302c2)))) (q (q (q (w 0x72c1144e5598da 0x36061088d808453 0xb6a16cc01505b1 0x5416f42db802a) (w 0xb5e00a82d685bf 0x162a45bc015116d 0x13d46d7458b89fe 0xa8605a82a09b5f)) (q (w 0x2d42534c25514d1 0x13e45184b518d12 0x1ebe34687ae9463 0x37026cdc4f51b35) (w 0x1a345004dc18d1e 0x220626e88809403 0x1a0a6a6c2811a99 0x1044575468382fa))) (q (q (w 0x222e00a888a95d7 0x3592353c0150d4d 0xc644834d6584c6 0x290e00a8a42920f) (w 0x201a447c68f111d 0x13ec6bf4807802a 0x5ce0b981f69aff 0x1c6a0fbc01514cd)) (q (w 0x13fc6fc44f589ea 0x1d0e00a87428e37 0x30a2533c68b140d 0x13f41d14c298d1e) (w 0x1460b480508747 0x28c214bc015052d 0xc646df4a318d1e 0x13e627c8dc09b7f))))) (q (q (q (q (w 0x373a27ec4fd0e71 0x18ac4404739802a 0x2e1e1ab8b869103 0x23823fcc6910ff1) (w 0x1a2454944fb89f6 0x1c6e18c871a91c3 0xfaa24cc3190931 0xee41d443eb89fe)) (q (w 0x2a4e0238c7289ff 0x1004209832116b9 0x2a4c0044b5d9986 0x58c0b08bef0032) (w 0x7461d4dc18272 0x8442e54c3b9602 0x28ce2aa8a329b9f 0x2a623d1cdf30f45))) (q (q (w 0x26f254cc0070172 0x1faa562cc6b158a 0x1aa416c4df98232 0x2a660028a989caf) (w 0x5940218a7b1c69 0x2a4a71ac0f302c2 0x1b445b4e59800e 0x39762a985ee9cb7)) (q (w 0x1c1c2c54e5f875e 0x29ec7214e618bc2 0x39966ce80089cc7 0x122628d8a8f0911) (w 0x129a733c37d13b9 0x28144304e698822 0x36cc28b486192e6 0x11e45a54a0589be)))) (q (q (q (w 0x210a6d9c51708f3 0x39ae2178be70656 0x360c46088bf19b9 0xeec2c548bf8b32) (w 0x222e1dd888a9183 0x204a66ec25d0011 0x21ba407c80f089a 0x190a430c97310c2)) (q (w 0x2184668427384e6 0x21be2098a4490c3 0x25be2c6896f0bf5 0x23b416c8ac305f9) (w 0x237c5224ac38dd2 0x377a668c3f514fa 0x1e9c09f4ddf82f6 0x8cc4454e6d82c2))) (q (q (w 0x39be1fa84a49117 0x10c0028cc71601 0x153445e860a998f 0x34bc5e582610886) (w 0x10c663800907f2 0x1536079816102ca 0xce40e48e4f0559 0x245808b350346)) (q (w 0x35440b0812302ca 0xc8a45ec0f31c6a 0x22f42a64b27964e 0x111457d454d9c6a) (w 0x2cd639684fc917b 0x384a663c1d71485 0x11344294e138a42 0x212a41dc86b1076)))))) (q (q (q (q (q (w 0x6044ae4e4f8972 0x9746ad4e71864a 0x52e263814a9ce7 0x31ba73ac7851c69) (w 0x22143c887db0aaa 0x224c22f88831a86 0x106c1a847db90c2 0x2f2c13080ed0c12)) (q (w 0x3b4497486187f2 0x22161db858a9107 0x58a497cd9d17c9 0x1cc0044be59266) (w 0x20ac51987b698df 0x1f8a519c7f3104e 0x20ac418882d0296 0x1eda0a5ca331b3a))) (q (q (w 0x5bc73bc16300e6 0x243e681350296 0x14043e789f08297 0x20c4723882c93e3) (w 0x27c449780089c8f 0x24be28087cf0296 0x31bc4f8c16f0f6d 0x24bc6e08be502ae)) (q (w 0x258c28087cf0296 0x24be0988bee82af 0x391e4138e471055 0x3a45a24e799376) (w 0xabc3ed867f0296 0x14043e78e7902ae 0x24bc4938be48297 0x20320a5c14b02af)))) (q (q (q (w 0x391c0a5867f802a 0x391a0a5c5010f9e 0x287a3edc80d002a 0xd8469c8b61044a) (w 0x89612f877b199a 0x28bc2958a691a71 0x1a944b8436184be 0x4d41b0492f84be)) (q (w 0x27525f2c009143f 0x286c05989ff0ae6 0x8944978be5000e 0x172a5f2c14b0ae7) (w 0x368c4154ccd86f2 0x14043e78be50cfe 0x1f3c0398d0497cb 0x26ac71c4d058a02))) (q (q (w 0x14043e78d051692 0x37cc48a842c9357 0x12ac06583d70962 0x390466687a7095e) (w 0x14043e789ab026e 0x1d3400449159042 0x203400a8915199b 0x26aa48ac14b0ae6)) (q (w 0x1eca15fc07b057e 0x3a46a8816500f2 0x5448a82bf0012 0x52c5f28573101a) (w 0xafe3d380088297 0x15ce0a5874d01e6 0x58449380bb18d5 0x52c2b980f302ca))))) (q (q (q (q (w 0x15ce22f87cc8297 0xa467689630011 0x391c3d3c14b01be 0x10f45ad86da922b) (w 0x20b4410861101ce 0x258e22684451062 0x1e9c0a58a3512fe 0x166413949ab922a)) (q (w 0x20b441485550c22 0x11542e388271062 0x224c3ce87910ee2 0x218c1eb8b8c84e7) (w 0x20ec2e380e7087a 0x9cc42d8a5710d2 0x1e9c48a84451356 0x24ba139c14b0a02))) (q (q (w 0x52c139822501be 0x260a3d3ce7904e7 0x18442fd86430302 0x20c4416855512ba) (w 0x39c6a0483b904e 0x1e9c222844d1042 0x1f6a3d3c2730296 0x2f45b547db84e6)) (q (w 0x1e5c41d4915855a 0x28d43d4879112fe 0x110419283d71126 0x20840738445087a) (w 0x1f6c0a5867f089a 0x171c431483b84e6 0x20ec42d8869113e 0x110419289150302)))) (q (q (q (w 0x113441080e7087a 0x1e9c33f87db088a 0x20c23d3c2730296 0x9cc33f88270cbe) (w 0x32f46f9467f9056 0xaac40b8181118a 0x207c40c88150b8e 0xc9400a89bb0052)) (q (w 0x1a4a3edc0e70882 0x125c48c818d0236 0x22743968b5112ba 0xcc25b88b10eea) (w 0x2441185551aee 0x1fcc4138831101a 0xf5c5e5845b08aa 0x10f41fa8441064a))) (q (q (w 0x113441087db01ce 0x9cc3d3867f088a 0x1fdc414481f8296 0x207c2e388311046) (w 0x39c21e83f507ae 0x111422688210fb6 0x52c13987a70cfe 0x1a945a2414b9056)) (q (w 0x1cc004827384ba 0x191c410467f82ce 0x28cc33f80cb01e6 0x1eda323c933104e) (w 0x5bc3a6816318de 0x32d43e689330c8e 0x39d441046479266 0x12aa323c647089a)))))))))) (q (q (q (q (q (q (w 0x1343bc8da90cde 0x28bc17582ef0a56 0x1a961b688288cff 0x1e9e17683091c05) (w 0x329227ac4b909e9 0x191a3edc2ef1ac2 0x20ac00a880d02ae 0x19fe12f867e8c8f)) (q (w 0x1fde3e6845f1b45 0x2cba40fc9331459 0x5ac3f189330616 0x32d23fbc7cd0fee) (w 0x78c701483b9266 0x20ec3fb47a78f4e 0x19fa3fbc6470296 0x165c33d467f800e))) (q (q (w 0x20ee1858d8e8cf7 0x20aa431ccdd05d5 0x280473b47f78fee 0x1fcc41388930ee2) (w 0x23164f887cc90d3 0x21a24c1ccb5127a 0x2fbc00448698c8e 0x15f4569486990d2)) (q (w 0x126c24b85030bb2 0x26ae22d84550aaa 0x26ac41183f518b1 0x10f419283d70a76) (w 0x20843e680e70882 0x368c222844d08be 0x1ea43b8872d0f2e 0x155432e88931162)))) (q (q (q (w 0x39e0878007104e 0x1114226843d1041 0x2cc05d8da31357 0x39e0738a338012) (w 0x1f8c06f816b0f99 0x295e021812302ca 0xf846d740e781ce 0x38d43f1882d1042)) (q (w 0x208c40681211592 0x22c44b9872d055e 0x2cc05d89ab0266 0x209c2aa80e70012) (w 0x52c32387f710d2 0x37c6ea40e79056 0x140403d81671176 0x20823fbc0e70c8e))) (q (q (w 0x10c6d1844d1c92 0x18223fbc7f70c8e 0x2e3c410486987de 0x1f6c0c98da3089a) (w 0x24523edc00904ba 0x2f2c4d584411ce2 0x1114226882101da 0x1ea43cb80091b46)) (q (w 0x191c0a587db104e 0x208a0a5c7f701ce 0x2b2650387db9c42 0x191c3fb8a330295) (w 0x1fde26d84a88297 0x218a519c6c70011 0x2fbc51948638616 0x1e3c4114a3381ce))))) (q (q (q (q (w 0xbc083478f9052 0x64c03c87b30216 0x2b46a882a502ca 0xabc00480b90166) (w 0x28cc52b844d1c7e 0xbe32380e70296 0x261c05d8d511589 0x2b641086950012)) (q (w 0x55c056802f104d 0x39c0a58a3314ae 0x1ec45d402f9056 0x281c45e8496815b) (w 0xd82073c8b10e5a 0xbc417414b8cfe 0x1edc27b87f4805f 0x207c49b89410e2e))) (q (q (w 0x13d428680cb0e6a 0x208c41688270972 0xee41b68cce82af 0x1edc41083e10f4a) (w 0x1f8c2df88291b3a 0x208c410844d02ae 0x52e0a5802f105a 0x100c18f84111a61)) (q (w 0x3cc4978c6b02af 0x52c00388bb015a 0x117c4b187cc8297 0x240748272854b) (w 0x13d61f08dd284e7 0xbc2e1814b04e5 0x20b444f88288297 0x1b1c4dd4273904e)))) (q (q (q (w 0x2f9c110842e8c8f 0x1c110cc590196 0x208422688b10e3e 0x31623fac14b0c8e) (w 0x1fd4003881f81e6 0xd0c50e47f58296 0x2174217842d0662 0x55c4de485d97ce)) (q (w 0x24d245ec0f302af 0x1c7c25a885d0196 0xcc4588a0715ca 0x32d43eb485d889a) (w 0x2b442e882092c7 0x2b63fa814b0c8e 0xd0c2478b191439 0x191e410842f085a))) (q (q (w 0x59c03984f70f6d 0x2b9425a86470196 0x22c4387871f140e 0x1fcc410844d1376) (w 0x46c37c46478066 0x290c70b836d1632 0x21640eb8da90486 0xcc0038647102a)) (q (w 0x22c438f870f0a56 0x113450384b50966 0x12ce3f989bb1042 0x290c17884931345) (w 0x12d625881d7134e 0x3cc36d82431052 0x1bf4503880d1062 0x26ec3f98a350ebe)))))) (w 0x140c63346478296 0x22c438788170f36 0x1bf665a8d428a07 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(10,516155),(16,14564253847),(18,136904298659993),(20,12416393279),(21,7674638261116592070798),(23,614090803521052000414520320094),(32,918845935957803149),(40,5760432126539666074735619711574022),(41,13651113095330943262770),(46,5111721883152100232445456947511441),(48,9334975834338937225364),(50,66498447057536491931697290),(51,123709756252314),(53,12322888963682014994439),(59,6494042137350181625991),(72,53198934853679317580349574),(85,8117522241875204046988),(86,185597739678875813312659874515572859620898698724859936),(95,1099011914909573335),(96,1094495120471548039),(99,56826155056903920744022156),(100,95),(114,968386083359498375),(115,35726045065102131811438679019443453978),(164,1058466323049701515),(165,2765605500620620681804258736253537451858706464),(166,121508115734677),(169,8006828266634064593036),(171,73148498570861897797746822),(174,84672462856327),(185,911232676960712175905661231149),(187,222104838832168),(194,31131758528153741401669642),(195,13208413748962376736809),(199,727942899128487870845396770822),(200,30829600828698431366184966),(202,788223404620783751),(208,127004801458239),(210,574474002033400409435051335854),(212,139104597278893),(213,134704738697416),(216,891425031574052344718489616454),(219,7627077366491404415415201427030088),(222,13245041498890371907606),(223,1433702),(226,76473745663680668939780273),(228,131957033476281),(238,17531121683048928624328710),(240,134704335896755),(245,136904768684149),(251,4722789854223926640666),(253,132506252443793),(254,128452353101016640017219596),(270,846818694760842776950768074774),(272,3813756860498993885776498966581391479540482135),(274,9298276039460415529135),(276,128103306305670),(277,465521978879489530049099808910),(288,1080965627274182828),(297,1094478076094898346),(313,599233709660650295198338236454),(314,62476312257366017395436919340032163912),(323,4722848418062922137614),(324,1094498966950027442),(326,37783396502006285545832488),(331,11437499272096421175318),(336,103366643605651),(337,6899906535768877908119),(338,61481906571504978343791836462270128217),(348,299606879753503323454850826265),(351,10067525766),(360,2596381180735400438303842004852758),(363,1414163272303001642),(364,1414163272303001626),(365,1414163272302936090),(366,85768416796697),(367,1414162721943142426),(368,9335174031210683580598),(370,12550848575),(382,104575551798932480008347677),(383,118207835914375),(393,9298001285247925452954),(394,8633923006042299809964),(395,316941063208429071974319644701),(397,220457719136328),(421,1139540463197847709),(424,74961665925842512922214550),(426,7969898772781384016022),(429,10537320587),(432,623996742166801316111747072139),(433,136903694131305),(435,3357685765020355543046),(441,6774587279321063975440068133847110),(442,1058469622188712090),(454,1630361895557636173),(465,117580801518802893183246351),(473,1657393389933232205),(480,174245177351909006016041866308099236151328),(497,3357699280217485934598),(500,34457559077345613054541842),(501,6937411062853300212682059015684176),(504,972895731307430035),(515,14698274955),(522,133605831123122),(537,833265998635532440),(540,9187577558973267247304),(572,1085491220020142233),(573,136903761952921),(578,1117015867454570701),(579,5132066197314019215469570044534936),(580,9150598488137800417432),(588,255044061059643067450268180494),(591,8154424767462272884882),(593,1914089222441615402),(598,990912328102002771),(601,1489760786321326420312120909308858063581091891043514408992),(602,60152698575842159412653340491340202031),(608,1837537373954220104),(612,37480131907821365445066780),(618,986399382491603098),(620,127008090284167),(631,1135030266232520860),(632,106389641527148872540094481),(634,111829881547431942942285874),(635,12322888965331752443921),(636,1585333595798208585),(637,34760233285634986286137366),(638,1558304301117038618),(639,12322861942083848118286),(641,318535202585289019143913293339517413474362),(649,1139543211977154769),(657,86322065784966),(678,623996742166846376299424334007),(684,132506252288153),(685,36573880323514957748928556),(688,1013428126947156118),(690,1139547610560602333),(691,2434173912501107104681488659439663),(697,83571004678233),(699,74962293209714411527602344),(700,13355929156955920621615),(709,1504258906229702670),(710,13577380161131920097297),(721,37783101318056363772248104),(729,1085495067303846033),(730,9335151508261589835914),(734,1135039063399309484),(744,9003105606939157668054),(793,2596428235151315378489095767769102),(794,9335169527061367193780),(796,9298280542513306992820),(802,648596970684858415),(803,12455204430959773276896615276848719843306304776439281962647584),(811,118211594494102),(815,2596457950851410630761258081255486),(818,1139543211641249949),(819,123159598211216),(829,1139544860908814445),(831,626471110608410154864590667915),(833,9335169527061702738093),(834,237503102304318),(841,213856219643910),(842,12282159242),(843,9335174031210079281335),(844,213308745809960),(845,1824007880823758854),(846,224851335921670),(847,224853617901608),(848,102816753819818),(849,1896072624640409638),(850,15704219723),(851,232760536037143348928926007322),(852,3547451),(853,2596457948433337590067969590444092),(854,216057524879400),(855,3547409),(857,3547421),(861,3318049),(862,218256548134952),(863,220455571390504),(864,216059672625224),(865,3187043),(866,3252579),(867,11745312907),(868,38689094494803009225408526),(869,3350823),(870,120409074057386),(871,218258695880776),(872,128658296430691),(875,12215238719),(876,2744623),(877,8486326530506415587462),(878,94018647244934),(879,120410617782426),(880,76473745654669618575777965),(881,851282596235452572),(882,36573585135081780064796704),(883,3547447),(884,3383611),(885,4722789854223926706202),(886,7505387898412236316570225952514151),(887,3416379),(888,13208332681418425950255),(890,136355885244595),(891,3285347),(892,3099395317538511470598),(893,222656742391880),(894,76171477045025600470523993),(895,103915929821352),(896,12322906983029065572432),(897,224306009833544),(898,972895730502123655),(899,3023183),(902,123708816728209),(903,3514703),(905,3187027),(906,1040449725516931207),(907,3383639),(909,38689869460746877603864623),(911,3514711),(914,13356005721448725102666),(915,45339441025420412311978046),(918,3514715),(920,986406530055225478),(921,2842959),(923,114852675792881974466011165),(924,11585037196439035723823),(926,3023201),(927,1094477526137757831),(929,63145348290971402350547985950191345693),(930,837771247530205330),(931,9003105606939157643476),(934,1035928531287302278),(935,35063091988392191936053318),(936,1508763056686776390),(937,9335169527061367455956),(938,264950604278852041718247383122),(941,36271648864101102147436584),(942,15436898479),(943,3416427),(945,3481963),(950,37480832969660159670714408),(951,824256598411174023),(953,1013431426757615773),(954,3481969),(955,15101198429),(956,1099011914909311159),(957,1859759),(958,17833685210871661313736710),(959,2353044269853599608671035514503206),(960,287236849716500806075570077743),(962,14429921343),(967,12766200861172890746906),(969,102814740267142),(970,2454451367624149564049094705676313),(971,3449191),(972,190773858123838),(973,4722848418613416312894),(975,316950433158366405037593706556),(976,14429905030),(977,594254744909292042318590443582),(978,15436791879),(979,9334894775043940892811),(980,230906032537662),(981,233105055793214),(982,38689869442725882091987006),(983,13577348635934797389872),(984,58491143595840570179890746128945889312),(985,702645114417979425),(996,954862089062776981),(999,1117015867252736089),(1004,8855401009271242760281),(1005,119857237205085),(1006,828762948898070675),(1019,1139531116342124698),(1020,4169432588352093552672),(1023,9150548930945954291766),(1027,747786514375139103323181146126),(1031,8265105217604838694970),(1039,599232500181689616071511916678),(1053,16980074653),(1055,9298122867041077305433),(1072,74962366942651357987012755),(1073,76471457997153916479946886),(1076,1099011914171326642),(1079,8486497688185728573640),(1081,1094495120471548102),(1082,95667176218673),(1083,1504264404458881094),(1084,14832836817),(1085,118761685925959),(1086,1135043461982617789),(1087,3383655),(1088,76473524289237686672859340),(1089,986407080079843475),(1090,12322934004627232448526),(1091,3449209),(1092,119311441690777),(1093,37783101309035418944151566),(1094,1657386792527921249),(1095,299616551934922587820161171488),(1096,13872496542763753201752),(1097,227057741840446),(1098,8966176068551625236614),(1099,38690090862203211029659704),(1100,38689205319407381120532512),(1101,38689205319405182097276960),(1102,3481959),(1103,316947410622438425180156444710),(1104,36574286196931022201487422),(1105,100617260548153),(1106,73148314112430563477078228),(1107,136355885326525),(1108,38689795660254834403434513),(1109,37480722275689318188646449),(1110,91277699689437103546294314),(1111,8855419025868775497821),(1112,235304079048766),(1113,38689094494807957900247062),(1114,13577366650333239312401),(1115,11142315338119512449038),(1116,1094477525801844870),(1117,118209782169742),(1118,73148498570861900012339334),(1119,4237642543515028428393852329292736487647207468),(1120,12322934004626560786446),(1121,118211527385238),(1122,83572548182049),(1123,1040450275608158358),(1124,837771247731761298),(1125,139104596893867),(1126,121504357154906),(1127,123709488234700),(1128,1139547611231568050),(1129,123709018415257),(1130,103914385932346),(1131,309517654397566396361548759069),(1132,1121530463808848073),(1133,14429659278),(1134,14429667481),(1135,123709622509772),(1136,37783101309054662612598832),(1137,132506252378321),(1138,3514721),(1139,3481935),(1140,132506252411081),(1141,3449143),(1142,3383643),(1143,833262149740863630),(1144,102814874558598),(1145,13208337187767973240879),(1146,86322065850502),(1147,3099395317540793450536),(1148,139103322218696),(1149,3481903),(1150,120406926311558),(1151,14698111110),(1152,3383607),(1153,3449175),(1154,3088727),(1155,38689426680315922522431502),(1156,3547439),(1157,12654745684133082873870),(1158,2810191),(1159,1040455772025438313),(1160,279805581965369823606683648017),(1161,139103053766856),(1162,8929174493463661822102),(1163,3416445),(1164,213310893555784),(1165,10335903790),(1166,12550496302),(1167,100616455241875),(1168,10537345171),(1169,12550611091),(1170,1139547611231617208),(1171,11745247375),(1172,842270997189091467),(1173,120409073827982),(1174,842269349062525062),(1175,73450729886136376067539078),(1176,102814740201606),(1177,12550627462),(1178,96217603424395),(1179,102816082477195),(1180,9298140851200600817696),(1181,1139547611231699122),(1182,10335953035),(1183,14698602643),(1184,3383631),(1185,2892111),(1186,1139543211977187537),(1187,3416411),(1188,886401642303830731208834768966),(1189,34760011924706101771681818),(1190,16644055165),(1191,9335174030110500782264),(1192,16644833409),(1193,1139547611231748312),(1194,16644055153),(1195,8929260079443331440723),(1196,133047014580307),(1197,133055537406035),(1198,13208413754460270542886),(1199,8634085096041432768608),(1200,316941969755201819257287737366),(1201,1053942928454271000),(1202,1135030266030686301),(1203,3383659),(1204,3449203),(1205,8486484158686758821927),(1206,3121515),(1207,2596435666117314768989716472004625),(1208,1094477526070509718),(1209,38690090808160015501213752),(1210,14429642890),(1211,102816753819802),(1212,15101264077),(1213,1918659564040838266886),(1214,32340684347767820887670790),(1215,3416435),(1216,91277847263391892178780174),(1217,824243403533066273),(1218,13651153631026661179442),(1219,120406926246022),(1220,8486511180284925698087),(1221,120960977617083),(1222,1117016417008984216),(1223,113643749955255696299327544),(1224,11476877451),(1225,1139531116342493384),(1226,14161232019),(1227,1117027414004408500),(1228,990912328639144083),(1229,11621966739224950030378),(1230,139104060407989),(1231,13355929156955450859567),(1232,129208120270962),(1234,35063092006408789468790858),(1235,38689574254271261716135983),(1236,93698170950976262201860146),(1237,945838393240854617),(1238,508960090381549630),(1239,14020088508102268911676),(1240,120960977551494),(1241,136905573990505),(1242,73450729886136926427553966),(1243,136349642858551),(1244,842273747646120104),(1245,12483674175),(1246,1035946125889290374),(1247,136904298930380),(1248,130872972157213357795311663),(1249,1013431426891849943),(1250,1094495120404078731),(1251,13577366650333239574576),(1252,85770296074299),(1253,11476779147),(1254,118211594215559),(1255,121510599164104),(1256,13208386729563971436582),(1257,136351858401432),(1258,1094477526070542490),(1259,121510196510920),(1260,9298280542513307254996),(1261,102261762416683),(1262,1090000867967975594),(1263,15101296841),(1264,139104059367485),(1265,123709890977992),(1266,1892398),(1267,113643749955257344492765209),(1268,139104060383445),(1269,7896026202252887867535),(1270,1139547611231781084),(1271,16913268865),(1272,79171347030041),(1273,1094495120471548054),(1274,133605831188693),(1275,1139544861244612796),(1276,1121530462063894697),(1277,136905573990569),(1278,118209782145162),(1279,1094498968359362743),(1280,111225640025575111036100625),(1281,123709823754385),(1282,1013427026764472460),(1283,38689205319407381657403424),(1284,38689094629935189986885658),(1285,8486331036855090684078),(1286,4612122917624525439038),(1287,1121520016703504534),(1288,1053963273782313164),(1289,130304812941480),(1290,1053937981860438171),(1291,120409141239986),(1292,7505387856700126030729720984199195),(1293,1035943925054292115),(1295,76171477315283363783172235),(1296,72846488431829688402452620),(1297,287236849347507371761057022026),(1298,13577312604388663763017),(1299,14698127502),(1300,1585329197751697440),(1301,54105001920977349363826743),(1302,84672462856331),(1303,8966176068551893532811),(1304,1585333595798052896),(1306,228707009282110),(1307,316950432568012044583183843357),(1308,8633918497494601515146),(1309,37783396492988639789695036),(1310,316950433269073898224575283262),(1311,1085466478122467473),(1312,15200693646216236204092),(1313,4722789853673566847002),(1314,1035946675981140168),(1315,13624361099),(1316,316949223531480426020239458329),(1317,118761685926023),(1318,1053958323832209555),(1319,1121523865061089449),(1320,75264635363109005894017224),(1321,1121520017039089872),(1322,623996742240588306150480822446),(1323,824243953288880161),(1324,75264487744112722557165768),(1325,12618090917005437370455),(1326,130307229155533),(1327,9335174031210012442829),(1328,13208413754460270772294),(1329,950360688727310483),(1330,1121529913046130869),(1331,37782510954696409776373792),(1332,8966135536155247419546),(1333,8117553791813956362419),(1334,1121530463808970968),(1335,1121523865061335251),(1336,9187514500331140169928),(1337,75264598406563314047271062),(1338,1163287),(1339,12765845008632473411658),(1340,69290938346567771454956415572857290778),(1341,12349530259),(1342,1058469622188753101),(1343,63143380714055553290371001503145754684),(1344,123709823844433),(1345,614085967264501865862003212471),(1346,9298276039463033012434),(1347,1121530461929537689),(1348,1139544312226996437),(1349,8486515702034347999432),(1350,1139544312227045589),(1351,15101239504),(1352,1139544861982859464),(1353,599229175598796675348692066443),(1354,12322934004627232448586),(1355,1228827),(1356,98417968832656),(1357,100953275899619970961358928),(1358,109411771653769707727052827),(1359,990912328303329419),(1360,990912328303599755),(1361,34760417753075723381850126),(1362,34760417753075723381850138),(1363,221199),(1364,1040456322989613266),(1365,9335151511563212128465),(1366,9335151511563212128460),(1367,103366643826845),(1368,316950432973898964300431056925),(1369,9187573055923462799573),(1370,3210111812980367835146),(1371,8634098644228005576842),(1372,37783101309060161110409278),(1373,119861331779735),(1374,133597307232307),(1375,1053937981860438159),(1376,134156727500883),(1377,68626344792006845190309010120823250970),(1378,69521278376646695999209622),(1379,968376736503939206),(1380,539789009958194154110284447776),(1381,1040449724778430602),(1382,120960976576539),(1383,9187573047126564462797),(1384,1094492920239800467),(1385,61147003124512628533347499552801423432),(1386,127008023134343),(1387,9187573055923462873301),(1388,1508769654561849426),(1389,27808651527893742229381134),(1390,1433706),(1391,12618009843415447429145),(1392,27506272508045244336586758),(1393,3357699280767241740306),(1395,198463056855046),(1396,34760602292582301121052759),(1397,1080987619922960528),(1398,10067517575),(1399,120960977551547),(1400,85222285721734),(1401,13577366650333239771233),(1402,9187564034979104710865),(1403,76473745650166570851860680),(1404,9335174027361318961352),(1405,118761685434451),(1406,103366642786331),(1407,3039579),(1408,118211594018951),(1409,118761685926041),(1410,139103053611165),(1411,10066550799),(1412,12766097210211606159434),(1413,132503232192657),(1414,9335169527061367455961),(1415,113652604392412726822567977),(1416,114852565094406983399596124),(1417,8929206035155875692742),(1418,118211191816345),(1419,118761685459015),(1421,1139544311555875029),(1422,1139544311555596466),(1423,1504253958830006342),(1424,123624987904019421229932562),(1425,6937420966373282454330931436748870),(1426,118207567044679),(1427,8523368657785053659340),(1428,1040432131183132807),(1429,14698373270),(1430,1058466873409224843),(1431,12617998490),(1432,76473192009122789901680778),(1433,76473524203656097062863002),(1434,1932103070188789786),(1435,1089975025887764626),(1436,73146911988722182323912850),(1437,8929066404872709161106),(1438,9335115471767922434203),(1439,11437787504121840328726),(1440,8965959886421984624774),(1441,846779546028187787),(1443,8929282601297611768013),(1444,10537255051),(1445,132506252443860),(1446,128108205834441),(1447,73148646126798443791212718),(1449,132506252443863),(1450,1089990971021205705),(1451,8929264583050610270409),(1452,1666466566462398514),(1454,73148646149317537614151818),(1455,73148646153823890047664332),(1456,1094477526137757862),(1457,1139514622124392616),(1458,36271648796553706417479720),(1459,14698127510),(1460,1139544862318362829),(1461,8929061901822569136274),(1462,1089998115900416135),(1463,111834825621627465345155122),(1464,136903762043084),(1465,1040450275608289415),(1466,12987070831177098764368),(1467,9298280542513307295960),(1468,9298280542513911234761),(1469,103916265373864),(1470,1139547610493149365),(1471,616564265785070719723181252782),(1472,1139539913106481325),(1473,1139547609687875765),(1474,8929070911221921120426),(1475,1135044011537080521),(1476,139103322202328),(1477,38689906390261073732845630),(1479,968376736504135827),(1480,1139539913106366621),(1481,1121498024323219628),(1482,1121523315305275561),(1483,1121523865061040297),(1484,5111783788315420822729688700616904),(1485,8966176069101918019757),(1486,8892393620597372199057),(1487,1008891537675518010),(1488,130306826453197),(1489,9335174031209609765079),(1490,2974049),(1491,5132066197314388150353245138157755),(1492,986403230916870298),(1493,1094478076094898330),(1494,1121529911972421813),(1495,11437499272096421175334),(1496,76473745663681218024734920),(1497,76473745663681217957617864),(1498,123709555286215),(1499,15101263965),(1500,9335174029561080512725),(1501,9187564044322335940742),(1502,1121530462131069129),(1503,76473745636648624875774153),(1504,1121523865061097589),(1505,40378910957826702094111176657683841050),(1506,8265136760399987286172),(1507,767558189680284468151704805398),(1508,36272091640008665385730100),(1509,1094493471136735379),(1510,1121529913046376658),(1511,1094493471136465043),(1512,851282596369686674),(1513,1094477525197996179),(1514,1121530463137759433),(1515,15705333935),(1516,1089990971155439762),(1517,1121514518809747640),(1518,9335169527061703000269),(1519,1121530463137489065),(1520,626472622208523650349258932396),(1521,9150593986187239162008),(1523,12618090910408166268950),(1524,12618090910408166268998),(1525,111225898316026437949849648),(1526,8965964399367460831366),(1527,12282183827),(1528,1139547609419407541),(1529,131955691233424),(1530,9335174031760506552529),(1531,139104932864208),(1532,32342566118351713927315536),(1533,9335174027911947329752),(1534,2974031),(1535,7932933216593492770967),(1536,15975159621799385546774),(1537,8634067138825179275468),(1538,139103322202320),(1539,1121523863249158325),(1540,8929075414271926919334),(1541,12282175630),(1542,1058448728715903115),(1543,123709890822301),(1544,120410617757883),(1545,102816485294234),(1546,2332717292293872877564855278870554),(1547,9298276039463033053394),(1548,968389380887666823),(1549,981904030141407378),(1550,1139544860908757171),(1551,12550643854),(1552,1630361895557619754),(1553,1094478076094660755),(1554,1139531664621707437),(1555,1121529913046163637),(1556,63145469517485573163278127267844948048),(1557,1630362445917298730),(1558,118761685434503),(1559,103366643761299),(1560,9335146996416430424203),(1561,9298276030114432434290),(1562,1103514961828012178),(1563,15975159617400802197518),(1564,1008921229120831632),(1565,73148055835457595490033799),(1566,98416425255046),(1567,8966135548799832473746),(1568,114852675792886373519163437),(1569,8486488680432355401862),(1570,1094498968963571890),(1571,1094498968963571893),(1572,73450582456316567458594962),(1573,8929066404873044705419),(1574,14429569159),(1575,1630427866859126826),(1576,14429937811),(1577,1612398074918617126),(1578,1040449725651321031),(1579,599232499111769452597506089134),(1581,76473561110659443088392348),(1582,42041784876348427154792627861454028955),(1583,111829918476942290041921591),(1584,136905573081177),(1585,1878064824006098994),(1586,38689094494803559316799526),(1587,1504261105521393734),(1588,128107534688406),(1589,1035946125889290383),(1590,599232499111764944048062873743),(1591,80274080784518),(1592,120410684416142),(1593,599229175598864247485581377675),(1594,963870386017198219),(1595,4929195051092053009790322181734556),(1596,101167352037514),(1597,1089992620221554834),(1598,1008885488952279121),(1599,11585118260682304167978),(1600,1139531665762648237),(1601,1058448728246075526),(1602,1121530463204548777),(1603,13577366650333306880080),(1604,7932933217693809836183),(1605,827016490277817630130642173966),(1606,120409141239978),(1607,11745280135),(1608,11745304711),(1609,14698094739),(1610,1562800753113382926),(1611,13872496542763753201720),(1612,103366643761291),(1613,1089992620489990290),(1614,133055739748507),(1615,309519165923762275976738906126),(1616,124258908258418),(1617,213862662881379),(1619,6899911046515666509959),(1620,995413729243398294),(1621,117655462436947),(1622,11208409223),(1623,1135030815786868892),(1624,1135035757280059467),(1625,123153423212631),(1626,12282183833),(1627,134154512908402),(1628,12550586502),(1629,11745337483),(1630,11745280145),(1631,76473487157030168680571050),(1632,995415378779332754),(1633,1053962723422060682),(1634,842273747109109913),(1635,38689574254270711356317722),(1636,8043483056850581823569),(1637,8043618171440365453447),(1638,1035928531287228550),(1639,3247018815225808371782),(1640,73450914547254989904601288),(1641,75264598406562216347639958),(1642,73146948904731627220058258),(1643,102814404690054),(1644,8265123232005697019962),(1645,13023838216884811079694),(1646,842273747645841542),(1647,106389936675054052161749017),(1648,14429692051),(1649,8966153565944704819334),(1650,118209245298823),(1651,968374537145409671),(1652,599232500034174211926862971030),(1653,14429937839),(1655,1103483076057931942),(1656,8966104026349072146571),(1657,80274080784522),(1658,9799082127),(1659,16175153379),(1660,14429905050),(1661,1974499),(1662,73146911988722732079726738),(1663,9298172442927037055132),(1664,1139547611231781052),(1665,76473708765686721662124212),(1667,9335151511563211866284),(1668,1139513522210095274),(1669,15705268371),(1670,1135028616763613340),(1671,123709286916241),(1672,1139540462124204220),(1673,9187564045973885362352),(1674,1139547610761617589),(1675,1085491220020134100),(1676,132505379938449),(1677,599232500292505206097327055048),(1678,1139544860908757149),(1679,6604510890821396422682),(1680,1121524415823773900),(1681,9335151509361906786461),(1682,103367622207080622914215958),(1683,8302021236950171861131),(1684,123709555376328),(1685,1049465171511795922),(1686,626471413208890032881357258924),(1687,12282282131),(1689,1008925627905581208),(1690,10268844167),(1691,1080994218401956011),(1692,9298276039463032750258),(1693,73146875099735434166681735),(1694,120406858768467),(1695,13208386729564038815782),(1698,16174759999),(1699,828762948495360138),(1700,119860794843274),(1701,1094475876802994314),(1702,103916131229846),(1703,101167351849095),(1704,12282208403),(1705,1094498966211616915),(1706,136903225057464),(1707,284758551638698846532672381015),(1708,10537361498),(1709,968375087236792467),(1710,4929066279031579836464804787617818),(1711,136901614297260),(1713,75264635254996223537774744),(1714,9003105611335123452051),(1715,846779546028318867),(1716,287236849716500806075570118703),(1717,1139547611231748280),(1718,1008926170479853643),(1719,232756908632441156741873614862),(1720,1094495120403939478),(1721,1094502817254269129),(1722,1094495120404390089),(1723,1909594969065898043),(1724,10335936647),(1725,93694038682141518159069203),(1726,134705208270977),(1727,100953940049925980071526414),(1728,131951059410991),(1729,109412398870107956040917039),(1730,1099011913835569335),(1731,124806113878154),(1732,37783101309054661404524561),(1733,96217603448967),(1734,1824026575072108616),(1735,12617998493),(1736,15089702393262884872232),(1737,1842038771873669164),(1738,842259452384067718),(1739,11745312913),(1740,1914089222441812010),(1741,106390084321065885076029457),(1742,10537279627),(1743,8965959893568541810823),(1744,227057741840443),(1745,38689795628729638756794400),(1746,37783101309056862575353898),(1747,1013428677441200273),(1748,8966135553199758000274),(1749,517286689427102108695301729244003095109658),(1750,123709555376273),(1751,12765583798204147130397),(1752,136905372737756),(1753,132506252443801),(1754,123709823328401),(1755,1139547611231649980),(1756,38689869402176441069002778),(1757,14314948153214964662301),(1758,316941969976580762539573641245),(1759,11437526291494759424041),(1760,1089991520709730487),(1761,136904298856605),(1762,109411956121223638827786285),(1763,1139544860841803964),(1764,950361788171845811),(1765,139103322177736),(1766,1089998668676251814),(1767,131957100691503),(1768,139104060121269),(1771,9335174031207529119901),(1772,626472924366146514227314466984),(1773,1139544311555612853),(1774,8965959893569615552647),(1775,8929061902373466005673),(1776,136904298438801),(1777,136904298954956),(1778,136904298954897),(1779,139104932864145),(1780,1121528813467705501),(1781,123708548259985),(1782,9298276025712023183453),(1783,106394622792077815088644128),(1784,13208332681419566800943),(1785,131951059804241),(1786,75264635291046463315312792),(1787,76473745663672971553325268),(1788,8633778846318163615771),(1789,1139543211641364653),(1790,16106922065),(1791,9664061455),(1792,11142481972954992599078),(1794,1139547609419653304),(1795,9187564034979037544632),(1796,6789217056979600720008),(1797,126457260597387),(1798,9335147005211651268781),(1799,2139948428184489377798),(1800,1053928080819183644),(1801,108203325485551235583762519),(1802,1121530463137374361),(1804,9298212975316300472413),(1805,9003105606937009922230),(1806,132503030833168),(1807,284752506234715910802440798214),(1809,108203104088588605979025455),(1810,316949224343182218854067060792),(1811,7785102518687781052478),(1812,500916914189722930056368819820648800321576),(1813,15200680128819680215100),(1814,109412029912708484048576559),(1815,7140022271286031101436025530712096),(1816,8486186877131357364311),(1817,4612194978517702344766),(1818,14429913271),(1819,8855139800492855271457),(1820,4868164588112561889132734195630142),(1821,103366643761309),(1822,8486470663287348846742),(1823,316949224232528776009641082936),(1824,14698029195),(1825,1040432681274458250),(1826,12282110087),(1828,14429905038),(1829,118209782104209),(1830,1094495120403906699),(1831,9150566911255912357917),(1832,968374536876720262),(1833,14698340499),(1834,73148498426729119146492050),(1835,1950091627960090650),(1836,73148092724462484783751307),(1837,11142315338119512449041),(1838,1085497266528452713),(1839,1085497264380387409),(1840,316946806048848149575692058638),(1841,127005942538378),(1842,86321461862534),(1843,73148720008353628869181578),(1844,8117553800061904306330),(1845,846820508149126330986011484182),(1846,981886983818363026),(1847,1094495670428688586),(1849,968376736571383955),(1850,14429904959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bf23fac79b12c5 0x258a37ec7f5096e 0x140c37e87f5096a 0x11041eb8243064a) (w 0x117c07989ab0db6 0x1d7c05684b3088a 0x52c4dd87f3146a 0x52c05684b30c8e)) (q (w 0xba056c02f0b86 0x2b605684b38b7e 0x3b425aca1b1379 0x20845f782208a07) (w 0x52c4dd88b10e3e 0x88428180088443 0x33a44d54221815a 0x113441080f30882))) (q (q (w 0x52e0a58221088a 0x8861308a1b0c19 0x52c29585038012 0xdf2056c4b3015a) (w 0x170c017414b8722 0x2b641180ad0c8f 0x31ca37ec5bf1051 0x37023fac00706f2)) (q (w 0xc9458a485999f2 0x1d7c376882890bb 0x28d42df84b112d2 0x209c4168a070f52) (w 0x216642c80ac8ddb 0x10ac1bc87311041 0x2e2c29085331052 0x12c425484ab07ae)))) (q (q (q (w 0x1e443088a070c82 0x22c438f880d1b42 0x25a44168831054a 0x21644dd88270f52) (w 0x2f453142a5815a 0xbc2e182a48a67 0x9fe13f8c1c854b 0xbc15286ed0159)) (q (w 0x207a152c8591376 0x113441084451106 0x170c0568859054a 0xd8400442a5805e) (w 0x1c7c3d2842a86c3 0x26ec410844d1162 0x1cc649a80088ddb 0xfd41b086470dd9))) (q (q (w 0xa9425483d707f6 0x229c6c24647815a 0x97c1b082eb07f6 0xfd4079843c8ddb) (w 0x281c222844d1042 0x12c405682a5103f 0x191c37689bb0c8e 0xbc2e180ad054a)) (q (w 0x2cc44e2867e8c8f 0x19fe12f89d50b7e 0x32c255804702cd 0x22c438f8821085a) (w 0xf5c33f89bb07ea 0x208422680090952 0x191c25483fb07ea 0x1bb601780ad054a))))) (q (q (q (q (w 0x26ec37684b1103d 0xa94323802f0cfe 0x2b601785c3015a 0xa9605681351262) (w 0x2082323c0f31041 0x1f8a33fc44d117a 0x2b22376c831098e 0x23d4152802f1a8a)) (q (w 0x1f8233fc67f015a 0x5440d8811182a 0x26f2408c8211592 0x48440880bb0166) (w 0x2cc05d89ab021e 0xa9615280ad0cfe 0x19fe15288fd0159 0x2b433f8007130d))) (q (q (w 0x38b441642a5854a 0x19fe4148827101a 0x2b44ff80bb0f25 0x1faa3c9c52b054a) (w 0x90c0918cd9198e 0x14040048da91023 0x281c25c810f0a56 0x11344dd87f31046)) (q (w 0x228c712481b9042 0x2cc05d860b0c1e 0x14ac4dd881b0172 0x2b401785c31042) (w 0x1b6a40dc793054a 0x43c07985031022 0x39c25c87f30a56 0x206c056810f01e6)))) (q (q (q (w 0xa9441189bb0a02 0x39e01785c30f26 0x39a281c0b91aa5 0x1292073c0ad11fa) (w 0x39a3c9c3d70962 0x2b4152852b0a06 0x106452240ad8966 0x2fbc4c1800881cf)) (q (w 0x295c66642a5815a 0x3082259c0ad054a 0x208c41488118a42 0x5b43db481b905a) (w 0x59403c881f8fc6 0x295c00480b30242 0x2b625980ad054a 0xf9470f42a5905e))) (q (q (w 0x216612481848967 0x30ea451c0230881 0x16ac54848bd800a 0x18ac4344931863a) (w 0x119455d8a8490d3 0x189c528493588da 0x9841fc860c92c7 0x261e12e8b309307)) (q (w 0x268e003813d18e5 0x12924d5c0ed1885 0x75c16d49c586ee 0x28ce5c383d4943b) (w 0x2b4252bc137153d 0x27f6297800913fa 0x28421fbc3f71331 0x4d44944999938a)))))) (q (q (q (q (q (w 0x22494cac704be 0xe6458649c58086 0x3942531c46d11be 0x2e6421c4a9f9c96) (w 0x222e036888a958f 0x2bb2564c139165d 0xfcc5084ad181e2 0x3ac5e74ae58642)) (q (w 0x2c6609b8b2c95db 0x181a596cc5510e5 0x10ce32a89fb0866 0x29c25a2c9e30a31) (w 0x29c62368ab307de 0x182e209841f0c15 0x592559c34f0875 0x3244494b5181ba))) (q (q (w 0x2e364db87fc96b7 0x2e66346868710d9 0x11025e7c39106f5 0x2ac25f2c01d0032) (w 0x20a441885990d12 0x32441587e31046 0x1a1c344886a9563 0x11045f2833e982b)) (q (w 0x25ca60ec0f31176 0x20bc3e6882508be 0x13f261dc0c9171a 0x3243cc4aa7954e) (w 0x46417d86a68f33 0x26ba621c36d0192 0x1e742c284fd05a6 0x22c444987630e5a)))) (q (q (q (w 0x166434480151aee 0x35ba169c36d0192 0x2a7427e4c5580da 0x2a764b388ed06da) (w 0x13ca62cc8e9181d 0x34344bc85c110de 0x5468f8bc289e7 0x313c61f486f8192)) (q (w 0x2f0e51a83d70ebe 0x316467d89f519fd 0xc7418f84ea989f 0x161c55e849498e7) (w 0x1ba41b681d70e72 0x1ba6064896711da 0xee40368cdb0a1d 0xf5c50649678192))) (q (q (w 0x33ec7138c3e957b 0x12c44b387b71c96 0x1fcc4f78aed002a 0xdb441282cf0b86) (w 0x2c22652c8231052 0x1f343848b03128e 0x324036816f09fe 0x545e18a0c9613)) (q (w 0x1edc72580c9059e 0xdb40eb8ca51612 0x1fcc4118829104a 0x27bc57684b10b86) (w 0x1f32506c5bf189e 0x32466f8a9b01c2 0x17047138a449613 0x31cc00a84b110ce))))) (q (q (q (q (w 0x283462789ef109a 0x62c3644a0d8b7e 0x15c452746c98192 0x251c27e88289787) (w 0x313e0648015146a 0x329641582d31051 0x1aaa663c4b1141a 0x332c19f46ab8192)) (q (w 0x3cc2208d0d183a 0x5845f288f49997 0x23d60798ccb02ca 0x319a665ccc71045) (w 0x1e7421d8941064a 0xedc35589af07ae 0xcfe616833e8d57 0x30b617d811910dd))) (q (q (w 0x1f8a666ca0d1055 0x30542588cd9985a 0x328c0c34cdb941a 0xd0414689191947) (w 0x17143fe8827181e 0x19ac33485a10c36 0x245c2bd85f10962 0x543d48797146a)) (q (w 0xd5458a428d8192 0xd561578b8d01c2 0x1c0c48c8ca30d3d 0xd5471f8643081a) (w 0x171441385550766 0xbe43fe8c0f0682 0x15ec2f8828d05ea 0x224c3c887711996)))) (q (q (q (w 0x283460a87a90f2e 0x336c2718ccd002a 0x153447a428d8192 0x28341678aed051a) (w 0xd561e6851a851b 0x2c22146c28d105d 0x43c4158825076e 0x22c4472870f10de)) (q (w 0x2c3a1d9c0c9002a 0x223422a85a30cc2 0x15541db89ad09f2 0xbd44158827104a) (w 0x23943b887910766 0x32400a88b11126 0xa342e2882f182a 0x208c6658a0d0962))) (q (q (w 0x138c6908650851b 0x171466343b389be 0x29445de8dc28a9b 0x1ff416884968b43) (w 0x10ec06580f307ae 0xd3c4618669055e 0x168428d860f1aaa 0x5451a8917128e)) (q (w 0x30b43f18c0f0192 0x245c53f42d18962 0x168e0648015146a 0x10e431488dd018d) (w 0x43c1cf85a305e2 0xf5c209849709d6 0x251c2588aed148a 0x31cc2778015146a))))))) (q (q (q (q (q (q (w 0x2834146854d05a2 0xd343ad428d8192 0x271c2858af3036a 0x2a741db87350ee2) (w 0x20ac41488250b32 0xb4606482f505f2 0xcfe079833f0881 0xa342a6c6891055)) (q (w 0x3246d0428d941a 0x19442a286048b47 0x107c3adc43b0cd7 0xa34411486f8826) (w 0x19642e481a4851b 0xa361468830834b 0x23d652284131a51 0x2262438cb9910e1))) (q (q (w 0x253466c48998192 0xa34258882308da 0x313a506c28d0ee6 0x384528c9ef152e) (w 0x106424585c50962 0x208c1468a0d18e6 0x1ba4715882a94ff 0x208c4f282d11052)) (q (w 0x171453f863d0b82 0x28344f784b10a62 0x2aec528882285a3 0x209a528c52b150a) (w 0x54412882b0cbe 0x197e06489ef088a 0x5443589ad10a9 0x111425885bf0cbe)))) (q (q (q (w 0xa3420c84b114a2 0x181232fc2d1141a 0x1e74334860f157a 0x29461b680150dd2) (w 0x174306827d0f91 0x5bc08783d70f6e 0x545338c4f0f36 0x20a43e689ef104a)) (q (w 0x20a452882f10192 0x27bc2e187f3104a 0x10642778ca50a56 0x283432f847505a2) (w 0x208c258828d088a 0x9f64d6882a80bb 0x111400a84b10b7e 0xa34506805d104a))) (q (q (w 0x241eb8b0080bb 0x267a146c0c9092e 0xedc42342d18b32 0x1f261b687248cbf) (w 0x1faa02ec05d1061 0x32400a879b05fa 0x10f40798c3e8fd7 0x251c3f54a0d95da)) (q (w 0x1fae0648015146a 0x1b8e2f786e30ce9 0x294626e88e30a35 0x10ec1eb87eb1045) (w 0x2c52533c51b069e 0x299a53fc8d3069e 0x17427288f90962 0x25564aa882a94cf))))) (q (q (q (q (w 0x2552072c33501c9 0xcd602e8a6714a2 0x3cc09f8e0b0881 0x1e6c4144a67983a) (w 0x12c455ec823153b 0x12c454e4b0992a2 0x2c3e1eb8b08953b 0x542e0852b141a)) (q (w 0x1f9a5ccc335059e 0x46419287ed10ee 0x1c3c1eb84fd0876 0x28d445887eb128e) (w 0x20a4064836d002a 0xcd425889511046 0x254454e4b999732 0x13a42738b2707ae))) (q (q (w 0x2e6419a8823002a 0x545844a9d80ba 0x14ac50683d7066a 0x183219ac2cf153a) (w 0x10f4506cc3f016a 0xf5c43d895c953b 0x20ac3fe82fd0316 0x324413882f0fc6)) (q (w 0x1ea43cb8a35128e 0x1f8a43dc0c9002a 0x3cc21e83d705fa 0x28d44a385bf10f6) (w 0x5425885c70fe6 0x21ee06483350b8a 0x21ec584c5bf12a9 0x1394412487b866a)))) (q (q (q (w 0x208c43d805d1733 0x2ef618e8bc490f7 0xba5e2c5bf1055 0x32472485bf17ca) (w 0x1c1607a8704983b 0x313e1218e570e81 0x115444688ab0bc1 0x13e41db89ad0aaa)) (q (w 0xbf43f787ed0fd2 0x22c439a87710e5a 0x208c06480151126 0xf5c20984ed0702) (w 0x16fc2e28bbd148a 0x2c242bd865d0962 0x21ec280805d066a 0x30ec42e853e89f3))) (q (q (w 0x20ac3fe85550316 0x171c3f98827105e 0x1ea43cb84e90a02 0x16fc2e28b09183a) (w 0x17419a887b09f2 0x194219ac0c9002a 0x110227cc6250aca 0x32222a3c0f30a8e)) (q (w 0x151462d84410502 0x151c464893b10d2 0x18944fd8651124a 0x2324303454595da) (w 0x2bb42a2852b14ce 0xb3c5de89250c4a 0x151602e833509f2 0x34ac30383f90e89)))))) (q (q (q (q (q (w 0x2c142b58c690a56 0x194449282cf0a8a 0x151602e83350c4a 0xb8416485891ba1) (w 0x16fc21c42c981e6 0x171431284f9177a 0x1596348882a8a8f 0xb222c4c8c51049)) (q (w 0x2c141a98c69162a 0x24942a2854709d2 0xcd4312865113f6 0x11ac47c42c980ba) (w 0xf5c2e08ac4866b 0x38425889510fd6 0xcd420c8bbd0916 0x208c164805d059e))) (q (q (w 0x1745cc85458b7e 0x147c5068ca88a8f 0xdb43cd858707ae 0x12c4167882903ae) (w 0x32400a8a350ebe 0x270404587b68e8b 0x20a443080f31c96 0x281c472850b0e8a)) (q (w 0x170c3f986851162 0x544a88889088a 0x139427480c90962 0x1514164805d0a8e) (w 0x20922a2c5bf1046 0x5413ec4b104fa 0x17419a8545088a 0x2f5c49d45458592)))) (q (q (q (w 0x1aa43f982d90486 0x13f4353872f03ae 0x21443f38d6d0232 0x31da2a3c0c908da) (w 0x99432785710b86 0x181413d83f90dc6 0xb3c2e0852b1276 0xe5c02e862518b6)) (q (w 0x11b420c84ed073a 0x1cd2327c2c90a8a 0x37f428546e38dd2 0x20a2374c0c90aca) (w 0x384424a46e38dc6 0x14ac30283d705fa 0x23b437187f30b92 0x111432786e90e6a))) (q (q (w 0x106462d82f10a8e 0xb242a2846d0c4a 0x151e06484b100ba 0x208a327c1191585) (w 0x11c402e8b050a8e 0x20922a3c2c90a8a 0x32432746e388da 0x16fc37487350fc6)) (q (w 0xbc431284450dc6 0x189420c8c5b1046 0x11b4258805d0a8e 0x11c458282c90a8a) (w 0x17602e82c90a8a 0x1e6a164c94d1061 0xf5c2e185459376 0x1de412f8a548a8f))))) (q (q (q (q (w 0x13ce27984ee8c9f 0x170429585471509 0x151e16484b1102e 0xf5c32786d70e4d) (w 0x14ac54289350b86 0x13cc20c85470b82 0xb24277805d0962 0x1e7c41444f38192)) (q (w 0x32416488311056 0x2cbc4a38a768a8f 0xbc44148a3506da 0xb2425886d70a8e) (w 0x3cc59445478192 0x151c12f8c51153e 0x151e02e880d0b92 0x89432746e389e6))) (q (q (w 0x251c087828c844b 0x28d449b816102ca 0xfe467f82e5126a 0x8942e580c9150a) (w 0xb2427786e30a56 0x12c402e84f3101a 0x10ec2a48a44844b 0x89420989f508ca)) (q (w 0x2032112c4ef1a1a 0x104c545428d80ba 0x25c4451892e89e7 0x209c5c68e3e8dc7) (w 0xb24172882f1056 0x367c00447278192 0x1c9c0798a1f02ca 0x314467f844508de)))) (q (q (q (w 0x13cc14685bf09de 0x343427782250b8a 0x305443842259046 0xdb403683ac89e7) (w 0x1c9e06488290f6e 0x34342368a7119fd 0x31523a2c22509de 0x20ac3db836d0776)) (q (w 0x1e7e0648d811052 0x258a3f4c9290011 0x1d1467f846d10de 0x13bc112846d1a1a) (w 0x1efc0c587b4844b 0x1d161b6896689df 0x1eda3dacb4317d9 0x28e23a2c8290e8a))) (q (q (w 0x3d44b847eb9172 0x151440b485d8346 0x21a63b98c588a8b 0x1b5c587486f844a) (w 0x170c2a2886f0c9e 0x12c41648a8507ae 0x170429589f500ba 0x193e2368c588a8b)) (q (w 0x36740b18c5119e5 0x12c43f988250e8a 0x49432789ef0b86 0x21c62a2828d044a) (w 0xbbc61e8d9d0b11 0x58418380f1157e 0x23744388163165e 0xa3432785c3024a)))))))) (q (q (q (q (q (q (q (w 0x29ca2a2c2250a8a 0x49446e464f9576 0x15162a2882290e3 0x151a43dc46f0a35) (w 0xccc0d245478a8a 0x2c9c2ff8c0f0ad6 0x137c271846d0766 0x1f244b689ae834b)) (q (w 0xcce42b885110a6 0xece5a18d950f69 0x31e004812b018d 0x2eb406381291845) (w 0x2b545b8839f08ea 0x8942a3880d1552 0x180c55740c780ba 0x174112880d018e))) (q (q (w 0x20a4355882a818f 0xccc4f781299062 0xa9a26fc4b10a3e 0x1aae12f8d5f0332) (w 0x31440048d9d0f45 0x137c22283330192 0x1aac36b82f113de 0x31c183830302fe)) (q (w 0x8940d2851f101a 0x151c258805d0a8a 0x2c040b143338b92 0xccc0018a390c06) (w 0x17440680c7029e 0x2032063c5c9044a 0x4a441243339b1e 0x69419982f113de)))) (q (q (q (w 0x19a441841298962 0x60410c86d3122e 0x36042b6860f0aa2 0x2aec6ce817f0c0a) (w 0x5843f58069086e 0x1fcc61389ef02c6 0x193c4ff43338dae 0x66c2a8443784be)) (q (w 0xccc19c817f0ada 0xbc40a78307086e 0x203461381291b1e 0x151c0d285c9018e) (w 0x1514112805d0962 0x49417f40c79046 0x1f41138b408253 0x172c0928c1f0d8e))) (q (q (w 0x1514063805d101a 0x153441840c7844a 0xbfe62880088337 0x31a199c5c7018d) (w 0x29470744df8b7e 0x125424b829b06de 0x10ec22083d70196 0x62c4ae8325065e)) (q (w 0x20ac413882f0ffa 0x1ea44a388eb0f2e 0x13cc0a084b1146a 0x1b5c3f980c90ee6) (w 0xccc43785c500ba 0xd821b7c225018e 0x303c5e5870511e2 0x8941b785c50ee6))))) (q (q (q (q (w 0x39a1b0c28d018e 0x164469c40e78826 0xc0e17582ef0606 0x2254094cbe50251) (w 0x291418186030b2a 0x39c09288710916 0x39c275839d0722 0x1714639828d044a)) (q (w 0x3612181c361018e 0xbba1b0c413083e 0x1fc21d81e90c02 0xd540b08019069e) (w 0x49460f85a11b86 0x23a42368c0f034a 0xa34199846d181e 0x69611280c70606))) (q (q (w 0x16540f481290011 0x291421c83f90bfe 0x111436b827c8253 0x17fc21c41298252) (w 0x16fc094427d948a 0xe441ce8303044a 0x39c275828d0b8e 0x31c0d28c730b8a)) (q (w 0x2eb44fd8d628253 0x26b2199c413083e 0x171c4dd833f088a 0x204c26f88190962) (w 0x31c2e28c7300ba 0x165219fc1a50252 0x9f45e580f51906 0x53c4ea427d8dc6)))) (q (q (q (w 0x9f421b859104a6 0xe441ce8c73044a 0xd8427585bf0b8e 0xc0c0d285c50252) (w 0x208c063c33f018e 0x53e06487a88253 0x696094833514a1 0x172436b89551579)) (q (w 0x12c419a8b2707ae 0x4a40d284dd09c2 0x1b9c0658b3e844b 0xf5c3428ca90c1a) (w 0x20a406484b10f36 0x138453f89b71046 0x4a447c852b12aa 0xb943fe8225034a))) (q (q (w 0x28ac0b041a5851a 0x251c27e810f1666 0x12c43cd83d7146a 0x2c0c3e642258192) (w 0xf5c4d6844508be 0x20bc412882b0f36 0x254425888231052 0x59213ec5c1034a)) (q (w 0x26dc181c0e118d6 0x12c43cd822507ae 0x4a441189511052 0x1ff414681a504fa) (w 0x18ca0d2c28d05ca 0x1edc6c083bb00da 0x15541aa82259056 0x20ac47c83350316)))))) (q (q (q (q (q (w 0x1fcc4aa8827105e 0x6942e285bf0b8e 0x171c36b87fd0252 0x1b143b5427d834a) (w 0x14f444685270b4a 0x1cec117887f0eea 0x155451487f90e6a 0xe042df818b1056)) (q (w 0x39c2e384ed0fe6 0x4a432e85f10962 0x20bc4138bbd0af6 0x34d465c433f904a) (w 0x5b43e687b701c2 0x1ff4412833f02d6 0x6942e2828d0fc6 0x20ec094416b84fa))) (q (q (w 0x1cd20b5c28d02d6 0x324504416d96b6 0x9f623684f8834b 0x5820e0c1c10389) (w 0x317421c81c59576 0x17242958b1b0c0a 0x2ef4312828d0b86 0xcfe094816b04fa)) (q (w 0x181462e81c50865 0x170467d80e7038b 0x5ac1468bbd0c4a 0x106419943618252) (w 0x71c67a80948667 0x150c0bf8d6b0482 0x1ecc3a28822812b 0x1fcc04a88250aca)))) (q (q (q (w 0x35941b081c50b96 0xc24182833f0962 0xe7c1cb862518b6 0x9f4146833309da) (w 0x316a04ac12902d6 0xa3407381c596c6 0x2ef4094816b0c4a 0x1d6c20981c48483)) (q (w 0x24944fd82c50482 0xa3413e809508ea 0x256094816b0c4a 0x716094827d02d5) (w 0x20943d987f91055 0x154c0e5809b1b02 0x72e1cf83970962 0x1f343db86b300a1))) (q (q (w 0x209437487410fc6 0x43c09a80090016 0x314422281ad05de 0x209c37389a880a3) (w 0x209437487410ffa 0xbc436b80510486 0xabc0e3809b088a 0x7042c881cb1ad6)) (q (w 0x171c3f984b10b7e 0x11d4276839f072e 0xc14184817f13f6 0x17145de80e718b6) (w 0x254170828d038a 0x1460b581290c4a 0x404004812b02a1 0x10cc1318c6901ca))))) (q (q (q (q (w 0x341c295820d1276 0x19442b5856f1bae 0x256312830b16e2 0x16b42c786a102fd) (w 0x375c4fc809505c2 0xc2c582862509d2 0x13a427384e5174e 0x4a4146816b00a2)) (q (w 0x94c38286dc80a3 0x229c47c83351756 0x125204ac9830ef2 0x396064836d192a) (w 0xcd442e8bcb0fd1 0x14409480950a56 0x33144e94095851a 0x12400481ed0e7e))) (q (q (w 0x1de44538bab04a6 0x4062e18cfb1306 0x1265d5804904a5 0x144146885d0fd1) (w 0x229c02480088257 0x14ac2e5877919ce 0xa34080825f0256 0x15244de410180a2)) (q (w 0xfe406c898313fa 0x404002800710c2 0x24ba04ac051012a 0x171c0798971195a) (w 0x14414680950b8a 0xc24355817e812b 0x21740048049060a 0x3663128d8507f2)))) (q (q (q (w 0x357c4928abb0551 0x361406c852b1c1a 0xa34312869704be 0x1460948051012a) (w 0x14452280e71a35 0x366064842a812b 0x1432073c0c90a21 0x32424b41018192)) (q (w 0x4ae06484948253 0x142a0a8c0c90a1d 0x324217416b8192 0x71606484308383) (w 0x126a0e3c0c90859 0x3241d441cb8192 0x90606483aa841b 0xeb213ec0c9074d))) (q (q (w 0x324503428d8192 0xb8606484f0858b 0x22ca199c0c90f29 0x324524433f8192) (w 0xdbe064889686c3 0x28d21c8c0c90d09 0x324458439f8192 0xea606487aa874f)) (q (w 0x2c821d5c0c91445 0x32452143ad8192 0x10b60648b228857 0x1aa217c0c90e85) (w 0x32458f406b8192 0x10ce0648a9a8863 0xdca21bc0c911ad 0x32464543738192))))))) (q (q (q (q (q (q (w 0x1256064889a8917 0xbf218bc0c9062d 0x32455c42fd8192 0x126e064889e892f) (w 0x223a26fc0c91715 0x32445044e78192 0x13c60648d6e89d7 0x1baa279c0c91475)) (q (w 0x32435344f98192 0x14360648d888a17 0x3692287c0c90dc9 0x3246d545118192) (w 0x151e06489a68a8b 0x29e22a4c0c911c1 0x324614454d8192 0x16460648dbc8b1f))) (q (q (w 0x241a2d0c0c918c9 0x32424c45a58192 0x7de06481f68933 0x36e22ffc0c91c5d) (w 0x3241e046018192 0x18ce0648e3e8783 0x22a2327c0c91479 0x32473546858192)) (q (w 0x13fe06484fe8d4f 0x25ca362c0c90f61 0x32451b46c78192 0x1b8e0648e388dbb) (w 0x9ca056c0c90159 0x3243c742738192 0xbe064802e8dcb 0xa92375c0c91b45)))) (q (q (q (w 0x1c7c0e040c98192 0x1cee473828c854b 0x3440c5890b0381 0x23645d847438d02) (w 0x11dc28a47458c4a 0x17a4328475b9696 0x2d2c23b86270eb6 0xbec39c475b905a)) (q (w 0x20c441487e3101a 0x1e562d98a3e8f1f 0x282c4da82430f1d 0x1d0c38887fd0d52) (w 0x8b43ca8dff0e4e 0x18a4324864d0bde 0x170c3a387f30656 0x208441185bf19f6))) (q (q (w 0x1f342e08827088a 0x11dc23e8c0f0902 0x146c4df839d105a 0x46428546298eb6) (w 0x20b406386288a17 0x27d2063c8230eb6 0x238c56b85bf0a56 0x31e3ad882d018e)) (q (w 0x18a64f1847d11d1 0x1d1a063c75b018e 0x189426e84cf19f6 0x19442b788f88e87) (w 0x1d0e312874308da 0xc842f48a6f1421 0x1d1e2df8d170a2a 0x1d6e1b68d7f1071))))) (q (q (q (q (w 0x1e56421858b1065 0x2d523d1c0191179 0x75c27847a9899e 0x33bc32a44f186da) (w 0x95c6ad47ab857a 0x1ec607683f084af 0x39a3dacc690ae9 0x1425a47e9876e)) (q (w 0x148e2918160896b 0x1a3c226816d02d5 0x1fe606b800882db 0x53628b814d0211) (w 0x277240cc1351819 0x75c215485d8732 0xa34034816290c3 0x43c1b6871d11ce))) (q (q (w 0x71438c89470dca 0x21be2bd848d0656 0x1c244a38a970dc9 0x32c53a8069051a) (w 0xcac2bd836d091a 0x1a453a486f90de 0x2b6c041827c90ff 0x33407d8367028e)) (q (w 0x1acc4738903038a 0x4a4397872b0e52 0x23207dc4510892 0x9f46ff87110d5e) (w 0x16fc1d787f31b02 0x3f41b385150b8e 0x20406680cf01fe 0x20942288449088a)))) (q (q (q (w 0x2a0413e408d889e 0x3fe2e387f281fb 0x51e1b6882900da 0x58408680171265) (w 0x114601480df02ca 0x43c178854d1061 0x97c4ea82530c4a 0x165c2a989dd0ca2)) (q (w 0x25043b885df0bc2 0x36041dd88c10e12 0x114c41785bf1056 0x209c3f980810d02) (w 0x1b5c22887cd0b8a 0x10f22a6c4450b8e 0x3cc3c28e731936 0x293c0bf46af80a2))) (q (q (w 0x17840c085530f56 0x25044848771042a 0x36041dd88c10e22 0x79441785bf1056) (w 0x20842a68453039a 0x209c22887cd0d5e 0x171c3f986d70b8a 0x20434084b1091a)) (q (w 0x20a41b28147088a 0x36044b7414786da 0x154c30787b71056 0x196432a893d0b7e) (w 0x1a042228453105e 0xa7c12180df0f9a 0xf8440c85c70fe6 0x3cc41087f51046)))))) (q (q (q (q (q (w 0x244998a2f105a 0x209a10ac0e901de 0x16fc2e2882b1222 0x2084065893d0f6e) (w 0x171c3f9893301e6 0x85407480ef0012 0x11463b786da842b 0x32b22a6ce450f6d)) (q (w 0x252a357c933042a 0x20aa07dc3e101f6 0x208a359c8271182 0x2cc177472f97ce) (w 0xf8443740b384ba 0x1e1648289e68edf 0x1fd61f0886f15b9 0x1e1669286110f09))) (q (q (w 0x1c644a3836d0255 0x203407482e4911f 0xb944064893802a 0x268c4114895802a) (w 0x3bc00484230ede 0x225410a88291126 0x1dbe4168015101a 0x12f46928e290389)) (q (w 0x240c3b881ad0976 0x1c2c4a087a70fc6 0x394106883111aa 0x20ac6c083bb193e) (w 0x209c1b683e10b82 0x1fcc3b787b71046 0x1ec02380731526 0x32c211868100d2)))) (q (q (q (w 0x37c3e688930012 0x20b417682151052 0x2254077893313aa 0x83210ac015101a) (w 0x1dbe3db8dff0776 0x3bc499821502c5 0x85600a880d112a 0x852383c7070419)) (q (w 0x3bc49980091322 0x544068893112a 0x6646a686fe842b 0x1bfe4b889d51756) (w 0x582449c2c10551 0x203409c8895842a 0x1be244bc823002a 0x12ec08b8113019e))) (q (q (w 0x240c09581cb17ce 0xf84384870b128e 0x162c4868a5a8227 0x5847228932822f) (w 0x209a25dc015101a 0x20a23fac8970fea 0x17243fa489b8b8a 0x228610a8164913f)) (q (w 0x228e00a8cb91019 0x45c481808d0389 0x1f3446083bb0e16 0x353c03a80290f6e) (w 0x20a42df882b1146 0x228403487a510de 0xf8410a8423104e 0x23644f86d7112e))))) (q (q (q (q (w 0x20ac1dd87070bc1 0x1edc6c0836d0aa6 0x7403a85510b82 0x32e403486810036) (w 0x225c3f985c51052 0x14bc10a8015101a 0x17c444f808d0b8a 0x1bfa046c21502ca)) (q (w 0x25c412f84510342 0x228400a880d0dae 0x67466b46ff842a 0x2034437c2e512e2) (w 0x20b437f8215002a 0x25c4172489f811a 0x249c0988bd30446 0x85400a880d113e))) (q (q (w 0x236046882d0dfe 0x80414081bb02fd 0x25c44ea8bab0552 0x249c43741bb84be) (w 0x5440682150262 0x1abc4b846ff912a 0x5440686ff0dae 0x14aa357c895042a)) (q (w 0x97c4b88da90342 0x225c24682150846 0x5440688950262 0x5440682e50d5e) (w 0x20ac6c0858c8d5f 0x17242e085530fe6 0x147c07d83250aa2 0x90c3e685fd02d2)))) (q (q (q (w 0x68472182ad0052 0x4d409882150d02 0x25a439587750016 0x20b41f081290e52) (w 0x12c449982e5021e 0x225409287e3011a 0x5440686af112e 0x51c146400b8f6e)) (q (w 0x1e9452d87f31bfe 0x1edc00588270fea 0x239c2118015101a 0x4a439489030e56) (w 0x43c357882d07c2 0x225c04684b1112a 0x203410a82e50976 0x39d4172400b802a))) (q (q (w 0x54406800b1042 0x2361f081a48017 0x208207dc4f71041 0xf2457c4147887e) (w 0x2c7441641a1879e 0x814104809a842b 0x12ee290875485cb 0x1e922c6c5bf0335)) (q (w 0xf8422280d90b82 0x66c063846d1042 0x1ddc44789ef0592 0x163441489bf078a) (w 0x31c236882107c2 0x16364f782c90336 0x11f42c68b451045 0x66c16489bf078a))))))))) (q (q (q (q (q (q (q (q (w 0x8643f9458d93de 0xf8456c8c668d5f 0x14543078823075e 0x17c45bb86510e8e) (w 0x1484410832b0b1a 0x16fc41485c1104e 0x27bc164819b018e 0x278c6ab88228daf)) (q (w 0x154c2f485150962 0x209c41485210dae 0x20842e085bf16f2 0xb240cd80c70be2) (w 0x14522f4c58d13de 0x291447a8d1715ea 0x6140ee46d78b82 0x7d40528271065e))) (q (q (w 0x14ec29e8a190072 0x30842c085f70bfa 0x1d7c4bf87970396 0x1484384870b128e) (w 0x2de436b418586da 0x16342f480c70be2 0x31e4f7819b0592 0x1ff20cdc5651049)) (q (w 0x209c414882d0ace 0x34545b186748593 0x159e2b88565818e 0x66a285c50b0fc5) (w 0xb7a2c6c95508fa 0x357c16442df8486 0x14ec2e785808bd3 0x211439c8df88b9f)))) (q (q (q (w 0x208c6fb89588dff 0x1d92394c821018e 0x1f8c40d8119166a 0x31c5b8805d09d2) (w 0x75c258882312a2 0xf94573405d9052 0x3640d8806f001e 0x240c3cb88b70426)) (q (w 0x19fc3b387611212 0x254431e868103ae 0x1484167819b0b9a 0x209c1958829105a) (w 0x20b431285d08363 0x1114063882315d2 0x268a1f2c82112a2 0x19fe0f685d1809a))) (q (q (w 0x1cae312866d16bd 0x2f40bf82c11191 0x31c49d860504f2 0xabc2f4873992a2) (w 0x17344a8863d0ca6 0x1fcc67d85bf0b82 0x17a6406819b0b86 0x2e122dac5d10b69)) (q (w 0x19c42da86a11726 0x16fc39585b116be 0x16d606389510336 0x1c8437389a90ff9) (w 0x1de412183d701b2 0xabc2da893b0c0a 0x16c439586530bd2 0x254422280c70d02))))) (q (q (q (q (w 0xcac2e18cfb0b7e 0x66c2e088271042 0x254464285648b6b 0x5e433f8c8c8acb) (w 0x17460cd85c30b7e 0x19fe0bf81ff1919 0x18945af866f0ba2 0x25440638d150aca)) (q (w 0x17462da819b0b7e 0x3404395c2050bd1 0x174440681b10c4a 0xf942da85ef045a) (w 0xd041ae84711042 0x1114063831d063e 0x17044138cfb12a2 0x170c3f985bf1052))) (q (q (w 0x178c2f441b18336 0x31c48986730352 0x1745b445b58336 0x31c2da83e516e2) (w 0x17044138cfb12a2 0x170c3f985bf1052 0x1ff202ec80d0336 0x1e042f782431416)) (q (w 0xc8c41685af1ad2 0x18bc31286490c9a 0x31c406805d0c1e 0x20a42e0882712a2) (w 0x66c2e187f30b7e 0xca437c405d8362 0x8642a081d900e2 0xf7448487970426)))) (q (q (q (w 0x16044d287670ec2 0x16d6290868106da 0x244c55081391471 0x170441385b51046) (w 0x170c3f985bf1052 0x8b4063819b0702 0x1704413818b04a2 0x9460cd85c30fe6)) (q (w 0x8642a083a50b01 0x1e0c484889d0ec6 0x62c12885f90f0e 0x170c3f98a0b0ffa) (w 0x170441385210d02 0x8b40cd85bf1052 0x244c535867884a3 0x16041b2836d1046))) (q (q (w 0x90c2fc87830ec6 0x16bc29085ef04a2 0x19243268323105a 0x31c307862f0c4a) (w 0x20a42e0882712a2 0x1740d8819b0b7e 0x17ac2f3856484a3 0x159c2f745658336)) (q (w 0x300a2b3c19b12a2 0x2dc419183e50832 0x9442b285670b5e 0x254406381b100ba) (w 0x20a42e0882719f6 0x142a02ec19b0b7e 0x203441181d706da 0xbc425884e909ae)))))) (q (q (q (q (q (w 0x19d433985670646 0x25442f7864906ba 0x170c3f985bf1052 0x1742cb89e90336) (w 0x1cac33a41b1818e 0x66c2f580c70aca 0x62c127877e84a3 0x315c3fe43e58d02)) (q (w 0x1fcc40681d707ca 0x209c4168521045a 0x142e6ff821687cb 0x2c2c2fc87871212) (w 0x8b40cd86810486 0x208423889928acb 0x37c41b2882307ae 0x1e5c2c38c210bee))) (q (q (w 0x1b4c36a875f12fe 0x282c3fe818b0426 0x1a042e187f30aca 0x1934318860f045a) (w 0x944312882d0a42 0x31c02e85970362 0x20a42e0882712a2 0x20822b2c19b0b7e)) (q (w 0xe2c0388b710932 0x91c3b6897d0702 0x19742fb85f90152 0x20b4290822d0b9a) (w 0x1ff43f981d1104e 0x73465f817f035a 0x189432683e50aca 0x170c2df88290c1e)))) (q (q (q (w 0x944318819b0b82 0x254402e85970362 0x242470040a9818e 0x5fc11f80a90f0e) (w 0x209c3fe8cbf0316 0xf9411686810fe6 0x254431886250c9a 0x165c128860f018e)) (q (w 0x16fc41481b100ba 0x7340cd85c10b86 0x191c15540a98aca 0x86414681810656) (w 0x1e0c48488e71bfe 0x90c58585f90f0e 0x15942bf80a91416 0x1894326882d0a42))) (q (q (w 0x8b4128860f0c62 0x1fcc02e85970362 0x16fc2e188271052 0x254406386810b82) (w 0x45c411405d8336 0x27b40d08827105a 0x66c4a880c70b82 0x119c41085e5075e)) (q (w 0x111443c89511a32 0x2032054c05d0336 0x1e1c3548aef143a 0xbc430785210bee) (w 0x19cc41483d7021e 0x16fc2528ba91a22 0x20b41e983991872 0x31c0cd86671762))))) (q (q (q (q (w 0x75c41441a192a2 0x66c17885bf05b6 0x2ff42c341b1901a 0x14841b681d7041a) (w 0x66c40685bf1052 0x91c71a87fc847f 0x16042fc81d10eda 0x1c243af897f0b0e)) (q (w 0x20a4290836d041a 0x183c32681ad0b7e 0xc14184867302fe 0x45c4108679047e) (w 0x170441381a11046 0x2ec41c08399105a 0x1974054866707a6 0x17344a88445018e))) (q (q (w 0xd5c43c83af0336 0x179402e40a980ba 0x17468c89e90336 0x2a46ff819b018e) (w 0x2a62e187f280bb 0x31a02ec19b00ba 0x1ff20e8c05d0a26 0x2a3a11fc7cd01a2)) (q (w 0x2d7a123c05d03a2 0x12c40954251899e 0x1c642cb8947161a 0xdb452d8ae907c2) (w 0x209c41082511046 0x17422280c711be 0x13845ee43579052 0x16fc2e0835687a7)))) (q (q (q (w 0x20b412380c707a6 0x2a6459b424780ba 0x7445fb80c686af 0x1462123c05d048e) (w 0xa320e8c05d03a2 0x1c644738947154e 0xf96195836d0e3a 0x8fc11089ff1cd9)) (q (w 0x3640e083d70196 0x209c19585c307ca 0x20a441085c10a56 0xcd423f85bf1046) (w 0x12c447c84cf09ca 0x1114063824703a2 0x2f5c6fb41d180ba 0x7444aa847708da))) (q (q (w 0x12342bd80c700ba 0x11143d28cce848f 0x1744aa846d1042 0x7721f2c36d03a2) (w 0x28640fa800f014a 0x150401a84fb0b0e 0x122c290832b15d2 0x1d8c44e88e710b6)) (q (w 0x251c0e5897f0e3a 0xdb41f081c70e32 0x1754574882683bb 0x11142e483e503ba) (w 0x91c41683e10422 0x1744aa846d1042 0x2c1c55241dd83a2 0x77406581bf1546))))))) (q (q (q (q (q (q (w 0x20842228247105a 0x74402e895508da 0x343c28c41bf86da 0x44c08f81ca83bb) (w 0x1ac43848327128e 0xeec000820d199e 0x37fc3db81d703b2 0xe04222882b0f3e)) (q (w 0x6fc3f9836d0af6 0x33c06683e10d02 0x1f34236882103ba 0xc8c06384e10902) (w 0x7444aa84770b1a 0x744415400180ba 0x3340ee876e819b 0x163423b832309c2))) (q (q (w 0x239c0df87f3018e 0x111400081c70e3a 0x2554236882107c2 0x61b681d100ba) (w 0xc8c06384e114bd 0x1744aa858d08ee 0x441680cd83a2 0x138423688a48003)) (q (w 0x16344aa84770646 0x208c063805d03a2 0x209a000c0cd0002 0xeec08b80cd8b8a) (w 0x7743f987b71bfe 0x20ac41084450b8e 0x27b45a38823105a 0x11b406384e10b56)))) (q (q (q (w 0x16344aa84770646 0x1740e880011052 0x17627285168003 0x31a067c6811c01) (w 0x44e0cd80011712 0x9044148dff01fd 0x734285411798ce 0x171c4ee87f310ea)) (q (w 0x14842e7411f8d02 0x1e5c08f882906da 0x1c2438589090ebe 0x194433681170e22) (w 0x1edc19283530776 0xd544168b13104e 0x23e426e805116ae 0x20ac0cd8001018e))) (q (q (w 0x145c4aa81131046 0xab20dfc19b0002 0x8c5b68167167a 0xcf419d80ef003a) (w 0xc246044023869e 0x5fc33986790c96 0x45ca85510f56 0x74606385c50a5e)) (q (w 0x37fc06786d90419 0x6040cf87f310ea 0x1714414836d03a2 0x2b620e8c7b70776) (w 0x7661f087010a42 0xeec08f86d9022d 0xd8c0c2411f8f6e 0x47c414870103b2))))) (q (q (q (q (w 0x255400088270f4a 0xf8441587b70776 0x208c0df8821105a 0x8c0e8411f8226) (w 0x255400080c70a2a 0x44c411882b0336 0x3946ff89e48047 0x20a401184b101cb)) (q (w 0x20ac3db83bb0b8a 0x208c410882d07c2 0x39441440238226 0x1edc1dd84b10b8a) (w 0x44c41183e11056 0xbbc08786e481cb 0x734384880d128e 0x37fc3cf820d09e2))) (q (q (w 0x17243f9887506ae 0x1edc1dd86810cf2 0x1714414836d1056 0xf840898823018e) (w 0x44c411882d01ca 0x6fc410811f0046 0x428b819a8047 0x23e43368bd481cb)) (q (w 0x255400080c701ca 0x14d42ee40e58336 0x1fcc43a80cf0bee 0x171c484897f0ee2) (w 0x20a438887091282 0xeec30781d9022e 0x33e2cb83e10f6e 0x171c3b888750bb9)))) (q (q (q (w 0x2fe408b88291282 0x154c1ac85150962 0x1e9419180cf0ca2 0x29740728bb9104e) (w 0x20b41f080230b2e 0x66c4aa8001018e 0x6fc41081131046 0x8e41587b70776)) (q (w 0x37dc08b851f0ea1 0x208c5dc88270f4a 0x20ac3db83bb0226 0x255400089530aa6) (w 0x297454840cf818e 0x17142b588f915ee 0x8c4a98625019e 0x66c4aa8001018e))) (q (q (w 0xd546e54023837e 0x40cd802301cb 0x1ccc0954023818e 0x45e19583e104fa) (w 0x9f40c58c010e21 0x32c3fe82af0fe6 0x22ec5ed85c7064a 0x45c4108b13137a)) (q (w 0x255434085f10806 0x3943db83bb1046 0x12c41b2882b0002 0x2f3c0cd84dd11f2) (w 0x11c0038003018e 0x8c089814b0096 0x14406741178a62 0x44c2988117105a)))))) (q (q (q (q (q (w 0x31c000819b01ca 0x8c0898bcf019a 0x59c06581c4819f 0x1ca407e870b1206) (w 0xd945aa88210f4a 0x1714296804b008e 0x254c089837b06fa 0x8c1c7832306b2)) (q (w 0x33c28a80e517e6 0x31c4aa80010336 0x1e5c0c589d08047 0x1c9c2e0870b104e) (w 0x31c07285bf0dfa 0x12e2e187f30002 0x2f6c2a082af0379 0x209c522818b0a42))) (q (q (w 0x1a043f988290b82 0x10f4065843b064a 0x2544067c5bf0002 0xc9407987fd0096) (w 0x170c410843b087a 0xf841eb80230002 0x3f669586508097 0x23a46e5411394da)) (q (w 0x40638951022f 0x170c067411f8046 0x421e80f30ffa 0x189467d8604819f) (w 0x47c0c2c0c7105a 0x12e01183d70096 0xe3c08fc5bf1421 0x208c26784a50a2a)))) (q (q (q (w 0x66e00080c712a2 0x8c0638001022d 0x20b44cd81b0837b 0x16bc0eb87450cf2) (w 0x284441488270642 0xd9400085bf0b82 0x31c254810f094a 0x262c2e187f3101a)) (q (w 0x1284523837e837f 0x240778e5483a3 0x7442578133026e 0x19643f982af0592) (w 0x17342e085bf0b86 0x15bc4a984d70c7a 0x31c00081bf1226 0x374432d41d1901a))) (q (q (w 0x7d600080c71afa 0x66c0de81d11045 0x91e01183d70096 0x323402681e51985) (w 0xc9e09c84af0612 0xcee003804d19f9 0x2f0c19d85bf1985 0x4e4257832702fe)) (q (w 0x15bc4a981f5048e 0x6f441181bf1226 0xf5c025819b0002 0x15bc5fd80c70046) (w 0x6f441181bf1226 0x31c1eb804b0336 0x8a025c0230002 0x12bc09c895103a2))))) (q (q (q (q (w 0x6f62df80228337 0xc9c19d8bc302fd 0x4489856f12a6 0x25440df84a1018e) (w 0x244c2b781f503a2 0x6fc26b81bd06fe 0x66c063802312a2 0x6fc489856f17f6)) (q (w 0x25440118001018e 0x183c29089a48337 0x165c2e08651104e 0x44a9882d1052) (w 0x31c2d4836512a2 0x25440008650837b 0x1ff46b487f2837f 0x2f0c40685c3104e))) (q (q (w 0x19b40bf8aef0b82 0x6f40df860f0c62 0x25440008953105a 0x16a441485b10b2e) (w 0x12c01185e3018e 0x29401d8858837b 0x6c416b853d0b0e 0x1e0c354889d0ec6)) (q (w 0x1fcc2fb81d70f0e 0x170c29081f3101a 0x20a40bf82f10612 0x267433c882d0c1e) (w 0x2ecc4138b690b7e 0x15c42b48af91226 0x31c4a885530ade 0x170c0d087f2814b)))) (q (q (q (w 0x170410288270bde 0xc7426b85b30cf2 0x2c545ff41a1818e 0xd3c5af84410cb2) (w 0x19e410285ef0b7e 0x5e40fa800112a6 0x31c0d08af9063e 0x19bc32841b192a2)) (q (w 0x22ec0798450837f 0xabc1648a1b0802 0x16fc2e186590fe6 0x254c31e85cd0b82) (w 0x74606389510002 0x32740df867503c2 0x68457c831f0362 0x31c4a8800112a6))) (q (q (w 0x32740e841a1901a 0x2f0c133880d09a6 0x44a981a102fe 0x6fe4a880c703ea) (w 0x18bc188812703a1 0x99c0df86730cf2 0x20340d0817f1786 0x6f4052895303ea)) (q (w 0x4011804b0336 0x28e20d0c0c712a2 0x16fc2e18a4d186a 0x2bbc0bf8bc30676) (w 0x44a986730362 0x12c0cd80a503ea 0x254406381bd0046 0x220d8c1a10272)))))))) (q (q (q (q (q (w 0x33545e187a70e0a 0x19645268b4f0cde 0x254c2df85c30ca2 0x4e40d8891309a6) (w 0x66c0de80a50342 0x12c0118001018e 0x28e440640a592a2 0x2f42e185bf03a2)) (q (w 0x104c64e8403000e 0x31c4a8800112a6 0x29340e8880c8337 0x18bc20180bd0176) (w 0x254c2df85c30ce6 0x66c06389510002 0xff20cdc0a50046 0x19cc31781a19a36))) (q (q (w 0x29400080c713da 0x8c0cd85690ade 0x33ec6fb41b192a2 0x6c420981a100a2) (w 0x31c0cd856f0ad2 0x2944a880230002 0x31c39c89248337 0x1a6a0d8c9510002)) (q (w 0x1e2c29d81cb065e 0x1d9431187970e5a 0x14842c089a50ec2 0x2e0c40681b1105a) (w 0x1014317841304da 0xc8c0bf88270a56 0x154c2b785710ad2 0x18f401180c70cba)))) (q (q (q (w 0x6c6414836d12a2 0xdb429081eb1349 0x25440008953105a 0x170441341bd818e) (w 0x20a40d881bd037f 0x165c2d885af0b52 0x12c01180c70336 0x8a0cdc0a51046)) (q (w 0x39743a741b18b82 0x183c0bf832b040a 0x19e4339899d1042 0x148402580c7019e) (w 0x6c441385bf1052 0x8c4a8819b030a 0x208430781d883a3 0xebc0ecc0cf0ce6))) (q (q (w 0x209c41180c703a2 0x6140d885bf1052 0x8c05289510336 0x208c0ec80c683a3) (w 0x6c42df8829104e 0x2944a8819b030a 0x2e5c2f741d98046 0x7442b881d9075e)) (q (w 0x74601189510002 0x208430789b30975 0x74425880cf0756 0x16fc414836d0a42) (w 0x209c411804b0002 0x25440cd81850362 0x2082067c023014a 0x1e5c29d832b0226))))) (q (q (q (q (w 0x16042a9860f0ec2 0xdb429081bd134a 0x33c2cb85a91052 0x66c0c281b1104e) (w 0x31c4a880a51046 0x12e02580230002 0x4a2052c0350d25 0x90c08785fb15fe)) (q (w 0x8c08b804a819f 0x17ba000c0c70002 0xebc106402397f6 0x1b6c05c81668097) (w 0x3a4003800500fe 0x2e609a87a680ff 0x201c40a85a50ff5 0x6161f081c4818f))) (q (q (w 0x66e00280ef16d5 0x6c62fc8969029d 0x30b20dec7750751 0x1c7c0e241d1897e) (w 0x7863ad820c83b3 0xea20f5cc63073d 0x128c1d441f391ce 0x91e5f980aa83eb)) (q (w 0x99e2ac8c0f1b65 0x13fa136c4b70201 0xa1416542c986da 0x23c0a943278c9a) (w 0x54e1408c06811f 0x2902140c7630751 0xcee2cc868916b6 0x249219ec3b70a91)))) (q (q (q (w 0x2f4134435388f6 0x36d46f588f8817b 0xd8e03685a486af 0x341a1bdc00116b5) (w 0xdba1bec17d0c62 0x16a450a437f856a 0xe066e886a112ee 0x127a0fac36d03e9)) (q (w 0xbae175860d0a06 0xe421d5c4b71131 0xa2418a43e58002 0x96c0be85bf19f6) (w 0xa264ad86e484b7 0x1c0a18aca61104d 0x20121fec4470896 0x1016405868d131e))) (q (w 0x2262233c1f30e01 0xe9a23fc68b098e 0x1252245c32b054a 0xf2c4f1449f802a) (w 0x149c0c685408943 0x31b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,129),(5,63),(10,516155),(16,14564253847),(17,626472924403049029917168238768),(18,136904298659993),(20,12416393279),(21,7674638261116592070798),(23,74962256289190918019350625),(32,918845935957803149),(36,1094478076094898315),(37,183632468197390),(40,133605495619799),(41,13651113095330943262770),(46,139103322177693),(48,9334975834338937225364),(50,66498447057536491931697290),(51,123709756252314),(53,1504258905759424519),(59,6494042137350181625991),(63,1035928531287302288),(70,38689869393186286123597850),(71,65591937160266257146192015),(72,53198934853679317580349574),(74,8486497689285307326664),(82,1751915099662180358),(84,1974318),(85,8117522241875204046988),(86,74961887142613322904313953),(89,842273747041968275),(92,1139513522344231051),(94,1089987120515678387),(95,1099011914909573335),(96,1094495120471548039),(99,6125867125761287662362824324538382),(100,9150620989088540393569),(102,1925222),(103,54105149440898290397438034),(108,1540279456911474758),(114,139103322177681),(115,12987084341976047943712),(125,12323388868189596540945),(126,9187577553474769576146),(127,1925166),(128,12987084341976316444704),(137,9187577559522083528914),(139,139104395993304),(143,1085488471173906636),(148,1558296054712647706),(149,1558296054712647754),(163,972892981521727574),(164,1058466323049701515),(165,121510666264714),(166,68010047157495888950247560),(167,28186771518),(168,12987084341976316379168),(169,136904768463029),(171,73148498570861897797746822),(174,84672462856327),(181,12987084341976316444752),(182,4464548965584940433470),(185,911232676960712175905661231149),(187,222104838832168),(194,12618090910408099020822),(195,13208413748962376736809),(198,886472062269703258505560317959),(199,727942899128487870845396770822),(200,30829600828698431366184966),(202,788223404620783751),(205,1089973376687325319),(208,73148498570862451714842824),(210,4722780864068645797914),(212,139104597278893),(213,134704738697416),(216,4722888963654915964978),(219,7627077366491404415415201427030088),(221,1094477526070411414),(222,24764219454),(223,1974374),(224,1540279456911376406),(226,1540278906820018198),(227,1540279456911474710),(228,131957033476281),(229,1558295504352788506),(232,8965694149300729634845),(236,1932092074401251350),(238,123709823811729),(240,100953940049993600305070094),(245,4722888963653842223154),(249,22482518078),(250,4722852930459380727850),(251,576493741612023834),(253,132506252443793),(254,128452353101016640017219596),(262,183623811153934),(266,1139534962686836850),(270,846818694760842776950768074774),(272,8966153571994233585811),(274,72540862415688909902438438),(276,128103306305670),(277,465521978879489530049099808910),(287,100065759387671),(288,183623811121166),(291,594277717488507509180875276428),(296,626470808524578760987141374156),(297,1094478076094898346),(299,968375087236817043),(301,1094507213153018030),(307,132506251927705),(310,106390195055573522862243872),(313,73148646198809848877400102),(314,62476312257366017395436919340032163912),(318,183623811153990),(319,139102986346675),(320,24361566270),(323,4722848418062922137614),(324,12766236898774324273178),(326,183623408467982),(331,11437499272096421175318),(336,103366643605651),(337,6899906535768877908119),(338,1932092624492609558),(348,299606879753503323454850826265),(351,10067525766),(354,4722803382616941117472),(356,12322906979730530115598),(360,109412398870107955571154991),(361,4612194984015327617083),(363,1414163272303001642),(364,1414163272303001626),(365,1414163272302936090),(366,85768416796697),(367,1414228693244788762),(368,12987016787981636993041),(370,936852637952909448),(373,601707171555927807610074914994),(382,12765561280206010277917),(383,118210050474118),(385,126458267320473),(393,9298001285247925452954),(394,13208904651218371756102),(395,38689020838445948128845853),(397,220457719136328),(403,1103501218134016168),(409,299615645461932312132019552281),(410,1139534415615697111),(413,4612208498113751007292),(414,4612194984015662923824),(415,4722645736836559159318),(421,1139540463197847709),(424,74961665925842512922214550),(425,9335174031208602861721),(426,123709555286161),(427,139103321661585),(429,10537320587),(432,38690090731581227435180057),(433,4722830383871055749137),(435,3357685765020355543046),(439,4722911482202137542712),(441,826975986097646090927729082438),(442,1058469622188712090),(445,3383358),(446,9335174029561348718773),(447,38690090862199910749888537),(448,76473450263543670596026540),(454,1630361895557636173),(456,28992077886),(463,27918336062),(465,117580801518802893183246351),(467,28723642430),(468,28455206974),(469,38690238350585757981720608),(470,15090940898555117887506),(473,8965964399368870273158),(480,21270163250965454835942610632910028832),(489,9335169527061703041229),(497,3357699280217485934598),(498,3539006),(500,34457559077345613054541842),(501,6937411062853300212682059015684176),(504,972895731307430035),(507,990912328974688403),(510,1837521980254511180),(514,931005871429744064899861381174),(515,14698274955),(522,133605831123122),(533,576493191252230170),(534,846853145309220565352855535686),(535,7708172398800220013494626989596701),(536,183624683593798),(537,12323397936965328486480),(539,37782916796570231252451357),(540,9187577558973267247304),(552,8486326530506415587471),(563,38689574294820702671994942),(572,1085491220020142233),(573,136903761952921),(575,4612122911575868964893),(578,1117015867454570701),(579,5132066197314019215469570044534936),(580,9150598488137800417432),(581,4722830402015614976022),(586,4722803380417380991008),(587,4612194984016132833342),(588,31133049948863736691679246),(589,38689869460746876463071270),(591,4722803380417380966432),(592,1085491220087267537),(598,990912328102002771),(601,34759827421229969580310534),(602,8486470648443270512787),(608,1837537373954220104),(612,37480131907821365445066780),(618,986399382491603098),(620,127008090284167),(623,4722888963654916128830),(627,36574286124865180886564896),(629,4464634545523806371902),(631,8486322008206566809616),(632,264946674421225919051377008654),(633,4612231017210392854588),(634,111829881547431942942285874),(635,12322888965331752443921),(636,576493741612089370),(638,1558304301117038618),(639,1504255606821888014),(641,133605830647955),(646,4612194984013313998865),(647,4464548965584470523936),(648,4612194984015730008106),(657,86321730240646),(665,116010826260627),(674,63145347830456800377835441619514777626),(675,4722848401019082522671),(678,12282028048),(684,132506252288153),(685,36573880323514957748928556),(688,1013428126947156118),(697,83571004678233),(699,74962293209714411527602344),(700,13355929156955920621615),(708,123155504037921),(709,1504258906229702670),(711,7708187196958688130282974519984208),(712,38689205305889983759122461),(720,4722645732437975711782),(721,27717009467),(722,4722830383871055749134),(734,1135039063399309484),(767,871584749912845593437014818848),(768,4722884429816101527578),(773,1094498969097773234),(788,1121528813467705563),(793,38690090848697359949873208),(794,9335169527061367193780),(796,9298280542513306992820),(802,648596970684858415),(803,12282159190),(807,38690238436166247341850686),(811,118211594494102),(815,1080983763846643793),(818,1139543211641249949),(821,75264635376620353927921863),(829,1139544860908814445),(831,8080520683831147503784),(833,9335169527061702738093),(834,4722875446806303858705),(841,213856219643910),(842,12282159242),(843,9335174031210079281335),(844,213308745809960),(845,1824007880823758854),(846,224851335921670),(847,224853617901608),(849,1896072624640409638),(850,15704219723),(851,103371644061172647422779414),(852,3547451),(853,75264598429064819509657769),(854,216057524879400),(855,11142617080943813640206),(857,12323506031598225203214),(861,3318049),(862,218256548134952),(863,220455571390504),(864,216059672625224),(865,3187043),(866,7140032177226632102037444595818528),(867,4722911475605067776056),(868,38689426536200734379425806),(869,3350823),(870,120409074057386),(871,218258695880776),(872,128658296430691),(875,9187564039927108395208),(877,8486326530506415587462),(878,38690238350584107506073629),(879,120410617782426),(880,76473745654669618575777965),(881,594258372572334214981888966718),(882,1558374128561045530),(883,3547447),(884,1585399016740061272),(885,4722875442959758114848),(886,138548934877277),(887,3416379),(888,13208332681418425950255),(890,136355885244595),(891,3285347),(892,3099395317538511470598),(893,222656742391880),(894,1974378),(895,52176945458194211648724393209652174875),(897,224306009833544),(899,202865264640014),(902,123708816728209),(903,3514703),(905,3187027),(906,1040449725516931207),(907,3383639),(909,38689869460746877603864623),(911,3514711),(914,13356005721448725102666),(918,3514715),(919,12618554794363924963350),(920,788214607252701318),(923,114852675792881974466011165),(925,233651187531790),(926,3023201),(927,1094477526137757831),(929,9335174031211086225629),(934,1035928531287302278),(937,9335169527061367455956),(942,15436898479),(943,3416427),(945,3481963),(950,37480832969660159670714408),(953,1013431426757615773),(954,3481969),(957,1859759),(958,17833685210871661313736710),(962,2596457950851484363688857282224150),(967,94909975052706117683920943),(969,120410079993939),(970,100953792421997815033102350),(971,3449191),(972,23287824446),(973,4722848418613416312894),(976,14429905030),(977,1089990971020664967),(978,15436791879),(980,76473487328188397346496713),(982,38689869442725882091987006),(983,13577348635934797389872),(984,972895731307700371),(985,702645114417979425),(986,8855486620552029077654),(996,13356005721448725102683),(999,1117015867252736089),(1004,8855401009271242760281),(1005,119857237205085),(1006,828762948898070675),(1012,12987084350772745011232),(1013,73450877460084016599351430),(1019,1139531116342124698),(1020,84122774093958),(1023,9150548930945954291766),(1031,8265105217604838694970),(1032,13355960682153648021546),(1036,129205167079563),(1039,85771571437601),(1053,16980074653),(1055,9298122867041077305433),(1070,8929282592500579123370),(1072,4722848400468722704410),(1073,76471457997153916479946886),(1076,1085491220087234717),(1080,118210050629785),(1081,1094495120471548102),(1082,95667176218673),(1083,1504264404458881094),(1084,14832836817),(1085,123709488234649),(1086,1135043461982617789),(1087,188431),(1088,76473524289237686672859340),(1089,986407080079843475),(1090,12322934004627232448526),(1091,3449209),(1092,119311441690777),(1093,4612194984013112664081),(1094,1657386792527921249),(1096,13872496542763753201752),(1097,1121496924475957398),(1100,4722803382616404246560),(1101,1892458),(1102,3481959),(1106,73148314112430563477078228),(1107,136355885326525),(1110,91277699689437103546294314),(1111,8855419025868775497821),(1114,13577366650333239312401),(1115,11142315338119512449038),(1116,1094477525801844870),(1117,118209782169742),(1119,4237642543515028428393852329292736487647207468),(1120,12322934004626560786446),(1121,118211527385238),(1123,1040450275608158358),(1125,139104596893867),(1126,121504357154906),(1127,123709488234700),(1128,1139547611231568050),(1129,123709018415257),(1130,103914385932346),(1133,14429659278),(1134,14429667481),(1135,123709622509772),(1137,132506252378321),(1138,3514721),(1139,3481935),(1141,3449143),(1143,833262149740863630),(1145,13208337187767973240879),(1147,3099395317540793450536),(1148,139103322218696),(1149,3481903),(1150,120406926311558),(1151,14698111110),(1152,3383607),(1153,3449175),(1156,3547439),(1159,1040455772025438313),(1161,139103053766856),(1162,8929174493463661822102),(1163,3416445),(1164,213310893555784),(1165,10335903790),(1166,12550496302),(1167,100616455241875),(1168,10537345171),(1169,12550611091),(1170,1139547611231617208),(1171,11745247375),(1172,8966085996559346000006),(1173,120409073827982),(1174,842269349062525062),(1175,73450729886136376067539078),(1176,1139544861915750605),(1177,12550627462),(1179,102816082477195),(1180,9298140851200600817696),(1181,1139547611231699122),(1182,10335953035),(1183,14698602643),(1185,2892111),(1186,1139543211977187537),(1187,3416411),(1188,886401642303830731208834768966),(1191,9335174030110500782264),(1193,1139547611231748312),(1195,8929260079443331440723),(1198,13208413754460270542886),(1199,8634085096041432768608),(1200,316941969755201819257287737366),(1201,616567590663134072626495529160),(1202,1135030266030686301),(1204,3449203),(1205,8486484158686758821927),(1208,1094477526070509718),(1210,14429642890),(1212,15101264077),(1213,1918659564040838266886),(1215,3416435),(1216,91277847263391892178780174),(1217,1094498968694874259),(1218,13651153631026661179442),(1219,626468388938756412872705859722),(1220,8486511180284925698087),(1222,1117016417008984216),(1224,11476877451),(1226,14161232019),(1227,1117027414004408500),(1228,1053963273782313099),(1231,13355929156955450859567),(1232,129208120270962),(1237,8486488680434569994374),(1238,508960090381549630),(1239,14020088508102268911676),(1240,120960977551494),(1243,136349642858551),(1244,842273747646120104),(1246,1035946125889290374),(1247,136904298930380),(1249,1013431426891849943),(1250,85221950218374),(1251,13577366650333239574576),(1252,85770296074299),(1253,11476779147),(1254,118211594215559),(1255,121510599164104),(1257,136351858401432),(1258,1094477526070542490),(1259,121510196510920),(1260,9298280542513307254996),(1261,102261762416683),(1262,1090000867967975594),(1263,15101296841),(1264,139104059367485),(1265,123709890977992),(1266,1892398),(1269,7896026202252887867535),(1270,1139547611231781084),(1272,79171347030041),(1273,1094495120471548054),(1274,133605831188693),(1275,1139544861244612796),(1277,136905573990569),(1279,1094498968359362743),(1280,111225640025575111036100625),(1281,123709823754385),(1282,1013427026764472460),(1287,1121520016703504534),(1288,1053963273782313164),(1289,130304812941480),(1291,120409141239986),(1293,1035943925054292115),(1296,72846488431829688402452620),(1298,13577312604388663763017),(1299,14698127502),(1300,1585329197751697440),(1302,84672462856331),(1304,1585333595798052896),(1305,76171514204273410609610896),(1308,8633918497494601515146),(1314,1035946675981140168),(1317,118761685926023),(1318,1053958323832209555),(1319,1121523865061089449),(1321,1121520017039089872),(1323,120960977576075),(1324,75264487744112722557165768),(1328,13208413754460270772294),(1329,76473487328187847724949713),(1330,1121529913046130869),(1332,8966135536155247419546),(1341,12349530259),(1342,1058469622188753101),(1345,614085967264501865862003212471),(1346,9298276039463033012434),(1347,1121530461929537689),(1348,1139544312226996437),(1350,1139544312227045589),(1352,1139544861982859464),(1353,599229175598796675348692066443),(1354,12322934004627232448586),(1358,73450582442805770187129014),(1359,968374536876736646),(1360,990912328303599755),(1365,9335151511563212128465),(1366,9335151511563212128460),(1367,103366643826845),(1368,9298240005717674393659),(1369,972895731106586825),(1370,3210111812980367835146),(1371,8634098644228005576842),(1373,119861331779735),(1376,134156727500883),(1379,623997044361407791259945992392),(1380,14698381499),(1381,1040449724778430602),(1382,120960976576539),(1383,9187573047126564462797),(1384,14429593735),(1385,61147003124512628533347499552801423432),(1391,12618009843415447429145),(1392,27506272508045244336586758),(1393,3357699280767241740306),(1394,1094503367077224661),(1397,1080987619922960528),(1398,133605160050835),(1399,120960977551547),(1400,85222285721734),(1401,13577366650333239771233),(1403,76473745650166570851860680),(1404,9335174027361318961352),(1405,118761685434451),(1406,103366642786331),(1408,118211594018951),(1409,118761685926041),(1410,139103053611165),(1413,132503232192657),(1414,9335169527061367455961),(1416,114852565094406983399596124),(1417,8929206035155875692742),(1419,118761685459015),(1420,129207382007947),(1421,1139544311555875029),(1426,118207567044679),(1429,14698373270),(1430,73450766923757856256327884),(1432,76473192009122789901680778),(1436,73146911988722182323912850),(1437,8929066404872709161106),(1444,10537255051),(1445,132506252443860),(1446,128108205834441),(1448,10268819591),(1449,132506252443863),(1450,1089990971021205705),(1451,8929264583050610270409),(1452,1666466566462398514),(1453,27717009470),(1454,73148646149317537614151818),(1456,1094477526137757862),(1458,36271648796553706417479720),(1459,14698127510),(1460,1139544862318362829),(1461,8929061901822569136274),(1462,1089998115900416135),(1463,111834825621627465345155122),(1464,136903762043084),(1465,1040450275608289415),(1466,12987070831177098764368),(1469,103916265373864),(1470,1139547610493149365),(1471,616564265785070719723181252782),(1472,1139539913106481325),(1474,8929070911221921120426),(1475,1135044011537080521),(1478,136351656902713),(1479,968376736504135827),(1480,1139539913106366621),(1485,8966176069101918019757),(1486,8892393620597372199057),(1487,1008891537675518010),(1488,130306826453197),(1489,9335174031209609765079),(1490,2974049),(1495,11437499272096421175334),(1497,76473745663681217957617864),(1498,123709555286215),(1499,15101263965),(1500,9335174029561080512725),(1501,9187564044322335940742),(1502,1008927827197239452),(1503,76473745636648624875774153),(1504,1121523865061097589),(1505,1121528812863414441),(1506,1925232),(1507,767558189680284468151704805398),(1508,36272091640008665385730100),(1509,1094493471136735379),(1510,1121529913046376658),(1512,851282596369686674),(1513,1094477525197996179),(1516,1089990971155439762),(1518,9335169527061703000269),(1519,1121530463137489065),(1520,626472622208523650349258932396),(1521,9150593986187239162008),(1523,12618090910408166268950),(1524,12618090910408166268998),(1525,111225898316026437949849648),(1527,12282183827),(1528,1139547609419407541),(1529,131955691233424),(1530,9335174031760506552529),(1531,139104932864208),(1538,139103322202320),(1541,12282175630),(1543,123709890822301),(1544,120410617757883),(1545,102816485294234),(1547,9298276039463033053394),(1548,968389380887666823),(1549,981904030141407378),(1551,12550643854),(1552,1630361895557619754),(1553,1094478076094660755),(1554,1139531664621707437),(1555,1121529913046163637),(1557,1630362445917298730),(1559,103366643761299),(1560,9335146996416430424203),(1561,9298276030114432434290),(1563,15975159617400802197518),(1566,98416425255046),(1567,8966135548799832473746),(1568,114852675792886373519163437),(1569,37782879880570133010530333),(1570,1094498968963571890),(1571,1094498968963571893),(1572,73450582456316567458594962),(1573,8929066404873044705419),(1574,14429569159),(1575,1589869078779486234),(1576,14429937811),(1577,1612398074918617126),(1583,111829918476942290041921591),(1584,136905573081177),(1587,1504261105521393734),(1589,1035946125889290383),(1590,599232499111764944048062873743),(1591,80274080784518),(1592,120410684416142),(1594,963870386017198219),(1596,101167352037514),(1597,1089992620221554834),(1598,1008885488952279121),(1599,11585118260682304167978),(1600,1139531665762648237),(1603,13577366650333306880080),(1607,11745280135),(1608,11745304711),(1609,14698094739),(1611,13872496542763753201720),(1612,103366643761291),(1614,133055739748507),(1616,124258908258418),(1619,6899911046515666509959),(1620,995413729243398294),(1621,117655462436947),(1623,1135030815786868892),(1624,1135035757280059467),(1625,123153423212631),(1626,12282183833),(1627,134154512908402),(1628,12550586502),(1629,11745337483),(1630,11745280145),(1631,76473487157030168680571050),(1632,995415378779332754),(1633,1053962723422060682),(1636,8043483056850581823569),(1640,73450914547254989904601288),(1641,75264598406562216347639958),(1646,842273747645841542),(1648,14429692051),(1649,8966153565944704819334),(1650,118209245298823),(1651,968374537145409671),(1652,599232500034174211926862971030),(1653,14429937839),(1656,8966104026349072146571),(1659,16175153379),(1660,14429905050),(1661,1974499),(1664,1139547611231781052),(1665,76473708765686721662124212),(1668,1139513522210095274),(1669,15705268371),(1670,1135028616763613340),(1671,123709286916241),(1673,9187564045973885362352),(1675,1085491220020134100),(1676,132505379938449),(1678,1139544860908757149),(1680,1121524415823773900),(1681,9335151509361906786461),(1683,8302021236950171861131),(1685,1049465171511795922),(1686,626471413208890032881357258924),(1687,12282282131),(1689,1008925627905581208),(1690,10268844167),(1691,1080994218401956011),(1692,9298276039463032750258),(1693,73146875099735434166681735),(1694,120406858768467),(1695,13208386729564038815782),(1699,828762948495360138),(1700,119860794843274),(1701,1094475876802994314),(1704,12282208403),(1708,10537361498),(1710,4929066279031579836464804787617818),(1711,136901614297260),(1714,9003105611335123452051),(1715,846779546028318867),(1717,1139547611231748280),(1720,1094495120403939478),(1721,1094502817254269129),(1722,1094495120404390089),(1724,10335936647),(1725,93694038682141518159069203),(1728,131951059410991),(1729,109412398870107956040917039),(1731,124806113878154),(1733,96217603448967),(1734,1824026575072108616),(1735,12617998493),(1736,15089702393262884872232),(1737,1842038771873669164),(1739,11745312913),(1740,1914089222441812010),(1741,106390084321065885076029457),(1742,10537279627),(1747,1013428677441200273),(1748,8966135553199758000274),(1750,123709555376273),(1751,12765583798204147130397),(1752,136905372737756),(1753,132506252443801),(1754,123709823328401),(1755,1139547611231649980),(1757,14314948153214964662301),(1759,11437526291494759424041),(1761,136904298856605),(1762,109411956121223638827786285),(1763,1139544860841803964),(1764,950361788171845811),(1766,1089998668676251814),(1767,131957100691503),(1772,626472924366146514227314466984),(1773,1139544311555612853),(1774,8965959893569615552647),(1775,8929061902373466005673),(1776,136904298438801),(1777,136904298954956),(1778,136904298954897),(1779,139104932864145),(1780,1121528813467705501),(1781,123708548259985),(1782,9298276025712023183453),(1783,106394622792077815088644128),(1784,13208332681419566800943),(1785,131951059804241),(1786,75264635291046463315312792),(1787,76473745663672971553325268),(1789,1139543211641364653),(1790,16106922065),(1791,9664061455),(1794,1139547609419653304),(1795,9187564034979037544632),(1796,6789217056979600720008),(1798,9335147005211651268781),(1801,108203325485551235583762519),(1802,1121530463137374361),(1804,9298212975316300472413),(1805,9003105606937009922230),(1806,132503030833168),(1809,108203104088588605979025455),(1816,8486186877131357364311),(1817,4612194978517702344766),(1819,8855139800492855271457),(1821,103366643761309),(1822,8486470663287348846742),(1824,14698029195),(1825,1040432681274458250),(1826,12282110087),(1829,118209782104209),(1830,1094495120403906699),(1831,9150566911255912357917),(1833,14698340499),(1836,73148092724462484783751307),(1837,11142315338119512449041),(1838,1085497266528452713),(1839,1085497264380387409),(1840,316946806048848149575692058638),(1841,127005942538378),(1842,86321461862534),(1843,73148720008353628869181578),(1844,8117553800061904306330),(1846,981886983818363026),(1847,1094495670428688586)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ce2140c2810b0d 0xe7a251c81903d2 0x93c21544a58002 0x13ee38385de8977) (w 0x1c09d8a4d1985 0x144e27285188a17 0x273a296c30b1c75 0xd7e083810b06be)) (q (w 0x32622a0c30b155d 0xedc199454983d2 0x6c629081b08667 0x71a2b2c95f109d) (w 0x53c48182c51a7a 0x61619581848acf 0x2082020c3950081 0x15a641683958e5e))) (q (q (w 0x2bdc2c6c3091901 0x15b42b5817f11f2 0x13842c645a99b9a 0x16ce1c7885c8b1b) (w 0x33720dec1bd0bc1 0x14c42245b581de 0x2c1d340539092 0x1f6442945c78002)) (q (w 0xa9615285c68b93 0x14e2fd83e100a5 0x15a22e7c71f0d4d 0x53c38f896916de) (w 0x208441183e10b8e 0x90c000882d0016 0x3cc14f80cb04be 0x15a454981628ad3)))) (q (q (q (w 0x97412f80f3026a 0x78c107425d8b6a 0x16d623b8e048ad3 0x17466f98c7d10a5) (w 0x9022e4c3b70b91 0xd1c2ec45d58776 0x3440e045dd8686 0xaaa2f2c44f0bc3)) (q (w 0x6c6ee45e784ba 0x2cc10082a08bd3 0x8046c389fe8403 0x2ce00380b3016e) (w 0x140c3bd854b125d 0x1405982ad0376 0x13d441140b384be 0x20a44138821105a))) (q (q (w 0x209c0d8882c8403 0x32fa0d8c0011052 0x237c68b42a182fa 0x113444845eb899e) (w 0x34dc15085b88bef 0x4ee09d89868543 0x13455686f505dd 0x133c25484ab1542)) (q (w 0x18bc6e345b9827a 0x113408045fb863e 0x179e2f382a68c47 0x59a09dc0070275) (w 0x18be09c807d01de 0x18c60cb82c10bcd 0x301420d8a631149 0x1894302441b8a2e))))) (q (q (q (q (w 0x96e2e1825a8c93 0x1f72325c3211101 0x135c5ee465b8576 0x1a062668a568ccf) (w 0x22b2350c0051355 0x1a2c13646b18632 0x1b4e34887e884db 0x24a2056c68f0159)) (q (w 0x12fc62146d58006 0x1bd600389868db3 0x258a139c00b04e5 0x143a64701863e) (w 0x13c600a84f08e0b 0x1e12064c0010191 0x5f41c046878d0e 0xa8615085b68703))) (q (q (w 0x1b722dbc6890c9d 0x182c175464f8d16 0x128e00384a285d7 0x8920d8c00b0361) (w 0x8452742258016 0x66416082ab0aa2 0x18f405640218ada 0x15463468632815b)) (q (w 0x1b22139c00104e5 0xaf46ec43198632 0x18ce09e8e588c17 0x12d2344c6910dd5) (w 0x15b429544b581da 0x110c0998aca8d1b 0x4ce1fa8e4d1ae2 0x17aa348c2f91881)))) (q (q (q (w 0x104408f45eb87da 0xf166028b4b078a 0x28820f0c1e10f29 0xbf2104c2090416) (w 0xe7c1f084b1128e 0x10de2cc843685fb 0x255a364c1f31181 0x14e0f5897f00a6)) (q (w 0x113c41f84b70fa1 0x1b7621180e702a2 0xeca335c6270cd5 0x98c30643b38616) (w 0x32c442643f987f2 0x36dc50989ec8c1b 0x1f34199882a8dd7 0xcce4128827105e))) (q (q (w 0x1c1e6db820b13d9 0x362316c62d1a39 0x31ec25747098656 0xadc15c470b8956) (w 0x1f5215bc45908c2 0x1c240e3880501a2 0x116640f88248573 0x12a2230c9bf0cb1)) (q (w 0x292c1bc843d15e2 0xdca388ce6f07ea 0x209a1b9c27d070a 0x13021c2c0010916) (w 0x130608080e7076a 0x1c6602481ed04a5 0xacc06a80d312f5 0x1c9e39f892e8e3b)))))) (q (q (q (q (q (w 0x111422680c11041 0x4be09780668183 0x369a394c0cb067d 0x1cae38688cf11be) (w 0x139402e89df0355 0x1cbe2aa8e608357 0x1262202c7ff0809 0x15d224cc06d0466)) (q (w 0x20ba2bac3590bda 0x4415882717d6 0x1cce1028c248bdb 0x348239cc0010f35) (w 0x1ccc3a2c4e109ba 0x1d1c2ba851a8e8f 0xbb440b457582f2 0xc5a3a3c10f0232))) (q (q (w 0x251c25243178002 0x1d3e680882c8e9b 0x1f8a3a8c205040e 0xbf23aac73309ca) (w 0x43aa8823002a 0x5639984cf0ea2 0xbf639984cf1045 0xd941b689dd0e8d)) (q (w 0xe7c4a381290256 0xf840008d010016 0x1ccc25881ff05fa 0x33a17ec205040e) (w 0x1f9417682e907c2 0x12c40ff82fd0fc2 0x194430784cf09ca 0x5410287330aea)))) (q (q (q (w 0x23e200ac8210ea2 0x340400a8b13176a 0x133c26e8205040e 0xeec2f640158e66) (w 0x340a067c82b0f6e 0x81439984dd002a 0x133c028817d040e 0x1cec1d442fd8e66)) (q (w 0x17b61b6820c8aeb 0x422399c599190d 0x27ea084c10d0506 0x1e64144410d8c4a) (w 0x75c0fb42838002 0x20ac2a888268513 0xea43b185808e77 0x4411882906da))) (q (q (w 0x1d462c68de28e8f 0x19e42d880e517e5 0x265c28a86370612 0x18de0be81a90ea2) (w 0x16b40f285491ccd 0x18dc26783090b1a 0x26fc00a85688ea3 0x15a6184858d007e)) (q (w 0x5410f864d0bcd 0x15a465e8063041e 0x77c17482ed04ba 0x5f431a86750b96) (w 0x18dc27283090b1a 0x249c115421f8ea2 0x8ae61785cb1a8e 0x21144198e131085))))) (q (q (q (q (w 0x2e411545699096 0x1d4410f82070406 0x2d5a103c1790612 0x2bf40f5421f91be) (w 0xc2400583e1011a 0x18dc30780010962 0x2c3cc422b9042 0x172e000883909fa)) (q (w 0xa419b85a913a5 0x2e47218009053a 0xbb408785cb011a 0x8ac46582e9185e) (w 0x12c4184817902fa 0x23e40008751040e 0x1974466882d0c6e 0x23e2014c6370a02))) (q (q (w 0x16341038029043e 0x344a014c637099e 0x5426e88f911c6 0xa434185b1137e) (w 0x56184858d0c6e 0x17a44e980e302c9 0x80c0048d010e7e 0x5412980490166)) (q (w 0x360445a40158612 0x338a014c82b0f6e 0x332424a4049800a 0x1bc18c40e3858a) (w 0x34c6bd420383aa 0x24045e381c6840f 0xe2c2c0421f8e2e 0x4345bd422b8706)))) (q (q (q (w 0x140a086cdb7124a 0x386c32a42538a52 0x1f3416e8824866f 0x36dc34b831085bb) (w 0x1252188cddb0e0e 0x75c3584383889a 0x137660785188717 0x15d22c0c9751ae1)) (q (w 0x15d600580010f4a 0x12bc1b285810b8a 0x1cc00488ff07f6 0x2f122d4c06900ea) (w 0x2c41080010d92 0x1edc03480cd0b97 0x33c42c040cd8b52 0x3341fa8b0111fe))) (q (q (w 0x16062df8d80819b 0x209c00080690b4a 0x1d403e87f30b8a 0x11b471988248b53) (w 0x16fc415873b105e 0x18de222800b1046 0x1cec41782c10dd5 0xabc31b88310dfa)) (q (w 0x1ff42288c7904b2 0x14422084450b52 0x64001800b0af6 0x33400d801d0b8a) (w 0x1d43db85cb00fa 0x9662e2882700d2 0x4322d4cdeb13c5 0xdb42ba410d8e0e))))))) (q (q (q (q (q (q (w 0x1be22e5c8231052 0xf746108039065e 0xa34115834307ce 0x17b43cd852109fa) (w 0xea43b188e706da 0xa6201cc3a70e5a 0x1d2c6c986c7084e 0xea444e853d0a4e)) (q (w 0x1162115c3910dce 0x26fc6fa43dd944e 0xd4e3128353124a 0xf9e00580010d09) (w 0x5bc24a46378f6e 0x35e4513416f8772 0x36044e34685824e 0x14c1cf46979056))) (q (q (w 0x1ac638f81c680a7 0x382237cc0051a75 0xb8441542bb8576 0x6ea170c8250f6e) (w 0x27fc6d480bb016e 0x24f422c471784be 0x1cfe60b8a4a8e77 0x18265e888a70c11)) (q (w 0x1d461dd806d0bd9 0x29123aac46d0a35 0x3ac47e475b9566 0xfd409986df01e2) (w 0xc8c335843a8dbf 0x38c4427443b96e2 0xeae34583aa8cd7 0x12865a984a1119d)))) (q (q (q (w 0x6ac502805b1a59 0x139428c870d1a1e 0x15644f18db28357 0x18a63148db08d17) (w 0x1b862d886e10bdd 0x1c36195844d0381 0x11fa3b0c2b50531 0x114c2f0447f876e)) (q (w 0x1d9616182a88bc3 0x10aa0fbc00103ed 0x123c13e442b8002 0x6740cf80ac891f) (w 0x1d9e4998cf8833b 0x71a255c4cf0955 0xdbc38f860f1582 0x1dbe00084530b8e))) (q (q (w 0x191a3bbc3bb0bd9 0x2c157829f0ede 0x191e41787cd0196 0x20a4430810f1279) (w 0x27942e2880d0002 0x4c05381908edf 0x24240e081c70436 0x21842e383910e3e)) (q (w 0x17146ff882903ae 0x14c400580010516 0x208440681ad13ca 0x114c01980cb0ede) (w 0x90c07988210f9a 0x191c5b08c79054e 0x20aa009c199105e 0x20c428f85c10a22))))) (q (q (q (q (w 0x75c160856d1ad6 0x203401085291052 0x27940bc80130d56 0xce22982a48027) (w 0x1f320c8c93d0051 0x20bc22981ad996a 0x64441880b90042 0xc49989e50b82)) (q (w 0x1edc6ff8776854b 0x20a42dc893d1046 0x14a641580031266 0x14a4412873b0da5) (w 0x5e40108be111aa 0x64441880b902f6 0x1c3c39a85c11056 0xc49982cf0b8e))) (q (q (w 0x27945ad8771054a 0x14bc41080010016 0x4643f140219052 0x37fc6c088b68323) (w 0x208c08c8282854b 0x36743f18e410016 0x8440685c1054a 0x441083911212)) (q (w 0x8641489e50016 0x1b3c12583df0bf9 0x1db43b4876b0d26 0x7e40da85d30b4e) (w 0x16841a380370022 0xe444848d3f0436 0xe7c4bf83a9113a 0x92e2908281070e)))) (q (q (q (w 0x13ca152c00b09d5 0xfbc3ad434785f6 0x319a1c3c5151a2e 0x41b141f383e6) (w 0x4343a2895286c7 0xe7e6ba89e28723 0x14843e443df80a2 0x28cc3d483d489d7)) (q (w 0x1d3427e4529872e 0x14241f1827c8adb 0xcac24581c50896 0x169e1d3871f0e1e) (w 0x4a628284250251 0xd9c038832d0481 0x142422385050256 0x27c09445058896))) (q (q (w 0xcac3848505038a 0x162c03885a6813f 0x1cb404f8509084a 0x27e1d3870f0e3e) (w 0xf8a094c48f02d5 0xe8c146836d031a 0xec428389190d86 0x239444e8129076a)) (q (w 0x2c2e383a90e5a 0x4a619583d907c2 0x7aa0c6cc451059 0xe8e12784bb159a) (w 0x214c42785d10931 0x39a1ecc8030f7a 0xcd45a943e38d1e 0xf1408b448f822e)))))) (q (q (q (q (q (w 0x23e423c43c5899e 0x12a223cc559022e 0x17c431a4505899e 0x147c2fa8ca08a0f) (w 0xf5c358450987ae 0x162e468882c8ab3 0x161a2d3c05113d9 0x20b20edc1db06e2)) (q (w 0x181c41643719a72 0xcde19b882c8b0f 0x1262245c0010915 0x2f4c41644998776) (w 0x126024882c8b73 0x8ee11d823702fd 0x20322fac06903c1 0x41d346079562))) (q (q (w 0x6f600081bc874f 0x83218ac3151055 0x4394463595c6 0x1b603684ee8c8f) (w 0x9aa1fac3f51059 0x1814416426b8be2 0x181645c882c89df 0x20b2297c5f10a5d)) (q (w 0x17c413446038c06 0x100e2f8840284d3 0x402073c00101cd 0x189441641018002) (w 0x18ae315882c8c4b 0x190a320c0010c81 0xfbc41646438002 0xfce1f9882c87df)))) (q (q (q (w 0x20b2200c5f10801 0x42ef43fb87f6 0x176600085d88bbf 0x5422edc0010bb5) (w 0x40b541518002 0x19a6000866882d7 0x20b212fc25f1059 0x98c41646278c4e)) (q (w 0x986130882c84c7 0x2582347c5f1132d 0x17c44ec46ab8002 0xb1600082c48d9f) (w 0x20b2394c9ff1059 0x419f473b950a 0x1d164f6882c867f 0xd823a6c9711059))) (q (q (w 0x17c43a943618002 0x1d6e546882c8ea7 0x20b2325c64b1059 0x2c6c4164769959e) (w 0xdbe000836e8ed7 0x53a0dbc001036d 0x41d4414f8002 0x1db64fa882c8753)) (q (w 0x20b220ac4151059 0x4217476f9512 0x1dde2f88b56885f 0x2db23bcc8731059) (w 0x2e8c416477f8be2 0x1e0e2f88b868f03 0x20b23c2c5f116a9 0x2f2c41647879766))))) (q (q (q (q (w 0x1e6600087ac8f2b 0x168a3cdc5f11619 0x312441645a38002 0x1e9e623882c8f3f) (w 0x12523d4c5f116d5 0x309c41644958002 0x1eb62f88c4a8f57 0x31b213ac00104e9)) (q (w 0x334c41647bd8be2 0x1f762f88c9c8fb3 0x126a143c001050d 0x308c416449b8002) (w 0x137e00084de8fc3 0x20b23f2c93b1059 0x30c441640bf817e 0x1fd600088988fd3))) (q (q (w 0x20b2341c5f10d05 0x17c45f047fb96c2 0x201e6b5882c8fff 0x13e2405cc3f1059) (w 0x357441644f98002 0x29a441648158002 0x206e5cd882c902f 0x20b240fcd751059)) (q (w 0x359441648339ae2 0x210e2f889dc907f 0x1512422cd731059 0x42a345458002) (w 0x2126532882c8a8f 0x1642426cda91059 0x40b945918002 0x168600085a082e7)))) (q (q (q (w 0x1c6a2d2c0010b49 0x42ff471b8002 0x21662f88b848bff 0xf02300c0010c01) (w 0x17c467443c18002 0x21766a5882c90b7 0x1b12437ccd11059 0x121c41646c58002)) (q (w 0x1b1e00086c6890f 0x1b8a39bc0010e6d 0x393441646e38002 0x22062f88dde90e7) (w 0x9ca319c5f10c65 0x24bc41642738be2 0x886110882c911f 0xba380c7011059))) (q (q (w 0x260c416402f8002 0x199e2f886669123 0x24523d1c5f10f45 0x17c40ab48958be2) (w 0x1b5636a882c82af 0x20b2281c5031059 0x418c405180a2 0x225e54e882c8633)) (q (w 0x20b244ccae51059 0x4112489f9cde 0x2286706882c844b 0x692451cb2d1059) (w 0x2bb441641a58002 0x20b400081d0914b 0x22a62f88ac683a3 0x66a3f5c7eb1059)))))))) (q (q (q (q (q (q (q (w 0x17c41e9419b8be2 0x236000808c87a7 0x20b2455c5f11b99 0x17c45ae48ad93aa) (w 0x9462f882509163 0x682063c001018d 0x37dc41641a18be2 0x1926324882c9167)) (q (w 0x20b245ac9531059 0x425d47438e86 0x13ee00084fa8977 0x20b2140c0010501) (w 0x40fa42eb85d6 0x96e12d882c83eb 0x127a251c5f10945 0x4233449f8002))) (q (q (w 0x188e000862288cf 0xa822b3c0010acd 0x436e42a18be2 0x8062f882008dbb) (w 0x6c231cc5f10c71 0x42ee41b18be2 0x6ee0dd882c8bbb 0x2cea2d9c5f10b65)) (q (w 0x17c45ec48b98be2 0x106e2f8841a917b 0x20b2099c1331059 0x40f540b38166) (w 0x1b2600086c883d7 0x1a422f4c5e91059 0x2f3441646918002 0x1c2e2f8870a918b)))) (q (q (q (w 0x38a383c7071059 0x17c414140e38002 0xece1d9882c8507 0x20b2388c7111059) (w 0x1bac416462d8c5a 0x1c6638c882c8dd7 0x2182397c0010e5d 0x41bf48618002)) (q (w 0x130600084c086ff 0x20b2060c0c11059 0x1c9c41643f987f2 0x80e00082028e4f) (w 0xa221a9c3531059 0x94c41642898002 0x336066882c84a7 0xe2304c6091059))) (q (q (w 0x10ec41640398002 0x96612c882c8877 0x14e2f8800100a5 0x20b237cc5f10df1) (w 0x27cc416410d821a 0x2f62f880bc9193 0x20b239fc73f1059 0x40b743118622)) (q (w 0x1b7e36f882c82df 0x8aa38bc7171059 0x41c1422b8002 0x4e009882c8707) (w 0x92a010c5f10041 0xe1c416424b8002 0x7ce00081f2870f 0x20b21cfc39f1059))))) (q (q (q (q (w 0xf7c41643918722 0x14a62f8852887bf 0x4a204fc001013d 0x41d141298002) (w 0xe8e2d3882c8003 0x36d22d3c8750d5d 0x2bc08545a98b52 0x2fc4135829d016a)) (q (w 0xa7603e8c4c84d7 0xa6c2f8c8eb029d 0x20b672788548d5f 0x204641388111045) (w 0xbb2468c7db09f9 0x1e723f0c7e1125a 0x12fc2b648d586f6 0x13fc42b456d8016))) (q (q (w 0xb6a27fc60d0f8e 0x46425f82fb0a8a 0x15161dc87f485b7 0x1cc2306c7b7104a) (w 0x165c0fa473199ca 0xea42908d9891af 0x20a436c87e291b3 0x182e0bd860a8db3)) (q (w 0x1ff4470c24f0361 0x23b65688e6491d3 0x209c4148e230ff9 0x23d6127886091e3) (w 0x240665b860f06dd 0x2f8a242c4e10909 0x39040044905863a 0x1f43f949079926)))) (q (q (q (w 0xc8c1cd80aa9217 0x31d404780648737 0xe6c1908465083a 0x277c28c816302c2) (w 0x53a032c12709a2 0x22aa047cbe71206 0x10841af441d8aa6 0xdb427d44218642)) (q (w 0x24461218cb6921b 0x142033c12700cd 0x1134417491589a2 0x24962808459058a) (w 0x2c412844d0589 0x12c411e8459105e 0x14fa494c4cf09b6 0x5b43cb83af1cba))) (q (q (w 0x2c258832b029e 0x16c42e187f30316 0x17044178825104e 0x24a626788211252) (w 0x17bc453867f1015 0x207c05f818d016a 0x24a41fa8ca9108a 0x5f4145891319f6)) (q (w 0x19fe26b85b102f2 0x12a240fc3af02d9 0x362405c80b0a06 0x53c48188210f4a) (w 0x208465988458016 0x229c2228d16914f 0xf5c1fa882f108a 0x37ec3b78cfb1016)))))) (q (q (q (q (q (w 0x17042d8867f0516 0x15bc5fa85ee8cff 0x1d3c26b820515f2 0x16c433f87070c4a) (w 0xee470e85ee8cff 0x1dbe2b787f5075e 0x8b411c83630fe5 0xd8e3b788248473)) (q (w 0x16c425884cf1226 0xf3c5ce476f8016 0xf3c22c876e879f 0x133c2d889130ade) (w 0x2384406476f89b6 0x6a42e0860f0b7e 0x1dbe33f876f1bf6 0x203412785471051))) (q (q (w 0xbc42e185bf0fe6 0x19fc3b786830612 0x2074407836e8cff 0x2ef23b7c33f049e) (w 0x16c43418753061e 0x93c0f54753863e 0xdbc3b7880f084a 0x45c0058821105e)) (q (w 0x12c40b68824884b 0x8f42bb83af0352 0x5e46918459105e 0x45c00588210b62) (w 0x45c3a984250c1e 0xc3c34141178cfe 0x17bc1028682884b 0x1064242832306ba)))) (q (q (q (w 0x1a3c0d485b110f2 0x141a08bc17d022e 0x16c408b817d0612 0x2094226836e822f) (w 0x183c410800b105e 0x15da0d4c5b10cea 0xd762768bbd0792 0x12162bb8b4d0bdd)) (q (w 0x238c28d844506dd 0x18ac00581a9105e 0x45c2d886750c1e 0x1d6c47184848353) (w 0x15da242c5b102f2 0x5e410482e5005a 0x108416e402d840a 0x104c3048cb7016a))) (q (q (w 0xb468c862b0ce6 0x814165848508b2 0x45c0d48309061e 0x16c40bc817d0516) (w 0x42c20b8b02822f 0xb7468c80e11112 0x16c422c802d0792 0x5e40be82cb061e)) (q (w 0x19e2085c28b091e 0x6a62d8868300a2 0x45e33f81170216 0x1f8c3ed836d062d) (w 0x83c02d88231052 0x170c2df87f303e2 0x1c33f85b1047a 0x45c4db8923101a))))) (q (q (q (q (w 0x1841af815480b7 0x16c22c80c30242 0x45c41289b7055e 0x12c41dc816c80b7) (w 0x1edc22c882f0cca 0x19fc0d488210016 0x16c15f8d35104a 0x83a02dc117136e)) (q (w 0x8f403980551396 0x17041c240618b62 0x16c065882f089a 0x19fc0d488210016) (w 0x45c4db8479104a 0xb43ed881e80b7 0x11e4417882508b2 0x2c187867f0b62))) (q (q (w 0x42c4108117136e 0x27c094402d80b6 0x208c3f188271b5e 0x2084412805b8016) (w 0x251c1d488e70746 0x1bfa04fc00b094a 0x93c30085bf0a8e 0xf94354880d013e)) (q (w 0x19fc2d885c30fe6 0xc3c2e082f10016 0x2fda04fc02d0612 0x27c085cdb1128a) (w 0x34d4004409f805a 0x252090c923022f 0x209402d88211112 0x83c02f8679177a)))) (q (q (q (w 0x1fcc090880d03e2 0xea447385c300c2 0xb7400584a5128e 0x116411e85bf0b82) (w 0x16e2d8867f013e 0x1992030c56f079d 0x1862d88061160a 0x2404acc910fe5)) (q (w 0x14c3c288208243 0x1d3c2e085bf0bde 0x32aa094c60f0ade 0x8e441381eb0eee) (w 0x15bc328860f0252 0x208c2748b0508f6 0x93c4f887cd0f6e 0x16c030883b101a))) (q (q (w 0x27c3a7867f0016 0x23a2030c02d0b62 0x19f45c8860f0b82 0x1d3c145880d00c2) (w 0x27c02d883b0b62 0xb40858825005a 0xc3c2d8834a805b 0x2c142d8836280b7)) (q (w 0x12c402d800b005a 0xf840f5405b8cca 0x27e02d842480c3 0x209431180511041) (w 0x12c4272837b0e6a 0xc3c2d8809f0cf2 0x20bc005867f005a 0x2c306405b80b6))))))) (q (q (q (q (q (q (w 0xe0c41687ee813f 0x73442c41298fea 0xc2429088291842 0x16fc411880d1052) (w 0xea43b1817d0516 0x6a6413867f0016 0x16fc33a860f11d1 0x208c08c860105e2)) (q (w 0x6a433f85b10516 0x208a08cc05b0fc6 0x170408c41918322 0x6a622283368233) (w 0x12c43128cfb058a 0x19fc0c841f18e0e 0xa2437e420580b6 0x1fd2104c5c30fe6))) (q (q (w 0x82211cc00b0fb6 0x8f41ae4205840a 0xc2433c87b70eda 0x203441287db0a8a) (w 0x19fc67d85b102f2 0x464005805b005a 0x24944104209840a 0x7c440942bf80a2)) (q (w 0x814104874f0612 0x2c01685b10516 0x2c094402d8232 0x7c63a187068253) (w 0xbaa104cdfb1019 0x90c2a985ef05fa 0x221c22282950c86 0xf940a7836f0dce)))) (q (q (q (w 0x209c0c585bf0a56 0x203418486750c1e 0x8242e085c30fe6 0x1d6c471800b040a) (w 0xb1608c802d0b62 0xb14165c8d3136d 0x1d6c471820911f2 0xb408c81f1040a)) (q (w 0xb40f8882f0b62 0x37fc2e5402d8232 0xbf437e857b03e3 0x11142a983cf0bde) (w 0x221c417836f0c86 0x183c005867f029e 0x23e42e085c30fe6 0x19e433a841f11c6))) (q (q (w 0x16c401682f10e9e 0x23e447182cb0232 0x19d420f81190e9e 0x16c401682f10cf2) (w 0x12c400582be840b 0xe5c2bb823d104a 0x5e433a841f09da 0x19e433f8205177a)) (q (w 0xb4178874f00b6 0x5aa016c1190b62 0x11342a8405b877a 0x5ae04388b68233) (w 0x27c40bccce111d9 0x2c0a102c7cd104a 0x45c43a420988de 0x22ac413423d8422))))) (q (q (q (q (w 0x154c2d385d50a6e 0xe9c0de89090e1e 0x17346c0800b07ca 0x1d343db83bb0fe6) (w 0x6c00e801900d2 0x6f215fc075124e 0x330c51c8603121e 0x74001800b0272)) (q (w 0x9643db83bb0036 0x1a43fe85a5104e 0x1fcc2e680751b02 0xa1c41142c5924e) (w 0x2c12c8829058a 0x1d43db83bb00d2 0xa1c20e81bc850f 0x2c3fe85a5104e))) (q (q (w 0x360400d801d00d2 0xeec49387f30b9a 0xa1e15f80750f6e 0x842ef85971085) (w 0x1b241bd88270ee2 0x2c3b388ad1042 0x226a010c3bb1266 0x85c2ef820d0afe)) (q (w 0xe9c48487710e1e 0x360400583e506f6 0x1edc1dd87f30b9a 0x249c143800900e6) (w 0x1694413420d80d2 0x843fe820d057f 0x11c02287b71b02 0x1fcc143800900e6)))) (q (q (q (w 0x8603485cd124e 0x63428180b51065 0x183c488420d8f3e 0xf6c20784de850f) (w 0xb2e6708008858b 0xb9641184b71061 0x1cd4175c00b06f5 0x4d43d6430f8202)) (q (w 0xd2e6f68854866f 0x35641aec9c91061 0x23544d7435f8cba 0xdee222864086c7) (w 0xe9a1c2c0f50df1 0xe0c41741d983b2 0xd744064397904a 0xe8e312843886bb))) (q (q (w 0xce3e68033105d 0x20ac40684371061 0xe9e3f188251052 0x2aec1ff831f14b1) (w 0x1cf46cd43bd816e 0x9fc13243c9938e 0x9fe1e183c884cb 0x30da1e4c40300a1)) (q (w 0x1b62d083e500da 0xc8418e8c0f1695 0x1a4c1798dba879f 0x93c08a81110a8e) (w 0x4560c1818911ea 0x9020c1c0d10ec1 0x12c408643db8c6a 0x329c2f343ff888a)))))) (q (q (q (q (q (w 0x2bda209c17d057a 0x2da45b8441d89a6 0x107e0288625021a 0x104e209863102fd) (w 0xa02212c66d0a29 0x10de2bd800b0da2 0x3992242cd0f14a5 0x2784144448f9c8a)) (q (w 0x12343f18191062e 0xa3429c89808513 0xa2424783179bfe 0x7d438789090b2e) (w 0x2c2e383e50502 0x15ec2958221104e 0xdb40eb84370422 0x123e6a8848e8443))) (q (q (w 0xa043878909062e 0x20c436c85c707ca 0x209c2bd800b0442 0x25ea110c36d03ae) (w 0x23cc1038317836a 0x1b6463f81791042 0x1c46ff82030af6 0xf9435486e70632)) (q (w 0x7d40fc814f0f2e 0x1ff40eb818b0b42 0x134e00588270442 0x20842338e5f11e5) (w 0x2082274c00b02f2 0x20ac2eb846702f2 0x1e5c18c8dff09d2 0x8b40fa8597029e)))) (q (q (q (w 0x8843fe818b0b42 0xa240eb800b104e 0x7d42cb84d31062 0x8860eb836d0016) (w 0x1b64418836d0511 0x2c46b857b03ae 0xa0c410428983ae 0x1de11b807689a7)) (q (w 0x57211bc3ed0645 0xd42274c13901e2 0x7021a8c43d0832 0x1a3440344198f4a) (w 0x280c46f4487890e 0x1c4453e88de89db 0x1bc349450387ea 0x9dc030450780e2))) (q (q (w 0xc24176406184de 0x90c307858684df 0x72c052872284ef 0x2961b38463051a) (w 0x20da0e5c00b0be1 0x11341f144638cd6 0xf9600583e487c7 0xee429cc44f01cd)) (q (w 0x125600584948aef 0x34221b3c44706cd 0x1b6a2d8c17f1372 0x2c19f45c38422) (w 0x126c14981c4867f 0x8b404d41c58016 0x2c046409b875e 0x22bc71b8100811b))))) (q (q (q (q (w 0x1f9410a82cc8203 0x2c0c58182842b 0x233c27085188307 0x866005821889c3) (w 0x84a10bc00b042d 0x2c10d42138016 0xa6600582988437 0xa6a14ac00b0529)) (q (w 0x2c1b0429b8016 0xdbe005836e86c3 0x53a2ebc00b1359 0x2c252414f8016) (w 0xea600583a8894b 0x1e622efc00b0e71 0x2c24b45f18016 0x126e005849a892f))) (q (q (w 0x1fd226fc00b09bd 0x2c27946098016 0x1836005881489e7 0x143a286c00b0a19) (w 0x2c2d0450f8016 0xf0600583c08b43 0x16da2a8c00b0aa1 0x2c36345b78016)) (q (w 0x18c6005864e8c57 0x1a2231ac00b0dc5 0x2c49c46438016 0x69600581a48c9f) (w 0x122a0b6c00b02d9 0x2c19d448b8016 0xa0600582808677 0x119a0fac00b03e9)))) (q (q (q (w 0x2c2b344678016 0x7ae00581ea8acf 0x38a332c00b0d91 0x2c14140e38016) (w 0x87e005821e8507 0xdfa335c00b0e8d 0x2c103437f8016 0xe60058038840f)) (q (w 0x6f2029c00b00a5 0x2c0b741bd8016 0x8ae005822a82df 0xcf223fc00b08fd) (w 0x2c125433d8016 0x191e00586468497 0x7ca000c00b0001 0x2c2d341f38016))) (q (q (w 0xe0e00583828b4f 0x1b21cbc00b072d 0x2c08c406d8016 0x151600585448233) (w 0x7621a3c00b068d 0x2c04741d98016 0xeae00583aa811f 0x23621b1c00b06c5)) (q (w 0x2c480466d8016 0x19fe00589808ceb 0xb12341c00b0d5d 0x2c26942c58016) (w 0x2e005806089a7 0x145a030c4b1061d 0xa1c19f468980a2 0xf24660428786de))))))))) (q (q (q (q (q (q (q (q (w 0x1a366f48db08793 0x1a3e40686010ff9 0x21b2357c8791cd1 0xfd425446c78c86) (w 0xfe61fc820c8953 0x1b262a88b2512b9 0x1b6629586030e29 0x109c1d6843107f9)) (q (w 0x17cc35843ad81a6 0x3441bf833f0b8e 0x14d42ed437f856a 0x109e17585a10ee2) (w 0x1002218c0e90091 0x30cc15345db95d6 0x17ce4ed8828854f 0x7d2291cc910a45))) (q (q (w 0x32c14d41f58b32 0x19b6125866c8d63 0xdc236dc18104e5 0x9e465b437199f6) (w 0xcd42764285850a 0x1dcc055433581ca 0x5a43f640ab88ca 0x7543be44ed8f86)) (q (w 0x1aa416c81f7039e 0x5a43f841d587ca 0x14428c41f78f8e 0x1fbc0b487c485b3) (w 0x1be64c486828dc7 0x1bfe60787851229 0x5321bbc37709a9 0xb940d2414d88de)))) (q (q (q (w 0x2c0441283d71046 0x3c45b38161021e 0x1b920d2c07508b2 0x1e8c58083d704b2) (w 0x11645b385c70e5a 0x43c00b8075029a 0x19f20a6c0f102c2 0x41c193815b0742)) (q (w 0x31415d830d160a 0x22242378459034a 0x5340bd810908e6 0x5e00b807501e2) (w 0x1edc12c82c91051 0x3160348823104a 0x41e22088bd0885 0x5e078801702c9))) (q (q (w 0x154c5c6862b105d 0x6c2c488ab08da 0x111400b816500ea 0x426078833909b2) (w 0x58415682e31591 0x41c08481a30efe 0x42619c80f1000a 0x1f345a9802109d9)) (q (w 0x5842c48051024a 0x3c40028ad102ca 0xeec278414d802e 0x1edc41588231052) (w 0x1fcc6c08069101a 0x1624028807d16a6 0x5c0788ad102ca 0xfd42e2814d829a))))) (q (q (q (q (w 0x42407883390886 0x145c3ee81608213 0x1e8a0adc0f1087e 0x14620d2c8df099a) (w 0x360410b81cd0b66 0xf9448481a516a6 0x6962c488df00d2 0x3c406388951831)) (q (w 0x1f43f9801b00d2 0x278c5a98d811656 0xf94484846b01e2 0x56c03e87f3034a) (w 0x5c03a8589003a 0x1f8a03ec7a30212 0x592063c7b702d2 0xafa03ec0f100fa))) (q (q (w 0x16520adc7fd1bfe 0x85c301814d039a 0x59422880691602 0x4241f2890902b6) (w 0xf541c7889f0732 0x2d4c3f98d811186 0x162403e80f107be 0x5320adcad1002e)) (q (w 0x3c403e816504b2 0x1194295873a829b 0xfd44e1850308da 0x56c270814d1192) (w 0x1f45688589191e 0x5e07880170212 0x19626880650a2d 0x14a40fb84f30dc5)))) (q (q (q (w 0x132c250839f1a1e 0x145c4bc851b0962 0x349c004407d8f9a 0x24fc00b807d11be) (w 0x38407980650a0a 0x3cc032835d02c2 0x23fc282816101c2 0x5c47f4065802e)) (q (w 0x5a472087b680fb 0x1f8c00488dd0f9a 0x1372084c93f002e 0x237426889df0736) (w 0x56e0708b66829b 0xfb403e814d0211 0x5c004406580ca 0x39042c4407d927e))) (q (q (w 0x1f6032807d02b6 0x11640708c6f02bd 0x24fc00b807d05ba 0x19600b88ff00ca) (w 0xc9412086fd1bf9 0x23d42e3870f0886 0x4fc05d810f01c2 0x86203ec7f300ca)) (q (w 0x1c3c48482410136 0x5fc02f85c707ca 0x6040cc8105064a 0x34bc53d87051506) (w 0x203403e87fd0cb6 0x1a40708cbd0fe6 0x11cc444846908ea 0x19409f80bb1606)))))) (q (q (q (q (q (w 0xa3202fc2dd08b2 0xc942e3870f0d4a 0x17c02482530886 0x2ec16e80e100d2) (w 0x17e0328823027e 0x180203ec2891051 0x17c0b2409b86ba 0x58441282dd01c2)) (q (w 0x59202fc2dd01c2 0x38422c805f00e6 0x4160bc805f85ba 0x24c04b81c30061) (w 0x42600b82ca8063 0x4142c480e106b6 0x1bfc28b405f80be 0x230c4eb410591be))) (q (q (w 0x1f320a6c0e10412 0x4140a6815b818e 0x2aa0a6c8df0a2e 0x24237812300b2) (w 0x5c2718ce10a3a 0x146c237815a80b3 0x2ac02c88ce8157 0x23745a9824680b3)) (q (w 0x2ac271814c8157 0x4240918b49007a 0x2ec104403d80b2 0x236c0b08043027e) (w 0x19401e815b01c2 0xd1c418403d80be 0x1dcc40687e3105e 0x11b427085190962)))) (q (q (q (w 0xfc202cc51b05b2 0x5c687800901d6 0x19402c83c711be 0x291202cc03d00be) (w 0x64434783ef0b8a 0xf440328607101a 0x36741ae8d0f079a 0x237c07280071c96)) (q (w 0x17c01e8059078e 0x237c02b803080cb 0x5c43d851b08d6 0xf402c806500e6) (w 0x2ec201403d80be 0x16623a810c80af 0x343a024c0db0091 0x84415405f8842))) (q (q (w 0xf4628813502c6 0x5c17f803c80cb 0x233a032c0650157 0x56c1e7812f020a) (w 0x4d449e816101c2 0x19601e80650156 0x5c16e80e11971 0x81200bc065007a)) (q (w 0xf4032801710e2 0xf62838698802f 0x20a2032c5ab0e89 0x902055c8230442) (w 0x20946fe8643164a 0x36e2e3870f002e 0x41611586a3029d 0x183c337866910cd))))) (q (q (q (q (w 0x1cd2084c2f10962 0xc7c451412f843e 0xcfa0a6cb710876 0x1bec3c5862104e2) (w 0x3c008849a82bf 0x6cc0d78212801f 0x5a60ef87f28023 0x244a0d2c32b08c5)) (q (w 0x6be08688b50ad6 0x37c414d82430a11 0x17c440241b38316 0x156414341c39002) (w 0x122c41341df8b8e 0x8161f988c483ef 0x20ac41884b70bad 0x34448186a6843f))) (q (q (w 0xe520e1c1c3029e 0x11341e0422b9206 0x91e6fe84948483 0x217c43283b708cd) (w 0x1d2a129c84b10d6 0xff212cc5270d3a 0x13140a842878d3e 0xe5c41041518762)) (q (w 0xaee3118dee851b 0x28c438184550981 0x147c2c342bf82a2 0x167c30785830597) (w 0x301216cc1d30d22 0x133c1e2841b1556 0x60415786c885cb 0x26f40ab88950a66)))) (q (q (q (w 0x116c56942ff870a 0x160a186c77108aa 0xdea0e9c1d30b3e 0xc9e2f785150aa6) (w 0x122219fc5450f6d 0xd5c3958d0f13be 0x674155434789ca 0x3d607a80ac833b)) (q (w 0x30431187930e11 0x12c438840c1815a 0xd6e3698a29088a 0x143a07ac0f50339) (w 0x6761758643061a 0xc361fa865710dd 0x95a02cc05100b1 0x2dc40864257857a))) (q (q (w 0x11c45bf406580ca 0x4b6096837686f7 0x2202011c56f0045 0x1d7432443778582) (w 0x18943c08112871f 0x1e0407e411387ea 0x19ca1ccc3f50c4a 0x183c1eb8aad1742)) (q (w 0x278a1cfc5f90bfa 0x5321aac51706aa 0x197a0a6c3f50ed2 0x2a1a073c0e704da) (w 0x11f44f1426d8c4e 0xf521aac3551bca 0x19d21e2c51913be 0x8bc3be43c787ae))))))) (q (q (q (q (q (q (w 0x62c62943cf8462 0x92417a854687bf 0x92e12586f08493 0x7ac2c2860f0cf5) (w 0x1d7c25884910926 0x22418c42f5894a 0x7f2044c1d70716 0x22fc45b82f90106)) (q (w 0x7f6119827e8107 0xedc514832b06e5 0x190a13fc44b088e 0xde43854373889a) (w 0x1b1a1f6c007026e 0xaec1a5844d01ce 0xaee2aa8af281cf 0x19fa125c24b0af1))) (q (q (w 0xbcc17b8111007a 0x93c2a388f5022a 0x60a01ec3e51212 0xc0a088c7210dce) (w 0x6cc0ec42f387ea 0x80c103825901aa 0x15ec0c5832b1be2 0x53c3cb83e50dce)) (q (w 0x284425885fe84b3 0x14ac09986df01c2 0x1822181c20d07ea 0x8321a5c64307fe) (w 0x131c39b43ef99ee 0xf5c07e43f18b32 0x1f946e4864887e7 0x14e4106882087ff)))) (q (q (q (w 0xdfe229837e8807 0x2d4a20dc46d0d11 0x64c3f9442190d2 0x7b610881ec8327) (w 0x1fca0f3c1e70fe5 0x1ec3f9419f833e 0x1e603c87f280f7 0x1fca113c2270fe5)) (q (w 0x8440d342238446 0x10ee3bd87f2834f 0x286a21fc2111499 0x1eb43f944558422) (w 0x118e1088b3088b7 0x1fca232c2110f79 0x249c3f94195832a 0x11ae47787f288d3))) (q (q (w 0x1fca237cce70fe5 0x8445dd44719a8e 0x122665e87f288e7 0x20fa248cd670fe5) (w 0x84442d44a18422 0x131e108888e8983 0x2a7a265c2110e09 0x24dc3f944cd8422)) (q (w 0x13861088a3889bb 0x1fca271c2110fd5 0x84422844ed9b2e 0x12d610884b488a3) (w 0x1bd203fc21100fd 0x84428544f38422 0xe0610883808a07 0x1fca284c62f0fe5))))) (q (q (q (q (w 0x84409d450b9b16 0x143e10887188277 0x1fca28ec2110e4d 0xecc3f945279976) (w 0x14a610885a68767 0x1fca299c92d0fe5 0x8ec3f945458e62 0x15663f087f28477)) (q (w 0x1fca2c1cceb0fe5 0x1dc3f94337866e 0x148e29187f280ef 0x1fca2cacc8f0fe5) (w 0xa743f940f581ea 0x846108837a853b 0x1fca1bbc3770fe5 0xe3c3f942ff85fe))) (q (q (w 0xe161c287f286f7 0x20821c7c4070fe5 0x21c10c4407802e 0x4843d940878116) (w 0x21840a185468433 0xb6412185468287 0x12e427e42d985f2 0x22e045816a8b3f)) (q (w 0x58a0b5c2d9117d 0x169e00b816113d6 0x2d4a2d5c7cf0c69 0x101c0ce45f980a2) (w 0xdc38e41198232 0x7e454a870d110a 0x1c7c44684070562 0x6f408c87710e1e)))) (q (q (q (w 0x168c2e38555033a 0x209c412882b1bfa 0x20bc32e857b101a 0x8bc10941198b7e) (w 0xf940828909039e 0x3642082c18b0aaa 0x3429f83190aba 0x284122869d065e)) (q (w 0xf9437382950532 0x80c0c5814f0f2e 0x1c4126869c801b 0x73c17c831905ae) (w 0x3fc101800d1b26 0xf9439a86a9057e 0x209c412883105d6 0x10b2006c119101a))) (q (q (w 0x1a418c40a18e26 0x67608782d502ce 0x163c35b83bf02e1 0x1984331855b0d5a) (w 0x6740ea82f905f6 0x186c30e80cb01aa 0xdbc14c82950aba 0x1cd40c5844d0c56)) (q (w 0x1b9c0c182eb0f3a 0x19020cec40707ca 0x2dd426286630ab6 0x1adc0b8808702da) (w 0x113417c82fb0d5a 0xbac3c88735080e 0xb5a043c3e51212 0x354148897b039e)))))) (q (q (q (q (q (w 0xac4043848b0406 0x60c103819d0566 0x62c1f286e70d52 0x2034413883101fe) (w 0x34203844d0232 0x21e4908458801b 0x36417800d1049 0x2ebc08cc2770529)) (q (w 0x1b9c1758791192e 0x62c29e851f07ca 0x6760a787970aaa 0x6745c683570449) (w 0x209c415818b0aaa 0x3440685bf0516 0x1fe429141bd81fe 0x229400441cf812a))) (q (q (w 0x1f342298821053a 0x51a0eac445039e 0xf5c0658429088a 0x18444c2829b054a) (w 0x25a41f286e7049e 0x53c3cb895d064a 0x20840708560828f 0x6745c68147020a)) (q (w 0x20c40c5895d064a 0x15ec145880d104e 0x53c3cb81bd001a 0x8fc410400d81fe) (w 0x2f12082c42104ce 0x1114072400d801a 0x36006882e828f 0x196432a8b591a55)))) (q (q (q (w 0x1941cc8050837b 0xabc0de882080cb 0xa5414d8445075a 0x93c0c586431452) (w 0x209c412882b1bfa 0x1b9c1758735101a 0x25a42e3870f07ca 0x96441341f9829e)) (q (w 0x1944108213901a 0x7e600680ff03f2 0x62c442887f0535 0x209c412882b049e) (w 0x1c3c1f286e7101a 0x101c07f82458b8e 0x84c203424d83f2 0x7e607f81f9049a))) (q (q (w 0x1eda0dec46d0379 0x208424c823f06ae 0x2ebc14d82af037a 0xa2c413882b0316) (w 0x53c4b483e50dce 0x3fc0fc880d049e 0xd645fb424d801a 0x24c44df83a3116a)) (q (w 0x340fc824d0c4a 0x7ac2a98bc083f3 0x10f419283d70a7e 0x1b9c14d80cb0882) (w 0x20840a7879707ca 0x2ebc222827f055e 0x37f40c586430756 0x93c413882b1062))))) (q (q (q (q (w 0xf9437382eb0e6a 0x209440685c70e1e 0x7e4006857b01fe 0x7ac122840683d7) (w 0x1e0c45441eb81fe 0x91623687550a2e 0x145c3db805f0a35 0x208411f84990902)) (q (w 0xa6c15780cb037a 0x209c415818b175e 0x7ac145880d049e 0x53c4b483e50dce) (w 0x23da02fc00d01fe 0xd6c41041bd8aae 0x209402f882b0426 0x7ae07f82eb0e6a))) (q (q (w 0x20c46fe83ab1045 0x7e441281eb049b 0x1de428f83de83d7 0x84c410846d041a) (w 0x53c3cb828b104e 0x17c0f580ff001a 0x84c20d882083f3 0x17c0f580ff03f2)) (q (w 0x17c109400d801a 0x3607f800d080e 0x17e23d826d1c0d 0x2d9c24486ed067d) (w 0x362df800c83d7 0x1f340e7c527039d 0x190c2c8845f0fc6 0x20944158dfd1046)))) (q (q (q (w 0xdcc41541f9905e 0x36a109c82f104a 0x117c6ff87cd01c2 0x20ac412817905c2) (w 0x208c6fe859084b3 0x49c26a42678fc6 0x3540c4829a84db 0xdbc37381188313)) (q (w 0x1714006411987ca 0x43c1eb84ae801b 0x25a412784bb0bfa 0x934412427f829e) (w 0xa6618f841c852b 0x1b4430484b1073d 0x53c4b488251bfa 0xa6e406800d049e))) (q (q (w 0x17f4307844507e5 0x1b4447482010da6 0x1cd441281f91056 0xa6c0a7896905d6) (w 0x2034127800d0516 0x43c093809a83f3 0xd9425884ac8137 0x1b443928a290bfa)) (q (w 0x2094418882b1052 0x53c4b482eb0e6a 0x3404d84a50ebe 0xa540fc880d049e) (w 0x45c16e41f983f2 0x342c23483dd144e 0x25a41004117871e 0x45c1278017029e)))))))) (q (q (q (q (q (q (q (w 0x45e00681f9101a 0x7e608b800d05c9 0xda424b82350379 0x186430b83bb0a1a) (w 0x23a43db81d30e4a 0x20c441588290da2 0x13b4252875f104e 0xa2c40681f90136)) (q (w 0x11b407e409b801a 0x185419488f681fb 0x3f44178a61030e 0x16742cd83d70812) (w 0x19ac10085fd0c1e 0x20ac41486d111d2 0x93c3cb828b104e 0x45c006814f12d2))) (q (q (w 0x20a204dc80d0136 0x20c4415882309d6 0x174c2bc40fd904e 0x20a436888f10716) (w 0x203414588271056 0x53c3cb83e51212 0x26c00684a50ebe 0x15f413f88228137)) (q (w 0x21dc0f983650afe 0x1dc41a68345111a 0x20ac2e3870f05d6 0x61e4f2809a822f) (w 0x1e423480870b11 0x63078000810f 0x514264859b1855 0x28a408b840b05ea)))) (q (q (q (w 0x1cd44128dfd0da6 0x1974252875f05d6 0xbc447a81d71056 0x93c00688290a8e) (w 0xe6a08bc187101a 0x277c0aa81610206 0x139402e81ab17e6 0x36fc01e87e30a26)) (q (w 0x43c1f286e7105e 0x20a42a382f111ea 0x44fb405d849e 0x6ac3db4001899e) (w 0x441181910ea2 0x23d42a382f1022e 0x1c3c415882903ae 0x93c00681870b8e))) (q (q (w 0x10043fb4001901a 0xf0c34b41038bf6 0xa1a08bc82b0f6e 0xcf40a886d30462) (w 0x209408b81791042 0x1e3c17587710e6a 0xbe412483e50d52 0x4418824f0a8e)) (q (w 0x3440688291056 0x129c4114145830e 0x2614258849307ae 0x6ae1b2810f1622) (w 0x20bc0decde10051 0x16642c281450356 0x20c43c781d711ea 0x1e743b8882b1052))))) (q (q (q (q (w 0x25a41f286a905d6 0x61c252875f029e 0x4406824f001a 0x105c06184008003) (w 0x30e26d87f702aa 0x1a4c30983431231 0x317c5f4816d00b6 0x208c08e82f50236)) (q (w 0x11341b087cd0186 0x171c38f82eb0e6a 0x43c127814f12d2 0x1d640b98300828b) (w 0x2e34d800b0de6 0x1fdc08180b102a9 0x20bc005882309b6 0x1f8c178810f0cba))) (q (q (w 0x51402e88248017 0xbc43f1800b0c7a 0x23d42a381430312 0x20ac414824f03ae) (w 0x1dc404d8531101a 0x61c1f286e705d6 0x42038017001a 0x179435d81708017)) (q (w 0x6d45b2817700bb 0x223419e836916ea 0x20ac2cc84071bfa 0x1dc439a81170102) (w 0x26e2e3871f05d6 0x20bc04d81bd1049 0x1e3c17c85850356 0x151c0a182490b32)))) (q (q (q (w 0x20c412781d711ea 0x1dc4406882b1052 0xf9435482eb0f3a 0x12943af814f12d2) (w 0x2c000800d030e 0xffc13d837c8003 0x4006828b0fca 0x2c4f2852a8017)) (q (w 0xc3c206861e8137 0x36bc3f140b18b6e 0x1f3441183d7039e 0x111422f820d112e) (w 0x20bc12083c11042 0xa2c32e8827104a 0x1cb42958001101a 0x40e415800d0b8e))) (q (q (w 0x2e342228b171041 0x6741e0824112ba 0x209c412882f0316 0x53c3cb865d0516) (w 0x20ac081880d0002 0x516065870c8207 0x2094417808702ca 0x171c38f8407104e)) (q (w 0x10240e341558206 0x1e3443086210522 0xcc44bd8d93006a 0x81c15982b1045e) (w 0xe2c18c844d12ba 0x20bc0c5819d0bee 0x1e4432e8827104a 0xf94373890905d6)))))) (q (q (q (q (q (w 0x53c3cb85c70e3e 0x554203800103ae 0x340818829101a 0x84c41040359056) (w 0x5564f280348207 0xa2c12c830304cd 0x171c472880d0002 0x20bc412800d02aa)) (q (w 0x14946e241738206 0x1ad435c86c30d7a 0x6ae1198e5a830f 0x267c2c283690991) (w 0x34c28341b583ae 0x174c0af8919116e 0x157c20781b50b36 0xf94484862b06de))) (q (q (w 0x5c20afc4a50ebe 0x4415a82b1030e 0x5042eb81ab02be 0x12943af83e51212) (w 0x1974298882903ae 0x462038825089a 0x16842bc85d30c81 0x32dc147851f0c1e)) (q (w 0xbac3c886751942 0x90c0eb84a50ebe 0x168403783ce82bf 0x71c06a82930cfe) (w 0x1f8c0a1815f07ae 0x101c412844d0022 0x171c38f83e51212 0x554417882903ae)))) (q (q (q (w 0x5cc0008035101a 0xd2a008c82b001a 0x3404d40359bfa 0x6bc411406f8022) (w 0x20942eb836d088a 0x165c3a284b11056 0x1294140875f0af2 0x14ac037882903ae)) (q (w 0x34008800b0a3e 0x20ba008c80d0002 0x209c41888250576 0xbac3b8882b1052) (w 0x2794037c00d0022 0x20c40b5882e82ab 0x20ac414806f0a62 0x12943b8879d0ebe))) (q (q (w 0x2034000815505d6 0x208a037c00d0022 0x37f42014155843e 0x1f8c0e787cd052a) (w 0xbac39a879d07e2 0x2034000828b0a56 0x20c400688291056 0x57e4f288250022)) (q (w 0x1f3411f844f03ed 0xfc43f18407039e 0xa2c0af82eb0f3a 0x20940068829101a) (w 0x279441580111062 0x36343c480b082bf 0x8c411781770d7e 0x1aa42138a2518fe))))) (q (q (q (q (w 0xbac1f285110ee2 0x1bc31e8001104e 0x444188599104a 0x20340af81d71056) (w 0x9b20b9c00d1052 0x12dc6c688230682 0x1f8c1b287890162 0x31fc2c287490dee)) (q (w 0x1aa43af852507e2 0xf9425285110f3a 0x14c40eb859905d6 0x18f4406800102e6) (w 0x34414882b00de 0x57c41280111062 0x5dc198805c8163 0xdc118822f12f6))) (q (q (w 0x62c18c8427040e 0x1c7c1f286e7080e 0x10245e440378b8e 0x17746c685b700b6) (w 0x5c42278adf0bca 0xdc29287490d76 0xfc463f85850102 0x1aa438f875f022e)) (q (w 0x144439a87710f3a 0xbac1f285c7094a 0x57c0eb80b1080e 0x20a441888250b32) (w 0x4440680011056 0x46037863d001a 0xbcc07080491cd9 0xc542be827c806f)))) (q (q (q (w 0xeec2ec80370f4a 0x15541ab81cf0f6e 0x20bc41589e5104e 0x161c0288264806f) (w 0x114c410820d114a 0x325c2a8860f088a 0x209c01b87cd171a 0xa2c41789e50a56)) (q (w 0x4400088291056 0x1c3c17587910ee2 0x340a787970b8e 0x22024c00d0136) (w 0x254558838f1a16 0x16e406800d039e 0xb6c3f1852703a9 0x114c410820d1046))) (q (q (w 0x16c3e68b8d0aa2 0x2034000852b104e 0x20bc41888291056 0xf9435482eb0f3a) (w 0x3414585c70e5a 0x16a02ec04913ca 0x183c0d4405b8092 0x1e9419d823f0382)) (q (w 0x19c106835d1042 0x119c410406f9062 0x370c28b83af08da 0x208c55882d30962) (w 0x14ac413805b00de 0x20a4415880d0516 0x17400080491062 0x342e3871f0022))))))) (q (q (q (q (q (w 0xa24466404993ca 0x6ac3db834703ba 0x1404406882b1052 0x4325865d0092) (w 0xf944848011001a 0x1a5c3d7808280b7 0x16640eb8d810f6e 0x2e340ce816a80bb)) (q (w 0x17416888230b52 0x44000882f1062 0x24243ce87710752 0x20ac252875f07ca) (w 0x3402d82eb1052 0x16e024880d0516 0x2a442cb85791051 0x147c295839108fa))) (q (q (w 0x4406800b0c4a 0x16c252875f0022 0xcea005c00d0092 0x37841ae878f04ee) (w 0x20c46c1851f0052 0x44406882b1052 0x1aa417587710002 0x16c252875f07ca)) (q (w 0x6005800d0092 0x133c33385eb1421 0x4605480008017 0x30c31182f51045) (w 0x1f8c46e810f1042 0x171c47281d7007a 0x20bc1f286e71b7e 0x151c17888f5021e)))) (q (q (q (w 0x20a4008880d049e 0xdac381403d801a 0x184c0b6869d0686 0x46c08e8be90256) (w 0x208c1f08c5f05ea 0x11340c487e30186 0xf400b84070286 0x1cb438f81d7105e)) (q (w 0x25a41f286e70b8e 0xbc447a810f029e 0x44406824f0a8e 0x6fa01ec00d1052) (w 0xf45c68baf0316 0xf94373880d0516 0xb2201ec0010022 0x5e441187b71bfe))) (q (q (w 0x171c387828b07de 0x4008800d1052 0xaa024c825007a 0xc6411687b700d2) (w 0xebc0eb838b0112 0x12c4316817f037e 0x12441083830c46 0x2394417880d005a)) (q (w 0x441f289090b8e 0xf400680011052 0xa24411402b904a 0x2034000828b07de) (w 0xf400688290022 0x1044d84049904a 0x1a404c8097004e 0x22418c822d0f6e))))) (q (q (q (q (w 0x9e1d781d70716 0x158c0db81750c41 0x1b0413a87890eae 0x130c0138a310636) (w 0x188c1c484b10fb6 0x124410844d0706 0x19742e6802b0fc6 0x2394417880d005a)) (q (w 0x242417587910b8e 0x4414801107ca 0x9e412803d001a 0x2140b885070d69) (w 0x62c1c58319040e 0x170420381d7104e 0xf9437389090282 0x1c2414883c68057))) (q (q (w 0x90c41788270916 0xac3f181430b82 0x3e40138407089a 0x171c38f880d105e) (w 0x3400088290022 0x462013c825007a 0xae29588270316 0x1f3422f802d8b82)) (q (w 0x209401e8027171a 0x4008882f0516 0x4543f14027801a 0xa2c14b8baf020a) (w 0x2aa01ec3e50dce 0x209c0c1882107de 0x1f341f286e7105e 0xa2c23c8b8d007a)))) (q (q (q (w 0x344148011004e 0x2013c001101a 0x9e013803d8b82 0x151c2bc82430595) (w 0x19dc33982f10b2e 0x126089841e8083 0x1b440eb818b0495 0x1d7c3cb8829104e)) (q (w 0x3402dc14f094a 0x176008880d0cba 0x9e43a785e3100d 0x1743f283ff04f6) (w 0x4006828b0a56 0x1840204027804e 0x12943af8829104a 0x42e0802680bb))) (w 0x3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980066359),(5,626472622171603135658353942643),(6,15772106807),(7,517972787932028935),(8,12482699310),(9,8523220013704555978866),(10,1139534413333717165),(11,1761313),(16,102814136262769),(17,626472924402999487571951165616),(18,136904298659993),(20,13577884581334025592879),(21,579425456084811334407837638703),(22,596757825560626272885600084015),(23,9150666050926625734753),(24,62871522002217068389302406),(25,1116976276310638614),(26,76473745650100592972668960),(27,4103824456379466329663016617554425151186886702),(28,4243233078744349106190),(30,15503671351),(32,896345062003707906889892716591),(36,1139547611097391218),(37,183632468197390),(40,121510666362994),(41,70730646931578211273465906),(43,981901281160552563),(44,9335174017465445458034),(45,70730646508239292786466863),(46,5132053815193468985092373939085344),(47,9187564028380088311922),(50,9335174026812301434994),(51,15101288605),(53,1504258905759424519),(54,8486322008206633984042),(59,6383339152709354840110),(60,9731956782),(61,9597706286),(62,1053928080819052591),(63,1035928529475338287),(67,123154899255329),(69,91277847348960285098778641),(70,517964540790104090),(71,517963990832963606),(72,53198934853679317580349574),(74,10268762158),(79,123154966741024),(80,963220717927865925822547918918),(82,31608697295080418924138855075098418329493780447238),(84,1974318),(86,1035928528602734689),(89,102816619323506),(92,1139513522344231051),(94,950359589014364275),(95,1099002568590942322),(96,3925396699439084743430924066422908885637193760),(98,100953571061030451168731250),(99,85771570913305),(100,1117019163707097185),(102,129207314276466),(103,13577920662914649423920),(108,1540279456911474758),(109,8855446079904683008014),(113,8043483056850581782560),(114,139103322177681),(115,7140032177227444083076540836536352),(122,69521167556555817523879982),(125,12323388868189596540945),(126,109417084915129658791116915),(127,1925166),(128,871582331249567652529100824664),(129,1117024664017354784),(131,8043748798918967836787),(132,14020629006585658056810),(133,139104932995297),(134,1139547609688113266),(136,103669853607938883508887577),(139,111230030490288337657274415),(143,1085488471173906636),(144,84122438549550),(148,614085967374930066595136536608),(149,1558296054712647754),(150,986401031759044747),(151,874021033058849703535061688342),(153,1040451924875460722),(157,76473192153242926383783983),(162,12618253056488432738391),(163,139103321595993),(164,1058466323049701515),(165,121510666264714),(166,9187519003931036016754),(167,420),(168,1585335794821341216),(169,136904768463029),(170,1135039062123225176),(171,69521278376613707965841523),(173,85772108693537),(174,84672462856327),(180,102815948431406),(183,53332219731985),(194,12618090917005437362198),(198,1017933926738837618),(199,727942899128487870845396770822),(200,119857236893723),(201,100616656707630),(202,765704855117422638),(205,837770147146031219),(207,127005875298350),(208,69521278381151396816289907),(210,69521499733040088539127879),(211,1035920284480225327),(213,11142342386106293936145),(214,12282183704),(215,9335174024612539990130),(216,1053968764427460658),(217,886458763679773548573985464342),(221,842273745968218226),(223,1974374),(225,69521278227975674916429849),(226,6936868843000473018281953585455155),(228,131957033476281),(229,311),(232,563012631691485213),(236,47834259308566),(237,1630361895557357579),(238,123709823811729),(239,36574212297355938035589142),(240,100953940049995807582715918),(243,102815813951534),(245,9298145383937890172960),(246,1053936882281431087),(248,8634112174271495274543),(249,58829979648070),(250,563012083009675306),(251,126449743486998),(253,132506252443793),(254,309519165923789312967598931985),(256,111834272426527470155358258),(257,463903200903553035),(258,1121520566727778418),(259,11437373171306787553299),(260,123709488251033),(262,8338914727845095194738),(264,75264192600716640523984943),(265,1117024664016314400),(266,76472896852210410891444338),(267,1360113478899417102),(268,47153494062834280156217377),(269,1360112928808026126),(270,846818694760842776950768074774),(271,1135039054003003480),(272,1035886744274690095),(273,94019452526638),(274,1080943082385825830),(275,11476787246),(276,128103306305670),(277,15533140412437671641110),(283,986406530055766216),(284,981870487183949856),(285,98967925956654),(286,5645361287974604906543),(287,100065759387671),(290,76171514195260714870562931),(291,131947905613856),(294,1135039062123225120),(296,626468390340871114055342456947),(297,614090803668837668365634642007),(299,1121514516997644435),(301,132503701987442),(302,1121499123834839191),(303,102816619585650),(304,100617327632498),(305,102816350888050),(308,819754100241612915),(309,5132066189152294008878099034480755),(311,1139513521673158810),(313,1053968764359983142),(318,183623811153990),(321,1053962167290355738),(322,115461137539186),(324,702620371849273391),(326,1117015867252146208),(330,1135039062526869536),(332,76473745650166570784825548),(336,72544293987523164351414387),(337,6899906535768877908119),(338,544999334170386520),(339,76171477238696330990502002),(347,4464512927989814886425),(348,103371643899063401802555474),(354,517967839459205205),(364,940943842255763620476385353773),(366,123155772538913),(367,1414228693244788762),(373,413),(382,9335065929974877135021),(383,3992146486540372869494031026189837432487993390),(390,71032878418063697518968946),(391,53332488683552),(392,76473745587108477003858034),(393,9298001285247925452954),(395,31736221446968253834412038),(396,463901001343385614),(403,7626782769406889015699237510258804),(409,74962256289213459215089696),(410,139103322169489),(411,842273195205484590),(413,563013732679901244),(421,76473745082646489094291488),(424,74961665952865759953879190),(425,76473745564587181741637746),(426,136904298946705),(427,139103321661585),(430,138550948626493),(431,698126667759460411),(433,563012083009683516),(435,240187873967672305668554113030),(440,9298276038360434098290),(442,1058469622188712090),(443,9187316318854703898670),(445,9335174024062179360814),(446,9335174029561348718773),(447,544998782669348889),(448,9335137971623983226927),(449,544988887064903712),(450,7932937721840172687406),(451,72846267147486191104483442),(453,91277847448039477437923375),(454,1630361895557636173),(456,9335174024612942643314),(458,12618554848791562485782),(459,1117015858729320480),(460,9335174024062784168050),(461,66498742439654141279289496),(467,623994323983093671377293148192),(468,424),(473,9334894760748007702574),(478,75264487744113822135902359),(482,1080987620392665232),(484,995415378645115026),(489,9335169526510873321587),(492,594280740356571452454466150447),(493,100948663637102303664816142),(497,12987052816778589241376),(498,432),(499,62129386676241),(500,34457559077345613054541842),(501,6937411062853300212682059015684176),(502,1058466323317743731),(506,120410953375858),(507,990912328974688403),(508,8338914727844826472562),(509,120410684416114),(510,1837521980254511180),(514,7626800098753644282063944331755574),(515,704545),(521,1121499123834781831),(522,124259109585010),(524,12618608891985278984214),(528,132506252402845),(530,9335156013512968044752),(533,32438948806682),(535,940939013525403965817992208413),(536,1035946124077326450),(537,12323397936965328486480),(539,1035891143395065898),(540,9187577558973267247304),(541,1859630),(543,1053958323831988271),(552,8486326530504804917295),(554,1035943925054070831),(556,123155772473377),(557,6899902023371278147630),(560,1121523865665241272),(561,76473192009122788559372335),(562,569508639874070957905968783407),(563,481941791085092944),(564,9799065646),(565,833259400894464046),(567,968374537145081902),(568,828762946549137454),(569,9187564044321865908271),(572,139104395993241),(573,136903761952921),(575,563012082338103325),(578,9187491979584224264337),(579,5132066194593862289307869608345714),(580,10067517486),(581,56630755123222),(583,12282208401),(584,846779545893888046),(586,53332220182560),(588,4169428079252425007121),(589,517972787932479526),(591,436897547735752736),(592,9003065053097269018671),(593,8670811987839701573747),(594,416),(596,990912328974418034),(597,1139534415481356442),(601,34759827421229969580310534),(602,1035946124077326383),(608,569516196250901509625036562479),(611,69520134534365949092315183),(613,126456119320623),(614,968374534997590063),(617,1053962173934362650),(620,127008090284167),(622,102814404665390),(623,63779392733266),(624,8633918497493259206703),(625,70729060223369592003510319),(627,36574286124865180886564896),(628,986406528444670087),(630,10335952942),(631,134155586912370),(632,32342123342433154566053902),(633,76473192009125537338515503),(634,111829881547431942942285874),(635,12322888965331752443921),(636,32989308665882),(637,4169450593403546238990),(638,1558304301117038618),(639,827020117203354897939654737934),(641,1053962721878499375),(642,1139534415481421978),(643,213858165866511),(644,986391135013363758),(645,84672664100910),(646,563012083009323025),(647,70729097265501268687601711),(654,69520134538887691735285807),(659,10537230382),(660,11142482000992471924750),(662,139100771664029),(663,15705333875),(665,842267148361449518),(668,12986944724889504055321),(672,139100771729565),(674,968358592347521070),(675,481918149437308975),(676,129205234262155),(678,12282028048),(684,6936818029516498550830),(690,8634112177563386011744),(691,66194370657973198062354454),(692,7261716727097430492021553269448794),(694,563008783400542234),(697,83571004678233),(698,126458199097358),(699,12986944724886282772497),(700,13355929156955920621615),(704,129202280341551),(705,14429937710),(707,134155586650226),(708,123155504037921),(709,1139547609016713330),(710,1139534414541709485),(714,10067435566),(719,12765628837499559452698),(722,463901001410535438),(723,819739804778512417),(725,614090803299830695214692704348),(728,9334894775044209459368),(729,1058460825155879027),(730,1139547610023633080),(732,842266599142613106),(734,1135039063399309484),(737,8486326530504804843567),(739,428),(740,72543814282076662012780625),(741,1053968771273375758),(743,129665780637790831972638742),(744,131956428898385),(746,1504264402646474766),(748,1657386792527921232),(749,72543851175597248313688179),(751,58830046847058),(752,12618117929805699014681),(755,1121499123901980838),(756,842273745229897842),(758,1504261105521393678),(760,517970588104065111),(761,128655343083563),(762,100953940049995807583232080),(764,1085491219885908082),(767,106394622792095407274688544),(770,842271545871089778),(771,9298240005717674639516),(772,53332488618016),(773,9335174029561080242357),(774,53801811172330366824841242),(785,12987052816778924843040),(786,139104933027954),(787,136905641074802),(788,136905372737755),(792,563003285641101341),(793,8080637777418975797363),(795,79172421353519),(796,9298280537012527595635),(800,1693419988130267224),(801,62128917250080),(802,648596970684858415),(803,83016886444082),(804,1139547610090717298),(805,9335133493865563725938),(807,1135026959375073312),(818,508963388580306958),(820,1711436585662906428),(822,307043890308155370335036063782),(831,11142315338119445266446),(832,123709756645515),(833,30239925518358),(834,14698127495),(835,309521584070549423609117614102),(837,132506252435609),(838,136905372737693),(842,12282159242),(848,1035948325248360595),(852,3547451),(853,29319698144468883111936022),(855,8080651302515938771098),(856,1396198901304148006),(857,12323506031598225203214),(866,871585959134110364018242494496),(869,3350823),(870,120409074057386),(871,9298280537014675341427),(872,128658296430691),(873,1585329197751664672),(874,968376736503914610),(875,9187564039927108395208),(876,70730536237639808068935794),(877,1053968767850012742),(878,871585958027008451779867836448),(880,626472924402940925382088851629),(882,1558374128561045530),(883,3547447),(884,1585399016740061272),(885,9335174018562608398450),(886,138548934877277),(887,3416379),(892,569520124632220564321810636822),(894,1974378),(896,75264487744117670493724786),(899,1139547609687761010),(900,1540287703315832914),(901,8080637785666051260531),(902,12618117938603604238358),(903,3514703),(906,1040449725516931207),(907,8338910223695779127410),(909,4243233078744013266991),(911,3514711),(916,1017928977057505394),(918,3514715),(919,36574175471421786637598734),(921,13577366650333239771216),(927,76171477238713925323776114),(934,842273746773524594),(935,1139547610761625714),(936,12322934006825852723217),(943,3416427),(945,3481963),(946,1121496924475826326),(948,9187491979034468393074),(949,1139534964968824946),(950,124259646742642),(954,3481969),(963,76473745654661923538010226),(967,94909975052706117683920943),(970,972895729294139506),(971,3449191),(973,9335169523761758806131),(976,14429905030),(977,981902925864427635),(978,15436791879),(979,1017933926738862194),(980,6863013045421294633075),(981,1121520564580032626),(984,972895731307700371),(986,8855486620552029077654),(996,13356005721448725102683),(999,1117015867252736089),(1004,75263971167721363864731762),(1005,119857237205085),(1010,1139547610090455154),(1012,9335038899576925937778),(1021,842274297670320242),(1023,626472622134709627167352127603),(1032,13356478657134496407594),(1035,8338770595064497520754),(1036,129205167079563),(1037,8670816494190054449266),(1049,986406526230118514),(1053,16980074653),(1057,1062978718233084019),(1060,1121520564311597170),(1062,8338910223695174844530),(1070,828762947287335026),(1073,76471457997153916479946886),(1080,118210050629785),(1081,986406525961592946),(1086,1135043461982617789),(1089,986407080079843475),(1090,12322934004627232448526),(1093,4612194984013112664081),(1096,1017931725567844466),(1097,1121496924475957398),(1098,7785363769252576936051),(1100,1053963273782337650),(1101,1892458),(1102,3481959),(1104,9335110950026084720754),(1106,118761685409906),(1108,623997044287575774020696080499),(1109,1044962120431878259),(1112,70730241085215083955568755),(1113,76473745587107379573063794),(1114,1139547610493419634),(1116,6899902032168378056819),(1117,118209782169742),(1120,12322934004626560786446),(1123,1040450275608158358),(1124,986407080079573106),(1125,139104596893867),(1128,104580126879701933228777498),(1135,123709622509772),(1137,132506252378321),(1138,3514721),(1139,3481935),(1141,3449143),(1144,108207494967663784778072111),(1145,13208337187767973240879),(1148,139103322218696),(1149,3481903),(1150,120406926311558),(1151,14698111110),(1153,3449175),(1154,1117015867454496920),(1155,120406792085638),(1156,3547439),(1157,9597673518),(1158,34156139382768388725407758),(1161,139103053766856),(1163,3416445),(1164,213310893555784),(1165,10335903790),(1166,12550496302),(1167,100616455241875),(1169,12550611091),(1173,120409073827982),(1177,12550627462),(1182,10335953035),(1185,2892111),(1188,886401642303830731208834768966),(1191,9335174030110500782264),(1202,1135030266030686301),(1204,3449203),(1205,8486484158686758821927),(1210,14429642890),(1222,1117016417008984216),(1224,11476877451),(1226,14161232019),(1228,1053963273782313099),(1232,129208120270962),(1246,1035946125889290374),(1247,136904298930380),(1250,85221950218374),(1254,118211594215559),(1257,136351858401432),(1263,15101296841),(1265,123709890977992),(1266,1892398),(1280,111225640025575111036100625),(1287,1121520016703504534),(1291,120409141239986),(1299,14698127502),(1300,1585329197751697440),(1302,84672462856331),(1304,1585333595798052896),(1317,118761685926023),(1321,1121520017039089872),(1323,120960977576075),(1341,12349530259),(1352,1139544861982859464),(1366,9335151511563212128460),(1370,3210111812980367835146),(1371,8634098644228005576842),(1384,14429593735),(1392,27506272508045244336586758),(1399,120960977551547),(1403,76473745650166570851860680),(1405,118761685434451),(1410,139103053611165),(1413,132503232192657),(1420,129207382007947),(1445,132506252443860),(1448,10268819591),(1459,14698127510),(1465,1040450275608289415),(1470,1139547610493149365),(1472,1139539913106481325),(1478,136351656902713),(1479,968376736504135827),(1487,1008891537675518010),(1490,2974049),(1499,15101263965),(1500,9335174029561080512725),(1503,76473745636648624875774153),(1505,1121528812863414441),(1508,36272091640008665385730100),(1519,1121530463137489065),(1527,12282183827),(1531,139104932864208),(1541,12282175630),(1544,120410617757883),(1545,102816485294234),(1549,981904030141407378),(1551,12550643854),(1561,9298276030114432434290),(1566,98416425255046),(1575,1589869078779486234),(1576,14429937811),(1584,136905573081177),(1589,1035946125889290383),(1591,80274080784518),(1592,120410684416142),(1599,11585118260682304167978),(1609,14698094739),(1611,13872496542763753201720),(1616,124258908258418),(1623,1135030815786868892),(1626,12282183833),(1627,134154512908402),(1632,995415378779332754),(1633,1053962723422060682),(1646,842273747645841542),(1660,14429905050),(1661,1974499),(1669,15705268371),(1670,1135028616763613340),(1671,123709286916241),(1675,1085491220020134100),(1676,132505379938449),(1685,1049465171511795922),(1689,1008925627905581208),(1690,10268844167),(1700,119860794843274),(1704,12282208403),(1711,136901614297260),(1728,131951059410991),(1735,12617998493),(1750,123709555376273),(1767,131957100691503),(1776,136904298438801),(1779,139104932864145),(1786,75264635291046463315312792),(1790,16106922065),(1791,9664061455),(1801,108203325485551235583762519),(1802,1121530463137374361),(1804,9298212975316300472413),(1822,8486470663287348846742),(1824,14698029195),(1825,1040432681274458250),(1826,12282110087),(1829,118209782104209),(1833,14698340499),(1841,127005942538378)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c2a386610af1 0x1d7c41481b10da2 0x34406824f094a 0x1c418b40278022) (w 0x2084103820311e6 0x14ac145820d05b2 0x1e5c37382eb0f3a 0xe2c252875f029e)) (q (w 0x1aa463f818b1212 0x75c18c883107ca 0x4413880d1052 0x60138011001a) (w 0x20a400082211045 0x60068011101a 0x177c1f480a709f9 0x601e8000801b))) (q (q (w 0x1ff2008c3210531 0x153401740278002 0x209c41788251402 0x3304086403d9056) (w 0xfec2c5405b9836 0x113c1ca406184c2 0x96161802480df 0x842038c5c500c9)) (q (w 0x23fc37240818ad6 0x26f421983d7021e 0x1cb4387838501e6 0x43fe89e50b8e) (w 0x1b2c007818e8107 0xff444282730a76 0xe3404188210f4a 0x111407f88290da2)))) (q (q (q (w 0x182438787970ebe 0x171c0a784a50c86 0x20ac6fe89e5104e 0x23fc2a2400f8002) (w 0x67c0ab80f30d42 0x20e1c280f30f52 0x1302007c00f1049 0x110421e8895118e)) (q (w 0x9c0798643088a 0x123c3db400f801e 0x1bb2042c3a71116 0xaac135829516ce) (w 0x1f3416180df0eca 0x84c3048445089e 0x20840138dfd0c86 0x3e412882b001e))) (q (q (w 0x3d415780950665 0x1ff44f2882f005e 0x49c37640898002 0x3c1a58609052a) (w 0x22ec04480979bfa 0x1ff44f2843108d2 0xa52044c00f0002 0x1f341a580df03d6)) (q (w 0x127c226844f105e 0x1ff46fe80891042 0x2260078001101a 0x274c16681ef08d5) (w 0x3fc36c846e8133 0xfd471e89bd0fb2 0x121c6fa86ea8137 0xbac3b8803c814f))))) (q (q (q (q (w 0x1b4a01ec089004e 0x43c1af82ad189e 0x20c44de89cd088a 0xe641fa88c91066) (w 0x2ae40680f3091a 0x88441480710529 0x9c40680ab1046 0x1c601e800f0112)) (q (w 0x127c04b844f0359 0x1c4410880d1bfa 0x133201ec03d004e 0x1c6222879509b2) (w 0xfd4419871511fd 0x1edc24782891046 0x1b4c3a089090356 0x3cc2e2882900e2))) (q (q (w 0x3c000880d0ffa 0x13c2038c03d0112 0xa242478d811bfe 0x37f4038828c812f) (w 0x2447f8a2c8157 0xab408782de8163 0x1edc05881a302ba 0x1d0448486a90356)) (q (w 0x1840d784450da6 0x20c2030c5c51052 0x20a42f98061010a 0xf4044800f0b8a) (w 0x37f400087fd101a 0x25c40640618156 0x226c042c0010ffa 0x25e6fe803d0112)))) (q (q (q (w 0x232c02a849d009d 0x2df414f817f0b16 0x34cc2b58aad06a6 0x18940d787e917be) (w 0x1edc2478073074e 0x14e43a089090356 0x37c00488ff0f9a 0x18441480ef01d2)) (q (w 0x2ac04b88230b8a 0x440687fd1bfa 0x208401e8089001e 0x141c48c400f80e2) (w 0x13e09b8a2c807b 0x3e412800f1055 0x20a202ac6a10105 0x2274709806181fe))) (q (q (w 0x2084413882f0752 0x226013805500e3 0x13b407780e911f9 0xbfc41740978912) (w 0x227401380f3104e 0x20ac03880890752 0x402a87fc8113 0x12cc06581d880ab)) (q (w 0x9f4034836902ce 0x1edc1dd866500d6 0x66c2ab88ff09da 0x1b440c081db0a76) (w 0x20843d2882904e6 0xea43b1889d11ce 0x32d4190839a80d7 0x49c1e289df0a32)))))) (q (q (q (q (q (w 0x3fc03540ab89a2 0x209c02a880d004e 0x20840c2882280ab 0x1c7c24480cb01e6) (w 0x424107406b8b8e 0x109424d822300c6 0x60445d831d14a6 0xc941a780ff05fa)) (q (w 0x225405d81a10ca2 0x283c3da84410d9e 0x354412b817f0f62 0x11b404180f3000e) (w 0x18e1bb82eb0f3a 0x1edc1dd846700c1 0x1ac03188211046 0x1540078089004e))) (q (q (w 0x118202ac82b104e 0x1da40c68d2b053e 0x10ec236809b07ea 0x18e267831080c3) (w 0x1ae38080510909 0x262041c64b1165 0x31ac1868873050a 0xfd407982091c7a)) (q (w 0x9f2044c0010ffa 0x239c44e85d91292 0x3fc41483a90eea 0x155404b87b70776) (w 0x224413882f0f4a 0x15400780270113 0x31841f540999056 0xeec307840f0e66)))) (q (q (q (w 0x20c43db833b06c6 0x123441380971052 0xd74030882101fe 0x1dd4033843b00c6) (w 0x171c38f83a911ce 0x3c04c80271056 0x3bc0b2406180aa 0x149c031c4690012)) (q (w 0xada04ccd51012f 0x13e41528c9705ee 0x328427782430c1e 0x13f43e683d7097a) (w 0x1f8c0c880370dca 0x208c41480990c0e 0x20344158827105e 0x227447387750a56))) (q (q (w 0x1cb417587910752 0x90c42640378b8e 0x9c07f80368137 0x2c6007805500c2) (w 0xc4404188910791 0x3fc295837b0c96 0x3c07f80990c0e 0x2c4013806100aa)) (q (w 0x14a429b85d480ab 0x3904722800880c3 0x155431b80b19ca6 0x2ee4158827105e) (w 0x1edc6ff806107cd 0x20ac41380b100c3 0x1541d488fb11ce 0x11142f840c3804e))))) (q (q (q (q (w 0x20c419a80e51042 0xca07ac80d085e 0x1cc1ab81650196 0x2441888210f4a) (w 0x3d426581d11c96 0x1edc2478e450fc6 0xf9c39686ef122e 0x208c2aa85c7094a)) (q (w 0x20344158827105e 0x9c02a800f0067 0x51c24540f98186 0x5940e880cb1062) (w 0x1f8c00480f500e6 0x1cb440688271046 0x129448b86ef0b8e 0x132c72588211c8a))) (q (q (w 0x1540078de101eb 0x3e07c80270186 0x1864158061104d 0xea447d88e7001e) (w 0x1564f2800f80aa 0x2c441185c500f9 0x6ac44d40c3891e 0xea447d80c30f6e)) (q (w 0x20340078055004e 0xeec042400f9056 0x1563db88231052 0x3914017c02f1049) (w 0x1cba042c0010ffa 0x48c0348087047a 0x17446a88cb51816 0x11642c4882f104e)))) (q (q (q (w 0x400787fd080e 0x5c0384085810a 0x2ec0194071801e 0xda019c0010ffa) (w 0x1c400087fd0112 0x214019808501fe 0x2794061880c8067 0xde00087fd0066)) (q (w 0x49c4f285c500a9 0x1ff422c8589196a 0xdc0198001001e 0x20342f9842a80e3) (w 0x68c15685c50486 0x302c08780430c8a 0xcc4f280df196a 0x21601b80010ffa))) (q (q (w 0x31c2e280ab00a9 0x400787fd0f9a 0x1c44f2808500ab 0xce4158033006e) (w 0x32d46058a7b1389 0x123c16e40378586 0x1192038ce45006e 0x302c238885d1cc6)) (q (w 0x32d409182c301be 0x1c422c85891aa2 0x3fa038c0010ffa 0x1c46f0835501ea) (w 0x3c00087fd0066 0x2449e810f0506 0x1c41aa840714f6 0x43fe80331c8a))))))) (q (q (q (q (q (q (w 0x3d43fe4085801e 0x8ec04840898002 0x1e4074813f007e 0xaf4044848909da) (w 0x37841aa80850582 0xcc722803700e2 0x21600780010ffa 0x8a423b8d0f0125)) (q (w 0xc2044c6530caa 0x189c3128d0f195e 0x1cc49e803f0112 0x37841aa8a7b0012) (w 0x36b2018ce45006e 0x32da01bc6270c9a 0x4fa01fc3bd053e 0x5840b280430996))) (q (q (w 0xc401b803f0912 0x1ff41aa8017010a 0xcc0388de10002 0x17143034031801e) (w 0xd546f080311bce 0xc6007803300e2 0xde00080990ff9 0x239c47d803100c1)) (q (w 0x25a01bc0370752 0x20ac6a8803700aa 0x1ff40198071004a 0x56c00780310002) (w 0xcc0388031004a 0x3e000800f0ffa 0xee41c140258152 0x22018c8650f82)))) (q (q (q (w 0x37c69a804f1926 0xde2df800e8067 0x1a1400480470d5d 0x289c28c8b4b0a2e) (w 0x1bf201fc1271aa2 0x3cc3d481810cfe 0xfa021c80d001e 0x162201fc00f09a2)) (q (w 0x1a1447f803f196a 0xfe00087fd091e 0x1eda023c68b02b5 0x13e41287cd0aee) (w 0x1563e881850fa9 0x1b6a030c5cf0b8d 0x12d402187a9074a 0x1154385404381e6))) (q (q (w 0x66c47f8085895e 0x10c3d282730302 0x20a421b881106ca 0x1d8c1f289090be6) (w 0x9c01280370752 0x20ca01bc00f0b82 0x123c027404381e6 0x10c41082eb0e6a)) (q (w 0x9c0938cb5006e 0xd44482811e809f 0x23241fa8c6b1816 0xdc013800f01e6) (w 0x28c01e85748113 0x3641d883650986 0x30422686230e1a 0x209c3d283971462))))) (q (q (q (q (w 0x208441787e3104a 0x171c38f82eb0e6a 0x224027800f0152 0x59201ec037004e) (w 0x20940568e45018a 0xea4473803d105e 0x3cc01ec037004e 0x51401e404f804e)) (q (w 0x1c7c4178825104e 0xf602788210b8e 0x19042cb85350af1 0x345c3078327088a) (w 0x133c44c804111c6 0xa9a020c00f006e 0x8b4020878f0486 0x20a410d82170302))) (q (q (w 0x20344138dff0be6 0xbac3c88cfb00ce 0x20bc1d487630d52 0x16fc05883e51212) (w 0x9c01b800f0152 0x884054403d807a 0x16fc40688231052 0x170401e8041801e)) (q (w 0xfe01f803d801e 0xfc22c803305b9 0xce000803d0ffa 0xcc03380b1008d) (w 0x401e87fd001e 0x242404585ec8067 0x37fc2e383e50e1e 0x203441188290f6e)))) (q (q (q (w 0x16fc0198099091e 0x3c000803d0ffa 0xcc4f280408003 0x203403e8822807b) (w 0x16fc000803d007f 0x3ea000c00f0066 0x123c09387b70086 0x3c01b85c1104e)) (q (w 0x1f6471e4033804e 0x8a01ec0f307ea 0x1744898b0b088a 0x212440686250622) (w 0x13dc3db8d190066 0x2094012803d1042 0x16fc1d488e700e2 0x33ec10285c1104e))) (q (q (w 0x3c0008037004e 0x111c1388bc88047 0x18c40a886690896 0x20c4376835d0f1e) (w 0x239c01987e30046 0xea439a879d0d52 0x16fc31e82eb07ca 0x20840388825004a)) (q (w 0x3c2e08cfb007a 0x8e01b8001004e 0x8c41185c10441 0x16fc4068829004a) (w 0x16c3244023801e 0x43148022804f 0x16fc01f4033801e 0x8c3468033004a)))))) (q (q (q (q (q (w 0xb3c000c00f0002 0x116c05e8cc2801f 0x8e0008c1305de 0x2012c2550001) (w 0x7940004033860a 0xf60f48000806f 0x201fc6050001 0x4e40004041827a)) (q (w 0x11e09a80008087 0x2027c2e70001 0x494000405d85c6 0x1c6098800080cf) (w 0x203ec2e90001 0xc2c000408985da 0x24617780008117 0x2049c25f0001))) (q (q (w 0x79c000409782d2 0x28e13180008133 0x2055c1e30001 0xc1c00040bb8612) (w 0x3064918000817b 0x2061c9330001 0x1d3400040c58e52 0x36621f8000818f)) (q (w 0x207acb810001 0x16e400040f9983e 0x4163d5800081f7 0x2e7a084c4630001) (w 0x3144000400f801e 0x44e0a48000821b 0x208ac7fb0001 0x206c0004119902e)))) (q (q (q (w 0x47624880008237 0x208fc4a10001 0x131c00041238c66 0x49e26e8000824b) (w 0x2098c8630001 0x363c00041358626 0x4e64388000826f 0x209ec4e10001)) (q (w 0x2e3c000413f89c6 0x50e40c80008283 0x20a2caef0001 0x2e4000414789e6) (w 0x52629680008173 0x20adc5030001 0xe04000415f84b6 0x5ae251800082d3))) (q (q (w 0x20b6c2a10001 0x152400041718b1a 0x5d61fb800082e7 0x20bbcc110001) (w 0x179c00041798a12 0x61612e80008307 0x20c3c1bb0001 0x150400041899172)) (q (w 0x64650b8000831f 0x2059c0b30001 0x4ec000419b8bd2 0x5600a80008277) (w 0x20cec50f0001 0x1c5c000419f8a3a 0x6a636a80008343 0x20d5c8a10001))))) (q (q (q (q (w 0x1b3400041ad9076 0x6d61d980008363 0x20dbc5330001 0x160c00041bb8ab2) (w 0x70648e8000837b 0x20e3c3370001 0x337400040218042 0x7462098000839f)) (q (w 0x20e9c2a30001 0x24ac00041d589d2 0x76e137800083af 0x22000c5b10001) (w 0x78e1fa83f90e7e 0x78c31d876d1331 0x2fe3d380bf07ea 0x60a0f1c0bb0001))) (q (q (w 0x28a20c9c2c10326 0x15a442341e58fb6 0x10f45dc805683cf 0x7a670c8a2880af) (w 0x60a018c0311071 0x25c111817f057a 0x7440db41eb8326 0x2ec08e4097812e)) (q (w 0x89c638411d82fe 0x330c01188b103df 0x6f407f81c70086 0x13d41f081c483f3) (w 0x11342f841c58656 0x2a412988271046 0x7e40de80ff1042 0x213c0e288408407)))) (q (q (q (w 0x53c48189690406 0x7e407f88290ffa 0x11a20e2c1bd1042 0x10c07f81631a16) (w 0x1f3c06584188407 0x2084485850b02ce 0x8160de85c70e3e 0x4a41db80a91055)) (q (w 0x6f44108205036a 0x188a094c203038a 0x6d617587350fb6 0x212c432859f0fdd) (w 0x4a40878067036a 0x6f441085c70e5a 0x4a641280ff0406 0x39a0dac0d7036d))) (q (q (w 0xbac39a88210152 0x20940de82030252 0x4a604a80c281cf 0x6b404382dd02c6) (w 0x21e0438162838b 0x2a42d5420581ce 0x25940de80c3012a 0x714101820500ce)) (q (w 0x246c00440e781ce 0x1f4c0608095001e 0x171c195871f0bc2 0x1ff4073884f10aa) (w 0xba007c1bd1042 0xbe00781790152 0x256077890b02cd 0x1c403140e78192)))))))) (q (q (q (q (q (q (q (w 0x39e0738063808e 0x17c429d863f09bd 0x684290889d07c2 0x210429588510752) (w 0x81641a884f0656 0xbc073885501fe 0x330a007c00f037a 0x8c0e381b703de)) (q (w 0x58a011c0ff0086 0x6dc0d8402f8086 0x1ec661803f07f6 0x3fc0218023005e) (w 0x7640d285668047 0x75c1eb80cb1042 0xc485850b1986 0x10c0de80ff0046))) (q (q (w 0x113c0e14023904a 0x1540da8090805f 0x71c0b080cb187a 0x8c01785c70e3e) (w 0x7a203dc1bd1042 0x13fc415860f0676 0x1a403c87e50b0e 0x2a40938167007e)) (q (w 0xfa073c1bb05e2 0x6f406b884d0382 0x28c05b8ca081af 0x1ec07380d701ee) (w 0xbac2e387350e1e 0x3fc29581bd001e 0xbc02a407b8046 0x1b7427685d081af)))) (q (q (q (w 0x32c06b80a9004e 0x14485850b02ce 0x171c03d87350e3e 0x3c07f852b05d6) (w 0x1ee01181bd1042 0x165406580dd01ad 0x171c061871f01cf 0x6f4410802300f6)) (q (w 0x174469a85c8834b 0x259401f8609061e 0x6940548027109a 0x6f400780ff0a56) (w 0x1c402380670046 0xb14052402380f6 0x35406880d30692 0x7cc2ef870f0e5a))) (q (q (w 0x21442e3856503b2 0x200c07f83e10be2 0x1ee427832b1082 0x30a011c0231049) (w 0x171c38f808701ce 0x6f4410863d00f6 0x21e043802280f7 0x65400f807702fd)) (q (w 0x414426804f007e 0x1e40b280ff0a56 0x80c03d81bd0432 0x11c033800f0046) (w 0x20a200fc08700e2 0x210442b80ff0ada 0x43c033801f0fce 0x8c0e28203010e))))) (q (q (q (q (w 0x7ac34a81d6803f 0x49c0e740238132 0x5e401181b1030a 0x25c0f180888047) (w 0x64c054860b023a 0x3f201fc00f003e 0x6841d487630152 0x8c07f81bd0a56)) (q (w 0xfe01f801f001e 0x43c0de80ff09a5 0x13c21d81a0809f 0x7c01181bd007e) (w 0x21f42c3400f801e 0x8e4088828803f 0x10e200fc01f00f9 0xfe68783cd0c4e))) (q (q (w 0x146c0b183af0be9 0x3fc2e3870f037a 0x232027c00f03f2 0x3c027810f176e) (w 0xea444e81e71042 0x13e0de81f901fe 0x49c15c80c10241 0x13c222822b0196)) (q (w 0x1c7c44e81e707c2 0x20842e383a9029e 0x2a40de81f901fe 0x58c48580f6809f) (w 0x58a03bc1bd02c2 0x202203cc0c108d2 0x1e942f0407b880a 0x1ec03ec7cd105e)))) (q (q (q (w 0x1c7c3c88079171a 0x6f441085c705d6 0x26c32340878152 0x1e445c6807b0b2a) (w 0x4a400481bd05d6 0x3fc2958203009e 0x2a40438071008e 0x209c46087b6809f)) (q (w 0x21e0e6802280f7 0x80c1d487630312 0x21c048409781fe 0xea43b18167016a) (w 0x21c034807a810f 0x1c3c27680971056 0x208407f82030b8e 0x1e403b407b837a))) (q (q (w 0x4d411380f880ef 0x20c03b80a301f6 0x6f4007807b020a 0x13c07f852b0406) (w 0x43c26940778152 0x6f407f80770086 0x1f8c2b6883080f3 0x20c03dc8291046)) (q (w 0x14ac00780790152 0x43c0218067009e 0x3e0de80ff00ee 0x96012805d0ffd) (w 0x1eda00fc415003d 0x247a027c8310a1a 0x1a540db81670446 0x24400780950132)))))) (q (q (q (q (q (w 0x1de178808880bb 0x25402e891b039d 0x3e0078063001e 0x20a441881f51045) (w 0x3e4f2800e80bb 0x13e414804f1055 0x18e1d488fb042d 0x210a03cc66d0935)) (q (w 0x16f2041c379007a 0xf404180890416 0x60a043cb190082 0x210a04ac2c10332) (w 0xdc07a85ad0296 0x19c4044409783a2 0xf458c80410106 0x10601b81da807b))) (q (q (w 0x3640a0854f0885 0xce4455408381da 0x295c11b40898346 0xdf204cc9e31332) (w 0x16bc2f7409b8066 0xd9402585148147 0x133c128870b0822 0x2e1e9800b0a0a)) (q (w 0x11cc0d3817b0c71 0x324412404b8306 0xf6c1c4812a814b 0x2a61968ab515c2) (w 0x58c0b080190c89 0x366637816281a7 0x43456880e78186 0x59c03480da81db)))) (q (q (q (w 0x3ee0f2882481eb 0x208207ec5c711ca 0x75400440ed81da 0x3c021813b1162) (w 0x47619c810681ff 0x59c03480db1055 0x190c41240db81d6 0x48408088528243)) (q (w 0x30c0788057088a 0xc8a080c5c711ca 0x44489800914ae 0x20aa008c00f02b6) (w 0x20400880fd81fa 0x20842e2800f0a5e 0x1413481088023 0x3c00881218006))) (q (q (w 0x41a008c5c50136 0x1c4061833901e2 0xe8433c41278086 0x9a4057815915ee) (w 0x440c7808b160a 0x3c4108081024e 0x462e2809b0a5e 0x2e4040c0d3001d)) (q (w 0x72472140af812a 0x20c004808916e6 0x4404a80b91042 0x622008c00f0b8a) (w 0x11d402b408381b6 0x10c061810101e2 0x1b40e681490106 0x59202bcd811042))))) (q (q (q (q (w 0x11c02180090f46 0x1fc41080f319f2 0x3c076801100ae 0x20ac0ad80fa8023) (w 0x171c472800f01b2 0x15e0078121035a 0x1fe08780430505 0x37fc031405780ae)) (q (w 0x36040c481cd00c7 0x191461e81668107 0x4240028089801e 0x3b60078083000e) (w 0x572080c05700fe 0x51c0848009030a 0x43c1414121801e 0x2e42e280ff0242))) (q (q (w 0x1fc05740ff812a 0x171404d810101fe 0x113c355407f8022 0x1e943e6823f1bfa) (w 0x304057c423104a 0x5ac03f80110012 0x40669a80ae81ff 0x3fe03f801101fe)) (q (w 0x15a07dc0fb1055 0x30a02bc0110136 0x4402b80ff0202 0x734036405780fe) (w 0x5ac04040ff8312 0x8e2076c05701da 0xf64076804300ce 0x4400780570ba2)))) (q (q (q (w 0x164c048405780fe 0xf404281cf01db 0x373c07e803d801e 0x25c0614085801e) (w 0x21204bc0470086 0x22c07d40858262 0x171c472808502e6 0xf60078dcf007a)) (q (w 0x25c01e804103a1 0x108c03f80571b9e 0x2092008c00f0022 0xa5201ec83108fe) (w 0x44007800902b6 0x7b2020c93d0b8a 0x4f40c4826902fa 0x24f4020800500af))) (q (q (w 0x4f2020c00f0b8a 0x20a03fc00f0112 0x104007807f000e 0x14041407f8b8a) (w 0x106007804100fe 0x30406d80af1041 0x20e03a816280ff 0x1040b5807f0012)) (q (w 0x1fc6e7800e80ff 0x1c6c428407f8082 0x2440038088810b 0x10403681cd0312) (w 0x22e007807f1b02 0x22c0028d8101fd 0x106007804100fe 0x10403fc0430529))))))) (q (q (q (q (q (q (w 0x21c41440418022 0xa544188825022e 0x2449e82eb0ee2 0x1f8a045c00f0022) (w 0xf64158d51007a 0x59c04bc0211055 0xf404580db81de 0x4403f80410022)) (q (w 0x6c42c981768023 0x2461e80b702b6 0x6400b800f0246 0x58a00cc16102c6) (w 0x209201ec82b0042 0x1f34203801700de 0x171c38f803d0182 0x6600c81610196))) (q (q (w 0x34d4061403d8022 0x19c22c82dd0083 0x46008803d00df 0x38447285ff1049) (w 0x5140b385c70962 0x62402680450e16 0x15ca01ec0110012 0x3ec41786430272)) (q (w 0x171c472882b104a 0x40c008803d00ff 0x44109403d8022 0x208407580f48117) (w 0xf601e882b0116 0x2e341f1812f09cd 0x3c406e88210f9e 0x20bc01081670196)))) (q (q (q (w 0x20ac41287fd1bfa 0x86008803d000a 0xf6021806701f9 0x1e8408140218042) (w 0x36a008c0210022 0xf40108011000a 0x4403780188023 0x58c5f780968023)) (q (w 0x6244c880088033 0x842df815a8043 0x4aa01ec00f0022 0x17c41f084b706ce) (w 0x1f443ef80d5076a 0x35c36e87cb0faa 0x2394396871f005e 0x1c6c3eb408b8b8e))) (q (q (w 0x1be205bc7cb0faa 0x2dc017880301a2 0x214427402f9042 0x90c084808b1006) (w 0xf42df85c1005e 0x274060810d1042 0x440078021000e 0xbe0b580088043)) (q (w 0x4201ec5c10021 0x3c02b80858b7e 0x8601080050006 0x22e05685671079) (w 0x22a056c0ef02c1 0x6143e788250b82 0x59c0d880cb01be 0x22c43858123009a))))) (q (q (q (q (w 0x3c056815b19f2 0x22e04280210022 0x20da056c0f302ad 0x1840e6883900f2) (w 0x1e60c080cb03a6 0x52402980e31069 0x224c03980450486 0x194c307807902ce)) (q (w 0x2f0c16084450306 0x170405c865d0ae2 0x1ce102885480a7 0x2405680530192) (w 0x14e2e0800f028e 0x2ec0ed81ff0dc1 0x1ee203cc1d10306 0xee43df87bb09ea))) (q (q (w 0x1cc0a789690062 0x1c3c0f083af00f2 0x7400d81070b8e 0x4f40b3824300d2) (w 0x14c00180ef02ba 0x6e00781470b82 0x242018ccf90041 0x61434a817f0156)) (q (w 0x170c121820080a7 0xb040a7896900a6 0x3c2e0804b057a 0x84042808b0036) (w 0x1b12025c0310022 0x1f3c004821d127a 0x1c7c06580df01d2 0x12c0b085c711ca)))) (q (q (q (w 0x214045801b0062 0x172a00dc0110042 0x1a400e81070b82 0x6c00280ef02ce) (w 0x4401080850116 0x1c4021811c8023 0x2344414401b81e2 0x171c39688251046)) (q (w 0x10c033810f010a 0x48c45840118022 0x1140c4401d82b6 0x7401e85ca8043) (w 0x3c0b18069010a 0x440378011002e 0x76086802e8023 0x22010c02100ad))) (q (q (w 0x22018c1751632 0x7444185bf010e 0xdd446f8031099e 0x30f407640318022) (w 0xbc4ca817702c2 0x58201ec03107da 0xfb401e804b8d2a 0x33e400e40318062)) (q (w 0x1114115814e807b 0x440b080cb01ca 0x1f8c25f882280a7 0xec054406f9062) (w 0xf84046812b03b2 0x1844b580550892 0x242410d806f0b8a 0xf94387871f0e5a)))))) (q (q (q (q (q (w 0x32c410809d0b8e 0x1a404881cd00a6 0x3c0b08163187a 0x5ac0178031007a) (w 0xee2c0806c8063 0x2440e6800f0b8a 0xc60b580310112 0x1aca025c93d0095)) (q (w 0x14e41087b71bfe 0x16fc2e285c70e1e 0xc4025803d001e 0x1f341bf882e8063) (w 0x1ff43228de1007b 0x3c0b5801d1042 0x76018801101f2 0x3544025c5bf012d))) (q (q (w 0x7601880f9003a 0x8fc4118687105d 0xc65c687cd1062 0x18c6c085c10045) (w 0x13425584a50ebe 0x2419a8189039a 0x8e008800f003a 0x13641480291061)) (q (w 0x8b42f7855311e1 0x2ac1e5806d0b76 0x17043408099039a 0x53c3cb80570312) (w 0x6fa02ac011001e 0x20a441184bf0072 0x1543f188311bfe 0x3641758771009a)))) (q (q (q (w 0x8e011800f003a 0x8c07c8421012d 0x840b340238022 0x3c00e802301ee) (w 0x58405a813c8047 0x74011800f000e 0x238c05189be800f 0x16d44a785710372)) (q (w 0x2541608dcf0306 0x1d444114023801e 0x14143db88291056 0xe62e3870f0bb6) (w 0x1c3c6ff800b03e1 0x8c01c85c10b8e 0x4449e800f0172 0x8e6c0804e8017))) (q (q (w 0x15d40f883650e15 0x8a01cc5c11bfe 0x24f40058039127a 0x7400387a10012) (w 0x1e0038bef001e 0x202005c03d0ff9 0xe00380830006 0x58406e802f0041)) (q (w 0x3c65a81630182 0xdfc42540038006 0xa003c8010fa2 0xf44454401d8186) (w 0x184222851b0a2e 0x2b440b288210196 0x379c657801d00ea 0xc02180670b8a))))) (q (q (q (q (w 0x23c00340218022 0xc02180e5088a 0x32c7228ad11042 0xc4008807502ca) (w 0x747228ad11042 0x8601080030086 0x26fc1ea8bbf0789 0x35242df85b31086)) (q (w 0x11c021801117ee 0x74401d40238006 0x3c01181cd006e 0x91402940238b8a) (w 0x17142e3870f0b7e 0x74011800f0022 0x126441540238042 0xbe3fe88270f6e))) (q (q (w 0x6c41340319042 0x2c6ff85a51042 0x33a005cd810ffa 0x16fc6c082eb0ee2) (w 0x8c010800f0b8a 0x10c087807a8037 0x11b4525402180ce 0x2437283d709a6)) (q (w 0x43c00885c70e5a 0x6c0218071008e 0x5b43cd40238006 0x1c04684b103f6) (w 0x30a003c98d1042 0xcd407280071c8a 0x6c0018043021e 0xc01080110046)))) (q (q (q (w 0x237c57d40078036 0x4426986e512ea 0xc0218047021e 0x30c00583d3006f) (w 0x3c00d85c70e5a 0x4400180070046 0x5401282ac800f 0x171c39680368017)) (q (w 0x40cb800b07a6 0x540f6801d01de 0x6c0238011000e 0x840018023001e) (w 0x592000c0030036 0x1c400e80dd0096 0x25a003c0010006 0x7406e816508f2))) (q (q (w 0x4008800300e2 0x600180070042 0x1f34413811100f9 0x1e31280a68007) (w 0x5fc0cc8013018d 0x73400f400b8066 0x16643e485850a3e 0x65c0bf401186da)) (q (w 0xdc40b880c7024a 0xe1c52988df086a 0x63420a83c911c6 0x170467d815f018a) (w 0x4049800f0166 0x20cc08989748027 0x93400dc04307ea 0x42df85c500ca))))))))) (q (q (q (q (q (q (w 0x5c01a401d802e 0x12a200fc0011056 0x93402186090962 0x400f8dfd002e) (w 0x20cc12186b0803f 0x32010c043031a 0x193c25b845708ba 0x1b9c0a880211046)) (q (w 0x171c1f2872d11ca 0x20c429588270316 0x20a400f80490b82 0x108c0078001003a) (w 0x1714199400d802e 0x91a00ec0170b7e 0x2094417845f002e 0x117c00e802d0f9a))) (q (q (w 0x40068b8d105e 0x20943fe87cd001e 0x20842e280ae801b 0x208a00bc5bf001a) (w 0x6b40b1821f019a 0x16fc00b82dd00ce 0x34410844f0002 0x125200bc7cd104a)) (q (w 0x8e3e68825089e 0x24f42d38005027d 0x3c16e858900ce 0x17040fb40258002) (w 0x5c01280231bfa 0x34410844f047e 0x1692006c7cd104a 0x6c0358d811bfe)))) (q (q (q (w 0x209c00085bf001e 0xfc28d40178b8a 0x8fc01781f7088a 0x16fc2e280171042) (w 0x343fe8001001e 0x36046ff84fa802f 0xdb449e8599075e 0x30c004883114a6)) (q (w 0x13641c880511046 0x3c4158dcf029a 0x423688a51052 0x62c0e580208037) (w 0x1b5c1c388271a1a 0x1a3402485c119f6 0x4007846d0036 0xeec48688228047))) (q (q (w 0x36043db8dff028a 0x2a440ee85970726 0xe4423e89bf11f2 0x20ac41486250c96) (w 0x9600780011b9e 0x734087807706c5 0x17403d87e3097e 0xa41aa8de11046)) (q (w 0x9441882eb0ee2 0xb6414800f1056 0x76437387970365 0x209c3d283e5029e) (w 0x208411f802d0b82 0x1ff400780170046 0x30c0b14017801a 0x4345688023812e))))) (q (q (q (q (w 0x62c2aa8225005b 0x20ac00785c5104e 0x20842e28002805f 0x20bc3fe800f005e) (w 0xc410402f802e 0xbe2df802e8007 0xce02183f50a09 0x208c2e3870f0ea1)) (q (w 0x3c19a87b70066 0xa201ac8290002 0x20c41758771005a 0x20ac414800f006a) (w 0x8fc22981de805b 0x1f34000802d1042 0x20bc5c6800d0ffa 0xaa016c02f002e))) (q (q (w 0x238c0288515088a 0x14ac007876b0066 0xe1a019c0010b82 0x2fc028802b088a) (w 0x20bc3fe800f0066 0xc00085c10a56 0x20bc017802d0b82 0x1ff40068017171a)) (q (w 0x66c0b24003801e 0x400180f30f42 0x357c34a819e801b 0x50c00781ab0b8a) (w 0x61a00bc0010126 0xae00080430d2a 0x24c0a1801702aa 0x1f3422780010006)))) (q (q (q (w 0x16c46581b0805b 0x1c2c5811f1abe 0x24c00786250136 0x10c00c40078002) (w 0x1f245d286e88033 0x684411851f096e 0x20a400388310032 0xc000882b005a)) (q (w 0x20940068821089e 0x10c0c340078f9a 0x14ac24581a10196 0x1c2df85c1104e) (w 0x40068821089e 0x1e41280030f9a 0x3cc15482af0039 0x1c00080030126))) (q (q (w 0xccc0b4864e801b 0x19c15782cd05ba 0x31c0c382a9032e 0x6844d08695014a) (w 0x3c0a1802b001a 0x117c00080030126 0x1f344128007105e 0x2adc10a8c32801b)) (q (w 0x31c1548005032e 0x24c0d480f30f42 0x24643d280a0800b 0x17041d884b90986) (w 0x84c1c1830f1462 0x1edc24782dd0fc6 0x171c0b7871f11ca 0x117c00680051042)))))) (q (q (q (q (q (w 0x1f344128007105e 0x1832003c0010006 0x46c25f810f05e2 0x3bc0e887e3030e) (w 0x2441880f91046 0x50c00b80970056 0x405980930b7e 0x34009801a801b)) (q (w 0x54c2a181188027 0x24c0218191026a 0xaf40618134802f 0x152c063811501de) (w 0x25c07c80170342 0x24c00780251b9e 0x4c00680010166 0x6840218134801b))) (q (q (w 0x1a340858cfb02be 0x40498013001a 0x1a542288164801b 0x24c00781430b8a) (w 0x2c0ce40138002 0x400780151b9e 0x2e00180070026 0xa400880b11045)) (q (w 0x24c415800b1062 0x1d7c17587711052 0x4c0068001094a 0x2e0078003000e) (w 0x14ac38483d70189 0x1c7c00585c1104e 0x1441084530b8e 0x1c006882f0026)))) (q (q (q (w 0xe00087cd0006 0x1641585550449 0x11ec70a84d70dd5 0x404d81af0c4a) (w 0x15bc45a40078006 0x432487870906 0x193c412400b8006 0x40708132801b)) (q (w 0x11ec45a40118006 0x9c3a78543073a 0x5fc02c87070176 0x189404d8e15023e) (w 0x4001800f000e 0x45c69a8906800f 0x20a441882eb0ee2 0x4e0078003104a))) (q (q (w 0x8a00ac5c5000e 0x1edc00bcd350182 0x20ac418882303fa 0xc00788251052) (w 0x6e69a80e68033 0x171400380150031 0x1c0088102800f 0x56003807e8023)) (q (w 0x208431181ad0fb5 0x20bc1758735002a 0x1e0088007104a 0x171400380130031) (w 0x1040b140078b82 0x20944188097022e 0x4600180c1001e 0x4e061893d027d))))) (q (q (q (q (w 0x20a417587710021 0x6b400d84588023 0x1e00180070182 0x171400385c10021) (w 0x4600b8002800f 0x209c417818b0009 0x30407340058ffa 0x1200ac0031a6a)) (q (w 0xc2002c015000e 0x440078825003e 0x160078005000e 0x2e000800b004d) (w 0x400785bf0025 0x460018d35000a 0x2a009c5bf0009 0x3c0248625023e))) (q (q (w 0x1bb404f400b8002 0x4c295800b104a 0x560088007000a 0xc74222812d0019) (w 0xb1c2b8805f0cb2 0x4dc06980bd02fe 0x414005801500ce 0x4400280030002)) (q (w 0x1c009852b001e 0x62c01087da800b 0x1ff44128827013e 0x14ac0a788eb0022) (w 0x1c00780010026 0x13dc4a183e28017 0x209c3db882f0772 0x2a006c821104a)))) (q (q (q (w 0x1400680030272 0x160088007001e 0x11404882430d05 0x58406981630196) (w 0x11643fe80670316 0x1c0088005104e 0x25c5a84005801e 0x1704003c0c10046)) (q (w 0x16fc003400b8006 0x1c001400d8006 0x3c00d81f0800f 0x1a2c2fc80030182) (w 0x4006800b000e 0x302a002c003000a 0x11c03880090336 0x400280df030e))) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h39 h55 h59 h61 h79 h80 h95 h96 h111 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4040,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1107 82),(R Z2114 u97 97),Z2948⟩,⟨Z353,(R u82 Z1325 82),Z2268,(R u63 Z3236 63)⟩,⟨Z594,(R Z1526 u32 32),Z2435,Z3639⟩,⟨Z917,Z1905,(R (R Z2721 u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4068 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u119 Z1165 119),(R u98 Z2161 98),(R Z2990 u50 50)⟩,⟨(R u1 Z420 1),Z1375,Z2311,Z3331⟩,⟨(R u79 Z645 79),(R u98 Z1739 98),Z2499,Z3724⟩,⟨Z962,(R u98 Z1950 98),Z2767,Z3875⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4124,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1230 u96 96),(R (R Z2221 u111 111) u123 123),(R Z3092 u59 59)⟩,⟨Z471,Z1429,Z2341,Z3491⟩,⟨Z671,Z1799,(R (R Z2620 u55 55) u59 59),Z3764⟩,⟨(R u82 Z1007 82),Z2028,(R u127 (R u119 Z2837 119) 127),Z3913⟩⟩,⟨⟨⟨Z293,Z4157,Z293,Z293⟩,Z1277,Z2243,Z3195⟩,⟨(R u79 Z545 79),Z1478,Z2369,Z3574⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1841 98),Z2665,Z3805⟩,⟨Z1052,Z2076,(R Z2884 u55 55),Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4046,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1119 82),(R u34 Z2125 34),(R (R Z2961 u123 123) u125 125)⟩,⟨Z363,(R u82 Z1332 82),Z2273,(R u63 Z3266 63)⟩,⟨(R Z613 u80 80),Z1535,Z2453,Z3682⟩,⟨Z934,(R u34 Z1916 34),(R u119 Z2727 119),Z3847⟩⟩,⟨⟨⟨Z176,(R (R Z4074 u32 32) u96 96),Z176,Z176⟩,(R u119 Z1174 119),Z2185,Z2995⟩,⟨(R u1 Z426 1),(R (R Z1390 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3339⟩,⟨Z650,(R u39 Z1752 39),Z2525,Z3737⟩,⟨(R Z967 u81 81),(R (R u39 Z1982 39) u55 55),Z2781,Z3883⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4130,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1242,Z2227,Z3111⟩,⟨(R Z510 u66 66),(R Z1441 u96 96),Z2354,Z3500⟩,⟨Z694,(R u34 Z1810 34),(R u119 Z2632 119),Z3773⟩,⟨(R u82 Z1011 82),Z2053,(R u127 (R u119 Z2850 119) 127),Z3918⟩⟩,⟨⟨⟨Z300,Z4162,Z300,Z300⟩,(R Z1285 u81 81),Z2253,(R Z3200 u61 61)⟩,⟨(R u79 Z550 79),(R (R Z1495 u95 95) u125 125),Z2375,Z3589⟩,⟨Z788,(R u39 Z1855 39),Z2678,Z3810⟩,⟨Z1069,(R Z2088 u33 33),(R u119 Z2891 119),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4055,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1129,(R u98 Z2145 98),Z2966⟩,⟨(R Z400 u80 80),Z1344,Z2283,(R u63 Z3272 63)⟩,⟨Z624,(R Z1547 u96 96),Z2460,Z3688⟩,⟨(R Z941 u17 17),(R u98 Z1936 98),(R u119 Z2739 119),Z3858⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4078 u32 32) u96 96),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1189,(R Z2196 u59 59),Z3004⟩,⟨(R u65 Z441 65),Z1398,Z2329,Z3445⟩,⟨(R u79 Z656 79),Z1766,Z2594,Z3745⟩,⟨(R u18 Z974 18),(R u39 Z2013 39),Z2794,Z3895⟩⟩,⟨⟨⟨Z249,Z4136,Z249,Z249⟩,Z1251,Z2232,(R (R Z3118 u123 123) u128 128)⟩,⟨Z522,Z1453,Z2359,Z3536⟩,⟨(R Z718 u80 80),(R u98 Z1827 98),(R Z2644 u123 123),Z3787⟩,⟨Z1027,Z2057,Z2871,Z3930⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4167,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u18 Z1297 18),Z2257,Z3223⟩,⟨(R u79 Z556 79),Z1500,Z2379,Z3596⟩,⟨(R (R Z798 u15 15) u32 32),(R u39 Z1868 39),Z2691,Z3826⟩,⟨(R Z1075 u81 81),Z2094,Z2912,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4061,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1154 u55 55),(R u98 Z2154 98),Z2972⟩,⟨(R Z404 u80 80),(R Z1366 u59 59),(R Z2300 u61 61),Z3321⟩,⟨Z628,(R u63 Z1571 63),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3718⟩,⟨Z952,(R u98 Z1943 98),Z2755,Z3866⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4119,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1212,Z2211,(R Z3016 u114 114)⟩,⟨(R u65 Z449 65),Z1414,Z2333,Z3471⟩,⟨(R u79 Z660 79),Z1792,Z2610,Z3760⟩,⟨(R u82 Z997 82),(R u39 Z2020 39),(R Z2802 u114 114),Z3907⟩⟩,⟨⟨⟨Z282,Z4153,Z282,Z282⟩,Z1265,Z2239,(R (R Z3122 u123 123) u128 128)⟩,⟨Z541,(R Z1470 u61 61),Z2364,Z3542⟩,⟨Z722,(R u98 Z1837 98),Z2654,Z3799⟩,⟨Z1039,Z2065,(R Z2880 u55 55),Z3936⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1316 82),Z2262,(R (R Z3227 u125 125) u128 128)⟩,⟨Z565,Z1509,(R u63 (R u39 Z2390 39) 63),Z3632⟩,⟨(R u82 Z906 82),Z1898,(R Z2699 u114 114),Z3831⟩,⟨(R u18 Z1089 18),Z2106,(R (R Z2934 u59 59) u61 61),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4041,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1109 82),(R Z2115 u97 97),Z2958⟩,⟨Z357,(R u82 Z1328 82),Z2269,(R u63 Z3246 63)⟩,⟨Z595,Z1532,Z2446,Z3641⟩,⟨Z922,(R u34 Z1906 34),(R (R Z2722 u55 55) u61 61),Z3839⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4069 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1167,Z2170,(R Z2991 u50 50)⟩,⟨(R u1 Z421 1),Z1381,Z2320,Z3333⟩,⟨(R u79 Z646 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3725⟩,⟨Z963,(R u39 Z1962 39),Z2768,Z3880⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4127,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1235,(R (R Z2222 u111 111) u123 123),(R Z3093 u59 59)⟩,⟨Z486,Z1430,Z2342,Z3493⟩,⟨Z674,(R u34 Z1800 34),(R u119 Z2621 119),Z3765⟩,⟨(R u82 Z1008 82),Z2031,(R u127 (R u119 Z2841 119) 127),Z3914⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4158,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1280,Z2249,Z3196⟩,⟨Z546,Z1479,Z2370,Z3575⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1850,(R Z2670 u50 50),Z3806⟩,⟨Z1057,Z2077,(R u119 Z2886 119),(R (R Z3946 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4048,Z88,Z88⟩,(R u82 Z1120 82),(R u34 Z2128 34),(R Z2962 u123 123)⟩,⟨Z373,Z1341,Z2275,(R u63 Z3267 63)⟩,⟨(R Z614 u80 80),Z1536,Z2456,Z3683⟩,⟨Z935,(R u34 Z1917 34),(R u119 Z2729 119),Z3848⟩⟩,⟨⟨⟨Z184,(R (R Z4075 u32 32) u96 96),Z184,Z184⟩,(R Z1176 u95 95),(R Z2191 u59 59),Z2997⟩,⟨(R u65 Z434 65),(R (R Z1392 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3341⟩,⟨Z652,(R u39 Z1763 39),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3738⟩,⟨(R Z969 u81 81),(R (R u39 Z1983 39) u55 55),Z2787,Z3884⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4131,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1245,Z2228,Z3112⟩,⟨Z512,(R Z1442 u96 96),Z2356,Z3506⟩,⟨Z695,(R u34 Z1811 34),(R u119 Z2633 119),Z3774⟩,⟨(R u82 Z1012 82),Z2054,(R u119 (R Z2855 u103 103) 119),Z3923⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4163,(R u39 Z307 39),(R u39 Z307 39)⟩,(R Z1286 u81 81),Z2254,(R Z3201 u61 61)⟩,⟨(R u79 Z551 79),(R (R Z1496 u95 95) u125 125),Z2376,Z3591⟩,⟨Z790,Z1860,Z2681,Z3813⟩,⟨(R Z1070 u81 81),(R Z2089 u33 33),(R u119 Z2892 119),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4056,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1151 u55 55),(R u98 Z2148 98),Z2968⟩,⟨(R Z401 u80 80),Z1355,Z2285,Z3317⟩,⟨Z625,(R Z1552 u96 96),Z2472,Z3697⟩,⟨Z948,(R u98 Z1937 98),(R u119 Z2742 119),Z3859⟩⟩,⟨⟨⟨Z194,Z4114,Z194,Z194⟩,Z1192,Z2198,(R Z3012 u114 114)⟩,⟨(R u65 Z443 65),Z1403,Z2330,Z3458⟩,⟨(R u79 Z657 79),Z1780,Z2597,Z3756⟩,⟨(R u18 Z981 18),(R u39 Z2014 39),Z2795,Z3896⟩⟩,⟨⟨⟨Z261,Z4137,Z261,Z261⟩,(R Z1256 u17 17),Z2233,(R (R Z3119 u123 123) u128 128)⟩,⟨Z528,Z1455,Z2361,Z3538⟩,⟨(R Z719 u80 80),(R u98 Z1828 98),Z2647,Z3789⟩,⟨Z1032,(R Z2059 u103 103),Z2872,Z3931⟩⟩,⟨⟨(R u79 Z328 79),(R u18 Z1299 18),Z2258,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u79 Z557 79),Z1506,Z2380,Z3603⟩,⟨(R u18 Z890 18),(R Z1877 u33 33),Z2693,Z3827⟩,⟨Z1076,Z2096,Z2922,(R (R Z4019 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4062,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1155 u55 55),(R u98 Z2157 98),Z2977⟩,⟨(R Z405 u80 80),(R Z1367 u59 59),(R Z2302 u61 61),Z3325⟩,⟨Z637,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3719⟩,⟨Z953,(R u98 Z1944 98),Z2756,Z3868⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4120,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1214,(R (R Z2217 u111 111) u123 123),(R Z3017 u114 114)⟩,⟨(R u65 Z450 65),Z1423,Z2336,Z3473⟩,⟨Z663,(R (R Z1793 u97 97) u103 103),(R (R Z2615 u55 55) u59 59),Z3761⟩,⟨(R u82 Z998 82),(R u39 Z2021 39),(R Z2804 u114 114),Z3908⟩⟩,⟨⟨⟨Z287,Z4154,Z287,Z287⟩,Z1268,Z2240,(R Z3123 u128 128)⟩,⟨Z542,(R Z1471 u61 61),Z2365,Z3543⟩,⟨(R Z723 u80 80),(R u98 Z1838 98),Z2655,Z3800⟩,⟨Z1043,Z2067,(R Z2881 u55 55),Z3937⟩⟩,⟨⟨(R u79 Z340 79),(R u82 Z1319 82),Z2265,(R Z3228 u125 125)⟩,⟨Z569,Z1510,(R u63 Z2394 63),Z3633⟩,⟨(R u82 Z907 82),(R (R Z1899 u97 97) u103 103),Z2700,Z3832⟩,⟨(R u18 Z1094 18),Z2109,(R (R Z2935 u59 59) u61 61),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1113 82),Z2117,(R (R Z2959 u123 123) u125 125)⟩,⟨Z361,(R u82 Z1329 82),Z2270,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z611,Z1533,Z2448,Z3661⟩,⟨Z924,(R u34 Z1910 34),(R (R Z2724 u55 55) u61 61),Z3840⟩⟩,⟨⟨⟨Z146,(R (R Z4070 u32 32) u96 96),Z146,Z146⟩,(R u119 Z1168 119),Z2174,Z2992⟩,⟨(R u1 Z423 1),(R Z1388 u95 95),(R (R Z2323 u111 111) u125 125),Z3335⟩,⟨(R u79 Z647 79),Z1746,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3733⟩,⟨(R Z964 u81 81),(R u39 Z1971 39),(R Z2778 u50 50),Z3881⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4128,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1236,Z2223,(R Z3094 u59 59)⟩,⟨Z497,Z1436,Z2343,Z3495⟩,⟨Z681,(R u34 Z1801 34),Z2623,Z3769⟩,⟨(R u82 Z1009 82),Z2051,(R u127 (R u119 Z2843 119) 127),Z3916⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4160,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1282 u81 81),Z2250,(R Z3198 u61 61)⟩,⟨Z547,Z1481,Z2371,Z3577⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1852,(R Z2671 u50 50),Z3808⟩,⟨Z1058,Z2080,(R u119 Z2888 119),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4050 u32 32) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1121 82),(R u34 Z2131 34),(R (R Z2964 u123 123) u125 125)⟩,⟨Z378,Z1342,Z2276,(R u63 Z3269 63)⟩,⟨(R Z616 u80 80),Z1545,Z2458,Z3684⟩,⟨Z936,(R u34 Z1922 34),(R u119 Z2730 119),Z3849⟩⟩,⟨⟨⟨Z185,(R (R Z4076 u32 32) u96 96),Z185,Z185⟩,Z1182,(R Z2193 u59 59),Z2998⟩,⟨(R u65 Z437 65),(R (R Z1393 u95 95) u123 123),(R Z2327 u125 125),Z3349⟩,⟨Z653,(R u39 Z1764 39),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3739⟩,⟨Z970,(R (R u39 Z1984 39) u55 55),Z2788,Z3885⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4132,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1247,Z2229,Z3113⟩,⟨Z516,(R Z1446 u96 96),Z2357,Z3524⟩,⟨Z704,(R u34 Z1813 34),Z2636,Z3784⟩,⟨Z1023,Z2055,Z2859,(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4164,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1288,Z2255,Z3220⟩,⟨Z554,(R (R Z1497 u95 95) u125 125),Z2377,Z3594⟩,⟨Z792,(R u39 Z1866 39),Z2682,Z3817⟩,⟨(R Z1072 u81 81),Z2091,Z2904,Z3957⟩⟩⟩,⟨⟨⟨⟨Z113,Z4059,Z113,Z113⟩,(R Z1152 u55 55),(R u98 Z2151 98),Z2969⟩,⟨Z402,(R Z1363 u59 59),(R Z2297 u61 61),Z3318⟩,⟨Z626,(R u63 Z1566 63),(R (R Z2482 u111 111) u128 128),Z3706⟩,⟨Z949,(R u98 Z1938 98),(R Z2751 u125 125),Z3860⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4115,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1201,Z2200,(R Z3013 u114 114)⟩,⟨(R u65 Z446 65),Z1404,Z2331,Z3469⟩,⟨(R u79 Z658 79),Z1781,Z2598,Z3758⟩,⟨(R u18 Z983 18),(R u39 Z2016 39),Z2799,Z3901⟩⟩,⟨⟨⟨Z276,Z4139,Z276,Z276⟩,Z1262,Z2235,(R (R Z3120 u123 123) u128 128)⟩,⟨Z532,Z1464,Z2362,Z3539⟩,⟨(R Z720 u80 80),(R u98 Z1829 98),Z2652,Z3791⟩,⟨Z1037,(R Z2060 u103 103),Z2873,Z3934⟩⟩,⟨⟨(R u79 Z331 79),(R u18 Z1303 18),Z2259,(R (R Z3225 u125 125) u128 128)⟩,⟨Z558,Z1507,(R u63 Z2385 63),Z3613⟩,⟨(R u18 Z891 18),Z1886,(R Z2696 u114 114),Z3829⟩,⟨(R u18 Z1083 18),Z2102,Z2932,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4063,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1161,(R u98 Z2158 98),Z2978⟩,⟨Z406,Z1369,Z2307,Z3327⟩,⟨Z638,(R u98 Z1735 98),(R (R Z2487 u80 80) u128 128),Z3721⟩,⟨Z960,(R u98 Z1948 98),Z2757,Z3873⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4122,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1224,(R (R Z2219 u111 111) u123 123),Z3071⟩,⟨(R u65 Z452 65),Z1424,Z2338,Z3488⟩,⟨Z664,(R (R Z1794 u97 97) u103 103),(R (R Z2616 u55 55) u59 59),Z3762⟩,⟨(R u82 Z999 82),Z2025,(R Z2805 u114 114),Z3909⟩⟩,⟨⟨⟨Z288,Z4155,Z288,Z288⟩,Z1273,Z2241,Z3177⟩,⟨(R u79 Z543 79),(R Z1472 u61 61),Z2367,Z3553⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1839 98),Z2656,Z3801⟩,⟨(R Z1044 u17 17),Z2070,(R Z2882 u55 55),Z3938⟩⟩,⟨⟨(R u79 Z343 79),(R u82 Z1322 82),Z2266,(R Z3229 u128 128)⟩,⟨Z572,Z1519,(R u63 (R u39 Z2396 39) 63),Z3635⟩,⟨(R u82 Z910 82),(R (R Z1900 u97 97) u103 103),Z2706,Z3833⟩,⟨Z1100,(R Z2111 u97 97),(R (R Z2938 u59 59) u61 61),(R (R Z4035 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4045,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1115 82),(R u34 Z2122 34),(R (R Z2960 u123 123) u125 125)⟩,⟨Z362,(R u82 Z1331 82),Z2271,(R u63 Z3265 63)⟩,⟨(R Z612 u80 80),Z1534,Z2450,Z3680⟩,⟨Z926,(R u34 Z1911 34),(R (R Z2726 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨Z172,(R (R Z4073 u32 32) u96 96),Z172,Z172⟩,(R u119 Z1171 119),Z2179,Z2994⟩,⟨(R u1 Z424 1),(R (R Z1389 u95 95) u123 123),(R Z2324 u111 111),Z3337⟩,⟨(R u79 Z648 79),(R u39 Z1751 39),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3735⟩,⟨(R Z966 u81 81),(R (R u39 Z1979 39) u55 55),(R Z2779 u50 50),Z3882⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4129,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1239,Z2224,(R Z3096 u59 59)⟩,⟨(R Z509 u66 66),Z1440,Z2345,Z3496⟩,⟨Z693,(R u34 Z1802 34),(R u119 Z2626 119),Z3771⟩,⟨(R u82 Z1010 82),Z2052,(R u127 (R u119 Z2847 119) 127),Z3917⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4161,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1283 u81 81),Z2252,(R Z3199 u61 61)⟩,⟨Z548,Z1490,Z2374,Z3579⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u39 Z1854 39),(R Z2673 u50 50),Z3809⟩,⟨Z1063,Z2083,(R u119 Z2889 119),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4054,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1126,(R u34 Z2134 34),Z2965⟩,⟨Z383,Z1343,Z2281,(R u63 Z3270 63)⟩,⟨Z618,Z1546,Z2459,Z3686⟩,⟨(R Z938 u17 17),(R u98 Z1932 98),Z2733,Z3854⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4077 u32 32) u96 96),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1186,(R Z2195 u59 59),Z3003⟩,⟨(R u65 Z440 65),Z1394,(R (R Z2328 u111 111) u125 125),Z3399⟩,⟨Z654,(R u39 Z1765 39),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3741⟩,⟨(R u18 Z972 18),Z2011,Z2793,Z3886⟩⟩,⟨⟨⟨Z244,Z4135,Z244,Z244⟩,Z1248,Z2230,Z3117⟩,⟨Z521,Z1447,Z2358,Z3531⟩,⟨Z707,(R u98 Z1826 98),(R u119 Z2639 119),Z3786⟩,⟨Z1025,Z2056,Z2870,Z3929⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4165,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u18 Z1293 18),Z2256,Z3222⟩,⟨(R u79 Z555 79),(R (R Z1499 u95 95) u125 125),Z2378,Z3595⟩,⟨Z795,(R u39 Z1867 39),Z2690,Z3823⟩,⟨(R Z1074 u81 81),Z2093,(R Z2911 u128 128),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4060,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1153 u55 55),(R u98 Z2152 98),Z2971⟩,⟨(R Z403 u80 80),(R Z1364 u59 59),(R Z2299 u61 61),Z3319⟩,⟨Z627,(R u63 Z1568 63),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3716⟩,⟨Z951,(R u98 Z1942 98),Z2753,Z3861⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4118,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1211,Z2205,(R Z3015 u114 114)⟩,⟨(R u65 Z447 65),Z1410,Z2332,Z3470⟩,⟨(R u79 Z659 79),Z1782,Z2604,Z3759⟩,⟨(R u18 Z985 18),(R u39 Z2019 39),(R Z2800 u114 114),(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨Z277,Z4140,Z277,Z277⟩,Z1264,Z2236,(R Z3121 u123 123)⟩,⟨(R u79 Z539 79),(R Z1469 u61 61),Z2363,Z3540⟩,⟨(R Z721 u80 80),(R u98 Z1836 98),Z2653,Z3794⟩,⟨Z1038,Z2064,Z2875,Z3935⟩⟩,⟨⟨Z332,(R u18 Z1306 18),Z2261,(R (R Z3226 u125 125) u128 128)⟩,⟨Z562,Z1508,(R u63 Z2388 63),Z3620⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1887,(R Z2697 u114 114),Z3830⟩,⟨(R u18 Z1087 18),Z2103,(R (R Z2933 u59 59) u61 61),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4064,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u119 Z1162 119),(R u98 Z2160 98),(R Z2989 u50 50)⟩,⟨(R u1 Z417 1),Z1370,Z2309,Z3328⟩,⟨(R Z639 u15 15),(R u98 Z1736 98),Z2488,Z3722⟩,⟨Z961,(R u98 Z1949 98),Z2762,Z3874⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4123,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1227,(R Z2220 u123 123),Z3085⟩,⟨Z460,Z1428,Z2339,Z3489⟩,⟨Z669,(R (R Z1795 u97 97) u103 103),(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨(R u82 Z1000 82),Z2026,(R u127 (R u119 Z2834 119) 127),Z3912⟩⟩,⟨⟨⟨Z289,Z4156,Z289,Z289⟩,Z1274,Z2242,Z3194⟩,⟨(R u79 Z544 79),(R Z1473 u61 61),Z2368,Z3572⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1840 98),Z2664,Z3803⟩,⟨Z1051,Z2074,(R Z2883 u55 55),Z3939⟩⟩,⟨⟨(R Z349 u103 103),(R u82 Z1323 82),Z2267,(R u63 Z3235 63)⟩,⟨Z574,Z1520,(R u63 (R u39 Z2399 39) 63),Z3637⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1901 u97 97) u103 103),Z2710,Z3835⟩,⟨(R u82 Z1103 82),(R Z2112 u97 97),Z2946,Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
