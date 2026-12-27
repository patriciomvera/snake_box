import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2088326 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 138550679928886) (lf 141838208024582) (lf 141838208024582)) (lf 12684992683) (lf 1089990970954113170) (lf 1117027414004367540)) (node (lf 96216999387275) (lf 12685058227) (lf 9150593986187843240136) (lf 3178785)) (node (lf 119307817394325) (lf 139100906021045) (lf 6510288929) (lf 3375457)) (node (lf 1008894837687255184) (lf 58829979623499) (lf 1941613) (lf 131951059927056))) (node (node (node (lf 13355835527) (lf 133053792796736) (lf 13355835527) (lf 13355835527)) (lf 12953444525) (lf 9003002018649834406036) (lf 2072701)) (node (lf 1812127763) (lf 12282380454) (lf 14698569931) (lf 3408183)) (node (lf 102814874558603) (lf 9298023808193998979228) (lf 1892455) (lf 3342697)) (node (lf 56628540137479) (lf 1679437) (lf 1135039063399416012) (lf 133051108442136))) (node (node (node (lf 1138699) (lf 136353804124246) (lf 1138699) (lf 1138699)) (lf 864786797510852752) (lf 14430134423) (lf 3129472)) (node (lf 46731190542357) (lf 1531963) (lf 53332555702301) (lf 3506497)) (node (lf 121506572230805) (lf 47834058006599) (lf 62129454243881) (lf 3539315)) (node (lf 7046897705) (lf 1504245711217672206) (lf 1666395090623021106) (lf 1490998))) (node (node (node (lf 7453250302387237781643) (lf 131956831289446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 133602945179827) (lf 66526963769369) (lf 3326211)) (node (lf 100615582834823) (lf 35738222026805) (lf 139103053652125) (lf 3162451)) (node (lf 35736342700049) (lf 1035941177416278150) (lf 1117020816129196200) (lf 3441023)) (node (lf 96218878664843) (lf 50033618231379) (lf 68727597867093) (lf 123156980039726)))) (node (node (node (node (lf 9799024774) (lf 126456320278586) (lf 9799024774) (lf 9799024774)) (lf 1417357) (lf 7852466261) (lf 66528306077753)) (node (lf 113811198713999) (lf 16443220149) (lf 1794139) (lf 3227941)) (node (lf 972861642219094152) (lf 106115557138589) (lf 15101272225) (lf 3490145)) (node (lf 160532187676712) (lf 12175328513094859710474) (lf 13429734148749316948012) (lf 85772107743256))) (node (node (node (lf 7305658333200028598407) (lf 119860592590926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745435793) (lf 47834326425623) (lf 14020102025498824900700)) (node (lf 10134659219) (lf 35737953558581) (lf 1810525) (lf 3522871)) (node (lf 120409073868939) (lf 11806492703664571351072) (lf 1612345848116297766) (lf 3309933)) (node (lf 127005875314855) (lf 893005) (lf 1974385) (lf 100066027552796))) (node (node (node (lf 2885902347) (lf 128657491050586) (lf 2885902347) (lf 2885902347)) (lf 1080969475363504272) (lf 53332287348821) (lf 8658067521)) (node (lf 117108525703317) (lf 1414163272303001626) (lf 123709890977997) (lf 3260741)) (node (lf 6936696433977169445004) (lf 56630687883271) (lf 13282196222757367775272) (lf 3252619)) (node (lf 1384585) (lf 7583948877) (lf 133605898215603) (lf 1753174))) (node (node (node (lf 95117487743115) (lf 131957099724906) (lf 95117487743115) (lf 95117487743115)) (lf 102816619585683) (lf 136904298930391) (lf 3514795)) (node (lf 118209782145159) (lf 68723570860061) (lf 9298167940976811278492) (lf 3424599)) (node (lf 10625756950164750401552) (lf 5973286983) (lf 59930564976683) (lf 83572547584016)) (node (lf 129204227498123) (lf 63227757748243) (lf 13724936103172250435636) (lf 133052584837166)))) (node (node (node (node (lf 4764852231) (lf 138550948364346) (lf 4764852231) (lf 4764852231)) (lf 1433647) (lf 16443416787) (lf 13872528070710125199416)) (node (lf 927837190414786694) (lf 31339772796967) (lf 1558296054712582170) (lf 3408175)) (node (lf 50029725442067) (lf 139101174472861) (lf 63229100089443) (lf 3260771)) (node (lf 12081004712) (lf 129207314784459) (lf 132507057873069) (lf 105563317338136))) (node (node (node (lf 110512261111943) (lf 131955220676686) (lf 110512261111943) (lf 110512261111943)) (lf 16174669969) (lf 1540278906820018198) (lf 139104664527069)) (node (lf 10403111059) (lf 66524816023607) (lf 53332555816989) (lf 3473723)) (node (lf 981886983751221386) (lf 12953551008) (lf 128108608643239) (lf 3441009)) (node (lf 127005338427527) (lf 15906611405) (lf 16175169768) (lf 117658213859356))) (node (node (node (lf 11476770955) (lf 138553095848026) (lf 11476770955) (lf 11476770955)) (lf 32439284424723) (lf 66526963769431) (lf 8657969249)) (node (lf 1237015) (lf 103916399648923) (lf 139103053766861) (lf 3211591)) (node (lf 8117414155484147122316) (lf 127008023060679) (lf 136904835915977) (lf 3187075)) (node (lf 32438747504683) (lf 6510206993) (lf 1099011914909499570) (lf 1917034))) (node (node (node (lf 918828891648401546) (lf 133057014022256) (lf 918828891648401546) (lf 918828891648401546)) (lf 837769598330101906) (lf 136903762043033) (lf 3211535)) (node (lf 963870385950048390) (lf 68723839311901) (lf 1843407) (lf 3359067)) (node (lf 123705863938201) (lf 15638012103) (lf 1630361895557480490) (lf 102264245534736)) (node (lf 129205167022219) (lf 133605092925651) (lf 139104664576213) (lf 113261912113206)))) (node (node (node (node (lf 11208302727) (lf 123158187999296) (lf 11208302727) (lf 11208302727)) (lf 166029410222094) (lf 14564368533) (lf 136905574121688)) (node (lf 10805715085) (lf 1396146674501828630) (lf 14832853147) (lf 3162419)) (node (lf 10404224881745549475850) (lf 9298023808194401697964) (lf 133606435250403) (lf 3424615)) (node (lf 56628540153895) (lf 981897982156300426) (lf 139104396091597) (lf 123155503644696))) (node (node (node (lf 110512261243017) (lf 119861129461846) (lf 110512261243017) (lf 110512261243017)) (lf 12953395345) (lf 14564384967) (lf 139104597410012)) (node (lf 14161240211) (lf 66524816023605) (lf 68725718605853) (lf 3375425)) (node (lf 85837127663781805736280084) (lf 1745097) (lf 127558852591782) (lf 3359091)) (node (lf 1035923583082487942) (lf 1695823) (lf 63228563054643) (lf 131951865233436))) (node (node (node (lf 13624270987) (lf 133055940280416) (lf 13624270987) (lf 13624270987)) (lf 11289920813158069854226) (lf 66526426882073) (lf 3187075)) (node (lf 47832446984211) (lf 103366643761306) (lf 139103322218701) (lf 3342667)) (node (lf 53328528777241) (lf 127007486173319) (lf 136905372803241) (lf 3416479)) (node (lf 58827831894059) (lf 7584096329) (lf 68727597867123) (lf 2064508))) (node (node (node (lf 43433863553039) (lf 138555109113976) (lf 43433863553039) (lf 43433863553039)) (lf 3825639475) (lf 136904298930377) (lf 3375389)) (node (lf 48932092846103) (lf 106115557187757) (lf 123159933796558) (lf 3490139)) (node (lf 106113677861009) (lf 15638012041) (lf 129758144512170) (lf 119856431841296)) (node (lf 1417261) (lf 133605361344659) (lf 139104933028021) (lf 126456051843126))))) (node (node (node (node (node (lf 1138823) (lf 105565599039546) (lf 1138823) (lf 1138823)) (lf 11611234445) (lf 1744981) (lf 1135041812513849524)) (node (lf 113809185431691) (lf 12148170901) (lf 8265118743802991411352) (lf 3293473)) (node (lf 720660063086346376) (lf 103916399599773) (lf 12987084341976316444704) (lf 3408225)) (node (lf 1008911880453062808) (lf 58829979639883) (lf 68727060930667) (lf 133050571571216))) (node (node (node (lf 11208417415) (lf 136352327729216) (lf 11208417415) (lf 11208417415)) (lf 11745468561) (lf 1761367) (lf 68727329366109)) (node (lf 5570224147) (lf 12282380438) (lf 14698569883) (lf 3424567)) (node (lf 120407060603019) (lf 1581121) (lf 57731273482279) (lf 3391851)) (node (lf 100617059377319) (lf 630859) (lf 1080994218401956012) (lf 136349643374616))) (node (node (node (lf 1812062219) (lf 138552827412566) (lf 1812062219) (lf 1812062219)) (lf 1080969475363537064) (lf 14430036119) (lf 8658067577)) (node (lf 86321931657363) (lf 33539064487963) (lf 68725987057693) (lf 3522881)) (node (lf 121506572230797) (lf 56630687899719) (lf 66528037642313) (lf 3277173)) (node (lf 1384615) (lf 13893197967) (lf 134706483716307) (lf 1523770))) (node (node (node (lf 15944059559947) (lf 133056342933606) (lf 15944059559947) (lf 15944059559947)) (lf 102816485367955) (lf 136903762043093) (lf 3350935)) (node (lf 118207768879239) (lf 35738222026797) (lf 9298167940976811344076) (lf 3342675)) (node (lf 53328528744465) (lf 1035945575462789254) (lf 1117024664621220008) (lf 3473791)) (node (lf 129204361732267) (lf 63228026200147) (lf 68727597867061) (lf 126455514972206)))) (node (node (node (node (lf 1105927) (lf 128655343566906) (lf 1105927) (lf 1105927)) (lf 1941677) (lf 7852499029) (lf 66528305946681)) (node (lf 113811198697611) (lf 16443154581) (lf 51133398212635) (lf 3309861)) (node (lf 972865490711134344) (lf 139101174472885) (lf 123709890961569) (lf 3514795)) (node (lf 1417385) (lf 120410416455883) (lf 13429788191944845393964) (lf 1245208))) (node (node (node (lf 13745036271623) (lf 123159127523406) (lf 13745036271623) (lf 13745036271623)) (lf 16174669993) (lf 1540279456911474758) (lf 14020102025498824900668)) (node (lf 10403094675) (lf 31339772813337) (lf 53332555817045) (lf 3359035)) (node (lf 981870491076804746) (lf 1441222253865304096) (lf 1612345848116068390) (lf 3285391)) (node (lf 127004935774343) (lf 14832738507) (lf 8657969257) (lf 102265050841116))) (node (node (node (lf 5033385995) (lf 131956025983066) (lf 5033385995) (lf 5033385995)) (lf 1080969475229286544) (lf 66526426882133) (lf 8658034801)) (node (lf 810733705035423890) (lf 1414163272302936090) (lf 139103322218715) (lf 3293509)) (node (lf 8117288054694580748428) (lf 12027736546106405347334) (lf 136905372803303) (lf 3375481)) (node (lf 1908905) (lf 6510207049) (lf 134156727894226) (lf 1785946))) (node (node (node (lf 112710479093899) (lf 133056611369066) (lf 112710479093899) (lf 112710479093899)) (lf 133603213631667) (lf 123709622509721) (lf 3547567)) (node (lf 963853893275631750) (lf 68723839311925) (lf 9298154428528259072156) (lf 3473751)) (node (lf 10625756967207516209176) (lf 729161) (lf 1630362445917470794) (lf 85771570872336)) (node (lf 102816082649227) (lf 63228026183699) (lf 139104933028083) (lf 136351119769646)))) (node (node (node (node (lf 4764917767) (lf 113262583201856) (lf 4764917767) (lf 4764917767)) (lf 25841409253391) (lf 14295916693) (lf 13872528070710125068344)) (node (lf 927837190347636870) (lf 31339772796951) (lf 1558295504352788506) (lf 3440943)) (node (lf 50031738724379) (lf 139100905971869) (lf 194620672491619) (lf 3309923)) (node (lf 1368103) (lf 129206375243915) (lf 139104127639757) (lf 113259898847256))) (node (node (node (lf 92919001391241) (lf 133054732320846) (lf 92919001391241) (lf 92919001391241)) (lf 12953428113) (lf 14564384979) (lf 139104664527037)) (node (lf 12013723795) (lf 31339772715033) (lf 68725718605909) (lf 3506491)) (node (lf 1286173) (lf 630857) (lf 128108608413863) (lf 3457393)) (node (lf 127005875298439) (lf 14832738445) (lf 1990771) (lf 119857237147676))) (node (node (node (lf 13624254603) (lf 126458870415456) (lf 13624254603) (lf 13624254603)) (lf 63225878470707) (lf 53332287348761) (lf 8657969217)) (node (lf 47830433718291) (lf 102816351084699) (lf 139103053766813) (lf 3293511)) (node (lf 8117414157133615890572) (lf 118210990497927) (lf 136904835915945) (lf 3219847)) (node (lf 58827026571307) (lf 7583948817) (lf 1099011914909499570) (lf 1966192))) (node (node (node (lf 918828892453707914) (lf 136355548954736) (lf 918828892453707914) (lf 918828892453707914)) (lf 1089971177462849682) (lf 136904298930389) (lf 3244303)) (node (lf 1253401) (lf 68723570810909) (lf 1794263) (lf 3391835)) (node (lf 106113677893777) (lf 13490512009) (lf 130307900334251) (lf 105562780467216)) (node (lf 837765199746654346) (lf 133605361361107) (lf 139104664576181) (lf 117659958689846)))) (node (node (node (node (lf 13355786375) (lf 126456722931776) (lf 13355786375) (lf 13355786375)) (lf 1360112928808026126) (lf 16443482325) (lf 16712106216)) (node (lf 10805715081) (lf 1396146674501730326) (lf 121510733439179) (lf 3309875)) (node (lf 10404368996933625331722) (lf 9298023808194401697948) (lf 15705358563) (lf 3457383)) (node (lf 30239724199943) (lf 1053955576194228362) (lf 139104396091565) (lf 126454038577176))) (node (node (node (lf 900812294115631238) (lf 123159664394326) (lf 900812294115631238) (lf 900812294115631238)) (lf 16174817449) (lf 14564384919) (lf 139104597409980)) (node (lf 14161436819) (lf 35737953443865) (lf 68725987057749) (lf 3408193)) (node (lf 85837127663781805736280076) (lf 1745101) (lf 127008761233574) (lf 3391859)) (node (lf 1035927981128999046) (lf 5302214727) (lf 1666395641519816786) (lf 136349911810076))) (node (node (node (lf 11476885643) (lf 136354475212896) (lf 11476885643) (lf 11476885643)) (lf 11289920815357093109778) (lf 66526963769429) (lf 3195139)) (node (lf 47832446984199) (lf 846779546229620890) (lf 123709890863261) (lf 3457359)) (node (lf 35736342732817) (lf 127008023044231) (lf 132506789159081) (lf 3359103)) (node (lf 58827026554891) (lf 6510157841) (lf 66528306159669) (lf 113261375242286))) (node (node (lf 43433863536651) (lf 7852171315) (lf 123709622395033) (lf 3391773)) (node (lf 48932092911641) (lf 106115557187741) (lf 1843297) (lf 3539291)) (node (lf 123705863905425) (lf 1044953874296258696) (lf 129758144315562) (lf 123154966773776)) (node (lf 7315234859) (lf 981902380739747986) (lf 136905641074869) (lf 128655075131446))))) (node (node (node (node (node (lf 1204359) (lf 113262180548666) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 7852433491) (lf 1135043461982617780)) (node (lf 96216999387271) (lf 16443154611) (lf 9150562459341049888920) (lf 3326241)) (node (lf 7969714099905612644488) (lf 139100906021037) (lf 15101305049) (lf 3440993)) (node (lf 1008911880453062800) (lf 50033081278475) (lf 68727060930637) (lf 136349106503696))) (node (node (node (lf 13355901063) (lf 138551351017536) (lf 13355901063) (lf 13355901063)) (lf 16174669997) (lf 48934106587207) (lf 68727329366077)) (node (lf 5570256915) (lf 12282282134) (lf 14698504347) (lf 3473719)) (node (lf 120409073885339) (lf 35738222010401) (lf 57731273252903) (lf 3457387)) (node (lf 127005338443943) (lf 7315497035) (lf 1135037413930401964) (lf 138548666662936))) (node (node (node (lf 2885804043) (lf 123159932829786) (lf 2885804043) (lf 2885804043)) (lf 1080959579624636560) (lf 972895731106496662) (lf 8658067569)) (node (lf 99516071190675) (lf 33539064422427) (lf 105181121531399715324264476) (lf 3547567)) (node (lf 121508719763613) (lf 56630687948871) (lf 66528037642281) (lf 3309941)) (node (lf 11342766217) (lf 113813011087502) (lf 134706483716275) (lf 1572928))) (node (node (node (lf 42333143965709) (lf 136354877866086) (lf 42333143965709) (lf 42333143965709)) (lf 133603213615283) (lf 119311441764505) (lf 3449251)) (node (lf 118209782161559) (lf 35738222026781) (lf 8265136760400524181660) (lf 3359063)) (node (lf 53330676293657) (lf 1646665) (lf 1925227) (lf 3506559)) (node (lf 102815948431499) (lf 63228026216531) (lf 13724918087124272185396) (lf 128654538260526)))) (node (node (node (node (lf 1543626759) (lf 131953878499386) (lf 1543626759) (lf 1543626759)) (lf 15906349229) (lf 14564368595) (lf 66527500640313)) (node (lf 113811198697607) (lf 1098981675319574676) (lf 1558296054712647754) (lf 3326245)) (node (lf 972865490711117960) (lf 106115557073053) (lf 123709823844512) (lf 3539297)) (node (lf 1482921) (lf 129206509478091) (lf 139104396091627) (lf 100065759117336))) (node (node (node (lf 84122371432583) (lf 126457662455886) (lf 84122371432583) (lf 84122371432583)) (lf 12953444497) (lf 1540279456911474710) (lf 14020102025498824769596)) (node (lf 12013707411) (lf 35737953558569) (lf 53332555817037) (lf 3391803)) (node (lf 981886983818403986) (lf 1441222253865271328) (lf 1612345298024710182) (lf 3375473)) (node (lf 100617059360903) (lf 15906480331) (lf 1657395039200706664) (lf 105563585773596))) (node (node (node (lf 5033517067) (lf 133055537627226) (lf 5033517067) (lf 5033517067)) (lf 1466419) (lf 48934106603545) (lf 8658034785)) (node (lf 954862087250813074) (lf 1414162721943142426) (lf 139103053766869) (lf 3342661)) (node (lf 8117414157133615939732) (lf 127007486189767) (lf 132506789404873) (lf 3424633)) (node (lf 15637749897) (lf 7583948873) (lf 134156727894194) (lf 1835104))) (node (node (node (lf 95118293082253) (lf 136355146301546) (lf 95118293082253) (lf 95118293082253)) (lf 133602945163411) (lf 136903762043081) (lf 3383707)) (node (lf 963870386017198226) (lf 35738221912093) (lf 1843419) (lf 3490135)) (node (lf 88521223381137) (lf 860233) (lf 1630362445917470762) (lf 1179664)) (node (lf 129205167055019) (lf 12470512451469814947858) (lf 136905641320661) (lf 102266795671606)))) (node (node (node (node (lf 79187223900077411688054791) (lf 117660629778496) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 166029410254886) (lf 14832836821) (lf 13872528070709319761976)) (node (lf 1187857) (lf 30239992635415) (lf 14832853203) (lf 3457327)) (node (lf 50031738707987) (lf 139100905906333) (lf 194621209362531) (lf 3342691)) (node (lf 30239724216359) (lf 129206509461643) (lf 139104127639725) (lf 117657945423896))) (node (node (node (lf 110511187435657) (lf 136353267253326) (lf 110511187435657) (lf 110511187435657)) (lf 16174817453) (lf 119311441748167) (lf 139104664395965)) (node (lf 14161207443) (lf 66524279136281) (lf 68725718605901) (lf 3522875)) (node (lf 33537319477275) (lf 178126521466952) (lf 127558852821190) (lf 3482023)) (node (lf 819750800968704134) (lf 15906480269) (lf 64329148555347) (lf 123155772080156))) (node (node (node (lf 10403045515) (lf 128657893703776) (lf 10403045515) (lf 10403045515)) (lf 63225610002451) (lf 66526426882121) (lf 8657838145)) (node (lf 47830433718279) (lf 103366643826858) (lf 139103322218709) (lf 3342663)) (node (lf 1318945) (lf 127007083520135) (lf 128108608430249) (lf 3375485)) (node (lf 58827831877675) (lf 7584096333) (lf 133605831098546) (lf 1982578))) (node (node (node (lf 1171471) (lf 138554572243056) (lf 1171471) (lf 1171471)) (lf 1089973376486105234) (lf 123709622493337) (lf 3162395)) (node (lf 31338296188951) (lf 68723570745373) (lf 1794255) (lf 3440987)) (node (lf 123705863938193) (lf 15638143177) (lf 130307900137643) (lf 113259361976336)) (node (lf 1053937981860438154) (lf 133604958691475) (lf 134706483601589) (lf 119858981978166)))) (node (node (node (node (lf 10134610055) (lf 128655746220096) (lf 10134610055) (lf 10134610055)) (lf 11745452199) (lf 14832803989) (lf 16712106200)) (node (lf 720655664502898824) (lf 1396146124410372118) (lf 121510733439131) (lf 3326259)) (node (lf 102814874558611) (lf 9298023808194401632412) (lf 16242229475) (lf 3539303)) (node (lf 56628540203047) (lf 1053962173263995018) (lf 132507057627309) (lf 128653061865496))) (node (node (node (lf 900812294652502150) (lf 128657222615126) (lf 900812294652502150) (lf 900812294652502150)) (lf 16174620817) (lf 119311441649815) (lf 139104597278908)) (node (lf 1220629) (lf 66524816023593) (lf 53332555767837) (lf 3440961)) (node (lf 88521223397525) (lf 14228750536) (lf 1908841) (lf 3424627)) (node (lf 1384489) (lf 5302214671) (lf 1666395641519816754) (lf 138548935098396))) (node (node (node (lf 13624369291) (lf 138553498501216) (lf 13624369291) (lf 13624369291)) (lf 102816619602099) (lf 53332287332377) (lf 3227907)) (node (lf 100615582834835) (lf 102816283967642) (lf 139103322218653) (lf 3490127)) (node (lf 53328528777233) (lf 1035945575865450695) (lf 136904835670185) (lf 3383707)) (node (lf 58827831861259) (lf 7584096273) (lf 68727329415253) (lf 117659421818926))) (node (node (lf 43433863536647) (lf 7852204085) (lf 136904298930329) (lf 3490077)) (node (lf 119307280507029) (lf 139101174472891) (lf 53332555800609) (lf 3178845)) (node (lf 123708011454617) (lf 1663051) (lf 1062978719843958954) (lf 126453501706256)) (node (lf 7315365933) (lf 1089988771796639890) (lf 139104664330421) (lf 131953610063926))))) (node (node (node (node (node (lf 1204363) (lf 123157785346106) (lf 1204363) (lf 1204363)) (lf 1548461) (lf 6241853525) (lf 2039929)) (node (lf 113809185431687) (lf 12685058197) (lf 9150593986187708924056) (lf 3178789)) (node (lf 972865490711134356) (lf 139100906021021) (lf 15101304993) (lf 3473761)) (node (lf 1008911880453030032) (lf 58829979607051) (lf 68727060930605) (lf 138548129792016))) (node (node (node (lf 13356032135) (lf 117661569302606) (lf 13356032135) (lf 13356032135)) (lf 12953444521) (lf 48934106587159) (lf 68727329235005)) (node (lf 5570453523) (lf 100617260679318) (lf 990912328639266970) (lf 3506487)) (node (lf 120409073868947) (lf 1441222253865304120) (lf 1612345848116297798) (lf 3244397)) (node (lf 100616656707719) (lf 761933) (lf 1135039063399170220) (lf 1277980))) (node (node (node (lf 5033287691) (lf 126458467762266) (lf 5033287691) (lf 5033287691)) (lf 1080969475363537040) (lf 1777753) (lf 8658067553)) (node (lf 99516339658901) (lf 1414163272303001642) (lf 123709890978005) (lf 3178821)) (node (lf 121506572181645) (lf 47834057990151) (lf 13282160193960348811304) (lf 3342709)) (node (lf 15637749927) (lf 6510207053) (lf 134706483585203) (lf 1687630))) (node (node (node (lf 86321394720907) (lf 138553901154406) (lf 86321394720907) (lf 86321394720907)) (lf 133602810945683) (lf 123709622509769) (lf 3482023)) (node (lf 118209782145171) (lf 68723839311931) (lf 9298167940976811344028) (lf 3408215)) (node (lf 53330676293649) (lf 598087) (lf 59930565173323) (lf 3539327)) (node (lf 129205167038635) (lf 50033618214931) (lf 13724936101522781667380) (lf 131953073193006)))) (node (node (node (node (lf 2617368583) (lf 136351925076026) (lf 2617368583) (lf 2617368583)) (lf 15906218125) (lf 14832804051) (lf 13872528070710125199448)) (node (lf 927837190414786698) (lf 1499191) (lf 1558296054712647706) (lf 3359023)) (node (lf 1269787) (lf 139101174472877) (lf 1859683) (lf 3162467)) (node (lf 1482925) (lf 113813212455051) (lf 132507057873101) (lf 102264782405656))) (node (node (node (lf 110511187370119) (lf 128656685744206) (lf 110511187370119) (lf 110511187370119)) (lf 16174817455) (lf 1540279456911376406) (lf 14020102025498287898684)) (node (lf 14161191059) (lf 35737953558553) (lf 68725987057755) (lf 3440955)) (node (lf 981886983818403978) (lf 12953559201) (lf 128108608643271) (lf 3408241)) (node (lf 127005875364007) (lf 13758980237) (lf 16175177961) (lf 113260167282716))) (node (node (node (lf 10403029131) (lf 136354072559706) (lf 10403029131) (lf 10403029131)) (lf 32439284441139) (lf 53332287348809) (lf 8658034753)) (node (lf 954862087519248530) (lf 103916399648939) (lf 121510733455517) (lf 3162439)) (node (lf 8117414157133615939724) (lf 113812943986823) (lf 132506789404841) (lf 3449251)) (node (lf 1400875) (lf 7584096335) (lf 134156727763122) (lf 1884262))) (node (node (node (lf 112710479126669) (lf 138554169589866) (lf 112710479126669) (lf 112710479126669)) (lf 133603213598867) (lf 119311441666201) (lf 3522823)) (node (lf 963870386017198214) (lf 68723839311917) (lf 1843415) (lf 3539287)) (node (lf 106113677893785) (lf 14564270279) (lf 1630362445917274154) (lf 100065222246416)) (node (lf 129204361715851) (lf 12470512453668838203410) (lf 136905641320629) (lf 105565330604086)))) (node (node (node (node (lf 10134560903) (lf 119859653066816) (lf 10134560903) (lf 10134560903)) (lf 166029410254862) (lf 16443449557) (lf 136905641238745)) (node (lf 9731940489) (lf 1396146674501828646) (lf 14832853195) (lf 3522863)) (node (lf 50031738707979) (lf 7084401006900703232156) (lf 194621209395299) (lf 3359079)) (node (lf 56628003282983) (lf 129207314768011) (lf 130307900154029) (lf 119856968712216))) (node (node (node (lf 110512261177481) (lf 138552290541646) (lf 110512261177481) (lf 110512261177481)) (lf 16174653585) (lf 119311441748119) (lf 139104127525053)) (node (lf 12013756563) (lf 35737953542169) (lf 51133398229021) (lf 3350935)) (node (lf 51129505521691) (lf 1679561) (lf 127558852821158) (lf 3539313)) (node (lf 1035927981531660455) (lf 1062970472097464460) (lf 64329148424243) (lf 126454307012636))) (node (node (node (lf 11476787339) (lf 131956428636256) (lf 11476787339) (lf 11476787339)) (lf 63225878437907) (lf 48934106505241) (lf 3162371)) (node (lf 47832447000599) (lf 103366643826842) (lf 123709890928797) (lf 3162443)) (node (lf 35736342732825) (lf 127008023109831) (lf 136905372803273) (lf 3391869)) (node (lf 32438747488267) (lf 6510190609) (lf 2007157) (lf 2031736))) (node (node (node (lf 25839664226311) (lf 138554706460786) (lf 25839664226311) (lf 25839664226311)) (lf 1482805) (lf 136903762026649) (lf 3244315)) (node (lf 48930482233367) (lf 106115557187765) (lf 1761487) (lf 3473755)) (node (lf 123708011454621) (lf 14564270217) (lf 129758144512202) (lf 117657408552976)) (node (lf 1053944578930204810) (lf 133605092909203) (lf 139104933028053) (lf 123157516910646)))) (node (node (node (node (lf 11208351879) (lf 131954281152576) (lf 11208351879) (lf 11208351879)) (lf 96218677297294) (lf 16443416725) (lf 16712007896)) (node (lf 1204243) (lf 100617327796375) (lf 121510733373595) (lf 3359031)) (node (lf 120407060603027) (lf 9298010295745849426076) (lf 16242262243) (lf 3178857)) (node (lf 56628003266567) (lf 1053962173398212746) (lf 139104127393965) (lf 131951596797976))) (node (node (node (lf 900812294652559497) (lf 131955757547606) (lf 900812294652559497) (lf 900812294652559497)) (lf 16174817425) (lf 14430134471) (lf 139104060407996)) (node (lf 15944596496403) (lf 66524816023577) (lf 68725987057741) (lf 3473729)) (node (lf 121506840682651) (lf 1630279) (lf 66528037642343) (lf 3506547)) (node (lf 3825541159) (lf 5302181903) (lf 1666395641519685682) (lf 1425454))) (node (node (node (lf 13624500363) (lf 128658296356966) (lf 13624500363) (lf 13624500363)) (lf 100617462112403) (lf 66526963769417) (lf 3293443)) (node (lf 118207768879251) (lf 1548349) (lf 139103053717661) (lf 3539279)) (node (lf 53330676293661) (lf 963883583378350214) (lf 1080992019110232232) (lf 3408255)) (node (lf 102816082665643) (lf 1728595) (lf 68727329415221) (lf 119858445107246))) (node (node (lf 9961593089371192508422) (lf 7852236853) (lf 136903761928345) (lf 3522845)) (node (lf 119307817394327) (lf 103916399665309) (lf 6510321697) (lf 3318163)) (node (lf 123708011454609) (lf 50033081294923) (lf 129207784521898) (lf 128652524994576)) (node (lf 1417387) (lf 1089990970819895442) (lf 1135043461982863540) (lf 136351656640566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ee42d83cf1069 0x1a4a38bc75d0e2d 0x216a43ec7190e9e 0x1ae243fc8530a7e) (w 0x11843cf48818eba 0x1b0a441c87310ae 0x221619686c38cd6 0x1af4443c74f0e99)) (q (w 0x1d343a787309113 0x222e28c85348e63 0x1a3a446c46f0679 0x1d3c382468f8eba) (w 0x183a3a6c74d111f 0x1d6c32048918a7e 0x1d743a548938cda 0x225e3ae875a912b))) (q (q (w 0x1aaa44cc6410e02 0xf743b646ab8eba 0x1a2a44ec7d31137 0xcd40c486cb0dfe) (w 0x1c6e333871a913f 0x9b400448a18a5a 0x225e44b874a9147 0x229e44888a58c82)) (q (w 0x158a44ac8950d3d 0x7b410f48a9838e 0x22b60ce82149157 0x22be07081ad0549) (w 0x1ee2458c26b05a9 0x1902459c84b0962 0x7b43e148b58eca 0x34415148b78f7e)))) (q (q (q (w 0x22ee1ee87729173 0x1f0c45ec1d9042d 0x9bc00448bf8f7e 0x1a1c3a886989183) (w 0xa5a34cc18904b2 0xb9c19348c38562 0x231e2a285ac918b 0x232601383510371)) (q (w 0x232e10082050c75 0x16c2466c6930431 0x11c430f48cf8b1a 0x234e2f585ce91a3) (w 0x23563ab87590e05 0x1f3246bc5570c31 0x19b43aa48d982e2 0x1f1418887d88cdb))) (q (q (w 0x1c26385870891b7 0x1cd436d48dd8d82 0x1f3432a87c48db7 0x1b7638586dc91bf) (w 0x1aea332c6650d45 0x22351c7570eb2 0x2208fc11f0246 0x1bc2091c11d0242)) (q (w 0x1d6435646bb8eba 0x1bc6324885c8d5b 0xc7a470c6bb0ea9 0x1902471c331040e) (w 0x135419e47618ec2 0x82c31f48e589b2 0x2232474c30f11cf 0x199c34a446588ca))))) (q (q (q (q (w 0x4bc003812c911b 0x4be3ae869e825b 0x1ba2334c6690d4d 0x1d74372469f8e9e) (w 0x1d8a372c74b0d4f 0x1a5632086950e6a 0x19ac34b475d8432 0x23ae0d782a68d2f)) (q (w 0x1f5a476c4d10679 0x23c63e688ef88a2 0x1fdc3f984510ffd 0x23ce3ac87568fe7) (w 0x64247ac4710c39 0xac442d48f7838e 0x64247cc7f71032 0x8840c848fb844e))) (q (q (w 0x23fe363833491fb 0x198e0c486630d19 0x1872346c055043d 0x4a416c49018bd6) (w 0x23f611388fc9207 0xbe4482c1ff05a9 0x187c2f788f6920f 0x16c16a49098c3a)) (q (w 0x2374195490b85ae 0x243e0f6857a921b 0x1bca488c5190af1 0x123c37389138eb2) (w 0x19243218822922b 0x246632787d6922f 0x208a48dc5eb0c31 0x216a48ec64b0ca6)))) (q (q (q (w 0x1f5a48fc6470c86 0x216a490c7cd0c9a 0x208a491c64b0ca2 0x216a492c8190c9a) (w 0x249649286550c9e 0x642493c71b0dd5 0x187c14489298396 0xcc423e82070c3a)) (q (w 0xa04150492b82fa 0x24be0d78538925b 0x211a498c1af043d 0x1ef2431c86307ca) (w 0x1d6a499c2e705ca 0x1d6e320832b1102 0xf943ea488185e2 0x24de29f852a926b))) (q (q (w 0x1a360f5868d05b1 0x1f5449cc5110fa1 0x24f628888549277 0x1d9249fc283019d) (w 0x193443947658e16 0xb52491c92310ae 0xa8a4a0c2f704ba 0x1cca4a1c0dd04d2)) (q (w 0x15ec28f49458cce 0x11443f5494780ba 0x12e442249498fba 0x15ea4a5c7b510ba) (w 0xb2a4a6c201041a 0x1cf24a7c2e903b2 0x1d64350473d8e9e 0x73c12682d48d43)))))) (q (q (q (q (q (w 0x19b6336873892a3 0x20fa39cc74b0c29 0x1aac3a5495387ba 0x255e0ff819092ab) (w 0x195a4acc6b90651 0x4343895b8ea2 0x74c0ed895d8312 0x257e230861283a7)) (q (w 0x1cea4b0c5d90fad 0x1064067473b8eb2 0x25961bb803a92c7 0x24b0c9610fb1) (w 0x1cba32bc6590cae 0x175c315465991e6 0x259e2ec85be8e5f 0x225614d88950c29))) (q (q (w 0x1a420fbc1ff03ed 0xac43d149698eb2 0x7643f5496b855e 0xad43c5496d901e) (w 0x19ae33586b492df 0x18b235ac5810c5d 0xad44af49718bb2 0x25ce0ce852c92bf)) (q (w 0x15fa4bac6ab0ea9 0x18aa4bbc05b00ba 0x1642bf49798b02 0xac4196497b80ae) (w 0x25fe1ee883092fb 0x15e239cc53f0e71 0x199c35f49818b1a 0x1afe20d84e48ccf)))) (q (q (q (w 0x199e19686670e65 0x1cce2eb82df0c79 0x1f4a4c1c58d0c71 0xac43e2498587ba) (w 0x254e4a98776930f 0x23b24c4c2530b81 0x105c30044cd899a 0x262e2eb863c91db)) (q (w 0x1cd4392498d8952 0x18e2358c6b10e4b 0x180239ac63f0512 0x263e31f86390512) (w 0xb224c8c30b0c79 0x7642b7499384a6 0x15bc35882ca932b 0x265e3ac87228d63))) (q (q (w 0xb1a4ccc41107f9 0x15342d8499b8cd6 0x1c8e4b48722933b 0x18fa4b4c19d052d) (w 0x1d44370499f8836 0x175c30946e18d8e 0x268e29e85269343 0x20da36bc7510dad)) (q (w 0xbf431e49a58bb2 0x26a62c1862e934f 0x1c624d5c2b51045 0x132419e47198e9e) (w 0x1d3e17487ac8993 0x1dca3d6c4150679 0x92a4d6c81f07a6 0x72c2b049af831e))))) (q (q (q (q (w 0x11e419e45618b62 0x1a8635086f29363 0x184a263c4c70991 0x62c12344c988b2) (w 0x1c6446642478492 0x187a124c19d0a52 0x1c942b746f38396 0x44ad86c6919b)) (q (w 0x9444ae495b866a 0xa2430249b3849e 0xbec27549b58c6a 0x143c2e649b785fa) (w 0x1de41e9884a9373 0x26f613582a69377 0xb624dfc26b05b9 0x81c19849c185f2))) (q (q (w 0x271620b86389387 0x271e32386551049 0x140a4e4c36f06bd 0xcec274490d921a) (w 0x106c2e544e789ce 0x272e229850289d3 0x273607380e90011 0xa8a4e7c26b0ba9)) (q (w 0x11a443949d184be 0x274e32a864f10ae 0x225e32088970c25 0x226428149d58bb2) (w 0x2766489875e93af 0x12bc4edc641091a 0x1a8414c49dd8c8e 0x1a861f28253091e)))) (q (q (q (w 0x277e1bf838512b5 0xca24f0c5190b95 0x18024f1c64905e2 0x16924f2c2850b8e) (w 0x160c2b549e78762 0x27ae0b7833093d3 0x27b623d84750679 0x26c24f7c2bf0659)) (q (w 0x82c4f349b188e6 0xa2416a49e78b62 0x12bc24849f1850a 0x27d60e1821e93e7) (w 0xe2433086b70db1 0x9ac2e646d98002 0x27e62ca860493ef 0x6424fdc3cf0fc1))) (q (q (w 0x9342e749f993f2 0x19a633486ec93fb 0x140a4fec5d713f9 0xf12374c6e9111e) (w 0x275a1b1c4f706c6 0x19c030488f8962 0x28060f889be93ff 0x6a4501c54f0a6d)) (q (w 0x19e033809c940b 0x6e2503c4a913ad 0x1d7c3204a098386 0x28363ab87591417) (w 0x1d9632087650dd9 0x28461a28a0f885e 0x7ca509c4c313ad 0xd842224a15840a))))))) (q (q (q (q (q (q (w 0x285e506862886c3 0x275a50cc1a70549 0xbec4f54a1b895e 0x1d5c3ac875e943b) (w 0x1b3636683348eaf 0x280a3afc31113d5 0x6ae0c885a70356 0x18ba376c70b0dd9)) (q (w 0x23023abc6410eae 0x1c0f94a0383e2 0x28863358766943f 0x1aa2511c641059a) (w 0xa643b386a98d8a 0x5944eb4a258c82 0x28a617482c8944f 0x285a515c17d0661))) (q (q (w 0x280c0f94a2d8bae 0x28c601181b8945f 0x1902519c2a10546 0x63451847638ec6) (w 0x179a518c2a10546 0x229430a4a3584fa 0x1c3c3a886c6946f 0x14fc29346c7866a)) (q (w 0x28ee3b2842a9473 0xa8a51ec17d0a19 0xdf42bf4a3f816a 0x290e2a9861e9483) (w 0x29162a981a90a6d 0x291e2f782610b99 0x292629b802706bd 0xd6429d4a4b8a6a)))) (q (q (q (w 0x14d4454853a949b 0x293e14482d69153 0x1862528c2cf04e1 0x17ac31c4a538a96) (w 0x295e0e3855e94ab 0x173a52cc5d70c59 0x1f9a52dc5ef04c2 0xcd24fdc7db13f6)) (q (w 0x143c2e546cb8d96 0x1754142860494bb 0x15640c84a5f8b96 0x298e284833094c3) (w 0x16c2370c6e10669 0x1be2532c5270a7a 0x288432046f98e16 0x15dc02f83989443))) (q (q (w 0x28841644a678af2 0x29a626a86389443 0x1112535c2350321 0x123a536c33f01a2) (w 0x27642474a6f821e 0x29c608989d98c82 0x7ca539c8e50c71 0x183a53ac2cf0402)) (q (w 0x152c2d84a778a7a 0xa8c01182a094f3 0x24fe056893e94f7 0x274a4dac41b1369) (w 0x192c44849d38ca6 0x257e326895e9123 0x231a50cc0e11431 0x195448648c78c96))))) (q (q (q (q (w 0x29f63248880921b 0x232fc65f0001 0x196c00046618cc2 0x632e80008cb7) (w 0x62200ac66f0029 0x1a240c4465d8d0e 0x62634581888cdf 0x190219ac6c90669)) (q (w 0x1d6433d46418ece 0x19f6385867c8cf7 0x5233fc6c50cfd 0x1d4438740158d8a) (w 0x1a263a886ce8d0f 0x196a33ac7510ce9 0x1d24000465b8ea6 0x19be3a4866e8003))) (q (q (w 0xcd2345c72b0e21 0x1bfc34143358e56 0x1b1637f86d28d07 0x1b2a32fc6ff0cbd) (w 0x1adc34246c98dfe 0x1a7635b869c8d0b 0x2792330c6b70cc1 0x192446246b78822)) (q (w 0x1b3e02d89468d97 0x149a369c6471435 0x112c36446ff924e 0xd6c1fd470b88aa) (w 0x1692387c0bb0012 0x44c51445a58416 0x1cae00c81b88e23 0x276a3a4c9131415)))) (q (q (q (w 0x166453947518706 0xfec05d85cc8ea7 0x1d9e02d81f48eb3 0xb5c462c05b0255) (w 0xb5c10081f4924f 0x1c05c894785ba 0x279644986b893b7 0x1a6a50dc23b0321)) (q (w 0x1b94216469b8cbe 0x8d450d46e58c26 0x29fe2cc85609453 0x1752274c40f09d1) (w 0x16c2540c5cd0822 0x8342d145a58b4a 0x29a65348a838c7a 0x1242542c2ef0cc5))) (q (q (w 0x12e4089862f11c2 0xcfc45448e185d2 0x2a262f68a52950f 0x2a2e1a3834112b5) (w 0x2972546c543113d 0x2d41fd4a5d87be 0x196632c862a951f 0x1852548c9e50659)) (q (w 0x14f4549c32d1112 0xf7c2e74a958b62 0x26e254cc24d152f 0x1d2424849b9849a) (w 0x186c29882a08e93 0x279e2a589e69537 0xa8254ec2fd0c7d 0x11cc5444a9f8386)))))) (q (q (q (q (q (w 0x2a86479862c9513 0x18b21f5c3eb13bd 0x1a8c3164aa3941a 0x1b9606b86e48d47) (w 0xca24f1c9e513c5 0x16dc2474aa593ca 0x16fa553c62d0e22 0x16042bb4aa9849a)) (q (w 0x2ab610285a69557 0xad43724aaf8afe 0x2ac61a089de8dcb 0x1ca2559c5d70b75) (w 0x7f4394c5890d92 0x2ade0718008956b 0x161e2c38585113d 0x2ae619882070489))) (q (q (w 0x1872541ca830c71 0x44c5534abb8bae 0x2ec51f4aa78972 0x2af6144863e947f) (w 0x33255fc73d0de9 0x2b060a9814f0156 0x2b0e53383ab0aed 0xfb2562c2070321)) (q (w 0x138419e4ac78dc2 0x2b2e31f8ac989be 0x263c4e2c4151389 0x2b3e0e18536959b) (w 0x1c9c2c44ad18a9e 0x2b4e14282d68b13 0x297a56ac3710b61 0x341e04ad78a32)))) (q (q (q (w 0x15da006c347085e 0x28d430a4ad98a32 0x17c41f885ca946b 0x28d651a860e95b7) (w 0xfba56ec5f30b99 0x28e215842f0146 0x6421f7c3ad0735 0x8e40c84adf8386)) (q (w 0x163c1c8857695c3 0x2b96184819095c7 0x1c82573c3af0139 0x235428147218cc6) (w 0x129a575c62d15d3 0x14da576c129072e 0xb62577c53b06e2 0x28c43024af185fa))) (q (q (w 0x2b641d58a669463 0x171431d4af38a32 0xb64140827295eb 0xdd44674af785ba) (w 0x170e2e1863a95f3 0x7c457dc12105b1 0x38c06f800895fb 0x170e2e18a6695ff)) (q (w 0x1d6a580c2bd0d95 0xf7c52f4b0385ce 0xe6400383fa960b 0x2c261a2842a960f) (w 0x276a585c60b0c59 0xaf419349db8176 0x18b42f185e10b0e 0x79c2d345878c5e))))) (q (q (q (q (w 0xb62586c57f0aee 0x15342d24b0f83ce 0x16644c74b11866e 0x2c562eb88969627) (w 0x233c533854d0a39 0x9ac1504b178b1a 0x43405480ce9633 0xc140c840a98216)) (q (w 0x225c39983289637 0x15fc1d88aac8e67 0x9c0da4aad8aee 0x187258ec5370a6a) (w 0x2c864eb8b1f888e 0x15da591c58f0b61 0x118c19e4b258b1e 0x154429a4b2788da))) (q (q (w 0x14d41b78a4a9653 0x11fc23b833c9657 0x2cbe22389d6965b 0x187a598c54b0c3d) (w 0x180c30e4b338aae 0x16544a6863e966b 0x2ce62c9833c966f 0xcaa59dc2e70651)) (q (w 0x17e430d4b3d85ce 0x1654182863e967f 0x2d0e180863c9683 0x2dc1394b458bf2) (w 0x2d2616a8b4785b2 0x2d2e3b0873d0b75 0x1112555c37d1555 0x187415284110a66)))) (q (q (q (w 0xb5a5a6c0e50c3e 0x180a5a7c2ff04ba 0x290c0c84b518512 0x165418a863e96a7) (w 0x2d5e2ac861e96ab 0x6425acc0330215 0x143c2bc4b5b8bf2 0x2d7e2ae819096bb)) (q (w 0x24321f1c3e307d5 0x944e443eb85ce 0x1d941f28b0896c3 0x2d8e39e87608ecb) (w 0x18f25b2c5ef0c39 0x9ac16b4b67841a 0x17bc13285ce96d3 0x2db638d852696d7))) (q (q (w 0x29525b7c59b0c75 0x172a5b8c33d0b32 0x9ac51947598eb2 0x2a9e1748aa696e7) (w 0xcf25bac1cb0abd 0xccc1a54b77871a 0x28433086d90daa 0x123424780130096)) (q (w 0x2572199c42d0856 0x17dc30e46d585de 0x21c04180088db3 0x23fc36b838896f3) (w 0x1b5e2fb833c8713 0xe225bdc45313ad 0xa145274b7d8096 0x10ac009834a949f)))))))) (q (q (q (q (q (q (q (w 0x164c4c74013885a 0xf94199434b867a 0x2be44e284808667 0xe3459244818b1a) (w 0x1d363a68502964b 0x2dfe187830b0321 0xb525c0c33909c9 0x2dfc31e4b8385fa)) (q (w 0x2e1e1fa833c970b 0x2e2630d853d0b59 0x17925c5c1730661 0x1eb25c6c6c90e8a) (w 0x10245c64b8f8756 0x17b42e54b9184fe 0x18bc5c886289727 0x2be44e2833c9723))) (q (q (w 0x9bc16e49c58b1a 0x1a9c35d8332972b 0x1d12199c5030e02 0x1bb439f4b978d92) (w 0x2c4e19d8b129733 0x2ca25cdc59b0321 0xcec2d14b9d869a 0x2e8613f8610973f)) (q (w 0x10aa5d1c3e50859 0x230416b4ba587ca 0x1ce64498738974f 0xa821a5c8e50695) (w 0x18c43ac4ba9849a 0x2eb62fc861c9757 0x18e25d7c5f90c79 0x17cc31e4bb18b26)))) (q (q (q (w 0x2ed633582ca9767 0x2ede19e83b10b61 0x16642d886170c71 0x95e12b86569773) (w 0x2d425ddc20b0c75 0x2ef630e83310836 0x186c5dfc4170c05 0x2f0e144861a9783)) (q (w 0x2bae261815d15d5 0xdd45e2c1cb0ac5 0x2f261d78070978f 0x18b25e5c113091d) (w 0x14644544bcd9576 0x8c05a8008979f 0xfae25783ea97a3 0x85a5e9c1ef0af5))) (q (q (w 0xf4c3b74bd5839e 0xf3c3fb4bd78fe2 0x130c4864bd98ffa 0xafc3ff4bdb85e2) (w 0x2f7e0f682dc97bb 0x15fa5f0c4610da5 0x27943654be38a32 0x2f96174862e93cb)) (q (w 0xca25f3c4610ffd 0x18b25f4c2b905d6 0x2fae175832904fa 0x2fb626d84d70679) (w 0x2fbe17082b70651 0x2fc616c828105b9 0x172a5f9c12505b1 0xb625fac417081a))))) (q (q (q (q (w 0x14645fa4bf783da 0x2fee20683fa97f3 0x2ff64fa81bb043d 0x24525ffc2810c79) (w 0x87a48acba507ca 0x2c8c4d84c0183ee 0x30160d285369807 0xe62603c40d151d)) (q (w 0x30262bf8579075a 0xcc251acb971469 0x9bc16b4b978612 0x2b961868ae49817) (w 0x54a549c53f1525 0x239a606c14f0156 0x71c0dd4c0f840e 0x2b6428c8aae9823))) (q (q (w 0x304e1ba833c955f 0x305613285ef0b99 0x64260bca5d13d1 0xb5260cc2f905ee) (w 0x275a60dc2d9016e 0x44c4a74c1d8c8e 0x30860c9821e983f 0x1e9a611c15d0f4d)) (q (w 0x25d44d44c2585d2 0x8624a7c2e9129e 0x17543ea49758326 0x1db44c287cc984f) (w 0x14f40c988949853 0x85a44ac5350a76 0x2cc0044c2b8d2e 0x172c1428270985b)))) (q (q (q (w 0xf4c3bd4c2f8baa 0x30c60f58af68ef7 0x6d2619c1af0549 0x30d629a853b038e) (w 0xcaa61bc1d910a9 0x201a61cc2e502b6 0xec42d34c37986e 0x15fc50a85769877)) (q (w 0x1c8e391856e942b 0x257261ec3750a71 0x13920cbc19f032e 0x67e31e863b0762) (w 0x16fa61fc5cd05a2 0x19642d64c4184a6 0x187c30e853d0bae 0x310e12982968cb3))) (q (q (w 0xa5a622c2850c75 0x2d42623c6b9025e 0x8342d34b518c6a 0x7c010853a9893) (w 0x2ea60c98ba89897 0x1a5c3358215058e 0x30f61a68c3c989b 0x15b2627c59f0c7d)) (q (w 0x1862628c1d90a22 0x2fc09c4c539346 0x14442de40bf8222 0x31562ab85b08223) (w 0x15f262bcc130c35 0x18ec1d5828114a2 0x2ec62b85930c72 0x2fd42f585cd0b96)))))) (q (q (q (q (q (w 0x15fa2bec5eb0c3a 0x1e02528c579075a 0x20c462cc85707a2 0x317603c876c98b7) (w 0xf3c40c4c5f8f8e 0x318e1e787cc98c3 0x86a3bdc77b1055 0xdd45ba4c658d2a)) (q (w 0x319e0ce875c96eb 0x205a634c3cf103d 0xf3c3e34c6b8da6 0x316e3e68c5b18db) (w 0x30d2637cb750c35 0x31c60f980031392 0x1c1e38389450b59 0x1f1c639cc630fa5))) (q (q (w 0x1c1c261850298eb 0xf3c32888370f5e 0x55429e87cd0fa6 0x14ec012801b0206) (w 0x31c40f780090362 0xa04132828302a2 0xcdc2a984830322 0x2cac2c083b50b2e)) (q (w 0x13d456c8aaf0afe 0x1284251849509da 0x2ec2be84330eb2 0x2fd422385cd0b96) (w 0x2b8c62b470798de 0x2fd438384330eb2 0x16442bc47078b96 0x31be2d687d298af)))) (q (q (q (w 0xe64001835f1869 0x31de329887498e3 0x1f4a383c7070c39 0xd141e04c7998da) (w 0x1e9a63dc83110c2 0x31fe3e28c7d82be 0xb62640c3cf0fa5 0x312652885791892)) (q (w 0xb9c4cdc99b0c81 0x32161e887709907 0x1802643c3d30f8d 0x18fc644c63b0836) (w 0x32361e9876c9917 0x204a647c1df0321 0x32463b9881907a2 0x1dca3a6c74d0c25))) (q (q (w 0x80416b4c9387a2 0x2bbc1af4c9585ba 0x326628c853a992f 0x326e40d83451029) (w 0xc142ca8c891681 0x327619f853a9913 0xfea64fc3051691 0x267c3004ca1881e)) (q (w 0x2d9e5b38638933f 0x328e10f81e31801 0x78c652c5950af1 0x17fe4cf85fe994f) (w 0x1daa4bfc3d112fd 0x1ef24cfc7b907ba 0x212a654c4af0962 0x32b64148cab879e))))) (q (q (q (q (w 0x1e263dd84610f11 0x1eee42784610f2d 0x32be40384b10f55 0x1c5633187150a29) (w 0x1de2658c3cf0f01 0x130c4284cb387a2 0x20ca3d9cca90f66 0xf743c149a5934a)) (q (w 0x1cf42df4cb590e2 0x32e62f5863a996f 0x1fe2374c6e91745 0x258c0814cbb8a22) (w 0xbdc19849638216 0x32fe1d885a2997b 0x15fa660c1ed1811 0x175c54b4cc383da))) (q (q (w 0x1dac1e987b8952f 0x331e1e88776998b 0x32c43ba4cc9904e 0xce4275497f92fe) (w 0x1ecc4a544eb866e 0x252e29b87ce8f67 0x302e60580b90b9d 0x18f2658c5830fa1)) (q (w 0x328265fc63b197e 0x13bc1fd4ccb893a 0x130c3d34ccd89da 0x2140408008999f) (w 0x334e27687ca99a3 0x311c1934cd58972 0x335e1028190988f 0x8ac66cc2250321)))) (q (q (q (w 0x33760f18c5699b7 0x186c30e837514ad 0xce452b861e99bf 0x295e66f8603082e) (w 0xa244f8805b05ad 0x14fc2d64ce1850a 0x339611e819099c7 0x171428e4ce7846e)) (q (w 0x2fce1838bf299d3 0x33ae2d8859b15bd 0x2af62c68abd1305 0x33b62fc83010c75) (w 0x289a677c4150c39 0x16bc59f4a278caa 0xf443b64cf199da 0x16c267ac7c719e7))) (q (q (w 0x156430d8cf78c62 0x33ee2ac861a99f3 0x1e2c15781651521 0x1f0432a8599165a) (w 0x1e9c0af875a99fb 0x18fc16f830719ff 0x33f632a8cfd1a03 0x340e49d8b630b79)) (q (w 0x14dc15087cf049a 0x15642c6851f0386 0x19542eb8d010faa 0x33e467d85eb19fa) (w 0x33f611d87c499f7 0x2ee44d84cfb99f6 0x33e467d87cd1a03 0x33c40c885590c3e))))))) (q (q (q (q (q (q (w 0x33ee68187d499e3 0x2d5c681cbad0321 0x1d4e3a989b09a0b 0x341e32a815f13ad) (w 0x75415d8343113d 0x1c6c2b683290a4e 0x275c1d389970d72 0x195450588930ec6)) (q (w 0x24ec3d387c502ae 0x2fd416f83130616 0x1f243c584030c7a 0x16645938b2d067a) (w 0x14f422386390b02 0x155c3a987cd04ee 0x185c4c187d10a36 0x1f1244fc54b0f9e))) (q (q (w 0x166431d830b1a0e 0x2b2420a87a7067a 0x1d4c3e6889f0952 0x15642ab86170322) (w 0x34142238cf10f86 0x2cfc67c81908ea7 0x265c2b6489f8ea6 0x24ec32a81d91416)) (q (w 0x1f3c3e687bf0f8a 0x26c42c08cdb0476 0x2ee42d88ceb0a6e 0x1f4430d85eb0a3e) (w 0x33c40c887c3119e 0x2cfc44f87531a0a 0x302c09547538ea6 0x227e16a82d700b6)))) (q (q (q (w 0x1f525dcc3830f95 0x24ec3e745d38ba6 0x33c61c1849099d7 0x2fea67cc3130c79) (w 0xdd42b14d05964e 0x34260ec856c9a0f 0x342e1ba836f1115 0xf3c3c5846b0f99)) (q (w 0x9b43e08897056a 0x164c56c83930012 0x111c3eb8a5f0c96 0x17542e585d717f2) (w 0x1c50a446b8a32 0x34360d481a504e2 0x17542f78a030322 0x2fea687c5190b96))) (q (q (w 0x28ea688c0bb09ea 0x29442238d0f07be 0x19142cb87c90a32 0xe3456c85930fb2) (w 0x28ee3e98bf9067a 0x34462e58d110b99 0x344430b8a3b0a6d 0x14645fc833d164a)) (q (w 0xd341ac8357067e 0x34462f78b529477 0x146419d84f50eb1 0x98452281909a27) (w 0xe546898aaf0afa 0x173452980bb0012 0xd5c28c8a3b1a22 0xe345c34a3b86b2))))) (q (q (q (q (w 0x8140f48ad90012 0x28ee1a683591476 0xe5419e83f50011 0x146451d857f14a2) (w 0x14da51dc34d06b2 0x343c0c88b878aa6 0x29441c68ad90b2e 0x172c2f685ef067a)) (q (w 0xd341ac85191476 0x112c22a8b7c9477 0x1aec215848d091e 0x12e431487550d4e) (w 0x2e43e581510f4e 0x2df61ef87c907f2 0x2df2688c4f507f5 0x1d642eb86050512))) (q (q (w 0x297c68883f9015e 0xec41da85930fb2 0x1f4c56c864b0b02 0xcec1d08b25071a) (w 0x1f5c1dc85190aca 0x1e9c0aa814a96fb 0x19ac38087110a06 0x114421586ef0d4e)) (q (w 0x190c27887cd095e 0xb7c0a84d118fb2 0x44c1638d138f4e 0x192c5058a230d5a) (w 0x1f0c688858d0fa6 0x73c501805b00a2 0x241ca8ad90afe 0xfcc20983f50f96)))) (q (q (q (w 0x93427487c907be 0x14da688c5191502 0x280c0c8854f1a1a 0x2b642bf8aaf040a) (w 0x25543074d0d8a32 0x2c743d3853d0e22 0x29d40c5820302a2 0x1f0c321824d03e6)) (q (w 0x2b440c8495599b6 0x1f34228895518ae 0x1e9a4aac39509e2 0x2384107820d02a2) (w 0x29d63ec85810b4e 0x62c0f185631639 0x6940e5853695a3 0x2b440c881f31a2b))) (q (q (w 0x1f0c4aa8a751222 0x24460826d016e 0x190c686837d072a 0x107c2f887cb0fb2) (w 0x172c27a85d70bea 0xcf42748a811a22 0x1f2451d87d716fa 0x14641ab8359069a)) (q (w 0x25bc3084357867e 0x224c235874b0212 0xd5c3e384890732 0x192c28c85cb0bae) (w 0x13cc3e5446b8fae 0x7341af87d308d6 0x14dc577853d0a9e 0x14640c881f3034a)))))) (q (q (q (q (q (w 0x297a235c05f06ae 0x2bcc1cc863f0676 0x2c741b8835f09e6 0x11ac0c5820103c6) (w 0x9b405680b30f82 0x146400280bb04ce 0x11ae02f857506ae 0x17cc4aac2a504e1)) (q (w 0xcec3878a5f0eb2 0xd6c01280270732 0xd5c02f846b0012 0x544612496f8a32) (w 0x172c2fa89549477 0x25bc1c8833d07e6 0x241aa8027004a 0x11ae02f851908d6))) (q (q (w 0x1f1c4b7c4ed18c5 0x18fc52f4a7586ae 0x2bcc1cc833b0e1e 0x292c2a787d314ea) (w 0x79c1ad83550322 0x11ac13282cf1182 0x17c2ba83570a32 0xd7c00283fa88d7)) (q (w 0xd6c1fb80088e1f 0xcf41c8870e94eb 0x299c1fc800895a3 0x29d4568833706aa) (w 0x17c23585d51502 0x11ae1ab85190aea 0xfe45bec3970011 0x9c2583cb07184b)))) (q (q (q (w 0x3446003805d05b2 0x6a4688896f0731 0x165431987d30322 0x175452f82850b1a) (w 0xd545778b070b96 0xd5c3e3833906a2 0x14642358a510af2 0x14279835e92df)) (q (w 0x62c62b85629a23 0x241ad81ab1496 0x172c2fa85f11a22 0x15e41ab839707e6) (w 0x11ac528896f067a 0x12e46894d118a32 0x224c3aa86290c56 0x1f642eb841f0c86))) (q (q (w 0xd7c1f88adb0b96 0xe64001805300ba 0xcf42748d110f96 0x15e4528858112de) (w 0x1f5c1ab851908d6 0x172c2fa8d0c88d7 0xcec54083f115b6 0x10fc52f496f8a32)) (q (w 0xd7c4b7833d0b26 0x11ac56c83570006 0x2ce452f4d0d8a32 0x14641ad8a7512de) (w 0x297a4b7c46b15b2 0x146419e870f0b26 0x2b642d78aae9a23 0xf2451a4d138676))))) (q (q (q (q (w 0x10ac353874b079a 0x104c084878b08b2 0x1f4c2e5864b07be 0x344c310858d0be2) (w 0x94688840317f2 0x292c1af853d0036 0x16cc686896f0f92 0xd5c3e3833f0a32)) (q (w 0x1a9e2358ad90fae 0x172c2fa85f10355 0x2f124b7c33b07e6 0xd7c4b7833d15c6) (w 0x2b6410283571496 0x1a9c28c846b0afe 0x1d8a353c6a709e6 0x17342f987d90c86))) (q (q (w 0x70c0c88b1d04c2 0x7bc3df8215111a 0x73c56c82050fae 0x64c1b8846b0afe) (w 0x25be28c86a715de 0x297c05b8631094d 0xfe61fc85cb0baa 0x1e2c5e2c4590dc9)) (q (w 0xf7c5e880af0212 0x1f0450a826f0baa 0x64432581a9034a 0x8142c685f30fa6) (w 0x175c28c857f15b2 0x1b9415187c09a1b 0x2bc084878b08b2 0x190c1ef80bb17a2)))) (q (q (q (w 0x175c68687d914be 0x25bc00483f90eb2 0xd541b98aef0f92 0x1a9c19c836f06a2) (w 0x14643eb846b15b2 0x15fc1028b5286e7 0xdbc1aa8b0715b2 0x17b41ab8519066e)) (q (w 0x335a1fcc3730bde 0x292c5288ad90aa6 0x29d41fc833d15a2 0x17bc2f683570a32) (w 0x9c68743f986e6 0x8140c885530a6e 0x11ae1b9851915b2 0x14dc01381a5145d))) (q (q (w 0xdcc28c81910aa6 0x2c7401388a28d4f 0x13bc63146e58a6e 0x2552451c7c706be) (w 0x228c0028955804a 0x79c0f186e50a66 0x29e43e986a70316 0xcf4528846b075a)) (q (w 0xdcc2f785ed06ae 0x28ea235c5190baa 0x1d54314862b0952 0x224c2c0820f041a) (w 0x78c3e985790c8a 0x14640c586e519ba 0x2dc05687c316a6 0x15441aa80091182))))))))) (q (q (q (q (q (q (q (q (w 0xfe42ea846b06de 0xdcc28c85d70bde 0x98438343f98fb2 0x1a9e28c846b8b9a) (w 0x2b44250833b0731 0x14642e58ca3142a 0x128413587068943 0x292c2a986a70322)) (q (w 0x241aa8c4b004e 0x172c2e68a750176 0xdcc1ab851907f2 0x1654465891086ab) (w 0x17341308a450322 0xfe628c85eb0afa 0x186421f855106bd 0x1c00185cb1a0a))) (q (q (w 0x7a42bf839714a2 0x14641b983f906aa 0x154430f443f86ae 0x17b419e836f0943) (w 0x6440f48a51087e 0xfe41aa8261148a 0x64221fc51906e6 0xdbc52186a78416)) (q (w 0x280c2bc8a51067a 0x14642f685ef04e2 0xfe41aa80070006 0x10fc383843f06e6) (w 0x2b7a1b7c3730a32 0xd44583443f840a 0xd5c2bf8a51067a 0xdcc1fc83550006)))) (q (q (q (w 0x14641b78a810baa 0x17c21f8ad886af 0x7a40c885530a6e 0x17bc1fc835506ae) (w 0x14641b9836f0b9a 0x163c2a6833c86ab 0x158c19b8aae86af 0x17bc1b7c5f306ae)) (q (w 0x64413085cd1502 0x7bc0f48ad9186a 0x14ec0e3800300be 0x7a61aa888b0a32) (w 0x7cc05d81b10011 0x17bc60a85cb0b9a 0x240d881f286e7 0x172c2e680bb04ca))) (q (q (w 0x10fc2fa836e887f 0x8142ba819106e6 0x222c28c853b038e 0x8521b7c1e906aa) (w 0x64c3df86958d2a 0x1f6432181cf0dcb 0xdcc21f85f30fae 0xd5429d81e9031e)) (q (w 0x23640a648a38a32 0x44c25484af0f4e 0x1f1246cc493091a 0xac408387cd02fa) (w 0x183c308844708a2 0x1e2c46c86f5110e 0x2e43e587c9178a 0x22dc0048c2507ee))))) (q (q (q (q (w 0x1f0445182110362 0xf7c5e886430546 0xa2c2f98a5f0fb2 0x175c2fa82850512) (w 0x63c1b9843f0fae 0x222c29e85190a76 0x2b641be81e906aa 0x14ec0e3895706de)) (q (w 0x7a61aa888b0a32 0xdbe449872d0b59 0x16343eb87d30c96 0xd54445853d07f2) (w 0x14640f485790b02 0x294410585a686e7 0x14640f4857906e6 0xad406b889487f3))) (q (q (w 0x4243e6878b08a2 0x31c4011801909e2 0x1f243e0853b186a 0x14c02e8150887f) (w 0x1e9c21f81b10012 0xfc41f987cb11c2 0xa0414185cb0f86 0x17d4321826104ca)) (q (w 0x6442748bf91502 0x153462b83570fae 0xdcc3ec83f90a96 0xd54445853b038e) (w 0x16042bf837d14a2 0xdce28c81e90af2 0xd5c0c882671501 0x222c29d81c718ae)))) (q (q (q (w 0x14640f4857906aa 0x17b45e7435786e6 0x154419e43f98672 0x6442ca83f914be) (w 0x71c05d82670b96 0x15e41aa888b0a76 0xdcc28c81e914a2 0x17cc2d3437386ae)) (q (w 0xcf42a889f9031e 0xd5c1b985cd1502 0x71c0f4857914a2 0x14641aa888b0a76) (w 0xd5602e813083d3 0x111c228861f0fad 0xc6c0c7831c86af 0x217432688788637))) (q (q (w 0x1bc440c431d923e 0xabc5484373938e 0x1d8a1fcc1650caa 0x1d2221fc5111142) (w 0x25243f046f18226 0x1e2c22c87d68e93 0x114422c8798912b 0x1e8c229885a9143)) (q (w 0x11843ca47a39142 0x11843c547959076 0x228e1ef85d49143 0x1e563d187951081) (w 0x1f4a3d1c2850541 0x19b43154841990e 0xa8405982748cdb 0x1be45e548d9854a)))))) (q (q (q (q (q (w 0xf443e348e187be 0x226e0bc889a923f 0x18fc02783b500e1 0x1f524a4c14d02a6) (w 0x271e3e7896f83d2 0xf945d18b990b81 0x111c30f879493f3 0x28be0d281909407)) (q (w 0xb5c16c81eb1859 0x1db40b387cc9477 0x225c1928aa094eb 0x2a8625786d31416) (w 0xcf2568c5930c7d 0x8cc57045fb8bf6 0x2e66063810c960f 0x2f412685d70519))) (q (q (w 0x23cc09c82c90c5a 0x19ee174867b0d5a 0x2e625e8c5fd0679 0xcec2414c25965a) (w 0x10dc6034c4b866e 0x2d4620d8b50886f 0x1f125e4c0531791 0x5bc5cb4c0794ea)) (q (w 0x2cf63248b3c98c7 0x26a24b8c64312e1 0x190c5f449a98c8a 0x31c60c78c8897d3) (w 0x253a643c64b19c5 0x57c5ed494f8c8a 0x229e32588a697b7 0x2d324eac64313a9)))) (q (q (q (w 0x19245f5446388c6 0x2bae3238aea969b 0x196254ac64f1529 0x193c4f746598c8a) (w 0x23c001809093df 0x3b400280ee811f 0x3b61378c0a8123 0x2c5a077c0071861)) (q (w 0x19245814b17866e 0x2fae3248c829607 0x1d6a549c6531525 0x8142d14c0b85ca) (w 0x17424f839c9863 0x2a0430285cc9907 0x222c28c8a489913 0x338e28885289493))) (q (q (w 0x304601385331821 0x20dc686c3d10f0d 0x1dac1e887ae9a1f 0x344e1a2852a9a23) (w 0x6e268bc2810545 0x219a68cc275000a 0xa9268dc837068a 0x6bc66f4d1d803a)) (q (w 0x1f340bf8c8c9a3f 0x348e68f82a49a43 0x349629b8aef0ac5 0x1e12420c8410ed9) (w 0x5fc3b64d2787a6 0xf3c6904d298f9a 0x34ae27487589a43 0x7ca696c4f50f95))))) (q (q (q (q (w 0x34be2bc857700be 0x3322a4c7210a91 0x147c29a4721883e 0x34ce04580089a63) (w 0x34d630d82850545 0x34de2bc8a510b4d 0x20ea64bcc970a75 0x34e642c88451746)) (q (w 0x169269dc3830ae1 0x4aa2d2c5b1076a 0xde401e4d3d8162 0x34fe1da8072807b) (w 0xb5a6a0c0b105ad 0x63c4a087678ece 0x247c3e64d4385ee 0x3941514d458eda))) (q (q (w 0x35262cd863e9a8f 0x2c6464481a90a35 0x17fc5b74d4b84d6 0x81416a45ff8b36) (w 0x1e0c1e9883296df 0x73c16a4d4d90e2 0x9740c84d4f8ada 0x354e20886029aa3)) (q (w 0x306c16c805d0255 0x355e2888a389aab 0x14726acc53f0c21 0x2e42ea4d5b8362) (w 0x12c031813a9abb 0xbe417b8ae09abf 0xcc0c84ae18662 0x574570876c9ac3)))) (q (q (q (w 0x5760af87c502aa 0x35426b1c8af0011 0x359616e82d90606 0x3542042c085043d) (w 0xb726b3c2330472 0xa926b4c2a30162 0x8c1514d6b804a 0xa8a6b6c26b1632)) (q (w 0x8c0d38d6f9aa2 0x35ce1e887cc9ae3 0x1b326bac5030f99 0x11645d14d778792) (w 0x35ee24e83fa9af3 0x18026bec4dd0255 0x2e7e65f8c8b173e 0x35fe28d835b0a71))) (q (q (w 0x33ba24fc49f1aa9 0x33ac2de4d818bee 0x347600f8d1c99d7 0x3aa1a7c34f0789) (w 0x36162348d8388fa 0x361e135825d0c05 0xb526c4c1ad043d 0x9a46b44d8b840e)) (q (w 0x363605882a29ad3 0x1e2a6c7c97b1155 0x82c2bc4d9181ca 0x39c1514d939a6e) (w 0x365e0d782a09b2b 0xa8c15281a91aa1 0x366e0d48c969b33 0x130c25c8cd30f99))))))) (q (q (q (q (q (q (w 0x190c50689709b3b 0x123c54b862c9b3f 0x22d444986f90eaa 0x15e43aa89789b43) (w 0x187a4bcccfb1126 0x33ee2ac8bc19782 0x57617d815d0f4d 0x275a6d1c3450f8d)) (q (w 0x369e3e48da588a2 0x36a617c82f71435 0x36ae30e85d71545 0x30763238c1d088e) (w 0x30743eb84f71b4d 0xb7c0ae83cf0f8e 0x1f643e684c30c8e 0x1f4c17d87a705fa))) (q (q (w 0x7a43e8415d9b52 0x2f026d3c7d5183b 0x94c14c4da98aa6 0x19b633685bc9b5b) (w 0xf026d7c30105ad 0x173a6d8c8b50dba 0x68c15249db93b6 0x36d60ef8c1a9b67)) (q (w 0x36de27984f71051 0x36e6416819d0fe1 0x36ee31d85af0c35 0x1c8e0ec87231179) (w 0x8d411d8b5b1b75 0x186a5adc23b16fe 0x7643584dbb8bd6 0x36f628888468d63)))) (q (q (q (w 0x2c726dfc2fd0c75 0x7643fd4dc18a96 0x44c3d34dc38fda 0x371e18583309b8b) (w 0x1a526e4c24d1465 0x6744324dcb833a 0xe9c4ad48658ffe 0x3736322876292b7)) (q (w 0x26e2333c667190d 0x184446185290bae 0x26e644386650e32 0x2b726e7c24d1185) (w 0x79c6524dd184ca 0x374e0e78214994b 0xa726eacd710549 0x169a6ebc0a104a2))) (q (q (w 0x9f40c44dd9876a 0x350400441bf837e 0xa8c011828919c2 0x31026edc2850542) (w 0x1a743a34c4187ca 0x96613d82590bca 0x140c13dc5d7163d 0x130c38487550c5a)) (q (w 0x179641d88b51126 0x22f43fd819d10bd 0x19244f2469d8432 0x194c32788728e8f) (w 0x2796003827090bf 0x377604e81c90485 0x173a6efc2b11521 0xbac5424de184d6))))) (q (q (q (q (w 0x18544448326950b 0x379651f83fa9bc7 0x6426f3c4ff1351 0x37ae1118de98452) (w 0x12fe25f84bb0d99 0xa926f6c3970afd 0x23626f7c1b301c2 0x1c4c28a4df18b66)) (q (w 0x17642f187149be7 0x37d60d88a4c8e2b 0x162a6fbc26305ad 0x162e2d683d503f6) (w 0x37e629b81cb1a49 0x15226fdc1a30321 0x474004454985de 0x2b1e0528ac69bfb))) (q (q (w 0x37fe30886250b59 0x380618283010321 0xa8a481c1f11205 0x2346004e039a82) (w 0x1d5458589d69c0b 0x2c2e44989591126 0x1872703c54b0c35 0x6945c34e0988fa)) (q (w 0x19bc2c44b878a32 0x2ed65da86408b13 0x163c705c38d0af5 0x383e23e850c9c1b) (w 0xcf2708c3cf107d 0x2a041fd4e13806a 0xf4441d4e158baa 0x38660c9829c9c2f)))) (q (q (q (w 0x15a631785690921 0x386e32384af1b41 0x20fc70ec3d30eed 0x388618681909c3f) (w 0x275a711cc6311f9 0x385c3bb4e258f2a 0x389e4f6850c9c2f 0x1564714cb2d0c3d)) (q (w 0x1432716c5991c57 0x5c42864e2f82f6 0x38ce2f5863c9c63 0x257271ac2531441) (w 0x16043974e378a8a 0x2882397c9110e0e 0x190435482511bae 0x1d1c14882149baf))) (q (q (w 0x2fac32486410d2e 0x1cbe28c872e8523 0x386a5f5c5830b59 0x386e3238a21049a) (w 0x27ca71cc4af0c59 0x7644cd4e3b8d76 0x38f628c857c9337 0x116c34587430bcd)) (q (w 0x14a430886150a2e 0x154c30d468b8c9a 0x3906266863c9c7f 0xf12721c0bb04e1) (w 0x15e0f980570a5e 0x1c6c3a58ba10d15 0x4be14b86a5025e 0x19b20f9c519192d)))))) (q (q (q (q (q (w 0x82c2bd466d8b02 0x2964590468b83fe 0x296644987550caa 0xa1452b4ba18caa) (w 0x103c5474e4599be 0x17cc2e782a3092a 0x14442e04a8f84c2 0x392606e80089c8f)) (q (w 0x2dd64808b751b75 0x36ec71983751591 0xdd430e4e4b9202 0x393659f85f90abe) (w 0x14aa727c1cb119d 0x17e465f4e518326 0x2b2e4ce8aca9ca7 0x39562a8847f0c3d))) (q (q (w 0x26522adc55b0679 0x68c46c49958706 0xef61de856e9caf 0x39662a5822f1465) (w 0x259a635cc6b1049 0x1a6c12d496787ca 0x1f2c25787d884b7 0x21e4257884e8d37)) (q (w 0x397600c81089cb7 0x1f2c72fc6d30fb1 0x247e27a891e9cc3 0x1f2a731c3e50b7d) (w 0x1f6448f8e658da6 0x2bee0f58afa9ccf 0x399a734c1211ac9 0x39ae3b6815511de)))) (q (q (q (w 0x542736c5cf0fa9 0x39be1818d650406 0x11441b98a130f4d 0x39ce10282d89ce3) (w 0x39c43ec4e75841a 0x39c60aa816d0fae 0x278a735c7cd1cd6 0xf124f1c81911f2)) (q (w 0xab41964e77867e 0x1b34542832a9cf3 0x113c22483d71cf2 0x39e644986d30d72) (w 0x39ee73c891f0f95 0x39f63b6837302aa 0x39fe3ec87c102da 0x3542740c08b13e9))) (q (q (w 0x40415281c71cde 0x3a0e30e861b01fe 0x39be50c8e6f0321 0xb64742c05102a1) (w 0x3a261f289d89d0f 0x35b42578e8b8faa 0x48409280090f96 0x25e2746c943021e)) (q (w 0x6442a987cf0a3a 0x3a1c16f8303059e 0x32430f8e6f0012 0x3a0c2eb8d87177e) (w 0x250c126826b04ba 0x6440e3861e92f3 0xa8417f830301fe 0x3a344bc82d70546))))) (q (q (q (q (w 0x1f647358e7f06e6 0x165e2cb857a92f3 0x21a2737c2f114b1 0xd144b94e7f879e) (w 0x36741b98a5892e7 0x5543ec87a705e2 0x2124bcc9791cd6 0x130c52c408583da)) (q (w 0x172438344c385e2 0x111c5754e6b8b8e 0x2bae30d861f0bae 0x3a0e418854b1059) (w 0x554737ce6f0f4d 0x2cb430e4e8f86e6 0x3a4e2ae861e9d23 0xe445964e95867a))) (q (q (w 0x5546678e6e9d2f 0x79c2cb4e9986e6 0x25e64bc87c49d37 0x16fa74ec08d043d) (w 0x1bb439e842d04f6 0xf9474fc8b50ec2 0x25e64bc87cc9d43 0x18741428a291309)) (q (w 0xccc3ea4985888e 0x191c4c289d68667 0x5543ec8ccf0eda 0x36924c2c17902de) (w 0xc743ec87d7199e 0x26160b78155130a 0x72c08483790075 0xd5c00280b10156)))) (q (q (q (w 0x247c732812b088e 0xb5c16a805b0eda 0x5bc0aa87d902ba 0x27020b7c98502f2) (w 0x33840c8491f83fe 0x28046a58190930b 0x5bc4bc49c18012 0x1874080828c92f3)) (q (w 0x25e64bc87cc9b4b 0x1db2751c5530a71 0x39f43ec4e7b9cf6 0x5b47474e7d8f8a) (w 0x1f644bc84a91cfa 0x1c3273ec7c10f8a 0xac4442c503110a 0x1f0473e87d708a2))) (q (q (w 0x25e425481550f8a 0x4fc16b4e7d86e6 0x106c6c34145828a 0x12a40aa8b209d1f) (w 0x25e473e8e8f06e6 0x554733876c9d4b 0x25c417887a702da 0x1144281870311e6)) (q (w 0x9ac3ea8ea50fae 0x39f41b984a902aa 0x399e4bc87c50fb2 0x5140c28e991ce1) (w 0x25e43ec87c51cce 0x191442b497982de 0x25e64bc87cc9ccf 0x186c20a83750905)))))))) (q (q (q (q (q (q (q (w 0x12bc5514e718c3a 0x25ac5ee878c9cfb 0x25ac4d5879097bb 0x25ae06b878a8f23) (w 0x315a4d5cb630b7d 0x109c65b4b6383ce 0x38cc1394cb78ec2 0xc1c08e813f168a)) (q (w 0x1cec73187829d33 0x2dc48082729cc7 0x1c2752c979175a 0x30c0fa81510b26) (w 0x18fc1398205000e 0x3a843ea4ea79c66 0xd5a750c8cb0bd6 0x3a9c56489570aba))) (q (q (w 0x2eb4183816d05b2 0x2cc0844ea9888e 0x24042fb8273127e 0x3aae5d680330c3a) (w 0x1f2c7508cb70fa9 0x64446585d70bd6 0x32de12684f505b2 0x32da750ce991d51)) (q (w 0x3aac0c883051d4a 0x25e45d68ea1030a 0x14bc61f4cb7888e 0x24543ea85eb1b76) (w 0xcfc3d387cb0962 0xc0418363078a 0x6146aa847f08ee 0x2dc74c8ea50256)))) (q (q (q (w 0x13d408782d305a2 0x17ac3ac491592f2 0x3a665648ea6987f 0x281e1028a070c7d) (w 0x3a865d68eab0321 0x187c2ae8a070321 0xb645d68ea71592 0x2d1474c4a07860e)) (q (w 0xb64503847f1592 0x281e0aa830702da 0x3a663e5888f0f4d 0x13d40aa8915140e) (w 0x24563e68cb712f2 0x6442c98b2d1d29 0x18f410285f703ea 0xb544858b450c7e))) (q (q (w 0x422503c307028a 0x2ddc2bb4cb78066 0x232c2f58e8a9d2b 0x2c40558cb70322) (w 0xb54485810f0256 0x3a963e58bad05ae 0x3a94754c2df0eb5 0x13d43e587a70962)) (q (w 0x3a963e687c5088e 0x3a9427a8e990f99 0x55448a8a07030a 0xf944d5491592f2) (w 0x3a663e587d5140f 0x398e50583dd1cc5 0x3a9630e85d71d31 0x16642eb8e630fa5))))) (q (q (q (q (w 0x2cb4564863f0c7a 0x1f343e58ea508fe 0x245427a824d04d6 0x398e0b68979060e) (w 0x29ec755c90b0011 0x25e41838e631d5b 0x15ea731c9151286 0x2cbc7524eaf9aaa)) (q (w 0x1f343e587a70962 0x13d40aa824d04d6 0x242a731ce63122a 0x71c0048b1b9636) (w 0x29ec07f8bad0c3e 0x250c73182a30542 0x18fa48ac979122a 0x155c564833d0b32))) (q (q (w 0x398e30e861f0bee 0x2452758ca7b0011 0x245627b87c911be 0x1c24309898d0a05) (w 0x3ace35e86c1110e 0x1f5c22882b112fa 0x55418387c50f82 0x3ad648a892512f2)) (q (w 0x114415884b11109 0x1f143e087d70f4e 0x13d40aa87cb1d6a 0x16fa75ac915124a) (w 0x1cf44c5c4a91316 0x11441f2876113ae 0xc1c3eb87cb0faa 0xe542bd4eb782aa)))) (q (q (q (w 0x3aee19f8ba49d73 0x223e3d38451111d 0x9ac75b87d70f96 0x13d40aa824d1d6a) (w 0x3ade4bc8915124a 0x3ae25b7c30516dd 0x22e45d14eb983e2 0x114465a88b50dda)) (q (w 0x16342b98e150fae 0x18fc08e820503ea 0xc1c16b82d51216 0x18ea65ac16d028a) (w 0x1d3275ec3011bb6 0x18ec31f85d70952 0x55444787d69d7f 0x3adc75a8d2d196a))) (q (q (w 0x245449284f509ee 0x2c2a447c7cd12f2 0x223c3e4491585e2 0x3a9c16b488f89ee) (w 0x134c1838125168a 0x38ca585c18517e6 0x1b0c266832b05be 0x14f423f85ad0e6e)) (q (w 0x17ac2c0861b1202 0x2d9c24c82d88e6f 0x2d1a65ac305040a 0x306a5a3c18f040a) (w 0x17e4139800703ea 0x129a753cb47197e 0x168c13983ad0176 0xc1418082d10c6e)))))) (q (q (q (q (q (w 0xd1421f4ea79d4e 0x3a8275bc19d1d6b 0x295418284d1165a 0x7fc16c4ec19972) (w 0xb52762c3051d87 0x126416b47678ece 0xc145874ec78c7e 0x64411e8c68961f)) (q (w 0x1f4a765c3051d93 0x17ac65a87530e6e 0xc145a34ecd82aa 0x2cb42c98ea69d9f) (w 0x3b347678ea10ea6 0x1d4c6404ea782da 0x9cc0938ec51d9b 0x5b47538ced1d82))) (q (q (w 0x2dbc7664ea78f8e 0xd5e29e83569d83 0x3b0476383051d99 0x1f343e287c71d4e) (w 0x108c44784f91616 0xc147394ea792f2 0x3b3e2c98b2c9ce7 0x11dc2a987590a36)) (q (w 0x9940c8861d1b76 0x15642d84ed18bd6 0x108c44784f89da7 0x3b5e1828d489dab) (w 0x1332762cec50932 0x3b665a28bad08fe 0x3b6e11e8ec50322 0x3b7632a8651103e)))) (q (q (q (w 0x20643298edb10ad 0x3a9c76a8b0b1dba 0xac43b74b0b92f2 0x15d40fa476f8f0a) (w 0x1adc73984a700be 0x49431e82d70c7e 0x3a9e5f984d3060e 0x275a76fc3cf10e5)) (q (w 0x339a770c897131a 0x1264169863d13e2 0x18f435b84a69dc7 0x1adc25488848d6f) (w 0x3b8c16c81f500be 0x1f043b384510562 0x22161808ce68d6f 0x166c2c687d70d6e))) (q (q (w 0x3afa35bc7c71902 0x1f0422882b1110a 0x55435b8c790fae 0x3a9c0c287cd0f8a) (w 0x223c58589251daa 0x15d41f746b792f2 0x18fc4cc84a700be 0xc1c092863d1c66)) (q (w 0xdba1f7cbf309a6 0xdbe2c0861f0a7a 0x69c0048129094d 0x167c1d6825d0322) (w 0xa8c15284cd07fa 0x3fc23f8477165a 0x108c0aa873706de 0x35443b3436f9286))))) (q (q (q (q (w 0x20c411e8ec50b1a 0x974672436f86de 0x32042c6859b0ece 0x23dc152436f86de) (w 0x18cc30e861b01fe 0xdbe1b783050602 0x354407081e51859 0x187c01a855d0212)) (q (w 0xb640678b2d067a 0x3b1c24c84d10836 0x250c1f7863f0c76 0x15ea1fecced0846) (w 0x33943e94397872e 0x3aa41fe44d1879e 0x31a21b7c15506de 0x3846ea47378b36))) (q (q (w 0x242c12e8ec8910b 0x250c39b88850012 0xc141808ec88e6f 0x3b2c1fe47378e6e) (w 0xdbc409873719da 0x250c1f781850f9a 0x25e421184f90d6e 0x17e46d2436f911e)) (q (w 0x3b1470081911aa2 0x20643298857047a 0xfbc0c2836f1dba 0x25e4211888f09f2) (w 0x221b7c6b71286 0x1cde5cf83fd83e2 0x6441358e731915 0x35c400448f785ae)))) (q (q (q (w 0x3840044999854a 0x126409488e71332 0x8f439b49999286 0x322c47b8e731432) (w 0xb6416b826b04ba 0x3ac239bc9431332 0x2c6247bc12905a2 0x3ad43e8499995be)) (q (w 0x15fa56fc7d50f9e 0x6a428e8adf16fa 0xa940c981911432 0xb3c18083051286) (w 0x1f3c2288a109617 0x108c28f8d9b0fae 0x2fce2c68c8096fb 0x6445be8009072e))) (q (q (w 0x1f1c58580d101c2 0x25e41808305059e 0x6a456f4b0b9286 0x1f1c004819103e2) (w 0xa8453d82dd0326 0xc0447b89991616 0x250c4bc8737060a 0x3a9c0c28925111e)) (q (w 0x1adc76a897906de 0x171c482436f8f9a 0x6c22284110c06 0x63c08483790076) (w 0x11c430e88d10316 0x4f427c8ab709f2 0x4941818121023a 0xbc432c401b830a))))))) (q (q (q (q (q (q (w 0x20dc40987af1062 0x2ac20f80ce827b 0x20c42c1813c8b8f 0x8dc6408837105e) (w 0x39f209ec47102da 0x20dc40987af05e2 0x17142bf46039b6e 0xb5460d8d5504e6)) (q (w 0x37c04d81088d6f 0x1adc4a6805d0256 0x63c0b685c703ce 0x26c09e87cc8137) (w 0x6c27c84710c3a 0x13cc3e4401b911e 0x3a0a00dc36f0036 0x212a04dc3dd18ce))) (q (q (w 0x1de209ec875095e 0x3b0a2e3c787095e 0x61400d86b78606 0x1cde20f893e8037) (w 0x180c47bc2371901 0x5b4238861d0bae 0x24161b984f90f9a 0x209c1e78ce7107d)) (q (w 0x6c48284f31076 0x6e0c7836f111e 0x1f62482c4f31991 0x26c3ba49999cde) (w 0x2b4a04dcc5f0fe2 0x33cc04d477585fe 0x223c27c88d10f7e 0x223c1b7890506e6)))) (q (q (q (w 0x175c301409b8f9a 0xd82301c4710c3a 0x4ac00280df0172 0x24145278190920b) (w 0x15642ab854b130a 0x11c4468861d1902 0x180e1b984f90c06 0x1ec442182f10bc9)) (q (w 0xdcc30184f3102a 0x6c04d816d0f9a 0x6e1b7888f02aa 0x26e3e08ddf0fad) (w 0x5543e687c71926 0x24543d345e586e6 0x1f14301c7d90fae 0xdcc3e484f30f66))) (q (q (w 0x21744f187b4920b 0x6c2f2816d120a 0xdbc447815506e6 0x1f344478cf48037) (w 0x241676d8e108bcb 0x32da48ac82709f2 0x4ac0c880df0156 0x13cc750890b05ae)) (q (w 0x37e47b8471175a 0x64446885591901 0x2eb43e380df060a 0x1f340b6891508e2) (w 0x130425e86cc81bf 0x249404d87c4897b 0x1f5c1588aa48137 0x37c04d44c18f82))))) (q (q (q (q (w 0x223c0aa801b0bca 0x39740dc401b86de 0x71c23884630192 0x26e46880e5054a) (w 0x26c6c38e6312fd 0xa940e38d510606 0x39446881850c3a 0x209c4158d4708e2)) (q (w 0x37e00d836f111e 0x61430e809b1b0d 0xdbc70b8d4708e2 0x157a47bc0df0036) (w 0x111446485331cc6 0x71c04d830707fe 0x23440c2826b054a 0x13cc6a3847101ca))) (q (q (w 0xdbc06f88f71c2e 0x205206fc01b1286 0x210a464c83b0caa 0x1ec440a81550986) (w 0x232427c890502da 0xdbc447883b104e 0xffc22244c381be 0xb40dc84630a66)) (q (w 0xa940e387370212 0x394468826b0c3a 0x130c2798d4708e2 0x6c4a180df02da) (w 0xdbe1b787c881bf 0x24943d986030f99 0x9ac15143ff89e6 0x17fa261c0e508c7)))) (q (q (q (w 0x8f46b7818f060a 0x1f3426183cf0fa6 0x223c0aa83ff0f8e 0x6c1b780e501be) (w 0x6e3e285e502da 0x1f3206fc5eb0fa9 0x1144732436f8caa 0xffe27a87d70fb2)) (q (w 0x1f0a25ec6630979 0x93451044c38036 0x29622f2ca330a67 0x13d43ec869b05ce) (w 0x18fc62a8ac88c07 0x1f4c3a983150b36 0x1ec60c2876d07ba 0x223e0b68c0b0f4d))) (q (q (w 0x180e0aa86030f62 0x5543d8cb030fb1 0x1d4c18a8d489193 0x1db426983dd0fa6) (w 0x180c46484f9030a 0x8dc3a948f78986 0x1f1c1e787d3120b 0x130c30188c911ee)) (q (w 0x72c12044c38f9a 0xaf417181888c07 0xcb43ad86c90572 0x1e9c0b6876d07b6) (w 0x1ae41d384b10956 0x1f0c228889313ae 0x55427a87cb0fae 0x33d4261801b0f92)))))) (q (q (q (q (q (w 0x6c3e18155111e 0xdbe3e2836f0f9a 0x864261c1930549 0x232627b8d44911f) (w 0x339c3e948f786de 0x26641e78bad122b 0x1f2c3d384b10caa 0x13dc3e384f308e2)) (q (w 0x13042998d469333 0x1e9c6e282e51332 0x1f2c32a88f702da 0x6c0aa87cd0f86) (w 0x6e3e2836f09e6 0x18fa1b7c1a91631 0x2f5416c48f78b1a 0x278e5b781909333))) (q (q (w 0x278e4f18b470321 0x38f40c881e71691 0x18fc71989e2956f 0x290c5d68ab693c7) (w 0x2b4e1328766956f 0x52430e83b31659 0x31c17f8775029a 0x244c1d184908eeb)) (q (w 0x221d1c4ad1416 0x79416c4adf9ada 0x4740908ade9617 0x286406e89c0968f) (w 0xb5c18181910546 0x4aa4e0cb4f04d6 0x24fa5bec003000a 0x2f5608581030832)))) (q (q (q (w 0x31a601680e114f6 0x324e0c88d511b5d 0x28640c881ff1ac9 0x49c0044cb7969e) (w 0x80c0a44cc98252 0x2c2a101c30305b2 0x2bf44604b0b8606 0x2a1425f4d4985ae)) (q (w 0x278e5a289e2897f 0x2f526d2c2850321 0x38453d82a50032 0x37560e58bc097ab) (w 0x4c2708c1e50322 0x200270bc003000a 0x17ec30e4e3d8da6 0x30966128b2d006a))) (q (q (w 0xc4c61284e10c79 0x1bc0a54e5d8bf2 0x2cb4599833c9cc7 0x39ce02a83629cdf) (w 0x13d470b813106aa 0x180e30185b086ab 0xcf4064841b0299 0xc6430f861d16be)) (q (w 0x52a612cc25165a 0x40a267c4cf0192 0xa7c0854e83818e 0xcf472a83791466) (w 0x2cb430f861d0bee 0xc542708c4e9cab 0x18745af86d6989f 0x1b5e5968bad0c3e))))) (q (q (q (q (w 0x187c48081c711b1 0x31c189894896bf 0x2d7e5af81909d43 0xa9413a81c71b75) (w 0x1ac0a580fd0546 0x2d7c0c88a190012 0x714081406b89c2 0x30c06e8191054a)) (q (w 0x392c46c406b80d6 0x62c18a8c4f1caa 0x647414b5f831e 0x38450c82a50322) (w 0x1ac72e8ea08033 0x2d7c36b8019023e 0x3acc196411f89a6 0x25b44364e5d8caa))) (q (q (w 0xa5c4a8821a92db 0x3a0e1308d468437 0x2662750c64f1bbd 0x6a41aa499985be) (w 0x37470a4355981a 0x2ea41664eb18546 0x2ea6320866b0d2a 0xf942df898d091d)) (q (w 0x3ace329875a931b 0x3096036806f1849 0x187275ac5191b35 0x361c6a34ebf9b0e) (w 0x26e238809b0c3a 0x79c2ca83990af5 0x3b0e27984f7189e 0x74a763cd2d0f8d)))) (q (q (q (w 0x3b2615682a901b2 0x3b2e2a58b2b1661 0x2b4a53ec15f14f9 0x3b563e98ce7046e) (w 0x12942bf4edb879e 0x14b40e7850f05b2 0x1f3c0ce83450d2a 0x1d8c38d8edb03d2)) (q (w 0x1f4c76587ce9db7 0x1f4428f83cf1d6e 0x1f543e48ec71a5a 0x64401981029d6f) (w 0x9cc0f380c30166 0x4943ba82d705b2 0x1dd453e87a68eeb 0x3b1c32a8edb1d6e))) (q (q (w 0x3b1a3bac7c90f82 0x1dd462f4eb7879e 0x34b427c87c30fb2 0x3b7669684f89db7) (w 0x178c06c86d5064d 0x190444b8a250d86 0x6440de85e38562 0xb5c35b824d04ca)) (q (w 0x2f6c3ea87a7024a 0x1f5c158845113aa 0x1f243e187c10fb2 0x1ec03e8edb1dba) (w 0x39ea35bcec70caa 0x1f043ec8775180e 0x195427c87c90f86 0x1b5600d87bf1a5a)))))))))) (q (q (q (q (q (w 0xb646ef812518f9 0x3b743e187c10fae 0x190434b8217039e 0x1efc35b86d50caa) (w 0x39e43b646b78036 0x3b2236ac655180e 0x93414e829701b6 0x1aa434a81cf05aa)) (q (w 0xbac2a447758c82 0x160c4d483d90b5a 0x195444987550e5a 0x1dd40ce81951daa) (w 0x152630386550fa2 0x36403f865b0ce1 0xb54126829d01b6 0x1aa434a81cf008a))) (q (q (w 0x7a42a440458c82 0x406c8e9e8a93 0x1fc16b8673049a 0x27742478047021e) (w 0x1f3c2a487d507ca 0x254022800f033a 0x195445a86f90daa 0x122434d87d90f7e)) (q (w 0x1f42007c3b90f82 0x18940f487150ada 0x65419387cf05de 0x1c943ea8213033a) (w 0x2a844ea80450d86 0xac40b386410ec6 0x3c3eb83ff08a2 0x1f043ec84f90772)))) (q (q (q (w 0x1efc32a87c90f86 0x462007c6b70912 0x294000c0010cee 0x29f43a886f913e6) (w 0xe0c2578655116a 0xf9453782d8808f 0x152410b87d5039e 0x190436a86f90d2e)) (q (w 0x319c3e784af116a 0x1fe3df86550f82 0xb540ed824d0bc5 0x73c0cd81950fa2) (w 0x1f5410b821903d2 0x1f3c32089d50d2e 0x1f5c22882b118ce 0x19543e487c100fe))) (q (q (w 0x1f6400786b70f7e 0x1fe0ed8046801f 0x3b02007c00f0f85 0x49c719863f04e6) (w 0x38b40c841198932 0x17ac65c8cb5197e 0x1464b41279db2 0xb5c093851f04e6)) (q (w 0x3b1c6968ed90232 0x6743e781930f96 0x3a9c63e8dde824f 0x19543ba81270fae) (w 0x49e3e887cb0f92 0xac43d3815f1cb9 0x6563eb8ea708a2 0x3b6408c8b0f1d99))))) (w 0x1f243e58127032a 0x8cc7c11d8e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(6,103375480398456633684475911),(7,343041848581099029798294888080039045767226),(9,846849518089030855946956030024),(10,130868802688602808906743815),(12,6752283038085071184007),(13,1008911881325519001),(30,1049431082355728518),(34,31240651028480352947182511930573193231),(35,2535566148944674663268516030922758),(43,4726373434563167179472825352552619),(51,5903665248452677296264),(53,344407131703713068289683682030077200253081),(63,20771357892154774841495683327802564614),(66,8670811983992216232071),(71,113261375783055),(72,117659959230615),(77,623997043365044894657701716121),(81,846853145309220565352855535686),(84,65289816489413132611166344),(95,703177750965524787600633831443),(111,139104933027954),(118,1099011912359174291),(119,8929066404873044705419),(136,13651113095330943262770),(140,344401315986433021598286999992061158498351),(143,5132066190058988373586321666711705),(145,102814874558598),(150,119859250954395),(151,11693395909565141483131345892392579816201482813478),(158,9298239996914467348573),(162,995398333932773533),(174,123158255870139),(183,623989486767015551886101848151),(196,222104838832168),(203,31131758528153741401669642),(207,76473561110659443088392348),(213,623993417178057513059625566343),(223,1819518574713471015),(233,32340684347767820887670790),(244,16309379303),(249,73450914551752541345202310),(251,128655344099466),(257,6899861494274374975636),(269,6288294749742159057512644410130446),(291,131954281660560),(292,3837386691972967030798),(299,14352084835742194417670),(300,36272091640008663909163026),(301,34456525915544701164929030),(317,16711065689),(328,4611978784842451378218),(397,1135012671898730652),(398,138555109933185),(409,329414600977588978361450099861674657431584),(410,220457719136328),(421,76473708765686172778922184),(423,932356187030143111),(426,2453363758872692530814069226961669430271238284),(427,57730870747223),(432,569517707998579937309006938246),(433,8486434630093356777606),(439,1094501715594895529),(441,138553499058305),(452,32039633624114613744893962),(459,1062978719373934731),(465,576514084724908058),(478,13355929156954645413903),(497,34759974995184208725999622),(501,37782510941183410327478304),(503,626472923591311217632371515538),(508,53330676473881),(510,1058448728246075526),(511,9298276019663165644832),(539,119861331779735),(543,4722884455657577693222),(561,133603213631638),(562,119311441690777),(565,9187577560622870315189),(576,76473708761182573084483798),(591,66800641758581733673107611),(592,136904701575369),(606,29319882544340230889340957),(607,37782510950181813489213480),(608,9150404786065225777184),(609,12282150951),(611,123709890977992),(612,113643749955257344492765209),(614,139103053766856),(615,66196547657538609962229900),(616,810742500658257999),(627,1135030266232520860),(628,133605831188693),(629,1135028616763613340),(665,806214706070511642),(685,1085495617529675945),(688,1117025214578606280),(692,63145347830456800377835441619514777626),(702,9335174031210683580598),(707,63144820487807105951007829197584867388),(708,33853944816841031007174696),(709,7464827993182616002016167584342059),(715,1058458625931321514),(722,1135039612953886861),(737,5132051339918259620950751416254652),(739,9298140877039728304144),(745,1099002567986659442),(754,569507732847745908499433349146),(765,1121531011081502901),(767,76473708765689468830515373),(769,8892393598604857933968),(800,3539072),(811,213856219643910),(812,9187451394953929654332),(813,216055242899462),(814,213308745809960),(815,222652312666118),(816,224851335921670),(817,224853617901608),(818,3449143),(819,316949224232551298954036707360),(820,2810167),(821,3547451),(822,586822268859706417648434118706),(823,218256548134952),(826,3186971),(829,69289822821467210848786354778275029018),(830,3514653),(831,3547421),(833,3318049),(834,3350817),(835,3187043),(836,3187015),(837,15772237997),(838,846779546028261515),(839,3383599),(842,70371898638374),(843,3547439),(844,34456378341592113233592338),(845,138553095626845),(846,91282533493058972573622286),(847,3449175),(848,2332704912893443004169322554933270),(849,11843386224801097678908),(851,15906275496),(852,3547447),(853,3383611),(854,3416379),(856,32644945066126123295170586),(858,14020592919508079575100),(861,3383643),(863,9039913523944877555868),(865,3547457),(866,3318087),(867,195168951697480),(868,222656742391880),(869,1441220604597854264),(870,224306009833544),(871,1090000867430719627),(873,563003285842886688),(875,1139547608614011033),(876,139104932790485),(877,3481935),(878,3514703),(880,186372858675272),(882,95668719845418),(884,2596433184796295188168745448374294),(886,3514711),(888,4722780864068108902429),(889,16711876777),(892,3514715),(895,1544791853705740358),(899,9187577560622870315190),(900,3514721),(901,1824024375511933004),(903,65894353330339971014918343),(904,11585118278274758623261),(906,37783396502000237560561704),(907,3383655),(908,3449191),(909,3481959),(912,1103480874954039442),(913,3984978645767281827854),(914,3481963),(916,33853944816845430664527916),(917,1035923583082487945),(919,63143380721484705236679081946948542524),(920,3088753),(921,6490997537324055928353631408422944),(922,139104060407989),(923,134702188167317),(924,4722911480553876947000),(925,3416435),(926,3449203),(931,68723839295544),(932,9150593984535890436142),(934,316949224343182217754622492704),(935,7084252354570109820987),(936,4722848418613416312911),(937,139104932995244),(939,576529479028670524),(940,9003105606939157643476),(941,70373106745376),(942,70371898605582),(943,139101174210713),(944,3440768),(945,3473536),(946,38689869442725882091987023),(947,8633923006042299809964),(951,9150404794861318774800),(954,3813556033750780994673708349382694),(957,1008919575893254240),(964,9150287705671201398812),(968,1116998270905163831),(970,1117015867252736089),(977,134702456807590),(982,121510599164104),(984,138542827659296),(985,1135030266030686301),(989,9150566928848098377817),(1017,9150593984536427307062),(1056,16107815056),(1071,136355549028417),(1073,8929260079443331440723),(1074,9150620988537844391975),(1085,1117015866715603057),(1086,2941231),(1087,9150621011627119288416),(1088,576529476142497821),(1089,9150666047626010296409),(1090,842273747176202375),(1091,3449209),(1092,3088705),(1093,1094503917638443206),(1094,3481903),(1095,1360187702846545934),(1096,13872496542763753201752),(1097,3383424),(1098,136349643120727),(1099,576527280542253112),(1100,2891904),(1101,869283249037123681),(1102,16107307105),(1103,73753441096000287909757084),(1104,83571004678233),(1105,133605830836307),(1106,3088512),(1107,544999334170386520),(1108,9150666051479267770566),(1109,1058448728514674830),(1110,1360143716006092842),(1111,100617059246215),(1112,1094478076094898346),(1113,8855419025868775497821),(1114,3506304),(1115,129204092354606),(1116,12282380311),(1117,864770300876431424),(1118,1360145915297783822),(1119,1360189353725091854),(1120,1094477525801844870),(1121,11437526296992653131814),(1122,981878737481195666),(1123,1657391190910009385),(1124,15034146960),(1125,139104596893867),(1126,1914089222441615402),(1127,139104396075240),(1128,136904768675993),(1129,1139547611231568050),(1130,3121505),(1131,1121530463808848073),(1132,1089973376687440038),(1133,103914385932352),(1134,2892097),(1135,15033958529),(1136,15828256725347812728861),(1137,9298028310144358809756),(1138,139103322218696),(1139,139102986404013),(1140,139102986444973),(1141,1040432131183337622),(1142,1117027414004408500),(1143,136345952133207),(1144,136354474958935),(1145,3416445),(1146,136905573982361),(1147,1139543212648267964),(1148,9150593972441799458873),(1149,106114953109676),(1150,12953485487),(1151,213310893555784),(1152,139104933011672),(1153,1058466321573306507),(1154,139104932995217),(1155,106115422896301),(1156,1121529912374952103),(1157,103366643826827),(1158,3579082729848245288992),(1159,1062978718233223343),(1160,1094504467595583658),(1161,3416411),(1162,12080783472),(1163,136352327803005),(1164,16644055105),(1165,1139547611231748312),(1166,136352327802993),(1167,106115422855322),(1168,16644833409),(1169,136355549806721),(1170,136354475802753),(1171,65893393987040003142942866),(1172,15637840044),(1173,136904298733721),(1174,103916131229862),(1175,1044962120432017583),(1176,1040432130981970062),(1177,1134992872366907451),(1178,133047014580307),(1179,13208413754460270542886),(1180,128650578813027),(1181,133056611278947),(1182,8634085096041432768608),(1183,116560246309013),(1184,869297544702107818),(1185,102816619372691),(1186,3481969),(1187,8633918497494601515146),(1188,626464157735231702525732356240),(1189,127558516785254),(1190,129206173802669),(1191,309519165923766777377276010522),(1192,103366642786347),(1193,1080981567977562198),(1194,60150922525369571753476231),(1195,12080996520),(1196,15200693613227128848416),(1197,3431472739662302363654),(1198,1918659564040838266886),(1199,13872496542762679066649),(1200,138555109056627),(1201,54407565543407564495143048),(1202,977373487780929670),(1203,111830250545370408986271794),(1204,11437445227251558137903),(1205,83568722632727),(1206,9150639005139001606187),(1207,15772475506),(1208,14020088512500852293692),(1209,108202661326189092844003375),(1210,166037463359502),(1211,129207784136843),(1212,9298167922281287983191),(1213,129207784038539),(1214,11806492734451232464928),(1215,131955220938849),(1216,1139543212648317098),(1217,1139544862318485724),(1218,1103484724587069579),(1219,105561236906039),(1220,13651108582383788974135),(1221,111834973213594453799485490),(1222,7505348284329798124371714026913818),(1223,9335169527061367455956),(1224,1139544860908855477),(1225,11585073225236054728730),(1226,109411771653779054783848495),(1227,3416427),(1228,11142675678317376823310),(1229,4722848401019082522671),(1230,132506990731465),(1231,1080949682140356636),(1232,13873054995715153657912),(1233,1612416766616289350),(1234,9298248997517256466510),(1235,1139544860908855483),(1236,14020088508102268911676),(1237,576524531696025650),(1238,1080969473349509184),(1239,1080969475833266320),(1240,136904298930380),(1241,17833685210871661313736710),(1242,136355885326525),(1243,66801195268999683409158331),(1244,69955552220664109067963232467118645286),(1245,1080983767000760399),(1246,1094477526070509718),(1247,1094477526070542490),(1248,623996742166607659127002054809),(1249,12953428128),(1250,1139543212648243404),(1251,15771517030),(1252,977398780709625990),(1253,106390194929469984247906329),(1254,118209782145162),(1255,1094498968359362743),(1256,100617461874835),(1257,1080983222009995329),(1258,563016481593032760),(1259,576514084792107040),(1260,576511335945879578),(1261,73753441168057331587858579),(1262,563003285842837578),(1263,27506161805062804009533446),(1264,1099011915513651410),(1265,76473745560069287322239144),(1266,837769598330101899),(1267,9298280541963685781725),(1268,13356005721448725102666),(1269,106115489833113),(1270,123709622419609),(1271,1441218405574377497),(1272,134702725243050),(1273,12765709902292852490266),(1274,96218677321870),(1275,1099011914909311159),(1276,34760233285634986286137366),(1277,1080987069697081390),(1278,133604756594739),(1279,61057026490673648194666635),(1280,8966176068551893532811),(1281,1044958273214808153),(1282,1085494518957400233),(1283,4722888963654446407730),(1284,126455515504774),(1285,3408000),(1286,3121280),(1287,576509136654090262),(1288,4722830402015615115286),(1289,4722929486155286315037),(1290,8670987639222433071242),(1291,576529479565672540),(1292,100616656593031),(1293,132504104632492),(1294,106115422724249),(1295,837765199746654355),(1296,576493741612089370),(1297,576493191252230170),(1298,576491542320398358),(1299,436899747295928345),(1300,16174817460),(1301,123708011675801),(1302,1103452285839442012),(1303,1040430481714544807),(1304,623996742240588306150480822446),(1305,1035928531555958952),(1306,62476312257366017395436919340032163912),(1307,576527279736946744),(1308,13208413754460270772294),(1309,6936818041062713122950),(1310,1013430876934512793),(1311,14161469587),(1312,129207784259659),(1313,136904701575337),(1314,1121523315976364201),(1315,1121529913046130869),(1316,73450914556265487358607560),(1317,8560329705974331457736),(1318,1040455772629418119),(1319,134702725243034),(1320,129207784546474),(1321,1121530463808970968),(1322,1139547611231781084),(1323,76171514204273412018700455),(1324,616532829802469963206494748704),(1325,1121529911972389045),(1326,134156726853715),(1327,9298276039463033012434),(1328,1121528814004240556),(1329,123709622329532),(1330,13208954254035520340038),(1331,8707921672962785788108),(1332,626471413208890032881827225804),(1333,132504104632488),(1334,972895731105456151),(1336,4722780864068645773341),(1337,1139544861982859464),(1338,123154966519841),(1339,13873000952519625441368),(1340,136905372827879),(1341,12282380423),(1342,68725986828317),(1343,9335169526511208865992),(1344,133605831123122),(1345,9335151511563212128460),(1346,1842040971433844776),(1347,9150666051479267770439),(1348,9187573055923462873301),(1349,26297235985448724523532298),(1350,299615645535660739432410349608),(1351,9335146997516881813685),(1352,70373106712608),(1353,36574175471422335386845216),(1354,72846488039968136470396960),(1355,133602609111123),(1356,134156726722611),(1357,9187577554025263325362),(1358,1139540462862344379),(1359,12282380457),(1360,316950433453554844262793412673),(1361,576529479565541436),(1362,576496490458316832),(1363,7708172398800220013494626989596701),(1364,1666430276203339858),(1365,129207783759947),(1366,9298240006267967611082),(1367,76171292834334579537576138),(1368,225331384385924658206408327174),(1369,1666466560019808338),(1370,33853944816845430664527933),(1371,626472924181683594682367959222),(1372,8855306445777454497936),(1373,16711876725),(1374,1139543212648267957),(1375,3039579),(1376,544757697290793403921059741836),(1377,8707921672962987213006),(1378,12685050024),(1379,34457559077345613054541851),(1380,139103053611165),(1381,9335137998565105172637),(1382,9335169527061367455961),(1383,127558852821161),(1384,1139539913106628796),(1385,73450877464594764864536748),(1386,132506990485703),(1387,76171477315286115515269330),(1388,1094504467595583690),(1389,1139544311555875029),(1390,1139544311555596466),(1391,1094477526070345866),(1392,106115422748817),(1393,1085496717980950733),(1394,106115557032093),(1395,7564079388915934544008),(1396,14056995498251470438432),(1397,75264192123264151119437841),(1398,8670960626972128403595),(1399,127008761258150),(1400,1139516821147566234),(1401,73450951463264434129682638),(1402,9335147005764091478195),(1403,8929066404872709161106),(1404,1139543212648243401),(1405,846779546028187787),(1406,1058449279075721355),(1407,118207768879242),(1408,11806479223652350386217),(1409,68723839295520),(1410,9298276039463033012307),(1411,12953485457),(1412,12618036865563303231567),(1413,842268248611438731),(1414,76171182131347189529133243),(1415,1139539910891774106),(1416,1135039612953878729),(1417,9335169527061703000269),(1418,1103452285570842680),(1419,76473487400253688167121097),(1420,133603213631654),(1421,9334894773395344654475),(1422,8560329705972183711912),(1423,16712106073),(1424,9187577497391689596960),(1425,132506923630797),(1426,1085496717980852429),(1427,136903762043084),(1428,1121523315976511686),(1429,8560329705974532849870),(1430,136903761952921),(1431,977351494393888800),(1432,136905372786904),(1433,136905372664009),(1434,9298280542512233480372),(1435,1139539913106604205),(1436,1139541013624946888),(1437,96718788498638895130804256),(1438,1441220604597854240),(1439,139104932921525),(1440,1139539913106481325),(1441,1139544860908806325),(1442,1139547609687875765),(1443,1094477526070435995),(1444,8929070911221921120426),(1445,576524531696156754),(1446,114859759342597481028821024),(1447,842273747780214938),(1448,134706416558269),(1449,1121523315305250988),(1450,1139539913106366621),(1451,136905372663977),(1452,7969754636150751019153),(1453,139104932995265),(1454,129758144053347),(1455,5132066180085239640768242315927705),(1456,977398780709626007),(1457,1085496717980688557),(1458,136905506881717),(1459,139104597278893),(1460,1094478076094898330),(1461,1121529911972421813),(1462,1914087023150121030),(1463,1139541010403442861),(1464,76473745663681218024734920),(1465,8966153550553756844200),(1466,1139547611231813862),(1467,1058462474557808840),(1468,113809252556943),(1469,4722803382616873762841),(1470,119857237680263),(1471,139101174472872),(1472,8265136760399987286172),(1473,1139516821147631786),(1474,1139544860908855464),(1475,9187573052624927580329),(1476,13577925168706454691948),(1477,106115489833105),(1478,36272091640008665385730100),(1479,121510599155912),(1480,63140926257734053179022696360545189960),(1481,1121529913046376658),(1482,1094477525197996179),(1483,106115020095645),(1484,7969808679346547925128),(1485,1139543212782157992),(1486,1121523315976560841),(1487,626472622208523650349258932396),(1488,75260244393928839265746976),(1489,12618090910408166268950),(1490,12618090910408166268998),(1491,8965964399367460831366),(1492,6752084824168746795034),(1493,626471110866718633786099810516),(1494,139104932790453),(1495,1139547609687883957),(1496,1139544861915709645),(1497,1139544311153000629),(1498,576493741612023834),(1499,1085495068377907400),(1500,119853948723275),(1501,139104597016749),(1502,76171514204262965718818976),(1503,1135041812513890484),(1504,1135044011537268916),(1505,136904768463029),(1506,38690090862199362336251929),(1507,136355549880537),(1508,111611974123661),(1509,12765561280206010277917),(1510,114857140314786375599358012),(1511,74962367014719950362837190),(1512,1139545409590984885),(1513,1062978718233125003),(1514,824246703209259143),(1515,927841588461051958),(1516,1080987068085690422),(1517,563003285641371677),(1518,1116992773347090489),(1519,1058448728716075162),(1520,4612231007314720849945),(1521,1094503917571096746),(1522,114852675792881974466011165),(1523,9150404769024406110233),(1524,11806479223652350337056),(1525,13577380167729594327144),(1526,123709890822301),(1527,96718788228419618550841369),(1528,102816485294234),(1529,1139541013624004687),(1530,133605831155925),(1531,1058449279075868826),(1532,1094503917571219669),(1533,981904030141407378),(1534,8486322025257252274310),(1535,1139544860908757171),(1536,8633913992245169733770),(1537,9187564045425740357849),(1538,1044962122311000233),(1539,123158188392481),(1540,8670987648019868237962),(1541,576496490391011357),(1542,8117414157133615882380),(1543,16980345005),(1544,128106460790951),(1545,128107668996300),(1546,1121529913046163637),(1547,896342341883292443312474710090),(1548,106115557187752),(1549,103366643761299),(1550,16309346410),(1551,94905289007702009469853725),(1552,96218677100583),(1553,85768416796689),(1554,41875732662641355302268844483506479245),(1555,124258908258418),(1556,16107962512),(1557,238047421874190),(1558,98416425255046),(1559,8966135548799832473746),(1560,1080994218401956011),(1561,127005875363990),(1562,8523413684433464967302),(1563,8634085135073625366571),(1564,11806492703664504021009),(1565,1135039063399309484),(1566,1040450824827379878),(1567,76473745663672971553325268),(1568,111829918476942290041921591),(1569,11437499272096421175334),(1570,1139540460714762419),(1571,38688024574644483491512358),(1572,76171182131347188388020378),(1573,1008925627905581208),(1574,15975704559553589141546),(1575,139101979648157),(1576,109412029912708484048576559),(1577,108208048433055081740124230),(1578,136905372827849),(1579,1085496717980573866),(1580,1080987065535823951),(1581,131956429406352),(1582,79170139185167),(1583,113259361722383),(1584,1008911877231206464),(1585,106115020071065),(1586,576486593645559822),(1587,576517380843626510),(1588,6752228992690250981511),(1589,76170370280882236046180384),(1590,13825351777),(1591,1657456612858495080),(1592,9335169527061300076717),(1593,16107962447),(1594,16107962574),(1595,1135039056150757441),(1596,16107815009),(1597,827016490278240978391219650574),(1599,105563586043937),(1600,16106922063),(1601,1053963822531436699),(1602,837748702038319162),(1603,1657391190910009447),(1604,9298276039463032750258),(1605,9335169527061367193780),(1606,9664602191),(1607,842272098110234792),(1608,1008919579114733632),(1609,9334894775044209442970),(1610,102816283992218),(1611,8523413693231168536710),(1612,1094503917571063974),(1613,8486466149785069477952),(1614,127008760971335),(1615,76473487157030168680571050),(1616,995415378779332754),(1617,6862977020473640075402),(1618,1139539913509134509),(1619,1139539913509036205),(1620,1134992874514653275),(1621,1080983763846643791),(1622,1080983771161567322),(1623,8264979100320718872634),(1624,128651249983597),(1625,981863890114265167),(1627,6899906528621179904135),(1628,1139547611231781052),(1629,8486321992267675230262),(1630,106115422920864),(1631,9335151511563211866284),(1632,71032730812578761746538634),(1633,1058470170803527855),(1634,1080949682140209180),(1635,963849491604750415),(1636,120409073868934),(1637,995413179554291858),(1638,123709286932626),(1639,85770296369245),(1640,96217066512527),(1641,1843290),(1642,123703447494685),(1643,130304208887976),(1644,132503232176296),(1645,16174710959),(1646,1085496717980590253),(1647,1121530463741853863),(1648,134702725243019),(1649,13208386729564038815782),(1650,132503232151697),(1651,16174710929),(1652,134705611301043),(1653,111834567592453638510764082),(1654,1139547610761617589),(1655,136905574031573),(1656,12765628834750780792858),(1657,9664471119),(1658,13825605729),(1659,1139545412074275037),(1660,1139544860908757149),(1661,9298280542513910939817),(1662,16174620736),(1663,702631917124067388),(1664,9335174030110500815065),(1665,1139547609419317416),(1666,9187460452737296728210),(1667,1117024664621359272),(1668,13355929156955920621615),(1669,1094503917571219657),(1670,1134986279256858703),(1671,1135020365459718241),(1672,927827294809759772),(1673,13208337187767973437478),(1674,127008761045161),(1675,103916131229846),(1676,599232499111751435999570624679),(1677,9298194954321929101383),(1678,12282093703),(1679,9187577558970112794791),(1680,106113677533263),(1681,9187577558970112794774),(1682,9150666051479267508390),(1683,1116971880479072335),(1684,106113677393936),(1685,9003105606939359002838),(1686,1695834),(1687,8707921672960638042284),(1688,1089999768255258822),(1689,932341339932188806),(1690,1121523862846480534),(1691,9298240006267967209642),(1692,846824135148410040490903928854),(1693,13355924648408021327914),(1694,981870491076845706),(1695,1067447680156934282),(1696,846779546229465235),(1697,70729281732942006387622062),(1698,15034073232),(1699,118209782366361),(1700,73450914358082910672863366),(1701,623996742166819330510256767145),(1702,1090003065044598898),(1703,109414723493166649204105314),(1704,842273747646120104),(1705,1135041812513841332),(1706,8043694750228364476572),(1707,108203325485551235583762502),(1708,113643749955257346237980728),(1709,1089995916138832007),(1710,1094498966211616915),(1711,703177750375228977241928114187),(1712,810742501195522185),(1713,824254949345083530),(1714,6899906535768945041562),(1715,869297544702091409),(1716,102816619511955),(1717,109413689245831),(1718,133603213631623),(1719,842273747176325270),(1720,842273747176317063),(1721,15033032721),(1722,12987516704582974242848),(1723,1837530776011923528),(1724,103367622207080622914215958),(1725,8154424767462272884882),(1726,76472860120873839417770122),(1727,8634121186418619629703),(1728,139104932831445),(1729,75263934283242612441890950),(1730,9187491977930661314694),(1731,9298262511619103187123),(1732,824254950485901447),(1733,102816283992234),(1734,100617260589203),(1735,8670987630975357599883),(1736,118209782145048),(1737,1135039063265132714),(1738,118209782366355),(1739,127005875388591),(1740,1040434330542112918),(1741,69823804974949733793865862),(1742,8389369885),(1743,563016481593065532),(1744,601692661014597148005957599258),(1745,113256610586695),(1746,134702188298408),(1747,15503081578),(1748,9298280542513239851177),(1749,9187451396604002271292),(1750,11437499272096421175318),(1751,1139513522210095258),(1752,576504187979350030),(1753,100617059377302),(1754,846779546028318867),(1755,14429143118),(1756,8486430115490425069607),(1757,139104933011688),(1758,8486484121854260568154),(1759,1139544861982597307),(1760,75264524642109965081100456),(1761,8633913996085943459883),(1762,85768014356507),(1763,139101174407328),(1764,1035928531287474227),(1765,576517380843626538),(1766,28455182449),(1767,11437787536558037327910),(1768,1139544311555645621),(1769,166037731794982),(1770,1135044011536842921),(1771,4722636731286571761683),(1772,1135039063398908045),(1773,134702725259445),(1774,594269253716565678909459382412),(1775,576527277119430688),(1776,1099011913835569335),(1777,38690090808156715422810168),(1778,981902380739748023),(1779,114852565058373787259994145),(1780,98967791960209),(1781,12081029265),(1782,1058470171944239243),(1783,127005875183751),(1784,837770148085809267),(1785,222109000056931),(1786,1040455772629491847),(1787,846779546430816403),(1788,1117024664487215270),(1789,824257699600760999),(1790,842259452384067718),(1791,7627097173532180577970737516093496),(1792,139100906021032),(1793,846779546565230739),(1794,70729798237268071574225031),(1795,136905574195431),(1796,136905574064281),(1797,1062978718568915114),(1798,1085496716705767594),(1799,1121520017038639257),(1800,76171514204244271605047435),(1801,954875281457422473),(1802,8966135553199758000274),(1803,119859250946183),(1804,1396207697397170198),(1805,73446855664506345412321306),(1806,963849492678492239),(1807,1080981567977472079),(1808,869298644012302493),(1809,106114617417881),(1810,614085967227338116650052059168),(1811,1013430876128936089),(1812,136904768585881),(1813,1121528812057993369),(1815,1013430876934185105),(1816,1013430876934217881),(1817,1139547611231649980),(1818,4722884429816101527578),(1819,299615645535516606649866469382),(1820,114852675792886372848328764),(1821,15237573608169932406810),(1822,76169041687463665823301664),(1823,136905574113449),(1824,1139544860841803964),(1825,950361788171845811),(1826,76171514204273412018692263),(1827,13651108587333000773682),(1828,824242854582894726),(1829,1139547611231387805),(1830,9335174029561080225960),(1831,139104396075177),(1832,1612380482799722566),(1833,76473745650166568704188588),(1834,5132066185525405829031325292822681),(1835,8929061901823508865193),(1836,75264524651099022461124776),(1837,9298276025712023183453),(1838,626454483856473270054608633888),(1839,1134960438518939680),(1840,1135026959375073312),(1841,66498483964537087903039633),(1842,981853444753784864),(1843,1080987064529297504),(1844,6899906535768945041547),(1845,9187573052623585460403),(1846,134154512908402),(1847,1121528812595151001),(1848,9187577550176570228888),(1849,69520872489724779594604678),(1850,130304678666394),(1851,113813010628679),(1854,4722929496601251242044),(1855,1080992560543703119),(1856,932341341543014539),(1857,1094492919233421465),(1858,66497856824778177679360139),(1859,66497856896835771717288075),(1860,4722884447410435317786),(1861,8928800643011368902682),(1862,3793263729393298418116914259435607),(1863,9298262516566905512115),(1864,136905573892249),(1865,136903694819497),(1866,8707921672962383143112),(1867,9187537015030876299417),(1868,8929205986770719268914),(1869,1058458625931436205),(1870,932341341542989959),(1872,66524816007200),(1873,1121523314097201318),(1874,75264561477045816161656882),(1875,9335169514413695025309),(1876,103912439291936),(1877,846779546229424262),(1878,846779546565230738),(1879,71335294308865850207453340),(1880,73450582451812417874051225),(1881,62126769537056),(1882,601709892007956818701038461062),(1883,7584096346),(1884,1062978718568767627),(1885,12618469225971206258775),(1886,1139540460647669941),(1887,76171514087164425658622131),(1889,76473229028716674622398602),(1890,1139543211574255789),(1891,737358),(1893,9187564043226314358990),(1894,1139547606465912911),(1895,9335174027912148623513),(1896,42041886288399769737769730800484712601),(1897,136905372827817),(1899,1139543211641364653),(1903,1117024657037074511),(1904,626454484114835778426945077280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088326,get4 s2088326 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088326 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16542b98ed105a9 0x2eb2093ccb90afa 0x1efa0cacced1d9e 0x159c24641198232) (w 0xa5425485ad0b82 0x152c21889e30fa6 0x14dc19f853d0aa6 0x1f5428f83e50a76)) (q (w 0x31ba0edc1930fa2 0x2cb430c8a530a7a 0x32e471985810762 0x6743e781db0bd6) (w 0x1bb437c872d0e7a 0x22d444987610eea 0x3aec29c41db8fa2 0x1f3c55b8553088e))) (q (q (w 0x1a540c88193033a 0x1bb45a481cf03ce 0x49c0ca87d5116a 0x49e3e4848903b6) (w 0xd461e834d06f5 0x18543e78ac90a7a 0x1d2c0c9819d0c7a 0x225c44987750bae)) (q (w 0x14fc48a41db8562 0x9341328c47025e 0x16cc15886210caa 0x4be3e881e90f9e) (w 0x15cc44389a10c75 0x47410a8e150d26 0x4bc16a82d7039e 0x19540f487cf033a)))) (q (q (q (w 0x1f4415887c908a2 0x84e29c87ce825f 0x86a139c193033a 0xcfc29e8273008a) (w 0x1bb43a58ba50c2a 0x22d444986970d52 0x76c09787d50c82 0x57c0b38a750f4e)) (q (w 0x1f5c22882b11cba 0x1f2427c83b9024e 0x34aa022c4890caa 0x49e31d863d0ae6) (w 0x1efa097cc451915 0x1163e08119008a 0x12a42b58a5d0ea1 0x17ac65c8e330b02))) (q (q (w 0x164c74841198706 0x20320edc5eb1972 0x1143e1421b879e 0x3844004400f801e) (w 0x1a540c982a501c2 0x1e9c74682d9039e 0x3ab4135825d14fa 0x250c32a87c90fb2)) (q (w 0x1f545a389c0808b 0x19543e58aa112c2 0x1f243eb84510fb2 0x24ec64b87ce84e7) (w 0x17640c985bd196e 0x73c3ea851f0d2a 0xb5c16c824d04d6 0x1cf413984f5024a))))) (q (q (q (q (w 0x2f6c3d386550ec2 0x1f2402287d708a2 0x28646a845498fb2 0xb6413481e70012) (w 0x2bf4139812505ae 0x11445ed87a70a92 0x1143e487d90fae 0x18ec1d8863c808b)) (q (w 0xf9459685bf0bae 0x1f5412687cb1d4a 0x15264a18ead04d6 0x3b1c6408ec50ea5) (w 0x1d8439e85490912 0x1e9a2b3c7c90caa 0x12a44eb815f168e 0xb5c3b38b6f0c7e))) (q (q (w 0xa8a2bec65504d6 0x18964c685e3849a 0xa94338c1930d29 0x189408782d9039e) (w 0x1be43768ba301a2 0x18963b0873d116a 0xae415e82ed0979 0x3b843ad89d70796)) (q (w 0x1f2c75387a702be 0x15f43ea86251d8e 0x19542b387d708a2 0x1cf42a442ed8f92) (w 0x240c00444bd8ec2 0x12f427a83ef17aa 0x39221f7c7c91286 0x7c415184bd81c2)))) (q (q (q (w 0x159e458826b0a93 0x3ada2becebd1915 0x15f42c687d30c4a 0x1f5c22885670faa) (w 0x19543e482ed07de 0x6cc0044045808a 0x6c02287be85db 0x1fc03e8218808b)) (q (w 0x195432086950d2e 0x1896021821687df 0x3e00780450f85 0x1fc023862513e5) (w 0x19040cd86f90d2e 0xe0c32a83ef116a 0x1f2c27b87c70fb2 0x255a022c7c109e6))) (q (q (w 0x1a540ce87cf1486 0x4645d68b49039e 0x1d8c39287c108e2 0x1f2c3e884f70f8e) (w 0x2c5431e404789e6 0x203fc4a909fa 0x2944cc807b00fa 0x1fc3a88491021e)) (q (w 0xac46ef832702be 0x1b0c34b80470fae 0x195445a86410df2 0x1f441c187c10f86) (w 0x13dc3e384f30f96 0x2d72022c7d1008a 0x67434a8529039e 0x3202023c7630e36)))))) (q (q (q (q (q (w 0x160402387cf0a96 0x187429e85d7142e 0x13cc3ec869b11a2 0x46623884f70f8e) (w 0x189614b819d0f9d 0x1a5208cc1190f81 0x190435488c312a2 0x1f5428089d48ce7)) (q (w 0x19cc0ce87cf03d2 0x4643eb82b11bbe 0x4663ec87c10caa 0x2d243e781cf1b95) (w 0x11c40ed8195156e 0xf8c24741958f82 0x28400041db8922 0x2664126807b144a))) (q (q (w 0xf2c0ed810f05ae 0xc9c3e781e90faa 0x57c03f819b033a 0x19cc37c86c30d2e) (w 0x195445a86411bbe 0x6543eb82b10f86 0x19543e080450232 0x1f1c27987cb0f86)) (q (w 0x130c1f7400189ee 0x13dc3e387cb01ca 0x351a022c7d909e6 0x26c30e81070e6e) (w 0x64203fc0e508e2 0x1cdc0e28e55189e 0x41c6a3810b054a 0x3942388bad0c3a)))) (q (q (q (w 0x26f40e786708137 0x28140c840a19162 0x1f4c49d85ff0f9e 0xa8c1e7856b04ba) (w 0x28428f857d0b02 0x1f4432a87630e4a 0x1f441c180450136 0x1f1c27987cb0f86)) (q (w 0x76a022c0e509ee 0x73c03e82d9021e 0xa940c986950432 0x2a8437c869708be) (w 0x25843eb88b50c82 0x195434d87d900fe 0x1f5407284f70f8e 0x28627987cb0ace))) (q (q (w 0x28404d8bf30af9 0x1f1c00080450ace 0x1efc00784f70f86 0x67468940018036) (w 0xac42288614801f 0x268c30f40458caa 0x2866f087d48137 0x224c75987551bcd)) (q (w 0x11c3e741198caa 0x64430d85530a7a 0x18bc18182ff0b02 0x29f42eb87550f4e) (w 0x1f2c34d8e7d1126 0x1f6408c87d10caa 0x122475b404785be 0x14fc4e34047808e))))) (q (q (q (q (w 0xac42288de313aa 0x11c3eb41958caa 0x1f4c08c87d1032a 0x11e3ec82df0f7e) (w 0x29d43d382ff19cd 0xb7c32a875b14fa 0x6420cdc7d9032b 0x66c02341db96ae)) (q (w 0x2962023c7c90f82 0x19543d38ccf02be 0x6421f1c7d90337 0x117e18183ef85fe) (w 0x11e00080470f85 0xb7c261c65519fd 0x86c4024501860e 0x15f61a288088acf))) (q (q (w 0x11c00085010f85 0x39f42eb88f4808f 0xb7c27987cb0fb2 0xac419346718caa) (w 0x190436186710fae 0x19c63e082df0caa 0xb7c33883070985 0x11e00080470f86)) (q (w 0x1f6416f83030335 0x130e6408ec68337 0x11dc0e18d870541 0x19c62ac8b570c36) (w 0x224c75c87550d69 0x122425787d109f2 0x19c43e984c30232 0x1f6416f865508be)))) (q (q (q (w 0x40cd88850012 0x2c7a338c0471286 0x1e9c1908bdb1bb6 0x11c0cd87d90ce2) (w 0x934336419b8002 0xb741cb850f12c2 0x28040f88d370faa 0x1f4c08c82730fa2)) (q (w 0x11445ed87a70caa 0x6543ec87c90fae 0x28644a18e8d0012 0x2f6c3d3830308be) (w 0x11443ec82df0caa 0x40cd87c90fae 0x1f0c0008501008e 0x65623187d48233))) (q (q (w 0x1f6434d87d71b3e 0x13cc07282df00fe 0x714597810a80ff 0x35bc0af84b1054a) (w 0x1fc18383050f4e 0x13cc07287c30f96 0x400d86550232 0xd5c2174001808e)) (q (w 0x195c06d80110a56 0x75c15682a90cba 0x1bb463386950e8e 0x375c3b1871b116a) (w 0x4632a82e7033a 0x170405283e50235 0x1f5428982531c6a 0x197439786870cea))))))) (q (q (q (q (q (q (w 0xab415487cf0fa2 0x440e781d703b2 0xb9c3e082910e8e 0x1d8439e88930eaa) (w 0x1f0414881d10caa 0x1f24008c7d90266 0x1f5c1588746808f 0x1f643e0804700ff)) (q (w 0x57c5d084c0808f 0xb9c0238ccf0f4e 0x130a023c6550fb2 0x3a6473781198912) (w 0x1f542eb85f704a6 0x46e5968e4b0c3a 0x66e3e08655189e 0x1cf41e78c411d8d))) (q (q (w 0x138431e87610bae 0x1954725811b0faa 0x1f040cd87530fa6 0x66e0af8c0a8237) (w 0x46e32a811b0f4e 0x195444b85d71775 0x1b341f0801284e7 0x151432e86630d12)) (q (w 0xb8c17082918a7e 0xc9c02283d907aa 0x224c37686c30e96 0x195476388b50c82) (w 0xaa61e782b108a2 0x143c2918b1d0f9d 0x1f440ec8d090d2a 0x18ec29e85810b1a)))) (q (q (q (w 0x1c942eb823d008a 0x224c3b188970e96 0x11443e082b10caa 0x397453a82a90fa6) (w 0x1f2422887c10562 0x1efc023811b0fae 0x34ea023c0010f92 0x57c3d7411b83b2)) (q (w 0x94c1f285c08553 0xc862eb8c40855b 0x1f420cdc6550335 0xd5e0e781d91c16) (w 0x18742c08b2d189a 0x39f43aa85d70c5e 0x1a6c320889305ce 0x195427a8d2d0fb2))) (q (q (w 0x187474b857a8a03 0x18b431785d70b02 0x18ac5968aba8a8b 0x53a336c5810b1e) (w 0x19b42bd84a5184a 0xf3c3e985450952 0x29d40e781d90fa2 0xf8c1608b03189a)) (q (w 0x224c3aa864105ce 0x6c3df80010fb2 0x14043e384f90caa 0xf8e3df8001008e) (w 0xea436483d90b11 0x1a6c73e862f0bc2 0x1d543ec84f51a5a 0x16221d4c1891126))))) (q (q (q (q (w 0x13fc2a2c62f078e 0x7441d487c7079e 0xae415e8c4d03b2 0x1d5432087471606) (w 0x19543ec82e71126 0x1efc1f183a98fae 0x23621f1c0470002 0xed40c8806b06aa)) (q (w 0x138431e863f0bf2 0x392c36b84f9066e 0x1e9a035cb5f023e 0xb0403583558336) (w 0xf54148861480d7 0x11444eb832507b2 0x224c3a588b50dda 0x231c54642918caa))) (q (q (w 0x18fc2eb85810c1e 0x12a425684ab0c7a 0x1d2c39684510522 0x19a148c6551126) (w 0x640048b79006a 0x31c146825f1592 0x225c2eb8ce70c7a 0x275c53a832504e6)) (q (w 0x19e0cd87a70caa 0x7642b7848b1751 0x18fc2c0858d0fa2 0xa443e980670952) (w 0x1c9422883b91a5a 0xb8417186550ec6 0x7641de88be80cf 0x18fc2c0858d0fa2)))) (q (q (q (w 0x13e41e784d30fa6 0x1f5c16080670f8e 0x1c94320869700d6 0x66c3d386550ec6) (w 0x4c0f4893480cf 0x162c29f85430f9e 0x28ca12fc7d108a2 0x18ec565823d19d2)) (q (w 0x97c3e9858d1302 0x73c31083b91a5a 0x23dc3e942738fa2 0x1f1c27c83cf09a6) (w 0x19bc344872704e6 0x7640e887d10cba 0x29d415c82bd189a 0x1e9c033875b064e))) (q (q (w 0x1bb403587d70336 0x1cb432086c3116a 0x6c3df86551126 0xf8c02380010f92) (w 0x19e0e2872a808f 0xb043e480110635 0x463ec87c100fe 0xe4461284cf1cdd)) (q (w 0x1f4c336857b094a 0x73c0ec87d1079e 0xb043ad8c4d14ea 0x1efc44987550c82) (w 0x195400087d90036 0xea428087c709f2 0xc6c16f87bf0022 0x4602380010582)))))) (q (q (q (q (q (w 0x1ae43784af1091 0x36ec30d83210fa9 0x6443e08ec70396 0x1f4c1e783150626) (w 0x1cf43d383150ea6 0x11c32a87610336 0x1fe00880010f92 0x1b5c27c859306ad)) (q (w 0x76418a811f0fa2 0x19040cd8c4d0f4e 0x1fc16f82c10caa 0x1efc00080470022) (w 0x1b0c193407f8036 0xac432a811f8c82 0x24520e2c7d70f82 0x97e3108ec704be))) (q (q (w 0x12041cb8e4916b1 0x13e41e787d30b1a 0x1b14393825f0772 0x6443e881890cde) (w 0x73c0ec81d10032 0x29d462683150626 0x1d6c15c82bd0f4e 0x7143eb83270336)) (q (w 0x1b0c45a86ed05be 0x1954449872d0c82 0x1f2400d87bf00fe 0x4600880470002) (w 0x662bc82011a5d 0x6e2e58e430b99 0x1342023ca191d69 0x1e9c53a83150626)))) (q (q (q (w 0x1f1c16f819b0eb6 0x183a03fc65509ee 0x32e41f687d708b6 0x24ec28885230dc6) (w 0x2bbc05287cf0cc2 0x12a456487510922 0x18ec31f850f0bae 0x1f42c085710326)) (q (w 0x26541c1869500f6 0xb043e881d9117e 0x190434b88b50df2 0x1d8c39288930e96) (w 0x339c2f98b1680f7 0x18ec31f8cf51592 0x1e9c03d8c810b1a 0x1f2c211807f0336))) (q (q (w 0x13dc3e3865509e6 0x93428785d280f7 0x266c2b883df0b6a 0x1c940ec83830ea2) (w 0x313203fc5d70ec6 0x161c2a287c103a2 0x1f5c1e582b1057a 0x1fc3a3827d11ea)) (q (w 0x1a6c1738e7d0bae 0x1b0c3aa807b0fb2 0x1f1c3e586411126 0x195400884f709e6) (w 0x381a000c0010f7e 0x45c32f40118bde 0x1fe57a82d480f7 0x15c42b581cf0b02))))) (q (q (q (q (w 0x1f32052c50f0a3e 0x45403d40018002 0xcf42c98e9480f7 0x18741d28a2c838b) (w 0x113c224804b0712 0x2e8c4ee848f088e 0x22d437c86ed07ca 0x43e2404b895e)) (q (w 0x97e2f7861a8003 0x18fa139c1931939 0x318440f427d892e 0xae621184f88523) (w 0x338a170c1cb12ad 0x19443e942e3833a 0xc8618785fe8637 0x1f341abc6470fb1))) (q (q (w 0x1f0c25886f08723 0x13cc65943978f4e 0x72c56743a5998e 0x63c1858cbe8753) (w 0xf8e34b8218877b 0xfb614082890b99 0x12062208433020d 0x33d2245c8bf0fa1)) (q (w 0x21d224bc001047e 0x31e2252c6510c8e 0x7644344497892e 0x125c3e644cf901a) (w 0x17cc547863c892f 0x6340c7824489a3 0x148e611876c8a03 0x18bc4008e3510ed)))) (q (q (q (w 0x73c1be857b0b02 0x1be46e28bb50922 0x15164498755116a 0x29aa2c4c3d30f0d) (w 0x1c443e1458b997a 0x29ec66482d68b6b 0xa2459083fe8b9b 0x148c3ec831f0c8e)) (q (w 0x2dfc3e48ae50f66 0x81c24b84f709ea 0x174e3e68001047e 0x1f0c3d38dc5129d) (w 0x17fe3ec8d2d0fa2 0x2dfc57287b30fa6 0x43df85d309ea 0x31443db45d3892e))) (q (q (w 0x1f4465787d50962 0x17cc28f87cb163a 0x18fc31e85810b5e 0x11444eb84a90322) (w 0x1efc3b187250fae 0x148c27a84f70f92 0x8fc11a875f1242 0x125c0008b5b0ba6)) (q (w 0x318c53546158f9a 0x371433d8a0a8cdb 0x1f0c0c887a70fb2 0x8d41ab85231a5a) (w 0x19b4337c7b3047e 0x430a87cd09ea 0xcc230ac5d3092e 0x4338c7d31136)))))))) (q (q (q (q (q (q (q (w 0x1f3430a85d30ce7 0xe3402b8e0c8ba7 0x318c2f984e50a3a 0x233c11a8d2f0322) (w 0x2dfc31f863b0836 0x388202bc4f50b1a 0x357c1c4461598c6 0x1db41eb83db0892)) (q (w 0x275c69687a7072e 0x22d433e83b90a46 0x18543d983570aca 0x8fc16f84f70f92) (w 0x125c2e9805709ea 0x21c4c7cd0002 0x13d433743978cda 0x125c00085d300ae))) (q (q (w 0x15e3e683970712 0x21c4cb7f0001 0xe3435f43978ebe 0x82c345863f0c76) (w 0x13d41988179048a 0x174c02b8389072e 0x22721c4c001092e 0x318c3e681910466)) (q (w 0x15121cbc0570002 0x1f0c3ec8dc51c36 0x15c2e984a51a5a 0x13d41c483970f66) (w 0xe263e682df092e 0x15c1c486710f99 0x8fc29140578002 0x1f5c258845113ae)))) (q (q (q (w 0xe265ad8d2d0f4e 0x402b8497143a 0x1f240008b5b1242 0xe5e3e6849709ee) (w 0x402b82fd0ce5 0x17cc65f4397872e 0xe5c3e643d7831e 0xf6e65e8a28872f)) (q (w 0x402b839702de 0x5be24b84f70f92 0xcc40bc897912a5 0x125c27b805702ba) (w 0x15e0b78001072e 0x5be65e8ac50661 0x227202bc0570f99 0x12c43d343978472))) (q (q (w 0x8ec44e45459a5a 0x402b85d38472 0x1d7c1c440578f9a 0x2d6c4908001092e) (w 0x125c27b87c90002 0xb5c485812a8713 0xe245bf86708c2b 0xe2400083970002)) (q (w 0x2b9419843898f9a 0x27aa1cbc1550a46 0x152c2f2466d95ca 0x1e9c6e282e915d6) (w 0x162e4bc858a8bcb 0xffe27b83ff0f91 0xe5c2c587c30bca 0x13dc3e4823f0eda))))) (q (q (q (q (w 0x19b41c487d91a5a 0xe5e24b800100ae 0x1f546cf804b0fad 0x6e468b81e901a2) (w 0x6442ff892d0aca 0x2f5411982df02ba 0xee40aa85230662 0x13dc3e484f50d36)) (q (w 0x19b41c487d91a5a 0xe5c3e9800100ae 0x111c199404b892e 0x6e430e852103d2) (w 0x8cc18f892d0512 0x19b40bc8c690662 0xee42ff889d0aca 0x13dc3e484f50d36))) (q (q (w 0xcce3e9866d1a5a 0xffc199897902dd 0x13dc3e483970096 0xe240008057092e) (w 0xe241ab80010ba6 0x207a000c7bf0f9a 0x1e2a025c79f02ca 0x1344514405782ca)) (q (w 0x13dc1888b8b113a 0x175c55482a282cb 0x1cec216863d01a2 0x275c50586ed0952) (w 0x5943ea83e5116a 0x1f2c3e4878b08a6 0x13d427d82110002 0xcc20b2c31109ee)))) (q (q (q (w 0xc440b2816f82aa 0x154c6dd88d882cb 0x34f415143338352 0x359c1c4c2d71216) (w 0x2dea1cbc3310302 0x43e4878b0a8a 0x13ec0b284f70422 0x1e2c0ac87a6892f)) (q (w 0x40b2849709a3 0x6020b2c4fb0422 0x1f1224bc331047e 0x359c2e6416582ca) (w 0x162e1a288608a8b 0x17363c984611069 0x1f4a2f2c883079e 0x125c19885ff9a42))) (q (q (w 0x31e2336c4fb0002 0x1f1c336830b1452 0x1184407466d8422 0x1e1423087688cdf) (w 0x19c628185cd07a2 0xc44198817319e5 0x5943e287c70cda 0x108c1ff84f882cb)) (q (w 0x1e9423088788cdb 0x19be337878e8ce7 0x10240e887290c5d 0x1d541b583cf0706) (w 0x1bc41d18e7d176a 0x19bc6e282e91126 0x1e2433984f70b9a 0x1ecc10880010f2a)))))) (q (q (q (q (q (w 0x209a337c48909f6 0x13cc3dd46759b6e 0x1f6233bc4fb0f2a 0x343a33ec503199e) (w 0x140c257884309ee 0x122427d866d1132 0x226425786708cdb 0x19b43ca867309ee)) (q (w 0x19b627d82110002 0x1f643c584531cc9 0x467a84f70f92 0x1a4e24484fb0422) (w 0x1ad628184af1a1d 0x187c11a8da51cb1 0x1ad4223897f0c3a 0xe961d286748d6f))) (q (q (w 0x34b4198817319e9 0xcc40aa81730d26 0x1ecc4e588388ceb 0x31e427a84f70f2e) (w 0x226427d82110002 0x1f24229878a8d27 0x140c63c84f70d7f 0x32a427d82110002)) (q (w 0x1e9c33d81908d8b 0x32a43e18dc50fb2 0x8cc34986c50e06 0x55433a84970302) (w 0x13ec10880010662 0x187c33686768ceb 0x13ec1088001088e 0x171c1ee813c8cdb)))) (q (q (q (w 0x4f6281897f09ea 0x72c336867b9132 0xcc40aa82390476 0x2d3c0c8466d8cea) (w 0xe9421184f9024a 0xe9233ac23509f6 0x91448f81250572 0x84400081810cea)) (q (w 0x15141cb42b989f6 0x84400082b902e6 0xae6198866d09f6 0x1adc33884af0ce5) (w 0x13ec10880010d6a 0xe5e0b98396874b 0x415c8489074a 0xcc433684fb0422))) (q (q (w 0x2d3c08e8eac8573 0xe9611a81911aa2 0x15163d284531085 0x18742eb8e990f91) (w 0x111c3ca824d04d6 0xe94122813d120e 0x13d427b83310302 0x844000866d0572)) (q (w 0xae427a839709f6 0x13ec10880010662 0x1f5a09ec8990cda 0x1e5433d42b997c2) (w 0x2c645e0897f09ee 0x8e411d81c30396 0x844000813d031a 0x4f60b7866d09f6))))) (q (q (q (q (w 0x169c2538d2f0735 0xcec20680070162 0x120c27c80eb1ce2 0x14c470385510876) (w 0x28cc53d861d0c36 0xa04144892d0546 0x81c09e416f831e 0x844000816f0322)) (q (w 0x19f20b7c13d09f6 0x13ec10880010cee 0x32a43378502872f 0xc241cbc899072e) (w 0xc341cb439b827a 0x4f40b7839b0322 0x13ec3d98b2082df 0xa243d98e2509ea))) (q (q (w 0x13ec10880010612 0x5bc27a84f7027a 0x435f85028613 0x9621cbc4fb0422) (w 0x2f2c38880bf080a 0x1f0c3d3862d154e 0x1aec47987d90f16 0x1c04381867f0cd6)) (q (w 0x1ecc69683970e1a 0xa3c3038191061a 0xb7c27d82110002 0x5bc27a84f7027a) (w 0x30640b783ff0612 0x2b94268416f827a 0x13ec108800102de 0x2f0209ec5d3027a)))) (q (q (q (w 0x6340e181cb1632 0x13ec2f2850282df 0x1e2a184c89904b3 0x1eba0b1c76d02c6) (w 0x1ee2186c79302b2 0xc341e7879f02b2 0xc3649688d882b3 0x4f60b2813d0f89)) (q (w 0x5240a7841d0199 0xe5e1ee85c682cb 0x120a1cdc3111715 0x36ec4808bf50aba) (w 0x221c2058a34874b 0x14fc45383d9074e 0xc82202c9d70ec2 0x744de4321831e))) (q (q (w 0x20440ec886e894f 0x174e12e8d428b8f 0x157c19c83751669 0x1796519825d1782) (w 0x32fa336c18d19f5 0x10dc2e5466f9776 0x9d2338c5eb1202 0x70c6a84675850a)) (q (w 0x64233bc2a3054a 0xc8c09e467b84c2 0x9421e89c88cfb 0x1a4e1058244887b) (w 0x28ca35ac0dd13a1 0x346446c46b78502 0x160c50b46c59466 0x187c07f86768dab))))))) (q (q (q (q (q (q (w 0x275a07fc2fd0662 0xeac641415982b2 0xf60e6803c8daf 0x37620e6c20f1a7d) (w 0x48458546e3841e 0xc865ad83208de3 0x36a2381c0b31a81 0x194c1964711831a)) (q (w 0x1ca62ac8e588e4f 0x19b2395c6f11d85 0x1354534466d96b6 0x1cde13789da8e5f) (w 0x39f2333c6530ccd 0x127c16c47698c8e 0x1dd60c68d4a893f 0x161a052c5650149))) (q (q (w 0x191c71c45878ca6 0x1cbe2f8872e8f13 0x1daa199c18d0665 0x22cc1ee87790962) (w 0x1ebe0ff81f48ed7 0x1f3a3dbc58310a9 0x300c59847bb9b46 0xbdc0b781909107)) (q (w 0x6346ea416f840e 0xa24394861a910b 0x44c4a748998502 0x22ce1068d369137) (w 0x1cc664387311121 0x349245fc2690011 0x8bc3df48c3835e 0x23d61e9877c918f)))) (q (q (q (w 0x162247bc17f0f0d 0x2f2a481c85d02fe 0x1aac35d82c91532 0x253e0c68e56926b) (w 0x1e9c3e584b91135 0x226e3e987c30fa2 0x28ca4a8c2330321 0x5fc4204953953e)) (q (w 0x18fc2c0873092f3 0x22543e4498d8bae 0x266e49d85269333 0x6424d0cdc50f95) (w 0x371c47e49c19b8e 0x272e17e8330938f 0x28ea4e8c2691b29 0x1f124edc0eb0162))) (q (q (w 0x2ba43c449dd80ae 0xc146494789895e 0x12c437449e385b2 0x28060d18b1893d7) (w 0x22c418083050322 0x7946494a2d83d6 0xafc3c549e393c6 0x7bc6f64a359526)) (q (w 0x29661f885ce9477 0x205a0a4c16d0291 0x25940814a5d87ca 0xd404e4965820e) (w 0x29be1f28e4694d3 0x29f63e387510fa1 0x132253fca7f0679 0x1b240df4a8d857e))))) (q (q (q (q (w 0x224c35c8732837f 0x2a3e1428bfe8e67 0x3572549cc9b1025 0x33c43e34a9f816e) (w 0x1f2c34d8aa18fa2 0x2ade27484e29553 0x2932451c24d1145 0x263431e4a4d8366)) (q (w 0x2b160d68e04931b 0x54251aca350fa5 0x226c3ec4acb824a 0xcdc2c98a729137) (w 0x2b960f582dc94e7 0x175252cc5f114b1 0x1f22574c26d07ee 0x2f5c3fe4aeb92d6))) (q (q (w 0x1df41e9886095eb 0x2c5610480729617 0x2b3a58fc2f11351 0x1742567cdc10a96) (w 0x2ff22e8c40f0836 0x1e443f74b2183d6 0x192c3218874965f 0x190c3228872966b)) (q (w 0x2d3e64687d2968f 0x1f325acca7d0f95 0x2cf43e2416382c6 0x33c416289a896bb) (w 0x1c9437c87550ade 0x19146e688b51126 0x12a162c3830b06 0xf3c4034b5f879e)))) (q (q (q (w 0x14ce2998da096f3 0x2dee19b833909c5 0x32425bfc5ef14a5 0x2e2e2778c071606) (w 0x1f125d0c19d18c9 0x8c40004ba99606 0x2f563e689dd1777 0x2e2e2778ba91716)) (q (w 0x2bcc28c83b1156d 0xf2c5a68b8c956f 0x1b0c4798409078e 0x190450587690da6) (w 0x2e365ea8c06969b 0x146c5ac84e91609 0x2ea65b28a28960b 0xf445eac23f0ed9))) (q (q (w 0x2f6e1d8856097af 0x13bc3e68bd71715 0x106c30e4b8b8f8e 0x1a2a5f0c4e317af) (w 0x2e5c0c84bf38756 0x308e27787cc97ff 0x309600280b306c1 0x14ca5c5cb8b0fb1)) (q (w 0x216a299c2e90226 0xf3c4224c3d9dbe 0x311e2778c74988b 0xf342c34b8b9716) (w 0x190450586c311e6 0x1914324881e8b0f 0x314665887d2989b 0x2172630c17318b5)))))) (q (q (q (q (q (w 0x2cd443c4c65879e 0x1ede3db8856966b 0x27a24cac5831329 0x33c43e849e98706) (w 0x1f2c50589131b8a 0x217c40f4c698f8e 0x289c3c9485f923a 0x1ee41e787b4923b)) (q (w 0x282c4898cf10226 0x31fe63f87cc98fb 0x2a824acc2e512b1 0x37145058c839226) (w 0x324627789250952 0x1f5c75082610f81 0x7240c885cf0f8a 0x26741bd859b0c62))) (q (q (w 0xf7c56483510a9a 0x2e2c1e78b590fa6 0x24943e687c71922 0x1db24cec4a909de) (w 0x326e0c88c93846e 0x18c42f985b10396 0x2d643e983df0b96 0x267428d83cf07a2)) (q (w 0x2e2c25487c70f9a 0xf5a4cec4ef124a 0x88c11481910626 0x27740008c7f0462) (w 0x2e2c2778c070f9a 0x13924cec7cb133a 0x2bcc28c83b115b6 0x2e0619b8b8095b7)))) (q (q (q (w 0x2e0464ec58d0ac1 0x13ec56d8c7909f6 0x170c2224caf9716 0x118416f87c11b22) (w 0x1f5c4eb875b1d42 0x2b5427d89250f8a 0x6422e1cc790b1a 0x12a42e14cb18be6)) (q (w 0x32bc27084df067a 0x137e5c5899d1846 0x31e22e1ca710f69 0x2774000899d8462) (w 0x137c2778c071846 0x194432a881e89bf 0x32ce4ee87cc94e3 0x137e5c5890109bd))) (q (q (w 0x248c3e38c7d0fa1 0x1f4a65ac7cb18fb 0x215265bc7d70c96 0x1efc0ec896d0c9a) (w 0x28e43e74cbf8582 0x33263258d26998f 0x13bc254892118d1 0x31a456d8c9c98d3)) (q (w 0x31a62778b811716 0x31a465a8caf0f99 0x137a64ec4ef0952 0x18c42e74cb5845e) (w 0x8c11d81b4999f 0x15341a884450a72 0x2cc56a8444836b 0x172c61785d50c62))))) (q (q (q (q (w 0x2ce56481b50a36 0x32d405983df14f9 0x327426f8b8b0952 0x1f2c27789210582) (w 0x6d663083308167 0x327427780b30622 0x32c2059cb8b09be 0x163431d823b046a)) (q (w 0x2cc5c58311188e 0xb22059c4df193a 0x4f43e64a7d9b8a 0x4f256ac7bf027b) (w 0x1efc277813d8646 0x248426f80b3045e 0x8b462d4c4789de 0x137c059832315aa))) (q (q (w 0x24042778c471246 0x119c47240b39716 0xaa6154881288cf 0x137e5c08adb17b5) (w 0x1ee248ec91d1025 0xaa41e7881f02be 0x27f4510415f93ae 0x44c17283df114e)) (q (w 0x1ed442b85c310a6 0x170e42f885b1032 0x12e02583cf1239 0x27f622389d708ca) (w 0x217c223804b13ad 0x137c65785c28097 0x2e2c2548c9115b6 0x141420a84e5088e)))) (q (q (q (w 0xcb226fc7cb0166 0x9843e285c397ba 0x146c29c81c30322 0x18c410585cb0b9e) (w 0x1b0c1ba89fd0b62 0x24944ee85030e1a 0x138423287cd088e 0x141421984df1592)) (q (w 0x12a45c580b30872 0x10e457c804a8873 0x2b2428284a90f9a 0x2e2c26f84e108ca) (w 0x119c3e6404b8166 0x31f221ccb8b0166 0x10e42548c6909f6 0x137e11f816288cf))) (q (q (w 0x13ec22384a913ae 0x10e427d80b31242 0x2e2c27084650096 0x10e463c80b308ce) (w 0x12c65784388097 0x13844e28c7888cb 0x2e2c21c804b08ca 0x173a025c7cb0166)) (q (w 0xb2412684398866 0x44c67886fb0cd6 0x11a441588550f6a 0x2d7c15444658bd6) (w 0x123a154ca710a06 0x19ac6e28a7d1532 0x119e38086bb0e1a 0x119c28d8a790551))))))))) (q (q (q (q (q (q (q (q (w 0x11c422384330b96 0xb7c23284e50762 0x11a42f58415033e 0x12a45c580b30096) (w 0x64471f851a88cb 0xef418784330b96 0x10540cf846516b6 0x12c2348b8b0bd6)) (q (w 0x2e2c56487cb0166 0x1196059804b08da 0xb2c2e788e10d65 0x25340c881cf0502) (w 0x17ac46785590af6 0xcaa359c11305be 0x24d435c86b313a6 0x1ed440c811302ae))) (q (q (w 0x11c42f584690f32 0xa0421c46b385be 0x233c2ac894d0322 0x119c15444398bd6) (w 0x17ac22386b30872 0x31d2154c2df08e2 0x1f2c23482a916b6 0x67c27283b10756)) (q (w 0x2e2c23285eb082a 0x2cc02584690952 0x2cc025846d1592 0x193c412404b9716) (w 0x139a059c91710f2 0x143c4f442a989de 0x1e2c0ab87a68873 0x26b440941578f8a)))) (q (q (q (w 0x265c2eb8c1688cb 0xe0c50586d50ea2 0x11c602587c288db 0x10e61ef84390b95) (w 0x139e3ec86430fad 0x1f1a359cb471669 0x11b63e887d308da 0x1c363ec86490f89)) (q (w 0x2e823ccc6450fa5 0x994647485580f2 0x238657d8ba690bf 0x245e41585cd1239) (w 0x217e16c885f05ad 0x2b1a48ec4ef1a89 0x1f5c5ac8aa908b6 0x2476118891c88b7))) (q (q (w 0x116a49ac8c1128d 0xf2c4eb8a0b1226 0x16cc21187c7078e 0x12a427783730f9a) (w 0x6cc07489bc878f 0x2da402d8dfc88b7 0x279c1e349479162 0x308c00089dc878f)) (q (w 0xf1e48e83c709de 0x12a41e380b31609 0x201c1188c84923b 0x2536025880509de) (w 0x146c4a68c1519b5 0x2ad24a6c91d078e 0x1e745c88b4d08ba 0x1d44479836b10de))))) (q (q (q (q (w 0x1e4a1b5ca0b13ae 0x20ac40987f107f2 0x339c0c3816488bb 0x33c42ea810f184a) (w 0x244c22383df05be 0x282c4eb836b0eb6 0xdcc28d85a90b66 0x1f1422e87cd0fa2)) (q (w 0x305430384a90002 0x138c1d983a116f6 0xaa448e847109de 0x25341e3851b09d2) (w 0xdac6738c0686d7 0x247423884ef182a 0xa8a1b5c3c70a36 0x2d5c5b943b3886e))) (q (q (w 0xdac13589cf0766 0x146c48e894d08e2 0x35121b5c7cb078e 0xdae1b584ef047e) (w 0x201440684ef16f1 0x2bec6fe88e0878f 0x6a422089bc886f 0x1d4473f445d9bc2)) (q (w 0x23860d28ea28f27 0x24761ad81b10a75 0x1f643e889e90fa5 0x1ede3db885c929b) (w 0x3112378c6f10321 0x26b6414884b09de 0x20924e9c2fb0369 0x21d24fecc4d18ee)))) (q (q (q (w 0x27f42368a7198ca 0x12a41b584ef0f8e 0x12c1e384ef13a6 0x26b21e3c36b0552) (w 0x243a1b5c3c706d6 0x6421e3c3b10756 0x29b414c446d8456 0x214c3fb88f91472)) (q (w 0x1d8438c866518da 0x23f43e9887b0166 0x143c126826519b6 0x13a420a8de10b9e) (w 0xf1c271840f0836 0x11c41b584ef156e 0x21ee15889b88167 0x18963b086650c49))) (q (q (w 0x1fdc3c68be7144d 0x25a2312cbdd0c4a 0x189440d87ef165e 0x934312c7610cca) (w 0x138c207841b0b9e 0x12a43df800117b6 0x2adc18e8b7b0166 0x158247cc36b09de)) (q (w 0xcc409f82d90ae6 0xbec5ed84e309d2 0x2dec23882a911f2 0x23e61b584ef156e) (w 0x2c053838504b5 0x43c091848f0922 0x16cc16f82eb05ae 0xa445ee8327049a)))))) (q (q (q (q (q (w 0x189448986b914e2 0xc745058893122e 0x12c25487bf0002 0x2adc05984710552) (w 0x29e47c836b09de 0x1f3212dcc5f042d 0x966198815504b2 0x962148c1450661)) (q (w 0xbec25488b50e12 0xaa447c80a70002 0x13bc18e80b308e2 0x103c20d8de0814f) (w 0x3784220846284b3 0xdac55b82591462 0x2cc27780a704d6 0x374c2bd40a788e2))) (q (q (w 0x2172059c3ab0762 0x2f5a154c4a51cce 0xf1c175c4e3164e 0x6741fc879a85f7) (w 0x190434b87c10166 0x1f345eb84e30f8a 0x339430140b386e6 0x10cc74d83b116d6)) (q (w 0x1efc0598b8f164e 0x1f0c5bd82fb0002 0xdac05384ef156e 0x2ce2778c750096) (w 0xbae27782eb014d 0x8bc3b888550f7d 0x15ec0e7821b047e 0x191c17583b10756)))) (q (q (q (w 0x204440487ed100e 0x13bc55b804b100a 0x286a10dc0b306d6 0x8d45d4843316d6) (w 0x29c059821b18ea 0x2fcc5f040b389de 0x86e5b28b570322 0x2fcc2d88a5b14c1)) (q (w 0x86c59384330762 0x13bc059836b014e 0x13bc02588070ace 0x35b44e883fc8097) (w 0x29e1d883ab0af6 0x13bc025825909c6 0x12e3e580b306d6 0x1f14059cea10fad))) (q (q (w 0x1f042778c7f0437 0x12c2778ada85d7 0x1e9c0ad876c85f7 0x1af40ce887a82b7) (w 0xf3c393885310fe 0x3a8442d436b8562 0x2f641b587d286e7 0x82c03f436b987a)) (q (w 0x15541eb819103be 0x6c448e8d7f0a9a 0x2a4203fc307086e 0x249403f800117ba) (w 0x146c6e88cda87fb 0x11141ef8792894b 0xd4c184846f01c6 0x249425283731956))))) (q (q (q (q (w 0x2b241fe87c7086e 0xbac02584dd060e 0x1e32184c4a908e2 0x111c230844501c6) (w 0x1fec3a889d707be 0xc243fa87ff0fee 0x249421b83530f8e 0xbac26e83071592)) (q (w 0x38e254804b08e2 0x24943a888a30c49 0x245c28d87d10f96 0xff407187bf0002) (w 0x11c456484dd0952 0x37a2071c04b05d6 0x1fc28d82231ba2 0x15e02b87cc80ff))) (q (q (w 0x38c603807f0002 0xbac2388ac909ba 0x1c246ba407f8096 0x111c23785c30d82) (w 0x72c0e48c0706f6 0xd4c13281910452 0xc1c0f6843705aa 0x15540c840e3924a)) (q (w 0xd4428c888b1ba2 0x8f4347825a8393 0x73c2e181910d72 0x163431d857b0be6) (w 0x72402b87c706d6 0xe6407187bf0002 0x12a403f8afd0e56 0x2b2426e892509c2)))) (q (q (q (w 0x12c1758471060e 0x17340ac40578f8a 0x1fe63989231056 0x2e0a071cb7d05ad) (w 0x1f420acc2fd124e 0x8bc56941c99772 0x13bc17e849685d7 0x11c402b84a900fe)) (q (w 0x23f203fc4ef0096 0x1fc000822f07ae 0x12c238805705fa 0x994514407f89de) (w 0xbf403f8331028a 0x6d4025847100ae 0x15c17e807f09de 0x23f203fc04b08e2))) (q (q (w 0x5160f68b8304ca 0x2df41fb870306c1 0x296416b8159090e 0x15cc6df415985fa) (w 0x2c1c0c041b58b8a 0xbf40ac82650662 0x51400084ef1702 0x12c238805705f6)) (q (w 0x23ea0a2c07f09de 0x5660f68b8304ca 0xa2148c2fd0521 0x10cc220837b038e) (w 0x6d453386310b96 0x4fc0b98af1011e 0x64419883530062 0x138414882651182))))))) (q (q (q (q (q (q (w 0x56417e8afd1592 0x15c03f81450e56 0x2f5a018c04b08e2 0x154c6dd4057882a) (w 0x10cc2e5807f8a36 0xc0418281910c3a 0x13bc2f58057033e 0x15e025803108e2)) (q (w 0x18740a2c43311a5 0x18dc1d5857b059e 0x13bc2f5819f09ca 0x17ac238805719de) (w 0x392a02bc04b0062 0x11c40188057060e 0x231445840318096 0x2ba44fb89b516d2))) (q (q (w 0x28b44e689bc80af 0x18d422e4159835e 0x67e135890b1636 0x24d423180e70255) (w 0x116c0ac8ebd033e 0x96427784e50762 0x56428d805682b3 0x15e01884710096)) (q (w 0x5661838d6d128d 0xc4025847100ae 0x96405384e480af 0x11c40ac84ef0062) (w 0x15e018804b00ae 0x9ac6f083b31201 0xc402b84710bd6 0x269441a40318096)))) (q (q (q (w 0x15e6d98d6e8097 0x1a3200ec01d1b11 0x11f430f40a7840e 0x163c703851a833f) (w 0x11e45b8870c836b 0xbee32487d88523 0xe4c1db80510af5 0x23c04880290012)) (q (w 0x6441308267036e 0x8fc1178235007e 0x1564278835d0522 0x6d453c85b10a36) (w 0x11a42e785cb1362 0x1f02014c47d08f2 0xd143e7403f95d6 0x36e42bd837d0782))) (q (q (w 0x1b6c10b8219039e 0x10b437786eb0d2e 0x1efc01f87c918be 0x111c11f822f0e52) (w 0x2052048c47d08d2 0x10aa0dac8430c92 0x346c43381b78dfe 0x2a4c0db881a8523)) (q (w 0x2440da82910c92 0x300c278858f0a7a 0x143c23484470a36 0x2dc42e48e071362) (w 0xa601483df08f2 0x24640086490fdd 0x6d643386491035 0x11a401484ed0eb1))))) (q (q (q (q (w 0x6de0138d6a8053 0x167417d8cfd0321 0x11e45b889b10b62 0xa601486170bde) (w 0xa463ac85ef0321 0x2ea217dcb7f0321 0x235c5b843098052 0x92404843538bd6)) (q (w 0x8943df895318be 0x143c0c885c5046e 0x1f0a048c1b50bde 0x1a3c35c87d916ba) (w 0xe7c02e82d90916 0x29443df83b718be 0x7fc10382250412 0x24414882370b3a))) (q (q (w 0x187c29e85590a96 0xd4c286815509e2 0x13bc2768b33067a 0xa430e80290612) (w 0x11cc2f6861c8053 0x2cca014c7d50052 0x24626c88e51362 0xa40488ba90e19)) (q (w 0xa601485050faa 0x1982048c5090c39 0x2cc436687cf0692 0x10b4218844706d2) (w 0x9343e082a301a2 0x264c03180650182 0x4ec05f81390592 0x1bd433f866b0d3e)))) (q (q (q (w 0x12e41748bcb0df6 0x1e2c3e183e51b8a 0x1f2c3b687a70fb2 0x5f40bb815516b6) (w 0x1f24276802902fe 0x13bc3e4406389de 0x64417b870280cb 0xa8c1508d7101d6)) (q (w 0x2fe11a866d1aa2 0xf02060c1f513e1 0x30ac36f87c90f76 0x15dc16a837d039e) (w 0x1efc62f87c70182 0x16bc27885b30a3a 0x644277861f0c3a 0x8d401485b30cda))) (q (q (w 0x14240bf800700c6 0x187c601851e8183 0x2fc060854b1b82 0x19b40be806309de) (w 0x18c75580290b66 0x18c276817701c6 0x64414280908183 0x16cc33682350182)) (q (w 0x16cc3368c190052 0x18e11780630052 0x1f62060c7990fb1 0x35542bf40e38c8a) (w 0xf4c3c1413b83da 0x7d63d1861c836b 0x381a124cac902a5 0x1c07542918f46)))))) (q (q (q (q (q (w 0x82c53c43098006 0x50e0a1809c86a7 0x3321aec37d1559 0x53c20c82830202) (w 0xb6416b805102a2 0x1cca080c121000e 0x5ec71343618c9e 0xdce178832a86d7)) (q (w 0x9f21d9c4610a05 0x9f62ca868b040e 0xff62828e9311c9 0x22aa222c49f0af5) (w 0x2e8c40b445b835a 0x118674e8d3288bb 0xa9415181ad117d 0x330457d813a88e3))) (q (q (w 0x3522243c4f109da 0x9cc218448b8246 0x9ce332869f053a 0x125e5ab85051a01) (w 0x29fa24fc1550a19 0xcdc19d8b230a9e 0x138e2ad88ce894b 0x1f5a2a6c3e50925)) (q (w 0x72c2d8455b8ea6 0x6444d88bac8acf 0x193c106855a8b3b 0x1cd40c845c38f8a) (w 0x17242828d028b93 0x1f1448c8ed3040e 0x23922e1c5c311be 0x16722e4c63f18aa)))) (q (q (q (w 0x17242cc859b092e 0x1f1446f89190b86 0x1f643e286530fa6 0xe622cec7c50c92) (w 0x1ac43df45c38756 0x7f40fd82ca8b93 0x7f65ee8b2e83f7 0x290c2e6c3530321)) (q (w 0x2e6a301ca530bf2 0x1f42312c61f0ab2 0xb6c44687c3117a 0xe3c03080750ec6) (w 0xe3c73982d904ea 0x32e42ce85f7067a 0x8943df82090c3a 0x7fc65c851d1302))) (q (q (w 0x18940ed82070012 0x2362030c61f0aae 0xb6e5048c1b1972 0x1a744048c670fd9) (w 0xcf41d583628c9f 0x1d431d863f0bee 0x16743b1888d0c9e 0x18416d87bf0aae)) (q (w 0x14744c082250c3e 0x76c0ff82071972 0x18416d8c9f0c4a 0x81c65c822503fe) (w 0x1f3a030c62503b6 0xeac1e2833f1336 0x18ec31f85f7067a 0x223432780751972))))) (q (q (q (q (w 0x2d243b087630e32 0x155c29e859d0f7e 0x14744c082250c3e 0x76c1038cb903fe) (w 0x2b245be42db8c4a 0x9d416c863f0932 0x18400282db14f6 0x76c10381ff1972)) (q (w 0x18630f85570c4a 0x1d4a16dc3e5091d 0x10c2030c061031e 0x180c030462587ca) (w 0x193e1f28b4a80c3 0x1d8439e8dc90b79 0x2fcc100863e8cdb 0x19b233fc59b1302))) (q (q (w 0x19fc4178511044a 0x20b430f8557067a 0x175c5ab8bad0322 0x17ac419851d0bee) (w 0x1842ce86030c3a 0x94c55d85bc8cdb 0x19b43f887610e7a 0x133233fc59d00c2)) (q (w 0xc140ed468f91ae 0x18cc6a7469d8c7e 0x282c4cb869d0b02 0x9342fc867f100a) (w 0x1d8439e85d70b7a 0x19fe03088330b3a 0x8940c8855919ed 0x14f430f469d8bf2)))) (q (q (q (w 0x1a743ed8db90a52 0x16743b08719105a 0x19fc030866d0c06 0x240441985110c3a) (w 0x19b63018061105a 0x17c4c1868f0b85 0x20bc4c0858d0aee 0xcf233fc0610cda)) (q (w 0x642347c3ab18aa 0x1a3c31f82011da6 0x15dc33f85f90bee 0x19b4417858d1302) (w 0x240428e406180c2 0x2eaa030c60300c2 0x13b42788af309aa 0x2a2100c51909de))) (q (q (w 0x170a301c8e5006a 0x1a2c5a08b0f00ba 0x1434223898c8cdb 0x64c62f82188cff) (w 0x14ce25c85328d1f 0x28ba34ec4f10f8d 0x121c6c7820707da 0x13b427885191812)) (q (w 0x73c604448783da 0x1af6531861e8d63 0x1b060c9850f0a6d 0x190236fc6ed0861) (w 0x283431546eb8d52 0x1bbe2ce88b48c57 0x18742828bb11361 0x9ac6c68ade8dff)))))))) (q (q (q (q (q (q (w 0x1f940c982148e1b 0x77c69e8d3b137a 0x18fc16a84dd039e 0x13b41828b1b16de) (w 0x1a5c1358c950d3a 0x1f6437b87250df6 0x12a455046f78a1e 0x1f641828b6f0c7e)) (q (w 0x325408784f10dee 0x2a7c70a46f784d6 0x9ac64a8cd30dee 0x325237bc4ef09da) (w 0x241c2ce47279b1a 0xf9424989131416 0x210c43788770706 0x3254087869d09de))) (q (q (w 0x2dbc6be863e8e57 0x1c9c39583051636 0x1f2c64a86f709da 0x25e44e5472789da) (w 0x262c5ac472b89e2 0x1f5450583e50e76 0x934399c59d0f92 0x13c427684ef060a)) (q (w 0x188466986f70e4e 0x334a37bc18b031e 0x1c9e182872b0e66 0x1cce27884ef09da) (w 0x1e0e14482810b9d 0x3ab23c6c177172d 0x5f44e147939c06 0x9946ad479b89f2)))) (q (q (q (w 0x2d8430f47db810a 0x23343b147e5854a 0x1fbe26d8e628fdb 0xcf23ffc4af0a05) (w 0x1074067482b94d2 0x6340c78242819f 0x86010835e8487 0x18aa20ec0010905)) (q (w 0x2315c5830c8a 0x128c1fd483582fa 0xb5c2ea8a810172 0x28921f6c26507da) (w 0x2cb448044a3807e 0x219e3298a9090ab 0x383a375c6eb052d 0x2eb430e85f70c06))) (q (q (w 0x6c474e460382f6 0x21de16f8a2a90df 0x225a43dc18f1ca5 0x2efc598487f856a) (w 0x332c2e748a39c0e 0x3b40c6826510be 0x1fb61c187ec917b 0xb5c2ea8a9f1af5)) (q (w 0x127405c83fa918b 0x7b428d449d881e 0xe0c24948cd85aa 0x1f2c3e887d507ca) (w 0x113c36648d38f8e 0x1ae44f748d78892 0xf361e68d7691bf 0x92247ccba30fe9))))) (q (q (q (q (w 0x1d5a04bc035012e 0x176450b424985ce 0x241e4e1859c8eaf 0x1972485c5191811) (w 0x225a179c2f305ea 0x111c04d42f588b2 0x14443b08a110e32 0x1674505409b868a)) (q (w 0x290c21e88e0921f 0x245e5d287ca91c3 0x1d6248cc1930eb9 0xbdc515491d8a36) (w 0x94c51149258322 0x5be0b78330924f 0x36b249ac6451169 0x116406b842f0cd2))) (q (q (w 0x1864e280608cd3 0x25a61ca81ef0afd 0x22aa4bcc41302a1 0x27c45a449818386) (w 0x393c0c8498b8c7a 0x27c330498d957a 0x27b401a810c813f 0x1eb24cdc17b11ca)) (q (w 0xdde081810706ee 0x1eb623a847b0695 0x3aa0a1c13f0285 0x3aa4d2c4691c12) (w 0x9ac6ea49ad89de 0x1d6c3e249b584ba 0xce41ba8ebe9373 0x9741358bc10abe)))) (q (q (q (w 0x272e12e8cda9387 0xa7c12e80a70321 0x360c20e49d1936a 0xf4c34e441d8876) (w 0x57c3e649d38906 0x12a45c084f50b3a 0x30c40c381650c7e 0x274c19b847900e2)) (q (w 0x2f043e98447082e 0x8ac3b6861f0c36 0xb4c0ef82290396 0x23f400e8957059e) (w 0x974134826b1156 0x3a40708d1d053e 0x4940a6415f917e 0x27458a830709a6))) (q (q (w 0xc1c2698aca85a7 0x8e416981830132 0x181c2ad82468133 0x134e32887cc85a7) (w 0x1efc09e89d38fa6 0xb4e16989ef96b6 0x1f543e48ba30f95 0x2642ce87610d3e)) (q (w 0x34740c582d30472 0x60a04cc447066e 0xb6431f809d027e 0xc144ab820b0412) (w 0x18fa169c25d1ace 0x2ae43498181027e 0x247e1828b5b123e 0x91e1058c55048d)))))) (q (q (q (q (q (w 0x126436b834f09f1 0x317c6158640869f 0x80c0e78b8109ea 0x33aa101c34f05b2) (w 0x35341a7c90f0e76 0x39d40a9812b09ea 0x80e101863f041e 0x644169891f048d)) (q (w 0x9ac1ba8bc10132 0x5c0748d1d01a2 0x38419c80cd02be 0x26612e8269117e) (w 0x16740c382030f7d 0x329418282d3123e 0x155c2a881910a3a 0x187c2eb8d870aba))) (q (q (w 0x9ac12680990c3a 0x57c00b80e91a3a 0x22fc0708339019a 0x1c9a04cc25d04d2) (w 0x15440c8851d194a 0x187c6c3855d0aae 0x26c427684f10c3a 0x93419b83390132)) (q (w 0x22fc074825d04d6 0x2d0476b87328133 0x1f3c04d87d0830f 0x26e2ce87d50f92) (w 0x80e17e81cb0d79 0x91e28f8a450135 0xb3c2bc8ea30a39 0x17dc19e85930c7e)))) (q (q (q (w 0x1a7410182470dfe 0x93447281870322 0x3a414f80d104ba 0x1f2a0c3c26b004a) (w 0x91e3e487d50c9e 0xe646aa817515cd 0x1a745a7868b040e 0x79c604851d1146)) (q (w 0x5c68e89b50322 0x2640c384ed09e2 0x5e12e826b117e 0x5bc34e817f169d) (w 0x29bc41342d3817e 0x20a4419882f105a 0x243c39d809b0933 0x5c28f853b05a6))) (q (q (w 0x93427684f1030e 0x38414f80d104d6 0x26445f802501d2 0x61e154813c802f) (w 0xb4e0b18d671965 0x167432880bf0fa5 0x1e2c3e684531422 0x9ac07480e101a2)) (q (w 0x5c07487cf0f92 0x122476346bd917e 0x175c1a746bd8d7a 0xe7419d84830c3a) (w 0x93469c867d078a 0x2640128d1d01a2 0x1a7c00b84f901c2 0x9ac45f80e90ec2))))) (q (w 0x1c9e33e834e8daf 0x1c9c399c93d10a5 0x111c30e85d70b7a 0x9343b0873d0dae) (w 0x1b5e35e826b002e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15033811097),(6,103375480398456633684475911),(7,108202698242195238399959087),(8,1121529914053157045),(9,846849518089030855946956030024),(10,130868802688602808906743815),(11,75263934148117583069634698),(12,8707921672960839467182),(13,9003105606937009897652),(14,824254950485975175),(16,963883583378350223),(20,1121528813466951794),(24,1094496220117393614),(30,128103306305670),(31,117659959230487),(34,113643491624268673533354039),(35,601709892007956818701038461081),(37,9298276038911934242894),(43,842273747377684630),(48,76473745654670719161204814),(49,9187564039925564448897),(50,1843286),(51,126455515504777),(53,9298212975316300472413),(61,1824007880823758854),(63,9335174031210616479913),(66,8670811983992216232071),(71,113261375783055),(72,136905574064289),(75,626454485295589559521294557321),(76,75263048704402045011157130),(77,616567288210318234035828678678),(79,224859992965126),(80,1098993770350174322),(81,846853145309220565352855535686),(82,109417121750045719400374346),(83,842269349196906635),(84,65289816489413132611166344),(89,136343804370976),(95,616567288468500581928517689496),(96,16913399937),(103,995394484165582994),(111,139104933027954),(113,16912490609),(118,1099011912359174291),(119,8929066404873044705419),(127,626472924070831977511016300697),(128,8117544776917985763467),(136,13651113095330943262770),(140,16107921505),(141,109411734719758510718410799),(143,70373106745400),(145,102814874558598),(147,626471413319574997075018350763),(150,119859250954395),(151,9335169527061367193779),(157,71032730812568866141888668),(158,1008912431685042223),(161,8154168030943002083464),(162,9335174031209475530930),(164,56825306493165181198278796),(171,105563586494497),(172,1139544308938367133),(173,85771571175457),(174,123158255870139),(175,75262532177551383342538890),(177,123155504037921),(178,465519862336850895076083253388),(183,9298280515572252205216),(195,9298240000218438754351),(196,222104838832168),(202,102816619348082),(203,31131758528153741401669642),(205,53330676506653),(207,136904768757913),(213,623993417178057513059625566343),(218,1089950282312196175),(219,13356163207),(223,35364179619045444489150503),(226,9335110971468507898056),(228,128657490829387),(230,130302598029450),(233,32340684347767820887670790),(237,1121528812863389868),(244,16309379303),(249,73450914551752541345202310),(250,1121515066753458342),(251,128655344099466),(253,1414190210337841178),(254,1116998272919207993),(256,9335147005214604402909),(257,9335174021312260038825),(265,127556637737062),(269,136352327196704),(289,131954281717934),(291,8929206034050524807266),(292,4722929492202868973627),(299,14352084835742194417670),(300,1094496219781619895),(301,1360200346827612202),(303,136905507012789),(313,1042415336882693115867868577814),(317,16711065689),(318,139103993290925),(328,9187564043223428407462),(340,138554573062273),(342,111829881506892948957519927),(348,9150148063845780029465),(354,37783101309053563839307835),(361,8264983618769525080097),(365,12765664863547799822362),(368,15637840043),(369,108203104088588605979025455),(373,601711705507272119599546933420),(374,1040432130444902538),(377,1747465378990456861),(378,4722911482202070384665),(381,75264598474125007253766312),(388,117657945956491),(390,1089975026156232870),(397,16107184225),(398,138555109933185),(400,1139543762806513837),(409,9335174024610325127337),(410,220457719136328),(421,76473708765686172778922184),(423,73148646198845036336930866),(425,136905372786861),(426,85768417058875),(427,16912490593),(430,9298240006267967610955),(432,76472675203001665288863776),(433,8486434630093356777606),(437,1013430876128878737),(439,1094501715594895529),(441,11806492736650255532061),(443,8154379702874804502676),(452,8043627195683929735324),(456,16913268865),(459,9298140877040802078813),(461,139101174210705),(465,576514084724908058),(466,626472924476808986263375126680),(468,15503999145),(473,106390195037559124419411993),(478,9335151511563211907253),(483,1058467422225785007),(486,224307956056143),(491,9335147007963584495797),(493,132504104689824),(497,238047421841422),(501,37782510941183410327478304),(502,1094498968627798197),(503,851283145454321821),(508,53330676473881),(510,1139547610023698601),(511,1135043459431538720),(514,2596455474971368998528150712025120),(526,616559731612153773378461909126),(539,8965964399368870273158),(540,7342836464707931695615793362001999),(542,119310837670039),(543,4722884455657577693222),(546,71335294322376649089564828),(557,8670811988390866698375),(558,846816880412436791966988501014),(559,103916399558813),(560,7637740269920173834383),(561,133603213631638),(562,1080977173152661568),(563,874059421176295198406792937531),(565,9187577560622870315189),(566,132503232176300),(568,842273747377504394),(576,968389929100058772),(579,8966176092743968186543),(581,8966176069101917806726),(587,1139547611097473193),(588,7505090787060779112545627602010162),(590,121510397894811),(591,123709823844385),(592,136904701575369),(593,64684246648843006986608690),(594,9335169526511544410281),(595,8965959893569615552647),(606,100615582834826),(607,37782510950181813489213480),(608,9150404786065225777184),(609,16106922074),(611,123709890977992),(612,113643749955257344492765209),(614,139103053766856),(615,8855491099955487432747),(616,85772108308513),(617,15033442417),(623,1085490668451856417),(625,9335137998014074421417),(627,16913465473),(628,133605831188693),(629,1135028616763613340),(640,131953543463056),(657,85771571437601),(665,8965694149300729634845),(674,9298122867041077305433),(676,8670811988391068262553),(678,12765664862997775466522),(685,139104395559032),(688,1117025214578606280),(691,16175169705),(692,63145347830456800377835441619514777626),(702,8486339991271142645818),(707,316950433453541330714326736956),(708,1134986279256989775),(709,8855473044873370263623),(715,1058458625931321514),(718,1572993),(722,1135039612953886861),(730,11585393016545873379357),(737,995415378242396298),(739,9298212957725321977899),(740,52592258131882136448753690),(742,1121528813870022824),(744,1094498969097773234),(745,8633945524040772264110),(753,12282150963),(754,5111783787408652625982783657197736),(765,1121531011081502901),(767,131954348662863),(769,76473745582602676541268113),(778,8043627195683594010770),(786,12618090910408099020822),(789,563013732679901244),(800,3539072),(807,4722888963654916202583),(811,213856219643910),(812,9187451394953929654332),(813,216055242899462),(814,213308745809960),(815,222652312666118),(816,224851335921670),(817,224853617901608),(818,3449143),(819,36574175493948579860906016),(820,299616249334424700353090347033),(821,3547451),(822,9335110967070058569901),(823,1139544862251368636),(824,9335174031210079535255),(825,9298275989428407902297),(826,1103514962096447634),(827,102816619528342),(829,1094475326778867880),(830,869295341987176495),(831,626465670073169899121233764455),(833,3318049),(834,3350817),(835,3187043),(836,3187015),(837,15772237997),(838,846779546028261515),(839,1360200348371910703),(841,1080994214375129232),(842,70371898638374),(843,3547439),(844,34456378341592113233592338),(845,138553095626845),(846,1843278),(847,3449175),(848,2332704912893443004169322554933270),(849,11843386224801097678908),(851,15906275496),(852,3547447),(853,3383611),(854,3416379),(856,8670987648019867975723),(857,138555110064257),(858,100617461899411),(859,8486353554853428838568),(861,3383643),(862,616563660879263396109739024522),(863,117657945514073),(864,127558851780647),(865,3547457),(866,73148498426729119549341864),(867,195168951697480),(868,222656742391880),(869,1441220604597854264),(870,224306009833544),(871,1090000867430719627),(873,563003285842886688),(874,4722929496602325114972),(875,338960122037548672128341336956325795356719),(876,139104932790485),(877,3481935),(878,3514703),(879,1932092074401251350),(880,186372858675272),(881,138554573168781),(882,95668719845418),(884,2596433184796295188168745448374294),(885,576491542320398374),(886,3514711),(887,3506368),(888,842272097640358027),(889,16711876777),(891,76473192180267273195806893),(892,3514715),(895,1139547611298881761),(897,103366643605651),(899,9187577560622870315190),(900,3514721),(901,1824024375511933004),(902,1094477526070419594),(903,65894353330339971014918343),(904,1135044011537260713),(906,37783396502000237560561704),(907,3383655),(908,3449191),(909,3481959),(912,1103480874954039442),(913,3984978645767281827854),(914,3481963),(916,9187564044323611140274),(917,1139542662221144251),(919,76473524289237686672859340),(920,4464634545524142039128),(921,8634112177563386011744),(922,139104060407989),(923,9003105611335123452051),(924,4722911480553876947000),(925,3416435),(926,3449203),(931,68723839295544),(932,9150593984535890436142),(934,316949224343182217754622492704),(935,7084252354570109820987),(936,4722848418613416312911),(937,139104932995244),(939,4722929499351238410332),(940,9003105606939157643476),(941,70373106745376),(942,70371898605582),(943,139101174210713),(944,3440768),(945,3473536),(946,38689869442725882091987023),(947,8633923006042299809964),(948,563013731606028348),(949,8855419025870922981469),(951,9150404794861318774800),(954,76171477315285562806427817),(957,1008919575893254240),(961,133604757184693),(964,316950433269001831834041417760),(966,123708011618461),(968,1116998270905163831),(969,103366643867826),(970,1117015867252736089),(972,16107184253),(973,8043744299720272879769),(977,134702456807590),(982,76473708765686172778963097),(983,128654538793098),(984,138542827659296),(985,1135030266030686301),(987,9298240005718076661856),(989,126457662332999),(1005,581900431904289392926215250055),(1010,75264192524144450668519590),(1014,4722852930459380867114),(1015,68009641239055374371422353),(1017,9150593984536427307062),(1023,106390195055573522862243872),(1045,64080595431817482507239564),(1050,106114550341785),(1056,16107815056),(1066,1139547611231518873),(1071,8965964399368870363290),(1073,8929260079443331440723),(1074,9150620988537844391975),(1075,62126769504288),(1079,1040445325121503367),(1083,123708011388989),(1085,9335174029561348718773),(1086,2941231),(1087,4722911482202137485337),(1088,576529476142497821),(1089,9187564045425740407009),(1090,138555177189545),(1091,3449209),(1092,3088705),(1093,1094503917638443206),(1094,3481903),(1095,1360187702846545934),(1096,13872496542763753201752),(1097,3383424),(1098,136349643120727),(1099,576527280542253112),(1100,9187564022333110149301),(1101,76171182126839190646915119),(1102,16107307105),(1103,73753441096000287909757084),(1104,83571004678233),(1105,9298280542513911357620),(1106,3088512),(1107,544999334170386520),(1108,9150666051479267770566),(1109,1058448728514674830),(1110,1360143716006092842),(1111,100617059246215),(1112,1094478076094898346),(1113,76171182140359338062487722),(1114,3506304),(1115,129204092354606),(1116,12282380311),(1117,864770300876431424),(1118,604188189569231917139658973359),(1119,842273747645841542),(1120,1094477525801844870),(1121,74962256293718160435437736),(1122,601707171555927807610074914994),(1123,16174817326),(1124,15034146960),(1125,139104596893867),(1126,8486524694388450672815),(1127,139104396075240),(1128,136904768675993),(1129,104581012674759272432328730),(1130,3121505),(1131,1837521980254511180),(1132,1089973376687440038),(1133,103914385932352),(1134,2892097),(1135,1855549571292463129),(1136,9187518993482722386071),(1137,9298028310144358809756),(1138,139103322218696),(1139,139102986404013),(1140,139102986444973),(1141,1040432131183337622),(1142,1117027414004408500),(1143,136345952133207),(1144,136354474958935),(1145,3416445),(1146,1035907086716551247),(1147,9298172429179449999376),(1148,846816880043501910492797386774),(1149,106114953109676),(1150,12953485487),(1151,213310893555784),(1152,139104933011672),(1153,76169447804081807205072975),(1154,139104932995217),(1155,11611144321),(1156,1121529912374952103),(1157,73450914551754740368490634),(1158,3579082729848245288992),(1159,3408064),(1160,1094504467595583658),(1161,3416411),(1162,12080783472),(1163,12618554794363924963398),(1164,91817811238926),(1165,1139547611231748312),(1166,73753441168080973772538068),(1167,42041886241344748917031235180989448336),(1168,16644833409),(1169,136355549806721),(1170,8301904130713262031001),(1171,4722884429266077171738),(1172,15637840044),(1173,136904298733721),(1174,103916131229862),(1175,1044962120432017583),(1176,1040432130981970062),(1177,1134992872366907451),(1178,28723617905),(1179,13208413754460270542886),(1180,128650578813027),(1181,133056611278947),(1183,116560246309013),(1184,869297544702107818),(1185,102816619372691),(1186,3481969),(1187,8965964399369407144070),(1188,626464157735231702525732356240),(1189,127558516785254),(1190,109417084915129649931706447),(1191,1089973376687399081),(1192,106114953052305),(1193,126456119574702),(1194,60150922525369571753476231),(1195,12080996520),(1196,124524082079556089770410013),(1197,3431472739662302363654),(1198,1918659564040838266886),(1199,13872496542762679066649),(1200,138555109056627),(1201,54407565543407564495143048),(1202,50780788071051228687237254),(1203,111830250545370408986271794),(1204,1058470171138973835),(1205,83568722632727),(1206,9150639005139001606187),(1207,15772475506),(1208,14020088512500852293692),(1209,108202661326189092844003375),(1210,166037463359502),(1211,129207784136843),(1212,66498779342142890883367052),(1213,129207784038539),(1214,11806492734451232464928),(1215,131955220938849),(1216,1058448728514699406),(1217,1139544862318485724),(1218,1103484724587069579),(1219,105561236906039),(1220,13651108582383788974135),(1221,76473487305652255388516522),(1222,1139543212648267948),(1223,9335169527061367455956),(1224,1139544860908855477),(1225,11585073225236054728730),(1226,896306371543924372040243961903),(1227,3416427),(1228,136353804386393),(1229,76472860120866142702174353),(1230,113261442900065),(1231,1080949682140356636),(1232,119857236893723),(1233,1612416766616289350),(1234,75264635295547859691257990),(1235,1139544860908855483),(1236,14020088508102268911676),(1237,576524531696025650),(1238,1013393489176707206),(1239,1080969475833266320),(1240,136904298930380),(1241,17833685210871661313736710),(1243,66801195268999683409158331),(1244,105561706692640),(1245,1080983767000760399),(1246,1094477526070509718),(1247,1094477526070542490),(1248,1139516820140916896),(1249,623997044287575755326783643816),(1250,1139543212648243404),(1251,139101174358176),(1252,977398780709625990),(1253,1085470326815875247),(1254,118209782145162),(1255,1094498968359362743),(1256,623997042332009209932501147787),(1257,16107962497),(1258,563016481593032760),(1259,576514084792107040),(1260,576511335945879578),(1261,64684468167423723425685638),(1262,105563317608481),(1263,27506161805062804009533446),(1264,1099011915513651410),(1265,9334894775043940892811),(1266,837769598330101899),(1267,9298280541963685781725),(1268,109412398870107956041179215),(1269,2596433184796258281169245700333590),(1270,123709622419609),(1271,9335174020762504192174),(1272,134702725243050),(1273,12765709902292852490266),(1274,96218677321870),(1275,1099011914909311159),(1276,34760233285634986286137366),(1277,1080987069697081390),(1279,61057026490673648194666635),(1280,1094477526070583465),(1281,1044958273214808153),(1282,1085494518957400233),(1283,4722888963654446407730),(1284,126455515504774),(1285,3408000),(1287,576509136654090262),(1288,4722830402015615115286),(1289,4722929486155286315037),(1290,8670987639222433071242),(1291,576529479565672540),(1292,100616656593031),(1293,132504104632492),(1294,106115422724249),(1295,837765199746654355),(1296,576493741612089370),(1298,576491542320398358),(1300,16174817460),(1301,123708011675801),(1305,1035928531555958952),(1306,72541157532068343852834848),(1307,576527279736946744),(1308,13208413754460270772294),(1309,1058470171944280203),(1310,1013430876934512793),(1311,14161469587),(1312,129207784259659),(1313,136904701575337),(1314,1121523315976364201),(1315,1121529913046130869),(1316,73450914556265487358607560),(1317,8560329705974331457736),(1318,1040455772629557383),(1319,134702725243034),(1320,129207784546474),(1322,1139547611231781084),(1323,76171514204273412018700455),(1325,1121529911972389045),(1326,8043645170493577388096),(1327,9298276039463033012434),(1329,123709622329532),(1330,13208954254035520340038),(1331,8707921672962785788108),(1333,132504104632488),(1335,111829881547431942942285874),(1337,1139544861915750605),(1338,123154966519841),(1339,13873000952519625441368),(1340,136905372827879),(1341,12282380423),(1342,11585257889863274291250),(1344,133605831123122),(1345,9335151511563212128460),(1346,1842040971433844776),(1347,9150666051479267770439),(1348,9187573055923462873301),(1349,26297235985448724523532298),(1350,113643749955257344492838937),(1351,139102986346675),(1352,70373106712608),(1354,72846488039968136470396960),(1355,133602609111123),(1356,134156726722611),(1357,9187577554025263325362),(1358,1139540462862344379),(1359,133605830647955),(1360,12766200854575686836250),(1361,576529479565541436),(1362,576496490458316832),(1363,7708172398800220013494626989596701),(1365,129207783759947),(1366,9298240006267967611082),(1367,76171292834334579537576138),(1368,225331384385924658206408327174),(1369,1666466560019808338),(1372,8855306445777454497936),(1373,16711876725),(1374,1139543212648267957),(1375,3039579),(1376,544757697290793403921059741836),(1377,8707921672962987213006),(1378,70729798237272470224715911),(1380,139103053611165),(1382,9335169527061367455961),(1383,9187564043226314096814),(1384,1139539913106628796),(1387,76171477315286115515269330),(1388,1094504467595583690),(1390,1139544311555596466),(1392,106115422748817),(1393,1085496717980950733),(1394,842270998598467723),(1398,8670960626972128403595),(1399,127008761258150),(1400,1139516821147566234),(1402,1080977172481572918),(1403,8929066404872709161106),(1405,846779546028187787),(1406,1058449279075721355),(1407,118207768879242),(1408,11806479223652350386217),(1409,68723839295520),(1412,12618036865563303231567),(1413,1080990364070625359),(1414,76171182131347189529133243),(1415,1139539910891774106),(1416,1135039612953878729),(1417,9335169527061703000269),(1419,76473487400253688167121097),(1420,133603213631654),(1421,9334894773395344654475),(1422,8560329705972183711912),(1423,114852565058373786924490781),(1424,69520134529876093897367686),(1425,132506923630797),(1426,1085496717980852429),(1427,136903762043084),(1428,1121523315976511686),(1429,8560329705974532849870),(1430,136903761952921),(1432,136905372786904),(1433,136905372664009),(1435,1139539913106604205),(1436,1139541013624946888),(1437,96718788498638895130804256),(1438,1441220604597854240),(1439,139104932921525),(1440,1139539913106481325),(1441,1139544860908806325),(1442,1139547609687875765),(1443,136355549028477),(1444,8929070911221921120426),(1445,576524531696156754),(1447,16107307087),(1448,134706416558269),(1449,1121523315305250988),(1450,1139539913106366621),(1451,136905372663977),(1452,8634058124473125273682),(1453,139104932995265),(1457,1085496717980688557),(1458,136905506881717),(1459,139104597278893),(1460,1094478076094898330),(1461,1121529911972421813),(1462,1914087023150121030),(1465,8966153550553756844200),(1466,1139547611231813862),(1467,1058462474557808840),(1470,119857237680263),(1472,1008927827197239452),(1474,1139544860908855464),(1475,9187573052624927580329),(1476,13577925168706454691948),(1478,132506185105441),(1479,121510599155912),(1480,63140926257734053179022696360545189960),(1481,1121529913046376658),(1482,1094477525197996179),(1484,7969808679346547925128),(1486,1121523315976560841),(1487,626472622208523650349258932396),(1489,12618090910408166268950),(1490,12618090910408166268998),(1494,139104932790453),(1495,1139547609687883957),(1497,1139544311153000629),(1498,576493741612023834),(1499,1085495068377907400),(1501,132506184786065),(1502,76171514204262965718818976),(1503,1135041812513890484),(1504,1135044011537268916),(1505,136904768463029),(1506,38690090862199362336251929),(1507,136355549880537),(1508,111611974123661),(1509,12765561280206010277917),(1510,114857140314786375599358012),(1511,74962367014719950362837190),(1512,1139545409590984885),(1513,1062978718233125003),(1514,16174817296),(1517,9150670554528803823816),(1519,1058448728716075162),(1521,1094503917571096746),(1522,114852675792881974466011165),(1524,11806479223652350337056),(1525,13577380167729594327144),(1526,123709890822301),(1527,96718788228419618550841369),(1528,102816485294234),(1530,133605831155925),(1531,1058449279075868826),(1532,1094503917571219669),(1533,981904030141407378),(1534,8486322025257252274310),(1535,869289297358094493),(1536,8633913992245169733770),(1537,9187564045425740357849),(1538,1044962122311000233),(1539,123158188392481),(1540,8670987648019868237962),(1541,576496490391011357),(1542,8117414157133615882380),(1543,16980345005),(1544,128106460790951),(1545,128107668996300),(1546,1121529913046163637),(1548,106115557187752),(1549,103366643761299),(1550,16309346410),(1551,94905289007702009469853725),(1552,96218677100583),(1553,1761376),(1555,124258908258418),(1556,16107962512),(1557,238047421874190),(1558,98416425255046),(1559,8966135548799832473746),(1560,1080994218401956011),(1561,127005875363990),(1562,8523413684433464967302),(1563,8634085135073625366571),(1564,11806492703664504021009),(1565,1135039063399309484),(1567,76473745663672971553325268),(1568,111829918476942290041921591),(1569,11437499272096421175334),(1572,76171182131347188388020378),(1573,1008925627905581208),(1575,139101979648157),(1576,131957099831405),(1577,108208048433055081740124230),(1578,136905372827849),(1579,1085496717980573866),(1580,1080987065535823951),(1582,79170139185167),(1583,113259361722383),(1585,106115020071065),(1589,76170370280882236046180384),(1591,1657456612858495080),(1592,9335169527061300076717),(1593,16107962447),(1594,16107962574),(1596,16107815009),(1597,827016490278240978391219650574),(1599,123158188490785),(1600,16106922063),(1601,15385638513042443165722),(1603,1657391190910009447),(1604,9298276039463032750258),(1605,9335169527061367193780),(1606,9664602191),(1609,16174653456),(1610,102816283992218),(1611,8523413693231168536710),(1612,1094503917571063974),(1613,132503232118800),(1615,76473487157030168680571050),(1616,995415378779332754),(1617,6862977020473640075402),(1618,1139539913509134509),(1619,1139539913509036205),(1620,1134992874514653275),(1622,1080983771161567322),(1625,123158188458017),(1627,16644964481),(1628,1139547611231781052),(1629,8486321992267675230262),(1630,106115422920864),(1631,74962034901235487602073643),(1632,71032730812578761746538634),(1633,1058470170803527855),(1634,1080949682140209180),(1635,13208904651218371756102),(1636,1116971881083052111),(1638,123709286932626),(1639,9335147006313444819122),(1640,96217066512527),(1641,1843290),(1642,123703447494685),(1643,130304208887976),(1644,132503232176296),(1645,16174710959),(1646,1085496717980590253),(1647,1121530463741853863),(1648,134702725243019),(1649,13208386729564038815782),(1651,16174710929),(1660,1139544860908757149),(1661,9298280542513910939817),(1666,9187460452737296728210),(1667,1117024664621359272),(1669,1094503917571219657),(1670,1134986279256858703),(1671,1135020365459718241),(1672,927827294809759772),(1674,127008761045161),(1678,12282093703),(1679,9187577558970112794791),(1680,106113677533263),(1681,9187577558970112794774),(1682,9150666051479267508390),(1684,106113677393936),(1686,1695834),(1687,8707921672960638042284),(1688,1089999768255258822),(1690,1121523862846480534),(1691,9298240006267967209642),(1692,846824135148410040490903928854),(1699,118209782366361),(1704,842273747646120104),(1705,1135041812513841332),(1706,8043694750228364476572),(1707,108203325485551235583762502),(1708,113643749955257346237980728),(1712,810742501195522185),(1713,824254949345083530),(1714,6899906535768945041562),(1715,869297544702091409),(1716,102816619511955),(1718,133603213631623),(1719,842273747176325270),(1720,842273747176317063),(1721,15033032721),(1724,103367622207080622914215958),(1728,139104932831445),(1730,9187491977930661314694),(1731,9298262511619103187123),(1733,102816283992234),(1735,8670987630975357599883),(1737,1135039063265132714),(1739,127005875388591),(1740,1040434330542112918),(1741,69823804974949733793865862),(1742,8389369885),(1743,563016481593065532),(1744,601692661014597148005957599258),(1746,134702188298408),(1747,15503081578),(1749,9187451396604002271292),(1751,1139513522210095258),(1752,576504187979350030),(1753,100617059377302),(1754,846779546028318867),(1757,139104933011688),(1758,8486484121854260568154),(1759,1139544861982597307),(1761,8633913996085943459883),(1762,85768014356507),(1763,139101174407328),(1767,11437787536558037327910),(1768,1139544311555645621),(1773,134702725259445),(1774,594269253716565678909459382412),(1776,1099011913835569335),(1778,981902380739748023),(1781,12081029265),(1783,127005875183751),(1784,837770148085809267),(1785,222109000056931),(1786,1040455772629491847),(1787,846779546430816403),(1788,1117024664487215270),(1789,824257699600760999),(1791,7627097173532180577970737516093496),(1792,139100906021032),(1794,70729798237268071574225031),(1795,136905574195431),(1796,136905574064281),(1799,1121520017038639257),(1801,954875281457422473),(1802,8966135553199758000274),(1803,119859250946183),(1804,1396207697397170198),(1806,963849492678492239),(1807,1080981567977472079),(1809,106114617417881),(1811,1013430876128936089),(1812,136904768585881),(1813,1121528812057993369),(1815,1013430876934185105),(1816,1013430876934217881),(1817,1139547611231649980),(1818,4722884429816101527578),(1819,299615645535516606649866469382),(1821,15237573608169932406810),(1822,76169041687463665823301664),(1824,1139544860841803964),(1826,76171514204273412018692263),(1830,9335174029561080225960),(1831,139104396075177),(1832,1612380482799722566),(1837,9298276025712023183453),(1839,1134960438518939680),(1840,1135026959375073312),(1842,981853444753784864),(1844,6899906535768945041547),(1845,9187573052623585460403),(1846,134154512908402),(1848,9187577550176570228888),(1851,113813010628679),(1856,932341341543014539),(1857,1094492919233421465),(1858,66497856824778177679360139),(1859,66497856896835771717288075),(1860,4722884447410435317786),(1861,8928800643011368902682),(1863,9298262516566905512115),(1870,932341341542989959),(1872,66524816007200),(1875,9335169514413695025309),(1876,103912439291936),(1878,846779546565230738),(1879,71335294308865850207453340),(1880,73450582451812417874051225),(1881,62126769537056),(1891,737358),(1893,9187564043226314358990),(1894,1139547606465912911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088326 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x167405f89ef0551 0x57c45f80e901c2 0x1f5205fc26b002e 0x2fe13580bf0dae) (w 0x212c40b82df1d65 0x17dc4c189a70c7a 0x1b5e42881c51b02 0x34e428184b1133d)) (q (w 0x73434f87091bba 0xc1c3b088b50306 0x18f431c84470b3a 0x17dc30e8983134e) (w 0x14740e28ca51b02 0x34436b87d909f2 0xb4c04c815f1a3a 0x9ac05f851d01c2))) (q (q (w 0x22fc07486bd09f2 0x2d8c0c841c5802e 0x72c4e146bd8ab2 0x7143108bc10d7a) (w 0x9ac28e825d017e 0x4aa05fc15f0f7e 0x2d0458784cd1592 0x20ec4fc8844838b)) (q (w 0x27e43ea44cd90b2 0x9ac12686bd8f92 0xb6416f87688daf 0x244c4874727821e) (w 0x1c9c1e2837d13e6 0x20ea2a2c5450cfa 0x175c2a288590c9e 0x1f2c36b84470c3a)))) (q (q (q (w 0x3474068826b09f2 0x3843df802501d2 0x13d463a45458552 0x152c0f381c50a8a) (w 0x154c287851f0322 0x5c05f853b0a72 0x9a4135815f0132 0x22fc012829f04ba)) (q (w 0x26604d87c6802f 0x19f205fc34f0fa9 0x31442d6415f8636 0x18920e2c7d30fb2) (w 0x117440a431b868a 0x10ec3e4445d9042 0x177c0cb861d07d2 0x16f42e085290bae))) (q (q (w 0x7e43ea8c571276 0x243c3b1873b0e36 0x8d44e5859d0f7e 0x14743e7819103ca) (w 0x228c3ec853d0ab2 0x10412e824d1782 0xd3a020c26b002e 0x18ec02e85d70af6)) (q (w 0xc140f289e314f2 0x2d6c3a9818b0b36 0x9ac12687d50082 0x2cb40754041802e) (w 0x444424405d964e 0x28443bb4111909a 0x218c216434f8efa 0x14a63e483e99422))))) (q (q (q (q (w 0x1d8434f873d0932 0x1ccc26644998b3a 0x1edc2d6454590b2 0x4422efc59d10ae) (w 0x31d2088c5bf07ca 0x3ac27785bf8082 0x193e13480170006 0x97449588fd13f5)) (q (w 0x1a3236bc64f0082 0x1c9e3df8017053e 0x262399c9d1002d 0x278c470851d1b1e) (w 0x344135872705a2 0x5c32780e5053e 0x39636b87bf0e66 0x1112080c4e10201))) (q (q (w 0x2efc4d2444583e2 0x193e49589ac89c3 0x9a400b80030b7e 0x7c45768eae8daf) (w 0xbc432c858118a2 0x1f4c3e287a70fb2 0x18747478d530082 0x5c00185bf09c2)) (q (w 0x1b5c135826904ba 0x107c0908e868cb3 0x18746c38e8f0cb2 0x974134826b09c2) (w 0x4862df80170006 0x14f4449872d18dd 0x11f4495861f0b3a 0x9a431f8581135a)))) (q (q (q (w 0x16fc02080170006 0x1cac37b441f8242 0x18c42ae84450322 0x239423c861d0c3e) (w 0x16fc090841f09ba 0x486020801704ba 0x186c20a83750839 0x10760018b510c3a)) (q (w 0x1f4a1c9c3930af5 0x127a20fc7c51d66 0x3941088121083a 0x5c00185bf09c2) (w 0x396135826904ba 0x1f2c19584b90d45 0x175c3e287a70fb2 0x167400184e10c3a))) (q (q (w 0x1474624809a883b 0x35942a9869d09de 0x3945e080d1083a 0x16fc12e84ed05be) (w 0x9a400b8041059e 0x193c09082d104d6 0x16fc13480170006 0x39623986d88083)) (q (w 0x26a20ec9a50c39 0xcf41c9869d09de 0x361430f8a430aba 0x278c072841d0c66) (w 0xb442df804105fa 0x9a41358121059e 0x10600b800301a2 0x3aa04dc69b0f99)))))) (q (q (q (q (q (w 0xc0b784f7106a 0x97400b88fd0082 0x20d40c040e584d2 0xbf419889571cd2) (w 0x17408081808243 0x62c0e5861f01fe 0xbf419880030242 0x23f40728d6709e2)) (q (w 0x10400b825d04d2 0x427b80ea80bb 0xa7c001868d01cb 0x9a400b804109e2) (w 0x278c74080e481d7 0xc07582cf05a2 0x9a400b804109e2 0x1ccc34e80e481d7))) (q (q (w 0xc02083b901d6 0x27200bc269002e 0x64437880690306 0x13c4000803d0aa6) (w 0x2fac3d2403d8006 0x20f2020c79f0f3a 0x1a6421883f17d6 0x114c3ec87ff1d8d)) (q (w 0xee42ef804100d2 0x10627882a909ee 0x1a60f889771891 0x1a42ef89dd0081) (w 0x1bbc44987090e5a 0x9ac12e803d0a3a 0x14f427880010552 0x71c378403d9ace)))) (q (q (q (w 0x3960b782a50302 0x224c384872d0081 0x295c29880690dde 0xaa40b1853d054a) (w 0x106278800101ca 0x9ac02080830079 0x9ac5e0801704ba 0x24c44e1403d84ba)) (q (w 0xf40f5808b1d02 0xa9445181b8807b 0xc00b825d04d6 0xf44e5804199f6) (w 0x10201ec25d04d6 0x15a020c26b04ba 0x10600b8041044a 0x15c05381af14ad))) (q (q (w 0x39600b825d04d6 0x3912075c0170549 0x9ac07fc0eb1b32 0x16740e24101802e) (w 0x167429e88930e5a 0x48612e826b1782 0xf8c3ec87990c81 0x4846b387bf18be)) (q (w 0x6e45e0853100d2 0xc12e826b0326 0x394080818b007a 0xf600b82a50082) (w 0x9ac0c88cfb01fd 0xa92020c01704ba 0x8d42f2803d05da 0x62c134826b002e))))) (q (q (q (q (w 0x4f43df40698442 0x1a418e822101cb 0x359c48f8c8a80d3 0x62c12e826b0416) (w 0x1a4110800105f2 0x1f9c39887e280d3 0x280c29c813d0fd6 0x175c61680e9004a)) (q (w 0x1ba207fc9230002 0x27343ef87dd0e92 0x12a409e87e10fd2 0x160457e80ff134e) (w 0x4bc5cf89231d4e 0x359c068805d0302 0xcc433b81c30396 0x89c11d800105a6))) (q (q (w 0x97413582fd0322 0x97447d405d80d2 0x17418e806901ca 0x4060f6857881ff) (w 0x1a402e804101fd 0x1f32020c15d0f26 0x13dc018405d8c9a 0x1d3207fc4f300d3)) (q (w 0x12543ac41218c9a 0x25fa09ec4e90b96 0xa8a0aec22f045a 0x8bc614418384c2) (w 0x8ec0c341b9845a 0x61e0dc81910f7e 0x7160e18b7511b1 0x31d20f5c1b913dd)))) (q (q (q (w 0x7ac0c3426989ee 0x57c3df4187846a 0x57e3e681870372 0x61e3e689210cf9) (w 0x57e0dc87bf02be 0x61e3df8b5b030d 0x61c3e683570cf9 0x34ba0c3c1b90f7e)) (q (w 0x193440341eb8a3a 0x1392168c96d197e 0x164c7388d8109e6 0x140431d863d0736) (w 0xaa418585f910f6 0x57c0dc80011246 0x35c217415f830e 0xcc417e816e85a7))) (q (q (w 0xbb64d8861e82df 0xcc418682070cf5 0x19ba18ec2a10472 0xc4419843578bd6) (w 0x8cc4e0431182ee 0xf8e0bf83938472 0xef220ec9230d66 0xcdc1ce43bd8bf2)) (q (w 0x1256496833088a7 0x8ec198889914d5 0x371c2838abc89c3 0x57c0724187830e) (w 0x16fe34e84e58372 0x129a075c0eb0541 0x116421744a7803e 0x179653787d08bbf))))))) (q (q (q (q (q (q (w 0x168c318c18f193d 0x69c075464f9862 0x56e0ad87c48cb3 0x16720afc15f0b39) (w 0x3fc09e406380c6 0x107620e859c827b 0x2cea33dc33b0e5d 0x194c195467d8c92)) (q (w 0x1a8e32387fe8d1b 0x1e2236bc1750fdd 0x194c1b946d98c8e 0x9f613e866c86e7) (w 0xc72080c20b0201 0xcdc5ed431d82de 0x19a615a86688ca7 0x1eb2030cb5b00c1))) (q (q (w 0x193c2d0466d88fa 0x193e32286d48b43 0x266a36ac6471425 0x1744462472789b2) (w 0x195632a8a908ba3 0x1112301c47d0c05 0x192c6ff444595fa 0xc8c2ce832a8e57)) (q (w 0x1cbe32587388657 0x922398c6430ead 0x5ec70742498c92 0x113422b86cc82f7) (w 0x1cce2a9851a8c93 0xb5c4d3849d0b9d 0x132c5be449d85fa 0x4a60948ae48e73)))) (q (q (q (w 0xcf431e83b11971 0x17ac2a985511c02 0x1d364c387c08e93 0x269a3abce010c79) (w 0x6e407247698bae 0x238a02ec7d700ba 0x33243e946b78d6e 0x1e1432587808eef)) (q (w 0x1e26276805c8c97 0x16d20c3c1871451 0x73c1508941049a 0x19ac10c82170326) (w 0x1efc03c86410d2e 0x1f642df822f1452 0x1f2c0c3821789ce 0x1e9c27d8d290f12))) (q (q (w 0x34a20c3c05d02ee 0x5dc3d384fb042e 0x85e02e87890f96 0x160403c87230f85) (w 0x28a431f87bf0ba6 0xe0c10b832f045e 0x1f2c2df81870fa2 0x17427d8d290f12)) (q (w 0x16fc2ff805d0a0e 0x1e1c3218784830f 0xcbe1858bb2842f 0x85a2dac23f0839) (w 0x16fc46380791382 0x8d40c3823b0b6a 0x371c47e87be842f 0x85c32586b300f2))))) (q (q (q (q (w 0x85e0c385bf0b6a 0x1f4c3e787bb126d 0x1c6c2dac7c90fae 0x12540c981af0ec6) (w 0x1efc11384ef0322 0x85c2df83b918be 0x884463818700ba 0x16fc1dc8c5f0f7e)) (q (w 0x1f522e9c22d042f 0x12e40f485ff9b3e 0x226c35b87d905be 0x371c1988ae10f4e) (w 0x61c10b82390f1a 0x174c3df87cb0fae 0x8e44a8805d0f12 0x85e10b823f042e))) (q (q (w 0x174e40786431021 0x85c18f89190929 0xcc40c38235118e 0x61c198431f830e) (w 0x139c11d831f1832 0x61c11a823b1382 0xc7c3c68190863f 0x17611a823b00ba)) (q (w 0x1f5a18fc2f90661 0x16fa321c7cb12ce 0x1e9a325c05d169e 0x192a359c7c30a66) (w 0x25d424a46b7845a 0x22344a88217030e 0x1adc3df82178ec6 0x1745a3864b0472)))) (q (q (q (w 0x73c52046b78fb2 0x17420e82168e47 0x1ada02ec64b0472 0x61c02e87bf138e) (w 0x1b140c980ea80bb 0x8843df8b750432 0x1f640c5818f00ba 0x21720c3c6450d2e)) (q (w 0xa9446c867111ee 0x14ac287819301d6 0x1c741e985ab0a4e 0x19143288489030e) (w 0x63c2df83450a42 0x16fa0c3c05d120e 0x85e32286511206 0x26ec54e84cb0ef5))) (q (q (w 0x8843498b750d8a 0x241c0c382170466 0x16fc1dc818f0316 0x61e290865100ba) (w 0x91220ecd210b7d 0x19dc6b881c313b6 0x132e02e80eb05fa 0x7160c681c500b9)) (q (w 0x10740b78dc70322 0x12522d5c52100ba 0xcc4471828919be 0x61c2d5821702de) (w 0x61e099805d0a42 0x23d410bc33300b9 0x132e21184cb0b7e 0x174265892b02bd)))))) (q (q (q (q (q (w 0x132e0c882390322 0x13322d5c17f02bd 0x3904287851f0dfe 0x10f412682610a76) (w 0x348c68f8d9701a2 0x154422385ab0a02 0x2cfc5d6830b1c9a 0xee4265818d0bf2)) (q (w 0x108c328805d0b7e 0x71610b81c48847 0x5bc10bcdc70322 0x61c02e80e30846) (w 0x38c20e890681c7 0x16fc2778e1c81c7 0x61e269817f01c6 0x238c23482890c39))) (q (q (w 0xcc40b7885d1086 0x5bc483821700ba 0x4cc02e80e3030e 0x1efa071c6450ca2) (w 0x16fc110823318ba 0x365c2858a8e830f 0x6443df8bad1c9a 0xee40bf81c518be)) (q (w 0x61c3e6805d0b7e 0x85c3ec441d8fb2 0x1914328841d120e 0x2eb46c28040883b) (w 0x19dc6b881910e06 0x1f6417e81870386 0x1914071841d01d6 0x1ee2020c7d300ba)))) (q (q (q (w 0x1e34071c7bd0c8a 0x70c10b81910552 0x10402e816f120e 0x1040bb87a6830f) (w 0xe6c3bd441d830e 0x194420e82a90f6a 0x107602085bf0772 0x1ee40b9817718b1)) (q (w 0x1042df8187083a 0x23643498cb8830f 0x62c18782210466 0x107602e80eb031e) (w 0x16fc18883e31989 0x1622211c15f0082 0x16fc265c7d30c8a 0x108c0718177063a))) (q (q (w 0x1740c3815f0082 0x1f241df8a0e8083 0xa8c06885bf0082 0x187423484470502) (w 0xcc410381910512 0x347c3df875d00ba 0x64424a81930512 0x10402e8331040e)) (q (w 0x20fc508886081c7 0x111c50888f482bf 0x57c11c8e1f0b7e 0x72c30d85c5148a) (w 0xa9406888850542 0x1bcc22384690386 0x16fc020805d01c6 0x1f3c50887c881c7))))) (q (q (q (q (w 0x16fc69080e282bf 0x79c60440e38fa6 0x64411086c4830f 0x1745ba81c51c9a) (w 0x282439c863e863b 0x255c110820b15e2 0x337c0e185f90322 0xc4418e80eb05fa)) (q (w 0x18fa18ec05d01c6 0x6bc0bf86930a0e 0x3ac0b782fd0386 0x5be18e80e300ba) (w 0xee40bf8c5f0eb9 0xc762df87bf0082 0x64c18e83931571 0xc76071816f038a))) (q (q (w 0xc7420e83e30489 0xc76071816f038a 0x85c0c885f90121 0x5bc0e2831d0442) (w 0x6e4071c0e300ba 0x106071804101ca 0x2cc4008843d1a61 0xee415189530e52)) (q (w 0x8ec0c8805d0b7e 0x172008c041046a 0x42071c04109c2 0x1744a987291106) (w 0x46020822f09ca 0x7d4223846902bd 0x16fc068829f0522 0x8d40c8805d00c6)))) (q (q (q (w 0x10427280e30476 0x246415240118022 0x8bc3df8c5f0022 0x18c11f85bf0772) (w 0x10427280e300ba 0x1cec08888628023 0x13bc13440419356 0x38e118876c80bb)) (q (w 0x1f3449083b30fad 0x29542cd875281cb 0x1f341e780e50fa6 0x38cc1068ecc8223) (w 0x443e0415f94aa 0x57c490889282df 0x12c43e381110e02 0x4463e587cd0f4e))) (q (q (w 0x119c2198de10f85 0x1a8c36c85d70c3a 0x1f2c27787cd0962 0x443e282f109e6) (w 0x2d5c64d415f8f4e 0x2d941e787d307a2 0xae43e3815f088e 0x134407f81110fb2)) (q (w 0x1f2c27787cd09ee 0x2a920afc78b09e6 0x1f0432382f1055e 0xf3c51487d2838b) (w 0x57c0e287c516ca 0x4443ec82b90f8e 0x1e9c27b84d101fe 0x13cc3e584ef0f9a)))))))) (q (q (q (q (q (q (q (w 0x1f6436984470f16 0x1f2c3e684d10222 0x13bc27984f70f16 0x25ec4c0411181fe) (w 0x716547819082bf 0x30120afc15f1981 0x85e66e81910a9e 0x329c48589e51911)) (q (w 0x64446181e30202 0x16c210bc519042e 0x9a6528858f05c2 0xa460aa814d02ad) (w 0x1f2c3e682b90fb1 0x25dc16c429f8f16 0x13c0a942b99812 0x10da096c131025a))) (q (q (w 0xe7c1db42e1860e 0xed41d78576863b 0xe7e4bb81308727 0xa421d7c1c30549) (w 0x4c2148c155025a 0x78410f413180aa 0x35643e941e19802 0x1f5c3a68761110e)) (q (w 0x1d343eb43b38f9e 0x1f3c6ac87d6877f 0x10766e28bb487c7 0x1f421f1c8a507c5) (w 0x10f63e584238fda 0x1812233cc0f0321 0x83452a4417882e 0xe0c2b5420d9c66)))) (q (q (q (w 0x125627788c888d3 0xf3e3e383cf1229 0x13bc27b84950f9a 0x1f0c08d8c1c892b) (w 0x324a266c7c70f96 0xa7a269cc7907a2 0x6144b144e19966 0x2a3c0a28bac89cb)) (q (w 0x21e20a2c49501fe 0x17cc43c4589970a 0x5141c8459b8bde 0x191c326859b0b12) (w 0x12540c680ff09de 0x26443ec41459846 0x34322c4c49501fe 0x5cc3d9417982f2))) (q (q (w 0x19cc15a81211a1e 0xcc40aa81790f4a 0xa242cd8801106e 0x16242eb85ef0be6) (w 0x125427784f309ee 0x57400041219846 0x13bc27984f7053e 0x17bc09086211846)) (q (w 0x1254144833102aa 0xa7c26f8c8082bb 0x39920bcc6210f8e 0x1e0c1988155088e) (w 0x4840bc8b650866 0x13dc27984ef1846 0x8fc3bc4179892a 0x13dc41483d1195a))))) (q (q (q (q (w 0x227a26fc4f31846 0x137a2c4c26505ee 0x125463185890d66 0x5e4090814509e6) (w 0x8c402e412182ba 0x43202ec4ef0002 0x42a0a2c1030876 0xa0c2e784330882)) (q (w 0x51624a81450516 0x34443b9819b0ee1 0x13dc0aec7c707a2 0x18520bcc1211846) (w 0x173c1fb8481050e 0x1254279817904ca 0x484277805d030a 0x41c237803a82f3))) (q (q (w 0x338430a8aff000a 0xa2c142818d09e6 0x5140bc815d0512 0x614611849509ee) (w 0x17609084ef00ba 0x1f64083cb030f85 0x1eac178881082bb 0x17408841799266)) (q (w 0x4462f98cf880bb 0x1f12219c12d0299 0x10cc0aa843b82ba 0x994141828104ce) (w 0x174088812109e6 0x2762237c0ff092a 0x320a26fcb6b07be 0xa7c000890f03da)))) (q (q (q (w 0xb5c16a810f09be 0x1f1404d815d05fe 0x444237859d0f96 0x1254090805d01fe) (w 0xa7e27b84f309de 0x17d40378e130289 0x11bc3c185cf02a6 0x32cc0638c0702aa)) (q (w 0x1742778121053e 0x31c24080ff092a 0x17414f81551966 0x17624a84ef0242) (w 0x17413084410545 0x17cc27040ff892a 0x3a0c07f85cf14b6 0x125402e801104c2))) (q (q (w 0x87a02ec4f309de 0x335c2bf40ff88c2 0x2b0c28641218aee 0x170412688ea828b) (w 0xa7e2d9850f0a3a 0x20c2220c6b51ac5 0xe405444618b16 0x105620a8bb688df)) (q (w 0x11aa240c227180d 0x14f4728446b8bde 0x206c5088812892b 0xafc3eb44df8b3a) (w 0x162e6a384e18f16 0x166e3d382e514f9 0x10c429583e7032d 0x1a7c50883450c1a)))))) (q (q (q (q (q (w 0x13320cbc7610e32 0x16ae2d987cf0a2a 0x16fe17e830702ad 0x1f1408fc59d023d) (w 0xabc27784a28c1b 0x33544d444a38f82 0x1f44325ca0b11e6 0xfc22c8a108c9b)) (q (w 0xbfc6f546718f92 0x37aa339c22d02ae 0x9742514677831a 0x1f142ce878b049a) (w 0x128e6f5822d1966 0x31443ec84dd0e69 0x13c418e46b38b02 0x14f44a5431d80de))) (q (q (w 0x25142b685ad1276 0x147c5058763132e 0x1fb434e46b78fa2 0x217c09287cb039e) (w 0x73c10e86b30d6e 0x167465984a305aa 0x8c41168deb0fa6 0x128e33986770fa2)) (q (w 0x1f040c982af0dd5 0x1f14126825d010a 0x47416a80090b3a 0x2fdc57e822d1bd6) (w 0xb0410884a3116e 0x55a251c6730f16 0x1932251c4a3045a 0x1f6417887d30b3a)))) (q (q (q (w 0x2582326c22d0f8a 0x1cec2de86739c12 0x93413287d51416 0x34dc16a89f10a1e) (w 0xb04108864d116e 0x1c9a2dec22d0b3a 0xb544f887570506 0x19361608211116e)) (q (w 0x73c4c785810fd9 0xa2c4f885fd0e4e 0x1f4433783d710f6 0x16f427687cb0c9a) (w 0x88c118822d0b3a 0x16f627887c71bd6 0x1f642ce82df0c95 0x1f443e9822d0602))) (q (q (w 0x334a2fec2311bd6 0x1f5c6cf87d51b42 0x43c7048d9d0b3a 0xc043ec85fd17be) (w 0x16f416f82810512 0x8b43d38c7f1bd6 0x364a140c6770946 0x37ac16a80090fb6)) (q (w 0x22dc57e8c1b0462 0x1f322dec2c10422 0xc9423e89a909fe 0x40c0688299077e) (w 0xb447986651732 0x1f040048a0b0ec2 0x554126825d04c6 0x98e06387c50b3a))))) (q (q (q (q (w 0x15b449d8df50f9d 0x282c3f689970f8e 0x38da27fc7d10a3e 0xbbc39587c907ce) (w 0x1d3430684f713b2 0x13c43eb8d6d0136 0x15bc2878387182a 0x25143a587c70ada)) (q (w 0x1d8c44987ed132e 0x8b43e2859d1416 0x31443e982770fa2 0x19dc22f85bd0fb2) (w 0x13fc00587cb0502 0x49408e87cb0012 0xb5416b81cf021e 0x16743e98c5104c6))) (q (q (w 0x16f43e887d9045a 0xa0433b845f15f6 0x2e6f582310946 0x225a131c5d70c9d) (w 0x175c22380e1077e 0x1674146810d0206 0x289213bc87b0fae 0x1f041df810301a2)) (q (w 0x9dc146c24d04ba 0x2bec2ce811d0012 0x9de22f887b018e 0x21ec13b828d1b5d) (w 0x9de063845f0b3a 0x2408180230109 0xb0410888b71836 0x8b4118809704ee)))) (q (q (q (w 0x37ac063845f15f6 0x128c33b82810016 0x19c43c5400b82aa 0x25e01484e6810b) (w 0x1f4c58f88f3121d 0x1e9c47287d90952 0x187a13bc7c517da 0x1d6a140c54b082a)) (q (w 0xbc42ce847d02ae 0x2fb43d380110f8a 0x2f32146c8e50fb2 0xbc42ce890f11e6) (w 0xa343d380110f8a 0x23943ec8bed0952 0x1f141788d9e851b 0x1f643d382c18022))) (q (q (w 0x98466d43878fae 0x162c1fd44159b2e 0x1cdc6f0825904d6 0x18b460f85d70f86) (w 0x224c48787550d5a 0x16743e584150f7e 0x1f643d387c505e2 0x1f5460e827703d2)) (q (w 0x23945f6828d070e 0xa3600884a9098e 0x1f141c3c2f1023d 0x23945f687d90f4e) (w 0x1e9a146c28d0022 0x23943ec8323070e 0x7a44f383bf17da 0x3074191827711ca))))))) (q (q (q (q (q (q (w 0xbdc1754277851a 0x15a2175c2350322 0x282c20e87551226 0x1f0c1748dc51126) (w 0x12a404b823b05d6 0x23943ec84c70f96 0x30742d98bed0f4e 0x9de13b87c503d2)) (q (w 0x13c43e3843916b1 0x193c50585d7132e 0x7a413b87d30c8a 0x131c3e584a9183a) (w 0x2e2213bc8e50fb2 0x224c2eb89610e5a 0x12a43e88c510c9e 0x1f4c32282770faa))) (q (q (w 0x1a82175c8e50fb2 0xf9403243879b8a 0x170c556850f0b76 0x1cc416f8581088a) (w 0x12a43eb89611b3e 0x244c55387c30e76 0x224c3aa87d51416 0x190433584c70f96)) (q (w 0x1f643e9864509e2 0x2fb43d3827711ca 0xeec24642eb85d6 0x1f2401f83e50862) (w 0xbc43e284ef1456 0x13c43e384a905be 0x282c48988b50dda 0x191426387cb0faa)))) (q (q (q (w 0xa3413b88e50fb2 0x18721ddcbed0f4e 0xeec31685d70a0a 0x1914449875505d6) (w 0x12a447287d90fa6 0x1f5c25485fe85d7 0x1f6417582770502 0xf945e243bb91ca)) (q (w 0x5f43c580650873 0xb7c17887c50662 0x1f5c27389610776 0x9dc3ea82eb0502) (w 0x131c3e5828d0f82 0x2fb43d388e50fb2 0x1cc42c0856084ef 0x1f5c13b87d90952))) (q (q (w 0x1f4a140c7d511ca 0x1e2c15a828107c6 0x258427387d704ee 0xa063e087d511ca) (w 0xb7c1788a2b0f89 0x12a414087d51b3e 0x1f5c5f687a70fb2 0x12a43eb82c111ca)) (q (w 0x2fb43d388e50fb2 0x141c5de42818faa 0xa06282828111ca 0x244c3178aab0919) (w 0x224c5058b590eaa 0x13bc27887c907ca 0x1f5426387cb0952 0xbc42ce82770a3a))))) (q (q (q (q (w 0x2fb43d382810f8a 0x1d8a140c8e50fb2 0x1eec146c50f16da 0x2c8c27885770a7a) (w 0xcec1d883ab123a 0x239404b87cf098e 0x13bc3e482810b66 0x14f414642c184ee)) (q (w 0x13c430c87bb027a 0x25c3e782c11362 0x1f2414085b311ca 0x1f12146c27709de) (w 0x2a8c160c2f11452 0x12a414685d70bde 0x25c5f687a70fb2 0xa3614085b311ca))) (q (q (w 0x173c3e182650581 0x16042078be50c5e 0x1e9c3298561067a 0x25c14688930eaa) (w 0x1f6413b82810b66 0x25e2548bed11ca 0x1f0a160c51b0279 0x2f6c19e42eb8a66)) (q (w 0x9dc14680970836 0x150434382f2812f 0x1f244b9800f0a2e 0x1f042d987c70062) (w 0x13c417887c50022 0xba43e183c70f7e 0x193c316833d0fa2 0x131c25485d70836)))) (q (q (q (w 0x9dc3e78bed0f4e 0x1d8c38d88930eaa 0x23943ec87d30c8a 0x1a2018c281012e) (w 0x1c1a034c281098e 0x24dc29687d70a1e 0xbce147819d051b 0xbac6f082591bc9)) (q (w 0x131c3e582f30f82 0x9dc3e78bed0f4e 0x1f4c32287630e36 0xc404b88e50fb2) (w 0x96419e42eb8502 0x96629987c3078e 0xf341c2809f19a1 0x100c1e983c10eda))) (q (q (w 0xf1c455833d00ea 0x124402689b280eb 0x107453e8be503f6 0x1d43e182e91b8a) (w 0xa340c981990342 0xbac3df82590f82 0x1f2427887c70f76 0x131c3e584a900d2)) (q (w 0x1be436e8bed0f4e 0x1d5413b87cf126a 0x1c6c320866b1126 0x1f643e986450ec6) (w 0xc4140809711ca 0xc414082770582 0x2e9407c84308063 0x146c61f404d87ca)))))) (q (q (q (q (q (w 0x26c45d285930faa 0x1f243e5844708e6 0xc8c2ce8a9080d3 0x32dc04287d680eb) (w 0x27e1858a2a812f 0x6344f6846f11c9 0x3e626c84d509ba 0x21b20cccb4f0d39)) (q (w 0x7ee40e87fb12fa 0x207c40d8d591045 0x1674449874b1522 0x9de1a28d5684b3) (w 0x13c44148e2f1375 0xa0424b84668503 0x11bc0c84281975a 0xf5c09382d4851b))) (q (q (w 0x1852093c30104ca 0x2a4086893f018a 0x73c667857a8583 0xb2c126837d0faa) (w 0x12441ef83e51542 0x2f2c08982e50b36 0x12a43d387c30f8a 0x2fda165c6bb0d56)) (q (w 0x2a2174c2291c02 0x3a2408782e90486 0x1f541f28b59162e 0x63c05442438b3a) (w 0xbae381861485d3 0xa34085830104ca 0x13b4278824305d2 0x141c26a84dd0952)))) (q (q (q (w 0x13bc3e48cd30a0a 0x173c74542438062 0xa2c49f80c507f6 0x44c3e4810d0152) (w 0x13bc3d382430f86 0x135426e84a909da 0x334c2ce85050a0e 0xb2c35c8c388487)) (q (w 0x1f143d3859d0f86 0x2a414382c08517 0x2f408640a9821a 0x44c17286790272) (w 0x1f1405487c30596 0x13bc27887c90f4e 0x141c26a84a909da 0x90c0ad8cd30a0a))) (q (q (w 0xb2c4ac40a989ba 0x16743d387c50f86 0xd4145876c817b 0x2a466984dd09e2) (w 0x43647284ef0f92 0x13740ad80350061 0x354407883768273 0x63c1808615127e)) (q (w 0x22c463886f68487 0x14141bb861f01e2 0x79418280cf06f2 0xbc00382430322) (w 0x13bc26a84d90a0e 0xc426e803909da 0x2a42067c0a9021a 0x167430f8943077e))))) (q (q (q (q (w 0x43428280cf0012 0xc401783790272 0x2d3a017c7c50152 0x64411980a9846a) (w 0xbc04f87c701f2 0xcc2017c50709e2 0x2a643ea40cf861e 0x37141c38a2113b2)) (q (w 0x26dc2b387c3196e 0xad416f86350c6e 0x64437987d70662 0x1f043c587cb0952) (w 0xfc3e48dc70022 0x13b427780cf0022 0x141c26c84d509ba 0x1f0a067c02f0a0a))) (q (q (w 0x3a240878113161e 0x6443ea83e516b2 0x13bc27887c90f4e 0x167426e84a909da) (w 0x3e627687cb019e 0x1d415f83fd0fad 0x55c07c878b0f8a 0x3e626e802f019e)) (q (w 0x138c1008a350f9d 0x1f5c22c84d909aa 0x55c3c587c507fa 0x33c27787c9005e) (w 0x2a5c44b410d89ba 0x2f4135810d16b2 0xff43eb8459057e 0x13740ab859d0952)))) (q (q (q (w 0x13bc3e484ed0f96 0x33c3e2802f0f16 0x18d4052410d89e2 0x265c12685d50b9e) (w 0xe0c5058a2507be 0x1f2c25487d116b2 0x157448d41138f8e 0x21604287ce8273)) (q (w 0x1f0405e81130402 0x1f5c086874d007e 0x55c2ce85050272 0x1f2c26e802f019e) (w 0x1f1c27787c909da 0x9f2086c03109e2 0x2943ac411389e2 0x282c44b89970bae))) (q (q (w 0xc1408987d10706 0x135422c82bf017a 0x1f2c26e81570b3a 0x1f1c27787c909da) (w 0x33c3e2802f0f16 0x24043eb40a589e2 0x14140868191014a 0xabc03a40a581f2)) (q (w 0x55c3c587c50f82 0x3e626e802f019e 0xa9c0e781ed0dc9 0x3e412e82eb05aa) (w 0x33c2ce84dd09da 0x234a07cc0a50602 0x1fea086c8b50df2 0x16043fa87f10fda))))))))) (q (q (q (q (q (q (q (q (w 0x16740fe812f0532 0xb640e78bad049a 0x1aa4086810f1b5e 0xfc180859d0c82) (w 0x4343e441138f92 0x44c12e8daf021e 0x141427684ef09e2 0x29401780cf0b3a)) (q (w 0x22f43b3411381f2 0x3e408985f304ca 0x2940c784ef0602 0x2f605e87ca81f3) (w 0x29605285051759 0x1f143eb82bf0179 0x1f2405281570f16 0x137401780cf01f2))) (q (q (w 0xbe27684ef09e2 0x2cc2052c66d0a19 0xd1451c40bd88fa 0x1f0a067c847109e) (w 0x1f140ad859d1816 0x7645da40f98f4e 0x1efc55e87d10227 0x1674017823119ce)) (q (w 0xb9427687cb1b8a 0x3e43e287a70f86 0x1f412b87d4825f 0x1a1c0cb82190b56) (w 0xa8432e80d10326 0x1f5c1df82bd0546 0x74419382790c06 0x1a5c392824d03ae)))) (q (q (q (w 0x28845da81570d86 0x1f2475986410ec6 0x13c43e3859d09de 0xb9427687cb1b8a) (w 0x1f1407c87a70f86 0x37aa03ec12f0fa6 0x124c1ef85cf0be6 0x22d437c8c1d0706)) (q (w 0x2b746f541398b3a 0x1f4c3eb8a390a1e 0x2eb418b41978f9e 0x38cc1068a5500d2) (w 0x1f2409c87bb032e 0x4bc07c84f10f8e 0x1d8438c88b50dda 0x1f2c6e28a21049a))) (q (q (w 0x1f143d387c305ca 0xbc03e87bf0b3a 0x12f209cc4ef09da 0x1a3449881570102) (w 0xdf42bf851d053e 0xf9471a84930f82 0x1efc09c87d511a6 0x1be4361873d039e)) (q (w 0x19043b08bb500fa 0x13c409787d3116a 0x1f2c6e2859d0f92 0x1f143d387c305ca) (w 0x1f627784ed01f2 0xb2207ccabd1435 0x9cc335803f10ee 0x234c28f86fb0dea))))) (q (q (q (q (w 0x13c419080f9025f 0x13b43e583e5005e 0x1f5412984ef0f92 0x3e600887c10f86) (w 0x1f2c1f284f1025d 0x94c27787c909da 0x443e087c30faa 0x23a41d48190825f)) (q (w 0x124a04fc02f013e 0x1abc37a82cd0e46 0x4404f803f04e6 0x94c27787c907ca) (w 0x17e44d88b52813f 0x18fc31e8b370b26 0x124c65b82df06fa 0x19ac37c8a0b0592))) (q (q (w 0xab43a0873f0e76 0x3e4097809f0a1e 0x13b43e583e5005e 0x1f5412984ef0f92) (w 0x27e00887c10f86 0x1cec62085d70dfd 0x19a421887d70dce 0x1f2c1f2878b007e)) (q (w 0x1f0c27787c909da 0x19b451e40f98f82 0x1f54008802f01f2 0x1f0c6e2809f0f76) (w 0x1f2403e84ed0f96 0x29ba07cc4f109de 0x1f2c3e888d3157e 0x27c3e780f90faa)))) (q (q (q (w 0x1f2427887d504a6 0x1f400887c109de 0x13b43e587c31b8a 0xbc55e8a28813f) (w 0x29cc2eb88a681f3 0x111c23e89ed0fae 0x1f3c017817d0a1a 0x4be07c87d303d2)) (q (w 0x111c5088b75196d 0xfc27887c70f92 0x7a43e780f9025e 0x25a09cc4ef0022) (w 0x13bc09781391202 0x1f3c27887c70022 0x172204bc0f903d2 0x16040c882df044e))) (q (q (w 0x1f0c31c8b670c7a 0x3207cc7d1065e 0x6244d984b70e16 0x93c0ee81d51542) (w 0x2ed436e86ed0df2 0x159c65b88b51442 0xc3c3198191037a 0x13bc3e187c905be)) (q (w 0x1f441c180110f82 0x13c43e384ed0f96 0x28a465b412f8fae 0x89c3df81d90fda) (w 0x1f0c27887c70f96 0x18fc2c087d109da 0x4bc31f86a7005e 0x1f441c180f90bd6)))))) (q (q (q (q (q (w 0x371404f832f012e 0x1f2c3d387c70f86 0x1f401784ed09e2 0x25e01788e680fb) (w 0x146469781a51bf1 0x3e64d88900813f 0x1d94097c5131695 0x1c4c262840b089a)) (q (w 0xe1432b865f0dfa 0xf94249848f06fe 0x170209cc0d501a6 0xf943b285130bc6) (w 0x65e32480110b3a 0x65c1bf83a70919 0x45c03d86610e26 0x4cc27d86210272))) (q (q (w 0xf9427887c700fa 0x3442ce84ed0f96 0x1f243c580d501a6 0x243c39d86f909de) (w 0x178c4d541398022 0x1bf41d384c50816 0x1d4446981170cae 0x13ec31081390aca)) (q (w 0x13c43e3807d0266 0x1f5427687cb07ca 0x34c06880110b3a 0x13bc3e4878b01aa) (w 0x147c59441398df2 0x313c5aa85f7067a 0xccc5d6819116ce 0x1f5c223833f0f76)))) (q (q (q (w 0x1bb46bc8ba30862 0x442ce88b50272 0x1f043c587d507ca 0xbc27684f10f96) (w 0x4e603e84ef0f92 0x65e3eb82bf05e9 0x7465b3820d0bae 0x65e2eb85eb032d)) (q (w 0xf7c50287bb0861 0x13c43ac85cb0cf6 0x15ac28784ed09de 0x13b43e587d10706) (w 0x13c448789970f8e 0xbc31c85810022 0x1eec2ef87d683af 0x75c53981e901f2))) (q (q (w 0x3441d741d789e2 0x7440c8819703ae 0x16743e288b50dda 0x1f243e0878b0022) (w 0x1f409c811109de 0xc544734139805e 0x1f5a0cbc07d005e 0x1d84443878b0992)) (q (w 0xcd20e8c59d0f22 0x153c3a18a830742 0xda420485390bce 0xf7c218842d067e) (w 0x175c00d85cf0a36 0x934127819303a2 0x18843c88a250536 0x190435485b3051e))))) (q (q (q (q (w 0x25ac2ce88b50dda 0x17ac03f801a83a3 0x3e200dc28f03a2 0x1fe0178a550b26) (w 0x1f5c34e859d0109 0x644147801b00fe 0xc440178111032e 0x13bc3e4813900fa)) (q (w 0x65c0c8801b03d2 0x1f401781110622 0x6e27787c90272 0x167451282530fa9) (w 0x4e44b5879100ff 0xc4400d84ef0f92 0xabc3d0408580fa 0x1e5c157881681f3))) (q (q (w 0x74462087d483a3 0x25ac487807f0e76 0x4e427787c909da 0x175c03e83110036) (w 0x11745d180f883af 0x22d403f86ed03a2 0x16740eb861d088e 0x25ac00d80850622)) (q (w 0x13bc3e484ed0272 0x1d7c00dc7c300fa 0x3584082407f80fa 0x1c058820f00e2) (w 0x324219814d02a6 0x21630088ed0676 0x54c4a4806f06d5 0x1f400d8171005e)))) (q (q (q (w 0x25b453b85388163 0x221c10c825b0326 0xd7c32087610d2e 0x14340a784471c2e) (w 0x13bc2d18337076a 0x175c2ce817109da 0x3262788c5f0422 0x1fc06485991c4d)) (q (w 0x6c0b8863d0c7e 0x53a064c07d005e 0x11ec1af83b51c2e 0x8ac28685390b46) (w 0x3243df81a50396 0x5c427684ef09e2 0xbc31f807d0036 0x14640238c2e8193))) (q (q (w 0x333427784f10192 0x6c0b889490186 0xbc31e85f100fa 0x36cc07e850c808f) (w 0x6c07e888e8193 0x1efc28684f118be 0x333428d8c2f0192 0x1a5c2f889490186)) (q (w 0x1fc2ce80470c82 0x18f404281970322 0x1f400d81710c7e 0x15fa064c4ed005e) (w 0x53c5e4807100a2 0x64c2da40f9873e 0x1c40a740fd8542 0x42c07880031c2e))))))) (q (q (q (q (q (q (w 0x27b419e803901fa 0x16342c980f90b8a 0x13c43b087190192 0x30c2f8807f0b3a) (w 0x65c0c880471292 0x5c431f863d010a 0x13b4017807d0036 0x3034098403989de)) (q (w 0xdac1da809d029e 0x65c0c880390066 0x5c401784ed0c7e 0x14e201cc07d0036) (w 0x146c0e581c30042 0xcec1da8759013a 0x13c4319836b066e 0x5c401784ed09de))) (q (q (w 0x8600d803300fa 0xc7404e8059076d 0x13b4010836b00de 0xcc03e8171005e) (w 0x28641d940218036 0x27402c82290126 0x1bc04f85d7076e 0x13c42528a730b26)) (q (w 0x167403e8171005e 0x11e00d803300fe 0xdaa038c02f06d5 0x6c0178021008e) (w 0x27b2010c07d062a 0xbc28685670b32 0x11e03e801b02e2 0xc540c880210332)))) (q (q (q (w 0x642010c07d0072 0x1f401c8315008e 0x5c401780a4808f 0x216010807d0036) (w 0x9d405b80ad0295 0xfa45438a0e813f 0x2572052c8b50dda 0x75462080db0bb6)) (q (w 0x1f0408a81170fda 0x1f543eb88d30fa2 0x34415187cb0f86 0x1434223809f014a) (w 0x2a0c2c08337076a 0xbc2788601131e 0x167403e801b02e2 0x1cec48980470d3a))) (q (q (w 0x1f2403f84ed121e 0x21428f81bd09de 0x11d428640218042 0x6c0b8802f0042) (w 0xe418a819100fa 0x31c058402180fa 0x1f400d818f0626 0xe470780208073)) (q (w 0x1f400d8171005e 0xd1447a84608037 0xe60da88708043 0x10c414a852b0f9d) (w 0x8401c83e51356 0x1c643e4817b15ea 0x22d43b080eb0dda 0x175c2ce853d038e))))) (q (q (q (q (w 0x1874101861f0d3a 0x13bc2788a4316ae 0x13b401782810036 0x14340ba8b4e8043) (w 0x187c2ac869d0073 0xbc00d8b450322 0x1f659c810c808f 0x18cc19e8ad10131)) (q (w 0x134194407f8bee 0x1e2c3ea87c50f76 0x1fc31f82df0f96 0x1f2401f86ed0d86) (w 0x71c07588b50c82 0x13bc27885530aba 0x1674276801b005e 0x1eec312404d82ae))) (q (q (w 0x187a03fc7cb0faa 0x644010861d009a 0xbc00d8b451202 0x1d2428d4021808e) (w 0x17ac61f8dbb0dfe 0x11e00d84ed09de 0x1f2401f86ed07d1 0x154c0e380eb116a)) (q (w 0x1f243dd8068809b 0x167427888b50dda 0x13bc276801b0406 0x26c42c9851e80d3) (w 0x11e427880691496 0x11f42398047009a 0x6c101859d088e 0x91a034c4ef09da)))) (q (q (q (w 0x13423c8a4b0a1e 0x2fa042c44708fa 0xa8c12682cf0af2 0x1bb429480d1007e) (w 0x18fc042851d116a 0x13430d85d700d2 0x167401784ef09e2 0x11f4223801b0406)) (q (w 0x1a742768473008e 0x2d140c882030042 0x2d3a010c01b005e 0x1a343e240478452) (w 0xb6416f85bf009b 0x15ec2c9836b00aa 0x23c68e809300b2 0x6c34e8047005e))) (q (q (w 0x167444986b909e2 0x210419d807080b3 0x15546cc834b0612 0x13bc010801b09e2) (w 0x55416f804c80d3 0xce4300850d0c7a 0xbc278835f1392 0x13bc2ce88930d72)) (q (w 0x1a46b4800880e3 0x1a600d81a90a72 0xdc04e850906f5 0x56c3ad8464806f) (w 0x142421040858b3a 0x23e1b58ddd0196 0x72c04280370696 0xb6416f83070c66)))))) (q (q (q (q (q (w 0x1c4bb80530802 0x15e45288c090afe 0x11c03880690a3a 0x13bc01084f10d3a) (w 0xbc00d819100b2 0x941d7405989da 0x2160e5853880d3 0x302428e81a700d2)) (q (w 0x16427684f10006 0x2df457b40598322 0x1a3c29c4069800a 0x2662788555006e) (w 0x23c026c15b0099 0x164c31980990696 0x1544bb86cf0a3a 0x100457b812b009e))) (q (q (w 0x190434b88930d72 0x1a403882df0b3a 0x1efc02c898b060e 0x1a740178191008e) (w 0x84276801b09de 0x10842848ddc809f 0xe64039857b0c66 0xbc27684f10676)) (q (w 0xda039c01b060e 0x263c1a581cd0aaa 0x2e4026803780e6 0x1a74023802f0156) (w 0x842ce88930d72 0x147400d830705be 0x13b427880071812 0x11c0178036809b)))) (q (q (q (w 0x6c18380210d3a 0x13b42788c090a3a 0x17043468a5c806f 0x2b401b87d502b6) (w 0x13416e824d0176 0x1c60480930a1e 0xc1c0348071009e 0x1643e4898b05be)) (q (w 0x644023890f0e76 0x13c400d869d005e 0x13b42ce88930d72 0xde3e984ef0042) (w 0xdc00882fd1315 0x292a01bc01b005e 0x13627784f10396 0x2194027cc870f9d))) (q (q (w 0x13402787d680b3 0x1f4c2ce88930e5a 0x16042b986010672 0xbc0c8863f0c7a) (w 0xefa026c021006e 0x1f142ce83270542 0xb7c16782150326 0x1efc35c8697009a)) (q (w 0x11c2ce88930c82 0x6c010869d0322 0x1902026c037039e 0x5fc62f8c2b0eee) (w 0x13417e83310f7e 0x6440238037039e 0x1a74010801b09e2 0xcc40bf8244806f))))) (q (q (q (q (w 0x34941508058808f 0x1a5c3e982150326 0x224c32087bf0e5a 0x7b42b980470b3a) (w 0xc042c082d5039e 0xdc0c68735151e 0xde010801b005e 0x11e42587ed10d1)) (q (w 0x2122026c59d0845 0x20e442680cf1b7a 0x158c5258047009a 0x27c40c68337039e) (w 0x18f45cf85810b46 0x1d8438c851f0c7e 0x167421e40478b3a 0x13e34687d2809b))) (q (q (w 0x1f1444980598d72 0xb7c038c59d093e 0x23e16f841e80e7 0x24a039c02f00e5) (w 0x8a403482dd00aa 0x13404e82a3039e 0x2942c083b501a2 0x111c56689ed08f6)) (q (w 0x55c0ad803300e6 0x147c3e4808f02aa 0x11c18383010322 0xdc2ce802f0036) (w 0x13bc27680210d3a 0x34424c404d89e2 0xcc0e581031496 0x56c4dc40338a3e)))) (q (q (q (w 0xcec242893f0066 0x142456685a3066e 0xc1c1808191088e 0xbc00d804705be) (w 0x8434e80370b3a 0x93427884ef09da 0x16744dc4033809a 0xb7c0198070809b)) (q (w 0x13b400d84f1008e 0x8401b869d09de 0x1ddc03e4033805e 0x36bc3b3810f045a) (w 0x2e7c19b833b151e 0x2a7417e87c90b42 0x1a7401b80330022 0x6c01784ed09e2))) (q (q (w 0x712019c4ef0042 0x1d9a01bc02f0476 0xcc00d8037045e 0x43c46987c8806f) (w 0x244c00d84f105ae 0x13bc2768037121e 0x20f4503886a808f 0x1562ce87cb0fda)) (q (w 0x209c4148a071065 0x2d2450280be80d3 0x2a3c0348055039e 0x13c4023824d038a) (w 0x18fc2c0851f0036 0x1674017863d0bae 0x13bc01984ed006e 0x213c5468796806f)))))))) (q (q (q (q (w 0x11e2ce8839102e 0x1560ab836b02b5 0x167416f87c50eb6 0x6c01b82fd060e) (w 0x8401780331626 0xce0178033131a 0xde02a859d1d51 0xbc00d82fd060e)) (q (w 0x15600d82fd0f8a 0x64402a85990acd 0x16d202ac01b0602 0xa840c980590e2e) (w 0x13bc278826b06de 0xbf42ce80550982 0xcc16f83010322 0xefa02cc01b0042))) (q (q (w 0x16743eb889706de 0x1f4c44887ce80d3 0x1a43b088870fae 0x55428684470b3a) (w 0x644019802100b2 0x15400d82fd0602 0x1f1401786390bae 0x307202ac01b05fa)) (q (w 0x1f2c3b1872508d2 0x18cc3ac850f0a36 0xcec02a85810b26 0x1674276803309de) (w 0x15634e801b05fa 0x1f5c02cc7bb198d 0x15401b40698fa6 0xbc00d82fd060e)))) (q (q (q (w 0x6c17e87c4806f 0x8ec4204037806e 0x64402ac23909e2 0xcc01b863d0be6) (w 0x1c345b44071805e 0x1f4c3e78667077e 0xe22039c7d7183a 0x55433f407d84d6)) (q (w 0x30743e980730f9e 0x15942c681f10fae 0x18fc2c080710f8a 0x6c0108033006e) (w 0x171415c4073805e 0x13c4039808f85aa 0xdc31e801b09da 0x124a039c033005e))) (q (q (w 0x225c5128913084e 0x1d343e08383121e 0x1f242ce87cb0fae 0x13bc276869d0fa2) (w 0xb6408782d5049a 0xbc01b863d0bae 0x6c010807100e6 0x1604276843c8043)) (w 0xbc31f869d0b3a 0x840e7807100e6 0x21806e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033811097),(5,102816082436129),(6,103375480398456633684475911),(7,108202698242195238399959087),(8,1581239),(9,846849518089030855946956030024),(10,130868802688602808906743815),(11,1121499123834839191),(12,8707921672960839467182),(13,16980385978),(14,824254950485975175),(16,139103321899180),(20,1121528813466951794),(24,15101305032),(25,139104463102124),(27,139103321956524),(28,8855450586257518993487),(30,9298280512273448853643),(31,117659959230487),(32,69290918202838283242896288751320490034),(34,113643491624268673533354039),(35,931005870987166365753912754266),(37,9298276038911934242894),(38,12885393440),(39,1441283826516459552),(42,15101075625),(43,842273747377684630),(44,108207347285591268805853271),(46,1990871),(48,9335174030111171772494),(49,1121528813467213953),(50,1843286),(51,126455515504777),(52,108208011521560239305146455),(53,9298212975316300472413),(58,4362534944),(61,1824007880823758854),(62,8966099507908252721308),(63,103372086837130244748140566),(66,127006881947814),(71,606664070164329536047505957034),(72,136905574064289),(75,139103321948333),(77,138553499271261),(80,1098993770350174322),(81,846853145309220565352855535686),(83,842269349196906635),(84,106114483093583),(89,136343804370976),(94,1121528813870391449),(95,8929278100444950724658),(96,16913399937),(111,139104933027954),(113,16174669840),(114,12987624843750588809241),(117,136901748514982),(118,1099011912359174291),(119,8929066404873044705419),(127,932341341542989970),(128,1058470169796796589),(131,102262970523680),(136,1139544311152943261),(137,4722848401019082498074),(140,16107921505),(141,109411734719758510718410799),(143,105557478834232),(144,1058470170803470504),(145,102814874558598),(147,626471413319597515073155195061),(148,986391134678147211),(150,544759510679549847462451773586),(151,106994657924858337414660178),(157,71032730812568866141888668),(158,134156727894237),(161,8154168030943002083464),(162,584378731273543600310540943520),(164,56825306493165181198278796),(171,105563586494497),(172,1139544308938367133),(173,105563586428961),(174,138550947880992),(175,71032730812578761746538665),(177,123155504037921),(178,465519862336850895076083253388),(183,1581110),(188,1135009371148263485),(193,133602945179798),(195,71032730812578761746522250),(196,222104838832168),(202,102816619348082),(204,16107970704),(205,53330676506653),(207,136904768757913),(213,623993417178057513059625566343),(219,13356163207),(220,15033966767),(223,35364179619045444489150503),(226,1139531664017686696),(228,128657490829387),(233,32340684347767820887670790),(237,1121528812863389868),(240,8633913992245639692430),(245,73148720008360224731021484),(249,73450914551752541345202310),(250,1121515066753458342),(251,128655344099466),(253,792356587177400500632945508384),(254,1116998272919207993),(262,1139547611231649965),(265,127556637737062),(267,5030639291597622239972017665597608),(269,136352327196704),(292,563009333223759931),(300,74962256289195864613126176),(303,136905507012789),(305,1103450635766685788),(308,1085496717980836020),(315,886401642377635721902182555727),(317,16711065689),(328,4462669912695872074095269986320417),(340,138554573062273),(342,111829881506892948957519927),(354,37783101309053563839307835),(360,74962034901242087692312619),(361,12617969311017995788313),(365,12765664863547799822362),(368,9335146978822566682758),(369,108203104088588605979025455),(374,136904768757964),(381,75264598474125007253766312),(390,1089975026156232870),(397,103367400792108542871592982),(399,106115422855328),(405,175926223011872),(407,1139544311153041589),(423,569517100915863111478911614992),(425,136905372786861),(426,85768417058875),(427,9335174031211019190460),(430,9298240006267967610955),(432,76472675203001665288863776),(433,8486434630093356777606),(441,11806479219254303653917),(443,8154379702874804502676),(456,16913268865),(457,129207784546445),(459,9298140877040802078813),(461,139101174210705),(463,8670987648018525937810),(465,576514084724908058),(466,626472924476808986263375126680),(468,15503999145),(471,12282306710),(478,9335174029561348759733),(479,136352328237113),(487,113261778444385),(491,9335147007963584495797),(493,132504104689824),(501,37782510941183410327478304),(502,1094498968627798197),(503,851283145454321821),(508,53330676473881),(511,1135043459431538720),(514,2596455474971368998528150712025120),(522,1094507216105824431),(523,1135043461982658740),(537,544759510679549847462585991314),(539,8965964399368870273158),(540,316949224343263281998092230681),(541,138551351525408),(543,4722884455657577693222),(544,824258249356419210),(553,1053962173196869770),(557,8670811988390866698375),(559,103916399558813),(561,133603213631638),(565,1121529913650462901),(566,132503232176300),(568,842273747377504394),(576,1008902535140999201),(579,8966176092743968186543),(581,8966176069101917806726),(586,1612416770911297606),(590,76473561196225635710099634),(592,136904701575369),(595,1094477526070321287),(606,100615582834826),(607,37782510950181813489213480),(609,16106922074),(613,1135039057157431375),(614,896342039209534567784089665583),(615,8855491099955487432747),(616,85772108308513),(617,113261308289103),(623,69520835551139058686623766),(624,136349642924089),(626,4543735174600477716932271952494728),(627,16913465473),(628,133605831188693),(629,1135028616763613340),(640,131953543463056),(657,85771571437601),(665,8965694149300729634845),(674,40213893525861085607136952157747953686),(676,8670811988391068262553),(678,12765664862997775466522),(685,139104395559032),(688,1117025214578606280),(691,16175169705),(702,8486339991271142645818),(707,316950433453541330714326736956),(708,73753441096003036688851100),(715,1058458625931321514),(717,11585257889863609835570),(718,1572993),(722,1135039612953886861),(730,108208011521560239842902054),(737,995415378242396298),(739,9298212957725321977899),(742,1121528813870022824),(744,73450582465323217091780786),(745,1135043458022514746),(753,12282150963),(754,111834271908550282834534450),(765,1121531011081502901),(789,563013732679901244),(792,9335142475223409205418),(800,3539072),(801,111834788881267204559659058),(807,563013732679901276),(810,53330676482080),(812,1121499123834757255),(813,216055242899462),(814,213308745809960),(815,222652312666118),(816,224851335921670),(817,224853617901608),(818,3449143),(823,1139544862251368636),(825,9298258015164019155059),(826,1103514962096447634),(830,11806479192865622130720),(833,3318049),(834,3350817),(835,3187043),(836,3187015),(837,15772237997),(841,1080994214375129232),(842,70371898638374),(843,3547439),(844,34456378341592113233592338),(845,138553095626845),(846,1843278),(847,3449175),(849,12987070831177367224352),(852,3547447),(854,3416379),(856,8670987648019867975723),(858,100617461899411),(861,3383643),(862,73147907734551409925177366),(863,117657945514073),(864,127558851780647),(865,3547457),(867,195168951697480),(868,222656742391880),(869,1441220604597854264),(870,224306009833544),(873,563003285842886688),(874,563003285641101341),(875,8301958157414907936913),(877,3481935),(878,3514703),(879,1932092074401251350),(880,186372858675272),(881,138554573168781),(884,2596433184796295188168745448374294),(886,3514711),(887,3506368),(888,842272097640358027),(889,16711876777),(892,3514715),(899,9187577560622870315190),(900,3514721),(901,1824024375511933004),(903,65894353330339971014918343),(904,1135044011537260713),(906,37783396502000237560561704),(908,3449191),(909,3481959),(912,1103480874954039442),(914,3481963),(919,544997684231733304),(920,563016481593196636),(921,1121524965713928361),(922,139104060407989),(925,3416435),(926,3449203),(931,68723839295544),(935,7084252354570109820987),(936,4722848418613416312911),(937,139104932995244),(939,1139544860908806312),(940,9003105606939157643476),(941,70373106745376),(943,139101174210713),(944,3440768),(945,3473536),(946,38689869442725882091987023),(948,1139531664957333621),(949,8855419025870922981469),(951,9150404794861318774800),(954,76171477315285562806427817),(961,133604757184693),(970,1117015867252736089),(973,8043744299720272879769),(977,134702456807590),(983,128654538793098),(984,138542827659296),(985,1135030266030686301),(989,126457662332999),(1010,75264192524144450668519590),(1014,4722852930459380867114),(1017,9150593984536427307062),(1045,64080595431817482507239564),(1050,106114550341785),(1066,1139547611231518873),(1071,8965964399368870363290),(1075,62126769504288),(1079,1040445325121503367),(1085,9335174029561348718773),(1086,2941231),(1087,4722911482202137485337),(1088,576529476142497821),(1091,3449209),(1092,3088705),(1093,1094503917638443206),(1094,3481903),(1096,13872496542763753201752),(1097,3383424),(1098,136349643120727),(1099,576527280542253112),(1102,16107307105),(1104,83571004678233),(1107,544999334170386520),(1108,9150666051479267770566),(1109,1058448728514674830),(1110,1360143716006092842),(1111,100617059246215),(1112,1094478076094898346),(1113,76171182140359338062487722),(1114,3506304),(1115,129204092354606),(1116,12282380311),(1117,864770300876431424),(1118,604188189569231917139658973359),(1119,842273747645841542),(1120,1094477525801844870),(1125,139104596893867),(1126,8486524694388450672815),(1127,139104396075240),(1128,136904768675993),(1129,104581012674759272432328730),(1130,3121505),(1131,1837521980254511180),(1133,103914385932352),(1134,2892097),(1135,1855549571292463129),(1137,9298028310144358809756),(1143,136345952133207),(1144,136354474958935),(1145,3416445),(1148,846816880043501910492797386774),(1151,213310893555784),(1152,139104933011672),(1154,139104932995217),(1155,11611144321),(1156,1121529912374952103),(1158,3579082729848245288992),(1159,3408064),(1160,1094504467595583658),(1161,3416411),(1163,12618554794363924963398),(1165,1139547611231748312),(1168,16644833409),(1169,136355549806721),(1170,8301904130713262031001),(1171,4722884429266077171738),(1172,15637840044),(1174,103916131229862),(1175,1044962120432017583),(1176,1040432130981970062),(1180,128650578813027),(1185,102816619372691),(1187,8965964399369407144070),(1190,109417084915129649931706447),(1191,1089973376687399081),(1193,126456119574702),(1194,60150922525369571753476231),(1195,12080996520),(1197,3431472739662302363654),(1199,13872496542762679066649),(1200,138555109056627),(1202,50780788071051228687237254),(1204,1058470171138973835),(1207,15772475506),(1208,14020088512500852293692),(1209,108202661326189092844003375),(1211,129207784136843),(1212,66498779342142890883367052),(1216,1058448728514699406),(1218,1103484724587069579),(1220,13651108582383788974135),(1225,11585073225236054728730),(1226,896306371543924372040243961903),(1227,3416427),(1228,136353804386393),(1230,113261442900065),(1232,119857236893723),(1233,1612416766616289350),(1236,14020088508102268911676),(1237,576524531696025650),(1239,1080969475833266320),(1240,136904298930380),(1245,1080983767000760399),(1246,1094477526070509718),(1247,1094477526070542490),(1250,1139543212648243404),(1255,1094498968359362743),(1257,16107962497),(1258,563016481593032760),(1259,576514084792107040),(1260,576511335945879578),(1263,27506161805062804009533446),(1264,1099011915513651410),(1267,9298280541963685781725),(1268,109412398870107956041179215),(1269,2596433184796258281169245700333590),(1270,123709622419609),(1272,134702725243050),(1274,96218677321870),(1275,1099011914909311159),(1276,34760233285634986286137366),(1279,61057026490673648194666635),(1280,1094477526070583465),(1285,3408000),(1288,4722830402015615115286),(1290,8670987639222433071242),(1291,576529479565672540),(1293,132504104632492),(1294,106115422724249),(1295,837765199746654355),(1298,576491542320398358),(1300,16174817460),(1305,1035928531555958952),(1307,576527279736946744),(1309,1058470171944280203),(1311,14161469587),(1313,136904701575337),(1315,1121529913046130869),(1316,73450914556265487358607560),(1317,8560329705974331457736),(1318,1040455772629557383),(1319,134702725243034),(1320,129207784546474),(1323,76171514204273412018700455),(1325,1121529911972389045),(1327,9298276039463033012434),(1329,123709622329532),(1330,13208954254035520340038),(1331,8707921672962785788108),(1335,111829881547431942942285874),(1338,123154966519841),(1340,136905372827879),(1341,12282380423),(1344,133605831123122),(1346,1842040971433844776),(1348,9187573055923462873301),(1349,26297235985448724523532298),(1351,139102986346675),(1352,70373106712608),(1354,72846488039968136470396960),(1357,9187577554025263325362),(1359,133605830647955),(1360,12766200854575686836250),(1362,576496490458316832),(1367,76171292834334579537576138),(1368,225331384385924658206408327174),(1369,1666466560019808338),(1373,16711876725),(1374,1139543212648267957),(1376,544757697290793403921059741836),(1378,70729798237272470224715911),(1380,139103053611165),(1383,9187564043226314096814),(1387,76171477315286115515269330),(1388,1094504467595583690),(1393,1085496717980950733),(1399,127008761258150),(1405,846779546028187787),(1406,1058449279075721355),(1408,11806479223652350386217),(1409,68723839295520),(1412,12618036865563303231567),(1413,1080990364070625359),(1414,76171182131347189529133243),(1416,1135039612953878729),(1420,133603213631654),(1421,9334894773395344654475),(1422,8560329705972183711912),(1424,69520134529876093897367686),(1426,1085496717980852429),(1429,8560329705974532849870),(1430,136903761952921),(1432,136905372786904),(1433,136905372664009),(1438,1441220604597854240),(1441,1139544860908806325),(1442,1139547609687875765),(1444,8929070911221921120426),(1445,576524531696156754),(1447,16107307087),(1451,136905372663977),(1452,8634058124473125273682),(1453,139104932995265),(1457,1085496717980688557),(1458,136905506881717),(1459,139104597278893),(1461,1121529911972421813),(1465,8966153550553756844200),(1466,1139547611231813862),(1467,1058462474557808840),(1470,119857237680263),(1472,1008927827197239452),(1475,9187573052624927580329),(1478,132506185105441),(1479,121510599155912),(1480,63140926257734053179022696360545189960),(1481,1121529913046376658),(1482,1094477525197996179),(1486,1121523315976560841),(1489,12618090910408166268950),(1490,12618090910408166268998),(1494,139104932790453),(1495,1139547609687883957),(1498,576493741612023834),(1501,132506184786065),(1502,76171514204262965718818976),(1505,136904768463029),(1507,136355549880537),(1510,114857140314786375599358012),(1511,74962367014719950362837190),(1512,1139545409590984885),(1513,1062978718233125003),(1514,16174817296),(1519,1058448728716075162),(1521,1094503917571096746),(1524,11806479223652350337056),(1526,123709890822301),(1527,96718788228419618550841369),(1528,102816485294234),(1530,133605831155925),(1532,1094503917571219669),(1533,981904030141407378),(1534,8486322025257252274310),(1535,869289297358094493),(1536,8633913992245169733770),(1537,9187564045425740357849),(1539,123158188392481),(1540,8670987648019868237962),(1544,128106460790951),(1545,128107668996300),(1552,96218677100583),(1553,1761376),(1555,124258908258418),(1556,16107962512),(1559,8966135548799832473746),(1561,127005875363990),(1562,8523413684433464967302),(1563,8634085135073625366571),(1565,1135039063399309484),(1568,111829918476942290041921591),(1569,11437499272096421175334),(1573,1008925627905581208),(1575,139101979648157),(1576,131957099831405),(1577,108208048433055081740124230),(1578,136905372827849),(1579,1085496717980573866),(1583,113259361722383),(1585,106115020071065),(1589,76170370280882236046180384),(1593,16107962447),(1594,16107962574),(1596,16107815009),(1597,827016490278240978391219650574),(1599,123158188490785),(1600,16106922063),(1604,9298276039463032750258),(1606,9664602191),(1610,102816283992218),(1611,8523413693231168536710),(1612,1094503917571063974),(1616,995415378779332754),(1617,6862977020473640075402),(1618,1139539913509134509),(1619,1139539913509036205),(1620,1134992874514653275),(1625,123158188458017),(1629,8486321992267675230262),(1630,106115422920864),(1632,71032730812578761746538634),(1633,1058470170803527855),(1638,123709286932626),(1641,1843290),(1644,132503232176296),(1645,16174710959),(1646,1085496717980590253),(1647,1121530463741853863),(1649,13208386729564038815782),(1666,9187460452737296728210),(1667,1117024664621359272),(1669,1094503917571219657),(1674,127008761045161),(1678,12282093703),(1681,9187577558970112794774),(1682,9150666051479267508390),(1686,1695834),(1690,1121523862846480534),(1699,118209782366361),(1704,842273747646120104),(1706,8043694750228364476572),(1714,6899906535768945041562),(1718,133603213631623),(1719,842273747176325270),(1720,842273747176317063),(1721,15033032721),(1733,102816283992234),(1737,1135039063265132714),(1739,127005875388591),(1740,1040434330542112918),(1741,69823804974949733793865862),(1742,8389369885),(1746,134702188298408),(1747,15503081578),(1749,9187451396604002271292),(1752,576504187979350030),(1754,846779546028318867),(1757,139104933011688),(1759,1139544861982597307),(1761,8633913996085943459883),(1767,11437787536558037327910),(1768,1139544311555645621),(1773,134702725259445),(1781,12081029265),(1783,127005875183751),(1784,837770148085809267),(1785,222109000056931),(1786,1040455772629491847),(1787,846779546430816403),(1789,824257699600760999),(1792,139100906021032),(1794,70729798237268071574225031),(1795,136905574195431),(1796,136905574064281),(1802,8966135553199758000274),(1803,119859250946183),(1804,1396207697397170198),(1809,106114617417881),(1811,1013430876128936089),(1812,136904768585881),(1813,1121528812057993369),(1816,1013430876934217881),(1821,15237573608169932406810),(1822,76169041687463665823301664),(1826,76171514204273412018692263),(1831,139104396075177),(1837,9298276025712023183453),(1839,1134960438518939680),(1840,1135026959375073312),(1845,9187573052623585460403),(1846,134154512908402),(1848,9187577550176570228888),(1851,113813010628679),(1858,66497856824778177679360139),(1860,4722884447410435317786),(1870,932341341542989959),(1872,66524816007200),(1875,9335169514413695025309),(1878,846779546565230738),(1880,73450582451812417874051225),(1881,62126769537056),(1891,737358),(1893,9187564043226314358990),(1894,1139547606465912911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088326 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc010815900f9 0x8600d84ed0066 0x6c0108305012d 0x21a453788608037) (w 0x8641f88711096 0x212441c8277108d 0x684296402f909e 0x191c50b40338692)) (q (w 0x202c2888808806f 0x1ce65d87fa80e3 0x39c203ec8c117bd 0x17ac42a89011362) (w 0x25e1ae848c8127 0x2665fc8d0b0679 0x1f1204fc287029d 0x4465940a58022))) (q (q (w 0x2b6046845a8157 0x282a058c011180d 0x29bc3bf40418082 0x17943e540b78efa) (w 0x30e3e480bb8f9e 0x29ec3ea824d0175 0x282c39d87c916e6 0x6b40d980110b3a)) (q (w 0x32632c84f5054a 0x326064802301d5 0x147a065c1b301d5 0x2a42067ca4d1ada) (w 0x167400080f989c2 0x13c405880a50022 0x336c3e940fd8192 0x151412e876d07ba)))) (q (q (q (w 0x1e546b68a7b049a 0x40e001847101a2 0x77c08180e100ad 0x3f40d68e9d019e) (w 0x32627884f50192 0x29ec12686bd1d8d 0xa9406880010f2a 0x326427880ad0772)) (q (w 0x143c06481b306b2 0x33e0d980eb149a 0x9746528b6314ad 0x35b428e8a7b1ae2) (w 0x167407c40fd81d6 0x406780fd0022 0x13c405880c9015a 0xafc54840ad814a))) (q (q (w 0x167405287d70163 0x2ac05840c98022 0x2943c580110b3a 0x13c400084f10fae) (w 0x88c6a882a08157 0x2b405581ad0452 0xe746278d548157 0x391465283050f5e)) (q (w 0x21c0018237078a 0x28cc0db8d710a3a 0x2b427a8d6d01d6 0x2ac06580ab0cb2) (w 0x21c0d680ea810f 0x1bb421640878156 0x2b60018ac48157 0x273c70a80b508c5))))) (q (q (q (q (w 0xe545e940b184d6 0xc0458b208197 0x3e60c689ae819f 0x178444b84070c51) (w 0x1ae41938a850d9a 0x16b42a188930eaa 0x1b3207ec8930e5a 0x22cc2bc4103896a)) (q (w 0x4c646e867c821b 0x277c38985dd025d 0x4be1c283830cbe 0x1c5209cc2611c29) (w 0xf843a8414b83aa 0x7b46c941538966 0xd14228842e82b3 0x65e15a829a82f7))) (q (q (w 0x27c20dac45905a5 0x12a41b041b783da 0x7465e18330839b 0x4d609b813512e1) (w 0x2f3209bc54f0321 0x14444f441d585ce 0x7760d780ea83af 0x23fa0f2cc990fa9)) (q (w 0x2ffa0f4c4ab095a 0x30a20f8c2390466 0x8bc11682018036 0x8d41198c288407) (w 0x274c4eb420f8036 0x187c223850b0f9a 0x6440e584a916b6 0xbf41988155041e)))) (q (q (q (w 0x39c211bc5f90467 0x634198869302fe 0x8dc6df82030466 0x802119cb5b05fa) (w 0x2d140c8823916b6 0x1f32100c20f0466 0x99424e423393ae 0x12a43b442378be6)) (q (w 0x1e9c4f584c28487 0x1f540b989230f9a 0xfc11c8191046e 0x8040aa817f0f2a) (w 0x8fc10780110f92 0x10e412186e882ff 0x24842ad87cd0f96 0x1f240c08ea70f16))) (q (q (w 0x5540b7820f0406 0x1f54100879502fe 0xfc1078a1b046e 0x30a20b7c01b0022) (w 0xcc40b7801b02fe 0x20d4198416f85fa 0x5be17e820302de 0x2d6c2678651186d)) (q (w 0x171a0bfc7bf05a2 0x16740bf88070c8e 0x5fe3e881d90422 0x6063e881d90f85) (w 0x604100c4ef02dd 0x32f42ce41818b3a 0x8e4265869c8407 0x80c514859d0322)))))) (q (q (q (q (q (w 0x80e2ce89070302 0x83e2868bbd0b39 0x1c6c4b984f11009 0x5438e42378d4a) (w 0x1dc01580330692 0x95411f81d30ee2 0xa6c14e82ab0566 0x7642ce80d7046e)) (q (w 0x11f41074015833a 0xa42d980150f1e 0x1940ec88090ba6 0x16cc28f8acf00e2) (w 0x174c322880d0052 0x6041018dc30b8e 0x764108859d0022 0xf6c2ce40158fa2))) (q (q (w 0x21ec1ab8b488057 0xce154892305fa 0x4400a817f0056 0xca00ac1cf0b3a) (w 0x302015c59d0022 0x73c01580338036 0xae3e881d90f86 0x18c3e1820109cd)) (q (w 0x76400a802b0b3a 0x19649080158fa2 0x1945ad80150721 0xb8a00ac59d0056) (w 0x2482015c8ad10fa 0x1c62ce806596b6 0x274a03bc06309cd 0x1f3a038c01b00e2)))) (q (q (q (w 0xa42d9851f159e 0x8442ce80110722 0x5fc0ce87c082ff 0x1fc20c0c59d0022) (w 0x15c43fa838309e2 0x443fd807309da 0x1672039c0290b3a 0xac29e819103a2)) (q (w 0x1cc3e8817f0052 0x60410a8691132e 0xa42d9851f159e 0x8d411d82110022) (w 0x542ce839100ee 0xae00d801589ce 0xac2ce80650029 0x309a015c9d3002b))) (q (q (w 0x1961ef850f0b72 0x54060801b0055 0x152c2d781ea802b 0x64419882f71786) (w 0x8ec00a8211046a 0xcc01485b30b3a 0x540318032802b 0x5400d84e6802b)) (q (w 0xa61ef80aa802b 0x16745ad80150721 0x54490801513a6 0xae64487d4802b) (w 0x1672019c0710181 0xcc00a87bf045e 0x1d443118b4a802b 0xe0c3b187250ad6))))) (q (q (q (q (w 0x2e543ea4033802a 0x1c602e87d480c7 0x36aa039c35305f5 0x6c3ec82f11b3a) (w 0x55c23e87a70f8a 0x161a03bc01518fe 0x6c3ec8d9d05e2 0x1f143e987c70fae)) (q (w 0x1dc63f84f10f4e 0x14c45b94077802a 0xefc11880b11632 0x14cc08f85b10f86) (w 0x1d5431785810ace 0x13b43e584ef1126 0x6c3ec82f11b3a 0x56c63f80770f4e))) (q (q (w 0x11f45e64077802a 0xbc444980770eaa 0x1e9c00d87d91b3a 0x1f1400a8c7f02ae) (w 0x1e9c44087d880ef 0x5400d87c500ee 0x22a42d78a668183 0xa143ac83390676)) (q (w 0x30440d28519042e 0x4da08fc05d03e6 0x146402e83ed16c6 0x18ec2cf8092826f) (w 0x1740c88e010eae 0x56e0f8816280bb 0x5fe27d815509a2 0x6066cb82611bd5)))) (q (q (q (w 0x696000808909f1 0x1f143ec86cb0f85 0x74e00a832683a3 0x76618182f90181) (w 0x13b427881e7011e 0xc640668432811f 0x8241038ac0819b 0x1db40b0878a83d7)) (q (w 0xf942ec8b4a82c3 0x161450b41f3802a 0x2782100c015096a 0x27fa101cad70bea) (w 0x24443ea40818102 0x85e28c846a841f 0x1f52117c8a10fad 0x9943ea423584c2))) (q (q (w 0x90e13387d4846f 0x1f52122c5ef0fa9 0x172c3ea42478be6 0x95e28c87d4849f) (w 0x147a12dc8c10fa9 0x17143ea425d8b66 0x99600a832c84c3 0x184a133c0150a05)) (q (w 0x543074273802a 0x9e600a861084eb 0x1f5213ec3f10fa9 0xfd43ea428187e6) (w 0xa2e1fb87d4850f 0x16b2146c0150c51 0x543164295802a 0x9ae13587d48533))))))) (q (q (q (q (q (q (w 0x1f5214fc5ed0fa9 0x9b43ea426f84de 0xaa600a832884db 0x1472155c9090fa9) (w 0x544eb42b38b66 0xb0652f87d48573 0x1f52165c0151449 0x296c3ea42cd937a)) (q (w 0xb4e56b87d485a3 0x1f5216eca890fa9 0x5444942e39116 0xba600a889685cb) (w 0x1d82175c0150c81 0x5450542f3802a 0xbde00a88b485eb 0x1d4217cc0150ec5))) (q (q (w 0x13a43ea42fb802a 0xc2654087d485fb 0x2e42185cad90fa9 0x1d643ea430f802a) (w 0xc565b287d48623 0x1f5218bc0150ec9 0x2fd43ea431d979e 0xc9e00a8bee8643)) (q (w 0x1f52194c7070fa9 0x16cc077432d955e 0xcce00a843e81df 0x2d2a19ac5b314ad) (w 0x3b43ea4349802a 0xd2e52487d481db 0x1f521abcd6d0fa9 0x22c43ea435d93ee)))) (q (q (q (w 0xdae58c87d486d3 0x1c421b7c7750fa9 0x36ec3ea437b8b66 0xe0e5b587d486ff) (w 0x1f521c2cc2f0fa9 0x546d843879ba2 0xe4600a875a8713 0x1f521d0c9010fa9)) (q (w 0x38543ea43ab948e 0xece5f187d48763 0x1a521dacb870fa9 0x541d143b7802a) (w 0xeee00a8bb48747 0x1f521e0c5b31691 0xf5c3ea43c79d62 0xf5e00a8404879b))) (q (q (w 0x1f52186c5b30619 0x5451b43a5874a 0xf8e2d9894e87b7 0x1f521f4ca9f0fa9) (w 0x251c3ea43f1886e 0xfd642f87d487e7 0x2d621fbc01513b1 0x5429943fd802a)) (q (w 0x39ac3ea44018faa 0x12e2d9804a8807 0x3a22202cb750fa9 0x26fc3ea4407802a) (w 0x102e24587d48813 0x1f52207c91b0fa9 0x121c3ea43ed87da 0x107600a89268837))))) (q (q (q (q (w 0x1f5220fc0151421 0x22f43ea425f84be 0x108e2e887d48843 0x1f52213c0150fd9) (w 0x16cc46944318f06 0xd3e00a834e8867 0x2fa09ec13d0fa9 0x544d540bf8b66)) (q (w 0x10e625387d4886f 0x1f5221ec5b30c61 0x16cc010443f9726 0x83610687d48043) (w 0x1f52093c1270fa9 0xb843ea4445899a 0xcbe19787d485c3 0x1f52088c1110fa9))) (q (q (w 0x54552445988d6 0x117600a887e88b7 0x1fa230c5890fa9 0x28043ea407f8b66) (w 0x7ee00a81fa88c7 0x1f52049c0930fa9 0x5408941398272 0x26604c87d48227)) (q (w 0x1062d980150081 0x3f203ec07d0fa9 0x5409740fd802a 0x11962d98674825f) (w 0x54a058c0b10fa9 0x10543ea4153802a 0x75600a81d4882b 0x1f5200ac0150465)))) (q (q (q (w 0x60c3ea407380e6 0x1de03b87d48307 0x1f5208fc11f0fa9 0x3043ea4137826e) (w 0x17602e87d48183 0x1f520c0c1810fa9 0x23c3ea41d983b2 0x80e10187d4811f)) (q (w 0x1dca10bc2170fa9 0x244c17a42338ede 0x11a61ef849308cf 0xa62235c2af08b5) (w 0x16c742446f8bae 0x18f42cc8bd088e3 0x114442744758c7e 0xb9435c4479908a))) (q (q (w 0x121e29f8ce2890b 0x107a245c4a90571 0x1a7c179448f807e 0x143224ccba3092f) (w 0x1bc7134147828e 0x41201ac03517da 0x41603789ed028e 0x39b20a3c47d0629)) (q (w 0x95c09e449d849a 0x128e1ef824e893f 0x2ccc2a882b31619 0xb9c22d44a58c3e) (w 0x12de0ac8b1c894f 0xc3a260c25702b1 0xdc15c83d90c16 0x12fa01bc2e50eaa)))))) (q (q (q (q (q (w 0xa5401b836d0382 0x1cb41c8807507aa 0x1c6c17c403785ca 0xa561f284368383) (w 0x1cba187c551081d 0x13443e6436d88a2 0x2be0578c26881f 0x314a24ec5d70939)) (q (w 0x143c53244c38a1e 0x4e1f28012898b 0xa5a0f4c1e90d12 0x107419281cf1842) (w 0x1ab417986651326 0x275214bc25305ea 0x1264428884f056a 0x38f43fb432581ae))) (q (q (w 0x131e0f6825c883b 0xbda264ce5b10b5 0x131c6fa44cb8dbe 0x12140e944c790de) (w 0xcc414488e2890b 0x5e43a788248513 0xb6e25c82da899b 0x133e4d488f305e9)) (q (w 0x1952268c2e50e01 0x125c21644d58562 0x125e3e487d708a2 0xfec208861d0f9a) (w 0x34427884f517f6 0x2d627b80b507be 0x1f5a208c0830789 0x314401b44d98c3a)))) (q (q (q (w 0x1f143e987d90f9a 0x13340bc8802806f 0x1a6c32787d882f3 0xe3c029882a899b) (w 0x219a041c0830822 0xe3e3e987c5077e 0xfea208c49b1941 0x1f3a1c5c33b0716)) (q (w 0x35c0cb449b883e 0x149429e8212832f 0x6d41ed8193067e 0x1aa43c582b5032e) (w 0x225417b86ed05d6 0x29d20cbc6070f92 0x35cc76341b58016 0x1db424484ed0427))) (q (q (w 0xe0a271c23109bb 0xfde20383f707be 0x10ca234c10f08d1 0x724234838308ce) (w 0x122408784f10f8e 0x12a45a2809a88cf 0x122408783f708ce 0x11a66b880ea87ef)) (q (w 0xe1c6528d150321 0xc421c3c2570982 0x23c13844c18642 0x2852138c2851b4a) (w 0xcec18e8399026e 0xec413883110672 0x71c12b84f100e2 0x7940d881b305c6))))) (q (q (q (q (w 0xec209bc003000a 0x4dc19484ef04e2 0x1417181c704ae 0x47a09bc1e50366) (w 0x95c1c283b10806 0x1c10e8c08823f 0x1c4278841b023e 0x7941718257186a)) (q (w 0x2bc0a8411f826e 0xe4c00c826d07d2 0xe642e185750012 0x1c40588a151812) (w 0x333420889788033 0x5440b88720815f 0x1544302414f829e 0x93c0a782fd17da))) (q (q (w 0x17c62b810d015e 0x4e4090819100a6 0x30400c800712ee 0x95c03884f10036) (w 0x4409b82e3038e 0x660f2811f035e 0x3694176859505a5 0xcf4577820f0352)) (q (w 0x12da029c25714a2 0x6c1698a4300e6 0xec41fd8053070a 0xd441cc8311000e) (w 0xecc19e834d06e2 0x6412b8a510132 0xe7c0a880c080a7 0x104c1ae86e30022)))) (q (q (q (w 0xe8408682870806 0x83c16e843f053e 0xbf41848a510132 0xd2a057c25700a6) (w 0x158c0138009072a 0x95c2d3818b1a4a 0xe64001835e821b 0x29441d9827d09e2)) (q (w 0x95c02983390032 0x6ac038835e823f 0x29441078c5709e2 0x95c02983390032) (w 0x47e057811f0406 0x83c08f80710219 0xce400c8a510766 0x14e057825700a6))) (q (q (w 0x14c00384f10731 0x6c12b8a510766 0x14e21a870e800f 0xd2a057c34d16ed) (w 0x93c16984ef0c2e 0x6c00c825700a6 0x14013895480a7 0x1c3c1af808f184e)) (q (w 0x290c27781910622 0x14c00c825708b2 0xd6c145800880a7 0xcdc02982d30e1e) (w 0x6412b80af14ce 0x1c185805f0036 0xcec2788a66815f 0xd2a057c257015e)))))))) (q (q (q (q (q (q (q (w 0x13c419c80710b5e 0x15d400d833b065a 0x1c3a086c007015e 0x6402982d300e2) (w 0x287a029c10d0036 0x369458e83b10162 0xd4418881c3043a 0x6412b8aef06e2)) (q (w 0x43400380af040a 0x1c2788052800f 0x665f680c0800f 0x141416084a10679) (w 0x12a41fe405389b6 0x141c14480c0815f 0xf7c057410d827a 0x2be276800709e2))) (q (q (w 0x309c13780530219 0xb62029c2fd015e 0x4360c881d912ae 0x2bbc64b8bed16f9) (w 0x2fb419880c0823f 0x9c12d41218a0e 0x13ac2a886f10a6a 0x13b4038811f0242)) (q (w 0xa140c881d909e2 0x4342828a43027a 0x4f46138285070a 0x2bc16085051486) (w 0x62029c05305fa 0xb0402980110942 0x6617e8505015e 0x14602d80510291)))) (q (q (q (w 0x1262029c2ff1bed 0xfd202dc43704f6 0x1c427c40af87de 0x47e1ab8122821b) (w 0x48645589810375 0x2d5a072c0e50f15 0x2fb209bc5591806 0x52630f850d0aba)) (q (w 0x14e463d83d3069d 0xcfc1a3834113be 0x10b421783e707c2 0xbcc17c869f0db6) (w 0x13c434e803f18be 0x70c0e587bf02c6 0x1bcc11c8227088e 0x1f243e580110476))) (q (q (w 0x5843e2414f80e2 0x1f04157848482a3 0x2b0416f831901d6 0x62c3e289b100de) (w 0x11cc28281c302a2 0x6c0aa818d0de6 0x32cc0a780c10f16 0x8a4240414f829e)) (q (w 0x53c379847d0002 0x5860e5837e829f 0x1b4c15c839710e9 0x89c0a7803682c7) (w 0x58600081610456 0x187c22381630f99 0x8ac11481cb080a 0x1f2c0008161076a))))) (q (q (q (q (w 0x11f43794161829e 0xa9401f416182c2 0x2fb401c416381a2 0x30434e861f0aba) (w 0x9b405880cc8073 0x1c4068803f0546 0x30400d818b031a 0x1424282849b019b)) (q (w 0x1f2401c84470642 0x1a7403881610a36 0xbd44cb894c8073 0x6a43f285388357) (w 0x143c0d541a98aa6 0x8e420f8b0a8377 0x70c0b180390f92 0x187c223807102c2))) (q (q (w 0x14da01cc69d0396 0x1f2c34e80390376 0xe60e581c30036 0x30456082df0099) (w 0x11cc01c823b0b4a 0x72c30f85090a0a 0x6c0b0814f031a 0x1363dd842e8073)) (q (w 0x1320ddc2f30d3e 0x1a7c2788149088e 0x984066404d85e6 0xaac30d850508e6) (w 0xfc1518163038e 0x5840c5804d01a2 0x1c401c80070182 0x5d45ab81988073)))) (q (q (q (w 0x1f2406080390a12 0xdfa01cc05500e2 0x58401c83a50e66 0x264202404d80e2) (w 0xe4625804d138a 0x1361d0807102c2 0x1b4a02ac0710981 0x1f343e5814f088e)) (q (w 0x1bcc02687d90072 0x26615784a6809b 0x12bc35188d50519 0x217432a8824819b) (w 0x20642288c6a8293 0x38f20a7c7c91d42 0x1f5c0a787f70fe6 0x10741588148829f))) (q (q (w 0x1f242288c6b0d46 0x53a0a4c2f70e12 0x5220a7c071009a 0x59c750414980e2) (w 0x21cc40f87fd0f02 0x160c1ea80fc82c3 0x1dfc3c387850ede 0x57a07ec8bb07ba)) (q (w 0x4040c889810786 0x40603883ed1986 0x146c1ba8b8f0b2d 0xdfc1d088cb0126) (w 0x24e06f820d027a 0x1234249804312b5 0x115422589df0712 0x117c1f9404387ca)))))) (q (q (q (q (q (w 0x78c6538d9282bf 0x31e448287d882cf 0x25dc077418b89ea 0x71c07540ef9982) (w 0x79c1e041998c3e 0xf445f41c78606 0xd601a8104807b 0xb2a082c11f0811)) (q (w 0xf1208fc2e9093a 0xfb2013c027003e 0x2d6c1de41e580e2 0x7ae0c781ea8407) (w 0xf1a0e3c18f038d 0x91c093407180e2 0x8160d982a4824f 0x1f143ec83730f4d))) (q (q (w 0x1f640ea87d6841f 0xb4451f8bfa843b 0x24c4159423b862a 0x93e0f789690116) (w 0x116a0e0c1c119c5 0x16dc055427185be 0x35c22e82cb05ee 0x81c0b240ab856a)) (q (w 0x272036c06d02ea 0x138201ac175006a 0xb9435c81d31bde 0x1384365416585ce) (w 0x2940b287d883a7 0x74a0b2c7c30036 0x317a0e9c2e50d72 0x1efc2cd8219006a)))) (q (q (q (w 0x22bc126819300ce 0x74c0708a7b054a 0xbe417a888d0d5a 0x443ec87c50f96) (w 0x347400d84ed09e2 0xaf432e403582ca 0x2fa41c8807505de 0x1f0a0b2c2e50d72)) (q (w 0x5c40854035806a 0x22bc23280670182 0x38423e8a7b054a 0x140088def1c12) (w 0x54459e410b806a 0x14f469a819100da 0x1f643dd87cf0a56 0x13bc3e48e17000a))) (q (q (w 0x1c6c17286b9006a 0x440c981a705f2 0x42c278801b09da 0x10cc35883ba834f) (w 0x3040bc89a10566 0x1bbc3e186f90006 0x1f2400d84ed0022 0x1f0a0bcc4f109de)) (q (w 0x8141528179034e 0x2c0c07d8498834f 0x1f643c5844503a2 0xbe435c87250f86) (w 0x443df8cd305ca 0x1f2400d84ed09e2 0x143c068810b09de 0x69c01180250a76))))) (q (q (q (q (w 0x9344fc87ca840b 0x1c0fa8a7b088e 0x8146008ca31252 0xc29d85390a1e) (w 0x347427787c909da 0x8c01280d1006a 0x37c401c4025834e 0x81601a84ed0322)) (q (w 0x29ec28282830299 0x24b43d181f50122 0xd601a84ed1c2e 0x814036815102b9) (w 0x8c0128179006a 0x6c0028011034e 0x1f1408584ed1c2e 0x258414a40258022))) (q (q (w 0x1b60d982a0806b 0x1b412680eb0069 0x1f2400d81b3004a 0xdac27687cb09de) (w 0x1f2201ac0250366 0xbdc376806d80fe 0x13b4011836b01a2 0x13c401a802509de)) (q (w 0x64c0e783b68123 0x4416680c1020a 0xa92085c091004a 0x5360128d710122) (w 0x244153824d0185 0x42c27782f30e7a 0x272048c03509da 0xb6462f812b02ea)))) (q (q (q (w 0x1ebc10382090432 0x84401280050006 0x13c427682eb0d2e 0x30e0e087d0813b) (w 0x64c033801f0139 0x53401a82110122 0x13b4001814d030e 0x42c159802509e2)) (q (w 0x2dc3e4401f806a 0xa9c4dd824d07a6 0x1a743e9801d0446 0x1efc0d6822503be) (w 0x2c4179873d003e 0xd427780250a36 0x9342f2401d89da 0x6b418d80d1054e))) (q (q (w 0x210c0eb883c80cf 0x1a743e9802f00ce 0x1bb43e7801f0f7e 0xbe4392871b05ee) (w 0x146c05882f30e7a 0x6c276803509de 0xbe012801d08d2 0x354415380d100d9)) (q (w 0x6b417b86ed0456 0x146c058801d005e 0x9427784f109da 0x7600f87bf006a) (w 0x330445582b30871 0x7c3df81ad003a 0x13b42788025006a 0x175c251401d8006))))))) (q (q (q (q (q (q (w 0xb2200fc8911612 0x92a012c2c70092 0xbe0f7868b0102 0x26a01ac1930665) (w 0x31e2024c4a90c7e 0x134c3e3406786a6 0x2061fc87c080db 0x2cc430e8da512a5)) (q (w 0x1f143c580e50102 0x8c411f823d0002 0x111c1e88c790eda 0x13dc3e384d104ce) (w 0x13dc03684ef0f9a 0x122036c4ef0f9a 0xc32024c2070416 0xc1c18981910386))) (q (q (w 0x93457e80be8123 0xa846f880090a72 0x72c07380e90886 0x4340c883af0386) (w 0x4427784f309ee 0x9944448272813b 0x351c270822f0fae 0x1f1404e8a8f175e)) (q (w 0x24431e85d70022 0x1f2c25887a70092 0x12a427b810d0f9a 0x13bc279806d0136) (w 0xe6c5148c288123 0xefc468878a813b 0x2743e282650102 0x12c43d381910396)))) (q (q (q (w 0x1ae402487cd0f96 0x244036809b05ca 0x1f12024c4ef09e6 0x257c750878b0ebe) (w 0x1d2c0248baf0fae 0x12a431e85d705ca 0x1f2c25887a70136 0x2443e0806d0f9a)) (q (w 0x236a024c4ef09e6 0x1e9c02482df0722 0x1f2c03684af0962 0x12627787cd09e6) (w 0xb62036c75318f1 0x11d2048c1ff040e 0x325204ec3131592 0x73c6b240b7821e))) (q (q (w 0xadc13f82a8817f 0x37ac60340e58bd2 0x388c29140e78002 0x13dc4ce40e9845a) (w 0x13bc00080e9180e 0x2085c0491846 0x5fc65940e981d2 0x13bc0248c230216)) (q (w 0x90c1228e6c8093 0x1bc04f86d68217 0xafc05281fc80df 0x21e04380ac813f) (w 0xa52042c1c30109 0x376c30e40a584a6 0x57602487c8829b 0x13e20bac0490d7d))))) (q (q (q (q (w 0x5d43e641798092 0x754331810282eb 0x116c3aa82bb056e 0x143c4d1410385ca) (w 0x61e024899882ff 0x1f0c2a582e7009d 0x5343ec87c500fe 0x18746d282a301a2)) (q (w 0x111c0c6818f0c3e 0x440c384f10036 0xb9435c82f70dda 0x13e0ae817509da) (w 0x440a6c01b0875 0x117c16a41a782ea 0x10cc16d81e70f4e 0x64401e8c95021e))) (q (q (w 0x69c0cc87cb0fb2 0x13c400d8447009e 0xbdc37c801d030e 0x13e0ba84ed02ba) (w 0x1f041f2825300b5 0xfc0c387cb0f86 0x13c3e4817509da 0x293c30e41998092)) (q (w 0xd1c12a8ab0834f 0xf942a684cb00b6 0x13c43e587c10f8e 0x1f2427682f70df2) (w 0xdec0c841ad8092 0xf9402d824d192a 0x43c0d387cb00fe 0x111c2268199035a)))) (q (q (q (w 0xfc0c384f10036 0x13c3e482f70dda 0x1e2c0ba84ed0092 0x6660db861c809f) (w 0x3dc03f84a10061 0x111c0aa850d09e2 0x13c3e482f70dda 0x61c0ba84ed0092)) (q (w 0x7e4081404f8f16 0xc543e2819105ce 0x13b43e580390022 0x40e3e1801b0fb2) (w 0xb1428a84b50d8d 0x1c6d387d3129a 0x1f643e5852100e6 0x6440f880a8835b))) (q (q (w 0x2643e2831502ee 0x40c3e084010f4e 0x1f2c3ec87c70f86 0x115c278801b088e) (w 0x61c01c815d089a 0x2a60ba804f09da 0x3040c881231929 0x4400e831504d6)) (q (w 0x2a82081c4ed0072 0x76425a82d9021e 0x79438981910d92 0x109c2878515039e) (w 0x1c6d38c51129a 0x1f2c01c852100e6 0x1f1c00d87d909da 0x934032407389e2)))))) (q (q (q (q (q (w 0x6744b9829d00cb 0x8941118b4e82ef 0xe0c0c881770f7e 0x1f3c3dd84cb07be) (w 0x265c354871900e6 0xbd417582f30df2 0xfc3e087c705ee 0x115c22680a90206)) (q (w 0x1240c3803902ba 0x5d427884ed088e 0x1f12054c78b009e 0x1f6407d80110e8e) (w 0x5d405487c30036 0x39b4161846e82ef 0x132c4ef83df0922 0xa6c3e787bb0342))) (q (q (w 0x1d544cb86a9035a 0xbac12682510df2 0xb2c17b82e505ea 0x1f1c3e181770f82) (w 0x13c400d87cb0fb2 0x111c0aa850d0952 0x113422b80fb01ee 0xe402480a90f92)) (q (w 0x13c0ba84ed030e 0x1f3c3dd817e82ef 0x117c03984230c3e 0x93437c89970e32) (w 0xbdc17a82f309d6 0x40c3e080310596 0x11340c3803902ee 0x13b407b80fb08ae)))) (q (q (q (w 0x1f2402784f10036 0x2a40aa850d0092 0x13e3c5844702ea 0x1f5c01f80ab11f1) (w 0xae2054c2f70dda 0x237c3e240f7839a 0x1f5c05587c081f7 0x13c06487c90157)) (q (w 0x4405540c98092 0x13c06487c91966 0x4c435140ab8092 0xba4313845a8193) (w 0x1f62081c2bf0572 0xafc08180f781ee 0x443eb87c5009e 0x143c08d41038f9a))) (q (q (w 0x46e49785350f7e 0x40e0088cb30205 0x1f02098c2b50f81 0xfc21683df023e) (w 0x1bb402487c9009e 0x40c055813105ee 0xcbc0c840ab8fae 0xbdc014811e8207)) (q (w 0x1f5c08fc2b50053 0x2bc18183f48263 0x1d2c2ec8046815f 0x1264172801110a2) (w 0x13844ea40478152 0x1f0400887d90f8a 0x13c055801b0fae 0x1fc420f87f882eb))))) (q (q (q (q (w 0x15f434e417789e2 0x1ae43ec842f0cfa 0x13c17b82e50dda 0x102a0bfc2bf0036) (w 0x30400e817f04e2 0x1c00884df057e 0x5dc02784ed09e2 0x5de2768007009e)) (q (w 0xfc00882e501f5 0x1240ba87d702ee 0xc9207dc0ab02ba 0x57407d801b09da) (w 0x35c098804f0156 0x3ee027815d01f6 0x2752054c0110151 0x13c3ec804701ea))) (q (q (w 0x13b402487c90036 0x1f0a023c7d70156 0x1f140e983af02be 0x1dc3ec81bb01a2) (w 0x11c0038011003a 0x13c402480fb0f92 0x13c05584ed0036 0x13c402781ba8263)) (q (w 0x5d6024803f0f92 0x4c401f811f0f81 0x3ec3e480470fae 0x2752023c04f0092) (w 0x1f5c3ec87c5057e 0x6c27680490152 0x2a602780ab02ba 0x1f5a014c0290f81)))) (q (q (q (w 0x2843e1409f813e 0x10b419f83df0236 0x265c29e85d7085e 0xbd41ed82e90dda) (w 0xa40ae87d105ee 0x1f2c3e381bb013e 0x1f5c05484ed09e2 0x13c055804702ba)) (q (w 0xb7c1f987c28053 0x1ae401f845b0cfa 0x74c3e2404785ca 0x27e055801b0fb2) (w 0xfc04f81950f85 0x2a4024802901a2 0x1240cb87c08053 0x1e2c3eb80290022))) (q (q (w 0x2d142fc8e708053 0x27e27680290092 0xb446258a3f1a09 0x2860148049062a) (w 0x134024823b0321 0xeac11a8a9a8153 0x304a055c191048a 0xb44625861b0502)) (q (w 0x1240c88315048a 0x8ea07dc4ed0052 0x37ec075411b8092 0xf0c4c08190823f) (w 0x96c6c541319986 0x41a053c1df014e 0x34401f87d91b32 0x1f2c27c84990036))))))))) (q (q (q (q (q (q (q (q (w 0x63c02487c9009e 0x1db4581818a820f 0x1f1c01487c307a2 0x9720bbc4ed0f9a) (w 0x3b2c53c8bf10ae6 0x1b543d38c79024a 0x1f340bb809f0fb2 0xa4027810709da)) (q (w 0x2cf43ec409f8092 0xb9427c86b90036 0x41e02487c302ee 0xf40c880b70a99) (w 0xd0400e81a9025e 0x34c01f80d50fb2 0x6c37686f90856 0x13e417b83e50932))) (q (q (w 0x1484014804f0f96 0xf63e380490f92 0x1f34033c0670051 0x12fc23540b789da) (w 0x1b43ec41258572 0x6a43e083cb024a 0x1f3405b8191037a 0x13c083803d09da)) (q (w 0x27c3e380490052 0x2e941b381e880db 0x27e17b82b90dda 0x13c405bcd2d0f9a) (w 0x1f243e2806d0772 0x1b602780490a42 0x1f3c3e383170f95 0x13c03681078f92)))) (q (q (q (w 0x125469a41258092 0x1c64068816302ef 0x13c02482f3083e 0x1eec20f803f0052) (w 0x122476387c90f9e 0x124036804f024a 0xf441e7876c82c7 0x13b43e684891d8e)) (q (w 0xa52092c163024a 0x1b243a280e50bc6 0x12ac2568ba50686 0x34401f86ed0d72) (w 0x1b4c17b82e50572 0xa4303804f0932 0x1f1402487c90f9e 0x4942788d2d0f9a))) (q (q (w 0x119c16b406d80da 0xb2c16f87c3049a 0xfc157846b0132 0x1f24014811b0f82) (w 0x6c3ec87cb0092 0x93415782ca8133 0xda416a87c1007e 0xb7c17381cf0f86)) (q (w 0xd4c6288391084e 0x6c3ec80990322 0x1f143e387cb09f2 0x134024896f1b4e) (w 0x3ea04cc02900da 0x13b43e681a900ce 0x1f1404080290092 0x1b404c84ed0f9a))))) (q (q (q (q (w 0x1a64012865e80cf 0xb9c19382bb0312 0x35402386b90d5a 0xb9417a87c301a6) (w 0x743ec815f083e 0x1f1c27c801b0182 0x13c3e487c50f9e 0x6440fc828f00ce)) (q (w 0xa402680490236 0x122c106402580da 0x28a023c029009e 0xe9c25d83cb0dc2) (w 0x20617982b90d3e 0x12247638ecd0051 0x1f6204cc4ed0f9a 0x13c04c80a38102))) (q (q (w 0x13b43e684891d8e 0x26602487c90f76 0x1eec04c80470145 0x13b476387cd0f92) (w 0x13c02480250912 0x1f1a012c06700da 0x1f2402787cf091e 0x11ac3d440998092)) (q (w 0x12c45d7811105be 0xa402782b90952 0x9403380988147 0x1b4c05187d8804b) (w 0x6443e6804f0142 0x13c36987d9008e 0x13427887cd1a5a 0x1f14014806d09ea)))) (q (q (q (w 0xf43e14025804a 0x2a2c4d8811700de 0x12a425a84b30a1a 0x4bc2a6848d021e) (w 0x1f643e38ba50682 0x6c27889130d3e 0xbd417980d301aa 0x1264659815702a2)) (q (w 0x554014804f07ca 0x1f2c29080490f92 0x1414148403d804a 0x42c736861d0506) (w 0x10b41ef83830862 0x91401f82f30d3e 0x1f2402781910156 0x32cc014804d0092))) (q (q (w 0x143423981ea808f 0x14142508bec80cf 0x32cc0ab804700ce 0xa401e802502aa) (w 0x11e2768cb2807b 0x9201ec025007a 0x1b0c0e840679966 0x41c175804d02be)) (q (w 0x55c00e81bb01ea 0x19c00d84f102ea 0x1243e48029009e 0x9601e8025008e) (w 0xae201ec4991a59 0x11c40fb40478f66 0x11c0b9850101fe 0x10c408583310f9a)))))) (q (q (q (q (q (w 0x120c20684190706 0x152c2988e710406 0x97c10b80550aa2 0xf40148315048a) (w 0x443e4803f09f2 0x52023c04f0092 0x34b200ac20d0952 0x11c0c880151cbe)) (q (w 0xfc27c803d009a 0xa401280110f92 0x563e68049009e 0x9463c821317a9) (w 0x1f3400a84f50912 0x12401e84f8802b 0x11c27a81ba808f 0x12401f87c9009e))) (q (q (w 0x83408140678022 0x13c3e682b90952 0x1b60148067009a 0x54036804f1cc1) (w 0x3b1a036c7cd004a 0x1be0148b5b18e6 0x13c76387bb0101 0x1f6403380490f92)) (q (w 0x5424484f500de 0x563e6806d004a 0x1f2402784990f95 0x12400a803f09da) (w 0x298a033c0250022 0x14ea036c3150862 0x19628780651c32 0x1f0403281ab0f95)))) (q (q (q (w 0x1b40c883530d3a 0x10bc216833f07be 0xbac17986a90d3e 0x6c3e4804f000e) (w 0x940088049007e 0x13b403380398072 0x4404c8029002a 0x5600a84f1004a)) (q (w 0x554012815b081d 0x12646694015802a 0x1f243e080d7009e 0x5402480250022) (w 0xa400a84ed0072 0x4400a84f10132 0x57200ac78b004a 0x38c63c402591e2))) (q (q (w 0x43e687c707a2 0x30cc0004029802a 0xee405b4039802a 0x94290815d0052) (w 0xfe1c0848c804b 0x365c07580dd08c9 0x40d780390c3a 0x32a42034039802a)) (q (w 0x644087845f060a 0x22dc0cc8bdf05aa 0x1f0c02487c90422 0x241828db4809f) (w 0x13345d68b1b0322 0x152c3e9861d0bae 0x13c12e87d10a6a 0x93412987c3098e))))) (q (q (q (q (w 0x13d4265805b067e 0x1243e48d2d07ca 0x1ec1d140659486 0xab428987130d92) (w 0xa52033c2f50e76 0x19c027824d1576 0x1243e485210aca 0x2aec620404f9486)) (q (w 0x1cec3e487c300cf 0x1b6696804905ea 0x1243e483f7034d 0x26c4d487d880df) (w 0x77c1e0843d05be 0x2cc43e9806f0322 0x36c02787d100da 0x290c01c87c100ca))) (q (q (w 0x27c2238449089e 0xa41dc84f51a5a 0x1f343e482e50eaa 0x148400a80010092) (w 0x93c2204025804a 0x8a4692895704ba 0x540d782311262 0x14f436040398112)) (q (w 0xefc02282ad1886 0x1f243eb80390f82 0x13d43e58c070092 0x1f140da87c30f9a) (w 0x14201cc0150002 0x37c418684bd018e 0x540d789311866 0x13f401f88d6808b)))) (q (q (q (w 0x2e941b38012807f 0x1c4c3688513007e 0x36c03d865b0cc2 0x94c08a811700b6) (w 0x1143e08297055a 0x1f340da87c30072 0x2243e583e50f8a 0x1aa401483b909ea)) (q (w 0x1d2c37686f90e76 0xb9417b82f505d6 0x31fc29080150002 0x12401287c9180e) (w 0x87c1e1868a8027 0x474029402583c6 0xe65dd80148053 0xfe0c881a31be1))) (q (q (w 0x11600a844108d9 0x17ea027ccdd1476 0x644714861d0aae 0x14600a8e2b165a) (w 0x54000804f02f1 0x1f02029c0130566 0x14e029805b8436 0x14c0bc8ae300a1)) (q (w 0x400982b319ba 0x642029cc75002a 0x25a40224065957a 0x4c1598cdd00a6) (w 0x125a022c0150002 0xac454a406d87ca 0x205c23c884f0fea 0x31c08480d100da))))))) (q (q (q (q (q (q (w 0x1940c883791702 0x18472788cf0ac2 0xee4024858d138a 0x33740ae8b2509ea) (w 0x400982b300a6 0x14a022c045002a 0x2c94028804507fe 0x4c1598cdd00a6)) (q (w 0x1163e680150002 0x542208131007d 0xefc32a403f92d2 0x59c01f80518f8a) (w 0x4c1598053008a 0x10da030c0150002 0xfc3e082531576 0x1140b3815d07ca))) (q (q (w 0x400982b300a6 0x1ec43e24065802a 0x2cb41c685770b26 0xacc02987c300ca) (w 0x1f2c03080150026 0x1863e6805309ea 0x2d0c09d802d0285 0x27c4180824b0242)) (q (w 0x5641e1818d17e2 0x1840f68cc30262 0x13d40228167007e 0xacc00a800100a6) (w 0xd4152402d8026 0x1f5c0bd80d10fa2 0xbdc37687c9068a 0x12243e78ec70092)))) (q (q (q (w 0xd6009802d02f2 0x11630f849503e9 0x6ec06881770549 0xbcc38c8045088e) (w 0x1094559861c80a7 0x1eec0294061888e 0x1f2401a81910f9e 0x12400a800107c6)) (q (w 0x5400082250026 0x23bc3e440358f9a 0x1d2032c04900a7 0x1ac0208ce30c12) (w 0x9340c984c918d6 0x1c6415182a5038a 0x1f2402380d105e6 0x1f3c03282b90952))) (q (q (w 0x13d400a800107c6 0xb40248013006a 0x11449c806080db 0xbd439d87c9088e) (w 0x18602482f30e32 0x1d629e8ce300d5 0xa9469a81c50326 0xae406884a90546)) (q (w 0x6440368061008e 0x1243e482f30e32 0xf8c01a84f50f9e 0x4c01680150002) (w 0x1f3400a8001044a 0x5c0948008806b 0x6ec27c84510fae 0x15c06880dd01c2))))) (q (q (q (q (w 0x89402480150002 0x5e00a800102ba 0x2d5c30e89850011 0x37422384510fae) (w 0x344023801500ae 0x57404384f500ae 0x540008049002e 0x1f3400a8001044a)) (q (w 0x5e0168013006a 0x5e400a84e30001 0x1945998362806b 0x22c5fe805f088e) (w 0xc00a80010026 0x245a036c017006a 0x2ff402f806d1cee 0x5400080030116))) (q (q (w 0xbdc37680170f92 0xd427a80490026 0x1f0c62087c08007 0x1f2430e85d71a5a) (w 0x17e02482f50e76 0xd400b844700ca 0x14444c487c080db 0x20601687c303f6)) (q (w 0x26a02fc01700bd 0x61402f847f013a 0x24062808112ca 0x1cec17286b90322) (w 0xae43e780d105ea 0xbdc37689170852 0xd427a87c9008e 0x124036822b0462)))) (q (q (q (w 0x40018013002e 0x1d42d8405f802a 0x9c1ce83ad0e6a 0x17c70281910326) (w 0xae43e784a90456 0xd427a800300da 0x5400082f30e32 0x4112802d0026)) (q (w 0x76a001c7cd002a 0x114469687d700de 0x9e02487c9088e 0x26c14983610ab5) (w 0x12a43e287c10176 0x13d401380470572 0x411287c9006a 0x1cec0018017002a))) (q (q (w 0xb4024801305ea 0x5e63c80038f9a 0x6443e7806100c9 0x5400083e30026) (w 0x121c0354027805a 0x64c0108d230992 0xa941268285038a 0xae406884a90546)) (q (w 0x1c640c88027008e 0x5400083e305e6 0xbd439d87c90f9e 0xb4001801709ea) (w 0x30a010c0130092 0x187c6f8853d0326 0xb43e7844700a6 0x840c780130092)))))) (q (q (q (q (q (w 0x14442eb8348804f 0x213c4368b6707ca 0x121a01ac4a91cb6 0xf641b688a7037e) (w 0x34b43e987d10956 0xae41d382f30e32 0x175c126804080bf 0xd4030cd230546)) (q (w 0x11c15c80d100be 0x1f3c01081f9004e 0x13d400a80010f92 0x4c0168003002e) (w 0x1bc69640218092 0x111c22887d7023e 0x402b80d1007a 0x9347564027802a))) (q (q (w 0xcd42eb83050082 0x1f5c075861d1286 0x13d400a844708a2 0x27c4234035831e) (w 0x17c03087d6807b 0xd402380d1007a 0x840ae802703f2 0x400b83b909ea)) (q (w 0xb40098003002a 0x186c1428df08007 0xc3e640218542 0xf9455d83488007) (w 0x114469689390fae 0x1243e487cf088e 0x9e0098017005a 0x1f0405d829304c9)))) (q (q (q (w 0x13d401380470f8a 0x1cec17286b9002e 0x1f24016801305ea 0xe3e680490006) (w 0x13e43e3804f1901 0x4c15980150002 0x33740b340178092 0x540008017007e)) (q (w 0x1f5a00bc0130566 0x8c43e982770042 0x64c60380150002 0x1243e483450666) (w 0xc3e880130f9e 0xd14293853d0016 0x1f3c60387c70a22 0x1f2400980150002))) (q (q (w 0x5c00187d10092 0x111c22884d88043 0x1262013c0490f92 0x9342eb80271172) (w 0xf9453785110692 0x8427a87cb0f9e 0x1cec38c80170fa2 0x1f2400982f505e6)) (q (w 0xa00bc7cd0092 0x1f1c010cc81171a 0x1f5c1df836c804f 0x245c1c68e76805b) (w 0x4c201ac447165a 0xd403387c30332 0x88c01c87d3005a 0x9c27a80890f96))))) (q (q (q (q (w 0x5400087cf180e 0x5c3e087c90566 0x1cec17b86ed0006 0x9e024801305ea) (w 0x1f2c156800b0f85 0x144401087c709ea 0x5400087cf180e 0x1f4400b87c10f92)) (q (w 0xbd439d8003004e 0xe3e680490026 0x592005c5d70ce5 0xf941a485130d0e) (w 0x1f2c3ec89610fae 0x6c00a80bd0f8a 0xc27685210aca 0x2bf4004401382ba))) (q (q (w 0x83c16f87c31286 0x1f643e98eb31606 0xb9435c80130f8a 0xc00e801b002a) (w 0x5e12686428027 0xbd439d82a3008a 0x1f2427682f30e32 0x8600d87d90092)) (q (w 0x64409b80170545 0x841348a670b22 0x41c3ec80d1088e 0x1f3c3e487bb00fe) (w 0x1bb415984f10036 0x4c17a873b05ee 0x5e00184ed0092 0x1f0c1518afd117d)))) (q (q (q (w 0x2c0c068820f05be 0x1fc3ec87d31d66 0x1bb400b87c50f92 0x4c17282f70d72) (w 0x13b4278801b0092 0x1e9a009c003003a 0x9d425c84471c62 0x25843eb83e505f6)) (q (w 0x1f2c3ec87d10062 0xb943a5869d0f92 0x2c447658a4b0a7a 0x13c400d80150092) (w 0x4c12e800309da 0x175c704804a802f 0x20bc1f285110b76 0x5402488271052))) (q (q (w 0x8627684f10036 0x1f643e883e50065 0x9e3e489390f96 0x1f3c17a873b0042) (w 0x13b400d8049002e 0x1f0a00bc0130006 0x854087820f017e 0x10cc3ec87d31606)) (q (w 0x1be434b87c50f92 0xb9417b82eb0d72 0x366c0c981af0f7e 0x13c400d8049192e) (w 0x4c12e801d09da 0x1f3a00bc003002e 0x4c34e8017004e 0xc276801b0092)))))))) (q (q (q (q (q (q (w 0x99405e83be8027 0xb9435c80150f8a 0xcaa00bc0130006 0x14340b887a705e2) (w 0x10c3eb8b330062 0x1f6406c80db088e 0x1f2c03f81070f8e 0x5c3e287c10f76)) (q (w 0x1ae4278801b002a 0xbdc37c86ed05ca 0x4c3e4800309da 0x136c25240178092) (w 0x2bf428680310b86 0x83c16f847d02e2 0x2c0c3e18eb3071e 0xb9435c84f1002a))) (q (q (w 0x1f6400987c509da 0x5c00187d30036 0x11f45e38b2a8027 0x1f3c3d381710a1a) (w 0xff401384a90972 0x1f641f2801304ba 0x1f2400b869d0f96 0x13c400d80150092)) (q (w 0xb6a009c00309da 0x1e410c4017826a 0x325c0c981af0f7e 0x862788049003a) (w 0x71c07781bd0481 0x9e43e184550a8e 0x1f041df8c4113aa 0x1e9c0b480950042)))) (q (q (q (w 0x1a1c341871f002e 0x7cc28785130e26 0x148405e87d712c2 0x1d2c27d801501e6) (w 0xbdc37c82e50eaa 0xbac34b82f50e76 0x1f2c02480130f92 0x1f6427887c709da)) (q (w 0x16a42b280030036 0x2ccc39887d6805b 0x51425480310b02 0xacc08384470a1a) (w 0x13c42768049005a 0x6c3ec801302aa 0x1a0c0b4402d8006 0x143c28980210e26))) (q (q (w 0x5407981f3002e 0x1be4172875509f6 0x1f24175869705ee 0x1f1c27687cb0092) (w 0x148400d87d909e2 0x1284018850c802f 0x2752010c01508fa 0x144c1df87130e16)) (q (w 0x25840f980170402 0x55429080210fae 0x1f2c02480130f92 0x159400d87d909da) (w 0x5e001802d0fa6 0x111c28684a9012d 0xb400b82b3020e 0x1be40aa84f10036))))) (q (q (q (q (w 0x13b43e583e505ee 0x12400987c90006 0x258429e8274802f 0x842238b2b0fae) (w 0x9c25487cf0a1a 0xf9400b825d07fa 0xb943a587cb0f8e 0x12400981550f92)) (q (w 0xc27684f10036 0x1f32009ca290007 0x6e4000401781d2 0x52010c003002a) (w 0x2e010801b0016 0x1f2c02480a50f91 0xc00887c109da 0x3232005c00b0042))) (q (q (w 0x1f4c18f81910472 0x2c3e18cbd0026 0x84278817d0f8e 0xa82001c0150006) (w 0x2e00181af046a 0x4e00182451c0d 0xa8a010c0030829 0x22c004826d01ba)) (q (w 0x64401280ad03c2 0x40d7800b0006 0x1b4c1eb4025802a 0x91c24f83cc804f) (w 0xb600181110626 0xc02680130b99 0x6940418c008027 0x14bc29880f902da)))) (q (q (q (w 0x85c23b80550c36 0x4c0248315048a 0x540008003021a 0x2b24596830e8067) (w 0xc00a820d189e 0x4b41238c3a806b 0x8c401784311cda 0x2d428d80cb072a)) (q (w 0x8d409c80c70882 0x1240c786b50306 0x946f58003002a 0x55408680010452) (w 0x54603800300ee 0xbe17384ce804b 0x11fc30d82310abd 0x13400a8315048a))) (q (q (w 0x60444e403d8006 0x1f3400a80010042 0x863e680510006 0x175c12380cd0fb1) (w 0x146c0658e6d0b02 0x8d409c8441016a 0x5402486b50306 0x1f4a01fc7cb0006)) (q (w 0xfc66d4027804e 0x1f2422887cf004e 0xc3e580490fae 0xefc06480f6804f) (w 0x540008021004e 0x1f2c3e28003021a 0x1f243eb84510f86 0xba010c7cd0092)))))) (q (q (q (w 0x1f14013c7d90136 0xbc0168dea805f 0x1f4c1b687cf1b4e 0x301c01283bf0072) (w 0x43eb802100ee 0xc02487c9002a 0xd52010c7c30f9a 0x1f0c3e687c50066)) (q (w 0xd401340258042 0x940c8819b0f4e 0x1f140098da70fa6 0x8402687c30f9a) (w 0xfac3ec40258006 0x11fc30d855f0ab6 0x63c18a8245088e 0x13430387cb002a))) (q (q (w 0x111c10e40278006 0x26c48786d311e6 0x181c3e580930fb2 0x1f3401381910092) (w 0x94001804d0f8a 0x642013c0210f86 0x301c012803d0446 0x4010804d004e)) (q (w 0x52010c003002a 0x6e40104017802e 0xdaa010c0150002 0x1d5a012c003035e) (w 0x12418082470842 0x8ac66c80278006 0x5b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033811097),(1,115),(3,1058472921126355058),(5,127005875413167),(6,103375480398456633684475911),(7,108202698242195238399959087),(8,1581239),(9,136905372786906),(10,152),(11,15033966625),(12,9298199468923451842674),(13,2072801),(14,15100993671),(15,62480652945560966867165760774480781391),(16,15034171578),(18,127006143865007),(19,1139513522210070696),(20,102816485187731),(21,9298276030114096889970),(22,139104395681967),(24,15101305032),(27,76171182126842489584107552),(28,16175071377),(36,215),(38,136903828775026),(41,136353803935833),(42,1099002568523849842),(44,108207347285591268805853271),(45,136352328237088),(46,76473745668155128153440370),(49,842266599142613106),(52,108208011521560239305146455),(56,8338910206652744671346),(57,60154585139554270059073790462032248904),(59,105563586183201),(61,1824007880823758854),(62,71031291772857637833588850),(66,15503769769),(71,9039963065737721258098),(72,12550774938),(83,6899870508621059113074),(84,1121516166265012338),(87,6899870505871676227698),(88,8338910223695779127410),(89,136343804370976),(90,14161666199),(96,123707944304754),(103,8486434621845811880075),(111,139104933027954),(115,1008911881728106529),(118,1098981675721973874),(126,5111781309108951312365473080549416),(127,932341341542989970),(128,8670987648018593210482),(130,842273747042017394),(134,123159933730930),(137,481918149437284378),(140,16107921505),(145,102814874558598),(147,76473413509683054946721906),(158,134155587002482),(162,584378731273543600310540943520),(163,1121520014421336178),(164,41875225666775960253572029703384686624),(165,2535600817310994151401200980156456),(166,123707944550432),(167,5111721883151362335667505186168864),(169,4612167953621134778447),(175,6899906534668695027826),(176,74962256118053583094415457),(183,139102583791803),(207,136904768757913),(219,1103511113872875695),(228,128657490829387),(232,1441290432110084152),(238,1121523313359118511),(242,124257364779122),(281,9150449851753615007760),(282,100617462112370),(283,102816485367922),(290,136905640812658),(292,563009333223759931),(299,129208120270962),(300,74962256289195864613126176),(304,134705409581170),(305,1103450635766685788),(307,1585320401323098144),(309,102816619585650),(311,102816350888050),(314,1693419988130267224),(332,1711436585662906428),(348,53332488683552),(368,9334894770645156020338),(370,413),(373,432),(377,420),(378,416),(379,428),(392,9003029041347177382002),(394,136903694655602),(436,846779546565165170),(439,76171477274727327368290418),(443,8154379702874804502676),(449,1121511768487010418),(451,8855495628299160641650),(453,7896156836882275721362),(459,9298140877040802078813),(468,15503999145),(472,8338910223695174844530),(479,136352328237113),(493,66527433523256),(500,124255217016946),(504,6936818041062914310258),(506,6936818041063652671602),(512,563012631691485213),(523,1135043461982658740),(531,486447589735653418),(546,896338411952406323784640643119),(553,1053962173196869770),(559,103916399558813),(560,73752518646206061589266546),(561,842273747377660018),(609,108208048433061136637419590),(610,13208954254043841880134),(612,9298276029017134923869),(618,544988885588303904),(622,1794192),(626,4543735174600477716932271952494728),(676,8670811988391068262553),(688,1117025214578606280),(730,108208011521560239842902054),(737,995415378242396298),(789,563013732679901244),(823,1139544862251368636),(834,3350817),(835,3187043),(837,15772237997),(846,1843278),(852,3547447),(861,3383643),(865,3547457),(870,224306009833544),(878,3514703),(886,3514711),(888,842272097640358027),(908,3449191),(949,8855419025870922981469),(973,8043744299720272879769),(985,1135030266030686301),(989,126457662332999),(1079,1040445325121503367),(1091,3449209),(1126,8486524694388450672815),(1143,136345952133207),(1145,3416445),(1158,3579082729848245288992),(1159,3408064),(1161,3416411),(1170,8301904130713262031001),(1190,109417084915129649931706447),(1209,108202661326189092844003375),(1216,1058448728514699406),(1226,896306371543924372040243961903),(1227,3416427),(1267,9298280541963685781725),(1270,123709622419609),(1274,96218677321870),(1294,106115422724249),(1300,16174817460),(1354,72846488039968136470396960),(1360,12766200854575686836250),(1405,846779546028187787),(1408,11806479223652350386217),(1414,76171182131347189529133243),(1416,1135039612953878729),(1422,8560329705972183711912),(1486,1121523315976560841),(1519,1058448728716075162),(1533,981904030141407378),(1539,123158188392481),(1575,139101979648157),(1576,131957099831405),(1578,136905372827849),(1585,106115020071065),(1610,102816283992218),(1630,106115422920864),(1644,132503232176296),(1645,16174710959),(1647,1121530463741853863),(1667,1117024664621359272),(1719,842273747176325270),(1733,102816283992234),(1747,15503081578),(1754,846779546028318867),(1767,11437787536558037327910),(1781,12081029265),(1785,222109000056931),(1809,106114617417881),(1821,15237573608169932406810),(1846,134154512908402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2088326 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xbe3e488ef0571 0x1dc02480338f66 0x40108003005a 0x9c019402d802a) (w 0x40108049031a 0x37ac0004033802a 0x1dac0174035802a 0xc03b802d0092)) (q (w 0xc03b8033006a 0x124413a884e805b 0x1c0438286bb110e 0x200201ec05304ce) (w 0xac43a587f51c76 0x13242288a9504ea 0xe2c73685d7007a 0x301c1e2837d073a))) (q (q (w 0x14e411885af0a7a 0x43c1ac808d0362 0x95c0578afb07e2 0xa401382ff0f8a) (w 0x943e481e5046e 0x8ac01680490042 0x540008003021a 0x54000822b19b2)) (q (w 0x158c22983c4804f 0xd6404681b10a72 0x63417f8afb07e2 0xfc201ec003070e) (w 0x77c181803f90de 0x10601e80030322 0x1fd2021c3590109 0x1f5c0a4881709aa)))) (q (q (q (w 0xd4603804305c2 0xb4013803d0082 0x4001810d004a 0x2432012c021002a) (w 0x2fec3d980ed05be 0xc541228127088e 0x1dc01080490706 0x9400180130f8a)) (q (w 0x13406f805c8027 0x9846c540278006 0x21bc05385310c36 0x434026819103be) (w 0x5400080130006 0x18a01ac021004a 0x139201ec00307d2 0x77c01e80f10076))) (q (q (w 0x4001804d0322 0x88c0248021002a 0x77c4378035173a 0x77408680130322) (w 0x13400a80210002 0xc52009c003004a 0x1241c1802917f6 0xfc08640298006)) (q (w 0x54000830303be 0x8400980290322 0x4e0018025009a 0x2d40958d6f019d) (w 0x6dc5ef8e6d0172 0x63c0f282370a36 0xda2012c003031a 0xa60ef8003040e))))) (q (q (q (q (w 0x2441038db50255 0x940c88029019e 0xd60018462804b 0x400180250219) (w 0xb40268021002a 0x2332012c0130006 0xc0f2823705fe 0xae41cb8160805b)) (q (w 0x50409f83768077 0xc0c00a8c4f0c7e 0x2407f80230076 0x1f241fa87d708a2) (w 0xc0c6da80e7044a 0xa410582230de2 0x1240c881df021a 0x840098025005a))) (q (q (w 0x8e00180150002 0x8946da8cdf01fd 0xc0c16a8261021a 0x94016819103be) (w 0x8400a80010026 0xda014c0230006 0x8c01380290202 0xb40c8822501ce)) (q (w 0x40108013004a 0x1f2011c003002a 0x146c4c0808d0246 0x9641ee8232804f) (w 0xa633785d702c2 0xa40a780fd1095 0x8a411589f5059e 0xec40738009011a)))) (q (q (q (w 0x1340de802d0092 0xd406780270202 0x4c012810d0046 0x5400080030042) (w 0x9bc170802a8013 0x33c0138009000a 0x434011804d006a 0x4c012802d0006)) (q (w 0x1f3400a80010042 0x11841228032800b 0x1400b80210006 0x644026802e8013) (w 0x5400082210012 0x5bc3d980170006 0x60248021000a 0x1f32004ca1d0029))) (q (q (w 0x8400280090002 0x462002c4dd0003 0x1f3400080050072 0x52002c14d0003) (w 0x4276800300e2 0x369c4ca87d28013 0x13b43e580031452 0x6c3ec84f10f8e)) (q (w 0x67c2da40138002 0x67429e8a29002f 0x1efc00987cf001e 0x10043d38c631c46) (w 0x1f0c3e087c70fb2 0xbcc4cb87190f96 0x1f24002801105ea 0x13b400180150092)))))) (q (q (q (q (q (w 0x1600084f10036 0x32540af80a906dd 0x6c00e826b0246 0xc00084ed000e) (w 0x4142a4851a803b 0x5402480b104d6 0x8600084ed0006 0x5411382211249)) (q (w 0x7401040238002 0x860168cda803b 0x14060801d00b5 0xc2012c0010006) (w 0x11f4286807306ca 0x244c00a80c102e2 0x369c0a9890f132e 0x1427887c70006))) (q (q (w 0x13b43e5801b0fb2 0x2cc00080490f92 0x30400e87c10f8a 0x9e0008003000a) (w 0x170c087868b1541 0xfd40c886f10952 0x11f4026850d08be 0x3040b8802d004a)) (q (w 0x144878913002a 0x13b427880030f96 0xaa012c0270002 0x6c00187d71b9e) (w 0x143c0f2819f0002 0x3c0ce89730a7a 0x9c3e780250f7e 0xbcc3e086a90e32)))) (q (q (q (w 0x3043e2801d05d6 0x1f240018005002a 0x427887c70092 0x2c7423e8d06804b) (w 0x143c00c83a90a1a 0x1f1c3e58007129a 0x5f465e8a290046 0xbd44cb8005002a)) (q (w 0x13b400d80250022 0x9e00084f10006 0x3c0ce853d002d 0x28a438c80270f9e) (w 0x1f0465e87bf05e6 0x94008817d0046 0x12400287c90f8e 0x1600084f1002a))) (q (q (w 0x11ec4f6858f0ac1 0x4f2007c0150002 0x6c00184d70c0a 0x105c02a40178002) (w 0x8d400bc0170a1a 0x6c27680030012 0x2600281550002 0x13b400181e5002d)) (q (w 0x140aa80010036 0x74400583be802f 0x6c17586c319b6 0x1ec6f9400b8002) (w 0x2c3df8113088a 0xc42868447001a 0x143e481551622 0x1b7448789970f96))))) (q (q (q (q (w 0xb9c02482f70dda 0x1f1400d87d90f86 0x1c0e48da70a42 0x13c43e384ed0006) (w 0x52c213400b8002 0x25346288b010c56 0x1c6d3800b0fa6 0x1f5c3e387cb0a42)) (q (w 0xbac361890f132e 0xb9c27684f10006 0x1f1400d87d90f86 0x13140a2400b8002) (w 0x143425482490b02 0x1f143ec8155001e 0x13b400d82f30e32 0x2c3dd87cf0f86))) (q (q (w 0x13c402480050f92 0xefc0e8400d8002 0x304006851b0012 0x6c00182eb0d86) (w 0x1b32004c0010016 0x5a422584550d0a 0x143c1e483d3003e 0x1f3c00487d300d2)) (q (w 0x13ec00a80f30016 0x30409980050f92 0xbdc37687d70f8e 0xbcc38c82e50e96) (w 0x427880030092 0x14f422383da8013 0x160401885b10a1a 0x7244a6856b1622)))) (q (q (q (w 0x140aa80071b4e 0x13b400d87cb0006 0x2e00084f10f8e 0x1a44b980210f7d) (w 0xefc287800b0f9e 0x2400e80170f82 0x243c17989970e32 0x30402487c90fae)) (q (w 0x427887c70006 0x279c62882488013 0x1f6400184ed000e 0x143425487c50036) (w 0x400a800908fa 0xc42005c00502aa 0x1c6414c85d70986 0x1eec48782f311e6))) (q (q (w 0x1f24173800b0f9e 0x1f6427684f10092 0x135c25487c50036 0x54004847d0a1a) (w 0xc060800502aa 0x54c039400b8002 0x1f1c3e587c91b4e 0x143401883650fb2)) (q (w 0x55400a800908fa 0x243c4cb8913000a 0x6c024800b0f86 0x4278800309da) (w 0x6441058c54801b 0xc276804d028e 0x2423e850d0062 0x40028155002a))))))) (q (q (q (q (w 0x2c3404784c2801f 0x1bc42e184db0322 0x11f42868147009a 0x1c640aa80150012) (w 0x30400587c305e6 0x1f3c276801b0006 0x143e4800d0f76 0x3c00084f10092)) (q (w 0x1f44131813c8017 0x3c3e9800b0a36 0x11f428684a9001a 0xc00a87d90012) (w 0x140aa80010036 0x265428b80588013 0x1efc34387d30026 0x318c71186811452))) (q (q (w 0x1f0c20087a702d6 0x1f2c3e387d90fae 0xbd417989970e32 0x13ec001801501e6) (w 0x4278801b09da 0x143e480090646 0x341c286400b8092 0x143c00c83a9163a)) (q (w 0x8c0018007129a 0x2c65e8a290d3a 0xbd44cb87cb02aa 0x4400084ed0036) (w 0x16d2003c0050012 0x1c6400387cf033a 0x32f43df8a2905e6 0x4278800b0046)))) (q (q (w 0x2400887c102aa 0x642002c049000a 0x1402681470f36 0x427684f10012) (w 0x2480150006 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h40 h55 h59 h61 h79 h88 h92 h95 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2088326 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4049,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1107 82),(R Z2116 u97 97),(R Z3015 u114 114)⟩,⟨Z329,(R u82 Z1319 82),Z2270,Z3469⟩,⟨Z604,Z1533,(R u40 Z2453 40),Z3758⟩,⟨(R Z825 u79 79),Z1860,Z2753,Z3914⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4076,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u88 Z1210 88),Z2166,Z3177⟩,⟨(R u1 Z417 1),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u111 Z2313 111),Z3574⟩,⟨Z652,Z1552,Z2594,Z3800⟩,⟨Z937,Z1905,(R Z2800 u114 114),Z3937⟩⟩,⟨⟨⟨Z194,Z4122,Z194,Z194⟩,(R u88 Z1229 88),(R u111 Z2209 111),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z472,Z1447,Z2344,Z3618⟩,⟨Z704,Z1751,Z2654,Z3841⟩,⟨(R u18 Z985 18),(R (R Z1984 u47 47) u55 55),(R (R Z2938 u59 59) u61 61),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨Z244,Z4154,Z244,Z244⟩,Z1265,Z2242,Z3327⟩,⟨Z546,Z1501,Z2375,Z3697⟩,⟨Z794,(R Z1795 u97 97),(R Z2697 u114 114),Z3883⟩,⟨Z1052,Z2065,Z2977,Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4059,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u88 (R u82 Z1114 82) 88),(R u34 Z2131 34),Z3086⟩,⟨Z336,(R u82 Z1332 82),Z2276,Z3491⟩,⟨(R Z615 u92 92),Z1538,(R u111 Z2468 111),Z3762⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1875 u33 33),(R Z2776 u50 50),Z3918⟩⟩,⟨⟨⟨Z139,Z4104,Z139,Z139⟩,(R u88 Z1214 88),Z2185,(R Z3198 u61 61)⟩,⟨(R u65 Z434 65),Z1395,Z2329,Z3579⟩,⟨Z664,(R Z1629 u31 31),(R (R Z2616 u55 55) u59 59),Z3816⟩,⟨Z952,(R u40 (R u34 Z1917 34) 40),Z2859,Z3944⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4128,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u88 Z1233 88),Z2224,(R u63 Z3268 63)⟩,⟨Z498,(R (R Z1470 u31 31) u61 61),Z2357,Z3637⟩,⟨Z718,Z1766,(R Z2671 u50 50),Z3854⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u40 Z2014 40),Z2958,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨⟨Z276,Z4158,Z276,Z276⟩,Z1273,Z2255,Z3337⟩,⟨Z558,Z1510,Z2379,Z3719⟩,⟨(R Z799 u15 15),(R u34 Z1801 34),Z2710,Z3895⟩,⟨Z1059,Z2080,(R Z2991 u50 50),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4064,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1129,(R u98 Z2151 98),(R Z3093 u59 59)⟩,⟨(R Z351 u79 79),Z1343,(R (R Z2300 u47 47) u61 61),Z3538⟩,⟨Z625,Z1542,Z2499,Z3771⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1886,Z2783,Z3925⟩⟩,⟨⟨⟨Z177,Z4110,Z177,Z177⟩,(R u88 Z1218 88),(R (R Z2196 u47 47) u59 59),Z3220⟩,⟨(R u65 Z443 65),Z1401,Z2333,Z3594⟩,⟨(R Z670 u79 79),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2624,Z3828⟩,⟨Z962,(R u98 Z1948 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3950⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4132,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1247,Z2229,(R u63 Z3272 63)⟩,⟨Z512,Z1479,Z2363,Z3644⟩,⟨Z722,Z1780,Z2681,Z3866⟩,⟨Z1025,(R u40 Z2020 40),(R Z2962 u123 123),(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4162,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1282 u81 81),Z2259,Z3384⟩,⟨(R Z564 u79 79),Z1516,(R u127 (R u111 Z2416 111) 127),Z3733⟩,⟨Z816,(R u98 Z1828 98),(R (R Z2726 u55 55) u61 61),Z3902⟩,⟨Z1069,Z2093,Z2997,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4070,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1154 u24 24) u31 31) u55 55),(R u98 Z2158 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u88 Z393 88),(R (R Z1364 u31 31) u59 59),(R u111 Z2306 111),Z3553⟩,⟨(R Z639 u15 15),Z1548,Z2525,Z3787⟩,⟨Z926,(R Z1900 u97 97),Z2793,Z3931⟩⟩,⟨⟨⟨Z187,Z4114,Z187,Z187⟩,(R u88 Z1225 88),(R u111 Z2201 111),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z450 65),Z1407,Z2339,Z3614⟩,⟨Z694,(R u98 Z1736 98),(R (R Z2645 u119 119) u123 123),Z3833⟩,⟨(R Z966 u81 81),Z1958,Z2932,Z3957⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4138,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1259 u17 17),Z2233,Z3318⟩,⟨Z528,(R (R Z1497 u95 95) u125 125),Z2369,Z3670⟩,⟨Z790,Z1791,Z2691,Z3875⟩,⟨Z1038,(R u40 Z2028 40),Z2966,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨⟨Z310,Z4167,Z310,Z310⟩,(R u18 Z1290 18),Z2266,Z3451⟩,⟨Z575,Z1528,(R u111 (R Z2430 u79 79) 111),Z3739⟩,⟨Z820,(R u98 Z1841 98),(R (R Z2748 u119 119) u125 125),Z3908⟩,⟨Z1076,Z2109,Z3004,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4050,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1108 82),Z2117,(R Z3016 u114 114)⟩,⟨Z330,(R u82 Z1322 82),Z2271,Z3473⟩,⟨(R Z612 u92 92),Z1534,(R Z2458 u47 47),Z3759⟩,⟨(R Z826 u79 79),Z1866,Z2755,Z3915⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4077,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u88 Z1211 88),Z2170,Z3194⟩,⟨(R u1 Z421 1),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u111 Z2315 111),Z3575⟩,⟨Z653,Z1606,Z2598,Z3803⟩,⟨Z948,(R u40 (R u34 Z1906 34) 40),(R Z2802 u114 114),Z3938⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4123,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u88 Z1230 88),(R u111 Z2214 111),(R u63 Z3265 63)⟩,⟨Z486,Z1453,Z2345,Z3619⟩,⟨Z706,Z1754,Z2664,Z3847⟩,⟨(R u88 (R u82 Z997 82) 88),(R u111 Z1999 111),Z2946,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨Z249,Z4155,Z249,Z249⟩,Z1267,Z2252,Z3328⟩,⟨Z547,Z1502,Z2376,Z3706⟩,⟨Z795,(R Z1796 u97 97),(R Z2699 u114 114),Z3884⟩,⟨Z1053,Z2070,Z2978,Z4028⟩⟩⟩,⟨⟨⟨⟨Z88,Z4060,Z88,Z88⟩,(R u88 (R u82 Z1115 82) 88),(R u34 Z2134 34),Z3087⟩,⟨Z342,(R u82 Z1334 82),Z2285,Z3495⟩,⟨(R Z616 u92 92),Z1539,Z2474,Z3763⟩,⟨(R u82 Z906 82),Z1880,(R Z2778 u50 50),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨Z146,Z4105,Z146,Z146⟩,(R u88 Z1215 88),(R (R Z2191 u47 47) u59 59),(R Z3199 u61 61)⟩,⟨(R u65 Z437 65),Z1397,Z2330,Z3589⟩,⟨(R Z666 u79 79),(R (R Z1630 u24 24) u31 31),(R (R Z2619 u55 55) u59 59),Z3823⟩,⟨Z953,(R u98 Z1936 98),(R u40 Z2876 40),Z3945⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4129,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u88 Z1234 88),Z2226,(R u63 Z3269 63)⟩,⟨(R Z506 u66 66),(R (R Z1471 u31 31) u61 61),Z2358,Z3639⟩,⟨Z719,(R Z1769 u33 33),Z2678,Z3858⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u40 Z2016 40),(R (R Z2959 u123 123) u125 125),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨⟨Z282,Z4159,Z282,Z282⟩,Z1274,Z2256,Z3339⟩,⟨(R Z560 u79 79),Z1513,Z2380,Z3721⟩,⟨(R Z800 u15 15),(R u40 (R u34 Z1810 34) 40),(R (R Z2721 u55 55) u61 61),Z3896⟩,⟨Z1063,Z2083,Z2992,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4067,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1141,(R u98 Z2152 98),(R Z3094 u59 59)⟩,⟨(R Z352 u79 79),Z1344,(R (R Z2302 u47 47) u61 61),Z3539⟩,⟨Z628,Z1545,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3773⟩,⟨Z917,Z1888,Z2787,Z3928⟩⟩,⟨⟨⟨Z184,Z4111,Z184,Z184⟩,(R u88 Z1222 88),(R u111 Z2197 111),Z3221⟩,⟨(R u65 Z446 65),Z1402,Z2335,Z3595⟩,⟨Z671,(R u34 Z1719 34),Z2630,Z3829⟩,⟨Z963,(R u98 Z1949 98),Z2912,Z3951⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4135,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1248,Z2230,(R u63 Z3273 63)⟩,⟨Z516,Z1490,Z2365,Z3649⟩,⟨Z723,Z1781,Z2682,Z3868⟩,⟨Z1027,(R u40 Z2021 40),(R Z2963 u125 125),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4163,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1285 u81 81),Z2261,Z3385⟩,⟨Z565,Z1519,(R u127 (R u111 Z2420 111) 127),Z3735⟩,⟨Z817,(R u98 Z1829 98),Z2733,Z3903⟩,⟨(R Z1070 u81 81),Z2096,Z2998,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4073,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2160 98),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R u88 Z396 88),(R (R Z1366 u31 31) u59 59),Z2307,Z3560⟩,⟨(R Z640 u15 15),Z1549,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3789⟩,⟨Z934,(R Z1901 u97 97),Z2794,Z3934⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4115,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u88 Z1226 88),(R u111 Z2203 111),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z452 65),Z1411,Z2341,Z3615⟩,⟨Z695,(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3835⟩,⟨(R Z967 u81 81),(R u40 Z1959 40),(R (R Z2933 u59 59) u61 61),Z3959⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4139,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1260 u17 17),Z2235,Z3319⟩,⟨Z532,(R Z1498 u125 125),Z2370,Z3684⟩,⟨Z791,Z1792,Z2692,Z3880⟩,⟨Z1039,(R u40 Z2029 40),Z2969,Z4022⟩⟩,⟨⟨Z316,(R u18 Z1297 18),Z2267,Z3452⟩,⟨Z584,Z1529,Z2435,Z3741⟩,⟨Z821,(R Z1850 u104 104),(R (R Z2750 u119 119) u125 125),Z3909⟩,⟨(R u18 Z1083 18),(R Z2112 u97 97),Z3007,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4053,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1109 82),(R u34 Z2125 34),(R Z3017 u114 114)⟩,⟨Z332,(R u82 Z1323 82),Z2273,Z3475⟩,⟨Z613,Z1535,(R u111 Z2462 111),Z3760⟩,⟨(R Z827 u79 79),Z1867,Z2767,Z3916⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4078,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u88 Z1212 88),Z2172,Z3195⟩,⟨(R u1 Z424 1),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u111 Z2317 111),Z3577⟩,⟨Z654,Z1618,Z2604,Z3806⟩,⟨Z950,(R u34 Z1911 34),(R Z2804 u114 114),Z3939⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4124,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u88 Z1231 88),(R Z2220 u123 123),(R u63 Z3266 63)⟩,⟨Z488,Z1455,Z2355,Z3620⟩,⟨Z713,Z1763,Z2665,Z3848⟩,⟨(R u82 Z999 82),(R (R Z2007 u104 104) u119 119),Z2947,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨Z262,Z4156,Z262,Z262⟩,Z1268,Z2253,Z3333⟩,⟨Z548,Z1503,Z2377,Z3716⟩,⟨Z796,Z1799,Z2700,Z3885⟩,⟨Z1057,Z2076,(R Z2989 u50 50),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4061,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1120 82),(R u98 Z2145 98),Z3091⟩,⟨Z345,(R Z1337 u92 92),(R (R Z2297 u47 47) u61 61),Z3496⟩,⟨(R Z617 u92 92),Z1540,(R (R Z2487 u104 104) u128 128),Z3764⟩,⟨(R u82 Z907 82),Z1881,Z2781,Z3923⟩⟩,⟨⟨⟨Z172,Z4108,Z172,Z172⟩,(R u88 Z1216 88),(R (R Z2193 u47 47) u59 59),(R Z3200 u61 61)⟩,⟨(R u65 Z440 65),Z1399,Z2331,Z3591⟩,⟨(R Z667 u79 79),(R (R Z1631 u24 24) u31 31),(R (R Z2620 u55 55) u59 59),Z3826⟩,⟨Z960,(R u98 Z1937 98),(R (R Z2881 u24 24) u55 55),Z3946⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4130,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1235,Z2227,(R u63 Z3270 63)⟩,⟨(R Z509 u66 66),(R (R Z1473 u31 31) u61 61),Z2361,Z3641⟩,⟨Z720,Z1778,Z2679,Z3860⟩,⟨(R u82 Z1012 82),(R u40 Z2017 40),(R (R Z2960 u123 123) u125 125),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨⟨Z287,Z4160,Z287,Z287⟩,Z1277,Z2257,Z3341⟩,⟨(R Z561 u79 79),Z1514,(R u127 (R u111 Z2411 111) 127),Z3722⟩,⟨Z814,(R u40 (R u34 Z1811 34) 40),(R (R Z2722 u55 55) u61 61),(R (R Z3897 u15 15) u79 79)⟩,⟨Z1064,(R Z2088 u33 33),Z2994,Z4034⟩⟩⟩,⟨⟨⟨⟨Z113,Z4068,Z113,Z113⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),(R u98 Z2154 98),(R Z3096 u59 59)⟩,⟨Z353,Z1355,(R u111 Z2303 111),Z3540⟩,⟨Z637,Z1546,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3774⟩,⟨Z922,Z1894,Z2788,Z3929⟩⟩,⟨⟨⟨Z185,Z4112,Z185,Z185⟩,(R u88 Z1223 88),Z2198,Z3222⟩,⟨(R u65 Z447 65),Z1404,Z2337,Z3596⟩,⟨Z674,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2641 u119 119) u123 123),Z3830⟩,⟨(R Z964 u81 81),(R u98 Z1950 98),Z2920,Z3952⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4136,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1251,Z2231,(R u63 Z3274 63)⟩,⟨Z521,(R (R Z1495 u95 95) u125 125),Z2367,Z3651⟩,⟨Z777,Z1782,Z2683,Z3873⟩,⟨Z1032,(R u40 Z2025 40),(R (R Z2964 u123 123) u125 125),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨⟨Z300,Z4164,Z300,Z300⟩,(R Z1286 u81 81),Z2262,Z3441⟩,⟨Z571,Z1520,(R u127 (R u111 Z2422 111) 127),Z3737⟩,⟨Z818,(R u98 Z1839 98),Z2736,Z3906⟩,⟨(R Z1072 u81 81),Z2100,Z3001,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4074,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u88 Z1156 88),(R u98 Z2161 98),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R Z401 u104 104),(R (R Z1367 u31 31) u59 59),Z2309,Z3561⟩,⟨Z650,Z1550,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3792⟩,⟨Z935,(R Z1903 u97 97),Z2795,Z3935⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4119,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u88 Z1227 88),Z2205,(R (R Z3226 u125 125) u128 128)⟩,⟨Z459,Z1412,Z2342,Z3616⟩,⟨Z698,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2647,Z3837⟩,⟨Z970,(R u40 Z1962 40),(R (R Z2934 u59 59) u61 61),Z3960⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4140,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1262,Z2236,Z3321⟩,⟨Z541,(R (R Z1499 u95 95) u125 125),Z2371,Z3686⟩,⟨Z792,(R Z1793 u97 97),Z2693,Z3881⟩,⟨Z1043,(R u40 Z2031 40),Z2971,Z4023⟩⟩,⟨⟨Z319,(R u18 Z1303 18),Z2268,Z3456⟩,⟨Z595,Z1530,Z2448,Z3742⟩,⟨Z822,Z1852,(R Z2751 u125 125),Z3912⟩,⟨(R u18 Z1094 18),(R Z2114 u97 97),Z3010,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4056,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u88 (R u82 Z1113 82) 88),(R u34 Z2128 34),Z3071⟩,⟨Z333,(R u82 Z1331 82),Z2275,Z3488⟩,⟨(R Z614 u92 92),Z1536,(R u111 Z2465 111),Z3761⟩,⟨(R Z828 u79 79),Z1872,Z2768,Z3917⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4103,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u88 Z1213 88),Z2174,Z3196⟩,⟨(R u1 Z426 1),(R (R Z1393 u95 95) u123 123),(R Z2327 u125 125),Z3578⟩,⟨Z663,(R (R Z1628 u24 24) u31 31),(R (R Z2615 u55 55) u59 59),Z3813⟩,⟨Z951,(R u40 (R u34 Z1916 34) 40),(R Z2805 u114 114),(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4127,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u88 Z1232 88),Z2223,(R u63 Z3267 63)⟩,⟨Z497,(R (R Z1469 u31 31) u61 61),Z2356,Z3632⟩,⟨Z715,Z1764,(R Z2670 u50 50),Z3849⟩,⟨(R u82 Z1000 82),(R u40 Z2013 40),Z2948,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨⟨Z275,Z4157,Z275,Z275⟩,Z1271,Z2254,Z3335⟩,⟨Z554,Z1504,Z2378,Z3718⟩,⟨Z797,(R u40 (R u34 Z1800 34) 40),Z2706,Z3886⟩,⟨Z1058,Z2077,(R Z2990 u50 50),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4063,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1121 82),(R u98 Z2148 98),(R Z3092 u59 59)⟩,⟨(R Z350 u79 79),Z1341,(R (R Z2299 u47 47) u61 61),Z3536⟩,⟨Z618,Z1541,Z2488,Z3765⟩,⟨(R u82 Z910 82),Z1882,Z2782,Z3924⟩⟩,⟨⟨⟨Z176,Z4109,Z176,Z176⟩,(R u88 Z1217 88),(R (R Z2195 u47 47) u59 59),(R Z3201 u61 61)⟩,⟨(R u65 Z441 65),Z1400,Z2332,Z3593⟩,⟨(R Z668 u79 79),(R u88 Z1646 88),Z2623,Z3827⟩,⟨Z961,(R u98 Z1938 98),(R u88 Z2898 88),Z3949⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4131,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1236,Z2228,(R u63 Z3271 63)⟩,⟨(R Z510 u66 66),Z1478,Z2362,Z3642⟩,⟨Z721,Z1779,Z2680,Z3861⟩,⟨Z1023,(R u40 Z2019 40),(R (R Z2961 u123 123) u125 125),(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨⟨Z288,Z4161,Z288,Z288⟩,Z1280,Z2258,Z3349⟩,⟨(R Z563 u79 79),Z1515,(R u127 (R u111 Z2414 111) 127),Z3724⟩,⟨Z815,(R u98 Z1827 98),(R (R Z2724 u55 55) u61 61),Z3901⟩,⟨Z1065,(R Z2089 u33 33),Z2995,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4069,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R Z1153 u24 24) u31 31) u55 55),(R u98 Z2157 98),Z3111⟩,⟨(R u88 Z391 88),(R (R Z1363 u31 31) u59 59),(R u111 Z2304 111),Z3543⟩,⟨Z638,Z1547,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3784⟩,⟨Z924,Z1898,Z2789,Z3930⟩⟩,⟨⟨⟨Z186,Z4113,Z186,Z186⟩,(R u88 Z1224 88),Z2200,Z3223⟩,⟨(R u65 Z449 65),Z1406,Z2338,Z3613⟩,⟨Z675,(R u98 Z1735 98),(R (R Z2642 u119 119) u123 123),Z3832⟩,⟨(R Z965 u81 81),(R Z1955 u104 104),Z2922,Z3955⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4137,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1254,Z2232,Z3317⟩,⟨Z522,(R (R Z1496 u95 95) u125 125),Z2368,Z3661⟩,⟨Z789,Z1789,Z2690,Z3874⟩,⟨Z1037,(R u40 Z2026 40),Z2965,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨⟨Z306,Z4166,Z306,Z306⟩,Z1288,Z2265,Z3445⟩,⟨Z572,Z1527,(R u127 (R u111 Z2425 111) 127),Z3738⟩,⟨Z819,(R u98 Z1840 98),(R (R Z2747 u119 119) u125 125),Z3907⟩,⟨(R Z1074 u81 81),Z2106,Z3003,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4075,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2163 98),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z406,Z1381,Z2311,Z3572⟩,⟨Z651,Z1551,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3793⟩,⟨Z936,(R Z1904 u97 97),Z2799,Z3936⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4120,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u88 Z1228 88),(R u111 Z2207 111),(R (R Z3227 u125 125) u128 128)⟩,⟨Z460,Z1413,Z2343,Z3617⟩,⟨Z701,Z1746,Z2652,Z3840⟩,⟨(R u18 Z972 18),(R u40 Z1965 40),(R (R Z2935 u59 59) u61 61),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4153,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1264,Z2240,Z3325⟩,⟨Z542,Z1500,Z2374,Z3688⟩,⟨Z793,(R Z1794 u97 97),(R Z2696 u114 114),Z3882⟩,⟨Z1051,Z2064,Z2972,Z4024⟩⟩,⟨⟨(R Z322 u15 15),(R u18 Z1306 18),Z2269,Z3458⟩,⟨Z598,Z1532,(R u40 Z2450 40),Z3756⟩,⟨Z823,Z1854,(R (R Z2752 u119 119) u125 125),Z3913⟩,⟨(R u88 (R u82 Z1103 82) 88),(R Z2115 u97 97),(R Z3013 u114 114),Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
