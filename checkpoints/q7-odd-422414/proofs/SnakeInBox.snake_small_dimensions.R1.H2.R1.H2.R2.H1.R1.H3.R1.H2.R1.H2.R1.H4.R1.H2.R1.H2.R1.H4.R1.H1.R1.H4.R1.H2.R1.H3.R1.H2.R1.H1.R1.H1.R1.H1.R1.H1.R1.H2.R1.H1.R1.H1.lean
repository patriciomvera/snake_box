import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2542921 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 123155772080156) (lf 141838208024582) (lf 141838208024582)) (lf 96768768688270) (lf 53331750363153) (lf 132506789224625)) (node (node (lf 783705509597364358) (lf 138552827412566) (lf 783705509597364358) (lf 783705509597364358)) (lf 4094074931) (lf 12617996333166656897046) (lf 16980541676)) (node (lf 50031738707987) (lf 68723570860061) (lf 121510733455517) (lf 3473719)) (node (lf 3288670247) (lf 15638012041) (lf 7584161895) (lf 3506539))) (node (node (node (lf 10134610055) (lf 1966192) (lf 10134610055) (lf 10134610055)) (lf 35737416572945) (lf 132505178546321) (lf 16443662563)) (node (node (lf 7674566190327676371080) (lf 133056611369066) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1396146674501828630) (lf 6510288981) (lf 8657838145)) (node (lf 720662262378037388) (lf 11806492703664571351072) (lf 6510338127) (lf 3547567)) (node (lf 1400875) (lf 981897982156300426) (lf 59930564976683) (lf 3424627))) (node (node (node (lf 2885902347) (lf 131953610063926) (lf 2885902347) (lf 2885902347)) (lf 106114751733905) (lf 12470512453668838203410) (lf 8389566517)) (node (lf 14161207443) (lf 4362543157) (lf 12765570287955625000986) (lf 3244303)) (node (lf 106113677893777) (lf 56630687899719) (lf 123709890961569) (lf 3162451)) (node (lf 129205167022219) (lf 14027432077) (lf 62129722712141) (lf 3441021))) (node (node (node (lf 918828891648401546) (lf 126456722931776) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225610002451) (lf 16443416787) (lf 7852597305)) (node (lf 118209782145159) (lf 1414162721943142426) (lf 68725987057755) (lf 3244331)) (node (lf 56628540203047) (lf 1035941177416278150) (lf 1892455) (lf 3440993)) (node (lf 15906250925) (lf 114363102478534) (lf 139104127393965) (lf 113259361976336)))) (node (node (node (node (lf 9799024774) (lf 133051376877596) (lf 9799024774) (lf 9799024774)) (lf 35737416622125) (lf 114912858316945) (lf 132506990543024)) (node (node (lf 44531361898505) (lf 131956025983066) (lf 44531361898505) (lf 44531361898505)) (lf 7852236853) (lf 14564384979) (lf 139104597410012)) (node (lf 120407060603027) (lf 68723839311917) (lf 139103322218709) (lf 3391803)) (node (lf 3825541129) (lf 58829979639883) (lf 7047274537) (lf 3309933))) (node (node (node (lf 13355901063) (lf 123156980039726) (lf 13355901063) (lf 13355901063)) (lf 106114751783085) (lf 8855378520966094717072) (lf 134706483585203)) (node (node (lf 1204243) (lf 138554706460786) (lf 1204243) (lf 1204243)) (lf 12416639143) (lf 6510288969) (lf 3219847)) (node (lf 990878240020267148) (lf 106115221553312) (lf 12913153249393756520526) (lf 3293509)) (node (lf 32438747488267) (lf 6241755211) (lf 1630362445917274154) (lf 3252619))) (node (node (node (lf 10403029131) (lf 117660227125306) (lf 10403029131) (lf 10403029131)) (lf 7084346957107568115856) (lf 133605361377491) (lf 134706483601589)) (node (lf 1946329107) (lf 532537) (lf 121510733439131) (lf 3490073)) (node (lf 105563922071696) (lf 12027664488512367419398) (lf 1013430876934635680) (lf 3424599)) (node (lf 1053944578930204810) (lf 44535523139655) (lf 68727060930637) (lf 3383707))) (node (node (node (lf 43431850270727) (lf 138551351017536) (lf 43431850270727) (lf 43431850270727)) (lf 102816485367955) (lf 14564368533) (lf 1693423836420964408)) (node (lf 5972959255) (lf 12550815898) (lf 53332555767837) (lf 3440943)) (node (lf 10847144912192706764806) (lf 5973286983) (lf 1612345848116297798) (lf 3309923)) (node (lf 26941189349391) (lf 113813011087502) (lf 1974385) (lf 126453501706256)))) (node (node (node (node (lf 2617368583) (lf 1523770) (lf 2617368583) (lf 2617368583)) (lf 26941189333009) (lf 132506252353743) (lf 64329148555347)) (node (node (lf 82209907356971112272592904) (lf 131956428636256) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12416622741) (lf 972895731106496662) (lf 8658067569)) (node (lf 120409073868947) (lf 95509714816837451367415836) (lf 139103322218653) (lf 3277117)) (node (lf 15637749927) (lf 12175328513094859710474) (lf 132506789404841) (lf 3408241))) (node (node (node (lf 2751602697) (lf 102266795671606) (lf 2751602697) (lf 2751602697)) (lf 97318524493969) (lf 63228026200147) (lf 133605898215603)) (node (lf 3422773267) (lf 35737953558581) (lf 123709622509769) (lf 3326211)) (node (lf 4362346525) (lf 106115221553312) (lf 53332690051105) (lf 3162443)) (node (lf 10994736874783114616842) (lf 7315529805) (lf 130307900137643) (lf 3449251))) (node (node (node (lf 13624270987) (lf 128655343566906) (lf 13624270987) (lf 13624270987)) (lf 8855301943827363070096) (lf 1089988771796639890) (lf 134706416484532)) (node (lf 98966516703378) (lf 105565532897460) (lf 990912328639266970) (lf 3195173)) (node (lf 1417385) (lf 127008023060679) (lf 1859683) (lf 3391835)) (node (lf 7315234859) (lf 12322785372643846045710) (lf 13429788193594314162220) (lf 3506559))) (node (node (node (lf 9961593089371192508422) (lf 128656685744206) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 133603213631667) (lf 52232775721043) (lf 68727329366109)) (node (lf 5973155873) (lf 35738222026805) (lf 68725718556701) (lf 3211569)) (node (lf 100617059360903) (lf 14027399367) (lf 15638257863) (lf 3424615)) (node (lf 1360113478899417102) (lf 53331750412361) (lf 62129454063665) (lf 138548129792016)))) (node (node (node (node (lf 4765048839) (lf 1785946) (lf 4765048839) (lf 4765048839)) (lf 62125695688721) (lf 123709085556881) (lf 1666395641519816786)) (node (node (lf 114909770817679) (lf 131956831289446) (lf 114909770817679) (lf 114909770817679)) (lf 31339772796967) (lf 6510288983) (lf 1056865)) (node (lf 981886983751221386) (lf 35738222010401) (lf 9298154428528259072156) (lf 3440961)) (node (lf 12416524425) (lf 129207314800843) (lf 128108541313192) (lf 3506545))) (node (node (node (lf 1138699) (lf 119858981978166) (lf 1138699) (lf 1138699)) (lf 132503030849681) (lf 63227757748243) (lf 7852679253)) (node (lf 12013707411) (lf 4362543159) (lf 1794139) (lf 3482023)) (node (lf 4362346513) (lf 1745101) (lf 106390194929471084095471648) (lf 3359055)) (node (lf 129205167038635) (lf 15906480331) (lf 1062978719843958954) (lf 3219847))) (node (node (node (lf 15944059559947) (lf 113262583201856) (lf 15944059559947) (lf 15944059559947)) (lf 63225878454323) (lf 7852433491) (lf 1892567)) (node (lf 5838659591) (lf 32439015923739) (lf 120410617757850) (lf 3326245)) (node (lf 1368103) (lf 118211393151111) (lf 194621209395299) (lf 3244381)) (node (lf 11879686315) (lf 114912858300615) (lf 139104127639757) (lf 95667175669776))) (node (node (node (lf 113809185431687) (lf 126458199326806) (lf 113809185431687) (lf 113809185431687)) (lf 1089973376486105234) (lf 52232641470535) (lf 14020102025498824769596)) (node (lf 32437539397651) (lf 33539064504349) (lf 123709890977997) (lf 3309875)) (node (lf 1035927981531660455) (lf 15638077641) (lf 127008828350631) (lf 3359083)) (node (lf 97318524510351) (lf 62127843434513) (lf 13577380161131920359472) (lf 105563585773596))))) (node (node (node (node (node (lf 1138823) (lf 126454307012636) (lf 1138823) (lf 1138823)) (lf 96768768655502) (lf 62128917192721) (lf 132506990739664)) (node (node (lf 927820697673220230) (lf 123159932829786) (lf 927820697673220230) (lf 927820697673220230)) (lf 7852171315) (lf 12617996333166656798742) (lf 16980541660)) (node (lf 50031738707979) (lf 35738221977629) (lf 139103053766861) (lf 3506487)) (node (lf 3825541159) (lf 8560262142083443769480) (lf 62129454243913) (lf 3539307))) (node (node (node (lf 11208351879) (lf 1982578) (lf 11208351879) (lf 11208351879)) (lf 62126769446953) (lf 132506252353681) (lf 16443662547)) (node (node (lf 7674638247921714299016) (lf 138554169589866) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396146674501730326) (lf 6510288981) (lf 3162371)) (node (lf 8117288054694580748428) (lf 11806492703664571285536) (lf 6376087639) (lf 3178821)) (node (lf 32438747504683) (lf 1053955576194228362) (lf 58830516477995) (lf 3473779))) (node (node (node (lf 5033385995) (lf 133053121708086) (lf 5033385995) (lf 5033385995)) (lf 132504104607913) (lf 120410953392339) (lf 13724936101522781667380)) (node (lf 12013756563) (lf 466997) (lf 12765570287955624935450) (lf 3375377)) (node (lf 123705863938193) (lf 56630687948871) (lf 123709890896033) (lf 3342675)) (node (lf 837765199746654346) (lf 15906611405) (lf 62129722712109) (lf 3506557))) (node (node (node (lf 918828892453707914) (lf 128655746220096) (lf 918828892453707914) (lf 918828892453707914)) (lf 11289668611578937106450) (lf 14295916693) (lf 7852466233)) (node (lf 100065692762246) (lf 102816351084699) (lf 53332555816989) (lf 3309867)) (node (lf 56628540137479) (lf 1035945575462789254) (lf 57731273482279) (lf 3490145)) (node (lf 15906218125) (lf 936862535504150670) (lf 1080994218401956012) (lf 117657408552976)))) (node (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 26941189365777) (lf 123709085573321) (lf 132506722107568)) (node (node (lf 44533509398543) (lf 138553095848026) (lf 44533509398543) (lf 44533509398543)) (lf 12416622771) (lf 14564384967) (lf 1056863)) (node (lf 102814874558603) (lf 68723839311901) (lf 123709890928797) (lf 3473723)) (node (lf 7046897705) (lf 50033081278475) (lf 7584161865) (lf 3342701))) (node (node (node (lf 13356032135) (lf 131953073193006) (lf 13356032135) (lf 13356032135)) (lf 97318524526737) (lf 8855446076609772716176) (lf 16309313747)) (node (lf 1812127763) (lf 12282388647) (lf 794713) (lf 3227907)) (node (lf 990879889489035404) (lf 12953518256) (lf 1843297) (lf 3342661)) (node (lf 58827831894059) (lf 7315497035) (lf 1630361895557480490) (lf 3375481))) (node (node (node (lf 13624254603) (lf 119859250413626) (lf 13624254603) (lf 13624254603)) (lf 8855234388183685070992) (lf 120410953375891) (lf 139104664330421)) (node (lf 3557007381) (lf 466985) (lf 121510733373595) (lf 3522841)) (node (lf 123156108116112) (lf 118211393167559) (lf 123709823844512) (lf 3490135)) (node (lf 1417261) (lf 44535523106831) (lf 68727060930605) (lf 3408255))) (node (node (node (lf 43433863553039) (lf 119860592590926) (lf 43433863553039) (lf 43433863553039)) (lf 133603213615283) (lf 16443482325) (lf 1693423836420833336)) (node (lf 3825393673) (lf 12550750362) (lf 68725987057741) (lf 3457327)) (node (lf 100617059377319) (lf 7047028807) (lf 1612345848116297766) (lf 3342691)) (node (lf 26941189316623) (lf 1712209) (lf 62129722695761) (lf 128652524994576)))) (node (node (node (node (lf 4764852231) (lf 1572928) (lf 4764852231) (lf 4764852231)) (lf 62125695688745) (lf 123709085573265) (lf 64329148555315)) (node (node (lf 82209907429036952849055752) (lf 133055940280416) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16443187381) (lf 1777753) (lf 8658067553)) (node (lf 120409073868939) (lf 95509714830349899516968988) (lf 139103053717661) (lf 3350935)) (node (lf 12416589993) (lf 120410416455883) (lf 132506789159081) (lf 3441009))) (node (node (node (lf 4899086345) (lf 105565330604086) (lf 4899086345) (lf 4899086345)) (lf 132503030849705) (lf 63227623530515) (lf 1099011914909499570)) (node (lf 5570256915) (lf 3825655861) (lf 123159866687700) (lf 3350935)) (node (lf 6509830173) (lf 178126521466952) (lf 53332555735073) (lf 3244363)) (node (lf 10994736881380184383498) (lf 7315628109) (lf 129758144512202) (lf 3473785))) (node (node (node (lf 11476885643) (lf 131953878499386) (lf 11476885643) (lf 11476885643)) (lf 1466419) (lf 1089990970819895442) (lf 1990887)) (node (lf 1237015) (lf 101717040857256) (lf 120960977617050) (lf 3227941)) (node (lf 1482921) (lf 118210990497927) (lf 63229100089443) (lf 3473755)) (node (lf 4094042157) (lf 12322848423588720623630) (lf 139104396091627) (lf 3539327))) (node (node (node (lf 96216999387275) (lf 131955220676686) (lf 96216999387275) (lf 96216999387275)) (lf 133603213598867) (lf 48934106587159) (lf 68727329366077)) (node (lf 10330573028833030750228) (lf 35738222026797) (lf 68725718491165) (lf 3309873)) (node (lf 127005875364007) (lf 14564270279) (lf 15638257831) (lf 3457383)) (node (lf 1360113478899384334) (lf 62127843434569) (lf 13577380161132188991568) (lf 1277980)))) (node (node (node (node (lf 9597689991) (lf 1835104) (lf 9597689991) (lf 9597689991)) (lf 35737416605713) (lf 132505178579089) (lf 1666395641519816754)) (node (node (lf 114910844559501) (lf 133056342933606) (lf 114910844559501) (lf 114910844559501)) (lf 31339772796951) (lf 6510288983) (lf 1056833)) (node (lf 1286173) (lf 35738221944865) (lf 9298167940976408625308) (lf 3473729)) (node (lf 15637881001) (lf 120410416439435) (lf 131957033337000) (lf 3539313))) (node (node (node (lf 1812062219) (lf 123157516910646) (lf 1812062219) (lf 1812062219)) (lf 106114751766673) (lf 63228026183699) (lf 7852679221)) (node (lf 14161191059) (lf 3825655849) (lf 51133398278171) (lf 3547567)) (node (lf 6509830161) (lf 14228750536) (lf 106390194929471083827036192) (lf 3440975)) (node (lf 102816082649227) (lf 13758980237) (lf 129207784521898) (lf 3375485))) (node (node (node (lf 24740957921293) (lf 117660629778496) (lf 24740957921293) (lf 24740957921293)) (lf 63225475784723) (lf 7852499029) (lf 1892535)) (node (lf 5838921751) (lf 1414163272303001642) (lf 1810525) (lf 3162407)) (node (lf 30239724216359) (lf 127007486173319) (lf 15705358563) (lf 3293535)) (node (lf 11611234445) (lf 114912858300559) (lf 139104127639725) (lf 100065222246416))) (node (node (node (lf 113811198713999) (lf 128657222615126) (lf 113811198713999) (lf 113811198713999)) (lf 1089973376620322962) (lf 52232641470487) (lf 14020102025498287898684)) (node (lf 32437539397643) (lf 68723570860085) (lf 139103322218715) (lf 3359031)) (node (lf 1035923583082487942) (lf 14027399305) (lf 15503777959) (lf 3391851)) (node (lf 97318524477583) (lf 62128917192781) (lf 132507057856721) (lf 113260167282716))))) (node (node (node (node (node (lf 1204359) (lf 128653330300956) (lf 1204359) (lf 1204359)) (lf 96218677297294) (lf 123709085573325) (lf 132506990739632)) (node (node (lf 927837190347636870) (lf 126458467762266) (lf 927837190347636870) (lf 927837190347636870)) (lf 4094107701) (lf 12617996332616565440534) (lf 16980476124)) (node (lf 10404224881745549475850) (lf 68723839311925) (lf 121510733389981) (lf 3522871)) (node (lf 3825606697) (lf 1663051) (lf 62129454243881) (lf 3178861))) (node (node (node (lf 13355835527) (lf 2064508) (lf 13355835527) (lf 13355835527)) (lf 62126769446929) (lf 8855446076609906966728) (lf 16443662515)) (node (node (lf 7674638256168252850316) (lf 133057014022256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1396146124410372118) (lf 729173) (lf 3187075)) (node (lf 990879889489084564) (lf 11806492703664302850080) (lf 6376087631) (lf 3195205)) (node (lf 58827026571307) (lf 1053962173263995018) (lf 1630362445917470794) (lf 3539315))) (node (node (node (lf 5033517067) (lf 138550679928886) (lf 5033517067) (lf 5033517067)) (lf 132503030800529) (lf 133605361361107) (lf 139104664576213)) (node (lf 14161240211) (lf 4362543145) (lf 12765570287405265141786) (lf 3490065)) (node (lf 123708011454621) (lf 56630151012359) (lf 123709622460577) (lf 3359063)) (node (lf 1053944579064430763) (lf 15906480269) (lf 68726792478797) (lf 3539325))) (node (node (node (lf 1171471) (lf 131954281152576) (lf 1171471) (lf 1171471)) (lf 11289920815357093109778) (lf 14832836821) (lf 7047159865)) (node (lf 117657878806662) (lf 102816283967642) (lf 68725718605853) (lf 3359023)) (node (lf 10846928735012546469894) (lf 1646665) (lf 57731273252903) (lf 3514795)) (node (lf 1433647) (lf 114363102478478) (lf 1135037413930401964) (lf 119856431841296)))) (node (node (node (node (lf 4764803079) (lf 1425454) (lf 4764803079) (lf 4764803079)) (lf 62125695688749) (lf 132505178595529) (lf 1085497268139327664)) (node (node (lf 44533509398537) (lf 126458870415456) (lf 44533509398537) (lf 44533509398537)) (lf 12148170901) (lf 14430134471) (lf 25636634718)) (node (lf 120407060603019) (lf 68723570810909) (lf 139103322218701) (lf 3522875)) (node (lf 11879653543) (lf 58829174300683) (lf 7584161833) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 133052584837166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849709) (lf 1728595) (lf 16309313715)) (node (lf 3422740499) (lf 828762948696850582) (lf 729161) (lf 3285391)) (node (lf 1318945) (lf 12953518240) (lf 53332690051161) (lf 3162439)) (node (lf 58827026554891) (lf 5167996941) (lf 130307900334283) (lf 3408249))) (node (node (node (lf 10403045515) (lf 123157785346106) (lf 10403045515) (lf 10403045515)) (lf 8855301943827497320592) (lf 133605361344659) (lf 138554908754132)) (node (lf 5704491029) (lf 106115288719541) (lf 120410684874907) (lf 3244315)) (node (lf 123158188531868) (lf 127007486189767) (lf 123709823778976) (lf 3539287)) (node (lf 3288703019) (lf 43435743043599) (lf 13429734148749316948012) (lf 3441023))) (node (node (node (lf 43433863536651) (lf 123159127523406) (lf 43433863536651) (lf 43433863536651)) (lf 133602810945683) (lf 9003002018649834406036) (lf 1693423835615526968)) (node (lf 5972877321) (lf 102816283967642) (lf 53332555702301) (lf 3506479)) (node (lf 96218610196615) (lf 5973352521) (lf 1612345848116068390) (lf 3359079)) (node (lf 25841409253391) (lf 53331750412365) (lf 62129722695729) (lf 131951059927056)))) (node (node (node (node (lf 2617434119) (lf 1687630) (lf 2617434119) (lf 2617434119)) (lf 35737416622097) (lf 132505178595473) (lf 64329148424243)) (node (node (lf 88520417992841) (lf 138553498501216) (lf 88520417992841) (lf 88520417992841)) (lf 1098979476296319124) (lf 5973401685) (lf 8658067521)) (node (lf 837755303000948874) (lf 1581121) (lf 139103053652125) (lf 3375425)) (node (lf 11879653513) (lf 129206509478091) (lf 131957033582792) (lf 3457393))) (node (node (node (lf 92368641532038) (lf 113261912113206) (lf 92368641532038) (lf 92368641532038)) (lf 106114751783057) (lf 63228026216531) (lf 2007157)) (node (lf 5570453523) (lf 35737953558569) (lf 119311374647496) (lf 3416479)) (node (lf 53328528777233) (lf 1679561) (lf 106390194929471084095537232) (lf 3293515)) (node (lf 102816082665643) (lf 14027432139) (lf 129758144512170) (lf 3539321))) (node (node (node (lf 13624369291) (lf 133053390143546) (lf 13624369291) (lf 13624369291)) (lf 32439284441139) (lf 1744981) (lf 1990871)) (node (lf 3691175955) (lf 1531963) (lf 120960977551514) (lf 3260709)) (node (lf 1482925) (lf 127007083520135) (lf 194620672491619) (lf 3490139)) (node (lf 7315267629) (lf 12322848423588720590862) (lf 132507057873101) (lf 85771570872336))) (node (node (node (lf 113809185431691) (lf 138552290541646) (lf 113809185431691) (lf 113809185431691)) (lf 1089973376620331187) (lf 52232775721031) (lf 14020102025498824900700)) (node (lf 10330573028833030750216) (lf 35738222026781) (lf 105181121517887267174711324) (lf 3162419)) (node (lf 127005338427527) (lf 15638012103) (lf 128108608413863) (lf 3506535)) (node (lf 1360112928808026126) (lf 62128917192783) (lf 13577380161132188991536) (lf 100066027552796)))) (node (node (node (node (lf 11208302727) (lf 1884262) (lf 11208302727) (lf 11208302727)) (lf 62126769446957) (lf 132506252353737) (lf 1666395641519685682)) (node (node (lf 97317584773257) (lf 138553901154406) (lf 97317584773257) (lf 97317584773257)) (lf 30239992635415) (lf 5973401673) (lf 8657969249)) (node (lf 51131384569883) (lf 35737953509409) (lf 6510338139) (lf 3506497)) (node (lf 15637749897) (lf 129206509461643) (lf 1925227) (lf 3359091))) (node (node (node (lf 2885804043) (lf 126456051843126) (lf 2885804043) (lf 2885804043)) (lf 132504104607917) (lf 12470404365078758055954) (lf 68727329415221)) (node (lf 10403111059) (lf 466999) (lf 51133398212635) (lf 3383707)) (node (lf 6510092321) (lf 1630279) (lf 106390194929469984315408416) (lf 3457359)) (node (lf 129205167055019) (lf 14832771277) (lf 1941613) (lf 3391869))) (node (node (node (lf 86321394720907) (lf 119859653066816) (lf 86321394720907) (lf 86321394720907)) (lf 32439284424723) (lf 14564368595) (lf 1761463)) (node (lf 47832446984211) (lf 1414163272303001626) (lf 53332555817045) (lf 3211559)) (node (lf 56628540153895) (lf 1035945575865450695) (lf 16242229475) (lf 3318163)) (node (lf 15906218155) (lf 114912858267791) (lf 139104396091597) (lf 102264245534736))) (node (node (node (lf 113811198697611) (lf 131955757547606) (lf 113811198697611) (lf 113811198697611)) (lf 1482805) (lf 47834326425623) (lf 139104664527069)) (node (lf 50029725442059) (lf 33539064438813) (lf 123709890977949) (lf 3408183)) (node (lf 1035927981128999046) (lf 15638143177) (lf 1044962122311188646) (lf 3441003)) (node (lf 96218744414351) (lf 53331750395921) (lf 132507057856689) (lf 117658213859356))))) (node (node (node (node (node (lf 1204363) (lf 131951865233436) (lf 1204363) (lf 1204363)) (lf 1450033) (lf 132505178595533) (lf 1085497268139327664)) (node (node (lf 1187857) (lf 128657491050586) (lf 1187857) (lf 1187857)) (lf 7852204085) (lf 119311441748167) (lf 139104597410012)) (node (lf 102814874558611) (lf 35738221912093) (lf 139103053766813) (lf 3359035)) (node (lf 7046832169) (lf 58829040082955) (lf 7047274569) (lf 3244397))) (node (node (node (lf 11208417415) (lf 105564793733166) (lf 11208417415) (lf 11208417415)) (lf 91882494649641645356941328) (lf 8265082710607389065360) (lf 134706483716275)) (node (node (lf 7674638256168252850312) (lf 138554572243056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12416639155) (lf 6510288969) (lf 3195139)) (node (lf 990879889489084556) (lf 106115288670369) (lf 6376054863) (lf 3227973)) (node (lf 58827831877675) (lf 5436448843) (lf 1630362445917470762) (lf 3309941))) (node (node (node (lf 9597722763) (lf 105565599039546) (lf 9597722763) (lf 9597722763)) (lf 132504104607889) (lf 120410819158163) (lf 139104664576181)) (node (lf 14161436819) (lf 4362543145) (lf 121510733439179) (lf 3375385)) (node (lf 123708011454609) (lf 56630687883271) (lf 123709823844560) (lf 3408215)) (node (lf 1053937981860438154) (lf 1695823) (lf 68726792478765) (lf 3359103))) (node (node (node (lf 25839664226315) (lf 133053792796736) (lf 25839664226315) (lf 25839664226315)) (lf 102816619602099) (lf 16443449557) (lf 1693423836420964440)) (node (lf 3825475607) (lf 12550815914) (lf 68725987057749) (lf 3408175)) (node (lf 10847144907794660253702) (lf 5436416071) (lf 56631493189671) (lf 3162467)) (node (lf 26941189349415) (lf 114363102445710) (lf 1135039063399170220) (lf 123154966773776)))) (node (node (node (node (lf 1543626759) (lf 1490998) (lf 1543626759) (lf 1543626759)) (lf 35737416622121) (lf 114912858284177) (lf 1990771)) (node (node (lf 82208726765350394861289480) (lf 128657893703776) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 16443154611) (lf 14430134423) (lf 1056893)) (node (lf 120409073885339) (lf 68723570745373) (lf 123709890863261) (lf 3244349)) (node (lf 12416524455) (lf 12175256455500821782538) (lf 132506789404873) (lf 3375473))) (node (node (node (lf 1122313) (lf 138550143057966) (lf 1122313) (lf 1122313)) (lf 106114751783081) (lf 63227757764691) (lf 16309182643)) (node (lf 5570224147) (lf 1515577) (lf 123709622509781) (lf 3293443)) (node (lf 2214830097) (lf 12953452704) (lf 53332690051153) (lf 3211591)) (node (lf 10994520702001000833034) (lf 6241787981) (lf 130307900334251) (lf 3424633))) (node (node (node (lf 11476787339) (lf 126456320278586) (lf 11476787339) (lf 11476787339)) (lf 8855301943827497287824) (lf 981902380739747986) (lf 138554908754100)) (node (lf 117110136348821) (lf 106115288719529) (lf 120960977617098) (lf 3178789)) (node (lf 160532187676712) (lf 113812943986823) (lf 123709555343520) (lf 3359067)) (node (lf 4094009387) (lf 12322848423588720623686) (lf 13429788191944845393964) (lf 3473791))) (node (node (node (lf 43433863536647) (lf 126457662455886) (lf 43433863536647) (lf 43433863536647)) (lf 102816619585683) (lf 1761367) (lf 2072701)) (node (lf 5973155863) (lf 102816283967642) (lf 68725987057693) (lf 3522863)) (node (lf 127005338443943) (lf 7047094345) (lf 1612345298024710182) (lf 3408231)) (node (lf 1360113478899417126) (lf 62127843434573) (lf 62129722499121) (lf 133050571571216)))) (node (node (node (node (lf 4764917767) (lf 1753174) (lf 4764917767) (lf 4764917767)) (lf 62126769446959) (lf 132506252353741) (lf 63228563054643)) (node (node (lf 97317584773263) (lf 128658296356966) (lf 97317584773263) (lf 97317584773263)) (lf 1499191) (lf 53332287348809) (lf 1056881)) (node (lf 981870491076804746) (lf 35738222010417) (lf 8265136760400524181660) (lf 3408193)) (node (lf 15637815465) (lf 129207314784459) (lf 131957033582760) (lf 3482023))) (node (node (node (lf 109962438246537) (lf 117659958689846) (lf 109962438246537) (lf 109962438246537)) (lf 132504104607919) (lf 50033618214931) (lf 8389566579)) (node (lf 10403094675) (lf 4362543159) (lf 123159866687688) (lf 3449251)) (node (lf 53330676293661) (lf 1745097) (lf 106390194929471084095537184) (lf 3342667)) (node (lf 129204361732267) (lf 14832738507) (lf 129758144315562) (lf 3187075))) (node (node (node (lf 13624500363) (lf 138550948364346) (lf 13624500363) (lf 13624500363)) (lf 63225610018867) (lf 5973385299) (lf 1990839)) (node (lf 5838659603) (lf 33539064487963) (lf 990912328639266970) (lf 3309861)) (node (lf 12081004712) (lf 127008023109831) (lf 194621209362531) (lf 3539291)) (node (lf 7315365933) (lf 12322848423038629232654) (lf 132507057873069) (lf 1179664))) (node (node (node (lf 96216999387271) (lf 123159664394326) (lf 96216999387271) (lf 96216999387271)) (lf 1089971177462849682) (lf 52232775720983) (lf 14020102025498824900668)) (node (lf 1269787) (lf 68723839311931) (lf 123709890978005) (lf 3277107)) (node (lf 819750800968704134) (lf 14564335817) (lf 15504007335) (lf 3539303)) (node (lf 97318524510375) (lf 53331750412305) (lf 13577380161132188794928) (lf 102265050841116)))) (node (node (node (node (lf 13355786375) (lf 1917034) (lf 13355786375) (lf 13355786375)) (lf 62125695672337) (lf 123709085524113) (lf 1666395090623021106)) (node (node (lf 114910844690577) (lf 131957099724906) (lf 114910844690577) (lf 114910844690577)) (lf 1396146674501828646) (lf 729175) (lf 8657969217)) (node (lf 121506840682651) (lf 11806492703664571351088) (lf 6510338135) (lf 3522881)) (node (lf 8560118009301034123400) (lf 129207314768011) (lf 59930565173291) (lf 3391859))) (node (node (node (lf 5033287691) (lf 128655075131446) (lf 5033287691) (lf 5033287691)) (lf 132503030833297) (lf 12470512451469814947858) (lf 8389566549)) (node (lf 12013723795) (lf 4362543157) (lf 12765570287955625001034) (lf 3211535)) (node (lf 53330676293649) (lf 56630151028807) (lf 123709890961617) (lf 3490127)) (node (lf 129204361715851) (lf 15906513101) (lf 68727060930667) (lf 3416479))) (node (node (node (lf 112710479126669) (lf 123158187999296) (lf 112710479126669) (lf 112710479126669)) (lf 63225878470707) (lf 14832804051) (lf 133056343752886)) (node (lf 47832446984199) (lf 1414163272302936090) (lf 53332555817037) (lf 3162411)) (node (lf 30239724199943) (lf 963883583378350214) (lf 16242262243) (lf 3375457)) (node (lf 11879686285) (lf 113813078204559) (lf 139104396091565) (lf 105562780467216))) (node (node (node (lf 113811198697607) (lf 133055269191766) (lf 113811198697607) (lf 113811198697607)) (lf 3825639475) (lf 12617996333166656897094) (lf 139104597410012)) (node (lf 50031738724379) (lf 68723570860077) (lf 139103053766869) (lf 3424567)) (node (lf 1384489) (lf 14564270217) (lf 1908841) (lf 3457387)) (node (lf 96768768688294) (lf 62128917192777) (lf 132507057660081) (lf 119857237147676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ae3f382191051 0x209e10c8225104d 0x209c3ec82170fbd 0x209e1bb833a8fb3) (w 0x22b61f4837107c9 0x1db2457c7d90bf1 0x1ec4374476d8f92 0x22ce2c0888c9163)) (q (w 0x224245ac7c90e29 0x13c04048b78956 0x22ee20483e49173 0xc9438fc6bb0e3d) (w 0x22fe255888c917b 0x1c64460c7b10f5d 0x230e19286690e33 0x23163d787b10f25))) (q (q (w 0x1b92463c2250649 0x1ec43b048c98f92 0x14ec466c7af1197 0x199a468c66b119f) (w 0x1f1c34648d38b02 0x1f243d548d58d7a 0x23663e487c691af 0x14ec46dc68d0ebe)) (q (w 0x15a43b687aa91bb 0x1c1a46fc58111a6 0x100c3f448e18f92 0x100c3eb48e39132) (w 0x1ae43b948e59042 0x1eaa474c56f11cf 0x23ae34688d991b2 0x235c37d48ed91a6)))) (q (q (q (w 0x23be1cc84ce91af 0x209a478c1bd05cd 0x23d61f388f3876a 0xcea47bc7c90f1d) (w 0x19aa204c409081e 0xdec01648f9919a 0x1ea43c3437b87b6 0x173e19985cf0e4e)) (q (w 0x812362c7650d89 0x5840f748fb837a 0x23fe0d082ea91fb 0xb9a464c8c90f1d) (w 0x85c192427184e2 0x240e3e8868c9203 0x2042482c33d07cd 0xfa2483c80d037a))) (q (q (w 0x160445748f591ea 0x206c28e8818915f 0x242e0d581f09213 0x17e2486c80d1022) (w 0xc9429d890f8cca 0x244638a875f0f1e 0xf9a489c2730011 0x1edc37a49158826)) (q (w 0x245e15c829e8deb 0x19da48cc2f7063d 0x246e347864105f6 0x247633688c50be9) (w 0x247e34785bf0b02 0xdc41b084070675 0x248e0ee86809243 0x180a492c8e10e29))))) (q (q (q (q (w 0x174c2d949278ba6 0x24ae208854e9253 0x1d8a496c6bd0f75 0x24c638e892f8eca) (w 0xcc2499c7970e79 0x10742a749358486 0x1cfe3b2873e926f 0x1adc37f49398dda)) (q (w 0x1ef43df87169277 0x24f629188188e2f 0x24fe084810d0011 0x1d7c3a7c7c90e9d) (w 0x250e3df87089283 0x2516083810b0011 0x1b6419986b30e55 0x2526205833a928f))) (q (q (w 0x152c2a7850d0a12 0x25361ab83e09297 0x1a324a4c4f91291 0x142419d47cd8f9a) (w 0x784197494f8a1a 0xe4c26a49518d0a 0x1ae437549538a06 0x255e38d81f312ab)) (q (w 0xcea4acc2af0545 0x149c40b495b880a 0x1f2437d495d902a 0x258638c866a92bf) (w 0xa8c4b1c95f0e29 0x259e3d8874892cb 0x1eac3a2c7c90e89 0x1bac3cb87ce92d3)))) (q (q (q (w 0x25ae0f986eb8d1a 0x7cc377c6bb0ddd 0x120c4b3873a92db 0x8a4197473b87aa) (w 0x25c6281833a92df 0x1ef24b9c7450ebd 0xae442f49758f7e 0x8bc0ab49779076)) (q (w 0x25ee114815692f3 0x1b5413286ad0ded 0x1bde39183328d5b 0x1ace0a786b30db1) (w 0x206a36cc39b09a9 0x8bc4bd497d8a3e 0x25fe0de81fe92f7 0xcaa4c0c1bd0b6d))) (q (q (w 0x23e429e4983846e 0x1ce63e4873891f3 0x1d424c2c41d129d 0x1d1e3a389878f7e) (w 0x204a4c4c68f1049 0xd2c1f3498b8d36 0x263e34c881a931b 0xcba458c8b10dfd)) (q (w 0x1440404991847a 0x20524c9c3e707c2 0x205a39dc8170e76 0xe6c2674995927a) (w 0xbdc17a880a932f 0xc8c45a87c69333 0x22d618587c78d1a 0x8b430481dd03fd)))))) (q (q (q (q (q (w 0x16042b6499b8822 0x205a4cec8210adb 0x154c40f499f92fa 0x223a4d1c8231343) (w 0x13bc29e49a58aa6 0x269e40d87f3104a 0x182a4d4c1bb0401 0xde42cc49219242)) (q (w 0x1f424d5c6090c0a 0x1a6444847d18eca 0x99c17349ad8d2e 0xddc1be860a935f) (w 0x26ce35c87949363 0x200444a84e51105 0xcdc19c842a936b 0xb4c0c9832e936f))) (q (q (w 0x1de2168c29305a2 0x26ee3d589b98f92 0x26f62f988c50cd9 0xb4a4dfc35b07cd) (w 0xc924e0c15102aa 0x255c19249c3842a 0x13624abc68b042a 0x12424e2c385085a)) (q (w 0x30c13b49c7885a 0x17d24e4c2e705d6 0x1ec43d049cb9192 0xfa41da83a4939b) (w 0x23dc3bc49cf87ce 0x169c4e8c5f511ef 0x1f263e4879c93a7 0x182c30283bf0bc9)))) (q (q (q (w 0xf9a4ebc19b13ab 0x23dc2d349d986b2 0x13641db83a293b7 0x12341f449dd89a6) (w 0x1484484881509b2 0x27860c9824893bf 0x278e33c87170641 0x279641c81611109)) (q (w 0x1f5c4abc16112ad 0x19403f8079101a 0x16fc2c085f293cf 0x279c09f87d693d3) (w 0x279e290881500f2 0x97c408810f05dd 0x16ac30d81a104a6 0x1eac35e87790f3a))) (q (q (w 0xfa41c284ab0cd6 0x148440a868b06b2 0x208c31b865d101e 0x26e43dd49eb8caa) (w 0x20842df86750b4a 0xcec1a583e7081a 0x112c26984db0a02 0xe141cd83930012)) (q (w 0x1a2c4f5893f13be 0x18dc29088151212 0x27ae4cf86551046 0x94c12f82ef1021) (w 0x1e742d5861b0342 0x19ac3d586bd0ef2 0x203c34583850956 0x27b632a88230cba))))) (q (q (q (q (w 0xcec20689e91041 0x27a634583bd07d6 0x1e3c4f4848d1325 0x1e7403a807d0d7a) (w 0x112c22186190012 0x27b426c84d5085a 0x18dc2908815127e 0x1e3a4f7c6551046)) (q (w 0x27a430c89f18f92 0x13541f0842d0886 0x1954411863709b2 0x16f4304882093d3) (w 0x7cc2d282070432 0xcea4f9c6e50ef2 0x15fc24883830886 0x1eac33586690926))) (q (q (w 0xe4c1ed89f30d7a 0x27ce032868b070a 0x1e7c4fac7bf0df9 0x204412f861b053e) (w 0x5844f989e9021e 0x6c010880d0fae 0x27bc1ac807f00f2 0x148440a890913d6)) (q (w 0x196440e865d101e 0x267c32a88230c6e 0x27be12982e693d7 0x1bf40fa829f0342) (w 0x27de3cf86b50dce 0x133c23283bd0a35 0x27dc30c842d0922 0xd64010811507c2)))) (q (q (q (w 0x24240268081000a 0x196440e816100ca 0x123426c49f7933e 0x24b43ce49e993d2) (w 0x97c180861b0cf2 0x27dc406492d8d16 0x134004807f00f2 0x1fcc49688110222)) (q (w 0x197440786551046 0x27de4848825133e 0x27e6004835907d1 0x27a408889f70226) (w 0x204432c881d1212 0x208c31b87f3125a 0x267c32e880f0caa 0x4cc47c49e9904a))) (q (q (w 0xd641f383eb0956 0x18dc29088150d16 0x23e627786551046 0x27de2de86031041) (w 0x27ca4fdc11113d9 0x1eac33649f382c2 0x1fbc32a87e293fb 0x16fc2c089bc8fc7)) (q (w 0xa2c17449bd8d16 0x28064ba87ac93ff 0x2496190892505b9 0xa7a501c2f704be) (w 0x6ac502c1f51162 0x1edc3514a0784be 0x28260a780010d9e 0x19aa505c1a5035a))))))) (q (q (q (q (q (q (w 0xe1c19984a30c72 0x1a9c00081ad0b56 0x1cbc35286a90e46 0xdac00b83490e5a) (w 0x1dc4151856b0ade 0x1adc3d5877b0dfe 0x1b9c37486bd0d6a 0x147c290868b0dca)) (q (w 0x1e400443878aa6 0x242440a87d70222 0x148440882ef009a 0x2040058a0a8d53) (w 0x94c177804d03ca 0x21c10888110342 0x7d40f981a10d52 0x281c1308257070e))) (q (q (w 0x206c411825300ca 0x12ac3354387903e 0x1cb632a899e8d53 0x18dc30d4387870e) (w 0x1cb441289a31046 0xa7c37e86b50f3e 0x27ec4084387870e 0x1fcc277892d13d2)) (q (w 0x1f44f586370012 0x207c406882300fe 0x24242908815104a 0x1e7a396c99f0caa) (w 0x1cb440d492d8f7e 0x1cb64cf86551346 0x5843964387870e 0x11dc1504387870e)))) (q (q (q (w 0x1ad43d586fd0cd6 0x1a2c3ce879f0d7a 0xa8446b866a88ef 0x11dc30e847b08e2) (w 0x196440e44778d16 0xe1e1c3899f08f7 0xe1c396c65d101d 0x27a60d581f4870f)) (q (w 0x1dba1c3c387133d 0xe1a4fdc79f0f7e 0xae44314387857a 0x283e31b8824941b) (w 0x20de41b865710fd 0x20dc32e86551085 0x1cb6396899e906f 0x1a8c0004387870e))) (q (q (w 0xdc41b146a38d4a 0x71c0ec832a8d4b 0x284e3bc85a89423 0x284a3c8c9750f21) (w 0xa41f34a138d7a 0x285e31b861c942b 0x286615188d70cd9 0x1a961f486a507c9)) (q (w 0x1b9a50dc1d90391 0x286c1014a1d8f7e 0x23fc2d54a1b840a 0x186c3d086b70efa) (w 0x13641c282e904a6 0x4cc3b0853c943f 0x1ebc3f986b709de 0xfac15e866b13d6))))) (q (q (q (q (w 0x1a2c249848b07ce 0x19744078521102a 0x27ae32a88230c6e 0x94c12f82e71021) (w 0x288e102880c9443 0x1242512c15902c2 0xa942b780d3067a 0x1ad451286fd0ede)) (q (w 0x203c510861b0f3e 0x195441186370cba 0x44418088109443 0x24fc00486790fe6) (w 0x133c1ac805309b6 0x16ac1c283e913be 0x1df43e08a210342 0x196440e89090d16))) (q (q (w 0x208c31b8521102a 0x23e24efc9eb0caa 0x44c00487f3057a 0x204450f8111021e) (w 0x1adc3d0861b04be 0x1974407890913be 0x23e632a88230c6e 0x10342d285bf1041)) (q (w 0xe4c35b833b0efa 0xfa41f387a1070a 0x10b424684430c32 0x207c411863711f2) (w 0x206c2908815104a 0x1954484881d1346 0xe1e1c3899f0cb2 0x43c49f807f0385)))) (q (q (q (w 0x14b426a89a70f43 0x19d426d85310a5e 0x18dc345875f0f76 0x7742de8823104a) (w 0xe642dd804f0b66 0x157429088151212 0xe1c4cf86590caa 0x14be02787a08a5b)) (q (w 0x179c298c40d0675 0x123422183c307c2 0xb823d0c4d909aa 0x5840fa48f984be) (w 0x1c1c47c8907134f 0x19429686bd0dca 0x208c40e865d101e 0x7743d080f70342))) (q (q (w 0x19542ae85b30b76 0x20541c383990cb2 0x14b64cf89090a42 0x23e435dc6bb0e19) (w 0x44433a88110f8a 0xd64267800909b6 0x14b402983e9091a 0x7740d087a101ee)) (q (w 0x16cc2dd86370b7a 0xe642ae880f1046 0x209432e86590caa 0x1a2c4cf8909102a) (w 0x19e21c3c521070e 0xaf4354452d8c6e 0x1b960b0856e8d53 0x19d2383c8e10f75)))))) (q (q (q (q (q (w 0x1542dd470d89de 0x16f433b48e180a6 0x27ae1cc83e893bf 0x1e821c3c3871035) (w 0xe642dd85b303ba 0x1e8632c86550aba 0x287e02780510b75 0x288612f863708ed)) (q (w 0x27f2512c2b90649 0x8642fc49fd8b02 0x16043364a278806 0x28ae2e985b49453) (w 0x7d445581a11122 0x1bfc35b86e903e6 0xe1c4148161053e 0x1c6e35c871a945b))) (q (q (w 0x28be40d85211029 0x19fa518c9090732 0xbd44924a338c6a 0x6f410049258d16) (w 0x1c6e38d8794946b 0x18d43414a37864a 0x1af43d586a91473 0x17e251dc68b0df6)) (q (w 0x174c33f4a3d8806 0x290615c8812947f 0x1572396c2bd0e59 0x10aa521c6570cb6) (w 0x29161f483e50696 0x133c4b8c4ff12e1 0x22ac4e581f0948f 0x52a414c68b1052)))) (q (q (q (w 0x2422584d90a5e 0x684484882900fe 0x19451785db0b7a 0x224445985bb009e) (w 0x19542ae85b30ba6 0x267c32c83871462 0x44422584d88a5f 0x1e40e180091157)) (q (w 0x242429789cb80f6 0x28bc1c385b30bb6 0x19542ae85bb009e 0x14be518899f0cb2) (w 0x19b24e5c04f1395 0x1e4c35b87af0956 0x272c3eb84030be6 0x1a2c29788210b02))) (q (q (w 0x16ec40e89090e5a 0x16cc2e985db0b7a 0x267c32c86550aba 0x14be51783871462) (w 0x1ebe26784ff0675 0x14bc1f4848d0696 0x15742d985d9145e 0xe1c4cf86590caa)) (q (w 0x1eba297c9091462 0x16cc246834b0bb2 0x196432a855d07d2 0x28c41c3899f145e) (w 0x279c40947af9212 0x28b441d49e7901e 0x9dc145832d13ce 0x1fc0e182e904a6))))) (q (q (q (q (w 0x136422589cb0012 0x19429789090e5a 0x13c40e865d145e 0x16cc2ed87af0b76) (w 0x267c32c86550aba 0x20a24e5c3871462 0xcb44f388911166 0x132434186510526)) (q (w 0x10ac4db83770922 0x1e403f802107c2 0x14bc484872d06b2 0x207432e8a2f00ca) (w 0x16f43d785bb0342 0x15742d985d90ba6 0x28c44cf86590caa 0x1242297c9cb070e))) (q (q (w 0xcec1a583e106ee 0x2f426784ff0e5b 0x272c29780090896 0x16ec2d9804f0bb2) (w 0x28bc32c86550aba 0x28c448487af133e 0x1944491452f870e 0x13fc0e487af82aa)) (q (w 0x20a626c84cf0222 0x248c4dbc4670ca1 0x2f40e4849102aa 0x248e22586550222) (w 0x12444d885e30d01 0xba405f82690ca2 0x1ebc0e481c703f2 0x248c26984ff0676)))) (q (q (q (w 0xe1c414839307be 0x112c32a8a2f0a5e 0xa82414c99f1212 0xbaa4e5c32112c6) (w 0x242400488290222 0x141c49f84d293cf 0xbc2bf8382927f 0x1b1c3d580f50cda)) (q (w 0x97c15086fb0d7a 0x204415e84ab026a 0x203c41187f30fae 0x134c27f833b1036) (w 0x1a2c24880d3017a 0x112c32a865d070e 0x27da017c99f1212 0x1dec29e85a50806))) (q (q (w 0x1bf435e86b50ebe 0x2082363c68b0df6 0x14f44098403046e 0x1a2c38a875f064a) (w 0x1edc367453d840e 0x69c21e814f0e82 0x1de43ce85ab0c3e 0x5740ff853d0d7a)) (q (w 0xdf4363829f02b2 0x13fc31d86390676 0x12e426989ed09b6 0x1fcc09a8493070a) (w 0x1974407825f127e 0x1a1221ec6551046 0x7fc11b853d8bc6 0xa7c409815912a2)))))))) (q (q (q (q (q (q (q (w 0x3dc2658a3b124a 0xaf409a825f087a 0x208c3f987d71022 0x19744be881f101e) (w 0x14bc32c881d1346 0xe1c49f899f0caa 0x1ec1ed89090726 0x28bc03d814b145e)) (q (w 0xe1c484893f1036 0x1b1e0b08a06887b 0x203403d843d005d 0x208c40882bd0d8e) (w 0xf7c4f3881f101e 0x28bc297839307b6 0x196440e86550cba 0x24fc41480a900ca))) (q (q (w 0x2424004899f0896 0x140c396402f870e 0x136426780bd09fe 0xe1c004844b005e) (w 0xbe5178909133e 0xf8427f8503104d 0xaf4363443d899e 0x203c4118811101a)) (q (w 0x71c17546c7903e 0x1b1c174827702aa 0x1974484852f0996 0x267c32c881d0caa) (w 0x1cb614786828d8f 0x71a3bcc2e71392 0x20a6342877903ba 0x1f5c40682bd13e5)))) (q (q (q (w 0x1a0c31a881f101e 0x196440e89a30cba 0x8403c86550a5e 0xd6421e86c70036) (w 0x14517807f070e 0x267c2448065005e 0x28743cf401b9212 0x97c0d5861f134e)) (q (w 0x203c4118811101a 0x28ca21ec9a3103e 0x1e7e30c86c78b7a 0xbaa492c7af038d) (w 0x10f449287790992 0x6c248842d0886 0xbc1ac807f0042 0x28bc484852f070e))) (q (q (w 0x196440e86550cba 0x10f200dc065133e 0x14426c842d05d6 0x6c026804f00fa) (w 0x28bc484852f00ca 0x196440e86550cba 0x24943bc401b933e 0x110c1f4839b098e)) (q (w 0xbe32a865d091a 0xcec33f840d0bc5 0x136c51c443d8ca2 0x24fe08884d28ef3) (w 0xd6419d800909fe 0xf941f383930696 0x28bc484899f070e 0xd6400449518036))))) (q (q (q (q (w 0x267c26c83e90222 0x25f600d8a2f1212 0x134c17584ff1249 0x24942658828924b) (w 0xbc32a865d12fa 0x267c4848a2f0036 0x1362414c3870a5e 0xbc41481130736)) (q (w 0x24244cf852f070e 0x265a017c01b145e 0xfa4246834b12e2 0xd2c4b848298736) (w 0x227a492c3e9099e 0x1dcc2d2856b0b02 0x1c0435a86b90ef6 0x29042de82a30dfa))) (q (q (w 0x2704328832d0d02 0x20744d1838702aa 0x203c32a852f0cb2 0x21324bec99f0cba) (w 0x1dec2d581ab0d52 0x1bf435e86b50f56 0xcb452082a30df6 0x178c340863505a2)) (q (w 0x268c1c3868b12fa 0x584297881f0caa 0x2074406865d101e 0x10341c2802f0cb2) (w 0x6c4cf834b07ce 0x28bc48483930676 0x103c248814b01a6 0xcec1a583e711e6)))) (q (q (q (w 0x24941c984ff0a0e 0x24241c3899f0036 0x1e5c3bf42d1945e 0x23e42d5870b0d6b) (w 0x3dc41188110356 0x24941c282d109a6 0x268c5178909070e 0x6c32a8659103a)) (q (w 0x207c4cf865d101e 0xbe017880d0a5e 0x5e40a881530879 0xe4c263833b06f6) (w 0x110c1f483e70012 0xbc247848d0896 0x195432c865d0a5e 0x2424517801b1052))) (q (q (w 0x14f2017c387133e 0x19fa0bcc33b081a 0x1ebc328820103c2 0x5e61f3817902aa) (w 0x19542468443098e 0xd2c0bc42d18726 0x8020bcc6550676 0x1a141bdc1dd03c2)) (q (w 0x14f63428386887b 0x9c34184670921 0x80410189230012 0xf6429e85e30bfe) (w 0x5e416884d31052 0x267c51789090726 0x6c017843d0a5e 0x6341004179870e)))))) (q (q (q (q (q (w 0x286c0e4817d0a7b 0x5e41f3895106b2 0x20a432c865d087a 0x28bc00d802f05a2) (w 0xe1c297899f1212 0x634013817c82f3 0x194221ec201040a 0x7241748681051e)) (q (w 0x124421e87af0bc6 0xd2c1f388f3081a 0x5e427f84cb0676 0x1974297839305a2) (w 0x6c41486550cb2 0xe1c4cf8909145e 0x1234492402f805e 0x28bc00d802f07d2))) (q (q (w 0x6e1c3899f1212 0x16a2017c0530409 0x16f433f41798356 0xe1e3df877a85a3) (w 0x1184228443d8dfa 0x1c2e167832a8a5f 0x178a3bfc40d07cd 0x1aec16d47af8bfe)) (q (w 0x24262c786029053 0x1dea464c8c903e1 0x16ac0f8877b943a 0x249623586849247) (w 0x1c8c3a0c7b70e81 0x254631a866a8e47 0x21d2398c7b70e61 0x13dc4a4497d8c6e)))) (q (q (q (w 0x267e2a5854f1293 0x13624f3c4110a8d 0x1a2c46349ed8732 0x27ce10385f6918f) (w 0x20ae41582150fd9 0x20aa4fbc49f0cd9 0x20aa503c1e5042e 0x1a2c514482b8fb2)) (q (w 0x28a62df867a943b 0x17da224c44909b1 0x1ec43b84a2d8b7e 0x1ec61ab83e88ee3) (w 0x133a517c4f90675 0xc043fc4a3189f2 0x28ee232833a9467 0x2926011802b07c5))) (q (q (w 0x134a525c34b07c1 0x5541284a4d876e 0x15ac2cf85f4949f 0x65c2cc4a5183de) (w 0xcea529c6030c12 0x182252ac4af0962 0xdcc19d4a578822 0x1d464fa875094b3)) (q (w 0x154c35e879d0c31 0x27d627b8a2e8f3b 0x211a52dc96d0f69 0x19aa52ec30105d2) (w 0x298631b8a5f893e 0x93612781510499 0x93e430855310c5 0x29423cfc79f0b49))))) (q (q (q (q (w 0x1ae43c786e90ee6 0x1bfc38086bd0d6e 0xaf42c082a30df6 0x1ade10c81610d16) (w 0x16a235cc1bf0409 0x102c4ad46ff8d6a 0x1dce46485f68817 0xf82464c95503e1)) (q (w 0x296c50e495b8822 0x81c1984a5182c2 0x554125832e94b7 0x9745044a6382a6) (w 0x64c1694a6584aa 0x29a6197832d14cf 0x152a535c41d0675 0xce425a854f077a))) (q (q (w 0x251c0a74a6d866a 0x15341bb854a928f 0x29c6233867e94df 0x97c44d81611059) (w 0x1af437d82a10546 0x1af634583250e2a 0x14ea37dc37306bd 0x1d943cc4a738806)) (q (w 0x29d61cc83e08f33 0xc9253bc4fb0d05 0x53a4b1c2a112c6 0x293426c46ad8d5a) (w 0x15e62bc855c949b 0x29e60a384190a99 0x236634688d90cd5 0x236c29b4a7b8c6e)))) (q (q (q (w 0x29fe4c387ca94fb 0x1384540c68d097e 0x3d2541c51d0d26 0x1572542c0310596) (w 0xa82543c6550cb2 0x10d412f84c10ea2 0x133c02a83a28ea3 0xc2c1904a8989a6)) (q (w 0x18a43284a8b8d2a 0x25841904a8d851e 0x50c21449618d36 0xce419b85470a96) (w 0x2a461e185e4951f 0x1692549c2430c09 0x1f3c3464a958b7e 0x182a3cbc7970f9f))) (q (q (w 0x2a661038a978afe 0x2a6e16483250cda 0x2a42535c41714d5 0x2a76305860303c2) (w 0x19b254fc28f05cd 0x233e2c084ab119e 0x812550c4e10985 0x8c4c9453d8a7a)) (q (w 0x1341f24aa387ce 0x250429b4aa580aa 0x17642d949418982 0x1d8a554c395154f) (w 0xffc2f947998f32 0x232c29b45838b06 0xfd42f947498e92 0x2aae1f8853a9197))))))) (q (q (q (q (q (q (w 0x1a32556c18d02f5 0x1efe3df87cb8f96 0x1f443a547bd8f7a 0x13bc53e47d18d1a) (w 0x2ac60ee81c2955f 0x19d2559c4e114f9 0x1cac19947bd8f7a 0x1c5e38b867a8e57)) (q (w 0x2ad62f381dd0b75 0x1f4a3a5c7650e95 0x2ade34682e10d76 0x1f4c382c7210e09) (w 0xaf455cc68d0542 0xfac2f94abb81b6 0x2afe09e8a7c957b 0x2b061f2802507c1))) (q (q (w 0xb72561c8db0a69 0x1e5c3ca4ac58602 0x2b02563c5f30f2b 0x1f0c33d4ac98822) (w 0xd8a3b1c7630eca 0x151a3e1c3e11582 0xefc2a34acb8926 0x23ac3364acd8786)) (q (w 0x2b3e2c0856891d7 0x1d863b089670901 0x2b0a393c7270665 0x1e4433a4ac387ea) (w 0x1efc38447918be6 0x12023dfc2df0e13 0xe543e14ad181b6 0x2b5619d840b15a7)))) (q (q (q (w 0xcca518c3971461 0x7542e747298e52 0x2b5e46d85388b9f 0x1d52391c7230665) (w 0x44c26c47558eca 0x16cc02b83a095b3 0x1c2416e4adb8b6a 0x1914284867e8e13)) (q (w 0x2b7e11e815695bb 0x130239ec7970e79 0x153a3cbc68d14fe 0x23ba53fc54d08ca) (w 0x253c33f4ae189ee 0x2b961a183ce95c7 0x234a415c3151055 0x1a6435448d38d2e))) (q (q (w 0x2a8628e8aa08d53 0x297246fc69711bd 0x1a745394a5d8616 0x2a3e2858a8e94e7) (w 0x2502559c51d1565 0x1a5445a49418a3a 0x233e34c88ce916b 0x1cea488c69b1221)) (q (w 0x1abc000473b92ba 0x1ac635880008d5f 0x2353c6a70001 0x1b3c0a740018d56) (w 0x1b3e368814e8d57 0x53a368c6d3029d 0x1b5c0a746d38daa 0xcce3928332829f))))) (q (q (q (q (w 0x1a32294c75b0a51 0x1d94364468d8fa6 0x1b2e39086ca8d93 0x1b6a36ac7b70ecd) (w 0x1edc36f46d78f6e 0x1a9e3dc86a68db7 0xcca367c7b90d9d 0x1ea400043338f72)) (q (w 0x1b463d486d08003 0x1b4a36fc7a90e4d 0x1d7439a46d38f1a 0x1abe3ae86ae8e43) (w 0x14a2392c75d0e51 0x1c4c35845298eba 0x1c4e2308a8c8d63 0x2462393c3bf0f5d))) (q (q (w 0x1a5c45747298d2a 0x1d6e3498ab28e6b 0x1c923a8c5230ea1 0xf823aec49d092a) (w 0xe245724765867a 0x5442cc860a8ecf 0x294c3c6c5e503c2 0x1ebe07f8ac48f53)) (q (w 0x2a023dbc2f50641 0xf0c30447b98712 0x22be1b689468fa7 0x24662c38589128d) (w 0x45a540c053038d 0xba2546c2e900a6 0x235438a4ab3818a 0x2b963ca85f6958b)))) (q (q (q (w 0x120237cc6af0df1 0x1f0a4b4c66b12d2 0x17745294ae78726 0x2bae3a384c495d3) (w 0xf84576c0510749 0x7842f24aef87ce 0x1aca578c6030c16 0x2b141924af38612)) (q (w 0x2bde19c84b495eb 0xf4a57cc6b10ed5 0x50c2a6473d8e7a 0x2bf6287841915f7) (w 0xc9457fc7190cd9 0x2b962df8ae49603 0x133a57bcaf70a8d 0x81c1974b03876a))) (q (q (w 0x25a606d8968960b 0xf9a583cac50641 0x2c26028800306c6 0x16f44f94b0b874a) (w 0x2c36230868293e7 0x16ca587c1dd0bcd 0xabc1954ab5956a 0x22589c2071623)) (q (w 0xaf44b44b158046 0x2c5e2e98ada92d3 0x75c2e687250f11 0x1e2657c85548b9b) (w 0x154c46989bb1529 0x19448249bb8c6e 0x2c66560800895f3 0x251a58dc4cd154a)))))) (q (q (q (q (q (w 0x186a2e5c5cb0b92 0x16fc2f94b1d84a6 0x2c861c284ce963f 0xe6455a4b23885a) (w 0xc9438d85f8956b 0x2c962bf86028e37 0x10fa593c3b70b65 0x145419d443f8e46)) (q (w 0x1acc3c545158a26 0x29c62328a708f17 0x2ca6122823f02ad 0x294a595c5bf0ce9) (w 0x91c1974b2d8cb2 0xdd41b88602965f 0x18241bc86049663 0x2cd6123860a9667))) (q (q (w 0x199c33682870c85 0xebc1d483ce8c87 0xfc00786b0966f 0x110259cc3d5079e) (w 0x2cee23f8483015e 0x2bc2208b390e85 0xe8a3a1c47f0906 0xa6c1314b398772)) (q (w 0x2cf60a0832e8537 0x13d636f875909e9 0x1d662ea83970b65 0x17cc2fc83b30b9d) (w 0xea42d245cf8b02 0x24c429b4b3f8766 0x18dc5954b418642 0x44c1cf84d49657)))) (q (q (q (w 0x1a0c31482e89687 0x1d863b08536968b 0x5925a3c10f05d1 0xdf449341658dae) (w 0xdf43014b4986ee 0x2d3608582ea9697 0x1c541924b4f8382 0x1354062845096a3)) (q (w 0x2d56535854c96a7 0x1ca25abc37d15e1 0x11fa5acc223058e 0x31c5594b5b8686) (w 0xb1c111831e96bb 0x19e4320863f0b96 0x17242f94b5f8cf6 0x2d54257854a8b93))) (q (q (w 0xcd42c78af096c3 0x2d965a4893696c7 0x13525b3c5dd0d09 0x1c06283a38746) (w 0x15725b4ca8908a2 0x174c4938adb0b1e 0x2db651c88d896d7 0x141628285010675)) (q (w 0x16cc2dd83c3161d 0x1b4437081b0961f 0xc043b185388363 0x91c304476389de) (w 0x2dc62ee867e96df 0x135421683850f3d 0x17542d9479f89a6 0x11941de882696e7))))) (q (q (q (q (w 0x2dd62ea8602904f 0xc825a9cb53099d 0x4242694b7785ee 0x2dee17b832296f3) (w 0x2a9a5bec5bd0d09 0x176c3424aa7872e 0x1aac36d81ae96ff 0x1f344e686189703)) (q (w 0x2e1653589269707 0x2d6a5c3c3eb0c15 0x29ac5ba4b5b886a 0x1f463e88b5a96eb) (w 0x1a025c4c3eb0c11 0xee42674b8b8b7a 0xef419d4b8d8786 0x2c7e1fa8b1e971f))) (q (q (w 0x1d925c8c5df0d01 0xce45a94765870a 0x2d4a5c9cab5161e 0x1f0a5cac8ef08ba) (w 0x23ba5cbc3e106e6 0xe4c5a94b9988ba 0x1e403a80089737 0x1bdc3988390973b)) (q (w 0x2e7e2ed86808e63 0x2e86235846111dd 0x2e6a568c49b15a1 0xe645c94ba38672) (w 0x2e9628284d49727 0x18f631e82570c35 0x2e9e19d85d90d09 0x16ec5d4c04f07c9)))) (q (q (q (w 0x11945cc4bab873a 0x2eb61a683e09733 0x2dca5d7c7130d0d 0x31458d4b73872a) (w 0x2c6e1cc88ef09aa 0x1cba466c8cd0a6d 0x88c35943338666 0x5742b54bb1843a)) (q (w 0xa643344bb38b12 0x2ede30a82a0976b 0x28ea5dcc1410659 0xe741f24a3b876e) (w 0x113408884d89777 0x22ee1ca88ba977b 0x14c25dfc3b90c05 0x10345254531880e))) (q (q (w 0x2b4e19a8ad29783 0x174c5a48a710675 0x253457683e69787 0xd2c5774aed86ae) (w 0x1e361dc878c978b 0x294a5dfcbbf15e1 0x1644549478d8f1a 0x2f1e13982ee9527)) (q (w 0x187a5e4c6450d05 0x1c943d34bcb84a6 0x254615789508f4f 0x15a25e6c4990a75) (w 0xd6c1f4436f86de 0x2de62268b78979f 0xcea5e8c18d02ed 0xce42f14bd3877e))))))))) (q (q (q (q (q (q (q (q (w 0x19b42f8832497ab 0x24bc46087150a76 0x2f5e48187cd11aa 0x100c53987990bf1) (w 0x2f6e1a783e697b3 0x11fa5eec4350901 0x16042fc4bdf886a 0x2f8e31b896097c3)) (q (w 0x27f25f2c91305d1 0x114c24849fd91aa 0x2f9e4c980050042 0x2e9a5cdc4f91735) (w 0xdcc5774ba7929e 0xdcc5a48aee97d3 0x191c3414beb866a 0x2fbe323868097db))) (q (q (w 0x5223c0c73f0f01 0x1c141514bf1847e 0xcec1e1860297e7 0x1d4606d875097eb) (w 0x279a5fbc0c708a1 0xa4c1964bf989f6 0x2ff60f0868097f7 0x172a5ffc2070655)) (q (w 0x182600c6410c7e 0x3fc26043bb8776 0x16e631385b89807 0xbaa602c9770cd1) (w 0x6f41774c078376 0x302e255875a9813 0x19ea4e9c5bf13a5 0x9ac0ab4c0d8602)))) (q (q (q (w 0x12ac1648b40981f 0xb0418283209683 0x82410786aa9823 0x143c285833a9827) (w 0x53a60bc547182b 0x1a1260cc209041e 0x22f43e24c1b8a12 0x307608782ea917b)) (q (w 0x2f4601181fb17a1 0x250260fc23703fd 0x15cc0ff4c2189c6 0x309603b82029847) (w 0xbaa613c2390401 0x17fc1004c29837a 0x80a615c1bd1302 0xfa2616c5730c02))) (q (q (w 0x5f41024c2f80fa 0xac1024c318a7a 0x15e630785789867 0x28ba61ac3991729) (w 0x3142674a2f88ca 0x8e41014c3789aa 0xb2417b8be29873 0x2e262de8b8897c7)) (q (w 0x30ee232845d09a5 0x30f62ad86330cbd 0x2d6a61fca6f0969 0xb9a575c43515d6) (w 0x119c25a4b5b84d6 0x16d41dc83a09883 0xcdc25b4c438b76 0x1e9c32144b38966))))) (q (q (q (q (w 0x43c5a284d2896f 0x104c2a646438a0e 0x2d1611d832e8f4f 0x2962622c27305d1) (w 0x29661f283e7076e 0x2c02623c07b0405 0x5f2580c2170b02 0x2dc0954c498af6)) (q (w 0x7843424c4b824e 0x313e0c8817c989b 0xb9a628c16f03fd 0xcea629c2eb0186) (w 0x11843284c55869a 0x8dc30446238c46 0x4d609a87f298af 0x1e7a62cc97109a5))) (q (q (w 0x1fca3cfc387125a 0x2d5c3c64c5b8616 0x317e12f861a98bb 0xf824f8c9f10be5) (w 0x27ec30c4c61881a 0x318e147827693f7 0x17e2399c6d10e65 0x26aa632c5ab11ee)) (q (w 0x169a633c151045a 0x1ad42fa856b03ce 0x79e34589b311ce 0x2252634c6ef03e1) (w 0xadc4e54c6b952a 0x258a4e5c2f50d16 0x25941924963856e 0x31be05f800898db)))) (q (q (q (w 0x136426a845f171d 0x25941904b8f86e2 0x31c6460866892cb 0x25924b1c68b12c5) (w 0x31b24b2c68b056e 0x10543f34c73856e 0x31d610b82151122 0x2ac62dd8ab10b65)) (q (w 0x7c463bc77b0b51 0x269c45882a498f3 0xcf42b748b182c2 0xfa45c783e498f7) (w 0x31f61cc85ba971f 0x1f7263fc5530c31 0x97c30e4c818432 0x32162de85b69907))) (q (q (w 0xd2236dc6db0d55 0x24b430e43338666 0x322637781ee990f 0x2892645c25f053d) (w 0x8f41954c8d842e 0x28065008668991f 0x24b42d589c50c3d 0x154c4d386e7070e)) (q (w 0x32124e2c25f0356 0x117c26a4c858342 0x1142648cad908a2 0x5844464c9388be) (w 0x1dfe1a7877e992b 0x325e19d844518b1 0x1034578837507cd 0x13fc5868c589933)))))) (q (q (q (q (q (w 0xfac54b4b0d866e 0x95417d82da952f 0x153c285840a85f7 0x327631b888a9937) (w 0x272a64fc34d129d 0x1a2c4fb49cb84be 0x32861ba836293ef 0xd8a651c5bf0ced)) (q (w 0x1c6450e4ca586e6 0x1a2c164849f064a 0x16402d8a088e33 0x16e2a9861a80b3) (w 0x329e2da83b90b75 0x2054654c06b0fad 0x32b61a183d49957 0x17e2657c35d0059))) (q (q (w 0x1bac0fa4cb187f2 0x25ae0b0896a8dd7 0x20ea659c75b10b9 0x1a7c6464c95992a) (w 0x32d62778536991b 0x17ca65bc5d70b69 0x47c28c4cb98d22 0x1fca65dc5470a9e)) (q (w 0x32f641288131516 0x1a32465c69d1195 0x1abc37148299052 0x1a1265fc1af0dc7) (w 0x330e2de8cc189b6 0x8040ff804d1629 0x33161758c53162b 0x114e264845f08a5)))) (q (q (q (w 0x331e340846b0ca1 0x6d40ab4cc98d0a 0x1f042c08c709997 0x2336466866a98e3) (w 0x1362666c49910b5 0xa9c1734ccf818e 0x216a669c1b919a3 0x310a66ac8610686)) (q (w 0x63c0ff4cd79486 0x331c5bf4cd98326 0x117c2274cc78bb6 0x2496492865099b7) (w 0x337610281b71435 0x16d266fc5df18cd 0xb9a670c1b70bb6 0x24943274ce38516))) (q (q (w 0xfdc20188728c9f 0x1384271880a924b 0x339e535860a99cb 0x233e09d8403119d) (w 0x155a674c5d30c09 0x33b63598ceb8ed6 0x4aa677c389079d 0xf06287854d0782)) (q (w 0x33c64ff827705d1 0x33943ff84ef1115 0x33ce31b88a099cb 0x1fbe3f886370fdd) (w 0x178a3a4c74917b9 0x1a040de8cf58786 0xa4c6718cf78d06 0x310e0de8c4299f3))))) (q (q (q (q (w 0x30f267dc1bd0b75 0x157c2be4cfd8ca6 0x33640ab4cff8ca6 0xcd419b85189a03) (w 0x26d667289b49a07 0x207a682c49f102d 0x33d43414d078b7e 0x34261498cf58d02)) (q (w 0x342e0ff81bd13a9 0x336a67cccf90659 0x132631986550992 0x2266dc16d1849) (w 0xcea686c07700e6 0x80a20cc419083e 0x55a687c021004e 0x344e1198d11845a))) (q (q (w 0xef44a789710a2d 0x22ba68ac46b0a2a 0x74c0c28285075e 0x17d433b86750be6) (w 0x126c40b48af8d22 0x34661fa85389a2f 0x346e101804f0391 0x64c0c7815119b2)) (q (w 0x347e2c085f49a3b 0x2b414d4d21842e 0x29ac5b1429b84fe 0x174c3424b63866e) (w 0x1a0468a86849a47 0x14941c4873c9a2b 0x349615b880e8e7b 0x2afa693c0550229)))) (q (q (q (w 0x2afe295801b0d42 0x1a02694ca6b0a8d 0x10540a54d2b8ba6 0x34be377874c9a5b) (w 0x130a698c3891031 0x108419d4d338712 0x34b62088d2c9a6b 0x43c2694d378c12)) (q (w 0x27ee4fd85689a73 0x2b1e34885bf158d 0x169a69dc37d0b35 0x138440c4d3d8356) (w 0x350609987f29a7f 0x251a4b4c49f12d1 0xf92018c0330062 0x1a6444a40338732))) (q (q (w 0xadc57a4d438d1e 0x351609e86a115eb 0x23a62a988e90f9d 0x166a6a3c65d102d) (w 0x12ac43b4d4986f2 0xcdc19c84289a97 0x352e24f8d4a9a9b 0xcaa6a7c78f0be5)) (q (w 0x13c0ff4d518452 0x333632e8ccc9aa7 0x80a68bc65d1a2d 0xf140304d539aa6) (w 0x49409586850092 0x355e1218ade9aab 0x356620884231955 0x80a6adc6531045))))))) (q (q (q (q (q (q (w 0x32626aec1970322 0xe944564c99866a 0x9a41744d5f866a 0x1f5c09f881a9ac3) (w 0x359652a854e9ac7 0x359e53584190495 0x1c9a6b4c64b0675 0x314229472783c2)) (q (w 0xeee02583ba88a7 0x31226b5cd631025 0x1a545bd4c498056 0x28b63488a2c96f7) (w 0x28a2296c68f0a59 0x148c5ee4a298d22 0x1d9e292876697bb 0x30425f5c37717d5))) (q (q (w 0x1a7468c4c118d1e 0x331e0aa8cc69a33 0x2c7a690c6971a41 0x14943e84b1f8d3a) (w 0x29662328a588fa3 0x33e24e5c1311395 0x1a5c4764cf982aa 0x29ee3478a7a91db)) (q (w 0x2b9a3c8c6910f21 0x1a745614ae7866a 0x278e34a89e29587 0x2d02575c52515d5) (w 0x13fc5e44b418d32 0x2a6e34d8a9a89ff 0x2b422c1c69d0b05 0x148c5ef4ad18a3e)))) (q (q (q (w 0x2f7e2908d188a47 0x2962595c6971655 0x14845614d19904e 0x1ee629287b89587) (w 0x2daa3b1c6930ec5 0x4f45a04b6b866a 0x2c0634f8b009683 0x173a6b6c52711a9)) (q (w 0x7742f145cf8d2e 0x15dc316855c9adf 0x35ce4e0832a9ae3 0x35d602a84cb0749) (w 0x35de00180050229 0x215c6bcc30b13c5 0x35f626d84d29af7 0x251a6bfc5530ad5))) (q (q (w 0x313a6c0c5c30b82 0xcaa2bac02b0aea 0xfdc3f84d83859a 0xfdc3fd4d8590ea) (w 0x7740e44d878faa 0x362e2d880571b13 0x36260ff8d531b11 0x55a6c6cd8302ad)) (q (w 0x36461678d8f859a 0x26aa6c9c3350bc9 0x16620b9c17302d6 0x357c1b14d939b26) (w 0x365e02b86a49b2b 0x1f5a6ccc2cf02ad 0xfe46cdc81b028e 0x160444e4d9d87ea))))) (q (q (q (q (w 0x117c21485469b3f 0x1caa6d0c3370672 0x15c0e14da38c72 0x2b3a6d2c5b50b66) (w 0xfe44364da78eda 0x1f40044da98fce 0x28526d6c07f1b57 0xc042964a1580fe)) (q (w 0xcb42a186829b5f 0x16d465385e69b63 0x36d62c0889a9b67 0x25ea6dbc581112d) (w 0xe743524db9859a 0xe6c5c74dbb8006 0x220c5ee88769b7b 0x18dc4404dbf9126))) (q (q (w 0xe242d54dc190fe 0x371619b83609b87 0x371e2e984cb0b65 0x33126e4c07b0295) (w 0x2f408b4dcb837a 0x373e08f814a9b9b 0x20a6e8c3c500c5 0xf6c2d94dd3809a)) (q (w 0xba26ebc6091bab 0x2a041744dd9817a 0x37760aa89af1bb7 0x1405e817b0559) (w 0x377e27d868482f7 0x90c3854de18ba6 0x177c3278b909bc7 0xa9c0ee82e68c9f)))) (q (q (q (w 0x2952153c4110c12 0xaa40ff4de58a1e 0x37a613381569bcf 0x37ae45386371149) (w 0x1c425c0c1cf1701 0x18dc42146d38da6 0x37b650788228e23 0x314c1758055022d)) (q (w 0x37c62a98ace9bdf 0x19a26f9c545172d 0x333c1744df58b02 0x1fc5e74ccf8222) (w 0x37de01583e6979f 0x37b26fcc10f09a9 0xe7c56c4dfb8cae 0x37fe03b82049bfb))) (q (q (w 0x380611d82411bd1 0x3422701cbb10e55 0x15042594d0982aa 0x381624f8bdc8967) (w 0x33d46648bd50ca1 0x381e2658dee97ab 0x3322704c0210559 0x16d2705cbd503c2)) (q (w 0x1f5a706cdb303c2 0x364c4ea4e0f8432 0x38461c284d89b27 0x15aa6bec42d1af9) (w 0x182a709c9a30b02 0x90c52b4e158822 0x385e0888b1494af 0x1d0a70cc3431029)))))) (q (q (q (q (q (w 0x36c50c47438686 0xa8250cc2bd093e 0x338c6804e1b84be 0x31b63458c6c9a03) (w 0x387643781611069 0x31de0d58c771215 0x55a70fc5531109 0x10f414f4e218bbe)) (q (w 0x97c2a981611a7a 0x388e34c8ad6887b 0x38963f3812f1001 0x4ac092804900c1) (w 0x389e34c88dc8093 0xc01181c90401 0x38ae07f87f29c53 0x5f2716c5251029))) (q (q (w 0x24e41e94e299c52 0xe142d4493983e2 0x32243464e2f8b7a 0x38c620a860a9913) (w 0xca2719c6910f9d 0x28dc6904e35855e 0x6840f74a37842e 0x38e610b83229c6f)) (q (w 0x179a71dc25d0549 0x1d2c6df4e3d878a 0x320e21a8c829c7f 0x1f6650387d910c9) (w 0x242c41f8161112d 0x1a5438b4a0783e6 0x16fc69e47178e52 0x390e11a832e9c83)))) (q (q (q (w 0x15f25b7c5d316dd 0x5b41014e4582ea 0x392627387249c8f 0x1722579c30515e5) (w 0xf40d945c987f6 0x13ac273872a9c97 0x393e1cf85ba9c9b 0x392e0f78e4b03e5)) (q (w 0x3922555c4a71555 0x19046764e4989d6 0x440b44ced8c6e 0x59a0b4c1ef03e2) (w 0x352c46c4015802a 0x394e08380089ca3 0x19da72ac0b3087d 0x17d272bc5f50cc2))) (q (q (w 0x5a272cc6690ce6 0x24fa0b4c6ab0dae 0x1e44df4e5b889a 0x397e03d895c9cbb) (w 0x169a4d4c0731351 0x138429c4e618d6a 0x39961cc8c369cc7 0x80a48dc91b029d)) (q (w 0x352c53e4e6782e2 0x39ae1cc8ac09cd3 0x39b603a839b07c9 0x16da737c3991591) (w 0x2652738c5d5072a 0x153a739c95d0732 0x142c20c4e758826 0x130a73bc54f0a96))))) (q (q (q (q (w 0x1222d0c67b0b42 0x10145734e798522 0x2e6e19c8b9a9cf7 0x398e34884031cc5) (w 0x55a59ec2351679 0xa2c4c14e7d8516 0x3a062c88ce89cff 0x313a701c3fb1c05)) (q (w 0x102c2a34c4f8046 0x3a162718c029d07 0xa7a36bc6d70d55 0x13ec4ca4e8782b2) (w 0x6c7284e898036 0x1c2612f87089ca3 0x1a0a17ec2fd0d55 0x33a468e4e8b8526))) (q (q (w 0x3a2c1954ce98336 0x3a3634b8df49a3b 0xcea747c4e315ad 0x3a4630489b10786) (w 0xa7a749c2471c61 0x14d274ac2bb02b6 0xaf41514e97894e 0x20a60d588289d33)) (q (w 0x1dac00985590add 0x1aac36a85548ab3 0x3a7631d86b29d37 0x2bea74fc5d30c11) (w 0x14443424afb8846 0x3a8e0a387a69d43 0x1322748c4651d21 0x152a264c633018a)))) (q (q (q (w 0x14c5c74ea5929e 0x5a250fc5bb143e 0x7842db4ea78356 0x106c69a4ea983b2) (w 0x34d60d582da8837 0x1a02674c23319d1 0x154c30f4eab8526 0x18245998d149d5b)) (q (w 0x2e1e1038b869d5f 0x1a0a758cac51201 0x1e2c2e84eb389b6 0x163c210860a8f17) (w 0x3ad610b87c68843 0x154c3e583870b55 0x3ae62c9833a9d6f 0x2a220bcc38902f1))) (q (q (w 0x230454d4ebb88c2 0x16943c1877d0e3e 0x202431b880a9d7b 0x32ce65988689d7f) (w 0x992760c435142d 0x6d44ea42658df2 0x289610a8a248df3 0x14da5a6c1bb1699)) (q (w 0x7741754ec38932 0x3b1e1f580a29d8b 0x2032764c07f0405 0x5640f58ecb8406) (w 0x992766c20700ca 0x88419240b18162 0xc46369831084cb 0x1b92369c30b0ff5)))))))) (q (q (q (q (q (q (q (w 0x6f46ff4ecf8686 0x3b4603f82049bff 0x2f32769cd871799 0x3b0c76984ef1b0a) (w 0x1f841fa87ec979b 0xfdc43547e1924a 0x249629b853b09c2 0x3b0e0da822b0401)) (q (w 0x80a65bc1b9196d 0x1872769c23102d6 0x314a76ac4db1472 0x3b5e13b8007038e) (w 0x71a6edcddb05cd 0x3b1426b80570b62 0x1a0c17486850e26 0x135e60e8507021e))) (q (q (w 0x2ce602b85b11671 0x1f92762c2171025 0x20923f2c7f109c2 0x13408b4d3f9a7e) (w 0x3b6e3928c189db3 0x13a627684e90e55 0x2c1a276c1970491 0x1732583c80f0572)) (q (w 0x173633a86790762 0x2b5c4c383a70985 0x45a76ec4df0f96 0x55a76fc003000a) (w 0x17c0914ee1851e 0x1824276860280bf 0x3b8e17a87d489db 0x3b9634d821715e9)))) (q (q (q (w 0x41275ac69f1d69 0x2ce05980010d9a 0x3a5a082c1611039 0x126433646cd87e2) (w 0x16a274bc6a10572 0x9ac17448ff91fe 0x3ba615c88349dcf 0x187a775c5070d09)) (q (w 0x1aba776c25f086a 0xf8a777c1010206 0x16fc3c84ef180ca 0x3bd60ec81569de7) (w 0x55a77bc1611afd 0x208277ccbd50486 0x1bbc0f98e0f9c1e 0x214c0d5889e9df7))) (q (q (w 0x54c0aa824a9dfb 0x4d609a87d69dff 0x1dca640cc8110a5 0x32c23b9c1a10b7a) (w 0xe7c0044f019166 0x3c1609e88649e07 0x2a4a783c40311b9 0x91c0a54f098ba6)) (q (w 0x2372785c32d0656 0x12ac29b4f0d87ea 0x1fec27788749e1f 0x14dc2708d849e23) (w 0x13bc4034f138a76 0x12ac7894f15914e 0x3c5e0a083309e27 0x39a246dc8db1e1d))))) (q (q (q (q (w 0x4ec3eb4e69936a 0x24d616789349e33 0x19e278dc133100d 0xca278ec8811b82) (w 0x2ac278fc1410476 0xbfc4ef4f218732 0x199c2bf89190c06 0x195c53d882293bf)) (q (w 0x3c960a08b2e9e47 0xebc460845b096d 0x1f342c088ed07fe 0x193a25bce2714fa) (w 0x174c6d2464f82aa 0x196c327855d1e4f 0x25c04f80329e53 0xb346c1832d0496))) (q (q (w 0x2f52795ccc702ae 0x3c2a796cde91bba 0x3774691832d023e 0x37a41748157059a) (w 0x18c45874f0b8c9e 0x2fda318c4d509b2 0x141c69c82e9161a 0x12ac4924bf7821e)) (q (w 0x3c3c78987e51116 0x2d160a08b44924b 0x3c4429d83f51e29 0x229c53d88a49e23) (w 0x3c4678885369e27 0x19b475f84ef1b3d 0x3c563e688c111b2 0x3cbe75f88d31005)))) (q (q (q (w 0x3c5629b8f151e25 0xcaa6eec2671bb9 0x1fbc4694e019c02 0x16ea3f7c8e30fda) (w 0x378c7854f318382 0x2ff65fe8cf49e17 0x1a1432885e11d75 0xa3c13c45e18d06)) (q (w 0x23543388d4e9d77 0xfd42c088ed1586 0x353e32d881c9587 0x90c799c59113a9) (w 0x283c4ef4f3582a2 0x195c79188230586 0x13ac27387ab0f76 0x389c53e88d507d6))) (q (q (w 0x2044412865b103a 0x2cbc3eb49df8956 0x277e4ef812d0276 0x172c33b82ff029d) (w 0xffc27387bb1c92 0x29f446a82cb0586 0x20945078a7b1c4e 0x8340a74f378956)) (q (w 0x1e3c1658d1f1c92 0x23ac320867107fe 0x23b47138a7d11aa 0x208c329881d0b02) (w 0x208425588251e6e 0xcb45a28d909e6f 0x4b46a0813b0fae 0x277e40889df1e6e)))))) (q (q (q (q (q (w 0xcb25a2ce2b05b9 0x2df469e4d91825a 0x794794881f1346 0x347a79bc81d1022) (w 0x1c940a7820d05a2 0x18d431c863b0596 0x160447683ff11d6 0x136c1d78f371042)) (q (w 0x12ac4ef8e2714fa 0x1f2c1c388d50f1e 0x196c40e86571046 0x2e4441042cb9b22) (w 0x23640ab85810c6a 0xabc16682cf11d6 0x12ac32d881d0596 0x100c41042cb93be))) (q (q (w 0x50413387d71aae 0x43c196832b05d2 0x14ec40c84ef0fe6 0x240c497875b14fa) (w 0x2e4650788ec93bf 0xb2c68b8d9113bd 0x12ac79149df904a 0x277e41289df055e)) (q (w 0xfd429d8d6d0ebd 0x45c40b8f2b102a 0xba40e0817b0cba 0x9047008f2d05ce) (w 0x2f643eb8bb90476 0x4b419582070b02 0x195c7858821065a 0x79429582cb13be)))) (q (q (q (w 0x2ee668b865b103a 0x195c78589fd1041 0xabc255865b103a 0x79416589df1772) (w 0x78412542cb8a56 0x289e2c08a2693bf 0x1fac3f685bf1a3d 0x37ac02d4bb98fe2)) (q (w 0x33ca5ecc8a5113e 0x18dc6514cf38b7e 0x226444e889b112e 0x35b632b864e9947) (w 0xe6432e8dbb1561 0x1d7c7884d918cb6 0x16fc3de4e0191aa 0xe5c5878b529e17))) (q (q (w 0x238c51643978672 0x348c6e381169e23 0x55c0bd80531bba 0x323c6f482e705d2) (w 0x196c121855d1b8f 0x13bc6c34f238656 0x3c1c4534d859b0a 0x18dc4764d878fe2)) (q (w 0x35d61db8d749e0f 0x38f26e8c1e31ba1 0x7943ec41e383c6 0x32b62938cac8fb3) (w 0x3a12677c52519dd 0x2fc6ec4e3d8a3a 0x240634f8900817f 0x2aaa2e4c6910b91))))) (q (q (q (q (w 0x1a4c3864aab8a42 0x347e34b8d1e8e1b 0x1b326ecc51d1cc5 0x1a5c51346cd8d32) (w 0x398e2848682944f 0x5ea6d0c45d1b41 0x1a64468417b8186 0x28de34f8a3691a3)) (q (w 0xbaa28ec51d0e91 0x147c5e647499c0e 0x2d7e34f8b5e8a3f 0x1b32555c6991555) (w 0x149469945218a42 0x1b363228e628a4b 0x289238bc2f70e2d 0x1a6c57a4a258d36))) (q (q (w 0x2b963488ae495eb 0x1d0a1cbc759072d 0x26bc0ab45278a4e 0x1d6666981568e87) (w 0x1fba5e6cbd91131 0xce41d147ef8806 0xe8e4ee845108be 0x297e43e8deb14bd)) (q (w 0x377466481e11df1 0x334e68f888897b3 0x3082699c1dd02ad 0x2d9c6b44c2181fe) (w 0x381e4b88d698d06 0xab2731c63519e9 0x3bfc6c14e8582b2 0x3cb60ec81c69e57)))) (q (q (q (w 0x223a79bc2cd0659 0x15fc3064f398b7e 0x32b42b4820707d6 0x3cee03583431216) (w 0x24626dfc0d31b7d 0x17142e3842f04b2 0x154c69e8b830c36 0x27343e786b50c6e)) (q (w 0xb2c40d42598f9a 0x20842c08d4e885f 0x235450787ab0cce 0x275279ecd051046) (w 0x20446478ddd1aae 0x15fc0f2881f04b2 0x104453a4259904a 0xcf41a18819102a))) (q (q (w 0x24279fc48317ba 0x1ef2047c08f170e 0xcc2de881909ca 0x1946ac8cab0c06) (w 0x3640758059011e 0x207412c8f3f01ae 0x1fcc3eb82c30cb6 0x1f344b386c3104a)) (q (w 0x199c0c5857f055e 0x283c46c88d50f56 0x205c24f88231e7a 0x4b42178145028e) (w 0x386440e40918cae 0x29dc4a8832a81d7 0x185c2d5425997b2 0x96440881ab156e))))))) (q (q (q (q (q (q (w 0x134c26780f7070a 0x120440c842d09f6 0xb2c40d81e517ba 0x240c3a588d50f56) (w 0x208c40f87cf0d6a 0x18d453b881884b3 0x94c30f861b086a 0xb0e2d381a105ce)) (q (w 0x16f416189a31a9d 0x208c0f28ddd1992 0x3cec40a42c3903e 0x1f5c1038e0f1a6e) (w 0x2e0c1a08da2885f 0x1cdc1c784350a46 0x7c403580670d62 0x34f42de83ab085e))) (q (q (w 0x127c3eb89a31d6e 0x240c3a5873f102e 0x1ad4473868d0dde 0x207c0d588230f9e) (w 0x51416188111a9e 0x27343e786b5028e 0x96406c80d70f9a 0xb2c40d8091093e)) (q (w 0x16f468f4067902e 0x3cac70788211992 0xb343ac40d783ca 0x35a06ccf23059e) (w 0x196c40e80d90f2a 0x206c0a3814503ca 0x16f46d240d78596 0x196c521881d1a3e)))) (q (q (q (w 0x383c41088d50f1e 0x19c66380d71e52 0x206c0a3809103ca 0x1c2a033c6570596) (w 0xbac69981dd1df2 0x35bc66840919992 0x151c1958a891a5a 0x26dc2978bd9159a)) (q (w 0x51427d811114ee 0x2466ee80911992 0x19442a38ba11a99 0x35e27d8a77136e) (w 0x6ac77e82190fd5 0x153c53f84b481b3 0xb0e27b8a6a84b3 0xd064758a7b1b3d))) (q (q (w 0x10be2a688f316a5 0x24d44c88d8f0659 0x1b0e79e80670c2f 0x1d0a385c0670659) (w 0x332470585db1a66 0x16342c08ea68eb3 0x23ac447863b12aa 0x72c6638e510f9e)) (q (w 0x224442681571a96 0x26dc34147959126 0x102c5f448f38a96 0x142427d894f1296) (w 0x55c6638bfc92a3 0x1e5447985090ca2 0xb3c19782070eb2 0xa5c165870b055e))))) (q (q (q (q (w 0xb2e03386c31e6e 0xb2c49a899102ad 0x962033c0671e6e 0x32b2165c54f17d2) (w 0x29b416546c387f2 0x1c2e1f582588597 0xcba3acc49f10f5 0x9c679b82711dea)) (q (w 0x19a3cac4fb0a99 0x231446940678cae 0x8bc40648c59a3e 0xb3c1958067126b) (w 0x2f661378008970f 0x2fa62df86371189 0x224c448888f111a 0x1fbc4104d4d912a))) (q (q (w 0x353446a88dd0f56 0x8d4103812d1a96 0x3536033880d0656 0x237478987ab0fdd) (w 0x352c157812d11aa 0x23543af8f149a9f 0xabc0968d4f0282 0x29ec4494d4f9a96)) (q (w 0xabc6a78d8f912a 0x353632d8d4d1a96 0x22223a1c1bd0e85 0x23743d584e10fde) (w 0x4b446a8a7d1b0e 0x3c1c44647ef9a96 0x1fbc44a88931122 0x352c46e4d4f9a96)))) (q (q (q (w 0x21b26c3c12d0fc2 0x361c44887e71e02 0x353c5c988d50f1e 0x8d419582070aba) (w 0x2e4c6c34d4f8656 0x38023f7c55d0fde 0x1fbc0a08e691726 0xabc2ae812d1b1e)) (q (w 0x20346a68d4f1a96 0x347a3f7c65b00ce 0x21e42a985bf13b6 0x276e24f888110fe) (w 0x20826a6c49f10f9 0x2e4640e88231722 0x276c0d089af12f5 0x2e443ac8d4d040e))) (q (q (w 0x23ac1a08db4935f 0x276e24f88788683 0x1604334849f1b81 0x353e52f834113b6) (w 0x1eac4d7832b055e 0x26be033880d11aa 0x214c427849f17d1 0x2144424885710aa)) (q (w 0x347c2df88249093 0x22741808ca290ab 0x215467988a297d3 0x3cbc5f48d1f11da) (w 0x16fc24f888090ab 0x21543ac89db1a3e 0x1e3c3d587bb1042 0x353a3acc84911aa)))))) (q (q (q (q (q (w 0xcac15788d50f56 0x5144d78759040e 0x8a46e547598fde 0x3c723a1c80d0e86) (w 0x127c44087fd0602 0x17e41f5854709b6 0x160446a878f0f76 0x2e444ed8d4d0926)) (q (w 0x6dc6f348499022 0x81c6c1832b1b32 0x1d0c033880d1092 0x5145c380670eb2) (w 0x19a23a1c65b0fde 0x364c4d54759915e 0x55c0da8cd08fdf 0x8dc6f189831b06))) (q (q (w 0x77432d8c669093 0x360c0ab82a903fe 0x203411b8de31306 0x38923a1c74300ce) (w 0x19c4064855826a 0x20346dc832c935f 0x3c4a033c74300ce 0x19c19743418682)) (q (w 0x8dc19740678e86 0x19a4edc80d0e87 0x2342f940678cae 0x15ac00c8332970f) (w 0x226410c87e88033 0x2084709881c8667 0x2fa62a988a29723 0x19d2633c4030fc9)))) (q (q (q (w 0xf92278c63f09e2 0x33462db8ca383f2 0x36ba457c5cb115d 0x19740334d4d89ca) (w 0x334e669888480cf 0x371a4d7c65d135d 0x37741668d23023e 0x55c6f48f3705d2)) (q (w 0x353e6f1855d0c9e 0x378c11b8cdf1b19 0x361e486881e99bf 0x1f5a6c6c94f0d09) (w 0x347a6c7c7f3025e 0x7fa5c5c2071716 0x364e0b58d1b9a36 0x366641089fd1039))) (q (q (w 0x367e43e84991121 0x18d434285bd1189 0x18d45c5832a9b47 0x366440e88d3055e) (w 0x1f343e788c11366 0x197468280671042 0x366466f89ae9b33 0xb3c138406780ce)) (q (w 0x3cdc197832d1c16 0x23ce28888f284e3 0x153419787270d09 0x196c03349af8a22) (w 0x160451e8bb880cf 0x22747888896947b 0xb245804bb9947a 0x369609e88129b33))))) (q (q (q (q (w 0x36be4348f0710cd 0x21926dccec503dd 0xd0416488611b5e 0x195c2958d4b00ce) (w 0x2c3c61b4daf8cba 0x1d46dd4dc78732 0x2e960868ba49bcf 0x204a700c4e30a39)) (q (w 0xb247584e1380ce 0xcea709ce13101a 0x384a70cc34b12a6 0xba2709c0671b4a) (w 0x384c4104e2597b2 0x10b426d87609c27 0x2eea3b0c4d909aa 0x75c68f4bbb80ea))) (q (q (w 0x1cac5d886b30f8e 0x23b416382c108b6 0x394646a878f13fa 0x3942727c1bf1c9d) (w 0x389c53e83fb07fe 0x11fc6a34e519a2e 0xf9c19e8acf0c22 0xfac42c87df00f6)) (q (w 0x12dc7138f0d14e6 0x1d2c46a875f11da 0x33343e687711206 0x19bc033881d1ca2) (w 0xbba3efce131b5e 0x1fca539c1bd04de 0x33364098137826e 0x36926d7c50709a5)))) (q (q (q (w 0x20843ef8e1380ce 0x39461cc86a48fbf 0x2ea2562cac51385 0x1cc6134ba980ae) (w 0x39a621a8eac80e7 0x2a6a539ca730011 0x389c1f588d50e2a 0x12643e688c11026)) (q (w 0x19743ef8067102e 0x99616382649d4f 0x3c9a574cae90675 0xee45294ead8c9e) (w 0x3ac657783e1066a 0x3b16119816b03fd 0x1e3277ccc071c49 0x335442c4efd866e))) (q (q (w 0x3c0629883e099ab 0x182a783c1110011 0x5ec1568191155a 0x1a92788c0bd0186) (w 0xe8278ac055009a 0x149440a4f1d87b6 0x384c7534f23903e 0x3a9e08480089c27)) (q (w 0x21646e1c5531b85 0x3cee03d8c269e5f 0x39b2742c2af1d09 0x11243524e6d882a) (w 0x102a79ec39b00fa 0x16fc4e84f3f888a 0x20624e8c68b1c82 0x64c1284e2d9c5a)))))))))) (q (q (q (q (q (q (w 0x1c6609687189c83 0x20927a0c399171d 0x368c3414f4393a2 0x3d1622e84509b47) (w 0x347a7a1ce0f1e85 0x383c795862305a2 0x3a243c78ea309a6 0x26ec2d588251372)) (q (w 0x257400d8b8f070a 0x196c40e8553101a 0x3cae41086571046 0x5144d78ea31e85) (w 0x16047958d7709fa 0x203440881ab1042 0x208c32d881d0aa6 0x127c5218d91103e))) (q (q (w 0x3cae4ae801b0cae 0x5144f38d771875 0x1e3457482591d12 0x6c56484110efe) (w 0x346473a4f4392ba 0x5144d74f479d46 0x3d0c7958816935f 0x25745218d910cb6)) (q (w 0x267c2498da29e57 0x209474487191e87 0x208410b858113a2 0x154c408895d0036) (w 0x2a6a7a4c81f1046 0x4b438f88c10926 0x29fc3c1877d13ce 0x1e3457485ab1d12)))) (q (q (q (w 0x2b24208877f070a 0x20740d585531e92 0x204c40b88111046 0x290c6c8881f1e56) (w 0x257400d86570cb6 0x3a246d14783901a 0x383c2c089d1104a 0x27da4e8c8111042)) (q (w 0x2304305857f1622 0x16ac491877d040e 0x27445648411070a 0x20740d58553093e) (w 0x203432d88111046 0x195c3c1807900ca 0x15324e8c95d0036 0x205a588c4fd028a))) (q (q (w 0x248a4e8c81f13a2 0x3d2410a8ac9070a 0x20743eb81ab0aa6 0x204c40b88111046) (w 0x1e4790881f13a2 0x6c406878300ca 0x195c521895d0006 0x2e8453b47838cb6)) (q (w 0x2b242058b931247 0x1fc50d83990066 0x290c32b878302e2 0x1e0e4ae80030036) (w 0x24600d809104e1 0x9c6238847513f5 0x16fc0f387b30cce 0x268c0488825141e))))) (q (q (q (q (w 0x203440f868b1046 0x208432d881d0b02 0x11c613888c48123 0x1c6440944758b7e) (w 0x257400d8e891e86 0x204c4068821042e 0x37ec23a88248e33 0x85c2c089a30e32)) (q (w 0x208440e88231026 0x195c40f87830122 0x24640b880d0cb6 0x1a1409685bd1d79) (w 0x279c2a688130926 0xe142088e891a9e 0x11d600d895d1592 0x1f242b484790c31))) (q (q (w 0x9c433387ab0eda 0x11d46fd8bbf0afe 0x1a2c40e88231346 0x2b2432d8657103e) (w 0x23164ae801b0822 0x55c647823d054d 0x34a427e81491bba 0x164c1be8079133e)) (q (w 0x1ea45df8efd0efe 0x20dc43c855308ea 0x2445648411118a 0x195c40f8783052e) (w 0x6c4ae865b1cf6 0x11d674486848123 0x16fc2c089a308e1 0x208440e88231bf6)))) (q (q (q (w 0x274a238c65b0cae 0x21e443e85530b02 0x11d44128471106e 0x207c14b868b1ade) (w 0x68400d865b1cf6 0x5c410182071da2 0x11c64ae809100fe 0x1ea441bce0702ad)) (q (w 0x11c4208877f0466 0x1fc7688203036a 0x196c73d809102e2 0x2463c1895d0036) (w 0x290c238ca771569 0x2b04202840b1742 0x257404883991592 0x64c66540918036))) (q (q (w 0x2b023c1c203040a 0x24243cc01b0816 0x24632e89950cba 0x1fda462cf151e79) (w 0x26644f149d19af6 0x396418f49d193a2 0x1db438f878f0f56 0xb2438d49d38eee)) (q (w 0x151a38dc68b0b02 0x3b8c3ee49fb929e 0x20826a7c321118e 0x35ee40e88231376) (w 0x35ea6c8c9bb10fd 0x13ec4128817093e 0x30426c84d3070a 0x265432b801b017a)))))) (w 0x30640f80910012 0x237c3d584790f39 0x283c23cc27111a6 0x1e762c088231346)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(10,10847144907794660253719),(12,59485062437019035034756677438475403335),(13,1835103),(23,788221204657979531),(24,3099395306545140080649),(25,1058466322915647630),(36,66498447125093785481150608),(44,15717511525130361974661126),(45,13651113095330943262770),(47,66498483964537087903039633),(51,106115154051166),(57,1085463728873414795),(71,673512227711312025688995889160),(72,12282028127),(88,34456525915544701768908806),(89,3062420740409147867142),(95,12550594707),(96,594281949503896132600399478879),(107,626470808745984729166799863952),(108,594281947880267333963476230187),(117,126457662332999),(130,126447528566823),(154,85771571437601),(155,85768417058849),(167,222104838832168),(178,14351810109017361276934),(180,6125540256393235927987932551790632),(185,8892393593657189851303),(188,109411771653779054783848495),(189,69520023853914703256576147),(216,32038452888361113923944458),(241,138554573168781),(243,8620303888645783627377463232553007),(294,1080969475564880016),(295,8634112159971199967296),(300,1013427577862815904),(306,11806492703663296086033),(312,287236849568908836341021352023),(333,1378133375638200343),(339,596755108650700936755635683501),(353,1085491220087267537),(357,70730462464191356489818272),(360,139104597278829),(381,11585118260682304167978),(382,14314948153214964662301),(392,37478951172067865624117276),(409,8855473062466562695215),(416,623994928667391397284161454136),(439,13208332681419164295238),(445,130303873360014),(451,3416427),(459,76171255918323485374070989),(465,599233709255209296722970951818),(477,111611974123661),(480,1013422626838913172),(516,116562259992721),(517,123709286916303),(524,123709286916241),(525,132505379938449),(528,1085494517279621265),(535,599230989209031176004224843936),(542,284758853980834193189330411567),(543,34457559077345613054541842),(548,1094495120404332698),(553,133055739748507),(568,604187283391430103770286645452),(570,139104060358751),(571,35063091947850996377903154),(572,2353044274388731882417148650053719),(573,1761382),(601,121510599245985),(603,2596455472855711875675107227271200),(612,9003105606939358675099),(619,1139531114798760093),(628,1837521980522823709),(630,72846488431838485972091024),(632,14020102025498287841309),(634,37480131907821365445066780),(639,139104530161877),(642,121510733349021),(650,139103053611165),(654,2596433184796295188168745448374294),(655,7140032164530623563781103084560416),(656,1585320401323024457),(657,12618090910408166268998),(658,12765628834750780792858),(659,56831271426894235342291427456484769871),(660,14942295097501807198286),(662,1711436585595797564),(663,1103514963975757970),(664,132505379938511),(670,96218677321870),(684,1010267275124060900622499700743),(694,1612350795918393382),(698,128106460790951),(700,124807925784691),(705,13577312604388663763017),(720,517286689427102108695301729244003095109658),(732,74055672631994578025996458),(740,13577366650333038387277),(741,37783101318056363772248104),(742,63140926257732844179407098236942032968),(743,7464233777429623068099558614106184),(752,626470808524556242988467388589),(779,132504104657056),(785,16443400372),(792,623995230898868868974619549850),(798,13651153627726985224245),(801,1139544311085883549),(807,139104463233197),(838,28992077918),(849,213856219643910),(850,8486466158039661658246),(851,216055242899462),(852,206715971444791),(853,213308745809960),(854,34456525915544702910005266),(855,222652312666118),(856,224851335921670),(857,224853617901608),(858,3481963),(859,279806791444627784846117355537),(860,1058442130840731787),(861,3547451),(862,329431550013721748253969017236227986030614),(865,100949475365900790123339790),(866,3514641),(867,139102985822317),(868,3514649),(869,3547417),(870,139104530211029),(871,216057524879400),(872,218256548134952),(873,7600761188634916823101),(874,3187043),(875,162181455118376),(876,990912328437547147),(877,164380478373928),(879,218258695880776),(881,164378196393990),(882,13208332681418425950255),(885,4722789847075960176654),(887,3547439),(890,3186995),(891,213310893555784),(892,623994626214584604382704558251),(893,977398780709625990),(895,1914089222441615402),(898,3547447),(899,3121467),(900,38689869402176441069002778),(901,1013427577325617233),(902,14020088509751603503133),(904,1089971173771354166),(905,16443400371),(907,37782916774043986778587184),(908,5132043907139314294941894037987415),(909,34155954861278407780859936),(911,3547457),(912,3318091),(913,186372858675272),(914,222656742391880),(915,130307833077937),(916,11806479192865622130736),(917,224306009833544),(918,139102986346675),(920,32039633624114613744893962),(921,181972664418344),(922,111228259737975696124600400),(924,3383631),(925,64685131804301781553561614),(926,4722848418062922276878),(927,3514703),(928,3187027),(929,132504104591520),(930,3383639),(931,2842967),(932,995407130629849244),(933,3514711),(935,3383643),(936,284754017687187866719888007194),(938,3514715),(940,517291678899872040087439672139484333023316),(941,563003285842886688),(942,222657078026316),(944,36391713812676230963383885471431262230),(945,309517654397566396361548759069),(946,114363101438023),(947,100949254004974105169363023),(950,3383655),(952,3449191),(953,586835264922934209310628372494),(956,16979501149),(957,2973999),(959,1085481323139809415),(960,2974031),(961,6899915548466227757198),(964,3911169165215450349574),(965,37480832969660159670714408),(966,76171219020333936612565192),(968,37783212016548400826384464),(970,1139534415481405600),(971,4722789871818260496410),(972,3023201),(974,623994928445503535698976432215),(975,1032518465439651539981880352866),(976,9298217479472999424154),(979,1013430876330262673),(980,76171219020333936612573384),(983,11585118278274758623261),(984,1040449725315760270),(987,96718788228419618752167965),(988,4722848418613416312911),(990,4722929496601989464156),(991,4722789854223926640666),(993,8486466158589753508040),(995,4722789856972772868128),(996,3383667),(997,27918336094),(998,28186771550),(999,28455207006),(1000,38689869442725882091987023),(1001,1085489020191482032),(1004,1080969473349263407),(1007,8855473083908784660574),(1008,1080977169931051089),(1009,79172488314896),(1010,9298140877039728304144),(1015,76171219020333934464827560),(1043,14832836817),(1044,38689574254271261716135983),(1045,1080959577744744497),(1051,9335137989217175830696),(1060,1085473625619226799),(1066,123155772473377),(1084,954876934013116511),(1109,986406529451647123),(1110,113813011112078),(1111,4237642504136466491769222900821201007961079848),(1112,31131869222130632009891854),(1113,1035951067181686880),(1114,4612109392529710120989),(1115,131956428636249),(1116,783720353071489158),(1117,1058459725644046478),(1118,14056995480656868147232),(1119,126458870415449),(1120,3449209),(1121,38689906340703333339496480),(1122,601708380407960443194759536774),(1123,96718234961208694821617681),(1124,1914056233065988110),(1125,13577312604388730871887),(1126,316947712484917913868309037088),(1127,4169428084752600465425),(1128,35062427860561294573109280),(1129,1693417239149863000),(1130,27717009502),(1131,3088695),(1132,576524530286788664),(1133,576514084926357536),(1134,4722803383716452892704),(1135,4280153588489935061062),(1136,129207784136843),(1137,8855473062466563088465),(1138,131951059804241),(1139,3481959),(1140,38689869460746878073749542),(1141,576517933217022008),(1142,522479686094930008),(1143,1058466873409683663),(1144,129205167079599),(1145,9335142496113995808925),(1146,977397681265098894),(1147,3023211),(1148,11585073224686030372890),(1149,1058448728514674830),(1150,11142297321521979711530),(1151,13356284967165677625418),(1152,11806425149669892284448),(1153,28723642462),(1154,114363101986887),(1155,129204092354606),(1156,1085497268072218825),(1157,11142315338119512449038),(1158,11142671185715952746510),(1159,111225898279984445247660080),(1160,1020096748104649192440517230624),(1161,1094477525801844870),(1162,1013423728900579470),(1163,1396151622304153638),(1164,3874280172425214066732),(1165,122115527869582896913547304),(1166,38689795678274732215959600),(1167,37783101309059610951745584),(1168,72846340956976084891861126),(1169,9335110970919221895375),(1170,7140032168159245697032361563897888),(1171,1139543212648366288),(1172,1139543212648317130),(1173,1085491219751624864),(1174,3416435),(1175,3514721),(1176,2892097),(1177,3481935),(1178,106114751733806),(1179,1085491219751575712),(1180,232756908816962640674497576974),(1181,3449143),(1182,14630510679),(1183,990912328639144083),(1184,316941969902793790644325449754),(1185,3416379),(1186,102814874558598),(1187,3099395317540793450536),(1188,1013431426891784399),(1189,1139534415280070816),(1190,1040449725382910154),(1191,139103322218696),(1192,76473192180283217456758944),(1193,1139531116141191322),(1194,3481903),(1195,2089323417430697127716597451071502),(1196,1396217593001721878),(1197,1085491219147604166),(1198,14362984543),(1199,3383607),(1200,4280040977605979471904),(1201,28714386540302495658541078),(1202,28714386562823241903374358),(1203,3449175),(1204,4722888952109305839671),(1205,38689426680315922522431502),(1206,1950085030084919310),(1207,106114617548960),(1208,139103053766856),(1209,2892119),(1210,3416445),(1211,1008911881861857337),(1212,869293696008708268),(1213,106114953126063),(1214,1135020363647705166),(1215,1058448728581857446),(1216,1062978718233223343),(1217,132504104665263),(1218,1139543211977187537),(1219,3416411),(1220,2064513),(1221,1572993),(1222,968388282987126926),(1223,1835137),(1224,132504104575136),(1225,7674777888649368436870),(1226,14631485535),(1227,990912328639307915),(1228,1134992872366907451),(1229,8892344067255361183910),(1230,1612420614906757158),(1231,1013430327178813600),(1232,128650578813027),(1233,133056611278947),(1234,8634085096041432768608),(1235,11142297321521912561678),(1236,842269899086766219),(1237,1085497268004847784),(1238,16107962497),(1239,1139539363686260893),(1240,132505715417264),(1241,3481969),(1242,1135030266030686301),(1243,134706416525492),(1244,3383659),(1245,37783175123059703584325706),(1246,309519165923816336767138267192),(1247,1040445877024571527),(1248,12416630957),(1249,96718788228417968880746513),(1250,4442229023492381101024680482299918),(1251,972895730300797011),(1252,1089973926376145066),(1253,34760122488061008650936342),(1254,3449203),(1255,8634058125027579117706),(1256,5111627780967554281754073672122400),(1257,888879638445325687875409739824),(1258,9298244509318241452204),(1259,76171219020309195453202601),(1260,968388282986643591),(1261,132504104468526),(1262,8634062630277010899082),(1263,8855504605810728960144),(1264,7084382987553988771984),(1265,37783211921949166198521888),(1266,8486484158686758821927),(1267,1085491220020134095),(1268,11142315338119445266446),(1269,1058466322848465038),(1270,1058466323049865370),(1271,12550750259),(1272,13688060625574446301264),(1273,13577871088677286715472),(1274,123709890977992),(1275,1693410640872005688),(1276,7933032307878446350474),(1277,1139534415280079048),(1278,4722875446258695864376),(1279,102816753819802),(1280,1715941834557816888),(1281,2596457949036250815727311991865370),(1282,16926990841658739207225358),(1283,747786514375139103323181146126),(1284,1918659564040838266886),(1285,32340684347767820887670790),(1286,1053947873034969143),(1287,16912392307),(1288,8633945522390900760714),(1289,1860046026913169450),(1290,936862533691826311),(1291,1666400589322010674),(1292,576517932746989606),(1293,8633913992245169733770),(1294,13872460506818700574776),(1295,8670987648569691422859),(1296,37783175041983912222326839),(1297,93469629595694),(1298,11806208971389616259089),(1299,13577312601639481630737),(1300,14020088508102268911676),(1301,1139543212648317098),(1302,13577366650333239574576),(1303,1013431426891849928),(1304,1058469622188753101),(1305,7084252354570109820987),(1306,1058448728581857422),(1307,34156139364739694954143776),(1308,16980344949),(1309,121510599155912),(1310,61149599567608196705190763348494131248),(1311,1139544862318485724),(1312,12885368887),(1313,1859767),(1314,594278926635913260167079264398),(1315,1139531116342493384),(1316,936862535503896711),(1317,968388282987135177),(1318,120410617782426),(1319,8855301946026721869968),(1320,2292167329575966641278903319388174),(1321,1085497268005109960),(1322,123709622509772),(1323,8892393616749014556841),(1324,995414828620832910),(1325,106115221422129),(1326,7084351449708924215325),(1327,931007080798546801604474830904),(1328,13872528072909081206840),(1329,8855306449626147848336),(1330,17833685210871661313736710),(1331,101717040857265),(1332,106115087368352),(1333,132506252378321),(1334,123709421101216),(1335,123709823721632),(1336,139104060383445),(1337,71031291808897980798419078),(1338,1058466322915647686),(1339,139104597319899),(1340,1013430876196315281),(1341,563013181648863288),(1342,4722803383716721393696),(1343,123709354016928),(1344,1053937981860438171),(1345,563003285842837578),(1346,10330573020586693541905),(1347,1859799),(1348,8634067138824709456076),(1349,11806479192865420607517),(1350,8043622687135694553234),(1351,8855450584058294812829),(1352,1135037413930541228),(1353,1085497268072095913),(1354,13356005721448725102666),(1355,132502963167313),(1356,132505110650929),(1357,113650834045464181847105568),(1358,9298244509318241820880),(1359,134702725243050),(1360,12765709902292852490266),(1361,7674777888649368625296),(1362,114363102093451),(1363,1139539913509396685),(1364,1139539913509298381),(1365,1585320400450560032),(1366,1035925232752582790),(1367,38690238350587407785787421),(1368,8670987639222433071242),(1369,116011027546259),(1370,76171182131347190535807180),(1371,4722789853673566847002),(1372,4722789852024635015190),(1373,576512435188850738),(1374,13577744960948678787176),(1375,53332488683585),(1376,114363102478471),(1377,316950433158348392288486096975),(1378,38689094508318756245340177),(1379,4612194984016132948048),(1380,1085491219147604103),(1381,123709823778905),(1382,130307229155533),(1383,1612350795918622790),(1384,1540284404713799735),(1385,8671005660219488985293),(1386,71032878418060948539039944),(1387,4722803383716721328160),(1388,986403780672577675),(1389,8707921672962785788108),(1390,1139544312227045589),(1391,1085473625149415592),(1392,8670983144970466771151),(1393,1139544861982859464),(1394,4612194984015461744688),(1395,8486488679886492393677),(1396,9335137995265295384776),(1397,284757342233196325944452268058),(1398,70730683825120790760251596),(1399,8634058125577939419334),(1400,9298244509318241714380),(1401,1842040971433844776),(1402,423374102792110112),(1403,8302025742749024231624),(1404,114363101405199),(1405,1085491220019650705),(1406,123708816728209),(1407,1445725856110149688),(1408,34155954829744963448070176),(1409,990912328639324365),(1410,12953321521),(1411,6715191355263989284896),(1412,69521130771167260804972683),(1413,4746653365566915466453483746058440),(1414,139102919499930),(1415,9298240006267967611082),(1416,1013430326641827997),(1417,12952477745),(1418,792729753094414482),(1419,76473450479738995181469900),(1420,936862535503724682),(1421,1058466873409667279),(1422,1666430276203339874),(1423,111225787599529900205940815),(1424,120960977616971),(1425,120960976576587),(1426,132506990542953),(1427,1062978719844114637),(1428,132503232192657),(1429,14020088509202183315548),(1430,1085497266998477000),(1431,132504104468625),(1432,132506990485703),(1433,132506990485680),(1434,1085495067505336465),(1435,12322848430735546228806),(1436,130305953980587),(1437,6937420966373282454330931436748870),(1438,106114617417873),(1439,1630361895557636173),(1440,436900847075991612),(1441,1058466873409495179),(1442,11585257889863274291250),(1443,120409074057373),(1444,1139543212648243401),(1445,1085497267132694729),(1446,102816082534539),(1447,129205166907531),(1448,15200693613226860347424),(1449,8929215044004330766538),(1450,1085491220020101280),(1451,76171219020326789786992841),(1452,11806479219254303875113),(1453,133603213615274),(1454,14161502355),(1455,940931148534653155024958922812),(1456,1085491220020125856),(1457,9298244509318174744777),(1458,9335137998014946812064),(1459,139104395952333),(1460,599233709292125307270466224332),(1461,626470808782878213465190285513),(1462,9335043363590107758648),(1463,9335137998013805895825),(1464,1139544862318362829),(1465,1085496717980852429),(1466,8892389116998885998797),(1467,96718788498638895130804256),(1468,1094495670428213395),(1469,11806479192865622065184),(1470,16980344941),(1471,139103993299117),(1472,18438258805648117498970122),(1473,4722888963654916227154),(1474,9335137998015416770772),(1475,911162558709718157055353823241),(1476,132502963200081),(1477,13577943183108252508263),(1478,130306826453197),(1479,986402131404865678),(1480,13208958759842963308582),(1481,623994928667413969166757707983),(1482,599234011523580212577161568458),(1483,8486479672687237652682),(1484,1058466323519676623),(1485,8929237562002467578061),(1486,113809252556943),(1487,139104597401773),(1488,1103511116020621519),(1489,8929215044004330725581),(1490,986399382491603083),(1491,1139539913442230472),(1492,114363102224523),(1493,1058470171206344843),(1494,1040445877025063113),(1495,1139540462862491827),(1496,1842034374364004401),(1497,1612345298024587305),(1498,113643749932732747138621479),(1499,93696068076206599713513494),(1500,61149599567608199878102809867583234096),(1501,1058460275534078091),(1502,1094495119531794579),(1503,9298244509318241714379),(1504,1085485721589465289),(1505,1139543212648243404),(1506,70730204196260227071967433),(1507,1094477525197996179),(1508,139104530170069),(1509,1666430276136091730),(1510,916151800327122249307646722098),(1511,1040445326933483655),(1512,100067437764751),(1513,130306356682952),(1514,9335142504363957059756),(1515,316946805790553200695861248032),(1516,842273747645841542),(1517,936862535436583047),(1518,12618090910408166268950),(1519,12987016787981905813536),(1520,13577380161131853250608),(1521,4612203980767409692704),(1522,1094477524124123270),(1523,329429557023886424276479991291152797139087),(1524,9298212923639857995875),(1525,9335137988668561154249),(1526,139104530170037),(1527,139104530301109),(1528,8892195431974849224860),(1529,1950089428668301334),(1530,8892375600151817486536),(1531,9335142492817742848157),(1532,9335137992516986142927),(1533,134703127896224),(1534,1139544862251368625),(1535,12953518129),(1536,4612213001713512677416),(1537,104575551798932480008347677),(1538,930998616472873835771103871072),(1539,102816082509963),(1540,1058448728716075162),(1541,68725987041312),(1542,114852675792881974466011165),(1543,1094477525802123432),(1544,1441220604597805088),(1545,1747432393037717551),(1546,123709890822301),(1547,1013428677374443677),(1548,1819489987075645487),(1549,139104060448981),(1550,120409073991837),(1551,1085473624813813926),(1552,316941969865886788397945847837),(1553,1049465718582927530),(1554,792729752825897095),(1555,1085463728873414798),(1556,129205167055002),(1557,72846451542859436610936974),(1558,8892380109248801398926),(1559,932356186829086859),(1560,8486322025257252274310),(1561,896312544523829383),(1562,73148683047312037668110543),(1563,120960977551507),(1564,1085463728604979342),(1565,120411087610010),(1566,73753109108664451860971698),(1567,8302025744398694383776),(1568,134704738779336),(1569,71032730812578761746538634),(1570,133603213394067),(1571,932341891634348177),(1572,109413622153383),(1573,990879889489027212),(1574,139102986313901),(1575,1049465169229701263),(1576,1040428282691272873),(1577,12550750355),(1578,1040448076048335047),(1579,1085497266528592047),(1580,1139531116342476954),(1581,85770296107069),(1582,623994626214575613678271955147),(1583,13651113095330338922551),(1584,1085481323207401670),(1585,1103514961828012178),(1586,2596428236058895349062786290679850),(1587,76170370064718250629636177),(1588,1950085030084952078),(1589,896344759033901351275193958474),(1590,235228254575074050580727201814),(1591,98416425255046),(1592,14056995508698240311352),(1593,38688024552122086167150614),(1594,67707557569739948162424879),(1595,32644945066125572801159182),(1596,32644945066119525420056590),(1597,1612398074918617126),(1598,1058470171944542378),(1599,13651113095330943262802),(1600,8855274904080005603375),(1601,111829918476942290041921591),(1602,129206173147179),(1603,1878064824006098994),(1604,4722789847626051567654),(1605,11437499272096421175334),(1606,11806425149669825175584),(1607,132504104665261),(1608,599229175598864247485581377675),(1609,1089992620221554834),(1610,8486511180284925698087),(1611,9335146996416699236506),(1612,9298244509316563935374),(1613,8302030247448095752349),(1614,1135026960717471834),(1615,9335092956520846581959),(1616,1049465171377447046),(1617,7674777890848593273003),(1618,1035947225669755014),(1619,129207784546474),(1620,79170139185167),(1621,113259361722383),(1622,12322888959833724805134),(1623,4665484109443757495728421985124487),(1624,111225898279992691517685777),(1625,76170370280882236046180384),(1626,871548477895258300936769241117),(1627,1085496717980688557),(1628,13577366650333306880080),(1629,623989789920938291659305222299),(1630,11807051219843796107296),(1631,17531121683048928624328710),(1632,16980475997),(1633,16979435613),(1634,102816149790890),(1635,139104463184045),(1636,139104463192244),(1637,842272098110234792),(1638,105563586043937),(1639,120410080764051),(1640,71335294263840300300902575),(1641,111230030877649032968880176),(1642,8486466157489234174016),(1643,8670951612624236003466),(1644,101716571013289),(1645,792729753027223687),(1646,6862977020473640075402),(1647,9335137995264020111535),(1648,1139539913509036205),(1649,102816753819818),(1650,1135026963334570077),(1651,1085495068646342832),(1652,9335137971074227364009),(1653,224308023312483),(1654,4612212995665527406632),(1655,12322906976431257542726),(1656,8929066406522781909138),(1657,8929278042715557077101),(1658,1139544862251368620),(1659,76473561182699992212930731),(1660,76473413397078220452782240),(1661,1058470170803527855),(1662,73753441168072177142382770),(1663,1053969871657287846),(1664,842274846889312426),(1665,1135028616763613340),(1666,1753177),(1667,128651249983597),(1668,1139542662825058485),(1669,623994626140594960057253593254),(1670,96217066512527),(1671,96768768532615),(1672,1085466478122492072),(1673,132503232192687),(1674,139104060317896),(1675,12281716825),(1676,121510599188622),(1677,8633913992795529773222),(1678,1139531664957284528),(1679,1657386792527913008),(1680,13577312604388663500847),(1681,139104396075228),(1682,12214345785),(1683,914332989407846546),(1684,1085491220020134100),(1685,139104597450987),(1686,1085482423054246044),(1687,2810159),(1688,119853948723275),(1689,130304208887976),(1690,11585037196439035723823),(1691,8892393606851329269916),(1692,990912328639144093),(1693,131957033476264),(1694,13355929156955920621615),(1695,138553095626845),(1696,10469777441),(1697,16913268865),(1698,436900845263970352),(1699,1499222),(1700,131957033410728),(1701,15034138713),(1702,14020088509200706527261),(1703,53172892745863732436271350877472096288),(1704,106115221545133),(1705,96768768655499),(1706,76472675432724834878128272),(1707,132504104632497),(1708,1085491219280551951),(1709,1892466),(1710,128104850071694),(1711,8634058125027780444298),(1712,102816485163155),(1713,123154966519841),(1714,1013428127618662560),(1715,68009899714159784504950952),(1716,1139543211641471157),(1717,123158188392481),(1718,139104395649197),(1719,1080994218401956011),(1720,15235178663),(1721,106115087335597),(1722,128657693171867),(1723,102265051635847),(1724,37783211921949165929889821),(1725,73148867559737086607818826),(1726,120406858768467),(1727,13208386729564038815782),(1728,34156176276252687316975656),(1729,106115154485424),(1730,76169927396920719559073873),(1731,11142887365099632590862),(1732,8744810635517526139046),(1733,130305752514731),(1734,139104060448968),(1735,10470162465),(1736,4908873000203619694412502588375114),(1737,70729023460506727251017897),(1738,4746653365566915461945481910894726),(1739,69521130766643865874161798),(1740,4169428079802851909664),(1741,106113677393936),(1742,869283246352506959),(1743,1080987070233444441),(1744,8855450582408893153424),(1745,9335043355344374530096),(1746,12885696545),(1747,1860048775424000070),(1748,8265069165717538734161),(1749,932341339932188806),(1750,113811198722191),(1751,1139531116342124698),(1752,9335151503315196977336),(1753,9298240006267967209642),(1754,1089997561312190569),(1755,1053968764226060393),(1756,11142698173774585741350),(1757,8671005660219421343883),(1758,986402128183541899),(1759,846824135148410040494594981976),(1760,1135040161366581334),(1761,109412029908202684592807978),(1762,1035945026109628550),(1763,76171182131347190535807123),(1764,8265073686362818052239),(1765,129205167063215),(1766,981870491076845706),(1767,1008927823371657360),(1768,130302598029450),(1769,927826745054322822),(1770,8707921672962181816463),(1771,72846488553454369823391887),(1772,106390084321065885076029457),(1773,1053945129088696492),(1774,1053945129424298158),(1775,139104060448987),(1776,1139543212648308955),(1777,132504104657065),(1778,1013431426757615773),(1779,8671005660219421368459),(1780,842273747646120104),(1781,1135040163111411824),(1782,16913416309),(1783,981896331747737756),(1784,13208386732862775025734),(1785,69521536640073127620591777),(1786,13872528067961144795192),(1787,936862533154881671),(1788,990912328102273181),(1789,16912932981),(1790,1058466323049701515),(1791,8670811983992216232071),(1792,2596433184796258281169245700333590),(1793,279803768429039432424491483185),(1794,1540294300586926102),(1795,1139543211574362293),(1796,6789226075724599910535),(1797,9335142504363957059761),(1798,9298240006267967250602),(1799,131951059410991),(1800,120410617364555),(1801,1035928528199884894),(1802,1085495068646301872),(1803,8080516174183870578843),(1804,76472638732920062094139546),(1805,11437499272096421175318),(1806,8486430115490425069607),(1807,8486484121854260568154),(1808,1139543212782157992),(1809,436900847076114464),(1810,842273745968119942),(1811,436900846807679008),(1812,4746653355894328173782950527434919),(1813,85768014356507),(1814,14631419999),(1815,1630433370859986986),(1816,1085495067438088337),(1817,233104854622302),(1818,106114684551225),(1819,1360181098931675174),(1820,96718788444595699669393440),(1821,11437247068317056942099),(1822,12765583798204147130397),(1823,1062225701984066208323351543830),(1824,8855301948225745158288),(1825,106114617442449),(1826,8560329705973257461895),(1827,792729753027199111),(1828,1824026575072108616),(1829,747805852612901954708832616486),(1830,1837537373954220104),(1831,1058470171944280203),(1832,71032878391039350438740102),(1833,842259452384067718),(1834,34457559077345613054541851),(1835,7708226811946787223634977770381360),(1837,1094495670428459155),(1838,1040445877024596103),(1839,963866537256673375),(1840,1914089222441812010),(1841,1139542662824951925),(1842,1058466873409659027),(1843,824255500577259655),(1844,111829881547431942942285874),(1845,1058466322915647623),(1846,1085487920612253835),(1847,8892389113150192607367),(1848,1085496716705767594),(1849,129206979223647),(1850,1013428677307007121),(1851,1013428674152865937),(1852,544755279328478220417351524496),(1853,8486515704233438339277),(1854,101716839465128),(1855,1085473625216540847),(1856,9335137998015349260457),(1857,1013430876934668495),(1858,824256598410469415),(1859,1396207697464320050),(1860,139103053725791),(1861,139102986379445),(1862,1693417239149862968),(1863,38689205319406831364472861),(1864,1085489020795486384),(1865,1085495067438227601),(1866,1396146124410445865),(1867,13872419971122982297655),(1868,170427993604118),(1869,3911169165217732329512),(1870,1842036576742637608),(1871,1139543212648169648),(1872,139104060448925),(1873,1013430876330533009),(1874,1139534415280013472),(1875,986374640459923590),(1876,129206173704365),(1877,139104060121269),(1878,76473487400253688703828142),(1879,139104396083376),(1880,72846414743955678869184710),(1881,16980541533),(1882,4169387534761486311456),(1883,38689869460746878073782314),(1884,1085495617529675945),(1885,1103514962096447634),(1887,1135040157474267164),(1888,13651153627726515724338),(1889,842269349196734606),(1890,1085468127255675049),(1891,6493907013966452818001),(1892,932341891634348167),(1893,96768164479022),(1894,3288653839),(1895,108202661326189092844003375),(1896,932341341542989959),(1897,824254950418817166),(1898,13651730088478953324594),(1899,599233708074473546525510582444),(1900,981870491076804751),(1901,25390246441301327309316143),(1902,38689205319406831163146266),(1903,119857237680263),(1904,134702188298408),(1906,4169387534761150767136),(1907,133603213615258),(1908,927841584031473721),(1909,139104060399773),(1910,111829881506892948957519927),(1911,1824007880823758854),(1912,936862535504150543),(1913,37783212016547851070570576),(1914,98967926169768),(1915,108203104088588605979025455),(1916,842273747377537158),(1917,15975961310911032246286),(1919,1080963428250927248),(1920,1085484072322023622),(1921,1058466322579603590),(1922,1080969471202172961),(1923,986391133134340230),(1924,9335137998015349399721),(1925,38690238436166247341867100),(1926,38689795628729638756933664),(1927,12987084341976450695200),(1928,4888630229769055693131983080284294),(1929,76171255940778802958499896),(1930,8486466158036507517062),(1931,869295894964707473),(1932,9664471073),(1933,1080949679992872993),(1934,8043721780623295242378),(1935,869295894763380881),(1936,71032730817082911062605962),(1937,12766200854575686836250),(1938,132504104444049),(1939,76473450479738993033724076),(1940,76473487400253686019449006),(1942,1053939631262097546),(1943,7342742365850772844723108072390698),(1944,1058470170803527819),(1945,76171219020334484220641449),(1946,9298244509318174482601),(1947,106115154485408),(1948,8634085101539662078048),(1949,1085481321395208337),(1951,8966131050149685371087),(1952,1058466322848104590),(1954,1089990421198299282),(1955,8301967184405774606478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2542921,get4 s2542921 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2542921 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205c707849f1b45 0x208400d895d1d46 0x26526d1ce89101a 0x1c666d188170e32) (w 0x79c13887b311a5 0x160441189a31bf6 0x1c6441285bf102e 0x208440f8657101a)) (q (w 0x3a145c841e7903a 0x1eb43b780c713ee 0x195c411879f09a6 0x1c661548d8884e3) (w 0x1a142f18d510452 0x25745cd82710222 0x160440f89950036 0x20744d18e891042))) (q (q (w 0x4c43db476f8cae 0x4243da87f30e3e 0x1a2c164827113ee 0x20842c0881f1022) (w 0x20744d189951d12 0x79c3b788130cae 0x30604880090182 0x9bc1778d6f08e9)) (q (w 0x6c4ae8b9b0222 0x30440b41e7932a 0x244004865703ce 0x268c6fd84788183) (w 0x1d620f3c5811046 0x26e4460878f0f76 0x26ec54a84a50efa 0x154c2df85810d16)))) (q (q (q (w 0x1eec19e8da684e3 0x136c4a48b2b07c2 0x11d62a9801b186e 0x370423a838504e1) (w 0x30441281e710fe 0x265432b895d103e 0x2440048821103a 0x2e4c7448c368183)) (q (w 0x24400480c10732 0x25744ca86570aba 0x265c29786828183 0x1c4ca895d1d12) (w 0x1c0898c9083cf 0x11e63ce881e88eb 0x136426a84f708a1 0xe6c78a87598036))) (q (q (w 0x30432b8995000e 0x1782060c95d0122 0x13ec34285e302aa 0xd41c145e18036) (w 0x268c54a476f8b2e 0x16fc2f9878f1372 0x10b463f477d8d16 0x1e3c26787c90f3b)) (q (w 0x18dc3be85f3070a 0x207c2df868b0b02 0xb244e8477d9046 0x30632e80c08f3f) (w 0x1ecc5cb89b31579 0x124c4dd88d3070a 0x27462c085bf0d16 0x17ca3b2c76511bd))))) (q (q (q (q (w 0x237e34585a511ee 0x1a2c2df89f118fd 0x5544db8a7691ef 0x27c461a85e293e3) (w 0x6c5cd84fb0d0a 0xce41dc8b52957b 0x30d63458d4e9723 0xe6c55286570eb1)) (q (w 0x6c20880910012 0x3c423acc9950182 0x2ba42cc8c3b0336 0x264c04b8e311362) (w 0x2ec0944c3b87ce 0x337c0a481091b5e 0xf9c61d8e5f00c2 0x153432b89f1194a))) (q (q (w 0x2b9c04884fb13ce 0x2654060801b0822 0x3172084c759000e 0x10445738df31ce6) (w 0x1e7a61dc9950036 0x136c0968823141e 0x2d5a62ec01b09fa 0x15345cb8a2f1ce6)) (q (w 0x6c2088ae71256 0x1d2462e4a2f932a 0x204c69b87ef03ba 0x2046308147012e) (w 0x2bc464c8ca10b26 0x13dc19d84fd104a 0x2b9c5178c3b13ce 0x2d5e4ca801b0822)))) (q (q (q (w 0x204650809719cd 0x195c5ab8e5114ea 0x1d6400384110122 0x28bc61d89e709ee) (w 0x6c4ca80c10212 0x260c38c8d368eb3 0x279c27e8849046e 0x26540848a2f1876)) (q (w 0x5243ac801b0182 0xcec27e8c991cbe 0x28bc61d89e709ee 0x1d642088ae70212) (w 0x1c66060801b132a 0x16ec65081f919cd 0x1c647398e5114ea 0x279c27b87591486))) (q (q (w 0x2440848a2f1876 0x2654060801b0822 0x12bc2588ae88123 0xf0c3d440c18822) (w 0x426758834b14a6 0x2efa048c65d0121 0x2e5c1cc878d06fa 0x1d660de82488e33)) (q (w 0x24632e809112b9 0x204c4088be31045 0x196c0484849828a 0xe6c55284d48123) (w 0x2f8e225893e96af 0x3176544839f099d 0x324652a83bf0d09 0x204a652c091101d)))))) (q (q (q (q (q (w 0x1e342674cdf828e 0x1eac3e48c7f085a 0x2d9c41286370cd6 0x295425884930d16) (w 0x257400d8547057a 0x2074411881f194a 0x353e0de880c9a6f 0x1782581cb031511)) (q (w 0x178600d8685159a 0x258a6a8c2bd1949 0x2c844dd4963844a 0x34dc24984891042) (w 0x2074411801b0a8e 0x26ee40f895d0cb2 0x1df42218a6b1041 0x6c4dd83eb1606))) (q (q (w 0x1df64ae8659103a 0x295434284891719 0x29ac2f049bb8036 0x26ec2a38b030886) (w 0x257400d877d104a 0x29542448a308bc3 0x2405e84908efb 0x204a4ddc95d06c2)) (q (w 0xb546bb81451406 0x3dc096801b0d16 0x1c0449983d09407 0x27bc652829f102a) (w 0x24621e8cd51067a 0x82c3f9830d09e6 0x7cc33b86750cd2 0x257c4aa89750f56)))) (q (q (q (w 0x34c15187010dfa 0x35640b083d10922 0x17fc2d88e17101a 0x32944ae868b0b7a) (w 0x1f5c1c28d5107d6 0x6c53584550846 0x23c02c87f287a3 0x15fc2c480d504ae)) (q (w 0x19a4151829f01da 0x230449d86c50cd6 0x5844d386e90dda 0x6840de880d1ab2) (w 0x204469c83d10b6a 0x1f5c4dd800b1406 0x3294345841d0846 0x35440968547103a))) (q (q (w 0x133c26986370a96 0x16600d8a3118ba 0x5843eb81471b71 0x20440de880d0432) (w 0x16f42da81a111f2 0x1aec4d985f30bf2 0x19a43da87b30dde 0x3dc02c88210b02)) (q (w 0x2074652868b09a6 0x152c6a8854707d6 0x16d202cc6370036 0x864408808f9a9e) (w 0x17cc2fc825f0b7a 0x1ecc3e489b3142e 0x1f5c2c086690f56 0x110c53584191042))))) (q (q (q (q (w 0x1a2c31b8059085a 0xfac40e8ca512ba 0x16600d8d510a8e 0x19a2076cb7d0be5) (w 0xf463c988c11472 0x160407685898d16 0x20743458d231042 0x20946a8854707d6)) (q (w 0x196400d877d00b2 0x17844ae8a871046 0xf461e885f280b3 0x28822f0c39314a9) (w 0x1bb6048880f057a 0x1df615c816118d9 0xf8247cc5e10035 0x16447c84cf090e))) (q (q (w 0x35da243c01b0a8e 0x2126096801b1092 0x282c0a784390a51 0x9dc50b8e9504fa) (w 0x6840e782e704a6 0x14ac34586770b52 0x14a631b80910036 0x2844173859f1639)) (q (w 0x1824103832703e2 0x1f244ba85290b7a 0x1eb437787051372 0x18dc33387b50f56) (w 0x52440688230d16 0x39742bf806500fe 0xf1c61d8af1137e 0x207c4128493194a)))) (q (q (q (w 0x2472294c0090016 0x15f4707857f057a 0xd6c03f8023101a 0x329434589bf1cba) (w 0x207c41085bf0abe 0x207423c8d908b3f 0x34e429488210b3e 0x124c25c80091092)) (q (w 0x121c40f88251736 0x1644cb801b0a9a 0x14a6267838509a6 0x205c40886ed1045) (w 0x167c49f85288b3f 0x1142294c487104a 0x167c294845d16ba 0x2e52294c487104a))) (q (q (w 0x20da376c0591ce6 0x8c2be858f0b22 0x24432f89bf06b6 0x14a455e89f10abe) (w 0x164243801b0dda 0xaf451c8476906f 0x205c408882304be 0x329441b8009127e)) (q (w 0x121c376852916ae 0x15f432f483780b2 0xdcc4d883e717a2 0x20dc22e84b506fa) (w 0x1bb42af8529157a 0x151c02c84870122 0x295400d44878036 0x210438d883c8a53))))))) (q (q (q (q (q (q (w 0x1af442746ed8122 0x20ac3768a410efa 0x38c0138a1b101a 0x6c08a81451026) (w 0x2f4069812d0122 0x1c44138883c8d7b 0x210441f88451086 0x154c46f42718122)) (q (w 0x160440f86ed8b7e 0x10441f58821103a 0x81c63247118036 0x203410282030342) (w 0x1fc42a985810d6e 0x1c44451889d114e 0x104c20883eb0d16 0x68450947118036))) (q (q (w 0x20342f982050f1e 0x228445486b70b7e 0x229444d87e31b6a 0x38c01382710e22) (w 0x10441f580910d16 0x2f4069801b0826 0xe141ed83d90922 0x14a423784d3099e)) (q (w 0x6c2438659080a 0x110c205402780b2 0x6c243802701c7 0x38c477402780b2) (w 0x6c02c8487004e 0x1c9c6b985e2804f 0x34e4294c1490d0a 0x104c1f580910d7a)))) (q (q (q (w 0x2b844cb86590a96 0x12441ed84050822 0x134c64884cf07b2 0x121c013840b0886) (w 0x2902013c0590036 0x230433582af065a 0x203235bc68b0f26 0x17cc707857f1c8a)) (q (w 0x20842df868b145a 0x124c65286b70d7b 0x11e44e8887e8d6f 0x24fc00486b7103a) (w 0x265c26783d90b3e 0x104c1f5854508ba 0x121c20584111042 0x37b441280590036))) (q (q (w 0x1516013881f0abe 0x9dc54f828d08d9 0x26e42d481a105ce 0xf6400486bd0f1e) (w 0x265c267893f070a 0x102c20983eb0122 0x208440f85bf0abe 0x16400d84870822)) (q (w 0xf6423a80088d6f 0xe6c23a471186b6 0xb9c0a9827688eb 0x7c42be81a11a92) (w 0x203403280231c1e 0x104c0488bcf07d2 0x23fa38dc01b0822 0x26e438d8385099a))))) (q (q (q (q (w 0x1af43cd878f0dde 0x1adc22387110012 0x157c205841307d6 0x1044410881f0b7e) (w 0x9c23a801b090e 0x2c8c47b444780b2 0x11e42c0887f0dda 0x121c208882107d6)) (q (w 0x37b441280590036 0x167a23ac027103e 0x11d440e8545088e 0x17da223c027104a) (w 0x1bbc4d981f1190a 0x11d634587a50f46 0x383c23a86191045 0x27ac032807f101a))) (q (q (w 0x167c5a187110012 0x1044410841307d6 0x39cc61b801b090e 0x164477842d004e) (w 0x111c5c9855d0aa2 0x6c24384111bda 0x111e013882500b2 0x51440980db12c5)) (q (w 0x11da23ac12d0036 0x2dc2368635057a 0x208c12f8475022a 0x208465288171022) (w 0x252c20987d70816 0x111c2438411157a 0x134c02c801b004e 0x11d45fb852888eb)))) (q (q (q (w 0x252c20984050122 0x111c01381e7157a 0x16400d84870822 0x121c205868308c2) (w 0x9e02c801b088e 0x9c0f3cba10d05 0x111c02c84870816 0x5845c040278036)) (q (w 0x15bc33b85a5008a 0x2ecc2d3825f04ae 0x154c02d833d0b7a 0x196440e8eb114a6) (w 0x1db44dc87c912ea 0xaf433587ab0f5a 0x1a2c4f384930962 0x329471689950036))) (q (q (w 0x9c40f88230c6e 0x38b43b28d7a80b3 0x20742a988210c6e 0x16432c8acb1046) (w 0x9c40f89950036 0x15ac5da805a80b3 0x1e4c3b687c91182 0x16042a985f30f1e)) (q (w 0x208432c85bf103a 0x207c02c83eb0822 0x38b44ca801b0d16 0x9c4118637194a) (w 0x111e1ca8a5480b3 0x253452985d514a9 0x11d64f384b1088e 0x6c223848b07c1)))))) (q (q (q (q (q (w 0x6c2a38e2d132a 0x11de013882500b2 0x11e601386591329 0x564243cc8b1021) (w 0xf6c2da81bd0406 0x81c707880d0b66 0x26cc2f985f90b7a 0x19a43da87b30e0a)) (q (w 0x1574652868b1aa2 0x104c23c881d0b02 0x209431b805907d6 0x11dc20888211046) (w 0x1660138e2d0036 0x1b3a23bc0c10035 0x8bc397815704fa 0xd9c40983490452))) (q (q (w 0x7fc10385f9064a 0x16942d585c30342 0xcf440683e1070a 0x2ecc0ac816102c6) (w 0x26e44d9856b159e 0x1eac3d9871f0eda 0x208450e85810f6a 0x196440e855308ee)) (q (w 0x1534249812d1aa2 0x265449e868b0a8e 0x329471683c71046 0x9c40f801b00b2) (w 0x1ecc4d980ec8693 0x1a2c34186350cd2 0x160402c8d5107d6 0x20844ca8659103a)))) (q (q (q (w 0x38b400d83490822 0x12c45d340ed804e 0xd2600d8547095e 0x1a2c2d985bd07a1) (w 0x16042ae8d5107d6 0x10444108479103a 0x265402c80ed0692 0xd9e0138e2d0036)) (q (w 0x19fc2de85890be5 0x11e440e85810d16 0x6c20888211aa2 0x164076834907d6) (w 0xf4601389951c5a 0x81c23bca351019 0xa8c2fc881102c2 0x34c38289b31c36))) (q (q (w 0x19a424887b50f66 0xf641e8863508c2 0x20742c0836707b6 0x208c3458d5108f2) (w 0x208420583eb194a 0x3b41a48c910822 0x38b400d8059132a 0x16632a8027804e)) (q (w 0x6c7078a3719bd 0x3b64108d51025a 0x25745ab8c371631 0xd9e06d88168693) (w 0x7fc0ac83d18546 0x1c144dc85a90342 0x3b43da87ab101a 0x16fc48f8a1d040e))))) (q (q (q (q (w 0x1c646a883851042 0x194c2a68349103a 0x32944ae80270036 0x124c02c8825103e) (w 0x207415e89bc87b7 0xfac20888210ca6 0x9c00d849307b6 0x209440f8ca512ba)) (q (w 0xa3406843db80b2 0x5142368c3d016e 0x231c33488130c6a 0x1e6c3c9871f1182) (w 0x194c40e85810be6 0x35443eb844509a6 0xfac209840b025a 0x24434585470a96))) (q (q (w 0x279c41085bf004e 0x209400d895d07b6 0xb9a05bc059103e 0x204c4088243181e) (w 0x20340e3895718ee 0x81c096881f194a 0x2de400440d18fae 0x34411b807f0292)) (q (w 0x313404b85bd00ca 0xdcc4d8860311ea 0x15346a88ae906fa 0xd241c2881d16ae) (w 0x9c02c895d0ca6 0x34600d80b70a8e 0x20846528e0f14a1 0x1a2c5c3891c87b7)))) (q (q (q (w 0x3cc12a80cd1b02 0x1fcc54282a101ea 0x396c40b881101b6 0xf6c406807f0012) (w 0x1f5c4638813028a 0x32944ae80270036 0x1b2c38f8065025a 0x1ecc4d987b50e0a)) (q (w 0x20842c08d51143a 0x204c580880c819b 0x23d4066814700f6 0x3441b283731042) (w 0x207473d8bc90676 0x4b46a8865316ae 0x9c2a3854d0926 0x207c4ae801b016e))) (q (q (w 0x1b3420540cd80b2 0x2dc02c895d019a 0xd2205bc0270036 0x257473988ef1e7e) (w 0x9c00d80b700b2 0x16432a899480b3 0x51c6554027804e 0x2de0f9881300b3)) (q (w 0x81c11b83251025 0x5842de880d0c12 0x1db44ba856b0cea 0x1ed43d587ad0e3e) (w 0x1a2c54e857f0cd2 0x2094652802709b6 0x20846388b2a819b 0x196440e8553019a)))))))) (q (q (q (q (q (q (q (w 0x209426d868b0c6e 0x153c096881f09f6 0x6c01384f914aa 0x204a066cd511046) (w 0x2da068c675117a 0x1f1438f86ef064a 0x180c10385bd0cea 0x136c00d868b0c16)) (q (w 0x2fca05bc12d004e 0x19a424887b501a6 0x58405b857f06ea 0x6c2a78ca50d16) (w 0x8dc2de80d08693 0x1a2c3058603040e 0x94c478881081a3 0x34c38282a11c36))) (q (q (w 0xdd433484910f6a 0xd2440680d10afe 0x329401384db0d16 0x18dc00d854f025a) (w 0x2dc068880c8693 0x186433485630afe 0x1eec3e087c91182 0x131c2d985bd0cea)) (q (w 0x136c3458349085a 0x153c09684f70676 0x209431b84f914aa 0x2de013801b09f6) (w 0x5840fa80591b71 0x1fca02ccca50036 0x20340de88110602 0x16f42da81a100b2)))) (q (q (q (w 0x1bbc4ba86790cea 0x160433487b50f5a 0x196440e80b71042 0x136c3458637150e) (w 0x13ec412882309fa 0x29542a78d51019a 0x16600d802709f2 0x2de0a389830101)) (q (w 0xf82066c2c91025 0xd2602c848b11f2 0x2dc4e083270fdd 0x9c00d84fb0122) (w 0x20b40b08964816f 0x3afc31b8a5d1136 0x215a1edc8130f3e 0xf6c454880b1396))) (q (q (w 0x18243f781dd05d6 0x204c0a4807b012e 0x13f427d84db016e 0x329400d8027025a) (w 0x164c26586590a9e 0x34c27d8a75177e 0x12441f3802118de 0xe6c1a4834b098e)) (q (w 0x13dc27c833b1782 0x2de02c801b004e 0x11b611781990655 0x11b41c1819b0655) (w 0x51c040876f045e 0x20ba236c01b0a9e 0x22a4451889d138a 0x71c17583db10ae))))) (q (q (q (q (w 0x2541c1859702a2 0x13f4236814900f6 0x13ec19d854f025a 0x6c27b84f909b6) (w 0x34c03280270996 0xe6c1f3802118de 0x12441c2827107c2 0xcec1a583e1098e)) (q (w 0x13ec5438ab509ee 0xd2402c8659016e 0x1954013801b09f2 0x17e4582881280b3) (w 0x1ecc38f89b3118e 0x363c15e86690f6a 0x196440e86370b02 0x29ac20c88210fae))) (q (q (w 0x1a2c4118ca5104a 0xfac27e84f709f6 0x9c00d80590a86 0x13f43f940598caa) (w 0x3a1a04ac0270036 0x15fc177857d04a6 0x6846a886690b3e 0x1c144dc88c10b52)) (q (w 0x19d43e287bb0f82 0xe1426588210b7e 0xf842af881f16c6 0x197c6f6834d14ea) (w 0x329426d80910d16 0x25744a484fb104a 0x9c27b84f90676 0x20205bc0590036)))) (q (q (q (w 0x31ec1f0427183f2 0x2a5430d83850532 0x1eec3b689b90f92 0x16fc2a9868b0cea) (w 0xd260ff880c8533 0xf6e12983670541 0x1e3c2a780ed1a3d 0x20340b0856d0eda)) (q (w 0xcf41a78009118a 0xcec4ae8949194a 0x6c01384f709f2 0x164410881d016e) (w 0x30345de881081db 0x209426d868b01da 0x254013801b09f6 0xb4c508446d816e))) (q (q (w 0x204c489826b00fe 0x2044185863305d6 0x19d4606867b0c6a 0x209426d80910d16) (w 0x2dc329855b012a 0x132c26385931932 0x2a741ba895b0736 0x13e419d894909f6)) (q (w 0x257400d802709ee 0xf6c319409180b2 0x1c1446086690c6a 0x329434587c50f82) (w 0xf6e02c8d51016e 0x204c174826b15bd 0x2094180830b1022 0x254013801b09f6)))))) (q (q (q (q (q (w 0x6ac4084479816e 0x203413588b1095f 0x8f411b836702ae 0x19440f881d194a) (w 0x18d431982531932 0x16f430484790cf2 0x136c2c984cb0122 0x1a2c2bf83db104a)) (q (w 0x2a741ba895b098e 0x13e419d894909f6 0x1644ae801b09ee 0x2dc329855b004e) (w 0x2413681568a53 0x255c406807f045a 0x18d431985291026 0x25c3eb84790cf2))) (q (q (w 0xf6c04885bd0c12 0x256c26384cb0736 0x15fc1ba859300ca 0x28bc54e8c99025a) (w 0x209465284db0d16 0xcec4ae894909f6 0x6c01384f709f2 0x156c02c881d1aa2)) (q (w 0x2042048c0b70ca6 0x11b460684cb188a 0xdcc076844d07b6 0x13e419d84db0d16) (w 0x16042ad809509ee 0x16fc05b8653103a 0x209440f80911042 0x3b6013801b09f6)))) (q (q (q (w 0xd9c03f88b11019 0xbac12989130342 0x303431a88110c66 0xe6c03283db0cea) (w 0xf841f384c70996 0x20842c085bf01da 0x1a2c40f855b0122 0x13ec4128ca509b6)) (q (w 0x6c4ae80271292 0x2dc329881d012a 0x9c42dd409180b2 0x1c5c40940959756) (w 0x2045de82371022 0x18ac26c8aa50012 0x16f41038097012a 0x209426d8b311242))) (q (q (w 0x21e40198d5109f6 0x13e419d8a7506ea 0xe645cb899f09ee 0x252405b86530122) (w 0x6c02c895d004e 0x1eac4fb8816812b 0x16042a885690eda 0xcf404a8821156a)) (q (w 0x194c40e809114ea 0x252427d84f91aa2 0x6c02c895d004e 0x131c1f14059816e) (w 0x25341db8aec8123 0x9c00d84110212 0x25602c8e2d132a 0x253a05bc8d71c35))))) (q (q (q (q (w 0x25475880ed8696 0x38b4013801b0822 0x25602c89950cb2 0x18dc59582991401) (w 0x38b401384db0d16 0x4262c08059194a 0x20944a7850d1789 0x2654013801b0212)) (q (w 0x42602c881f1c5a 0x254441286371de5 0x4241f584050a86 0x207c04a88210b02) (w 0x38b401384db0036 0x265432c881d1046 0x37bc2dd409580b2 0x322c0d088110213))) (q (q (w 0x81c406816103de 0x19a42bf860b01a2 0x1f0437787051182 0x16f431b86750f8a) (w 0x253c5968c17104a 0x329401384db0d16 0x4b42088659103a 0x2dcc52a892b1aa2)) (q (w 0x6c7168995150e 0x6f427640d180b2 0x204417585b10372 0x50c40989e305ee) (w 0x32ec6818637028a 0x104401384db104a 0x29544958d51025a 0x26545e083370036)))) (q (q (q (w 0x2f9a136c0591c5a 0x3a7c51581f9012e 0xcdc1a583e704da 0x2dcc52a892b01a2) (w 0x208c716801b0822 0x34602c8995150e 0xb841808e2b0ffd 0x2be42b6426d84be)) (q (w 0x6f44068161134e 0x16d40d0826d1022 0x25d429686750b7a 0x1eb437786bb0eda) (w 0x354433487b50f56 0x2c3c31b8a3b182e 0x6c345894f104a 0x3294716802709b6))) (q (q (w 0x9b602c88210b02 0xc9417581bd1055 0x278c17b871f1022 0x50c33488130f6a) (w 0x340c65d8637028a 0x9c26d868b104a 0x35440968337066a 0x6c4ca84b10a9e)) (q (w 0x27bc408427180b2 0x269c645829f0342 0x1c143778ca502c2 0x187406989c68533) (w 0x32944ca825f1c36 0x6f46f743db80b2 0x20341ed8811080b 0x1eac38287c90532))))))) (q (q (q (q (q (q (w 0x208c34586690f6a 0x6c288858100b2 0x337c70743db804e 0x255438a81f31202) (w 0x322c236c70112be 0x2084652801b02c2 0x33641954479825a 0x131c2d88680898f)) (q (w 0xf6c31a8b8b0ede 0x1fc1f0858104e2 0x19423c880d00f6 0x1e6c716834b07ce) (w 0x12c42a78d511042 0x2a1c04a80d104da 0x196440e801b1046 0x14440a48059132a))) (q (q (w 0x20842c08271004e 0x19423c880d00f6 0x6c258854f1aa2 0x344136834b07ce) (w 0x2a1c32c881d012a 0x16471689951046 0x68471582e089db 0x1dbc11784c71032)) (q (w 0x1c7c35d8c351026 0x203403f807b09da 0x3294408825f08f2 0x12c42a78d51025a) (w 0x38b41a583e700ca 0x160413682710a22 0x34432c881d1042 0x208c4ca8a87012a)))) (q (q (q (w 0x11e6013801b00b2 0x15ac309846d053d 0x6c0b082990eee 0xa660968821194a) (w 0x11e414c84051019 0x194138851107b6 0x153c1f083e71aa2 0x6c13684b10696)) (q (w 0x2a1c4118e2d004e 0x25406888210b02 0x1644ca8659103a 0x20440b08d4e84db) (w 0x1ed43828e1b0546 0x16d406982bd0cd2 0x1e441ec85bd0922 0x117c4128b0f0c6e))) (q (q (w 0x150c29f840b1296 0x20842c0826d07d6 0x196440e809501a2 0x6c3458823150e) (w 0x38b44ca802709b6 0x265432a8059194a 0x1114544401b80b2 0x4e43ea40278672)) (q (w 0x4e43f640598262 0x3461748eac812b 0x182c1c181950069 0x29c0ef8062806b) (w 0xc2c51440a18142 0x3d40658030832b 0x16fc2d4403181e6 0x65c0ec875883bf))))) (q (q (q (q (w 0x9b630485b50c06 0x21ec43e81951101 0x6ec61842718ffa 0x9e4fa80268533) (w 0x20ca1edc01b11a9 0x1a3c45344059482 0x3624304445f8d2e 0x11e600d8b0688db)) (q (w 0x206440a87b9103d 0x13b600d8902898f 0x3c6440d4529925e 0x15be00d8a7c8a8b) (w 0x162600d81610dd5 0x15122cfc3bd0fa5 0xf0c5294613965e 0x107c2a74619877a))) (q (q (w 0x19e668388208c3b 0x224233fc01b15ad 0xfd4444468b9e72 0xe2454a46b790d6) (w 0x217c09888008d7b 0x369440d46cb999a 0x1bb62e98b328dd7 0x1c4640a83f51041)) (q (w 0xc7a38bc2c10d55 0x6ac1704719842e 0x1cbe34b88728e37 0x21b23acc6971111) (w 0x1a5c41047658d32 0x183611e860c8edb 0x18723b7c96d0ead 0x1a5c44c461d828e)))) (q (q (q (w 0x1df6567881c8eef 0x1e460968e430a89 0x1fca306c5df0c19 0x316c41241318262) (w 0x4c609888128f27 0x1f6a369c6d310e9 0x332a3cdc7e902c2 0x544799479f84d6)) (q (w 0x1eb65a68be48f47 0x149401d80690165 0x1ce43a783d3097e 0xe241fb85390ebe) (w 0x1e7c17440698036 0x128472a40b385d6 0x1e7e0ba8c248e73 0x1eb65a68e530f59))) (q (q (w 0x22345c68b1129 0x81c66247b38376 0xf0c1db89808f6b 0xcb45318a668f83) (w 0x81c71b47c9865e 0x22640b088408fa7 0x1f3600d87cc8fab 0x251a3f1c01b15e9)) (q (w 0x1ed4192482d8942 0x20be00d88da8f6b 0x20de67a8bfd1ae5 0x1e5a421ca8d05cd) (w 0x34c440f47978036 0x174c68a8a529093 0x353438387ae90f3 0x1ebe00d88cc8e0f)))))) (q (q (q (q (q (w 0x14ea23fc01b08fd 0x6c29b453b8036 0x130e00d84c28a6f 0x12fa260c01b0981) (w 0x6c29c44bf8036 0x14d600d85348a73 0x1212241c01b0905 0x6c24044858036)) (q (w 0x131600d84c48903 0xf4a43dc01b1221 0x6c1ea43d38036 0xf3e00d83ce87ab) (w 0x22d21ebc01b07ad 0x6c53d487d8036 0x226e00d8ab890ff 0x2362452c01b1575))) (q (q (w 0x6c34648b18036 0x1f2e00d87ca8d1b 0x25a23e7c01b0f9d 0x6c55b48b58036) (w 0x231600d8b3a917b 0x1d8a463c01b166d 0x6c5a047638036 0x235600d88dc919b)) (q (w 0x2b1a46bc01b1805 0x6c47448d98036 0x237600d8b8291b7 0x233a468c01b11a1) (w 0x6c6a248cf8036 0x23a600d88ec91bf 0x1ef2476c01b1271 0x6c71347bd8036)))) (q (q (q (w 0x23d600d8e2291e3 0x168247bc01b1c65 0x6c41445a18036 0x23e600d8ae49053) (w 0x3a3a3e3c01b0f8d 0x6c75b48ff8036 0x244600d8c889207 0x3b7248ec01b12d5)) (q (w 0x6c3df491f8036 0x24e600d8f0e8f7f 0x3ad249ec01b1dc9 0x6c38449518036) (w 0x12de00d84b68e13 0x27f21a0c01b0681 0x6c78949578036 0x258e00d8f0a92bb))) (q (q (w 0x32d24b2c01b1585 0x6c49249698036 0x23ae00d88ea924b 0x19a4b5c01b155d) (w 0x6c70940678036 0x265600d8ac492db 0x3c323efc01b0fbd 0x6c5eb49978036)) (q (w 0x1d8600d8760934f 0x2c2a00dc01b16d9 0x104430487c30772 0x26ee100880c9373) (w 0x120a4decc1f1019 0x1dd63ba89c58e96 0x18221b3c367101d 0x32b22ebc5d71d52))))) (q (q (q (q (w 0x2fcc3a649cb9d9a 0x3ac407848502c2 0x8c0be49d1903a 0x1dd476749e38402) (w 0x20c10147758686 0x7fc627820093df 0x27de0de810893e3 0x128e25184a90e55)) (q (w 0x12a619289310a75 0x153a4fec07507cd 0x280e5b08a019d22 0x137e1f684df0a71) (w 0x5a4509c18303dd 0x1264294853482d3 0x26c09545298d32 0x1c7c3dd8b5e8137))) (q (q (w 0x1a5417b868d07b6 0x14d64ba87ca8257 0x14f250dc71f0d19 0x6ac45e4a1d837a) (w 0x6e34d801a9443 0x29d2517c3b51e39 0x16da1bbc37706e6 0x5c447d4a318e92)) (q (w 0x29460b88ed0946f 0x21a252eced11b55 0x12d45664a638c6e 0xbbe6f482ee94cf) (w 0x363253dc4350f2d 0x2ba253ec5d30dda 0xce420b8b750b22 0x3ae45c24a8d866a)))) (q (q (q (w 0x2abe1f583ce954b 0x203255bc4350989 0xedc1d04ab98466 0x2af669784849577) (w 0xf94051804b1ba1 0xe9465181c68097 0x365a561c1d91752 0x7140e4800300fa)) (q (w 0x2b1664f8aee838b 0x2722563c7271a29 0x278c0ff4acb99c6 0x2b5e0a4854c93c7) (w 0x2bba572c01f07cd 0x1d542924ae986ea 0x18cc5218cfc95db 0x75c0e882de95eb))) (q (q (w 0x1016164840495f3 0x2d9a581c4fb16d1 0x50c2a54b078a1a 0x97c1524b0f8a22) (w 0x2c7647d880c9633 0x2a22590c9371d49 0x253a591c5dd0ba6 0x24262a3867d1212)) (q (w 0x13ec4a7854316d5 0x2cde1ed8b50965b 0x281c427891d1061 0x2cee76f8cf0940f) (w 0xc825a0c43511b9 0x174c68a4a1b9436 0x4d46b1885e9687 0x16cc1da8ada96a3))))))))) (q (q (q (q (q (q (q (q (w 0x186c4e687cc96af 0x2d7e1ed878e96bb 0x21625b1c1970b2d 0x26cc4874b6d9dd2) (w 0x13b2487c7cf166e 0x14d433b4b798e96 0x2e064c584ec96fb 0x131a5c1c217166d)) (q (w 0x1f2c21a892d1daa 0x2e1e4c588171046 0x1f3a5c5cc870f95 0x10543044b8d9266) (w 0x6f411b8cc4972b 0x1bfe37f87ce9737 0x14da02fc50f00bd 0x1644305450f89c2))) (q (q (w 0x6d41148cc4974f 0xd7e012835e9753 0x2df25d5c6b50f9d 0x372a5bec5bf0d22) (w 0xd9c44d4bb583c2 0x2f3e382868c978b 0xf941f3839318a9 0x31c13b4bd18812)) (q (w 0x2f96201853897af 0x33225c1c69f1705 0x2fce5658be783ba 0xf425e7cbcf053d) (w 0x2b435643d18e0a 0x1ab614086ac97fb 0x130a601c1bd0f69 0x5d47684c0f89c6)))) (q (q (q (w 0x2f9466185f6982f 0xa3c5ea4c1f8806 0x30d60da8c2599ea 0x1ff444084ef04e1) (w 0x182c1ee857c84e3 0x297410243dd8406 0x297654f86809103 0x332261dc1bd1455)) (q (w 0x163c6734c4d9d56 0xd7a627c94f0a12 0x2e9c101857d06e2 0x3aba1afc59102de) (w 0x31560d085a70b7a 0x230a62dc3db0f55 0x182430182070afe 0x317615e88b09187))) (q (q (w 0x28aa632c2b91435 0x2a023e9ce9f0fa6 0x3aac67189ff0ba6 0x31b64e08c8e9503) (w 0x19fa37fc3890dfd 0xadc5e74c7189c2 0x1be637c8cc4979f 0x208c21a83890989)) (q (w 0x31ee40a8819103e 0x264c2ae8edf01a1 0x321e29a867a81a3 0x3ac2574c33515d1) (w 0x2c2a644c6590916 0xf82585c7c3076e 0x3646404c9f876e 0xe3a06cc1f303ea))))) (q (q (q (q (w 0x2b3c4304c81874e 0x294c2d687c29947 0x1d9a652ca870ab6 0x1eac54d4767971a) (w 0xfbc3954a9b8e2a 0x64c77a43ef87e6 0x279a1f9c32f065a 0x25cc5ee4cb594aa)) (q (w 0x19fa4b9c49b0a76 0x303a65dc69309de 0xbd43df4c0f81fe 0x15041c14ccb81fe) (w 0x13b21c1c543129e 0x321a666c343138a 0x18dc3de4c8785ee 0x26062e989808f7b))) (q (q (w 0xc8410d82210e2d 0x100437b421b8646 0x349c269422187fa 0x16e45cf4323899e) (w 0xc3c35544018bb6 0x127c45845b9861a 0x1c5e1038b368def 0x1f2a66ccd0917a9)) (q (w 0x13944024cdf9316 0x2eac2d548059146 0x148e29188189757 0x33c64c58b371025) (w 0xba2321c64317ed 0xb4c1954bf78c4a 0x186c4968cde99fb 0x341e116880c9a07)))) (q (q (q (w 0x34260a885df1355 0x7ba693c25f1179 0xd542be4d2f842e 0x34c634884ec86ab) (w 0xb9a69bc23318a1 0x18b42ad86810b5e 0x1102310c6530c42 0x1106241848508ae)) (q (w 0x6fe1ce81bf0b75 0x14c44b88ba1147d 0x534052439d881a 0x12161cc8a1e814b) (w 0x18b60c9829302ad 0x249a212ca8f0849 0x22b250fce9f032e 0x2a43584a3f8732))) (q (q (w 0x2a3e0618ed88153 0x3516196828b07e5 0x26a517c051145d 0x209c748409b813e) (w 0x3b1468881fe9a9b 0x154c5ae4d1184ce 0x208c5a0881896bb 0x208465887d69683)) (q (w 0x26964d2888c9963 0x20544108b1f1049 0x35f42404b1f903e 0x35463e689670ade) (w 0x17d26bdc2171459 0x35f641088250cf2 0x360605181db038d 0x28c26c6c9c51701)))))) (q (q (q (q (q (w 0x34fc40d4a318382 0x1f846d488909b23 0x19fe6c8867e8fc3 0x208c40e89a31a05) (w 0x365e24d856e9a07 0x1eba6d1c1bd0b69 0x118c22847af8d32 0x27345dc8bcc9b4b)) (q (w 0x2ee63e787cd1366 0x369e38f89011041 0x36a60c789ff02ad 0x33fa6d5c2350661) (w 0x1644628857d0b5e 0x120a628ca9302de 0x36e624d8db581b6 0x2b562058bdb15a9))) (q (q (w 0x2b226e0c02b139d 0xc78a4ded8f1a 0x1cb408f87489be7 0xf92709c2e705d6) (w 0x35ba563c8ad158e 0x2b1c6ba86850772 0x80c4bd828f05d2 0x2b1e5d481bd19ea)) (q (w 0xf9a6c9cd9302ad 0x19a1dac3e9076a 0x3cdc4794e238eda 0x262403348f3828a) (w 0x38b66a180669c4f 0x19a718c6571e51 0x38843044e33931e 0x388616782cd0822)))) (q (q (q (w 0x29fc6448beb0969 0x3884193894b0f2a 0x2fac4a74e218822 0x10444a587950a9a) (w 0x391662086829c6f 0x253c4f38e518cba 0x1429783229ca7 0x12c41b989930d06)) (q (w 0x51c208854117d6 0x2fae3778d868647 0x2fac71587570981 0x13064088817086a) (w 0x2fae03288191046 0x207a63bcc77103d 0x130c3ab86bb0e36 0xe1440888191c56))) (q (q (w 0xab41298beb07ca 0x396208880d01ca 0x39400380811abd 0xd2c3058aad040e) (w 0x2bbc1ba834d069e 0xc8c4f38bf909b6 0x38dc0a38e53066a 0x38cc20888f31c42)) (q (w 0x388c71386571c62 0x1a3c03340e5902a 0x388c4c180e48647 0x21d432d8d088e37) (w 0xb34167832302ae 0x388c07282370e36 0x55c154899a8e37 0x350a154c2cd059e))))) (q (q (q (q (w 0x19c0ab82a91ada 0xf9a154c2cd059e 0xaa44c1475780f6 0x39671180e50e36) (w 0x47c23584cb0a2d 0x2dcc69585d30b66 0xb344c18a111a46 0xb9c174815700a6)) (q (w 0x193c6f1855d1bd2 0x3943b28e2d0cb6 0x45a154c0671c46 0x28c46f482e902f6) (w 0x378469185d31bc6 0x5140338989191e 0x388c32d80e50552 0x378c6f48dda82f7))) (q (q (w 0x388c0728c8f02f6 0x55a0bdce231306 0xb3c1668e230c9e 0xc9c153471b82f6) (w 0xa9e16782cd02ae 0x1c6c153832310e9 0x388c07282a902f6 0x39632b8e230c2e)) (q (w 0x216c4338e6910b9 0x219a0bdc86310c2 0x262c431886116ba 0xaa62818ba2854f) (w 0x2d9c544846116d1 0xb3e0aa89c8859b 0x34a2191ceb919cd 0x34a238dc33b1362)))) (q (q (q (w 0x234a3b2c4fb14aa 0xb3c2f1485b8932 0xe4c1f448679ade 0x14da479c07f06b2) (w 0x110c62c499b8932 0x32442174a11866e 0x10be2a5879508ce 0x264a518c0790efd)) (q (w 0x136c29b499393fa 0x2ab602c881293fb 0x25a25aec33916e9 0x140c5b349698d26) (w 0x2da634a8b768a07 0x2f9234fc69f1c71 0x1a4c2874b758d3a 0x17e0a1805e8a1f))) (q (q (w 0x13c2574c37915d1 0x1a644b644f18d1e 0x2dde1e18b9092db 0x992530c68f14c1) (w 0x2ed46d142658d36 0x2c2658487c29723 0x11d21cbcaa7072d 0xcd430c44758822)) (q (w 0x2a060aa8a808c33 0x297a4c9c0031325 0x1a444b14a5f88be 0x25ae349896a92c7) (w 0x10921afc23306bd 0x1a744b24425866e 0x1a8635089a692cb 0xd024d3c6991479))))))) (q (q (q (q (q (q (w 0x1a6c461434188be 0x230e0de8c348d37 0x2ee2018c12f0061 0x1a5c4ab412f8d32) (w 0x1a3e34787bc92af 0x265a34ac695190d 0xce4212469d8d3a 0x1ef611b880c884b)) (q (w 0x27f24cbc15517e5 0x2fdc31949fd8ebe 0x2a9e03f8e46947b 0x2e8e0b085811431) (w 0xba434186210991 0xc84498899a8993 0xf92498c8131036 0x152a5dac8ad17a6))) (q (q (w 0xb343414bb9828a 0xb3607283c709f6 0xb343b2c4430ec9 0x3941e384fb1512) (w 0xe1455742cd8a06 0x2f4e6f18156955f 0x26225f2c1dd1355 0x348c719806709f6)) (q (w 0x2f0c5444beb9c4e 0x1e545aa841708ba 0x2fac32b82cc8f2b 0x38cc0338e270eda) (w 0x205c24f8aea859b 0x39432b88230cba 0x20641c4881d01fe 0x2bae32d80e5059a)))) (q (q (q (w 0x55c6ed82371b05 0x20446b68de31bd2 0x19c4c4859d15d6 0x2bac691881e95d7) (w 0x5143f980671312 0x31dc4084aeb9c66 0x207c6ee838916ab 0x206407285bd0ba6)) (q (w 0x19742604beb901a 0xa3c59688231bb6 0xf1c5f586810c8e 0x136c1668819028a) (w 0x81c57580671312 0x20340358d57047a 0x14ac6cd80e5046e 0x150c30440e59c66))) (q (q (w 0xb367198aeb01ca 0x360c16685df17a5 0x388c033898901ca 0x2074075856c81cb) (w 0x185a166c8171042 0x3b0440c40e581ca 0x185e34b88068983 0x1db2575c69710a5)) (q (w 0x2032033c06701ca 0x2e3436140e582d6 0x23546c2856e82d7 0x126e24d853a8d87) (w 0x2f4e40d898f1271 0x2b6a5f5c72d02ad 0x383410045e78bce 0x4b4092813095b7))))) (q (q (q (q (w 0x206c605882497e7 0x278a5fcc81917ef 0x1c0414c0b836e 0x9fc0584c35800a) (w 0x3012058c2a50546 0x22ce4d688911166 0x301642082b910c9 0xcaa62ccdf51039)) (q (w 0x1efa4f9c68513e6 0x2d7c4f94c779c56 0x2d7e62d8c5893e7 0x20843eb82bd119d) (w 0x233e40d881d101e 0x177420d8371084d 0x2da21b8c6050c16 0x1e041e9441b8572))) (q (q (w 0x208411287d6884f 0x206a3c0c8130c0b 0x138443a467f8cfe 0x2084255869c98b7) (w 0x1fdc1858856990f 0x316c43547f79332 0x21ae1a1847e90af 0x266626a8c9309b1)) (q (w 0x16ea62dc37514a5 0x2e92648c5b31a66 0x12c42a34ba58736 0xcf44e24c9394a6) (w 0x4ee09d88d4938b 0x2fd26a1c0db1079 0x12025fac465104e 0x3ac23f4d6d885a)))) (q (q (q (w 0x14ec1f88e4c88ff 0x7340d845378a6e 0x6c616e82db0082 0x360e3f982f51689) (w 0x2d9e28a8b670675 0x8ac6c2c23102ad 0x368e6e886849b0f 0x142c20c8d651789)) (q (w 0x203c5f9805f056e 0xba471282530172 0x41c409898b000e 0x140968e430262) (w 0x142e19786ea80bf 0x205c1b3849f1999 0x255a5f9c657178b 0xaf4151882101d2))) (q (q (w 0x5c4053880f0846 0x1dc0968159003a 0x26243e6893b0406 0x207402f800900ee) (w 0x29e096850b169a 0xb244588493161d 0x1bac28886830c6a 0x29c721898b1026)) (q (w 0x17c28540a7825a 0x29c3cf89a90012 0x17c37540a7825a 0x48202fc0a7046a) (w 0x6ec02e82e5051a 0x255c40e405d8216 0xd9c07482e58cb2 0x99c40782b71136)))))) (q (q (q (q (q (w 0x262c11c882104a6 0x29c6c382351026 0x19e4750882481d3 0xd54385450b8b7a) (w 0x15fc40e85f70cb2 0x26cc2d385f51346 0x157c3e587cf070e 0x34144ab470b903e)) (q (w 0x195c32a881d080a 0x7dc285870b0ca6 0x2407482e70342 0x262c375805f00ba) (w 0x8e411a8d871042 0x17609680a7040e 0x37fc4078159179d 0x262c409825304ce))) (q (q (w 0x361c08382e70012 0x372c6148b4f046a 0xb540f2805d120e 0x174721813080bb) (w 0x108c212405d825a 0x359452a84130832 0x4c4545405f95fa 0x337a053c8130fe6)) (q (w 0x136c410819512ea 0x30543f9894f104a 0xb2405340e99026 0x14b43e2871f1026) (w 0x29e03388130616 0x205a212c25f0e0d 0xaf4407450b8cb2 0x21fc24f850a8e0f)))) (q (q (q (w 0x10d445a470b8e0e 0x194c38588228f8b 0x1c2e4a788250cb6 0x22d634785bd14a5) (w 0x1c2c41284db0a86 0x24724d4c823129e 0x8dc45a880d1ab2 0x136c4d4832f040e)) (q (w 0x2624412870b103a 0x22d64078823129e 0x1fcc40981311af1 0x22d45af88209353) (w 0x305426d82bd1352 0x283c4c4870b104a 0x29c4078823129e 0x1fcc4a7882509b6))) (q (q (w 0x1622053c823182a 0x1f0c40681a11956 0x22d640e8cfb0b76 0xc0463b8c851819) (w 0xe144068c2b1022 0x1f5c40f806500d6 0x108c3b38cad079e 0xcea1e7c7f307d6)) (q (w 0xf3c30cc61914fe 0x1eec3e7893301d6 0x205432a881707b6 0x1c2c40e80a71312) (w 0x27d440c894f104a 0x18621e7c4db182a 0xf3e38583cf0822 0x195408485b11169))))) (q (q (q (q (w 0x204c4078147194a 0x19ec408830b0cae 0x20944fa84db181a 0x29c4c48c150fe6) (w 0x294c1e187a90b7a 0x14d42a1894f0e16 0x4261e7894f1312 0x195440a8bf31039)) (q (w 0x29c4a789890212 0x195405341098e16 0x36b46fb88808787 0x241c6048bc71226) (w 0x2c21e7c811101a 0x5842b6834708fa 0x3f432b880f079e 0x12fc26180f71c56))) (q (q (w 0x136c3e18b09070a 0x30543f989f51032 0x207469887550c1e 0x239c34687050e16) (w 0x209441086910f9e 0x205c0538109129e 0x5842b640b18786 0xf3c32b880e879f)) (q (w 0x1f3c473870b103a 0x253c41288210d22 0x34321e7c0a70212 0x1f5c1f7838b0152) (w 0x11540b583d507ae 0x1f0447d833b00ca 0x130c0228a648153 0x31dc5a28c0d15f2)))) (q (q (q (w 0x2a440883011c56 0x15b40ac815d02c6 0xf3c4068657101e 0x205c058881501d6) (w 0x27d440c84db0786 0x1d5439f8c150fe6 0x1eec385881d1a62 0x239c34686bb07b6)) (q (w 0x209441086910f9e 0x1160538109129e 0x58c21b80fd1411 0x205c2638f2302ba) (w 0x203c32a8b0b059a 0x28a4033830d061e 0x136c022881f01d2 0x30543f989f51032))) (q (q (w 0x1c2c40e8d310eaa 0x1f3c47383db0f76 0x253c41288210d22 0x204a022c0a70212) (w 0x17e41038605065e 0x208434883db0f1e 0x20544e582cc8153 0x1cfc40b80a91cea)) (q (w 0x17e43e788e71a62 0xf6c3c7881d0b02 0x209c32a88210d22 0x42402283eb0a86) (w 0x253c412870b014e 0x2a62888d8e808b 0x262c4328be110c1 0x3a61a18df08163)))))))) (q (q (q (q (q (q (w 0xb9a07ec5bf1971 0x31ea084c2eb151e 0x2a6a0b1c4ed0eaa 0x6ac3df416b893e) (w 0xe2e1218ba6861f 0xf3e2e98add1549 0x20321eac2b710b9 0x372c40643ef9aba)) (q (w 0x12fe76f82ea886f 0x1692125c1470495 0x218c1c487cf0d6a 0x1df229ac98b10ba) (w 0x317230cc82101d6 0x196c68146918eda 0x94c5bf863500ce 0x1a0c34281dd05ce))) (q (q (w 0x1d9e10b85f68e17 0xbac32e8df3022d 0x13ec32d81dd18a6 0x554664870b0a22) (w 0x1efe0aa8cc88efb 0x1f061758c53022d 0x5ec10b8b8719a5 0x203449689b31042)) (q (w 0x19741bd8cdf0f9e 0x13417382531316 0x16f40ee87c105d6 0x13ec663877d0f7e) (w 0x196c033870b0a22 0x24420bdc6570c9e 0x35242a7437b8342 0x2d7452a470b9a76)))) (q (q (q (w 0x6600c85688efb 0xb243fa80670ff1 0x1d1c46b47bf857a 0xfca3a3c43517ba) (w 0x1f0617482eb04d6 0x12023e1c0dd1c75 0x1d163a2895f176e 0xe9e1d383b10b49)) (q (w 0x62e0c581830ad5 0xec6096854d1ad5 0x213a289c5131791 0x23523fac8510aa6) (w 0x6ac47e48278932 0x2e641bb833a916b 0x26a654385ba86ef 0x9224e5c73f07ad))) (q (q (w 0x3022547ce9f143e 0x2c9c58b4aa59226 0x37545474af98ba6 0x1dcc2dd4afd8ba6) (w 0x25443247738b66 0x2c262708528812b 0x204a09dc3f70275 0x19c37543f780ce)) (q (w 0x35dc28288ee962f 0x141619b8f41088a 0x23be209814314fd 0x2cda51bc07f146d) (w 0x1e0c4ff810f00b2 0x81c033898b055e 0xb242544b278406 0x223a5a2c88d0953))))) (q (q (q (q (w 0x127c5a289030952 0xfac20883851ac6 0xab40148a1507d2 0x262c0a9826704a2) (w 0x3b440da81a100ce 0x196c03f8203040e 0xab2254c171146e 0x26641f482e30052)) (q (w 0x5c4768807f0cae 0x240c2df889c968b 0x262c705881f0b52 0x1ad432d81a100ce) (w 0x55c11988210f9e 0x6d4033898b0952 0x28dc03f82031da2 0xe1441181710cae))) (q (q (w 0x1fc0b88b27168a 0xe3a254c8170cae 0x75e1d581d70e66 0x154c0b483071005) (w 0xfc0c181d70b4e 0x1a3437781f11222 0x75e14287cf0d6a 0xe3c3f483ad0125)) (q (w 0x1cdc0c581891902 0x187c21c86b11416 0x168c0d682e704a6 0x1f3c47381d70342) (w 0x2cdc14287cb125a 0x24e02c88230f8e 0x282c17384391795 0x154c481818b0342)))) (q (q (q (w 0x1f2c49687cf11ce 0x2cdc142881d0313 0x24c40b88230f8e 0x12e4087881700b2) (w 0x5a40c488228127 0x6840e381cb102e 0x2cdc3e3828505d6 0x1a34377880d052e)) (q (w 0x4920b4c0671316 0x2ab427e84d31b4a 0xe140b4812d1ad6 0x262c14b80931332) (w 0x196c5c086c50016 0x19c1fb84a9101a 0x1f5a049c3c70cae 0x12a44068093042a))) (q (q (w 0x11c2049c81f07ee 0x28fc5da842b1742 0xe74410877300ca 0x1fcc10a887d104a) (w 0x15741cb85b30fae 0x43c1f580590cb6 0x24c1cc89991582 0x19c4c584a9101a)) (q (w 0x79a02cc65707ee 0x16cc5c98bb512e2 0xcc51f855d082a 0x1e432b83990cb6) (w 0x22446cf88f08127 0x2354469888c82d3 0x5a46a583db0f56 0x18d42978d390d96)))))) (q (q (q (q (q (w 0x196c20983eb0d06 0x25c4033898b0cae 0x14ea0c5c40f082a 0x262c276892f1a96) (w 0x72e1f5841300ce 0x169c40681a114a1 0x224444789a50ece 0x19c4c5868b1126)) (q (w 0x2c5c0e541d78cb6 0x1e3c3e786b503ae 0x104c033898b07b6 0x62c32b83eb082a) (w 0x2694635418b8126 0x134a0e5c891111e 0x2c5c27e85491e8a 0x4c432b812d021e))) (q (q (w 0xfdc02c818b00ce 0x79e03c8ae483af 0x2f842d285eb0ad1 0x239c1ed878f0aa6) (w 0x207c41187cf0d6a 0xe14033898b103a 0x3cb46c0438f842e 0x2b04482838e872f)) (q (w 0x1e441086570cb6 0x37a4156438f901a 0x81c1cecb37055e 0x80c7618a150462) (w 0x19c4c5838f02e2 0x28c46f6438f80f2 0x62c049865b071e 0xe3e0eb83f700b2)))) (q (q (q (w 0x36121d6c39705d5 0x99c1d682031d86 0x7c17483ad80f2 0x43c03c83e70056) (w 0xfdc02c818b0126 0x2b9c0a680a08857 0x79c32d807900ce 0x22741858802829b)) (q (w 0x216c6798d2083cf 0x72c13881891146 0xf6c3dd87ab0f1e 0x6520c4c7cf0d6a) (w 0x202444988a909de 0x6240f341959142 0x2f344a88195050a 0x3b443dd892d101a))) (q (q (w 0xeb417183db0f96 0x75c1c7842b0f52 0x24c00580671316 0xd3c1c989bf0cae) (w 0xfdc0c58ac1003e 0xc002805900f2 0xabc01582ad04a6 0x382c02541898052)) (q (w 0x2ca402541959992 0x624321819514a6 0x7c01482ad04ce 0x24c32b834f0056) (w 0xfdc0c582af137e 0xc002805900f2 0x62c560838507ce 0x1402c807907ee))))) (q (q (w 0x399c40641898006 0xe3c215814c832b 0x1400183f70316 0x3b446d3880c829b) (w 0x81c052806303b6 0x62403c86cb166e 0xaa400183f70316 0x19c4c5868d029a)) (q (w 0x3baa031c657000a 0x24c0318c1d1ade 0x18e32b814d0552 0x374436587170149) (w 0x18c5188a530c86 0x62403c80671316 0xc1fb865b0316 0x31c14d000a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218254266155014),(10,10847144907794660253719),(12,7261360160768925175141195976376392),(13,1139531657909903416),(19,73450877631245545411035336),(23,788221204657979531),(24,5679292591859628314865799461519377),(25,1058466322915647630),(26,596757224603021240072737521798),(34,15101305032),(36,66498447125093785481150608),(37,586846450401634976841080094856),(44,4442377604105341037181737842589831),(45,13651113095330943262770),(46,102816082436129),(47,1013428124397052049),(49,4543802033640350315227513479110791),(51,1581239),(52,21269818390574420968074422795507040273),(57,1085463728873414795),(71,1062978719843835950),(72,66801232157986431163744398),(73,71032472540147880790466695),(74,1080969473349779489),(77,8117508742071639507089),(80,515044717463179285298995609736),(83,133056008265928),(84,1139534415615098913),(88,111230030877634737438457904),(89,1094477525533655194),(91,13909362977973501091862),(95,12550594707),(96,76473450457220447221768399),(102,1572921),(104,23112693358535177049150766490489973722223033417872),(107,626470808745984729166799863952),(108,747788327911460538984306098190),(113,8302021239699354034383),(114,100616656707630),(116,108203104115611853010952271),(117,126457662332999),(118,9335065932723656450247),(126,13577366650333239771216),(130,126447528566823),(132,981887534513750159),(149,4612194975767648018491),(151,5111766455643418359899090695110704),(152,12886179873),(154,85771571437601),(155,85768417058849),(157,576514084523597841),(166,623987976384594370983646863495),(167,222104838832168),(177,73148646144809538194956314),(178,14351810109017361276934),(180,8855446079352376786976),(181,15201202598601915113504),(185,8892393593657189851303),(188,109411771653779054783848495),(189,1139534413333717165),(196,66196584762712434488172601),(197,36391957337788758710572977527836434497),(202,824255498362609710),(216,6368939076971017257972522568499240),(223,1058470171138973835),(226,70730646913613845308473515),(239,13356005721448724906026),(241,138554573168781),(269,117277610995322694517653521),(272,1747449987371507729),(293,594279228055576300097644069025),(294,1080969475564880016),(295,8634112159971199967296),(300,1013427577862815904),(306,1441187617638187025),(310,596758434229898198144056254608),(332,69520134529876093897367686),(333,1378133375638200343),(339,73148646198845036336513074),(340,9335142492817743012045),(353,1085491220087267537),(357,70730462464191356489818272),(358,13208949747144808054822),(359,1089973926376087722),(360,139104597278829),(370,118205084008504),(375,6899906536868590977178),(381,11585118260682304167978),(382,14314948153214964662301),(391,4722848401019082498074),(392,37478951172067865624117276),(401,8892344070006086434985),(409,8855473062466562695215),(416,9298249016216268767288),(420,96768433111086),(426,8560329705973458714759),(431,72846304045474638944657577),(435,14362787863),(439,13208332681419164295238),(440,626470506219332373586554446000),(443,1058466323519627468),(445,770185908246143014),(449,76473118393306922014220424),(451,3416427),(453,1085494517749522601),(459,579418808948415062281202778248),(462,31074416508332031308403344160458145824),(465,599233709255209296722970951818),(467,1630361895557537869),(472,990906280116879393),(474,113813212414094),(477,111611974123661),(480,1013422626838913172),(481,123709890945224),(487,76473524293741836055969961),(488,1950176290154143782),(489,1504246261309063182),(490,981890277923299383),(491,1504245711217672206),(493,3383424),(494,596757225156504630374375481510),(503,128104447197230),(505,106114953076896),(507,1499200),(512,76473524266702093262626986),(514,12886392889),(516,116562259992721),(517,123709286916303),(524,123709286916241),(525,11806479192865622122528),(528,1085494517279621265),(530,4612203982416274448413),(531,1634850650502807566),(535,76473598085216232627986592),(539,129205167063086),(542,284758853980834193189330411567),(543,34457559077345613054541842),(544,846853145309220564801958363154),(547,8670983143871089336523),(548,1094495120404332698),(553,133055739748507),(559,16913399937),(566,72846414644858892733243558),(570,8892389113150259781839),(571,1058448728581586990),(572,819725505288175648),(573,1761382),(575,12618608887587232473170),(576,1540279456911474710),(577,1540279456911376406),(578,1058470171944542347),(579,11437819058456290058278),(589,12987084341975980834848),(593,224306882355276),(599,102261762416683),(601,121510599245985),(603,316950130963832016073621438496),(607,981887534513750151),(608,13651572467991029932082),(609,1558296054712582170),(610,1558295504352788506),(611,8634058124473125273682),(612,1139544862452310194),(619,1139531114798760093),(623,106390194929469433955590176),(628,1837521980522823709),(630,3506304),(632,1711436585125978141),(634,37480131907821365445066780),(639,139104530161877),(641,139104395944141),(642,601709891565230457882338771079),(645,1892438),(647,12987070831177367224352),(649,139104530112669),(650,139103053611165),(654,2596433184796295188168745448374294),(655,7140032164530623563781103084560416),(656,1585320401323024457),(657,12618554794363924963398),(658,12765628834750780792858),(659,56831271426894235342291427456484769871),(660,53332488675408),(662,1711436585595797564),(663,1103514963975757970),(664,132505379938511),(666,70730204092622452745166912),(667,1010265462251925877840346210336),(668,12987084341976316379168),(669,12987084341976047943712),(670,96218677321870),(674,15033565217),(684,1010267275124060900622499700743),(694,1612350795918393382),(695,576514084792107040),(698,128106460790951),(700,124807925784691),(705,13577312604388663763017),(708,4722830383870988599310),(719,132505983885488),(720,63145347830456800377835441619514777626),(732,1747465378990456861),(740,13577366650333038387277),(741,37783101318056363772248104),(742,63140926257732844179407098236942032968),(743,7464233777429623068099558614106184),(747,1085496716772851885),(752,8302021240799134081227),(755,623994324019996184319509495980),(770,131951059542065),(774,9335137996364538454189),(777,1085490668451921953),(779,131951865372700),(780,13208949747144270299223),(782,1013428676904624273),(784,139104530227387),(785,16443400372),(790,134702590992556),(792,623995230898868868974619549850),(798,13651153627726985224245),(807,139104463233197),(828,131957099831405),(831,9298167939321503023136),(837,9298240005718076661856),(838,3539072),(839,68727195140188),(840,131949180682295),(842,563009333223759931),(845,72846488431796697214418976),(846,508960090113040416),(847,11806425149670160719904),(848,4169401058205087760416),(849,213856219643910),(850,8486466158039661658246),(851,216055242899462),(852,206715971444791),(853,213308745809960),(854,34456636623030742931537938),(855,222652312666118),(856,224851335921670),(857,224853617901608),(858,3481963),(859,8855419053355559501905),(860,1058442130840731787),(861,3547451),(862,109412398870107956041179215),(865,623984045235574551670631890976),(867,139102985822317),(868,3514649),(869,123158188490785),(870,139104530211029),(871,216057524879400),(872,218256548134952),(873,9298086840439994327101),(874,3187043),(875,162181455118376),(876,990912328437547147),(877,164380478373928),(879,218258695880776),(881,164378196393990),(882,13208332681418425950255),(885,15033958433),(886,1139543212648112304),(887,3547439),(890,3186995),(891,70376529518648),(892,76171219020335034714685615),(893,977398780709625990),(895,4722852930459380867114),(898,3547447),(899,1491001),(900,4722884429816101527578),(901,1080992018774425760),(902,14020088509751603503133),(904,131955220553809),(905,16443400371),(907,797207507151290400),(908,96718788444595699669467183),(909,8892344074404670046384),(911,3547457),(912,3318091),(913,186372858675272),(914,222656742391880),(915,130307833077937),(916,11806479192865622130736),(917,224306009833544),(918,139102986346675),(919,131955220815950),(920,32039633624114613744893962),(922,111228259737975696124600400),(924,282279648692100157757574414363),(925,64685131804301781553561614),(926,4722848418062922276878),(927,3514703),(928,3187027),(929,132504104591520),(930,1022573837773095336522956595222),(931,284754017687192385712879280150),(932,995407130629849244),(933,3514711),(935,3383643),(936,284754017687187866719888007194),(938,3514715),(939,936862535235526801),(940,131956026122330),(941,563003285842886688),(942,222657078026316),(944,4442347877523953975019148354519062),(945,37782916796570231252451357),(946,76473450434699150415782092),(950,1966209),(951,1562775462131056654),(952,3449191),(954,255045270022387708618862878742),(955,131956831428710),(956,16979501149),(957,2973999),(958,8892389116998886039767),(959,1085481323139809415),(960,131954281414705),(961,6899915548466227757198),(964,3911169165215450349574),(965,37480832969660159670714408),(966,76171219020333936612565192),(968,123158255755297),(969,138548934615101),(970,626470505961059946005140193440),(971,576511335945879578),(972,3023201),(973,8486322008206566809616),(974,13651540937845836177511),(975,1040428282691068039),(976,9298217479472999424154),(977,9298244509318174343337),(979,1013430876330262673),(980,76171219020333936612573384),(982,1094477525533565062),(983,4280081524847911829536),(984,1040449725315760270),(985,842269349062525062),(986,792338148881836467957459779616),(987,96718788228419618752167965),(988,4722848418613416312911),(990,132504104607790),(991,10469449756),(992,1094480824873779354),(993,11437373171306787553299),(994,4722888963654446407735),(995,576496490458251296),(996,8855306450175903662224),(997,3408000),(998,3440768),(999,3473536),(1000,38689869442725882091987023),(1001,747792257178849425033580109862),(1002,8855473083357954695207),(1004,1080969473349263407),(1007,1080990366688084065),(1008,1080987069696835665),(1009,35737819283488),(1010,9298140877039728304144),(1015,76171219020333934464827560),(1018,8634112156672665083962),(1019,1135009371148263485),(1026,9298212941231439978587),(1043,576514084456497184),(1044,4722848401019082522671),(1045,1080959577744744497),(1046,29319734988413035375591464),(1047,70375254491168),(1051,9335151511563211907254),(1057,981887535050621074),(1060,128657490829387),(1066,123155772473377),(1067,9298140911124588765262),(1075,73148867591322213893497014),(1077,12618036865563303231567),(1084,1139543212648349896),(1085,124523528821360612035919904),(1087,68727194976312),(1088,932341341542989970),(1101,576491542320398358),(1106,70374583099442),(1109,986406529451647123),(1110,113813011112078),(1111,4237642504136466491769222900821201007961079848),(1112,70376529526840),(1113,931003453578294030262879551584),(1114,91277847448039477437923375),(1115,131956428636249),(1116,783720353071489158),(1117,1058459725644046478),(1118,576493191252230170),(1119,126458870415449),(1120,3449209),(1121,76473487395723697643184299),(1122,846853145309220565352855535686),(1123,1504253408134668358),(1124,1914056233065988110),(1125,13577312604388730871887),(1126,53332488495164),(1127,1080990369439989904),(1128,4280081522648351703072),(1130,576514084523606048),(1131,12765561280206010277917),(1132,563012083009781840),(1133,4722884455657577693222),(1134,576524531696156754),(1135,53330676473904),(1136,129207784136843),(1137,8855473062466563088465),(1138,131951059804241),(1139,3481959),(1140,63779258556504),(1141,70375724220472),(1142,24181431311148993462222862),(1143,1013427028039540881),(1144,53332220182560),(1145,8080642292017880490119),(1146,53332488618016),(1147,28455182449),(1148,563012083009585200),(1149,1058448728514674830),(1150,11142297321521979711530),(1151,4722803382066648186909),(1152,11806425149669892284448),(1153,4722884455657577725994),(1155,129204092354606),(1156,76473598080715931871019216),(1157,11142315338119512449038),(1158,11142671185715952746510),(1159,38689795592693143612817440),(1160,576487143736950822),(1161,1094477525801844870),(1162,1013423728900579470),(1163,1396151622304153638),(1164,3874280172425214066732),(1165,122115527869582896913547304),(1166,4722830383871055749134),(1167,4722803382066446860314),(1168,72846340956976084891861126),(1169,9335110970919221895375),(1170,871585958027251672001020698656),(1171,1139543212648366288),(1172,1139543212648317130),(1173,1085491219751624864),(1174,3416435),(1175,3514721),(1176,554655170761972727223339647008),(1177,3481935),(1178,106114751733806),(1179,1085491219751575712),(1180,1585337444088905760),(1181,3449143),(1182,508942495712141344),(1183,990912328639144083),(1184,316941969902793790644325449754),(1185,3416379),(1186,102814874558598),(1187,3099395317540793450536),(1188,1013431426891784399),(1189,1139534415280070816),(1190,1040449725382910154),(1191,139103322218696),(1192,508942496047685664),(1193,1139531116141191322),(1194,3481903),(1195,62129319903288),(1196,1396217593001721878),(1197,1085491219147604166),(1198,9298249016208349921336),(1199,3383607),(1200,4280040977605979471904),(1201,563013732679901276),(1202,4612194981816639881295),(1203,3449175),(1204,12987070831177165439005),(1205,563003285641101341),(1206,15436537953),(1207,106114617548960),(1208,139103053766856),(1209,316947410253449496662817112086),(1210,3416445),(1211,1008911881861857337),(1212,869293696008708268),(1213,106114953126063),(1214,1135020363647705166),(1215,1058448728581857446),(1216,9335137998013403193519),(1217,132504104665263),(1218,1139543211977187537),(1219,3416411),(1220,2064513),(1221,1572993),(1222,968388282987126926),(1223,1835137),(1224,132504104575136),(1225,936862535235518603),(1226,4722659247634904252433),(1227,9335142475223610605741),(1228,8929210537655118545042),(1229,12987084341976316436512),(1230,1612420614906757158),(1231,1013430327178813600),(1232,128650578813027),(1233,133056611278947),(1234,8634112177563386011744),(1235,7464550728467797449355859845718064),(1236,129207046324394),(1237,1085497268004847784),(1238,16107962497),(1239,1139539363686260893),(1240,132505715417264),(1241,3481969),(1242,1135030266030686301),(1243,134706416525492),(1244,4888640139939974774716667598012592),(1245,96768432914478),(1246,1085473624478236718),(1247,1040445877024571527),(1248,12416630957),(1249,96718788228417968880746513),(1250,1932153647455199254),(1251,972895730300797011),(1252,1089973926376145066),(1253,1932087675817869326),(1254,3449203),(1255,8634058125027579117706),(1256,569514684465991780937687752726),(1257,888879638445325687875409739824),(1258,9298244509318241452204),(1259,76171219020309195453202601),(1260,968388282986643591),(1261,132504104468526),(1262,8634062630277010899082),(1263,8855504605810728960144),(1264,7084382987553988771984),(1265,8486322025807343861928),(1266,8486484158686758821927),(1267,1085491220020134095),(1268,11142315338119445266446),(1269,1058466322848465038),(1270,1058466323049865370),(1271,62266173752288552179286150),(1272,8597218666330316988586),(1273,76472675527313619245998160),(1274,123709890977992),(1275,8670987648018593210524),(1276,7933032307878446350474),(1277,1139534415280079048),(1278,15201112482629573869600),(1279,102816753819802),(1280,8892344074954157195424),(1281,8892344071655622312096),(1282,16926990841658739207225358),(1283,6125867125761287662362824324538382),(1284,1918659564040838266886),(1285,32340684347767820887670790),(1286,1053947873034969143),(1287,16912392307),(1288,1139531116678127770),(1289,11142090152090762821673),(1291,1666400589322010674),(1292,576517932746989606),(1293,576496490458316832),(1294,1058448728514699406),(1295,1139543212648169641),(1296,4722848400468722704410),(1297,93469629595694),(1298,11806208971389616259089),(1299,13577312601639481630737),(1300,14020088508102268911676),(1301,1139543212648317098),(1302,13577366650333239574576),(1303,119860794843279),(1304,1085481323139833991),(1305,7084252354570109820987),(1306,1058448728581857422),(1307,8670902062582974505095),(1308,16980344949),(1309,121510599155912),(1310,8966135548799899549850),(1311,1058466322848489614),(1312,12885368887),(1313,1859767),(1314,594278926635913260167079264398),(1315,1139531116342493384),(1316,936862535503896711),(1317,968388282987135177),(1318,120410617782426),(1319,8855301946026721869968),(1321,1085497268005109960),(1322,123709622509772),(1323,8892393616749014556841),(1324,995414828620832910),(1325,106115221422129),(1326,1139540460647653546),(1327,113648325292791357617602616),(1328,1693422187086274616),(1329,1135012667066310720),(1330,17833685210871661313736710),(1331,8744770118516458758344),(1332,106115087368352),(1333,132506252378321),(1334,123709421101216),(1335,123709823721632),(1336,139104060383445),(1337,71031291808897980798419078),(1338,1058466322915647686),(1339,139104597319899),(1340,1013430876196315281),(1341,4722884447410435317786),(1342,1139543212648308912),(1343,123709354016928),(1344,9335137971623983227054),(1345,563003285842837578),(1346,10330573020586693541905),(1347,1859799),(1348,8634067138824709456076),(1349,11806479192865420607517),(1350,9335137998014946844841),(1351,626470506329940769437509845136),(1352,1135037413930541228),(1353,1085497268072095913),(1354,13356005721448725102666),(1355,132502963167313),(1356,132505110650929),(1357,15201202598601982222368),(1358,9298244509318241820880),(1359,134702725243050),(1360,12765709902292852490266),(1361,7674777888649368625296),(1362,73450914353572713774268550),(1363,932341891634372743),(1364,1139539913509298381),(1365,1585320400450560032),(1366,105563586428961),(1367,1504317188130594886),(1368,8670987639222433071242),(1369,116011027546259),(1370,76171182131347190535807180),(1371,12765664862997775466522),(1372,132503030800430),(1373,995415378242396298),(1374,1364638521352568854),(1375,53332488683585),(1376,114363102478471),(1377,70730204164734479723012267),(1378,5132029055486026288220689879654604),(1379,5132043903511762050329466895646862),(1380,1085491219147604103),(1381,1089973926577488042),(1382,130307229155533),(1383,1612350795918622790),(1384,1540284404713799735),(1385,8671005660219488985293),(1386,581901340000755290431814746247),(1387,8302025739449415205008),(1388,986403780672577675),(1389,76171182131347187582713998),(1390,1139544312227045589),(1391,1085473625149415592),(1392,8670983144970466771151),(1393,1139544861982859464),(1395,8486488679886492393677),(1396,1053970420540760265),(1397,131953878638650),(1398,15827788350986566361114),(1399,8634058125577939419334),(1400,9298244509318241714380),(1401,1842040971433844776),(1402,9003105611336935686322),(1403,8302025742749024231624),(1404,76473450479738995382894798),(1405,1085491220019650705),(1406,42041724009312574943908858633150136463),(1407,1445725856110149688),(1408,34155954829744963448070176),(1409,5132048863433349210006662137102540),(1410,12953321521),(1411,139104395993293),(1412,563003285842878544),(1413,579425459774628592790428836040),(1414,139102919499930),(1415,1139534415279661201),(1416,1013430326641827997),(1417,12952477745),(1418,792729753094414482),(1419,15033884705),(1420,11437499272096353927190),(1421,1058466873409667279),(1422,1058448727910498350),(1423,111230473644551600941629537),(1424,1139543211977146528),(1425,76473450488742895968469198),(1426,132506990542953),(1429,14020088509202183315548),(1430,626470808782878217314353397921),(1431,132504104468625),(1432,132506990485703),(1433,132506990485680),(1434,1085495067505336465),(1435,576496490189815840),(1436,130305953980587),(1437,599228872371208599905661763719),(1438,106114617417873),(1439,1630361895557636173),(1440,8929205986770719359063),(1441,1139543212648177864),(1443,120409074057373),(1444,1139543212648243401),(1445,1085497267132694729),(1448,1008911880117420065),(1449,8929215044004330766538),(1450,70729023122680671581364238),(1451,8707921672962785812686),(1452,11806479219254303875113),(1453,133603213615274),(1456,1085491220020125856),(1457,131957033582769),(1458,9335137998014946812064),(1459,1139543211104600221),(1460,11806479192865622130720),(1461,626470808782878213465190285513),(1462,927847088569040953),(1463,9335137998013805895825),(1464,1139544862318362829),(1465,1085496717980852429),(1466,12987016787981905428497),(1467,1090001416650145997),(1468,2809984),(1469,11806479192865622065184),(1470,563013732679901244),(1472,3506368),(1473,508942495779250208),(1474,9335137998015416770772),(1476,132502963200081),(1477,576524531696025650),(1478,2744448),(1479,986402131404865678),(1480,1058470169796796589),(1482,1085497266461343889),(1483,8486479672687237652682),(1484,1058466323519676623),(1485,1085496715766096047),(1486,113809252556943),(1487,139104597401773),(1489,4722875446258225831983),(1490,986402131270672523),(1491,1085494517749383337),(1492,106115422871725),(1493,576519582752784426),(1494,1040445877025063113),(1495,1139540462862491827),(1496,1842034374364004401),(1497,1612345298024587305),(1498,1067469673812541582),(1500,1013430876934512797),(1501,1058460275534078091),(1502,1094495119531794579),(1503,9298244509318241714379),(1504,1085485721589465289),(1505,1139543212648243404),(1506,963870384406192207),(1510,916151800327122249307646722098),(1512,8523382166934332252302),(1513,193529079627808),(1514,9335142504363957059756),(1515,1089987120515678387),(1516,842273747645841542),(1517,936862535436583047),(1518,12618090910408166268950),(1519,12987016787981905813536),(1521,990912328974688403),(1522,8892366568210933571752),(1523,1139543758712709291),(1524,9298212923639857995875),(1525,1139531664017686696),(1526,139104530170037),(1527,139104530301109),(1528,8892195431974849224860),(1530,1085495068377948360),(1531,138553498230816),(1532,138553499271200),(1533,134703127896224),(1534,34456525915544702910005271),(1535,12953518129),(1536,4612213001713512677416),(1537,792352656434416219274722344992),(1538,1080969475899916345),(1539,102816082509963),(1540,1058448728716075162),(1541,71032878224385271357874344),(1542,114852675792881974466011165),(1543,12765583798203610259485),(1544,1441220604597805088),(1545,1747432393037717551),(1546,123709890822301),(1547,1040445325121503367),(1548,1819489987075645487),(1549,139104060448981),(1550,120409073991837),(1551,7464798320400752589794369830387729),(1552,316941969865886788397945847837),(1553,1049465718582927530),(1554,9335142504363957051564),(1555,1085463728873414798),(1556,129205167055002),(1558,8892380109248801398926),(1559,932356186829086859),(1560,8486322025257252274310),(1561,896312544523829383),(1562,113259563843727),(1563,120960977551507),(1564,1085463728604979342),(1565,9335137998015013806255),(1566,73753109108664451860971698),(1567,8302025744398694383776),(1568,134704738779336),(1569,71032730812578761746538634),(1570,133603213394067),(1571,932341891634348177),(1572,109413622153383),(1573,990879889489027212),(1574,139104463192249),(1575,9335137995815923720368),(1576,72846303919362302492926121),(1577,12550750355),(1578,109417121813089516040052834),(1579,1085497266528592047),(1580,13872987441720407760952),(1581,8892393621148604694727),(1582,70376529526839),(1583,13651113095330338922551),(1584,1085481323207401670),(1585,1103514961828012178),(1586,576496490458308640),(1587,76170370064718250629636177),(1588,1950085030084952078),(1590,132504104648877),(1591,98416425255046),(1592,4722929486155488034848),(1593,38688024552122086167150614),(1594,67707557569739948162424879),(1596,32644945066119525420056590),(1597,104581012674759272432328730),(1598,1058470171944542378),(1599,13651113095330943262802),(1601,111829918476942290041921591),(1603,131947905540128),(1604,72846414689911934054695119),(1605,11437499272096421175334),(1606,11806425149669825175584),(1607,132504104665261),(1608,1058470170803470504),(1609,72846488530935822803460304),(1610,8486511180284925698087),(1611,9335146996416699236506),(1612,9298244509316563935374),(1613,8302030247448095752349),(1614,1135026960717471834),(1615,995409880751382726),(1616,1049465171377447046),(1617,108207347222536474969292864),(1619,129207784546474),(1620,79170139185167),(1621,113259361722383),(1623,4665484109443757495728421985124487),(1624,111230030490289986723242032),(1625,76170370280882236046180384),(1626,8892344074404871397580),(1627,1085496717980688557),(1629,563003285104230429),(1630,11807051219843796107296),(1631,17531121683048928624328710),(1632,16980475997),(1633,16979435613),(1634,102816149790890),(1636,139104463192244),(1637,4722776346173823598621),(1639,120410080764051),(1640,71335294263840300300902575),(1641,111230030877649032968880176),(1642,8486466157489234174016),(1643,8670951612624236003466),(1644,9335142504363957100716),(1645,792729753027223687),(1646,6862977020473640075402),(1647,3408064),(1648,1139539913509036205),(1649,102816753819818),(1650,1135026963334570077),(1651,1085495068646342832),(1652,9335137971074227364009),(1653,224308023312483),(1654,4612212995665527406632),(1655,12322906976431257542726),(1656,105556874756128),(1658,1139544862251368620),(1659,76473561182699992212930731),(1660,76473413397078220452782240),(1661,1058470170803527855),(1662,869294795721670824),(1663,1053969871657287846),(1664,842274846889312426),(1665,8929278100444950724658),(1666,1753177),(1667,132503030833198),(1668,1139543212312363181),(1669,623994626140594960057253593254),(1671,96768768532615),(1672,72844680538322124993282214),(1673,132503232192687),(1674,139104060317896),(1675,12281716825),(1676,121510599188622),(1677,8633913992795529773222),(1678,1139531664957284528),(1679,1657386792527913008),(1681,139104396075228),(1682,12214345785),(1683,4722884429266077171738),(1684,1085491220020134100),(1685,139104597450987),(1686,1085482423054246044),(1687,11142342363015744405542),(1689,130304208887976),(1690,11585037196439035723823),(1691,1085494515534741673),(1692,990912328639144093),(1694,13355929156955920621615),(1695,138553095626845),(1696,10469777441),(1697,1035927976699158551),(1698,106114885968032),(1699,1499222),(1700,131957033410728),(1701,15034138713),(1702,132505983983792),(1703,129205167022126),(1704,542264285573855104046893105174),(1705,96768768655499),(1706,76472675432724834878128272),(1707,132504104632497),(1708,1085491219280551951),(1709,1892466),(1710,128104850071694),(1711,8634058125027780444298),(1712,102816485163155),(1713,123154966519841),(1714,1013428127618662560),(1715,68009899714159784504950952),(1716,1139543211641471157),(1717,123158188392481),(1718,1540347076943732758),(1719,1080994218401956011),(1720,15235178663),(1721,106115087335597),(1722,128657693171867),(1723,102265051635847),(1725,111225787599529898595065903),(1726,111230473644551595707138096),(1727,13208386729564038815782),(1729,11585257889863609835570),(1732,8744810635517526139046),(1733,130305752514731),(1734,864739512805802006),(1735,10470162465),(1736,138553499271261),(1737,70729023460508926341406892),(1738,4746653365566915461945481910894726),(1739,576514084792098848),(1740,4169428079802851909664),(1741,106113677393936),(1742,869283246352506959),(1743,1080987070233444441),(1744,8855450582408893153424),(1745,1139531662473928842),(1748,842274846687944858),(1749,869295894897623185),(1750,113811198722191),(1751,1139531116342124698),(1752,9335151503315196977336),(1753,9298240006267967209642),(1754,1540279456911376439),(1755,1053968764226060393),(1756,1540284404713701431),(1757,8671005660219421343883),(1758,986402128183541899),(1759,846824135148410040494594981976),(1760,70730204160208885702017159),(1761,109412029908202684592807978),(1762,1035945026109628550),(1763,76171182131347190535807123),(1764,8265073686362818052239),(1765,129205167063215),(1766,981870491076845706),(1767,1008927823371657360),(1768,130302598029450),(1769,927826745054322822),(1771,72846488553454369823391887),(1772,106390084321065885076029457),(1773,1053945129088696492),(1775,139104060448987),(1776,1139543212648308955),(1778,1013431426757615773),(1779,8671005660219421368459),(1780,842273747646120104),(1781,1135040163111411824),(1783,981896331747737756),(1785,1035945575932190859),(1786,13872528067961144795192),(1788,990912328102273181),(1789,16912932981),(1790,1058466323049701515),(1791,8670811983992216232071),(1792,2596433184796258281169245700333590),(1793,279803768429039432424491483185),(1794,1540294300586926102),(1795,1139543211574362293),(1796,6789226075724599910535),(1797,9335142504363957059761),(1799,131951059410991),(1800,120410617364555),(1801,9334966834837874622625),(1802,1085495068646301872),(1803,8080516174183870578843),(1804,76472638732920062094139546),(1805,11437499272096421175318),(1806,8486430115490425069607),(1807,8486484121854260568154),(1812,4746653355894328173782950527434919),(1813,85768014356507),(1815,1630433370859986986),(1818,106114684551225),(1819,1139543211977072800),(1822,12765583798204147130397),(1823,1062225701984066208323351543830),(1824,8855301948225745158288),(1825,106114617442449),(1826,1139531666568167624),(1827,792729753027199111),(1828,1824026575072108616),(1829,747805852612901954708832616486),(1830,1837537373954220104),(1831,1058470171944280203),(1832,1139531666568052919),(1835,7708226811946787223634977770381360),(1837,1094495670428459155),(1840,1914089222441812010),(1841,1139542662824951925),(1842,1058466873409659027),(1844,111829881547431942942285874),(1845,1058466322915647623),(1846,1085487920612253835),(1847,8892389113150192607367),(1848,1085496716705767594),(1851,1013428674152865937),(1852,544755279328478220417351524496),(1853,8486515704233438339277),(1854,101716839465128),(1855,1085473625216540847),(1856,9335137998015349260457),(1857,1013430876934668495),(1861,139102986379445),(1862,1693417239149862968),(1865,1085495067438227601),(1866,1396146124410445865),(1867,13872419971122982297655),(1868,170427993604118),(1869,3911169165217732329512),(1870,1842036576742637608),(1871,1139543212648169648),(1873,1013430876330533009),(1875,986374640459923590),(1876,129206173704365),(1877,139104060121269),(1878,76473487400253688703828142),(1879,139104396083376),(1880,72846414743955678869184710),(1881,16980541533),(1885,1103514962096447634),(1889,842269349196734606),(1891,6493907013966452818001),(1892,932341891634348167),(1893,96768164479022),(1896,932341341542989959),(1897,824254950418817166),(1899,599233708074473546525510582444),(1901,25390246441301327309316143),(1903,119857237680263),(1904,134702188298408),(1907,133603213615258),(1909,139104060399773),(1910,111829881506892948957519927),(1911,1824007880823758854),(1912,936862535504150543),(1915,108203104088588605979025455),(1916,842273747377537158),(1917,15975961310911032246286),(1919,1080963428250927248),(1920,1085484072322023622),(1921,1058466322579603590),(1922,1080969471202172961),(1923,986391133134340230),(1924,9335137998015349399721),(1931,869295894964707473),(1933,1080949679992872993),(1935,869295894763380881),(1936,71032730817082911062605962),(1937,12766200854575686836250),(1938,132504104444049),(1939,76473450479738993033724076),(1942,1053939631262097546),(1943,7342742365850772844723108072390698),(1944,1058470170803527819),(1946,9298244509318174482601),(1949,1085481321395208337),(1952,1058466322848104590),(1955,8301967184405774606478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2542921 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a142f18a311ca1 0x18c27d817b0a8e 0x141fb80930316 0x18e32b814d0552) (w 0x81c05187491b45 0x28438f812d064a 0x29241cb8c1d0d1a 0xaa40318171003a)) (q (w 0x24c0c4818b029a 0xfdc033898b00f2 0x16432b8003000a 0x327202cc0050006) (w 0x18e30f861b086a 0x165c2cc837d1255 0x55c2d88ce28127 0x31841d28cb704da))) (q (q (w 0xc19a834f081a 0x157402c80670b32 0x165c32d819b0cae 0x2082050c65b0336) (w 0x6842da85bd0bea 0x194377878f03e2 0xf9c577868d07b6 0xd3c1bc880d1056)) (q (w 0x16545b18aa7066a 0x1574033898b0b2e 0x882051c57f0cae 0x39a431c829b0dea) (w 0x2d044e1882717ba 0x268c40d8d171032 0x205c411881f103a 0x13b43a58d630fae)))) (q (q (q (w 0x1f2c496868d0e3e 0x2034052c0671316 0x16640cb8d5d1372 0x28c32b82d51abe) (w 0x16400183f70cb6 0x3ac420880a4829b 0x53403f8025101a 0x196c051865705aa)) (q (w 0x2092052c05907ee 0x24b4411814d8982 0x62e40b81898f96 0x8401182ad04a6) (w 0x262c2088a8f07ce 0x2840518cb700ce 0x196c2ae83f700b2 0x72e0528a370cae))) (q (q (w 0x2bf4547877f1685 0x126c6df41d780ce 0x6440ce802d1a96 0xde43008dd70b32) (w 0x19c4c583eb0bf6 0x38220cec55d00b2 0x94c0ce83e71546 0x1d2c49781d70312)) (q (w 0x32dc033898b09da 0x157402c80a10146 0x29451b86570cb6 0x205c0e583f71ac6) (w 0x94c43c818a8313 0xd3c0158029055a 0x262c05180a50312 0x196c02c83f700ce))))) (q (q (q (q (w 0x35aa050c0a10cae 0x283c62c40a380ce 0x3554234840a814b 0x2a40bd83b10a96) (w 0x28c04a8aad014a 0x2cdc3d5812d1046 0x19c4c587d907b6 0xabc32d865707ee)) (q (w 0x80c0da8e408153 0x203403f81711da2 0x340a054c0670152 0x94c70580671bf6) (w 0x9440148153055a 0x28dc10181b5139e 0x19c03f81711da2 0x196c02c86570006))) (q (q (w 0x39a440f41898152 0x205c0cec81d1032 0x19c4c587cb125a 0x195c41180590cb6) (w 0x5641bd82e68397 0x75e033898b055a 0xc0108029139d 0xab40118dc083b7)) (q (w 0xc0e5825303b6 0x2032011c0a900b2 0x2ada0e5c82b03ae 0x16ec175838501ee) (w 0xfa400f819e83b7 0x33240a6419f9922 0x205c411819f0b62 0x1bbc0d081f100ca)))) (q (q (q (w 0x67e3e5892d0d1a 0x205c66981db1045 0x2840cf85b50b7a 0x934415880d0152) (w 0xf6c3c784ed0eaa 0x99c12980671316 0x15740c480230556 0xfdc02c86570cb6)) (q (w 0x208439a881c8047 0x8401483e707d6 0xf6c3c780230396 0x19c4c580a90312) (w 0x38fa011c65b07ee 0x28c6a584ed11aa 0xa41f383eb0822 0x19c4c580d30042))) (q (q (w 0x2a6011865700b2 0x28c1f588d51035 0x19c4c580230822 0x2e2c12981d68313) (w 0x265421a8663055e 0x1f9c441889318ea 0x62424c80671316 0x104405180a907ee)) (q (w 0x205c02c86570046 0x19c4c5818a8313 0x4e43eb418b8cae 0xab4129818a8273) (w 0x9241d2818d143e 0x180c0f083b913c2 0x2a40c48ac10c16 0x1640018067101a)))))) (q (q (q (q (q (w 0x2efa054c0230142 0x28c56484111c6e 0x262c1ce40a3825a 0x6d41fb818980ce) (w 0x80c11982071da2 0xc4e7802902e2 0x28dc051807f00b2 0x8e05080230152)) (q (w 0x23540b48d991119 0x10542098b171a96 0xfdc033898b07d6 0x2082050c80d0046) (w 0x207424f82c912ae 0x2a6a051c3f7102e 0x262c58b8d4b07b6 0xbba054c3f700ce))) (q (q (w 0x12c65b85b1048a 0xee40a183a51dbe 0xf9c5298259003e 0x1640018ac90efe) (w 0x28c054802300f2 0x196c32b855d0142 0xfdc58b8188803f 0x3b4c10182071d86)) (q (w 0x16400189cf0052 0x1e400f81711bfe 0x2c2c57b404b8046 0x357c02584131586) (w 0x196c1018ed10006 0x1e400f81711bfe 0x16ca00fc0590046 0x1202011c3bb03c6)))) (q (q (q (w 0x195c13c404b8e96 0x2bfc4804059855a 0xa6203cc2c9093e 0x293a050c00300fa) (w 0x17b433b40a382a6 0x196440140a9863e 0x1a5c1ed87ab1bea 0x21fc24f87fd0c6e)) (q (w 0x2e446d941698f7e 0x62e55988428313 0x63641288d91041 0x175c3048cd10385) (w 0x101c73883950baa 0x2b6c5ad855c833f 0x6f451a823712f6 0x4b43378bf68397))) (q (q (w 0x286441d41d7865e 0x7863498c7083b7 0x17a0f1cbe513e1 0x6f40c4405f8286) (w 0x79e24c89688313 0x37e2124c4851e41 0xb1459b424d8a0e 0x28042a6426d841e)) (q (w 0xd0c24c848284e3 0x27247098cf884f3 0xa6603381bd19f6 0x16440b7823307b9) (w 0x75e11b81d682df 0x36d214dc3f51975 0x6f454f42a9893e 0xb1652c854e8557))))) (q (q (q (q (w 0x1822177c6ed1685 0x64468d437b9a2a 0x5ec167438f82a2 0x136c00d4395836a) (w 0xfa402b89ce872f 0xe765798c6480af 0xdb42508289128d 0xc84475866903a6)) (q (w 0xf6c38a87cd1182 0x80c2ba83e6875b 0xbbe1778e9e8763 0x23607a808d0a75) (w 0x31821d8c3b10c15 0x5d46ff43bb869a 0x124c15e895687bb 0x10362fe89f0880f))) (q (q (w 0x6e164849f0035 0x13b2215c6730c35 0x127c6c64439938a 0x96c219861e88d3) (w 0x1e143c386a30dbe 0x61c2f685d10f16 0xdac01f801303aa 0x1bbc6bf81f51222)) (q (w 0x24b43e788e70d1a 0x154c5d583ab0f96 0x2424235864c830f 0x2df212dc41113ce) (w 0x195441144338c6e 0x12065c68cee88e3 0x4c4254c5110a95 0x154c35e44c1825a)))) (q (q (q (w 0x2d2453884b48a93 0x16f40bc44b58ba6 0x14943a986b50d02 0x15d62de86948a4b) (w 0x307a2cac507024d 0xd7a2cbc78f0ebe 0xb4c5ea816f0cb2 0x1cea2d1c55f132e)) (q (w 0x352c1b88c5101d6 0x182c67383eb0a62 0xa4c32282d30336 0x195440b83670992) (w 0xb8c032832b00ce 0xcd45334371998a 0x1db437b45d18bc6 0x18d419582af102e))) (q (q (w 0x2ea46e5837119ea 0x194c07543718caa 0xa84381874b0906 0x244c764880f093e) (w 0x7f41b882e904a6 0x205c66281bb055e 0x195403383670656 0x55c32384c886e3)) (q (w 0x17566d4818f05c6 0x33142ea83710405 0x33da1b8c32b1752 0x8a40ab8b5b0c8e) (w 0xdc61b88237045e 0x30a40268d710d71 0x52a2eac1bd05ce 0x175400484bf09f6))))))) (q (q (q (q (q (q (w 0x6f408f8c530532 0xdc43418cf51852 0x8bc0ab8cf9046a 0x23c440d4299846e) (w 0x12fc4f98d9e897f 0x8d43f089ad1b9e 0xba467c8327025a 0x55c14c8237051e)) (q (w 0x1db40b145d5845e 0xdc42ea85d11bbe 0x192c1558237102e 0xa6414782e901ee) (w 0x7dc563822f02ae 0x55c14c8a9f03f2 0xfa214cc237045e 0x372410182ab8af6))) (q (q (w 0xa4c3418d75023e 0xcbc32f85a313fe 0xcac0338acb037a 0x3a2a2e8c3710532) (w 0x66c32f8157189e 0x6f466c85d11c2a 0xa6419580671596 0x313c34145d186e2)) (q (w 0x381c4c781628bab 0x175440b814b0842 0xa4c07b8683023e 0x336419785a313fe) (w 0xcac0338acb037a 0x197c2e883710532 0xb3a0b1c37100ce 0x19c1b88163036a)))) (q (q (q (w 0xa666cb881a82c7 0x19c167815517cd 0x19c0ec8d7286e3 0x127c348880e8b47) (w 0x19c41b88170c6a 0x5540338a688ba3 0x1a144ef8d728bab 0x10022ebc15100ce)) (q (w 0x175c08f85d10e92 0xbac17385d5028e 0x31b41b881630b46 0x373c2eb437180ce) (w 0x58c1958c8f0476 0x168c17585d506e2 0x1f2211dc0671382 0x2e8c40e437180ce))) (q (q (w 0x203440788210eda 0x10060338163102e 0x1f4c0fa8a0b103d 0x197c1f3862100ca) (w 0x3419e80eb1a5a 0x3d424180c90196 0x1b243a58a8501e6 0xa8c380870312aa)) (q (w 0x2074383849f02c2 0xd9c40787f30fae 0x205c0968145101a 0x36200806702c6) (w 0x341968a8114d1 0x360b180670802 0xa4c14584c90cbd 0x51c064c32d14d2))))) (q (q (q (q (w 0x322006c067001a 0x9ac26440c980ce 0x16040ed40cb8c8e 0x26b464a888d1122) (w 0x76e033836681e7 0x1f5a264c00d1035 0x1a6450c857f1d26 0x100440681610992)) (q (w 0x55a2d1c163102e 0x3a4c195819b1502 0x168c3f445d1848e 0x100411d81630ba2) (w 0x2340f94401902a 0x1c0c4aa86c9125e 0x263c15e82a30e02 0x22429d408d82c2))) (q (q (w 0x1c0c364892f01ea 0x2344c782bd0546 0x4b4200881d02c2 0x346a580c9101a) (w 0x22626481db02c6 0x120c3a687051d31 0x22440e81610686 0x205c0068d4b101a)) (q (w 0x203a006c1db02c6 0x36006808980ce 0x14ea046cc251bb5 0xcf467f40c98d32) (w 0xa84381874b0906 0x3d67408ddb04a6 0x376c67a862519b1 0x16bc21c857c8803)))) (q (q (q (w 0x10043298acb189a 0x63c0cd80f5135a 0x19c120832b055e 0x1a0c26d82988803) (w 0x26b40ab812d0526 0x1d143af4299828e 0xcc38888d10a76 0x1fcc15e8e011032)) (q (w 0xcac04b809f1036 0x5044d6808d0532 0x10040ab80cb1046 0x4b40a38d4b06ce) (w 0x205c0b1800d0112 0xcaa046c23b00ce 0x55c04682471502 0x51c6a583670802))) (q (q (w 0x19c11d8163102e 0x1472046c089001a 0x206c40c87c50ef2 0x205c0a584d7131e) (w 0x234096808902c6 0x1a0a04bc8231a96 0x27e31a874513fa 0x3d204bc0cb012d)) (q (w 0x164419582af031e 0x205c04b81570486 0x34044823b02c6 0x25e03383671a96) (w 0x348c695825b1659 0x3404b8653096a 0x96e27d8ac481eb 0xa6638287070541)))))) (q (q (q (q (q (w 0xd2200c49f0905 0x150c4a78383003a 0x1d34200833d19fe 0x12cc34085fd0532) (w 0x2a041958beb051e 0x224046881702a6 0x25c006806706ce 0x8ec07a8ddb04a6)) (q (w 0x3d46ed8ed702c6 0x8ec0b180670ca6 0x1db4452401d801a 0x22400e881704a6) (w 0x192c2d88b52806b 0x13ec53b8ddf01ae 0x20645bc8e04812f 0x194c41180970eda))) (q (q (w 0xd9c01a8ddb05ce 0x19c11d8163102e 0xd600e808d001a 0x4b440d88e511e1) (w 0x7401a8d4b011a 0x4cc04f87ae803b 0x135c1b3881b0fe6 0x208c1578089102e)) (q (w 0xa4c34184db0196 0x29a454089ad1a96 0x58c00e832d00ce 0xd453d8818806b) (w 0x32c4118817135a 0x27fc0b180f71502 0x29a4149868309b6 0xd600e832d00ce)))) (q (q (q (w 0x15f430e834d0df5 0x3476f8177129e 0x14c79685af06e2 0x14447558ce313fe) (w 0x1c2c1498a770d06 0x29a4540832f0326 0x58c00e832d00ce 0x1894631400d806a)) (q (w 0x1e54590401d8186 0x207a01ac4fb1c6e 0x17540ab408d895e 0xcbc565826b0326) (w 0x19c04682e7065a 0x55a046c1a11316 0x1a5c42040978326 0xbaa04fc98b00ce))) (q (q (w 0x117c41b82e7003a 0x20440d0898b00ce 0x262a065c81f0356 0x195456540898112) (w 0x3d64c5800d00ce 0x32ac79181610edd 0x13ec5e0881d1032 0x384c053865909b6)) (q (w 0x90c6ab865517d6 0x3d4647832b040e 0x3417382eb01ee 0x262c0a388111312) (w 0x6ac04680cb0112 0x2264c781a1103e 0x23603283e71955 0xa840b0847b06cd))))) (q (q (q (q (w 0x203c49d82bd053e 0x19c04681f10dd2 0xc9c6d88247040e 0xd444fd40cb9316) (w 0x5841b3881d14aa 0x19c407829f0542 0x3413d40f59316 0x32ac40e83570ca6)) (q (w 0x1c044aa81f111fa 0x19c40782bd01ea 0xb82099c98b04a6 0x204437e8e2b1286) (w 0x32c099826901ea 0xc9c10382471b62 0xaf453b8819028a 0x262c0338253101e))) (q (q (w 0x2dc2065c98b1aae 0x39f419640f58a1a 0x263c04480f50196 0x262c121823d1dc2) (w 0xdea065c76d1312 0x3b5a07ac3350bba 0x262c0338275132e 0x58450241338516)) (q (w 0x3854655880f103a 0x1db432982d30336 0xa2c4c781470266 0x19c197832b055e) (w 0x94c04481e51316 0xf92065c9890196 0x195440b41338822 0x10b455e41779046)))) (q (q (q (w 0x20744078c3d11fa 0x205c33e8921040e 0x2cc41a7837506ce 0x2bbc12d833d0696) (w 0x13ec065808900ce 0x14344c5894f0a12 0x26244c288151312 0x2341c28b548327)) (q (w 0x2954620837312b6 0x16f42ee8ddb0d06 0x3854301860d040e 0x7942088ea313ce) (w 0x20544c4898b0196 0x1964060423b8326 0x279c1be8e4513ce 0x26240c9823b102a))) (q (q (w 0x64e0338c6c8183 0x376a060c0c1131d 0x1954006423b8c9e 0x183c66442759316) (w 0xa3e21385a884f7 0x154c0fa877b0b4d 0x34744c5429982c2 0x262c0338cfc85a7)) (q (w 0x2fbc56f8bef05c3 0x194c4e843279316 0x2ec14a8367055e 0x205c57a842d089e) (w 0x2fb453b85090caa 0x32c03381570c8e 0x263c19385df1316 0x2ee4c480c1078e)))))))) (q (q (q (q (q (q (q (w 0x207a14ac2d31311 0x3044c48e2b0a4a 0x221415e843c85a7 0x19c1698839110e) (w 0x2042169c5bd1316 0x313c16983279bb6 0x136c27d85110cfa 0x177c06581e5052a)) (q (w 0x208c170898f1312 0x5e440c42958176 0x7c43738387103e 0x3041e380891956) (w 0xa5412382070b7a 0x192c58142d39316 0x13ec53b854714aa 0xe240358c78869f))) (q (q (w 0xb4c428884b0fba 0x1c9c6ed8157069e 0x177414a8207048e 0x7944c585bd0bbe) (w 0xf1c4c480cb0112 0xa5605d898f0182 0x32c0f2864f064d 0x2cba169c0bb1312)) (q (w 0x3c8a193c98b028e 0x1b9c4c388191c56 0xcac1038cab03e2 0x136c27d86511d56) (w 0x1a1460d8681135e 0xc9c06083c70112 0xb4c4c58989131e 0x153205dc0bb052a)))) (q (q (q (w 0x262c0358d591b36 0x97c6ad42958a56 0x1184544884885a7 0x17741f58683051e) (w 0x2e9c6278ce70b7a 0x207c1e385911526 0x208a147c98b0486 0xa6419b8819004e)) (q (w 0x20442de832302f2 0x7946ed8eaf01ea 0x207c0a883c70196 0x5840fa86e7070e) (w 0x2624060828f103a 0x263c05d8243101e 0x9e044898b00ce 0x9c19185090529))) (q (q (w 0x262c12180c101ea 0x9e4c480bb131e 0xa4c196824b0655 0x2264d6898b02ae) (w 0xcaa013c0270ed9 0x29f43b640bb8516 0x2cc406840c1804e 0x29ac5c28b6b0b1e)) (q (w 0x13ec288894f1dc2 0x34ac1238bef1836 0x5540f285d31a46 0x2624060898b004e) (w 0x1c0c216804a8197 0xabc14582a30c66 0x3464c58817065a 0x16b45cb87750e5d))))) (q (q (q (q (w 0x194c3bb80d10aa2 0x1d1c411864717de 0x205c00680db15d6 0x185c30e8d650926) (w 0x14444a787591ace 0x136c28684fb0a12 0x51c04f802702aa 0x3040f280cb1dfe)) (q (w 0x3102068c98b1312 0x29e4537868314aa 0x3bfc0a380d10a96 0x262406081e50196) (w 0x196400640c19316 0x1d1a0bcc98b01a3 0x144406d8617093e 0x208c40b875909b6))) (q (q (w 0x194c32c8a770d06 0x2bac0aa81e50112 0x27c0b0877702f2 0x226065845f0182) (w 0x1db40ab823d05dd 0x262404480271316 0x1db412182ee8113 0x9c4c580891312)) (q (w 0x38a46c44027931e 0x262c013880d00ce 0x343c01584908113 0x262c11b806702fa) (w 0x2cea04fc027101a 0x10445448083186a 0x188c19c854710ce 0x354c32889b712fe)))) (q (q (q (w 0x51c03382750f06 0x63c342832f028a 0x263c341829305c2 0x262c013880d0656) (w 0xb84674876c8107 0x262c013880d0656 0x262c1958e8b0106 0x3b7c57489ee8107)) (q (w 0x338c2cc809f00a6 0x58c32c818b13fe 0x262c013880d0336 0x15cc044409f8516) (w 0x66c0ab809f08da 0x51c177860b0c12 0xcac03389c1028a 0x203419785430a82))) (q (q (w 0x20c27d898b004e 0x1db2041c76d131e 0x9c4068083046e 0x25e440640279316) (w 0x2266448acc8107 0x27e2f283b912b5 0x1a34013c0271311 0x2372065c7050183)) (q (w 0x1ad42d287b90ce2 0x55601383890f9e 0xd1436f836f0901 0x2eac0d78cbf0dc2) (w 0x9c3e687710712 0x218c219886482c7 0x1814678417990d2 0x6be202818b9026)))))) (q (q (q (q (q (w 0x395a125c50d04b5 0xc7c16082c70b96 0x96e3958bb1004e 0x204c41287291021) (w 0xa3e013871884eb 0x227a14ac02709d9 0x328c43242999b6e 0x97c15881b085c3)) (q (w 0x1ac70e41b1830a 0x1de42b743278f36 0xd3e01384ab18ba 0x206c38884ab097d) (w 0x91c096814706a3 0x195c411436f9956 0x9ae135882286f7 0x208a1c1c6491045))) (q (q (w 0x18cc41143b98c8e 0x109e48988228803 0x208a21cc60f0abd 0x18ac411443d8c4e) (w 0xc960138324889f 0x9da18fc027063d 0x191441142778c1e 0x1186013866a88bf)) (q (w 0x199a240c0270cd9 0x9c33444af804e 0x111622288228967 0x208a228c60f08a1) (w 0x18bc411444d889a 0x135e31488228993 0x17ca276c0270bed 0x9c33a4509804e)))) (q (q (q (w 0x1496013867a8a3b 0x14e229dc0270be9 0x183c32f4539804e 0x9ce13988228a83) (w 0x17e2190c0270641 0x11244114543804e 0x14be307852e8893 0x15ba2aec60f0ab9)) (q (w 0x9c44d455f804e 0x15ce01388a48adf 0x25022c8cadd1045 0x1b344114599804e) (w 0xf6e01383da8b47 0x1f322d6c0271161 0x9c3e545af804e 0x174601387ce8b97))) (q (q (w 0x2d4a2eac0271179 0x2ef441145d78c1e 0x17ce01387d08bd7 0x31ca27fc4ff1045) (w 0x325c41145f5804e 0x114e30784528bef 0x236a2fcc0270e79 0x311441145fb804e)) (q (w 0x180601388dc8bfb 0x37aa301c60f0c9d 0x183c5ea46058c1e 0x168601385a08c1b) (w 0x1f1a30bc0271051 0x9c47f4621804e 0x189672d88228c47 0x2442313c0271205))))) (q (q (q (q (w 0x9c23c4629804e 0x18ae013891c88f3 0x247a2e6c0270b99 0x9c28f462f804e) (w 0x18ce01389388a3f 0x1c22321c60f1391 0x9c25b4645804e 0x191e3078a5e896f)) (q (w 0x25721a0c60f0681 0x183c06b46498c1e 0x18c6318882281af 0x2492326c0271841) (w 0x183c5e6464f804e 0x194e01388ea8ca3 0x265232ac0271819 0x9c3ef4657804e))) (q (q (w 0x199e3078eac8cbf 0x2dda334c0270ec1 0x1eb4411466b8c1e 0x162601385888cdb) (w 0x208a339c0270f69 0x9c3cb40b38166 0x131e01384c68ceb 0x137a034c02700d1)) (q (w 0x9c53d44df804e 0xe8e30783a28cef 0x2cda33dc60f1595 0x9c503468d804e) (w 0x1a4e57a88228d23 0x349a34ac60f18c5 0x9c3db4697804e 0x1ae601389728d33)))) (q (q (q (w 0x86a35ec027121d 0x9c5d5421b804e 0x1b3601386fe8d8b 0x31ea370c0271805) (w 0x183c46146e78c1e 0x1bb6013899a8dd3 0x219a37bc0271aa1 0x9c24d46fb8c1e)) (q (w 0x1bf601389308937 0x32c2153c60f054d 0x9c6be46ff804e 0x10be307842e8e03) (w 0x1b0a383c60f1a05 0x9c5c546c3804e 0x1c6651e88228e13 0x4ba167c60f059d))) (q (q (w 0x183c4cc412f8c1e 0x1cce013882e8e5f 0x208a1e7c3cf1045 0x1f04411473597da) (w 0x1cee0138cca8e6f 0x2f1239ec0271435 0x9c5104745804e 0x1d360138c588e93)) (q (w 0x14da3a9c02718b9 0x183c0534537804e 0x19fe013867e814f 0x208a38bc0270e2d) (w 0x9c13645138a26 0x1e6013807884db 0x208a3accee71045 0x9c187476196b6))))))) (q (q (q (q (q (q (w 0x29601380a4861f 0x208a054c0270151 0x183c75d4767954a 0x1dbe3078bd68edb) (w 0x208a09dc0270275 0x9c4e945058a0a 0xe5630783948ee7 0xeb21cec0270739)) (q (w 0x9c41343ad804e 0x61e01381868eeb 0x3362013c0270b2d 0x2fbc41145978c1e) (w 0x8ee307823a8eef 0x183e4308f2f10b9 0x22523bcc15113ad 0x1ecc175477b8956))) (q (q (w 0x2bb414a45fd8bfa 0x261c2e5478389ca 0x1e1e31b84b28f0b 0xb7a3cac2b70e79) (w 0x3fc27283010b42 0xc06164868c85bf 0x16862e885531cc1 0x169a3cbc86f10e2)) (q (w 0x174435a86cd1c3e 0x33e06781288f5b 0x213a3d7c3db0e29 0x13b23dac8510bf6) (w 0x1ede410881b11ca 0x207440f89a11a79 0x312c08c81268f73 0x49e2c08d7e8233)))) (q (q (q (w 0x21444278ef71061 0x1f061ff8e028f7f 0xa9a3e2c4db0abd 0x20ca3e3c83304be) (w 0x1f2643088631dee 0x16b23e5c25f0e91 0x11c2349c6930c6a 0x20323e6c49108a6)) (q (w 0x11742eb47cf8dc2 0x259c2d7445d899e 0x1f4e103890a8fa3 0x1cf23ecc1431ced) (w 0x11c41b347dd85ee 0x1ff664d854a8fbf 0x2d44404c4990abd 0x1f8c42f452b8a56))) (q (q (w 0x8fc11e8b511012 0x13ec28384db040e 0x25c42ef88171666 0x356c684423d88e2) (w 0x177c11e86849047 0x26446b5423d8c06 0x8fc4114827825a 0x16b2413c603104e)) (q (w 0x209c535854f0926 0x177c340863508be 0x290222fc603025a 0x117e22f812d1322) (w 0x217a413c4350e11 0x177c3428511069e 0x1c5c411482988be 0x180c22f88290572))))) (q (q (q (q (w 0x15ac47385d08e2f 0x64e0c987169047 0x217a38bc29718d9 0x278a414c68d0a56) (w 0x205a415c151036a 0x12ca295c4710a56 0x18d42d788c1164a 0x1a14340846b14d6)) (q (w 0x20be38b8a410bbe 0xa5c4bb84db0a55 0xef43048717047e 0x20bc340846b0a2e) (w 0x177c0c98685047a 0x20a440b452b8c06 0x81c11f852b08e2 0x20bc28b83bd0c12))) (q (q (w 0x1a1434084db08d6 0x117c0c987170c06 0xbba0c9c5df047a 0x5414f423d846e) (w 0x350440d40158542 0x1bac0968612847f 0xef624c89568543 0xcb41578471102e)) (q (w 0x20846ad881d025a 0x145e3c8880c88bf 0x58464580e70549 0x11ec12f80c10e0a) (w 0x205c21a8ad081cf 0x1d2c40c881101ce 0x23f423d40e7852a 0xcb4103867b0342)))) (q (q (q (w 0x1bbc073800d065e 0x4b422f85170182 0x141c033880f0542 0x144437585111036) (w 0x1d1a22fc13101cf 0x3fc06d875101e2 0x359440b800d1022 0x20646c787f3083e)) (q (w 0x4b427d850d014e 0x19c40780e709b6 0x29e073823f08be 0x49414680b904ed) (w 0xaf443f40e785d2 0x3fe4e685ae81e3 0xc82092c4e30b31 0x1ebc18f441f8572))) (q (q (w 0x1fdc5198868863f 0x145e2df85a08a1b 0x1a82295c4db0d11 0x23d22ccc2b90932) (w 0x2442a345df8f82 0x184e3ba885e8123 0x143628687f7108d 0x209238bc4db11e9)) (q (w 0x18aa3a3cd3f12c6 0x1f45ce880d1c1e 0x2564198475180ca 0x110c20580908f23) (w 0x204c2028b828123 0x1e646ec47c19042 0x86445a4799945a 0x1f9c446884d1122)))))) (q (q (q (q (q (w 0x23d4377883b111e 0x100c3cc42198182 0x1f9e20187d48f33 0x203c40881611631) (w 0x1fde2d7893b103a 0x18a4060832718d1 0x1a8c17c82fc864f 0x97c07d80f90c2e)) (q (w 0xbe60ad815f0f96 0x72217ec0db1d31 0x22fa0e4c20112de 0x1de43f742018cb2) (w 0x20a657983208ef3 0x194c2b28d5b1039 0xaf417e82a91c0a 0x304382829706ce))) (q (q (w 0x1ae2154c2950e96 0x1dd22b2c81706ce 0x1ae640b881b11ca 0xaa640b849f0551) (w 0x283c12980ff0c35 0x6243b082e70aa2 0x209447c881f120e 0x20be408882103ca)) (q (w 0x20bc2a283db004d 0x208447281570fae 0x8dc11782350452 0x1b9a013c81b040e) (w 0x6c45bd47858f0a 0xbba0d8c2f716d2 0x20be15c8325040e 0x5c47278f0714e5)))) (q (q (q (w 0x167412786c49067 0x187c19e89c6906f 0xfb429c48438ad2 0x135461b81149097) (w 0x23ec50e817c822b 0x216e396827682fb 0x203a433c4cb0d09 0x29c0338a0f0d52)) (q (w 0xf6c2af88130f56 0x21e626d84ab157e 0x204a43ec1511815 0x319c45348838272) (w 0x1d7c064875b0abe 0x346c406488787b6 0x226e15b87dc9127 0x21043f6813f0fc5))) (q (q (w 0xc6c2ef413f90ca 0x1bc03686a28637 0xa0414488268bbf 0x15a41b484ae8513) (w 0x2be469143698b0e 0x7060e08a2a8ad3 0x12022c3cb390d09 0x8cc30546a38b02)) (q (w 0x192660286488467 0x2032413c553113d 0x58417e48a19b56 0x2296184891885fb) (w 0x264a454c5e9134d 0x37cc39748b1869a 0xdec1cd800708de 0x23e2237c65b1a8e))))) (q (q (q (q (w 0x1d406c48bd87d6 0x14c61840d980ca 0x1f41cd87b10006 0x143431047b188de) (w 0x1ec45c7450d8262 0x2e3a3d8c07d0736 0x1a94617857b005e 0xe6c001807d0f62)) (q (w 0x1f620286fc805f 0x210441d8b750fb5 0x1f5c513881c8af7 0x195442646fd9042) (w 0x1ec634588951002 0x20066de80750a89 0x48c5dc8463187d 0xe6c27e888309a2))) (q (q (w 0x4b46de804700ea 0x36f403a8d8f1002 0x27d44a488b0808f 0x13f46c74123805e) (w 0x1344071854c88c7 0x4b4023880108c6 0x11e6de80750736 0x256c40787511039)) (q (w 0x48c237839b000e 0x2072071cdbd0db2 0x1d44078e0f0c56 0x20346de80650246) (w 0x48e36c846f005e 0x48c578844f0909 0x27d422880e306ea 0x13ec27c84f71292)))) (q (q (q (w 0xe6c26c80070db2 0x1b644fa89491496 0xbac10c40e38736 0x1d478083e107d6) (w 0x15742428443009e 0x112426a84db0cb2 0x36f402380e30736 0x48e237802f101a)) (q (w 0x3643d887e70fad 0x13c03a82eb0432 0x1bbc07180471b7a 0x12141ed87bb0182) (w 0x1124017880d0aba 0x167a03ac46f0736 0x3043778691040e 0x2e9419d807505d6))) (q (q (w 0x12140918e190696 0x135426d86590aba 0x194017880d08de 0xe6c2248dbd009e) (w 0x13e1cd84d90886 0xd9c24f86691035 0x11bc40b80e3008e 0x36ea023c39b009e)) (q (w 0x134029839b1352 0x32ec412404f808e 0x291c03ac81b0fe6 0x1a941f585310886) (w 0x4cc42a88ad07ca 0x4341cd80031cda 0x110206cc047009a 0x29943a08347001e))))))))) (q (q (q (q (q (q (q (q (w 0x1d2c10988170d56 0x11c4140825d03a6 0xc3c14a85890c52 0x6ac0b087cb0baa) (w 0x207c40e88111042 0x13c06c84b9101e 0xbc406846f0072 0xe6023811301ee)) (q (w 0x13e023810d047d 0x43402784131b1d 0xe6c023804d07ca 0x20943b1881a809f) (w 0x187c2168a4715c2 0x15442de8bb501fe 0x97c40f84850b6e 0x3dc017880d0f96))) (q (q (w 0xf941f588ad00a6 0xe6c237880f009e 0x204408687f3009a 0xe46ad80470226) (w 0xe634e88a6805f 0x11e10a806b03e1 0x15bc14a86150095 0x12e15e80db0ea6)) (q (w 0x1361ed871504e9 0x13410382170329 0x1e0413a404d80ce 0x194c54c8728809f) (w 0xf6c38a849f0592 0xc2416386aa80a7 0x1c5460886210d1a 0x1dc61c40d987b6)))) (q (q (q (w 0xc5218c4281c7 0x360c40c40ff80fe 0x2fac28888131022 0x43606086bb04a6) (w 0x48e15788830315 0x436033810d055a 0x13e03382af009d 0x94c2d789cd0299)) (q (w 0x43402782ad029b 0x6dc32e881700ee 0xf6c38a800319ae 0x3fc010817100fe) (w 0x54c0918058809f 0x5c403b8067009e 0x8607f80050042 0x1c544128b691021))) (q (q (w 0x19c40982c907b6 0x842b48883009f 0x1fc03b80670aba 0x861bd80ff0cb6) (w 0xb2400d8a611049 0x3fe1ed87ab09fa 0xe1440a80eb07ad 0x1cfc07f8d770e5e)) (q (w 0x205c4098005052a 0xdec32d865d0042 0x3fe033806500fe 0x4360b88d1105cd) (w 0x196c2ae80d70311 0xdec0ff810d0146 0x1dc01080ff037a 0x162010c17100ce))))) (q (q (q (q (w 0x3a3202cc203012e 0x13443088690c6e 0xf6c3d5804d8c8e 0x29dc32e865b06f6) (w 0x337402c82af0526 0x5c403380050006 0x1eac033804c812f 0x29dc066804d87b6)) (q (w 0xab432e837b0eda 0x1447d80970cb6 0x25e0b8802100ce 0xd74016809d14d9) (w 0x143204ec5e7066a 0x27456a83f711de 0x337402c80a3040e 0x80c03380050006))) (q (q (w 0x23ec32e8a430cb6 0x27604b81710042 0x207440a849f0be5 0x22b41ed878f19a6) (w 0x1a044a785bd1b16 0x1db440b809d17d6 0x814156865d06f6 0x337402c8153040e)) (q (w 0x196c10180050006 0x5c401088fb012e 0x3a2c0538cf0812f 0x19741bd804d055e) (w 0x19c32d8097055e 0x337402c8203040e 0x5c401088fb0006 0x17fc5ab404d800a)))) (q (q (q (w 0xdcc01640978822 0x2762a7825906fe 0x25c04e812d009d 0x1974101865b0aba) (w 0x8402688fb06f6 0xdc657404f82e2 0x1dfc2d88a52806f 0x15a402740cd8266)) (q (w 0x80c1028097019a 0x1341bd865b0aba 0x294a027c1710042 0x151c22e85b11696) (w 0x25c20e8036812f 0x196c0718153040a 0x1640278e6f0cba 0x23ec002800319ba))) (q (q (w 0x1341bd81710042 0x13f40a4809c806f 0x197402780370586 0x84033804d01c6) (w 0xc041fb403782e2 0x841018207009b 0xb2413a404f82e2 0x1661ed871500ce)) (q (w 0x16432d8cd508d1 0x19c0278883122a 0xa40698203040e 0x23ec01b80e1102e) (w 0x3942014c1710042 0x4b422f84c114de 0x81c014804d00ce 0x860b880210406)))))) (q (q (q (q (q (w 0xa616d804105b9 0x1d2c202887f0a4d 0x126458482950e7e 0x386c18c82da806f) (w 0x16bc060893b0d76 0x23042d7404184be 0x13e0c385a0809b 0x1661a189cb0529)) (q (w 0x364204bc57f0ca5 0x23c204ec4db0d0a 0x158c30d40cd8956 0xf4c1d488f481af) (w 0x38614a873f07da 0x1d4a07fc4e10d1d 0x21fc41280a71472 0x11c4033880f057a))) (q (q (w 0xaf4329410d8956 0x15fc74988208247 0x28220b8c65312ae 0x24a0cac1a30352) (w 0x2fd451d8243129a 0x24ac5b082710962 0x4b472140938822 0x144402680a4836f)) (q (w 0xf0402484710cb2 0xabc0ab88210522 0xcbc196822f046e 0x4b40db8d8f12de) (w 0x206a024c10d1036 0x29e2086c05f021a 0x1162588a55008a 0x1142a5861d0785)))) (q (q (q (w 0x43411f812d008b 0x379449b8370821b 0x15146c7812d182a 0x2082024c049021a) (w 0x2d8424982bd05ca 0x4342a280490a96 0x126033880f025a 0x4364058169100d)) (q (w 0x22420b4c4ef0d1d 0x347c40e41b79e36 0x6f63bb85bd1ab6 0x7fe74a8e9b0c35) (w 0x1bac098805f1105 0x29441040498092 0x80e79d880c814b 0x2032102c07b1019))) (q (q (w 0x203210cc0650c56 0x8e4406407380e6 0x2a605484b2845f 0x8e602a84cd0749) (w 0x53c29981d30a49 0x300439285090a76 0x1422121c63f0b92 0x90c1ff85290ce2)) (q (w 0x1eac15d82b3095e 0xf6c32989750f1e 0x2032121c4990b96 0x2a5c32941d783ae) (w 0x78c0e2425d91e2 0x9720e2c9f1071e 0x4c2fd41e3857a 0x61450940118022))))) (q (q (q (q (w 0xa465d4880c830b 0x1bfa0dac1b51019 0xe5c2af42938afe 0xb0e339880c8577) (w 0x2042163cc291019 0xaa440c42db8dc2 0x2062172c80f05bb 0x205c40e88150be6)) (q (w 0xfc439188c48633 0x259c49988c709ce 0x16bc2e8855f11e2 0xdc61e68a9486bb) (w 0x8a6033822910f9 0x35821b9ccfb1019 0x81c12e437f820e 0x10143508820871f))) (q (q (w 0x8b441543979026 0xe6e1ff88f0845b 0x55206ccc1301b1 0x2064412881f086a) (w 0x6c20aac8171342 0x172c4a183db0e2a 0xb6e20d82da8363 0x21f21d4c499096d)) (q (w 0x1604121422b8456 0xf0638880748487 0x20441e1c2f708f1 0x5636b801487a7) (w 0x2bba1e1c3c31049 0x1dd428543d7993e 0x894201887a87e3 0xfde24c850a844b)))) (q (q (q (w 0x100e28881430f4d 0xfb61f684eb0a71 0x1acc20dc4a30a6d 0x5215fc3ed057e) (w 0x107617982f10446 0x110632c8809102d 0x112627d89231d05 0x11464fa89491759)) (q (w 0xd361a6840f07c1 0x103e27483031761 0x106a20ec41d083d 0xb64152441b87da) (w 0x13ec217868288bf 0x4b43d38882885f 0x11a63d6879688c7 0x212a237c7af105d))) (q (q (w 0x53c359872509d2 0x129c2e744858606 0x173a251c78f0942 0x1a745ef8aab0942) (w 0x24f420e43f587ea 0x20f412f87e30572 0x24ec1ed87151132 0x129c2e6441d8b5e)) (q (w 0x13840f0875b0942 0x169a257c3db0f76 0x1f620d3c1a703aa 0x1d9454441d58926) (w 0x35a2258c50309f6 0x1774288871b066e 0xe9c2e08508896f 0x134626e86de899b))))))) (q (q (q (q (q (q (w 0x9621e7ca8d079d 0x17c0a1841914de 0x263419d405f8a22 0x316c49341438812) (w 0x253c74144198ba6 0x136c1f58b1a89bb 0x203224dc6ed0936 0x1e34099407780ee)) (q (w 0x23d2270c4111932 0x128e1ed869d0946 0x2a21d7c3af0a11 0x150a054c2c10c82) (w 0x124c1f58957063a 0x4b428884a90a9a 0x88c19242c18b02 0x76417744a9856a))) (q (q (w 0x228a0ecca2b1e4e 0x28e430d41b18362 0x152c30e89f489d7 0x143c35b44fd828e) (w 0x1ac467540c98192 0x1aa2286c1ab0d8a 0x2de31b82bd016e 0x1512293c90b103d)) (q (w 0x14a60968331046a 0x7c229bc07b1e8d 0x65606086ef032a 0x10a62a68a6f0851) (w 0x15ba2a1c3850a19 0x155c0d3454b9c6a 0x3bac71784d4834f 0x834532454f8a0e)))) (q (q (q (w 0x81c3c842138426 0x169e45a81610ac7 0x17261f48c331861 0x622e6c4db0e65) (w 0x129c1cd40198942 0x58422f85888737 0x124121881688bf 0xcec2828362894f)) (q (w 0xec21b1ca3f13d6 0x13a282c41500f6 0xd1c50545cf8a2e 0x161413082570b9e) (w 0x5843df82a50f6a 0x24ec4288831109e 0x2ad22e7c5af0ee2 0xe642d98449159a))) (q (q (w 0xaf424f86a28893 0x38522d9c87310de 0x18741ba8081046e 0x2c6c27c89f506ee) (w 0xbc737803314ea 0x260c40640338822 0x81c10c82c486eb 0x514138854d0e86)) (q (w 0x39ec1bb44f98822 0x346473c4377933e 0x4b43fe832d14da 0xdf454e45d58092) (w 0x267c01a854d04b2 0x2e5a12cc4110126 0x15341eb82c507be 0xb1620880931256))))) (q (q (q (q (w 0x1ec226855d1561 0xe644f68f41173a 0x38d414f437d805e 0x18ac2c4820705b2) (w 0x20740b080c10e0a 0x1c435386be8bbb 0x17742f9c00f0bcf 0x20640818e43101a)) (q (w 0x21c1e380ab1022 0x84c35985588bbb 0xb6447e8185041a 0xa8c152827f04be) (w 0x40c406845f02c2 0x207440c88211c86 0x30438286ef1022 0xa920c2c5af0ee2))) (q (q (w 0x36440b0852505ae 0x2dbc40685bd104a 0x390c1238415172a 0x3043828185103a) (w 0x167440883db0f76 0x61607b837d0bba 0x1ec30f85510491 0x9fe4f68f41085a)) (q (w 0x142c06f87891dd9 0xa1c0ca42d78ac2 0x1b042aa80710c36 0x296c35880010ed6) (w 0xa94157818302be 0x390c40682d71c36 0x9fc40c81010206 0x6142b08d5b04be)))) (q (q (q (w 0x273406087050b3a 0xf1c04388110b5e 0x8d40e4400181ee 0x2ac2f9418580f6) (w 0x81c3c881958076 0x6ac0b088b50b12 0x1bbc40e8e43101a 0x21c40880c10e0a)) (q (w 0x726000881f078e 0x1abc113804303bd 0xbec367814f0de2 0x3ec17c85428087) (w 0x2c3419d87f3069a 0x10c41289530a9e 0x57c14e8d3503a6 0x65448689e90302))) (q (q (w 0x1bbc1e383150156 0x172c1c380c10d76 0x6ac2b080f7010e 0xabc52d4043901a) (w 0x243416980ab8ade 0x1c20efc0c10dde 0x56c0af86cf0d7e 0x1c1469a82a505fe)) (q (w 0x1c635d81ab05f6 0x97c13fc44509a5 0xec5e8850100e2 0x153c41281df00ca) (w 0x6ac2e583870182 0x21c07b8811101a 0x1dac0d341df878e 0x2ac17c86b114ca)))))) (q (q (q (q (q (w 0x24344f4818102be 0x172c1c380c10dde 0x2c344124287901a 0x1945e882d300e2) (w 0x1fcc07d80f9050e 0x614406804303be 0x21c40880c1005e 0x158407b881f078e)) (q (w 0x1c6144850a8087 0x12f469e85ef11e9 0x53c038850d0aae 0x1da437981d3044e) (w 0x57c14e8eef1a6a 0x65448689e90302 0x1aec37783c7062a 0x207c2e583870182))) (q (q (w 0x203408181010ac2 0x97c3b481a680e3 0x57c0558eef14ca 0x1bbc48689e90302) (w 0x40c2e583870182 0x158c0f740ab901a 0x1c405585e702be 0x40c721880d0356)) (q (w 0x158402188190202 0x1bbc000881f0392 0x21c40880c10e0a 0x3122000c81b078e) (w 0x311c45089eb031e 0x19c0f2807b046a 0xfac38b8e648087 0x1c64f58a75173a)))) (q (q (q (w 0x20741ab8db9102d 0x203412485510dca 0x16bc3b882950e96 0x206c0388043067a) (w 0x130c2c184d08087 0xc4c1c285bd0e1e 0xa1441085bb0b6a 0x322c0ec81a10346)) (q (w 0xc542ae86450d2e 0x207440681611022 0x50c1b340718cde 0x205a03dc0671176) (w 0xa7c238821301be 0x81c0d48329055e 0x1ec032862b0b12 0x144c2048b6f1042))) (q (q (w 0xa543aa811b00e2 0xf6c3c780c10e0a 0x390c40681611022 0x2a1c5584071903a) (w 0xfac2398bbb102e 0x138c31183850abe 0x1c43f98c0f1c7a 0x18bc40882950eaa)) (q (w 0x6a434b40719c86 0x115c0578731087e 0x143c33a836d08e6 0x20946c8867f1542) (w 0x24bc3aa83c700e2 0x18bc408859d052a 0x402188191036 0x55a038ce43101a))))) (q (q (q (q (w 0x91c1208821037a 0x1ee78f8329040e 0xf845b7833d1339 0x303c311838507d6) (w 0xa543aa807b0fe6 0x16bc3b883db0f1e 0x1940d4858880f7 0xe1422b83e50e62)) (q (w 0x143c33a83eb06da 0x20946c8867f1542 0xa8c12f82af00f6 0x20740b08071054a) (w 0xa544978755078e 0x20442ce80c10e0a 0x10c40c881b0c5e 0x1c6721880d0002))) (q (q (w 0x1ee16b80dd0a15 0x7fc331864d0625 0xa14368870f04be 0x1abc1c8843b1506) (w 0x60c142814f0e42 0x1ec1528e1b02be 0x97c34b81a30352 0x1c42b08d5b0c8a)) (q (w 0xf1c18a8e43101a 0x16bc4e680c10e0a 0x206c31788110b3a 0x10e00080431032) (w 0x19c40e87df0b4d 0x204406087050dde 0x440887cb1ab6 0xbc0c2880d103e)))) (q (q (q (w 0x390c40640718086 0x2ae1a7881a80f7 0x194359815b13d1 0xdb422b83e50e56) (w 0xbfc33a838507d6 0x3644550850f03c2 0xc3c12a80ab104a 0x206c40c862f0e92)) (q (w 0xa5449787551022 0x1ec40f80c10dde 0x6021800100e2 0x97c40b80db0a95) (w 0x204226844b046e 0xfac4728e6b0012 0x3d0426a84db11ea 0xe64408802f13da))) (q (q (w 0x1c624d88168087 0x6842dd855d0cb2 0x204414a892f0d2e 0x11c403840818732) (w 0x24bc02180f70102 0x315c4724043852a 0x169447a85bd07d6 0x1364269838509b6)) (q (w 0x16bc4e6861f085a 0x205a038c5cb070e 0x2074040c6590ae6 0x97c40680711342) (w 0x22c47a40719022 0xbe408e89e903de 0x6ac69a854f0fe6 0x30435d86ef00e2)))))))) (q (q (q (q (q (q (w 0x3dc3eb85cb070e 0x1aa2038c81104be 0xf6c3d580ab941e 0x10aa080c81b015f) (w 0x40e40e87b90aa6 0x207c40d80710201 0x3e406f86b080e3 0x1fcc27486f701f6)) (q (w 0x205c2ca86ed0932 0x20344b7847100c2 0x20440178295125e 0x205a07cc0f712a6) (w 0x1624238808b0eea 0x1f5c07dc81d116a 0x356c08ec8110356 0x17dc1b280f90287))) (q (q (w 0x3dc06086ef12a6 0x8dc0e28af081f3 0x1dd41f588e515ce 0x20346ad8471102e) (w 0x125c726418380ce 0x205c35988f511e2 0x11c410582110116 0x1bbc40e88b50b12)) (q (w 0x1aec40881ab05f6 0x60c6ad81858182 0x1c407c818f904a 0x206c021881f0fae) (w 0x239406640718002 0x1f2c406832f046e 0x8dc0e2860a81f3 0x1dd4410819587d6)))) (q (q (q (w 0x11c440e88170752 0x50c033880d1ab6 0x63c06086ef0cde 0x10c40f807101f2) (w 0x4408881b0fae 0x1c643c81188087 0x1fcc311823d11c9 0x18403841199032)) (q (w 0x25bc2ae8aa9037e 0x19642b24071901a 0x46411e88e500e2 0x1c6406881900ce) (w 0x20946ec87431041 0xa54497880d00e2 0x13b2038c7d71032 0x208470788f51986))) (q (q (w 0x4661ed878f11ca 0x7642ae809d0881 0x79440d81190ba6 0x5840778c8a813b) (w 0x2044033881d0fee 0x20946c8850f0882 0xa544978071013a 0x206440d80c10e0a)) (q (w 0xaa2038c0010086 0x1c404ec81908e2 0x21e416840718086 0x81c11b862d0f6e) (w 0x25bc40d832f065a 0x2ae40d80ab101a 0x154c0b081870dc9 0x16bc3b8881d0f72))))) (q (q (q (q (w 0x3be0d585cb070e 0x12f438486c70b51 0x172c1c384db0976 0x6ac33780ef0882) (w 0x40a0a1c81104be 0x50c4128d910882 0x97c07c80ab1a6a 0x1eac3c780c10d76)) (q (w 0xe1c2d789cd07b6 0x206440d88110b96 0x6543ba40ab903e 0x11c46ad88170d72) (w 0x3e6406881b00ce 0x3ee40881ab01f5 0x55c1c585130a61 0x136c27187350fe6))) (q (q (w 0x4640c980fb0882 0x1f5c40c80c10dde 0x22d4045858881f7 0x110440e408b8356) (w 0x20946c881e10116 0x207c05580f901f6 0x206c40c87d700e2 0x406086ef1022)) (q (w 0x376444e40018086 0x10e0b0879b0faa 0x203a038c7430ccd 0x128a000c0670002) (w 0x208438880af0cde 0x167440d8815103a 0x1c4080408b8002 0xfc2038c08b0aba)))) (q (q (q (w 0x22e00080710e22 0x2134040c25f0101 0x34aa045c0710116 0x64c784815717f6) (w 0x20941b380b68157 0x2ac32c80671022 0x15ca045c0710116 0x22c42680ab84be)) (q (w 0x1c60388659102e 0x22e3888d9111e9 0x215c24c80c90071 0x25f402d40398dda) (w 0x321c40a405b90de 0x1f4a05bc81b0002 0x2034597832f1956 0x204406086ef0e86))) (q (q (w 0x2dc0388001103e 0x11c4033874480e3 0x440a8d5b103a 0x1d1440e400180e2) (w 0x1b12038c067102a 0xf241a187690aae 0x1264376835d1c92 0xa544978aab0eea)) (q (w 0x1ddc6ab8eae816f 0x19c000880e8193 0x255c23d88168003 0x208425582bd0ae6) (w 0x3ee40d881104be 0x5c2080c4ef0ca9 0x20744678103857a 0x3ec0338d5b0956)))))) (q (q (q (q (q (w 0x76207dc81b06a2 0x174c064855d047a 0x1f1469140c981f6 0x32432c88170932) (w 0x2e2408040c981f6 0x91c0a087f300ea 0x4661ed87bb104a 0x2052078c4ab01e1)) (q (w 0x4ec26d83eb1636 0x12ac5fc8bd3097e 0x4643eb8295125e 0x407d88110192) (w 0x35fc3308c8a8193 0x186c11b8d1b02b2 0x3bc4d0825f101a 0x304382881d1022))) (q (q (w 0x19bc2d789cd0ee2 0x47407c40ef8326 0x207c07780c10dde 0x40a07cc0fb0192) (w 0x3e640e80f90956 0x1f5c41281850305 0x3e440f80af17f2 0x16f408040af8192)) (q (w 0x91c0a08b950fe6 0x1eec07c8825015e 0x3ec000881107b6 0x10b470886c48003) (w 0x2be2d789cd0c3e 0xfac3eb857f1669 0xaf425f813b0ca6 0x440a80fb0956)))) (q (q (q (w 0x3e625586c28003 0x40612384ab03c5 0x34f2081c2011a95 0x155c3a981830ce2) (w 0x12fc11086d501e2 0xfdc3eb8d9109ce 0x158440f81010882 0x172c1c3834f104a)) (q (w 0x3ec40880c90002 0x12ac09d87d68003 0x3ec00088150202 0x322c06b84b28003) (w 0x206a064c25f0c6e 0x124c09140018002 0x2c1437f40d79296 0xf6c3c78745008a))) (q (q (w 0x160406b881500ce 0x1d1206bc821103a 0x3acc46b40fb88e2 0x2052080c7f31032) (w 0x393c2a38115155e 0x203408084fb0892 0x18d40b085670c22 0x34c3a68c8b1086)) (q (w 0x1dc44e68493102e 0x1eac39f87550e0a 0x16bc4ab85730ade 0x97c1ed82950182) (w 0x20742c088110aba 0x194a080c2bd1042 0x16042388817093e 0x40408cc2bd103a))))) (q (q (q (w 0x35e41080d7028a 0x97c70d80d31085 0x1dc406087051342 0x11c4069c5af139a) (w 0x255c249849f102e 0x20742c080d7057a 0x12a06bc8111042 0x35c000404b893e)) (q (w 0xe6401781148203 0x47615e80a4822b 0x208408c83db0f56 0x3ee07d88148233) (w 0x317a080c1010231 0x204440e89a1141e 0x4ee2d789cd0247 0x127c10f82bd0061))) (q (w 0x13cc75187d706ce 0x1fcc32a84f109b6 0x3f468f83eb1622 0x209440f86790b02) (w 0x1b244088821103a 0xf6c3dd878f052a 0x19c09d8471102e 0x63)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1008912431885770784),(6,139102583791803),(8,517972787932028935),(10,6287799533827022899667315317899304),(12,59485062437019035440607569456403152968),(13,139102985576513),(14,134702389682331),(15,963884132261617799),(16,1058469619772547207),(17,76171182131347187381174413),(19,1008912431282774074),(20,1414163272303001611),(23,14698537099),(24,41875550224955186319578714869574615095),(25,8892389113150192607425),(26,1139543211977171104),(27,3894673291858152928951279653879887),(28,871585958838962488522549420064),(32,34759015656392788417978390),(33,3925274199448751257291472777364877342654390304),(34,1013428126611669137),(35,11142189240628413808657),(36,1761313),(37,7718232119),(38,377),(39,307043890308155370335036063782),(41,8892267460975812681787),(43,8634058125027579355278),(44,463918595677175822),(45,916151799884247203722090364978),(46,102816082436129),(47,1139534415011225745),(49,111834936455214295537082418),(51,1581239),(52,2170458015767001613509831021527057),(56,126458200178881),(57,1085460978416574510),(58,1135030261869314080),(59,79724190687278),(60,4169432582852723466272),(61,106113610686510),(62,67706930267849253806637088),(64,127001311010871),(65,869293696008683566),(68,4888647568789136306613495990444237),(69,76171182081803195714904096),(70,936857583808274447),(71,1062978719843835950),(72,557139214337006854426701906062),(73,8892344071655555342496),(74,1080969473349779489),(75,15637086264),(77,8117508742071639507089),(78,14630666295),(79,623994626325274096917018099884),(80,8486434621845811880075),(81,1080969475833340048),(82,13873086582492511494200),(83,139103052914721),(84,940948080690412003320060674101),(85,63227757551671),(87,66194370739048437453832234),(88,111230030877634737438457904),(89,842269348861263986),(91,2535583483127760618109514008576032),(93,106115020251312),(95,12550594707),(96,432),(100,7627102180298462484930366219419703),(101,311),(102,6510215200),(103,8117526758669172293772),(104,139103724642491),(105,4746618702335468187336674615164983),(107,76473413563732298191814711),(108,14315236386889651314720),(112,436892599731879950),(113,1085463728604979335),(114,100616656707630),(115,66497819980831275630149747),(116,108203104115611853010952271),(117,126457662332999),(118,9335065932723656450247),(119,5132046387553454989577859449577527),(120,68727195050039),(121,72544035688058035408396335),(122,139104395829424),(124,9298086840444423774240),(125,113261912408167),(127,563013182588461147),(128,8855473089410234769440),(129,15033221209),(130,126447528566823),(132,981887534513750159),(134,1135039057962623004),(138,8670960626971927068828),(140,138554573111351),(142,13873086582492511494199),(145,111834936527335117399416887),(146,29319808829438021958082586),(147,13208386732862775025702),(149,4612194975767648018491),(151,5111761502069724527677946787676208),(152,12886179873),(153,1085491219147604110),(154,85771571437601),(155,85768417058849),(156,9664208929),(159,72542633546336359485808688),(166,1135026964878221399),(167,222104838832168),(170,76170960693850508305948751),(177,1193230080741448620356065272052773300587347978),(178,14351810109017361276934),(180,563013182588461085),(181,15201202598601915113504),(183,8892371099300633370793),(185,8892393593657189851303),(187,933974),(188,76171182126824892230271036),(189,1139534413333717165),(190,71032878246906568029356166),(196,9298240006267967332527),(197,1080969473349320736),(198,1135039054674198608),(201,139104395567159),(206,111834272426527463511351346),(207,8892389103253648261258),(215,1080969475900178464),(216,5111746610819134821233990375424032),(218,102815948431406),(219,1080987066341130273),(223,1058470171138973835),(224,9335137998015013806219),(229,76170997641370311213834382),(234,123705595404377),(235,8892339555955796303918),(237,14362877975),(240,563003285842821152),(243,12987070831177098330141),(257,1085481321059459118),(258,113809185431598),(268,783704957156515888),(269,14316114588817525309457),(274,15200626076825239683089),(276,1058472369222705325),(277,8671005642625088069777),(278,8892366574258851537069),(279,132503030603822),(281,1085495067505189033),(284,1053958324973297819),(285,76473450475213952392740979),(287,15033663521),(289,37783101291041913840263201),(292,8670987648569691291822),(293,76473192207307015183794383),(294,1139531115805499549),(295,8634112159971199967296),(300,72846414721438230420922528),(301,517290348698313162928092658583721621291060),(302,8892123330394641072160),(306,1441187617638187025),(309,102816485367922),(310,35737282355232),(312,1085491219214500000),(313,102816350888050),(314,11807051219845809373232),(315,819754100241612915),(316,12618036870511105531926),(317,139104060080243),(319,990912328840200306),(327,11806425149670160793647),(328,106115422855214),(329,13577884630263567867952),(330,428),(332,1080992568865276009),(333,4612194978516896579613),(336,16175071265),(339,70730646814484620961644594),(341,1040445326933418126),(349,9334489398843762212896),(351,7139717694814575338281875643105312),(352,911200341773872468061170704417),(353,96720965417101575888158752),(354,596757829582516451991310835872),(355,129205166882862),(357,70730462464191356489818272),(358,13208949747144808054822),(359,842273197487636595),(365,792352655991469146889104318496),(366,14631485495),(367,940939013525403961419945697309),(368,108207716328598165709701184),(370,14631485622),(375,139104396075184),(382,1396172515172605999),(384,4362469408),(392,37478951172067865624117276),(396,8486484176286730051672),(397,279803768724200844554167287857),(399,35738154893360),(400,1441187618913452064),(401,8892344070006086434985),(402,1441187618644951072),(403,69520835506133846121111594),(409,8855473062466562695215),(416,9298240003511738368056),(420,96768433111086),(423,139094730924064),(426,8560329705973458714759),(431,72846304045474638944657577),(433,4766935775472798587275838187749490),(435,14362787863),(436,13873563895874768879689),(439,7600927850414001741839),(440,896306371543924375888534757391),(441,1058470170803527726),(442,132504104665134),(443,71032878418063697452327072),(445,1499250),(446,71032878391035500738855057),(447,102816485187731),(449,134704470073458),(451,3416427),(455,8891767541074128936992),(458,9335065914029274144883),(459,8855301946571108319264),(461,62128917127200),(462,15089999637985653751840),(465,579422134970316159343226077299),(467,1630361895557537869),(470,2109610783630947132924054596812832),(471,13577312604388730839117),(472,72845455409661261185933454),(474,113813212414094),(476,139104664068210),(477,1085494517682487497),(478,508963389251969080),(480,76171182081796595289694240),(481,1135007166018052128),(487,9335137998014946549874),(488,1950176290154143782),(489,837769594638180384),(490,981890277923299383),(491,8634071641874446803142),(493,413),(494,8671010148973494280327),(502,12987070831176561827872),(503,128104447197230),(505,106114953076896),(506,7464798281412341473378472091574304),(512,1099002567986659442),(513,1139534414675681425),(514,12886392889),(515,119304595759159),(517,123709286916303),(518,72846525437937515333279914),(519,279803768761040289506057920541),(524,9335137998015282413767),(525,15054128499941815476256),(526,594280738806743185996005204000),(527,1441187618913443872),(528,1085494517279621265),(530,4612203982416274448413),(531,842271545871089778),(532,72543851202616101191286928),(535,1139534415481012339),(537,563013182924087356),(539,129205167063086),(540,15705333875),(542,134705409581170),(546,120410819158130),(547,8670983143871089336523),(550,120410684416114),(551,15235440754),(552,8523409193480704614602),(553,121510196109427),(558,8117553800061971415155),(560,206715971371064),(561,1013430876330524705),(564,579425459663894030720105799722),(566,72846414644858892733243558),(567,9335137998004208197664),(568,1761394),(570,8892389113150259781839),(571,1058448728581586990),(572,100059920695328),(575,12618608887587232473170),(576,206715166064696),(577,1540279456911376406),(578,479133691218048271657400916156215307010077),(579,11437819058456290058278),(595,4612194981816639610913),(596,11806425149669825126432),(599,37783212012043701217615904),(600,76473450475234845865468110),(601,206715971502136),(602,1139543212648243414),(603,76473450488745642197123229),(607,123151208546336),(608,1139534415279947809),(609,1558296054712582170),(610,1558295504352788506),(611,1053962173397303378),(612,14161436786),(614,111234531356220838533414989),(619,134704335839346),(622,9335065929974676054216),(623,12986944727088460570656),(624,76171219020333937753448590),(629,13651730146204790308914),(630,1657386792527724592),(634,37480131907821365445066780),(636,72846082598965813348982839),(638,1013430327178698897),(639,139102919499890),(641,139104395944141),(642,8892262988718240293009),(644,1657386792527921232),(647,12987070831177367224352),(649,139102516387954),(650,139103053611165),(651,4612203994514123972650),(654,1711436585663037532),(655,871585957584304634248542478368),(656,1585320401323024457),(657,12618554794363924963398),(659,11142887295272188502030),(660,1008912431752536097),(661,139104597409885),(662,1711436585595797564),(663,1103499570611110003),(664,132505379938511),(666,70730204092622452745166912),(667,8301967184406781362321),(668,1585320401323032608),(669,1657386792527921200),(670,96218677321870),(672,126458199982195),(674,15033565217),(676,896306371617738378730550288463),(686,15436898419),(687,53332488683552),(692,9335137998015014060238),(694,1612350795918393382),(695,30790016974870),(697,5838921778),(698,1067421837338091579),(700,124807925784691),(701,871582331471045670604538036256),(707,1139531665829879979),(708,463901001343385614),(712,1139540463198052466),(715,9335133493862879035507),(716,4169401057655331938336),(719,132505983885488),(720,517973337956999210),(721,139103322153074),(726,7785349176),(727,420),(729,113647882516871692839141431),(732,1747465378990456861),(740,69520872489714885332385934),(741,416),(742,14831853600),(743,38884584291486334148847883814657450006),(744,424),(746,4564054726335239285287937549385761),(747,8117553798412569755763),(751,1751943688910684175),(752,8302021240799134081227),(757,986399381619105906),(762,2398324453952576552982),(764,481935193277063182),(765,517972787932479526),(766,842269347921576050),(768,63779392733266),(769,139104395567219),(770,1135039055345377392),(774,9335133493862543491187),(775,7342801794834034060705374474338346),(777,8265006083984459300896),(779,481918149437308975),(780,13208949747144270299223),(786,990912327095312498),(787,517972787932512298),(788,26391433527334),(789,463901001410535438),(792,623994324019964650324212531314),(793,193520556802080),(798,13651153627726985224245),(801,842273197957398643),(804,76171181937668210322964568),(807,106394770266998495117058080),(808,916151800253308249208303517746),(809,6980042808),(811,292764765259038737),(815,131956831871073),(821,1067473522573025395),(822,842269348122902642),(827,517964540790104090),(828,131957099831405),(829,842274847359058035),(837,9298240005718076661856),(838,35737886392352),(839,68727195140188),(841,70730056599773140342210616),(842,1103481976277581939),(844,11806208973589243494429),(845,72846488431796697214418976),(846,508960090113040416),(847,11806425149670160719904),(848,4169401058205087760416),(851,216055242899462),(852,206715971444791),(854,34456636623030742931537938),(855,222652312666118),(857,224853617901608),(858,3481963),(861,3547451),(862,4169365025010022219808),(865,76169927396920719559032864),(866,58830449360938),(869,123158188490785),(870,486447589735653418),(871,216057524879400),(873,9298086840439994327101),(874,3187043),(877,164380478373928),(881,164378196393990),(882,13208332681418425950255),(883,104580717454789895864901658),(884,76473413370052224239362163),(885,15033958433),(886,1585320401323089952),(887,3547439),(890,3186995),(892,76171219020335034714685615),(893,72544293987523164351414387),(894,13577884628614300573743),(896,13577938677313427013680),(898,3547447),(899,8634112159971267207218),(900,63779392602162),(901,1080992018774425760),(902,14020088509751603503133),(904,131955220553809),(905,16443400371),(907,121502545084448),(908,8338874180054748971122),(909,8892344074404670046384),(911,3547457),(915,130307833077937),(917,224306009833544),(918,139102986346675),(921,6510313504),(923,869297543158382706),(924,282279648692100157757574414363),(925,409863304178384925),(926,35738154893344),(930,117659958829135),(931,9298140861647639371873),(933,3514711),(934,1693479911514054712),(935,3383643),(937,7785349175),(938,3514715),(939,936862535235526801),(940,102816485163122),(942,222657078026316),(944,102816485294194),(947,71031291772857637833588850),(951,950359589014364275),(952,3449191),(953,108505704505395332677828656),(955,139104060088434),(956,76171219020333935068840108),(957,138553498501209),(958,8892389116998886039767),(959,1085481323139809415),(960,131954281414705),(961,4612167953620597448730),(962,8634058124472252817434),(963,1693422187086413880),(965,37480832969660159670714408),(969,138548934615101),(970,35738154885152),(972,309519165923789312967666040849),(974,13651540937845836177511),(975,1040428282691068039),(976,9298217479472999424154),(977,9298244509318174343337),(980,76171219020333936612573384),(982,69521277926230652866912298),(985,842269349062525062),(990,132504104607790),(991,7261682063565781206096727329161263),(992,1080969475899383840),(993,11437373171306787553299),(995,579425458704555253046377447483),(996,7261682063566002567025611843829807),(997,4243233054552609906714),(998,8154433776309922652310),(999,96722736381093845670412320),(1000,343),(1002,8855473083357954695207),(1006,562985691509096480),(1007,12214747159),(1008,1080987069696835665),(1009,35737819283488),(1010,9298140877039728304144),(1015,76171219020333934464827560),(1018,8634112156672665083962),(1022,1013428677307007133),(1026,9298212941231439978587),(1028,53332488675360),(1041,57181517660198),(1043,8855491060922825105507),(1044,123624471534788698534379552),(1046,29319734988413035375591464),(1047,96723400707168338184691744),(1049,71032730817071915745009831),(1051,69520318695538267999698986),(1060,128657490829387),(1066,123155772473377),(1069,9335043393282626437235),(1075,1139540462795317403),(1077,12618036865563303231567),(1087,68727194976312),(1088,932341341542989970),(1089,12886081569),(1091,623994323392437524115768410144),(1097,8633913992795328397358),(1101,562985691509088288),(1106,309516747924517576079288279092),(1108,911200039874400410935493402672),(1109,986406529451647123),(1111,4237642504136466491769222900821201007961079848),(1113,931003453578294030262879551584),(1114,91277847448039477437923375),(1115,131956428636249),(1116,783720353071489158),(1118,941321049181347888),(1124,1914056233065988110),(1125,13577312604388730871887),(1126,53332488495164),(1135,53330676473904),(1136,129207784136843),(1137,8855473062466563088465),(1139,3481959),(1140,63779258556504),(1142,24181431311148993462222862),(1144,53332220182560),(1145,8080642292017880490119),(1146,53332488618016),(1147,28455182449),(1150,11142297321521979711530),(1152,11806425149669892284448),(1162,1013423728900579470),(1163,1396151622304153638),(1165,122115527869582896913547304),(1172,1139543212648317130),(1174,3416435),(1175,3514721),(1178,106114751733806),(1181,3449143),(1183,990912328639144083),(1185,3416379),(1186,102814874558598),(1187,3099395317540793450536),(1188,1013431426891784399),(1191,139103322218696),(1192,508942496047685664),(1193,1139531116141191322),(1194,3481903),(1195,62129319903288),(1199,3383607),(1200,4280040977605979471904),(1202,4612194981816639881295),(1204,12987070831177165439005),(1205,563003285641101341),(1206,15436537953),(1210,3416445),(1213,106114953126063),(1216,9335137998013403193519),(1232,128650578813027),(1234,8634112177563386011744),(1236,129207046324394),(1237,1085497268004847784),(1240,132505715417264),(1241,3481969),(1242,1135030266030686301),(1244,4888640139939974774716667598012592),(1245,96768432914478),(1246,1085473624478236718),(1247,1040445877024571527),(1254,3449203),(1255,8634058125027579117706),(1258,9298244509318241452204),(1260,968388282986643591),(1261,132504104468526),(1262,8634062630277010899082),(1266,8486484158686758821927),(1267,1085491220020134095),(1272,8597218666330316988586),(1274,123709890977992),(1275,8670987648018593210524),(1276,7933032307878446350474),(1279,102816753819802),(1281,8892344071655622312096),(1284,1918659564040838266886),(1285,32340684347767820887670790),(1286,1053947873034969143),(1287,16912392307),(1288,1139531116678127770),(1291,1666400589322010674),(1295,1139543212648169641),(1297,93469629595694),(1298,11806208971389616259089),(1300,14020088508102268911676),(1301,1139543212648317098),(1303,119860794843279),(1314,594278926635913260167079264398),(1318,120410617782426),(1321,1085497268005109960),(1322,123709622509772),(1323,8892393616749014556841),(1325,106115221422129),(1326,1139540460647653546),(1329,1135012667066310720),(1331,8744770118516458758344),(1333,132506252378321),(1335,123709823721632),(1339,139104597319899),(1343,123709354016928),(1348,8634067138824709456076),(1349,11806479192865420607517),(1352,1135037413930541228),(1354,13356005721448725102666),(1358,9298244509318241820880),(1360,12765709902292852490266),(1363,932341891634372743),(1365,1585320400450560032),(1366,105563586428961),(1371,12765664862997775466522),(1372,132503030800430),(1373,995415378242396298),(1382,130307229155533),(1383,1612350795918622790),(1385,8671005660219488985293),(1387,8302025739449415205008),(1388,986403780672577675),(1393,1139544861982859464),(1395,8486488679886492393677),(1399,8634058125577939419334),(1400,9298244509318241714380),(1405,1085491220019650705),(1408,34155954829744963448070176),(1411,139104395993293),(1415,1139534415279661201),(1417,12952477745),(1418,792729753094414482),(1421,1058466873409667279),(1422,1058448727910498350),(1423,111230473644551600941629537),(1424,1139543211977146528),(1425,76473450488742895968469198),(1429,14020088509202183315548),(1432,132506990485703),(1433,132506990485680),(1434,1085495067505336465),(1436,130305953980587),(1438,106114617417873),(1439,1630361895557636173),(1443,120409074057373),(1452,11806479219254303875113),(1458,9335137998014946812064),(1459,1139543211104600221),(1460,11806479192865622130720),(1462,927847088569040953),(1465,1085496717980852429),(1466,12987016787981905428497),(1470,563013732679901244),(1472,3506368),(1479,986402131404865678),(1482,1085497266461343889),(1484,1058466323519676623),(1485,1085496715766096047),(1487,139104597401773),(1495,1139540462862491827),(1496,1842034374364004401),(1497,1612345298024587305),(1500,1013430876934512797),(1505,1139543212648243404),(1513,193529079627808),(1516,842273747645841542),(1517,936862535436583047),(1519,12987016787981905813536),(1521,990912328974688403),(1524,9298212923639857995875),(1525,1139531664017686696),(1528,8892195431974849224860),(1532,138553499271200),(1534,34456525915544702910005271),(1535,12953518129),(1536,4612213001713512677416),(1538,1080969475899916345),(1539,102816082509963),(1540,1058448728716075162),(1544,1441220604597805088),(1545,1747432393037717551),(1546,123709890822301),(1547,1040445325121503367),(1548,1819489987075645487),(1550,120409073991837),(1553,1049465718582927530),(1555,1085463728873414798),(1558,8892380109248801398926),(1560,8486322025257252274310),(1562,113259563843727),(1565,9335137998015013806255),(1569,71032730812578761746538634),(1571,932341891634348177),(1572,109413622153383),(1577,12550750355),(1578,109417121813089516040052834),(1587,76170370064718250629636177),(1591,98416425255046),(1598,1058470171944542378),(1599,13651113095330943262802),(1601,111829918476942290041921591),(1604,72846414689911934054695119),(1605,11437499272096421175334),(1606,11806425149669825175584),(1607,132504104665261),(1609,72846488530935822803460304),(1610,8486511180284925698087),(1616,1049465171377447046),(1619,129207784546474),(1620,79170139185167),(1621,113259361722383),(1625,76170370280882236046180384),(1626,8892344074404871397580),(1627,1085496717980688557),(1629,563003285104230429),(1630,11807051219843796107296),(1632,16980475997),(1633,16979435613),(1634,102816149790890),(1639,120410080764051),(1641,111230030877649032968880176),(1645,792729753027223687),(1647,3408064),(1648,1139539913509036205),(1649,102816753819818),(1650,1135026963334570077),(1654,4612212995665527406632),(1658,1139544862251368620),(1660,76473413397078220452782240),(1662,869294795721670824),(1663,1053969871657287846),(1664,842274846889312426),(1666,1753177),(1667,132503030833198),(1668,1139543212312363181),(1669,623994626140594960057253593254),(1671,96768768532615),(1673,132503232192687),(1679,1657386792527913008),(1682,12214345785),(1684,1085491220020134100),(1686,1085482423054246044),(1687,11142342363015744405542),(1689,130304208887976),(1691,1085494515534741673),(1692,990912328639144093),(1694,13355929156955920621615),(1695,138553095626845),(1697,1035927976699158551),(1698,106114885968032),(1699,1499222),(1700,131957033410728),(1701,15034138713),(1702,132505983983792),(1703,129205167022126),(1707,132504104632497),(1708,1085491219280551951),(1709,1892466),(1711,8634058125027780444298),(1714,1013428127618662560),(1716,1139543211641471157),(1717,123158188392481),(1718,1540347076943732758),(1719,1080994218401956011),(1722,128657693171867),(1725,111225787599529898595065903),(1727,13208386729564038815782),(1729,11585257889863609835570),(1735,10470162465),(1736,138553499271261),(1737,70729023460508926341406892),(1738,4746653365566915461945481910894726),(1741,106113677393936),(1742,869283246352506959),(1744,8855450582408893153424),(1750,113811198722191),(1751,1139531116342124698),(1760,70730204160208885702017159),(1761,109412029908202684592807978),(1762,1035945026109628550),(1763,76171182131347190535807123),(1766,981870491076845706),(1768,130302598029450),(1769,927826745054322822),(1773,1053945129088696492),(1775,139104060448987),(1776,1139543212648308955),(1779,8671005660219421368459),(1780,842273747646120104),(1783,981896331747737756),(1788,990912328102273181),(1790,1058466323049701515),(1795,1139543211574362293),(1799,131951059410991),(1801,9334966834837874622625),(1802,1085495068646301872),(1803,8080516174183870578843),(1804,76472638732920062094139546),(1805,11437499272096421175318),(1819,1139543211977072800),(1827,792729753027199111),(1828,1824026575072108616),(1829,747805852612901954708832616486),(1831,1058470171944280203),(1841,1139542662824951925),(1845,1058466322915647623),(1853,8486515704233438339277),(1855,1085473625216540847),(1857,1013430876934668495),(1861,139102986379445),(1862,1693417239149862968),(1865,1085495067438227601),(1867,13872419971122982297655),(1870,1842036576742637608),(1871,1139543212648169648),(1875,986374640459923590),(1876,129206173704365),(1879,139104396083376),(1880,72846414743955678869184710),(1891,6493907013966452818001),(1892,932341891634348167),(1893,96768164479022),(1896,932341341542989959),(1901,25390246441301327309316143),(1903,119857237680263),(1909,139104060399773),(1912,936862535504150543),(1915,108203104088588605979025455),(1916,842273747377537158),(1917,15975961310911032246286),(1921,1058466322579603590),(1922,1080969471202172961),(1931,869295894964707473),(1937,12766200854575686836250),(1938,132504104444049),(1942,1053939631262097546),(1944,1058470170803527819),(1946,9298244509318174482601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2542921 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fcc0a284070ff9 0x209440f881905be 0x1d544088821103a 0x1eec06086bb052a) (w 0x1d12018c03107b6 0x36741fc87d7008a 0x207c40a8581031a 0x3f60338821103a)) (q (w 0x3f209dc2351019 0x8dc10c40318062 0x106474f83e7040e 0x55a0a1c81d0822) (w 0x15a42ae83cf0eee 0x174c0c981431bc2 0x2f0c20b8a528287 0x1ef4236417196ca))) (q (q (w 0xa8c0ac8161101a 0x104407787df057a 0x304382881f103a 0x207a0c1c0670286) (w 0x20543a2847101de 0x50c033881d0306 0x1462077c0010202 0x29fc2a68ad309f2)) (q (w 0x272049c4110126 0x24c0a287f3084a 0x40400080331032 0x3bc412881d1022) (w 0xaf406484708067 0x1c143d589cd0e8a 0x205406083db0b5e 0x204440e88250066)))) (q (q (q (w 0xb12019c0ef00ce 0x127c04b409d84b2 0x11c4573881715e2 0x1fcc15e82df1032) (w 0x2044208809d028a 0x207c41282950eaa 0xf6c3dd80c10d76 0x3ec2d789cd0246)) (q (w 0x20742d789cd0246 0x404000803300ce 0x2046ad403381de 0x25e01980819022) (w 0x203203fc07f1019 0x5b440640c982ea 0x4060f288b881df 0x71a0a1c1e50385))) (q (q (w 0x6ec406416d83ca 0x60e0fe880c82eb 0x2120c2c1fb1019 0x7e4406408583ca) (w 0x636118880c830f 0x20320c7c1f71019 0x308c40641958a7a 0x69e616880c8347)) (q (w 0x20320ddcc311019 0x301c40641bd988e 0x7164bd880c8387 0x20320e3ccf91019) (w 0x342c40641c9998a 0x766689880c83a7 0x20320efcb151019 0x36b440641e39886))))) (q (q (q (q (w 0x5ce0b9880c83df 0x20320fbcc271019 0x391c40641f99a1e 0x7f6680880c83f7) (w 0x20320ffce171019 0x3b4440642019cfe 0x8460f282488417 0x2032109cef91019)) (q (w 0x19b440642199c9e 0x2ce059880c843f 0x2032110c79f1019 0x27dc406422793e2) (w 0x8d6604880c8463 0x203211bcb3d1019 0x7946ed423d9736 0x956670880c8493))) (q (q (w 0x203212ccc3b1019 0x6fc406428586be 0xa1e37c880c837f 0x2032144c9811019) (w 0x794796429d8dd2 0xaf669b880c8553 0x2032162cc171019 0x23cc40642d19b26)) (q (w 0xb5e553880c85a7 0x203202ec05d1019 0x336c40642d99102 0x5be0b7880c85bf) (w 0x203217cc7671019 0x62440640a18142 0x72e0e5880c8313 0x203217dcec91019)))) (q (q (q (w 0x79411d42ff872a 0x8ee206880c83cb 0x2032187c3dd1019 0x1ecc40643138762) (w 0x8b6116880c869b 0x20321a8c5fd1019 0x20cc4064027804e 0x5f60be880c86af)) (q (w 0x2032119c2331019 0x38c40642db85b6 0x86010880c81c7 0x2032114c2291019) (w 0x1d5c406435d8a0a 0xd962e4880c86bf 0x2032115c22b1019 0x14dc406436d8a52))) (q (q (w 0xe4602488168717 0x8fa1cac0670a81 0x129c41243a99dd6 0x16f452d853a8763) (w 0x379c2a881430b6a 0x58437e82cd1046 0xabc31a836d173e 0xef4474878f0ee2)) (q (w 0x16041d883db0b5e 0x2074024812d1042 0x41c8881b0932 0x42e983a88287) (w 0x16f4357891a859b 0x1b945d985b7068e 0x15440d081cd0352 0x8442c4862b0f86)))))) (q (q (q (q (q (w 0x1c141ed87bb02c2 0xe642d787710182 0x6a403d85448353 0xbc0cf836300ca) (w 0x209440e8811025a 0xe440a182cd072a 0x20520a1c0010092 0x207403381430e8a)) (q (w 0x320a0a1c0010092 0x50c16e419f941e 0x22d20a1c0010092 0xef4157836d14b6) (w 0x207440d812d1042 0xe4406086ef103e 0x50e40881430002 0x207409682fd13b5))) (q (q (w 0x50c1c880c10e0a 0x15cc1c841438002 0x356c408825f0002 0x6033880f0286) (w 0x102c5cc8bb90229 0x41cc84511636 0x38dc04080d6822b 0x25c09680d78002)) (q (w 0x207404981188287 0x124096800106ee 0x2062049c143012e 0x24c08a8d5b033e) (w 0x20440a185af139a 0xc2049c0970722 0x20406b8001013a 0x1c404b8093025a)))) (q (q (q (w 0x203c04080330092 0x12ac4ab400180ce 0x207414b84051042 0x20ba018c0011036) (w 0xc41ed87150542 0x1cf2019c0011026 0x204441282f70762 0x204a038c0011026)) (q (w 0x3a9a040c00107a6 0x35ac20a837d1cd6 0x206c0178081026e 0x2332040c0011026) (w 0xbdc40d80811b22 0x20844098811104a 0x15d430340818002 0x116401b83eb0a66))) (q (q (w 0x1264435857f0b5a 0x1d2c1c882071d2e 0xa5439e831f0f56 0x2084040881507b6) (w 0xcc41282f700e2 0x206c40e8813080a 0xce00082971022 0x1fca01bc4ab1965)) (q (w 0x62c17a8493161e 0x204c410873d12ae 0x204c40e846f00e3 0xcc1e18297080a) (w 0xa5c00088131022 0x20842e981708103 0x2074260849312ae 0xebc12d4093825a))))) (q (q (q (q (w 0x4ac3a680a91802 0x25d438a87ab0446 0xc7c24a849d1366 0x255c47b8cdf07b6) (w 0x204c17b881d0b02 0x9c42118138812f 0xbdc096831f040e 0x209404b8821013b)) (q (w 0xa5c20288130126 0x204401980810722 0xf4406040338002 0x24e0ac8a228103) (w 0x386a06bc0011025 0x304382881101b6 0x6cc05686e281b7 0xa8c01e800f039e))) (q (q (w 0x18ac47e8c8b053e 0x3e10b828f02c2 0xd72056c0010dd5 0x12641cb4115845e) (w 0xe5c40d41199036 0xca09bc4ab0257 0x101406d41398cb2 0xa5c09c88170002)) (q (w 0xbc40c0801481b7 0x1cf43468c8b05e6 0x5612f80c10e0a 0x1a9c36782f30051) (w 0x18ec24381670dba 0x1c1406f80dd0b1a 0x15bc32985ad1286 0x97c0008cdf0182)))) (q (q (q (w 0x285c26088248053 0xa4496849308e6 0x10141c88cdf0ade 0x97c0008813052e) (w 0x57c15240299022 0x36c6ad413981be 0x160406940338066 0x4ac41088170926)) (q (w 0x207440884050232 0x1bac01982970002 0xfd444b40d38002 0x1d7c447889f10e2) (w 0x5206dc3db0f1e 0x50e2a98015856e 0x93c0a18033103d 0x22620a1c0330002))) (q (q (w 0x50c275415f904e 0x34c2d789cd09f6 0x20920a1c81104be 0x50c06b81679136) (w 0x100c6c141439022 0xa5c00081af1032 0x34c06086bb01ae 0x5c6408825f0286)) (q (w 0x60643486370f8d 0x542a98a0f0c35 0x6040d885af139a 0x606000829704be) (w 0x5c6408803302e2 0x2ecc31d833f128d 0x170c2e08459159e 0x93c3e385350c3e))))))) (q (q (q (q (q (q (w 0x2184432885910c6 0x273412f8771052e 0x1014038418b8b5e 0xa5c20e82970002) (w 0x50c40881710316 0x1c6000803301a6 0x216442e854910c5 0x50e430886910ca)) (q (w 0x204401980710301 0x204412f819c80e3 0x2734096842f0722 0x1c406980330b5e) (w 0x2734019812280e3 0x214a038c0710b5e 0xa5c42787bf0b02 0x1c401985af0ee2))) (q (q (w 0x22d42f68d3c81a7 0x2194431824f0f92 0x227a091c29710c2 0x48c1ed8715191a) (w 0x172c1c3807101a6 0x30437785af0ee2 0x322a0b8c0010066 0x185c0b088b5062e)) (q (w 0x5c420e818184be 0xa5c00080d30246 0x1dc406087050dde 0xcc2e583870b5e) (w 0x48c42340d380e2 0x1dc406086ef0002 0xcc2e583870b5e 0xa0c300412380e2)))) (q (q (q (w 0x34bc23e8a0b0c3e 0x1b942c280df01ba 0x214442985cf02c2 0xa5c42787f50f7e) (w 0x27343b880c10dde 0x48c03880330b5e 0x225c15c800e81bf 0x1bbc1ed8715113e)) (q (w 0x1c401980c10e0a 0x350c020400f8246 0x37c00781ab0302 0x1bbc14b80d30722) (w 0x48c03880c10e0a 0x20442b08014801f 0x2b400ac00f01ae 0x1c4014882080e3))) (q (q (w 0x3e00a800f0ac2 0x3c14b80010f81 0x40558846802b 0x2822014c0150722) (w 0xbc417980dd02b6 0x185c01d80411a5e 0x207c29381ab0f96 0x1c1412f81390dde)) (q (w 0x85c1c880330182 0x3c01488111042 0x10141de400f802a 0x20841c8881b103a) (w 0x3c6ad8030802b 0x17c17a87f28053 0x204400081af08f2 0xa5c00785a301ae))))) (q (q (q (q (w 0x1f7441240318052 0x35c01881668077 0xefc57140319022 0x29bc2a684290c6a) (w 0x144402f85ad08c6 0x130409884050926 0x3c2d18031025a 0x3e0008029052e)) (q (w 0x1d74395858b0ca5 0x53c22d8ced167e 0x158410e8b7d1762 0x2d6417b80a91452) (w 0x207c412809704ea 0xa5c20288131042 0x337c4ba83871022 0xf6c3d587150002))) (q (q (w 0x3c01980310722 0x237c255838e801f 0x206c00780d7027a 0xa60008297080a) (w 0x1f8c0ac82071125 0x35c0c98033122e 0x204412f80c10e0a 0xd416e4031801e)) (q (w 0xc4020c12d0092 0xaea018c029001e 0xa5c40d84050956 0x3c15080d70002) (w 0x1444289871a80e3 0xbd410380f50fe6 0x204420284790d1a 0x1c401880d70002)))) (q (q (q (w 0x1c4020800f052e 0x144457d4031801e 0x1a64020c7d70fe6 0x11c0204097944a) (w 0x38dc40c88150e76 0x1c404b812d006a 0xf6c06087150dde 0x2044202881f0356)) (q (w 0x3c0008033052e 0xaea018c03101ae 0x298c15340338932 0xc141078bfc806b) (w 0xc84346829f0546 0x30438283db0e2a 0x35c01881668083 0x27441240479022))) (q (q (w 0xc414b8001080a 0x11c40880d7001e 0x8bc138400f8052 0x25b440d40298846) (w 0x11e007880e8063 0x205c164849f0901 0x20842c088130cba 0x41ed87ab103a)) (q (w 0x36544e74071808e 0x1e041608700812f 0x20842c08813155a 0x11e32d8046813b) (w 0x14c412407180e2 0x220c201813080a7 0x2ae2e389468153 0x1c457d85110075)))))) (q (q (q (q (q (w 0xc400088131022 0x204c164800f101e 0x12ac12e403b8002 0x108428a8afb1036) (w 0x1cf410382f7104a 0x1c401d82c90d1a 0xee00088131022 0x25b40b984b71035)) (q (w 0x3424177889305a2 0x1a345b48207104a 0x1c41ed87150592 0x204c408800f101e) (w 0xb2432b400f8002 0xec3eb8813001e 0x1cf2007c0470002 0x204440982f50592))) (q (q (w 0x3e00787f30002 0x14a014c0291105 0x4c457d84230a22 0x3c1c886eb1106) (w 0x1c400088111026 0x1fec4b588748003 0xb54000400f90da 0x86462980088077)) (q (w 0x11e0008d4f0aba 0xbac265885b05cd 0x16ec0c48047000a 0x11e000855d1a9e) (w 0xb9c06184cb10b5 0x32029c00105d6 0x204c038c00108e2 0x8d41cf8630815b)))) (q (q (q (w 0xd240ff80ef05f2 0xa443b08157126a 0x2b440980011a9e 0x197c42f4047808e) (w 0x1f3a023c04700ce 0xc541ed8715080a 0x353c60e86cb0002 0x11e0008047062a)) (q (w 0x2b60008d4f05cd 0x17ac069c07f0011 0x353c050839906ca 0x6343f040d78002) (w 0x2b43c78de909da 0x4103882107b6 0x9542de83490732 0x23c1ab81890b76))) (q (q (w 0x40238d4f0aba 0x35a023c04706f6 0xe641b9855d06f6 0x9c19540ad8002) (w 0x401d81b50b2e 0x35e34a8cf4804f 0x9c16782e718a6 0x6447840dd8002)) (q (w 0x13341f083eb0c26 0xe6c2c08385067a 0x2184127883705c2 0x1e3c431886510be) (w 0x174435a88e707b6 0x1cb43064019878e 0x37e0008b470a0e 0xe1447186270fd5))))) (q (q (q (q (w 0x2dd41f583e106be 0x386434284db11ea 0x1d7c4a98a110df6 0x3d6000854107b6) (w 0xb4c1f486fb10cd 0x444004835900fe 0x1e2a091c00102ea 0xc1c36283ab0606)) (q (w 0x57c5d985a1083e 0x210444c8807113e 0x174447383db0e2a 0x4e407a881a8273) (w 0x19bc2a080df0246 0x3740d08019036a 0x1a2206fc001008e 0x36bc4a987130df6))) (q (q (w 0x40878b470a0e 0x4f6103830081eb 0x1a120adc40f17bd 0x6842d085bd0b9a) (w 0x398c4594167903a 0x46440b41718f56 0xf6c0b381708233 0x2eba0b3c66f01b6)) (q (w 0x2d1c2838daf1672 0x5ce000810f049a 0x59a0adc15b0fc5 0x6d402380dd01be) (w 0x3d40b940df8002 0x11c06e80df0d96 0x49c102809281bf 0x89441e883f0fb6)))) (q (q (q (w 0xb0c0b88c050572 0x239c1ed87151026 0x37436582cf0ba2 0x297432140938002) (w 0xeb207ac0010b7a 0x347c465822316da 0x160426680f50a12 0x174435a83db0f1e)) (q (w 0x56c20f40f58aa6 0x3d441e880310de 0xf6c3af87150736 0x121207ac001183a) (w 0x2aac15d83070942 0x30140af841f1766 0x21044398899100e 0x1d7c38a817101ea))) (q (q (w 0xb3c2e888e707b6 0x1b2c33780db1026 0x30740498001183a 0x402380dd01be) (w 0x136c1c28df88127 0x22742df868f0b52 0x94c32880af0aa6 0x174435a810f168e)) (q (w 0x37e00085af139a 0xcf41f488ab01a5 0x154c3628acf070a 0x5d40d085d111ce) (w 0x16fc0b440f58002 0x209207ac0f5113a 0x1d7c07a881703ce 0xda441640f587b6)))))))) (q (q (q (q (q (q (q (w 0x2ecc12b85c50b8e 0x19442d0860512d2 0x210444c88a702be 0x206c06f810d01ea) (w 0xf6c3d5875f103e 0x16bc4e685d111ce 0x28343c340f58342 0x1eac41f88a30532)) (q (w 0x1242a0415b87b6 0x209207ac0f502cf 0xa6c43741698a2e 0x20840b48171913a) (w 0x60602e813482e7 0x206c06f810d02e6 0x407a81a1103e 0x223434585a081bf))) (q (q (w 0x81410388a881eb 0x49c0ac8a230692 0x1c3460e810c8317 0x62c44e85bf0c6e) (w 0x181435441938002 0x1eac3c781931082 0x174447383db0f76 0x67660e80008327)) (q (w 0xf6c3c78581163d 0x604000417182e2 0x2ae25080aa8303 0x25a45d982570e1a) (w 0x194430283ed1556 0x21cc44c88a702be 0x1eec3af81711082 0x27342e888e707b6)))) (q (q (q (w 0x67408681810b5e 0x37c40f881b0326 0x2112049c0470126 0x37e2198179083e) (w 0x20b8c1c51375 0x5a440e417985d6 0x64e2a9889c82d3 0x5a640f81691041)) (q (w 0x207ac0f5111d 0x9a4000419f84ce 0x6ae13580008353 0x20d8c1b90001) (w 0x109c00041b39a9e 0x44e08980008373 0x2088c1110001 0xb8c000410f821e))) (q (q (w 0x42e0858000839b 0x2083c1070001 0xbb4000421185ce 0x87617480008433) (w 0x2111c03b04c5 0x5d400041b5836a 0x8d6139800082eb 0x2126c26f0001)) (q (w 0x24fc000424f93fe 0x96e629800084ab 0x212ecad90001 0x71c00041c38386) (w 0x7260e48000838f 0x20e9c1d30001 0x2c7400041e383c6 0x98e69c800084bf))))) (q (q (q (q (w 0x2133cce30001 0x37f400042699bd2 0x9be6f7800084d7 0x392a138cccf0001) (w 0x7f400042738076 0x7fe0ff800083fb 0xc4213ac6250001 0x251400042838076)) (q (w 0x84e1098000851f 0x210fc21f0001 0x2cc00042998586 0x1a601d80688167) (w 0x2150cf310001 0x190c00042a78cf6 0x8c611880008583 0x2161c2c70001))) (q (q (w 0x8f400042c794ba 0x9261248000847b 0x2047c08f0001 0x10dc000425984b2) (w 0xa1e1438000859b 0x2144c2890001 0x1f3c00040bf817e 0xa7614e800085a3)) (q (w 0x2148c2910001 0x2f8c00042d38df6 0xb765a3800085ab 0x2170c4770001) (w 0x1c6400042e3996e 0xba6709800085cf 0x2167c2cf0001 0x5ec000405d80ba)))) (q (q (q (w 0x426084800082f7 0x2175c7590001 0xbe400042ed8ec2 0x286050800085e3) (w 0x20c4c1890001 0x7c00041cb8396 0x360068000803f 0x2179c2ff0001)) (q (w 0xc3c00041e583ca 0x58e01d816285eb 0x217bc34d0001 0x1cdc00040e781ce) (w 0x8b6116800085f3 0x217fc3510001 0x2f6400040d181a2 0xc1e1bf8000860b))) (q (q (w 0x2187c8ab0001 0x704000417d82fa 0x70601d86ac8003 0x55a01dc03b0081) (w 0xf0440d4041832a 0x1a22188c179021e 0x254c6d78d6f09ae 0xb7608782dd0a0e)) (q (w 0x1284181840f0635 0x11e43f9839b0fc6 0x2084409881b0256 0x24c16e8071101e) (w 0x71416b4303808e 0x43c10f82eb0166 0x6e422682e6862b 0x79c3f9431785ee)))))) (q (q (q (q (q (w 0xc542388817104a 0x11c408c41e79036 0xf6c3af81e7062b 0xb7a0f3c3030126) (w 0x3408c42df831a 0x207a08cc09308e2 0x12e440a8825016e 0x11c440b881b0342)) (q (w 0x11c04981e70232 0x7bc1768170816f 0x1bb426d82750256 0x11c440b881b0932) (w 0x2dc04983db0ebe 0x3e34e800e8257 0x2dc09581190621 0x4c416e819c816f))) (q (q (w 0x209208cc049001a 0xe4440e88210486 0x4640b8c80f0257 0x206c02380b70126) (w 0x10b424f847e8127 0x4d208cc17513ba 0x4b408c810f00f6 0x60208cc81b0722)) (q (w 0x1f4408c41358236 0x24e05b8093008e 0x2dc049805d1ad5 0x209425388028127) (w 0x340ce8135036e 0x24c37580491036 0x7a049c0b7101e 0x44410e401f8cba)))) (q (q (q (w 0x5d400f82f7060a 0x4662cb82ac816f 0x3a6074865d10ed 0x1744473888f111a) (w 0x2dc32f886d06f6 0x2de0498821008e 0xc1400481110431 0x223a09ac02f003e)) (q (w 0x197c446886d01d2 0xdec41085d111ce 0x11c04980b7026a 0x134c1f58716808f) (w 0x24e1ac844307ce 0x150205bcab905ad 0x2e3c1c9833b0126 0x11fa049c07f0efe))) (q (q (w 0x1d2074c8170932 0x1fc1ac83e707d6 0x1ef43f741358a82 0x55c70381348303) (w 0x8b403f80b70efe 0x1f347454135808e 0x1ef41ba81f91362 0x31fc40f419d86a6)) (q (w 0x1a0c2168635103a 0x7e44d887cd0922 0xd4c0ce8813027a 0x242d789cd1c0e) (w 0x15040d981750222 0x168440f413d808e 0x4f413d85bd103a 0x207a09ec1b30342))))) (q (q (q (q (w 0x124440e8a0f0f3a 0x1b0c01288170926 0xb7c0fd81f90a3e 0x27341ed875f1572) (w 0x1014192419d8b5e 0x204c3f781b7840e 0x8b409e819d0302 0x4d41ed8715008e)) (q (w 0x43c0ba81110012 0x4d610e881b0366 0x14c43bf8ae70675 0x1f44074413d80fe) (w 0x111440d8009027a 0x11c173842d089a 0x156c09a847102ea 0xe0c20041818366))) (q (q (w 0x2dc09e8157088a 0x19f4591413d88e2 0xee40ab8ab91d5e 0x8bc16f87ee833b) (w 0x10b4200819d0a3e 0x43c238881701d2 0xa543a583db0ebe 0x6040888009027a)) (q (w 0x8b42ad813502ea 0x4d640d81b3008e 0x12441ef83d90625 0x27740ec85411a9a) (w 0x31c0d4827104aa 0x5d402382f718de 0x6060d98135039a 0x11c09a81cd0126)))) (q (q (q (w 0x223c4d280ae8127 0x2fac26d8632833b 0x1d7c002827702a6 0x2fa444e41e787b6) (w 0x273430f81e70c6e 0x277421685af0e12 0x8b40c0819d0126 0x5d40d981a1008e)) (q (w 0x24e09a81cd04a6 0x10b43e880e91035 0x2cc05b89dd08e2 0x4d40e680930372) (w 0x24e02381b302ea 0x7fc11780f91035 0x157412c82c3021e 0x2de0568093008e))) (q (q (w 0x3c0c135844f0541 0xd240ef80ef05e2 0x6ac11a81d902ae 0x11c11680b70422) (w 0x6dc42f40b78126 0x17345f540e98f7a 0x6dc01a40f9845a 0xf6c38a80e901f2)) (q (w 0x1ef455c821104a6 0x24c023817903fe 0x132412e4035816e 0x26ec077800900a2) (w 0x8d40ec81570692 0x24c01a82110356 0x1baa01ac047045a 0xd4028c12d13b6))))))) (q (q (q (q (q (q (w 0x204a01ac031008e 0x6a430640338066 0xb0c0da8047843a 0x370417d409385ee) (w 0x70c04980b780fe 0x62049c0350586 0x81c0d080dd0602 0x39a074c2c30126)) (q (w 0x3a409686cb0a2a 0x70c04981871abe 0x5e401a82c301ba 0x20746e188188127) (w 0x684073c81f102a 0x24c0f185d10d6a 0x5e401a81c30aba 0x40c28b877a8127))) (q (q (w 0xabc78b8c6681d3 0x3a41a088f10abe 0x3394074855e81df 0x68440f80f501de) (w 0x273410e82530ca2 0x3be2ae81890b5e 0x3bc103813b025d 0x3d401a821d04a6)) (q (w 0x3be2ae81890342 0x37e06f841f1081 0x3e609389171079 0x40e3f28b2b0fe1) (w 0xd640ab81a905ed 0x8140de89cf031a 0x89407c81590206 0x150410e82530ca2)))) (q (q (q (w 0x1c14077815b0032 0x239c1ed87bb0182 0xd42d789cd0ba2 0x68407a8175036a) (w 0x3be2ae80930312 0xabc1a080e9116d 0x1e6444e40e98342 0x3e64548103110a)) (q (w 0x5741b483fd0155 0x16842fd888703c2 0x18143f6815f114e 0x3e444c88891082) (w 0x55c4e7827d067a 0x81c09d8935030e 0x1e3c40f80e90656 0x239c1ed87bb0f56))) (q (q (w 0x3d40ba81b50ba2 0x2ae2ae81890342 0x221444e85bf01fd 0x12841d388a481d3) (w 0x229c0f082570966 0x3014328864902be 0x226444488410c0a 0x174435a83db0f56)) (q (w 0x56c06f85af139a 0x35aa07cc0c10e3e 0x273c0c382050652 0xd0429182af067a) (w 0x3bc09683910932 0x5d401a82950e96 0x24c0c481a101ea 0x370c44e40ef8aba))))) (q (q (q (q (w 0x12841d985bf09ea 0x1a745ef839b0f5a 0xf6c3af865100b6 0x16bc4e685d10d6a) (w 0x43411b864e80b7 0x3fe1ed875f02e6 0x1241c884990631 0x62407a881f01fe)) (q (w 0x12a414140ff8aba 0xa042df85c3108a 0x5cc06f80f900b6 0x1ad40a180c10e3e) (w 0x16e0ad84690ba2 0x3d407780ff002a 0x157404981890342 0x62c0744093806a))) (q (q (w 0x3a6129821881bf 0x6ba049c09302f1 0x1c417f80b305be 0x87c16f80b281df) (w 0x3bc03886cb1ad6 0x2dc17f40b38126 0xd41758157126a 0xc540d981b50142)) (q (w 0x206c05981710126 0xe40bb40ef82f2 0xf6c3af80930073 0x24e07780350166) (w 0x20741b382790b65 0x3d640783910092 0x208440e89651029 0x24c1c88499104a)))) (q (q (q (w 0x24e40d80ef0166 0x312474681bd0fd1 0x183467a81530c6a 0xbdc6e680c50922) (w 0x81c24980b7051e 0x28415c87e30d42 0xf6c11287ab036a 0x203c2cc88170366)) (q (w 0xa3c10380b68167 0x2cc42081390fc6 0x19bc0d981a10142 0x68401a80dd0032) (w 0x1d1a059c1b30126 0x56c00c80f9141e 0x68401a80b30156 0x1c409b40198366))) (q (q (w 0xd45fc40198032 0x1c409540198032 0x644078167002a 0xb0417481c68033) (w 0xd7c26d809a8157 0xa34669802b0986 0x81c16c80090146 0x8c4108825b0582)) (q (w 0xa543c78755059a 0x16d42de80a107b6 0x6242dd80ab070a 0x208204dc0f70aba) (w 0x6146e040b381be 0x96c0e482d90012 0x24c01a809b0142 0x24d4166409b8032)))))) (q (q (q (q (q (w 0x316176822902ae 0x4fc47886bd0161 0x1041f3822b07d6 0x6e416c807f0056) (w 0x84412d82070356 0x2841ed878f059a 0x2c600c809b018a 0x6e416c807f1b81)) (q (w 0x2c4062c21104b6 0x6405080350136 0x2c60d580408137 0x17443c788e70165) (w 0x340c4881f07b6 0x56024855d002a 0x81411580b10421 0x2152058c0711ad6))) (q (q (w 0x2ce03f8205051e 0x3c140ac85811045 0x2cc0e5825f103a 0x2c605881890aa2) (w 0x5405880350189 0xd405080190136 0x9c04540158126 0x660d98015006a)) (q (w 0x20f441c8dc31069 0x23d431a852a804f 0x1eac2f685ef0966 0x21ca04dc5bd07b6) (w 0x2c644c88891b86 0x26e3f182b90135 0x11a430780270162 0x6402d866f01b6)))) (q (q (q (w 0x174435a81a10366 0x78a00cc015006a 0x1f8c409402791c2 0x35c108405b901e) (w 0x2ce16780b184b6 0x542ae80270032 0xd404580350126 0x22e0388019802a)) (q (w 0x1c4404d85810a11 0x1e3c409880f103a 0x54045882107b6 0x641ed875f0072) (w 0x3d200cc015006a 0xa543a583db0f56 0x5640d80150032 0x78a00cc2530439))) (q (q (w 0x287a01cc0270386 0xb1c0ab8041145e 0x1060d985d30512 0x1bb41c289a9102d) (w 0x1c743a7892f1542 0x101440982db0e2a 0x20940bc80f7047a 0x6cc40788191a7e)) (q (w 0xd400a822d0082 0x80c6b540419036 0x6cc00a8041047a 0xe62ae80388117) (w 0x7dc03b828f05e1 0x1043658d6b00e6 0x6cc0458039047a 0x2072020c015006a))))) (q (q (q (q (w 0x7242de81a10b42 0x1ef4038881f1d5e 0xa62039c0150082 0x1c7c35a820718aa) (w 0x268406085d10fc6 0x207440f84051026 0x540208073101e 0x1fc3bf8b668117)) (q (w 0xca049c21f0a26 0x22c2388817080a 0x1ce40d803380e6 0x1284395839d1025) (w 0x17140eb8bb306d2 0x283c4d0850f0a3a 0x207c40c8d3f104a 0x1eac3dd88e7103a))) (q (q (w 0x541ed85d10ebe 0x203c01a804100e6 0x1ef43bc83748117 0x1040398015045a) (w 0x11c437688168137 0x81c05b821f19ca 0xf6c3af80370fc6 0x10403980a10136)) (q (w 0x206c407808b006a 0x4b44ed8d6a806f 0xde00a8115006e 0x1bb429084df0e71) (w 0x20542638f230abe 0x1d5404588191a7e 0xcc1ed82950ebe 0x206c0208037006a)))) (q (q (q (w 0x56018801500a2 0x1a1a018c2b905a1 0x55c2ed8ea91576 0xce10881ab087a) (w 0x27d41a580bf0921 0x112c18782d50bc2 0x10140524035802a 0xbdc01a8540806f)) (q (w 0x2524269403582f2 0x17841ac83e70122 0xd403f8541171e 0x112c4ee4035802a) (w 0x70c0bc81b305ee 0x1352020c0350a82 0x7ea028c4fb0b0e 0x52039c157038a))) (q (q (w 0x285c0c9408b81fa 0x56c10e8253015e 0x5402881a10116 0x27742d789cd085a) (w 0xd40e181790366 0x61c0c7802c8117 0x2a4454e8b330702 0x22c5358d2913ea)) (q (w 0x6d42478489091a 0xe8c4ee844300a2 0x140bc81c30366 0xb600a80350082) (w 0xd62058bdb0675 0xd2020c4f704fd 0x11c418b8e7b00fe 0xbc05681790ab6))))))))) (q (q (q (q (q (q (q (q (w 0xc5a017c0150082 0xd9c2b7404182ea 0x5e2028c80f080a 0xb4161855b0082) (w 0x1f44682847e8083 0x10400189dd085a 0xbc23888170586 0x89c70a4003805a)) (q (w 0xdd40cd8232805b 0x6a414e81570822 0x1a12020c1b5043a 0x122c741833905a6) (w 0x5d46af8057129e 0x10410281ae8117 0x5416185410116 0x3b457740418006))) (q (q (w 0x22e2088b07196a 0xbdc03f835900ad 0xb0c2a0808b0082 0xc8a020c0150006) (w 0x55c0ec84911b8a 0x8740d480c718de 0x11c583854114aa 0x6d400a82c305ee)) (q (w 0x11a440f404782ea 0x87434a86810b7a 0xb0c0208047000a 0x5a2020c1a10006) (w 0xb0c02080478342 0x328404485e480af 0x60c0c381d30c12 0x10442708eb100fe)))) (q (q (q (w 0x5400182c300ae 0x3b2a020c041036a 0x15e4ea87ef0322 0x9da044c24f0655) (w 0x1ad407340918176 0x684020809b8ba2 0x1060bc80030586 0xb92052c20700b5)) (q (w 0x10400180af88e2 0x10607d881c8007 0x205440c86790d99 0x26e205bc81f104a) (w 0x16205dce150b26 0x19440e88151092 0x543f780570176 0x19ac1694057902e))) (q (q (w 0x6cc27d86850246 0x684001801502d2 0x122c26e40bb8366 0x5d40d989cf1abe) (w 0x81419581ae81af 0x192c2a080d7030e 0x5467a85970c1a 0x5a405d81b3036a)) (q (w 0x276205dc1b30342 0x167c3d440d780fe 0x13841a589e7030e 0x4440458eb11912) (w 0x10442a080d705ee 0xc0d980150176 0x124c3a9880e8117 0x1a1431a82d3159a))))) (q (q (q (q (w 0x2ee0b484fb19ea 0x2d412b838d1411 0x186c3628bb30b8e 0x20544d085a10c02) (w 0x203c40f8825141e 0x2ec2a084b1103a 0x5408882f70016 0x239c00181b50342)) (q (w 0x22c2d789cd0ba2 0x174435a80e70366 0x22e0d081b30116 0x14e2ae80530b75) (w 0x17fc2a0877d0a8d 0x132c02981890476 0x542dd808f03fe 0x216c10840538aba))) (q (q (w 0x22c088801509f6 0x160438040bb8006 0xf6c3c7881d1042 0x36c06984e081b7) (w 0x44c00a81ff040e 0xc04580530222 0x3f401b40d38176 0x1eac05d8015006f)) (q (w 0x22c02980d307b6 0x1ef402d40538006 0x34e0ff80bb840e 0x14e045800300a6) (w 0xb8476f840304a1 0x8c206dc17d032a 0x36c51785470a22 0x2ac1798541088e)))) (q (q (q (w 0x2ae2ae85bb0312 0x47c1ef8dcd0921 0x1df423a81bb08a6 0x8ec2a08d6501ae) (w 0x329c04780ab0822 0x2842ae80150b76 0x6ec1ac89ce811f 0x96c00440ab8142)) (q (w 0x2842a080ab00fe 0x14c0458003011e 0x5417980b08157 0x14c05580390116) (w 0xf6c3d58015006e 0xde02980ab0072 0x1d5440c8cc11e45 0x16942de80f7052a))) (q (q (w 0x20744d088151092 0xe440f85d10d6a 0x324c1f585f88117 0x58c01e808b02aa) (w 0x10c421d85bd03a2 0x13142d284db0766 0x21240738f231342 0x207440f88151032)) (q (w 0x17443aa86b5006e 0x14c0558039052a 0xde00180f7002a 0x45c00e85110d05) (w 0xc00a825b0422 0x760d980ad0142 0x8a417680830691 0xc42b5881302b2)))))) (q (q (q (q (q (w 0x3042e8871f11ce 0x207440788210b02 0xdc00e81890aa2 0xbb40ec401d8366) (w 0x6cc00e802d805a 0x25a00ec037002a 0x104c0d7403d9dbe 0x119c1c1854700e6)) (q (w 0xd427b84450802 0x11c473d82f700fe 0x7340da855b0222 0x540018037003a) (w 0xbda01ac037015e 0x7340da8111027a 0x38dc049814880a7 0x15a038c01500e2))) (q (q (w 0x14c03884e1030e 0x6d401a811508e2 0x156c01b8003002a 0xbb40e24035803a) (w 0xac48a81ae80a7 0x8440dc82d900fe 0x5408881ff00a6 0xd405080370006)) (q (w 0x740508037018a 0x5401a802d006a 0x6340ab4003806e 0x16043b9401d8456) (w 0x18642028813104a 0x101465e402d903a 0xdc0018040806b 0x7fc02981308007)))) (q (q (q (w 0x1242a082c3021e 0xb0a01bc1b30006 0xdc0d98039011e 0x12400680a88073) (w 0x55c49a83308083 0x6cc11482ed03fa 0xac48a888280a7 0x4c4147807f0416)) (q (w 0xc096801500a6 0xae16180390366 0x6cc019818d1105 0xe4401680948067) (w 0x740ec80270aa2 0x81c01982110356 0x4c4083810b03be 0xb0c015802700a6))) (q (q (w 0x4b40d980370072 0x59c001401d8006 0xb609682f88057 0x118c3fe853f0595) (w 0x4c4019c049025a 0xc00e802f005a 0x363a016c02b002a 0x175401e402f821e)) (q (w 0x12419783f3030e 0x54096838b005e 0xe2c148802f018a 0xca017c12d002a) (w 0xb40178131021e 0xc00a80a10056 0x4b4014402b803a 0x276c00680fc8053))))) (q (q (q (q (w 0xb6024812d002a 0x1e3c40e805d0139 0x54016802907b6 0xe00e802b0006) (w 0x43c096807b1b1d 0x20740aa8814803b 0xb63c988128057 0x5e2017c6e7102d)) (q (w 0x1b4c3ca40338342 0x2adc1c48804806f 0xf5454540398cee 0xdc01c888b0ffe) (w 0x30438f82950eaa 0x1fe43c18868806f 0xe6431885910ba 0x15740df83050421))) (q (q (w 0xc00a802106f6 0x44c004403d8366 0x5401080538222 0xdea010c2c30006) (w 0xc01080270aba 0x84a010c2c3007a 0xa01ec003003e 0x61c30540578cba)) (q (w 0x5d402b80971942 0x10447588003003e 0x84c0014071802a 0x141d1837a80e7) (w 0x15c001817500e6 0x15e0bc8021007a 0xf4001809b06f5 0x5e40d080570042)))) (q (q (q (w 0x3940c787ee807b 0xce45334057836a 0x377c2f1865d066a 0x540da80210006) (w 0x25c0c1811880e7 0x7c17b865d017a 0x5d40da80210006 0x39c039803d039a)) (q (w 0x840d085d10d6a 0x1ce001837b00e6 0xdec0398021008d 0x7c54440478006) (w 0x13ec53b82f70a5e 0x8400180150222 0x1c404d4073807a 0x6840108b0700e6))) (q (q (w 0x54023865d06f6 0x59410d40738006 0x1f5c18585fb04ca 0x205c41280eb103e) (w 0x1c7c40e88130fe6 0x2c00f80e30182 0xa5c087811105ee 0x19741bd80670052)) (q (w 0x540398057007a 0x2e0018021008e 0x1cc00580710055 0x84023837b0cba) (w 0x7e108800b8006 0x2c108819f0c19 0x54001817b0042 0x1c1a00ac00306f6))))))) (q (q (q (q (q (q (w 0x7c129802b941e 0x54010800300ce 0x77a00ac00306f6 0x7c0cf824d03b2) (w 0xf4001800b002a 0xde41f7859a8007 0xd6c03f83e70afa 0x81c110400b8192)) (q (w 0x26fc6a48cfe802b 0x7140d482f706b6 0x5641958187126a 0x76c2b782a5055e) (w 0x87412980c10e0a 0x7e0d980030cb2 0x10b421a84d31071 0x21145958a1709b6))) (q (q (w 0x1eec4e68841107e 0x94c1ed85af003e 0x196440b80d1043a 0x2da00fc1b30006) (w 0x5d40d086590746 0x6cc00f800301a2 0x31c4ee80b68043 0x6cc0d0801f0042)) (q (w 0xc068821d02ea 0x14200fc0031ab6 0x874129801f0cb2 0xd2200fc1790006) (w 0x80410e40218aee 0xc0688f3502ae 0xf60d981b5003e 0x1fc2be81a707cd)))) (q (q (q (w 0x872023c0c906b6 0x55c02382f70352 0x6d400f800302de 0x1e8a028c1b30872) (w 0x19641d140579572 0x1c60d981750006 0x105c5358061019d 0x209431b88130d36)) (q (w 0x18660a840515f6 0x206a039c58f06a9 0x324039894f1012 0x2fac0d484db05ee) (w 0x196440b828502ae 0x10e40da801f0006 0x1ee10e80510366 0x34fc40a80690fad))) (q (q (w 0x1a640d881f1032 0x18409483c50bc9 0x5d408d8069182a 0x1cc071828d007a) (w 0x6a403882f70192 0x7c21c805702ae 0x1ec10e81b50006 0xd2028c1b300a2)) (q (w 0x14402bc0c10e3e 0x55a01ec03d00f6 0x88414282f7060e 0x1b2c6b5822f022a) (w 0x4b402489db0052 0x6cc0da8439007a 0x356c0bc801f0006 0x1964172401f8006))))) (q (q (q (q (w 0x10e400582f70222 0xf6001801f0366 0x206441284e50ced 0x5402d4051821a) (w 0x13f46d04015835e 0xe1422e84cf0bae 0x2cac2d4881b09b6 0x34441285bf0536)) (q (w 0x207c40a87f3002a 0x44417b86591042 0x1eec0d08003021e 0xf42e886b507b6) (w 0xa00ac1b3003e 0x5401780618cb2 0x3dc01e82950eaa 0x1b2a00ac1b3003e))) (q (q (w 0xbe00180d10082 0xbdc088810700a2 0x10e407b80030016 0x4c2005c3910366) (w 0x1d54373810f003a 0x541c8800b052a 0x2e0d9801f01ee 0x209431b804d0965)) (q (w 0xdd414382af0afe 0xa140ab8e070f7a 0x1cc0da80470cb2 0x7c08882f70192) (w 0xc00581b30872 0xa140ab8e0700ae 0x32432c804700e6 0xc087811105ee)))) (q (q (q (w 0x6cc21c801f036a 0xeec6b440158016 0x2c1c20883a50496 0x10d424c8124803b) (w 0x7440c87f31036 0x5bc0ab817501ee 0x5432c8817036a 0x10e402382f7020e)) (q (w 0x7c001800b0366 0x52c2b8809e803b 0x1ef469682870c12 0x2a7201ec00313b6) (w 0x104456b83d70ae2 0x26d4016807c8083 0x41c00e803d0082 0x11c32c82f7102e))) (q (q (w 0x7c0da8003022a 0x5400581b30872 0x19643c28816803b 0x7c07b8003005b) (w 0x5600e80150366 0x41c117822105ed 0x276c01486cb1ad6 0xc0058015025a)) (q (w 0x2e0018d5b003e 0x9bc16c857907d1 0xa3c118825b0212 0x7c00182c500a6) (w 0x14c00f40158016 0x34405182c0803b 0xbd400f81ff007b 0x7600e80030016)))))) (q (q (q (q (q (w 0x203c507849f0ea5 0xc00e8659102e 0x1062bb825e803b 0x2c001828f0212) (w 0x7c00a801d004e 0xf40a68210808f 0xbd40ef8659102e 0xc00e8047000a)) (q (w 0x2200ec00b003e 0xa4c40a403d858a 0x288c012807719fe 0xf6c3c780090192) (w 0x44c0ff8207007a 0x2c00f80030222 0x42c01e4047803a 0x2940e4403d820e))) (q (q (w 0x136001800b01a2 0x196440b803d00a2 0x2c00f80f70006 0x74023802d008e) (w 0xb600f80f70006 0xf62e982c702ad 0x1014185849f12c1 0x209450787f31026)) (q (w 0x341c01e8659102e 0x7c08781ff0f7a 0xc005802d057a 0xf6167803c808f) (w 0x540238021004d 0x86001801f0016 0x841178dd30081 0x7c00a8047004e)))) (q (q (q (w 0x204a010c02d0006 0x1e9438f880f0062 0x205c108825300c6 0x8406489bd0cb2) (w 0x11c0138551007a 0xb415e801f002a 0x14a00ac0030016 0x288a010c003058a)) (q (w 0xa3c084826f0556 0x2c00f82c50042 0x34c00f40278006 0x2cd2018c00b005a) (w 0x26ec0d189db0132 0xf401b8038807b 0x30d44078061102e 0xc4dd81df020e))) (q (q (w 0xb4005801f01ee 0x1340188027002a 0xba00ac02d0176 0xa3c0284027851e) (w 0x9c010839101ee 0x540058003058a 0x99c1964021803e 0x9e08381df038a)) (q (w 0x1d541c880f70dcd 0x4ec6c7402d852a 0x2c013802d03fe 0x7400a8021025a) (w 0x1745564021803e 0x65c3854027851e 0x9403b8cff1ad6 0x1406481df1446))))) (q (q (q (q (w 0xc00e8021004e 0x54096800b003e 0x860148d6a803b 0x1b2c117810703bd) (w 0x744ed80290042 0x2c00f8015025a 0xc32d80031ab6 0x1cac74e84b28007)) (q (w 0xfec1ff820d0be2 0x7d419d87d508aa 0xf84032834b03e2 0xabc06683eb07ca) (w 0x124120881b0656 0xf6c3d5817f001a 0x2e00185d112aa 0xc00581011489))) (q (q (w 0xcca005c00d0342 0xfac27685090b02 0x20840a3810107ca 0xf6c3c780050016) (w 0x664763400b8006 0x206c6e8832b019a 0x3402481410482 0x767078326802b)) (q (w 0x21400e81470029 0x5b42d885d90016 0x9ec2de8d3303ba 0x1c00281a10006) (w 0x2e10e8d4504ee 0x5629684e51031 0xfca00fc2770439 0x8fc39940218282)))) (q (q (q (w 0x9640d8021136a 0x87401281471a89 0x2fe2013c55d1b8e 0x3252014c121025a) (w 0xa7a016c9e50086 0x15ec01686291626 0x24bc0148855136a 0x94c2d7893b052a)) (q (w 0x12b44574029843a 0x23a47468581094a 0x186c2dc86d50aaa 0x209400a8637061a) (w 0x20846a28145021a 0x87412980b90052 0x1eec4e680270046 0xf6c2d7878f0f56))) (q (q (w 0x6c46e3815702fe 0x560d0855d0b3a 0xaa40b6815119f9 0xc00f8007002a) (w 0x8400e40158016 0x3c07940218342 0xd8424888171a96 0x293428d8465066e)) (q (w 0x9411f882104aa 0x68400e8021000a 0x1610e876f017e 0x74002814707e5) (w 0xc0d0800b002a 0xa7a002c179003e 0x2e2d7893b020a 0x9ca002c0051025)))))))) (q (q (q (q (q (q (w 0x560e7800f8db6 0x2074407803311f9 0x17444aa8005042e 0x2052002c8210006) (w 0xac414f401d9de2 0x1c0b6401f84ae 0x180c6ab827705de 0x9ea003c179043a)) (q (w 0x9ea010c0050ba6 0x3a2011c5a10b7a 0x584011829f0342 0x2074407881f080a) (w 0x1c01085af1276 0x4ca003c003000a 0x12bc40d8a570b62 0x16742f487a11032))) (q (q (w 0x35645014021904a 0x21c078881b1b36 0x162403280211956 0x355c0ab81790342) (w 0x20744078a0f104a 0xb8c00380030a82 0x245a010c0050aba 0x5842d7893b0032)) (q (w 0x84001881d1026 0xacc14f4019901e 0xfc504402184ae 0x168436280110b8e) (w 0xfac25f40118b12 0x81c70a86650c16 0x5c31588150546 0x445058013068a)))) (q (q (q (w 0x186c010857f04c2 0x58477b8bb30dca 0x283c40f88251342 0x24ec2e888e7103a) (w 0x4600185af139a 0x1c0028019101e 0x203c17e8390800b 0xc40e85af1276)) (q (w 0x2ffc47e4005800a 0x5e412781a1103a 0xc2e88955000a 0xad400a8d2e800f) (w 0x4e10b89511202 0x2074410881302c2 0x1c54002827d000e 0xc2e8895507b6))) (q (q (w 0x49a00ac80f0b3a 0x2074410881f02c2 0x5440785d111ce 0x58431440158006) (w 0x8646485d08033 0xc15b80e90015 0x10542d883e4804b 0x3541524027972a)) (q (w 0x9c40a85df04c2 0x940d0858900ca 0x81c10a8c130fae 0x54002827d0fc6) (w 0x20742d7893b02c2 0x203c00388130006 0x1c0088014800f 0x5601980188023))))) (q (q (q (q (w 0x13c13080171415 0x10142fd89170546 0x224409820f103e 0x443378015040e) (w 0x1413e881d02c2 0xc00385af1276 0x93c1964007901e 0xc00a881c8023)) (q (w 0xc740404015901e 0x4440e881302c2 0x12409680050006 0x1600a8007101e) (w 0x17fc046835906cd 0xcac152836f048e 0x96c1298009065a 0x6842da821104ce))) (q (q (w 0x1447080190c56 0x16bc49d81610aba 0x35642a340078006 0x16b440d84db0926) (w 0x209450780f10d1e 0xa9c2de81a10b12 0x81c19589ab055e 0x54c001881d000e)) (q (w 0x385440d4007901e 0x203c195819b01e2 0x1ac6cd40099aae 0xcbc0d0858901e2) (w 0x2440a880f0582 0x20740ab8d57104a 0x157400382e30006 0x1eac08e880e800f)))) (q (q (q (w 0x3642003c00707b6 0x130c40b84db196a 0x31f41c28819156e 0x2dcc00280f70b76) (w 0x9c3eb40098aba 0x1624103821500ca 0xc00481a10032 0x43c01a4009903a)) (q (w 0x68465385bb0742 0x157400288e10b12 0x1d5400483db0e2a 0x204c001881d1702) (w 0x9843574011800e 0x16c2028c19053e 0x2054008806d00de 0x1d5449d801f0012))) (q (q (w 0x204c0b08b810b5e 0x203c0038003103a 0x12a4184800e8013 0x58400f869f042e) (w 0x207441288131042 0xf6c38a80070b3a 0x16bc49d85d112aa 0x1e40780030012)) (q (w 0x2cc41f380650041 0x11ac103833b0a62 0xbbc26583b71576 0x24a40d086850d02) (w 0xc51585d30002 0xe644fc40018aba 0x842004c8e10222 0x7d410381a10122)))))) (q (q (w 0x219c494400f83e6 0x68412d40118ba6 0x3e0b08589001e 0xe142848cc30985) (w 0xf9c1f4881907d6 0x16042b6833d0012 0x3dc2ae80011042 0xa543aa800d000a)) (w 0x174447383db0f1e 0x1903a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5132031531063209195170343634755622),(1,46),(2,126456052269171),(3,9298217485518098030624),(5,1035858704312188975),(6,16980295873),(7,747774121114298905312715202574),(8,9335137998015014068379),(9,53175245398903425531660500433637785632),(13,139102985576513),(14,936859786455662607),(15,11437499275394888933414),(17,9334863212459059896362),(21,9298212981919141748786),(29,2535583470432526721493883951562784),(34,1013428126611669137),(36,1761313),(37,7718232119),(39,307043890308155370335036063782),(44,463918595677175822),(45,105565330472992),(47,1139534415011225745),(51,1581239),(58,1135030261869314080),(60,4169432582852723466272),(70,936857583808274447),(72,7121262966002171396211),(83,139103052914721),(89,9335133493862677692531),(96,432),(101,311),(108,14315236386889651314720),(112,436892599731879950),(117,126457662332999),(152,12886179873),(167,222104838832168),(180,9298240005718479364138),(181,15201202598601915113504),(187,933974),(207,12282405043),(224,4206132396423546994706),(230,12013887643),(234,123705595404377),(242,9335137997462036176943),(270,1458330),(273,1378131176279400466),(284,1053958324973297819),(292,128654807236655),(305,120960977617053),(308,100617327837352),(310,35737282355232),(315,819754100241612915),(330,428),(349,9334489398843762212896),(351,7139717694814575338281875643105312),(355,139104060088490),(369,132506923581613),(370,14631485622),(375,139104396075184),(382,1396172515172605999),(384,4362469408),(423,139094730924064),(435,14362787863),(439,7600927850414001741839),(440,896306371543924375888534757391),(445,1499250),(456,704545),(474,113813212414094),(487,9335137998014946549874),(493,413),(514,12886392889),(525,15054128499941815476256),(560,206715971371064),(568,1761394),(577,1540279456911376406),(600,76473450475234845865468110),(602,1139543212648243414),(639,139102919499890),(641,139104395944141),(649,139102516387954),(664,132505379938511),(668,1585320401323032608),(686,15436898419),(687,53332488683552),(692,9335137998015014060238),(697,5838921778),(708,463901001343385614),(712,1139540463198052466),(727,420),(744,424),(762,2398324453952576552982),(765,517972787932479526),(768,63779392733266),(769,139104395567219),(789,463901001410535438),(798,13651153627726985224245),(838,35737886392352),(841,70730056599773140342210616),(855,222652312666118),(857,224853617901608),(858,3481963),(885,15033958433),(887,3547439),(890,3186995),(898,3547447),(899,8634112159971267207218),(911,3547457),(915,130307833077937),(933,3514711),(952,3449191),(955,139104060088434),(970,35738154885152),(1009,35737819283488),(1044,123624471534788698534379552),(1047,96723400707168338184691744),(1060,128657490829387),(1069,9335043393282626437235),(1087,68727194976312),(1089,12886081569),(1118,941321049181347888),(1139,3481959),(1142,24181431311148993462222862),(1163,1396151622304153638),(1172,1139543212648317130),(1175,3514721),(1181,3449143),(1194,3481903),(1199,3383607),(1206,15436537953),(1232,128650578813027),(1237,1085497268004847784),(1254,3449203),(1258,9298244509318241452204),(1285,32340684347767820887670790),(1295,1139543212648169641),(1301,1139543212648317098),(1339,139104597319899),(1348,8634067138824709456076),(1354,13356005721448725102666),(1365,1585320400450560032),(1408,34155954829744963448070176),(1424,1139543211977146528),(1497,1612345298024587305),(1513,193529079627808),(1528,8892195431974849224860),(1544,1441220604597805088),(1548,1819489987075645487),(1607,132504104665261),(1620,79170139185167),(1621,113259361722383),(1629,563003285104230429),(1682,12214345785),(1684,1085491220020134100),(1699,1499222),(1701,15034138713),(1709,1892466),(1718,1540347076943732758),(1722,128657693171867),(1725,111225787599529898595065903),(1727,13208386729564038815782),(1741,106113677393936),(1828,1824026575072108616),(1865,1085495067438227601),(1901,25390246441301327309316143),(1915,108203104088588605979025455),(1917,15975961310911032246286),(1938,132504104444049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2542921 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x112004c0110ad1 0x46043881b1b36 0x1940008cab069e 0x5842e88955001e) (w 0x1c0068003103a 0x4c41788208003 0x1c544aa893b003e 0x16741ed85d10b5e)) (q (w 0x20740b080011026 0x640780070006 0x186c003c2611415 0x18f42c486371766) (w 0x174447385af139a 0xa8c1578c8e801b 0x34103801713aa 0x17ec2d7893b0c56))) (q (q (w 0x239c77b857f02c2 0x98c03a40138ba2 0x1546ba8239074a 0xed400ac3eb0822) (w 0x4c032808d07d2 0x15fc41289a11d26 0xcf42e888e71dee 0x4e0b0881f0bf6)) (q (w 0xd9c1a380070549 0x1e0b085fb102e 0x1c0088e490a71 0x3043158efb0be2) (w 0xdac49d8295125e 0x6940a781610bf6 0x20944d0863d02d2 0x20842c285af139a)))) (q (q (q (w 0x1744473881f1dee 0x1e001881d0002 0x1940f488bd07c5 0x5a454a8385000e) (w 0x1ad400280131042 0xcf441289a10ba2 0x584000881f0bf6 0x1fca009c003103a)) (q (w 0xf2c0088f251976 0x17ec1a2800d1952 0x1a008c00302c2 0x205c008882106e2) (w 0x1ad4009881501d6 0x17ec41289a10ba2 0x20740b08001103e 0x5c15140078006))) (q (q (w 0x16bc49d800d080a 0xf9a006c1610bf6 0x461f483b5002a 0x16ac009c1e90fc5) (w 0x1940088815079a 0x20944d086b5001a 0x207c2fd833d0ba2 0x36409881d02c2)) (q (w 0xe141e683eb0039 0x85c54a8d7b0c56 0x1c409800d1042 0x20940b085fb067a) (w 0x1440e881f1342 0x174435a83db0f1e 0xdba003c0030002 0xcb46ba872707ca))))) (q (q (q (q (w 0xa2c42d8091058e 0x79406181cd04ee 0x13c2fd400d80ca 0x4e0b080130023) (w 0xa8c13080170d5d 0x7cc60c82b9122e 0x1c14377801f0026 0x17ec00881ad0182)) (q (w 0x34059401382c2 0x6840098813001e 0x207440f81610022 0x1bbc00280070cde) (w 0x203c00080030182 0x196402588168003 0x196c000c80f0002 0x160403c8816800b))) (q (q (w 0x2084002881d0cba 0xc00080671026 0x83c15f8828800f 0x1c543af841b0412) (w 0x3e134821c801b 0x81c47683eb143e 0x2417783850342 0xb8c00189291456)) (q (w 0x18ec31c8eda8027 0x7a40f58010802b 0x32ac122800e8023 0x4004801305de) (w 0x15741718003102a 0x205a004c007000a 0x206c32e842302d6 0x83c3eb86b30836)))) (q (q (q (w 0x19c4098209042a 0x244128c110602 0x3041ed892f0e3e 0x19c4098007052a) (w 0x2600188150002 0x2a2426d84fb17a5 0x24bc4d08601085a 0x52007c81d052a)) (q (w 0x205a009caab01c2 0x206c25884fb0036 0x24bc03388130026 0x140c0078815052a) (w 0x40028009000e 0x157c40d40138006 0x198c3418a7709b6 0x3c31a80130d1a))) (q (q (w 0x403388130a06 0x3e0038009000a 0x3c42480591a8d 0x207440a80090002) (w 0x7b46bf400f800a 0x67c38380230cc2 0x1a34301824904a6 0x1c412800f0022)) (q (w 0x207c00080671026 0xc00485af0ee2 0x362007c005103a 0x180405a82230dea) (w 0x19bc31b8c110056 0x3044d0871f001e 0x204c002881d0012 0x403382970006)))))) (q (q (q (q (q (w 0x206c208816a8013 0x1c32e881712da 0x24409800507b6 0x1a0a000c00100ce) (w 0x11844128635014e 0x161ed87ab10fe 0x1e1c8804b101d 0x204c164849f0009)) (q (w 0x1a002c0010722 0x6002800100ce 0x4238400586f6 0x260008d5a800f) (w 0x352c40982bb1035 0x3e20286eb000e 0x127c4108b011039 0x17a008c4051026))) (q (q (w 0x409888830a26 0x14445f881568027 0x26ac5908d290eee 0x174c1e784b50b22) (w 0x1c40b80130022 0x4001800f0012 0x32007c00106f6 0x5842fa82a312be)) (q (w 0x206c407881d104a 0xd9c6928003102a 0x3c3758813000e 0x82401d400d8012) (w 0x20940b0868d002b 0x3c000880f103a 0x349400488130006 0x754241400f9026)))) (q (q (q (w 0xd0c15187030e96 0xd9c202881d02c2 0x4c44078883102a 0x3400780490722) (w 0x41bd80030012 0x70406a82a2801b 0x2440e800b02c2 0x1a343ca87050412)) (q (w 0xc00080c104da 0x1a4a005c80f056e 0xa54129874b1ada 0xe441b3849f0ae6) (w 0x203c15b800b0092 0x1400680011026 0x1c0088816800b 0x24000837b0006))) (q (q (w 0x5ac4af82fc8017 0x14c4409880f103a 0xc005881709fe 0x4002837b0012) (w 0xdec00382e5000e 0x4c37540058002 0x5402d4005800a 0x58440780010006)) (q (w 0x24407881d104a 0xdec00184051026 0xbf2002c0050002 0x356c40e80078196) (w 0xc0028391101e 0x5da002c00106f6 0x4001881d000e 0x14033880f0012))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h31 h55 h59 h61 h76 h79 h94 h95 h97 h123 h124 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u60 := (R (R (R Z3979 u15 15) u79 79) u124 124)
  have good : Claims4 f s2542921 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3952,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R Z1179 u95 95) u119 119),Z2029,Z2904⟩,⟨⟨(R Z347 u79 79),Z4123,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u18 Z1293 18),(R Z2193 u59 59),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z637,Z1510,Z2362,Z3577⟩,⟨(R u18 Z971 18),(R u98 Z1841 98),(R u60 Z2652 60),Z3808⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3977 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1199,Z2056,(R u123 Z2940 123)⟩,⟨⟨Z401,Z4159,Z401,Z401⟩,(R (R Z1364 u31 31) u59 59),(R u60 Z2235 60),(R u63 Z3274 63)⟩,⟨(R Z718 u94 94),(R Z1629 u31 31),(R u63 Z2390 63),Z3620⟩,⟨Z1023,(R Z1900 u97 97),Z2710,Z3837⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4046,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1225,(R Z2089 u33 33),(R u60 Z2978 60)⟩,⟨(R u65 Z447 65),(R u60 Z1407 60),(R Z2299 u61 61),Z3385⟩,⟨Z817,Z1754,Z2474,Z3697⟩,⟨Z1069,(R u98 Z1944 98),Z2756,Z3876⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4073,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1251,(R u98 Z2151 98),(R u60 Z3086 60)⟩,⟨Z558,(R (R Z1473 u31 31) u61 61),Z2332,Z3521⟩,⟨Z935,(R Z1795 u97 97),Z2594,Z3760⟩,⟨(R u82 Z1115 82),(R (R Z2005 u111 111) u119 119),Z2799,Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3958,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1184,Z2041,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z360,Z4129,Z360,Z360⟩,(R u18 Z1306 18),(R u123 Z2199 123),(R (R Z3229 u94 94) u128 128)⟩,⟨Z651,Z1515,Z2367,Z3591⟩,⟨(R u18 Z984 18),Z1866,(R u60 Z2656 60),Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4025,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1210,Z2060,Z2948⟩,⟨⟨Z406,Z4166,Z406,Z406⟩,(R u123 Z1376 123),(R u12 Z2241 12),Z3320⟩,⟨(R Z722 u94 94),(R (R Z1653 u94 94) u95 95),(R Z2404 u15 15),Z3639⟩,⟨Z1037,(R u34 Z1910 34),(R (R Z2724 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4054,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1229,Z2102,Z3001⟩,⟨(R u12 Z460 12),(R u60 (R u12 Z1413 12) 60),Z2309,Z3437⟩,⟨(R (R Z824 u76 76) u79 79),(R Z1768 u33 33),(R Z2483 u111 111),Z3719⟩,⟨(R Z1074 u81 81),Z1959,Z2767,Z3881⟩⟩,⟨⟨⟨Z307,Z4078,Z307,Z307⟩,Z1267,(R u98 Z2158 98),(R u60 (R Z3093 u59 59) 60)⟩,⟨(R u12 Z572 12),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2342,Z3539⟩,⟨(R Z941 u17 17),(R u34 Z1801 34),(R (R Z2615 u55 55) u59 59),Z3773⟩,⟨Z1132,(R (R Z2010 u111 111) u119 119),Z2859,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3965 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1188,Z2045,Z2920⟩,⟨⟨Z375,Z4137,Z375,Z375⟩,(R u82 Z1328 82),(R Z2218 u111 111),(R u63 Z3266 63)⟩,⟨Z663,Z1525,Z2371,Z3602⟩,⟨(R u82 Z1000 82),(R Z1875 u33 33),Z2680,Z3827⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4034,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1214,Z2070,Z2958⟩,⟨(R u1 Z423 1),Z1395,Z2254,Z3327⟩,⟨(R u12 Z789 12),(R (R Z1657 u95 95) u128 128),Z2439,Z3661⟩,⟨(R Z1046 u17 17),(R u34 Z1917 34),Z2736,Z3861⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4060,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1234,(R Z2114 u97 97),(R (R Z3015 u114 114) u124 124)⟩,⟨(R (R Z506 u66 66) u76 76),(R (R Z1443 u76 76) u124 124),(R Z2324 u111 111),Z3489⟩,⟨(R u82 Z906 82),Z1780,Z2488,Z3735⟩,⟨(R u18 Z1083 18),(R Z1981 u55 55),(R Z2779 u50 50),Z3885⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4109,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1274,Z2171,Z3194⟩,⟨(R u12 Z584 12),Z1501,Z2348,Z3546⟩,⟨Z960,(R u98 Z1826 98),(R u123 Z2628 123),Z3787⟩,⟨(R (R Z1153 u31 31) u55 55),Z2016,Z2878,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z3971 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1192,Z2052,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z388,Z4154,Z388,Z388⟩,Z1343,(R u60 Z2229 60),(R u63 (R u60 Z3270 60) 63)⟩,⟨(R Z670 u79 79),Z1618,Z2380,Z3616⟩,⟨(R u82 Z1010 82),Z1892,(R (R Z2697 u114 114) u124 124),Z3831⟩⟩,⟨⟨⟨Z194,Z4040,Z194,Z194⟩,Z1218,Z2080,(R u60 Z2968 60)⟩,⟨(R u65 Z440 65),(R u60 Z1401 60),Z2276,Z3335⟩,⟨(R u12 Z794 12),(R u98 Z1739 98),Z2459,Z3680⟩,⟨Z1058,(R u98 Z1937 98),(R Z2751 u125 125),Z3868⟩⟩,⟨⟨⟨Z249,Z4067,Z249,Z249⟩,Z1242,(R u34 Z2125 34),(R u127 (R u123 Z3061 123) 127)⟩,⟨(R u12 Z521 12),Z1464,(R (R Z2328 u111 111) u125 125),Z3496⟩,⟨Z917,Z1790,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3745⟩,⟨(R u82 Z1103 82),Z1985,Z2787,Z3900⟩⟩,⟨⟨⟨Z333,Z4118,Z333,Z333⟩,(R Z1286 u81 81),Z2181,(R Z3200 u61 61)⟩,⟨Z624,Z1506,Z2357,Z3560⟩,⟨(R Z965 u81 81),(R u98 Z1837 98),Z2636,Z3801⟩,⟨Z1158,Z2021,(R Z2884 u55 55),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3955,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1180 u95 95) u119 119),Z2031,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z348 u79 79),Z4124,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u18 Z1297 18),(R Z2195 u59 59),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z638,Z1512,Z2363,Z3578⟩,⟨(R u18 Z972 18),Z1850,Z2653,Z3809⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3978 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1200,Z2057,(R u123 Z2941 123)⟩,⟨⟨Z402,Z4161,Z402,Z402⟩,(R (R Z1366 u31 31) u59 59),(R u12 Z2236 12),Z3317⟩,⟨Z719,(R Z1630 u31 31),(R u63 Z2394 63),Z3632⟩,⟨Z1025,(R Z1901 u97 97),Z2719,Z3839⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4047,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1226,Z2091,(R Z2990 u50 50)⟩,⟨(R u65 Z449 65),(R u60 (R u12 Z1410 12) 60),(R Z2300 u61 61),Z3392⟩,⟨Z818,Z1763,Z2476,Z3706⟩,⟨(R Z1070 u81 81),(R u98 Z1948 98),Z2757,Z3878⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4074,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1256 u17 17),(R u98 Z2152 98),(R u60 Z3087 60)⟩,⟨(R (R Z559 u76 76) u79 79),Z1490,Z2333,Z3524⟩,⟨Z937,(R Z1796 u97 97),Z2598,Z3762⟩,⟨(R u82 Z1121 82),(R Z2006 u111 111),(R Z2802 u114 114),Z3907⟩⟩⟩,⟨⟨⟨⟨Z88,Z3960,Z88,Z88⟩,Z1185,Z2042,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z363,Z4132,Z363,Z363⟩,(R u82 Z1316 82),(R u123 Z2204 123),(R u63 Z3235 63)⟩,⟨Z652,Z1516,Z2368,Z3594⟩,⟨(R u18 Z985 18),Z1867,(R u60 Z2664 60),Z3817⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4030,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1211,Z2063,(R u123 Z2952 123)⟩,⟨(R u1 Z417 1),(R u123 Z1382 123),(R u60 (R u12 Z2242 12) 60),Z3321⟩,⟨(R Z723 u94 94),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2435,Z3641⟩,⟨Z1038,(R u34 Z1911 34),(R (R Z2726 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4055,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1231,Z2103,Z3010⟩,⟨(R u12 Z471 12),(R u60 (R u12 Z1414 12) 60),Z2311,Z3439⟩,⟨(R (R Z825 u76 76) u79 79),Z1777,(R (R Z2484 u111 111) u128 128),Z3722⟩,⟨Z1076,Z1965,Z2768,Z3882⟩⟩,⟨⟨⟨Z310,Z4104,Z310,Z310⟩,Z1268,(R u98 Z2160 98),(R u60 (R Z3094 u59 59) 60)⟩,⟨(R u12 Z573 12),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2343,Z3540⟩,⟨Z948,(R u34 Z1802 34),(R (R Z2616 u55 55) u59 59),Z3774⟩,⟨Z1135,Z2011,Z2871,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z3966 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1189,Z2046,Z2921⟩,⟨⟨Z379,Z4138,Z379,Z379⟩,(R u82 Z1329 82),Z2223,(R u63 Z3267 63)⟩,⟨Z664,Z1526,Z2374,Z3613⟩,⟨(R u82 Z1007 82),Z1880,Z2692,Z3828⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4035,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1215,Z2074,(R Z2963 u125 125)⟩,⟨(R u1 Z424 1),(R u60 Z1398 60),(R (R Z2272 u76 76) u124 124),Z3328⟩,⟨(R u12 Z790 12),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2450,Z3665⟩,⟨(R Z1048 u17 17),(R u34 Z1922 34),(R (R Z2747 u119 119) u125 125),Z3862⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4061,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1235,(R Z2115 u97 97),(R u127 (R u123 Z3055 123) 127)⟩,⟨Z512,(R (R Z1444 u76 76) u124 124),(R (R Z2325 u111 111) u125 125),Z3491⟩,⟨(R u82 Z907 82),Z1781,Z2499,Z3738⟩,⟨(R u18 Z1087 18),(R Z1982 u55 55),Z2781,Z3886⟩⟩,⟨⟨⟨Z329,Z4110,Z329,Z329⟩,Z1280,Z2174,Z3195⟩,⟨(R u12 Z588 12),Z1502,Z2349,Z3550⟩,⟨Z961,(R u98 Z1827 98),(R u123 Z2629 123),Z3789⟩,⟨(R (R Z1154 u31 31) u55 55),Z2017,(R Z2880 u55 55),(R (R Z3940 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z3972 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1196,Z2053,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z395,Z4155,Z395,Z395⟩,Z1344,(R u12 Z2230 12),(R u63 (R u60 Z3271 60) 63)⟩,⟨Z671,Z1620,Z2381,Z3617⟩,⟨(R u82 Z1011 82),Z1893,(R (R Z2699 u114 114) u124 124),Z3832⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4041,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1222,Z2083,(R u60 Z2969 60)⟩,⟨(R u65 Z441 65),(R u60 Z1403 60),Z2283,Z3339⟩,⟨(R u12 Z795 12),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2460,Z3683⟩,⟨Z1063,(R u98 Z1938 98),(R (R Z2752 u119 119) u125 125),Z3873⟩⟩,⟨⟨⟨Z261,Z4068,Z261,Z261⟩,Z1245,(R u34 Z2134 34),(R u127 (R u123 Z3062 123) 127)⟩,⟨(R u12 Z522 12),(R (R Z1469 u31 31) u61 61),Z2329,Z3498⟩,⟨Z922,Z1791,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3755⟩,⟨(R u82 Z1108 82),Z1988,Z2788,Z3901⟩⟩,⟨⟨⟨Z336,Z4119,Z336,Z336⟩,(R Z1287 u81 81),Z2183,(R Z3201 u61 61)⟩,⟨Z626,Z1507,Z2358,Z3572⟩,⟨(R Z966 u81 81),(R u98 Z1838 98),(R u123 Z2640 123),Z3803⟩,⟨Z1161,Z2025,Z2897,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3956,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1181 u95 95) u119 119),Z2039,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z352 u79 79),Z4127,(R Z352 u79 79),(R Z352 u79 79)⟩,(R u18 Z1299 18),(R Z2196 u59 59),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R Z639 u15 15),Z1513,Z2364,Z3579⟩,⟨(R u18 Z981 18),Z1852,Z2654,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3980 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1202,Z2058,(R u123 Z2942 123)⟩,⟨⟨Z403,Z4162,Z403,Z403⟩,(R (R Z1367 u31 31) u59 59),(R u60 (R u12 Z2239 12) 60),Z3318⟩,⟨(R Z720 u94 94),(R Z1631 u31 31),(R u63 Z2396 63),Z3633⟩,⟨Z1027,(R Z1903 u97 97),(R (R Z2721 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4049,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1227,Z2096,Z2997⟩,⟨(R u65 Z450 65),(R u12 Z1411 12),(R Z2302 u61 61),Z3397⟩,⟨Z819,Z1765,Z2479,Z3716⟩,⟨(R Z1071 u81 81),(R u98 Z1950 98),Z2761,Z3879⟩⟩,⟨⟨⟨Z300,Z4075,Z300,Z300⟩,(R Z1260 u17 17),(R u98 Z2154 98),(R u60 Z3091 60)⟩,⟨(R (R Z560 u76 76) u79 79),(R (R Z1494 u94 94) u95 95),Z2339,Z3536⟩,⟨(R Z938 u17 17),Z1799,Z2604,Z3763⟩,⟨Z1129,(R (R Z2008 u111 111) u119 119),(R Z2804 u114 114),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z3963 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1186,Z2043,(R Z2911 u128 128)⟩,⟨⟨Z372,Z4135,Z372,Z372⟩,(R u82 Z1322 82),(R u123 Z2210 123),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z653,Z1519,Z2369,Z3596⟩,⟨(R u82 Z997 82),Z1868,(R u60 Z2665 60),Z3823⟩⟩,⟨⟨⟨Z139,Z4031,Z139,Z139⟩,Z1212,Z2064,(R u123 Z2953 123)⟩,⟨(R u1 Z420 1),(R Z1388 u95 95),(R u60 (R u12 Z2243 12) 60),Z3324⟩,⟨Z777,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2436,Z3642⟩,⟨Z1039,(R u34 Z1912 34),Z2732,Z3859⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4056,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1232,Z2109,(R (R Z3012 u114 114) u124 124)⟩,⟨(R u12 Z472 12),Z1421,Z2320,Z3445⟩,⟨(R (R Z826 u76 76) u79 79),Z1778,(R (R Z2485 u111 111) u128 128),Z3724⟩,⟨(R u18 Z1077 18),Z1971,(R Z2776 u50 50),Z3883⟩⟩,⟨⟨⟨Z316,Z4105,Z316,Z316⟩,Z1271,Z2166,(R u60 (R Z3096 u59 59) 60)⟩,⟨(R u12 Z574 12),(R (R Z1498 u94 94) u125 125),Z2344,Z3542⟩,⟨Z949,(R u34 Z1810 34),(R (R Z2619 u55 55) u59 59),Z3784⟩,⟨Z1141,Z2013,Z2872,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z3969 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1190,Z2047,Z2922⟩,⟨⟨Z384,Z4140,Z384,Z384⟩,(R Z1337 u94 94),(R u60 Z2226 60),(R u63 Z3268 63)⟩,⟨(R Z665 u79 79),Z1606,Z2375,Z3614⟩,⟨(R u82 Z1008 82),Z1881,(R (R Z2694 u114 114) u124 124),Z3829⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4038,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1216,Z2076,Z2965⟩,⟨(R u1 Z426 1),Z1399,(R (R Z2273 u76 76) u124 124),Z3331⟩,⟨Z792,(R u98 Z1735 98),Z2456,Z3668⟩,⟨Z1051,(R u98 Z1932 98),(R (R Z2748 u119 119) u125 125),Z3864⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4062,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1236,Z2117,(R u127 (R u123 Z3056 123) 127)⟩,⟨(R u12 Z515 12),Z1447,(R (R Z2326 u111 111) u125 125),Z3493⟩,⟨(R u82 Z910 82),Z1782,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3739⟩,⟨(R u18 Z1089 18),(R Z1983 u55 55),Z2782,Z3896⟩⟩,⟨⟨⟨Z330,Z4113,Z330,Z330⟩,(R Z1283 u81 81),Z2175,(R Z3198 u61 61)⟩,⟨(R u12 Z590 12),Z1503,Z2354,Z3553⟩,⟨Z962,(R u98 Z1828 98),Z2630,Z3791⟩,⟨(R (R Z1155 u31 31) u55 55),Z2019,(R Z2881 u55 55),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z3975 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1197,Z2054,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z396,Z4157,Z396,Z396⟩,Z1355,(R u60 Z2231 60),(R u63 Z3272 63)⟩,⟨Z681,Z1623,(R u63 Z2385 63),Z3618⟩,⟨(R u82 Z1012 82),Z1894,Z2700,Z3833⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4044,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1223,(R Z2086 u33 33),Z2972⟩,⟨(R u65 Z443 65),(R u60 (R u12 Z1404 12) 60),Z2285,Z3341⟩,⟨(R u12 Z796 12),Z1746,Z2461,Z3684⟩,⟨Z1064,(R u98 Z1942 98),Z2753,Z3874⟩⟩,⟨⟨⟨Z275,Z4069,Z275,Z275⟩,Z1247,(R u98 Z2145 98),(R u127 (R u123 Z3063 123) 127)⟩,⟨Z528,(R (R Z1470 u31 31) u61 61),Z2330,Z3500⟩,⟨Z926,(R Z1793 u97 97),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3756⟩,⟨(R u82 Z1109 82),Z1991,Z2793,Z3902⟩⟩,⟨⟨⟨Z342,Z4120,Z342,Z342⟩,Z1288,Z2185,Z3220⟩,⟨Z627,Z1508,Z2359,Z3574⟩,⟨(R Z967 u81 81),(R u98 Z1839 98),(R Z2643 u119 119),Z3805⟩,⟨Z1167,Z2026,Z2898,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3957,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1182,Z2040,(R Z2908 u119 119)⟩,⟨⟨Z353,Z4128,Z353,Z353⟩,(R u18 Z1303 18),Z2198,(R (R Z3228 u94 94) u125 125)⟩,⟨Z650,Z1514,Z2365,Z3589⟩,⟨(R u18 Z983 18),Z1862,(R u60 Z2655 60),Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4019,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1208,Z2059,Z2947⟩,⟨⟨Z404,Z4164,Z404,Z404⟩,(R u123 Z1371 123),(R u60 Z2240 60),Z3319⟩,⟨(R Z721 u94 94),Z1649,(R u63 Z2399 63),Z3635⟩,⟨Z1032,(R u34 Z1906 34),(R (R Z2722 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4050,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1228,Z2097,Z2998⟩,⟨(R u65 Z452 65),(R u60 Z1412 60),Z2307,Z3432⟩,⟨Z823,Z1766,(R (R Z2482 u111 111) u128 128),Z3718⟩,⟨(R Z1072 u81 81),Z1958,Z2762,Z3880⟩⟩,⟨⟨⟨Z303,Z4076,Z303,Z303⟩,Z1262,(R u98 Z2157 98),(R u60 (R Z3092 u59 59) 60)⟩,⟨(R u12 Z571 12),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2341,Z3538⟩,⟨(R Z940 u17 17),(R u34 Z1800 34),Z2610,Z3765⟩,⟨Z1130,(R (R Z2009 u111 111) u119 119),(R Z2805 u114 114),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3964 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1187,Z2044,Z2912⟩,⟨⟨Z374,Z4136,Z374,Z374⟩,(R u82 Z1323 82),(R u123 Z2212 123),(R u63 (R u60 Z3265 60) 63)⟩,⟨Z654,Z1520,Z2370,Z3601⟩,⟨(R u82 Z998 82),(R Z1874 u33 33),Z2679,Z3826⟩⟩,⟨⟨⟨Z141,Z4033,Z141,Z141⟩,Z1213,Z2067,(R u123 Z2954 123)⟩,⟨(R u1 Z421 1),Z1394,Z2250,Z3325⟩,⟨(R u12 Z788 12),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2437,Z3644⟩,⟨(R Z1044 u17 17),(R u34 Z1916 34),Z2733,Z3860⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4059,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1233,(R Z2112 u97 97),(R (R Z3013 u114 114) u124 124)⟩,⟨Z504,Z1425,(R (R Z2323 u111 111) u125 125),Z3488⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1779,(R (R Z2486 u111 111) u128 128),Z3733⟩,⟨(R u18 Z1081 18),(R Z1979 u55 55),(R Z2778 u50 50),Z3884⟩⟩,⟨⟨⟨Z319,Z4108,Z319,Z319⟩,Z1273,Z2170,Z3177⟩,⟨(R u12 Z575 12),(R (R Z1499 u95 95) u125 125),Z2345,Z3543⟩,⟨Z950,(R u34 Z1811 34),(R (R Z2620 u55 55) u59 59),Z3786⟩,⟨(R (R Z1151 u31 31) u55 55),Z2014,Z2875,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z3970 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1191,Z2051,Z2932⟩,⟨⟨Z387,Z4153,Z387,Z387⟩,Z1341,Z2228,(R u63 (R u60 Z3269 60) 63)⟩,⟨(R Z666 u79 79),Z1617,Z2377,Z3615⟩,⟨(R u82 Z1009 82),Z1886,(R (R Z2695 u114 114) u124 124),Z3830⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4039,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1217,Z2077,(R u60 Z2966 60)⟩,⟨(R u65 Z437 65),(R u12 Z1400 12),(R (R Z2274 u76 76) u124 124),Z3333⟩,⟨Z793,(R u98 Z1736 98),Z2458,Z3670⟩,⟨Z1053,(R u98 Z1936 98),(R (R Z2750 u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4064,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1239,(R u34 Z2119 34),(R u127 (R u123 Z3057 123) 127)⟩,⟨(R u12 Z516 12),Z1453,(R Z2327 u125 125),Z3495⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1789,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3741⟩,⟨(R u18 Z1094 18),(R Z1984 u55 55),Z2783,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z332,Z4115,Z332,Z332⟩,(R Z1285 u81 81),Z2177,(R Z3199 u61 61)⟩,⟨Z618,Z1504,Z2356,Z3559⟩,⟨(R Z964 u81 81),(R u98 Z1836 98),(R u123 Z2635 123),Z3792⟩,⟨Z1156,Z2020,(R Z2883 u55 55),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z3976 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1198,Z2055,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z399,Z4158,Z399,Z399⟩,(R (R Z1363 u31 31) u59 59),(R u60 (R u12 Z2233 12) 60),(R u63 Z3273 63)⟩,⟨Z701,(R Z1628 u31 31),(R u63 Z2388 63),Z3619⟩,⟨Z1021,Z1898,Z2707,Z3835⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4045,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1224,(R Z2088 u33 33),(R u60 Z2977 60)⟩,⟨(R u65 Z446 65),(R u12 Z1406 12),(R Z2297 u61 61),Z3384⟩,⟨Z797,Z1752,Z2472,Z3686⟩,⟨Z1065,(R u98 Z1943 98),Z2755,Z3875⟩⟩,⟨⟨⟨Z288,Z4070,Z288,Z288⟩,Z1248,(R u98 Z2148 98),(R (R u123 Z3068 123) u124 124)⟩,⟨Z532,(R (R Z1471 u31 31) u61 61),Z2331,Z3517⟩,⟨Z934,(R Z1794 u97 97),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3758⟩,⟨(R u82 Z1114 82),Z1997,Z2794,Z3903⟩⟩,⟨⟨⟨Z345,Z4121,Z345,Z345⟩,(R u18 Z1290 18),(R Z2191 u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨Z628,Z1509,Z2361,Z3575⟩,⟨Z970,(R u98 Z1840 98),Z2647,Z3806⟩,⟨(R (R Z1177 u95 95) u119 119),Z2028,Z2901,Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
