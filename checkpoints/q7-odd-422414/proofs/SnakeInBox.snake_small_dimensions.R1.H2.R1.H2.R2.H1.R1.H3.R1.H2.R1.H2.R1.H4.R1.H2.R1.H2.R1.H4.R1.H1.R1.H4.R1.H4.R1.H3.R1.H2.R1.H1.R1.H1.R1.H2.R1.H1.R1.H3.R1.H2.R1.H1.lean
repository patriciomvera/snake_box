import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2577227 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13826023502) (lf 90119) (lf 90119)) (lf 4094009387) (lf 941365585509941392) (lf 9298262528114529304756)) (node (lf 25840603766799) (lf 16308920467) (lf 119311441764505) (lf 1056881)) (node (lf 118209782145171) (lf 35738356260897) (lf 65427989127207) (lf 10939924496)) (node (lf 105563922071696) (lf 15638077641) (lf 139104396091597) (lf 12215148598))) (node (node (node (lf 4765048839) (lf 117661569302606) (lf 4765048839) (lf 4765048839)) (lf 279249018239107086) (lf 16309182611) (lf 4722911483303528562776)) (node (lf 2951695242168969052172) (lf 4353710855362368126998) (lf 120960373571738) (lf 3162407)) (node (lf 119307817394325) (lf 811075) (lf 15503777959) (lf 10200793112)) (node (lf 1876137) (lf 13893197963) (lf 1892527) (lf 16107044899))) (node (node (node (lf 110511187370119) (lf 138552827412566) (lf 110511187370119) (lf 110511187370119)) (lf 35737416572945) (lf 16443482325) (lf 68727732019293)) (node (lf 10403094675) (lf 31339772715033) (lf 1135028616360984732) (lf 3260741)) (node (lf 51131384569877) (lf 1630279) (lf 9150666052578913616040) (lf 10940022812)) (node (lf 127005875314855) (lf 14832738445) (lf 67627817787475) (lf 126455514972206))) (node (node (node (lf 11476787339) (lf 136354877866086) (lf 11476787339) (lf 11476787339)) (lf 106114751733905) (lf 118211594469526) (lf 1056887)) (node (lf 1237015) (lf 11946770586) (lf 63229100089443) (lf 3309929)) (node (lf 35736342749201) (lf 127008023044231) (lf 15772442795) (lf 12214255646)) (node (lf 15637815465) (lf 62127843434573) (lf 133605831098546) (lf 133053121708086)))) (node (node (node (node (lf 1138823) (lf 1876163) (lf 1138823) (lf 1138823)) (lf 7315365933) (lf 1728595) (lf 8121147479)) (node (lf 43433863536651) (lf 4094107701) (lf 136903762026649) (lf 3187075)) (node (lf 963870386017198226) (lf 4722659250934311747616) (lf 531481937547378758) (lf 13087408144)) (node (lf 417827) (lf 15638012041) (lf 9298240007368016167116) (lf 1335363))) (node (node (node (lf 10134610055) (lf 128656685744206) (lf 10134610055) (lf 10134610055)) (lf 11745452199) (lf 7852433491) (lf 136905641238745)) (node (lf 114909770817679) (lf 100617260679318) (lf 6241820701) (lf 3244337)) (node (lf 972861642219094152) (lf 1859779) (lf 62129454243913) (lf 105563317338136)) (node (lf 1026919682631073954) (lf 6241755211) (lf 576522881959002192) (lf 16643981347))) (node (node (node (lf 900803498022609030) (lf 15705350250) (lf 900803498022609030) (lf 900803498022609030)) (lf 106114751783085) (lf 65426915254343) (lf 68726792364093)) (node (lf 14161207443) (lf 66524816023605) (lf 6376054863) (lf 3211591)) (node (lf 121506572230797) (lf 56630687948871) (lf 67627280850987) (lf 13087506460)) (node (lf 8486322024707362447522) (lf 44535523139655) (lf 63228563054643) (lf 136351119769646))) (node (node (node (lf 13624500363) (lf 136355146301546) (lf 13624500363) (lf 13624500363)) (lf 8855234388183685070992) (lf 5973401673) (lf 1007711)) (node (lf 47832447000599) (lf 68723839311917) (lf 8929260084949279064226) (lf 3285391)) (node (lf 2214830105) (lf 5436416071) (lf 68727060930667) (lf 13825064990)) (node (lf 58827026571307) (lf 5436465169) (lf 112434528969722038816768052) (lf 13087801408)))) (node (node (node (node (lf 1204363) (lf 15705071722) (lf 1204363) (lf 1204363)) (lf 11879686285) (lf 12470512450370236071954) (lf 7986896951)) (node (lf 96216999387275) (lf 7852236853) (lf 1117012018828214424) (lf 3350935)) (node (lf 48932092846089) (lf 1581232) (lf 15638257891) (lf 15369109520)) (node (lf 1466531) (lf 58829174300683) (lf 1974507) (lf 14362001443))) (node (node (node (lf 13355901063) (lf 138552290541646) (lf 13355901063) (lf 13355901063)) (lf 35737416622125) (lf 6241820693) (lf 16712007896)) (node (lf 7674638247921714299016) (lf 12282282134) (lf 12839492372788570325020) (lf 3211577)) (node (lf 10537361555) (lf 1679555) (lf 136905372803303) (lf 15369175064)) (node (lf 30239724199943) (lf 14027432139) (lf 576522881690370096) (lf 100067235512366))) (node (node (node (lf 2885804043) (lf 16242221170) (lf 2885804043) (lf 2885804043)) (lf 97318524493969) (lf 4353854987594686316566) (lf 4722929499900524331068)) (node (lf 7748434236364146507923) (lf 94300641405253634983526424) (lf 6241787937) (lf 3277145)) (node (lf 990879889489084556) (lf 98531217821732469624815622) (lf 549498535348551754) (lf 128653330300956)) (node (lf 3825541159) (lf 423381800648753166) (lf 4501537041969656250418) (lf 13087719478))) (node (node (node (lf 95117487743115) (lf 138554572243056) (lf 95117487743115) (lf 95117487743115)) (lf 11289920812058490978322) (lf 66526426882073) (lf 778303)) (node (lf 30238650327047) (lf 11658900734476825231388) (lf 893029) (lf 3277175)) (node (lf 4362346521) (lf 7047094345) (lf 68727060930605) (lf 15435874334)) (node (lf 11611234443) (lf 7583965257) (lf 136905641320629) (lf 15369502784)))) (node (node (node (node (lf 1597587) (lf 16241942642) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 16309199059) (lf 113038991888536552793096246)) (node (lf 113811198697611) (lf 134152566751380) (lf 14161633435) (lf 3227941)) (node (lf 84122774184073) (lf 1597507) (lf 128108608413863) (lf 133050571571216)) (node (lf 1417379) (lf 113813212455051) (lf 1925351) (lf 15435874339))) (node (node (node (lf 9740205152083657170950) (lf 128657222615126) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 35737416622097) (lf 14295916693) (lf 8255332459)) (node (lf 1204243) (lf 66524279136309) (lf 14832738461) (lf 3350935)) (node (lf 1286299) (lf 1876169) (lf 136905372803241) (lf 133051108442136)) (node (lf 88859811120682653817520134) (lf 14832771277) (lf 132507057856689) (lf 113261375242286))) (node (node (node (lf 10403029131) (lf 16913309820) (lf 10403029131) (lf 10403029131)) (lf 132503030849681) (lf 118761685926086) (lf 16980541660)) (node (lf 99516339658901) (lf 1458346) (lf 576512435524599840) (lf 3309923)) (node (lf 35736342749213) (lf 118210990497927) (lf 15906726091) (lf 138548935098396)) (node (lf 11879653543) (lf 13893197967) (lf 134156727894226) (lf 15369420854))) (node (node (lf 112710479126669) (lf 16308936883) (lf 5973286937) (lf 1056893)) (node (lf 118207768879251) (lf 4228309039) (lf 1941733) (lf 83572547584016)) (node (lf 106113677893777) (lf 14564270279) (lf 132507057873069) (lf 16643981342)) (node (lf 15771984011) (lf 132505178595473) (lf 139104933028021) (lf 133053792796736))))) (node (node (node (node (node (lf 548871) (lf 14362001475) (lf 548871) (lf 548871)) (lf 3020251149) (lf 1080978823360118928) (lf 9298276040562678857908)) (node (lf 43432789811215) (lf 8929043885775664726162) (lf 136903762043081) (lf 8657969217)) (node (lf 118209782145159) (lf 35738222010417) (lf 57731273252903) (lf 95667175669776)) (node (lf 1335331) (lf 14027399305) (lf 139104396091565) (lf 12885426211))) (node (node (node (lf 10134560903) (lf 13825253454) (lf 10134560903) (lf 10134560903)) (lf 97318524510375) (lf 8929188018558074372242) (lf 4722911483303528562744)) (node (lf 2951695242168969052168) (lf 4353710855362368028694) (lf 14094516378) (lf 3211559)) (node (lf 119307280490633) (lf 1630403) (lf 1044962122311188646) (lf 10939990040)) (node (lf 1482925) (lf 15772246155) (lf 1695919) (lf 16107462768))) (node (node (node (lf 92919001391241) (lf 15435874405) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446953) (lf 14832803989) (lf 68727732019261)) (node (lf 12013707411) (lf 66524279136297) (lf 778327) (lf 3293509)) (node (lf 3394471143134332141588) (lf 47834058006599) (lf 1925227) (lf 95667980976156)) (node (lf 100617059360903) (lf 15906480269) (lf 67627817787443) (lf 128654538260526))) (node (node (node (lf 13624270987) (lf 138553901154406) (lf 13624270987) (lf 13624270987)) (lf 132504104607913) (lf 1777753) (lf 1056863)) (node (lf 17044108140563) (lf 35738221977629) (lf 106994141370980030466244642) (lf 3342697)) (node (lf 2214846481) (lf 7896134315035445444742) (lf 15772246187) (lf 12885426206)) (node (lf 15637749897) (lf 5436465225) (lf 2007157) (lf 136351656640566)))) (node (node (node (node (lf 1204359) (lf 15435874371) (lf 1204359) (lf 1204359)) (lf 11879686315) (lf 63227757764691) (lf 8121147447)) (node (lf 25840603750407) (lf 3825639445) (lf 136903761928345) (lf 3285391)) (node (lf 963870386017198214) (lf 4722659250934311682080) (lf 531481937547378726) (lf 113259361976336)) (node (lf 811043) (lf 8560262142083443769480) (lf 9298240007368016167084) (lf 1597603))) (node (node (node (lf 11208351879) (lf 131955220676686) (lf 11208351879) (lf 11208351879)) (lf 11745452175) (lf 6241853525) (lf 136905574121688)) (node (lf 114910844559503) (lf 12282380454) (lf 8389369933) (lf 3162419)) (node (lf 972865490711134344) (lf 696393) (lf 108807456308923179341512744) (lf 13087473688)) (node (lf 1368103) (lf 6241787981) (lf 576522881959002160) (lf 16644333688))) (node (node (node (lf 900812294115631238) (lf 16107044965) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524526737) (lf 4353854988144777773126) (lf 4722929499901061333084)) (node (lf 12013756563) (lf 35737953443865) (lf 6376054815) (lf 3162443)) (node (lf 720662262378037388) (lf 47834057990151) (lf 59930564976683) (lf 113260167282716)) (node (lf 8486285992611741450374) (lf 423382350740144198) (lf 4501537042520553046098) (lf 138550143057966))) (node (node (node (lf 7453250302387237781643) (lf 138554169589866) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1466419) (lf 8120901719) (lf 1007679)) (node (lf 30238650327059) (lf 68723839311901) (lf 8929278099347788546210) (lf 3277173)) (node (lf 2214830097) (lf 5973286983) (lf 62129722712141) (lf 14362001438)) (node (lf 58827026554891) (lf 62127843434513) (lf 112434676543674628493180980) (lf 113262583201856)))) (node (node (node (node (lf 1335435) (lf 16107044931) (lf 1335435) (lf 1335435)) (lf 15906250925) (lf 14430150867) (lf 7986798679)) (node (lf 113809185431691) (lf 12148170901) (lf 14832787659) (lf 3293449)) (node (lf 3246771085906328846344) (lf 1581216) (lf 128108608643271) (lf 126453501706256)) (node (lf 1859747) (lf 12175202411205714526218) (lf 1974503) (lf 14362632278))) (node (node (node (lf 13356032135) (lf 14362124374) (lf 13356032135) (lf 13356032135)) (lf 62125695688749) (lf 14564368595) (lf 136905574121688)) (node (lf 7674638256168252850316) (lf 100617260679318) (lf 16980353237) (lf 3326265)) (node (lf 10537361555) (lf 1745091) (lf 136904835915977) (lf 126454038577176)) (node (lf 56628540203047) (lf 14832738507) (lf 16175177961) (lf 105564793733166))) (node (node (node (lf 5033287691) (lf 16643981413) (lf 5033287691) (lf 5033287691)) (lf 132503030849705) (lf 119311441748119) (lf 139104664527069)) (node (lf 46730922074131) (lf 94300641436780481642561560) (lf 576512435524665424) (lf 3244381)) (node (lf 990878240020267148) (lf 118211393167559) (lf 549498535348551722) (lf 131951865233436)) (node (lf 7046766631) (lf 114912858300615) (lf 134706483716275) (lf 113261912113206))) (node (node (node (lf 112709673787531) (lf 136355683172466) (lf 112709673787531) (lf 112709673787531)) (lf 12282405043) (lf 8120901717) (lf 576527830432333886)) (node (lf 47830836371463) (lf 4362592311) (lf 958565) (lf 3309943)) (node (lf 4362346513) (lf 7047159881) (lf 110016824868412175078228012) (lf 15704342558)) (node (lf 15772000427) (lf 7583965201) (lf 139104664576213) (lf 126456722931776)))) (node (node (node (node (lf 873787397950750854) (lf 16644595832) (lf 873787397950750854) (lf 873787397950750854)) (lf 279249568330498086) (lf 16309215443) (lf 2039929)) (node (lf 783705509597364358) (lf 1499191) (lf 14765670602) (lf 3260709)) (node (lf 119307280507029) (lf 581699) (lf 15504007367) (lf 136349106503696)) (node (lf 1482915) (lf 15772262603) (lf 1925327) (lf 15436374118))) (node (node (node (lf 84122371432583) (lf 131955757547606) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446959) (lf 14832836821) (lf 2072701)) (node (lf 3422724115) (lf 35737953558569) (lf 16980353181) (lf 3178821)) (node (lf 1269907) (lf 1745101) (lf 136904835670185) (lf 136349643374616)) (node (lf 100617059377319) (lf 15906513101) (lf 1085497268139327664) (lf 117659421818926))) (node (node (node (lf 11476770955) (lf 128658296356966) (lf 11476770955) (lf 11476770955)) (lf 106114751766673) (lf 972895731106496662) (lf 16980476124)) (node (lf 117108525703317) (lf 1458330) (lf 576512435256164384) (lf 3342691)) (node (lf 2214846493) (lf 127007083520135) (lf 15906726059) (lf 286750)) (node (lf 11342766217) (lf 936862535504150670) (lf 134156727894194) (lf 126456051843126))) (node (node (lf 918828891648401546) (lf 12282388627) (lf 8120901657) (lf 8658034801)) (node (lf 100615582834823) (lf 4228309023) (lf 2007269) (lf 85771570872336)) (node (lf 106113677861009) (lf 15638012103) (lf 139104127639757) (lf 16912449566)) (node (lf 8633859947400709554314) (lf 132505178579089) (lf 136905641074869) (lf 136352327729216))))) (node (node (node (node (node (lf 155659) (lf 14362894422) (lf 155659) (lf 155659)) (lf 4094042157) (lf 1080978823360086160) (lf 8121147507)) (node (lf 43433863553039) (lf 1482805) (lf 119311441666201) (lf 1056833)) (node (lf 819738705199775878) (lf 35738222010401) (lf 65427854876711) (lf 100065222246416)) (node (lf 319523) (lf 15638143177) (lf 132507057627309) (lf 12886237248))) (node (node (node (lf 11208302727) (lf 15369617486) (lf 11208302727) (lf 11208302727)) (lf 11879702699) (lf 1744981) (lf 4722911483303528431672)) (node (lf 79724190736521) (lf 4353710854812276670486) (lf 1810525) (lf 3162411)) (node (lf 720660063086346376) (lf 1663171) (lf 1908841) (lf 95667712540696)) (node (lf 1876141) (lf 8634004080183119200394) (lf 1080992568866095278) (lf 16241279011))) (node (node (node (lf 110511187435657) (lf 15436914790) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446929) (lf 16443416725) (lf 68727731888189)) (node (lf 10403111059) (lf 66524279136281) (lf 778319) (lf 3342661)) (node (lf 121506840682651) (lf 56630151028807) (lf 67627280851043) (lf 100066027552796)) (node (lf 127005875364007) (lf 8707854109071898132620) (lf 67627683438643) (lf 131953073193006))) (node (node (node (lf 11476885643) (lf 131957099724906) (lf 11476885643) (lf 11476885643)) (lf 132503030800529) (lf 5973401685) (lf 1056831)) (node (lf 30238650343447) (lf 68723839311925) (lf 133606435250403) (lf 3244397)) (node (lf 4362346527) (lf 8486430125394151096454) (lf 1062978719843958954) (lf 548894)) (node (lf 1044931881915957384) (lf 62127843434569) (lf 68727597867123) (lf 138550679928886)))) (node (node (node (node (lf 1335431) (lf 15436636262) (lf 1335431) (lf 1335431)) (lf 11611234445) (lf 63227757748243) (lf 7986896999)) (node (lf 43433863536647) (lf 7852204085) (lf 1117012018962530504) (lf 3293443)) (node (lf 963870385950048390) (lf 4722659250934043246624) (lf 531481937547149350) (lf 117657408552976)) (node (lf 1368227) (lf 1663051) (lf 8855504637150434525356) (lf 13825064995))) (node (node (node (lf 13355835527) (lf 133054732320846) (lf 13355835527) (lf 13355835527)) (lf 792729753094504590) (lf 7852466261) (lf 16712106216)) (node (lf 6493974569610265067656) (lf 12282380438) (lf 6241755165) (lf 3277107)) (node (lf 972865490711117960) (lf 11953940565911115726914) (lf 108807751456828358694338600) (lf 113259898847256)) (node (lf 30239724216359) (lf 7315529805) (lf 508966138500743216) (lf 16912449571))) (node (node (node (lf 900812294652502150) (lf 16108003440) (lf 900812294652502150) (lf 900812294652502150)) (lf 132503030849709) (lf 4353854988144777773078) (lf 4722929499901061333052)) (node (lf 14161240211) (lf 66524816023593) (lf 6375989279) (lf 3342667)) (node (lf 8117288054694580748428) (lf 98530627489893313900199942) (lf 67627146567723) (lf 117658213859356)) (node (lf 1384489) (lf 423382350740144142) (lf 4501537042520553046066) (lf 105565330604086))) (node (node (node (lf 1155085) (lf 133057014022256) (lf 1155085) (lf 1155085)) (lf 63225610018867) (lf 5973401625) (lf 974943)) (node (lf 47830836371475) (lf 68723570745373) (lf 827491) (lf 3309941)) (node (lf 4362346525) (lf 7047028807) (lf 62129722712109) (lf 827422)) (node (lf 10994736873683535806474) (lf 7583965261) (lf 139104933028083) (lf 117660629778496)))) (node (node (node (node (lf 1597579) (lf 16107724912) (lf 1597579) (lf 1597579)) (lf 15906218125) (lf 133605092925651) (lf 7986798647)) (node (lf 96216999387271) (lf 16443154611) (lf 14832787611) (lf 3178789)) (node (lf 3246879176145877778452) (lf 12953452704) (lf 15638257863) (lf 128652524994576)) (node (lf 10773348927599370633250) (lf 12175328511995280900106) (lf 1974479) (lf 1335397))) (node (node (node (lf 7305658333200028598407) (lf 15369683030) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622121) (lf 14832804051) (lf 8389615731)) (node (lf 7674638256168252850312) (lf 35737953558581) (lf 14832803997) (lf 3277117)) (node (lf 10537361547) (lf 1679561) (lf 136904835915945) (lf 128653061865496)) (node (lf 56628003266567) (lf 15906480331) (lf 16175177905) (lf 11677491246))) (node (node (node (lf 5033517067) (lf 16644874360) (lf 5033517067) (lf 5033517067)) (lf 106114751783057) (lf 119311441649815) (lf 139104597410012)) (node (lf 86321931657363) (lf 12013887643) (lf 423388948413939744) (lf 3318163)) (node (lf 1318945) (lf 113812943986823) (lf 549498535348355114) (lf 133051376877596)) (node (lf 7046832169) (lf 14027448523) (lf 134706483585203) (lf 117659958689846))) (node (node (node (lf 112711552835723) (lf 138554706460786) (lf 112711552835723) (lf 112711552835723)) (lf 133602945179827) (lf 5973385241) (lf 8658067577)) (node (lf 47832447049751) (lf 4362592303) (lf 1876195) (lf 3187075)) (node (lf 88521223381137) (lf 5973286921) (lf 139104396091627) (lf 16107044894)) (node (lf 11745452171) (lf 114912858316945) (lf 139104664576181) (lf 128655746220096)))) (node (node (node (node (lf 1105927) (lf 16912449603) (lf 1105927) (lf 1105927)) (lf 279249568330498062) (lf 14430134419) (lf 66528440164409)) (node (lf 927837190347636870) (lf 65424767508519) (lf 14765670554) (lf 3309861)) (node (lf 119307817394327) (lf 614467) (lf 15504007335) (lf 138548129792016)) (node (lf 1417385) (lf 13758980235) (lf 1925295) (lf 15704342563))) (node (node (node (lf 92918464454791) (lf 133055269191766) (lf 92918464454791) (lf 92918464454791)) (lf 62125695688721) (lf 16443449557) (lf 68727732084845)) (node (lf 5570224147) (lf 35737953558553) (lf 139103053717661) (lf 3195205)) (node (lf 1269899) (lf 1876181) (lf 9150666052579048063144) (lf 138548666662936)) (node (lf 96218610196615) (lf 14027432077) (lf 1990771) (lf 11677769774))) (node (node (node (lf 13624254603) (lf 131956831289446) (lf 13624254603) (lf 13624254603)) (lf 132504104607917) (lf 118761685926038) (lf 139104597410012)) (node (lf 954862087250813074) (lf 1392794) (lf 576511335744536608) (lf 3178857)) (node (lf 35736342749209) (lf 127008023109831) (lf 130307900137643) (lf 1335326)) (node (lf 15637749927) (lf 1712209) (lf 134156727763122) (lf 128655075131446))) (node (node (lf 918828892453707914) (lf 16308953267) (lf 103972048106303450790821912) (lf 1056889)) (node (lf 118207768879239) (lf 4228243487) (lf 1892455) (lf 9663922192)) (node (lf 88521156264080) (lf 13490512009) (lf 139104127639725) (lf 11678277678)) (node (lf 1417261) (lf 132505178546321) (lf 9298276040563618513076) (lf 138551351017536))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1597541) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315267629) (lf 1080978823225868432) (lf 8121147495)) (node (lf 25840603750411) (lf 3825639475) (lf 136903762043033) (lf 3162371)) (node (lf 963853893275631750) (lf 35737953509409) (lf 65427854647335) (lf 105562780467216)) (node (lf 352291) (lf 14564270217) (lf 139104127393965) (lf 1597475))) (node (node (node (lf 13355786375) (lf 126457662455886) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 6241820755) (lf 4722911483302723125304)) (node (lf 97316511015053) (lf 100617327796375) (lf 8389369941) (lf 3244331)) (node (lf 7969714099905612644488) (lf 1728707) (lf 66528037642343) (lf 100065759117336)) (node (lf 1876149) (lf 1679437) (lf 1974385) (lf 16241680498))) (node (node (node (lf 110512261243017) (lf 15704342629) (lf 110512261243017) (lf 110512261243017)) (lf 91882494649641645356941328) (lf 1761367) (lf 68727329366109)) (node (lf 12013723795) (lf 35737953542169) (lf 778271) (lf 3162439)) (node (lf 121506572230805) (lf 56630687899719) (lf 67627280851019) (lf 105563585773596)) (node (lf 127005875298439) (lf 1695823) (lf 67627683307571) (lf 133052584837166))) (node (node (node (lf 13624369291) (lf 133056611369066) (lf 13624369291) (lf 13624369291)) (lf 132504104607889) (lf 48934106603545) (lf 1007735)) (node (lf 47830836387863) (lf 35738221912093) (lf 8634112179769926238370) (lf 3309933)) (node (lf 35736342732825) (lf 8486466154191170060422) (lf 1941613) (lf 1597470)) (node (lf 1400875) (lf 7583965263) (lf 68727329415221) (lf 12885450816)))) (node (node (node (node (lf 1597575) (lf 15704342595) (lf 1597575) (lf 1597575)) (lf 15906218155) (lf 12470386349580669698066) (lf 7986896983)) (node (lf 43433863667727) (lf 4094074901) (lf 977398781112287384) (lf 3326211)) (node (lf 1253401) (lf 12953452704) (lf 531481387455791142) (lf 9664503824)) (node (lf 1400995) (lf 58829174317131) (lf 9298240007367613317292) (lf 13825761358))) (node (node (node (lf 11208417415) (lf 136353267253326) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 7852499029) (lf 16712106200)) (node (lf 7674566190327676371080) (lf 100617260679318) (lf 8389369885) (lf 3309875)) (node (lf 1269787) (lf 1646787) (lf 108807751488355205353373736) (lf 117657945423896)) (node (lf 56628003282983) (lf 7315628109) (lf 576522881958805552) (lf 16912769148))) (node (node (node (lf 1138699) (lf 16241279077) (lf 1138699) (lf 1138699)) (lf 106114751783081) (lf 4353854988144777674774) (lf 4722929499901061201980)) (node (lf 14161436819) (lf 66524816023577) (lf 6376071249) (lf 3277139)) (node (lf 990879889489084564) (lf 98531217785703672605851654) (lf 67627146371115) (lf 126454307012636)) (node (lf 3288670247) (lf 423382350740111374) (lf 4501537042520552914994) (lf 12214362166))) (node (node (node (lf 86321394720907) (lf 136355548954736) (lf 86321394720907) (lf 86321394720907)) (lf 63225610002451) (lf 66526426882121) (lf 974911)) (node (lf 47832446984211) (lf 11658630518499183001628) (lf 860261) (lf 3252619)) (node (lf 2214797329) (lf 5973352521) (lf 68727060930637) (lf 1875998)) (node (lf 11745468587) (lf 5436448785) (lf 136905641320661) (lf 12885729344)))) (node (node (node (node (lf 1335443) (lf 16241279043) (lf 1335443) (lf 1335443)) (lf 1062946280693907596) (lf 118211795902611) (lf 7986667575)) (node (lf 113809185431687) (lf 16443154581) (lf 14832722075) (lf 3195173)) (node (lf 88520954929301) (lf 12953452704) (lf 15638257831) (lf 131951059927056)) (node (lf 1384611) (lf 13893214411) (lf 1974447) (lf 1876131))) (node (node (node (lf 9740205152083120300038) (lf 126458199326806) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 62125695688745) (lf 16443416787) (lf 8389615723)) (node (lf 7674638256168252833928) (lf 31339772813337) (lf 16980353229) (lf 3309885)) (node (lf 10537361547) (lf 1745097) (lf 136905372803273) (lf 131951596797976)) (node (lf 88859811084653856798556166) (lf 13758980237) (lf 16175145137) (lf 13087653934))) (node (node (node (lf 9597722763) (lf 16912449637) (lf 9597722763) (lf 9597722763)) (lf 132504104607919) (lf 118211661586583) (lf 16980541676)) (node (lf 117108257235091) (lf 11946770586) (lf 576512435524665376) (lf 3162467)) (node (lf 18144022470681) (lf 127008023060679) (lf 15906726115) (lf 136349911810076)) (node (lf 7046897705) (lf 14027448519) (lf 133605898215603) (lf 12214640694))) (node (node (node (lf 95118293082253) (lf 138555109113976) (lf 95118293082253) (lf 95118293082253)) (lf 12148170899) (lf 8120901705) (lf 8658067569)) (node (lf 100615582834835) (lf 4362592287) (lf 1908965) (lf 3219847)) (node (lf 106113677893785) (lf 14027399367) (lf 132507057873101) (lf 16241279006)) (node (lf 15772016811) (lf 114912858284177) (lf 139104933028053) (lf 131954281152576)))) (node (node (node (node (lf 2617319431) (lf 16913031292) (lf 2617319431) (lf 2617319431)) (lf 279249568330465294) (lf 133605092909203) (lf 66527500640313)) (node (lf 1187857) (lf 4353710855362368127014) (lf 14765605018) (lf 3326245)) (node (lf 119307280507017) (lf 680003) (lf 127008828350631) (lf 85772107743256)) (node (lf 1482921) (lf 15772278987) (lf 1892559) (lf 15704809578))) (node (node (node (lf 110510650499207) (lf 136353804124246) (lf 110510650499207) (lf 110510650499207)) (lf 35737416605713) (lf 14564368533) (lf 68727732084829)) (node (lf 5570453523) (lf 66524816023607) (lf 139103053652125) (lf 3227973)) (node (lf 1286173) (lf 1026937276964864194) (lf 8855486620552901755048) (lf 10469228572)) (node (lf 100616656707719) (lf 15906611405) (lf 67627817787491) (lf 15369355310))) (node (node (node (lf 10403045515) (lf 133056342933606) (lf 10403045515) (lf 10403045515)) (lf 132503030833297) (lf 118761685827734) (lf 1056891)) (node (lf 954862087519248530) (lf 11946770586) (lf 1859683) (lf 3211625)) (node (lf 2214846489) (lf 118211393151111) (lf 15772442827) (lf 11677319198)) (node (lf 11879653513) (lf 5436465229) (lf 1099011914909499570) (lf 131953610063926))) (node (node (lf 1171471) (lf 133602945163411) (lf 136903762043093) (lf 8658034753)) (node (lf 118209782161559) (lf 1581121) (lf 65427989127267) (lf 9663963152)) (node (lf 105563922071704) (lf 14564335817) (lf 130307900154029) (lf 12214255651)) (node (lf 3288703019) (lf 1080978823360118984) (lf 9150688575524852891828) (lf 13825065027))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ca43cc41b08b1 0x9143d9487b89e2 0x8ec383487d847a 0xf2a43ec87d0e06) (w 0xcfa43fc3e7098a 0x181c284488186fe 0x2216040821c9107 0x143a443c2390619)) (q (w 0x11ec39948898366 0x21bc23d87369117 0x223e030809a911b 0x188a445c88b10c1) (w 0xdfc2484891857e 0x2256242833e9127 0x225e29386070c41 0x226617a82f30f61))) (q (q (w 0x59444dc4c709b5 0x21741f98712913b 0x22863038672913f 0x228e17982bf053d) (w 0x2202452c39f0935 0xfdc19f48a78762 0x1bbc37248a987ea 0x22ae2b986990dcb)) (q (w 0xcb42b986e50d7d 0x1b960d9821a8ae7 0xc32456c27d05b1 0x5bc26d48af8476) (w 0xbec3b148b187e6 0x3f422f48b38f9a 0x181c3048836916b 0x2184309883e916f)))) (q (q (q (w 0x18243dd48b7916e 0x185c3f148b98f92 0x182c3ea48bb8c12 0x1f6a45dc8bb107e) (w 0x218245ec6070c16 0x22f645e87e30c2a 0xc3426d861f0b61 0x644140801a8c3f)) (q (w 0x1aae37a86aa917f 0x117a460c23b0435 0x1432461c37706fe 0x231e30388c58a4e) (w 0x117a464c5270c4d 0x83c32b45218a42 0x233624386309197 0xc2a467c5ed0bb9))) (q (q (w 0x1e4c00d48d185ee 0x98c18b48d3900a 0x235e26384d891ab 0x23663d7881f0035) (w 0x1e163f487850035 0x1a7c19686910d89 0x12dc1cb849e91b7 0x1206240889491bb)) (q (w 0x22563f585a30f65 0x237e3b484cb1041 0x237c26684c90ed5 0x1e5e3cb801a91bf) (w 0x238619283270935 0x238e27c84fb0ca9 0x2396417860b0fa5 0x239e3f686170f99))))) (q (q (q (q (w 0x23a63b086170ed5 0x1e063e887810035 0x1fb43ea82bf107d 0x23b630b87e491d7) (w 0x1f8a477c4b7067d 0x18ba478c7d508d6 0x7740d448f3890e 0x1ac437b869691eb)) (q (w 0x18d432748f7832a 0x9c434586ac91f3 0x1e4c0d4468b8d36 0x1aec1964793906a) (w 0x13e427d865691f7 0x21643d781a891fb 0x23fe30587788f5f 0x1a4434f49018ec2))) (q (q (w 0xbcc3b04691832a 0x240e2f6862e8d3f 0xb62482c13d05b9 0x23d2483c3110416) (w 0x18bc31884fb0be2 0x13ec2ed48f5831a 0x19416c490989ea 0x107422e490b85b6)) (q (w 0x6340c882b2921b 0xc8c1938460921f 0x244e17c87b29223 0x24563fd86050ff1) (w 0x245e3e6860b0ff5 0x24663f6860f0ff1 0x65248dc2570621 0x17b42ed48ab9156)))) (q (q (q (w 0x247e26184d8923b 0x2486431853110e1 0x1de2491c5ed0c55 0x19f43fd49258cfa) (w 0x19f43f149278d0a 0x24ae12e83149253 0x1d7a1b3c32306cd 0x126a496c7b9099a)) (q (w 0x9f43bb492f8742 0x19ca498c77b0c6a 0xbd43af49338c6a 0xbf43d949358ec6) (w 0xc3249ac93505ee 0xf3c410493785ee 0x23dc1684939889e 0x1df43db801a91ef))) (q (q (w 0x2444487801a8efb 0x110c0a380de921f 0x113c3f641478182 0x20043c7801a8887) (w 0x130c263876a8f1f 0x24f626387709277 0x24fe3bb84e10ee5 0xa4c06f4941898e)) (q (w 0x2516263876e9287 0x21824a3c4c70eb9 0x13ec2ec49498cfa 0xbf410f494b89ea) (w 0x72e0c681ca929b 0x253e309860d1079 0x2546340867d10dd 0x18b24a9c27305b1)))))) (q (q (q (q (q (w 0xab24aac4f709f6 0x256607b895784f6 0x256e3dd846b0f91 0x18924aec0e90545) (w 0x4e40be495f88e2 0x258e2b4855292c3 0x23e24b2c27b05b5 0x189247cc4af05d6)) (q (w 0x15a4325496788f6 0x25ae209833e92d3 0x8824b6c26b0b99 0x1bd4343496f83ce) (w 0x654003869512e3 0x7ae0f481eb12e7 0xa8a4bac5e50ef1 0x8bc10f497781ca))) (q (q (w 0x21a415f87f492f3 0x25d64ba877a92f7 0x1a1e3448687000d 0x16ba344c26b0549) (w 0xb144b3497d87e6 0x25fe2b4865092cf 0x13024c0c2bd0545 0xafc39d4983886a)) (q (w 0x6340e44985857a 0x261e16286248393 0x13a24c4c1b30441 0x192a274c19309ea) (w 0x8f42d8498b895e 0x263e331898d87e6 0x264632b85e30b99 0x264e26284c70ed1)))) (q (q (q (w 0x178c32a4995873e 0x26662f18658932f 0x1c824cdc5750ca9 0xafc3b1499d898e) (w 0x26862638760933f 0x268e3f482bf1035 0x8724d2c5670b5d 0x12cc47749a7847a)) (q (w 0x128a4d4c49b11df 0x1d9a4d5c13b083a 0x251e4a3801b098e 0x87a4d6c43d0bfd) (w 0x39415049af8366 0x265a4d9c2c51363 0x26de2e589b58ace 0x1d7a4dcc49505b9))) (q (q (w 0x4ec24e49bb898e 0x26fe1a988ee937b 0x15424e0c4c70ee5 0x12944da49c38ace) (w 0x271621b8422936b 0xa7a4e3c5670cb5 0x110432d49c984d6 0xc9419384a29397)) (q (w 0x273e2f18624939b 0x1aec365c6f50d95 0x128a1c9c32d0726 0x8bc2d749d1873e) (w 0x1f1411c871693a7 0x23224eac2190476 0x188a4ebc66d0cc6 0xb143fd49d98bc6))))) (q (q (q (q (w 0x27761a9845e93b7 0x16ba4efc41b0945 0x131c3b149e18ad2 0x2796293862293c7) (w 0x279e017803308c1 0x11744f4c43b067d 0xf6a4f5c3b91186 0x11724f6c02b0066)) (q (w 0xe1c19f49ef86f2 0xac43e649f1887a 0xd7c23049f3858a 0x27de1d9849c93eb) (w 0x142a4fcc5e50c45 0x26dc2a849fb8366 0x27f62928630936f 0x18c24ffc5270b55))) (q (q (w 0xc41ed4a0183c2 0x28162b485a89407 0x1c8e39587230035 0x1aea1ebc3d708b1) (w 0x1aee196800712e2 0x25c62d0859d09cd 0xcfa0cbc1970035 0x9f41594a078702)) (q (w 0x282e29385b09413 0xb82506c23d043d 0x236c0ca4a0f84fa 0x28461f585ae91b7) (w 0x139a509c5ed0ca9 0x1a143fe44e789ea 0xde41b14a158cf2 0x28661f984da942f)))) (q (q (q (w 0x127a50dc41b08b9 0x22d250ec4b70736 0x11042ec48b58902 0x288620c849d143f) (w 0x19a432f846d09ad 0x27be4f784609447 0x28963d880810e09 0x2c2345c68b0329)) (q (w 0x1132513c3b90782 0x135a514c6690cce 0x106c24d8a2b894a 0x27de4fb84a2945b) (w 0x17824b3c60b12cd 0x18143394a2f84fa 0x28ce33c86729463 0x127424d80670749))) (q (q (w 0xa542ea85fe946b 0x28e63418672946f 0x154251dc3e70799 0xc4a51ec6370ad2) (w 0xa5416c4a3f82ee 0x290e1f484da9483 0x2916293847b0c4d 0x291e073846d089d)) (q (w 0x176a524c35d08c1 0xfc42d44a4b84fa 0xf9c2d445298a52 0x293e074844e949b) (w 0x113a528c3e90799 0x29563af8a5381ea 0x142252bc1f9141d 0x7640e54a598a4a))))))) (q (q (q (q (q (q (w 0x29761a4844e94b7 0xac252fc4af09ad 0x1b141964a61837e 0x298e17d87b08d8b) (w 0x1f12532ca530f61 0x149c4414a67912e 0x26c2534c7c10f8a 0x155c2ec49b185f6)) (q (w 0x29b6293850894d7 0x1172533ca670f81 0x29aa537c4590062 0x29ae2ac849b0882) (w 0xc4201ec03d0161 0xd9422c4a7184c6 0xc41584a7394de 0xf9c2d74a758066))) (q (q (w 0x29e623184d294ef 0x135a53dc5250b51 0xbc0e54a7d88c6 0x18c253fc2ab055a) (w 0xed424d4a8194f6 0x29ac19f8a83877e 0x2932535c7bf0f6e 0x130c2254a4d8d02)) (q (w 0x2a142318a80950b 0x166c3dc83e70692 0x184c53584090ace 0x1362540c7c50f82) (w 0x2a043dd4a8782b6 0x1f2c33c85770836 0x29ac20c833f0af6 0x1ee2540c7bf0f6e)))) (q (q (q (w 0x149c5268a898b36 0x15dc3e28a810f92 0x1edc3df8419067e 0x29ae3e08a6b0ace) (w 0xab2540c3e709a5 0x9d42ed4a8b8192 0x1afc19642758be2 0x29ae2cc8a6a8d7f)) (q (w 0x29ca546c5310c55 0x29e2547c3e714f2 0x24b45474a9187ce 0x126c252859b0f72) (w 0x1efc3db833f0736 0x56c26d4a8f8f8a 0x1d7c0ad891e9527 0x1d0c2cd87b907ce))) (q (q (w 0xe6c24d84a50972 0x1f143df87b7067e 0x1f143408a8f0f76 0x2a564778a12951f) (w 0x18c454bc1dd0a7d 0x118407f84909533 0x1b0c1964a9b88b2 0x2a761cd849a8d87)) (q (w 0x17642f082950c05 0x220e1a48882953f 0x149c303867b0c41 0x81e10385729543) (w 0x142428781d30a5d 0x2a8e0b2875e8ae7 0x11ec22e80f90e49 0x20c1e64aa588c6))))) (q (q (q (q (w 0x2aa604183ce954f 0x126a547c591151d 0x2aae2af862f0876 0x21fa556c13d0945) (w 0x2aac2ec4aaf8692 0x1422555ca8f0bde 0x16443e24ab18692 0xd2455ac87f1567)) (q (w 0xe7c3dc8a730f76 0x1f043db849b071a 0x2ade5478441087a 0x16a255cc4710c41) (w 0x157c24d4abb8ade 0x2adc547843b0bb2 0x1eec2938882951f 0x16443dc8a730f8a))) (q (q (w 0x1f243e087b70b36 0x2adc2ec84df1556 0x12cc32a4883951e 0x298e531875e951f) (w 0x1362543ca870e85 0xd7422c4aab894a 0x220e2cc8882956f 0xc32533ca670f91)) (q (w 0xbc1554abd857a 0xca42744abf855a 0x250e061894289d3 0x17fa273c19309cd) (w 0x13ec30045ff89f6 0x13ae0c984ea8c03 0xa0a1b1c32306c5 0x63c0fd42838322)))) (q (q (q (w 0x108e193842283f7 0x17f21b2c32306c9 0x13ec30145fd89f6 0x163627c858c8c07) (w 0x229a1d2c3250749 0x13dc29e48a7864a 0x14fe27b853e8a7b 0x163a2a0c4f70a81)) (q (w 0x13e42c4458f89f2 0x162e27c858a8b13 0x27124f8c4fb13e1 0x13ec4d649c5864e) (w 0x25c60c98970935b 0x28da50bc323142d 0x13bc2954a3789f6 0x17ae27985ea8a57))) (q (q (w 0xd42560c6851139 0xc741ca43518636 0x7b60c381ec872b 0x14ba296c4ef0a59) (w 0x13cc2f4452f89de 0x9c60c482708bd3 0x103a208c31f0821 0x6140dc440f863e)) (q (w 0x6de0c281b68373 0xd321a7c31b069d 0x62c271434d8636 0x259e33e896689c7) (w 0x22c2561c0fb14c1 0x1a0450c48b18d02 0x225e33f8896958b 0x27ca4f5c91113d5)))))) (q (q (q (q (q (w 0xbec4d949f3859e 0x7ae0c381ea9367 0x113a563c2fb0541 0x1a1426b4ac98986) (w 0x2b3626284da9597 0x291a521c4cd1485 0x1a042d44a47898e 0x294e30b8a52959f)) (q (w 0x2912554c4cd1551 0x11b45274a458cfa 0x2b4630b8672949f 0x110a30fc67f0c3d) (w 0x237c49c444393c6 0x1a3634680069273 0x652003c68f000d 0x1a5c0ca468f8d2a))) (q (q (w 0x1a5e34c81948d2b 0x65234cc69b0329 0x1af419641958d3a 0xcb6360832c8d37) (w 0x186234ec6f10c31 0x1bd436b46198de6 0x1b0637a86c68d7b 0x1a92350c6f50d41)) (q (w 0x1bdc34a46a58dea 0x1a6e37b869a8d2b 0x1afa34bc6ef0d2d 0x1ba434c46bf8dde) (w 0xcb6374832c8d33 0x1a32349c6d50d25 0x1b54361468d8daa 0x1ace35c86b28d87)))) (q (q (q (w 0x6a003c6b9000d 0x66c00d418d831a 0x64e0c9801a8337 0x6a0c1c1830035) (w 0x64400d418f831e 0x6660cc801a8323 0x6a35cc7890035 0x1d7400d46c78f2a)) (q (w 0x1b5e3cd801a8dab 0x6a374c7a70035 0x1d0400d46ef8f46 0x1bce3d5801a8de3) (w 0x6a37ac79f0035 0x340d4401b8e02 0x4e00981a8801b 0x6a200bc0170351))) (q (q (w 0xc8427141a98f16 0x20243cb44e389da 0x1bde19484e689db 0x25c2275c4f509d5) (w 0x10dc51b470189ea 0x64e19481928e83 0x1ae20c1c7870305 0x201c36343198632)) (q (w 0x6a640481a88d73 0x1b5a363c7670da9 0x206437446d5901a 0x1ba640a86ee8daf) (w 0x1bca377c7490de1 0x204437a46f19036 0x6e384801a8de7 0x28ea37ac60b1145))))) (q (q (q (q (w 0x182c4d94749898a 0x1e1e0b18a428ebb 0x29123c4c4cb14a5 0x185c527478b8c0e) (w 0x1e5e18186228f2b 0x6423cdc0250395 0x7ea3cfc013001a 0x33416d47a380ca)) (q (w 0x1d7c07a844c8f4f 0x201e074844c8f57 0x1782404c435143d 0x2b1a451c5db086e) (w 0x164c3e2497181ea 0x278e16783089367 0x287e3e18a3d0f89 0x126a51bc59f0f71))) (q (q (w 0x18dc3394a3b87a6 0x291617486909487 0x2a9a45cc8b90ce5 0x71c1584a4f87d6) (w 0x274e4e9831694a7 0x4c00b800d0ef9 0xb642c387a2954f 0xf32569c65b05b6)) (q (w 0x40c3be4ad5871a 0x7641554ad78202 0x2b6e13e82da95b3 0x2b760738a290ce5) (w 0x172a56fc36108c1 0x16643e14ae189c2 0x2b962b385a895c7 0x1b82573c4370cb1)))) (q (q (q (w 0x26643124ae98d86 0x1a5436f852a9333 0x2bb62cc87c095d7 0x1f02577c5e51541) (w 0x104c5394af18b3e 0x2bd6204844a95e7 0x19ca57bc5950f71 0x3143be4af98c72)) (q (w 0x1274033845d14de 0x2bf62098afb8936 0x196257fc5930f81 0x183c3394b018bee) (w 0x2c162fb86549607 0x2c1e204838d0935 0x1182545c0cf1515 0x1efc5534b09805a))) (q (q (w 0x2c2e1f484d4954f 0xcfa586ca810f89 0x1b0a25ec4bd097e 0x99c18a4b0f874e) (w 0x5bc3d987031623 0x17aa589c15502e2 0x176258ac627051a 0x188258bc5f3082a)) (q (w 0x3fc22f4b15962a 0x2c6e2fa85da9633 0x112c22780bd0821 0x113e1da83a4817b) (w 0x12c635f86d30961 0x17342e580bf081d 0x1afe2ba865a881f 0x1b4e1b080fd08c1)))))))) (q (q (q (q (q (q (q (w 0xf3c1e580530729 0xf2e1db80ae80a7 0xaba56fc10315bd 0x4042f084610a3e) (w 0x19c56f877d0196 0x1f1c20d849b093a 0x182c30287c10f62 0x12943e486730c0e)) (q (w 0xebc10342af9172 0x81e29385a90b62 0x1b8a28fc41b15f5 0x4dc26048b98d22) (w 0x181c57f4adf93be 0x1f2433982af161a 0xcd419b8ade855f 0x2b7e20d88830746))) (q (q (w 0x286a57dc5e512d1 0x18143d887c701fe 0x11ec39286730c16 0x1f24157846312b6) (w 0x1d0c549875e855f 0x2a4e252849d0272 0x127a57fc1c70565 0x2b8a58ec13d0746)) (q (w 0xabc3e38ae38c72 0x2c862c887c2963f 0x2bd45494b238c72 0x2c8c3e283e709a6) (w 0x199c58f87c10692 0xabc3e3895b0f76 0x4f41d184a09527 0x2c964a18128963f)))) (q (q (q (w 0x2c9e1f3815f1135 0x196a594c3e709b5 0x126c51a8b2b876a 0x18dc3e583c70f6e) (w 0x2cb615785990f86 0x3d43d8827d15fd 0x1df43af8a2901c2 0x1ec257fc4210812)) (q (w 0x127c0348a0f0f56 0x1eec3338aff027a 0x2cb4157840912b6 0x164c58647ab9526) (w 0x1eac252895b15ff 0x139c1c68ab48f57 0x1d7c53287b7145e 0x1f041a486670936))) (q (q (w 0x1eec4ad8a930f56 0x4e416d4a65855e 0xcd419b84c1156b 0x18dc3e1888304fa) (w 0x16442734b2d8f96 0x2952597c7b7145e 0x1f1459787b10692 0x1eac3e084a51502)) (q (w 0x2a4c33387bb12b6 0x1d7a52ac2af14ca 0x2bd452a4a6582b6 0x199c3d587c10692) (w 0x1eae4ad87bb055e 0x1d0c3af815b1599 0x196a52ac49d0272 0x149c549c3e715ca))))) (q (q (q (q (w 0x2b8c3e487c50f82 0x1f2c31c87c30d7e 0x2b8e15787c70c6a 0x2aca597c36108bd) (w 0x118c52a8ab387ce 0x1f2a52ac41b0a3e 0x28d431b83b50cb6 0x106c24d8a550f86)) (q (w 0xabc1e387b715c6 0x2c8c3e34a558f56 0xe3443f4ae3855e 0xf9c53284d89647) (w 0x12ec3a18ae30f8a 0x12943e386350f96 0x2c82532c2af14aa 0x135a571c7cb0c6e))) (q (q (w 0x116424287251626 0x1a416e4b13894a 0x22fc09e89df1643 0xd641ab84e70bc2) (w 0x2c4a598c41b0b22 0x23bc598845908c6 0x106c3df87b715c6 0x1c94162878a95c7)) (q (w 0x29a41a08459090a 0xcdc3e08a9f09be 0x1ec43e188830b32 0x1efc3e58b2d0c6e) (w 0x2c4e3e2841b0f92 0xf9c2528a7908b1 0x16a42a287c294f3 0x4f44ef83a314d2)))) (q (q (q (w 0x149c5868aa50efa 0xd041ac83570f82 0xf9c58988ef14f2 0x299420d8ae30f8a) (w 0x1efc3db8a55094a 0xabe3d582af0f92 0x15162fa82790bb5 0x7e43d5c13505b9)) (q (w 0x127c066842294ab 0x1e9e06787a694cb 0x7cc16e4a698846 0x2a961f08aba94f3) (w 0x2b8e13584090b9d 0x127a586c5810cb5 0x440668b13874a 0xaaa596ca350846))) (q (q (w 0x12bc26c4b3184fa 0x12e425a833e9667 0x1f043068672966b 0x2ce61f384d8966f) (w 0x2cee3e38599166d 0x14e02986cb11f5 0x14b259ec35908bd 0x191c2a84ae995d2)) (q (w 0x10241c689b68aa3 0x136a323c49d093e 0xf9c4d949b788c6 0x2d06231862e967f) (w 0x103620680ed08a1 0x2d0e241847f067d 0x134a597c103165d 0xcfa5a2c4a708ca)))))) (q (q (q (q (q (w 0x2d1e24584898912 0x220621d83b91101 0x1d0c59a85330c61 0x13643df87b702b6) (w 0x18043174b49894a 0x2996532849a9697 0x129425d8ab3150d 0xdcc0ea8ae8950f)) (q (w 0x129c25585a90b5e 0x1ed43de84d909b6 0x1f2c1f384fd0c36 0x14641584ae9855e) (w 0x2d3607f863108be 0x1ec4574815f0e4a 0x19cc30787bb0c22 0x1f1c15785930f8a))) (q (q (w 0x1f2c2c987c50ad2 0x5944e987b295d3 0x136c4e9c3e702aa 0x164c3e283e70ad2) (w 0x1f2c3e18ae908c6 0xf242a8840e95d3 0x2cda1e4c5730692 0x2cec3af87c715d2)) (q (w 0x15462928a92881f 0x18c2549c5870cb5 0x1f042c987c50aa2 0xabc3e386730c1a) (w 0x271c4e94551881e 0x1f141f3846309b6 0x103c2a88b370b26 0x2d22207c75f0f8e)))) (q (q (q (w 0x1f1c59b82af167e 0x118c2528afe8aa3 0x103c3e38551166e 0x15f432d440f8ebe) (w 0x274e2fc86588aa3 0x2c04557838d14c9 0x1f042c887c50f76 0x1f2c15787c30b32)) (q (w 0x2bfe2bd865a95d3 0xb6416e80cb0505 0x18c259dc55b166f 0x2d2619f8b3f8a76) (w 0x2a9c5748afd15fe 0x1efc3db855113a6 0x1f2c31c87c3055e 0x1d7c54387c70c6a))) (q (q (w 0x18d43e586390f86 0x2b22543c7c7081e 0x2bfc2444ae981ce 0xd2457487250916) (w 0x1edc3dd85990f82 0x122623182af0f7e 0x2d0a57ec59909d1 0x1efc3db848915fe)) (q (w 0x2acc2694489855e 0x2a1c2318489094a 0x18d431c87cb0f86 0x1f1c3af840f0cce) (w 0x12262fd862e881f 0x4aa543c5350c61 0xf9c5024b4f8086 0x2a9a5a8c5310f8a))))) (q (q (q (q (w 0xac415681c104e6 0x2d4e0fc81f315ae 0x2bb63dd861315d9 0x1eec241841b1105) (w 0x103c2cc87c10c26 0xdec22c4b55855e 0x2d6620d888316af 0x1f0456b86150f61)) (q (w 0x106c56f859908ba 0x10842f04adf8a3e 0x2d5456f8aec96b7 0x29ac54a4adf881e) (w 0x1f025aac7bf0f6e 0x2bb25aec7bb0c26 0x14cc5ae4aed8906 0x2d54576862b16b2))) (q (q (w 0xabc2078adf0bda 0xf9c2b48ace95bf 0x2d560b88aca95db 0x2d762c2825f0b75) (w 0x2b961f38ae50cad 0x17643e2853109cd 0x1edc292862915da 0x164c2734aed8f86)) (q (w 0x2d745534b5f8bb2 0xfa42dd870304ca 0x17c42698b5d87ba 0x2bb454087c516be) (w 0xabc5a18a8308c6 0x103c20d87b70f7e 0x2d8625b8a1295db 0x2d0c5418aed0f96)))) (q (q (q (w 0xabc3df87b70836 0x2a444d94aed881e 0x1eec30987c11523 0x226a576cadf15da) (w 0x14c43e28b6387ce 0x1edc31485d909ce 0x121c392815f08c6 0x2d9e231889a96cb)) (q (w 0x1f145af85f116b9 0x57c5b28b6707ce 0x121c54187250ebe 0x1efc3db841b1686) (w 0x15a41f38a7a96bb 0x177253dcadf0f86 0x294a5afc40f04fa 0x4cc247877d01f6))) (q (q (w 0x28d424e8335026e 0xf1c5af85ef0f6e 0x184c3e086170f62 0x12bc3a18b5d0f76) (w 0x103c56f8aed094a 0x1a45074b5f855e 0x71c3be8137093e 0x108431685d50556)) (q (w 0x1f0430b87b116be 0x1d0c5ae87bb0c26 0x103c57684a5095e 0x26cc53d8adf055e) (w 0x2d743dd86130f82 0x2b7c157840f0f96 0x106c5418b429367 0x2d762f6865894f7))))))) (q (q (q (q (q (q (w 0xabc57684a51366 0x2d4453949b3881e 0xf1c3db852506f6 0x2bb622c87cb0f86) (w 0x18c25afc3b9067d 0x2d42576c41b15da 0x18c43e082af0a4a 0x103c57687bb0c26)) (q (w 0x2bb63e187cb055e 0x147c20d8b5711dd 0x19625a8c7bf0f6e 0x1f045abc53311de) (w 0x18ac5a887bb0c26 0x2b7c4d98aed0bda 0xabc20787bf0f6e 0x2b7e52187c29367))) (q (q (w 0xabc20d84831106 0x1d7a576c40f1366 0x220c245872515d2 0x118c4d98af508c6) (w 0xabc2cc87c10692 0x220e57687bb081e 0x2bb62f882790bb9 0x26cc3e5888315bd)) (q (w 0x2d464d986729107 0x134c5b2c4a50cb1 0xabc2f684631566 0x2d82559c40f1106) (w 0x2a4253dcb4314f6 0x103c44185ed16ca 0x2bd42ec4a91855e 0x2a443e084e70692)))) (q (q (q (w 0x17b45598a7b0f76 0x1efc3db84631106 0x220e4d982af081e 0x11a42328aa500a5) (w 0x16643e083491502 0x1f2c3da87bd07ce 0x1f0c5ac87bb0a4a 0x14c32085a880a7)) (q (w 0x14942c887c507ce 0x14e3e586370f86 0x18c2320c0770159 0x103c4418b5100a6) (w 0x14945724053855e 0x103c44185ed0c56 0x195a4d9c2af00a6 0x16045094a818b06))) (q (q (w 0x2a4620c88ef067e 0x14dc2c884e70bb2 0x1edc4d987c50a62 0x14c2f6862b0f7e) (w 0x14e157840f1106 0x412157c27d14fd 0x14c544440f8012 0x26ce0f0853e9107)) (q (w 0xe4a544c15f0ebd 0xe5c532439380aa 0x2ace2fb862e954b 0xcfa572c437067d) (w 0x9043484af58bee 0x1ee43068af08483 0x14c51b4b5180a6 0x201e2368806946f))))) (q (q (q (q (w 0x2a92580cb01067d 0x2c1419f4aa58676 0x2d443394b0591de 0x2d463e387c30c72) (w 0x2d661f9816b09b1 0x14c3dc859b16a1 0xc4013812896a3 0x2cd424f4b6186ce)) (q (w 0x2d9e3a0865c96cb 0x1b22068c0d701a1 0x5e418940d78d36 0x1b0c37685e896d3) (w 0x2dae1d989e88bd3 0x1c941d08a891459 0x14c3dc80ff15ae 0x2a264418ade945b))) (q (q (w 0x55455183130f65 0x17a256bc4d71547 0x192c1f68291085a 0x4f452b42918ca2) (w 0x107c080845c8bd3 0x2b7e2f785d88ca3 0x2a8c26c836f0521 0x199c2cd87c30ad2)) (q (w 0x1f142de87b50f7a 0x108409d84a28523 0x1f2c1488a8886df 0x2b5c5a880530f72) (w 0x26e64dc86588523 0x2d443e489030521 0x2c62148cad708c6 0x1f043d88aa386ba)))) (q (q (q (w 0x1f2a58cc6070c16 0x11ec3928b191512 0x1ee4231861b12b6 0x2c661488ad700a6) (w 0x1edc43c89bf0a3d 0x186c4ad8b190f7e 0x1ee456b84630522 0x2bda148cb5100a6)) (q (w 0xa4614889bf80a6 0xe4a56bc5f30cb1 0x138450f85530a52 0x18d402987b50f7a) (w 0x2bc43e187c50ad2 0x129c02987b91106 0x1f2c3e382910956 0x182c3394393937e))) (q (q (w 0x1f244fa81030f62 0x4cc31b8b430efa 0x24bc24e87c3072e 0x147c20d859b0936) (w 0x1d0c25287bf0f6e 0xe4c02987b9095e 0x2a22099c2910f96 0x1eec51b87c10c26)) (q (w 0x2c52099c7cb0266 0x299a1c9c6c30dda 0x1632294c5e30bda 0x259c3d846ed8676) (w 0x178c1a98461145a 0x139c58b85d90922 0xe5c24087250b3e 0x29ec24d88a50f92)))))) (q (q (q (q (q (w 0x1edc28f841b08c6 0x2d4414884a50f7e 0x147e02987b90266 0x256a3decac50e05) (w 0x14a432c488396ba 0x147c51b88830b2a 0x14c3dc813316a2 0x18aa029c291094a)) (q (w 0x17e431741338ca6 0xcfc1df86568523 0x1efc3db83850c52 0x160457a451f8876) (w 0x14dc32d85298cb2 0xc42441c7bf0f6e 0x17e431649bf8b6e 0xc4412e8263154e))) (q (q (w 0x287a441c883143f 0x1a143d988830a3e 0x1a043e2867d0f92 0x147e02986790f96) (w 0x287a441c0cf0845 0x1f243e287cb137e 0x19f434086790f66 0x195a029c0530d0a)) (q (w 0xfcc59947b38426 0x287e52f8742937f 0x1802516c1e10621 0x299e3168a37887a) (w 0x287c0aa81790f79 0x1ef60aa80530cca 0x9a250fc4630626 0x287c3e24a8983b2)))) (q (q (q (w 0xedc03d4a1f8f96 0x1c0c1f984d880f7 0x2bd633284d695e3 0x2bde189815500a6) (w 0xaac081859f0395 0x11b413987bb055a 0x5ec12d8725154e 0xf9c1f987b90e06)) (q (w 0x1ec431881e109b2 0x14c332875f05f6 0x5ec5784b1582aa 0x2c543e4847b0e4a) (w 0x55402986650622 0x287c18987c515ee 0x1f2423d87bc95e3 0x82c13481e10c62))) (q (q (w 0x1c94188813905ba 0x12bc3a1817902ee 0x1f2c3e2831315e2 0x5bc26c4725943e) (w 0x3240c647bd87e6 0xd7c22f4a1f805e 0x2bde515849e95e3 0x87258ac1f505b9)) (q (w 0x112426d4b1983ce 0x12bc5654b51879e 0x2dbe16787e296db 0x187a5b8c3e70c3d) (w 0x1940c74b738476 0x11b426184da96eb 0x25fe31b897e96ef 0x1a3a5bcc23b0615))))) (q (q (q (q (w 0x6525bdc231046a 0x1e025bec231046a 0x2dfe3ec80170026 0x2b125c0c13905b9) (w 0x8fc1204b8382c6 0x345bf423f8d8a 0x10f421985d88483 0x2e1613c82d896ff)) (q (w 0xc52120c7d90481 0xa0416d4b8784b6 0x2e2e098814e9713 0x134a5c6c6850ce5) (w 0x1e02269c6690d02 0x2d6a5c7c0970126 0x2d6e3e88781117e 0x2e4613c85f10bb5))) (q (q (w 0x2e4e16e80cb05b1 0x2e563bc897512cd 0x13845ca89c30cb5 0x270424b838d0cd2) (w 0x12044ce8b43132a 0x251449d8993072e 0x259a4e1c4c70ece 0x1ddc2ec8b958bc6)) (q (w 0x265427e84e71386 0x26745a187790932 0x24ec4c983970902 0x270e2638767128a) (w 0x270c5cbc59f0ee1 0x1dea4e1c4c71326 0x198c4f085cb132e 0x1cfa4cbc6690cda)))) (q (q (q (w 0x27ac51d4b9982d6 0x10ec1eb49eb88c2 0x1d9c19f84130936 0xf5e4a2893b1326) (w 0x270c4a381031341 0x1164440849d018a 0x27ac1eb83a107a6 0x251419f84131326)) (q (w 0xfd41fb893b0ece 0x133c2d443d39326 0x149c33189751542 0xa41ed43d78ef2) (w 0x251a1fac35f13ea 0xfd4251813b027a 0xfd649d899307a6 0x23740f389630ef5))) (q (q (w 0x2504039813d00d6 0xd4c2cd833f1382 0x2514334809307b6 0x264c2cf893d0ece) (w 0x106c209877507a6 0xf6a267c93b07ea 0xfd24b1c35f012e 0x133a1fac93b083a)) (q (w 0x258c1fa89470b2a 0xf4e1e989931276 0x12721fac5951325 0x6ac10f44cf91de) (w 0x167c4eb893c92c7 0xfd43ba82c51326 0x11645a1877908c6 0x264c1e983971276))))))))) (q (q (q (q (q (q (q (q (w 0x251a4ebc767128a 0x27ae49d81010206 0x26744f589d71341 0xe8422c8461090a) (w 0x24ec4c9835307a6 0x19a4336864693af 0x19a64f589a08c8f 0x167c49e89410c8d)) (q (w 0x126420d84930eee 0x27044c9893b13ae 0x19a2323c3d3132a 0x24ec22c84611386) (w 0x29b2334c9930742 0x13f42738b171282 0x1dc2336c93b0cda 0x11fc3bc866d06ba))) (q (q (w 0xd7c4a380c508ba 0x104c24e86690682 0x2514323833f11de 0xe5c4ca87671276) (w 0x1dd44c983d30742 0xf5c3bb447f87ea 0x32c22e85e11686 0x1dec2b48767018a)) (q (w 0x250451e43d7883a 0xcfc1eb8a210c8f 0xd4c49e84e7128e 0x24ec4a2835d06be) (w 0xe841cb838d0ece 0x1dd423f877b1326 0xf4c4ca89c107ea 0x2bbc2f0877687af)))) (q (q (q (w 0x118c5a180c70ef2 0x1d9c20e845908c2 0x106c5108a9e9343 0x1de423d8aef0eee) (w 0x21e432349c38ef6 0x22d44ce89c31686 0x13f427389a1128e 0xe343b3893b128a)) (q (w 0x27044c983a1072e 0xfd43ba83d3132a 0x11fe1eb847f0ef6 0x19a2273c59f1325) (w 0x139c49e847f0932 0x13721e9c3d307ae 0x8f44f043d788c6 0x264c33185a31376))) (q (q (w 0x1dec1e986fd07e6 0x11fe1fa87751382 0x11fa26ec59b1325 0xa0a23fc9930b36) (w 0x2d0c31844e7852a 0x1d9c29285270ef2 0x265a323c4b7131e 0x10243318647134a)) (q (w 0x8f41f9841b0eee 0x16542d187751376 0xf4c37e8993128a 0x24ec20d89411382) (w 0x1de2323c47f09ba 0xd4c580833f0cda 0x12741cb86690682 0x264c49d89450936))))) (q (q (q (q (w 0x191c3b3847f09ba 0x5ac1eb44dd8eea 0x12ec1a9873f08b2 0xfcc26e84a511de) (w 0x251433183f50eea 0x1bf43b389931276 0x2e5c323847f07a6 0x10ec24e43d39326)) (q (w 0xf4e26383d287af 0xcfa1fac3b10801 0xa9c17043d787ae 0x131e063819088ff) (w 0x128c24f843516bd 0x191e270850e89bb 0x118422e837906c9 0x19a620d85e08cc7))) (q (q (w 0x106c2ec82950bc1 0x24ee10089728cdb 0xac21ebc9f707ad 0x10cc22f493d838a) (w 0xb724a0c35f13ea 0x23ac186494580c2 0x263e1a0850e928f 0x25ca4c9c357067d)) (q (w 0x16aa4b9c1b5035e 0x21524cac6310a4a 0x1a94347499792aa 0xc6c06b834c933b) (w 0xd360f382dc81af 0x195a4d0c23b1579 0x14324d2c283052a 0x974188450d8366)))) (q (q (q (w 0x2706270850a9377 0x270e1c2837b08bd 0x15924ebc49908c1 0x27ae1cd849f077e) (w 0x118422e835707ad 0x8ec10e43d79222 0x28ee595849e9443 0x1bda4c7c1b3131d)) (q (w 0x29b62ed8a3d8b3e 0x2ab42118435093d 0x2e5e0d5821a96bf 0x133a5cdc4350845) (w 0x273419b84b315ce 0x2e76270855295cf 0xd9a5cfc37b06cd 0x13842e64ba186f2))) (q (q (w 0x195c2ad89b89747 0x21724dcc5ed0bb2 0x24e25d2c7df1312 0x2141a4861307d2) (w 0x20ac41d871710ba 0x21404786fc9273 0x1da4040870a974f 0x289c24f4ba7974e)) (q (w 0x24b64968052944f 0x289e03f8a27174d 0xf3a5d4ca1509ad 0x5545d44bab8692) (w 0x127c25283c1016e 0x14fc0f181e108c6 0xc9c5bf8385067e 0x2ea61e984f70bb2)))))) (q (q (q (q (q (w 0x8725d6c3eb0b61 0x24b45138ba910fa 0x14fc0f181e1126a 0xc9c5bf8385067e) (w 0x289c5d284f70bb2 0x2dfc19f8935125a 0x78c27b85d9064e 0x24b61c2853f03c2)) (q (w 0x1f32513c3d300a5 0x24b244cc8991226 0xb54188839b0b36 0xcfc4dc81e703ee) (w 0x78427b832716fe 0x176c2ec83850a7e 0xbf417c87609227 0x2e963408b28925b))) (q (q (w 0x2dfc1c289eb067d 0x27ae27b85d9064e 0x1fac0d9823b1299 0x29343b487d3104e) (w 0x21c452f87529753 0x2c403f8a151752 0x113246fc8df0302 0x29aa5d7c0f50c2e)) (q (w 0x15942b383c311be 0x26e41cd841b0272 0x166c2ce85d908c6 0x3845d4893891bf) (w 0x123c05b8125174e 0x250c2b383c314d6 0x118c1cd81390aca 0xc4446f859b0b3a)))) (q (q (q (w 0x78448989eb0bb6 0x2dfc19f853f03c6 0xe1427b85d9064e 0x237e2ec841b0a4a) (w 0x29ae3b181630e0d 0x29ac0b28a4d0ed1 0x2dc09280e11272 0x250c2b383c3091e)) (q (w 0xe6c20d81390aca 0x118c28f88df02aa 0x22642cd81e30a4a 0x7842ed89eb0622) (w 0xcfc489859d0a7e 0x17641938b7f070a 0x201a28fc3d309ee 0x147c31648078c2e))) (q (q (w 0x137416a85648a3f 0xffc4aa839b0776 0x176c2ec837f064e 0x16442cc851f0b36) (w 0x147e33b85a889bb 0xb722d4c41b0bb1 0x8ec3f548df8932 0x137626e862e9227)) (q (w 0x24e63f5808f0ec5 0x27ae38c82550ff1 0x2144009800d0dad 0x2ec6252865a9753) (w 0x9240064bb38ace 0x9243cf4bb5849e 0x1dbc0094bb7849e 0x1dbc0064bb98d8e))))) (q (q (q (q (w 0x90417d8bb99772 0x2eec3b780169777 0x13625ddc24105f6 0x28d25dec6710cca) (w 0x24b45314bbf8b46 0x22cc17b869e925b 0x22ce1f589e08d3f 0x298e3b780171771)) (q (w 0x2ee632b84410bfd 0x5c3c24bc18cb6 0x2f0e3f8800d0026 0x27e2459c6651165) (w 0xfa426c49f98a4e 0x2f1e06784a2978b 0x1fb25e4c59f0fd5 0x15425e5c7f30692))) (q (q (w 0x17fa5dcc57d1772 0x165c2c649cb9396 0x196432b81fb077e 0x165c0fd4bcd9196) (w 0x110432d820f0b1a 0x19625e7cbcd0676 0x17f25e8c741092a 0xfcc41545fd9396)) (q (w 0x1e2c3fb49cb87d2 0x2f563388ac497a7 0x198a5ebc7010bb5 0x22c25ecc5a10b46) (w 0x107c3314bdb88f6 0x2f7e12a831497bb 0x2f8625189f70749 0x28125f1c22b05b9)))) (q (q (q (w 0x70c1594a0587d6 0x2bd63388af48567 0x196a5f2c1f105b9 0x16d432b4be7841e) (w 0x16442c986f697d3 0x1f7c17c87c497d7 0x1f5417c87ba97db 0x2fc62f6865697df)) (q (w 0xfac5f9c085079d 0x1f4a5fac6710692 0x13843ed4bf78692 0x2fee042870497f3) (w 0x1c0e38182f90e09 0x7dc5fec3bf0b19 0x2f825ffc6590cae 0x11b457a4c018192))) (q (q (w 0x300e2368ac895eb 0x30163ef82fb0ee9 0x1962603c5690ee5 0xb6a5fec65717fa) (w 0xc4c34f4c098276 0x117453781049817 0x6f404a822c981b 0x9345314c0f84a2)) (q (w 0x23bc32d4c1184a6 0x18bc1c28a969827 0xcdc54c4c158c5a 0x2a6660a8601087a) (w 0x102420d85cf0eed 0x1dac07f82ad1262 0xe22e7c7210c76 0x65200fc375003e))))))) (q (q (q (q (q (q (w 0x28c101801f0d26 0xcd4202401f8142 0xcec20040398806 0xdd61a485728407) (w 0xa54520806505b5 0x101611d89fe8807 0x15ce12f826514c5 0x5f260bc045024d)) (q (w 0x17e432b4c198976 0x18b429b88ee9837 0x274c2fc876f0ece 0x307e29c8630983b) (w 0x5cc1f4868509b5 0x98c3b486fd0ec6 0x194c2dd85950ae6 0x307c23188810c5a))) (q (q (w 0xf4c29c876f0ece 0x1d9c2ca8b2c8ae7 0x308e49f85cc9843 0x15d42c08b431841) (w 0x196c2b9876f0ece 0x15cc32c85ed0bee 0x30862cb89348ae7 0x298c29c85730c61)) (q (w 0x15d432b4573983a 0x30963428abc983b 0x309e139891b1259 0x1272614c3fd067d) (w 0x18342844c2b8272 0x11ac3188778985b 0x19f443b4c2f88c6 0x167c29f4c318cf2)))) (q (q (q (w 0x5c46124c338b2a 0x30d62358996984b 0x30de235846d0e75 0x30dc41f847b0e5d) (w 0x1cb423688209873 0x243e48788d29877 0x29ca61ec2270621 0x1cd2539c45906f6)) (q (w 0x11b439c4c3f88da 0x310e12483109883 0x5dc37e89bf0e7d 0x298a4dfc15502f6) (w 0x16ba622c26304ba 0xdec3184c47848a 0x9dc16d4c4988b2 0x31361a48ac89897))) (q (q (w 0x313e23186311871 0xb6c16e81f5098d 0x1f5417987ec98a3 0x3156252849c98a7) (w 0x1b2c1ca80550439 0x15bc18e8b4511f6 0x1a042d885af09de 0x13141e683cf0686)) (q (w 0xc0dc434387ce 0x1b7436f86a10d36 0xe27781d30a5a 0x15be0b281730df9) (w 0x16ba365c1f71481 0x1f4a36ec4a5138e 0x1f24e3c7df07ce 0x1a042d84b4580ba))))) (q (q (q (q (w 0x96c130824098af 0x316e06c812c98b3 0x316a62ec08f0fa5 0xca42754c5f968e) (w 0x1c06194870089d7 0x1ea50fc327143d 0x13dc54b407b80ba 0x15be2b78a6a952f)) (q (w 0x2a3a535c32516d5 0x19dc4f04a8f8be6 0x1e7e00b879e96d7 0x2eba4bfc67712fd) (w 0x40c1594baf8996 0x1036265840c8567 0x2ce2392c3d30e49 0x68c5dc4b398d02))) (q (q (w 0x101633d84049773 0x22d2624c4831891 0x238451a48b5801e 0x2a7e4a58a9e946b) (w 0x2bea3cac4c30f29 0xc9c5484afb8c72 0x268617989a09523 0x2b9a510c2f51441)) (q (w 0x255460a4ae7867a 0x2db60b68b6c982b 0x317a5dfc59d177d 0x19d45184c5f834e) (w 0x318634086728ceb 0x278a527c4cd149d 0x12cc56b49e38cfa 0x318e17a821c95af)))) (q (q (q (w 0x25ca55ec2f31579 0x13242254973830a 0x319e33e84da98cb 0x2cb2612c2f31849) (w 0xbd44574b2d91c2 0x26fe34089be98d3 0x2652265c4cb15b9 0x2c0854add8cee)) (q (w 0x6a43cf41098212 0x1e7e26188068217 0x2ce2206c60f0819 0x19ec57d4807898a) (w 0x2bfe25b8afe95f7 0x268259cc4c51749 0x18d433a49a18d06 0x13162628c608ceb))) (q (q (w 0x278a599c6791665 0x183432349e382e2 0x2d4e0fb8b528c8f 0x81a5d2c68318d1) (w 0x83c2c642078cf6 0xd241f48bf298c3 0x56c3ac4bf38986 0x228c30185da98d3)) (q (w 0x228e0148b088bb7 0x1f7a584c20911b5 0x168c3e94c6b8b2e 0x31961a48c6498db) (w 0x31be418834910c5 0x3052638c0290561 0x3342f04c73838a 0x4c0d4818c98eb)))))) (q (q (q (q (q (w 0x31e61f38acc98ef 0x2976338866f14b9 0x31ee431852710ed 0x14b263ec59d0ee5) (w 0x273c32b48b99172 0x3206298862c98ff 0xab2641c6310ff5 0x1de2642c62d052a)) (q (w 0x321e29285270c5a 0x322642f852710e5 0x322e42d852710d1 0x3400980170de1) (w 0x10dc22e4c8d90aa 0x32460628104991f 0x5f2026c3890099 0xf0c03e4c93828a))) (q (q (w 0x325e02f82dc992b 0x2a9e62282fd154d 0x1b1a622c0c505b5 0x7e45a98c9985fa) (w 0xb6a5a9c92d12a6 0x68c4a987a38f46 0x326664c877c9937 0x72c0838b531935)) (q (w 0x3114155802f033e 0x165c613892d055a 0x45c201829896a7 0x31140178c9916a6) (w 0xc4c61382ad0556 0xab208bc597125a 0x98c553429981fe 0x45e08b859704ba)))) (q (q (q (w 0x1bda201c5830cb5 0xc42553c5db0382 0x125432d4117822e 0x160c2fe8a8096a7) (w 0x309e29285228bfb 0x327615781d91661 0x216264fc5690b55 0x328642a88510bca)) (q (w 0x64a4e0c5271381 0x13d40068013002e 0x32960f382d89947 0x632653c2730215) (w 0x32a60d48013002e 0x1802655c22912a6 0xfac4164cad886e 0x17944364caf8e32))) (q (q (w 0x88c1884cb190e2 0x2e8a65ac9531967 0x1d1265bc66f0cd6 0x1bf265cc73f05f6) (w 0x45c602866512fa 0x32ee605869f02f2 0x32ec17d897d0e09 0x15c41768cb902f2)) (q (w 0x30146058665040a 0xa0a176c69f022e 0x33c20d82ef050a 0x4e461586b705b6) (w 0x129425587d50d86 0x1364236847908ea 0x55433886651162 0xfcc3eb87cf1816))))) (q (q (q (q (w 0x1ad634c86b485df 0xbfc38282ef0e4d 0x5e41768117180a 0x302c34f8cb902ee) (w 0xfcc0aa8bbc85db 0x5e417682fb0dfa 0x45c6028c0b1972 0x10e45df42ed8d3e)) (q (w 0xa4c06180dd0676 0x127c192807b02a6 0x4e416e82db03de 0x5e40bb82ed094a) (w 0x302c496869f1972 0xbb62d087da80f7 0x1f8a03dc4af00f5 0x168c49642ef8bca))) (q (q (w 0x2ef612783108d6f 0x32f63e982fb0ed1 0x24b45dd81ef166d 0x4ec5e382da997f) (w 0x302c0aa8806978f 0x1ec34f8117180a 0x1ec2d18cbc80f7 0xbec3ee407b925a)) (q (w 0x15a42ce8cc18ee6 0x1a7c08b8c05125a 0x118c56e87e29987 0x1c143938ac508f6) (w 0x19c40bb8cbb05f6 0x330c08b8c0502aa 0x302c4968255045e 0x106c5374add8d3e)))) (q (q (q (w 0x330e25788069977 0x1adc65e8b811972 0x45c6028c0b02aa 0x4e424f46b78d3e) (w 0x1a7c56e8310997b 0x32e4257897e95bb 0x1a7c08b8c0515ba 0x1adc0fb8cc100f6)) (q (w 0x329c64d407b925a 0x954130825b14c6 0x19945ac46b78ede 0x9845314add8ce2) (w 0x5b4189876296b3 0x26fc1894cb982aa 0xbac4bf49bf8ce2 0x26fe4df87631983))) (q (q (w 0x11ac3b585cf08b9 0x166454c877912ea 0x118c3b7863b0cde 0x9f43bb827304d6) (w 0x169c3b9807b054e 0x27142208b1e8b9f 0x11ac3bc862f0c02 0x3ec07f86c70ed6)) (q (w 0x9f413985cf0562 0x1ec4ac84630c76 0x173e39089bf0ee6 0x1b1c0fc813d05c1) (w 0x25642e782ad01f6 0x1c844df877300f6 0x26fe0aa83128b9f 0x199458fccb909ad)))))))) (q (q (q (q (q (q (q (w 0xe8c5564cb98ce2 0x19942e78b1e998b 0x45c61045cf8ce2 0x173c610c775163f) (w 0x168c40387688b9f 0x31f2663c5970eea 0xc042cb877512fe 0x331c0aa83130ec6)) (q (w 0xc0451f89348603 0xc062e7873f0e42 0x15922e7c1f50f55 0x19943de4afd95fa) (w 0x24d408b87750ce2 0x96c1308ca68ce3 0x5e4187c30f0f7b 0x24d43b786710dfa))) (q (q (w 0x2bd43b5467180f6 0xc4257ac2b10206 0x1ec3b78c7d8f7a 0x331c56e86fc998f) (w 0x1dd418086710e7e 0x19c616c8935022e 0xb6c06282ad00f5 0x24d256ec07b04f6)) (q (w 0x7641884cc7937e 0x326c4838a631993 0x332e49a807b0556 0x7845ea84630c61) (w 0x1adc3bc8ca70dfa 0x1ddc1888afb0416 0x1dcc3b7807b04fa 0x24d466581170eea)))) (q (q (q (w 0xab235bc671198e 0x2bee13e8b31005e 0xbc0df8ca70559 0x7cc3638af51997) (w 0x1dbc03d86b703f2 0xc043388add198e 0x1dbc65382aa8603 0x1ade4838a628ce3)) (q (w 0x1dca56ec17904d1 0x169c29f8599193e 0x8bc1c285250cca 0x304449a4af583c2) (w 0x2bd43ba4c11822e 0x84c32b877b1822 0x18bc13981e10ce2 0x19c649a83110556))) (q (q (w 0x18ba57ac0950d8d 0x19c42d0853f070a 0x26443bd4cc7833a 0x1dd4337866b16d6) (w 0x9ac1f5877309c2 0x168c16c87710ed2 0x84c117859d0b42 0x1bf40d18c110eea)) (q (w 0x1a7c45687770496 0x154a4c8c1ef0492 0x1dcc2b4866b127e 0x24441bc89e8999b) (w 0x2ee24f4c45d08c2 0x2daa667c1f3115a 0x167c3b48cd187ce 0x9ac16c4cd38ee2))))) (q (q (q (q (w 0x25b64b682d899ab 0x335e32c84950bb1 0x17fa451c41b1145 0x1bb65fe8bc10dda) (w 0xc4266cca830b19 0x24b434f8cdb844a 0x337e2ce8bfc99bb 0x2eec2cb8cdd1482)) (q (w 0x3376188824f1886 0x24b434f807b0ef6 0x3c00a86c699c3 0x17dc21d862e99c7) (w 0x339e611877099cb 0x2e4c671876f11dd 0x32e62528cb899d3 0x118c65c84bb0e7d))) (q (q (w 0x85c4c8893499d7 0x5260a281490626 0x11b439080fb0251 0x4f436384590ed6) (w 0x329c0a4873f1972 0x14ec1bd83890ca6 0x1dbc67586310c5e 0x9cc0a384951726)) (q (w 0x33a467082dd05b2 0x26463de817c8293 0x19ac65cc57b1845 0x33a613587770cde) (w 0x14ec653857d1845 0x1dbc3188ce9067e 0x22b43bb866f0cd6 0x338c16c826b19c2)))) (q (q (q (w 0x19642fb85e31726 0x33a63b881490cb6 0x2e4c6718bbf1269 0xc4c4c8831099d7) (w 0x120c24589c519d6 0x2e4c16c876f066a 0x52432c8ce1115a 0x264465c833e9323)) (q (w 0x1ddc337866b0ede 0x2e4c67182d904d6 0x196c32c85f70bc6 0x338445687710292) (w 0xac638499199d2 0xe041bf863098e3 0x26465c089909973 0x5543de8bd50df9))) (q (q (w 0x45c18983110eea 0x18c423185a1126a 0x33843b7833f0a66 0xc422a836297ab) (w 0x2a1c0e082b10a46 0x15ec65384eb0a6a 0x167c5ea83350b0e 0x196432d85f71322)) (q (w 0xb645c98ce30292 0x526670876f115a 0xc0425787ab0e7d 0x1b1c0a4877b0603) (w 0x9f4139860086c7 0x5244568a369323 0x2f563168a4119c2 0x71c60a81171269)))))) (q (q (q (q (q (w 0x18a43388ce98386 0x30444d9467199c2 0x9cc33885a1045a 0x33846388ce90556) (w 0x19c65ea83850c52 0x2443b98a050df9 0x14fc0f0822d0b3a 0x1dd41c285250cca)) (q (w 0x281429a8a62940b 0x168c3b48597198e 0x2f5431481490ef6 0xaac13986710d8e) (w 0x5243bd830119c2 0xd8a180c6710d8e 0x297c39f43638ce2 0x18a42cb8c728ce3))) (q (q (w 0xc046708bd506c6 0xcdc45686008603 0x18c4317853f1482 0x165c0a48ce10b42) (w 0x178c61143638602 0x16842ce862f0ee2 0x2cc4155877704d6 0x19bc33583630376)) (q (w 0x18c21b1c30119c2 0xc041b18935145a 0x28b609e86c6940b 0x16643b488b30ee5) (w 0x1bf419b853f1866 0x241c12d822f1322 0x28144a98a630622 0x45c31786310eea)))) (q (q (q (w 0x33841808363126a 0xb820a4c1490ef6 0x9ec1568301818a 0x526670814906c7) (w 0x16aa459c36319c1 0xbc5164a058ace 0x22cc67082ab055a 0x3fc3904bd585c2)) (q (w 0x31ce63886c69823 0x3082663c23d1759 0x33a60a487790a4e 0x33ae37682131781) (w 0x1ddc337866b1845 0x2f541358ce1115a 0x166c1f5876899db 0x8bc3de85b10dfa))) (q (q (w 0x1dbc3b18ced0622 0x1dd45ea8ce10cca 0x24d2674cce9163e 0xbfc6118ced8b3a) (w 0x19ac5ea826b19d2 0x338445687770cde 0x338402f8c7297ab 0x1c842928ab89847)) (q (w 0xc407d876b0a46 0x19940e382b10206 0x1dc40a487790cde 0xb745168ce117aa) (w 0x338445684eb1166 0x28b65ea87710b32 0x16643b88c870b55 0x8bc67586570ace))))) (q (q (q (q (w 0x9cc2f186650622 0x1ddc516897505b2 0x169c6708149115a 0x198c558876a9573) (w 0x1da411681c3054e 0x168c6118ceb17a2 0x169c13988b30cde 0x33b449f87790a4e)) (q (w 0x24d42d0877105b2 0x28b44ba82dd1572 0x52467088ad0eee 0x31436341499842) (w 0xb5415582ad005e 0x22ce0a48ce100ca 0x1ef4544497585b6 0x24d408b83110416))) (q (q (w 0x2fd43b54a2d8452 0x1b1c3b887690206 0xac40fc85990b36 0x1d7c08b8775145a) (w 0x9ec6718273176e 0x52418887bd0dfa 0x2a26670876f12ea 0x79c3bd8ccd19a5)) (q (w 0xc4408b822f0eea 0x9f454487730292 0x2a243768ce112ea 0x45c670827304fa) (w 0x5244ba83110416 0x5f425f81529513 0x2402d81071686 0x2fd43b44ab1823a)))) (q (q (q (w 0x16642cd876b0ee2 0x2ac436381fb0206 0x10f408e8a3701ba 0x78454486310c5a) (w 0x1ef4134875f0dfa 0xc4c3ba820b176e 0x9f445981170622 0xac413d8ce304e6)) (q (w 0x1dbc0a48975145a 0xd2452c4a8999c2 0x8c49f876b03ca 0x329c3b887690206) (w 0x8942d085a318a2 0x2a2449a81ef03ee 0x9ec6718a2d0562 0x1dbc459897504fa))) (q (q (w 0x5260a48ce10cde 0x3152459c1010559 0x70465349758812 0xc4a516c2ad0562) (w 0x114c5174a5982f6 0x299e53386309513 0x40c1584ab18a72 0x2f561a487689573)) (q (w 0x25725fac53514cd 0x10dc537495d858a 0x7ea610ca370c02 0x308e10785a10ab6) (w 0x3146032806913bd 0x1cc400980170e45 0x1bca62ac731001a 0x212400b8013001a))))))) (q (q (q (q (q (q (w 0x321e0f78b9298e7 0x333600b800d031d 0x5c009800d0f1d 0x6cc3e94cd3904a) (w 0x18544fd4ce3904e 0x3ec0be49fb89c2 0x197c26b4ce98562 0x2c2c00d4ced87a6)) (q (w 0x5c009800d19a6 0x5542fc846307a6 0xc4c3168631094a 0x16542da865b132e) (w 0xc44133825d0b6e 0x2532585c61b14e2 0x17b43164cef8102 0x33ce1a48a4699e3))) (q (q (w 0xb6267ac5951469 0x42c00b800d031e 0x2f8267bc1a90026 0x185442f4cf9819e) (w 0x3d4072872e99f7 0x33fe33e867299fb 0x33f439380e70fa9 0x3406009801a99fb)) (q (w 0x4c00b800d0da9 0x5c5d44d03908a 0x34160d9894c9753 0x341e3f181b310c1) (w 0x1272684c3d30ce5 0x342e20d89f713d2 0x34361bd838510f1 0xdde1bb837f10f1)))) (q (q (q (w 0x31c0c883a114e5 0x32ec43c85dd0a26 0xcfc53584411012 0x273468589df1a1a) (w 0x144e20d849d13ee 0xf42535c4cd07a1 0xa8a687c349011e 0x14449d4d1181ea)) (q (w 0x142a49dc21f0436 0x79c10d45bf8b7e 0x23c1a48a6a9a27 0x345e0d9895c9a2b) (w 0x346615e815d0611 0x253268dcccb0561 0x8e449b4d1d811e 0x348617b81489a3f))) (q (q (w 0x20f2691c2fd0291 0x2d02692c6110c2e 0x13dc3154d278bc6 0x21f43fb4d2989f6) (w 0xccc54f487d93aa 0x22b24eac329064e 0x15840fd4d2b83e2 0x84c0594d2d8e02)) (q (w 0x24744204d2f842a 0x34ce040876a9a63 0x291269ac4a70d85 0x7dc5c042e585ca) (w 0x2aee1f68aba948b 0x16aa028c05103d9 0x129c36244ff89fe 0x14410f4d378956))))) (q (q (q (q (w 0x12ac69a40518436 0x34e607d82b09a6b 0xae616182b90d21 0x2822161c13111a5) (w 0x7e44824d3b81c2 0x349427288369a7b 0x10844de4d3f8c2a 0x350e2cb883a9a83)) (q (w 0xc526a2c5991071 0x17c43174d4782ee 0x352e33b8d089a93 0x2082078c0f10d0d) (w 0x19ec4f24d4d900e 0x353e2d1882093cb 0x14ba6a8c5931075 0x143e285850f06da))) (q (q (w 0x26e2078c0eb01e1 0x21c346452f89ca 0x33f43b549b98116 0x2eb65d6870c9aa7) (w 0x35562cc84eb0a45 0x1a724d3c081134d 0xfec614469d865a 0x99412f87929853)) (q (w 0x356603b80b29aaf 0x2a6660a82951531 0x234a60ac6051079 0xe144d94d5b81ee) (w 0x17aa4d9c90319e2 0x10b63118627085a 0x1e4a2f5c5f917f9 0x122c3184d5d8bea)))) (q (q (q (w 0x22dc6844d5f8a66 0x2dc611d8b709ac3 0x19526b1c4a5100d 0x1e5c4ff4d65938a) (w 0x1e5e33f86070a4e 0x359e2fb855914c9 0x21ca6b4c2bf0e89 0x1bd26b5c6090c1e)) (q (w 0x83c16e4d6d84d6 0xc6c18f84509adf 0x35c611c88d0863f 0xbc26b9c3ef0d89) (w 0x11405842f18d6a 0x18dc31a88668d6b 0x35de175874a9aeb 0x22226bcc80710c9))) (q (q (w 0x10c0944d7b8692 0x35fe1d3833e9afb 0x175e2ea85d709b9 0x28a26c0c61712e1) (w 0x11ac38d4d838812 0x27861f989e09b0b 0x272c38583e70e2d 0x338417d87e49397)) (q (w 0x82c16e407b80f6 0x18d436b4ce18622 0xfcc235886e9b0f 0x1f926c4c4d909ae) (w 0x11044c84d8b8c6e 0x185c30987da9b1b 0x10ec1c2848e9b1f 0x1f7a247c62f0c5a)))))) (q (q (q (q (q (w 0x364e3e98d919672 0x1d826cac01503f5 0x2dbc3934c5d98ba 0x276c3944b6f930a) (w 0x3a43904985930a 0x18c24edc44719fa 0x4c6664d978a62 0xafc4b84ccd8352)) (q (w 0x3666100821c92e3 0xb3416482e70329 0x366e11d88af0616 0x367612f82650215) (w 0x367e437857510d1 0x22ba6d0c46b1589 0x252c42848af857e 0x368e58c82d89297))) (q (q (w 0x369641486391059 0x2ea23d1c7a305b1 0x8ec53b4ba990a2 0x36a64e584da9b4f) (w 0x7ea6d5c4a514f9 0x35bc25080690aba 0x196416d865b0e82 0x35be5c084bb0272)) (q (w 0x113a6d6c3dd1581 0xaaa227c0690aba 0x340098daf831a 0x36ce31c88489b63) (w 0x367e43986391b3d 0x306060844501bd 0x11163a982eb10e1 0x1b126dac1fb05b9)))) (q (q (q (w 0x1fb26dbc4ad0952 0x18741864db98d0a 0x14361a4850c8c3b 0x1d52581cb030eed) (w 0x2d1c1484dbb8c1e 0x1bfc38788da9b7b 0x13cc27786208dff 0x1c3e0d582b089e7)) (q (w 0x35626dfc1c11661 0x1a1449b4d5984be 0x29fa6e1c1651b83 0x4d41614dc5994e) (w 0x371e65382da8587 0x372609e813b0f1d 0x34026e5cdad016d 0x1d52680c00d002e))) (q (q (w 0x42c6d84dcd895e 0x36be0c88dae9b63 0x34726e7c1db0561 0xbdc186829d853a) (w 0x374e0d98d1c9ba3 0x34726eac5391199 0x18144164dd79a0e 0x22be33f88ae9bb3)) (q (w 0x63a4b8c60912e1 0x242e16c890b157e 0x2ba146c28d0c99 0x15e410b4abf80de) (w 0x18ba2bcc07703e6 0x6cc37a49919322 0x18e43bb4ddb8ee2 0x377e1e080ae9bbb))))) (q (q (q (q (w 0x37860b681730df5 0x20fa6f1c1c70331 0x1b1a60acd6b182a 0x18dc4324de581ee) (w 0x185c6bd4de790e2 0x37a613c82da9af7 0x37ae00a80190da9 0x20aa5bdc6bd16f5)) (q (w 0x1d5a6f6c8290ad2 0xafc4174d699ad2 0x23b44204def8fa6 0x20dc30a87d491db) (w 0x183c42f4df19b1e 0x1d326f9c94f106e 0xbd41854dbb9b76 0x37de25d865a9beb))) (q (q (w 0x4c00680170dd1 0x212c40988da9bf3 0x76c3cd4dfb8f42 0x2d1c03980ac8f37) (w 0x2e5c1584073823e 0x37f629c8cf0972f 0xcfa6e7cdcf0255 0x2acc5a44dff8a76)) (q (w 0x380e2f8862c9c03 0x1aea344c68905b1 0xe3c1f181b50816 0x1034323844b0722) (w 0xd242358d0f1756 0x174c31641b58c0e 0x102e0ad8746871f 0x3332206c1350f09)))) (q (q (q (w 0x18443b0444b8416 0x18343ed46bb8eee 0x33ec3f04d0f8c22 0x18e441c4cfb9a1e) (w 0x18e44354e05907a 0x382633a88309c0f 0x21ac4328b0b10d1 0xd242358ac89c17)) (q (w 0x56c0b186fa9c1b 0x38460d18bfc9c1f 0x196a709c10b0f45 0x19e44384e159556) (w 0x31a43bd4e178d02 0x210452188389c33 0x1dcc31b877a9487 0x6a400b8db09c37))) (q (q (w 0x3fc59282988353 0x67c0d18268964b 0x38760bd8b109b63 0x2e667078b990df9) (w 0x1d34707ccc31041 0x387e07f883b1082 0x1c92710c60d10b5 0x58c3854e23822e)) (q (w 0x36843b54e258ed2 0x36863ba87790dfa 0x65a713c609105d 0x2ff2714c3250746) (w 0x14a715c1a30bea 0x123c32c4e239c46 0x5940af87289c5b 0x5940b887209c5f)))))))))) (q (q (q (q (q (w 0x1f7c305886e9c63 0x1c9c30a87329c67 0x57c0ad871e9c6b 0x1c840b4873e9c6f) (w 0x99c0be4e379c6e 0x37e271cc3130622 0x15d463f4df9909a 0x2084594883a98ff)) (q (w 0x38f61a4885c9c77 0x38fe396847b105d 0x21ba6eecddd0ee5 0x1dd2720cc391652) (w 0x3402721c6fd158a 0x11ec43b47118e22 0x12bc3ab4d018e7a 0x1d2c25788309c8b))) (q (q (w 0x21c425787529c8f 0x392626b8e471652 0x392e39e846d1081 0x393612d82671bf1) (w 0xc5a722ce4510ed 0x2cc45334e4f82f2 0x39460cf81d903c2 0x22da729ca990561)) (q (w 0x22326dfcc151b7e 0x135c26c8e3f07ce 0x58c0b787209cab 0x1bf40af86f89caf) (w 0x389c4104e579cae 0x37b66f688309c4f 0x390272ccccb0395 0x21b2720c8b70b26)))) (q (q (q (w 0x71c0834e5b8b26 0x397653f82ab055a 0x2e1a72fcd230ce5 0x167c45b4e6182f2) (w 0x164c6374e63888e 0x20c45948ae910e2 0x5e45884e6582be 0x20b4594886c9ccf)) (q (w 0x389a734c46d02be 0x2ca442e4e279c82 0x39a46788535104e 0x183c236815f1616) (w 0x9d400b4e418c26 0xabc4838e5d0a3a 0x39764aa827d1662 0x39746f985931cd1))) (q (q (w 0x183c223810f0432 0x111c0af810f1c4e 0x167c6f94e278c12 0x43c10c8e5d1cd7) (w 0x389c7318e27088e 0x41c0628ada9c4f 0x9f457d82ad1cc7 0x2fd42cf8e409cdb)) (q (w 0x67c6df8e6d1be6 0x2fd6223810f1c4e 0x5f2574c34915d1 0x96c6dfc2131bee) (w 0xe4a6fbc3130622 0x2a841f883ab085e 0x17f60d185fc9c4f 0xaba720c593055d))))) (q (q (q (q (w 0x379a737c2190b32 0x18dc73788291652 0x11b40af8e650ce6 0x176a737c2191c82) (w 0x166c64d8e71947a 0x9f45fa8d231cde 0x86408784471cba 0x39ce4998e689cdf)) (q (w 0x18d44168ae910bd 0x399473985930ce6 0x381c43a4e6588da 0x381e3398d759aea) (w 0x39967328e738b36 0x39be7378bf51a46 0x135c69684a517cd 0x1942658409145e))) (q (q (w 0x57c13e88ad05b6 0x4e471c4be788da 0x2c2c2fe8ca705b6 0x1ef453f4e7591fa) (w 0x8642cc83111cef 0x2ca44324e7991fa 0x19cc31c8e791b4a 0x11b40af8e691b52)) (q (w 0x348c5fa8be71cea 0x3712734c10f1cde 0x43c73ac8fd1bee 0x326c3764e798b3e) (w 0x39a273dc8fd194e 0x39a673782191cf2 0x1afc18981451c71 0xb6416d8ccd1936)))) (q (q (w 0x23f458585fd194e 0x111c0878e6c8d7f 0x39965fa8d231cca 0x30ac16d8ae71105) (w 0x5f4441c1390976 0x2f9c188831304c2 0x111c5fa8e691cca 0x198a5f3c10f1a46)) (q (w 0x2fd615884610066 0x395624d84a51ca9 0x3996155851d0bc1 0x21e21c7c511071d) (w 0x148a734c6310a2a 0x18a41538e6f88aa 0x39941c785a91cd2 0x38f8836))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,297137347494770285183347638311),(3,15089733908562725388294),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(15,9135377725378476221837874714749569226125850320910),(28,131955422773392),(30,62870636635062723996123271),(38,1049431082355728518),(40,90068884550283068271067174),(41,95663820357678),(57,338959124852897837638193787327510108815499),(61,16912924735),(94,836883134074876732947563184198),(96,1103480875222524053),(104,64383048328715367900954771),(107,247614002861602096447494873094),(120,117570471175457090184601610),(132,117659959230615),(133,1026919683100868776),(139,16174817343),(153,9335174027911947329752),(163,121508115734677),(164,516126),(193,80273610948643),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,14905419600110310195234),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(212,1026921332435419304),(218,11053888570821837710827117395009689445285522300942),(219,10847144907794660253702),(220,10847144912192706764806),(228,1035927981531660455),(229,1035923583082487942),(245,2170465435547780508135207559380998),(246,1342130966025822218),(253,1053937981860438154),(257,959381633421082768),(259,168800160858396484364908356664655144878146),(287,16617053857906804223007045228454756369),(288,819754099772031030),(312,1378164161628233746),(314,1121529913046130869),(321,1089971177462849682),(326,38690238463185093172600885),(328,139104932790453),(332,118209782366361),(334,35968457975834282608156703),(343,1094501165570572456),(345,968374537145409671),(348,123617129618052973334986786),(353,963856642323038294),(370,123617277192009961460531234),(374,100067303014454),(375,9150404784419448447030),(376,307039355139001662269479469084),(384,97867944616083),(391,8412584592956965781649),(396,80273610948675),(399,531476438915244054),(406,14794739153262386675778),(417,2535581006945081608010490848862222),(422,1261611),(423,12027736546106405347334),(424,12027736550504451858438),(433,12282314899),(434,1035941177416278150),(435,1035945575462789254),(439,16309108883),(442,59817693991661355475900838904668479560),(443,133605092892873),(455,9187573050424830648471),(457,1427416492866919709398011996156749585058431042),(458,1486246156249423882),(466,1053955576194228362),(484,148112384208340102012529485600803426861523084094229770030329487432),(485,62871706699349633019265160),(489,95),(491,8523422700980447428758),(506,941365585442832528),(513,139104395952301),(514,4464621031976145002543),(517,864776894657339423),(518,7084256874667915132992),(519,819738705199775883),(520,1522279351851835410),(529,1089988771796639890),(534,7545373322689643506665528953864244),(545,64684615430580104554086422),(546,9298239962829606625341),(549,1026919682966642856),(551,130305953980587),(575,824252201505603735),(576,8412692696941886718105),(580,136903694917813),(583,1121530462466654360),(600,307039356319737415769300418588),(606,9335079443521531822237),(610,549504033309188158),(611,873796744135131270),(613,316948316615754797159429693465),(615,9335079437474217869466),(617,554004882748276816),(622,9187577560622870315190),(625,194621209395299),(627,1103514961828012178),(628,16242229475),(629,16242262243),(630,125903880405126),(633,576527280676577368),(639,38690017061723814897672240),(646,35667149065317487917588527),(647,891353100413998297987756130342),(649,1094502817858248858),(655,563012083076890704),(656,1040450275608158358),(660,626472924403071551763864158402),(661,13282160193960348811304),(662,13282196222757367775272),(663,1139547611231772903),(670,1117024664621465768),(671,1080992019110232232),(672,1117024664621220008),(674,139104530219189),(680,139103993299117),(695,12886081569),(697,1139547611097038878),(700,8892389086209070309521),(708,1135039063399416012),(709,1135039063399415980),(710,1080994218401956012),(711,1135039063399170220),(724,134156727894231),(735,37178822911735627877507110),(743,11745337483),(747,9187573052623585460403),(749,9298276039463032750258),(756,133606434857099),(757,9335174029561348661420),(766,1139547061408899245),(767,1117027414004367540),(768,1135041812513849524),(769,1135043461982617780),(780,122105935535646271603392566),(782,316949224453826638554708967456),(783,299615645129814349365647900704),(800,53199119357155448965939336),(803,517972787932479526),(808,1094493471136735379),(817,8486470663288824971398),(820,133605831139506),(822,133605831139509),(824,47152829894455043832414238),(826,563016481593081918),(835,14351864145614343323654),(836,6272424443905829027862),(837,282280554021248159845097685010),(838,14942159955973048975366),(839,14315123789751604543522),(840,15089887040847405711394),(841,3318025),(842,14499591230488700059682),(843,14647165183078376472610),(844,14794739135668052885538),(845,14499591248083033849922),(846,163355310700935027896652610293898863460406),(847,12886392895),(848,3186983),(850,3186987),(853,3186995),(857,3350841),(858,62871559003796005113151628),(859,869293696075759646),(860,80273610948709),(861,133053121749022),(862,3187043),(863,626470808782689043037105225880),(864,3187015),(865,14942313105852063088706),(866,15052993570294320398402),(867,80273610948638),(869,134705946468527),(873,1040449725516685447),(874,1035908187906162790),(875,1089951383434608754),(878,9334629024177985290288),(882,3800308532600855978026),(884,1080944184179867760),(886,76473708765688922161709228),(887,702641815480746012),(888,1116972981198831736),(889,1053922586415644778),(890,544971292731129894),(891,15705358563),(895,2920874979824687686025321394798608),(896,1859759),(897,819750799357239312),(903,12282150951),(904,810742502202146832),(913,684627416971264024),(914,1135039060446134318),(928,136355885244595),(932,62127709175822),(942,544965794837291033),(958,783706608773414958),(960,819735405792378934),(962,864771402066083904),(963,576509136116899857),(964,396364600662482975),(965,544997684231471129),(967,927821796849270862),(969,963869287847886934),(970,47833453879321),(971,36574286196933771584348221),(973,126455515504777),(975,47834259185689),(977,128654807253164),(979,1728659),(981,11409793163),(983,1135006073687965820),(985,139104596926637),(990,8412584592956965920913),(1027,62128581632032),(1028,133605831188693),(1084,133605160050886),(1085,13429788191944845393964),(1086,8855301942176215605295),(1087,62127709175878),(1088,1026942225639678146),(1089,139104463011997),(1090,2287612463763440263185),(1091,38688024583651682209234961),(1092,4353895526037841174575),(1093,1117019161626460249),(1094,1117024659184681049),(1095,783720353071489158),(1096,38690090871222505986072631),(1097,1117012018828288152),(1098,105558351282222),(1099,4464634545523806371905),(1100,105565331505215),(1101,576509136184016927),(1102,576509136184287263),(1103,1080990364070625361),(1104,4722915988551550877758),(1105,133605092352135),(1106,129207381934287),(1107,1026940026280878283),(1108,8412670175645416308881),(1109,2515288693821595256373964144181282),(1110,16308953258),(1111,36574175300271255224442912),(1112,508958440845156369),(1113,118209782366355),(1114,8412683683694915035271),(1115,136354878636151),(1116,2434149150677748454006948261855266),(1117,136353804632183),(1118,136354878374007),(1119,1094481374092542086),(1120,4169256928722152669222),(1121,118211527385238),(1122,4464643552723060965414),(1123,544997684231585830),(1124,38690090871220856651710520),(1125,139104596893867),(1126,136904768675993),(1127,1139547611231568050),(1128,4722659249833994616863),(1129,963850593868234838),(1130,132504104542368),(1131,576511335207272479),(1132,1134987379708313724),(1133,2028448957264014187371642338213922),(1134,139102114128026),(1135,14161633450),(1136,1802435),(1137,16980418780),(1138,1117005969500332110),(1139,963875885588340800),(1140,117659958960158),(1141,9150548936445525671993),(1142,1135024766056366199),(1143,1139536064882999490),(1144,1117010367546597430),(1145,136905573982361),(1146,1121529912374952103),(1147,2434136757675242939008448914014232),(1148,4722929496602458988573),(1149,14315123807345938333762),(1150,2072805),(1151,136347428249630),(1152,136351656632350),(1153,139104933011672),(1154,1392779),(1155,12953469101),(1156,16309330098),(1157,106664910274706),(1158,118761685434515),(1159,6752183951195412414550),(1160,14430003350),(1161,7600923311624432263215),(1162,1117025761380720704),(1163,1116998272918937664),(1164,1089988770453708864),(1165,16174817455),(1166,1139547611231699122),(1167,576511335677427744),(1168,9298280537558256320614),(1169,1139547611231748312),(1170,16644055070),(1171,16644571265),(1172,136351656714294),(1173,132504104575136),(1174,12215238719),(1175,120960373612683),(1176,1135007723424800798),(1177,4722929497701970853950),(1178,12886327359),(1179,4722659247634971361311),(1180,927847080649941007),(1181,1115127104774152607910333941118177508008804358),(1182,127005875363990),(1183,1089999759597133854),(1184,968391031765778567),(1185,116560246309013),(1186,10335936651),(1187,41210408780411559450621062945066844192),(1188,136354877939814),(1189,15369650290),(1190,216198623187427342),(1191,133055269232743),(1192,16644964481),(1193,12282405034),(1194,2040037),(1195,12282151059),(1196,12282175635),(1197,1117010367009726510),(1198,36574359866791184122036249),(1199,38690090871222504845148185),(1200,88521089155216),(1201,752135225852944398),(1202,12282183827),(1203,66528238559257),(1204,38690238463189494776291420),(1205,8412683687543608770754),(1206,6272442489094758359138),(1207,770149624295243790),(1208,4464503914743112024095),(1209,2089335797133173826439968242941962),(1210,10335526995),(1211,35665599327128518891135001),(1212,797171222059466766),(1213,9150639008432972570679),(1214,576522881958543377),(1215,563012083009683516),(1216,35665710034614558912618518),(1217,1135028616293875868),(1218,1116998270905163831),(1219,38690090871222504912248857),(1220,3800308532600788828174),(1221,4722929499901061333021),(1222,576522881690099729),(1223,7342335622723857211439),(1224,9298280528218313646259),(1225,69823878766432928203858114),(1226,9187451396603197095984),(1227,1876088),(1228,76472675234545008179347512),(1229,1139544862318485724),(1230,11031603344631304355874),(1231,864757652734271518),(1232,4169256924873861890073),(1233,1116999922856960055),(1234,9335142502161444135058),(1235,4169243409676597714961),(1236,9335079437474352136386),(1237,14430060691),(1238,1117027414004408500),(1239,3800308532600855977998),(1240,4353683833214512390169),(1241,9335174031211019157681),(1242,139096073543773),(1243,977351494192463904),(1244,122406174417886809864421391),(1245,16174817453),(1246,14765670547),(1247,1581089),(1248,36574359992920014725111846),(1249,128107534688406),(1250,1103514963975757970),(1251,1080977172481056822),(1252,6604465837232668205094),(1253,131955220938833),(1254,1597594),(1255,9039481123398356762680),(1256,129206710821018),(1257,139104932823221),(1258,138555110088899),(1259,968385533603700886),(1260,9039481123398356893752),(1261,819738700904062999),(1262,972895730905194646),(1263,133605092835482),(1264,4722929494952654536721),(1265,544971293200973849),(1266,4464643554372999766072),(1267,118211594215559),(1268,8412710711340798935190),(1269,8929021365024385925136),(1270,936862535503896711),(1271,118211594494102),(1272,1103501219409182857),(1273,7084297404314104045593),(1274,968389382498336903),(1275,14094540954),(1276,316950433453563861359129321528),(1277,4243233079294842822703),(1278,16711876713),(1279,4722911480554212614192),(1280,136903694622889),(1281,7674777890846848172167),(1282,1067423488015138864),(1283,8597209675625951494338),(1284,133602945056918),(1285,4722911480553876881456),(1286,4169243409676329164814),(1287,133602945089690),(1288,4722875449006467973137),(1289,1139547611231781084),(1290,16913006721),(1291,977398780709625990),(1292,4722875441310490427409),(1293,133605160050838),(1294,139103993176218),(1295,116009685147786),(1296,508942495175229454),(1297,553993337540182041),(1298,6715398548333900587023),(1299,11677450286),(1300,553991138517336086),(1301,995365892702011424),(1302,1040456870530482326),(1303,133605831098551),(1304,4722915988552356184126),(1305,563017031550222398),(1306,1053963273178300620),(1307,1135041812513890484),(1308,4501537040869876047934),(1309,139102986543258),(1310,15705333967),(1311,12953297049),(1312,16443154602),(1313,623992509856062103533365411902),(1314,15772016797),(1315,531472589483401241),(1316,1040449725517127830),(1317,134156727894199),(1318,62129655578703),(1319,508950193568473105),(1320,423381800648318990),(1321,127005875159175),(1322,15771869323),(1323,1094503914349478027),(1324,12953264273),(1325,1035925232752582790),(1326,3800425643785434161174),(1327,4722929484506018873373),(1328,100616656568455),(1329,98967590600734),(1330,1089992070465749194),(1331,1135044011537268916),(1332,133055269994707),(1333,355825057190371342),(1334,1099011915446345906),(1335,118761685926023),(1336,16174817449),(1337,70428415467721786926940354),(1338,13356163207),(1339,576522881958797360),(1340,15772000410),(1341,76473745663674070997852354),(1342,977351494192562208),(1343,1035928531555958952),(1344,139104597450925),(1345,15906521293),(1346,531473140380483654),(1347,136904701575337),(1348,8966135552650069336215),(1349,14161469587),(1350,1121530463808970968),(1351,139104530301141),(1352,76473745663681218561597640),(1353,139102986543277),(1354,76473745663678469782438082),(1355,1080992019110232231),(1356,623997044361407791260415451303),(1357,74961333870937287085834423),(1358,129207381934285),(1359,9298276039463033012434),(1360,544999334170386520),(1361,8523368657784717893785),(1362,1089992070465708237),(1363,5111781311830583937523975525310631),(1364,360331405596811281),(1365,995365892701945888),(1366,14094516363),(1367,508963388580814922),(1368,9298280542513910939817),(1369,139104932790485),(1370,1458333),(1371,1040450275608510671),(1372,118209782268039),(1373,576529479364313165),(1374,4722659247085215547417),(1375,62870046285209169762017416),(1376,48383880863775),(1377,100616656593031),(1378,508958440845213713),(1379,4353683833214512390166),(1380,531473140380385302),(1381,423388948413816864),(1382,576509136184401952),(1383,62129655578704),(1384,4722915973707069898807),(1385,9335106464569875644590),(1386,914282406772072462),(1387,16980533461),(1388,100617260769449),(1389,16308953242),(1390,594269556058710060806878535837),(1391,1121529913046376658),(1392,36876591452328371157786706),(1393,7785332210516859191411),(1394,9039931532844889342146),(1395,16980287642),(1396,35667112104275346087731225),(1397,2271889873848535090615370251567138),(1398,136905506832565),(1399,4612231017211802476632),(1400,972895730904776839),(1401,69521204589672051770982594),(1402,6457018031068129869854),(1403,7453178230496327041056),(1404,4722897970854774947902),(1405,16308953223),(1406,1090000867967975594),(1407,16980467917),(1408,76473745596115677668245698),(1409,73144735002658772139622430),(1410,76473745632148872733720770),(1411,14764630091),(1412,18112759891526742782501747786997104674),(1413,139104932995265),(1414,139104395952333),(1415,14942785992609566883906),(1416,132504104468625),(1417,8634067131677480796298),(1418,11745312907),(1419,1139544311555875029),(1420,770149624362426382),(1421,1139544311555596466),(1422,15772385419),(1423,1974335),(1424,13624361099),(1425,111608014168134),(1426,65289927314005407328051336),(1427,4722875438011351556121),(1428,4722875441310490812448),(1429,139102986543307),(1430,73148646153821141134328012),(1431,1040450275608289415),(1432,16308953254),(1433,563001635836788765),(1434,1026942224498704541),(1435,133053122248874),(1436,62128313196576),(1437,1090001417723625652),(1438,972895730502123655),(1439,136903694819497),(1440,16712106073),(1441,9187505488733838868674),(1442,918845935957803149),(1443,9187505488733100589209),(1444,75264044959202359117365417),(1445,9298280542512233480372),(1446,9187518998982964994201),(1447,7969754636150751019153),(1448,316948619068570628602867220494),(1449,139104060334235),(1450,423388948413816857),(1451,76473745668180420343922882),(1452,7121253957703136583710),(1453,8966135533403448066102),(1454,139104933011676),(1455,8929188013056690634891),(1456,69521204585161304847884436),(1457,4722875438011351564319),(1458,8412625134700467560602),(1459,9335169523761758757043),(1460,12953297041),(1461,563012083009585200),(1462,563001636373930013),(1463,1116992773347090489),(1464,299615645129809845766020522016),(1465,299615645129814349365647892512),(1466,873792346357121158),(1467,576508586428203033),(1468,38689795484596856615723040),(1469,107295856132375647535620130),(1470,122105197422654854925770786),(1471,133605831155925),(1472,1392797),(1473,508958440845205521),(1474,16308936874),(1475,106114483224721),(1476,16308715667),(1477,990879889489035411),(1478,549504032034005054),(1479,7637771781922016583734),(1480,136905506963637),(1481,1392787),(1482,134698295025689),(1483,6752183905009883537450),(1484,10470162465),(1485,1089992620221554834),(1486,4501523527323087593514),(1487,1049465171377447046),(1488,1035947225669755014),(1489,36876591452328371157786674),(1490,508942495779250208),(1491,113259361722383),(1492,1089970077414260850),(1493,3800452665383265624078),(1494,529881862866524331115029323824),(1495,396364601467789343),(1496,16980475997),(1497,16979435613),(1498,8412584591307564245127),(1499,564559297937638673671957897362),(1500,1139547061408850093),(1501,819754099772031039),(1502,12953444521),(1503,990907380434223279),(1504,1139547061408858292),(1505,864790096045736000),(1506,4722789871817454780433),(1507,1654931),(1508,127006478549056),(1509,8486466149785069477952),(1510,1139544861848199306),(1511,1139539362880774282),(1512,1139547059328016539),(1513,72542633271594239006277657),(1514,927798153926205470),(1515,1099011912761753775),(1516,968389380350853254),(1517,544997683627237393),(1518,73450730012249808406995078),(1519,106114617442449),(1520,1053957775351300234),(1521,11745312911),(1522,11611095179),(1523,477900168243194024462332977177),(1524,139104597450929),(1525,1974499),(1526,1080963977804906559),(1527,963870387493060671),(1528,139104933011692),(1529,463918595676954641),(1530,8486470663288825241750),(1531,7600878270131204579382),(1532,8486321992267675230262),(1533,6715263404610951700495),(1534,1139544862251368620),(1535,9335151511559252312235),(1536,8634004052691838460042),(1537,531472589483352086),(1538,131953610063935),(1539,1053911039865626654),(1540,1458323),(1541,12215124031),(1542,7969961829223346929810),(1543,788223404620783751),(1544,968374535332282392),(1545,1139540463399272642),(1546,136355683942519),(1547,65289410570967669760229521),(1548,1139532212565377168),(1549,139104932954293),(1550,139104597450987),(1551,136905372663977),(1552,9298262528113656627335),(1553,130307631440010),(1554,35737819283481),(1555,1040455772025438313),(1556,8892357580805304238225),(1557,14765670557),(1558,517971138665267270),(1559,127549322223646),(1560,16913465473),(1561,128106997809320),(1562,15368659031),(1563,136349643120727),(1564,136353804386393),(1565,963883580156223566),(1566,12953444519),(1567,1053925882802675799),(1568,1089954680358510679),(1569,12953444525),(1570,11946614931),(1571,4722875449006535221265),(1572,136903627784393),(1573,12147966099),(1574,4353895520541424082966),(1575,127557711364185),(1576,133605092581515),(1577,963875885588070463),(1578,810742502202212376),(1579,62129386946608),(1580,7121262966551994310710),(1581,7969808679346547925128),(1582,927841582420713487),(1583,616555801939071663091001532552),(1584,1080994218401956011),(1585,292760367212609550),(1586,4353895520541424107599),(1587,544987237864570912),(1588,1134992876326101023),(1589,100067303096374),(1590,100067302817846),(1591,9298194954321929101383),(1592,12282093703),(1593,1053941280395296874),(1594,1094498966211616915),(1595,68915413320611904489668742),(1596,576522880616620064),(1597,9298276032309361516649),(1598,1026926830194942097),(1599,626470506329580442430898634808),(1600,136905574195431),(1601,1044953873691639872),(1602,1121523862846480534),(1603,11745468563),(1604,9150675058121249792105),(1605,9150639029324163661929),(1606,1116991675178483832),(1607,1103500670391722134),(1608,819740354534367366),(1609,995384038738034832),(1610,1067447680156934282),(1611,11409678475),(1612,783706608773414975),(1613,1053942930266800302),(1614,1094501165570597038),(1615,4722929494952654995504),(1616,1135043461781430389),(1617,124806650757288),(1618,1458219),(1619,1026921332368310440),(1620,8412526040113757872262),(1621,68915524014589344719626374),(1622,1135041812513841332),(1623,8929151952371149840465),(1624,9298249016208954138736),(1625,106114617532583),(1626,869295345544585383),(1627,4280162597888548397106),(1628,16711819465),(1629,133605160050823),(1630,14765605021),(1631,1089971177462759487),(1632,4612194984015327404061),(1633,563012081130143773),(1634,15772303499),(1635,4722875446807444709393),(1636,12953395367),(1637,1026921331898507399),(1638,1026919682631098536),(1639,1139547060938662061),(1640,563012083009577008),(1641,927840490828922958),(1642,1392691),(1643,1139544862452629659),(1644,1080994218402005164),(1645,12953444523),(1646,1139516820812062783),(1647,1139544862250885292),(1648,12953428122),(1649,8486430115490425069607),(1650,139104932831445),(1651,4908922549539825965447585699610654),(1652,6752256017036995592327),(1653,76473708765688922161709233),(1654,67626139844640),(1655,216198623187427345),(1656,139104933011688),(1657,4353895519991131004953),(1658,1085496167822409932),(1659,125356406571176),(1660,8634004066435935133834),(1661,133056343490679),(1662,963870386016215063),(1663,549505682912297022),(1664,1135043455740772441),(1665,1035926881885814886),(1666,3800277003555106447374),(1667,9150620988537844391975),(1668,70376932425790),(1669,1094500068206264470),(1670,133606300901577),(1671,126456051982451),(1672,35666521691354353029660703),(1673,770149624362426406),(1674,3800421135787424604191),(1675,299617156619161784526542594073),(1676,38688024583653881769353241),(1677,1026921331898368135),(1678,355810761995763743),(1679,38688024556625135636045841),(1680,532543),(1681,516143),(1682,133055269232695),(1683,16711065689),(1684,16711983320),(1685,133602945114251),(1686,124806113878154),(1687,8744693534779314937998),(1688,75264598406561664443842646),(1689,963817602411536399),(1690,14942425704639981224002),(1691,15053106169082238533698),(1692,100616455266439),(1693,133602945056791),(1694,1925259),(1695,8670992149414633193527),(1696,16309256339),(1697,117659489140822),(1698,127007955173462),(1699,106114684526745),(1700,136905506881717),(1701,563017031550378046),(1702,7896134267199508103200),(1703,117659488927822),(1704,127007955222614),(1705,963870386016665623),(1706,1089998668676251814),(1707,8892294512816187121750),(1708,72845455256526777952116878),(1709,64684283546847403920375894),(1710,76473598089713781719760982),(1711,136904701452441),(1712,9150621006130567921726),(1713,121503618818080),(1714,76473487377727443424665746),(1715,626472924550668027300486545622),(1716,9150404801458388541468),(1717,136355683164247),(1718,806210858115325990),(1719,139104865337501),(1720,38688024574639534145527825),(1721,123314123327853821482778641),(1722,138554707361915),(1723,7600761188634916823101),(1724,8855491055973680406560),(1725,3800470679781707800623),(1726,7969754632302258978961),(1727,1026937276696379469),(1728,391843957598208031),(1729,950327147246575638),(1730,1116971878398484496),(1731,8928881733096315003003),(1732,614090799757515365918439637009),(1733,1135007169910759478),(1734,1135041811104325811),(1735,126456051982423),(1736,8855256858896579870752),(1737,8855364996965287247904),(1738,1053949526866755755),(1739,136905372786904),(1740,2287671011108687552526),(1741,549917575046620482327054290106775834460189),(1742,8892357563211104788625),(1743,76473708765687265444692080),(1744,74962256217111880819539998),(1745,801674821754019854),(1746,1089999766509543502),(1747,4722875449006468112431),(1748,72543149884024840212119584),(1749,995414823251197984),(1750,114904871215135),(1751,873798942822842502),(1752,1080963428250927248),(1753,128658229387379),(1754,1053937981860298890),(1755,15052993575241854238749),(1756,117660630130774),(1757,1089988768037789724),(1758,76473745596106880903979161),(1759,9334849733549639270544),(1760,292764765326147615),(1761,35737886392351),(1762,8486529195238426509480),(1763,1026921331898515610),(1764,113260100632654),(1765,435803256211424802027778613279),(1766,1089956880120168541),(1767,7969817691493806317718),(1768,2596443082875446996613553537155103),(1769,3800385093794521276447),(1770,1121528812796190873),(1771,614087779435331775747003375647),(1772,1089984367642468430),(1773,69517699032671230961770526),(1774,133056611442718),(1775,66800826302568819349110920),(1776,85771571175457),(1777,69822624243699284918288522),(1778,6752197464743073595422),(1779,1135039063197180016),(1780,16308936858),(1781,126456924520550),(1782,9298240005716868702286),(1783,9150512902143969075257),(1784,126458199982199),(1785,133056343752823),(1786,4722659249833994739744),(1787,139101174341784),(1788,1080962878159519856),(1789,594245071879327059109264850984),(1790,1139547611231821993),(1791,75264229480686291741327529),(1792,76473745596113478644940969),(1793,136905507012789),(1794,1089999767046414422),(1795,76171255913766002897961022),(1796,76169927239278789481054270),(1797,8633945489401927565418),(1798,4464643547224429158422),(1799,64685131970953110781952029),(1800,1139544862251368629),(1801,8634103146178835480744),(1802,9335115421184145621024),(1803,16913399937),(1804,138548935098401),(1805,138554169581598),(1806,132504104411281),(1807,5111761493605509850496703740428320),(1808,1053968764628787306),(1809,1135013220647157806),(1810,113259361976353),(1811,11693395909565806259410798402702523449528273215554),(1812,1058457524204880006),(1813,1139544312495554741),(1814,1139547611298709656),(1815,105563317084191),(1816,10201079841),(1817,1117024661198004336),(1818,1035927980054863896),(1819,10470228001),(1820,132504104435864),(1821,594275903988966985416017887264),(1822,8855473044873370263623),(1823,1117005967486820430),(1824,1094507212884525224),(1825,8855085725409878474782),(1826,1135043456009175133),(1827,1135020366264770638),(1828,623994322949769726584899174432),(1829,1135024764043100249),(1830,7121253957702868148336),(1831,106114684526737),(1832,1135044007577395369),(1833,5111783787408652626005323645608086),(1834,5030631856400677745807966109155360),(1835,10201727009),(1836,69521647167393189965660327),(1837,133056410042480),(1838,616567589703736724514890121368),(1839,576527830432333871),(1840,106114483200145),(1841,8966081490758615097478),(1842,1094501717138399410),(1843,132504104444049),(1845,133055269953655),(1846,133605025570968),(1847,70126220951343373172916375),(1848,76171477315285564148580530),(1849,76171255792168812958957630),(1850,76473044462194546768674968),(1851,569521333964260428818708496529),(1853,5132063721132225743658379992465576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577227,get4 s2577227 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577227 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ca254fcb7f153d 0x39a6410883b1872 0x21e2555caab0935 0x1294624836514fa) (w 0x404714849b1caa 0x106c2cc8bf50206 0x18c428a84589c53 0xc4456e83128a2b)) (q (w 0xaac28e85db0346 0x14e40f24add8b26 0x227c303886e9cab 0x124273cc4db158a) (w 0x2a9c1554e7d8676 0x38a47364aa7833e 0x16442cd8599055e 0x39741c78a7e9c53))) (q (q (w 0x40c734438f84fa 0x34ac16d80c50326 0xe3c72085db1946 0x34ae13e8e291936) (w 0x34aa720c27d0559 0x326c720838f1ce2 0x39b21c7c27d1c52 0x70437b8a2f0836)) (q (w 0x9f4714838f0556 0x2f9c0af810f0432 0x330e6618750871f 0x34ae302860710bd) (w 0x39764cb8a3110a1 0x39e444f86070e35 0x21ca44fc67309b6 0xfa438c4e698c1a)))) (q (q (q (w 0x19d44364e71905a 0xf9c7234e7990e2 0x391273fc4d709b6 0x39fe26b8e7f1cf2) (w 0xf3a704ce091059 0x3a0671f808f07ce 0x25546e2c9bb1b89 0x21cc30689329d07)) (q (w 0x3972742c86110ee 0x329c5d487af0c6a 0x86453f82731376 0x3a1e2c88d749cbb) (w 0xe3c2c98d231cb9 0x34ac73488609cbb 0x326e1398c9a9cd3 0x166464d851714cd))) (q (q (w 0x36a463e82ab1d13 0x3a2e2cf89550432 0x31f4155890718ed 0x3a36403886c98ef) (w 0x21ba704ce09105d 0x38245948e799cf2 0x39747458d231d1f 0x3a2e2cf815f071e)) (q (w 0x3a464aa8c7d0555 0x3a447048b631cf1 0x38ec08181cb02be 0x2f9c0af8d231b52) (w 0x86472e8e8b071e 0x25547298a7e96c7 0xe3c0af8d231d1e 0x2d8c10c8e5d1d16))))) (q (q (q (q (w 0xcdc1c28b4a96c7 0x29fc1398a670a7e 0x382673486729697 0x8642cd8d751696) (w 0x348c72e8e8b16c6 0x67c5584b63871e 0x3a1c2c98e091ca7 0x18144374e8b9a46)) (q (w 0x20ba749c86d1d1f 0x9841884dd99bb2 0x167c74bcda91d2b 0x3a6e306885c9d33) (w 0x18344164e9d90da 0x39441884e9f904e 0x2d8c7458e969ca3 0x39ca74bc38f02be))) (q (q (w 0x394474b8e739cd2 0x2d8c7458d231d32 0x39fa5b1c15f071e 0x348c6d482611c9e) (w 0x30ec5d6883a9c9f 0x10dc1888515045e 0x3a2464d8e910c02 0x14942cc862f0432)) (q (w 0x127a28ac4630c62 0x1294722813915aa 0x2b561f3808f100e 0x43c28a886f1c7e) (w 0x2d8c23d838f02be 0x117a28ace5d17ce 0x167c28a435d86ba 0x21cc73489328a2b)))) (q (q (q (w 0x14545a58bad9a02 0x43c69182191cba 0x14565b1847b071e 0x397628a838f1d15) (w 0x21bc56a859f105d 0x219a56ac463150e 0x39445d64e7f9c42 0x11ec28a8e5d15aa)) (q (w 0x43c691838f16c6 0x42c156438f82be 0x7ec2c18b528a2b 0x28bc16c82db00ca) (w 0x164410c8beb04fa 0x1afe53886be95ab 0xe3c087821915aa 0x1ece3d98bfc95ab))) (q (q (w 0x117423083790921 0x2eb6749867296c7 0x323e4d68c8f0bfd 0x1946118a2b0cb5) (w 0x3976456827d05b6 0xc9c5458afb031d 0x1942d28561145e 0x1586456827d05b6)) (q (w 0x30e43288b2f0de1 0x39745f8846308f6 0x43c10c85611846 0x9f416d806502be) (w 0x83c5a94c23915a 0x1bdc0fd8a2f1cbb 0x194611859b0b3e 0x86413e88ad05b6)))))) (q (q (q (q (q (w 0x31da611c38f15aa 0x40c0808da904c2 0x3a2610c85991936 0x38ec7448df71459) (w 0x196271dc8fd0622 0x33ac1884e8993d2 0xb740a2865a9d17 0x36fe6df8ca69d2f)) (q (w 0x18c428b82ab1d22 0x23f41888313150e 0x38ec2318e8b1d23 0x38ee10c85991936) (w 0x3a6615687bd1b51 0x36a473bc2611ced 0x38ec47e82190622 0x15440a28a789d43))) (q (q (w 0x29fc3de8ca702fa 0xc44189863103c2 0x129458e4ea391fa 0x40440386f11d4b) (w 0x329a753cc390206 0xc4415682b103b2 0x2ee47538ea991fa 0x16947518e3f111a)) (q (w 0x38ec750846308f6 0x2f9c0af810f0432 0x3a86611838f15aa 0x1c34135826114fd) (w 0x136c27083f30b9a 0x20dc41d8e051072 0x36fa753c83d1be6 0xc4447e8a7f18ee)))) (q (q (q (w 0x365416e4c778626 0x30ac47e8145097a 0x5f4318848308a6 0x31dc0ce826103c2) (w 0x326c2cf81030202 0x12f618883130b36 0x3a9c25e8df71d51 0x167c18887b30bc6)) (q (w 0x166c64d8e8b0b36 0x78473a44bd8432 0x8642cf83110c62 0x2b5461184bd08c6) (w 0x3a845f3810f02be 0x166c64d8e8b071e 0xe3c56a8c231d42 0x2b1437e438f8432))) (q (q (w 0x19c65b48670897b 0x135a56acb290ed1 0x149c3038c671c4e 0xab40628b7497cf) (w 0x9f457d82db05b2 0x19c47214b758ece 0x19c61c7877b0b26 0x30ac64d84130c01)) (q (w 0x192c4c584a50e7e 0x178c3bd87770c6a 0x18bc29887750ad2 0x11ec3b587790c62) (w 0x1dcc338846308da 0x2dd43bd82190b32 0x1dda300c9bf071e 0x3a0a338cb751266))))) (q (q (q (q (w 0x1834338498b9ca6 0x2dd43bb86010ee2 0x18061c7877b1a46 0x148c15381c10d6d) (w 0x18a43b58e9908aa 0x1314748860f08c6 0x13ac3b4863919d6 0x167c3b98c9b0f66)) (q (w 0xc443b78d230b32 0x1dd418981550eee 0x43c3008b750d7e 0x2d62338c38f0432) (w 0x196c4e986fd0426 0x135c26d84a507e6 0x1dd418981550622 0x2b5235bcb750d7e))) (q (q (w 0x96c1308e7b0b36 0xc4435b8ac50dfa 0x1afc3ba831302aa 0x864087860116ea) (w 0x102462446b7871e 0x178c31c85cb1866 0x1dcc49f85a503c2 0x1de475186310c5e)) (q (w 0x118c236847b0ed6 0x19c43b8860d0d6e 0xc445ba87770d7e 0x18041c7810f0432) (w 0x28bc72e82da871f 0x285a300c27d115a 0x1c52338c03108aa 0x84c13446b79c3a)))) (q (q (q (w 0x21bc562871a95ab 0x3a4c562871896b3 0x1ce2611cb590c0a 0x149c4c64a319462) (w 0xce01981ca931b 0x27fa619c45f0562 0x121c5a64c498ad2 0x31de2c98e68969b)) (q (w 0x20b404783e716a1 0x1be25a8c60f10da 0xc440bc822f13c2 0x1cd42c987370626) (w 0x27861c7873d0b32 0x12bc26b8d270c95 0x1cdc2b489e10e3e 0x166439a86370b26))) (q (q (w 0x23d24f0c38f0e7a 0xab473686f71512 0x9f45988e29120e 0x262c7288b4a9513) (w 0x1cec4f08a891317 0x287a4f0c38f0432 0x241c64d8e650026 0x9f41568599132e)) (q (w 0x20ea544cb310382 0x36ec5a888411c1e 0x397c2cf8b4d147e 0x14825a5c5991aea) (w 0xac463e8b5908c6 0x265c60a80ff0532 0x35d42c98b4b0ce6 0x27845448d230b32))))))) (q (q (q (q (q (q (w 0x17a43784a898432 0xc5c08e8631154e 0x32744ac82ad03ba 0x9f45988afb055e) (w 0x7764f08a890432 0x77474282191315 0x7764df8a891a46 0x166413e8aa715b9)) (q (w 0x18dc30d82191462 0x262e39e85990e6a 0x326c4838aa718a9 0x38e439b49e184fa) (w 0x278439c85e512d2 0x18dc4c5871f095e 0x348c10c85990e6a 0xe3c39e81dd0c36))) (q (q (w 0x3274499873892d3 0x181c69182190622 0x25a439e838f0e66 0x176a4b4c1dd071e) (w 0x9f45988c9b0a3a 0x118c611498b8b32 0xa64158852118fa 0x182460a88511c3e)) (q (w 0x186c4c58a3f0c0a 0x262e2cf85930432 0x387c15885211485 0x262c724846308d6) (w 0x28fc69185930b3e 0x14862cc81dd12d2 0x35d458e8b9b1989 0x387c2358da89317)))) (q (q (q (w 0xc5c2cd859102f6 0xabc64e82ad154e 0x77430d821904fa 0xabe4b48a3f0a42) (w 0x24ce5d489330f5d 0x19c6d7896319d1 0x84c57e8ba7064a 0x7cc53c8c7d045e)) (q (w 0x24cc0d283130622 0x9cc4ac8a3f0b36 0x1484734821914fe 0x25a415781dd0c36) (w 0x39a46918e071a46 0x77430d8521055e 0x348c74386729267 0x186c29082af1cd2))) (q (q (w 0x3324158496383ba 0x387c2358e4e93c3 0x77430d859b13c2 0x25a449982af147e) (w 0x348c739493392c6 0x169415781dd0c36 0x258c29082191266 0xabe31a87ae83bb)) (q (w 0x117a290c6351081 0x26fc0ee49338066 0x2c6c4838ccc83bb 0x2cc44568c9d0a3a) (w 0x147618888fd04fa 0x9a456a820b1d2d 0x5f4188851d0d7e 0x183c26246bf8626))))) (q (q (q (q (w 0x1cd43968e3b0c72 0x55469185990b3e 0x1cdc39c81dd0626 0x26dc3184963871e) (w 0x1cea4b4c31302aa 0x258c3998969131a 0x98c598873707e6 0x1be435f81d903c2)) (q (w 0x774188838f0432 0x2b544e58e148d7f 0xc4410c85930b3e 0x258e0ee831302aa) (w 0x1ba24b4c8fd1b89 0x3ec26c801b07e6 0x278665c8c12936f 0xac40e589ed001e))) (q (q (w 0x2bf42d2813d136e 0x9ec16e84a5092e 0x241c105865b1782 0x25a46d8826915aa) (w 0x23f410c851d12c6 0x1afc18981550622 0x2f44555451d83ba 0x15642cd82dd1396)) (q (w 0x18c45e08ceb0ab6 0x55475482ab023a 0x7840ce819f0626 0x98c35f81d91662) (w 0x14760ee83110a3a 0x874047859b0e59 0x315416c8c9b03ce 0x5ec12d82610f7a)))) (q (q (q (w 0xc44189822f0a3a 0x23f41c78d230432 0x2d343b841dd83ba 0x1dac302860d0ef2) (w 0x18d46918b030ce6 0x1c845ba87770ef6 0x25a228ec1dd071e 0x1afe188859304c6)) (q (w 0x2d34262860f0ed5 0x1dcc67587690c72 0x1ddc69185990b3e 0x1afc3ba83111b62) (w 0x1c845ba8a590a3a 0x13160ee8219071e 0x19cc57e86390ee5 0x82c32d82dd092e))) (q (q (w 0x36c43bb8a6315aa 0x18c408e8ea892c7 0x3fc75449b78626 0x6740f089b71b42) (w 0x13143b8860d12c6 0xc4451f8b990d7e 0x2dd43bb8a590a3a 0x348c1c781dd0e42)) (q (w 0xe846d741dd8432 0xfcc3a9438f864a 0x30fc41c44c58df6 0x2174309883a8a3b) (w 0x258e10c85a48d7f 0x131626d8a5f0989 0x131438e8a1910e1 0x1c745628870898b)))))) (q (q (q (q (q (w 0x16241dd8d2e9433 0x21441745898b16 0x78c026458b8e36 0x78e10a8c94809b) (w 0x21f2060c2970181 0x13dc28942158432 0x13de30b8d3e852f 0x3932289c29b13b5)) (q (w 0x13245d5487d84c2 0x276e58585fc8993 0x3442518c0c71889 0x18244af4a438c2e) (w 0x2a2613982da92bf 0x2aea555c2f31a31 0x19ec4ff46778cee 0x221e17a888693ff))) (q (q (w 0x394a2bcc25f0af1 0x19ec4c64abb9616 0x262e008898a931b 0x257245cc4ef1171) (w 0xbe44d7495d8c16 0x2b760b08d70935f 0x22ba581c1611a3d 0x27345b248af85f2)) (q (w 0x2d2e33e86249637 0x3622266c4cd0ce5 0xbe415244c38986 0x2d463038626969b) (w 0x2a625acc49705b9 0x540394a9992aa 0x2d963418d9a80e7 0x7a1c9c4f30725)))) (q (q (q (w 0xbec521401f830e 0x290e3418da689e7 0x1332286c6130a19 0x47403944cd85fa) (w 0x2d9617a8b6480e7 0x2d7a5bac3e90991 0xcdc1014bab80c6 0x10d419d8b128407)) (q (w 0x1ba2589cbe10846 0x1c8c00d86f117b6 0x2f6e1078ccc8037 0x7ea1c7c38f093d) (w 0x12544f44c238416 0x31562cd882c987f 0x1c525eacbd50ee1 0x176263ec71d0c6e))) (q (q (w 0x19d463d4c95864e 0x329c16c4c9d8c4e 0x33a61f584c89993 0x1cd218fc31f1005) (w 0x1c92688c83908e2 0x34660ee8311049e 0x1c6a68fc27b0321 0x349e41f84c38986)) (q (w 0x32844288cb71089 0x329c424826b194e 0x19cc09c82db1943 0x9246ba8c1502fa) (w 0x9542624cb784aa 0x147a262ca3f0622 0x1c342b4852707e6 0x210441d8839106e))))) (q (q (q (q (w 0xc4412a84c508d6 0x34640aa8cb70e4a 0x13160ee87250622 0x39145628177186d) (w 0x20fc437871b1a4e 0x5541888255098a 0x1c942d081dd0e4a 0x774392859d03ba)) (q (w 0x147e11282d8898b 0x32763138c9d1911 0xb5a65bc59b104d 0x165c71142d78272) (w 0x131618981dd098a 0x39e268cc46b1541 0x32d45984c9d993a 0x1c943808cb58bb6))) (q (q (w 0x11ac4204d2784fa 0x13140ee8d269a7f 0x165c5538a7e9a4f 0x1314693859104fa) (w 0x1f0a262cd270b26 0x1f243e587c11892 0x1f0e11781dd0f8a 0x35e285802101ad)) (q (w 0x21c2553cd751c11 0x349e4368c498c6a 0x1c926b8c63510ed 0x8f43894d8983ba) (w 0xccc54d4d9590ba 0x88c16b4a9b8646 0x9540be8ca10556 0x36241888c43049e)))) (q (q (q (w 0x39a46ba86730626 0xb5c13e8cb485af 0xb5e6c4859d0dee 0x21123e1c7c30621) (w 0x2ea46fc8ca71382 0x310c0dd8c8d18e6 0xac40d582730f86 0xa6413e8e6901fe)) (q (w 0x362214cc4c505ae 0x20ba14cc2990b3a 0xfcc37c42d78b46 0x16846c444c588f6) (w 0x106c24d42998532 0x165c0ee8e228f87 0x326c74542998532 0x1eec4ad8a5c9383))) (q (q (w 0x166c3dc8ea901c2 0x77402989c11772 0x1f060ee87c10532 0x39dc0be8a550035) (w 0x3aa407f81030202 0x1f044e08bb911fa 0x6e18983110532 0x166c37b860103f5)) (q (w 0x22b42b082db00ca 0x6e14c801b04fa 0xa6400d8a7112d1 0x33ac11289528037) (w 0xa6400d859d0622 0x22b411482aa8ac3 0x6c2cb856104fa 0x158656c8a7e8037)))))))) (q (q (q (q (q (q (q (w 0x18063c9846b1919 0x1f06437846b1075 0x27024a9c24f062d 0xa6600d82990b32) (w 0xb6c032890703f5 0x166414c827d115a 0x164c00d85a10036 0x9ec459401b8036)) (q (w 0xcbc1938a9a8533 0x22344fc87389167 0x327423d888b1a02 0x10f45b1495b9cd2) (w 0x194413f81010bba 0x404486427f883e 0x24361f384c88ca3 0x2e924b4c01b1269))) (q (q (w 0x1ba439189c1859e 0x41c15849f98f0a 0xb3c3914a5d94b6 0x1d8a54dcc9d0f0a) (w 0x26f256cce2f1c62 0xaa40648ad91456 0x6c52d8a5d04f6 0x262c6c34a5d9872)) (q (w 0x227e61c8a19113e 0x2d4058806f02fd 0x286602f8baa9317 0x1fe20edc1db0395) (w 0xac264ec7fd15de 0xf7450c898b03b6 0x227c4fc8c67020e 0x30e449a805314ba)))) (q (q (q (w 0x227e00d8ad90036 0x227c50cc27b1811 0x1fcc64e87f6913f 0x1ccc577873894bb) (w 0x297416787370e7a 0x52417b8a5c9813 0x328661c8c9d8036 0x30e445b8b151535)) (q (w 0x32d409e8a9a996b 0x381a54dcc39116e 0x4ec45b82e103ee 0x6c6508a9b04f6) (w 0x8a4520489f913e 0x1c045eb85db1662 0x176a114c9d504fa 0x9f452b86f71512))) (q (q (w 0x227c7318e4094af 0xe8c1d085a4913f 0x1fe423d8aee9513 0x1ca43f987f70ffa) (w 0x2a6e00d814905ee 0xb724adcc0912b5 0x34f46ba4bd783f2 0x1ca431a8a389813)) (q (w 0x11ec680888d0e72 0x2a6c734801b12b6 0x295e09e8a5692b7 0x9fc49a805313f2) (w 0x6c4ad8ad90452 0x34843fb4229913e 0x13841a08c2c84ff 0x1fd407f845f0a4e))))) (q (q (q (q (w 0xbdc3f687f30ff2 0x24d413f859d0292 0x6c64e846308d6 0x2bbc46c427f8452) (w 0x28e244fc6d70daa 0x297444f8c091cd2 0x8a44ac801b04fe 0x4d4544849e913f)) (q (w 0x297c26b8753094a 0x2a260b2877492b7 0x227c374887112b6 0x6c52e822912b2) (w 0x227c2ce8aa6913f 0x2b8c156489f84fe 0x17944adc0ff08ba 0x28e43fe87f90fda))) (q (q (w 0x243a2f2c46b08c6 0x256469e88d301fe 0x39a42f24a5d9aea 0x256c3e045e58036) (w 0x29742f28cb110da 0x118c13f8e690452 0x36ba13fc89f08d6 0x9fc4ac8a5713aa)) (q (w 0x129456542298452 0x17960fa890484ff 0x6c2f28a190f09 0x2bda2f2c9691a42) (w 0xfdc1ed489f80d2 0x128c24f845711de 0x3a943fa43f78742 0x19cc3f58639100e)))) (q (q (q (w 0xfde04983f692b7 0x181c3f487f112b6 0x18ec5f38ac50e0e 0x41c09e87ef0fce) (w 0x256e394847b0f0a 0x1fcc4ad827b1889 0x76c049898a92b7 0x27cc3f583dd14b6)) (q (w 0x181c4648b2918ce 0x11ec3f98ac50e0e 0x28644ad87850e52 0x263438348c995b2) (w 0x227e44f82dc92b7 0x1e124b4c9590f0a 0x25a64b4813d0276 0x371a4adc95b00a5))) (q (q (w 0x2c924c6c2dd03e2 0x26340218b4f02ea 0x1e1409e895b0826 0x1fb44ac80ff08ba) (w 0x1fc44b4846308d6 0x7c4376495b8fe6 0x9cc13e819114aa 0x25a616e82db04f6)) (q (w 0x1fa43b1815b0e8e 0x1d1c098840c93ab 0x2754206c76302b6 0x8a400d88c912b6) (w 0xb3c37c48c98bca 0xfda4adcba5158a 0x2dc439683f7802a 0x256c5d282cf0e62)))))) (q (q (q (q (q (w 0x1cd24adc011020e 0x2b2c31c84a5163a 0x2e9416787391472 0x14c4ad8e411cd2) (w 0x256e46482290bca 0x6c4ad896513f1 0x27e24adc5e500a6 0x6c4ad813d0276)) (q (w 0x187a4adc5e500a6 0xfda262c23b098a 0x13145b88e3f0e62 0x131609e847b1872) (w 0x187e1a988dd067d 0x1cac39084131d02 0xd0422e847b0e62 0x4f42318c3908be))) (q (q (w 0x30e414c8723098a 0x14c114895b08f6 0x6c56c88c90bca 0x28e463c8da4898b) (w 0x17945af83a30742 0x2b6c45b80111192 0xb72395c4c501fe 0x8ec15881ab1a26)) (q (w 0x1794464872b00a6 0xb6c13d818e8e57 0x256e4e6873185ba 0x259609e872b8e56) (w 0x2d9426b842f0d85 0x226c1f683f11542 0x60c18c86c70dde 0x4ec09c86d50d72)))) (q (q (q (w 0x14c464872b12ca 0xe8441041838bca 0x3fc56d8b5f16e2 0x36cc42843198022) (w 0x11e0238b248d73 0x19cc35c898d11de 0x2ab424f84130976 0x5403481f916be)) (q (w 0xe8c702472b8022 0x6024b2c01116be 0x2bf24eacdcf1afa 0x263427c86b90746) (w 0x1174209894313aa 0xb845c08a3912ca 0xc647208e690e56 0x8a42f280530036))) (q (q (w 0x11ac23184c51192 0x3fc6ad43198306 0x259600c87308e57 0x131418c872b121e) (w 0x243a18cc18308d6 0xc6409e872b0276 0x60e262818308d6 0x8a439f876712d1)) (q (w 0x23240c1816502da 0xc6609a873e8453 0xc6439f81310d8d 0x60c0b681650452) (w 0x12945aa41839192 0x1cdc16e8069093e 0x60c00d87f7111a 0x219431c8bac8453))))) (q (q (q (q (w 0x2b6c4368b5f0746 0x6d218cc01101fe 0xe84432882b011e 0x1e8441d8b5f0746) (w 0x21b4008884b1026 0x191c52a8864836b 0x4a420983411286 0xab4231845d08be)) (q (w 0xac40d581db113e 0x39044368775036a 0x179402982290632 0x1ba2029c18310ba) (w 0x14e0c1805312ca 0x4f40dac13b0dd1 0x2a240c1805303b7 0x14e00d81830fee))) (q (q (w 0x60e06a81750249 0x14a114c40b0ec5 0x10542ee4319962a 0xc6609e83188817) (w 0x10560fb827b05c1 0x36ba262c59d0de5 0x18e43fc46479166 0xc644ad488d8fea)) (q (w 0x22ce45086d4913f 0x22843f988b71719 0x3345ec801b0bca 0x14c2f288b3018a) (w 0x28a2066c89f0632 0xc9c204818d1a76 0x13122f2c193145e 0x11ac2f286d70c72)))) (q (q (q (w 0x33409d864711a6 0x14e0298319113e 0x8a40b681650e7d 0x1fac0b28768819b) (w 0xc6625d849c8453 0x13163f981650ee1 0x4c444fc1650d8d 0x227c3c2440d881a)) (q (w 0x103609b840c913f 0x39a2450c2f51471 0x21bc3e488a115b6 0x2286029801b0ff6) (w 0x19cc459c2f70ef1 0x2326029801b0ff6 0x7d44648a0f1cd1 0xa6445b48a19142))) (q (q (w 0x228437888b30ce6 0x2286029801b0ff6 0x235a146c28d0611 0xe8c43448b387ce) (w 0x2b6c4398b5f0c72 0x206c39848c98022 0x14c45088c9121f 0x18e42cd88689193)) (q (w 0x25961d089df10e6 0x21a420d863910e5 0x20bc6b18b1d093a 0x2284464890f12ca) (w 0x1bc2450c05310de 0x2284029813b027a 0x23260b287789143 0x6c02987fb1142))))))) (q (q (q (q (q (q (w 0x257a450c59100a7 0x445af490f859e 0x2c54398496580d2 0x1cc44b282dc92d3) (w 0x24d43394731939a 0x14c2cb801b1cd2 0x275614a865892cb 0x27e61bc837d0251)) (q (w 0x259252bcbcb0fd5 0x3a1c029496595b6 0x18e439c4a5d92ca 0x117407f8a9b8e6a) (w 0x118c235847b1c0a 0x12742c8888d04fe 0x9fe4b280530036 0x2a9e42f863910b5))) (q (q (w 0x2b8e24f8b2112b5 0x118c23d80471535 0x23bc5af898d1456 0x273435c895b0f4e) (w 0x297425984bb12ca 0x164413f8ae30926 0x1d1a023cadb00a6 0x234a13fc7fd095e)) (q (w 0x348457c46478c8e 0x164436b87850de6 0x11c00d813b027a 0xd9a4adc0531cd2) (w 0x32c63a496593f2 0x11ac2f286729457 0x6c09e89350c8e 0x179645b895b008e)))) (q (q (q (w 0x28ac2f2841b145d 0x165c023895b0dee 0x1be2023c8a100a6 0x3320b9c17302e2) (w 0xe7458d45e5881a 0x191e00a84850902 0x191c5a78be50a29 0x1cc407f82ad04e6)) (q (w 0x1452323c7f10a2b 0x227c32381650ede 0x3340aa8ad90ade 0x2b6228ac01b008e) (w 0x6c023851512b2 0x6c066840d15b6 0x5ac3834047808e 0x1fc2206cde10e8e))) (q (q (w 0x29aa28ac76f02ca 0x4046854647871a 0x1dd44e087208ce7 0x7cc2bf8afc9143) (w 0x102e2f9840a8aff 0x19624acc59b0ded 0x4f45af495b938a 0xe7424d4a5d8022)) (q (w 0xc9c191845895c7 0xcec1da8a6495df 0x2be61bd836494cb 0x28d24dec41d1379) (w 0x13846164ae395c6 0x2c961d08a5c963b 0x236a289c5131aa5 0x97466648db8ada))))) (q (q (q (q (w 0x2d562198a349653 0x1f25afccc11081 0x2bc05a8b658422 0x2e365b7830c96e3) (w 0x264a5d6c49707b5 0x20ea4c9c87915de 0x2d7e3a6883916be 0x30264268815067d)) (q (w 0x1f72616cce312b9 0x26143e64c458c16 0xb4014845e98eb 0x1f3430a87f2993b) (w 0x32c60b287f49943 0x1dca26cc3d309b1 0x55c3b14cb59962 0x1c7a0abc7470e52))) (q (q (w 0xf4c53e471f82ba 0x135e1e984d694fb 0x36aa622cc4510d1 0x5944034ceb87a6) (w 0x344e30a8d089a03 0x28ca5e2c3d31789 0x8f44d74a3387a6 0x209c30a87d29a77)) (q (w 0x216c30a87dc9aa7 0x361e0af88069ab7 0x1f7a603cc070ee9 0xc5a6c4c85d0c2a) (w 0x18543824a019402 0x1c7e0ac871e9b37 0x22d26d0c6150fc9 0x3e40934da786b2)))) (q (q (q (w 0xf9c3ba4da981aa 0x40c59e4dab8ed2 0x1a0434287f6967b 0x36ee33e882e9b67) (w 0x36fe2c1825d0b75 0x1c7c39081670e7d 0x35dc418415782ae 0x1d640ac87fc82cf)) (q (w 0x2de617a8b788e3f 0x1c126bbc04d0b75 0x1f326e2c7130366 0x348c49c87f31312) (w 0x373e45f82da9b8f 0x3786037807703f5 0x2b6c0328131031d 0x26bc3e64e07915a))) (q (q (w 0x20c2704c9390fe6 0x7d40c74e0f8cf2 0x21740d987de9c2b 0x387e12289369c3b) (w 0x1d8267fc3d319fd 0x6cc4bb4e2382ca 0x25de3b9885b0e6a 0x2ca2713c7b30621)) (q (w 0xffc0584b2984c6 0x38be127810a9c53 0x38c656d80651159 0x38e6305861110e5) (w 0x38e43f086050fc5 0x136e1e984da9c77 0x1352458c3d31161 0xf4c22844d587a6)))))) (q (q (q (q (q (w 0x11361e9844c88a3 0xf3a1e6c3d30799 0xf4c1e843cf87a6 0x2b2e1e98aca87a3) (w 0x19d2562c3d31589 0xf4c568467587a6 0x2f61e980bc95a3 0x2db2599c3d31665)) (q (w 0xf4c6334b6d87a6 0x28e61e98a3898cf 0x7725f3c3d317cd 0xf4c52841dd87a6) (w 0x297e1e98a5e94a3 0x6a18fc3d3063d 0xf4c25e401b87a6 0x11e1e98046897b))) (q (q (w 0x2dca029c3d300a5 0xf4c57b4b7387a6 0xf4e1e98b8295ef 0x19e44368b0b10e9) (w 0x21442944b838d02 0xca464a45299032 0x17b42c0833f192b 0x1d82471c8e31426)) (q (w 0x2d32289ccfd0a26 0x165c5134a138366 0x38fe1a4845099fb 0x20dc3b88d810fb5) (w 0x39161c683cc9c87 0xaac6658a31020d 0x2aec4aa8ca7055a 0x341441b4e499376)))) (q (q (q (w 0x1c32726c76b0faa 0x199410e4d339a66 0x394604184c89c9f 0x16c42d782091171) (w 0xa6c2cf8cfa9ca7 0x3974459882c9cbb 0x55414d86610d76 0x152c2cc88669cbf)) (q (w 0x1fe2731c21d0b5e 0x3996117823b062e 0x198435d81651ba1 0x1f1c7328e5d105a) (w 0x33ec2c9886d0b42 0x374618987f90536 0x399671c88cd1a49 0xa7611d829d1749))) (q (q (w 0x1fe40bd8cc70e31 0x1aec7328525053a 0x21b43e38dd102aa 0x33ec33085930b42) (w 0x331e72e882d0536 0x13626e8c6610b61 0x168467d4e65894a 0xa7472d4e6d8536)) (q (w 0x3974416829b19f6 0x396e663873902ba 0x396c739c5a1144d 0xa6c67d866f0d76) (w 0x11d423c86c49cb7 0xa6c2c98cfa9ceb 0x5e46e68e5e9cef 0x397e0478e729b9b))))) (q (q (q (q (w 0x374631885251ba1 0xf9c71c8315045e 0x39744168e7710da 0x21b443a8dcd0ff2) (w 0x1c6472d87f91cee 0x29342a5887a9b9b 0x88411b82330a5a 0x84739866f1a3a)) (q (w 0x1b8437386c906a2 0x11d423c86c30d36 0xf3440384db0752 0xf9c72f815f079e) (w 0x205c4278dcd0c76 0x182c30a866f0cc2 0x39744168cfb0c2e 0x39dc4368cc70e72))) (q (q (w 0x2c9a010c29b0d76 0x20b4330802108c6 0x21b466387391cba 0x8614d86bb1cee) (w 0x39b43e3823d1cc5 0x8404183eb079a 0x19bc3308e7710da 0x1aec72e882d19f6)) (q (w 0x8f473940218536 0x1a6e5bc8e7286a3 0x14b42d5854b0729 0xf3c1e883e507c2) (w 0x1a840dc80010696 0x1a4434786cd0dc6 0x744144821d0402 0x23c68e88d1126e)))) (q (q (q (w 0xa2447b40018476 0xc2c186820903a2 0x6e611d85ab043e 0x196a1a5c2cb0d21) (w 0xeec609439594ca 0x2a1c50b852287c3 0x168473443e58a6a 0x1b261da833e8d43)) (q (w 0x19840ee823b0ff1 0x18c2366c0210fc2 0xd446e843898712 0x365c43683f30cde) (w 0x20b21a8cdf30e32 0x1b9e6f9866f1cbe 0x1d5243dc4471cd5 0x5940ad87f9147e))) (q (q (w 0xa241f68e5291ef 0x6e45d281d30006 0x16843e386cd129a 0x21b43d2884f0d36) (w 0x29643fc88f71b2e 0xe330866f0042 0xd44001887b0dcd 0x1824309877708c6)) (q (w 0x37cc232846d08d2 0xe6b58c41088e 0xfb426c83af0b5d 0x11f4368832d0373) (w 0xc40b884f021e 0x19840ee87f902ca 0x186c3bb80210fc2 0xd460818af083a7))))))))) (q (q (q (q (q (q (q (q (w 0xebe1588a970c61 0x265234dc17f0159 0xb1c16581950412 0x6e45d28b790d86) (w 0x1fe43d28817109e 0x843f0866103ba 0x59423181d30e72 0x1f8433081dd0ff2)) (q (w 0x20b20e9c7770042 0x11ec1f387391546 0x74c734887316e6 0xc41e84630cde) (w 0x19840ee87f902ca 0x74e3bb80210fc2 0x594337861d10e5 0x1f8433081dd0ff2))) (q (q (w 0xcb230ec7770042 0x14dc36884371afe 0x233423e862f08ba 0x186c231810f01fe) (w 0x18bc29b8ae488fb 0x21441d386d18c62 0xf3a43dc45d1032 0x7f45d448f7811e)) (q (w 0x18bc34888750bf2 0xc2c16382cb05ca 0x19843d2884f061a 0x21ec36289958cde) (w 0x19840ee87f902ca 0x1ce42318c1f0eee 0x74c436861d08fa 0x843f08003107a)))) (q (q (q (w 0x214440c884f102e 0x2ea412f898a90f7 0x29cc2fd83f90126 0x1b141d386d1067e) (w 0x213c40c8851132a 0x7743fc8165102e 0x1f8460f87770cc2 0x18bc6cb87390042)) (q (w 0x35ca1fcc6310a6e 0x2c0c08880a3132a 0x1341fc87190102 0x40c08086d70c62) (w 0x7743fc816510f6 0x118c60f87770cc2 0x21b430e847d0e72 0x1f84001883d03a6))) (q (q (w 0x206442788170042 0x19bc67e804d90a2 0xfe616582e483a7 0x11f61f385a31059) (w 0xb2c0dc8b090b5d 0x59449b88d1058e 0x289c23e85b08bf7 0x1494337866103ba)) (q (w 0x843f087f90c62 0x18762d08df288fb 0x19bc33081dd1ce5 0x21ee01087e10ff2) (w 0x289c18888b113d5 0x1f8433087f903ba 0x121c39c866f0042 0x21ee231887b1be6))))) (q (q (q (q (w 0x1fe4188822f08f9 0x77451386a110f6 0x843f086610ff2 0x165c436447d8cde) (w 0x1fe40ee8a2708fa 0x843f0866f0cc2 0xea411f81d288fb 0x136c26c834508ea)) (q (w 0x3fc39c8a51079e 0x19843d28817109e 0x217c23e80210fc2 0x40436b41d39be6) (w 0x28c08884da847f 0x1c6473882451c3e 0x198403f80910132 0x11fc116409188fa))) (q (q (w 0x1b5c04881f5027a 0x4043bb873915b2 0x11f417f80ff0206 0x843f085a11be6) (w 0x2632048c59710da 0x6ec4288099827a 0x1f8404880a38562 0x2a2c5ec41118042)) (q (w 0x37cc0e18111031a 0x24415888190b42 0x8fa048c0210fc2 0xf9c44e41118206) (w 0x11d423c85fa847f 0x205c42783e7047e 0x24411786610f4a 0x1ce4416847d0eee)))) (q (q (q (w 0x1f842d1861d01fe 0xa140e9423f8042 0x1c647388ba90106 0x21b412c824d04a6) (w 0x168c41685a1047e 0x11f43bb81650122 0x843f080a30123 0x28c14c818c8147)) (q (w 0xac449e81c31be6 0x843f088190122 0x28e1f383ce8123 0x24da0e9c9c30a7d) (w 0x198407f877715b2 0x11f417f80210fc2 0x21b40398d96847f 0x8bc11c86cd0e32))) (q (q (w 0x2443e3847d10a2 0x41a039cc151be6 0x1dda12cc0090022 0x17ee23e847f82ca) (w 0x18437380730439 0x37cc3bb818f0b3e 0x206407f80f701f6 0x1f1c01087e10cde)) (q (w 0x21b2039c1e70122 0x164c41680018002 0x253c6f986090b3e 0x19843d2884f107a) (w 0x1f1c23e80210cde 0x35dc058461d8122 0x23dc2a983dd0ace 0x217c43385070a0a)))))) (q (q (q (q (q (w 0x1c6443685930b22 0x87411782390d9a 0x199c337808f0442 0x79c04887c708fa) (w 0x44402d80610206 0x1f842fd80730c3a 0x199c2a940738042 0x15a41fb88748a0f)) (q (w 0x1c6410d85050a0e 0x219c43686cd110a 0x167c2cd859510be 0x4440328073105a) (w 0x1f8433788510c3a 0x79c04887c70042 0x20b2039c7770bf6 0x86e26d83e70b3e))) (q (q (w 0x164c6f945058cc2 0x17ec001821a8a0f 0x37cc283886d0cc2 0x11d4026421b907a) (w 0x13604887c708f2 0x154a30ec66109b5 0x19840f4856d09fe 0x34c08944ff8cce)) (q (w 0x26e43618037806e 0xb1c16581950d26 0xfc41f684ff061a 0x213c366804d0c3a) (w 0x19bc33087a5102e 0x27c2fd80e108fa 0x219c04580ff0e72 0x843f0821b0b36)))) (q (q (q (w 0x2443e3808f105a 0x165443640d38eee 0x20b442f80d30227 0x1ddc04887c7011e) (w 0x1f1c047882d0b3e 0x1a72069c7770122 0x11ec23c84ff88ea 0xf3426d84d90752)) (q (w 0x11ec27f45538cc2 0x4541478b7c89ff 0xb3c4f1823f051f 0x1f1c23e87a50c32) (w 0xf8c1ef84ff0122 0x34c33780e10aa6 0x13f42cf882d0bf6 0x111c3f080ff0e72))) (q (q (w 0x213c40b80210436 0xc642298d968adb 0x45409b82cf10e6 0x12a421888750eaa) (w 0x135c2b686c31a6a 0xf8c1ef886d09fe 0x167c416855307ce 0x198440b884f09fa)) (q (w 0x1ce4088844708fa 0x843f0821b01fe 0x10c62fd80e101a6 0xe7463c86d110d9) (w 0xfdc24f8453105a 0x1d5443a81370632 0x206442884a9094e 0x843f0821b0222))))) (q (q (q (q (w 0x135c25284311cd2 0x234209bc5fb0cc2 0xb2c5be81951b32 0xa3c18443f7858e) (w 0x1e9442783f7047e 0x2443e3847d0cc2 0x1f8410d80ff0e72 0x17ec07080d30042)) (q (w 0x20b211fc66f0eee 0x1b0c1f183f10226 0x135c1d58137047e 0x198440b884f09b6) (w 0x34dc32741138bf6 0xe9c19f85f710ea 0x1a4436185370bc6 0xfdc18186310c5e))) (q (q (w 0x213c40c8851058e 0x199c33087a5102e 0x118c33785fb01a6 0x8c411a847508f2) (w 0x134366886d08fa 0x86c07f87390226 0x1f1c3bb80210fc2 0x4de2188e690122)) (q (w 0xf7c11fc5951059 0xea41e6823e851f 0x34c330828f09b2 0x134366886d0bf6) (w 0x86c07f87390226 0x2443e380210fc2 0x160c038821681a7 0xb9414288751752)))) (q (q (q (w 0xc240698e750d22 0x8c44368c1f026e 0x13411786cd046a 0x10c4734811308c6) (w 0x86c08880ff0e72 0x19843d28817109e 0x11f401087e10cde 0x1cc2fd80910f8e)) (q (w 0x136c2ca8e7080e3 0x1f8407f8739009a 0x198423e82390042 0x2443e380710e32) (w 0x7a039c5070bf6 0x213c56283f3009a 0x74456e8289110a 0x11f45818239129a))) (q (q (w 0x1c438c80810cc2 0x1ddc2fd80910f8e 0x1cc436401f8cde 0x167c695401f803e) (w 0x1a1c35880e305a2 0x205c427868f0d2a 0x2e5a026c0210f4a 0x843f0866f0402)) (q (w 0x1c600f80910f8e 0x7c01082b10fc1 0x2d0c244833e80e7 0x2c403b80791752) (w 0x21440e580250056 0x1cc6f980911032 0x164c2dd85370a72 0x16cc31640d3845e))))))) (q (q (q (q (q (q (w 0x34c2b3864d0bc6 0x34dc52f82e50eaa 0x199c3d28817109e 0x11f404887c7046a) (w 0x307a069c66109ae 0x24cc03940e39686 0x2442d986550c52 0x14e42c98df3003e)) (q (w 0x1a44172828c80e7 0x34c43a41119a6e 0x198426b84a500e6 0x16040718ba880e7) (w 0x321408888750b06 0x37cc03985bb0ace 0x8c426b8c770b26 0x2064428822f046a))) (q (q (w 0x19843d28817109e 0x843f086670cde 0x39c41ee801f08fa 0x20b41f180910f8e) (w 0x36dc17840738c3a 0xc2c144863b0d22 0x19bc23e8661061a 0x34e42788170f4a)) (q (w 0x2ea439c8dbd10e5 0x21440e682cb059a 0x34a071c47d1032 0xc3418580e31b32) (w 0x23c23e866f0cc2 0x160c2c080910f8e 0x83c2c98e5881a7 0xb940e68b810562)))) (q (q (q (w 0x2db469b87550616 0x213c42880d310ea 0x19bc33087a5102e 0x24423e80210fc2) (w 0x187441683e3003e 0xac6ac40d380e6 0x5d42c981cb194e 0xb2c39c82b1055a)) (q (w 0x2db41728755039a 0x1f843d2884f10a2 0xc2c00f80910042 0x11f43378661061a) (w 0x213c32d88751a6e 0xf7406984a5102e 0x187441683e31ce2 0x1ce33084d700e6))) (q (q (w 0x1ca069c65b10e9 0x30ca039c7770b2a 0x1f847348c1f003e 0xc41e80910042) (w 0x1ce2c9807308c6 0x7c22f834111ed 0x1f1c001883d08c6 0x20f2071c7770122)) (q (w 0x2dca001c00306ba 0x75c45c41118cde 0x1cc282886c8227 0x159c32480d2826f) (w 0xf9c07140d3894a 0x38e09b807310da 0x118c07180031059 0xeba001c01f026e))))) (q (q (q (q (w 0x118c071c45f06a6 0x1cc00f80210fc2 0x4de0018df31cd2 0x7c01080e30fc1) (w 0xc6f98e6900e6 0xfc401b86c48437 0x65402686930c3a 0x6ac038893b0d22)) (q (w 0xc2c16382cb0562 0x1e9440b884f061a 0x843f0866f0cc2 0x22c1d3801f08fa) (w 0x4dc39c88b1010e 0x1f1c039886d0d9a 0x214410d8b430122 0xc6f98e691032))) (q (q (w 0x1c3c10f40378eee 0x34c28085aa809b 0x19bc330821f0616 0x1cc43686cd08fa) (w 0xc42f80910f8e 0xdc330813709ae 0xdc24380e2806f 0x1cc00f80210fc2)) (q (w 0xde0018e691be6 0x18c41bd8a970561 0xc6f98e6908be 0x843f0801f00e6) (w 0x7e23184da8007 0xdc41683e70006 0x11fc330807310da 0x30a4057400388fa)))) (q (q (q (w 0xde0018d088043 0x8608c80db0041 0x4b2038c5250a19 0x52a039c14d1102) (w 0x296438c408781b2 0x1ddc0af81630e72 0x2bf2048c47f0ff2 0x24c55f40d38776)) (q (w 0x53409180b681c7 0x167c644411980f2 0xfc41f6882d0726 0xc40b84db07ce) (w 0xb82091c8730122 0x197c4cc41378ac6 0x8fe2ce8a268437 0x372146c2f51471))) (q (q (w 0x54421f82930242 0xb7416d805b02a6 0x126a06ec1350022 0x6cc46241218c8e) (w 0xa3e0478a6a82a7 0xf9c2d785670cb9 0xb4632f823b086e 0x151c4338b1915f9)) (q (w 0x13342b382fd071a 0xea61e685af0006 0xebe1f3868309b5 0x20644288b010245) (w 0x109419d83370c76 0x48e231843b0d06 0x21b44cd843319e9 0xcec21e843b0246)))))) (q (q (q (q (q (w 0xfde1758b788247 0x21ca212cd23134d 0x3322218c67d1706 0x384564443f90a2) (w 0x1fcc67487f688eb 0xc0223cc5a10b2e 0x16845e5430184f6 0x11fe2d1893488fb)) (q (w 0x122613d82d51625 0xaaa27fc13b1801 0x2cc40fa847f0912 0x140634f89350376) (w 0x110c23184711905 0x3ec116872903c2 0x1fb40dd866f0052 0x1a7c23f87eb08fa))) (q (q (w 0x11e2221c0e1126a 0x94423cc7070106 0x1e1409e8bab045a 0x2cc43b183010886) (w 0x11fc3f587ed0376 0xac449a869f0a02 0x167434f89350376 0x4f44b44443926a)) (q (w 0x11fe34f87e908fb 0x40c14c8785126a 0x110c49a81bb0562 0x2423f44438d3e) (w 0x105437b447f926a 0x71450f80c5145e 0x140657d8b310f0a 0x141614c81030f09)))) (q (q (q (w 0x1e12283c2b10d3d 0x11fc28381c312ae 0x13fa283c69f126a 0x11e220ac13b082a) (w 0x329c244822d0496 0x16743f687630fe2 0x10543c281c30052 0xaac49a869f078e)) (q (w 0x141420a87850386 0xf1c23f85070a02 0x2254221869f126a 0x9ec0c644159a46) (w 0x110e15882ad0386 0xf9223cc46d1671 0x82c4b643e58382 0x14062b9877888ff))) (q (q (w 0x2f0a282c0270161 0x16546d945078d0a 0x6840d285068aa7 0x1a143f4456d834e) (w 0x17ee32b8a148b67 0x1fd230cc6850fe5 0x1a143fc461d8d0a 0x154c34287ea8c8f)) (q (w 0x19360348a5c8c93 0x194c596464f83f6 0x19345e6465d8bda 0x285432e862c8c9b) (w 0x36cc2c889270aa6 0x2cdc23a82b08cbb 0x19840ce81d90c9e 0x36e41a485970b22))))) (q (q (q (q (w 0x19246d985930c32 0x11d423f850688eb 0x178c2f6864709c2 0x198432f8c1b0bf6) (w 0x18644938463142a 0x36cc2c8861d0b26 0x120c32e85bb0cba 0x249c19a8337070a)) (q (w 0x15b460944759b66 0x28546d985810b66 0x249c50a85f7067e 0x11fe23a85b30ada) (w 0x160419f843b16a9 0x285423a847f0bf6 0x16442d9856d0aa6 0x164451a443b9b66))) (q (q (w 0x154c61483fb0866 0x16cc21d88811b66 0x178c57044758ada 0x126c32a861d0812) (w 0xfd4330865f0b22 0x238c32384010776 0x28546d985530406 0x11d42c98619124e)) (q (w 0x15b42d988811b66 0x31d2101c43b06fe 0x144437b43f596de 0x10ee57788048803) (w 0x11d65468a730c55 0x11fe2c085751469 0x2042283c4e705b5 0x4cc2dd45118b22)))) (q (q (q (w 0x17ee29b86308267 0x15b425b84b3067e 0x80c6d989270b66 0x2c1c1e84203942a) (w 0x18721e8c0f508a2 0x164c30c84e10b22 0x36cc330865f0b96 0x16ce32c8a148adb)) (q (w 0x196c23f84090ad9 0x16cc2f185ed0c8e 0x80c4938db30aa6 0x18e46844203942a) (w 0x15b63098d088aa7 0x34222d9cd210829 0x226451346198406 0xa445408cd28c3b))) (q (q (w 0x9ac53f4647983e 0x164441484e10b9a 0x17b474f882d0b2e 0x307c41386470bc6) (w 0x19242c88da48c93 0x16542c986470bda 0x1f4c1798d088c8f 0x164c3238d530fd6)) (q (w 0x3692323c2030b2a 0x191c2c886499206 0x2cfc66946478b2a 0x20944008b051836) (w 0x159232ec64915fe 0x19740f9855116b2 0x194c317465d8c92 0x17dc5a48cd28d0b)))))))) (q (q (q (q (q (q (w 0x2004342865913a6 0x1a162be8aff104a 0x19720aec15d1579 0x2fc2324c6490d0a) (w 0x1fac101823b140a 0x1ee232ec52509d2 0x13a4491865d0e02 0x1926323882b0c92)) (q (w 0x369449185ed16ad 0x166432ec8251002 0xafc27946498c92 0x1a1e6f787ea8d0b) (w 0x80c349c5b31a11 0x1a7e33a88408d3b 0x1a8646982c31895 0x26fc3f681650ed5))) (q (q (w 0x1b3602f89448d63 0x234a373c4a51595 0x2d1c4a34707928a 0x20ec6ab80b68e1f) (w 0x1fa625284d6816f 0x4b406a810d0255 0x4aa3f8c1750086 0x10c0ba87f10052)) (q (w 0x355c08c870e8fe3 0xf741f384a51076 0x20d440284db09ae 0x67c0ba8c0b0d62) (w 0x4e451f87ed0406 0x36c246411988c6 0x5d40f28385024a 0x8ec41d8e550086)))) (q (q (q (w 0x1eec4108119045e 0x25404b80290056 0xae51f87ed0086 0x1ac426b84a51715) (w 0x201402b819701aa 0x118c51f820302ea 0x5d46e587f10056 0x118c51f87ed0086)) (q (w 0x53202bc76b0fe2 0x38c252819701aa 0x2ac08c882109ae 0xac02b822f014e) (w 0x1ac440287f108c6 0x28fc101804302ea 0x1e4387402b8272 0x201426d83dd015e))) (q (q (w 0x5d460586b1106a 0x28fc3f682030086 0x23aa02bc22f0056 0x1fb43588ba50c62) (w 0x7843dd80570157 0x2d202bca3f04a2 0x5d402b81199b5a 0x1dac51f87ed0086)) (q (w 0x355c08c40578056 0x67c0ba80571076 0x1dac51f87ed0086 0x5d409640578056) (w 0x46602b84630086 0x2b40f28079140d 0x78405587ba829b 0x434017814d04a2))))) (q (q (q (q (w 0x2014614883b0256 0x10c51f8175106a 0x36c02b84630056 0xe2a055c11901aa) (w 0x4ac0cb833f0062 0x2bc0f0806f00f2 0x36c06a80ab016a 0xac02b84630232)) (q (w 0x10c0ba8835100a 0x15e6758c5a8057 0x2ae4548d4d1075 0x11405781199852) (w 0x7c403583b3067e 0x36c06a84a511a6 0x201403b814b02a2 0x5d409c86b1106a))) (q (q (w 0x52c03786a0832f 0x5d409c879301b2 0x15a0cbc1970056 0x1e4c62f883f0cfa) (w 0x53c0a583c100ee 0x4e401586b1100a 0x15e0cb803b02ea 0x2bc01084a50155)) (q (w 0x3643c9807702a2 0x20d4402805701b6 0x5d409c802b0d62 0x462010c1970076) (w 0x1dc0a880af094a 0x201406d80d90f26 0x15e0ba86b1106a 0x2d1c41f867d19d5)))) (q (q (q (w 0x53c0a581270782 0x65c01d802100ae 0xac3588835100a 0x9c2010c1750272) (w 0xbc4355863b0d3e 0xa8c10281cf0d1e 0x23ac18683090542 0x80c3f6883f1176)) (q (w 0x1e4c18a828518be 0xf0403b80a7014a 0x2e406a814f0296 0x38401482c3021a) (w 0x1ac43c88833100a 0x5d4605813f0faa 0x49202bc0210056 0x840ba814b014a))) (q (q (w 0xf9c05b405780ae 0x25c41084d907ba 0x80c38386b10076 0x1dc0a884a51cc2) (w 0x15c06a80d90f26 0x5d401580210272 0x20e430b87dc8043 0x15a45f888408057)) (q (w 0xfcc26c40578ace 0x20ec02b8a76812f 0x208445d86610b26 0x37c43ea8d250b3e) (w 0x31e202bcdf11a8a 0x1c3418b817b189e 0x8ec11e88210fda 0x289c2c9883b0b3e)))))) (q (q (q (q (q (w 0x8bc33786610d62 0x37c445d853500ae 0x37c2052cdf10b42 0x2d7442040a78b42) (w 0x208440384a5095e 0x1c34730874d0b3e 0x1ac411d823d0fda 0x1f5469288bb1be2)) (q (w 0x19bc0538a2700ae 0x2946f887931aa2 0x9e40d187a280af 0x29c02b8b9109ee) (w 0x15e3ea88bb1a4a 0xa32052c6371a11 0x18dc6a540a78c6e 0x2de5f780570157))) (q (q (w 0x2dc42085ed1c4d 0x2de2cc85a71072 0x4664818b47091d 0xefc2f68835100a) (w 0x29c4208b5d17e2 0x2dc3f685991072 0x29e2d080570f76 0x2fba05bc0571a11)) (q (w 0x8bc18841978b42 0xb640f3821d0587 0x1cbc16289b104d6 0x1eec41f80570faa) (w 0x153c3a443c18ed6 0x8f40478d09110a 0x16bc2a4842489ef 0x1c322a7c23d1a12)))) (q (q (q (w 0x23c1e0817b09ee 0x15c3b5859f1042 0x1eec41c883f0cf6 0x65e0cb80a70b42) (w 0xc4a1e0c3f30a9d 0x2e943dd4197832e 0x23ac3f686b10b42 0x29e2cc80a7032e)) (q (w 0xc320cbc23b02b9 0x13de11d86810d62 0x166c337ce051a11 0xb9c5bc469f8b7a) (w 0x1a8634089b9032a 0x9ac42089591239 0x1a8407582a507ee 0xaec15a869f107a))) (q (q (w 0x843a684f711d6 0x20cc3f681970e5e 0x15c35888030f22 0x1f540d984fd17de) (w 0x23c4108d330d02 0x34c2010c7bb0ed6 0x166c41c86f70c6e 0xa94135826f107a)) (q (w 0xa9227bc0eb1a12 0x26e4357869f04e2 0xb1415b883f09ee 0x6cc27e88030f22) (w 0x5ec397808f1042 0x5ec28982a30626 0x1dac69980210626 0x6cc5f780570d02))))) (q (q (q (w 0x26ba010c7bb0faa 0x1eec3ea87ed0476 0x13dc1618e4c89ef 0x8601087bb09fa) (w 0x15c34085990cdd 0x8441b80a717de 0xcec19b8b008043 0x1ac46b144f78966)) (q (w 0x1a8606782828d3f 0x159c2f18797107d 0x1ac42318c788d57 0x1c1e2ce80208d5f) (w 0x1abe01086af1a9d 0x1c361f986dd012d 0x1c3e41c8639016d 0x1cbe3ea82fb0ed5))) (w 0x387c6810e1e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12153940251219779049769475894823297833298774532425232161177631),(1,16241320050),(3,15089733908562725388294),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,136352395354240),(15,119305602203680),(16,963870387493281878),(21,1053959972763656298),(25,1035937327380496551),(27,1089941486756053054),(28,131955422773392),(30,62870636635062723996123271),(35,9150620989088540393593),(38,6752183905009883537422),(40,90068884550283068271067174),(41,9150666050926625734784),(43,117659958960214),(56,8596646656944328073263),(57,37887237383846363645360515631344091272),(61,16912924735),(67,6678442016945235763340),(72,16241279009),(75,576522880884670481),(76,125356607864971),(81,62127709143054),(82,576529479699882046),(83,8966158068996723581014),(85,563014832191529022),(91,7896026189056801685566),(94,102158585702496302587871302),(96,134700644655253),(102,12886179873),(104,64383048328715367900954771),(105,8929282592500579123370),(107,160630559239963965466895492805472524238919),(110,120960842965131),(113,62871780292669494613074056),(120,117570471175457090184601610),(132,117659959230615),(133,1026919683100868776),(136,36574396877382818128584736),(137,297137347494716231541116469282),(139,16174817343),(140,5132066197616877877689982276698306),(144,8117513191789357686798),(145,9335142491718163513409),(153,626472924403049029917168238768),(155,129206240821402),(163,121508115734677),(164,516126),(166,2542573546809656607102101497795490148166779016),(169,36574359983907315428810799),(171,105563586494497),(174,4722659247085215539225),(179,9298086840439994327101),(185,83572547919905),(193,5792966772361025167496),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,14905419600110310195234),(203,38689795484593007452479513),(204,873793445264703622),(205,873797843311214726),(212,1026921332435419304),(218,1080949131982192752),(219,10847144907794660253702),(220,576522879878168608),(228,1035927981531660455),(229,1035923583082487942),(233,8855486620552029077654),(237,131951798304880),(238,106115154051119),(241,130302598029450),(245,2170465435547780508135207559380998),(246,1342130966025822218),(253,1053937981860438154),(257,1572993),(259,168800160858396484364908356664655144878146),(266,1080969473349263407),(269,76472675212027010042495032),(276,113262583201825),(287,15771090990),(288,819754099772031030),(300,117657945956491),(312,1378164161628233746),(314,1121529913046130869),(319,1135012669683376192),(321,1089971177462849682),(326,549504033309073455),(327,355825057190502431),(328,139104932790453),(331,133606300901530),(332,14429905043),(334,294663884419202946561789394975),(343,9297969755651815989363),(345,968374537145409671),(348,123617129618052973334986786),(353,1581105),(360,5131994387724243159062601049579567),(363,136351186878542),(370,123617277192009961460531234),(374,100067303014454),(375,9150404784419448447030),(376,307039355139001662269479469084),(384,100616723685523),(391,8412584592956965781649),(396,139102315061402),(399,117655663566870),(406,14794739153262386675778),(417,2535581006945081608010490848862222),(421,1012665177679264893948108488729),(422,1261611),(423,12027736546106405347334),(424,972895730905047175),(430,1040450275608486038),(433,12282314899),(434,1035941177416278150),(435,1035945575462789254),(439,16309108883),(442,59817693991661355475900838904668479560),(443,133605092892873),(452,136903694819465),(455,8117499738170718306438),(457,174245177351918909838624457204208132227138),(458,1139543761397399757),(466,1053955576194228362),(468,40211743303207456632460107328354770958),(471,508955141706620960),(480,316948317538182061841331773457),(484,148112384208340102012529485600803426861523084094229770030329487432),(485,62871706699349633019265160),(486,43985767317518),(487,43985767284750),(488,544729283807335244198890954766),(489,62128312803345),(491,8523422700980447428758),(496,9335079436924797649090),(498,616563963369094326633557729414),(506,1116998272919207993),(507,38690238422629056153649181),(508,1012672734756945604285812719641),(512,15705383139),(513,139104395952301),(514,4464621031976145002543),(517,1139544310817661106),(518,105563586428961),(519,819738705199775883),(520,1522279351851835410),(522,12885426239),(529,1089988771796639890),(530,508932599234945041),(534,7545373322689643506665528953864244),(536,133053860028530),(541,14497112150),(543,8929048384976641654898),(545,873798944769097866),(546,9298239962829606625341),(549,1026919682966642856),(550,531473140380483606),(551,130305953980587),(552,531472590289027094),(570,616567892931419408538531381442),(572,508954591950536729),(574,873798944769007750),(575,9335137999114122969294),(576,8412692696941886718105),(580,599233709070705814546150678666),(583,1121530462466654360),(600,307039356319737415769300418588),(606,648580474654162974),(609,614090800347964314057974669344),(610,126456722931745),(611,873796744135131270),(612,463918595744325646),(613,316948316615754797159429693465),(614,4722915986900672438303),(615,9335079437474217869466),(617,554004882748276816),(618,50583441113120),(619,70374918914080),(620,70374918848544),(621,70374650413088),(622,9187577560622870315190),(625,194621209395299),(627,1103514961828012178),(628,16242229475),(629,16242262243),(630,125903880405126),(633,391843957598109727),(635,1139547610224959682),(639,1053955572636999818),(640,1139543208419590174),(642,62871485216815312027091079),(643,1103514961827807378),(646,3837386685927263756335),(647,891353100413998297987756130342),(648,16174833770),(649,117659959230487),(650,15369502753),(654,1053959970750283865),(655,11946827951),(656,1135024762096869462),(660,626472924439983059257595068530),(661,13282160193960348811304),(662,13282196222757367775272),(663,1139547611231772903),(670,1117024664621465768),(671,1080992019110232232),(672,1117024664621220008),(674,139104530219189),(679,2596440617272787531677230591893521),(680,139103993299117),(681,576525631207858238),(688,1035928531555983534),(694,576527829425643582),(695,12886081569),(697,1139547611097038878),(700,1085496714423672977),(703,1090000316198895789),(708,76171182140358783877128334),(709,9150512881256066572303),(710,1080994218401956012),(711,1135039063399170220),(724,134156727894231),(729,1572927),(735,37178822911735627877507110),(743,11745337483),(747,9187573052623585460403),(749,9298276039463032750258),(754,105563519238177),(756,133606434857099),(757,9335174029561348661420),(765,136905372664009),(766,1139547061408899245),(767,1117027414004367540),(768,9150548929847785488473),(769,1135043461982617780),(780,105561304514622),(782,105565331505198),(783,626466576583175281590834577562),(800,53199119357155448965939336),(803,9335174030109896605774),(804,76473745542064784752468046),(806,9335151512662723707051),(807,8929278091647650201771),(808,118761685704851),(814,626472924144790106536156291150),(817,8486470663288824971398),(820,133605831139506),(822,133605831139509),(823,73148646126752258060894270),(824,119310837670039),(825,8966144558747664728211),(826,68727597850686),(827,68727060889677),(834,4464503914743111925791),(835,9150512907648506642489),(836,6272424443905829027862),(837,282280554021248159845097685010),(838,14942159955973048975366),(839,14315123789751604543522),(840,15089887040847405711394),(841,105561707200630),(842,14499591230488700059682),(843,14647165183078376472610),(844,14794739135668052885538),(845,475422173577717847109814812808),(846,12885901430),(847,995413172977057871),(848,1089987120515678387),(850,3186987),(853,5030644243961614629067333692825661),(855,8006850798374351675478),(856,14362001441),(857,3350841),(858,62871559003796005113151628),(859,8892384591953949179920),(860,133056612311163),(861,133053121749022),(862,3187043),(863,1080990368768385136),(864,3187015),(865,14942313105852063088706),(866,15052993570294320398402),(867,80273610948638),(868,8744783628215225221314),(869,134705946468527),(870,1171595),(872,75264524628593670587252930),(873,1040449725516685447),(874,1035908187906162790),(875,1089951383434608754),(878,9334629024177985290288),(882,3800308532600855978026),(883,121501940981792),(884,1080944184179867760),(886,76473708765688922161709228),(887,702641815480746012),(888,1116972981198831736),(889,1053922586415644778),(890,544971292731129894),(891,15705358563),(895,2920874979824687686025321394798608),(896,1859759),(897,819750799357239312),(899,1058463572390977622),(902,9334629024174964998161),(903,8634040096879604015190),(904,810742502202146832),(911,9298023790048297885727),(913,684627416971264024),(914,1135039060446134318),(917,6752197464743073595478),(919,117659958689855),(920,1089988769850015878),(928,136355885244595),(932,62127709175822),(942,544965794837291033),(958,783706608773414958),(960,819735405792378934),(962,864771402066083904),(963,576509136116899857),(964,396364600662482975),(965,544997684231471129),(967,927821796849270862),(969,963869287847886934),(970,47833453879321),(973,126455515504777),(975,47834259185689),(977,128654807253164),(979,1728659),(981,11409793163),(983,1135006073687965820),(985,1139544862251368625),(990,8412584592956965920913),(992,1117024663345430617),(993,133605428486346),(1012,121504625524768),(1027,62128581632032),(1028,133605831188693),(1084,133605160050886),(1086,869293696008462448),(1087,62127709175878),(1088,1026942225639678146),(1089,139104463011997),(1090,2287612463763440263185),(1091,4722659247634904252433),(1092,4353895526037841174575),(1093,1117019161626460249),(1094,1089999765570019392),(1095,783720353071489158),(1096,38690090871222505986072631),(1097,1117012018828288152),(1099,4464634545523806371905),(1101,576509136184016927),(1103,864771402066083873),(1104,72541157532047450380173342),(1105,133605092352135),(1106,129207381934287),(1107,1026940026280878283),(1108,8412670175645416308881),(1109,2515288693821595256373964144181282),(1110,16308953258),(1111,4464621008333423632416),(1112,62128312754193),(1113,4722875440210374819871),(1114,8412683683694915035271),(1115,136354878636151),(1117,136353804632183),(1118,136354878374007),(1119,1094481374092542086),(1120,4169256928722152669222),(1121,118211527385238),(1123,544997684231585830),(1124,136347495440417),(1125,139104596893867),(1126,136904768675993),(1127,1139547611231568050),(1130,132504104542368),(1131,576511335207272479),(1132,1134987379708313724),(1133,153825742750172195953045889649568328777762),(1134,139102114128026),(1135,14161633450),(1136,1802435),(1138,1117005969500332110),(1139,963875885588340800),(1140,117659958960158),(1141,9150548936445525671993),(1142,1135024766056366199),(1143,1139536064882999490),(1144,1117010367546597430),(1145,136905573982361),(1146,1121529912374952103),(1147,360331405596942367),(1148,4722929496602458988573),(1149,14315123807345938333762),(1150,2072805),(1151,136347428249630),(1152,136351656632350),(1153,139104933011672),(1154,1392779),(1155,12953469101),(1156,16309330098),(1157,106664910274706),(1158,508963388580814862),(1159,4722911482202070458393),(1160,14430003350),(1161,7600923311624432263215),(1162,1117025761380720704),(1163,1116998272918937664),(1164,1089988770453708864),(1165,16174817455),(1166,1139547611231699122),(1167,576511335677427744),(1168,9298280537558256320614),(1169,1139547611231748312),(1170,16644055070),(1172,136351656714294),(1173,132504104575136),(1174,12215238719),(1175,120960373612683),(1176,1135007723424800798),(1177,69521204589650608743833750),(1178,12886327359),(1180,927847080649941007),(1181,1115127104774152607910333941118177508008804358),(1183,1089999759597133854),(1184,968391031765778567),(1185,116560246309013),(1186,10335936651),(1188,136354877939814),(1189,15369650290),(1190,216198623187427342),(1192,16644964481),(1193,106114617516192),(1194,2040037),(1196,15436898511),(1197,9335142493367498858642),(1198,4464503913093844484121),(1199,4722911482202070384665),(1200,88521089155216),(1201,1080992568866095151),(1202,69521130730605173787492486),(1203,66528238559257),(1204,873798944769130630),(1205,8412683687543608770754),(1207,770149624295243790),(1208,4464503914743112024095),(1209,2089335797133173826439968242941962),(1210,10335526995),(1211,4746653345616097208503063611367471),(1212,797171222059466766),(1213,9150639008432972570679),(1214,576522881958543377),(1215,563012083009683516),(1216,35665710034614558912618518),(1217,1135028616293875868),(1218,1116998270905163831),(1219,38690090871222504912248857),(1220,3800308532600788828174),(1222,1026921331629965451),(1223,7342335622723857211439),(1224,9298280528218313646259),(1225,73450766964290252902662348),(1227,1876088),(1230,11031603344631304355874),(1231,864757652734271518),(1232,4169256924873861890073),(1233,1116999922856960055),(1234,9335142502161444135058),(1236,9335079437474352136386),(1237,14430060691),(1238,1117027414004408500),(1239,463901001410535438),(1240,4353683833214512390169),(1241,9335174031211019157681),(1242,139096073543773),(1243,76473745614115231361237145),(1244,122406174417886809864421391),(1245,16174817453),(1246,14765711507),(1247,1581089),(1248,4464621008332886638617),(1249,128107534688406),(1250,1103514963975757970),(1251,1080977172481056822),(1252,6604465837232668205094),(1253,131955220938833),(1254,1597594),(1255,9039481123398356762680),(1256,129206710821018),(1257,139104932823221),(1258,139102986346675),(1259,968385533603700886),(1260,9039481123398356893752),(1261,1139543762806513837),(1262,972895730905194646),(1263,133605092835482),(1264,9335174027361922982082),(1266,4464643554372999766072),(1267,118211594215559),(1268,8412710711340798935190),(1270,936862535503896711),(1271,118211594494102),(1272,1103501219409182857),(1273,7084297404314104045593),(1274,968389382498336903),(1275,14094540954),(1276,905332936777318548),(1277,4243233079294842822703),(1278,16711876713),(1279,544997684567400496),(1280,1121515067424448672),(1281,7674777890846848172167),(1284,133602945056918),(1285,4722911480553876881456),(1286,4169243409676329164814),(1287,133602945089690),(1288,4722875449006467973137),(1289,4353895502396998934550),(1292,1499283),(1293,133605160050838),(1294,139103993176218),(1295,116009685147786),(1296,508942495175229454),(1297,553993337540182041),(1298,6715398548333900587023),(1299,11677450286),(1300,553991138517336086),(1301,133605830647955),(1302,1040456870530482326),(1303,133605831098551),(1304,1237139),(1305,68727664984126),(1306,1053963273178300620),(1307,1135041812513890484),(1309,139102986543258),(1310,15705333967),(1311,12953297049),(1312,16443154602),(1313,508966136822898735),(1314,15772016797),(1315,531472589483401241),(1316,1040449725517127830),(1317,134156727894199),(1319,508950193568473105),(1321,127005875159175),(1322,15771869323),(1323,8486466157489234174016),(1324,12953264273),(1325,1035925232752582790),(1326,133055269912715),(1327,576529477686001693),(1328,100616656568455),(1329,98967590600734),(1330,1090001416717254861),(1331,1135044011537268916),(1332,133055269994707),(1333,355825057190371342),(1334,1099011915446345906),(1335,118761685926023),(1336,16174817449),(1337,70428415467721786926940354),(1338,13356163207),(1339,576522881958797360),(1340,15772000410),(1341,76473745663674070997852354),(1342,119305602301984),(1343,1035928531555958952),(1344,139104597450925),(1345,15906521293),(1346,531473140380483654),(1347,136904701575337),(1348,131948912058401),(1349,14161469587),(1351,139104530301141),(1352,76473745663681218561597640),(1353,139102986543277),(1354,76473745663678469782438082),(1355,1080992019110232231),(1356,76171514204273412018692263),(1357,1089999762885664792),(1358,129207381934285),(1359,9298276039463033053394),(1360,544999334170386520),(1362,1089992070465708237),(1363,1089999768120156262),(1364,360331405596811281),(1365,4722659249834464370713),(1366,14094516363),(1367,508963388580814922),(1368,9298280542513910939817),(1369,139104932790485),(1370,1458333),(1371,1040450275608510671),(1372,118209782268039),(1373,1121529364297031849),(1374,4722659247085215547417),(1375,62870046285209169762017416),(1376,48383880863775),(1377,100616656593031),(1378,62128312811537),(1379,4353683833214512390166),(1380,531473140380385302),(1382,576509136184401952),(1383,62129655578704),(1384,576527828351696951),(1385,9335106464569875644590),(1386,8855504605810728960144),(1387,16980533461),(1388,12886147105),(1389,16308953242),(1391,1121529913046376658),(1393,1053963273178300555),(1395,16980287642),(1396,35667112104275346087731225),(1397,2271889873848535090615370251567138),(1398,136905506832565),(1399,14497276099),(1401,69521204589672051770982594),(1402,6457018031068129869854),(1403,909811795714834464),(1404,1049465170840576134),(1405,16308953223),(1406,1090000867967975594),(1407,16980467917),(1408,76473745596115677668245698),(1410,76473745632148872733720770),(1411,14764630091),(1413,139104932995265),(1414,139104395952333),(1415,14942785992609566883906),(1416,132504104468625),(1417,73148646126795141430788234),(1418,11745312907),(1419,1139544311555875029),(1421,1026931779137937562),(1422,517972787999858758),(1423,1974335),(1424,13624361099),(1425,111608014168134),(1426,133055269953675),(1427,4722875438011351556121),(1428,8892357570357997478059),(1429,139102986543307),(1430,73148646153821141134328012),(1431,1040450275608289415),(1432,16308953254),(1433,68724845707293),(1434,1026942224498704541),(1435,133053122248874),(1436,62128313196576),(1437,1090001417723625652),(1438,972895730502393991),(1440,16712106073),(1441,9187505488733838868674),(1442,918845935957803149),(1443,9187505488733100589209),(1445,545000433883217976),(1446,4353679326865904680982),(1447,7969754636150751019153),(1448,4722911475606074622008),(1449,139104060334235),(1452,14832722090),(1453,8966135533403448066102),(1454,139104933011676),(1455,623994323983048618884050108481),(1456,69521204585161304847884436),(1457,9150553451042148909206),(1458,918831641232777354),(1459,9335169523761758757043),(1460,12953297041),(1461,563012083009585200),(1462,68725382848541),(1464,515044717463179285298995609736),(1466,463918595676708878),(1467,576508586428203033),(1468,4722875425365692899360),(1469,107295856132375647535620130),(1470,122105197422654854925770786),(1471,133605831155925),(1472,1392797),(1474,16308936874),(1475,106114483224721),(1476,16308715667),(1478,614073271218727776875710906400),(1479,7637771781922016583734),(1480,136905506963637),(1481,1392787),(1482,134698295025689),(1484,10470162465),(1485,1089992620221554834),(1486,4501523527323087593514),(1487,1049465171377447046),(1488,1035947225669755014),(1489,36876591452328371157786674),(1490,508942495779250208),(1491,113259361722383),(1492,1089970077414260850),(1494,8154397743114857177230),(1495,396364601467789343),(1496,16980475997),(1497,16979435613),(1498,8412584591307564245127),(1499,564559297937638673671957897362),(1500,1139547061408850093),(1501,819754099772031039),(1502,12953444521),(1503,990907380434223279),(1504,1139547061408858292),(1506,576511335140163601),(1507,1654931),(1508,127006478549056),(1510,1139544861848199306),(1511,1139539362880774282),(1512,1139547059328016539),(1513,72542633271594239006277657),(1514,1035941169831927838),(1515,15771844747),(1517,1067478468093370536),(1518,73450730012249808406995078),(1519,106114617442449),(1520,1053957775351300234),(1521,11745312911),(1522,11611095179),(1523,21270163250965454835942612282177503264),(1524,139104597450929),(1525,1974499),(1526,1080963977804906559),(1527,963870387493060671),(1528,139104933011692),(1529,463918595676954641),(1530,8486470663288825241750),(1531,7600878270131204579382),(1532,8486321992267675230262),(1533,6715263404610951700495),(1534,1139544862251368620),(1535,9335151511559252312235),(1537,531472589483352086),(1538,131953610063935),(1539,1080992561818869790),(1540,1080980472493310064),(1541,12215124031),(1542,7969961829223346929810),(1543,788223404620783751),(1544,968374535332282392),(1545,1139540463399272642),(1547,65289410570967669760229521),(1548,1139532212565377168),(1549,139104932954293),(1550,139104597450987),(1551,136905372663977),(1552,9298262528113656627335),(1553,1053939631262097546),(1554,35737819283481),(1555,1040455772025438313),(1556,8892357580805304238225),(1557,14765670557),(1558,38219483505841431106098332397589618713),(1559,127549322223646),(1560,16913465473),(1562,15368659031),(1563,136349643120727),(1564,136353804386393),(1565,963883580156223566),(1566,12953444519),(1567,8412710711340395880598),(1568,1089954680358510679),(1569,12953444525),(1570,1117021362663121002),(1571,4722875449006535221265),(1572,1135039055748030576),(1574,4353895520541424082966),(1576,133605092581515),(1577,963875885588070463),(1578,133056678477902),(1579,62129386946608),(1580,7121262966551994310710),(1582,927841582420713487),(1584,1080994218401956011),(1585,292760367212609550),(1586,4353895520541424107599),(1587,66526359715872),(1588,1134992876326101023),(1589,100067303096374),(1590,100067302817846),(1591,9298194954321929101383),(1592,12282093703),(1593,1053941280395296874),(1597,9298276032309361516649),(1598,1135035758622498832),(1599,626470506329580442430898634808),(1600,136905574195431),(1603,11745468563),(1604,9150675058121249792105),(1605,9150639029324163661929),(1606,1116991675178483832),(1607,9150688575523980214422),(1608,819740354534367366),(1609,995384038738034832),(1610,16376553667),(1611,11409678475),(1612,783706608773414975),(1613,128655142854830),(1614,118761685377159),(1615,4722929494952654995504),(1616,1035933479626268736),(1617,124806650757288),(1618,1458219),(1619,1026921332368310440),(1620,8412526040113757872262),(1621,68915524014589344719626374),(1622,1135041812513841332),(1623,8929151952371149840465),(1624,1053947873034772511),(1625,106114617532583),(1626,128655746220065),(1627,129208052138062),(1628,16711819465),(1629,133605160050823),(1630,14765605021),(1631,1089971177462759487),(1632,4612194984015327404061),(1633,70727916394618887042883616),(1634,15772303499),(1637,1026921331898507399),(1638,1026919682631098536),(1639,1139547060938662061),(1640,563012083009577008),(1641,927840490828922958),(1642,1392691),(1643,1139544862452629659),(1644,1080994218402005164),(1645,12953444523),(1646,1139516820812062783),(1647,1139544862250885292),(1648,12953428122),(1649,8486430115490425069607),(1650,139104932831445),(1651,4908922549539825965447585699610654),(1652,4169428079254035374094),(1654,67626139844640),(1655,216198623187427345),(1656,139104933011688),(1657,4353895519991131004953),(1659,125356406571176),(1660,8634004066435935133834),(1661,133056343490679),(1662,16173744174),(1663,67078330433598),(1664,508957340729876511),(1665,1035926881885814886),(1666,3800277003555106447374),(1667,9150620988537844391975),(1668,70376932425790),(1669,1094500068206264470),(1670,133606300901577),(1671,126456051982451),(1672,8634040080387332194393),(1673,576527829425438775),(1674,3800421135787424604191),(1675,299617156619161784526542594073),(1676,544999334170386519),(1677,1026921331898368135),(1678,355810761995763743),(1679,873798945037435014),(1681,516143),(1683,1135040163111460976),(1684,16711983320),(1686,124806113878154),(1687,8744693534779314937998),(1690,14942425704639981224002),(1691,15053106169082238533698),(1692,100616455266439),(1693,4169428061659701846030),(1694,1925259),(1695,1135024762164027481),(1696,16309256339),(1697,117659489140822),(1699,106114684526745),(1700,136905506881717),(1705,1035941176207663182),(1706,1089998668676251814),(1709,1053968768856678506),(1710,76473598089713781719760982),(1711,136904701452441),(1712,9150621006130567921726),(1713,121503618818080),(1714,76473487377727443424665746),(1715,626472924550668027300486545622),(1716,9150404801458388541468),(1718,806210858115325990),(1719,139104865337501),(1720,1135043453794582643),(1722,138554707361915),(1724,8855491055973680406560),(1725,3800470679781707800623),(1726,7969754632302258978961),(1728,391843957598208031),(1729,950327147246575638),(1730,1116971878398484496),(1731,508957340729597977),(1732,1080990366620901488),(1733,1135007169910759478),(1734,1135041811104325811),(1735,126456051982423),(1736,8855256858896579870752),(1737,8855364996965287247904),(1738,8855473062466562695215),(1739,136905372786904),(1741,819734305005428752),(1742,8892357563211104788625),(1743,76473708765687265444692080),(1744,1135007169977966695),(1745,801674821754019854),(1746,1089999766509543502),(1747,8412683683695116361863),(1748,65289927079803932852248712),(1749,131955220422686),(1751,873798942822842502),(1752,1080963428250927248),(1754,1053937981860298890),(1755,15052993575241854238749),(1757,136353267327054),(1759,9335137996364538454189),(1760,292764765326147615),(1761,35737886392351),(1762,8486322008206566809616),(1763,69520835551190734189486122),(1764,113260100632654),(1767,1094481372414820486),(1769,3800385093794521276447),(1770,1121528812796190873),(1771,614087779435331775747003375647),(1772,1117025762320244814),(1773,69517699032671230961770526),(1774,133056611442718),(1775,66800826302568819349110920),(1776,8633859946850014077069),(1777,69822624243699284918288522),(1778,6752197464743073595422),(1779,1135039063197180016),(1780,16308936858),(1781,126456924520550),(1782,9298240005716868702286),(1783,9150512902143969075257),(1784,126458199982199),(1785,133056343752823),(1786,4722659249833994739744),(1787,139101174341784),(1788,1080962878159519856),(1789,594245071879327059109264850984),(1790,1139547611231821993),(1791,75264229480686291741327529),(1792,76473745596113478644940969),(1793,136905507012789),(1794,1089999767046414422),(1795,1094481374361133190),(1796,69520835551190734189494319),(1797,8633945489401927565418),(1798,4464643547224429158422),(1799,138552290582606),(1800,1139544862251368629),(1801,8634103146178835480744),(1802,873794546454118534),(1803,16913399937),(1804,138548935098401),(1805,138554169581598),(1806,8855473083357954695207),(1807,38689795484593556201660433),(1808,1053968764628787306),(1809,100059920646177),(1810,113259361976353),(1811,1139544862251368641),(1812,4868288397835182769109429019312264),(1813,1139544312495554741),(1814,1139547611298709656),(1815,68915892971992665942253740),(1816,16308953227),(1817,1117024661198004336),(1818,1035927980054863896),(1819,10470228001),(1821,136355683680375),(1822,8855473044873370263623),(1823,4353895519991332724758),(1824,16308953238),(1825,8486466144289054720050),(1826,111605799575566),(1827,1135020366264770638),(1828,75264561580627512442413208),(1829,1135024764043100249),(1831,580990743364321294),(1832,3800421136337515831313),(1835,10201727009),(1842,121504625459232),(1843,132504104444049),(1844,136355684073591),(1847,70126220951343373172916375),(1848,1089984369185931345),(1849,15502655534),(1850,15052993573043099418649),(1854,1117012018358452376),(1855,1089999768120123498),(1857,75264524637588223578980520),(1859,138554707419259),(1860,76473561128672192196346006),(1862,8929305058264329347104),(1863,1117024656970113136),(1866,12953395345),(1869,1080990362393010288),(1870,1090003066655006832),(1871,1089997567486255182),(1874,15771721821),(1876,1139516820879147158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577227 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc441248d5d0f65 0x169c0558bbd1082 0x8441e80571072 0xc42055c70f0e5e) (w 0x2ef4666470f976a 0x1cbe0f78bfd052a 0x2d7a055c7070155 0x1d363a68841095e)) (q (w 0x2da2f5c1a30bd5 0x2de0558c530406 0x80c47586af1205 0x1aac32d46af8156) (w 0x208434f8b5d0cb2 0x20dc35783090b46 0x18dc7028841014e 0x80c01086b1016e))) (q (q (w 0x150c05587ed18a6 0x8438388388043 0x29e52086568043 0x18ca055c1d515d5) (w 0x846a140b7968e 0x1a7e5208c8083ab 0x1aae6408a371b2d 0x20ec02b85910cdd)) (q (w 0x19be0ea8bef0042 0x2104585867d107d 0x80c010883b0cf2 0x29c441d466f8cde) (w 0x20ea357c7930042 0x1772383c0211376 0x1e4616d8659092a 0x1abc3cbc2790bea)))) (q (q (q (w 0x23aa357c66f0e0e 0x19bc010883b1bfa 0x27243d147078d5e 0x1c1c62980570faa) (w 0x20dc2a281b30f26 0x1eec2c9859117d6 0x8441d87d503aa 0x17820eac6af0cde)) (q (w 0x2724383c2db092a 0x164c5f588370366 0x2fc432d87bb11d6 0x1f540ea85830b2e) (w 0x19bc010883b00ae 0x2920eac6af18a6 0x16442cb883917de 0x754420867900ae))) (q (q (w 0x1e8a010c0211076 0x15e13c81a30b22 0x29623284690d89 0x75620e841b0505) (w 0x1f94232c67914bd 0x1abe58587e48cdf 0x25a45c9813d0dd1 0x6d2362c1c3102a)) (q (w 0x20544b486c503ea 0x32cc1b141b58386 0x1b165db831086c7 0xac23ddc9510035) (w 0x2edc34e47d5836a 0x213440a805f045a 0x28ba3f8c2dd05b2 0x2cc40e28a1f0dee))))) (q (q (q (q (w 0x1ba20e2c1f503ee 0x1f5457d81c50602 0x7142a9886c838b 0x40c374430190ca) (w 0x16cc18048038202 0x20ec307859d0406 0x71443687d51006 0x1ba41b182aa838b)) (q (w 0xc063ea8815098e 0xbc1558bbd194d 0x1f544268c430602 0x18e45d141c5838a) (w 0x4474e87f08603 0x21b4432863903ea 0x2cc40e2859d0b42 0x6d60da82ab04e6))) (q (q (w 0x7163a881590fe9 0x16cc101830d0ec5 0x1fe4457887286c7 0x106c67d47d58fc2) (w 0x205e30680028fe3 0x135a419c0811a75 0x3d4228483588d6 0x20fe17d8148906f)) (q (w 0x5fa428c65f0b5d 0x1f405980b1008a 0x260243dc4bb11de 0xec41e5489581ca) (w 0x4ec3d38be08797 0x308c18848998022 0x309a45cc2dd113b 0xd0459b85ad038e)))) (q (q (q (w 0x87455481e70a96 0x13ac43386d7149e 0x152e3e3823d011e 0x4f416e81e71109) (w 0x1c64657823d0a96 0x361a2a5c82d0f8e 0x83c39c865b094a 0xa0c18987a302f6)) (q (w 0x152c21881dd166e 0x17ac3bb8d231132 0x1f1c2cc859f105a 0x152e585886d0b42) (w 0x7840e08e6f07c9 0x112c0048a2d150e 0x2ce21f2cc230416 0x12ec65e45ad88d6))) (q (q (w 0x23460208128918b 0x16ba469c175182d 0xcd46d348e38476 0x195c0ee84e691d7) (w 0x24de333821a924f 0xea632f808f0751 0xa0a49ec0fb0e55 0x249c0ee85751b62)) (q (w 0x251e15e89b08aeb 0x52a4a7c66b1b45 0x8ec4a7414b8262 0x199c32f8c7e929f) (w 0x17e42bd80b692af 0x19ac44a40b79836 0x197c44348958cce 0x260632f830c92db)))))) (q (q (q (q (q (w 0x2bf24c5c4631671 0x26560f1807d0736 0x260e24f89830945 0x1ef404dcc970135) (w 0x42c1888c430416 0x26664aa802904e6 0xc443de888f0135 0x26645de802912aa)) (q (w 0x1b5440b8d088137 0x540148968911f 0xe144c8499980be 0x9f4533853f066e) (w 0x18e4349499184e6 0x13f444746938406 0x167c2d0809c911f 0x16cc101888f1bd6))) (q (q (w 0x9ec0c8827d0136 0x166c2ce809c8137 0x1b5c04d86390de6 0x205204dc27b04fa) (w 0x19e4340881f1616 0x3264684409d83ba 0x6443be809d0406 0xb544e6409d84f6)) (q (w 0x38ba4cdc191111f 0x266c11686931886 0x9cc04e859d0de6 0x13b413e86d7054e) (w 0x201a04dc09b04f6 0x1ba43c781dd0bca 0x16742c8859b0efa 0x238425186f3094a)))) (q (q (q (w 0xc9c36b865f0c72 0x2c9c3c7409d864a 0x167c39184630dd2 0x37ac395843b0b26) (w 0x26c33088170c1e 0x9f436b86c7013a 0x3a0a04dc27b0322 0x1a043ba409d9576)) (q (w 0x1ddc2a987728877 0x13b62d982031be6 0x1ce441e8c4115d1 0x154e6f9885f0eee) (w 0x22e418987bd12c1 0xc3c56c46938622 0x28ca187c1551cae 0x363424747238c6a))) (q (q (w 0x1ddc000883c8e57 0x348c3d2884f105a 0x2464307874c8003 0x35d409c8d090006) (w 0x1d362cf85991626 0x32b421184330c5d 0x8544e585b0907b 0x349c2cd8995015a)) (q (w 0x7840bf8d091aea 0x1d346f98991033a 0x8c6388e1703ba 0x30ac53385251a46) (w 0x9cc41e849d05aa 0x40c395827d04f6 0x1862395c09b01f6 0x16447248df31aea))))) (q (q (q (q (w 0x40c13e872b0b26 0x186604d80fb1a46 0x381454d8cf31b49 0x1cae2768d09154e) (w 0x16447248df30406 0x1bfa3a6c5950b26 0xb2c1638dfb07a6 0x34bc0fe8215061a)) (q (w 0x109c1d5865b0b1a 0xf6c5118397094a 0x226c18d834707ba 0x22341018a470996) (w 0x2a9c7028a9b08da 0x220c0bf8df31a46 0x348c68482190b4a 0x19521a3c2031be6))) (q (q (w 0x127424f89c50ab2 0x20f62b184a28dff 0x1bfc672842305ba 0x22e624b8afc8dff) (w 0x19624b0c48f0ca6 0xb544b0865b1ace 0xe5458046ff8dfe 0x13ac291853311de)) (q (w 0x1dd4146876292c3 0x25846f983471bba 0x18643a686ff0d26 0x9ec13e8955061e) (w 0x3ec638800f054e 0x348c10c80310206 0x25d4226430f8136 0x8ec5b5434789ae)))) (q (q (q (w 0x1cf431a87388c33 0x258630780028e9b 0x9ec13e86ff0d25 0x168c244822c8d27) (w 0x9ec13e859d176e 0x1a4c39246ff84e6 0x9f472489550dfe 0x3ec638800f054e)) (q (w 0x1a4e187809b0206 0x168c2d08df30e55 0x80c08180fb04fa 0x1a4c2d98a270b3a) (w 0x342204dc09b061e 0xedc5a2430f92c2 0x2c410681fa8d27 0x34e1d880d28dff))) (q (q (w 0x1cae3ba823b0ec5 0x2d0c1a28b0f0329 0x179c20481af08b2 0x13b43b483650852) (w 0x17342e885090a16 0x289c2c8893f0b2a 0x205c0fe89bb0b2e 0x14dc29c87710216)) (q (w 0x1aac498877b0a4a 0x24139826b14ce 0x1d6c4aa809b002a 0x1ddc0a4876d0eca) (w 0x67404c434584fa 0x26c1a285730853 0x2554214434592aa 0x16ec13287128853))))))) (q (q (q (q (q (q (w 0x3a7c56083dd07d2 0x1fcc5a185810b2a 0x14e458588171be6 0x2412276cc1f08c6) (w 0x1c4a2e6c21d03ce 0x20438a87190602 0x16cc11782650b9a 0xfec2dd43019616)) (q (w 0x47c4f880490b02 0xc02024c1e5070e 0x1241298a2709da 0x14e460f862d0bc6) (w 0x9f413584290216 0x5400482a704e6 0x16cc1a289550136 0x1262c885931616))) (q (q (w 0x47e5a18b47020d 0x1d42db8585042d 0x54004827b023e 0x299c29c810b03e2) (w 0x9cc4aa827d0092 0x23e43a740758136 0x205c00187f310c6 0x35d404e82030d3a)) (q (w 0x1eac31785e30b22 0x14e408581f100ea 0x9cc02486ab14ce 0x26c4aa859704fa) (w 0x342417a84148093 0x2423e40758406 0x241204ec09b002a 0x9cc13e84eb07ca)))) (q (q (q (w 0x24d404d831112aa 0x94e2cc809d144e 0x94c2d28a5502f9 0x24d418883130f7a) (w 0x12404d809d144e 0x2b545d8425392aa 0x47431881e1100e 0xc440ad83130f7a)) (q (w 0x1d0c3e287b90ebe 0x9ec51f86c50e4a 0x12404d801504e6 0x289a129c25312aa) (w 0x27612985b3013a 0x168411681e11321 0x9cc13e8a671332 0x26c0fa8049054e))) (q (q (w 0x37625f80dc845b 0x18a42bd8d550b49 0x19c425b86590cb6 0x94e00a8009023e) (w 0x161c0858a870b49 0x27410c895504e6 0x318448243018092 0x27410c82530602)) (q (w 0xa9c04d804912aa 0x42a180c27d04f6 0xc042a8857b1bfe 0x17dc31880150cb6) (w 0x86413982530c5e 0x26c0248955013a 0xc0613e827b054e 0x23ba1a2c9050135))))) (q (q (q (q (w 0xd1416a898d0a76 0x9f412986310602 0x26c00a82a704f6 0x12404e821912aa) (w 0x86429a85a484a7 0x9cc5338049013a 0x241204ec27d04a6 0x9cc04e810b03e2)) (q (w 0x26c69e89550136 0x1fdc222830a813b 0x1ff2180c5ab04a7 0x20aa1a2c8710476) (w 0x23c3b843879226 0xb7409a80cc87cb 0x7842cf899087f7 0x12413e8a670622))) (q (q (w 0x262214c273013a 0x3740be409992aa 0x78431889b7023e 0x540048099033a) (w 0x1ef4189831112aa 0x26c13d84290622 0x2eb44c6409992aa 0x255465c853b06f6)) (q (w 0x18c44aa801511de 0x1ddc6ee8ce681bb 0x2409e838e86f7 0x26c04e80dd071f) (w 0x11541b340dd84f6 0x10a41f083da8853 0x37408f83350732 0x255400a80090b3e)))) (q (q (q (w 0x1b3413d809b013a 0x8ec64f409b8136 0x3a7473f87f310c6 0x80c6848203102e) (w 0x289c1398a670a4a 0x9f46ba80990b66 0x26c116809d0b36 0x12604e859f0092)) (q (w 0x2ac41588a2d1531 0x124139827d0216 0x1c9408b8a268133 0x2766b7817c8137) (w 0xf3a06ec67d09ad 0x265c0d4411f8892 0x2e9c4a641a98c36 0x36ec5858e0e845b))) (q (q (w 0xf3e33c877a8733 0x1f7a1b8c3710225 0x16f459243e18b26 0x111615382d88853) (w 0x88c3db8a311215 0xbf415384450622 0x6a111c1490b66 0xa9e2d986650092)) (q (w 0x88e15382230555 0xbec1118c6d0f61 0x1ec2111c14905fa 0x1f4c17d82fd0b46) (w 0x329a153c14905f6 0xac41568c430376 0x88c2d18825088b 0x6a224c5b3054e)))))) (q (q (q (q (q (w 0x11f62d982a70cca 0x2eb41dc8cb9080d 0x296c019865b18e2 0x33840ec87bd0426) (w 0x26c1888ea90b3e 0x11f415682b10f7e 0x45c17e84490f72 0x5242d982a70446)) (q (w 0x88e3098346822f 0xa9e62185eb19a5 0x1c6a1a3cc310035 0x16642b044078cfa) (w 0x112618882731936 0x1a0400d8bbd054d 0xa9e0da859d0b46 0xa9c23ec1dd144d))) (q (q (w 0x27845d644ed822e 0x84c6708c710cb6 0x3aa40ec80330396 0x167c2b080490562) (w 0xc44340882b102a 0x23f415384ed12a2 0x385c08b847c8067 0x70c65541cb8066)) (q (w 0x2640ddc2ab0376 0xd1c4aa81cb1886 0x1240dd40338066 0x6ee4aa8c43088a) (w 0x72e15580490561 0x372441083990445 0x164c517882708a6 0xc4c0aa859517d6)))) (q (q (q (w 0x26415680e11996 0x23d423189551616 0x88e01989bb0396 0x32a42c8891b1935) (w 0x26ec66582231576 0x88e01989550396 0x88c00d85951b75 0x1c1c32d40338066)) (q (w 0x29fa111c27d0b06 0xc9c51742a7833a 0x28c4155c18f0326 0x28c47204445915a) (w 0x13b64e0882e88fb 0x39047188afb0889 0x1fe44468ba28b0b 0x28322dbc7f50fe6))) (q (q (w 0x2c41bd87150102 0xac463881ab004a 0x193c611820d1972 0x199c1358b250e62) (w 0x2124408833f0b3e 0x168c513886515ce 0x12432b85e30cd6 0x237463082731782)) (q (w 0x35d4414859505ba 0x2d0c22f402584fa 0x2f0402480250c3e 0x20a42ca88dd18c2) (w 0xb7413988111092 0x9613e8d7515ce 0xcfc5a189c30c61 0x173625b8a3a86f7))))) (q (q (q (q (w 0x367a1bdc04906f5 0x242d38593008e 0x17fc5e08bcd18c2 0xb6c13982dd0cbe) (w 0x2b6c6ba85cd15ce 0x6ac460886c8ba3 0x16dc01282b10c72 0x168c2cf8033144e)) (q (w 0x178c24483c70b2a 0xdec398864d0012 0x2b9c2e685d10092 0x35d435c826b139a) (w 0xb7456d82db03ce 0x2eb2012c6670cd6 0x36941aa8cb918e2 0xdee09e813b0322))) (q (q (w 0x12261e384430b49 0x84c38c803f0161 0x159c0f1858d12fa 0x126c32d83d907aa) (w 0x2234513837b0476 0x12246d280330b46 0x4e46ba866b0cbe 0x12435c833f0846)) (q (w 0x9409e813b0322 0x4446437b90da 0x16842a5859f144e 0x197c14d837b09fa) (w 0x35d4048861b0cd6 0xdee5a388d08003 0x154c6d285950001 0x250c3cd812887ab)))) (q (q (q (w 0x1245a388830562 0x35d435c83d507b3 0x62cb800087ab 0x31042cf86e71659) (w 0x357c54d81711c0a 0x774446833f07aa 0x197c3358001144e 0x358c43640018d72)) (q (w 0x22340b88593165a 0x369454d8a2703ba 0x197c2cf8d5f0b42 0x5c635c833f0cd6) (w 0xf566d280911d19 0xf542cb82a70f45 0x5c40008b2d094a 0xf5629d8a7e854f))) (q (q (w 0x2d1c0bf85610169 0x22a401f83d50716 0x253c040807f0e32 0x4ec36b8ddd06aa) (w 0x289c16d886d111a 0x168c59285950066 0x19ac44182a7078e 0x46ba86b9067e)) (q (w 0x199c574400182e2 0xa9e18887f882e3 0xf564a6822f112a 0x308c1308a411c25) (w 0x122613387b304b6 0x1ae46ba854b8622 0x154c44a888c8aa7 0x20438c87e10366)))))))) (q (q (q (q (q (q (q (w 0x36942238b251536 0x19ac5138ddd011e 0x158625b8aa48aa7 0x419b84b31601) (w 0x35d42b088190d72 0x178c23588968b6f 0x22346ba886d0cb2 0x16dc43983c70066)) (q (w 0x16de2cf8aa7088e 0x2c3451a84371659 0x17462318cec8b9b 0x1e9c16d89d50505) (w 0x68c59b45e7893a 0x1e8c14a8b368bff 0x86a314c5ff0cb2 0xafc316c66708d6))) (q (q (w 0x2d1c24385608c9b 0x2c2c35c8da50c8e 0x11ac67645619aea 0xe92355c4a50c8f) (w 0x942f346c59642 0x35f45d446cd9aea 0x121c07e87190bfe 0x88439c823903ce)) (q (w 0x1f840d98895043e 0x14a432d46e78cd6 0x2c345a14731967a 0x37c36b86e70e62) (w 0x274c3668139027a 0x164c55388190d72 0x36946ee808f1132 0x19ac2cb8a270b2a)))) (q (q (q (w 0x1b366ba8b0b111a 0x17ea373c13d0dad 0x1b3425b88ef1686 0x1b366ba88190d72) (w 0x1b3419b812315e5 0x22342ca85931032 0x482366cd751616 0x206447785291aca)) (q (w 0x22646ba86b90bf6 0x165c5138ddd011e 0x1b3470283490cd6 0x164c55385951b4a) (w 0x2d1c25b81208a53 0x48c0b88a690e72 0x38141a4852908c6 0x35d4585888d0d9a))) (q (q (w 0x164c55388190d72 0x16546d28ddd011e 0x48e3358597144e 0xcd419b86ab1659) (w 0x48c43985950122 0x173432c45299c0a 0x206435c852911de 0x28d2294c5951aea)) (q (w 0x17ee4778b0d12d6 0x16ec2c181fb087d 0x174221fc00914c2 0x10fc2da865b094a) (w 0x40c59e88c3070a 0x14a42fd85970122 0x35d435c88190b2a 0x21cc2c9865f008e))))) (q (q (q (q (w 0x25bc16e41238246 0x10fe047866b027a 0xd6445a83d51535 0x1f840d9843f0dae) (w 0x14a42fd83350246 0x369444c8ddd011e 0x289c2c98595154e 0x1ae46ba866b0b2e)) (q (w 0x8ec15341239032 0x82153c94d045e 0x3d439c83d59b4e 0x10fe14d833501ca) (w 0x19721eac33507a9 0x21cc23188070b3e 0x35d425286ab19da 0x2cb2294c12310da))) (q (q (w 0x24422385290b3e 0x389a294c337066a 0x21cc3ea82c513b2 0x148c54d85250a66) (w 0x13ac333865f07aa 0x48c43686b91aea 0x2a9c1ad829b0122 0x6ac0d98aa70a52)) (q (w 0xa9e091886d054e 0x142c446854d1181 0x18c4096852502f6 0x30468c88730916) (w 0xb6c24b86590bc6 0x199c33582a504d6 0x48c43688671aea 0x154c44181b3007e)))) (q (q (q (w 0x86421f829b088e 0x167c55383db1aea 0x1ae404087191152 0x36941aa83371032) (w 0xd6e153807f011e 0x2a6c0cb854b0ff1 0x1c641ad80211b4e 0x197c10c82a70102)) (q (w 0x48c43686b91aea 0xa9e14d83350012 0x17fc5d4858d014d 0x1f434d435b981e) (w 0xf5611281ef066a 0xd6c1128311118a 0xe940418719007e 0x48c6ba85a31b4a))) (q (q (w 0x289c14d83350012 0xd6e03f866b054e 0x25401f813907a9 0x9ac38c82db05b2) (w 0x22344a382bd1c3e 0x48c43686670cbe 0x16ba1eaca9b0012 0x1d241f385470586)) (q (w 0xd6c2d18da507aa 0x219c35c865f1b4e 0xcd4048812310da 0xd6e33582a7144e) (w 0xf5663085ff0b19 0xd6e14d835b0041 0x2efc6d284a51165 0x21b440c865f0b46)))))) (q (q (q (q (q (w 0x289c19a80910246 0x111c211866b054e 0xa9e19b800b06b6 0x21cc70280910d55) (w 0xcdc40c83350002 0x10121adc2a70fc2 0x71c4608aa70a92 0x21b4433866b0356)) (q (w 0x34e439c44058246 0x21b45d28873059e 0x101643984050246 0x101421fc5a3144d) (w 0x6c446835b165a 0x2064335865f0002 0x1f8419b83350122 0x1e2c5534001854e))) (q (q (w 0xd6e091886d0b42 0xb3c1ad89c1144d 0x2d0c439801b111a 0x46d38b3d1536) (w 0x19ac32f82a70fc2 0x48c43688190d72 0x63bb83350122 0x23bc09183d50cb5)) (q (w 0x20646ba86b90002 0x1ae40008c12854f 0xa9c53288191aea 0x35d435c800111de) (w 0x196c6ba435b9032 0x161c0fd8628880b 0x23bc00482a7080a 0x35d440c86b90002)))) (q (q (q (w 0xf601e8718854f 0xed432a800b0a0d 0x1ae400088ef093e 0x27621dac8191aea) (w 0xafc2d086591912 0x199c32f89d310e6 0x4477812310da 0x1f8440c8d750d72)) (q (w 0xf2202c88d054e 0x2f6c1f38851048a 0x8942b381e30776 0x2459b865b0456) (w 0x48c4368da5080a 0x35d435c800111de 0xed409c82a71032 0x336c16c403d911a))) (q (q (w 0x168c01e865909ce 0x1ae400088ef0016 0xf615388191aea 0xf419f8413177d) (w 0x4477835b054e 0xf640c8d750d72 0x3812115c1031281 0x110a115c22b0b6e)) (q (w 0xf440c80090206 0x1ae400088ef072a 0x256a153c8191aea 0x2c19f8a350826) (w 0x35d435c800111de 0xa9e15385a31032 0xd6e0818a530b49 0xe521dac08f129d))))) (q (q (q (q (w 0x4477812306b6 0xf440c8d750d72 0x161c68d435b854e 0xd6c55281030cb6) (w 0x35d435c800111de 0x28d21adc03d1032 0x289c4368da505a2 0x223419f866b054e)) (q (w 0x23bc1ad8b010036 0x48c35c88190002 0x8ac32f803d1aea 0x23bc01e835b067e) (w 0x206435c8d750002 0x286436b40018246 0x8ae09e8024807b 0x1e8a01ec001007a))) (q (q (w 0x12dc1ea8c1b0506 0x4416e81f10bce 0x122c1c48128854f 0x1e9c26789a10e72) (w 0x1b5c16d80c3018e 0x24440c86b9054e 0x48c43682190002 0x30e6ba803d0fc2)) (q (w 0x30c153c13b0dcd 0xbfc01e87d50002 0xf6048812310da 0xb74061c2191139) (w 0x4153803d0ff2 0x2ff4329892685a3 0x4403481f1093e 0x1fe416e82db05a2)))) (q (q (q (w 0x48c6ba865f007a 0x2c5201ec001054e 0xf45138001054e 0x33c16d42d18cd6) (w 0xa9c16886d7093a 0x201c6d240018002 0x244091886d0b46 0x1294335803d144e)) (q (w 0x1cbc16d40018002 0x1b74403403d85ba 0x35d432f886507ce 0x2cb2091c0010c72) (w 0x196c32c85810bee 0xa9e1e384471aea 0x118c38a82650265 0x247c26b83dd07d2))) (q (q (w 0x197c1538539094a 0x48c00086391aea 0x48e000863918e6 0x196454084a51af1) (w 0x16ec12f87148267 0x21941ee83e90a6e 0x23bc3298807123e 0x2192132c811094a)) (q (w 0x196c2b3858314ee 0x35d432f813304ca 0x4ce00086390d72 0x14dc26b84630c65) (w 0x17e42f584a511de 0x197c099812313a6 0x18e440886b91aea 0x129441a41238002))))))) (q (q (q (q (q (q (w 0x35d432f86590267 0x12942e68864854f 0x11ac26d84d707ce 0xf1c2238d750cbe) (w 0xb46000863910d2 0x431c8869054e 0xe3c6d741238246 0xcdc20984ce854f)) (q (w 0x199c1a483d086b7 0x3ec4878a9a8713 0x2ff443485e30552 0x70c6ba865f0bd6) (w 0x68c3d182b31c0a 0xb6c09e813b0de6 0x257a0e1c0010c72 0x344416784cb0b82))) (q (q (w 0x199c335865f1536 0x38146ee80010c72 0x1e8c2cb81c28567 0x6fc15441c38346) (w 0xdec47742a981f6 0x196c5e080c1096e 0xaa46398bdb1196 0x4e416c881101f6)) (q (w 0xb6c09e813b0de6 0xdee15988688553 0xe3e08a81410611 0xbc15981cb10d1) (w 0x70c15482ad0206 0xb6c09d813d0de6 0x431c86b91aea 0x40c024837a8387)))) (q (q (q (w 0xaa60e180010c72 0x2f446478a831d11 0x21a45e080250566 0x431c86b91aea) (w 0xace15481c304e6 0x2cf21bdc4b7187d 0x72a1cac33f1686 0x2a4c1ca43d1837e)) (q (w 0xe3a202c4f706f6 0xd2a1c7c66b0cbe 0x288c1c78db7058e 0x1474523889b06d2) (w 0x7f42028e0501ce 0x37743a883d118e6 0xaa415980250272 0x35d4333865f1536))) (q (q (w 0x203c3ce88470d72 0x9cc00086391022 0x12dc54940e78386 0x31cc0e383d90553) (w 0x13dc1e881cb0886 0x3ec00482731022 0x2a8429385be8567 0x71c2fe8aa710ca)) (q (w 0x2b0c1588c730356 0x21a407d8d750cce 0x39c15980010c72 0x9cc35c80010c72) (w 0x21a21a5cd750386 0x35d41a5846b0566 0x70c00086390d72 0x323a159ce0501ce))))) (q (q (q (q (w 0x2b0c32c8c73080a 0x3ec01282b306f6 0x204435c8d7501ce 0x70c13980010c72) (w 0x39c11586f281cf 0x431c81c304f6 0x31cc09e8de281cf 0x7640128a190b4a)) (q (w 0x2c2c18885eb044e 0xcc00d81cb078e 0x18e44088d750cbe 0x32c46ee40258002) (w 0x18e4012888d01ce 0x86c43440258002 0xe3c51140e787ea 0x158454d851d057a))) (q (q (w 0x28d443483c707aa 0x2714532864d01ea 0x943ee88111c0a 0x4e43a881590276) (w 0x35d432c865b1bba 0x39a0e1c0010c72 0x199c23184830902 0x9440886b91aea)) (q (w 0x70c000863905fe 0x1cd407e88d081cf 0x86e2f1886912ce 0x1b42115c977144d) (w 0x1ae400086391022 0x104c19f80e70436 0x204435c859508fe 0x4f437980250fba)))) (q (q (q (w 0x1964060865b0276 0x431c81391aea 0x196c01283d50386 0xec0bf40e79aea) (w 0x311a059c0b30162 0x89405941c38cbe 0xf9c0e18715012a 0xb643d185a31b4a)) (q (w 0x161c1dd858110ca 0x159c0f184e701ce 0x946ba865b0cb2 0x4ec09e86f305fe) (w 0x39e00086390272 0x12dc01285a707a9 0xe2a0e1cd7501ce 0x135c010846306b2))) (q (q (w 0x197c11785b90246 0x143470241e3807e 0x118c1c5845b0a4a 0xa45538a2709ae) (w 0x21ec2c98095005a 0x30a42ca8da503c6 0xfc0e188651502 0x943ee866b0cbe)) (q (w 0x4ec09e86f305fe 0x377409c875102b2 0x1ae447784b7094a 0x18e424a84b31022) (w 0x39c6ba86530002 0x2194122897c8387 0x1c545e288290b2a 0x56432f85670386)))))) (q (q (q (q (q (w 0x12946ee81390ea2 0x70e000863901ce 0x118c22d88d10a39 0x14dc448886883c7) (w 0x14946d283e710ca 0x8c014838b175a 0x178c3ee866703c6 0xf740e186570182)) (q (w 0x125426b846311ae 0x4f4379881111de 0x56435c80250276 0x12946ee81390ea2) (w 0x431c8d7501ce 0x21ec0c041e38cbe 0xb44093822f04ca 0x381428e8da50246))) (q (q (w 0xd641aa8027005a 0x135c23181e30062 0x195c06088d707ba 0x129425b88ef0386) (w 0x1d44379815901ce 0x4ec09c813d1bba 0x204435c8d750cbe 0xb617f80010c72)) (q (w 0x241ac83551625 0x306477845f0016 0xfd4073c5970455 0x164c0608b430902) (w 0x199c33583e710ca 0x12dc17f80250fba 0x18e46ba88110d72 0x2c5898da50002)))) (q (q (q (w 0x197c26c8009005a 0x12ec3a8816d094a 0x3066ba80010c72 0x199c335859301cd) (w 0x431c80250fba 0x3f454d82bd1af2 0x1f746d28b130182 0x5b4252802d004a)) (q (w 0x18e46ba84bb0ea2 0x30600580090002 0x39e16d83d51349 0x9400580c10b2a) (w 0x3066ba84b7005a 0x26e40ca81fd1b69 0x2a9c11d81b3129a 0x16542cf8ddd10ca))) (q (q (w 0x1e7442382bb056a 0xb401287dd101e 0x30459286f30172 0x19ac51380010c72) (w 0x1d440b689808173 0x431c8d750976 0x165443241238cd6 0x431c81230476)) (q (w 0x168c05c866b144e 0x27a43d380e68173 0x39a091c4b70b2a 0x2e409185951462) (w 0x1ae425b802d004a 0x33e437940b99aea 0x2262091cb1505b6 0xb416d41278172))))) (q (q (q (q (w 0x2a9c0d98d6c82b3 0x35d42738bfd0b26 0x49c0ac82830346 0x30405c8123144e) (w 0x943ee866b005a 0x1b42091c0010c72 0x2ab409188691686 0x68c5fe86c514ba)) (q (w 0x1bcc0ac828309ce 0x12dc06080b9024e 0x18e440886b91aea 0x179c01680250002) (w 0xb60128d75005a 0x2e616d86a10939 0x2e409e8bbd03f5 0x196c59b820f17b6))) (q (q (w 0x1c545088da48173 0x219411782550b46 0xa543d1891b0622 0x19642b380b90346) (w 0x1ae46ba865f0cb6 0x18e401687f5004a 0x336c3d140b98002 0x18e401687f505b2)) (q (w 0x16d418840c18002 0x30427386571c22 0xb43fa80250276 0x68c00086391aea) (w 0xc445f480e68247 0x48c16d8277052a 0x12dc01687f5004a 0x431c8d750172)))) (q (q (q (w 0x165401e889c81cf 0xa0c0088bc7074a 0x35d405c84b705b6 0x39c35c8025166e) (w 0x431c802d0fea 0xb5448380c0807b 0x1fd40738b37007a 0x431c8025005a)) (q (w 0x9609e86f28003 0x2bec1568e310889 0x13e45ed402d8002 0x108420d8106807b) (w 0x3065d287748173 0x1132073c46b1695 0x118c4e7412388c6 0x199c54241278bba))) (q (q (w 0x2f7c244831482b3 0xb6c09e8b99019a 0x65655a88fd02aa 0x70e379863711b1) (w 0x18dc0f1c1650ff9 0x2c7c60241fd9962 0x8ae21882028437 0x1762122c0fb1bc9)) (q (w 0x165c02b42658bda 0xace1cc820280af 0x1b92168c68316f1 0x1a0404b434b85f2) (w 0x11e33e8046812f 0xfda1bdc92f15c5 0x1a040dc438f8d06 0xe6600884fe8373))))))))) (q (q (q (q (q (q (q (q (w 0x25b217ac2f51181 0x185c41b416182c2 0xcf619e835a874b 0x8721adcaef14e5) (w 0xbf411043bb85fa 0xfde191861e87b3 0x221217dc2fb0545 0x182467f42fd85fa)) (q (w 0x2ae27780aa880b 0x2da0cbc683032d 0x19ec31340b7834e 0x111633d8a0a8863) (w 0x94a244c67d14bd 0x19fc68442538406 0xbfc101830a892f 0x18c217bc2f70997))) (q (q (w 0x167c15885230ce2 0x11a27bc5350382 0xce447540478c36 0x1c7c31b81c48673) (w 0x26fc70d82db0272 0x121c65d4195832a 0x13fe2318464838b 0x365c6f3823b1ce5)) (q (w 0x8ec21f45078cd6 0x20a42ca8de7087f 0x178420484510692 0x13fc28386f710b6) (w 0x21a40e2802101ea 0x1cd41858309057e 0x1d443ee82eb1556 0x19ac32f87f510d6)))) (q (q (q (w 0x65401680010cce 0x4f409d81c30272 0xd142d187ca85d7 0x10242288c6f0b2a) (w 0x433386f70bc2 0xbac31b87e501ea 0x164c1a24507805a 0x19ac28385a1144e)) (q (w 0x20c2283c2eb0c6e 0x15241dd808f0b3e 0x18dc335865f0602 0xdb41b980bc8603) (w 0x1f2a05ec52d0656 0x365c05e83010b42 0x42de866709fa 0x1b7c34c86cf0c36))) (q (q (w 0xc2c17382e30d2a 0x1eb442b81390eb2 0x197c335830d0576 0xd2a05ec6370ffa) (w 0x31bc2d18a27194a 0x218c2f0840908a2 0x4333866b0dee 0xc0601687e501ea)) (q (w 0x135c44d83691b6d 0xc0405e84631592 0xb9c17182bb0d22 0x3d4283830b061a) (w 0x19ac32f81c50042 0x20743fe81950cce 0x215c3d681390eb2 0xb417586370fca))))) (q (q (q (q (w 0x409e813b0386 0x118c05d8114817b 0x843568cbb04e2 0xb8c0e785070d32) (w 0x394150830d040a 0x1cf415e8aab112a 0x199c335865f017a 0x1ff40ca80010b7a)) (q (w 0x215c3d681390eb2 0xb417586370fca 0x2ee09e813b0386 0x2f620d81271975) (w 0x140c055823b036d 0x2fc5d7845108de 0x1bac3518271085a 0x73c34c86950d5a))) (q (q (w 0x8407a84f31b02 0xc2410282e3017a 0x2ec43b82bf061a 0x1d643f287ad10ae) (w 0x197c17586370ffa 0x16f401686670cd6 0x7409c81950002 0x2ae09e813b0386)) (q (w 0x2ee43b84471a7d 0x140c2958b39069d 0x1b0420880bf054a 0xcb447d86e10d9e) (w 0x135c25684270d86 0x188431281d706da 0x10242ee85e3017b 0x21dc05d844d1592)))) (q (q (q (w 0x42de866b0cbe 0x70c18f801d032a 0x199c07a813d0276 0x215c09c8759088e) (w 0x2fe4c58de68177 0x167c2c98a871062 0x178457686f71946 0x289a093c001032a)) (q (w 0x5ec2d1871d0782 0x14d45008de718de 0x352431887af183e 0x2ebc22884631c96) (w 0x2ec48381270812 0x199c335865f10d6 0x3d422380ab0002 0x1acc23382d28177))) (q (q (w 0x138c36c86db0d86 0x13cc152850b050e 0x20a42d18a270366 0xcfc42d83a70692) (w 0x14ec2f781cd0a6a 0x18c43178c730a4a 0x1144231836b1a92 0x3c2de866b175e)) (q (w 0x199c07a831f05fe 0x186c4238849088e 0x2fc41441278002 0x328c2cf8593150e) (w 0x10242f08aed0dee 0x70c0ca8907024e 0x2ec31b813d0276 0x21a2055c0ab0002)))))) (q (q (q (q (q (w 0x1d44055846508d6 0x4e40ca80bb0c6e 0x2ee6c587dc8157 0xb6a05fc08f144d) (w 0x2ae01680bb0156 0xe92093c23905f9 0x13fc65d41b78692 0x4e409d87510386)) (q (w 0x840ca82db027a 0x21ac000802d0156 0x199c32f8986839f 0x164c59c8de6840b) (w 0x32ec231859f1062 0xb6c09e813b0386 0x19a437b81cf0c6e 0x65400080ab0042))) (q (q (w 0x18dc43b40ab805a 0x2ac70d41cf90d2 0xc441058d2c8157 0x9c616c82db00ca) (w 0x63c107870f0f45 0x1c1c51583270cb6 0x19447e82710bc2 0x1e442fa82d905b6)) (q (w 0xb7a138c0010156 0x2fc424a83bf18c2 0x248c37b85310cb2 0x2ac000891d0bda) (w 0xbae24a82da85cf 0xc2e05583018cb2 0x21820dbc1b7105d 0x3d420485a11c7e)))) (q (q (q (w 0x126450142d785ae 0xc7e01d82db0252 0x1bc44b283a107b5 0x1c6c454831f021a) (w 0x65c03f80810e76 0x167c2ca886f129e 0x289c42a8327088e 0x1f8c13887fb05ae)) (q (w 0x19ac3338779005a 0x10642108ab501be 0xc2c2fa846305ce 0x21ba185c0ab0002) (w 0xd244308593129e 0x1fec204808f074a 0xc7e3358a270fc6 0xb5c18f830b105d))) (q (q (w 0x118c17387790fc6 0xb5e138802d0cce 0xb43bc8baf0fc5 0xc0216bc2d70812) (w 0xb5c00080ab0bda 0x1bdc2cf8a3485af 0xb9e19a80010bc2 0x118c0ca865f0fd2)) (q (w 0xcfc541865a8603 0x23bc2ee830b8be6 0xb5c46788551036 0x340218fc0010156) (w 0x1de44378a35094a 0x2ac46782710ff6 0xc7c19a800105ae 0xb5c2f08beb078e))))) (q (q (q (q (w 0x28f42f0431f8002 0x233c18f882f0002 0xb5e00080ab05ae 0x177427d830b0155) (w 0xc2e00085e10652 0x28d218fc99f0ec1 0x1aac1e3830b066a 0xbac185c2d7032a)) (q (w 0xcae20483a485d7 0x2aa1a7c46b05ad 0xbae17582d70c5a 0x164c3ed834902b1) (w 0xc2c0ca8d910812 0xb416b82eb057e 0x186c22382bf11e2 0x56601682d705d6))) (q (q (w 0x5643e6846b175d 0xc2c20482eb063e 0x56616b8271005a 0x1e143c4801d0179) (w 0x30ac1bd85e30e8e 0x19ac32f84090bba 0x1f9c0ca85bd0cce 0xb43e680f50fde)) (q (w 0x9c46a082d708d6 0xb43e68baf0002 0x4cc16b827108d6 0x7616b81950cbe) (w 0x2ac0168def126d 0x740ac82d70c36 0xfc41c940bd869e 0x20d426d83ab0952)))) (q (q (q (w 0x199c32f87db0a4e 0x18ec0ca80010b7a 0x186c0558ab51ad2 0xafc01687df0f9e) (w 0x2f41a7859f05ae 0x29b4000401d803a 0x197c00e86248267 0x4cc2f1834f0cce)) (q (w 0x2f42ca80bd05ae 0xb5c0ca8646803b 0x289a00ec01d094a 0x1da42d185950182) (w 0x56400e8763063e 0x9c40ca802d0cd6 0x3140c9401d85ae 0x264c26789a9073a))) (q (q (w 0x2bbc22e86f706ae 0x106c3348cbb10f2 0x8448480ab0816 0x2f6000802d003a) (w 0x196a060c1bd0319 0x102c3e182e70d92 0x106c33483291212 0x4016801d0042)) (q (w 0x242418088ef0156 0x106c3348329017a 0x2ac016801d0042 0x1bdc111402d8002) (w 0x326a055c5fd199e 0x29c40558c8d0b22 0x1eec1a385930b2e 0x2ac33e801a8157))))))) (q (q (q (q (q (q (w 0x2ae0f383d88037 0x6a05ec8fd19ed 0x21438b41338352 0x289c224887d02b3) (w 0x199401981b50622 0x6ac4bc8a26831b 0x6340e581b50622 0x63634086650036)) (q (w 0x18c20cac08519d1 0x112c48241a98a2e 0x186c4cb82270892 0x6c18881cb03b2) (w 0x6d40ee877c836b 0x112c5c9818d038e 0x186c4cb82270892 0xc4400d81cb03b2))) (q (q (w 0x6d445c85a4836b 0xb7445682130cb6 0x89c224844b0266 0xf1c18881cb03b2) (w 0x6c30d89970066 0x6d60e5801a8267 0x4cc0c681dd0e49 0x3472099c1b5187a)) (q (w 0x6ec00d418d8586 0x19e40c6877a836b 0x6ac0da809b03ba 0x6c58580330396) (w 0x23c3bd401b8266 0x1dc4309876a8067 0x40c08081988137 0x4ce4ea810a8203)))) (q (q (q (w 0x1c4a0c6c60b1a11 0x23c1ec41999b36 0x107c14085e0836b 0x71e07282fa8377) (w 0x368443141dd8366 0x5540a880cc8447 0x9c646487fa844f 0x21ba16bc31f0ef1)) (q (w 0xb9e3ef87f7057e 0x1fcc3fd8bd30e51 0xc06450877885d7 0xc2e2d9801b00f5) (w 0x36a20c1c0f90305 0x79c1dd431f8902 0x20ac276872c868f 0xd5e2b38a42869f))) (q (q (w 0x1e8a1b4c9a10e59 0xda43e9436b84d6 0x1dd4047882a86d3 0x16ac1f38dec86db) (w 0x2e6c25143938b62 0x28fc5cc439d893e 0x5bc26d43ab9cae 0xf0671e882a82df)) (q (w 0x102e3ed80f50ee1 0x2208c59910bd 0x166c000441f8b22 0x10b62cc80008843) (w 0x11263fb83e70fd5 0x1372233c4090f3d 0x178213ac5f104ea 0x127426380c50326))))) (q (q (q (q (w 0x106c53783a308ba 0x2fdc20543a38f86 0x2f542268a85175e 0x27fc417440b950a) (w 0x197c2d783e7104e 0x10c6293843088df 0x135c26d83e31a6d 0x38c40fd88ac89bb)) (q (w 0x92c1288a6289db 0x2542f28be28a07 0x302283c15512a6 0xdfc096814d01aa) (w 0x165c2d183ff066e 0x2d405683bd00de 0x1d9c3b780cd0a0e 0x55428189530086))) (q (q (w 0x55418a8ad8815b 0x5360008d088183 0x52413982790d76 0x30428182550406) (w 0x3062ce80c10a3e 0xc560aa8bdf0199 0x2b6060819f0159 0xc145b584d112fd)) (q (w 0x49407082a1060e 0x1d8435d86c70076 0x9ac139827704f2 0x3643b1814902aa) (w 0x5545ef8775156a 0x173c2ce87730ef6 0x4962cb80c1062a 0x321c2cb8af50b11)))) (q (q (q (w 0x298c0f78077042e 0x5542e781250a06 0x49618a80ad0b3a 0x34220a4c0d50295) (w 0x2ad20a5c0010c0a 0x16740d18bfd052a 0xec32042178b2e 0x321c3638095060b)) (q (w 0x173c10b850314c6 0x3040568315024a 0x9ac016409582aa 0xf043c440ad9b02) (w 0x1de423887208183 0x35e06b8508824b 0xb210bc00b17b9 0x192a183c00104f2))) (q (q (w 0x2fe43ee43158cf2 0x11c61f48e50877b 0x134607c80fd0f09 0x1a2c352800503d9) (w 0x184c63240058d1e 0x141e1d287cc8a07 0x462284c9b30621 0xfa40b741198bda)) (q (w 0x145e2cd814c82df 0x53228fc46b18cd 0x45c2c2801b0406 0x1bfa294c59b078e) (w 0x12bc660452b9846 0x167c6f985288a6b 0x2043ba45378b0a 0xaa45a145478e2e)))))) (q (q (q (q (q (w 0x29fc1a88ccb1532 0x14dc1e88afb0396 0x25542ca859f001e 0x45c2d18a270432) (w 0x1041c542a9878e 0x8ec62b404186aa 0x152e2c284208a6f 0x80c33e86791c15)) (q (w 0x154e54f8a6e8a9b 0x16cc00d883f0fc1 0x201bc0370ac3 0x79c17e458993a2) (w 0x1ddc3e3823d05ba 0x13322c6c7190196 0x8ac4168003083e 0x107e20f8d088b6f))) (q (q (w 0x21b42ca85b70eed 0xda2c6c7c70b1a 0x3a545d440378456 0x163401b800114f2) (w 0x31522c6c0cb04ee 0xb740f383bb011e 0xdc188822f0002 0x10422dbc7c70eee)) (q (w 0xc07282a50366 0x104600d87e10ac2 0x12bc26c859b1ce1 0x1ce40bd857510ea) (w 0x9ac3e383130822 0x432f858d0eee 0x16dc01b81390eaa 0x107a01bc3110122)))) (q (q (q (w 0x1f82048c5610006 0x217a208c01b135e 0x1ddc04084110b26 0x296438c8311045e) (w 0x329421244118f8e 0x1c643bb841110da 0xde01b87c714b2 0x8cc11b82870009)) (q (w 0x25341ec82a50546 0x1584001884f0f4a 0x6cc216885e800b 0x34240008543000a) (w 0x1f842b0800301ca 0xdc3bb87390036 0x16115886d0f8e 0x8ac2b080030a2d))) (q (q (w 0x143bb808f105a 0x532002c0910f8e 0x1201bc5610006 0x156424d40058456) (w 0x5360d982fa8123 0x16440028203006d 0x8ec1f383a88823 0xea63e380050ff2)) (q (w 0x34241d484211059 0x1410185610006 0x1672284a28007 0xf341c68e650935) (w 0xc208886c8753 0xdcc0eb88da8007 0x1dda208c5b111c6 0x10ac20840038006))))) (q (q (q (q (w 0xfcc0dc8097158a 0x22aa04bc8870472 0x8ac01b41b9875a 0x2aaa001c0030b3a) (w 0xa01bc2ff0406 0x277c001414b8296 0xeb617f80748457 0x12e425a8b431325)) (q (w 0x107e33480028823 0x1a0439d8b0b0e6d 0x108633c873d0cfa 0x109624a85d50cb1) (w 0x2f45c285f517fd 0xc4412b824f0492 0x95e12b8cde8493 0x2902216cc670ef1))) (q (q (w 0x93c05e8257044a 0x37606e881a844b 0x17fa112c2250621 0x6c124822503de) (w 0x92634087de844b 0x6c2ff820b0621 0x95e4a884c28417 0x2fc42528951106a)) (q (w 0xc444dd82130cb6 0x84189815502f6 0x82e6fb820b0036 0x17b45fe852f0a11) (w 0x3062109cb0b0416 0x82c05e831104c2 0x123e24785f90626 0x894105855b0f45)))) (q (q (q (w 0x123c4e98b370cb6 0x128225ac2130036 0xb5400881fb0aba 0x2cdc25a84e70d42) (w 0x123c32c865b13a6 0x82c112801b0426 0x2cec2ad8a40891f 0x128600d86590cb6)) (q (w 0x1a2225ac5950fa5 0x130e0d983d903ce 0x1f4c4178c2d0e59 0x129466c865a89cf) (w 0x30e45fe874109ae 0x123c4a8831302aa 0x1d0404845098416 0x142424786590cb6))) (q (q (w 0xc4c0aa8c390fd2 0xf02048c48f12a2 0x229427385099672 0x28a420484d7094a) (w 0x2443d18d091592 0x30e445d820b0a26 0x289c4a8831302aa 0x6c010848f044a)) (q (w 0x45c59c8bec8123 0x30e4112801b0122 0x2461898155091e 0x242273c01b0a25) (w 0x257441745178b2a 0x2c7c513851719c6 0x6c010848f0122 0xdac5634517844a)))))))) (q (q (q (q (q (w 0x252468482c512ae 0x145c626877110c2 0x24458f88bb0416 0x6c010848f1872) (w 0x1cb21b5c4e7044a 0x139c45d8c4d0b2a 0x30e4048836b0e66 0xdae00d8021091e)) (q (w 0xdac3ed8c4d0969 0x8461c809109ce 0x24600d848f1176 0x1e8c376829517f9) (w 0x139e59c83e086d7 0x2f43cb859906d5 0x82c24780911d2a 0x99c1884091844a))) (q (q (w 0x123c112809d0122 0x164c13440918626 0xc4400d81d90392 0x894105831302f6) (w 0x7c1c5409d8122 0xe42ec85f3067e 0x166c2ab857b1396 0x7e4a888fd19b2)) (q (w 0xe63ba8c2f0979 0xa45d683dd11ad 0x4a21b5c4a5021a 0x169401c836b14fa) (w 0x2d642e985230aca 0x196c32b84a5028e 0x2740aa8021003e 0x2e4c13481df03c2)))) (q (q (q (w 0x84c4a882d9084a 0x8946d8801b166e 0x82c189817b0622 0x36143c4401f8122) (w 0x371204eca250102 0x27410f8e1d0e1a 0x8bc513801b0072 0x254418981550622)) (q (w 0x20ac386870a8073 0x2ce204ec9cb11ee 0x2743ba8769185e 0x7c1a080390b3e) (w 0x8459b821312a2 0x8bc00d892d144e 0x9a40f08db102aa 0xc44112831302f6))) (q (q (w 0x135200fc20b0122 0x2e9c25283bb185e 0x156c2cd865b1396 0x7c0f380651846) (w 0x289c010826903c2 0x8bc112801b125a 0xc4c0bd81550622 0x29a00fc0910416)) (q (w 0x16d405e87a305aa 0x235a01cc2630b22 0x126c34083f3094a 0xc9440a87670e12) (w 0xc4401c801f064e 0x82c189817b02aa 0xa9200fc091044a 0xeec5d3859f1b8a))))) (q (q (q (q (w 0xbf4382861701ea 0x1a0438640658036 0x289c03286fd0eea 0x9ac16e81e7045e) (w 0x3074327406585b6 0x1945948797052a 0x5ec00f82dd05b6 0x24b4188831302aa)) (q (w 0x23f4112820b0122 0x153200fc01b0042 0x9b40f540658d02 0xa840d681b104de) (w 0x24633286610546 0x80a04ec6790f5d 0x100449141478626 0x32541df8b4319ae))) (q (q (w 0x2cdc2f68bf116ba 0x7c16e85eb11fa 0x80c00d8e1712a2 0x218c11e8d04835b) (w 0x6b20d8c08110e2 0x33544d841df83ce 0x84e0f386610417 0x341c152826b0bb5)) (q (w 0x19845c285930dee 0x77c33281e70036 0x138428742258406 0x6c3308d0710c2) (w 0x89400185930406 0x1b8c0ef82c50b4e 0x1940f482b70d22 0x8960c382130582)))) (q (q (q (w 0xc441318c930265 0x215411282d905ba 0x43c04f814703ce 0x80c0ef89bb058a) (w 0x19e4431409f8426 0x2740d9869f0427 0xc441178263129a 0x79c4dd809f1616)) (q (w 0x27e040820303be 0x80c58586791039 0xa3c2ca87fe844b 0x9a60ef831b063a) (w 0x82e33082c50415 0x2c2c17ec67910ad 0x80c04f820b10a6 0x1a5204fc1df03ce))) (q (w 0x75c28786df050e 0x6cc4fd84e1054a 0xc048859310c6 0x7a40c386650cc2) (w 0xbf430d85a700ca 0x24610181df1616 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16242262139),(1,1982578),(2,945840589512499214),(3,15089733908562725388294),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,1581239),(14,128654806835287),(15,16980295873),(16,14362787926),(18,1053927534754840682),(21,1053959972763656298),(22,15704932475),(25,1134975281120272399),(27,292766964819157017),(28,76473450290560869843959963),(30,130304208887976),(32,70125667467950870095929479),(35,126456119214201),(36,136901480046743),(38,6752183905009883537422),(40,90068884550283068271067174),(41,9150666050926625734784),(43,16309428405),(50,15704531050),(56,8596646656944328073263),(57,37887237383846363645360515631344091272),(58,105561304514607),(61,16912924735),(67,6678442016945235763340),(72,41377130291324521066703928524810838038),(74,96216998486046),(75,174243349379426390778212711281112549425169),(76,9298280534813437223084),(77,126458199466014),(78,1135006073687965825),(79,4746403252409090714630488710103057),(81,62127709143054),(82,15052993573043837698114),(83,139104060088490),(85,770141377353998350),(86,8633630217082751082527),(89,515041091276016251770177159303),(91,76473745627647471458361497),(92,1094490718129545350),(93,1135035761172635702),(94,139100301918376),(95,783669770032766991),(96,594280739692173383040076537887),(97,1053948427153522735),(102,12886179873),(104,64383048328715367900954771),(105,1090000316467355818),(107,19608222563472163753283141211605532744),(110,1116999916146327584),(113,62871780292669494613074056),(115,545000433883209784),(120,117570471175457090184601610),(128,7932973750639742083210),(132,117659959230615),(133,1026919683100868776),(136,36574396877382818128584736),(137,297137347494716231541116469282),(139,639039),(140,626472924476817991813362712770),(143,4390725957743834423310),(144,8117513191789357686798),(145,977345996164579350),(146,1116976276444995614),(147,292759817121161233),(153,9335079442970366541992),(155,129206240821402),(163,1310849),(164,720662262310920332),(165,1089999761275035710),(166,35667111960142563678347286),(169,36574359983907315428810799),(171,105563586494497),(172,8855085735304879267855),(174,4722659247085215539225),(176,4538191806897808728081),(179,9298086840439994327101),(183,576509136116850705),(184,37178269378793632556113945),(185,83572547919905),(193,7932807100959110078600),(198,576527830633398327),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,4169428079254035619857),(203,4169256924873861881881),(204,1035927979517992976),(205,873797843311214726),(212,136904701575335),(214,131957100200065),(216,623994323835069286799552798737),(218,355810211904405535),(219,614080523592941266038633717791),(220,2515288693821595278891962281033762),(221,133605831139475),(225,9298212935736029659259),(226,1121529912307687559),(227,4353683833213707083801),(228,1035927981531660455),(229,16711606438),(231,1135043461243691128),(233,8855486620552029077654),(234,968389930576674995),(237,131951798304880),(238,35667111960142563678347289),(239,131957099864107),(241,1135012667535400991),(245,2170465435547780508135207559380998),(246,1342130966025822218),(253,1053937981860438154),(254,9298212961023789637663),(257,1572993),(258,4538444041465041969177),(259,168800160858396484364908356664655144878146),(265,138553901195366),(266,1080969473349263407),(267,8966153565948462940307),(269,12214730815),(273,1135033562149388407),(274,136905371951171),(275,990897481473687585),(276,113262583201825),(277,118211057238130),(278,7600707103106110111775),(287,15771090990),(288,819754099772031030),(290,824242854582894622),(292,131953610203190),(297,623994322433260883722790895648),(299,74962255901846712630304800),(300,117657945956491),(306,1139547611231699154),(308,8633657227684794949663),(312,136352327729185),(314,1121529913650462901),(319,1135012669683376192),(321,1089971177462849682),(326,549504033309073455),(327,355825057190502431),(328,139104932790453),(331,133606300901530),(332,14429905043),(334,294663884419202946561789394975),(339,8117499744219978416262),(340,136903090692231),(341,8965941872572694085766),(343,9297969755651815989363),(345,132504976629838),(348,123617129618052973334986786),(353,1581105),(360,508942496047685664),(363,1116998272918429726),(370,123617277192009961460531234),(371,9150666030035837517881),(373,74962256289195867029110840),(374,100067303014454),(375,9150404784419448447030),(376,307039355139001662269479469084),(378,508942495175229478),(379,292766964349403167),(381,4353683833213707083798),(382,16912490597),(384,74962255937845270059155486),(386,435807185773817442327222927495),(387,15704957051),(389,2064447),(391,1089941486755831870),(394,563017031416119388),(396,139102315061402),(399,4624921765511848427887129443590280),(405,950307354829053983),(406,14794739153262386675778),(412,118210990121095),(414,1139528917520498842),(417,2535581006945081608010490848862222),(418,9298239982621621100591),(419,770141927713792014),(421,463901001410535466),(422,1261611),(423,614090802635468642497459511328),(424,972895730905047175),(427,1067415239395909679),(429,8597218685024632193230),(430,1040450275608486038),(433,864721918002200606),(434,1035941177416278150),(435,1035945575462789254),(436,510086307918688286936800813088),(438,1080977167783157775),(439,16309108883),(440,297137347494756763937762803746),(442,59817693991661355475900838904668479560),(443,133605092892873),(445,128657626120331),(451,8855365002462174257199),(452,544730795554941606588886278158),(455,4612194960922563051549),(457,623994323983012574695277789232),(458,616563056268892237742038507655),(460,128656686112915),(462,1089988771125084306),(465,8966176086696050483394),(466,391858252256043039),(468,7748209015696082075662),(469,12953190433),(470,67078128672815),(471,508955141706620960),(474,53801737380843323788746783),(477,216198623455862798),(478,8634112154473641828406),(480,8855473096552094556231),(484,148112384208340102012529485600803426861523084094229770030329487432),(485,7564079388915934544008),(486,43985767317518),(487,16912490526),(488,136901479964807),(489,62128312803345),(490,8929305125893824938166),(491,8523422700980447428758),(492,211692274780987406),(496,127005807738934),(498,1035883994690215951),(506,1116998272919207993),(507,76472970774313388866068634),(508,1012672734756945604285812719641),(509,105564525912097),(513,139104395952301),(514,67078330179646),(515,136349106577424),(517,69520835506119555154632786),(518,105563586428961),(519,819738705199775883),(520,616567590331083669901445447837),(522,12885426239),(527,124259243802738),(528,106113073684504),(529,1089988771796639890),(532,117661636845683),(534,1116941091468476446),(536,4464643552723061112888),(541,16107184158),(543,932307249635246129),(545,873798944769097866),(546,544997684231667760),(548,1080977173152145472),(549,1026919682966642856),(550,531473140380483606),(551,130305953980587),(552,531472590289027094),(562,68725382578205),(563,116004315652121),(567,74961887246190066013143088),(568,463918595676823569),(570,616567892931419408538531381442),(572,508954591950536729),(574,16308953235),(575,9335137999114122969294),(576,8412692696941886718105),(580,563016479780634653),(587,549505682912059454),(592,1139543762404081857),(600,307039356319737415769300418588),(602,132503365599286),(609,292184981398848810537535586318),(610,126456722931745),(611,873796744135131270),(612,463918595744325646),(613,292768064666468384),(614,4722915986900672438303),(615,9335079437474217869466),(616,7932964726946336424000),(617,554004882748276816),(619,70374918914080),(620,70374918848544),(621,70374650413088),(622,1010197762295234399225214681120),(625,194621209395299),(627,8523215465569807941664),(628,16242229475),(629,16242262243),(630,1094503364593828012),(633,391843957598109727),(635,1121523315976364201),(639,119305400483869),(640,1139543208419590174),(641,463919145969926223),(642,62871485216815312027091079),(643,58035154348203282918801439),(644,594280739692065296098727092256),(646,3837386685927263756335),(648,16174833770),(649,117659959230487),(650,15369502753),(654,1053959970750283865),(655,66526292607008),(656,1135024762096869462),(660,13893034102),(661,579418808948415062281202778248),(662,13282196222757367775272),(663,1139547611231772903),(666,563012083009462301),(667,508963937866752047),(670,1117024664621465768),(671,1080992019110232232),(672,1117024664621220008),(674,139104530219189),(675,1080943082922696719),(677,13893034107),(679,2596440617272787531677230591893521),(680,139103993299117),(681,76171477315281166639186055),(694,576527829425643582),(695,12886081569),(697,1139547611097038878),(700,1085496714423672977),(703,1090000316198895789),(706,1990839),(708,1089986572437373051),(709,9150512881256066572303),(711,1135039063399170220),(724,134156727894231),(726,544997683157917728),(729,1572927),(747,9187573052623585460403),(749,9298276039463032750258),(756,133606434857099),(757,1139547611030438069),(767,133053122191530),(768,9150548929847785488473),(769,1135043461982617780),(780,4612194984014522097711),(782,105565331505198),(804,76473745542064784752468046),(808,118761685704851),(817,8486470663288824971398),(822,133605831139509),(823,9297978716663931207709),(825,8966144558747664728211),(826,68727597850686),(827,68727060889677),(834,4464503914743111925791),(835,9150512907648506642489),(838,14942159955973048975366),(839,14315123789751604543522),(840,15089887040847405711394),(841,111611974221965),(843,14647165183078376472610),(845,475422173577717847109814812808),(846,12885901430),(848,1089987120515678387),(855,9187564022332639903798),(856,14362001441),(857,3350841),(858,62871559003796005113151628),(859,8892384591953949179920),(861,133053121749022),(862,3187043),(863,1080990368768385136),(865,14942313105852063088706),(867,80273610948638),(869,134705946468527),(873,1040449725516685447),(874,1035908187906162790),(884,1080944184179867760),(887,702641815480746012),(888,1116972981198831736),(889,1053922586415644778),(890,544971292731129894),(891,15705358563),(896,1859759),(897,819750799357239312),(904,810742502202146832),(913,68727396524094),(917,1080969466973904926),(932,62127709175822),(934,1135040157205880856),(942,544965794837291033),(960,819735405792378934),(962,864771402066083904),(963,576509136116899857),(964,396364600662482975),(965,544997684231471129),(967,927821796849270862),(969,963869287847886934),(970,47833453879321),(973,126455515504777),(977,128654807253164),(983,1135006073687965820),(992,1117024663345430617),(993,133605428486346),(1016,1035946125956661367),(1025,8855405529915917942896),(1027,62128581632032),(1028,133605831188693),(1049,4169428061659701960721),(1050,576527278931632160),(1051,4353823459647710224415),(1054,129206710526106),(1084,133605160050886),(1087,62127709175878),(1088,1026942225639678146),(1092,4353895526037841174575),(1093,1117019161626460249),(1095,13087695019),(1097,1117012018828288152),(1100,15705161875),(1103,864771402066083873),(1105,133605092352135),(1107,1026940026280878283),(1108,8412670175645416308881),(1111,4464621008333423632416),(1112,62128312754193),(1114,8412683683694915035271),(1115,136354878636151),(1117,136353804632183),(1118,136354878374007),(1119,1094481374092542086),(1121,118211527385238),(1122,16980197533),(1123,544997684231585830),(1126,136904768675993),(1128,7969898747490334834823),(1129,65289410557456870878118033),(1130,132504104542368),(1131,576511335207272479),(1132,1134987379708313724),(1134,139102114128026),(1135,14161633450),(1136,1802435),(1137,4722875449006535221295),(1138,1117005969500332110),(1139,963875885588340800),(1140,117659958960158),(1142,1135024766056366199),(1143,1139536064882999490),(1144,1117010367546597430),(1145,136905573982361),(1147,360331405596942367),(1149,14315123807345938333762),(1150,2072805),(1151,136347428249630),(1152,136351656632350),(1153,139104933011672),(1154,1392779),(1155,12953469101),(1156,16309330098),(1158,508963388580814862),(1160,14430003350),(1162,1117025761380720704),(1163,1116998272918937664),(1164,1089988770453708864),(1166,1139547611231699122),(1168,9298280537558256320614),(1169,1139547611231748312),(1170,16644055070),(1172,136351656714294),(1173,132504104575136),(1174,12215238719),(1177,69521204589650608743833750),(1180,927847080649941007),(1181,1115127104774152607910333941118177508008804358),(1182,824242854582894678),(1185,116560246309013),(1186,10335936651),(1187,4353724365611158724633),(1188,136354877939814),(1189,15369650290),(1190,216198623187427342),(1191,6567594895121536376846),(1192,16644964481),(1193,106114617516192),(1194,2040037),(1196,15436898511),(1198,4464503913093844484121),(1201,1080992568866095151),(1202,69521130730605173787492486),(1204,873798944769130630),(1208,4464503914743112024095),(1209,2089335797133173826439968242941962),(1213,9150639008432972570679),(1215,563012083009683516),(1217,1135019269840666778),(1218,1116998270905163831),(1220,3800308532600788828174),(1221,119304595562528),(1222,1026921331629965451),(1223,7342335622723857211439),(1227,1876088),(1230,11031603344631304355874),(1232,4169256924873861890073),(1233,1116999922856960055),(1236,9335079437474352136386),(1237,14430060691),(1238,1117027414004408500),(1239,463901001410535438),(1242,139096073543773),(1245,16174817453),(1246,14765711507),(1247,1581089),(1248,4464621008332886638617),(1249,128107534688406),(1250,1103514963975757970),(1251,1080977172481056822),(1253,131955220938833),(1254,1597594),(1256,129206710821018),(1257,139104932823221),(1258,139102986346675),(1259,968385533603700886),(1261,1139543762806513837),(1262,972895730905194646),(1266,4464643554372999766072),(1267,118211594215559),(1268,8412710711340798935190),(1270,936862535503896711),(1271,118211594494102),(1272,1103501219409182857),(1273,7084297404314104045593),(1274,968389382498336903),(1275,14094540954),(1276,905332936777318548),(1278,16711876713),(1279,544997684567400496),(1284,133602945056918),(1287,133602945089690),(1289,4353895502396998934550),(1292,1499283),(1293,133605160050838),(1294,139103993176218),(1296,508942495175229454),(1297,553993337540182041),(1299,11677450286),(1303,133605831098551),(1304,1237139),(1305,68727664984126),(1306,1053963273178300620),(1311,12953297049),(1312,16443154602),(1313,508966136822898735),(1314,15772016797),(1316,1040449725517127830),(1317,134156727894199),(1323,8486466157489234174016),(1324,12953264273),(1329,98967590600734),(1333,355825057190371342),(1335,118761685926023),(1338,13356163207),(1341,76473745663674070997852354),(1344,139104597450925),(1347,136904701575337),(1348,131948912058401),(1349,14161469587),(1351,139104530301141),(1352,76473745663681218561597640),(1353,139102986543277),(1354,76473745663678469782438082),(1355,1080992019110232231),(1358,129207381934285),(1360,544999334170386520),(1366,14094516363),(1367,508963388580814922),(1369,139104932790485),(1370,1458333),(1371,1040450275608510671),(1372,118209782268039),(1374,4722659247085215547417),(1375,62870046285209169762017416),(1377,100616656593031),(1378,62128312811537),(1379,4353683833214512390166),(1380,531473140380385302),(1382,576509136184401952),(1383,62129655578704),(1384,576527828351696951),(1385,9335106464569875644590),(1387,16980533461),(1388,12886147105),(1391,1121529913046376658),(1399,14497276099),(1403,909811795714834464),(1404,1049465170840576134),(1405,16308953223),(1406,1090000867967975594),(1407,16980467917),(1408,76473745596115677668245698),(1410,76473745632148872733720770),(1411,14764630091),(1413,139104932995265),(1414,139104395952333),(1416,132504104468625),(1419,1139544311555875029),(1421,1026931779137937562),(1422,517972787999858758),(1423,1974335),(1424,13624361099),(1425,111608014168134),(1429,139102986543307),(1431,1040450275608289415),(1432,16308953254),(1433,68724845707293),(1434,1026942224498704541),(1435,133053122248874),(1436,62128313196576),(1440,16712106073),(1441,9187505488733838868674),(1443,9187505488733100589209),(1445,545000433883217976),(1446,4353679326865904680982),(1447,7969754636150751019153),(1448,4722911475606074622008),(1449,139104060334235),(1452,14832722090),(1453,8966135533403448066102),(1454,139104933011676),(1456,69521204585161304847884436),(1457,9150553451042148909206),(1458,918831641232777354),(1459,9335169523761758757043),(1460,12953297041),(1461,563012083009585200),(1462,68725382848541),(1464,515044717463179285298995609736),(1466,463918595676708878),(1467,576508586428203033),(1469,107295856132375647535620130),(1470,122105197422654854925770786),(1471,133605831155925),(1472,1392797),(1474,16308936874),(1475,106114483224721),(1476,16308715667),(1478,614073271218727776875710906400),(1479,7637771781922016583734),(1480,136905506963637),(1482,134698295025689),(1484,10470162465),(1486,4501523527323087593514),(1487,1049465171377447046),(1488,1035947225669755014),(1490,508942495779250208),(1491,113259361722383),(1497,16979435613),(1499,564559297937638673671957897362),(1500,1139547061408850093),(1501,819754099772031039),(1502,12953444521),(1504,1139547061408858292),(1507,1654931),(1508,127006478549056),(1511,1139539362880774282),(1512,1139547059328016539),(1514,1035941169831927838),(1515,15771844747),(1519,106114617442449),(1520,1053957775351300234),(1522,11611095179),(1523,21270163250965454835942612282177503264),(1525,1974499),(1528,139104933011692),(1529,463918595676954641),(1530,8486470663288825241750),(1533,6715263404610951700495),(1534,1139544862251368620),(1537,531472589483352086),(1539,1080992561818869790),(1540,1080980472493310064),(1541,12215124031),(1542,7969961829223346929810),(1544,968374535332282392),(1549,139104932954293),(1551,136905372663977),(1552,9298262528113656627335),(1553,1053939631262097546),(1554,35737819283481),(1556,8892357580805304238225),(1557,14765670557),(1560,16913465473),(1562,15368659031),(1563,136349643120727),(1564,136353804386393),(1565,963883580156223566),(1570,1117021362663121002),(1572,1135039055748030576),(1576,133605092581515),(1579,62129386946608),(1580,7121262966551994310710),(1582,927841582420713487),(1585,292760367212609550),(1586,4353895520541424107599),(1588,1134992876326101023),(1589,100067303096374),(1590,100067302817846),(1591,9298194954321929101383),(1593,1053941280395296874),(1597,9298276032309361516649),(1598,1135035758622498832),(1600,136905574195431),(1605,9150639029324163661929),(1607,9150688575523980214422),(1608,819740354534367366),(1614,118761685377159),(1616,1035933479626268736),(1619,1026921332368310440),(1626,128655746220065),(1627,129208052138062),(1628,16711819465),(1629,133605160050823),(1630,14765605021),(1631,1089971177462759487),(1633,70727916394618887042883616),(1634,15772303499),(1637,1026921331898507399),(1638,1026919682631098536),(1640,563012083009577008),(1641,927840490828922958),(1646,1139516820812062783),(1649,8486430115490425069607),(1655,216198623187427345),(1656,139104933011688),(1657,4353895519991131004953),(1662,16173744174),(1664,508957340729876511),(1665,1035926881885814886),(1667,9150620988537844391975),(1668,70376932425790),(1669,1094500068206264470),(1670,133606300901577),(1671,126456051982451),(1673,576527829425438775),(1674,3800421135787424604191),(1675,299617156619161784526542594073),(1676,544999334170386519),(1678,355810761995763743),(1679,873798945037435014),(1681,516143),(1684,16711983320),(1690,14942425704639981224002),(1691,15053106169082238533698),(1693,4169428061659701846030),(1694,1925259),(1695,1135024762164027481),(1699,106114684526745),(1700,136905506881717),(1705,1035941176207663182),(1709,1053968768856678506),(1712,9150621006130567921726),(1720,1135043453794582643),(1725,3800470679781707800623),(1728,391843957598208031),(1729,950327147246575638),(1731,508957340729597977),(1732,1080990366620901488),(1735,126456051982423),(1737,8855364996965287247904),(1738,8855473062466562695215),(1739,136905372786904),(1742,8892357563211104788625),(1749,131955220422686),(1751,873798942822842502),(1752,1080963428250927248),(1759,9335137996364538454189),(1760,292764765326147615),(1761,35737886392351),(1763,69520835551190734189486122),(1764,113260100632654),(1767,1094481372414820486),(1769,3800385093794521276447),(1770,1121528812796190873),(1771,614087779435331775747003375647),(1772,1117025762320244814),(1773,69517699032671230961770526),(1775,66800826302568819349110920),(1776,8633859946850014077069),(1779,1135039063197180016),(1780,16308936858),(1782,9298240005716868702286),(1784,126458199982199),(1785,133056343752823),(1786,4722659249833994739744),(1788,1080962878159519856),(1792,76473745596113478644940969),(1793,136905507012789),(1795,1094481374361133190),(1796,69520835551190734189494319),(1797,8633945489401927565418),(1798,4464643547224429158422),(1799,138552290582606),(1800,1139544862251368629),(1802,873794546454118534),(1803,16913399937),(1804,138548935098401),(1805,138554169581598),(1806,8855473083357954695207),(1808,1053968764628787306),(1809,100059920646177),(1810,113259361976353),(1811,1139544862251368641),(1812,4868288397835182769109429019312264),(1813,1139544312495554741),(1814,1139547611298709656),(1816,16308953227),(1817,1117024661198004336),(1818,1035927980054863896),(1819,10470228001),(1821,136355683680375),(1823,4353895519991332724758),(1824,16308953238),(1825,8486466144289054720050),(1827,1135020366264770638),(1831,580990743364321294),(1835,10201727009),(1843,132504104444049),(1844,136355684073591),(1850,15052993573043099418649),(1854,1117012018358452376),(1859,138554707419259),(1863,1117024656970113136),(1866,12953395345),(1869,1080990362393010288),(1871,1089997567486255182),(1874,15771721821)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577227 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e45f988cd0041 0x1654431809d1c1e 0x26ec0488593170a 0x6c58586790842) (w 0x82e10181df03ce 0xb744dd80390621 0x9a404f820b1862 0x80c0ef81e70432)) (q (w 0xc4413384068073 0x84a04fc2031616 0x82e0ef81b30b26 0x8945c886790121) (w 0x3474707409183be 0x1a5c3548595048e 0x1bdc048809d039a 0xa8c15282870b26))) (q (q (w 0x199433089bb0416 0x7a40c3820305fe 0xbf461885a700ca 0xe60ef8039013e) (w 0x6c49486790d5d 0x2c7400140918406 0x1bdc04e83411722 0x149429c892108be)) (q (w 0x233424389bb0b26 0x30c42d382030e7a 0x9c025409d8cf2 0x12e22d812913f2) (w 0x12c23180dd0901 0x12940a2858102fa 0x4cc5e880a70526 0xc441318267017a)))) (q (q (q (w 0xb7416c81551376 0x27410188fd1616 0x3d401080e501c2 0x51c0ef80910072) (w 0x80c00d81e700ca 0xf3a025c9250073 0xe40ef804b1616 0x19e43f240398406)) (q (w 0x2522025c2030036 0x164c68340658b26 0x2761178e4e8123 0x383a04fc3110405) (w 0x165415940dd8b2a 0xf3c04780dc8253 0x164c10981b307b2 0x12e1e7804b0072))) (q (q (w 0x8206ec6651311 0x178400141338992 0x51e2de8bc0828b 0x1920e6c08f1249) (w 0xe400d892901ba 0x19602582031616 0x19201cc0390139 0x80c0258b0b039a)) (q (w 0xe404f404b8252 0x137c2e481448073 0x1a046fc40658812 0x3760258950813b) (w 0x272094c6810a8d 0x736101825b04c2 0x17ac01c81290622 0x80c02580dd1c2e))))) (q (q (q (q (w 0x12e340885c8073 0xe206ec6811029 0xd0453541298b22 0x18c40f0809c83bf) (w 0x15f42bd8b430522 0x37470b803909f2 0x2d0c70040dd8252 0x8b421d420b92aa)) (q (w 0x37432b85f9039a 0x12c0d9809f045e 0x6c12485990b36 0xe40948e170406) (w 0x80c0948e17003e 0x12c2c889508097 0x165c4a840398072 0x12e3328039144e))) (q (q (w 0x27e332803919f9 0xe451381ef0359 0x2ef42f5809d0cca 0x2c2c3328039144e) (w 0xa42025c2030096 0x1674025409d9686 0xe63328039144e 0x385a025c5db0005)) (q (w 0x2fea01cc09f0072 0x27e00d87d318b2 0x342206ec1951061 0x22fc00041298072) (w 0x656008800b005a 0x1cf20d6c2170005 0x20a20e6c7350c6e 0x216a101c8310c6e)))) (q (q (q (w 0xd2463782138c6e 0xe456842178406 0x8b601c856c844b 0x6260c481851699) (w 0x2192123c0390999 0xe46b042499916 0x96c13080bc84d3 0x334c0478a62850f)) (q (w 0x96e12d8ba68523 0x1cb20acc1591055 0x121c0ac870b1162 0x2a1c131826108c6) (w 0x9d627282748527 0x20ac13a8e2b0725 0x17c47018c810a4a 0x185c010829319a6))) (q (q (w 0x6c3e98d5311ca 0xa4e01c825b045e 0x14fc13a85250725 0x380c6a48385033e) (w 0x23c11787750072 0x14c40cc42b38526 0x38aa17ec01b04ce 0xbf429f82b304ea)) (q (w 0x2147018d49070a 0x6c480819f0526 0xa4213ac293011e 0x2dac38e429184c2) (w 0x33c44e581590e2a 0x6640f082630b32 0x21412d822f0e22 0x27c149808f11fe)))))) (q (q (q (q (q (w 0x9d4148801b04ea 0x23c35d409f84b6 0x27c00186110fa6 0x23c400409f8036) (w 0x15ec04e41598ece 0x69c2f58c1b003e 0x664391877a8333 0x56410c801b125a)) (q (w 0x1c8c0cc883084b7 0x24b40ac825b011e 0x27c00d821904ce 0x45c519425b8006) (w 0x9d658588310c6a 0x21401987030e45 0x2c2c00d821904ea 0x96c10c8db1013e))) (q (q (w 0xe40c6425b8006 0x166467182a2831b 0x394162818d0002 0x24b43b4882f0e5a) (w 0x10b20c6c2190036 0x1de43908dab08f6 0x6c62e818d011e 0x96c04f815502f6)) (q (w 0xa04fcba704ce 0x9e4001418d8836 0x99e2fa800284b7 0xa13ac5d90005) (w 0x177c00142798bba 0xa4e45f80028523 0xa159c5bd09d5 0xe418642fd8ba6)))) (q (q (q (w 0xa0e2de8282861b 0x135a1b5c03909b5 0x17b400143938072 0xfce2f98002879f) (w 0xa200c0390c45 0x16f421144078832 0x106e2ea80028833 0x16aa210c0390b5d)) (q (w 0xe426c44238072 0x9f613e8002884b 0xc22140c2810005 0xe446b43098072) (w 0x10ee2de8918885b 0x271223dc5bd1229 0x16f4274448f8b7a 0x13362de89ac897b))) (q (q (w 0x2b3226aca2f0005 0xe43c344d78072 0x136e504800289b3 0xa270cb170005) (w 0x2a3c00144e59012 0x13ae43c800289d3 0xa27cca7b0005 0xdbc001450f9522)) (q (w 0x145e5bf800286df 0xa298cad70005 0xe455e45398cda 0x151e5c880028a7f) (w 0xa2a6cb5b0005 0x16f45dc45619712 0x15d648e80028adb 0xa2c0ccbb0005))))) (q (q (q (q (w 0x16f465f458d8b52 0x169e57d80028b4b 0xa2d4ca4b0005 0x2fc400145ab9662) (w 0x16c62de8c208b5f 0xa2dacc510005 0xa5c00145b7952a 0xdde1bb8002852f)) (q (w 0xa2dccd0b0005 0x16f457e45458a8a 0x170668680028b7f 0xa2e4cb5d0005) (w 0x14bc00145cd9206 0x173e01c8df48a5f 0x37ca2e8c5bd166d 0xe45a845d38b7a))) (q (q (w 0x176601c8be68bab 0x39a22edc5bd1d0d 0x16f464745dd8b7a 0x17862de8e9e8bbf) (w 0x276a2f2c5bd1bb1 0x390400145e78b7a 0x14e01c80528bdb 0xa2f7c03915ed)) (q (w 0x16f42bf45f18ce6 0x17ce2de8e3a8aff 0xa2fac0391719 0x38c400145f78f86) (w 0x17f670380028bf7 0xa2ebc5d70005 0x283c00146099b9e 0x57601c815c8c3f)))) (q (q (q (w 0xa132c2650005 0xe42a746219246 0x188e01c8b768a9f 0x20d202bc0570005) (w 0x16f41ea46258072 0x16f401c830e87ab 0x16162c28002861f 0x34a155c2ab0005)) (q (w 0x16f400040d38b7a 0x7160e280028003 0xa313c5bd0e99 0x2e4001447d88fa) (w 0x18a648480028173 0xa2ffc5bd0bfd 0x16f41ce462d95be 0xe8e1d18002873b))) (q (q (w 0x1372276c4ed0005 0x6ec00144dd8072 0x46608c80028377 0x344a320cde90005) (w 0x17a400146478072 0x192e50d80028bd3 0x238a04bc039012d 0x16f4350464d8072)) (q (w 0x154e2a980028c9f 0x5ba2c4c5bd0b11 0x228c001416f8072 0xea601c83a88cbb) (w 0xe62de80390295 0x12820a5c4110005 0x352400144118b7a 0x27e2de809e8007))))))) (q (q (q (q (q (q (w 0x1052250c9ff0fbd 0x385416e42f385e6 0x184409444158ac2 0x16f668781288ac3) (w 0x109232fc18d17c1 0xdc4211466187ba 0x12941c943718842 0x19a659c87d28ccb)) (q (w 0x19b63a8815b0ee5 0xe4a338c6750fc9 0x118c332467388c6 0x19ee18987cc8cf3) (w 0x19e433ec15502da 0x55433c467f8e8a 0x2ef42d246799816 0x19e44e9892d0b66))) (q (q (w 0x302c0aa84fe8b4b 0x16963a285a50fca 0xc4411789ff05d9 0x86c2d9865b0ace) (w 0x1f8c33f892d00f6 0x2e74176407b8b4a 0x1b2c0f387dd060e 0x196c26685671482)) (q (w 0x1ec33f86710cb2 0x1ec33a421b8fc6 0x2ce463642ed8fc6 0x167400045a588c6) (w 0x121c71b85a48ce3 0x174210dcc6b0436 0x196c4e98bbd007a 0x169657f8000807b)))) (q (q (q (w 0x274c4de828315a5 0x1f643e88b4315fe 0x1a062cf8d0e8cf3 0x19bc10d867f0cf1) (w 0x118c243872702d2 0x167c3e941698e8a 0x1a0e1f08b390cf3 0x1f8c03d85990071)) (q (w 0x2c44382468982d2 0x2a840aa816b0fbe 0x1d1423182ef0912 0x1644250416b8fc6) (w 0x68c18887a3045e 0x196c26682950ace 0x1f8c0b587e50cb2 0x1644000849682d7))) (q (q (w 0x120439389c10fbe 0x17cc3f187d10fb2 0x166c01c42ef8f9a 0x149c62b83e70fa6) (w 0xbbc58687df0476 0x1f340b682ed0fca 0x1f8c34487db02d6 0x19fc10d8a2702d2)) (q (w 0x364a0b4c07b0e8a 0xcd473e416b8b22 0x1f8c2c8803882db 0x4094421b80f6) (w 0x1ec177c59b05db 0x12260b480210c1e 0x164c3ed83bd06e9 0x5a4010860f0fae))))) (q (q (q (q (w 0x1b843e9861b0fbe 0x12243e983e30d86 0x12a425687cf0fae 0xdac3ef821b0b22) (w 0x1f4a10dc74508c6 0x118c10d8b3905de 0x5a4010860f00f6 0xe4a03dc7450cfa)) (q (w 0x1ec3a284630cfa 0x5a633a87e280f7 0xffa10dc4a50849 0x6341d88a350b22) (w 0x19ea177c5f706ee 0x4a21bac1551c46 0x32f21d8c3c7022e 0x18f409444898736))) (q (q (w 0xf3c2c988bc8943 0x185c01086110b1a 0x33ba254cbeb0536 0x189438d87790122) (w 0x974126840d0c3a 0x129414d822f04be 0x162c5ba40918976 0x16ea126c82f0e36)) (q (w 0x20bc12683fd00e2 0xa6c01087c910c2 0x160c2c985970b2a 0x1294066862480e3) (w 0x244038801f0976 0x694477829b0042 0x64419c85f480e3 0xb74206813d1c12)))) (q (q (q (w 0x1874117825f0896 0x16ec2ca859705e6 0x107c2c980c71b7e 0x6344f485c106ee) (w 0xa6c4778beb00e2 0x160c0d2819d0346 0xbea038c4b70976 0x1edc3b381b31346)) (q (w 0x4742cb880d1256 0x2bbc07084910b26 0x13a425481a513d2 0xc9c19784b70b06) (w 0x268c073409180e2 0x8454085e3003e 0xa6c038881b0122 0x4a2038c4030952))) (q (q (w 0x1c2048c2f30952 0x242038c5830b5e 0x2048c0710bce 0x1c404880e78b22) (w 0x2461d5856e80e3 0x4760078015113d 0x1bba126c019063d 0xc4c066425d82b6)) (q (w 0xdd4332425f82aa 0x1c146ce80b08537 0x1f641f383e90fbe 0x165455087de85e7) (w 0x1f6c32d8559146a 0x5b424885c10a46 0x118c2f182650fc6 0x16342fb84eb0a2e)))))) (q (q (q (q (q (w 0x4f42a680fd005e 0x19bc0c68461093a 0x6341ba8c2b0e8a 0x1602017c4eb08c6) (w 0xdd409e854d0ce6 0x118c14d431f894a 0xb721fec5810537 0xff43c0840d8b6a)) (q (w 0xc7e18f841f0502 0x1f4c1db82f309ad 0x118c28b88a7067e 0x16041ac835f004e) (w 0xbc09e854d0cba 0x14e418f85f7093a 0x1f643e88375083e 0xe7c0b5402f831a))) (q (q (w 0xdd42c084630bee 0xbcc34186f685e7 0xbc1ba858108c6 0xe5c28d836485e7) (w 0x9e41bc843d067e 0x31406584610c96 0x127403382f30f02 0x6343ec87d10bee)) (q (w 0x31614d8067805e 0xbc0c68ab712b1 0x201c3ef40c5818a 0x129406287d317d6) (w 0xbe1ba802f00ce 0xe5c03d84b91979 0x3162ca87de80cf 0x183c2f98b430041)))) (q (q (q (w 0x9e609487d90fa2 0x118c14dc37509cd 0xc7e2cd800085e7 0x12ec32d8a4507a9) (w 0x1ec58f830b125a 0xc7c0b5427984f2 0xdd423182790002 0x4e41cd8b1a82d7)) (q (w 0xcd403d87d90002 0xbcc33c427982d6 0x172c57f83bd05e7 0x1f5c258842f084e) (w 0x1ec1d3813f0f9e 0x118c1c987e502d6 0x1f7a1b2c27906ea 0xd941f883e3096a))) (q (q (w 0xd961ba846306d6 0xf9c1f043798d02 0xde414d87d287ab 0xa6e23183651a1e) (w 0xa6c3d88d2302d1 0x5ac033866882d3 0xd96231837500cf 0x1f7c2c883e10779)) (q (w 0xf243ed437986ca 0x5a430d87dd07c2 0x1b3c69a86e106f2 0x3143e983e3065a) (w 0x129c3eb836b06ca 0x9e41ba84630726 0x1f3c0b583a70536 0xe6c2bb83c482d3))))) (q (q (q (q (w 0xfa4382807902d2 0xd943ef80c50fa6 0xe4c1b584a507ba 0x5ac03d837508c6) (w 0x5a41f08d0e82d3 0x19e1ba846300ce 0x12fc01e817702d9 0x1ec605830b0b66)) (q (w 0x1f4a01ec06702d6 0xbcc687406787aa 0xf601e82790252 0x1dba03dc3e718ad) (w 0xf9c68184c9011e 0x20942cc8793144e 0xabc2cd858d0b3a 0x69c0d084fb09ea))) (q (q (w 0x5a642685b3034a 0x5a20b5c1e70695 0x23f442c416991fa 0x5a60b488490c6e) (w 0x1ebc31b85911091 0x69c0d0816911fa 0x30d46324169834a 0x164c2ca8d03104a)) (q (w 0x10243ec87930c2e 0x69c4a585a90b1a 0x69427d81a109ea 0x5a60b4869c84f3) (w 0x9e42c98d030c1a 0x9e60d381a50342 0xa6e3ec860b132d 0x209428a898b1a51)))) (q (q (q (w 0x183442a88450b3e 0x13ec27a85a90c0a 0x5a414d8279109a 0x2a8431f84d282d3) (w 0x16644128d0307ce 0x7542cd88550c02 0x18a44a588490bae 0x5a400d82af0c6e)) (q (w 0x6940d088fd0f5e 0x9e64268129034e 0x6840b4801b1775 0xa6a157c1a7034a) (w 0x9e214dc1690036 0x4a213cc29b055e 0x1644424829b8c6e 0x340c30a88fd0f5e))) (q (q (w 0x69c0d081a50b26 0x9e42cb87bf05f2 0x5a60b4801b0fb2 0x1b1c12282a90249) (w 0x6862148584824b 0x49422641a5848a 0x102407081a504b2 0x26e04d876b0192)) (q (w 0x26a092c23b0845 0x696209809b8b3e 0xf1c08b843f0ee9 0xe8436341a78ec6) (w 0x26c064845306a2 0xd8c1638096848b 0x1db437e859b0ee6 0x30443b1875b0eca)))))))) (q (q (q (q (q (q (q (w 0x69c3ba80ff15b2 0x168c513801b0b2a 0x25e1e381170136 0x69e04988a907b5) (w 0x1b1c0d28245012e 0x26c229835108ae 0x25e0b480c9064e 0x22a421b862f00a5)) (q (w 0xc9c2ca83db0b3e 0x1612029c16906a2 0x1b5404dc1290c1a 0x45c02980930b3e) (w 0xd442a580c9078e 0x3fc05c405388a6 0x1772049c45306a2 0x4a40d5859f0396))) (q (q (w 0x152c1e38117129a 0x168c51382150126 0x6c1e381170b2a 0x24e03f809700a6) (w 0x12541a88327054d 0x79c050806d00d6 0x8541ee8081024e 0xc9c1a88daf0036)) (q (w 0x2a5c0e5406b82e6 0xb3c38d8cb90c62 0xc342cf806b0df2 0x3241e3811702e6) (w 0x85407f8453012e 0x26c3f9406b8036 0x167c2d18a2700d6 0x14c049859507b6)))) (q (q (q (w 0x152c00d83c7022e 0x114c1a88daf0742 0x9a2029c0c9064e 0xf1c08b81070552) (w 0x1ae029854b0192 0x24f436a86130a51 0x167c064806b01f6 0x1b60b481a680d7)) (q (w 0x14e02981a100d5 0x1ae02984570341 0xc403583271b5d 0x101a029c0c900a6) (w 0x37c41d8406b85da 0x386c09440818002 0x18dc0d8871c8127 0x219204bc1290176))) (q (q (w 0x1f7438a885b1066 0x25e5138093012e 0x4a204dcd3f10ed 0x1ac45440a1805a) (w 0xc9c035c3c7022e 0x10e409640b982d2 0x48c09641078866 0x554010840901c2)) (q (w 0x32408681090046 0x340f080408247 0xcfc09180d90236 0xe5c5b28211020e) (w 0x2e41ed80af016a 0x42419381550122 0xc42cd80230012 0x37c4064810d0052))))) (q (q (q (q (w 0x360b480530b3e 0x241ed852b11bd 0xc9c03585a30b36 0xa4018859b0046) (w 0x167c6f880c9021a 0x25a020c16900a6 0x4a4016841b0cb2 0x167c24983c7022e)) (q (w 0x1962035c5950b46 0x4a4016841b0436 0x1ac1ed83dd012e 0x168c2cf8df10b36) (w 0x2042ca83c7022e 0x34020859f0b36 0x32408680290062 0x167c2de400d80a6))) (q (q (w 0x402983c7022e 0x36006859b031a 0x1f943fe853f0e79 0x7344d087f48053) (w 0xc66f380bb0c6e 0xcfa020c7f11be1 0x5a4240405382d2 0x2060b488ee80d7)) (q (w 0x5a05cc1691169 0x5a4009401782d2 0x3260b48b048027 0x2c0206cc1691685) (w 0x5a427c410782d2 0x4360b488808213 0x2cd208bc1690a1d 0x5a45a3411b82d2)))) (q (q (q (w 0x42e0b4810a8247 0x133a093c1691351 0x5a41eb412d82d2 0x6860b48bb682e7) (w 0x332a0d2c169194d 0x5a44f441a782d2 0x7860b485b68363 0x3332108c1690b71)) (q (w 0x5a458d421b82d2 0x9660b4898c848b 0xfda134c1690be1 0x5a46ce427982d2) (w 0xabe0b48c28854f 0x22a2039c16900e5 0x5a404c42ed82d2 0xbce0b483948133))) (q (q (w 0x52a08cc1690231 0x5a404e414b82d2 0x5a60b4824c813b 0x71a126c5e304e9) (w 0x69c0e542f9857a 0xd7219fc1a3065b 0xa3a1a8cab7001a 0xd763ff831d0636)) (q (w 0xc6c2cb88890f69 0x164c40586150642 0xc8418d888886c7 0xd9629284228643) (w 0x202c2cf887f0ffd 0x204c18e831b0642 0x21fa190c7b506c6 0xde63ff831d0636)))))) (q (q (q (q (q (w 0xc8430a880b0b3e 0x204a190c3631026 0xc821b1c36306f2 0x1f3a190c3630b46) (w 0x41a1b1c3210b0a 0x40c26d43798966 0x164443f8812872b 0xc6c2a580010ffe)) (q (w 0xc843e78363063a 0xd8c405860d0252 0xc843e7801b0b66 0x1d941ae859f0637) (w 0xc742d087b4863b 0x1664000431b8636 0xcfc1e8821a863b 0x23c05582dc8643))) (q (q (w 0x166c41886350ef6 0x42ce8a270366 0x1f9418e88630cd6 0x327428240ab8c6a) (w 0x34c38e83c308be 0x79c117823d0aca 0x43358221043e 0x218c0d984bd08c6)) (q (w 0x14a069c635063a 0x117422f841306b2 0x3124231881f01a6 0x18d42cd8831011e) (w 0x19ac000859d144e 0x12640ef845a81a7 0x23c23180d3071a 0x1674513859b1062)))) (q (q (q (w 0x18d43bd866b0002 0x14943188c7a81a7 0x38415285c50a16 0x2ac09d88d901a6) (w 0x31242ce8a270366 0x118c00086670cd6 0x18d43f2831d10c6 0x2ae0008d3d01ce)) (q (w 0x23640818a7508bd 0x18d40008bd701a7 0x77e23180ab0ca2 0x19440ef813d01a5) (w 0x2ae31a84630156 0x164400d83450099 0x40c3388a27011e 0x4ec09e88d90ef6))) (q (q (w 0x152c41880010cd6 0x1246b8404d8c6a 0x189c0fc82cf05c2 0x408180ff11b2) (w 0x13431a801b0ffa 0x69c0c740d38532 0xb740efc1f903e6 0x207c14c80d30562)) (q (w 0x13602680010c6a 0x45d285911891 0x13431a801b0ffa 0x18d400d87fd02ca) (w 0x19ac11f86350ef6 0x176c624404d8002 0x20c40558e191672 0x4e431a8001073e))))) (q (q (q (q (w 0x17fc2c740d385ba 0x42df804d0bb6 0x386459c423d81a6 0x3124244859b1062) (w 0x18d40558591077e 0x8f406980010b7e 0x6cc2cc88628157 0xcc335822081a7)) (q (w 0x2ac0fb8a2703ce 0x34c31a866b0002 0x433581f7144e 0x18d402687e50156) (w 0x1362cd88308067 0xce00086350066 0x1b1a055c4930361 0x117c3248359011e))) (q (q (w 0x19542ef80d90192 0x156420889bd014e 0x16740558a270ac6 0xe6c19280330cd6) (w 0x2f2055c001073e 0x2c40bf8261013e 0x1f403f8ba716e2 0x2f61f28ce2813f)) (q (w 0x3261a7808f0601 0x34e0298413024d 0xe2c06c856d013d 0x270c19c8359007e) (w 0x34c5d3800f1186 0x289c007859b15fe 0x231433580010b3a 0x1e3a01fc0330156)))) (q (q (q (w 0xfc363808f0b36 0x2ac4d5859d144e 0x2fa01fc0010cd6 0x2ae363878f0b3a) (w 0x372426381371355 0x166c04781590f1e 0x26ac0638136817f 0x289c05f86c70276)) (q (w 0xfc000866b0b3a 0x97c330809e817f 0x158c462849f094a 0x3f401182dd03e6) (w 0x166c335859d144e 0x457f803f017e 0x43460640d38066 0x196c09bc495013e))) (q (q (w 0x3c00581f30ab6 0x166c07e80230206 0xfc05f859d144e 0xcc0008aff0cd6) (w 0x4da0fbc0d30272 0x18c406441378272 0x27c1ff838106fe 0x4dc20881571272)) (q (w 0x34c09c81f70bfe 0x2c019859115fe 0x3f40118103001e 0x166c335859d144e) (w 0x8e000803f017e 0x8a01fc9d50505 0x3022011c0011a7a 0x1e3c1d483e70a22))))))) (q (q (q (q (q (q (w 0xc9c19983310b36 0x16fa04fc00f065e 0x15f40808a7513ae 0x4f401980010bfe) (w 0xf6205fc00103e6 0x105c06840c986da 0x34e00c811c81a3 0xa8413585990059)) (q (w 0x4f40c841018c16 0x84423080cb06c2 0x32e488802d031a 0x24b208ec8bd0759) (w 0x6c66e41378036 0x8209bc1370616 0x4dc2d9415788f2 0x4a20fbc22d026f))) (q (q (w 0x4dc112422d826e 0x4a408f836a844b 0x4dc14d411f826e 0x8f609b82a08253) (w 0x200a11fc4a50c49 0x9f401642619a7a 0x9842f6429b8002 0x98415842a18536)) (q (w 0x2fc16e42cf8536 0xb3c0df810b03be 0x205413d8d1f04e6 0xab4150829b1a7a) (w 0x1dd205fc29b04c2 0x5ca0efc75302b6 0x5ce41d841d1006 0x1afc6c48e9b04d1)))) (q (q (q (w 0x5cc3ef42618276 0x4ec00886110c1e 0x64005860904c2 0x1dd20b9c13b0022) (w 0x2c304426182be 0x9a6008813b0032 0x28213dc137061d 0x4dc06781730b36)) (q (w 0x5cc2c4822c8143 0x28609d80a104d2 0x2f820b9c0f90361 0x44050813b107a) (w 0xb6c09d82dd019e 0x3a6c11640a18276 0x6c609b8d16819f 0x87a134c0f908b9))) (q (q (w 0x4dc10e421f826e 0x88609b8220843b 0x132a150c1370619 0x4dc15142cf826e) (w 0xc0609b83088547 0xa9214fc137053d 0xc6c0f542a5826e 0xc2618d868c83d7)) (q (w 0x81a003c31b000d 0xc6c36142078636 0xc3618d88fa8617 0x25ca187c137144d) (w 0x4dc1a143318636 0xd0e09b895c8667 0x24ea028c13700a1 0x34da1a7c1370636))))) (q (q (q (q (w 0xc6c078435d8636 0xd8e18d85d881e3 0x10121d8c137092d 0xc6c73a43bd826e) (w 0xf0e09b854e877f 0x94a052c31b0149 0xc6c26e4253826e 0xf1609b86468637)) (q (w 0xe21e3c1370985 0x4dc0494039826e 0x25e09b80968127 0x15821e4c1370941) (w 0x4dc05543d5826e 0x40609b81008157 0x1ba209bc1390c3d 0x76c20643d78142))) (q (q (w 0x76c10843e187ae 0x17dc1dc8dde87c7 0x136438b817b0796 0x118c32e881500d6) (w 0x9c4fa882b0b02 0x2d8a013c18d08c2 0x1294084865907e6 0x2054232839310e2)) (q (w 0xf842c08463031a 0x21ba013c3e1004e 0x12940848659172a 0x1cdc232839310e2) (w 0x77c231802701fa 0x1f7c40a87530b02 0x1dd409c83e10036 0x77e135823c804f)))) (q (q (q (w 0x129439b82610725 0x84424e846301fa 0xf84013818d0b02 0x634332849c804f) (w 0x9860b2858108c6 0xdc08a81410725 0xde0b282bd01ca 0x92c12885391bf1)) (q (w 0xdb405986f7061e 0x1c5c09083b70736 0x136425b82ef024e 0x20ac1a0836110e2) (w 0x1ac4fa846116da 0xdc39b833901fa 0x205413081390ea6 0x118c32e80270fee))) (q (q (w 0x279c1ca87df0b02 0xc3a013c775031a 0xd041478037882a 0x1dd4082806b08b2) (w 0xe341d0861f1056 0x1ba425189f70b6a 0x205401381db07c6 0xc3a013c0a1031a)) (q (w 0x181c4f240b38b46 0x48630b82a4822b 0x188a0a0c6071c19 0x181c0d841db82be) (w 0x92e6c7840a8363 0xcca0b8c46d02e1 0x9ec41d426199a2 0xcce2e9822c85df)))))) (q (q (q (q (q (w 0x2641b0c5dd0459 0xab42a582dd03e2 0xe84556859f001a 0xd8204cc585027a) (w 0x9e42cf845f01b2 0x2ab446e833d001a 0xe8400a8429027a 0x26604c85850a96)) (q (w 0x1d8c3bd838f0e7d 0x2642cf8096871f 0x8b204bc6170b46 0x25c02083958176) (w 0x2641d0859f0946 0x411640978b36 0x8ac1e5cd0f076f 0xe8404b80210b3e))) (q (q (w 0xf6a04bc59b0132 0x10d400682791186 0x17ba13cc49f0946 0x188409583e1986e) (w 0x2e845cf837d07c7 0xf8a1f2c39d0042 0xf6c1bf83830702 0x9e4010839d07ca)) (q (w 0x3425d80810302 0x25c251849f0b3e 0xe8400880150012 0x8b204bc56f0132) (w 0x165404b41819a1e 0x1042cd83b6812f 0xe8425180990b3e 0x2e8408683da84f3)))) (q (q (q (w 0x189431782568703 0xe04116801d0836 0x2413c818d0042 0x127c25285950b36) (w 0x26400a859f0082 0x25c1d583a10946 0x25e1ea83748083 0xcd417680e31305)) (q (w 0x8ac004836706fa 0x128c203806d0b3e 0x541d0804104f2 0x8b4018802881c7) (w 0x5e40ba80b1045e 0x5540108d8f00de 0x165418780e30982 0x127c04c85a30b36))) (q (q (w 0xd9c1be833505da 0x1b42cf822b0012 0x10413c84a3080e 0x2592014c0150742) (w 0x7411640319286 0x846c7817f0062 0xc40bd83e08063 0x84251840707ca)) (q (w 0x127c25d822b06ce 0x5540958e368063 0xa425d86210062 0x1b41b38b9f06fa) (w 0x167c00684070702 0x9e411584a3093e 0x54004859b0082 0x251404c83a10022))))) (q (q (q (q (w 0x9bc1524029827a 0x1060c6849c8063 0xc3a036c60d0459 0x11c43bd40998b3a) (w 0xc2c37040e39082 0x22dc11641798a5a 0x95e54487f682ff 0x1dd2137c597061d)) (q (w 0x1dea13cc71702c6 0x3d415241e383c6 0x164c0e5854085db 0xc2e191832f0a46) (w 0x56418581ab0441 0xc3c0f3819d0b3e 0xc2e0c9818f0b42 0xc2c2d0859903f5))) (q (q (w 0xcbe4d18d808617 0x23c19ac3e70751 0xc3c374825d06cf 0x16842c988c50f1e) (w 0xc9419386c70b3e 0xf543c0437d831e 0xb545f043818386 0x167c2cc8381028a)) (q (w 0xc9c0c9830b06fa 0x223c0a2430b831e 0xe060c78193064e 0x4e40ac825f013d) (w 0x18e4000859b139a 0x18340c7822d061e 0x27e18586d50702 0x183404f859d076d)))) (q (q (q (w 0x27e18586d50702 0x8b20c7c6350459 0xdcc089430b9be2 0xb3c1508b390512) (w 0xe0e2f0822c8703 0x395a1cec1ab043d 0xa8a1d0ce3716d2 0x168418743ab8366)) (q (w 0xf8e019822c87c3 0x58e38e81630ef5 0xf960c98191083d 0x12e0c981910095) (w 0x46a065c5990195 0x26fc56c80cd0672 0x4e406643f1801e 0x1e40a889bf07ef))) (q (q (w 0xfc4007815500d6 0x26fc56c856f019a 0x15bc07e803b0256 0xfc64df815515b2) (w 0xff648889ef00a5 0x11621ffc8bd0459 0x3e40d64405801a 0xddc0318abe835b)) (q (w 0x5cc08d889f008a 0x634020822b13ee 0x2b641f881550272 0x26fc069856f019a) (w 0x227c09a8be48237 0xfc40aa80770292 0x26fc2b780cd15b2 0x52607f8b4e80ef))))))))) (q (q (q (q (q (q (q (q (w 0x25a0b9c9bf07f5 0x2b640aa837f0292 0x25e08d89bf0ade 0x25c02983b9044d) (w 0x4057807301b6 0x10c0b981f900c2 0x55409a80870026 0x34c2b780cd15b2)) (q (w 0x4e03b811b137e 0x21c00b80430305 0x554009889f0262 0x15bc0668ad907e2) (w 0x342009c077137e 0x10c029801704ee 0x4c407c80d511a6 0x1e444f806b02d2))) (q (q (w 0x34c03b801300de 0x55456c80cd0ade 0x12a009c3f1137e 0xaf415140178336) (w 0x57c51f873480c3 0x1be65a87730cda 0xd742b882b90801 0x11dc1038acf0792)) (q (w 0x211c3ce88690492 0x1ce215886510b6 0x219418981771985 0xd446cb886b1052) (w 0xac62284870b9a 0x1f7403786111ab6 0x20c1d440778036 0xc4c0bd818d0e2a)))) (q (q (q (w 0x365c414886507ce 0x121c3b9806f06a2 0xa5c0dd802480f3 0x18c403c86f7038a) (w 0x9603b83b7090e 0x1e6012803910d1 0x102043cb391051 0x12943a880978272)) (q (w 0x21ac037839308ca 0x34603b822c815f 0x5ec5c388d518e5 0x23c1d483e90e2a) (w 0x14e418785951052 0x1dcc0378597031a 0x27d2069c6f700f2 0x296438a40db81fa))) (q (q (w 0x1dcc00d87dd1066 0x46e069885b10ca 0x35c1f38073100d 0x11cc18686bd09c6) (w 0x21ac057867708ee 0x111c3ee806f108e 0x216c124886510d2 0xf9c103880680e7)) (q (w 0x168c23b84731052 0x211c039863b06c6 0x2194434801b00de 0x1dc08d830f10b6) (w 0x9601280d300f2 0x1bcc039c5b51209 0x2be03c80fd01f2 0x192c5248463010d))))) (q (q (q (q (w 0x2194037818d015e 0x9601280790b26 0x50a03cc00101a1 0x744169828b0512) (w 0x21e07a8d81054a 0xfb41f786b710c9 0x34e0378392815f 0x31cc0fd824f1a8d)) (q (w 0xb740a8820d00b6 0x5dc55a813904b6 0x1e425284af0ea2 0x16c00f886a80b7) (w 0x1acc052405b804a 0x4bc2168087015e 0xb4135841b093a 0x211c51f875101a2))) (q (q (w 0x1dc08782ff00de 0x16c3b9801b0fba 0x11ac43480790c5e 0xe4c23180251072) (w 0x34a057c05b00de 0x4bc04340d380b6 0x9ac20d86b313ee 0x3441d3802d014a)) (q (w 0x211c51f87510982 0x6c3ee82ff00de 0x16c03b8773021e 0x21a431784410b9a) (w 0x1e4012883908d6 0x9605780d308c6 0x192c2c081bb0209 0x16843808d5b076e)))) (q (q (q (w 0x9428e84630036 0x2ce42cb886480b7 0x16e414805b00de 0x16a03bc1df0059) (w 0x356c116405b8b46 0x27d203cc01b0b3e 0x384074883903aa 0xa414982a50fba)) (q (w 0x1cd418388110002 0xc3c42d81b3004a 0x167c6ad87dd00b6 0x1e4016826b0036) (w 0x14740ea8c0c80b7 0xc1c016801b08c6 0x1ca03cc811032a 0x119443540878002))) (q (q (w 0x4e42c087510212 0x2044043865f0526 0x4016805b00de 0x1d42043c02500f2) (w 0x296037813908ca 0x17bc590846717c1 0x20e400f886b014a 0x1f740378079010e)) (q (w 0x16c01287350036 0x216c2c9886480f3 0x20e428e81f71672 0x16c414802500de) (w 0x12bc7338750810f 0xe4c38a88651c16 0x1cd4037816f1672 0x16c414861b004a)))))) (q (q (q (q (q (w 0x18440c68c0c814b 0x118c116801b0fba 0x16c0128899014a 0x1dca02dc079010e) (w 0x1cd400d87dd01ca 0xb1403b4079804a 0x311403c822d00ef 0x9439a805b10d2)) (q (w 0xf52012c01b0fba 0x80c116405b8002 0x21e0f7830e80f3 0x202052c13d04b1) (w 0x2be2e486210a66 0x35ec152826b00c9 0x2f5456440658366 0x34e00f81cc81a3))) (q (q (w 0x217206bc4070c59 0xc245be40e99672 0x61c0c2822081f3 0x201c312882e821f) (w 0x4be23587888237 0x122c091857b03c1 0xfa4041811e8263 0x50e1f4851e8107)) (q (w 0x20e30b80830e09 0x1f4a0a4c2250041 0x1b6a041c6170106 0x315a003c4e3000e) (w 0x10920a8c3e70702 0xc6a0afc3df0956 0xb1c3488169877e 0x16641db416f82be)))) (q (q (q (w 0x61417a87a082e7 0x5ee0478a2082ef 0x1c720c1c591076d 0x8240dc40e381c6) (w 0xb3418189ff18ae 0x11a0cdc5270592 0x38fc41741b98206 0x271c28f41d181ea)) (q (w 0x5141bd819083c3 0x118c25283a2828b 0x3a20c8cb39100e 0x14a074c46b0282) (w 0xa820f7c06b13ba 0x1cb20fdc2bb0486 0x120c31842078246 0x196c2c38cd28413))) (q (q (w 0x424057420d8bd6 0x1bdc2c081448487 0x201c0c88463094a 0x11d2124c18d1672) (w 0x9660c683cf0212 0xf3c084835b0c55 0x954048425b831a 0x97a048c155062e)) (q (w 0x62c00342558976 0x4c1de86b0800f 0x1ac20281ee8317 0x9a20f7c05306a6) (w 0x21469d425f883a 0x1d2c3a986fb0e9e 0x9a628d84ea810b 0x72213bc3c11111))))) (q (q (q (q (w 0x6f418741c98432 0x7d60fa830e837b 0xc3a127c24f061d 0x684187425184a2) (w 0xa2e4b4830e8343 0xc3a14bc2190f35 0x8646f042b997be 0xb1e221830e858b)) (q (w 0x308a169c2190f45 0x25418742ff8432 0xc0e10c84ec812b 0x14aa184c2191265) (w 0x385418742198432 0xc5e338830e861b 0xc3a048c091061d 0x4c358430f92a6))) (q (q (w 0xd6e1e2877086a7 0xde213bc27710b9 0x121c12f4337866e 0x15a4174837084bf) (w 0x20446e810685d3 0x10e406a8418820f 0x35625d8319029e 0xd420a7c3570b5d)) (q (w 0x53c3b4435d890e 0x8b21b1c7630eea 0xcec19b437791ce 0x1b603687f2866f) (w 0xd4a144c28905d1 0x9fc40342e984f6 0xde60c683348677 0x315a104c5330411)))) (q (q (q (w 0xa321bfc23b13fa 0x3a3c11643818c1e 0x1f4c4788b38874f 0xc5e18b822c8773) (w 0xac21dec26b0ae9 0xac62438dd50612 0x20c20b4c15f02d1 0x218a184c74b08ca)) (q (w 0x113c5b340e381c6 0x231455a84bb0632 0x343c18b43198272 0x2e640ad8094862f) (w 0xe342528cbc812b 0x18dc15f87fc82b7 0x107c16a865e8783 0x147c0db88608793))) (q (q (w 0x106c5fe41b79396 0xffc01682d517c2 0xc5c0fa80b3010e 0x85c09743df8132) (w 0x4be05d8e1b039e 0xf2401083df07fe 0x1bdc18b81f50166 0xf3c5fe43df8132)) (q (w 0x7d41e4830a87db 0xcac5f043ef8dee 0x386c016821705aa 0xf7c1f683ef0176) (w 0x7d405983c90042 0xc5c04c86f7010e 0x14e42a9804a85ab 0xc42025c18d0376))))))) (q (q (q (q (q (q (w 0x20bc08a86870342 0x178c1248115904e 0x107c2c6853904b6 0xc2c37b80270376) (w 0x68605983170132 0x49a08acb390229 0x27bc1fe80811656 0x160423181148493)) (q (w 0x16342f1825b0526 0x4f401b41158dee 0xc5c01381150012 0xb418381950166) (w 0x20da004c0990342 0x21841a48aaf160e 0x1a1c08d80e9094a 0xde07a8d8105ce))) (q (q (w 0x10c2074c3b90fbd 0x1dc43bc82d708d6 0x3a401b81158eea 0x84016826b0cce) (w 0x46e24a85c8806f 0x7c01b826505ba 0x26437b81a10012 0x2605982d5062e)) (q (w 0x12c30184e506f5 0xde29c858d031a 0x16042318b390611 0xb7409c813d0526) (w 0x26437b8027083e 0x2405982d5062e 0x126a16ac30b0343 0x10b420484a51646)))) (q (q (q (w 0x386c10b83e7106e 0xb5405d8de70406 0x240d080211be2 0x332004c0990166) (w 0x686009801f0632 0x30dc2358d470ead 0x102410d824b049e 0x7d40438be10c82)) (q (w 0x4e415c8b98849f 0x93e1a98155049e 0x93c04ac13f0129 0xc5c00480b30132) (w 0x93c09481e2849f 0x37c404c806f0342 0x2ce05980090026 0x38643ab86370315))) (q (q (w 0x4c00f8b81012a 0x2e04066409580de 0x26405980950317 0x6f40f240958012) (w 0xdbc122809f0a76 0x10c2b48555071a 0x95c31b813904a2 0x78c0668ad90ade)) (q (w 0x7d410d83ed061e 0x1bc0aa81e7010e 0x2440c540438a8e 0xc5c00480950086) (w 0xd82004c0990dee 0x107c0bf40438536 0xa6c37b804304fa 0xa2a021c0990012))))) (q (q (q (q (w 0x21c190830d0276 0xb64037c0090086 0xb7409e82c6810f 0x10c03780870092) (w 0x2182004c26f0012 0x23c4235877903a2 0x10e45e80210496 0x1bc2037c0e31061)) (q (w 0xd6c3b04087808e 0x2560e6822c8123 0x25ea04fc6370ff9 0x46c13240b38782) (w 0x4ec09e86d481c7 0x261f080088237 0x23a20bfc0e1158d 0x94a041c22d0106))) (q (q (w 0x166c061418b98ae 0x31c00580110cc6 0xb6c00f82830c9e 0x37438e400b8012) (w 0x148431a8c4910c6 0x3a54687822d0066 0x240f9821b0b36 0xb7468783b70016)) (q (w 0x242cd8dc68017 0x51a008c009023a 0x193c5e389d1089e 0x1d8a061c2db0506) (w 0x31e0108a570a0e 0x406ecd0f00e9 0x30e00580090186 0x218c63d850d1061)))) (q (q (q (w 0x148431a8c490fca 0xd2c05e411d8066 0x2f611d82f5043a 0x242cd811d0021) (w 0x30c1e581e70016 0x30e6e380088023 0x28a08ecc5d18c5 0x384035845f0682)) (q (w 0x143417d87290042 0x243e681b3038e 0x1541e640a38a4e 0x51e457800880ab) (w 0x372008c01105b9 0x1420d0c0090016 0xf62028c201133a 0x1d8c0f3831f1272))) (q (q (w 0x2c3e687f30366 0x220dec2dd0012 0x81c32441d1929a 0x28740cb81d1011e) (w 0x746004823b0002 0x5ec17b820102a1 0x7440c28ce30366 0x4430d800b0b36)) (q (w 0x6840de823b0002 0xc7c08e40118012 0x6840de823b03ce 0x4616e80110012) (w 0x6840de823b02d5 0x2400887610ee2 0x166c064401185ba 0x2470e877503ce)))))) (q (q (q (q (q (w 0x343c1db82dd0022 0x218c6e988308023 0x166c3f283450ef6 0x3261e580dd0c6a) (w 0x37613682b5053d 0x2c00480110191 0x33406a8ad88023 0x78c064c01302aa)) (q (w 0x2c00881810c6a 0x2c07381808017 0x4631a81e28017 0x4943998525016d) (w 0x159c1b28632816f 0x66c3f18c1b0bf2 0x3563eb877f0c76 0x68c16982951c21))) (q (q (w 0xc60758030823b 0x1fcc2b3815d016d 0x217400481991836 0x241a382dc816f) (w 0x240478cb681d7 0x1fca0a8c77101d6 0x164442e823b0622 0x5460048151045e)) (q (w 0x40048d1d0099 0x26bc004404d8c6a 0x1a1c091864882bb 0x1fac0cb872d1b86) (w 0x23c2cd801f1056 0x13450e815d0046 0x13600481b30002 0x2e9416b83571835)))) (q (q (q (w 0x166c00f87690ec6 0x1dd43bd815d0046 0x54400480e7009a 0x2c0c080010c6a) (w 0x79c0da8830809b 0x18d400082dd0b36 0x7b4224805482bb 0x1a9c2cd87eb0186)) (q (w 0x1fbc11b82330d2e 0xc4414287f70f06 0xf1a02ac009045e 0x1cdc479802101ea) (w 0x240d985f905f2 0xd4054838a8187 0x4ac02786e906b2 0x3840788485008a))) (q (q (w 0x14c17c82fb0e6e 0xb9c3428021067a 0x1a3c061853d10de 0x8c43d0884b0142) (w 0xa1402a823b046a 0x5440d9819f0392 0x8bc1888215143a 0x166c1c340458012)) (q (w 0x5741888045011e 0x5440d98d0f01ce 0x2c0c080010c72 0x116026822f0012) (w 0x11418885910e55 0x4004804d045e 0x8c07540458302 0x3545d2404d803e))))) (q (q (q (q (w 0x1f34027c7df0b9e 0xf431c8009009a 0x1f32026c6350fca 0x134117823b0622) (w 0x1f6c3b085910fbe 0x2c0c08001008a 0x440c040458012 0x4602281550626)) (q (w 0x275432d855d05bd 0x2c0088255093e 0x2e68783b7008a 0x3d41d285c70549) (w 0x218c3f28c6f0366 0x18d401985210b36 0x4668780090302 0x343c008818f0ef5))) (q (q (w 0x11603284508023 0x1d742e1888b0409 0x87a026ca590e66 0x156c5a940558586) (w 0x66406c85d114de 0x159c0534065803e 0xfac0f384210ba2 0x1346ca87130776)) (q (w 0x338c08d80651a0e 0x164402a8e1d0366 0x2400f802315fe 0xc41a7404d8b36) (w 0xb4411d81fb01ba 0x24e467188230f1a 0xc6047808b06da 0x2182032c0b91309)))) (q (q (q (w 0x8ec0a38283016e 0x217441387f3076a 0x1342cd813b0012 0x2c00881810b22) (w 0xe1c2e28d7a8117 0x22c0d9821f054a 0x1342cd8d0f0012 0x3d400881810b22)) (q (w 0x343c00480310016 0x6042c8804d0b36 0x38a2018c00b0022 0x1ac01d8339193a) (w 0x1fdc37482f90e6e 0x2860048215045e 0x27657f809d0ba1 0x231c051834100c9))) (q (q (w 0x8ec3c2809d0ff6 0x79c2ff807d0142 0x6cc10f8221070e 0xc401080230116) (w 0x166c026859115fe 0x60409c813b027a 0x440058d0f0012 0x60401180548063)) (q (w 0x1dc40d98011003e 0xb42026c0090062 0x8ec0fd82f500a2 0x1442c8877480a3) (w 0x1db43ad854301ba 0x1dc40d9804d0ec6 0xc668780090062 0xb6401f849514dd)))))))) (q (q (q (q (q (q (q (w 0x87201fc01f0276 0x8c01f81e70586 0x1e04004803d003e 0x253a01fc13d0276) (w 0xf42a1804f0506 0x243ef823b0fb6 0x1342cd8c5c809b 0x60409d803f0f9a)) (q (w 0x2400880310b22 0x5dc3c140118016 0x441db4031830e 0xfe2c980119a1e) (w 0x2f3c32d84b700a5 0x9042e881f1041e 0x84104811d150e 0x24116860f0be6))) (q (q (w 0x4401f803d0002 0xfe008859900b6 0x882026c18f0ff9 0xc741ea404f83d6) (w 0x32f43a240558022 0x201c257838d094a 0x1f7c02dc7d30e92 0x2462e85930fca)) (q (w 0x19601f80550022 0x183c01f818f0fc9 0x4403283510042 0x2e02008c055007a) (w 0x1794146403d8632 0x1561ce81ca807f 0x1e12032c1c10395 0x104c17988071d4a)))) (q (q (q (w 0x183412385a50752 0x1fdc3f589390892 0x166414c801b0fe6 0x18c2045c0110012) (w 0x2acc22f82f315f2 0x16944a780d90092 0x1260048023017e 0x1b5404ec60d048d)) (q (w 0x82c05240a18f1e 0x36455982f30142 0x124004829915fe 0x12600885990116) (w 0x22e3f9809d0fd5 0x18ac06c839b0afd 0xcb408185b103a6 0x34f405083d1067e))) (q (q (w 0x12401980090532 0x27ca019c0110b32 0xce41758729034e 0x6e419a841300a6) (w 0x6c3f587fb008e 0x21c0df8ab8808f 0x11c4a781a50532 0x34f4011856d0b4a)) (q (w 0x166400880330012 0x166401985dd045a 0x8c05f822c8047 0x166401985dd0022) (w 0x166401985dd07c6 0x2a2c2478b408047 0x1fac49c83351672 0x16fa019c01b0fee))))) (q (q (q (q (w 0x7cc2be855116b2 0x253c51880aa808f 0x441968d1f0012 0xcb468f82ad07ae) (w 0x2469e8033008e 0x2432019c0110046 0x21c44188841011e 0xccc31a803310c6)) (q (w 0xce01185990012 0x1fac3fd85ad0fd9 0x30e41d740478fee 0x9cc68f810b1586) (w 0x2469e856d076a 0x11bc4da8d188093 0x20bc410846b0726 0x2411d8049104e))) (q (q (w 0x2c1a023c01b008e 0x12668a8503047e 0x27616482e30601 0x20ec3e0804910b9) (w 0x24023882b10de 0xcc01185990022 0x166401185d3045a 0x20c404d8b38808f)) (q (w 0x11c11686351892 0x166401185d30066 0x118c1bf87788047 0x1dc43b48b39088a) (w 0x1d8c3ba823b0b32 0x36ac00480110036 0x2cbc3c240238046 0x2ce42318a19014a)))) (q (q (q (w 0x10ec11640338036 0xcc032847a808f 0x1fac02382470116 0x72a019c0010036) (w 0x12659c84630352 0x258a032ca9305e5 0xbca04dc0090092 0xcdc040878f041a)) (q (w 0x82427b8299014a 0x26c00489630566 0x208204dc0230022 0x258c04d80490702) (w 0x4401180330002 0xdcc0bc40498012 0x315c215856b03ae 0x2e941b584250c9a))) (q (q (w 0x1814434885307ce 0x13f411d8001045a 0xd84000803f807e 0x2400880330092) (w 0xf5a019c0230002 0x29419b808100ca 0x13dc10485eb1bf2 0xbbc159800912c6)) (q (w 0xcc01180010022 0x8c0008033074e 0x2e0403487848067 0x129413f89bd197a) (w 0x2ce42318b2f100e 0x23c02a40498036 0x2e92032c23b00ab 0x1a611d85cf0512)))))) (q (q (q (q (q (w 0x122040c2e50601 0x3344420404980ca 0x8ec116860f1072 0x400d8049008e) (w 0x1fac0348828808f 0x13f43c688310036 0x4402380090c36 0x11e01980230012)) (q (w 0x18343cc806910c5 0x22c000822d1c42 0x4400d861b008e 0xcc01180010012) (w 0x1fac23d8246808f 0xd84000801b007e 0x40048011008e 0x14640e5403f8046))) (q (q (w 0x118c39b845f119a 0x11e425831b077e 0x12600d83010fed 0xefc02380ff0e6d) (w 0x11e0af884b0636 0x212c02382e50091 0x1fdc11a88710f42 0x12641580090036)) (q (w 0x233407f851908bd 0x5bc39b4065890e 0x8d402481cb00ca 0x1e8442580090462) (w 0x6c3fb88711056 0x72c03287368093 0xb3c15082e50596 0x1e844258049008e)))) (q (q (q (w 0x6c3fb88711056 0x12600082ee808f 0x11e0008047019d 0x124023803910dd) (w 0x8c0088033007e 0x201c5d98a428067 0x1dd4004801b0ec6 0x18643bd40398022)) (q (w 0x1dcc3b48dab0072 0x4400d87630046 0x8e00480330eea 0x6c03640338b26) (w 0xd3411040398002 0x23c00481cb0356 0x1a6a01fc0090022 0x1b5409a805f00b2))) (q (q (w 0x11e00d810301fe 0x125408d84030659 0xa5c01f804717ea 0x8bc11c87130396) (w 0x60c2e982990c1a 0xcc01185910072 0x4402a80090022 0x164400083830012)) (q (w 0x20201fc0330046 0x5a4118823502de 0xa841fc82ce808f 0x1263998169008e) (w 0x156421879901fe 0x218c02a82b10091 0x174c30687991086 0x401c83830306))))) (q (q (q (q (w 0x24019803f0b22 0x8a01cc0230022 0x1774011c3b70b22 0x8a01cc0390066) (w 0xe401987710c1a 0x13c4092884a8047 0x14a4011403389de 0x167c01140398022)) (q (w 0x1b540148022807f 0x44154860d0532 0xe401f85d30046 0x152c01f83608073) (w 0x4601c80110046 0x8e00883f70191 0x441a9860f02e5 0x183c0c78c688073))) (q (q (w 0x4e4009801f06a6 0xfe00880390016 0xe400583f70021 0x183c026400b807e) (w 0x6c011801106a6 0x2e00881650016 0x2c31a80230ef5 0x8c17480108047)) (q (w 0x1dec31a827a8047 0x2c1a98013003e 0x1cb2005c0230022 0x112008cce300c2) (w 0xe7c4d540238692 0x390c0b887268073 0xf3c716403f958e 0x14bc12d80458016)))) (q (q (q (w 0x2e9417540498016 0xfd400580270b32 0x1360048ad90092 0x1dd43ef8e1d09e5) (w 0x2b641fa82eb174a 0x2402680210b32 0x1fca024c5910092 0x1ca43b187cd03ba)) (q (w 0x1560058584809b 0x11240ed40498092 0xaf43e940598e52 0x4043ef405f8e5a) (w 0x91c6e0823b10de 0x185402640658012 0x2e94026c7cd0fe6 0x9c56c80090b32))) (q (q (w 0x25c13f40698016 0x1fac3948d87094a 0x1b600580270ec6 0x9c040c00b0321) (w 0x1d82045c05f0016 0x1b204bc721057a 0x2b6402480690116 0x7fc348816880d3)) (q (w 0xadc0d98e0907b2 0x24e43f9804d0582 0x1f343f587290ffa 0x2b643b187830fde) (w 0x210c023886280db 0x370417d81b30e66 0x1c9c02387e48117 0x210c023409b8fae))))))) (q (q (w 0x22c30a82231c6a 0x23c6e0810f0136 0x1a62c880688117 0xeb418086451445) (w 0x24045872d1062 0x1d841d587708137 0x1cca04dc0090136 0x28600482bd0046)) (q (w 0x28439381710fb5 0x25c050c009048e 0x144c6f8809b00be 0x2b6403680690042) (w 0x1542cc80490012 0x93 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15704481907),(1,136903694655602),(2,945840589512499214),(3,4206335084793312657414),(4,1589294),(5,1589363),(6,14161666199),(8,38219483505850801424898479992953233430),(9,1761313),(11,76171477094560799264915570),(13,1581239),(14,128654806835287),(15,16980295873),(16,14362787926),(17,35667112099767346803367958),(18,15705055338),(19,131955824672880),(20,1695883),(21,1053959972763656298),(22,15704932475),(23,118209714733110),(24,131954280620067),(25,131948173860911),(27,76171477274748769992720498),(28,129207046365331),(30,139104865599645),(31,2564877009780126119536839598456036941893984278),(32,120960708722802),(33,9150621006135802904658),(34,1139547609285279896),(35,2535548812342999113869117224124441),(36,1058459175150420120),(37,76171477238713924250058866),(38,69520318997304181373993007),(39,2170465431316355640515320705302534),(40,18777495623487578712852066968757616672),(41,116561924391106),(42,1589431),(43,16174719090),(44,72543150100210815995478047),(45,62266394888008312226578446),(47,7600878297068635430969),(48,4353724365610353369110),(50,2765619114075434986873748686026585990865608726),(51,1040444775834722358),(53,977399330331181209),(54,623991300635382849289253814319),(55,9298194958725479006332),(56,139104395567159),(57,14429544562),(58,105561304514607),(59,70726698891498369059069974),(60,1135035762783207502),(61,62129386938416),(64,8670938095223585759264),(65,64685132227675334388670496),(66,594280739692371572207858868252),(67,9150620989089345781894),(69,343042844852959693017657627852102730768406),(72,126456052006942),(73,138554169540638),(74,1135035759159328792),(76,1925166),(78,544971292596764701),(79,1135012667468898368),(80,313092015037936087899291096840902252158998),(86,8633630217082751082527),(87,9335174024612338483314),(89,623996741834588750810601431095),(93,1135035761172635702),(94,569514684466108865182083440682),(96,594280739692173383040076537887),(98,113811668205622),(99,69521130762151813802770496),(101,1040449721489907826),(102,12886179873),(104,69520835217872686260928534),(105,8634040102929401077784),(107,136904366006386),(108,1121515618656944322),(109,968389382498361479),(113,1139547610090266738),(116,74962256217145971585761312),(124,2028401908288117789427740214116358),(131,9335174011417125208218),(132,9335174016915689980018),(133,98968060395688),(134,121510599205058),(136,36574396877382818128584736),(137,297137347494716231541116469282),(138,614090803521092559198774550558),(139,9335174030109561127026),(140,76473745564587181741719666),(143,4501397411138478800910),(144,391843407506751510),(145,1121515617918664857),(147,1139526168003281090),(148,8389574763),(150,1139526167869014170),(151,623996741834759933230268244055),(152,76473745627639225120923762),(153,7896026175310087708686),(155,100616723734642),(160,544992185599778838),(161,544983388969500689),(162,579424250811879450217538437234),(164,117659958984759),(165,75264155662186448107577458),(166,35667111960142563678347286),(167,76473745082646487886209071),(169,36574359983907315428810799),(171,7896026180807578353689),(172,113262784274447),(173,10536853579),(176,4538191806897808728081),(177,138548129792033),(179,9298086840439994327101),(182,136354006147224),(183,20771215870713849035950205979167293465),(191,5571448165806331281439),(196,531454995753885718),(197,623994322433260879325952344096),(198,14430134386),(201,124804368777350),(202,128655880773755),(214,8486470661086244921458),(216,4464575984431777832985),(219,41210936217151951524958997544693923871),(221,124259243548786),(225,9298212935736029659259),(226,1121514514984001650),(227,4353683833213707083801),(228,1035927981128998959),(230,1135035759159369752),(231,1135043461243691128),(234,968389930576674995),(237,47834124771353),(239,806209208243904534),(240,72543150055157777291460640),(245,264949393471234821048244518918),(247,7933054828629255012505),(251,8188125271),(254,9298212961023789637663),(257,1135035762783248462),(258,4538444041465041969177),(264,118207835979890),(265,1053968765031506022),(267,76170960747889306324623431),(268,579418808837617502599097942063),(272,25841342136334),(274,8187994167),(275,990897481473687585),(276,113262583201825),(277,118211057238130),(278,999542),(286,531455546046693398),(289,9335174024612271374450),(291,549504031027224607),(292,9335020891779244769430),(293,8486430115491096485970),(294,124258907758706),(299,131954281152545),(300,76473745654659724179161202),(301,76473745605120128278085746),(302,5756041752418271371295),(303,136903627317395),(304,37783101218974421580374030),(306,1139547610090717298),(307,139104664068210),(308,1040456322989613170),(312,136352327729185),(314,134155586912370),(315,4868347819558505822885632031514671),(316,131951059927073),(318,12282388594),(320,12013690994),(323,1139516820677861521),(324,20771621603098540122172050996118028322),(326,549504033309073455),(327,355825057190502431),(328,1099002567986659442),(329,873796743262683250),(333,15704973435),(334,294663884419202946561789394975),(336,35737886392352),(337,531455546046595094),(338,531454995955236886),(339,1085466478256726161),(341,6752278526787587194994),(343,1085484072456175761),(354,8633846428353745231919),(360,508942496047685664),(361,128654807236655),(363,1116998272918429726),(371,9150666030035837517881),(374,4353823444802960932895),(376,307039355139001662269479469084),(379,292766964349403167),(382,134705409581170),(383,1053939631060500527),(385,1053942929662296111),(386,435807185773817442327222927495),(387,15704957051),(389,126458199982202),(394,563017031416119388),(407,74960595911034716459253791),(408,255045873156951779398740230154),(410,945818049456635918),(411,139104932765890),(413,76169410888069612053200928),(417,544983387358937113),(421,463901001410535466),(425,704545),(430,1121523315238363289),(433,626472924366038432229672476702),(435,7748141461149768220703),(436,510086307918688286936800813088),(437,5906235424),(438,1080977167783157775),(440,2434168959531839468935591106019362),(442,12214255649),(443,963875885588365376),(444,7932613424180336263182),(446,9335092926828998901894),(452,544730795554941606588886278158),(455,76169410888069609905455134),(458,1135035761172594742),(460,128656686112915),(464,12953255969),(465,8670960625323196563570),(468,945799907514777614),(470,67078128672815),(472,67078330433601),(477,216198623455862798),(478,1139547610089930803),(481,35667481124721362760622097),(482,8188125239),(483,35667111955634564930650126),(487,139104933027954),(489,62128312803345),(496,1892398),(498,7932973730296428019826),(505,139104664330354),(506,1116998272919207993),(511,136354878374010),(515,14295916658),(518,118207835889778),(519,819738705199775883),(525,134704335839346),(527,124259243802738),(529,62129655578672),(534,50582903848991),(548,1080977173152145472),(568,463918595676823569),(572,508954591950536729),(574,12282126450),(575,9335137999114122969294),(580,129207381893277),(610,126456722931745),(612,463918595744325646),(616,7932964726946336424000),(618,124258908299378),(624,1139534964968824946),(625,194621209395299),(629,118761685827698),(633,391843957598109727),(639,119305400483869),(640,1139543208419590174),(644,594280739692065296098727092256),(649,117659959230487),(664,16980287602),(666,563012083009462301),(667,508963937866752047),(674,139103388999794),(675,136904365744242),(677,13893034107),(678,8338748052324194598966),(695,12886081569),(697,1139547611097038878),(698,1139547610090455154),(700,1085496714423672977),(704,118761685311602),(706,1499250),(710,134155586953330),(723,12282028146),(725,12282282098),(740,139104932823154),(742,139104932790386),(746,544992736429408312),(756,129204898324594),(763,120960709116018),(765,12282060914),(766,873798943561007218),(772,873782999367336050),(805,118761685434482),(814,118207097659506),(815,8634044613675988369522),(818,14831779872),(825,14563377184),(835,9150512907648506642489),(841,111611974221965),(858,62871559003796005113151628),(867,80273610948638),(873,1040449725516685447),(884,1080944184179867760),(890,544971292731129894),(891,15705358563),(932,62127709175822),(965,544997684231471129),(967,927821796849270862),(970,47833453879321),(1027,62128581632032),(1049,4169428061659701960721),(1097,1117012018828288152),(1100,15705161875),(1117,136353804632183),(1118,136354878374007),(1122,16980197533),(1128,7969898747490334834823),(1134,139102114128026),(1136,1802435),(1138,1117005969500332110),(1139,963875885588340800),(1140,117659958960158),(1142,1135024766056366199),(1144,1117010367546597430),(1147,360331405596942367),(1151,136347428249630),(1152,136351656632350),(1155,12953469101),(1158,508963388580814862),(1163,1116998272918937664),(1180,927847080649941007),(1185,116560246309013),(1187,4353724365611158724633),(1190,216198623187427342),(1201,1080992568866095151),(1208,4464503914743112024095),(1213,9150639008432972570679),(1215,563012083009683516),(1221,119304595562528),(1223,7342335622723857211439),(1232,4169256924873861890073),(1233,1116999922856960055),(1245,16174817453),(1247,1581089),(1251,1080977172481056822),(1253,131955220938833),(1267,118211594215559),(1270,936862535503896711),(1272,1103501219409182857),(1274,968389382498336903),(1275,14094540954),(1289,4353895502396998934550),(1297,553993337540182041),(1311,12953297049),(1313,508966136822898735),(1324,12953264273),(1329,98967590600734),(1333,355825057190371342),(1358,129207381934285),(1360,544999334170386520),(1366,14094516363),(1378,62128312811537),(1379,4353683833214512390166),(1388,12886147105),(1413,139104932995265),(1433,68724845707293),(1436,62128313196576),(1445,545000433883217976),(1456,69521204585161304847884436),(1457,9150553451042148909206),(1460,12953297041),(1461,563012083009585200),(1462,68725382848541),(1469,107295856132375647535620130),(1472,1392797),(1479,7637771781922016583734),(1484,10470162465),(1490,508942495779250208),(1491,113259361722383),(1508,127006478549056),(1514,1035941169831927838),(1520,1053957775351300234),(1537,531472589483352086),(1539,1080992561818869790),(1542,7969961829223346929810),(1551,136905372663977),(1554,35737819283481),(1565,963883580156223566),(1582,927841582420713487),(1598,1135035758622498832),(1608,819740354534367366),(1616,1035933479626268736),(1634,15772303499),(1649,8486430115490425069607),(1657,4353895519991131004953),(1664,508957340729876511),(1667,9150620988537844391975),(1676,544999334170386519),(1699,106114684526745),(1705,1035941176207663182),(1725,3800470679781707800623),(1728,391843957598208031),(1729,950327147246575638),(1749,131955220422686),(1751,873798942822842502),(1760,292764765326147615),(1761,35737886392351),(1771,614087779435331775747003375647),(1773,69517699032671230961770526),(1779,1135039063197180016),(1782,9298240005716868702286),(1784,126458199982199),(1805,138554169581598),(1806,8855473083357954695207),(1810,113259361976353),(1811,1139544862251368641),(1817,1117024661198004336),(1818,1035927980054863896),(1827,1135020366264770638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577227 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xfd2034cba5004d 0x75411e8c0d0212 0xb4183819504d6 0x25e0058009048e) (w 0xdac1a0846309d5 0x964224809b91ee 0x1240058097122e 0x1fac3e6876301ca)) (q (w 0x162051c0090e52 0x1d8c05180210b26 0x26c004405995b2 0x164c224409b8016) (w 0x18dc11688e70136 0x1243fa80590ffa 0x16656c87eb0ec6 0x6cc1fa83bd0549))) (q (q (w 0x1fcc026806d0c2a 0x1ca407280590dee 0x2c00487630f9a 0x53c013404d8092) (w 0x166004800b04b2 0x32c135817f005d 0xfd4116806d805a 0xec204dc00b00b2)) (q (w 0x964417807780ee 0x17c0728ba51056 0x2c04d872d0fa6 0x164c032409b8012) (w 0x20aa022c04507ea 0x11402f8ba50b26 0x24024809b0a26 0x442022c04d15b2)))) (q (q (q (w 0x16414e87e3138e 0x26e00580270012 0xda2051c00b0485 0x2c00480270136) (w 0x19c08f409b8b26 0x8430b8c5d0fa6 0x2402286670136 0x1b2022c04d15b2)) (q (w 0x8b405d81cd057a 0x271c5b540678016 0x8ec14e87dd0fca 0x164c004800b004e) (w 0xe64207406780ce 0x9a036c2110cbe 0x2b6400580091342 0x164c3e9872d009a))) (q (q (w 0x13456c804900ce 0x9ac4a34067808a 0x91c05d801d039a 0x26c10183ac8137) (w 0x7a40b7409b8012 0x11c6e083bb0596 0x1f5c62e87d30e4e 0x23b401586170efe)) (q (w 0x11403380210136 0x13456c80090092 0x3840c68b628057 0xac37b84e1012e) (w 0x13402c800b0092 0x71a022c00b005e 0x1cb43e98ce300be 0xac0268009008a))))) (q (q (q (q (w 0x22f402c8d52808b 0x116015804d008a 0x22c12382bd0399 0x164072809480b3) (w 0x22a02cc3950012 0x38d401782bd01ca 0x166005800900b2 0x16402fcd5300f1)) (q (w 0x13456c8049008a 0x9ac01f40458056 0x2412380a1003a 0x766f885130042) (w 0x37c400e80110fa5 0x2401580450a26 0x1a2008c04d0092 0x2b6400580090b26))) (q (q (w 0x1c840268761057a 0x11c612401d8022 0xae3b6875b0ef6 0x2d8a01fc0610e41) (w 0x138401681d504b6 0x8b400586f70a8a 0x1dc40d9803f01c2 0x24024802b003a)) (q (w 0x1343b0876915b2 0xd8a00ec0110e42 0xfe005800904b2 0x246038a43004d) (w 0xfc3bd85930016 0x7448086150ee2 0x1343b087690092 0x1dc280401d8022)))) (q (q (q (w 0x2e94015877500e2 0xaf400e851311d2 0x4439087690ec2 0x240248ad9009a) (w 0x7609487fc8023 0x386c112402b8fea 0x4602a8010807f 0x1dd2022c1ab0b55)) (q (w 0x1e52023cba50b26 0x1e2c3fd4049842e 0x1662cd8010809b 0x1cdc4378e1d0685) (w 0x6c43fd40618fbe 0x2e9439487cd0fe6 0x42033c02107ea 0xf143f940698b3e))) (q (q (w 0x1de00585850f9a 0x1a437b83cf0b19 0x1fca03cc00b00b2 0x16141fa8729009a) (w 0xfd40048ba50016 0x1a403c800b0b0a 0x442ca800b004e 0x237408c8658809b)) (q (w 0x16437b83cf01c6 0x134005801100d2 0x1e4033806080f3 0x134010800900d2) (w 0x42026c00b0b0a 0x13656c804d0b2a 0xaf45d28de70759 0x185c04a86170012)))))) (q (q (q (q (q (w 0xf6c08685f680c3 0x3641af865d072e 0x6ec20f8c0d0526 0xa40058585031a) (w 0x1fd404f807680cf 0x2ec1464077809a 0x37c403b80610fbe 0x16437b80670042)) (q (w 0x2c00885850012 0x442ca8069009a 0x1a40a687f280c3 0x1ca43e6891701ca) (w 0x1841fa80090ec6 0xda03bc00b0b0a 0x1a402680590dee 0xeb203cc00b00c2))) (q (q (w 0x161445e8009015a 0x8402c83950016 0x1dc1fa804d00f2 0x16140308069117a) (w 0x27d436340598016 0x386c014818d0072 0xa8c0708513045a 0x1643b087710366)) (q (w 0x1841fa8069117a 0x2c00885850012 0x209a008cad9009a 0xe6004877106ce) (w 0x7c32b85570b19 0x99c1438310809b 0xf4189817d009a 0x2c2cc801f04b6)))) (q (q (q (w 0xbf416c404d8022 0x19744f382190a46 0x11544f88385020a 0x2d8c0b684911126) (w 0x63409e8c0d02fa 0x6c0368899007a 0x389c1f980090626 0x442c9801f0146)) (q (w 0x2c202cc04d0016 0x5b44f8807d0cba 0x1c41538293055e 0x107c09e817d181a) (w 0xf40c6802f0b1a 0x13840dd801b00da 0x15c5858313003e 0x258c37b800b0022))) (q (q (w 0xf6026800900b2 0x3244115855f0375 0x6c3258581181a 0x136005818d0022) (w 0x118c06c86651539 0x136005818d009a 0x142c2938081105d 0x137c00481b3117a)) (q (w 0x63466280390096 0x9c2cc803d0036 0x13400580110b22 0x4400d800b005e) (w 0x11b42848794809b 0x1c2c5b48e4680b3 0x20ac61d83d31446 0x37c4116802100b2))))) (q (q (q (q (w 0xe2202cc0110036 0x1ccc0478807094a 0x2402c872d0e6e 0x6c6f8822d0042) (w 0x2f5460140598022 0x33cc3ed40618e42 0x18402c87d30e4e 0x144c010803d0b22)) (q (w 0x4400d804d1be2 0x8c004404d8b32 0x164c1bc80268047 0x1660058009011e) (w 0x185c12384791bcd 0x6c00480590042 0x442c9804d007a 0x303427f874a80b3))) (q (q (w 0x1b444c818d0272 0x134008801b0016 0x6c0a4803d1062 0x13401e82030022) (w 0x2c1bc405980b2 0x6c0a48009011e 0x1cb40e687370022 0x164c026803d00b2)) (q (w 0x6344c58c0c80b3 0x2c008801b1132 0x6c0ab8769009a 0x1dd43b487210022) (w 0xbc01040618b26 0x1f7c00583e703b6 0x18402c87d30e4e 0x166008801b0b26)))) (q (q (q (w 0x26ec18882630215 0x15e4b18057083e 0x2402c86f70016 0x34a030c011009a) (w 0x846f882470092 0xf4008801b00c2 0x1260048059009a 0x2400580570021)) (q (w 0x84c43140578dee 0x6c024805e80c3 0x164026803d0022 0x2ec02b830a8093) (w 0x16401e801b0092 0x242024c04d0022 0x12470d80110036 0xf6026803d00b2))) (q (q (w 0x1bdc03340498b3e 0x136008801f0b36 0x22f40048d070549 0x1cca02cc01b00af) (w 0x9ac02c82051542 0x13840c6824901c2 0x2c008801f0dee 0x6346068463005a)) (q (w 0x7c37b81bb004e 0x13471385e30036 0x2c2cd85950092 0xffa02cc011007a) (w 0xf402680590036 0xb4a02cc0490022 0x17e0088009120e 0x1643ed8aa10fc5))))))) (q (q (q (q (q (q (w 0x17c20d8c0d08c6 0x6ec0268e270bc6 0x166c2ca80270dee 0x4400d800b003e) (w 0x18ba026c049007a 0x284c03040598836 0xb40e680e504d6 0x12400486671c36)) (q (w 0x17e01e859b009a 0x19c6f84069845a 0x1bdc00d806900cf 0x124008803d0b36) (w 0xf42cd801b072a 0x1bdc033804d0022 0xf4008801b0b36 0x1241ff80678092))) (q (q (w 0x17e02f80110036 0x17c01e859b0175 0x8b4008801b009a 0x6c0248067117a) (w 0x9ac152403d8022 0x441d0803c8093 0x4c400585cc8023 0x1e3a01ec0110016)) (q (w 0x3314026c4a5100e 0x97c013859b0746 0x440e28487031a 0xe3c3ba405f8016) (w 0xcec3f5406781ea 0x1d2c5b6883080d3 0xb42036c0691672 0x8ec0c583e702ce)))) (q (q (q (w 0x1de03486310a4a 0x253427182b516f5 0x3874425827709e6 0x1dd43fb836d0f42) (w 0x24005807700f3 0x19e033800880ef 0x118c068806d0181 0x842a1806700ee)) (q (w 0x166401e805f1be2 0x1f4c2578d0080cf 0x1f343a287e50fbe 0x19e01e80670ec2) (w 0x1fac06384090669 0xb4203bc0091272 0x1ec41884230c86 0x1dc11d86310a4a))) (q (q (w 0x37c401e8009045a 0x1e203dc05f0b32 0x122203cc0090016 0x1ec03c407d8972) (w 0x17c6f880210a86 0x19c03e81230b32 0x317402d405f8022 0x2402f87e50fbe)) (q (w 0x36ba01ec59b007a 0xab42f4847d01f6 0x16e005801104fa 0x63412f8cc507c9) (w 0x17e0058011038a 0xf602d85910079 0x33142c0804d0745 0x1182026c00b031a))))) (q (q (q (q (w 0x5c26f80fd131e 0xe6c09380178096 0xe4026806b090a 0x63401381ad198a) (w 0xf445e80110016 0x375a025c5990012 0x8ec6e18687057e 0x1e408a800900ee)) (q (w 0x22f42a1804b0042 0x4ca025c03d0b32 0x1f4c3ed8c5d138e 0x2c004804b005e) (w 0x12e2c8859b0b32 0x17a423e85a7010d 0x2c2cc803d0096 0x12e03487f6807b))) (q (q (w 0x2a7202dc2010225 0x6b4026806b096e 0x44005818d004e 0x31744e384c8809b) (w 0x22033c7d30fb6 0x3d40114069875a 0x1ae15f8d068047 0x2411489391219)) (q (w 0x16642cd84c506a6 0x164412b4077807a 0xf40b2803d00ee 0xb840f380bc80ef) (w 0x9ac2cc81390012 0x243b881b30242 0x1c6bd40798b32 0x224046807901de)))) (q (q (q (w 0x150c12b8dab0992 0x16643b8876306a6 0xf4066800906ea 0xc53140078016) (w 0x8a40038579183e 0x4403e859b0246 0xf42b7800b019a 0x137c148400380ee)) (q (w 0x92c6bd85e30812 0x185c00580091696 0x166c11486f504d6 0x16643b881b30ec6) (w 0x11ac16b800906ea 0xf41a9800304e2 0x3ec155400380ee 0xab4008800b01ee))) (q (q (w 0x2c13e813703f2 0xe01e80cd0006 0x2bc09184b70b91 0xdda003c0110016) (w 0x1ff431b804b06ba 0xc3fa8011000e 0x52c020403d8b26 0x72025c1390016)) (q (w 0x239c00187f5000e 0x16201ec03d0096 0x3d409040598916 0x15d42c6826b0042) (w 0xc37b800b079e 0x7400487f30366 0x7665080030fea 0x9942e6848b022d)))))) (q (q (q (q (q (w 0x7203bc00b0022 0xd9c004401d807a 0x391c4bf8830807b 0x9c01e882902ce) (w 0x44005835d031a 0xad402d4079800e 0x360417b83bb0316 0x11a404783e70312)) (q (w 0x3d430b806d0406 0x379c11d802d04d6 0x8042a4837080b7 0x360417b83bb056a) (w 0x167c02d406d8476 0x1c00484fd0c36 0x1e40108617045a 0x56c3a4405b8b26))) (q (q (w 0x80a03cc08f100e 0x246f380790b3e 0x2430b83ad000e 0x164c02d804b0042) (w 0x16e4b180088097 0x2c0088059020d 0x15d413280e300b6 0x130202cc6f70016)) (q (w 0x16e0a28aad0766 0x440e2818d0386 0x1e60ca800b01ae 0x6cc03c82ed0041) (w 0x199c016806104d6 0x12c02c80090dee 0x107c02d829280f3 0x440e2818d04be)))) (q (q (q (w 0xc2c02dc00b01ae 0x12c02c86f700f2 0x80c18a883080f3 0xe340f7828f1bda) (w 0x27dc1a085e3094a 0x13ac2c680410456 0x240088487031a 0x10600586f701ae)) (q (w 0xb440f4863705e1 0xcc018834b00a2 0x8ec5d282bb056a 0x240308de70366) (w 0x4e40208df1045a 0x12c02c8079027e 0x4e420682928063 0x440e2841f00b6))) (q (q (w 0x80a019c00b0dee 0x165411680610046 0x1dc01980211be2 0x7402586f70062) (w 0xa246e0401d8006 0x13f43bf861b05ee 0x1c3f280090476 0x1f342c987dd0fbe)) (q (w 0xc624588d08047 0xa4083800d0a9a 0x38c0a789430fa6 0x14d43f2857504ca) (w 0x1f3400880090e8a 0xc37b80d70fba 0x1722019c7df0016 0xcc1ca80418976))))) (q (q (q (q (w 0x2c0178df10006 0xcc03b83948067 0xbc01186f71be2 0x76001800b003a) (w 0x23a41ae8a430ed1 0x386c3bd828d180e 0x240088775000e 0x164c001801d0ec6)) (q (w 0x37c0188106800f 0x38c140800d0d8e 0x99401483370082 0x151c00883630aea) (w 0x2400580030dee 0x3470d828c801b 0xc3b180090eea 0x15ca006c7710c2a))) (q (q (w 0x1854006809300e2 0x743b080070ee2 0xa43f540078006 0x32c0c684d1007a) (w 0x2f22006c0110016 0x34010846b1672 0x245c11687f70ff6 0xa4c0148686801b)) (q (w 0x8ec07e803d0542 0x2401380cb031a 0x1b200ec0110016 0xafc34387a9011e) (w 0x9ac11d82a112f6 0xb9c0324023805a 0x2427e80231056 0x842cf80f50cce)))) (q (q (q (w 0x76006802d003a 0x38cc2cf829d11c9 0x24006801d00d2 0x782006c003000e) (w 0x2c01780210b3e 0x164c00680070fc6 0x7605981ce801b 0xa94011c0e10491)) (q (w 0x6cc135800b031a 0x2b1a018c0090fe6 0x2445e82a500d6 0x1bdc005841f04d6) (w 0x13840c680230006 0xc400186f70016 0x1bdc00584e1083e 0x340018007117a))) (q (q (w 0x6cc024802c8047 0x3d400487f3045a 0x9ac07a80568063 0xb41358971005a) (w 0x8401888bd045a 0x3445e80030046 0x2741984023800e 0x29ac3a282310722)) (q (w 0xc63eb81390542 0x128c031805d0d69 0xc41538be1025a 0xea41ee83e90e0a) (w 0x1f3400880430812 0x19c1a48c5d0fba 0x1f8c3e9814101da 0x2400687db000e)))))))) (q (q (q (q (q (q (w 0x2c011802f0042 0xc6001802d060e 0x29ac1dd839101f1 0x6bc01882c903d6) (w 0x1f743e687d70efe 0x3b4079834918ba 0x1c3f187d30282 0x84004800d0fb6)) (q (w 0xc0058023005e 0x11fc32982748063 0x149415382af0b76 0x10c2ea87050812) (w 0x23c43f187cd02c2 0x1c03385310fb6 0x24011802f0042 0xc1c005800d0dee))) (q (q (w 0x13a019c003005a 0xc401982cd0592 0xc3ee87cd0fae 0x50407680f318ba) (w 0x1f6c00387e30fa6 0xbc0108009001a 0x1f6c0fb800b0046 0x2c0178021001a)) (q (w 0x93468c40318046 0x5d434940338016 0x7640ce80b1016a 0xec00481c913da) (w 0x360c019403d8022 0x2d845c080de8067 0x440058407091a 0xe5c29880528083)))) (q (q (q (w 0xd41aa8041024e 0x86401e803301c2 0xf743828b8f0076 0x242938537158a) (w 0x1f6c3f186f70022 0xc1c01788f10042 0x2c0168293032a 0xc00680c50052)) (q (w 0xc401180070f9a 0x1c00688bd045a 0xb400e81de8047 0x2401583ad01ea) (w 0x8c01b8021072a 0x22f400186f70016 0x22006c007001a 0xb41358ddb008e))) (q (q (w 0xc1d887610012 0xb5c3b088ff0ec6 0x154003800d0ef2 0x89c1628b80800f) (w 0x7f409c800d8976 0x15bc00180cd0012 0x34004401d800e 0x33409c856f0006)) (q (w 0x7403a400d800e 0xd4c1ba86170012 0x3401f401d800e 0xd4c0018375003a) (w 0x114110400d800e 0x760f3800b0012 0xc0c2fe82ff0609 0x4dc00880090bf6))))) (q (q (q (q (w 0x4dc00e807f0016 0x554066856f001a 0xe001800b000e 0x2c1be829305b1) (w 0x7c0058072800f 0x1b4c003400d8006 0x4444c818d001a 0xc00f800b0b32)) (q (w 0x4c2c8804c800f 0x760038003003e 0x107c12480fd0525 0x1384008818d001a) (w 0x1bdc001801f0016 0x1e003801d001b 0x1c2cd859f0019 0x121c134805a800f))) (q (q (w 0xc008800b147e 0x2964001400d800e 0xf0c63e401d8022 0x243338e1b1bce) (w 0x9400380830047 0xc00d80211396 0x742cc89bf001a 0x2392006c0030b26)) (q (w 0x4f4011822d000a 0x63401b86d30326 0x94003801b0022 0x245d385991132) (w 0xc2c9801d1396 0x31f2011c00d0016 0x8b410181cf0286 0x6c45d8021000e)))) (q (q (q (w 0x4a40b1402b8006 0x3401188bb0056 0x6c2cc8025003a 0x54a006c0070006) (w 0x1dc43bc877517aa 0x3445e80090ec2 0x4ba011c0030036 0x8b400380030036)) (q (w 0xae01b8021117a 0x1f6a018cb330109 0x1d843e9870508e2 0x1bc4e580210062) (w 0x28fc4df859100be 0x1c001801b0022 0xce004801d001a 0x9c66280170071))) (q (q (w 0x4c017818d035a 0x2400380110016 0x6c0068033117a 0x1441340138006) (w 0x6dc09c8409078e 0x22f45d3803101ea 0x6c004801d1396 0x8c074800d0006)) (q (w 0x84019800700de 0xc00d801d0026 0x8bc6a34005801a 0x2e6413c8e2504c2) (w 0x4c010800502c6 0x745d380070022 0x1644001801b0012 0x1bc6f88128800b)))))) (q (q (q (q (w 0x6c0088a3f00b6 0x3437b801d000e 0xac0018005004a 0x14005800d0dee) (w 0x16001801b000e 0x182420f813b0325 0x63406d800b0526 0x2e01480110016)) (q (w 0x1846f388330175 0x6c0048c7d1c36 0x167c6f8822d0006 0x2c00e80070b36) (w 0xe001801b000a 0xe00185950009 0x3c00140058652 0x261938002800f))) (q (q (w 0xa005c3230005 0x64001400d802a 0x461928002801f 0x128c09c825d0669) (w 0x3400780070012 0x1ba440081590022 0x34003800f0ece 0x561f080138006)) (q (w 0x185400bc4d50fa1 0xc00280090c1a 0x129412e842c8033 0x2640e188e1118a) (w 0x3400780070006 0x20041f3822d0022 0x5440680190dd2 0x3400180130ece)))) (q (q (q (w 0x13aa008c00f000e 0x1644009c0010ce6 0xd4c00888e1094a 0x56001800b100a) (w 0x3d411e801f1345 0x9943338015088e 0xa6c3e881c30002 0x442c8802d04d6)) (q (w 0x3c00480030ece 0x56002800d000e 0xc30b860f002d 0x203200bc0050012) (w 0xc00880190b26 0x4a008c015045a 0xd4c470859b094a 0xc008800b100a))) (q (q (w 0x4e2cd80108017 0x8b400c859f1019 0x2e00180110016 0x7c132826b065d) (w 0x1f440e18001005a 0xc223854b0026 0x340048005000e 0x1d9c1168011001e)) (q (w 0x1800b002e 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h48 h79 h92 h93 h94 h95 h109 h111 h112 h123 h125 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577227 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4080,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1081 18),(R Z2059 u112 112),Z3016⟩,⟨Z308,(R u93 Z1280 93),Z2253,(R u63 (R u48 Z3272 48) 63)⟩,⟨Z554,Z1609,Z2603,Z3899⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1837 98),Z2793,Z3984⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4103,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1155 u55 55) u151 151),(R u109 Z2109 109),(R Z3092 u188 188)⟩,⟨(R Z377 u136 136),(R Z1364 u155 155),(R (R u109 Z2327 109) u125 125),Z3498⟩,⟨Z604,(R u34 (R u1 Z1669 1) 34),(R u119 Z2639 119),(R Z3919 u79 79)⟩,⟨(R u82 Z909 82),(R u109 Z1893 109),(R u127 (R u119 Z2850 119) 127),Z4009⟩⟩,⟨⟨⟨Z176,Z4123,Z176,Z176⟩,Z1199,(R u98 Z2160 98),Z3185⟩,⟨(R u65 Z437 65),Z1402,(R Z2381 u112 112),Z3637⟩,⟨Z690,Z1746,Z2699,Z3942⟩,⟨Z952,(R u98 Z1949 98),Z2918,Z4028⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4156,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1225,(R (R Z2222 u111 111) u123 123),(R u63 Z3233 63)⟩,⟨Z512,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2499,Z3799⟩,⟨Z785,Z1792,(R u119 Z2739 119),(R Z3964 u79 79)⟩,⟨(R u82 Z1009 82),Z2014,(R (R Z2964 u123 123) u125 125),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4090,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1094 18),Z2064,(R u63 Z3024 63)⟩,⟨Z316,(R u18 Z1299 18),Z2265,Z3318⟩,⟨(R Z561 u79 79),(R Z1629 u160 160),(R (R Z2615 u55 55) u179 179),Z3905⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),Z2800,Z3991⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4109,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u119 Z1168 119),(R u34 Z2125 34),Z3111⟩,⟨Z388,(R (R Z1388 u92 92) u95 95),(R u48 Z2342 48),Z3547⟩,⟨(R Z615 u92 92),(R u98 (R u65 Z1695 65) 98),Z2653,Z3925⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1910 34),(R (R Z2880 u55 55) u184 184),Z4013⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4144,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1210,Z2178,Z3197⟩,⟨(R u65 Z447 65),Z1407,(R u63 Z2399 63),Z3644⟩,⟨Z706,Z1763,Z2709,Z3948⟩,⟨Z965,Z1959,Z2932,Z4032⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4160,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1231,(R u48 Z2228 48),(R u63 Z3239 63)⟩,⟨Z522,Z1515,Z2538,Z3823⟩,⟨(R u48 Z790 48),(R u34 Z1800 34),Z2755,(R Z3969 u79 79)⟩,⟨Z1027,(R u48 Z2020 48),Z2989,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4094,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1114 82),(R Z2089 u45 45),(R u63 Z3031 63)⟩,⟨Z329,(R u18 Z1306 18),(R Z2275 u112 112),Z3328⟩,⟨Z585,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R u119 Z2621 119),Z3911⟩,⟨(R u82 (R u65 Z864 65) 82),Z1868,(R u127 (R u119 Z2834 119) 127),Z3995⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4113,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1184,(R u34 Z2135 34),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z402,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2354 u45 45),Z3582⟩,⟨(R u93 Z650 93),(R u98 Z1731 98),Z2678,Z3933⟩,⟨Z934,(R u98 Z1932 98),(R (R Z2884 u55 55) u184 184),Z4017⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4148,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1214,(R Z2196 u171 171),(R Z3201 u190 190)⟩,⟨Z455,Z1418,(R u48 Z2450 48),Z3729⟩,⟨(R Z721 u94 94),Z1770,(R (R Z2721 u55 55) u181 181),Z3956⟩,⟨(R u18 Z972 18),(R (R Z1984 u55 55) u167 167),(R Z2938 u185 185),Z4037⟩⟩,⟨⟨⟨Z276,Z4164,Z276,Z276⟩,(R Z1260 u29 29),Z2233,(R u63 Z3246 63)⟩,⟨Z529,(R Z1525 u29 29),(R u34 (R u18 Z2560 18) 34),Z3855⟩,⟨(R u48 Z796 48),(R u34 Z1811 34),Z2768,(R Z3975 u79 79)⟩,⟨(R u93 Z1057 93),(R u48 Z2028 48),Z2995,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4098,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,(R u109 Z2096 109),Z3042⟩,⟨Z342,(R (R Z1337 u92 92) u94 94),(R u109 Z2320 109),Z3491⟩,⟨Z593,Z1659,Z2630,Z3915⟩,⟨(R u82 Z902 82),Z1882,(R u127 (R u119 Z2843 119) 127),Z4005⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4119,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1190,(R u98 Z2152 98),(R u63 Z3135 63)⟩,⟨Z406,Z1398,(R u109 Z2364 109),Z3613⟩,⟨(R u109 (R u93 Z654 93) 109),(R u98 Z1737 98),Z2691,Z3937⟩,⟨Z941,(R u98 Z1942 98),Z2898,Z4022⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4152,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1218,(R (R Z2217 u111 111) u123 123),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z497,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R u48 Z2459 48) u176 176),Z3773⟩,⟨Z780,Z1781,(R u119 Z2729 119),Z3960⟩,⟨(R u82 Z997 82),(R u119 Z2000 119),(R (R Z2959 u123 123) u125 125),Z4043⟩⟩,⟨⟨Z288,(R u93 Z1268 93),(R u48 Z2241 48),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z542,(R u63 Z1571 63),(R u98 (R u82 Z2586 82) 98),Z3895⟩,⟨Z817,(R u98 Z1827 98),Z2783,(R Z3979 u79 79)⟩,⟨(R u93 Z1069 93),Z2047,Z3004,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4081,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1082 18),(R Z2061 u112 112),Z3017⟩,⟨Z309,Z1285,Z2257,(R u63 Z3273 63)⟩,⟨Z558,Z1617,Z2604,Z3900⟩,⟨Z830,(R u98 Z1838 98),Z2794,Z3987⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4106,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1156,Z2114,(R Z3093 u188 188)⟩,⟨(R Z378 u136 136),(R Z1366 u155 155),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3500⟩,⟨Z606,(R u98 (R u65 Z1689 65) 98),(R Z2644 u123 123),Z3921⟩,⟨(R u82 Z910 82),(R u109 Z1898 109),(R u127 (R u119 Z2852 119) 127),Z4010⟩⟩,⟨⟨⟨Z184,Z4141,Z184,Z184⟩,Z1200,(R u98 Z2161 98),Z3186⟩,⟨(R u65 Z440 65),Z1403,(R u63 (R u48 Z2388 48) 63),Z3639⟩,⟨(R Z694 u142 142),Z1751,Z2700,Z3943⟩,⟨Z960,(R u98 Z1950 98),Z2919,Z4029⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4157,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1226,Z2223,(R u63 Z3235 63)⟩,⟨Z513,Z1512,Z2513,Z3800⟩,⟨(R u48 Z786 48),Z1794,(R u119 Z2742 119),(R Z3966 u79 79)⟩,⟨(R u82 Z1012 82),(R u48 Z2016 48),Z2965,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4091,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1103 82),Z2067,(R u63 Z3025 63)⟩,⟨Z317,(R u18 Z1302 18),Z2269,Z3324⟩,⟨(R Z563 u79 79),(R Z1630 u160 160),(R (R Z2616 u55 55) u179 179),Z3906⟩,⟨(R u18 (R u1 Z840 1) 18),Z1850,Z2801,Z3992⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4110,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u119 Z1171 119),(R u34 Z2128 34),(R (R Z3118 u123 123) u128 128)⟩,⟨Z389,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u48 Z2343 48),Z3553⟩,⟨(R Z616 u92 92),(R u34 Z1720 34),Z2670,Z3927⟩,⟨Z917,(R u34 Z1916 34),(R (R Z2881 u55 55) u184 184),Z4014⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4145,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1211,(R Z2191 u171 171),(R Z3198 u190 190)⟩,⟨(R u65 Z449 65),Z1411,(R u63 Z2401 63),Z3661⟩,⟨(R Z718 u94 94),Z1764,Z2710,Z3949⟩,⟨Z966,(R (R Z1979 u55 55) u167 167),(R Z2933 u185 185),Z4033⟩⟩,⟨⟨⟨Z244,Z4161,Z244,Z244⟩,Z1235,(R u48 Z2229 48),(R u63 Z3240 63)⟩,⟨Z524,Z1516,Z2539,Z3847⟩,⟨(R u48 Z792 48),(R u34 Z1801 34),Z2756,(R Z3970 u79 79)⟩,⟨Z1039,Z2021,Z2990,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4095,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1115 82),(R u109 Z2091 109),(R u63 Z3035 63)⟩,⟨Z330,(R u82 Z1322 82),(R u109 Z2307 109),Z3357⟩,⟨(R Z587 u140 140),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2623,Z3912⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1874 u45 45),(R u127 (R u119 Z2837 119) 127),Z3996⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4116,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1186,(R u98 Z2145 98),(R (R Z3123 u92 92) u128 128)⟩,⟨Z403,(R (R Z1393 u95 95) u123 123),(R u109 Z2361 109),Z3587⟩,⟨(R u109 Z651 109),(R u98 Z1732 98),Z2681,Z3934⟩,⟨Z935,(R u98 Z1936 98),(R u119 Z2886 119),Z4019⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4149,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1215,Z2200,Z3220⟩,⟨Z463,Z1420,(R (R u48 Z2456 48) u176 176),Z3745⟩,⟨(R Z722 u94 94),Z1777,(R (R Z2722 u55 55) u181 181),Z3957⟩,⟨(R u18 Z974 18),Z1985,Z2947,Z4038⟩⟩,⟨⟨⟨Z277,Z4165,Z277,Z277⟩,(R u93 Z1262 93),(R u48 Z2235 48),(R (R u63 (R Z3247 u55 55) 63) u191 191)⟩,⟨Z530,(R u63 Z1560 63),(R u34 (R u18 Z2561 18) 34),Z3856⟩,⟨(R u48 Z797 48),(R u34 Z1813 34),Z2778,(R Z3976 u79 79)⟩,⟨(R u93 Z1058 93),(R u48 Z2031 48),Z2997,Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4100,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1151 u55 55) u151 151),(R u109 Z2102 109),Z3071⟩,⟨(R Z347 u79 79),Z1341,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3493⟩,⟨Z595,(R u34 (R u1 Z1663 1) 34),(R u119 Z2632 119),Z3916⟩,⟨(R u82 Z903 82),(R u109 Z1886 109),(R u127 (R u119 Z2846 119) 127),Z4006⟩⟩,⟨⟨⟨Z172,Z4120,Z172,Z172⟩,Z1191,(R u98 Z2154 98),Z3177⟩,⟨(R u1 Z414 1),Z1399,(R u109 Z2365 109),Z3632⟩,⟨(R u109 (R u93 Z663 93) 109),(R u98 Z1739 98),Z2693,Z3938⟩,⟨Z948,(R u98 Z1943 98),(R Z2911 u128 128),Z4023⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4153,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1222,(R Z2218 u111 111),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z498,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R u48 Z2460 48) u176 176),Z3774⟩,⟨(R u48 Z781 48),Z1782,(R u119 Z2730 119),(R Z3961 u79 79)⟩,⟨(R u82 Z999 82),(R Z2006 u111 111),(R (R Z2960 u123 123) u125 125),Z4044⟩⟩,⟨⟨(R Z296 u66 66),(R u93 Z1273 93),(R u48 Z2242 48),(R u63 Z3269 63)⟩,⟨Z546,(R u63 Z1572 63),(R u98 (R u82 Z2587 82) 98),Z3896⟩,⟨Z820,(R u98 Z1828 98),Z2787,(R Z3980 u79 79)⟩,⟨Z1072,Z2053,Z3007,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4082,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1087 18),(R Z2062 u112 112),(R u63 Z3019 63)⟩,⟨Z310,Z1288,Z2258,(R u63 (R u48 Z3274 48) 63)⟩,⟨(R Z559 u79 79),Z1618,Z2609,Z3901⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),Z2795,Z3988⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4107,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u119 Z1159 119),Z2117,(R Z3094 u188 188)⟩,⟨Z380,(R Z1367 u155 155),Z2329,Z3517⟩,⟨(R Z612 u92 92),(R u98 (R u65 Z1692 65) 98),Z2647,Z3922⟩,⟨(R u82 Z912 82),Z1901,(R u119 Z2855 119),Z4011⟩⟩,⟨⟨⟨Z185,Z4142,Z185,Z185⟩,Z1202,(R u98 Z2163 98),Z3187⟩,⟨(R u65 Z443 65),Z1404,(R u63 (R u48 Z2390 48) 63),Z3641⟩,⟨Z701,Z1752,Z2705,Z3944⟩,⟨Z961,Z1955,Z2930,Z4030⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4158,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1227,(R u48 Z2224 48),(R u63 Z3236 63)⟩,⟨Z518,Z1513,Z2525,Z3813⟩,⟨(R u48 Z787 48),Z1795,(R Z2751 u125 125),(R Z3967 u79 79)⟩,⟨(R Z1021 u92 92),Z2017,Z2966,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4092,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1108 82),Z2080,(R u63 Z3029 63)⟩,⟨Z319,(R u18 Z1303 18),(R Z2270 u112 112),Z3325⟩,⟨(R Z564 u79 79),(R Z1631 u160 160),(R (R Z2619 u55 55) u179 179),Z3907⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,Z2802,Z3993⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4111,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1176 u95 95),(R u34 Z2131 34),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z400,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u48 Z2344 48),Z3559⟩,⟨(R Z617 u92 92),(R u34 (R Z1729 u2 2) 34),Z2671,Z3928⟩,⟨Z922,(R u34 Z1917 34),(R (R Z2882 u55 55) u184 184),Z4015⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4146,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1212,(R Z2193 u171 171),(R Z3199 u190 190)⟩,⟨(R u65 Z450 65),Z1412,(R u63 Z2402 63),Z3670⟩,⟨Z719,Z1768,Z2718,Z3950⟩,⟨Z970,(R (R Z1982 u55 55) u167 167),(R Z2934 u185 185),Z4035⟩⟩,⟨⟨⟨Z247,Z4162,Z247,Z247⟩,Z1239,(R u48 Z2230 48),(R u63 Z3242 63)⟩,⟨Z525,Z1520,(R u34 (R u18 Z2551 18) 34),Z3848⟩,⟨(R u48 Z793 48),(R u34 Z1802 34),Z2757,(R Z3973 u79 79)⟩,⟨(R Z1048 u29 29),(R u48 Z2025 48),Z2992,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4096,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1121 82),Z2093,(R u63 Z3036 63)⟩,⟨Z332,(R u82 Z1323 82),(R u109 Z2309 109),Z3488⟩,⟨(R Z588 u140 140),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u119 Z2626 119),Z3913⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1877 u45 45),(R u127 (R u119 Z2840 119) 127),Z4003⟩⟩,⟨⟨⟨Z139,Z4117,Z139,Z139⟩,Z1187,(R u98 Z2148 98),(R u63 Z3125 63)⟩,⟨Z404,Z1395,(R u109 Z2362 109),Z3602⟩,⟨(R u93 Z652 93),(R u98 Z1735 98),Z2682,Z3935⟩,⟨Z936,(R u98 Z1937 98),(R u119 Z2889 119),Z4020⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4150,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1216,Z2205,(R (R Z3224 u125 125) u128 128)⟩,⟨Z486,(R u93 Z1490 93),(R (R u48 Z2457 48) u176 176),Z3756⟩,⟨Z777,Z1779,(R (R Z2724 u55 55) u181 181),Z3958⟩,⟨(R u18 Z983 18),(R u119 Z1987 119),Z2948,Z4039⟩⟩,⟨⟨⟨Z283,Z4166,Z283,Z283⟩,Z1265,(R u48 Z2236 48),(R u63 Z3265 63)⟩,⟨Z531,(R u63 Z1562 63),(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨Z814,(R u34 Z1814 34),Z2781,(R Z3977 u79 79)⟩,⟨(R u93 Z1063 93),Z2041,Z2998,Z4074⟩⟩⟩,⟨⟨⟨⟨Z88,Z4101,Z88,Z88⟩,(R (R Z1153 u55 55) u151 151),(R u109 Z2103 109),Z3081⟩,⟨(R Z352 u79 79),Z1350,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3495⟩,⟨Z598,(R u34 (R u1 Z1666 1) 34),(R u119 Z2633 119),Z3917⟩,⟨(R u82 Z906 82),(R u109 Z1887 109),(R u127 (R u119 Z2847 119) 127),Z4007⟩⟩,⟨⟨⟨Z173,Z4121,Z173,Z173⟩,Z1192,(R u98 Z2157 98),Z3182⟩,⟨(R u1 Z421 1),Z1400,Z2374,Z3633⟩,⟨(R u109 (R u93 Z664 93) 109),(R u98 Z1742 98),Z2695,Z3939⟩,⟨Z949,(R u98 Z1944 98),Z2912,Z4026⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4154,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1223,(R (R Z2219 u111 111) u123 123),(R (R Z3228 u94 94) u125 125)⟩,⟨(R Z509 u66 66),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R u48 Z2461 48) u176 176),Z3793⟩,⟨Z783,Z1789,Z2736,(R Z3962 u79 79)⟩,⟨(R u82 Z1000 82),Z2011,(R (R Z2961 u123 123) u125 125),Z4045⟩⟩,⟨⟨(R Z298 u66 66),(R u93 Z1274 93),Z2247,(R u63 (R u48 Z3270 48) 63)⟩,⟨Z547,(R u63 Z1573 63),Z2594,(R Z3897 u79 79)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1829 98),Z2788,Z3982⟩,⟨Z1076,Z2056,Z3013,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4089,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1089 18),(R Z2063 u112 112),(R u63 Z3023 63)⟩,⟨Z314,(R u18 Z1290 18),Z2259,Z3317⟩,⟨(R Z560 u79 79),Z1623,Z2614,Z3903⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1840 98),Z2799,Z3990⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4108,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u119 Z1162 119),(R u34 Z2122 34),(R Z3096 u188 188)⟩,⟨Z382,Z1381,(R u48 Z2341 48),Z3521⟩,⟨Z613,(R u98 (R u65 Z1694 65) 98),Z2652,Z3923⟩,⟨(R u82 Z914 82),Z1905,Z2859,Z4012⟩⟩,⟨⟨⟨Z187,Z4143,Z187,Z187⟩,Z1208,Z2170,Z3194⟩,⟨(R u65 Z446 65),Z1406,(R u63 (R u48 Z2392 48) 63),Z3642⟩,⟨Z704,Z1754,Z2708,Z3946⟩,⟨Z963,Z1958,Z2931,Z4031⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4159,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1228,Z2227,(R u63 Z3237 63)⟩,⟨Z519,Z1514,Z2537,Z3816⟩,⟨Z789,Z1796,Z2753,(R Z3968 u79 79)⟩,⟨Z1023,(R u48 Z2019 48),Z2972,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4093,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1109 82),(R Z2086 u45 45),(R u63 Z3030 63)⟩,⟨Z320,(R u18 Z1305 18),(R Z2271 u112 112),Z3327⟩,⟨Z565,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R Z2620 u55 55) u179 179),Z3910⟩,⟨(R u82 (R u65 Z862 65) 82),Z1855,Z2805,Z3994⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4112,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R u34 Z2134 34),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z401,(R (R Z1391 u92 92) u123 123),(R u48 Z2345 48),Z3560⟩,⟨Z618,(R u98 Z1730 98),Z2673,Z3929⟩,⟨Z924,(R u34 Z1922 34),(R (R Z2883 u55 55) u184 184),Z4016⟩⟩,⟨⟨⟨Z194,Z4147,Z194,Z194⟩,Z1213,(R Z2195 u171 171),(R Z3200 u190 190)⟩,⟨(R u65 Z452 65),Z1413,(R u48 Z2440 48),Z3703⟩,⟨(R Z720 u94 94),Z1769,Z2720,Z3955⟩,⟨(R u18 Z971 18),(R (R Z1983 u55 55) u167 167),(R Z2935 u185 185),Z4036⟩⟩,⟨⟨⟨Z275,Z4163,Z275,Z275⟩,Z1251,Z2231,(R u63 Z3243 63)⟩,⟨Z528,(R Z1521 u29 29),(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨(R u48 Z795 48),(R u34 Z1810 34),Z2767,(R Z3974 u79 79)⟩,⟨(R u93 Z1051 93),(R u48 Z2026 48),Z2994,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4097,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1126 u94 94),Z2094,(R u63 Z3037 63)⟩,⟨Z333,(R u82 Z1334 82),(R u109 Z2311 109),Z3489⟩,⟨Z592,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u119 Z2627 119),Z3914⟩,⟨(R u82 Z901 82),(R u109 Z1880 109),(R u127 (R u119 Z2841 119) 127),Z4004⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4118,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1189,(R u98 Z2151 98),(R u63 Z3126 63)⟩,⟨Z405,Z1397,(R u109 Z2363 109),Z3603⟩,⟨(R u109 Z653 109),(R u98 Z1736 98),Z2690,Z3936⟩,⟨Z940,(R u98 Z1938 98),(R u119 Z2892 119),Z4021⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4151,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1217,Z2211,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z489,(R (R (R u93 Z1494 93) u94 94) u95 95),(R (R u48 Z2458 48) u176 176),Z3765⟩,⟨Z778,Z1780,(R u119 Z2727 119),Z3959⟩,⟨(R u18 Z985 18),(R u119 Z1990 119),Z2958,Z4042⟩⟩,⟨⟨⟨Z287,Z4167,Z287,Z287⟩,(R u93 Z1267 93),(R u48 Z2240 48),(R u63 Z3266 63)⟩,⟨Z541,(R u63 Z1563 63),(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨Z815,(R u98 Z1826 98),Z2782,(R Z3978 u79 79)⟩,⟨(R u93 Z1064 93),Z2044,Z3003,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4102,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1154 u55 55) u151 151),Z2106,Z3091⟩,⟨Z353,(R Z1363 u155 155),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3496⟩,⟨Z600,(R u34 (R u1 Z1668 1) 34),Z2636,Z3918⟩,⟨(R u82 Z907 82),(R u109 Z1892 109),(R u127 (R u119 Z2849 119) 127),Z4008⟩⟩,⟨⟨⟨Z174,Z4122,Z174,Z174⟩,Z1196,(R u98 Z2158 98),Z3183⟩,⟨(R u1 Z426 1),Z1401,Z2375,Z3635⟩,⟨Z671,(R u98 (R Z1745 u66 66) 98),Z2696,(R Z3940 u79 79)⟩,⟨Z951,(R u98 Z1948 98),Z2917,Z4027⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4155,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1224,(R (R Z2221 u111 111) u123 123),(R u63 Z3232 63)⟩,⟨(R Z510 u66 66),(R (R (R u93 Z1498 93) u94 94) u125 125),Z2488,Z3794⟩,⟨(R u48 Z784 48),Z1790,(R u119 Z2738 119),(R Z3963 u79 79)⟩,⟨(R u82 Z1008 82),(R u48 Z2013 48),(R Z2963 u125 125),Z4046⟩⟩,⟨⟨Z300,Z1277,Z2252,(R u63 Z3271 63)⟩,⟨Z548,Z1606,Z2596,Z3898⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1836 98),Z2789,Z3983⟩,⟨(R u18 Z1077 18),(R Z2058 u112 112),Z3015,Z4079⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
