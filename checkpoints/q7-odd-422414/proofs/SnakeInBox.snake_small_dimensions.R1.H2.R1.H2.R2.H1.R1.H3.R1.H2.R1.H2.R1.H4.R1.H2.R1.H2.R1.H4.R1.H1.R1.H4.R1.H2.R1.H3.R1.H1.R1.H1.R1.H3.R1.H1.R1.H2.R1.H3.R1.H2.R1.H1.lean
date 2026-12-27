import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2457767 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 113259898847256) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 128654538801323) (lf 44535523139599) (lf 134706483716307)) (node (node (lf 7674638256168252850312) (lf 16241770610) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7852204085) (lf 14564368595) (lf 3383707)) (node (node (lf 32437673615379) (lf 16242221170) (lf 32437673615379) (lf 32437673615379)) (lf 102816351084699) (lf 995415378645057692) (lf 3260741)) (node (lf 270361) (lf 127007486189767) (lf 1049465172316979368) (lf 3285391))) (node (node (node (lf 11342651529) (lf 113260167282716) (lf 11342651529) (lf 11342651529)) (lf 15906218125) (lf 5436465229) (lf 112434676543674628493180980)) (node (node (lf 117108525703317) (lf 117660227125306) (lf 117108525703317) (lf 117108525703317)) (lf 34638441930791) (lf 119311441748167) (lf 3408159)) (node (lf 1286173) (lf 8389107757) (lf 193520355475488) (lf 3490127)) (node (lf 1417385) (lf 12101532530700077023240) (lf 129207784521898) (lf 3342709))) (node (node (node (lf 112710479126669) (lf 117658348077086) (lf 112710479126669) (lf 112710479126669)) (lf 7583703081) (lf 114912858284177) (lf 68726792364093)) (node (node (lf 100615985504407) (lf 16241279043) (lf 100615985504407) (lf 100615985504407)) (lf 3825655861) (lf 12765570287955625001034) (lf 3309867)) (node (lf 8117414157133615890572) (lf 4228309023) (lf 893029) (lf 3490139)) (node (lf 15503532199) (lf 58829174300683) (lf 139104127639725) (lf 3359103))) (node (node (node (lf 13892837519) (lf 15435874339) (lf 13892837519) (lf 13892837519)) (lf 63225610002451) (lf 102158438020455122562727954) (lf 2064624)) (node (node (lf 119307280490633) (lf 131955757547606) (lf 119307280490633) (lf 119307280490633)) (lf 101717040857256) (lf 68725718605901) (lf 3440955)) (node (lf 1318945) (lf 11953940565911115726914) (lf 127558852821190) (lf 3359079)) (node (lf 15637749927) (lf 7315529805) (lf 132507057856689) (lf 117657408552976)))) (node (node (node (node (lf 1630345) (lf 15369175064) (lf 1630345) (lf 1630345)) (lf 4094009387) (lf 12322848423588720623630) (lf 134156727894226)) (node (node (lf 5570207763) (lf 113261912113206) (lf 5570207763) (lf 5570207763)) (lf 93091568025198314593337364) (lf 14832836821) (lf 3457297)) (node (node (lf 50031738740763) (lf 131956831289446) (lf 50031738740763) (lf 50031738740763)) (lf 102816283967642) (lf 778331) (lf 3211591)) (node (lf 88521357598865) (lf 15503794375) (lf 59930565173291) (lf 3482023))) (node (node (node (lf 1812062219) (lf 15369207836) (lf 1812062219) (lf 1812062219)) (lf 97318524477583) (lf 7583965263) (lf 1103514964915290292)) (node (node (lf 17044108140563) (lf 126456320278586) (lf 17044108140563) (lf 17044108140563)) (lf 11437260579666835947542) (lf 118761685926086) (lf 3178789)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 1859683) (lf 3277139)) (node (lf 1876141) (lf 14564335817) (lf 68726792478797) (lf 3424633))) (node (node (node (lf 17043571204107) (lf 126454441230366) (lf 17043571204107) (lf 17043571204107)) (lf 132503030849709) (lf 1080978823360118984) (lf 1711436585126035516)) (node (node (lf 118209782161559) (lf 13825253454) (lf 118209782161559) (lf 118209782161559)) (lf 466999) (lf 121510733439131) (lf 3162419)) (node (lf 86441664369572614550798358) (lf 4094107697) (lf 1941733) (lf 3318163)) (node (lf 15503646887) (lf 120410416455883) (lf 8855504637150434525356) (lf 3473791))) (node (node (node (lf 44532435656719) (lf 16912449571) (lf 44532435656719) (lf 44532435656719)) (lf 102816619602099) (lf 133605361377491) (lf 3219847)) (node (node (lf 6789122479188201341064) (lf 15369715802) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 8389369933) (lf 3277117)) (node (lf 2214846489) (lf 1745101) (lf 127008761233574) (lf 3506535)) (node (lf 15637881001) (lf 14832738507) (lf 16175145137) (lf 126453501706256)))) (node (node (node (node (lf 1368215) (lf 133051108442136) (lf 1368215) (lf 1368215)) (lf 7315365933) (lf 114912858300559) (lf 2007157)) (node (node (lf 3422773267) (lf 15369420854) (lf 3422773267) (lf 3422773267)) (lf 16443154611) (lf 16443416725) (lf 3211543)) (node (node (lf 102815008792731) (lf 133056611369066) (lf 102815008792731) (lf 102815008792731)) (lf 4094124061) (lf 6376087639) (lf 3195211)) (node (lf 88521156264080) (lf 15503909063) (lf 13355929156955920744490) (lf 3391859))) (node (node (node (lf 5033385995) (lf 133051376877596) (lf 5033385995) (lf 5033385995)) (lf 792729753094504590) (lf 5436448785) (lf 206715971502136)) (node (node (lf 47830836387863) (lf 138550948364346) (lf 47830836387863) (lf 47830836387863)) (lf 101717107859607) (lf 119311441764505) (lf 3309861)) (node (lf 121506572230805) (lf 139100905971869) (lf 106994141370980030466244642) (lf 3424599)) (node (lf 56628540153895) (lf 14564270217) (lf 68726792233005) (lf 3539321))) (node (node (node (lf 1216014781417381898) (lf 138549069316126) (lf 1216014781417381898) (lf 1216014781417381898)) (lf 132503030833297) (lf 63227757764691) (lf 16980484317)) (node (node (lf 14429905047) (lf 131955220676686) (lf 14429905047) (lf 14429905047)) (lf 466997) (lf 120960977617050) (lf 3391797)) (node (lf 88521357615255) (lf 1441185969646010400) (lf 57731273482279) (lf 3473761)) (node (lf 2751782921) (lf 119860593524939) (lf 62129722695761) (lf 85771570872336))) (node (node (node (lf 97316510998665) (lf 13825851470) (lf 97316510998665) (lf 97316510998665)) (lf 102266796671155) (lf 133055538446547) (lf 3293443)) (node (node (lf 7969822190145161576584) (lf 138553095848026) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11584834534455804051498) (lf 139103053766869) (lf 3440961)) (node (lf 270367) (lf 1630279) (lf 7047274569) (lf 3359083)) (node (lf 58827831861259) (lf 15906513101) (lf 64329148555347) (lf 138548129792016)))) (node (node (node (node (lf 22541666230281) (lf 11678220316) (lf 22541666230281) (lf 22541666230281)) (lf 15906218155) (lf 114363102478478) (lf 68727329415253)) (node (node (lf 46732801122323) (lf 133053121708086) (lf 46732801122323) (lf 46732801122323)) (lf 16443220149) (lf 1540282755446358086) (lf 3522841)) (node (node (lf 102265185861787) (lf 138554706460786) (lf 102265185861787) (lf 102265185861787)) (lf 68723570860061) (lf 6376054815) (lf 3359055)) (node (lf 811043) (lf 4899528713) (lf 129207851638955) (lf 3539315))) (node (node (node (lf 42332338626571) (lf 100066161770526) (lf 42332338626571) (lf 42332338626571)) (lf 1450033) (lf 101553901283135817486237712) (lf 2072701)) (node (node (lf 47832446984211) (lf 1876035) (lf 47832446984211) (lf 47832446984211)) (lf 101167352135830) (lf 119311374549144) (lf 3260711)) (node (lf 8117288054694580748428) (lf 516155) (lf 133056612303075) (lf 3359067)) (node (lf 11745435815) (lf 50033081294923) (lf 139104396091627) (lf 3391869))) (node (node (node (lf 96217938927759) (lf 13825064995) (lf 96217938927759) (lf 96217938927759)) (lf 32439284441139) (lf 63227757748243) (lf 1139544861982818492)) (node (node (lf 10330428900450345598996) (lf 14362124374) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3825541145) (lf 6241869909) (lf 3506487)) (node (lf 87971601793174) (lf 581699) (lf 1612345848116068390) (lf 3162467)) (node (lf 7046897705) (lf 5436448843) (lf 1657386792527921232) (lf 100065222246416))) (node (node (node (lf 6493974569610265067656) (lf 1876142) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3825639475) (lf 5704933397) (lf 3449251)) (node (node (lf 32437673631771) (lf 15705350250) (lf 32437673631771) (lf 32437673631771)) (lf 11584834533905444192282) (lf 139103053766813) (lf 3547567)) (node (lf 2214830097) (lf 56630687948871) (lf 108807456308923179341512744) (lf 3178861)) (node (lf 129204361732267) (lf 15906480269) (lf 1666395641519816786) (lf 11678187544))))) (node (node (node (node (node (lf 1171593) (lf 117657945423896) (lf 1171593) (lf 1171593)) (lf 128655344107691) (lf 44535523106831) (lf 134706483716275)) (node (node (lf 1543675923) (lf 16912859260) (lf 1543675923) (lf 1543675923)) (lf 4094074901) (lf 14832804051) (lf 3211529)) (node (node (lf 50029859659795) (lf 16912449637) (lf 50029859659795) (lf 50029859659795)) (lf 103366643826858) (lf 1135028616763703452) (lf 3293509)) (node (lf 270353) (lf 13893181639) (lf 1080992018976014504) (lf 3375473))) (node (node (node (lf 92919001391241) (lf 117658213859356) (lf 92919001391241) (lf 92919001391241)) (lf 8707709976289488486540) (lf 62127843434573) (lf 139104664576213)) (node (node (lf 116560313385109) (lf 119859250413626) (lf 116560313385109) (lf 116560313385109)) (lf 31339772698647) (lf 119311441748119) (lf 3440927)) (node (lf 33537319477275) (lf 8389107741) (lf 1585318752055590944) (lf 3539279)) (node (lf 1482921) (lf 14027399367) (lf 1941613) (lf 3252619))) (node (node (node (lf 112161729937549) (lf 119857371365406) (lf 112161729937549) (lf 112161729937549)) (lf 7583703057) (lf 132505178595473) (lf 1711436585663037532)) (node (node (lf 118208171548823) (lf 16912449603) (lf 118208171548823) (lf 118208171548823)) (lf 3825655861) (lf 12765570287955625000986) (lf 3326251)) (node (lf 1302559) (lf 4228358193) (lf 958565) (lf 3539291)) (node (lf 12282355879) (lf 99739700883462732043010058) (lf 130307900154029) (lf 3383707))) (node (node (node (lf 13892968591) (lf 15704342563) (lf 13892968591) (lf 13892968591)) (lf 92484965266054652776169490) (lf 120410953392339) (lf 3162371)) (node (node (lf 119309428007061) (lf 133055269191766) (lf 119309428007061) (lf 119309428007061)) (lf 101717040857240) (lf 68725718605853) (lf 3473723)) (node (lf 18144022470681) (lf 1679561) (lf 127558852821158) (lf 3408231)) (node (lf 12416589993) (lf 7315628109) (lf 16175177937) (lf 119856431841296)))) (node (node (node (node (lf 1237135) (lf 126454038577176) (lf 1237135) (lf 1237135)) (lf 7315234859) (lf 12322848423588720590862) (lf 134156727894194)) (node (node (lf 1812127763) (lf 117659958689846) (lf 1812127763) (lf 1812127763)) (lf 12416622771) (lf 16443449557) (lf 3522833)) (node (node (lf 50031738707987) (lf 133056342933606) (lf 50031738707987) (lf 50031738707987)) (lf 1548349) (lf 778327) (lf 3293511)) (node (lf 88521223381137) (lf 127008023109831) (lf 1630362445917470794) (lf 3506545))) (node (node (node (lf 2885804043) (lf 126454307012636) (lf 2885804043) (lf 2885804043)) (lf 96218744414351) (lf 5436465169) (lf 1135041811574325428)) (node (node (lf 30238247673875) (lf 128655343566906) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579666835849238) (lf 118761685926038) (lf 3195173)) (node (lf 85837127663781805736280076) (lf 103916399599773) (lf 63229100089443) (lf 3342675)) (node (lf 1876149) (lf 15638077641) (lf 68726792478765) (lf 3449251))) (node (node (node (lf 43432789811215) (lf 128653464518686) (lf 43432789811215) (lf 43432789811215)) (lf 97318524493969) (lf 1080978823225868432) (lf 16980549869)) (node (node (lf 12282224791) (lf 15369617486) (lf 12282224791) (lf 12282224791)) (lf 3825655849) (lf 121510733373595) (lf 3277107)) (node (lf 86441664369572614550798350) (lf 4094107681) (lf 2007269) (lf 3375457)) (node (lf 1384489) (lf 129206509478091) (lf 9298226494919463764140) (lf 3506559))) (node (node (node (lf 82209907429036952849072140) (lf 12215238710) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 133602945179827) (lf 119861130461395) (lf 3227907)) (node (node (lf 7969714099905612644488) (lf 126458467762266) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33539064487979) (lf 6241755165) (lf 3350935)) (node (lf 2214846489) (lf 1876173) (lf 1908841) (lf 3211625)) (node (lf 15637749897) (lf 15906480331) (lf 16174948529) (lf 128652524994576)))) (node (node (node (node (lf 1630359) (lf 138548666662936) (lf 1630359) (lf 1630359)) (lf 11879686315) (lf 113813078204559) (lf 8389566579)) (node (node (lf 5570256915) (lf 126456051843126) (lf 5570256915) (lf 5570256915)) (lf 12685090997) (lf 9003002018649834406036) (lf 3375385)) (node (node (lf 120407194837147) (lf 138554169589866) (lf 120407194837147) (lf 120407194837147)) (lf 8389107771) (lf 6376087631) (lf 3244363)) (node (lf 319523) (lf 1646665) (lf 1630361895557480490) (lf 3424627))) (node (node (node (lf 5033517067) (lf 138548935098396) (lf 5033517067) (lf 5033517067)) (lf 96768768688270) (lf 7583965257) (lf 25233883192)) (node (node (lf 47832447000599) (lf 13825065027) (lf 47832447000599) (lf 47832447000599)) (lf 100617327796375) (lf 119311441666201) (lf 3326245)) (node (lf 121506572230797) (lf 139100905906333) (lf 133606435250403) (lf 3473751)) (node (lf 1324087979945549858) (lf 15638012041) (lf 110016382146554406048989228) (lf 3187075))) (node (node (node (lf 10671497359) (lf 1425443) (lf 10671497359) (lf 10671497359)) (lf 132503030800529) (lf 63228026200147) (lf 16980484285)) (node (node (lf 1253401) (lf 133054732320846) (lf 1253401) (lf 1253401)) (lf 3825541145) (lf 120960977551514) (lf 3359031)) (node (lf 88521357615247) (lf 1441185969645944864) (lf 57731273252903) (lf 3490145)) (node (lf 3825606697) (lf 128656686547147) (lf 62129722695729) (lf 86871082516496))) (node (node (node (lf 114910844559501) (lf 14362722390) (lf 114910844559501) (lf 114910844559501)) (lf 133053122248883) (lf 1744981) (lf 3318163)) (node (node (lf 1269787) (lf 15435874405) (lf 1269787) (lf 1269787)) (lf 11584834534455804051482) (lf 121510733455517) (lf 3473729)) (node (lf 2214830105) (lf 47834058006599) (lf 7047274537) (lf 3391851)) (node (lf 10994520700901422022666) (lf 14027432077) (lf 64329148555315) (lf 85772107743256)))) (node (node (node (node (lf 40133852274697) (lf 100066027552796) (lf 40133852274697) (lf 40133852274697)) (lf 12685025453) (lf 114363102445710) (lf 8389566549)) (node (node (lf 10182981059645284720658) (lf 138550679928886) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 9002857885867424759956) (lf 1540282755446358038) (lf 3244315)) (node (lf 119857371906203) (lf 4094074909) (lf 6375989279) (lf 3408207)) (node (lf 368681) (lf 7047094345) (lf 129758144512202) (lf 3178869))) (node (node (node (lf 24740957921293) (lf 102265185058846) (lf 24740957921293) (lf 24740957921293)) (lf 3288702993) (lf 132505178595533) (lf 68727329366109)) (node (node (lf 47832447049751) (lf 15435874371) (lf 47832447049751) (lf 47832447049751)) (lf 101167352037526) (lf 119311240331416) (lf 3309863)) (node (lf 8117414157133615939732) (lf 516151) (lf 1876069) (lf 3391835)) (node (lf 127005338443943) (lf 50032947060747) (lf 132507057873101) (lf 3416479))) (node (node (node (lf 113810124972175) (lf 14362001443) (lf 113810124972175) (lf 113810124972175)) (lf 32439150206995) (lf 63228026183699) (lf 778303)) (node (node (lf 10330428900450345598984) (lf 15369683030) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 101717107974297) (lf 6241869901) (lf 3522871)) (node (lf 87971601793166) (lf 614467) (lf 1612345298024710182) (lf 3195235)) (node (lf 7046766601) (lf 6241755211) (lf 1657386792527921200) (lf 102264245534736))) (node (node (node (lf 7674566190327676371080) (lf 15436464230) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094074931) (lf 7852499029) (lf 3482023)) (node (node (lf 50029859676187) (lf 16107044965) (lf 50029859676187) (lf 50029859676187)) (lf 103916399648939) (lf 139103053717661) (lf 3178821)) (node (lf 270365) (lf 12027664488512367419458) (lf 132506789404873) (lf 3244397)) (node (lf 129205167038635) (lf 8707854109071898132620) (lf 1666395641519816754) (lf 100065759117336))))) (node (node (node (node (node (lf 1237129) (lf 119856968712216) (lf 1237129) (lf 1237129)) (lf 1417261) (lf 43435743043599) (lf 134706483585203)) (node (node (lf 1812111379) (lf 102266795671606) (lf 1812111379) (lf 1812111379)) (lf 7852236853) (lf 16443416787) (lf 3211535)) (node (node (lf 32437673615371) (lf 16913309820) (lf 32437673615371) (lf 32437673615371)) (lf 103366643826842) (lf 1135028616763637916) (lf 3342661)) (node (lf 88521357631641) (lf 127008023060679) (lf 1925227) (lf 3441009))) (node (node (node (lf 110511187435657) (lf 119857237147676) (lf 110511187435657) (lf 110511187435657)) (lf 97318524510375) (lf 5436465225) (lf 139104664576181)) (node (node (lf 116560313417877) (lf 12483076154) (lf 116560313417877) (lf 116560313417877)) (lf 34638307581975) (lf 119311441649815) (lf 3490079)) (node (lf 51129505521691) (lf 95509714816837451367415836) (lf 193520355377184) (lf 3260753)) (node (lf 1876137) (lf 14564270279) (lf 68727060930667) (lf 3375481))) (node (node (node (lf 112161730035853) (lf 10604027934) (lf 112161730035853) (lf 112161730035853)) (lf 11216124826914660876304) (lf 132505178579089) (lf 1711436585663037500)) (node (node (lf 12282175639) (lf 117661569302606) (lf 12282175639) (lf 12282175639)) (lf 3825655849) (lf 12765570287955624935450) (lf 3211569)) (node (lf 18144022421519) (lf 4228325425) (lf 1876195) (lf 3244381)) (node (lf 127005875364007) (lf 99740291179273090748661770) (lf 9298240007368016167116) (lf 3408255))) (node (node (node (lf 113811198828687) (lf 16107044899) (lf 113811198828687) (lf 113811198828687)) (lf 92487031301390908245950482) (lf 133605092925651) (lf 3187075)) (node (node (lf 119307817394313) (lf 138552827412566) (lf 119307817394313) (lf 119307817394313)) (lf 101717040758936) (lf 8389369941) (lf 3506491)) (node (lf 2214846493) (lf 1745097) (lf 1044962122311188646) (lf 3424615)) (node (lf 15637815465) (lf 100344827939109294114947084) (lf 16175177905) (lf 9664503824)))) (node (node (node (node (lf 1368207) (lf 128653061865496) (lf 1368207) (lf 1368207)) (lf 4094042157) (lf 12322848423038629232654) (lf 134156727763122)) (node (node (lf 3422740499) (lf 119858981978166) (lf 3422740499) (lf 3422740499)) (lf 12685058227) (lf 14564368533) (lf 3178773)) (node (node (lf 85231410240267290920763402) (lf 138553901154406) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 4094124085) (lf 778319) (lf 3424585)) (node (lf 88521290514584) (lf 14430101703) (lf 1630362445917470762) (lf 3539313))) (node (node (node (lf 5033287691) (lf 128653330300956) (lf 5033287691) (lf 5033287691)) (lf 792729753094504590) (lf 62127843434513) (lf 7852597305)) (node (node (lf 47830433718291) (lf 131953878499386) (lf 47830433718291) (lf 47830433718291)) (lf 11437260579116744491030) (lf 118761685827734) (lf 3227941)) (node (lf 121506840682651) (lf 139100906021037) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 125356406571176) (lf 14027399305) (lf 68727060930637) (lf 3473785))) (node (node (node (lf 43432789794827) (lf 131951999451166) (lf 43432789794827) (lf 43432789794827)) (lf 132503030849705) (lf 1728595) (lf 16980549853)) (node (node (lf 14429708439) (lf 126457662455886) (lf 14429708439) (lf 14429708439)) (lf 3825655833) (lf 120410684874907) (lf 3309875)) (node (lf 86441664369572614550765582) (lf 3825606689) (lf 1892455) (lf 3408225)) (node (lf 3288670247) (lf 129207314784459) (lf 9298240007367613317292) (lf 3539327))) (node (node (node (lf 82209907429036952849055752) (lf 12483674170) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 133603213615283) (lf 133055269994707) (lf 3260675)) (node (node (lf 7969822190145161576596) (lf 128657491050586) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33539064487963) (lf 8389369885) (lf 3375425)) (node (lf 2214846481) (lf 1876181) (lf 7584161895) (lf 3309929)) (node (lf 1400875) (lf 13758980237) (lf 1085497268139327664) (lf 131951059927056)))) (node (node (node (node (lf 1630375) (lf 86871887822876) (lf 1630375) (lf 1630375)) (lf 12684992683) (lf 114363102478534) (lf 7852679253)) (node (node (lf 5570453523) (lf 128655075131446) (lf 5570453523) (lf 5570453523)) (lf 12416622741) (lf 1761367) (lf 3424537)) (node (node (lf 120409073885339) (lf 133057014022256) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860085) (lf 6376087583) (lf 3342667)) (node (lf 352291) (lf 5436416071) (lf 130307900334283) (lf 3473779))) (node (node (node (lf 1155085) (lf 10603487262) (lf 1155085) (lf 1155085)) (lf 96768768655502) (lf 5436416017) (lf 25233784888)) (node (node (lf 30238650327059) (lf 14362001475) (lf 30238650327059) (lf 30238650327059)) (lf 828762948696850582) (lf 119311374647496) (lf 3162407)) (node (lf 121508719763613) (lf 1135011022429913260) (lf 128658297356515) (lf 3490135)) (node (lf 1324114368224616482) (lf 8560262142083443769480) (lf 110016824868412175078228012) (lf 3219847))) (node (node (node (lf 11745239183) (lf 12214255651) (lf 11745239183) (lf 11745239183)) (lf 1080961228892078224) (lf 63228026216531) (lf 16980353213)) (node (node (lf 31338296188951) (lf 138552290541646) (lf 31338296188951) (lf 31338296188951)) (lf 466985) (lf 120410617757850) (lf 3408183)) (node (lf 720663361889681550) (lf 1441185969377509408) (lf 1612345848116297798) (lf 3514795)) (node (lf 3288670217) (lf 128657491853515) (lf 62129722499121) (lf 9663963152))) (node (node (node (lf 114909770817673) (lf 14631157850) (lf 114909770817673) (lf 114909770817673)) (lf 133053390684339) (lf 6241820755) (lf 3326211)) (node (node (lf 17044376608787) (lf 15436914790) (lf 17044376608787) (lf 17044376608787)) (lf 11584834534455803985946) (lf 139103053766861) (lf 3506497)) (node (lf 2214830105) (lf 56630151028807) (lf 7584161865) (lf 3441003)) (node (lf 10994736873683535806474) (lf 15906611405) (lf 64329148424243) (lf 86871619387416)))) (node (node (node (node (lf 1188989886728896521) (lf 102265050841116) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 15906250925) (lf 113813011087502) (lf 8389566517)) (node (node (lf 10182981059645553156114) (lf 12482797626) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1499191) (lf 1540282755446259734) (lf 3522845)) (node (lf 119859250954395) (lf 8389107765) (lf 6241787937) (lf 3440975)) (node (lf 434217) (lf 5436416009) (lf 129758144512170) (lf 3277173))) (node (node (node (lf 42333143965709) (lf 10603749406) (lf 42333143965709) (lf 42333143965709)) (lf 7583703085) (lf 114912858316945) (lf 68727329366077)) (node (node (lf 10256777044238889312274) (lf 15704342595) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 100617260679318) (lf 1794139) (lf 3326247)) (node (lf 8117414157133615939724) (lf 516127) (lf 827491) (lf 3440987)) (node (lf 12282306727) (lf 58829979639883) (lf 132507057873069) (lf 3441021))) (node (node (node (lf 113811198713999) (lf 14630469667) (lf 113811198713999) (lf 113811198713999)) (lf 32439284424723) (lf 102157552558725185994768402) (lf 25636356158)) (node (node (lf 119307817394327) (lf 126458199326806) (lf 119307817394327) (lf 119307817394327)) (lf 101717107875993) (lf 8389369947) (lf 3359035)) (node (lf 87971601760398) (lf 680003) (lf 128108608413863) (lf 3309923)) (node (lf 11879653543) (lf 7315497035) (lf 1657386792527724592) (lf 9664225296))) (node (node (node (lf 7674638247921714299016) (lf 15704899690) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852171315) (lf 6241820693) (lf 3514795)) (node (node (lf 50029725442067) (lf 16108003440) (lf 50029725442067) (lf 50029725442067)) (lf 103916399648923) (lf 139103053652125) (lf 3195205)) (node (lf 2214797329) (lf 12027736546106405347394) (lf 132506789404841) (lf 3309933)) (node (lf 129205167055019) (lf 1695823) (lf 1666395641519685682) (lf 102264782405656))))) (node (node (node (node (node (lf 1368201) (lf 10201374744) (lf 1368201) (lf 1368201)) (lf 3288703019) (lf 12322848423588720623686) (lf 133605898215603)) (node (node (lf 3422724115) (lf 12214362166) (lf 3422724115) (lf 3422724115)) (lf 7852171285) (lf 14295916693) (lf 3244303)) (node (node (lf 50029859659787) (lf 128658296356966) (lf 50029859659787) (lf 50029859659787)) (lf 103366643761306) (lf 1135028616360984732) (lf 3162439)) (node (lf 88521357631633) (lf 14430052551) (lf 59930565173323) (lf 3457393))) (node (node (node (lf 900812294652559497) (lf 10469810204) (lf 900812294652559497) (lf 900812294652559497)) (lf 97318524510351) (lf 62127843434569) (lf 134706483601589)) (node (node (lf 1237015) (lf 15369453626) (lf 1237015) (lf 1237015)) (lf 11437260579666835947558) (lf 118211661586583) (lf 3522847)) (node (lf 51131384569877) (lf 103916399665309) (lf 193520221159456) (lf 3162451)) (node (lf 1482925) (lf 15638012103) (lf 62129722712109) (lf 3408249))) (node (node (node (lf 1171471) (lf 15369224222) (lf 1171471) (lf 1171471)) (lf 97318524526737) (lf 132505178546321) (lf 1711436585662906428)) (node (node (lf 14429659287) (lf 119860592590926) (lf 14429659287) (lf 14429659287)) (lf 3825655833) (lf 12765570287405265141786) (lf 3244337)) (node (lf 17044242358287) (lf 4228325409) (lf 1908965) (lf 3342685)) (node (lf 15503581351) (lf 99740291233316286277107722) (lf 9298240007368016167084) (lf 3441023))) (node (node (node (lf 1187857) (lf 16241279011) (lf 1187857) (lf 1187857)) (lf 92487031319405306755432466) (lf 133605361361107) (lf 3195139)) (node (node (lf 119309428072601) (lf 14630559834) (lf 119309428072601) (lf 119309428072601)) (lf 101716906541208) (lf 6241820701) (lf 3522875)) (node (lf 2214846493) (lf 1876169) (lf 127558852591782) (lf 3457383)) (node (lf 12416524425) (lf 14027432139) (lf 16175145169) (lf 15369109520)))) (node (node (node (node (lf 1630351) (lf 131951596797976) (lf 1630351) (lf 1630351)) (lf 7315267629) (lf 114912858300615) (lf 133605831098546)) (node (node (lf 5570224147) (lf 12214640694) (lf 5570224147) (lf 5570224147)) (lf 12148170901) (lf 16443482325) (lf 3277077)) (node (node (lf 85232590957988797898440714) (lf 131957099724906) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 4094124077) (lf 778271) (lf 3162443)) (node (lf 88521290481808) (lf 15503843527) (lf 1630362445917274154) (lf 3359091))) (node (node (node (lf 2885902347) (lf 131951865233436) (lf 2885902347) (lf 2885902347)) (lf 96768768688294) (lf 7583965261) (lf 25233883240)) (node (node (lf 30238650343447) (lf 133053390143546) (lf 30238650343447) (lf 30238650343447)) (lf 101717107957911) (lf 118211594469526) (lf 3260709)) (node (lf 103914386186389) (lf 139100906021021) (lf 106994141352965631956762658) (lf 3408215)) (node (lf 1368103) (lf 15638143177) (lf 68727060930605) (lf 3506553))) (node (node (node (lf 1215988393138315274) (lf 133051511095326) (lf 1215988393138315274) (lf 1215988393138315274)) (lf 132503030849681) (lf 50033618231379) (lf 16980549821)) (node (node (lf 118209782210711) (lf 128656685744206) (lf 118209782210711) (lf 118209782210711)) (lf 3825639449) (lf 120960977617098) (lf 3326259)) (node (lf 86441664369572064459407374) (lf 1441185969646010416) (lf 57731273482311) (lf 3440993)) (node (lf 3825541159) (lf 129207314800843) (lf 1974385) (lf 83572547584016))) (node (node (node (lf 114910844559503) (lf 1425475) (lf 114910844559503) (lf 114910844559503)) (lf 133603213631667) (lf 133055538430163) (lf 3285391)) (node (node (lf 7969822186296669536392) (lf 131956025983066) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 32439015923739) (lf 105181121517887267174711324) (lf 3408193)) (node (lf 2214846481) (lf 125358554317000) (lf 62129454243913) (lf 3342697)) (node (lf 58827831877675) (lf 14832771277) (lf 1990771) (lf 133050571571216)))) (node (node (node (node (lf 891803995751956616) (lf 10469269532) (lf 891803995751956616) (lf 891803995751956616)) (lf 11611234445) (lf 936862535504150670) (lf 7852679221)) (node (node (lf 15944596496403) (lf 131953610063926) (lf 15944596496403) (lf 15944596496403)) (lf 16443187381) (lf 47834326425623) (lf 3490073)) (node (node (lf 120409073901723) (lf 138554572243056) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860077) (lf 6376054863) (lf 3391821)) (node (lf 417827) (lf 7047028807) (lf 130307900137643) (lf 3506547))) (node (node (node (lf 15944059559947) (lf 11678236702) (lf 15944059559947) (lf 15944059559947)) (lf 96218677297294) (lf 7583965201) (lf 206715971502136)) (node (node (lf 47830836371475) (lf 14630469699) (lf 47830836371475) (lf 47830836371475)) (lf 101167352135846) (lf 119311374647448) (lf 3211559)) (node (lf 6936696433977169445004) (lf 1135011022027194524) (lf 133056343867619) (lf 3539287)) (node (lf 100617059377319) (lf 1663051) (lf 110016824881924623227781164) (lf 3375485))) (node (node (node (lf 13892722831) (lf 12482723875) (lf 13892722831) (lf 13892722831)) (lf 1466419) (lf 50033618214931) (lf 139104664395965)) (node (node (lf 10330320810210796666888) (lf 119861129461846) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 466969) (lf 1810525) (lf 3424567)) (node (lf 720663361889681550) (lf 1441184869865881632) (lf 1612345848116297766) (lf 3539297)) (node (lf 7046832169) (lf 1679437) (lf 62129454063665) (lf 11678122000))) (node (node (node (lf 114910844690577) (lf 1425509) (lf 114910844690577) (lf 114910844690577)) (lf 1482805) (lf 7852433491) (lf 3350935)) (node (node (lf 17044376608779) (lf 15704342629) (lf 17044376608779) (lf 17044376608779)) (lf 11584825526706189451290) (lf 121510733389981) (lf 3522881)) (node (lf 2214830097) (lf 56630687899719) (lf 7584161833) (lf 3457387)) (node (lf 102816082665643) (lf 14832738445) (lf 63228563054643) (lf 10200834072)))) (node (node (node (node (lf 10268844169) (lf 10469531676) (lf 10268844169) (lf 10268844169)) (lf 12684992653) (lf 1712209) (lf 7852433461)) (node (node (lf 99516339658901) (lf 113262180548666) (lf 99516339658901) (lf 99516339658901)) (lf 31339772796951) (lf 12617996332616565440534) (lf 3359007)) (node (lf 119859250970779) (lf 4094009373) (lf 193520355475536) (lf 3457359)) (node (lf 10773348927599370633250) (lf 7047028745) (lf 129758144315562) (lf 3309941))) (node (node (node (lf 95118293082253) (lf 113260301500446) (lf 95118293082253) (lf 95118293082253)) (lf 3288670225) (lf 132505178595529) (lf 68727329235005)) (node (node (lf 10671562903) (lf 16107044931) (lf 10671562903) (lf 10671562903)) (lf 1515577) (lf 51133398278219) (lf 3244331)) (node (lf 8117414155484147122316) (lf 4228341791) (lf 860261) (lf 3473755)) (node (lf 127005875314855) (lf 50033081278475) (lf 139104127639757) (lf 3506557))) (node (node (node (lf 11745353871) (lf 1876003) (lf 11745353871) (lf 11745353871)) (lf 63225878470707) (lf 102158438002440724053245970) (lf 2072817)) (node (node (lf 119307817394325) (lf 128657222615126) (lf 119307817394325) (lf 119307817394325)) (lf 833265998702641304) (lf 6241869853) (lf 3391803)) (node (lf 87421510402190) (lf 811075) (lf 127008828350631) (lf 3342691)) (node (lf 12416524455) (lf 6241787981) (lf 1657386792259289136) (lf 113259361976336))) (node (node (node (lf 7674638256168252850316) (lf 16107552880) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094107701) (lf 7852433429) (lf 3547567)) (node (node (lf 50031738724379) (lf 16241279077) (lf 50031738724379) (lf 50031738724379)) (lf 103916399583387) (lf 1135028616763703500) (lf 3227973)) (node (lf 2214797329) (lf 118211393167559) (lf 128108608430249) (lf 3342701)) (node (lf 102266259734699) (lf 44535523139655) (lf 1666395090623021106) (lf 10201096216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d248dc4690951 0x176c1f0891d8a82 0x90c3eb491f8bbe 0x177c10785b49243) (w 0x143420349238bb2 0x248a493c429124b 0x155a491c5d90a82 0x247a494c1930332)) (q (w 0xdba0cdc19b039a 0x106c1e5891f8752 0xe8c20c492b883a 0x31c256492d883a) (w 0xf2c1b7837f125f 0x24ce49085de9263 0x1a7a49ac7c30ec1 0x24e637689378f86))) (q (q (w 0x1f0c376493b8292 0xcf40848148927b 0x250621e8418927f 0xd5437bc67f0ded) (w 0xd5433e86f49287 0x3cc18249458d4a 0x25263d587a8928f 0x1eac3c2494b8de2)) (q (w 0x253e2ef894d8f52 0x12ea4a8c24306a9 0x105430084a90752 0x254e311864b0b36) (w 0x12b24aac5330ac1 0x256620d89578016 0x12ba4adc3ab075e 0x12cc1b7495d818e)))) (q (q (q (w 0x166c1e5893112bf 0x192c2a5895d0c02 0x15b443d49318c46 0x1bc433c87a90c6e) (w 0xcec435496186aa 0x60416b896092c7 0x25864b189210ff2 0x5344b2c9370f49)) (q (w 0xb2405781710c66 0x225c426880f0a12 0xaf44b1896111de 0x18c02b8061001a) (w 0x152c49584a3008e 0x1eac3a749618c22 0x14944b4c7a912cf 0x5c44b6c63312d7))) (q (q (w 0x225c42685090592 0x143c292496f91de 0x90c2ef497182e2 0x25c442487d30ada) (w 0x18da4b9c74f0f0a 0x21243fa856d05ae 0x25d62b6862e8c6f 0x25d447581091151)) (q (w 0x1a7c0a480f3060a 0xcf44b8874b0d02 0x1ea431b81710a1e 0x11044b789730cf2) (w 0x34406683b5083e 0x258425680a7000a 0x193c32f86110c0a 0xdbc4ad8561079e))))) (q (q (q (q (w 0x254c2a586230796 0x2c49546379262 0x18dc495c4a9095e 0x1d2a31bc6230a96) (w 0x25c40a68931926e 0x25c402e883692a7 0x1ea433c874f12e6 0x1f2c32e495b92ea)) (q (w 0x1a944b7c67d12c3 0x19724bcc14d12ef 0x1e944bdc6810f82 0x25fe3e187a492fb) (w 0x152c31b86011255 0x25244ba46378c46 0x1f0c3a5492b92e6 0x26063e187c092e7))) (q (q (w 0x14944c1c65d0e96 0x261e49a87a4930b 0x26262b689750aaa 0x1d2c36ec7c30db9) (w 0x242421b87e89317 0x1c0c3a486b0931b 0x18ca4c7c361033e 0x19ec3b3499192fa)) (q (w 0x18de1c686369327 0x265613881fd10e5 0x66c4ca829d0365 0x19a43bc86b70337) (w 0x14c43ac875b0cca 0x216c2f789890ab2 0x1d842b688d9116a 0x1a043d486790f0a)))) (q (q (q (w 0x155a4cac9750f4a 0x1d6c35d85310336 0x199433486730ef2 0xdec38387090e16) (w 0x19e43b08785132a 0x25d43d287a90d02 0x22d442d85ef0ada 0x3420d419b91b2)) (q (w 0x15a42b083ab0cd3 0x66c46e870b8702 0x189431c83fd0c22 0x18dc2ce865f11c2) (w 0x166c1e5836f0726 0x66e2a586230c96 0x25d23adc9810f49 0x11ac307498192fa))) (q (q (w 0x166c1e786230336 0x1b4a0cdc64b0c6e 0x2c20e497f92fe 0x19724cbc599132b) (w 0x265c18188a10672 0x155c1b881af057a 0x1a043b087c10aaa 0x15b429489750f4a)) (q (w 0x26661e784ce932f 0xcec164897d0c61 0x266c4cb888a9337 0x15b44cc88d70a12) (w 0x14cc300860311ba 0x184431b88e10336 0x66e327864d0cbe 0x1054425841f12e1)))))) (q (q (q (q (q (w 0x107231bc4a7019e 0x6bc2ac8371001a 0x5324cbc56d057a 0x212c0238181067a) (w 0x324067841d101a 0x1d844cb80a7094e 0xafc15c469f8d3e 0x1d2c3d286370c62)) (q (w 0x18de2b6869f0d02 0x10540df83ab0b05 0x241c1c585690ac2 0x243c308854b0c6e) (w 0x7842c146378cbe 0x158420a83ab0d3f 0x265e32f838b0ad2 0x183c31b899b1129))) (q (q (w 0x265c483856d0c22 0x197c487854b11be 0x256a31bc19b0a12 0xea425d80c3083e) (w 0x12a4257841d082a 0x212c0b8852092b7 0x1fac1b0805b09b2 0x107c21b84330832)) (q (w 0x199437d87791246 0x1e142aa85310eb2 0x1a0433c87610e9e 0xf5c4ba87a50f52) (w 0x256c1b8837f06de 0x184428486370c0a 0x218c31186390bde 0x241c2b688f7117a)))) (q (q (q (w 0x243c2a588df132e 0x133a31bc65f0336 0x18dc476892388d2 0x18de0cd88df0c9a) (w 0x247a4adc00b0835 0x266e20d899787ce 0x267625484af0016 0x237c311854b071a)) (q (w 0x241a4cfc6370336 0x1fac2b484371256 0x106c02b8061001a 0x1f0c3c1492b87ce) (w 0xe3449583d49343 0x184431b899f08d2 0x66c46f865f121e 0x60c19d89528c6f))) (q (q (w 0x30c3f588951096 0xdbc25d843d0192 0x11c20f83a90a12 0x133c20e841511da) (w 0x12a425780a7133a 0x18dc29a86010716 0x19342a5819b11be 0x71443e419b8c46)) (q (w 0x15ac31bc8950ace 0x18cc31789070592 0x1d3c33c87a912ea 0xdba495c1830a4a) (w 0x267621e89538882 0x105420f892b0fd6 0x67a4cfc6110a96 0x6fc35881ad040a))))) (q (q (q (q (w 0x225438182bb0ce6 0xb24168857506c2 0x29c48381d9057e 0x25d4319862f089e) (w 0x1cb43d48499093a 0x1d2c3a786810cf2 0x10f43f581830a4a 0x107c1d1836f07ae)) (q (w 0x22f443186110a96 0x19ce1b8850b11ee 0xd41c083fb06dd 0x1a244ba806b120e) (w 0x1d4433c867b0f52 0x60c12185250e9e 0x21f201ac6110a96 0xd4035c7eb00ba))) (q (q (w 0x1aa01ac0470a16 0x19cc20c8035086e 0x192c26788ed133e 0x243c31286230c9a) (w 0xd60cd850b0cbe 0x25d4035c38f120d 0x19ce30887a507f7 0x1d64298898900d5)) (q (w 0x10bc1b086fb0cca 0x218c2f786110866 0x1ae1b888f7117a 0x1d3c33c87a907f5) (w 0x1264227806b0a4a 0x184433986810e5a 0x66c285865f121e 0xe0c1b7406b86e2)))) (q (q (q (w 0x4c0ae43fb8792 0x5840b8884b0ce7 0x104c1fd88ed00d6 0x1ae01a86230a96) (w 0x15c3f584371255 0x241c164863687f7 0x19e43d489750c66 0x1fac0c185250e9e)) (q (w 0xf9c1b784410756 0x152c1fd841b083e 0xd403583fb8c22 0x142c32f890f0c46) (w 0xfec4cf40358336 0x25d433e87ae80d7 0xe3c24c89070e6a 0x142c308806b06e2))) (q (q (w 0x197c4878035089a 0x25b201ac19b0c46 0x224c035c1830592 0x1ac3f643fb8fd2) (w 0x142c1fd8989112e 0x180c20f843d057a 0xf2c2cd84190a52 0x54009800f06de)) (q (w 0x152c1b8838f0706 0x192c311865f0c22 0x10441d6801680d7 0x104633f86a6875b) (w 0x107420d83cb12a5 0x1e8c3bd441380ae 0x67c2da86ad0c6f 0x16d431b86fe8d13))))))) (q (q (q (q (q (q (w 0x7f411b463786c2 0x25d247bc1c30d4f 0x90c21b892b929e 0x18c43f494f8ada) (w 0x70c15d49538836 0x26124d1c0c5133f 0x253c4a989a5883e 0x60c285865f0c22)) (q (w 0x254c4c6898492a7 0x254e0c1850b0cbe 0x225c4c6c06311ed 0x22a24d3c87f115a) (w 0x253c1fd887b131a 0xce419d89a7086e 0x197c308850b12a6 0x152c311806b0826))) (q (q (w 0x253e079830687f7 0x7f44a9c26f0605 0xcec3eb87db0fb2 0x1a043e0865d0672) (w 0x142c2b6862f0f4a 0x18441fd87ed0fd2 0x1ac209864f0cbe 0x152c31180350336)) (q (w 0x784385858287f7 0xfec29985610ad2 0xd432f854b00d6 0xdc420e40358336) (w 0x66e188882e80d7 0xfee41b81fd1075 0xaf2209c0a70571 0x572385c55b035e)))) (q (q (q (w 0xcec44247e9817e 0x142c46b49a78672 0x4240a549a98a12 0x266e4cd841c9357) (w 0x6fc2b381e9056d 0x24ce2b68932935b 0x26be284850f1085 0x14924d8c33910d9)) (q (w 0x71c2b349b38e96 0x1b263d986c8936b 0x26de0cf82650d52 0xa9a4dcc0cf02bd) (w 0x15742c049bb8592 0xc4c1a749bd874e 0x270614b862a937f 0xc5630e83150c89))) (q (q (w 0x270e1d183a90959 0x17644e2c9a10ec1 0x251e1858946938f 0xd040b580af0299) (w 0x272e36e86ec9393 0x158a4e6c481132d 0x1eec3a649cf838a 0xcbc18249d18f72)) (q (w 0x275616e80e893a7 0x1d4a4ebc33906a5 0x276e37a89d98eaa 0x1c824eec7890e3d) (w 0x19e436b47218eaa 0x277e49885228daf 0x27863dc87bb0ddd 0x1d2c4f1c7c30e71))))) (q (q (q (q (w 0x1b9633e86e493cb 0x1d024f3c7bb0dbd 0x19dc38246e58dca 0x27ae1c5841493d3) (w 0x134a4f6c7c70cb9 0x257a4f7c4f50792 0x1464462495f8962 0x145c42049f1907e)) (q (w 0x1b4a4f8c9f10a36 0x252c31949f38f86 0x27de4f986ec93eb 0x1cc24fcc25705e5) (w 0x27f635189fb8f56 0x1f0c39649ff893a 0x280e36b86a29403 0x1c72502c7890f91))) (q (q (w 0xb244454a0793f6 0x282e0e282bc9413 0x1d2a506c4f506dd 0x1eec3dc4a0f9402) (w 0x19f633e86a49423 0x1b2a352c0650465 0x19be35782670cde 0xd82509c8db0359)) (q (w 0x24140d64a158df6 0x67c33b86b2942f 0x1ace19d88388cef 0x151450cc54b0c15) (w 0x28764ed83529437 0x228250fc11702bd 0x7f41174a218a16 0x28960fe859e9447)))) (q (q (q (w 0x1b52513c06502bd 0x14cc2ce4a2993ce 0x28b628585229457 0x1d2c517c7c30e31) (w 0x1cea519c40b1463 0x130c3978a358f76 0x28e6299860e946f 0x159a51dc37f0835)) (q (w 0x21b251ec1bb0afa 0x1c7251fc837067e 0x146c41b4a418f56 0x7142b34a4390e2) (w 0x291e0e28236948b 0x292618983111065 0x19741a9893d0f81 0x20641918882927b))) (q (q (w 0x293619e88369497 0x293e285850f1081 0x213c528c52b1095 0x211a52ac50f14a7) (w 0x152c3044a578a1e 0x1d543e54a598a8a 0xea41f3844a94b7 0x1e1a52ec41b083a)) (q (w 0x29862ef8a5f8cf6 0x298e2a483f10b99 0x29961b283690895 0x18d2533c7c30ee1) (w 0x106a534c5d9129a 0x68c1714a6b871e 0x1eac3c942e385ca 0x1e4e1f383d485cb)))))) (q (q (q (q (q (w 0x1e3a3b8c9a10ee1 0x2686376878f8f86 0x562536c38d0835 0x29c60618a6f830a) (w 0x29ce0d081a705c1 0x134426a83e907a5 0x191c4f0835094eb 0x20fc031883693c3)) (q (w 0x1e0a53bc50f0a1a 0x1eec36a4a798f1e 0xe3420e4a7b8f22 0x29fe4b4852694fb) (w 0x18d21dac1e90769 0x19e43de4a818f4a 0x106a33cc7a90c8e 0x15242e54a83883e))) (q (q (w 0xa2c14983048b97 0x2a1e4e582f2950b 0x1ecc3314a8986a2 0x67c00086a91517) (w 0x2a3e2b58630951b 0xc12548c6150c65 0x1eec3c84a938616 0x1e443dd8762952b)) (q (w 0x21423c8c5ff0ab6 0x198c0004a978c26 0x1b4c15446638cca 0x19963d282570d02) (w 0x17f254cc0130835 0x84c1014a9b8c26 0x2a7e4e582f4953b 0x234a550c2c910d5)))) (q (q (q (w 0x14344444aa38a1a 0x2a9e08b84d0954b 0x2aa6284850d118d 0xbe2555c43f06dd) (w 0x1b9a556c65b04be 0x168c324467f8cfe 0x2ac61638802955f 0x29fc559c2cd0c65)) (q (w 0x14de2a2853694ff 0x107255ac06102b9 0x142c4624ab7879e 0x14344d483cf1573) (w 0x2aee4b486349353 0x167255ec56d0c69 0x19ec3794abf8b72 0x1434287883e8cf7))) (q (q (w 0x2b0e4d783cf1583 0x8d2562c1ed046d 0x7f41194ac7802a 0x19ee33d87869593) (w 0x20e2565c50f0fe9 0x97c2ff4acd8a1e 0x28362788a0c959f 0x143455c4ad1899e)) (q (w 0x2b4e28788369573 0x1dda56ac50f1095 0x164c37187778f12 0x86c11946e3955a) (w 0x7741194ad7842a 0x2b6e12f82f295b3 0x106a3b9c7bb0ee5 0x19fc1784add887e))))) (q (q (q (q (w 0x2b8602d819095bf 0x1bec393c7b30e4d 0x2b96308863295c7 0xf0c37d87b30e1d) (w 0x184c46a43c386c2 0x2b9e2b586348e1f 0x1922574c65b12a1 0x18420e4aeb8b4a)) (q (w 0x2bbe500878295db 0x1d92578c46909a9 0xe2c20e4af38f56 0x2bde00a84ae95eb) (w 0x12241b74af98022 0xfbc4e184ab15f7 0x2bfe032841895fb 0x12b2580c37f0829))) (q (q (w 0xe942554b03802a 0x2c1e1f484d0960b 0x12b2584c1a704a9 0x14ac37149cd939a) (w 0x2c2e1c684ae8dc7 0x1cba586c1a105cd 0x28a41544b0f8f76 0x177c4e285589453)) (q (w 0x2c463bb858e938b 0x28a2589c0650839 0x28a632d8aad04be 0x19223c2c7850bbd) (w 0x1bea340c6810f6e 0x2a2e1b080011516 0x97612c825d1519 0xaf258ac5290c15)))) (q (q (q (w 0x145c4394b1784de 0x9bc1844b1990e2 0x21cc28888749637 0x14d62a28534963b) (w 0x148258fc50d10e1 0xda42824a1d943a 0x10dc29245038a06 0x2c8e3aa878a9643)) (q (w 0x24ba592c4690955 0x123c3044b2792be 0x2cae23384d11653 0x2a1e1888a8713ad) (w 0x12ba596c3cf0829 0x19bc0cf4b05960a 0x2c1e58384d48cdf 0x2cbe28c80b10291))) (q (q (w 0x14da598c26f0c1d 0x1eec350455f8abe 0x2cd630989909667 0x1f1259bc9830a41) (w 0x19742608b39946a 0x2cf628484dd1677 0x6600c82d901b5 0xee61dc83bf1515)) (q (w 0x2cfe1d583a30acd 0x5325a0c3d3099d 0xd425a1c2a91406 0x18143144b458646) (w 0x27d41a84b478522 0x2d2608b830493eb 0x17fa5a5c9630cb9 0x1ce2177c59305de)))))))) (q (q (q (q (q (q (q (w 0x18ba340c4c10d02 0x1584304856b0c22 0x2d3e2d2858a969b 0x2d4624e8a0f0a49) (w 0x2a2a599cb330e75 0x13125a9c457089e 0x19725aac3bd01f6 0x1e0c3e585db0686)) (q (w 0x1ce43a087c30eaa 0x18ca1a1c4c10d02 0x14925abc5210696 0x10ac0a58b599262) (w 0x3e40a44b5b8096 0x25ac31a4b5d867e 0x118c1e84b5f8ada 0xe2c2574b6186de))) (q (q (w 0x2d9626e84c496c7 0x8da5b3c0350c19 0x27942904ad995b2 0x1d025b5c4c316d3) (w 0x1bac38a496f92de 0x2db600083c50cea 0x1e825b7c26f10d9 0x6cc31086bd0dd6)) (q (w 0x25d431a82d505a2 0x15b443b8853089e 0x1fe416b86348f43 0x1e8443984af0192) (w 0x1d942aa855706e2 0x1f1c3e187ab0f4a 0x21ec2b6865d0f82 0x9bc29485331362)))) (q (q (q (w 0x17bc01a8b670c12 0x197c43f887d089a 0x1e8614e88830a12 0x29341b8805b0835) (w 0x1f1c396865d0932 0x10dc3d587c30fae 0x2d7c3d487a5083e 0x15b416b81810c6a)) (q (w 0x2dc60c4815c96cf 0x2c8c3a94b7380b6 0x60c59089331647 0x2dca499c7d7086e) (w 0xf244a04b75817e 0x2de6137860a96ef 0x17625bdc0cb02bd 0x56a5bec56f0866))) (q (q (w 0x2dfe02d81870222 0x160a5c0c11302b5 0x2e0e31381ad0b7a 0x2e162928a31080d) (w 0x220a5c3ca030551 0x14825c4c87f0b72 0x260a4b3c73112ce 0x2d640a44b8b8682)) (q (w 0x2e3e21485d8971b 0xd0405d89ff0291 0x2e462be856293ff 0x21fa5c9c4250a49) (w 0x1d2c2dc85250852 0x1f0426e87c31106 0x15525cac65d166e 0x1fe25cbc75d0a62))))) (q (q (q (q (w 0x296c39a4b9982d6 0x2e6e24e8a5b8cba 0x14824bbc977127d 0x1f1432e4b9d8e9a) (w 0x2e862768b36973f 0x220c5d1c32f1031 0xaea5d2c4dd09be 0x2cda5d3c1bd05ba)) (q (w 0x2e2c2904ba989ba 0x2eae59185d89717 0x2eb63dc87bb0f89 0x2ec63218baf8cba) (w 0x1fe2382c70506c1 0x2ece06a816101da 0x18cc290849d057e 0x1eec3d3874d0e5e))) (q (q (w 0x220c26e86430f72 0x184424586230922 0x13742148b88976b 0x6b25c4c5210a4a) (w 0x29c15d85bd037a 0x25d424e82bf10fe 0x1eac3d287310c66 0x19743e087c70f86)) (q (w 0x2ede43c86110c4e 0x29c3dc8b0f0939 0x220c26e8bb50c86 0x1272587c6110c46) (w 0x1da4396855b054a 0x1d4c3a587550f86 0x2ed63db8644854b 0x6b42e681c11721)))) (q (q (q (w 0x158400a85628383 0x7040d08b831723 0x14cc30486270c46 0x28143b34b8386d2) (w 0x21fc2b685550cba 0x2ee606487f8940b 0x18d25ddc1711751 0x2ef62b68555130e)) (q (w 0x1b4a5dfc87b10fe 0xaa429086d392e6 0xd04057816b1783 0x2f163e4865c9787) (w 0x1552502ca0510f5 0x274432149c7938e 0x188c44184dd0a3e 0xc4c4364bc78c22))) (q (q (w 0x15b42148a689793 0x258c0c08b9494d3 0x5840ac4bcb8a26 0x1f044b9851e979b) (w 0x15b421489c692e7 0x2f463aa8734979f 0x2e6e05d83411735 0x5641dc80f316c9)) (q (w 0x147c05380b9084a 0x1cd43a08753093a 0x25845ca875502c2 0x21ac5cd883712c6) (w 0x144c43b885310de 0x21fc2dc888309ba 0x1cd62d18379179e 0xc4c32e8bad0c91)))))) (q (q (q (q (q (w 0x1cd4137886d1362 0x21fc2dc888309ba 0x18243068529179e 0x144c1bc8b0f08e6) (w 0x29c24e47358b46 0x5843d5815d0e62 0x144c32e8b950f8e 0xbe433f87cc975b)) (q (w 0x25342ec4bd38cba 0x21ec43f856d12ea 0x1d5c37b8b44929b 0x1b6e37c86da97ab) (w 0x2f5e32e82a90f9a 0x20da5ecc0b3059a 0x2f6e0b0816b02ba 0x9bc5ed89b1166d))) (q (q (w 0x12c430687f909ba 0x12bc255800f0916 0x4c2554bdb81a2 0x2f2c4384bdd8952) (w 0x2f0c41b80cd1616 0x1fe45ed886b059a 0x183412b84dd0962 0x2f0e2848bdd0916)) (q (w 0x21c41b8841f0829 0x168c39a8b0f178e 0x2cda5e3c87b161f 0x1fe44d88bcb8302) (w 0x6b42de866097b7 0x21e45ed80c5174e 0x21d458e84dd0c72 0x2f1c306826f04d6)))) (q (q (q (w 0x21d45e18873163a 0x10640078414978f 0x20dc1b88aec97b7 0x1f2c32e8341054a) (w 0x107c28f87530eaa 0x14c3eb42a597b6 0x258c5ca8bad0306 0x21c41bc8b9b106e)) (q (w 0x2c3c3048529054a 0x2c745e3886b09ba 0x21ec43a8bc310e6 0x2c2c1c68994854b) (w 0x21ac06884ae95db 0x29a45e782cd06e2 0x2bb425888710ff2 0xdc44e34a6997ba))) (q (q (w 0x107c2258057083a 0x21c24e3c56d17b6 0x21cc1b489c70e6a 0x188c304852914d2) (w 0x168c43d85b910fe 0xa9643a82a51106 0x18cc29083470cb9 0x1eec3d387c50e9a)) (q (w 0x184426e86430f72 0x18c239ac6231106 0x1d6e5508b4b0eb6 0x122c5ee8b1d0e69) (w 0x21d415285950c12 0x1efc32442a58b46 0x1efe29087530eaa 0x20642d18a4b02f6))))) (q (q (q (q (w 0x2f74439850b1106 0x135c27984f10912 0x25324e3c2a5099e 0x27d24a6c87f0852) (w 0x45441b8a4b02e2 0x2a844b18271022e 0x9bc4d88bb694d3 0x188c439837914d2)) (q (w 0x2c64308862710f6 0x2cac438848b17ba 0x16541e786090c1e 0x147a152c2a5138e) (w 0x7fa4e3c5d91646 0x2e0c1524a698602 0x4c15d42a590f2 0xa443154b0f802a))) (q (q (w 0x1f043e18a809707 0x2d2e2b68aa11696 0x206441b81870279 0x248427180f30212) (w 0x1b9c2ed864905e6 0x1f0c37c87830f6e 0xc4c32e87c10f9a 0x9bc43683350672)) (q (w 0x95c2b68b4b04d6 0x220c43d887f07f2 0x170c5ed88710a26 0x16fc2dd83f507e2) (w 0xa9443c836f07d6 0x18443ad43358b46 0x4415c46e78ada 0x1b9c5a5c2b70eb7)))) (q (q (q (w 0x144c19a860d1382 0xfc41f58bdb10e2 0x16fc2dd887b10fe 0xcd643c82a506de) (w 0x28fc1a0826f10d5 0xcd426788748dcf 0xa941b783f507d6 0x2e0c307433590f2)) (q (w 0x2e0e2998a3f8c12 0xa941b785bf066a 0x279429142a590f2 0x2e562df8660866b) (w 0x2bbe2ec8aef0931 0x2eca5d6c42906f2 0x126c29282bf014e 0x1eb439987510c6a))) (q (q (w 0x2ece2ec87870f12 0x2eb44388bdb083e 0x1194243848110e6 0x21fc2b68b9506de) (w 0xa9422685a310f2 0x20625dbc50910f6 0xc2c07981230276 0x19242618bc382c2)) (q (w 0x1d2c3db873d1712 0x1cb439887c30f56 0x2f6c43883790932 0x121c24188730bc6) (w 0x220c1b784dd08ca 0x21e45db85b90b76 0x21ec152844d0b46 0x9bc4d84b898a12))))))) (q (q (q (q (q (q (w 0x15b426e8342976f 0x168c43d850910fe 0x2efc14086208687 0x1e7c1b885311312) (w 0x15c3a4841b0eba 0x10bc1b087d70e06 0x21bc20f8433086e 0x21fc43d887710a6)) (q (w 0x2eb443883431766 0x16142f7887f0ada 0xedc284844d0b46 0x21cc240848708e6) (w 0x21e41f5836f08ca 0x20da1a1c87b054a 0x15c03087d702de 0xdc41bc88710836))) (q (q (w 0x1cbc2f185210932 0x1cec3e187bb0e96 0x220c26e84c10e72 0x119443983430b72) (w 0x2e241db83eb06de 0xa9422688790a12 0x2ec0a4434390f6 0x2eb45ed88708e5f)) (q (w 0x16ec1f8887f0ada 0x21cc1b7850b07d6 0xd0c43a846908ce 0xa9422685a310f2) (w 0x14c0ae434390f6 0x1d643d986fa8e73 0x1d243cf46fb86c2 0x2e261b086210e06)))) (q (q (q (w 0xaea5d6c56d0aa9 0x4c15e4bb383c6 0x2f7e0ff85a0978f 0x134a5f0c1bf0ac5) (w 0xfd42e185a114d2 0x14cc233836f07d6 0x1bfe37f836094d3 0x2e5643c8b9506dd)) (q (w 0x160c5f1c38f0ac1 0x2f9e2998be297cb 0x7845f4c38f0ad1 0x2e425f2cbe517ce) (w 0x14cc5f24be78ad6 0x1e24399849897cb 0x17642b4878706e2 0x2e442b5858303c2))) (q (q (w 0x21cc5f288710852 0x168c43c8b9508ca 0xd0c29982a5089a 0x15a23c3c50910fe) (w 0x18ba34fc5610d3e 0x182c3088b9597ce 0x1f0c3d2853314d2 0x21cc28584990e5a)) (q (w 0x11343c3887508d2 0x14cc34f8371054a 0x2e7a3c3c8790686 0xbd436fc6df0f76) (w 0x2f9614c830494d3 0x2f9e1c786690ad1 0xf445ef4beb8a66 0x2e442be81ad04da))))) (q (q (q (q (w 0x178c5f54bdf8a66 0x119c242860b17be 0x1e1c2de85bb06de 0xd0c29982a510f2) (w 0x107c1db8bda854b 0x178e5cc88368687 0x2bb23c3c1830fad 0xf2c5ed4b998796)) (q (w 0x56407984c497bf 0x1d245cb4beb8772 0x45a986710ade 0x249c24c83bf08ae) (w 0x1f0c3b487190e5a 0x147c3a9874b0eaa 0x15be21483790a16 0x2e5e52681171361))) (q (q (w 0x12ea5f6c1090989 0x2fbe25484af0192 0x2e6643c8b9906dd 0xdd45f8c70306c1) (w 0x14a435885550e92 0x18740e98609033e 0x18d42ef86110c36 0x1ebc3b4878b12ea)) (q (w 0x147c2d787530eaa 0x1e2e214856d138e 0x137443a83cd099d 0x21c458f878b09ae) (w 0x21dc429886f1732 0x21e41b783d710f6 0x14a43044bf390fe 0x1d944ba85550c22)))) (q (q (q (w 0x1f1c3e187ab0f4a 0x1af25fac56d0f82 0x73c0d9836113d2 0x155c30d83770542) (w 0x25d431a865d0aaa 0x1d543d787cb0ed2 0x2f6c20f851f0ea6 0x13743c588710796)) (q (w 0xf5c43b885310de 0x21cc288887b0ada 0x270406582b88543 0x258c4d8826f0c1a) (w 0xa841b747cb949a 0x18e451f852910fe 0x1e2a150cbf310f2 0xfbc5ed88711632))) (q (q (w 0x21d41e684cf09ae 0x214c4378bf30542 0xdbc1eb887b10ee 0x1e12150c87f10f2) (w 0x1ea42da87ab041e 0x1ecc317894d0ef2 0x14c430487590c22 0x21dc429886f0a52)) (q (w 0x21ec2b685850bde 0x14922dac87f0852 0x1f0c32e874b068e 0x2fd42aa8bbf0ec2) (w 0x10a4284887b0ada 0x1d2c4b8434790fe 0x21ac41b834112f6 0xdc42578bef0186)))))) (q (q (q (q (q (w 0x10a425d85b5068e 0x14245cc887117ba 0x21fc43c836f07ae 0xf3456847858542) (w 0x2f6c21e8932929b 0xd1a4f4c87b0796 0x27a443883790b6a 0x21d443f83d710f6)) (q (w 0x220c4a68b1d10e6 0x253443a878510f2 0x21e41b782a11106 0x16d610786368543) (w 0x148231bc9690c5d 0x10ec5ed478582ce 0xa8443c836f0796 0x25ce4b9865c93d3))) (q (q (w 0x20dc3eb80cd0e71 0x2c760b081710306 0x3045f78015162d 0x2cdc52689631362) (w 0x2e665ee84bb163a 0x115c22780a717d5 0x147c24c849d084a 0x20dc3a5873b0e62)) (q (w 0x5c43e187bb0f56 0x1f043e287c702c2 0x214c437865d166e 0x1cee1bc850910ee) (w 0x21c45cc88730f96 0x21ec28484dd13d2 0x220a3e2c8790c72 0xa843e287cb8cbe)))) (q (q (q (w 0x102451885228543 0x2e8c43647c58096 0xee24f4c10901f6 0x12642b88457089e) (w 0x1c643968555080e 0x1d2c3aa87c30ed2 0x2e8e1bc851f0ea6 0xf3426784d71731)) (q (w 0x21e41b782a110ea 0xdbc1e68aed163e 0x2e66150887510f2 0x1184571cae306c1) (w 0x15c4041847917d7 0x15540948499093a 0x1f0c3b4869d0e5a 0x1d5c3a587550df2))) (q (q (w 0x21c429083790ea6 0x2e644398bdb1632 0x220c40c832302f6 0x3cc26b84f707de) (w 0x21bc58384cf129a 0x14a41eb85ef10ee 0xa8443a83cd0b36 0x21ec152887906de)) (q (w 0xa8651985248107 0x258a396c7550e81 0x2f4c4364741976e 0x7b407987538602) (w 0x253612b859f09aa 0x21fa519c0bb0551 0x16b42b74b199302 0x2c6443d456f89ba))))) (q (q (q (q (w 0x271e2d689c69633 0x1cea373c6e7106d 0x21cc43d84dd0e82 0x564005815a8e77) (w 0x112a5dbc1111733 0x2fce5ed841d00b6 0x29c3eb8b730ff1 0x148424e843701aa)) (q (w 0x1e243a587330a3e 0x15543b087670f86 0x21ec43f856d177e 0x1d9e0b88b8a8ec3) (w 0xbca5b9c41f17b5 0x5c408485211316 0xbc44c5851e9717 0x167c5ed81ed083e))) (q (q (w 0x61405f8ab4977f 0x4b40af4bf58ff2 0x2fde065806102ba 0x9bc43683131715) (w 0x137412b876710d6 0x2f5429047678e82 0x2cc0c08bc09717 0x2fdc4358aa117ea)) (q (w 0x18e412b88730a0a 0x2ea2282c74110e2 0x2f063a0881902f6 0x1fe45eac1811751) (w 0x14142498bc10142 0x13743a08767106e 0x12f404183690e76 0xde41a345058c1a)))) (q (q (q (w 0x5c459b434790f6 0xb5c0c08b5e9783 0xdc420d87f9083e 0x20dc3b0805b16ea) (w 0x21fc49988731782 0x2d9a5fac65f10f6 0x28413887f90f42 0x196440c828f174a)) (q (w 0x2fd426b84df0926 0x21fc3a0834710e2 0x14a428288830cbe 0xa942c286090c1a) (w 0x1416439808310f6 0x18ba3d0c3d10b35 0x17b43dd856b0f4e 0x6b432382530f72))) (q (q (w 0x1df42d982050422 0xd843eb87030e92 0x107c21284210856 0x15bc294887f1746) (w 0x214c43788710f42 0x12f42c2887910ee 0x2f0c323456f89ba 0x1cf43de852116ca)) (q (w 0x472381c4dd0e9e 0x32c076815f030a 0x2cc441b87f900c2 0xafc550876705ae) (w 0x1c0c3d587a90c66 0x12f4301859b076e 0xd0c28f46038c22 0xd0e26e874f0e06))))))))) (q (q (q (q (q (q (q (q (w 0x30441b8a4d1775 0x2a8416b82b90ff2 0x1eac3d48633057e 0x1cd42b786030686) (w 0x188c248848f1106 0x17bc28286110c4e 0x20c2398369054a 0x2ea21a1c87310f6)) (q (w 0x20dc5ba87d70306 0x21c425c87410ece 0x1b7c17945058e76 0x20dc43689e90adf) (w 0x21c45fa8b75174a 0xc2c49983470e82 0x197c32c887f0972 0x14a412b85051106))) (q (q (w 0x122c24486090c1a 0x20c15288730686 0x2eb443f434390f6 0x10a44e3434790f6) (w 0x2f52282c56d0f16 0x2f744af87f90e82 0x20c1b488790c1a 0xb5c5dc46038686)) (q (w 0x122c5ee46df9542 0xd0c04186030e6b 0x1cee5ee83428c07 0x60431a894b06a1) (w 0x19643fc830b05ae 0x1d0439d848912be 0x188c43f860d0ada 0xd0c30188830cbe)))) (q (q (q (w 0x20c1b482a510f2 0x18ec4c4434390f6 0x14161bc8505179e 0x1b9c3b0837117e5) (w 0x26641e784d7129a 0x214c437850510e2 0x21ec1b482a510ee 0x21cc30485290c1a)) (q (w 0x21fc041834310ea 0x20640bd8b848a0b 0x21c409783790852 0x13444cc8659076e) (w 0x220c2788493099e 0x21ec152887f0a0a 0x20c1a1887510e6 0x15c42108bea825f))) (q (q (w 0x12642aa8407011e 0x1cc43b2871f093a 0x1f1c3e487ab0f12 0xedc249c65d06f2) (w 0x17bc43b886f129a 0x21b2282c87508e6 0x13545258301177e 0xf3c26b84f30b3e)) (q (w 0x1d0428288711332 0x14a412b812f0cbe 0x20c15286090c1a 0x21cc1a1887510f6) (w 0x21dc4378492825f 0xedc04184730bde 0xd0c43a8b9710f6 0x95c0f687528927))))) (q (q (q (q (w 0x124c294860f0b3a 0x26640798871172e 0x4bc24784cf09a2 0xd0c43a8083054a) (w 0x29043b2412f90e6 0x21fc1a38493924e 0x21c45cb8504868f 0x183426889990a52)) (q (w 0x4bc24584890c12 0x20c43d82a510e6 0x2e32097c34310ea 0x33441b86e702d6) (w 0xd1c1b884af014e 0x13443fc83b701e6 0x10a4244895f099e 0xda443c887117ba))) (q (q (w 0x20c1a18875025e 0x21fc30485290c1a 0x14161e78aec868f 0x4bc1a18875068e) (w 0x4545e48350868f 0x13b43e188190dda 0x60432e8b370f82 0x257c26887f905ae)) (q (w 0xda443c8bdd0912 0x2f72301c7411106 0x197c30146e78912 0x21d4097860d068e) (w 0x4bc39a80830686 0x142c43940838106 0x14242828874825f 0x20e0418b1f025e)))) (q (q (q (w 0x4be32e8b390985 0x101a1a1c5990839 0x15ac317434786f2 0x1b8418982f68a0b) (w 0x21b45ca87a90f56 0x7b459580f30602 0x220c30782570c22 0xda41e886090c46)) (q (w 0x1ea41c78b4c8c07 0x182430887030f56 0xe2c25447038a12 0xf3c38188748e3f) (w 0x124424788830c06 0xedc3048a2b0c46 0x20c15285330b36 0x1f0c3d28b948923))) (q (q (w 0x1a7c1b889270e32 0x1844438887f10f2 0x197c51f46038c12 0x12441b783cb0c06) (w 0x14cc2cd83b710f2 0x52a041c2a50106 0x152c31444918096 0x18a62a389bc8c07)) (q (w 0x18aa381c54b1381 0x15242e4462b8a96 0x160e2a385828b93 0x17122e6c5490b99) (w 0x15242e345c58a92 0x16062a385808b8f 0x7d238cc54b168d 0x14fc2bc41f5832a)))))) (q (q (q (q (q (w 0x18862a186208af3 0xf121e3c35b078d 0x65c13343c586b6 0x9960cb826484cf) (w 0x6ca131c19704c5 0x15042db41b38326 0x16ce2a085b28b6f 0x1172230c35d08c1)) (q (w 0xd7422f445d86ba 0x7ce0ca81f288bf 0xdf20dac1930369 0xd641bd437d86b2) (w 0x14be0cc852e86f7 0x14c2296c1990a59 0x143c4e445318332 0x1cd628a893e8e63))) (q (q (w 0x2d9239dc0c5174d 0xe0c1d647538a12 0x1d8619c89be875b 0x1cba3b2c33b1375) (w 0x65c4db472f8682 0x1e261ad8b6c8ecf 0x2d423c5c3411685 0xd6c1dc47a78a16)) (q (w 0x1ea62868b848773 0x2ea23dcc51b16b5 0xd745a947bd8a12 0x1f0e2878b8c8f83) (w 0x23e3c50916d5 0x19d400046718ce2 0x199e33380008ceb 0x2335c66b0001)))) (q (q (q (w 0x1aa40cf40018cda 0x1aa6355819e8cdb 0x67a355c6ad033d 0x1ac40cf46ad8d5e) (w 0xa263688288833f 0xd82357c6fd06c1 0x1c341d043618e02 0xf9638b83e48743)) (q (w 0xa2232ec7cd0cb9 0x1eec1f242898f76 0x1a563d5869487cb 0x1a5a1d0c7ab0741) (w 0x1be434546978eaa 0x1a6637c86988d17 0x1d6234ec6f90d39 0x1ecc38346b18f66))) (q (q (w 0x1ad63d986b48da3 0x199a37cc7b50e21 0x1ed435446678f6a 0x1abe3da86ae8d53) (w 0x1aaa335c7a30cd5 0x1e8c37f46ab8f46 0x1ae63c086b88dfb 0x237fc7810e49)) (q (w 0x1e0435640018f02 0xd863c083608d5b 0x2fc2338c7490ce1 0x1bac35e47018e92) (w 0x1b0e37586c28d7b 0x19d2367c6eb0d9d 0xd7c29746758dd6 0x14b61af852c8a5f))))) (q (q (q (q (w 0x14ba298c35f0a61 0x14f4296452f8a7a 0x14c629e85308a5b 0x18a229cc5450a71) (w 0x121438c462983c2 0x1c1e28c872e8dd7 0x2e6a386c16f0f71 0x15240e047118a32)) (q (w 0x1c5e51089848383 0x1a7a38cc63b0bb1 0xe442354725871e 0xd1e1de83468e5f) (w 0x263a3a4c31106a1 0x8023aac5710ae6 0x1d661848305042a 0x106a3c0c97b0dd9))) (q (q (w 0x19c436647a380c2 0x1ece1e48bda8f57 0x2ca23dac6db0551 0x121430747b98906) (w 0x52c41b47bb8c16 0x1f3608581f28f93 0x21fc5a787771789 0x1f34331493390fa)) (q (w 0xf8c3808a150d82 0x131c01583730416 0x101c2c585930982 0x27743bb872d0812) (w 0x21bc43b8bc512c2 0x19d23e6c3bd10a6 0x252e0a6893f816e 0x10724a6c3210ced)))) (q (q (q (w 0x1e041aa4989871e 0x26f60e482ba936f 0xaec4dfc1e90b05 0x271e0e482bc9383) (w 0x18324e4c1d70ced 0x29c0ab49e9889a 0x2c5612b8b149483 0x2064189811510d9)) (q (w 0x20da594cb4506a2 0x11342684b2b8226 0x12ba5a1c0f31673 0x19f40a44b478722) (w 0x116c1dc4b5192c2 0x2d6e37b835096a7 0xd423b4c72d0ed1 0x1840ad4b658f02))) (q (q (w 0x2dae10c85cc96cf 0x2e162cd8b6d8b42 0x126a5c6c69f10f5 0x95c2094b9b8166) (w 0xc8c33c86328827 0x1df233cc61309c6 0x15e23bec5b30e02 0x2e325d1c6a90ed6)) (q (w 0x2e3643c837106f2 0x5725d2c4cd17b5 0x32c0ae4ba7819a 0x16bc2d6898e9753) (w 0x2eee07984d29773 0x2e125dfc3b7099d 0x11342554b85879e 0xd5433d85de9787))))))) (q (q (q (q (q (q (w 0x3cc12b83048cf7 0x2f3e172873c9793 0x1f025eac00f095d 0x1f342c984090056) (w 0x10a44298877077a 0x25843908b9f0ee6 0x2fae43c81ac8f9b 0x117a5f8c17b1439)) (q (w 0xef4260445f95c6 0x21ec2998b8c97e7 0x20c226849906f2 0x2cee1de8b3a971b) (w 0x126426083ff0a3d 0x25844fd8a3513b2 0x25ca5fac9ed173e 0x7642bc49738852))) (q (q (w 0x2fe64c8862f17ef 0xdba5fdc0c30955 0x1dfa5fec4fb09fa 0x6041a8477f8cee) (w 0x177c0e9863097ff 0x29c39c4c018aee 0x2c7443984550936 0x25c40c188370fae)) (q (w 0x27645e884290a4a 0x5842924c0392c2 0xdc422684a8980b 0x300a603c9270982) (w 0x10a44b089d9180a 0x301623784a89807 0x15822d9c77b0b65 0x191a604c3850af6)))) (q (q (q (w 0x197c441861316ae 0x2e7c4ec89491422 0x2d5e43f896113da 0x13743e54c0b9806) (w 0x300e601887f1816 0x12b2605c5331811 0xc840cf4c0d8186 0x24be1c8892e981f)) (q (w 0x1032608cb1d166d 0xee433184c50052 0x276428f8421142a 0x2e7c4b08a350e42) (w 0xde45fa844f08ae 0xe4c5c1887b1827 0x21e42dc82a506ca 0x2204429886f10ee))) (q (q (w 0x11344b9887f1806 0x2e0e608887317ea 0xbc21284210f81 0x2764262858f0a3e) (w 0x2e7c4b08a350ee6 0x168c5c1887d077a 0x21cc5fa885310ee 0x14cc43d4b839822)) (q (w 0xd8c1c987a11826 0x214c43788770106 0x113444084bd07fa 0xde42974c1397ea) (w 0xa4017840d0b26 0x1c0450a875d0cc6 0x131428f84250842 0x28d43b9872113b2))))) (q (q (q (q (w 0x21f41de8b9f12c2 0x115c2278b831826 0x21dc608887317ea 0x2e0e601885310de) (w 0x166a5fac95510f9 0x197c43f4c138a66 0x18d41408620982b 0x2c7658e8524982f)) (q (w 0x21fc214896113b2 0x188c23286089833 0x305e60b862e9837 0x1374441865f1831) (w 0x12fc4934c199706 0x1f345fa4c1d8932 0x1d74440887b0a5e 0xde443788770e02))) (q (q (w 0xd843ce8c170ad6 0x1c8460e837106e6 0x27b44b089fb1292 0x137426d886f10ee) (w 0x30644398c1509b2 0x300c5c184dd1106 0x2e0e1c285668f9b 0x9ac5fac6250c15)) (q (w 0x1b7c0df82ba9807 0xcc41a88beb057e 0x2fba36fc30b0666 0xa8c0d94c158c02) (w 0xe842ac863503a2 0x1ae41b084250ae2 0x2524579886f10ee 0x9fc3808c0e83a3)))) (q (q (q (w 0x18bc32281d90ae2 0x1ca42308613166a 0x197c44184e903a2 0x214c43788770b46) (w 0x11d45cf8a111292 0x27ec24c849d011e 0x101a1d0c37913da 0x19d235cc3df07b6)) (q (w 0x30662058407005a 0x8e41688c0f06a5 0x306420f851d0bda 0x15ac2b887010e0a) (w 0x184c59a862f03b2 0x1ca4230865f1106 0x23c1d086b903a2 0x1c8424c849d08ea))) (q (q (w 0x258437b89fb1292 0x21dc1bc865d13da 0x21cc3e6885310de 0x764310899083a3) (w 0x1e7c60b8579033a 0x252435787010ed6 0x23c230419d93da 0x30621d0c499093a)) (q (w 0x1bf41b9849908b2 0x15e627787450e8e 0x15843cd856b182d 0x14a443d852f0d62) (w 0x20dc08981568e8f 0x30643954145828a 0x126424e808f08c2 0x21f45df858a82af)))))) (q (q (q (q (q (w 0x25242268b4d0a66 0x21d45cf877313da 0x25523cdc3711102 0x21f2152c2a50af6) (w 0xdc41ff82a50b16 0x1d74393852f0742 0x21dc2128701142a 0x22042d1887b10de)) (q (w 0x303e1f583d2977f 0xdc408982a509a6 0x2efc4b88157106e 0xff4429886f1102) (w 0x1c025dfc87b10ea 0xc84292819f084a 0x191416a82d10696 0x20645df8613166a))) (q (q (w 0x220c27684e909ca 0x21bc43b85a30cbe 0x21cc26b87cd10a6 0x1dcc4f689fb03a2) (w 0x27643908b9f1422 0xdcc0ab4bbf92c2 0x25e45954c19884a 0x2cae226849709a2)) (q (w 0x2fe64f6894917f1 0x15f4102826b17d5 0x2a842f6819f0572 0xd4411c81d3057e) (w 0x2fe430e863f06a6 0x100c595849b014e 0x214c43b841f0a3a 0x197437b85cf09ae)))) (q (q (q (w 0x206443d89ed13f6 0x11c0a2420589da 0x134a0a2c0a702c2 0x19d405b88370226) (w 0xedc609887d0782 0x1e6c24d81450812 0x8142928bf90c76 0x13b429783a11032)) (q (w 0x6743b5875d0e4e 0x1abc3808705142a 0x21ec2e784d710ee 0x306443a888113b2) (w 0x27b44fd89610e42 0x1f2a0cec86f10a6 0x2fe20cec19d09d2 0x102a102c6af0ed6))) (q (q (w 0xdcc292849d028a 0x184c40c8205084a 0x197c44184ed09d2 0x21d44378877033a) (w 0x7442e788730f9a 0x276439089ed13f6 0x1f2a0cecbbf12c2 0xe820cec19d09ca)) (q (w 0xe4c1b041d195c6 0xe8422687290106 0x220443788770932 0xdbc233808286e7) (w 0x2fdc319479b90f2 0x1abc3b58b2b8c5e 0x2efe029815a8ed7 0x16bc2ee820d0c89))))) (q (q (q (q (w 0x14b42fd8279033e 0x18bc2ba87010eba 0xb943098b351802 0x2e7c50889ed1292) (w 0x18ba2d7cbc514be 0x25525fbc5d90c76 0x16bc440837306e2 0x214c43788770b0a)) (q (w 0x300643d89ed13f6 0x7ca60ec34d1669 0xf04103819f062a 0x307429789330b1a) (w 0x300443e85a50bba 0x28443b9885310ee 0x21fc5e28a5f173e 0x1c0435f856d0eba))) (q (q (w 0x15ac2bb85750dfa 0x21dc27484e517ee 0x297c4f6894910de 0x25844ec8525178a) (w 0x177218ac87f0852 0x5ec2bc83e3069a 0x10a4429886f10ee 0x21dc0bd857897ef)) (q (w 0x159a2bcc85310de 0x17d4154886b0392 0x10241b881450936 0x13ac1ed86b91032) (w 0x264431a856b0af2 0x197436d887517ee 0x1c844f6894913f6 0x27642928bc514be)))) (q (q (q (w 0x1fe2600c42912c2 0x29c06a82bf01e2 0xecc1d7849b0c6a 0x2d342b0844d0ad6) (w 0x55c2998371171a 0x214c4378c011102 0x1c844f6894913f6 0x25844ec852502c2)) (q (w 0x67418a887f0852 0x126a06ac7cd10e6 0x10242c581450be2 0x13ac1f183db1032) (w 0x21d45fb89910af2 0x2e7c3b989ed13f6 0x14945e28a5f0e42 0x516214896113b2))) (q (q (w 0x13be37e874509dd 0xf8c1ed87470b15 0x21bc43b817b09de 0x51460c815706e2) (w 0x21bc43d80d510fa 0x27b44a489fb10a6 0x14943908b9f0ee6 0x21fc214896113b2)) (q (w 0x1f34439819d062a 0x12642f8815681ab 0x15341bc8975140a 0x1f34429886f01aa) (w 0x25244fd842910e6 0x21fc4b0872113da 0x72455040d5833a 0x29c15f8aa10576)))))))) (q (q (q (q (q (q (q (w 0x11ec24d8b191322 0x27b44fd80d508ea 0x117206ac873033a 0x5162fd85f9012a) (w 0x20e2348c0b0105 0x6762dd83cd0b35 0x184c10284251639 0x25844ec886f10ee)) (q (w 0x257218ac54d0b9e 0x2f742bcc4bb0722 0x20c5a0836306d2 0xff418a888108d2) (w 0x1f3443a80d509ae 0xd4a041c4e509d2 0x67c1908645041e 0x214c43b851d05a2))) (q (q (w 0x101c01683c6862b 0x5142a7852b0816 0x28543898727062a 0x15cc2b886fd0e02) (w 0x21dc59a86130c5e 0xb9432e86f710de 0x2e7c50889ed1292 0x139427489610e42)) (q (w 0xf1e1f6807a862b 0x243fc818b12be 0x29c33a84af0152 0x52c0a48047009a) (w 0x107c212851d0e0a 0x214c437887710f2 0x13b440c84e509d2 0xdc44ae87f88a9f)))) (q (q (q (w 0x153c292840702d6 0x20dc5ee870d0fae 0x13441db80f30226 0x206426b8469099e) (w 0xc54102454f89da 0x21bc43b84250852 0x81630984e509d2 0x1254041831510f5)) (q (w 0x1c844ec854f1102 0x35432e841112c2 0x1772041c7cd10ea 0x25d42d785a5183a) (w 0x814292808310fe 0x13942a788810c26 0x214c437887709d2 0x35424a87cd10ea))) (q (q (w 0x27b44a4865d0822 0x297c4b089d90e42 0x2c72041c7cb178a 0x354041887f0852) (w 0x178a041c96113b2 0x2d1a06ac0cd018e 0xdc4593420581a2 0x153e1c884ac862b)) (q (w 0x17642ef83e30b69 0xf6c2c545af8ada 0x11a45ee45b587c6 0x20c4b98b568bc7) (w 0x1d165ca887a8e27 0x15ec60983cd0f35 0xdca152c955054a 0xa943a283710c36))))) (q (q (q (q (w 0x220443988750a66 0x19da152c87f10f6 0x7643b785ab04fe 0x2fe432186470c5e) (w 0x28444f689491322 0x75c1a74373973e 0x16ac0cf82d50c6a 0xe841ff858b0c7a)) (q (w 0x28543ae87270a5e 0xdcc30e861b0e02 0x21bc43b82a510fa 0x25cc43987cd10a6) (w 0x27ec32e86f70e26 0x2e7c3b989ed1292 0x276428f8421084a 0x191a152c08312c2))) (q (q (w 0x2e7c50889910696 0xd2c30d81d08697 0x21bc43b82a506f2 0x2cdc38988730f9a) (w 0x108421289ed13f6 0x20c4b089d90a3e 0x20c4b9887f0f96 0xa961c284a883a3)) (q (w 0x20e0e880831821 0x191c0e8c9d10a41 0xd444ed85208697 0x190e148860286e7) (w 0x158a389ca010935 0x159a3a2c569074e 0x195c182474795ce 0x195418246578c1a)))) (q (q (q (w 0x1dbe3818b4a8cab 0x2fc23cdc1150609 0xa6431547cb8622 0x20dc27687848f9b) (w 0x1e1608a81171032 0x14cc60983e90f41 0x274605384ae92bb 0xc24183828d04e5)) (q (w 0x2b9e1c384ac940b 0xaa258ec9df0291 0x9b43054b4b84ae 0x2ebc3234b4d8c4a) (w 0x183407989f896af 0x1e044eb4b8d89a2 0xde424c4b958626 0x2fde185864697e3))) (q (q (w 0x134a2d6c5ad0bb1 0x9bc15b4bf987a6 0x302e1968bea9803 0x304627b84f306dd) (w 0x166c2d083f516d5 0x1aac35f81f496d7 0x3076066854e9833 0x307e1c380cd0959)) (q (w 0x10a4610c9830a45 0x309631d858a9847 0x17e2613c187177d 0x134c22683b7184a) (w 0x13b440c811309a2 0xaec1458274984b 0x32c0e48c29857a 0x16ee2dd859a9857)))))) (q (q (q (q (q (w 0x247a616c0d10a9d 0x133a48fc48907de 0xc4c1a84c2f88da 0x30ce18989d69863) (w 0x17e261ac2730605 0x3c261bc9ed05ca 0xccc5f540238046 0x114c5a943318662)) (q (w 0x30e61898a1c96a7 0x30ee29089e50989 0x5625f8c45517e1 0x296c5f84c3d81e6) (w 0x30fe2998b9094b7 0x310613781fb0605 0x301a61cc1811871 0x522603ca2f13c6))) (q (q (w 0x3144de4c43815e 0x311e1f7836e988b 0xc125ddc4d71775 0x1bec2984c4984de) (w 0x313601f80789897 0x1822605c2931815 0x1ac43364c4f88d6 0x61c0ad4c518a62)) (q (w 0xda46174c5380b6 0x15825b5cb8516d6 0x3540ae4c558716 0x5fc41b87d700b6) (w 0xf0a06ac16102d6 0x12044cc43c38066 0x11c03087c898af 0x31661e48c2e8f93)))) (q (q (q (w 0x1b1262dc21903fd 0x2562362c2450d52 0xda462c4959871a 0x317620f8c2098b3) (w 0x1f225b5c3cf16d5 0x2c8c2ee4c5f81e6 0x318e60884d298c3 0x315a632c37d0931)) (q (w 0x1bac32c4c578912 0x16ee1e585ba98cf 0x31a61e78c5f09a5 0x134a635c3cf17b5) (w 0x31b61e78999174a 0x3cc24c87c900d5 0xf3c4cc84d3089a 0x31be1c5866880d7))) (q (q (w 0x133a638c6130c8d 0x25a42904c73881e 0x1abc384837a92d3 0x31d622684ae86f7) (w 0x169c2ed82070b19 0x155c38081cf033e 0x10bc30a86170c6a 0x21fc58c856d0866)) (q (w 0x14ac429886f10ee 0x2bcc4bd87a50f06 0x21ec5cf877313da 0x2c661b28500839f) (w 0x31de11e82410ced 0x31e62b981b10aad 0x106a63dc0bb0299 0x1840af4c7d8706))))) (q (q (q (q (w 0x320658b886c98ff 0x2562641c3e915f5 0x255434f83ab075e 0x32161c588790a66) (w 0x35439a8b6f0c19 0x2fbc3fc88370c46 0xea405380c9019e 0x3561c5871f16c6)) (q (w 0x14cc43c83650e49 0x1c9401a8c4e8e4b 0x29aa01ac5850a66 0x110463e472580ae) (w 0x250263ec05716df 0x18445fb49418796 0x2aae21d8aaa97ef 0x321e38f860118a9))) (q (q (w 0x1d5a580c43f1601 0xf544f549439286 0xd8c1b484b49913 0x323605d87349917) (w 0x1f5c5bacb75106d 0x6040c181710ff2 0x323e0418871166e 0x1832648c6cb04c5)) (q (w 0x1e7a5fbc30517ee 0x95c3054c938e02 0x17645918524992b 0x15a42b58c6f083e) (w 0xf0a64bc38b18aa 0x1dcc52f858d16fa 0x14ac5cf8bc51266 0x1694041886f10ee)))) (q (q (q (w 0x12721e1c87d10fe 0x2df64f689fb06fa 0x4142c7802d0295 0x24fc5be4c9983e2) (w 0x10cc3828a150da2 0x25aa49fc4e909ca 0x31a24b5c62f083e 0xe343ab841d0822)) (q (w 0x31b41e7841f0a4a 0x323c26e887509ae 0x21ea5bec08310e2 0x14e41e185a5192e) (w 0x20c4388b7d10fa 0x323c26e84e909ca 0x2df6441887f1102 0x14dc53280571311))) (q (q (w 0x31b41e78b6b185e 0x12643c28b389313 0x3264368837d10da 0x1494219893f142a) (w 0x135c429886f10ee 0x137443a84e909ca 0x1d2c2d28083191e 0x25845e8867d12f6)) (q (w 0x21f41e18b9f0ee6 0x21fc5be88731312 0x139426b808310e2 0x323c26e887509d2) (w 0x1aa1bec8831102 0x1d5c3a584111402 0x135c636841f0a4a 0x1ae0418871191e))))))) (q (q (q (q (w 0x10fc1b7846310e6 0x21e463689990876 0x323c26e887509ae 0x25aa1e1c08310e2) (w 0x15a42b58c6f0c26 0x2b8a21dc38b18aa 0x184c31781450736 0x1d2c3d28a950a4a)) (q (w 0x21ec295897b173e 0x139443788770876 0x220c64784dd09d2 0x20c438887310fa) (w 0x18bc1cd876a828b 0x1d2c3d285250877 0x18bc2b58be28ed7 0x149420f8be68f0b))) (q (q (w 0x21c43c287af13b2 0xf0c29c86130106 0x1e16440837d1106 0x1554331839b1429) (w 0x2d440a584970056 0x25422684d101e6 0x162c31d85fb0bf2 0x107c5ed83b70b26)) (q (w 0x1dcc54a8af30a4a 0x2e7c4f6874b0cfa 0x21ec295897b12c2 0x214c43788770f0a) (w 0x21d427484e509ae 0x20c4388c8f09ba 0xf0c29c814510fa 0x516440837d1106)))) (q (q (q (w 0x21fc4bd874b1641 0xf0e0f8859286fb 0xdbc030843f1475 0x134443c8b7d08c6) (w 0x20dc08984d30792 0x135c2768819028a 0x137443a808310e2 0x126a24bcc8f1106)) (q (w 0x2f4402d81871482 0x21c41be89610fae 0xdf643a81130106 0x280424d80a718fd) (w 0x21dc2a686130ed6 0x21cc1be85cf10de 0x44c268844d092e 0x20c438887509ae))) (q (q (w 0x20644408145106e 0x137427284e909da 0x30921bec883191e 0x14ac5cf8773152a) (w 0x44c26983cf10fa 0x21d426b84ed1032 0x20c4388c8f09ba 0x125c1be887a892f)) (q (w 0x220c4408145106e 0xdf654187c2828b 0xe34585800b014e 0x13440798113106e) (w 0x13b440c84d708d2 0x21d40a2808310e2 0x125e647888309ba 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(12,10330361346455935041553),(17,65288783422205408773849233),(26,5132051341127185499116024574369966),(53,71032472359941766845546528),(65,95663820496958),(106,389325069522117827139598270669819666088027),(151,3468402267056396288026),(162,9298248979923258032160),(171,3813882065134348640283093646355903765662941218),(205,1080949679992578107),(206,1085496717980950733),(207,14905419600110310195234),(217,161631833489447),(218,161635054714919),(224,76171071432868348762161324),(231,594280738511595283567377784894),(232,209463274078240),(249,1342104577746755594),(250,1342130966025822218),(258,127008023134391),(302,2028404386284037923462673126932490),(305,11289668611578937106450),(306,11289920813158069854226),(307,11289920815357093109778),(324,126034796609696959604080660),(336,3468348217262992523278),(338,1040450275608510665),(369,12416630936),(370,3449203),(375,7505387856700126030729720984199195),(394,1026938926231920711),(408,1139514621251879069),(410,1562800753918738464),(417,8670992145571644792974),(419,826976288808761382545797021775),(421,4612208487667383894048),(432,14794739153262386675778),(441,3468402251112001241120),(445,247614002861602096447494873154),(446,512567023331372915657061646358),(464,846853145309238580850876645446),(470,7711671379547378729110),(474,65289669010057027776749704),(476,247615514018881117783834509330),(481,13355924648406880313355),(482,12175328513094859710474),(483,62871706699349633019265160),(498,126034501605920164077453324),(509,1058439931279917086),(520,3547423),(521,101167351095319),(541,7626473246915828823034744382521410),(558,12470404365078758055954),(559,2312442308819152052944432278290450),(560,12470512453668838203410),(584,708130115142863265445177409553),(585,1616854393935183942),(587,9298127382733319028768),(631,2515266406971510306941989988876316),(641,138553297944732),(642,25234841716),(662,194620672491619),(663,194621209362531),(664,194621209395299),(666,15705358563),(667,16242229475),(668,16242262243),(679,127008090284182),(687,133056142303399),(695,3468267142023601340442),(700,8523373161384681029832),(704,128108541313192),(705,131957033337000),(726,13577366650333038248013),(727,500916249433730844048614312445708524388418),(729,14610325769466728251436),(730,1630361895557636173),(731,13429788193594314162220),(733,1085496717980852429),(738,1135039063399416012),(739,1135039063399415980),(740,1080994218401956012),(741,1135037413930401964),(742,1135039063399170220),(753,133605361385687),(769,134706416484532),(784,13724936101522781667380),(788,15637995687),(789,138554908508340),(795,23690379368),(801,134706416484531),(810,1139532214310420634),(811,76473524203656097062863002),(814,28991799358),(817,1751936541212688394),(818,13909651209998920245270),(819,1769950939722170378),(820,114363102445735),(821,1787965338231652362),(822,14315123789751604543522),(823,2312442300355490579888528234397714),(824,1823994135250616330),(825,109412145684622),(826,1842008533760098314),(827,15089887040847405711394),(828,563013181447274525),(829,34155991687202664580775968),(830,3514655),(831,3547451),(832,309517654286876930768894509116),(836,2515288693821595256373964144181282),(837,3547409),(842,3449113),(843,3514649),(844,3547417),(846,3547421),(847,8855477612254001168582),(850,932341891634380959),(851,1058448728514674830),(852,14499591230488700059682),(853,14647165183078376472610),(854,14794739135668052885538),(855,14499591248083033849922),(856,3187043),(857,100066161844254),(858,3186983),(860,12322848430735546228806),(862,3350823),(865,3350827),(866,277328793864097631546246447120),(868,3186995),(871,3350835),(872,3187015),(873,2892087),(875,3449143),(877,3547447),(878,3383611),(879,53174251853019643675113028649392521248),(881,2332742054721694239882280083734554),(882,2842939),(883,121510465020114),(885,16443400371),(891,3547457),(892,3219787),(893,13097638698481107927106),(894,14647165200672710262850),(895,3285329),(896,14942313105852063088706),(897,138554908508345),(898,15052993570294320398402),(899,10551929453568162258970),(901,108205613165563492789141574),(902,355818457503318033),(903,1135020363647705166),(904,47833453879327),(905,1860038328989663254),(907,7896044177063005339680),(908,111225787617547597250273360),(911,1040450275608510671),(912,3514703),(914,127007553347729),(915,3187027),(918,3514715),(919,1040451374918820039),(920,1288059732078305294),(922,10551947470165694996502),(924,87971601760401),(925,12282306713),(928,133602676686911),(930,127008761258150),(931,1693480466773229624),(932,11806195462790361382941),(937,1558314196654440474),(938,2129908054257763068531062230843426),(940,1053945129088696474),(941,101167352135847),(944,1441220604195176496),(946,170427993702438),(947,282280554095039643588122443794),(948,2941275),(949,68457594819766591146412795398418087968),(951,1135041810500346034),(952,3023211),(953,3416427),(955,3481963),(958,2271899778577775247328590166507564),(959,13466573562360965169186),(960,21542715454),(963,11678122017),(964,32039412254177977467813898),(965,232749654376493142173167042574),(967,3383667),(968,34760417784597621097512998),(969,128657491894475),(973,986391685037965469),(976,8707921672962785788108),(977,114363102445727),(979,391857152744226838),(980,360331405865566240),(981,1382641371768307722),(985,120410483581133),(986,15975159621799385645078),(988,133605831188693),(989,133605831123122),(990,68725584150560),(991,4612172458870364930080),(992,247615514129579597174357114890),(993,2951758292564691861526),(994,232760535631337505000222089233),(995,414381199000338458),(996,708164270802513578380935561242),(997,3468402251111934066717),(998,138554908508349),(1012,87971601784974),(1147,1058448729051619470),(1165,1094495120471548102),(1166,13429788191944845393964),(1167,125359158403281),(1168,95667176218673),(1169,1094495670428688586),(1170,1504246261309063238),(1171,1504264403250921542),(1172,196819561537571),(1173,4280153589040026353712),(1174,113813011112078),(1175,127008090284185),(1176,2892063),(1177,594281947437459929245023813694),(1178,3383655),(1179,3383583),(1180,2629919),(1181,97019765291200619829477398),(1182,423372453860212768),(1184,1058459725644046478),(1185,1589804757080735776),(1186,1292567181674283040),(1187,102816283074587),(1188,3449209),(1189,556749474090266561228193417926154848944138),(1190,123617277192007761833295906),(1191,103366643761179),(1192,11806425148020624719889),(1193,1094478076094898346),(1194,1094503917638443206),(1195,118761685827727),(1196,118761685909711),(1197,114363102445719),(1198,73450951463264434129682638),(1199,1026940026482163865),(1200,28723363902),(1201,12215238719),(1202,3088671),(1203,188572553150496),(1204,207264250822688),(1206,522469239190650912),(1207,23287545918),(1208,23622975519),(1209,508958441114034238),(1210,206715971575911),(1211,28413114347620815381717014),(1212,3468267126628559273998),(1213,27716730942),(1214,25300811838),(1215,3088695),(1216,522479686094929982),(1217,23690199102),(1218,51682415722528),(1219,3088743),(1221,2892091),(1222,1058459724436398255),(1223,2028448957264014187371642338213922),(1224,63777983152184),(1225,3481959),(1226,113813011087511),(1227,1026940026280878283),(1228,1058466873409683663),(1229,8412692695292820635790),(1230,1026937277300465809),(1231,101167352111254),(1232,3039553),(1233,101167352111257),(1234,114905273843744),(1235,12483739711),(1236,129206979223647),(1237,708130115585585138057680773134),(1238,1040440377856114857),(1239,14631026783),(1240,12483674175),(1241,226505704210464),(1242,127558852591791),(1243,423372453591777312),(1244,968374535870169230),(1245,1396149973036711974),(1246,127005942538390),(1247,131957033337017),(1248,8855486604057207160982),(1249,118211527385238),(1250,34155991790795352554471462),(1251,127005875388566),(1252,123616539322239865447612450),(1253,2629947),(1254,68916704768359992030445718),(1255,1044962122311065775),(1256,118211594469399),(1257,1139513522008596634),(1258,55314591967526261657600136),(1259,1441184870067208224),(1260,3514721),(1261,2892097),(1262,3481935),(1263,1292584776276508704),(1264,37783211921947516931080224),(1265,3383643),(1266,2892123),(1267,3416379),(1268,134156727500883),(1269,1040449725382910154),(1270,28186492990),(1271,1139531116141191322),(1272,117661569892447),(1273,3383607),(1274,522451645662429216),(1275,2629943),(1276,11585361456711785209882),(1277,3449175),(1278,2810143),(1279,28412966809694823701012506),(1280,3383639),(1281,2547999),(1282,1089973926376063130),(1283,2810191),(1284,117659958689849),(1285,1040432131183337622),(1286,1139536064883155144),(1287,2892119),(1288,3416445),(1289,963869287847886934),(1290,14315123807345938333762),(1291,1135006073687965820),(1292,133606032556210),(1293,16309330098),(1294,3468402251112001175584),(1295,986391133402873998),(1296,117660227199034),(1297,1058448728581857446),(1298,1062978718233223343),(1299,932341340804694166),(1300,284754923200821343185946230806),(1301,1094504467595583658),(1302,1585317652208418848),(1303,3383631),(1304,2892111),(1305,93694961032856553415655455),(1306,3416411),(1307,12654889823513367691290),(1308,1094503917571162290),(1310,1085494517078286505),(1311,9298253513218558951634),(1313,113261375897695),(1314,1044962120432017583),(1315,1040432130981970062),(1316,138548934582331),(1317,138550143320125),(1318,11678236735),(1319,14362591327),(1320,8633787858466026315806),(1321,8929278060856559296542),(1322,8929278060856559296607),(1323,15369224287),(1324,16309330130),(1325,34760417766588171531444286),(1326,8855414550312466382990),(1327,3481969),(1328,1914091971019407408),(1329,1135039063399211180),(1330,131955691233424),(1331,3383659),(1332,3468267142023601274906),(1333,127007553347726),(1334,118211460325518),(1335,716158662750707862),(1336,968361341596418201),(1337,12416630957),(1338,1053962723422486682),(1339,10604372063),(1340,3039601),(1341,3039543),(1342,118211393175694),(1343,4280059000250490421273),(1344,27649703992),(1345,113812742193233),(1346,102816753819802),(1347,18740527145033821730349082),(1348,18740564079058765050282010),(1349,247613398103517356855681761290),(1350,247607957051759260403119570954),(1351,206723823337528),(1352,206715904237624),(1353,102816283836477),(1354,3416435),(1355,1134993975368638494),(1356,114363102060686),(1357,1666400589322010674),(1358,128655344148651),(1359,11843088951487737708570),(1360,12215238713),(1361,133054732320863),(1362,113261912252470),(1363,990912328639144095),(1364,14631419999),(1365,1085492868750647503),(1366,94904920018759747295854618),(1367,1711498158918041660),(1368,963853888912826423),(1369,206715971100697),(1370,113810192195734),(1371,1058466322848465038),(1372,14362984543),(1373,23690281016),(1374,206715770167352),(1375,1139543212648317098),(1376,13825720415),(1377,129206240657503),(1378,96218408665131),(1379,109413219557518),(1380,1058448728581857422),(1381,86871619919896),(1382,100066162106422),(1383,13651108582383788974135),(1384,9335079442422691348680),(1385,11678236767),(1386,128653464518751),(1387,103915594293390),(1388,96218677321870),(1389,94904919870141509616984090),(1390,1085481323140268174),(1391,15975159623998677336106),(1392,7637677213477405655183),(1394,25234939960),(1395,118761685852310),(1396,11806425166162566578193),(1397,14020088508102268911676),(1398,118211594543306),(1399,279807093712971690645738094662),(1400,1094495120404332698),(1401,3449191),(1402,1040449725315760270),(1403,118211594215574),(1404,14430126247),(1405,1026942225639637192),(1406,8412710711340798976150),(1407,936862535503962271),(1408,1085485721589465289),(1409,118761685573782),(1410,118211594494102),(1411,120410617782426),(1412,1080963428250878096),(1413,118211594543254),(1414,101716906582168),(1415,13356171447),(1416,1914089222441615402),(1417,932356186829086879),(1418,134156726853683),(1419,1094477526070509718),(1420,995415378108162204),(1421,1094477526070542490),(1422,232760535631260920716745457686),(1423,13825851487),(1424,1585329197549879313),(1425,3023201),(1426,1094495120471548054),(1427,1026938926232289433),(1428,792347820251432341199559000096),(1429,13873572903074627633224),(1430,1058466322915647686),(1431,86441406115155582617075737),(1432,1094498968359362743),(1433,2842911),(1434,563013181648650296),(1435,51683221028896),(1437,32342234076958386819817534),(1438,562999986703908926),(1439,127007620407462),(1440,8634067138824709456076),(1441,120960976576539),(1442,11806479191216153165853),(1443,127008023134358),(1444,986391685037965471),(1445,11437787504121840328726),(1446,1139544311555645621),(1447,13356005721448725102666),(1448,3468267126628559306774),(1449,284756435538809092576119423010),(1450,856686849419560108616812060701),(1451,4612208487667383910460),(1452,157786227474464),(1453,1950092727538876448),(1454,86441664356061815668711446),(1455,4169428083102393499680),(1456,68916704768358342830153928),(1457,1040449725517127830),(1458,423372453860278304),(1459,113810192195738),(1460,190771576406048),(1461,623994928667413969166757707983),(1462,76171182140359338062610634),(1463,113812943544462),(1464,716156463458951310),(1465,13893189713),(1466,932340790646153246),(1467,986402131606118542),(1468,1099011914909311159),(1469,100615985512590),(1471,932347937874485393),(1472,986376289995956366),(1473,1044962121573015718),(1474,76171182131347190535807180),(1475,10588710352276196573206),(1476,2515308503280075497729613917339700),(1477,37782400265208273442177053),(1478,6369280803736156874078513518837819),(1479,1657386792527921231),(1480,15571149026),(1481,1585318751183118368),(1482,4612109390881181007904),(1483,120408201453631),(1484,10738720922),(1485,12617996332616565317657),(1486,228704727564320),(1487,27918057534),(1488,563001634628829213),(1489,2271889873848535090615370251567138),(1490,986404330831208603),(1491,118208238706830),(1492,100616052662414),(1493,1589832798117363792),(1494,1612350795918622790),(1495,25569247294),(1496,4612208495364099768382),(1497,824256049930616982),(1498,1855551773738893372),(1499,102815075917981),(1500,20771479616325677961960456857401491490),(1501,120410079993883),(1502,508963389318938680),(1503,87971601793169),(1504,51683221028895),(1505,118761685434451),(1506,28454928446),(1507,109413689344166),(1508,103366642786331),(1509,51683221028889),(1510,87421510402081),(1511,3039579),(1512,3514711),(1513,3468267141473241481242),(1514,118211594076303),(1515,3468267139824309649430),(1516,3468379733113528795161),(1517,13960339658),(1518,14497276114),(1519,129206576603341),(1520,1044962122311065769),(1522,1103484725191131290),(1524,127008761307302),(1525,98967724851368),(1526,104575551798932479471476767),(1527,7933054830278254051511),(1528,103367400792110192407535695),(1529,104576031423286146071412815),(1530,1139544311555596466),(1531,940907879848905379600898433116),(1532,8634067138824441004186),(1533,972895731106177177),(1534,1139536064882999453),(1535,1441185969646010393),(1536,1094477526137757862),(1537,1139544311555612853),(1538,8929206035155875692742),(1539,8377170021389043361204896317169738),(1540,1085494518957662409),(1541,9334903784443359903912),(1542,972895730300870809),(1543,130307833053387),(1544,1026942225773822109),(1545,1094504467595583690),(1546,606664069869168123368611299511),(1547,13873626950668336824404),(1548,262473513392650549699564290058),(1549,1139544311555875029),(1550,127008090284191),(1551,118761685852319),(1552,423388947876921376),(1553,4169387549606168477728),(1555,87421711761553),(1556,1089973376687325334),(1557,1089998115900416159),(1558,127008090284215),(1560,11806479191216354689056),(1561,1441220604195110944),(1562,8929070911221921120426),(1563,4280162592940142247998),(1564,37782400265208273643634713),(1565,3468402267055859171354),(1566,87971601760283),(1567,133606435258599),(1568,8966176069101918019757),(1569,708130114515642441741661061145),(1570,127005942538393),(1571,1026942225304133832),(1572,1094478076094898330),(1573,282282369181081207639739269186),(1574,53199119357155448965939336),(1575,9003105606939157643476),(1576,282282369181081190045405478946),(1577,932332544577454225),(1578,1044962122311327951),(1579,1058466323519676623),(1580,8929215044004330725581),(1581,130304611565739),(1582,941304005341462560),(1583,708164270802567648516646617120),(1584,1589832798117167152),(1585,8412701696994047139994),(1586,846849518089057877544720253000),(1587,9335115471769533120691),(1588,47524667760327414210787703384311316512),(1589,129207314809039),(1590,1058466873409667279),(1591,1040449725382910119),(1592,1711436585595797564),(1593,8117553796213345214663),(1594,118210788769875),(1595,15089945614031377539106),(1596,1612345298024587305),(1597,708130115438011183268981104654),(1598,13893181585),(1599,113810125045910),(1600,8965941874223303802938),(1601,1026942225639629000),(1602,73451099037217023403352238),(1603,74055672613977981433077967),(1604,70730683825120790760251596),(1605,14564376781),(1606,86441553801713007995387935),(1607,95663820603454),(1608,14757656497436332810258),(1609,13761721485134651785282),(1610,134156727894067)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457767,get4 s2457767 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457767 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ca31dc1c917d1 0x15342978bdb076e 0x159a3c2c08310e2 0x1e12499c1c9071e) (w 0x149420f84330df6 0x21dc43f897b0e96 0x19a42b3478590de 0xdbc1c7843f0af6)) (q (w 0x134c26883c908ce 0x18fc5c6493f90f2 0x24dc4f3876b0c22 0x106c5d287c90d42) (w 0x173c2a6886f10ee 0xe3c08a886d01e6 0x21cc0358785127e 0x139427485ef092e))) (q (q (w 0x21d42768819028a 0x323c26b888309ba 0x9923b5c08310e2 0x2ca436582f304f2) (w 0x52c02480010626 0x2dc37b84110cfe 0x1f0c3eb87570176 0x1dac20f84430a4a)) (q (w 0x454089886d106e 0x1ac3c2893f01e6 0x13a4272885310de 0x51424b88730bde) (w 0x13b440c808310e2 0x135c44184dd10ea 0x414640476b991e 0x20dc05d894b10d6)))) (q (q (q (w 0x11c03087c9001a 0xdc41bb841b0e0a 0x21dc24d8499014e 0x2f4a3c2c85310de) (w 0x1eec00082570056 0x23c1d0836f0e52 0x5240a583710706 0x1f2443688370836)) (q (w 0x134407981150226 0x2f6c1e48785089a 0x19f45e88525083e 0x14d44bd89610e96) (w 0x21e43b5887b00d6 0x13a4272885310de 0x51424b88730bde 0x13b440c808310e2))) (q (q (w 0x135c44184dd10ea 0x11044904145991e 0x1ca6240846e892f 0x1f5c3b5c05714d9) (w 0x1d2c2928b21083e 0x21c4439887f12f6 0x1e160a2865f0106 0x1f262b083af0d3d)) (q (w 0x319231bc6370a49 0x106a49fca150da2 0x1f5c1b8896b80ae 0x14945908499083e) (w 0x25ec4b0874b17a2 0x20c438865f10fe 0x22043c28455028a 0x10cc49f478590ea))))) (q (q (q (q (w 0x25843a58bd10a4a 0x21bc43b887f12f6 0x2d64634493f8106 0x31b41e7841f083a) (w 0x21c41c58c8f09ae 0x317c20e49898106 0x118c1b783c913de 0x28ee1c5887915f2)) (q (w 0x28ea520c0110959 0x31bc20f83ab16b2 0x262429c8c550ad2 0x21c40a287850716) (w 0x1ac3c249898106 0x29aa51dc98910e6 0x19f42928c5f083e 0x13444bd89610e96))) (q (q (w 0x1e1464784d7089a 0x1412536c08310e2 0xdc449f85610c2a 0x2f44292849907be) (w 0x25ec4b0874b0f4a 0x5146478a6d0cbe 0x14e44c488730a9a 0x2eaa282c8811476)) (q (w 0x107c2cd85250b46 0x26124c4cc6d079e 0x15b44c4887d039e 0x20c438865f10fe) (w 0x5143c28c8f09ae 0x2204282887b0a6e 0x14161f8836e839f 0x19641f883eb13d5)))) (q (q (q (w 0x2fbc30389ad0662 0x21e41b183690d3e 0x1772198c38b0cbe 0x11942d1836f092e) (w 0x297c36f80d50cb2 0x1d5c3a886f70822 0xcc4644841f0a4a 0x137c40c84d710f2)) (q (w 0x321443f8c8f10ea 0x197c0418871039e 0x305434f40d5828a 0xea41d58c868663) (w 0x188c19883631912 0x32141c5887901aa 0x21c40a281cf0cbe 0x175c1aa40d58106))) (q (q (w 0x252437685250c6a 0x25844f6897b13b2 0x21fc06a8aa10663 0xd206ac1450cbe) (w 0x17442c540358cbe 0x1ac43cf852f182e 0x14942198a150e02 0x12fc4ec89490ee6)) (q (w 0x24fc4b089ed173e 0x354439803510fa 0x21c443788770a9a 0x73c2f786390106) (w 0x323c43a84d909b6 0xd60a2865f10fe 0x1c043cf897d182d 0x15b44c185250866)))))) (q (q (q (q (q (w 0x197c43f803510f6 0x21dc43a84db09b2 0x17bc31c8c8f10de 0x1f0a01ac145039e) (w 0xdf441b40d5883e 0x2d8c05380cd0016 0x2aca1bec0f30716 0x20dc435814912ca)) (q (w 0x12bc06680a701a2 0x182425d861106fe 0x1fe41be85351836 0x26641e480f312be) (w 0x178c23484cf09a2 0x73c64784d710f2 0x20c4388035028a 0x2c8402b87d686fb))) (q (q (w 0x21fc1c7841b1306 0x20c43881450cbe 0x2c8c2ef4497934a 0x248421b8b210d3f) (w 0x2dbc1b746df8fae 0x21e4233805716ee 0x188c63e836e8f0b 0x1e1426786090792)) (q (w 0x197c43f856d0dbe 0x135c43c806b0a6a 0xd40a281cf191e 0x125c43d808310e2) (w 0x126a01ac37d10e6 0x257c606406b88aa 0x73e22a8498828b 0x1fe21bec56d0bbd)))) (q (q (q (w 0xd40c0817116ea 0xd43c3808310e2 0x20e30989f4806b 0x1e2a24bc257056d) (w 0x1b6c15546df815e 0x1e1e27687be8f0b 0x1e7e21b8c611641 0xd2a3dfc4ed0695)) (q (w 0x5720bcc4ed02f2 0x15b449549218182 0xebc0f285829257 0x187430d8bb8927f) (w 0x15dc16c863492cb 0x10cc2ba85de85b3 0x260e07f84c292fb 0x14d2052c4870149))) (q (q (w 0x26260fe8235038e 0x142c0af80cd1115 0x56c41c49a5959a 0x57a4f5c16102ca) (w 0x184c1a54a3b819a 0x27ac19189a509da 0x29b616b835693d7 0x5943fd87e91071)) (q (w 0x224a3f4c16102e6 0x10ac292437d86fa 0x1bd44ec8889154a 0x222c2858b209543) (w 0x224c1c78a5d0a9e 0x2b8e2e787d90ada 0x177a591c38d0959 0x1bcc52f843715c6))))) (q (q (q (q (w 0x1f6455086f513b2 0x222c2858a1c95c7 0x149c20f841b071a 0x225c32f889b09da) (w 0x6243ec8aa115c6 0x28761a986f513b2 0xe34445850b0a41 0x13b4293841f0836)) (q (w 0x2262293c65f1136 0x113429485f10c12 0x25d424c85550c22 0x224c445850b0ada) (w 0x106c1b8838f071a 0x252437689351402 0x276429388970de2 0x26d443545f18dea))) (q (q (w 0x15ac2b68893071e 0xd144bd4aa18bbe 0x71c449856d0c6a 0x2a8411c886b046a) (w 0x1d443a78a5f1292 0xd163f485250e96 0x8e43f4c23510d5 0x15b42b388929543)) (q (w 0x1d4452f85df0ad6 0x2b8e445850b0a4a 0x197c40d84ed1135 0x10a43ec8897030e) (w 0xcbc40d4b298856 0x2ce626e84df1136 0x2d6616b89430a49 0x2e2a5b7c05f10d5)))) (q (q (q (w 0x7f41844b7589da 0x1d442b68a6096ef 0x12bc1c885251126 0x71c52f837c94c3) (w 0x39429280170ea2 0x3ba072c1610942 0x9540d181e3014a 0x2411b82350426)) (q (w 0x298407284ad002a 0x2dbc0ae8161112e 0x225c0c8824310d6 0x19c5b7815d0cbe) (w 0x45c6198884814b 0x3cc22684c3111a 0x93414d81ac81cb 0xc040fb82ff0c22))) (q (q (w 0x5e43308237046a 0x39c06f8af9110a 0x21ac0c88c330646 0x1bdc4f180e50956) (w 0x13b429187570e96 0x2dbc0ae81611122 0x29444d881b00ce 0x156c1ba8a1481bf)) (q (w 0x17cc01e80370cc6 0x18640958129010e 0x226418c82f70c8e 0x284408b8469110a) (w 0x223434e867f126a 0x1f1c3ab874b0e9a 0x113444984ed0a4a 0x7b40d78af9038e))))))) (q (q (q (q (q (q (w 0x8e44358233046a 0x206c052889b01be 0x3cc4478855110e 0xf65b7815d02c2) (w 0x197c052c7bd1135 0x269c5ac8243112e 0x4440c2888d0ff6 0x5740b0803d0226)) (q (w 0x269c4bd403d96de 0xefc1ee87c081bf 0x223426f84c50f8e 0x37c08881171036) (w 0x278c52f85df0aea 0x14943cf874b0ea2 0x223c42a865f112e 0x167a06fc88b01e6))) (q (q (w 0x21ac0fe8323155e 0x13141db83bd112a 0x1d2c3a689e31422 0x138c0b08a2d09c6) (w 0x44408b881b111a 0x37c44d888b01e6 0x5845ca40e582c2 0x226c07288850672)) (q (w 0x2dbc0ae816101be 0x4411a40df807a 0x3be11c886b01cb 0xf7c35786830039) (w 0x14841cd847703b6 0x18d431980db0a4a 0x252434a89d90936 0x1bb437886f51402)))) (q (q (q (w 0x223c44382d706aa 0x7644581810a16 0x720edc9b51125 0x2fc3fd80cd014e) (w 0xbde20e8888803b 0xbda1bec41b1111 0xf5217bc3b7077a 0x106c2f9c41d087a)) (q (w 0xd1c2b581da8d07 0x10a452f89dd0bbe 0x222426f84c50e7e 0x225c44a82f70d06) (w 0x93c0fe881b111a 0x8d411b8111022e 0x7432d8963134e 0x33400880131116))) (q (q (w 0x763ec80f316de 0x2a820edcb6f01dd 0x76c00e479f96de 0xbd40f68232803b) (w 0x8e4079867f10d6 0x206c4428311134e 0x2dbc00e815d030e 0x17c444441db8fb2)) (q (w 0xb5c29083511652 0x6243fd8525083e 0x221418889a702c2 0x740ae81871036) (w 0x76c3ab87d916de 0x133420e41db822e 0x222c516cb0b071a 0x740ed8aa50a16))))) (q (q (q (q (w 0x12044cd41db96de 0x2986585838d095a 0x8e43418ac910d5 0x1a0c00a87e88d07) (w 0x183a341cb6f0472 0x226411989890602 0x1f1c33c844d10d6 0x3cc32f889b05ae)) (q (w 0x8e40c487fb02c2 0x47440d888d09be 0x2dbc00e815d030e 0x131233cc1db0fb2) (w 0x7f44f1889505ee 0x21ac29282330e96 0x5433c88970852 0x3cc08e86831112))) (q (q (w 0x206c26f823902c2 0x2234284879f030e 0x2dbc00e815d03b6 0xf742ee41db8fb2) (w 0xb640cf870107b2 0x11dc32f889712fa 0xc6c18f86331136 0x221c16b83570646)) (q (w 0x1f1c262888f10aa 0x1bdc4f18a5f1292 0x1d5c3a587510e9e 0x1fec07984df0a42) (w 0x76c0c3881b0312 0x740ae81610fb2 0x2ca43e542d996de 0x149420f85f11112)))) (q (q (q (w 0xc444eb86f513b2 0x223408b8885134e 0x76c0c3881b05b2 0x740ae81610fb2) (w 0x298444541db96de 0x76c16ccaa50a16 0x765b78891003a 0x76e5b7889105b1)) (q (w 0x10ac44b85271111 0x1d9a16cc523086e 0xbcc11d823f04fa 0xbde1898c390c8e) (w 0x197c44b82d712a1 0x115c22a82f71136 0x22144d387fb0f8e 0x3cc4478111030a))) (q (q (w 0x1d5c33f86f7003a 0x76c290874d1422 0x37c44442f782a2 0x225c1218437068a) (w 0x37e00e8b6f0cbe 0xa1c331868d0135 0x1f1c22b844f02f2 0x1a7409580370252)) (q (w 0x226c19185210eae 0x206c0c880d301be 0x2154443888b05ee 0x76c00e806701e6) (w 0x10ac01e403782a2 0x224401b8a611112 0x5440ed801d16de 0xf64a18b20806f)))))) (q (q (q (q (q (w 0x1fec44b82d70486 0x4440c2865f134e 0x137c26e881b1136 0x5440ed801d006e) (w 0xbd44c582d8806f 0x197c0f6889b09da 0x90c43588970466 0x6441888a1d0472)) (q (w 0x44c44289a71036 0x76c01b888d022e 0x19c0798b6f02a2 0x269c3e54037803a) (w 0x2e0408b881b110a 0x26e5b7815d01de 0xb4c04e803b033d 0x1b406d80d7059e))) (q (q (w 0x19c4331801b0d1a 0x222421583bf0772 0x115c22783b7083a 0x26c44687c7098a) (w 0x1d2c345869913c6 0x215444385210eae 0x3bc05380f3111e 0x222c2858013003a)) (q (w 0x57405f87fb019a 0xf200dcb6f006e 0x197c4d3889705ae 0x137440d889b0222) (w 0x142c00e80ef09be 0x2fc3fd80cd1116 0x6c5b7803702ba 0x225c4ec8b208077)))) (q (q (q (w 0x226c4eb865f0dea 0x206c44284ed0622 0xec4468b81022e 0x334445850b0036) (w 0x2dbc01b815d01de 0x2af4449401b803a 0x5f405f87fa806f 0x7400d816102ba)) (q (w 0x10dc571401b96de 0x440ad81610486 0x6c0af80cd0026 0x16c41f2401d96de) (w 0x118427083bb0072 0x1c9c33183610d5a 0x184c04e868d0d1e 0xe6414384790112))) (q (q (w 0x36c06c849b0c66 0x1a6450089490032 0x1d5c3a5874d0e9e 0x6628585250f4e) (w 0x6420f842b06f9 0x225c32f889b05ae 0x19c0c88121003a 0x29c4478855110e)) (q (w 0x222c009815b02c2 0x57c05f87fb019a 0x29b200ccb6f0036 0x1d5c44d86f70646) (w 0x2ca444b85210cbe 0x107c20d88890852 0x2fc3fd801302c2 0x334445850b0f3e))))) (q (q (q (q (w 0x61c40d815f0022 0x6c0ad80190fb2 0x9b40d6401d96de 0x7dc125844d17ee) (w 0x221411b82350936 0x13b4619886b1132 0x1e7c053889113d6 0x1f640c3881b0022)) (q (w 0x28043ab86f70032 0x14943a68a110e96 0x142c0ad8161003a 0x6c0af80cd1116) (w 0x2b8c44b401996de 0x7400c889b0cbe 0x440ad81610f3e 0x6c0af80cd0026))) (q (q (w 0x2443b3401996de 0x7616b83728037 0xe608081050ce9 0xee168831d06a1) (w 0xf61898a9f1865 0xc22036c11709a9 0x17e2044c307051a 0x454183409b8c26)) (q (w 0x37e26f87c681af 0x3be24584810c11 0x8ca095c0550469 0x7f41834179849e) (w 0xa1e29980ee83b7 0x8ca146c65f112d 0x120423542cf8492 0x73c22a8a3685a7)))) (q (q (q (w 0xbde016878885b3 0xd1611a8a9d046d 0x158a1b9c24f0469 0x6441c437d8376) (w 0xeee32f889a8733 0x126c2b58a011501 0x14844f284c087cb 0x16741f583d0889f)) (q (w 0x28c420444578b42 0x12dc1b284b888c3 0x12e66498c16896f 0x2582270c8910359) (w 0x2403d4527867a 0x18d44c385588b63 0x2db22f8c2d70ada 0xdba33ccc130a66))) (q (q (w 0x14cc1438b91075e 0x1a0e00784ac850f 0x6ec117468b82ba 0x4ec10f80428f13) (w 0xe041b7421f8272 0x1e7e11b8ad28703 0x29c0058a2903da 0x13340798af91616)) (q (w 0xf244af8acb059a 0x295c52789af1582 0x196417f879e8f97 0x2b0452b899b0916) (w 0x13b45418a7e8f3f 0x5d60ba8851152e 0x2af43f4c65f1099 0x168c2c587751292)))))))) (q (q (q (q (q (q (q (w 0x2c2c00581750f3e 0x45440a8af9071a 0xedc29587cb1076 0x2b0c56a84cd0996) (w 0xf244af8acb059a 0x295c52789af1582 0x29c3da41758a1e 0x18445598b0b0f62)) (q (w 0x213c307860904ae 0x196c2a6853502ea 0x2b2c16684cd1586 0x26bc56083c912be) (w 0x5d62878a57149e 0x122c31a86650c19 0x159c4cd85390ad6 0x29c57c800b0ad2))) (q (q (w 0x5d44248b630716 0x13344af8acb059a 0x295c32d8ac30792 0x143c4d78ac1149e) (w 0x199653b841c82eb 0x1e7e5608a4f0716 0x2cb42cd89c30a09 0x293c1c686648a0b)) (q (w 0x2bf463946659582 0x1b9c26747b5895e 0x293c4d7836f08c6 0x34456647cb94ae) (w 0x12a448f84d102ea 0x2b043da87cb081e 0x293c52b836f08c6 0x2b0421e8441135e)))) (q (q (q (w 0xe3402b84168883 0x8e42b585ec882f 0x2b04220876a8f6b 0x3445274441949e) (w 0x12bc0ba8acd0f97 0xe340baca4f0952 0xe34527494389a2 0x2bcc2ab49519582)) (q (w 0x293c4ad84ae92fb 0x2bb4527495b9582 0x5d426849879582 0x26bc4ad891f130e) (w 0xe3452b8a4f0952 0x17624adcac1149e 0x2a5c2b685f914f2 0x1e9416b8632930f))) (q (q (w 0x2c9c2fc8acb0f1e 0x295c20a83c9152e 0x2aac56089af149e 0x11345608a5712a2) (w 0x11a452a884f08c6 0x262e52789af12b6 0x11043e98437130d 0x213456a88510b4a)) (q (w 0x11a44278a551316 0x256c2268a4f135e 0x298c580836e92b7 0x8644a88b2d07e2) (w 0x118c29b859b0b42 0x2b045278a5708d2 0x12a24c3cac3135e 0x262e4cc8b2d123e))))) (q (q (q (q (w 0x256c561898715d9 0x256e2a68ac1149e 0x261e4c5837f15a1 0x14dc4a889950a09) (w 0x2b0c4c3846908c6 0x26bc5608a4f14ae 0x254614882728a0b 0x15b42c987710bbd)) (q (w 0x8dc11a81ed0472 0x10fc4e1884d0022 0x2b54031841b083e 0x256c282846914aa) (w 0xdbc1bf83b70a9a 0x19941e48a5708c6 0x2b4c52789af1582 0x293c4a184ce887f))) (q (q (w 0x2712282c9af1582 0xaec25781af06e2 0xb245658acd0192 0x1bdc57482bf05ae) (w 0x60c12185df0f1a 0x197c42684370ada 0x256c22087d3149e 0x2c4cd443f887e)) (q (w 0x1c7c28284f10883 0x21241c58a5716c6 0x26bc5278ac1087e 0xdbc60487c88a0b) (w 0x295c56183c90a72 0x2b0421f88490716 0x26bc527846308d2 0x10fc424879f0ee3)))) (q (q (q (w 0x443a2478d8a0a 0x2b0c1e4853906de 0x118c3c684ad0cca 0x26bc52b850508d2) (w 0x2b0421f88490716 0xb343c24505949e 0x1f2c3178acd0f62 0x2d8c54b8acb014e)) (q (w 0x6bc520877112be 0x14e42b085690ad6 0xe2c52b865b109e 0x1414527843f1092) (w 0x2b044d783c91586 0x13442448440859b 0x11a448d8b6302ea 0xe2c4d78a57059a))) (q (q (w 0x293c560843f1092 0x13420bac50f0cca 0xe94583836f0912 0x275a166c4af0956) (w 0x8e40f68311153e 0x58432d8235046e 0x196c11c8a86887f 0x1b5c4dd444182c2)) (q (w 0x8cc0f68aad0dc2 0x5d2282c25f0882 0x1ca42564665819a 0x134c2418c468dc3) (w 0xd123b8c3a309aa 0x4c0088b131352 0x80a3c2c175019a 0xa44138478d8342)))))) (q (q (q (q (q (w 0x106a3cfc60f0c12 0x1f2e58987938f26 0x2c4c4a1c9cd0835 0x19124adc38d1616) (w 0x2e9c0ba49878b56 0x262e0ba805f1572 0x183a4ccc4690c1d 0x26a623486090522)) (q (w 0x11a44d482710c1d 0x11a42828aa2935f 0x196c21f81af15f2 0x45c44f80f31316) (w 0x3340af81131042 0x2aa402f850b118a 0x10fa282c50d02ea 0x54c44f88210386))) (q (q (w 0x5d407981170226 0x2a944c58aa90a1a 0x17c4dc41538a0a 0x5d42828aa502a6) (w 0x54e285850d118a 0x2dea282c1c50575 0x262e0ba815300ca 0xaac2c985510bbd)) (q (w 0x23744f98a6714be 0x2ba459f86ed0de6 0x17ac470844b1562 0x1dc0f688df0fc2) (w 0xf3c1e4841f0472 0x106c11a8237076e 0x4405f89a51626 0x29c4c580cd0026)))) (q (q (q (w 0x196c0ad815f02c2 0x54c0ba80650a16 0x183c37188e28897 0x7b410181a704e2) (w 0x238a2a8c8df1116 0x110412b825f0c1e 0x133429a85510466 0x2c4c46e83b7079e)) (q (w 0x70c00a81c71116 0x142c5108823087e 0x1e140ae811301e6 0x54c032844b022e) (w 0x1334589443f82ea 0x1e1421f838d1616 0x54c032844b022e 0x3344ad443f82ea))) (q (q (w 0x10fc47488d700ca 0x5d4285850902a6 0x12b221fc87502a7 0x11061c68b0b0902) (w 0x112e2d08c5b0b35 0x1546286815310e1 0x159a371c06102e9 0xe2c2b446f3875e)) (q (w 0x154637185508f0b 0x1b8e285815310e5 0x1dc620e87710831 0x2e9a4adc38506dd) (w 0x262e0ba86e30aa2 0x5445168509087d 0xdea21fc98b02ea 0x2a542fe437b86b2))))) (q (q (q (q (w 0x269612f82a69317 0x10fc0ba866502bd 0x151c62a88f482eb 0x250c5b1443f8a8a) (w 0x266a332c38b15ea 0x159a4a1c4810942 0xe9c25649bb8716 0x1d401349c3875e)) (q (w 0x54c0ba8b1e804f 0x34007856880eb 0x5d6309863082a7 0x1d6371855100e9) (w 0xaea2a8c0130ad1 0x120c23646e38196 0x27361c18adc938b 0xaf24ebc06114d5))) (q (q (w 0x27ae11b89e58602 0x25e07e80970251 0x1682094c52b0bf5 0xd250ec59d07d6) (w 0x10b42ef4a219486 0x28865268a209453 0x118621484610a49 0x20ba516c0bb0935)) (q (w 0x28de456884d01f2 0x1672521c4ed0a41 0x10a420445bd8b7a 0xc4c56f865c949f) (w 0x137c19a84c494ab 0x19c436043358cb6 0x229c0d64a5783e6 0x29b602f815c94c7)))) (q (q (q (w 0x27643cb4a77817e 0x8cc006822e94f3 0x6b4540c1f714ff 0xcf43594a83908e) (w 0xb6c5418a4c8d67 0x1acc19c883b05ba 0x54c1bc88489507 0x167c51785390816)) (q (w 0x118459083b70e96 0x196c25788410306 0x20fc216800f008e 0x120c237446180c6) (w 0x196433044c98992 0x8dc23086eb0992 0x3143e9884d04de 0x91c12483030386))) (q (q (w 0x20ec5418213043a 0x118652686b30672 0xc1a264c8470359 0x1324109821b08c2) (w 0x1acc16e82db1506 0x6b2230c3391076 0x31415e4a8383ee 0x1eec3814a878386)) (q (w 0x86c53f47038c16 0x118619e8460953b 0xcd254fc05f0469 0x2a7a19ac3bd0856) (w 0x17c0af4aa18492 0x2a96073815c9547 0x25a43194aa997f6 0x2abe2998568955b))))))) (q (q (q (q (q (q (w 0xc0a558c5330ac5 0x77c1174ab98526 0x62439c4ac183c6 0x2b2e1b885689587) (w 0x1f1a566c94915c9 0xcb461a4ad388aa 0x2b76241846a95ab 0x2b7e11b81f90689)) (q (w 0x7e42e0c5c10b39 0x7dc56b830695c7 0x2b96551846095af 0x14943a789490e8d) (w 0xde41504ae98cb6 0x21ec256865b10e6 0x11c006800f15d2 0x62407387d70856))) (q (q (w 0x21c415f815902c2 0x57c572846100c2 0x6423042a188c2 0x2fc1504ae58676) (w 0xa2c55c42a188c2 0x2ba622687c69573 0x2bb60f181df0459 0x2bd6215843711a1)) (q (w 0x2bf626e84df1065 0x2b94580c1c3046d 0x2c7e2b88c4a9627 0x2c4e230805f1625) (w 0x2b4c4398ae917a9 0x2c5c0bb888109be 0x3cc029800d0fae 0x2e5c43a8ae50182)))) (q (q (q (w 0x11844d881111032 0x2aa2574cb130542 0x2b343064aa98182 0x1484440874f04de) (w 0x1134554887308aa 0x21d426f82bf0cb6 0x2064572817b172e 0xa8423089b10222)) (q (w 0x2b3626f817b0f8e 0x21d4088881915d2 0x3cc5898b971362 0x2c02574c4610542) (w 0x5ec5694b1380be 0x20a4474890109be 0x3040e181ad162e 0x298c08b811117d6))) (q (q (w 0x298e07983391426 0x45c43a80f31599 0x298c0fb81111032 0x2b9416d82dd15d2) (w 0xcd2566c4610542 0x14c43887d702ee 0x206443e8acd00c2 0x4440fd81f710ea)) (q (w 0x2ba453180f3022e 0xa8457282db05ba 0x70c54f433588c2 0x298c10983351362) (w 0xa8457282db05ba 0x290219acae908c2 0xaf400a800d154a 0x472531c0c10602))))) (q (q (q (q (w 0x9d40c28aa908d2 0xb6c5438a7700be 0x2ba419a8a631362 0xa8623082a115ca) (w 0xcd643a80df1031 0x2d7a230c9c30b01 0xa2c15e4a63886e 0xa844d882e70386)) (q (w 0x77c54f89b09553 0x5fc5314acd83c6 0x2b340678aa894c7 0x14be3af852e9553) (w 0x269a566c3bd080d 0x17c5d34aa99552 0x2be400a86e095a7 0x2ba60e189ea95cb))) (q (q (w 0xaf2594c0cd1545 0xa841718b598386 0x2aa4594830102a2 0xb8e0888b2882a3) (w 0xb7a0a8c15115a5 0x54402f8aed1572 0x54458982a11552 0xb7e26e87c682a3)) (q (w 0x2aa40ef8ab905cd 0x12043414ad38542 0x17f653c85fc8d07 0x21c4309842b0a4a) (w 0x1843eb88831102 0x196c2268191065e 0x5640b08257162e 0xaf417e815f00a6)))) (q (q (q (w 0x258c55482a1019e 0xbf40af8bd502a2 0x258c06782bd1552 0x1b845ea4a7982a2) (w 0x13c20546e1801e 0x2d4c33584250d0e 0x28bc4f184c5077e 0x137c22d85210e96)) (q (w 0x2204438881901be 0x21dc437885310ea 0x12bc58583710cb6 0x14ac2d0887c809f) (w 0x130c39e82e50bfe 0x21d4440881909be 0x2d84616853710f6 0xdb41b484810882))) (q (q (w 0x13c226846f06ca 0x45c088819100ce 0x5744dc816101e6 0x2aa458b81430cb6) (w 0xa8456982bd04ae 0x13e0a88963019e 0xc1a341c0cf0d05 0x1a0c2374aed822e)) (q (w 0x29e40278aed17aa 0x33c5548ad3162e 0xaf2027c15112c6 0x3c4dc830115f2) (w 0xb9a341c0cf095e 0x184c2fe4ad38542 0x13e444088830a42 0xd8c021813f09ae)))))) (q (q (q (q (q (w 0x6440b0865b0976 0xa2c0518ad30342 0xaf453c846f04ae 0x12b40068481162e) (w 0x5640af8053001e 0x13c341844d019e 0xa84554815112c6 0x5740b083348bfb)) (q (w 0x44418082bd001a 0x11342fe80f3022e 0x258c067804f0d06 0x23c2027c1511552) (w 0x54657e882509da 0x1aa19ac3791111 0x14ac44945fd92ce 0x2041f980448d07))) (q (q (w 0x64359496780f2 0x115e0fe845694f3 0x206a554c33b09c1 0xcec00c4afd8676) (w 0x2d4e00886a69627 0x6b24f4c61113d1 0x2c4c3594b6d9582 0x2df60e3823496df)) (q (w 0x6e40954b8b82a6 0x2e960fb84c9172f 0x2e965d280550465 0x1322072c00b01c9) (w 0x16f25d5c24d0492 0x155c4244bb983f2 0x2f9e214852297c7 0x2fbe0d082031581)))) (q (q (q (w 0x101a5fbc56d0bb5 0x35a203c499140e 0x11c11940d7865e 0x1d419d8bca940f) (w 0x30361de84c49813 0x1342223c44706dd 0x7e441b4c15822a 0x205408a883a982f)) (q (w 0x160a612c3230626 0x13744214c2f875e 0x30e60f482ba986b 0x1894138865f1381) (w 0xda43978a3f189e 0x4c00a884707a2 0xe3c1c483911722 0x305c264472f8a66))) (q (q (w 0x182431382711872 0x1cbc1e6836f08ce 0xe2400a80131722 0xfea397c533108e) (w 0x11aa397c72f05d2 0xe441c4836f079a 0x211c397860f0f76 0x16f42c1472f8a66)) (q (w 0x188c0e08b910342 0x167423386090c4e 0x1cbc50e838906de 0x28741e88533108e) (w 0x16f61c785330e5e 0xdbc23585bf147d 0x8d40ff472f8a66 0x19e40e085e104da))))) (q (q (q (q (w 0x54c2d08c130432 0x178629987bb06d2 0x176421384230971 0x1ccc5008a5f0f4a) (w 0x2134304844d0932 0x178431c85b90c46 0x15ac2ae872f08e6 0x144c1c888411722)) (q (w 0x211441e88471086 0x20fc1b885330bde 0x16f460985a3071e 0x189c31181c08847) (w 0x7061b484670c12 0x1f43e9842d15dd 0x160c51f81e5089a 0xfe41f885bf109a))) (q (q (w 0x240e0836f033a 0x27c45c8856b02a6 0x20fc1b888471082 0x304c10c85a3071e) (w 0x108c29985bd0b42 0x19b20e0c3890722 0x71c41b43898d92 0x7060e085330ad2)) (q (w 0x26da1fcc3cf0831 0x160a211c181058e 0x70c00b43ab8756 0x29b2213c05f0196) (w 0x9d415b442d819e 0x7b4023822c84eb 0x7940f082348abb 0x58e0b18c428b73)))) (q (q (q (w 0x5422dec33b1115 0x1c522dfc4d709a2 0x60c3e945e18d86 0x27c25d462782e2) (w 0x128c169448d891a 0x19e628a8bec85a7 0x1aa38ac5191459 0x2fc561406b8a22)) (q (w 0xb3e0fc82ce8e5f 0x2d5241bc0d116b1 0x144c1a349c18a26 0x124628d8490868f) (w 0x2fc228ac5151355 0x146463d451b8a26 0x149e28785269357 0x117a4f8ca59147d))) (q (q (w 0x144c52d445f86ba 0xf619c803c945b 0x259251fc19514ad 0xce45ca49658a82) (w 0x295619c8a5494af 0x101a3aac53f0ea9 0xcec21144078a2e 0x252e28c894a8847)) (q (w 0x145252dc50b1735 0x14440e7433f867e 0x14561a089aa839f 0x2f9a4d5c50d149d) (w 0x14344b94a4f8a1a 0x29b62898b3a92e7 0xb6200ec1810039 0x1943e542d98a22))))))))) (q (q (q (q (q (q (q (q (w 0x1f2e188893c8a23 0x14210cc2190b91 0x182a343c66b0d0e 0x2f52315c7bb0c56) (w 0x70c6144ac38016 0x37e22a80de95df 0x263a59dc4d709a1 0x14ac2ab4b558422)) (q (w 0x2e6e1e78770972b 0x1fc23c3c65b0f0d 0x20825f3c8d50856 0x8d25f6c7d10856) (w 0x8d25f8c047035e 0x2c15d4c178386 0x1efe32d87be9873 0x1d162b187450b05))) (q (q (w 0x106a621c56d1219 0x3040ac4c4780ba 0x316e0e186e29897 0x2a6261dc4df1875) (w 0x29144244c5f80c6 0x1732630c37106f2 0x241a2e6c59d143a 0x32c15a4a1d8ada)) (q (w 0x184c4724c698386 0xef42c94c6d91c6 0x30ee32d8c3a98df 0x29fa639c04f0571) (w 0x25a431a4c7b83fa 0x8d4314841a92d3 0x31f606482b88c53 0x17e2381c26f0e05)))) (q (q (q (w 0x184c48245f988aa 0x32160d68c819202 0x6b2643c5450359 0x184c48a4c8984d2) (w 0x1ab43744c8f922e 0x324e2b686308dd3 0x182264bc1c70a6d 0x3d433a4c9988d2)) (q (w 0x45426940f581ee 0xc1c1958c8881ef 0x15411b4c9b8612 0x9bc3ad8c00993b) (w 0x6f464482b88eb7 0x31dc3824c9f8022 0x328e00785669943 0x2932652c063046d))) (q (q (w 0x25243174bab9756 0x294c2b6858d0eea 0x2c5a3bac84b0b4a 0x20ec52686b301ca) (w 0x39415e4ca78672 0x1acc0fb88471912 0x32a652683391076 0x18d454b856d0fd1)) (q (w 0x32ae3d287e98c66 0x113453a4cad9402 0x318428d84991086 0x29340fe86b30cb6) (w 0x32be41f83391076 0x31d42ff878f1955 0x20dc11a8257001e 0xafc52680e50386))))) (q (q (q (q (w 0xafc3f44cab8d66 0x32c620e883e8fd3 0x6bc0e2893517c5 0x7a431a8ca90f4a) (w 0xafc52686b30ad6 0x14d414b860a97c7 0x329c0db81c50992 0x7dc0fe86b304de)) (q (w 0x329e19c883b149a 0x32ce35981c31499 0x54c4248a531955 0x7f46598539046a) (w 0x17bc52683391076 0xaf41808cae9957 0x7a40318cad01ca 0x8d40a988491952))) (q (q (w 0x17bc29c82bf0d66 0x293419c883b03fa 0x32c2654ccab1082 0x164c1b88c61076e) (w 0x1e9449a8a670ab6 0x21245298be30fd2 0x32a40d781c50456 0x7f442581ed0d66)) (q (w 0x17bc52683391076 0x2bea115ccab1082 0x2f8e25584af074a 0xa4c26481f71539) (w 0x2a7652683391076 0x318615081a705cd 0xd5c0358c251085 0x1ec43d286f71402)))) (q (q (q (w 0x20dc0be88410c66 0x2134053824f0fa6 0x8e41128775057a 0x1c0c427822b152e) (w 0x1fd415f88490a6a 0x7f40f686390542 0x5f652683391076 0x18343d2844d0e25)) (q (w 0x15a42b585390c6a 0x20dc0098841148a 0x5f40e282bd014e 0x196c181830503fa) (w 0x293415f83391076 0x318464484c9052e 0xce441d8847153a 0x329c115884e82fb))) (q (q (w 0xc0c15e82250457 0x1c4e19c883b149a 0x1dd6149832d0991 0xa8454ec26905cd) (w 0x13ba612c3391076 0x14841ef812708f2 0xd5c06c806b0936 0x1a6450089d916be)) (q (w 0x1ec43d287af0dee 0x294c5de87e906ee 0x213c29c85691092 0xafc32d8845107a) (w 0xa843fa8181109a 0x11341f28a4488f3 0x11e45fa860d0a6a 0x210411a82390cbe)))))) (q (q (q (q (q (w 0xa5c41b800b0026 0x7f405382b10992 0x3094181871303ee 0x29340be88510eea) (w 0xafc19c883b0cb6 0x77c115822e82fb 0x5f60be8a4d03c6 0x8ae29a83910acd)) (q (w 0x30e20bec17d0d65 0x2c0452642b1801a 0xf96359817d0562 0x167223cc00b046d) (w 0x32222e6c5cd043a 0x70c15882b70b72 0x7dc359817d108e 0xf9419c883b149a))) (q (q (w 0x1f4c16b8a628e27 0x32245d5824b109a 0xac415b823504d2 0x1c4c4e788490386) (w 0x196c42389a30fea 0x14e40fb86b302fa 0xce441d8a4d03fa 0x70c15b43e587ca)) (q (w 0x1c4e1db84d48cb7 0xf923bac1c5056d 0x5f419c883b0eb6 0x113459d417d8d66) (w 0xaec0df8c8887cb 0x2ebc63847e98572 0x130c4f486469603 0x25ec39687b713d3)))) (q (q (q (w 0x34415d4b3b92c2 0x2ebe1bc883e9757 0x212a0abc37902ad 0x2ef642781c18382) (w 0xaa25fac0cf0a09 0x2b046434c2584be 0x4c3f44c399572 0x6fc2b1856903d2)) (q (w 0x329e194830498c3 0x6b25f2cbe516f1 0x26c401a4ca99012 0x32b607c88249957) (w 0x32b2657c52b11d5 0x7b41174cad8212 0x1d459b4cb1835e 0x269619c89a49967))) (q (q (w 0x32d607f81091029 0x270265bc0fb1039 0x23d40d64cb9946a 0x32f61db858e9977) (w 0x246a166c4690599 0x246a1d3c3a7075e 0x178a1d1c3a30752 0x134457883a71906)) (q (w 0x2ec1554cbf88d2 0x15be19c856e9983 0x1d942ab86111629 0x252436b8af30c62) (w 0x17060fd85c0962b 0xd42661c4430bd9 0x1732662c2c702d2 0xaea663c59d0bca))))) (q (q (q (q (w 0xbc0fa4cc9993e 0x332e19c82f105e6 0x2122666c33d02f9 0x26da667c80b02d2) (w 0x9bc30649b78592 0x334e02c817899a3 0x1fa586c1a71619 0x8d2110c221043a)) (q (w 0x166c46f4cd58372 0xedc29485a30b0e 0x5c439788408b0f 0x18bc309853099af) (w 0x336633687550d62 0x106431485971985 0x18a6221805d0466 0x18446368b791141))) (q (q (w 0x25241a886310626 0x1d432e89ed0dee 0x21040b8865f11ca 0x31b2661c2db18b6) (w 0x18c412b86110c16 0x27b436d89490eca 0x336e03a865f0cba 0x6b466d8cc31115)) (q (w 0x72c2b981cd05aa 0x572661cbb911b6 0x314266dc0c100ca 0x2282628c6130c3a) (w 0x23941898cdd98f6 0x83c6284cdf8cbe 0x316a628c6470c92 0x1bdc5ff4ce18542)))) (q (q (q (w 0x330c31a88030f62 0x8e466f857305aa 0x338e27287009987 0x2c7a5ffc2d717fd) (w 0x1bea58fc635166a 0x184c4628531084a 0x83c3f086450c52 0xd3466c89850476)) (q (w 0x13a42728b1f05a2 0x27b4508894918a2 0x236445a8cc3173e 0x337c472807510b6) (w 0x237c32f823910e6 0x2ae45b646298a52 0x16f445081fd18b6 0x2ee43148339199a))) (q (q (w 0x237c29488db10e6 0x60c52b462991c2 0x93c0fe87e11142 0x316c42046fb998e) (w 0xd4c15f8a0902e2 0x337c32e86f7069e 0x237c29486fb00ea 0x238432f88e500ea)) (q (w 0xc744a646298c52 0x200c66b87e0863b 0x1bee1a98bff0306 0x2b4a314c62910e5) (w 0x8bc62d81b71572 0x228443981fd198e 0x253619c8ccd0b7a 0x14a4470865f0c52))))))) (q (q (q (q (q (q (w 0x18e4330462991be 0x2c7e31485cf15a7 0x2db60fe8cc714fd 0x200c4628cdb1081) (w 0x10a4504816102e2 0x177c1a7835317fe 0x2f1432e8a5f0dee 0x1d4314856d18a3)) (q (w 0x130422985309987 0x235c35886fd09b2 0x24741e787790ef6 0x161c10888c50b36) (w 0x10cc21784290b46 0x297c39685df0bb6 0x236445a8bc512c2 0x161e03a88df0a52))) (q (q (w 0x5840b88a771081 0x176c2178b548d63 0x1ac440146fd8bbe 0x161c66146b18302) (w 0x21cc314856d163e 0x19743588b5a8b0f 0x10bc382477980ea 0x25d44c286150866)) (q (w 0x14c403a89ed1292 0xb441a68c770ebe 0x216c46c88b50ef2 0x14c6314858710e6) (w 0x1de64f689490c69 0x14c41a4877b80ea 0x14c631485870ada 0x316a2c3c42f0b59)))) (q (q (q (w 0x194c1818c8903c6 0x7f463d859d043a 0x25342de8ccd10e6 0x237c29883391142) (w 0x2282298c52911b6 0x2b1c20d45ad8eb6 0x24760d7812a8c53 0x32f24a6c5cf0cc1)) (q (w 0x174119841903da 0x25d423d8b36958f 0xd5413f82d50dfa 0x236445a86b118a2) (w 0x252432e86f710b6 0x15b42ef843313da 0x21cc58fcbc514be 0x2b1c4624b5580ea))) (q (q (w 0x261420f85d50852 0x90c43987e10d62 0x2f143bb8b550472 0x208a563c0750a62) (w 0x5c40bd8841176e 0x31461aa8b5582c2 0x1bea65ec7611142 0x16b432f88e50626)) (q (w 0x239465e82bf1412 0x1ac443946fb8cbe 0x190462e85ec9987 0x231262ec0750b46) (w 0x261420f842b17b6 0x91462e858f076e 0x15ac2b986ab0d8e 0x83453f81ed0ef6))))) (q (q (q (q (w 0x2364358803b06a2 0x8e45e2877710b6 0x239403a865d0dee 0x1bec43988e10cbe) (w 0x238403a865d0dee 0x14c429588e3158e 0x295400d82f4998f 0x8ba00dc589041e)) (q (w 0x10d412245898386 0x1aac0cf86c70e02 0x149412b8a55040e 0x184430d84e90c16) (w 0x14a400d86450c92 0x25844ec865d0cfe 0xb541648b9f1422 0x16b41a682d10692))) (q (q (w 0x1bec66382bf1412 0x1d4472865d0dee 0x22d456388e10cbe 0x14ac471885b11b2) (w 0x45c235401b8a62 0xa643154245860a 0x2cc43dd82450c9e 0x33342de8b7904de)) (q (w 0x238c00d83391142 0x6e29485310a56 0x91627484e50e09 0x1d6a1a6c6111929) (w 0x13a467145318e06 0x1b1e03a87808b5b 0x21ca563cc451005 0x15442824c9599be)))) (q (q (q (w 0x17bc13a4551838a 0x15a40078234998f 0x336603a897a99af 0x2fa266dc1cd0369) (w 0x1e341174be9838e 0xe6c317478d8e8a 0x1d140d08c6099bf 0x3942824c61838a)) (q (w 0x14a44e785e919c7 0x2824439801b11ba 0x1b1c5698cbd057e 0xdf62be837c95a7) (w 0x6c46e85291715 0x15f6569823910e6 0x1d140f281e919c5 0x14a4569c9cf038a))) (q (q (w 0x2e2e32f801b11ba 0x2824672c6c706a9 0x15f447286b11716 0x27cc0da876499cf) (w 0xc3412c83510dda 0x1af4673824118ee 0x216c46c852d0ebe 0x1ac432f88e10036)) (q (w 0x23945c58a091116 0x269429742598afa 0x1e3418681af18ee 0x1b5c376823906a2) (w 0x16144f6897b136e 0x2e2c4458a0904b2 0x14a442d88d90d62 0x238403a801b11ba)))))) (q (q (q (q (q (w 0x22842be88e50cbe 0x1854317425990e6 0x339c439452f8dfa 0x1bf635a81b48d7b) (w 0x1e3631a85d71309 0x33643d28b5500ea 0x6c46e8c611412 0x21cc12c88db0a52)) (q (w 0x239432f88e10d7a 0x16e43a242598afa 0x3184439457d8ac6 0x237429488db0b7a) (w 0x96419c88a10036 0x17a466b45b98b9e 0x16f443989cf038a 0x237412c85b911c2))) (q (q (w 0x2c7a00dc5290036 0x173c56988dd00ea 0x1ac403a89b684b3 0x96643982591116) (w 0x17452385990831 0x16e620f84370fc2 0x98a1fcc05d07f1 0x16e446243898712)) (q (w 0xafc3ad45b98852 0x1741a246bd86aa 0x1f8421488c5038a 0x282258fc873086e) (w 0x2cda35ec3550d7a 0x18b43808c3708ea 0xc3c16a852f033e 0xd54217843304fe)))) (q (q (q (w 0x22d466189b306a6 0x1bb400d885b11b2 0x1a2213fc7a50f06 0xb546618353061e) (w 0x176c217863505a2 0x14cc46e856d0bbe 0x216c46c827f11c6 0x1e943c186ed04b2)) (q (w 0x253403a863919b2 0x2b1c29b427f91be 0x1af415f8a0905ae 0x9fc4508b5518a2) (w 0x9fe66c86ed04b2 0x26cc1aa8b1f1411 0x14d466c86ed1986 0x1d413f82590b0a))) (q (q (w 0xafc3ad8a088a5f 0x1bb42978c510d7b 0x9fc2c2853919b2 0x1640ad425984b2) (w 0xc3437e866c82b7 0x1b6c1a889a504ff 0x1e32297c65d0dee 0x2b4c50489ed1292)) (q (w 0x1d443986b10b9e 0x10a44c246fd84b2 0x8d402e88c5129b 0x2f144c98557035e) (w 0x90c3f082390036 0x96443986b100ea 0x1bf43f0c8dd0ada 0x222c2dc89848dfb))))) (q (q (q (q (w 0x8f442d88d90a5e 0x96443986b10482 0x14be29988e30a9a 0x16e615f8ce31411) (w 0x96443982390a5e 0x237c03a86fd0fc2 0x964439823919ba 0x1ac43c6452f91be)) (q (w 0x27b44a4825910e6 0x21cc11c85b900ea 0x161437e853504b2 0x1ddc2c642598a5e) (w 0x16e633a82448a5f 0xe2237eccc314ad 0x17ec16a8321012a 0x2a5465e83530076))) (q (q (w 0xe265cf89b70dda 0x1bf23c6c0630689 0x238432f88e500ea 0x1bea37ec8a104b2) (w 0x96447080750f02 0x25ec1c48c368df7 0x1d400d885b11b2 0x1bf45aa82e911ca)) (q (w 0x197c37d8c6d11c6 0x125a1c4c25911c2 0x305a24bc1c5057e 0xac460b46fb80c6) (w 0xd4415f8a090dfb 0x8e403a897b0dda 0x239445083130712 0x96447086b10cbe)))) (q (q (q (w 0x1af41a846b190e6 0x2d5403a897b0dda 0x325446f46bd8d62 0x238435e83890472) (w 0x2a3c62e47e184b2 0x1d44bd87a50c7a 0x7b453f887290b7 0x2f143bb885b0b1a)) (q (w 0x6c35e83490fc2 0x8e432f88e500ea 0x23843588b550712 0x305441146bd84b2) (w 0x1374276844d11ae 0x6c61b8b0109ae 0x238c63686b100ea 0x238432f88e50d7a))) (q (q (w 0xd244c8401b84b2 0xe2435e8c6d0036 0x964470865f00ea 0x9660658b168037) (w 0x2c5a1c4c24d0b11 0x16260658b7b001a 0x33342de80cb16b1 0x2dea358c01b10e6)) (q (w 0x333418086bd80be 0x22842de86b110e6 0x316a3f0c01b0672 0xa84586485b9582) (w 0x216c6448c5b1117 0x333443986b10fc2 0xce445088db0b7a 0x414331401b8036)))))))) (q (q (q (q (q (q (q (w 0x16ce35585b28b7b 0x1aae287817116c9 0x289a358c2390ec1 0x90c51447e181e6) (w 0x183c3dd846a90b7 0x22862158c208f77 0x23765088a3513d1 0x1d9246fc0470469)) (q (w 0x7b411848e5835e 0x16f608085bc8463 0x25ea4f4c42f1941 0x137c4c14a098672) (w 0x1ad635a866c9453 0x198a547c33915b5 0x1bb41a74ac7816a 0x14b430b85fa95b7))) (q (q (w 0x23723aec75d033e 0x4244fc84dd0212 0x111422349f98672 0x111e01f807e888b) (w 0x16da58fc1e917c1 0x1dcc2c945b78efe 0x20ca3bfc52b173e 0xd25aac8310c26)) (q (w 0xb2440d4b8b92c6 0x31463d5826697c3 0x1e941a8863f0c65 0x43a630c6ed18bb) (w 0x8d2087c66b0d36 0xd7424f4c6d80c6 0x8d401a4c9586b2 0x328611c8047035e)))) (q (q (q (w 0x31460cb809118a1 0xd525bec06316f9 0x2e1c3834cbd847e 0x1ba41924b878176) (w 0x191a374c27b064b 0x170c2cf4cc389ba 0x335e160866c8b87 0x20aa66ec04d021d)) (q (w 0x7f464e4ce78ad2 0x7ee0fd85c2993b 0x14922e1cbed0a49 0x14842e184ed17ce) (w 0x1f7c21487ec8b87 0x10ac4634af595ea 0x148429284dd19d3 0x2d5e26e8b5699d7))) (q (q (w 0x7dc676c2470465 0xb2416b87fa99df 0x92c0db823499e3 0x94412981ac99e7) (w 0x33de52c890099eb 0x1f62526ca4d0069 0x165c6074cf98592 0x220428d887a8b2f)) (q (w 0x293a28dc87510e2 0x1f8a34fc4290d3e 0x2142607c7f109ba 0x139c3824c35986a) (w 0x95c2b744eb89d6 0x9d60df827499f7 0x33f62a1853f0c5d 0x2d9641c82c916c9))))) (q (q (q (q (w 0x235e46b80bb1119 0x1312128c251088d 0x2e7c6108a3507b2 0xc7412243d989b6) (w 0xa4614881ac888f 0x3a267fc1091109 0xb740114d01813e 0x2f634880bc8047)) (q (w 0xb7616d826b18f9 0x432348c25f0add 0x24c086c66b0d36 0x95c0538bd68d37) (w 0x5ec0c187d098fb 0x3416212851e9a07 0x156a683c2c90c69 0x14c0aa4d0986f2))) (q (q (w 0xcac19384c89a17 0x233c2d288d09a1b 0x344616488889a1f 0x2082270c2c909c1) (w 0x5ec3e54d1382f6 0x23ec45f898e8f97 0x1374476498f90ca 0x14ac3c84d159226)) (q (w 0x1144545479186f2 0x270626f89c09a2f 0x207268cc2130359 0x21424e0c8ab1382) (w 0x2d2a68dc8b1067e 0x6044074b4b8176 0x5c40c087f49a3b 0x348647e81ac9a3f)))) (q (q (q (w 0x6b2691c3791211 0x13745f34d258fce 0x1fd2693c5250a42 0x1f3a0bfc16f02fe) (w 0x5fe0bf87d302d6 0x12e2225c3cf0895 0x2c58b44b988f6 0x2bde57b82ba9a53)) (q (w 0x23c2695c0ef13e1 0x14846938c0f19d6 0x346e68d88f099d7 0x349e458810911e1) (w 0x12ea696c7c90959 0x2cd448a4d2f86d2 0x10fc6964d31922e 0xeac20d443f8716))) (q (q (w 0x34b600887448757 0x9d221fc54d087d 0xdc463a42758346 0x15862a3856098eb) (w 0x1de2699c38b0959 0x10cc25c47798ada 0x2cdc4c087a5085e 0x12e62b6897b130a)) (q (w 0x25ee62085350e05 0x24544878c8f0251 0x2d7439a88249883 0x2f9c2768bec96bb) (w 0x1f4421b882e991f 0x107c20d8af49a6b 0x34e6158815c9a6f 0x88269dc1c90dc5)))))) (q (q (q (q (q (w 0x8862e385c507e2 0x31ca2e3c0cb0e71 0x151c65f4739819e 0xbce19c82f298e7) (w 0xbe217ac33905e9 0xce417842f98672 0x2b362898acc85e3 0x58a514c5091451)) (q (w 0x9a45f241638682 0x32fe19d8cc497cb 0x1df25c9c50d1725 0x15042d9477d8a82) (w 0x2e1e1a08b868b67 0x16da28cc51913fd 0xce45e945b78a82 0x143e2878b1c93ff))) (q (q (w 0x9724dbc33b136d 0xce4534425d832e 0x17f628485fc94d3 0x2e32285c50b0b85) (w 0x5f45b245c38672 0x27e628489f8963b 0x33025b2c5330c11 0xce46124b8d8682)) (q (w 0x14362868d0497a7 0x3032519c3411465 0xcf435545138a26 0x14262848b568d57) (w 0x55a5abc17b16e9 0x10ac20441578a2e 0x2dd662089088a2f 0x11b4241836917f1)))) (q (q (q (w 0x45c5724bf994ea 0x33c69c4ae5819e 0x2ebe5d78848981b 0x207255ac0cb1569) (w 0x288a612c8a309c6 0x7143a24a23836e 0x32460008c909983 0x244a662c04f18b5)) (q (w 0x7846964d058a56 0x78662a8785087e 0xdba21fc0f905e5 0x5bc59042a5854a) (w 0x30360278c0c9643 0x2dc2696c1810ff9 0x7446614b7180b2 0x9bc3dd41d189ba))) (q (q (w 0x5ec0b888149987 0x34f60b8883e9a73 0x212269fc4f909a1 0x137c59b4d4182e2) (w 0xc3c33b4d438672 0x312e0c28c4a9a8b 0x351e0cb81990bfd 0x1f6a65ec2d51979)) (q (w 0x2aac20a4d498856 0x353610387669a97 0x1f8a6a7c2d50d89 0x6043e74ce999d2) (w 0x144c41f47cf8306 0x14ac6374d519096 0x35563dc84fe9aa7 0x345a6abc171108d))))) (q (q (q (q (w 0xc4c4fc4d1788b2 0x272c17949f993ce 0x356e13789ac9ab3 0x2a0a3c6c1c30f19) (w 0x357611a823703c6 0x11be220846f1615 0x9d22b0c5610f91 0x113454d4275963e)) (q (w 0x2d1e0538b468f93 0x2dc26afc1171731 0x256c48d4b718186 0x227c42d88ac92b7) (w 0xb2444b4d618fb6 0x35961f8859a9ac7 0x1d411c82330069 0x1ff40b9881c9acf))) (q (q (w 0x235428988f09ad3 0x1d458e4d6b9226 0x255e0078956963b 0x35b60b681650fa1) (w 0x212a6b7c2c906a1 0x35c6421883f14da 0x35ce03a81090985 0x726bac04b0fe1)) (q (w 0x255c4dc4d778626 0x1d40c185229af3 0xce46bb87f49af7 0xc4c58e4d7780ea) (w 0x35fe0c187e29afb 0x30c26c0c1830fd5 0x5c44214c318672 0x36160b8884a9b07)))) (q (q (q (w 0x1f6a6c3c1811019 0x362669681830e5e 0x1d419c8cfb1675 0xb2437b8c309677) (w 0x1d419c888d0cba 0x32fc057893a99f7 0xd9427f493b80ea 0x11345364cbf86c6)) (q (w 0x33c43c08c309b17 0x2ca23c0c0750672 0x10b43c04d8d825a 0x10b62818d8d14ee) (w 0x140c3c0c18514ed 0xba42168caa9b1b 0x1645d3442d80ea 0x5846c687cf174f))) (q (q (w 0x2e660b08b989b1b 0xba42168d8d1955 0x35ec3f8442d80ea 0x130c0798c2717ce) (w 0x2e7c4b08a3513b2 0xce426b8bdd089a 0x1d421688f10a06 0x14342d4845e885b)) (q (w 0x14cc1fa8d549af7 0x277c2484d5592ba 0x19e24efc0750856 0x2f0c59e4d8d8802) (w 0x35dc6be83bd0192 0x2f0e19c883f1096 0x2f0c6bbc1091675 0x35ec3244bc38626))))))) (q (q (q (w 0x28444ec810b0c36 0x25846b88b3b0a12 0x211419c85ef173e 0x12546bdc0751096) (w 0x135c5e18d3d0626 0x2f0e26b83131aee 0x4246b986e505e9 0x186c28683b88dcb)) (q (w 0x142459e89d90216 0x20d441f89611676 0xce418986e5108a 0x167c0f686e580ea) (w 0x120c27f83f507d2 0x135c5e18bdd089a 0x360c6594bc3885a 0xce426b8bc31aef))) (q (w 0x25bc6b54bc3885a 0x28d46c68d1a9ad7 0x19745cf8c210822 0x214447882e90672) (w 0x235426b817100ea 0x10b65e1842d10a2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(12,12215115830),(13,1753174),(14,423388946668945433),(17,65288746528717261354746001),(19,7711639835105849180297),(26,11677712446),(27,13872987471407019917366),(28,15089733922307694649371),(29,1441220604396478496),(30,4611951757196500664346),(39,118209916428351),(53,1540294300586926102),(54,986403780672577695),(58,95),(65,4612203966473422962720),(68,102816485294234),(75,703177750965524787600633831443),(77,1666400589322141778),(82,9297978718313735700512),(94,14462634693044667080722),(106,7711018263581756178454),(107,1139531114798727325),(111,4243161012350191116314),(114,11812593815),(119,133605831155925),(122,15089733908563597959195),(123,990912328102273181),(134,163425615864568328805763137546),(135,222849156487367541195838472202),(148,13651113095330943262770),(149,96768768655505),(151,3468402267056396288026),(162,8412683683694915084441),(168,138553096110173),(169,15503999119),(171,465561775529117575924014466722377843097634),(173,788217906391629969),(177,86441664338046867269173273),(186,1693422187086413880),(188,1085463728873414798),(190,10603716638),(191,86871620321313),(205,1080949679992578107),(206,1085496717980950733),(207,14905419600110310195234),(217,161631833489447),(218,161635054714919),(224,1094501713648107550),(231,1540294300586926150),(232,4612208487667316785184),(237,1058449279075868826),(240,1080990919330291919),(249,1342104577746755594),(250,1342130966025822218),(253,1058458625931436205),(258,127008023134391),(268,1080994218401956011),(271,66498447071048940483936400),(272,76171182140358783877128334),(277,1053969871388991654),(280,792729752825872427),(290,15053106169082238533698),(296,72845455256526777952116878),(300,1094477526070509727),(302,247607957310063223078939590666),(305,11289668611578937106450),(306,11289920813158069854226),(307,11289920815357093109778),(314,8929264587446643253417),(319,252569993410476455371309637666),(323,8966176092744169758924),(324,126034796609696959604080660),(326,139100435644470),(328,1103507265045233832),(336,12416393279),(338,69823878770938177635631308),(344,12349530255),(358,8966144560948835467414),(359,1085496714558021774),(361,119861331779735),(364,4243165518152533065754),(366,1094492919233421465),(367,562999986703564826),(369,968376735967207581),(370,3449203),(375,7505387856700126030729720984199195),(376,1414163272303001642),(377,1414163272303001626),(378,1414163272302936090),(379,32039412254177977467813903),(380,1414162721943142426),(394,1026938926231920711),(398,15089999657227509891106),(402,2515266397298923014271456770277404),(408,508958439100579872),(410,7600878270131204579382),(415,10551947470165694996494),(417,8670992145571644792974),(418,1053944579131490446),(419,100949254004974105169363023),(421,4612208487667383894048),(422,133605830336563),(432,14794739153262386675778),(441,1085463728604979342),(445,30226318708691662164000839),(446,1085494518957334697),(448,8523422699330979070151),(452,1085468127255675049),(460,12214255646),(464,846853145309238580850876645446),(465,1094495120404390089),(467,1094502817254269129),(469,8855486607906504507534),(470,7711671379547378729110),(474,65289669010057027776749704),(476,247615514018881117783834509330),(477,132503365976118),(481,13355924648406880313355),(482,12175328513094859710474),(483,62871706699349633019265160),(492,3468397755758845100058),(498,120406858768467),(508,8670956117324985655441),(509,1058439931279917086),(515,3210102807980673679430),(520,3547423),(521,101167351095319),(523,968388282987135121),(529,51680737886233),(531,891813343278653576),(534,623995230197816031331596484667),(541,7626473246915828823034744382521410),(543,11584825526706189361181),(544,118211795869846),(546,1085492868750647441),(547,309515236398254127625273671714),(549,8670987648569691291822),(551,3468402267056396386336),(555,8670987648019868377263),(558,12470404365078758055954),(559,282280555275775397087943393298),(560,1049465171444301974),(567,1089990971021189270),(572,96218677297303),(582,977391082450165909),(584,86441110967250403264249873),(585,1616854393935183942),(587,1040432130981044275),(603,14564376728),(604,2515301075337719083076238726119456),(612,810742502202261534),(624,819754099772031033),(629,15052993575241854238749),(631,2515266406971510306941989988876316),(641,138553297944732),(642,1040432681274695830),(644,563013731203137596),(645,106394770212927811797835808),(646,193520221151305),(647,27808245609429035710103574),(648,8634058125027579388063),(649,12765628834750780792858),(650,10551929453568162258958),(651,12322848423038628798478),(652,3210048751038095417370),(653,103372086837130244748853335),(659,3506207),(662,194620672491619),(663,1914089222441812010),(664,1135040711928275127),(666,15705358563),(667,16242229475),(668,16242262243),(679,127008090284182),(680,1040455771086053551),(686,792729752825061391),(687,133056142303399),(688,1080990919330308294),(695,423371354281492506),(700,8523373161384681029832),(702,8855477611151066710158),(704,128108541313192),(705,131957033337000),(707,1657393389933232205),(708,1094477526070452378),(715,130305953980587),(726,14942425704639981224002),(727,500916249433730844048614312445708524388418),(728,7674741838959682371724),(729,277331515939561726010775109666),(730,1630361895557636173),(731,307042983687456028022492430370),(732,309515236398254127623461552138),(733,1085496717980852429),(734,14351864159359312584731),(735,1135022565288525917),(736,1139539913509134509),(737,777500098112323837167787278395),(738,1135039063399416012),(739,100616052662417),(740,1080994218401956012),(741,1135037413930401964),(742,9298240006267967250602),(752,2711851),(753,133605361385687),(760,508963387439628313),(761,70730204169238078947467406),(764,13651113095330339184727),(766,4243165518152532754454),(769,134706416484532),(784,13724936101522781667380),(787,10604380193),(788,936862533759131790),(789,1135040711928217778),(795,522474737688510496),(797,127008761307319),(801,134706416484531),(810,1139532214310420634),(811,76473524203656097062863002),(813,101167352135855),(814,28991799358),(817,1751936541212688394),(818,8523422700980246069390),(819,1769950939722170378),(820,114363102445735),(821,1787965338231652362),(822,14315123789751604543522),(823,2312442300355490579888528234397714),(824,1823994135250616330),(825,109412145684622),(826,1842008533760098314),(827,15089887040847405711394),(828,12765561280205473407007),(829,34155991687202664580775968),(830,3514655),(831,3547451),(832,309517654286876930768894509116),(833,8486321992267675230262),(835,23576488605835282576695306),(836,2515288693821595256373964144181282),(837,972895727750733974),(840,4243174508307478405146),(842,3449113),(843,3514649),(844,3547417),(845,205517995937372218446829543434),(846,3547421),(847,4169432585602442068000),(850,932341891634380959),(851,1058448728514674830),(852,14499591230488700059682),(853,4026990623),(854,14794739135668052885538),(855,14499591248083033849922),(856,1441249195926708280),(857,12215107647),(858,10884029392041627942946),(860,12322848430735546228806),(862,100617059295386),(865,3350827),(866,277328793864097631546246447120),(867,2629694),(868,3186995),(871,3350835),(872,3187015),(873,2892087),(875,3449143),(877,3547447),(878,3383611),(879,232749654376493142173167067150),(880,1089990971020722319),(881,101167352037535),(882,4929135612740723464869919291039786),(883,121510465020114),(884,2515266397298923009767857142906908),(885,16443400371),(889,1040450824424702118),(891,3547457),(892,3219787),(893,113811735838895),(894,101167352119471),(895,3285329),(896,14942313105852063088706),(897,9298253512116429856951),(898,15052993570294320398402),(899,10551929453568162258970),(901,108205613165563492789141574),(902,355818457503318033),(903,1135020363647705166),(904,47833453879327),(905,120410617364555),(906,1540278906819895327),(907,7896044177063005339680),(908,111225787617547597250273360),(911,1040450275608510671),(912,3514703),(914,127007553347729),(915,3187027),(916,133055538471123),(918,3514715),(919,10671562897),(920,1288059732078305294),(922,10551947470165694996502),(924,968374537145278527),(925,12282306713),(928,133602676686911),(930,1080990919329906854),(931,1693480466773229624),(932,11806195462790361382941),(937,1558314196654440474),(938,259998541189180248672323338274),(940,1053945129088696474),(941,133603213639863),(942,67133518563449852033142546417290903586),(944,1441220604195176496),(946,170427993702438),(947,282280554095039643588122443794),(948,2941275),(949,118211460325521),(951,1135041810500346034),(952,8412701699742960402574),(953,3416427),(954,1040432681274720431),(955,3481963),(956,508963389050437688),(957,6979829816),(958,277331515939597768003812868140),(959,34760565381074806249078826),(960,96217939026073),(962,1040455773166624934),(963,4612172441825786986525),(964,1040428282691272873),(965,232749654376493142173167042574),(966,1053956124741918895),(967,3383667),(968,284758551601733291994249576486),(969,8634058125027915120782),(973,986391685037965469),(975,1094498968359354550),(976,8707921672962785788108),(977,114363102445727),(979,391857152744226838),(980,360331405865566240),(981,1382641371768307722),(985,120410483581133),(986,1085497266527871025),(988,133605831188693),(989,1094498968896454834),(990,68725584150560),(991,4612208470622805950493),(992,247615514129579597174357114890),(993,2951758292564691861526),(994,232760535631337505000222089233),(995,414381199000338458),(996,1666447868993364018),(997,423372453793103901),(998,138554908508349),(999,10201727009),(1008,932341340804661275),(1012,69823878640316744065187990),(1051,118209782366383),(1069,1657386792259280913),(1093,12416557119),(1104,3468402260457984098321),(1131,8043744286519219970071),(1134,8458366497383650343857979038072858),(1135,96768768655375),(1138,170435509936178),(1147,1058448729051619470),(1165,1094495120471548102),(1166,96768768483367),(1167,125359158403281),(1168,824246703410585742),(1169,1094495670428688586),(1170,1504246261309063238),(1171,1504264403250921542),(1172,196819561537571),(1173,522479686094815280),(1174,113813011112078),(1175,127008090284185),(1176,2892063),(1177,127558852665527),(1178,3383655),(1179,3383583),(1180,2629919),(1181,18740564061031171126149145),(1182,423372453860212768),(1183,131957033476273),(1184,1058459725644046478),(1185,8412692696942356586638),(1186,1292567181674283040),(1187,102816283074587),(1188,3449209),(1189,67962582269071984779177599206112215050),(1190,508958440241479712),(1191,103366643761179),(1192,134706416238771),(1193,1094478076094898346),(1194,1094503917638443206),(1195,14497276047),(1196,118761685909711),(1197,601708682971479263127449272524),(1198,73450951463264434129682638),(1199,1026940026482163865),(1200,28723363902),(1201,12215238719),(1202,309520375071023889232731373602),(1203,53199082463666751791022216),(1204,468426044467511328),(1205,114363102445713),(1206,522469239190650912),(1207,23287545918),(1208,23622975519),(1209,62128581632062),(1210,206715971575911),(1211,28413114347620815381717014),(1212,3468267126628559273998),(1213,623995230529722300724615241901),(1214,1896072624640639014),(1215,3088695),(1216,522479686094929982),(1217,104575551798932480008347677),(1218,51682415722528),(1219,14020088509751536091181),(1220,8375664079363223412878),(1221,1878064824006098994),(1222,1058459724436398255),(1223,594245071879327059109264850984),(1224,63777983152184),(1225,3481959),(1226,113813011087511),(1227,1026940026280878283),(1228,1094498968963571890),(1229,8412692695292820635790),(1230,1026937277300465809),(1231,101167352111254),(1232,3039553),(1233,101167352111257),(1234,11437499272096421175334),(1235,12483739711),(1236,1094498968963571893),(1237,1504264403250921486),(1238,1040440377856114857),(1239,8966135553749580988598),(1240,12483674175),(1241,226505704210464),(1242,127558852591791),(1243,51680737886240),(1244,968374535870169230),(1245,1044962121573064870),(1246,127005942538390),(1247,131957033337017),(1248,856725236208822013031818412063),(1249,128107534688406),(1250,133055739773139),(1251,127005875388566),(1252,123616539322239865447612450),(1253,2629947),(1254,132505044328590),(1255,1044962122311065775),(1256,118211594469399),(1257,1139513522008596634),(1258,55314591967526261657600136),(1259,127007553347743),(1260,3514721),(1261,2892097),(1262,3481935),(1263,27808208715940888291000337),(1264,37783211921947516931080224),(1265,3383643),(1266,6899906536318566621334),(1267,3416379),(1268,2292159898610926742703633380810786),(1269,56524034363536096271450254),(1270,28186492990),(1271,1139531116141191322),(1272,1135040711928479954),(1273,3383607),(1274,522451645662429216),(1275,2629943),(1276,15385679000908801204255),(1277,3449175),(1278,2810143),(1279,423370803921633306),(1280,3383639),(1281,2547999),(1282,1089973926376063130),(1283,96768768688143),(1284,27716730939),(1285,1040432131183337622),(1286,1139536064883155144),(1287,2892119),(1288,3416445),(1289,963869287847886934),(1290,14315123807345938333762),(1291,1135006073687965820),(1292,133606032556210),(1293,16309330098),(1294,1053968764226060393),(1295,986391133402873998),(1296,13825851550),(1297,8670811988390934077609),(1298,1062978718233223343),(1299,932341340804694166),(1300,1558295504352665629),(1301,1094504467595583658),(1302,4243215057748434214974),(1303,3383631),(1304,2892111),(1305,11437373169657520209951),(1306,3416411),(1307,8855274911783164182555),(1308,1094503917571162290),(1309,118208171557006),(1310,1085494517078286505),(1311,2435231450700189941770),(1312,118761685827751),(1313,1585335794619645981),(1314,1044962120432017583),(1315,1040432130981970062),(1316,138548934582331),(1317,138550143320125),(1318,11678236766),(1319,1585329197416046624),(1320,8633787858466026315806),(1321,8929278060856559296542),(1322,563001634427650090),(1323,563001634427633696),(1324,16309330130),(1325,1540278906819895321),(1326,8855414550312466382990),(1327,3481969),(1328,1026938926433222798),(1329,4169428083100782632977),(1330,131955691233424),(1331,3383659),(1332,423371354281426970),(1333,127007553347726),(1334,3948017612972844769342),(1335,716158662750707862),(1336,968361341596418201),(1337,12416630957),(1338,1053962723422486682),(1339,96218006151321),(1340,12214329398),(1341,3039543),(1342,118211393175694),(1343,11812593834),(1344,102816149790893),(1345,8412557569709665771688),(1346,102816753819802),(1347,100617260753049),(1348,18740564079058765050282010),(1349,247613398103517356855681761290),(1350,247607957051759260403119570954),(1351,11585073225236054728730),(1352,206715904237624),(1353,102816283836477),(1354,3416435),(1355,1134993975368638494),(1356,114363102060686),(1357,1666400589322010674),(1358,6899915550115763650712),(1359,96768768655519),(1360,1085463729074913439),(1361,96217939001494),(1362,8006720181342452236430),(1363,990912328639144095),(1364,819754099772031039),(1365,1085492868750647503),(1366,522469239995957280),(1367,1094503917571063974),(1368,1094503917638443174),(1369,206715971100697),(1370,113811735707807),(1371,1058466322848465038),(1372,102816753819818),(1373,23690281016),(1374,206715770167352),(1375,1139543212648317098),(1376,101716571013289),(1377,14430126223),(1378,96218408665131),(1379,117570471175457090184601610),(1380,1058448728581857422),(1381,127008760971335),(1382,12322906976431257542726),(1383,13651108582383788974135),(1384,9335079442422691348680),(1385,1080990919330029743),(1386,76473487157030168680571050),(1387,842269349196808334),(1388,96218677321870),(1389,1855517135364096048),(1390,121510666354899),(1391,837765749569536142),(1392,7637677213477405655183),(1393,1139539913509036205),(1394,73147945028910507017625755),(1395,118761685852310),(1396,6899906538516851638414),(1397,14020088508102268911676),(1398,986391685037899935),(1399,1089973376687399062),(1400,1094495120404332698),(1401,3449191),(1402,131955220938833),(1403,968389380955103382),(1404,14430126247),(1405,1026942225639637192),(1406,100066027626524),(1407,936862535503962271),(1408,4612203984067756539964),(1409,118761685573782),(1410,118211594494102),(1411,120410617782426),(1412,1080963428250878096),(1413,118211594543254),(1414,12416557208),(1415,13356171447),(1416,1914089222441615402),(1417,12215115839),(1418,127248408100490533333819430),(1419,1094477526070509718),(1420,995415378108162204),(1421,1094477526070542490),(1422,819741997626818590),(1423,1040455771153162409),(1424,1585329197549871121),(1425,118761685901462),(1426,1094495120471548054),(1427,1026938926232289433),(1428,118209245339802),(1429,13873572903074627633224),(1430,1058466322915647686),(1431,86441406115155582617075737),(1432,1094498968359362743),(1433,2842911),(1434,563013181648650296),(1435,51683221028896),(1436,6973711533054328791094),(1437,73446855641988347275468826),(1438,562999986703908926),(1439,127007620407462),(1440,8634067138824709456076),(1441,120960976576539),(1442,11806479191216153165853),(1443,127008023134231),(1444,986391685037965471),(1445,93698355346359405259448351),(1446,1139544311555645621),(1447,13356005721448725102666),(1448,3468267126628559306774),(1449,1058448728514551950),(1450,1135040157474267164),(1451,563001634629025821),(1452,100617260753046),(1453,1950092727538876448),(1454,708167594684214036332414230550),(1455,4169428083102393499680),(1456,68916704768358342830153928),(1457,1040449725517127830),(1458,1099011915513651410),(1459,113810192195738),(1460,190771576406048),(1461,623994928667413969166757707983),(1462,1135036313881764015),(1463,1491007),(1464,968370137823649937),(1465,13893189713),(1466,916151800327122249307646722098),(1467,1058448728716075162),(1468,1099011914909311159),(1469,100615985512590),(1470,127007485984943),(1471,932347937874485393),(1472,986376289995956366),(1473,1044962121573015718),(1474,76171182131347190535807180),(1475,26296202859679909463449626),(1476,2515308503280075497729613917339700),(1477,12215238750),(1478,11437373169657520111647),(1479,1657386792527921231),(1480,15571149026),(1481,193519348686880),(1482,13208386729564038815782),(1483,96768768680081),(1484,10671570977),(1485,8670996655768945770638),(1486,228704727564320),(1487,27918057534),(1488,563001634628829213),(1489,2271889873848535090615370251567138),(1490,56523923687580201645121566),(1491,968370137890807953),(1492,100616052662414),(1493,118209849516198),(1494,1612350795918622790),(1495,8486430102296889712670),(1496,4612208495364099768382),(1497,824256049930616982),(1498,1855551773738893372),(1499,102815075917981),(1500,1085496717980590253),(1501,120410079993883),(1502,1040418382992457758),(1503,87971601793169),(1504,51683221028895),(1506,28454928446),(1507,109413689344166),(1508,103366642786331),(1509,51683221028889),(1510,87421510402081),(1511,3039579),(1512,3514711),(1513,11437499272096421175318),(1514,118211594076303),(1515,3468267139824309649430),(1516,3468379733113528795161),(1517,13960339658),(1518,14497276114),(1519,129206576603341),(1520,100066027577372),(1521,8412710711340798935190),(1522,8966135536155247419546),(1523,1135020365459718225),(1524,127008761307311),(1525,98967724851368),(1526,927827294809628700),(1527,1053944579802652841),(1528,96768767614991),(1529,104576031423286146071412815),(1530,8523364137141049614495),(1531,1657386792527913008),(1532,8929278094399113904282),(1533,972895731106177177),(1534,1139536064882999453),(1535,175926021685273),(1536,1094477526137757862),(1537,1139544311555612853),(1538,8929206035155875692742),(1539,8377170021389043361204896317169738),(1540,6174466073),(1541,9334903784443359903912),(1542,968374535937318975),(1543,1135026962529230864),(1544,1026942225773822109),(1545,1094504467595583690),(1546,990912328639144093),(1547,100617126535310),(1548,262473513392650549699564290058),(1549,1139544311555875029),(1550,127008090284191),(1551,118761685852319),(1552,423388947876921376),(1553,4169387549606168477728),(1554,8043618171438351753274),(1555,87421711761553),(1556,1089973376687325334),(1557,1089998115900416159),(1558,127008090284215),(1559,131957033476264),(1560,1441220604195176480),(1561,1441220604195110944),(1562,1135026963468754974),(1563,4280162592940142247998),(1564,8375664084311025746090),(1565,3357640722424327807002),(1566,87971601760283),(1567,133606435258599),(1568,916151800327122249299727802418),(1569,1135033558256984169),(1570,127005942538393),(1571,936862535235526801),(1572,1094478076094898330),(1573,824246153520562329),(1574,53199119357155448965939336),(1575,9003105606939157643476),(1576,34456821090472030252523530),(1577,932332544577454225),(1578,1044962122311327951),(1579,1058466323519676623),(1580,8929215044004330725581),(1581,101167352111263),(1582,124531165899515063980982304),(1583,114363102257303),(1584,15200680117821543743520),(1585,8412701696994047139994),(1586,846849518089057877544720253000),(1587,9335115471769533120691),(1588,828762948696924319),(1589,129207314809039),(1590,113811266068646),(1591,13355924648408021327914),(1592,1711436585595797564),(1593,1094502817254269082),(1594,118207566995527),(1595,15089945614031377539106),(1596,1612345298024587305),(1597,129205167063215),(1598,6604614473612960137271),(1599,113810125045910),(1600,138554707320949),(1601,1026942225639629000),(1602,9298248983227028275317),(1603,124806650757288),(1604,8412557571359201657000),(1605,14564376781),(1606,86441553801713007995387935),(1607,9298086840444423741521),(1608,163425616602537183590800834570),(1609,1693417239149862968),(1610,1540282755446235158),(1611,133056142106791),(1612,1099011914909573335),(1613,68915671624569631903293594),(1614,1058448728514674833),(1615,8412557571909225906343),(1616,423372453121941519),(1617,127558852329615),(1618,113811198918822),(1619,1139513522210095258),(1620,810742502202212376),(1621,12483674206),(1622,981870484633411611),(1623,8486484121854260568154),(1624,96768767647783),(1625,6174523424),(1626,711654509138894875),(1627,6862891406993494630427),(1628,126034464712438064106168349),(1629,1035926881885814886),(1630,1441185968370745361),(1631,138553297944777),(1632,8855477611151603654824),(1633,8966135553199758074039),(1634,968374536943951935),(1635,6863017558368784269427),(1636,8412557571909225906326),(1637,94911671576630870917136428),(1638,1294399),(1639,1035914785915191329),(1640,1099011913835569335),(1641,1085463728873529489),(1642,96768768680078),(1643,117269494108169190139822114),(1644,3383358),(1645,161635054788647),(1646,14955417426364607916704153666395979791),(1647,206715971313737),(1648,824254949747793983),(1649,1040432681274704047),(1650,34088618950688),(1651,8338820125312871612444),(1652,981897978128842833),(1653,106394770266998495117033504),(1654,788225053955334286),(1655,842269349196734606),(1656,12215058489),(1657,824254950418817166),(1658,1085492866602901649),(1659,15369650290),(1660,100065222270992),(1661,8043600139995062951968),(1662,3080293),(1663,6863008500583537827867),(1664,55617266144289887205113992),(1665,10470162465),(1666,9298212923639857995875),(1667,25233784887),(1668,13208332681419566997542),(1669,720663361889681553),(1670,6973711525362110013470),(1671,8855491110951476633678),(1672,113261912113209),(1673,113260167282721),(1674,1135035763588415581),(1675,2332724718724998253256492586385418),(1676,1026919682966642856),(1677,708177872841491411418101317646),(1678,131951596797985),(1679,10604445729),(1680,1080962878159519856),(1681,8855473044873370263623),(1682,810742502202146832),(1683,9298140900131283918875),(1684,1094477526070509711),(1685,1135040711928520914),(1686,102264782405665),(1687,119310770569368),(1688,76171255940778802958286904),(1689,1040450275608486038),(1690,1080949682140225564),(1691,1080972771884908625),(1692,10604478497),(1693,127005942538399),(1694,113260301500449),(1695,1139531116342124698),(1696,126454441230369),(1697,423388396711575581),(1698,123616354679162591376637986),(1699,203417369329699),(1700,837748700964577338),(1701,8892357580805170086086),(1702,2312442299146564760276648040136722),(1703,277328794048578585831271579664),(1704,856725236946700783730016108570),(1705,109412029908202684592807978),(1706,76171292811814381706494158),(1707,15369224225),(1708,1445688469694595098),(1709,8966158060200966676649),(1710,68915671633582329186009230),(1711,120409073909919),(1712,111230030769545052141977658),(1713,131953610063929),(1714,1058470171273437386),(1715,93468018327601),(1716,837755302798901281),(1717,5111746641952664290857055485935642),(1718,85771570913311),(1719,1441185969646002208),(1720,579421832443497143635309740062),(1721,12765561280206010277919),(1722,9297807599670978142223),(1723,981871586360115262),(1724,972895729294237850),(1725,22199165600911770934006054995143196894904105525278),(1726,6715326480294837747742),(1727,119856431841313),(1728,128652524994593),(1729,119857371365409),(1730,128653464518689),(1731,128653061865505),(1732,102265252167713),(1733,7785007934849201856574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457767 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa925e1c3131675 0x4245e142a594b2 0xbcc1a686469b1b 0x1a2e096868a869b) (w 0xaaa6c7cd731ae1 0x20fa6c8c2cb0362 0x1a2c6bc4d8d9b1a 0x1d4603468b819e)) (q (w 0x35e61898d7a980f 0x30c0ac80f31785 0x34f46594d7b830a 0xaf26c9c3391af6) (w 0x2b0c0a9800d0c0e 0x2f0c0848d789b2b 0x364c24a8d7b1af3 0x12ec6aa850309ae))) (q (q (w 0x35562168cbf0912 0x36540298d7f19f5 0x35dc0c280c302ba 0xce426b84bb1aaa) (w 0x10b42448cbf0a06 0x2f0c0c28c3c99f7 0x30f64638d8d1787 0x342a5e1cbc31af1)) (q (w 0x360c6bf834d01e6 0x2cdc4f38a1102c2 0x30f45e18313173e 0x125429a89f105a6) (w 0xb4e03a84bb0672 0xba40c28a771955 0x27e45ce434d80ea 0x135c1a6883f1a7a)))) (q (q (q (w 0xaf4539434d80ea 0xc00681ff01d2 0x4c45ea860700be 0x166c2cf815902ba) (w 0xba4098c0c3030a 0x1b920ffc4890976 0x150c30d850d08be 0x2cec28489d90216)) (q (w 0x1d419c85ef12c2 0x167c0f684950626 0xf5c26b834d03fe 0x122425d83e907ea) (w 0x4c46c18b368217 0x135c25d82d30216 0x32fc28182e90672 0x122427f83e907ea))) (q (q (w 0x42e03a8cfb085a 0x5720ffcbf31095 0xb4e06789b9025a 0xd36463842911dd) (w 0xf5e03a82e91955 0x30c0ac80f31ad5 0x19e222fc075030a 0x143603a817116d2)) (q (w 0x1434428833908bd 0x23c446a8913077a 0x5c4098885088bf 0x135c25d845f166e) (w 0x320c28182e90672 0x13fc1fa8905197e 0x1d4085842d0912 0x29b44c1882c8217))))) (q (q (q (q (w 0x1e7a098c0750672 0x4c2216c4ab019e 0x1d419c8b9f146a 0x117e2b6885a8263) (w 0x212c25580a716b9 0x32d40988513089a 0x258433e8b9f146a 0x2c9a286c0750672)) (q (w 0x2f2c400459f870e 0x216e26b8cb28dcb 0x27e603a8bcb1009 0x27e442d8a6d1b0d) (w 0xe1c5fe4a7389ae 0x2cee26b8a6d11f2 0x350a5b4c65f0215 0x1d4463882102f6))) (q (q (w 0x1d419c8b36973b 0x2f2e61188ee9787 0x3fc1b88927105d 0x1c8422685130952) (w 0x2e7c4b08131146a 0x12a603a83bd0672 0x12a42268bfb1b0d 0x5ec41241318262)) (q (w 0x2e745e181310953 0x231c51488208263 0x2da426b8130973b 0xe140a286e48263) (w 0x13f426b88cb17fa 0x5146c34bd580ea 0x243c5fe8a4f070a 0x258453689d911f2)))) (q (q (q (w 0x113403a84fd09ae 0x2f5427e84fb054a 0x5144fc4bd58672 0x2f544748bfd070a) (w 0x13f45b4833909ae 0x14821c2c10b0262 0xe1c0a2452180ea 0x14840c08801028b)) (q (w 0x232c5fe896113b2 0x1d427e833909ae 0x30c59d84ac97ab 0x42c19c8bd514e6) (w 0x14d4216844d0262 0x2ff21c2c2e9070a 0xe1447489f9028a 0xce426b813109fa))) (q (q (w 0x34e428641318216 0x208469e8d42828b 0x231a0a2c14500ea 0x2da469c81451796) (w 0x1d4098833909ae 0x12ac064879e828b 0xce46c740c9889a 0x1d46b981fe870b)) (q (w 0x10b626b8bc283ff 0xa94226896f03fd 0x13ec27e833909ae 0x32468f41ff80ea) (w 0xce45cf8a35070a 0x7fc29a807505d2 0x42c26b842d1a7a 0x308a064c1450262)))))) (q (q (q (q (q (w 0x32446388ef1b06 0xce426b813116d2 0x291465540c980ea 0x516328895c8263) (w 0x14cc1fa8c1b0a01 0xd8c58c41ff92ba 0x152c138860a854b 0x1a2c5fe81ab0a8a)) (q (w 0x20fc214884c870b 0x1a2e168866c8a1b 0x20ba4b7c0d115cd 0x1cb44c18b9d12e6) (w 0x12a403a833912c2 0x135c32f8bdd089a 0x355a4c1c10b085a 0x307c1c2cbfd070a))) (q (q (w 0x42c216898305d2 0x14a418a8bac95cf 0x19444f687a115e6 0x347c6a08171109a) (w 0xd9c27e833915ce 0x197c1748385028a 0x42c064842d1306 0x302440040c980ea)) (q (w 0x362c47c43159112 0x20ba1c2c8cb14b2 0x344c4b9842d82f6 0x135c19c8075166e) (w 0x25cc37247a196d2 0x1b9603a8b371a3a 0x257c465897311f9 0x32419c84d70dca)))) (q (q (q (w 0x42c3d084fd16d2 0x42e67883548193 0x29b2372c0751715 0x9bc3b747a19362) (w 0x32e45cf476f96f2 0x29665818b169307 0x12ea573c0751955 0x3074581ccbf0912)) (q (w 0x2a0a58cc503030a 0x10ac3e24a8384da 0x24be497818e8f8b 0x93c59dc0e50a9d) (w 0x2c645268b19125e 0x1acc59b492f80ea 0x2c640b084d70a0a 0x24bc58180e701ba))) (q (q (w 0x1d458c8a4d00ea 0x144c014869a81bb 0x28bc4f184090982 0xef421585230e96) (w 0x2e9c3ed40e780ea 0x215c090814301ce 0x1d43e2469b913a 0x1a6c66687bc8f8b)) (q (w 0x1a6e45588b109ae 0x60c41d8b710fb5 0x227c34d8d2d02e2 0x1a6e064850301ba) (w 0xc12497c6b31965 0x24ba541c3071506 0x37434d8bb709ae 0x9bc41b492f8a06))))) (q (q (q (q (w 0x4aa497c69b125e 0x2c661278b03838e 0x1a6c5db892f0c4e 0x1f8a34dc50301ba) (w 0x1d446384d71142 0x2edc6c18ccd1632 0x140c064869b1146 0x2edc526469b81ba)) (q (w 0x3742818ae700ea 0x34458b40dd8d36 0xef4227469b8392 0x1d426b889f1156) (w 0x17c1268cd49143 0x4445db81351506 0x1d46668b36826b 0x13fc1b588a1026a))) (q (q (w 0x27c422680c90a06 0x135c06e85350f72 0x5c46c4883a9143 0x29360b88d70925f) (w 0x24bc09a85310d66 0x135c27f836b1142 0x27c422685030192 0x228606e85350f72)) (q (w 0x1e8644f87a11155 0x14d43b789631965 0x29c45398314966f 0x2cdc526844d09ae) (w 0x2e7c51a84c301e6 0x22843d0876f12c6 0x32426b89f1089a 0x37429a87b90a06)))) (q (q (q (w 0x15403f431580ea 0x10ac3f1818b049e 0xfbc1fb8d831842 0x4d466684ff13f2) (w 0x21d403a88e909ae 0x29c209ac8a30f72 0x4d446343ef8222 0x32406e8535062a)) (q (w 0x26d206ec6610a06 0x343c2c641358722 0xd218ac8d5119e 0x5bc3e243f780ea) (w 0xb4e02f82d28f43 0x32426b8d891965 0x1f145e0883a8f8b 0x1d406484d7134e))) (q (q (w 0x20ec0b88cb28f8b 0x135c3e282d3199a 0x1d465580c90a06 0x140e11c8a7e85a7) (w 0x22861fa83e91449 0x13fc373c4830dcd 0x27e616980dd1142 0x2e2a539c2c91629)) (q (w 0x321a4fcc07513f2 0x2c5c25d81bd05ba 0xfa40fd80d114b2 0x32fc37384ff0ede) (w 0x123c66840dd81ba 0x3744fc41fb8906 0x228401a40dd85a6 0xb760bd8cb285a7))))))) (q (q (q (q (q (q (w 0x1402247c56d12d1 0x51406e44ff8dce 0x1dbe1428324828b 0x3721c2c38511d1) (w 0x31f40ac49698cbe 0x28d428980f30cae 0x135c536844d173e 0x5ec416465780ea)) (q (w 0x10a40bd8c2093f3 0x2cde0618c74962b 0x32ca32bc2c90cad 0x195c4fc4b699a26) (w 0x32cc2548d3902c2 0x135c3e28b6901ba 0x206c58a88968caf 0x135c4b48b690cae))) (q (q (w 0x2cdc25d465780ea 0x278c6038acd0982 0x10a4527874b145e 0x195a4b4c075077a) (w 0x5dc3e9465796de 0x140c1aa4177902a 0x1b9c16985008a07 0xb4e03a86570f8a)) (q (w 0xb4c4b188a109fd 0x20e2169c7c50cae 0x1ec12a44ff82e2 0x8dc109812d0266) (w 0xecc4ab8b3b1506 0x4d459f83af0afe 0xe145fe8035038e 0x19444ae832f09ae)))) (q (q (q (w 0x1f1403a80dd0cbe 0x289401a412d85a6 0x1134526403587a2 0xd426b85350c12) (w 0x216c0b08bb7025a 0x1f1427e86510c9a 0xd603a80dd05a6 0x13f432883d11449)) (q (w 0x258c17186b2825b 0xd63e282d3006a 0x166a097c075025d 0x306c28083e907ea) (w 0x33344c1883a8267 0x1d440e889f1156 0x1d2c2448c068427 0x197c4568a4f12d2))) (q (q (w 0x2074152817b0426 0x227c1de80dd09ae 0x84e06488ab1146 0xb5c5af81311151) (w 0x12cc1d783a50ffa 0x24bc456842912de 0x227c1098bfd0cbe 0xd406e80c9114e)) (q (w 0x1a6c29a413180ea 0x374098864d16f2 0x24746554131806a 0x297c11c85571ac2) (w 0x1d2c3a8869f126a 0x5ec4548a4f0ada 0x4cc0ff88ad0a52 0x37426b881d0cbe))))) (q (q (q (q (w 0x1d4064889f0262 0x22b416b848e8267 0x167c32f87fd1a5a 0x13f45fe81451152) (w 0x4c406e84d70266 0x32603a80c9114e 0xae40068aa50975 0x9bc0678b1714b2)) (q (w 0xa9428088a11442 0xd4064813103f6 0x31240888a208267 0x324099832f025a) (w 0xd606e80350262 0x2ab2064cd6d02ed 0x95c54440dd80ea 0x71428282bd057e))) (q (q (w 0x4c603a8148825b 0x1262099c0750299 0x1d4292414580ea 0x52e03a814a8293) (w 0x13120a6c075029d 0x1d4261414f80ea 0x7ee03a84c082ef 0x147a0ffc0750a45)) (q (w 0x1d424e421380ea 0xb4e03a849e854b 0x131a1c2c0750935 0x1d44d943af80ea) (w 0xfd603a840887a3 0x1032204c0750815 0x1d44bc440b80ea 0x123e03a878a881b)))) (q (q (q (w 0x2cd224cc0750d01 0x1d45af449b80ea 0x127e03a8bd6893b 0x264225dc07517b1) (w 0x1d432e44c180ea 0x131603a89ec8987 0x2582263c075173d 0x1d45e244fd80ea)) (q (w 0x148e03a89fe8a3f 0x2d421d0c0750741 0x1d435c452580ea 0x15fe03a8a088aaf) (w 0x319200ec0750039 0x1d452b465180ea 0x197603a89848caf 0x30da340c07514a9))) (q (q (w 0x1d431b469b80ea 0x1a7e03a896c8c6f 0x108a35cc07514c5 0x1d4610442380ea) (w 0x1f1603a89808f17 0x2ec20b1c07502c5 0x1d458048a180ea 0x15be03a856e923b)) (q (w 0x24f24aec075136d 0x1d446e493d80ea 0x1dfe03a877e91bb 0x32824b0c07516ad) (w 0x1d41ec496380ea 0x25a603a8a6887b3 0x1f2a4b6c0751929 0x1d436f47cb80ea)))))) (q (q (q (q (q (w 0x1a4603a86908dbf 0x1de225cc0750971 0x1d4698477980ea 0x145e03a851692df) (w 0x290a4bcc07516b9 0x1d4675498180ea 0x261603a8ba09307 0xd2a0e8c07503a1)) (q (w 0x1d44a6434b80ea 0xcc603a8330929b 0x2c824bbc07512ed 0x1d4227499180ea) (w 0xace159847880eb 0xfda227c72d09f9 0x2f4415244799aba 0x26de11a83f69367))) (q (q (w 0x32da4f6c9fd05a5 0x4ca4fcc1310e6a 0x2c37049ff8096 0xd544ed81488dc3) (w 0x7fc1f185dc9413 0xf8e217874b0f06 0x7fa217c0d11645 0x2baa510c42109b6)) (q (w 0x2ff40a04a2589ae 0x293608a8c9a9487 0x24e23a80931515 0x11f623e80851515) (w 0x56252aca3103fd 0x4c252bc111030e 0x21605480d9010a 0x20440c1872f0fdd)))) (q (q (q (w 0x2a60b8884f0302 0x296627e89d90425 0x13f220ac41511a5 0x29a60a68a638cfa) (w 0x502544c0551101 0x2844263407380e6 0x2a9666c8ada9517 0x2b62321c6430cb1)) (q (w 0x28c42044aad83fa 0x2cb2518c4290292 0xc721d4c3a9074a 0x2b361aa8351039a) (w 0x2b6e0af8ae102b1 0x2b92570c4dd03f5 0x13c580c6e30eb6 0x2c865008384962b))) (q (q (w 0xeba3c9c7930839 0x2892591c5ff179e 0x7a46514a258616 0x7142b44b35837e) (w 0x2d463098632966f 0x73a097c455025d 0x107c4924b5797a2 0x2d7e22a83ae96bb)) (q (w 0xfda599cb33075d 0x10440a54b6980ca 0xb3c0d647238e46 0x2dc612f88ac859f) (w 0xfda5c5c24f07ed 0x1c8c1fa4b9d8d4e 0x424599833e8e47 0x25e44fc88a29667))))) (q (q (q (q (w 0x27e61248a8092f3 0x7fa540c2e50989 0x5a449d4b9f89ae 0x2e860fe85029277) (w 0x7d25d8ca5f0a3d 0xcc1ed83c50bc2 0xbcc6b983af0412 0x1e5c33f872d05f2)) (q (w 0xce08485ff0f32 0x33b21edc4e311b9 0x262c26345e183f2 0x32741368c9691bb) (w 0x2d6e5ad84c29317 0x13525e0cba107ed 0x7c0404bc5879e 0x2c4428f4bcb80aa))) (q (q (w 0x8406289d49623 0x275626e85208043 0x52a3d0c3bd0f41 0x175c0a44945928a) (w 0x1bb43a5863506aa 0x2f3e35189371292 0x2ed25eac7770a3d 0xe025dac5a519b2)) (q (w 0x267420c841b0792 0x2f5e21b81fe8703 0x5225ecc27b0cdd 0x71c6524bf38852) (w 0x2e8e0eb8ba297f7 0x13f2472c25711c9 0xef45884bfd8e42 0x3d607a814a9623)))) (q (q (q (w 0x2602100c2010605 0x13743c54abb9576 0x11541de83ae980f 0x30264468889112a) (w 0xfda60eca8b0c91 0x7bc5464c1f994a 0x19f40a582f50056 0xce426389e709fa)) (q (w 0xd1e5fe83469843 0x1e2a5a9cb5310d5 0x26cc27e4bfd89da 0x1972611c3791367) (w 0x1c45214c378672 0xa0c5464071804a 0x21406c81d5041a 0x3072042c0db06aa))) (q (q (w 0x184c45041d58626 0x8ec11f868a8507 0x512345c35306a2 0x10d450a4a438f82) (w 0xe9464144318862 0x1342546c4190836 0x5943a44c1d8232 0x34823a4c143199a)) (q (w 0xa4c1178ac10436 0xaf261ec1c31583 0x267c0e18c3d05f6 0xef42958b22987b) (w 0x234448480f3121e 0x3294523815f0d4e 0x23bc22a825700be 0x33144708c3d15da)))))))) (q (q (q (q (q (q (q (w 0xaf40e18b17122a 0xc045514aed8386 0x70c6668aed057a 0x24dc4a7849095db) (w 0x2b0411c83550dda 0x234415f8aed045e 0x17c426816d00c6 0x70c6ae80550fda)) (q (w 0x253e47e899f04d2 0x17ec14283dd0b6d 0xd442c685930c72 0x1ddc11d8c410a56) (w 0x339448482e50dee 0x72c26284c30a3e 0x243c29c8c8902a6 0x253c0f681fd03ee))) (q (q (w 0x17c3f6884d02da 0x23f44328d5d00aa 0x9a412b8aed122a 0x70c58b899f057e) (w 0x253e0a98a468397 0x72e0e181cb0579 0x1bb4042c08506a1 0x149401486970cfa)) (q (w 0x5a420684fd19b2 0x219445f884d199a 0x31440782d711f6 0x72e0e580cb014e) (w 0x13f2560cccd098d 0x2c8e0a28aed97a2 0x210a5eacbd50b25 0x30f60e782a511ae)))) (q (q (q (w 0x33922d8c0410b61 0x4244564c41999a 0x2ddc1fb4c6591de 0x31d612f852296ef) (w 0x27de5e989f71861 0xd6c1af858b1179 0x238e33288e298fb 0x238a64ac30d033d)) (q (w 0x238e48080a70176 0x2b1c179830d0cd9 0x16f466b4c97828e 0x97464b8525093e) (w 0xd4212ec4c30cfe 0x7340e982a705d6 0x325e1a0817c85d7 0xf1a0fac6c103e9))) (q (q (w 0x197c48a43c787ce 0x24b61e7892c8d83 0x305432184850cb1 0x2bea242c32f09f2) (w 0x3b607480ed0762 0x4c21d8c4290939 0x1dc03946439262 0x24c61db8bba80e7)) (q (w 0x19624dbc239136d 0x145257dc54b0a92 0x13124f6c0bb13da 0x9240d6497d92fa) (w 0x9a41c4822f1777 0x32861de8bd49937 0x27ec65983e50709 0x72c43f43e5898a))))) (q (q (q (q (w 0x32ae0fe859c9947 0x6b219fca63067d 0x29a2531c1df150a 0xa92534c143192e) (w 0x37c40c4c978166 0xce443680f30222 0xc141578c7e996f 0x45c65b8874855f)) (q (w 0x1fe44398181055e 0xce443682a1009e 0x32de65b8872855f 0x21d440c817b1602) (w 0xce443681170222 0x32e60308b7a9603 0x21c444082af1602 0x2c060608c7e855f))) (q (q (w 0xcbc58080cb15b5 0x32da56dc33910da 0x45c17e88750e72 0xcbc40c817b15b6) (w 0x21c419c886d055e 0x32e443842af9102 0x302c1a1895295b7 0x72400a81bd0a6a)) (q (w 0x32c0308b170572 0x1ce456d81170f76 0xce443682af04de 0xedc61d42af90e2) (w 0x58458b8015083a 0xafc5a8434382ba 0x2b6e441886b0572 0x16742d18a4b0c91)))) (q (q (q (w 0xc042ff852b10fa 0xb943db8adb04ae 0x5dc39e89e31292 0x138c237887308aa) (w 0x14dc43d88811106 0x18408888190686 0x3cc08b88750196 0x5f419c886d10d6)) (q (w 0xeb40f480268687 0x159c00b841d0542 0x275c1c78d3b0392 0x32c030834302ba) (w 0x21aa013c17d10d6 0xabc0138c7f0196 0xcec0be886b10e2 0xcec00c817c804f))) (q (q (w 0xabc065817c855f 0x78c14581ac8687 0x70c11a8adf057a 0xce4453806518b6) (w 0xa841808c68875b 0x4440c881c3194a 0xd0c513815d075a 0x9c0be8065055e)) (q (w 0x80c1e7811c8687 0x289c0e1823713ca 0x91c03b8aff00ca 0x32c032815d030e) (w 0x5f40328343182e 0x227a1a1c2af004e 0x9c157833915d2 0x17c0be815f0686)))))) (q (q (q (q (q (w 0xabc065802702fa 0x50c66642af82fa 0x106a157c2af0687 0xfda1d6c41d07ce) (w 0x54334473d855e 0x1494209856e8cd3 0x2084195897a8827 0xaf44b08c870392)) (q (w 0x14c406282bf05b6 0x9bc157873b0eb6 0x512436c65f11aa 0x3941fb4871889a) (w 0xabc0de81e3162e 0xb7c463497b8eb6 0x33440798115089a 0x25ec1738297150a))) (q (q (w 0xb5c4b088210eb6 0xabc43688010302 0x29aa16fc65f11aa 0x2c5c2b3800b0bce) (w 0x2c5a436c1c9071e 0xfda4bdc0150026 0x2c5ce49d78386 0x14c429a89d7162e)) (q (w 0xabc32f82df10da 0x159c59f858285bf 0x193c624486d935a 0x2cc43058703099a) (w 0x1d6c13783d50a6a 0x46c1978660935b 0x1eec2cc89530612 0x107443689ad156e)))) (q (q (q (w 0x32c005841b075a 0x25ec137801101a2 0x9bc4eb82bc90db 0x34694486d90da) (w 0x2c346ae8200935b 0x182c38186250c9e 0x15ac3bd420184de 0xabc10085350ace)) (q (w 0x3145ce88cb057e 0x1d6c4bd82af162e 0xabc43689d7135a 0x264c28f420185be) (w 0x18966438a1885bf 0x9bc58d821514c6 0xaf4624829303be 0x31620efc26f0572))) (q (q (w 0xbfc53f421589ea 0x17240d38ad490db 0x252468345c98432 0xe341e4841c9433) (w 0xde44384a6380c6 0x1af608b86bc95ab 0x63256dcbcf0261 0x2bfe03f807d003e)) (q (w 0x6b2580c06307ed 0x2c8437646258c4a 0x1e6e197879a9643 0x24ea013c02707ed) (w 0xd8c2cf493b8676 0x1f2e19c87ca8b3f 0x277a4bbc33912ed 0x65460c49df82de))))) (q (q (q (q (w 0x2e7629f8ba29663 0xaca0eac33903a9 0x17242e242b38602 0x24e1ae80928b8b) (w 0x30f207ac34101e9 0xd7468b45c9892a 0x2b360c98acc9747 0x167a096c3390259)) (q (w 0xcf4659436786ce 0x39e3d080e6867b 0x33522cfc7070035 0x2fc55147a180c6) (w 0x29be0898a6e817f 0x321a5e7c0a70709 0xeaa605c32d0652 0x26d45be81e500c6))) (q (q (w 0xb2441c43ab871e 0x30f64ed85209833 0x28cc18d802918a1 0x1b6c1a885150e0e) (w 0x2e32624c6f70822 0x8e446f4c5992c6 0xc5e18b898691bf 0x32ca4c3cd7510a1)) (q (w 0x226a634c65d191e 0x1ff2647c8131566 0x42444f4cb785ae 0x29fa65fc83f118e) (w 0x7745d941f983f2 0x30d42278d509767 0x1e2a359c6b31086 0x22120b7c16f0856)))) (q (q (q (w 0x137c5e14cd18592 0x127616b849c99ab 0x30c266bc9d909f9 0x90c3e94ceb8592) (w 0x78c6004ced909a 0x702511c1b71446 0x70641f88431942 0x22c2650c4dd11a9)) (q (w 0x2926524881d0646 0x2eea650cca1118d 0xde40a24bbb849a 0x342e0c385c699f7) (w 0x271626989c509a9 0x14dc2ff82571415 0x1a9a687c5ef0a52 0x97c48c4d17802a))) (q (q (w 0x34a617a82f90626 0x2122691cd2311a1 0x25e2698c8930176 0x34c24bcc38513fa) (w 0xe140a28715066a 0x33ea19ac145175e 0x912507cbf3141e 0x2ebe2908149084a)) (q (w 0xbc598c2071661 0x1fd26a1c2f305e2 0x92c2644d5185ae 0x68c5d28d55848e) (w 0x358636d84c2974b 0x8da545ca8b15d5 0x262c2e64aeb838e 0x31ec1278d550606))))))) (q (q (q (q (q (q (w 0x21222e6c2e907f6 0x20fc2c68a5317d2 0x14e42638b110ee6 0x1aca4c5c84b02fa) (w 0x2f2c11a84430386 0x93c079811500aa 0x10407280ec8d67 0x1acc09b8a850276)) (q (w 0x58404f8661049e 0x34342e68d1f108e 0x882076cba51a72 0xfc11189f900aa) (w 0x3b46aa84c903ee 0x2e9468685cd02c2 0x306426040ed9a72 0xa6c0748611018a))) (q (q (w 0x294c63c413782fa 0x1d142d38849064a 0x211441a85391316 0x702110c84b109a) (w 0x2d3429485350756 0x264c376834f0442 0xb6c41c851f19b2 0x7b41128137057e)) (q (w 0x18e4174817d0606 0x4de421823904ee 0x3a40e0c0a7093d 0xa2c110c8391832) (w 0x45409b825704d2 0x343404f812102fa 0x95c1348220826f 0x5f409b8ca7150a)))) (q (q (q (w 0x4464e4137813e 0xba41fd8ab901d2 0x211c1278071026e 0x1dea038c09f1a1a) (w 0x2124074856d057e 0x213400f8b0301ca 0x1c432f809f02fa 0x15400f8c4c80e3)) (q (w 0x1c46aa84c9026f 0x347c5d28d3901da 0x32ac1fb407182c2 0x8860278ccc81db) (w 0x2eb2111c44f0a25 0x3aa13bc3790a56 0x207214ac0f1052a 0x32b445180fb196a))) (q (q (w 0x113e188882087f7 0x19f444484910fb1 0x173629284fd0176 0x2232359c16d0fb1) (w 0xff439e474599fe 0xdee1bd85548e7b 0xce4110875b1039 0xd657880349317)) (q (w 0x19745f684df19d1 0xb5c3f94ba59966 0x119425884aa994f 0x32d60bd87f2995b) (w 0x33a6455852b1151 0x1e4a341c6831129 0x19411b8cff802a 0x315c1d4836e9a1b))))) (q (q (q (q (w 0x35ae1ce847c8753 0x2b0a6b6c7210815 0x2bb41694d7188d2 0x1fb40b6884c85a7) (w 0x1ace35988389ae7 0xfda6bac4dd14b1 0x2ad468f4d7786e6 0x4241d74d7982c2)) (q (w 0xfda6bfc4551af7 0xff41578d8b8f1a 0x363e4c683f69b1b 0x2a1408a80c919c9) (w 0x8d411c82bf1aba 0x282616b8a088193 0x28244064d939016 0xedc3138d930efe))) (q (q (w 0x4c62f841d083e 0xabc13482b5018a 0x8d411c8ca503da 0x263429c863b00c6) (w 0x28260e183fd0402 0x107418080130569 0x18c1fe8201138a 0x33926c9c1c3194a)) (q (w 0x1dfc4058ccf05ae 0x317c20f85df143a 0x33643c18cc9018a 0x28240d6824d0396) (w 0x32940fb81ed055e 0x18ec03182350472 0xff4100898d0a72 0x3146644a098386)))) (q (q (q (w 0x2a467282d71022 0x3246c983b71412 0x32940fb86bd055e 0x18c0e182350472) (w 0x364a064c3fd0402 0x5b41db8ce5057e 0x23d447c88470efe 0x1af415787e71202)) (q (w 0x8d411c8ca503da 0x14e431d80630386 0x3241fe8201131a 0x282608b8cb88193) (w 0x2adc2f389bf0561 0x7241c78933167e 0xfda2f3c3cf17b6 0x3261fe82af0192))) (q (q (w 0x5400989e50b41 0x179c55b89c50a6e 0x15c1fe8201079e 0xaec13484788bcf) (w 0x107400a8013057a 0x2a7223cc3fd055e 0xaf415d801f03ce 0x35e432e4933802e)) (q (w 0x24ca4dfc3fd055e 0x15c4df80c513ae 0x24ce1fe82af083e 0x15c499840f08f1) (w 0x211c0b8865c881f 0x107c50482af081e 0x2d3c426440f87fa 0x9a41db877719ea)))))) (q (q (q (q (q (w 0x1d644e280810a3e 0x1c44258a5310a2 0x5c46a08115003e 0x5846ab8d391a3e) (w 0x18ec02b8a09055e 0xff410085e70a72 0x2c3a23cc0c9081e 0x15c207841b057e)) (q (w 0x305c1fb47598192 0xabc23c8ce50472 0x11e61fe875900ae 0x2bfc0228217183d) (w 0x282469c8ce50472 0x854207875900ae 0xff410082af08f2 0x35c10c8484808b))) (q (q (w 0x8542f380450f36 0x35dc1fe820108f2 0x19a41fe8057055e 0x2362022c0c9081e) (w 0x14f447388ff0bf2 0x363c1ea40c98a86 0xac458783ad083a 0x8561fe8045055e)) (q (w 0x32040c184dd01b9 0x103e3f388e9120a 0x35743c98269178d 0x11e603181c3131a) (w 0x12160b08ab50c4d 0x197c207847907ed 0xafc1fe8201055e 0x7dc0d28254881f)))) (q (q (q (w 0x70c6528479046a 0x85420783f700c6 0x85602283fd055e 0xaec15e81e91911) (w 0xaec586840f8a8e 0x9a416b8ca888f3 0x35e467282bf056e 0x33cc11a823919de)) (q (w 0x85402b873d0386 0xad2134c3fd055e 0x179e68c8c8905b6 0x236c48081cf11d1) (w 0x2c5c00b83710bce 0x2f4413480c5003e 0x33cc11a8cef09fa 0xabc39e81c3194a))) (q (q (w 0x85402b804507fa 0x8564cf83f6808b 0x9a61fe82af1601 0x179e61889390e69) (w 0x204c4288d27165d 0x19a60058a988bf3 0x2c9c4ce83c7082d 0x355c00f8057071a)) (q (w 0x31422081610b8e 0xb6e16d8d00878f 0x284075848900e5 0xfc10d807b133a) (w 0xe0c25a4073989a 0x8401180170142 0xb6c03981ad037a 0xf1c55a8d391aae))))) (q (q (q (q (w 0x5842428057003e 0x1bec39e4021818a 0x1ce0688b0a8047 0x8ba010c0211af1) (w 0x6f60e181f70492 0x7521e3c05d0e79 0x105e32b878b0baa 0x32d2242c41b1041)) (q (w 0x34e40c08d030e5e 0x1bee3838814896b 0x2d6a3acc0470819 0x68c58448d99492) (w 0x24ce2f485629203 0x26360e38153046a 0x3745248cc317c1 0x20cc412815103a2))) (q (q (w 0x26fe24a84b50cbe 0x1d941ca8acd0489 0xc142268257028a 0x20cc40f88270b7e) (w 0x3cc08b86fa938b 0x104436d8a01138a 0x1ec43d2830b0dee 0x37431989f50d3e)) (q (w 0x14c440d8afd17c2 0x1bee4df84b50cbe 0x2f8410ac0c50429 0xce44fa82bf194e) (w 0x197c37d881d1492 0x85465346fb896a 0x85640e8339057e 0xbc1ca808b0b71)))) (q (q (q (w 0x5141c285210292 0x28044ec82f305e2 0x22e37686f50dba 0x22c618821517c1) (w 0x205c413881d1492 0x12d432f8833103e 0x1824226860b04ae 0x339a045c6fb0c22)) (q (w 0x341c0d7855306e2 0x28044a48765028a 0x85637686f113e6 0x341c2a983971739) (w 0x28044a48765028a 0x1d5c3a5874f0db6 0xd54190863f0a42 0x2bf45f0821506a2))) (q (q (w 0x113404585311036 0x1874305860904ae 0x173c40b86fb0c22 0x22e25a865f1066) (w 0x2bf210acd2b17b9 0x12d40a88cb31316 0x22c00d821508d2 0x70c1eb408b8cbe)) (q (w 0x1d6c06282bb103a 0xe5e15f8ca717c2 0x1f4403c821712cd 0x58411c82431ace) (w 0x1c3638351069e 0x22c4178397001a 0x1f4402a8818842f 0x1b1c1a789b70486))))))))) (q (q (q (q (q (q (q (q (w 0xe5c045882f042e 0x206435e8cc2842f 0x333457e898b103a 0x300c6ae434f8672) (w 0x70c298875b135a 0x329c35c87f2872f 0x3464125873b0fa2 0x70c4148235046e)) (q (w 0x14c6121867a87af 0x15415f87d11a6a 0x300c25a83d70562 0x20ac2b683971492) (w 0x22c417882915a6 0x14c210bc34f042e 0x20ac3e88d350ada 0x12d4417815300aa))) (q (q (w 0xd5450c86f0872f 0x15b425a8be11036 0x29cc26243d7905e 0x15b41eb89b7035e) (w 0x2f841cb881b105e 0xf5e045834f042e 0x20ac298c1c70af9 0xd3c045839707ae)) (q (w 0x14c2045c21717c2 0x22c1fb415382a6 0x10a4242408b869e 0x7ac2c14217883e) (w 0x8d440c41eb8766 0x297c2ef8239069f 0x2f821cbc56d0f5a 0x18d41d9c2bf0576)))) (q (q (q (w 0x159c415856d072e 0x242e7821703d6 0x85e00280070006 0xa2c0f382cf1031) (w 0xc41482bb057a 0x1c0028217105e 0x16045854d0a6a 0x8d42f5841b18d1)) (q (w 0x2bf440c865f06e6 0x12d40018009000a 0x160038217105e 0x20ac2b385e9069d) (w 0x1c10b882f000a 0x1452002c0090006 0x104436d835518b2 0x12d419840078dee))) (q (q (w 0x85e0e1881883cf 0x329c5f080c50766 0x25ec21341e783ce 0x207457e8ccd1032) (w 0x79c00282cf8672 0xecc58b88d883cf 0x12d400282cf0cbe 0x85e10b81e7105e)) (q (w 0x2064072823919c9 0x12d410b80c5194e 0x20b210bc005059e 0xedc2cc81ed0b22) (w 0xc2c53384cf0606 0x1e9426b81510c82 0x14a431980dd13ea 0xb3c32f88330116))))) (q (q (q (q (w 0x20bc10b8be1000a 0xd3e306861103ce 0x183430889f51492 0x2f8400282cf0cbe) (w 0xe5e0f3882f042e 0x14167865f11b1 0x79c417821717c2 0x1c39b87148767)) (q (w 0x20940a887c687af 0x20541eb8822884f 0x197c213811708d2 0x2f8440d8005059e) (w 0x3cc0f3882f042e 0xe5c1d983d7889a 0x2a4c46c4397896a 0x14167865f16b6))) (q (q (w 0x79c417821717c2 0x20621cbc397096a 0x1c40a815f00be 0x197c2df85210eae) (w 0x2f8440d8005059e 0xe5c30384b5042e 0xece0f3882f0116 0x20745248d591861)) (q (w 0x20546598151022e 0x20cc1d980f3170e 0x206c00282cf0cbe 0x95c25a821717c2) (w 0xece0f3882f072e 0x2fb40c68cf50101 0x257c1368117083e 0x14d41e688d90f52)))) (q (q (q (w 0x2b0c58583911042 0x5442df84cf076e 0xb3c32f882909ae 0x12d410b8be1000a) (w 0xdc425581e7105e 0x181c1d9801b095e 0x12d4659808b072e 0x32ca045c005059e)) (q (w 0xaa425a89f318c2 0xb3c32f883304ae 0x85c5f0881b000a 0x22c05381e7105e) (w 0x280437b8c5c831b 0xf5c1a743978e6e 0x197c1858a49060a 0xd3e0c681e7105e))) (q (q (w 0xe5c23483851045 0x29c32f883302a2 0x1844306844d0116 0x85c5f0834f13ea) (w 0x140f3882f059e 0x1bd44ec8521031a 0x14167834f06a2 0x1625a821717c2)) (q (w 0x57a045cce11999 0x63602f81c313d6 0x85e40c81e78196 0xce440e8afd199a) (w 0xd3e62d8ccc859f 0x1410b80cb15dd 0x95c3e442179032 0x2d2408b878f09a2)))))) (q (q (q (q (q (w 0x29243d284d702a2 0x20c31980dd0616 0x20bc32f883316aa 0x1441884b50662) (w 0x85e10b8be1059e 0xcc21cbc49b1065 0x197c1cb43b3859e 0x1441883b3105e)) (q (w 0x3145774005859e 0x329c4d18be0859f 0x34e440c8005057e 0x221c6104005842e) (w 0x654046829f111e 0x15bc292823f04f2 0xce432b8b5b12d2 0x276c61842178626))) (q (q (w 0xece0798bcc872f 0x24921ebc2430fd5 0x30aa213c74b145e 0x121659b8013031a) (w 0xb9a255c0cb1999 0x2c5c1508bef04d6 0x14e425585051416 0x17c35344b5838a)) (q (w 0x71425a8533115e 0x12d65b78ccd0672 0x7244d882591999 0x9665b784b51102) (w 0x220413787391985 0x8845fa44b59362 0x154e1458d188a63 0x4c58f82351416)))) (q (q (q (w 0x151c587894f001e 0x12d40e28b37139e 0x333425e8b6f04b2 0x158c009847884b3) (w 0x17bc24289b10ad2 0x7241508259199a 0x724587856888f3 0x1ca4257447988f2)) (q (w 0x33c15d855f095a 0x1e945a845698442 0x95c2ff857d8f1e 0x26f415f81c9057a) (w 0x15a443984550a52 0x12f466685ef08f2 0x15a666680cb04b2 0x6c22a857d1a1d))) (q (q (w 0x1b8c66680cb057e 0x11e42b481c50a62 0x333400c8259199a 0xefc08642598676) (w 0x17f403a87c7015a 0x564440816108aa 0x50c157833903be 0x1fe4429886f0242)) (q (w 0x21cc4d881111896 0xaf45d9855280eb 0x8dc11a80ad98b6 0x32c02f81c3114e) (w 0x3332086cccd0672 0x4344d3447996f6 0x4340888aa2821b 0x2dbc66680cb199a))))) (q (q (q (q (w 0x12ac02f8ae8821b 0x333402f815f199a 0x333400c84ab0a63 0x117c3ed45538676) (w 0x1ff222fc339055e 0x297c22f8189093a 0xabc52784290ea2 0x309412c88a9199a)) (q (w 0x154c0b0810d097a 0x70c1b9445f8672 0x894056449d80b2 0x12740458190815b) (w 0x22b408689a7199a 0x22e19c855308be 0x8e42f683b916b9 0xd5c2b58571115a))) (q (q (w 0x11dc65b8abb0762 0x28bc500809719f6 0x1d2c2d186f70d3a 0x14843df87870eae) (w 0x309440e88a510ae 0x6c1bc8a49097a 0x18e4666808b181a 0xabc12c88a9134e)) (q (w 0x154c3fe810d1ad2 0x33844d3408b8672 0x22e66685530116 0x1b9466682b11241) (w 0x21ca04bc08b0542 0x436226845515ee 0x57c1ba80470811 0x7ec07980fd0772)))) (q (q (q (w 0x191c30c810d02ee 0x1d3451789e31422 0x1f5c21581ff0e96 0x220404b81610312) (w 0xabc15080c10eb6 0x96443d86e5199a 0x292c42988771362 0x22c40c84e30c72)) (q (w 0x22c25586e4812f 0x564029819081fb 0x25c66680fd02be 0x1b942c48880812f) (w 0x1d8c684410d9362 0x1ce41ed81af10e6 0x12d43a08b170a52 0x21ec15784bd1102))) (q (q (w 0x3cc525881904b2 0x33344d880970196 0x5de04586e50c72 0x626157837905b1) (w 0x5dc0c48b1510e5 0x2064271809701e6 0x96443d86e5199a 0x26e204bc08b1362)) (q (w 0x17bc37288730dc2 0x3f403a410d821a 0x444086849509ba 0x22c37289b1012e) (w 0x218a03acccd097a 0x22e0ca819918de 0x254a04bc1e10035 0x175431b40fd865e))))))) (q (q (q (q (q (q (w 0x79c44c410d8ba6 0x22bc666833b1102 0x45461341778672 0x3de27c80f68313) (w 0x40c292808f075d 0xfd2047c4fd0e5a 0x13441db84d714aa 0x2e7c267419189aa)) (q (w 0x1c8c49b83b70e96 0x9660c880f30296 0x1a2216cc3490c69 0x2c353435787c2) (w 0x31440843758022 0x339416482d71132 0x22040bb80e50472 0x338c44c43b18152))) (q (q (w 0x2d6c11c82bf0592 0xc4c44081770cae 0x1eaa1dcc8af1232 0x234c13d8267009a) (w 0x11c4b188e3054e 0x219c292814b016a 0x130c36d84111182 0x10a45fe43db82ee)) (q (w 0x10261458a0a87c3 0x5dc5d08c31115d 0x117e16480a91102 0xc7424ec2c916b5) (w 0x2a40bb865c896b 0x25744cf889889ab 0x5dc67282bf1102 0x1b022a9c3b10152)))) (q (q (q (w 0xec44cf82bf0662 0x15a6054888102ee 0xb622c4c39b1739 0xd4432f89150bae) (w 0x2a42b488990592 0x336437684c51292 0xb662a984d502ee 0x107c1b883ff0829)) (q (w 0x311c3f743ff876e 0x2204214843711a6 0x16b46594415883e 0x32f411d8435033e) (w 0x15a666c86ed0076 0x15645e483db1215 0x295c362884f03ae 0x22bc185820d014e))) (q (q (w 0x30c41a882ab1062 0x22641648765168a 0x2a2411a81af0386 0x8e42628af30dae) (w 0x1bb401d88810b9e 0x24642b487ef19b2 0x2a426a855305b2 0x219c46088ff02ee)) (q (w 0x52c0158a3e87b7 0x2d431e8bc90b1e 0x213c31887650556 0x1b1452b81d7039a) (w 0x22bc185820d0762 0x2d1461883511062 0x219c22f82c91222 0x1b5c4a488ff1182))))) (q (q (q (q (w 0x19f428f8777098a 0x1bb4054803b09fa 0xec63f7817719b2 0xec444c81c30255) (w 0x15a43f783db07fe 0x23fc46088670b9e 0x1354054888102ee 0xb6448c85530472)) (q (w 0x24445b683b88257 0x7b42ac858f1216 0x8cc1db81af0abe 0xdc402e8419046a) (w 0x175c20a88d30fde 0x245421484370baa 0x154c11c82d90256 0x131457980a91102))) (q (q (w 0x107c0bb851f0eee 0x18c20e412b89aa 0x159a0bbc3cf071a 0x30e20f2c1e503ba) (w 0xbb424f42338436 0x196216cc52516b6 0x18b45ad43b18616 0x1dd411983028773)) (q (w 0x2eea119c1c5045e 0xf6e3ba8ce304d6 0xc1a1ffcb0f1489 0xedc0f684d3144a) (w 0x10562d28b4f0b1a 0x48e092812318e1 0x2a430884690b85 0x1bdc61884c10936)))) (q (q (q (w 0x2a618984c30cfe 0x2ed2092c3191239 0x33c0c6445f8c26 0x269465882f0831b) (w 0x135612f86db0cfe 0x154e26c84db1429 0x308a109c4270425 0x57469680a70672)) (q (w 0x32d40ad80590222 0x1fe40b087cf1a3e 0x15665d387f8884f 0x1f3c0b084271006) (w 0x156468f44279a3e 0xd122afc1610f9e 0x4440ae8011155e 0xdc43fc815b00b2))) (q (q (w 0x11540958d1f02c2 0x1474014814e8b1f 0xefe1df89250816 0x249421284211485) (w 0x192c45088128b23 0x304c5b285a30c22 0xedc1de84bf101a 0x1cb42c783bf0b22)) (q (w 0x2dbc27e872117a2 0x1f3c65a88070fee 0x4ac213880b089a 0xefe2af880308aa) (w 0x200a213c15b0ff1 0x2f442ac815d179e 0x347c2e38b6f09fa 0xefc68f805302c2)))))) (q (q (q (q (q (w 0x5843e78d1f0b8e 0x10f42d883ac877f 0x202c1bb85ae875b 0x16140958aaf054a) (w 0x11cc5af814f0ea6 0x26741db83d5101e 0x19a420e841f0886 0x202440387ff075a)) (q (w 0x4c05384bd02c2 0x57407988030022 0x2f443968c530ab2 0x16c66c84fd0f06) (w 0x171c5b783bf1002 0x5843e78d1f196a 0xeb62d181d480b7 0x16c4028113084d))) (q (q (w 0x5843e78d1f196a 0x10764cc812a877f 0x97c63a8b4311b9 0x1f640258888884f) (w 0x5f60be865c887b 0x4aa148c54b0521 0x28fc5ea44bf8c1e 0x33b46204559877a)) (q (w 0x20ea2c7cc190abf 0x177a2c8c8510ec2 0x83c2d945af9762 0x16e650e890e8b63) (w 0x11542dfc6130d35 0x42418982f28b87 0x17f61938c868b8f 0x74c12f82c11a85)))) (q (q (q (w 0x183e515812a8583 0x4aa234c4690255 0x9b4095426b84d6 0x182e305812a84db) (w 0x4aa304c6090255 0x14cc095460d8c1a 0x180e2f786028a67 0x4aa29cc5ef0a71)) (q (w 0x180409546078c0e 0x9ce2f782728c03 0x4aa30cc6230255 0x119c095446588ca) (w 0x11b62f7846c88cf 0x4aa238c5ef08e1 0x9bc09546058c0a 0x188e578812a84df))) (q (q (w 0x4aa29bc5ef0a6d 0x2c5c095463793e2 0x192e2f78c048c7b 0x4aa344cc1b0255) (w 0x1ee4095469d92aa 0x1b0648d812a8d73 0x4aa363cc4f0255 0x17bc5b540ef81de)) (q (w 0x1c564d7812a8df7 0x30a2391c9a90255 0xa1c09547398bde 0x1c0e381812a850f) (w 0x4aa315c62b0255 0x178c095473b987e 0x1d0664c812a8bc7 0x32123a6c75b0255))))) (q (q (q (q (w 0x2de409547518bde 0x1d8e4a9812a8eb7 0x4aa3c3cc010255 0x2f94095479f8f3e) (w 0x1eb6592812a8f57 0x4aa3dccc730255 0xb3409543a38746 0x1efe5a6812a859b)) (q (w 0x4aa1d3c3a70255 0x17bc28d47bb8f76 0x1f262f7896e8a37 0x2dd23e8cb650255) (w 0x17bc57247d78bde 0x1b862f786e08fdf 0x9d2237c5ef08dd 0x248c09542758bde))) (q (q (w 0x1fde541812a8fe7 0x4aa401c95b0255 0x17bc5fc48059636 0x20462f78950900f) (w 0x4aa40aca390255 0x17bc2e248179562 0x806100812a8b8b 0x4aa312c6250255)) (q (w 0x17bc50241df83be 0x1ca62f787289043 0x4aa411c9ad0255 0x25ec095482d9436) (w 0x213e6ad812a9063 0x34a201ac0350255 0x288c09548538bde 0x3f607e812a90cf)))) (q (q (q (w 0x2bba064c5ef0191 0x17bc24248778bde 0xb3e2f782ce890b 0x4aa2f7ccad0255) (w 0x330c0954215842a 0x22666b8812a9103 0x22b2095c3db0255 0x1efc312419b8336)) (q (w 0x29fc29a81f70602 0x193c30543db9592 0x193e18186259816 0x640b0833b1965) (w 0x17c066815d031a 0x6b410e86588f7f 0xbf413686eb15f6 0x5441ed82250c9e))) (q (q (w 0x2be439487bf09ae 0x71c00a81b91482 0x17c594811705c6 0xb8e11c895c844b) (w 0x58400c8225046a 0x63402f80cd02ba 0x8963948af8831b 0x88e03a84e30445)) (q (w 0x127217ec46914e9 0x33c467243db8676 0x147c295852e893b 0xabc46688cf09c7) (w 0x2c44657858c8a5f 0x21d2327c51f0eee 0x1efe44183f700ea 0x2e52450c11f0279)))))))) (q (q (q (q (q (q (q (w 0x10cc4f448af8ada 0x16e0c0805a9183 0x227a469c4290f51 0xe6246cc8ad129a) (w 0x261440d48e382ce 0x298c44648ff94f2 0x32cc4a684df1112 0x22444af865f112e)) (q (w 0x59447f889b14f2 0x242e40d818d1072 0x33c432f8331112d 0x23fc44d890b1223) (w 0x20e453c881b02ca 0xe2c4b54165831a 0x253421b88890fb2 0x5941fb490b883e))) (q (q (w 0x230444b416594f2 0x197416884e70cbe 0x5ec5ad87cb1966 0x29e44438855111e) (w 0x594442881b0622 0x5ec4c241659136 0x5960b2881b14f2 0x225a48ac3631a5d)) (q (w 0x13b40924919929a 0x19dc18f893c824b 0xcc416a82d11182 0x524146843309d6) (w 0x29e44438855111e 0x29e466b881b09ce 0x206a273c81b11c6 0xb7653c84e705ba)))) (q (q (q (w 0x221441c8d5f1119 0x5840b38123025e 0x206c4c284ed024a 0xb7444d8cd90f6e) (w 0x48e0b2801b14f2 0x1aa092ccf10935 0xa3c182406b95da 0x48c08a813b0146)) (q (w 0x49444d412f8902 0x2dbc60a812f065e 0x1fec0b5885b0246 0x1ed444b412f96de) (w 0x117c0b8893d0c5e 0xc2c197889b0c26 0x336444a813d0f4a 0xf9c1e683eb07da))) (q (q (w 0x257c25984f718c6 0x48c08a8b6f1122 0x1204236412f825e 0x2dbc65984d7182a) (w 0x4bc0b8813b8246 0x52c0168b5e825f 0xe542a98663020e 0x1ac05b865d1966)) (q (w 0x4f627e872d0cfa 0x13f45e885c902e2 0x221c42a888f0036 0x1ea0b2c88d1072) (w 0x1040a0805701c2 0x2fcc4c888890fb2 0x135c59c865f112e 0x1974659889b083e))))) (q (q (q (q (w 0x13f44ec81710f7a 0x48c448816512be 0x386446883916de 0x2dbc3fd816b1221) (w 0x3843fd816b014a 0x20e45b7812f111a 0x19442948096814b 0x1c2438284750d36)) (q (w 0xd4c18786a90cee 0x2fcc2eb88931112 0x215444788970f8a 0x1d2c3768885110e) (w 0xf7c27e8bd119b2 0xb54168839b1966 0x83c33b40978c5a 0xc4c32b82450c8a))) (q (q (w 0x18b404b865f1136 0x215444782d105aa 0x33643db8885110e 0x226a070c39b1966) (w 0x4be6188331051a 0x23043828d4506a5 0x226c32f88970866 0x38431786150c26)) (q (w 0x223c09782d105aa 0x1bb4442888710aa 0x32cc1ef8cd90f4a 0xc3c4e48ce481c3) (w 0x185c1dc862d0e0a 0x3844b8412f8c2a 0x2dbc66c874b02e2 0x1122070c0a51072)))) (q (q (q (w 0x1fcc1d183e70cbe 0xa3639784fe82cb 0xa3614680190d65 0x1fec00c81691071) (w 0x95c3064169851a 0xa3e6788084851b 0x13f216ec3cd0fe5 0x15ac39d43b9999a)) (q (w 0xe6c0ec84468893 0x33942ed8cb30bba 0x120666c8783127a 0x12ce02e84430c51) (w 0x20ea273c29d0dc9 0xa9a27fcb8d134a 0xcfc41c45d7836a 0x1bca314c885111a))) (q (q (w 0x6041df43a5874a 0x1ace0bd882a8c5b 0x25d429486110e81 0x200c1b88893175a) (w 0xda360c8910d82 0x1b04143895f19e2 0x13c427a865f112e 0x25243a589351122)) (q (w 0x5a426b85210e9e 0x257c67880dc806f 0x22443a0861102d2 0x134426b8b070a6a) (w 0x33d403e44f188d2 0x10a421588970fb2 0x13c42f146c19122 0x333456d889689e3)))))) (q (q (q (q (q (w 0x20e40b4865f19e2 0x31c55380f3014e 0x11a4257871509a2 0x333432189808de7) (w 0x3cc41c86f31136 0x30542688aa71036 0x11a425780a702d2 0x11a431b46438e2a)) (q (w 0x333409846f38d72 0x1d5c5f18411014e 0x20e4379852109ea 0x1c542348169022e) (w 0x13c2379c4d71122 0x2be40098565006e 0x18dc44882cd0f72 0x1bca278c4690d72))) (q (q (w 0x1ea2278c4f101e6 0xdbc44483ed0d82 0xe3400480ef132e 0xdc444c85e3070e) (w 0x13c43f98643076e 0x3be44881690e46 0xda41e685790a69 0x178c3f980ef06c6)) (q (w 0x35453544f188d2 0x3cc2998b410686 0xdd443540d589a2 0x5a405380d50a6a) (w 0x2a9c41c889901de 0x21aa06ac4f108d2 0x3545858b410d4e 0x11a457c889909e2)))) (q (q (q (w 0x226c67880a881ab 0x1ea421488970cbe 0x222429a83cd12be 0x12bc58583710722) (w 0x3bc234889102d2 0xce42f187f3076e 0x20e2054c0d5110a 0x221419c80cd0a4a)) (q (w 0x2a4053816901aa 0x2a623484d101e6 0xbcc06ac6110519 0x5a444283190696) (w 0x327429a428d9136 0x28c41c8843d10d6 0x20e4444816906e2 0x333457c850f13a2))) (q (q (w 0x3cc14681171072 0x2834641881b006a 0x135c07784691822 0x2fcc3ab867f0852) (w 0x5a444488910152 0xdc57c822a851b 0x122407781210a0e 0x2a41468363074e)) (q (w 0x2d4c44a403788d2 0x6441db8047169e 0x13e408a889b0c46 0x3bc29480371036) (w 0x2fcc3a58a670852 0xd8c5f181691112 0xa3444884690152 0xce40b48cb2806f))))) (q (q (q (q (w 0xdc05484d7110a 0xa41474037912e 0x29c3fd81310266 0x132c1f482cd12be) (w 0x1bdc4438855111e 0x14843ab86990822 0x2a426b81691122 0x3be00c8ccd1072)) (q (w 0x2be43ec837310d5 0xd407989df1132 0x6441c8ccd01de 0x135c2348889006e) (w 0x226454640358152 0xd40548891123e 0x5a461b40358bc6 0x52a01bc429110a))) (q (q (w 0x1c9c02683a113fa 0x1c1450a80390cea 0xeea054c0b70672 0x5241ef80a909ca) (w 0x215444785211726 0x6c25e8169110e 0x112431740ef806a 0x51422687d10c22)) (q (w 0x1d2c3a78a011292 0x3be01a801b01de 0x19745c984210151 0x5a44438855111e) (w 0x276401a801b097a 0x33ea054c33909fa 0x5a4054852108ea 0x27645e880350036)))) (q (q (q (w 0x3bc449833909fa 0x2a64428037112e 0x1e7a01bc037112d 0x6742bd836f08ce) (w 0x224c299869d006e 0x2244054837106f2 0x2caa01bc0350036 0x252421d40a98eda)) (q (w 0x131432e83df09ca 0x223c2a686131966 0x1a6a077c169110e 0x15520c8c45108f6) (w 0x98a0cec39b06ee 0x9e422c8755062e 0x1b3434d85fb0c5e 0x13bc38086130936))) (q (q (w 0x224c3418191033a 0x4844438855111e 0x197465983df0246 0xb94579894902d2) (w 0x22542638a11098a 0x2cac223845e8323 0xe6c0ec87010eda 0x1394309849b0c5e)) (q (w 0xf7c4438855111e 0x76622a8650833b 0x225c32f80ef1135 0x2a2077c169129a) (w 0x221c44785ad0c26 0xea40ce88948153 0x22442a687bd111a 0x5a432e8cb31112))))))) (q (q (q (w 0x67615784c51292 0x4ec23d80970c5d 0x221c447888d09de 0xf7c26289490242) (w 0x48c32e83310866 0x5a415788971966 0x154c36881d8812f 0x221c447801b012e)) (q (w 0x10cc26289fb1966 0x225c15781690cba 0x153432e819d1216 0xeec44b82af02d2) (w 0x29e40778097833a 0x4ee09e85c881df 0x8341cd812f0edd 0x2ffc3bd84c103ae))) (q (w 0x257c3fd8cf10216 0x6441c813b0036 0x1ef426d89fb0dda 0x32cc2628cd90cba) (w 0x2154447888d14f2 0x4844488169110e 0x12f8246 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979736741134346),(2,1277980),(3,130869429986006400537722911),(12,12215115830),(13,1753174),(14,50581696118809),(16,13893034017),(17,13893034160),(19,11677581342),(25,2332739577330310856690096788619295),(26,986406528108871734),(27,4766908530817115286564888622915607),(28,15089733922307694649371),(29,1441220604396478496),(30,4611951757196500664346),(34,117661637238967),(39,118209916428351),(45,10201292833),(53,517963990765649942),(54,986403780672577695),(56,6899870500373311791134),(57,118211594543287),(58,8389353535),(65,4612203966473422962720),(66,29233222134314315883373882121527139489306862862346),(68,102816485294234),(69,1630431714076123171),(71,3357640721874572009491),(73,247616118444883924500303011850),(75,69823472888507212044550198),(77,1666400589322141778),(82,65591125616120303815909430),(84,7626636658930503076377584271425590),(86,68915524023598193443070102),(94,14462634693044667080722),(95,96217939001497),(100,1666451723256750181),(106,115456573587507),(107,1139531114798727325),(110,63777848885280),(111,4243161012350191116314),(112,8006706671093661196342),(114,11812593815),(115,17780290650635751623875466738102665233),(118,1062978719843835966),(119,8523373155335353032758),(122,8296213649545309759541139105619982),(123,1139531115805499549),(126,9334894775044075135090),(133,11806735945873339318304),(134,522479686497214496),(135,222849156487367541195838472202),(145,977381185167450166),(146,819738703454691390),(148,13651113095330943262770),(149,72846304054465343981478002),(150,571983612963129055019895357466),(151,8043757809418904690742),(152,10551816850933027127318),(153,10551816850933027094542),(154,127558852731055),(155,53199193202680189032800401),(158,19109680905699914746285379562154229791),(162,188022327492678),(164,23622975520),(165,10551816850933027127310),(166,10551816850382935736334),(167,1558296054712582170),(168,138553096110173),(169,131956899332271),(171,465561775529117575924014466722377843097634),(173,788217906391629969),(177,10551785325185745502233),(178,76472675644424257424441458),(180,12214255649),(183,414374600588386321),(186,1693422187086413880),(187,1058466323385409711),(188,1085463728873414798),(190,86866787565598),(191,86871620321313),(196,986391133402931345),(198,118210050777247),(200,4746653365263503001030014412505142),(205,1080966175620202557),(207,14905419600110310195234),(217,161631833489447),(218,161635054714919),(222,1085470326815842477),(224,680077632351952946),(229,1080966727188471920),(231,1540294300586926150),(232,563013731203121184),(234,68726725247035),(236,846849518568709254457546358856),(237,1058449279075868826),(239,842273745968218226),(240,1080990919330291919),(242,127006882013353),(243,102816619552927),(245,16108036233),(249,1342104577746755594),(250,1819512526527094794),(252,129204428857517),(253,1558296054712647754),(255,193520221159456),(256,102816619053134),(258,127008023134391),(265,414375151485403206),(266,1135031365341429874),(267,450647957179610338971116322833),(268,1080994218401956011),(271,66498447071048940483936400),(272,14429921343),(273,4612167953620597448730),(274,981904030208155763),(280,792729752825872427),(281,69823841746828046554751146),(290,15053106169082238533698),(296,72845455256526777952116878),(300,542281208764361198688587210766),(302,1115127104774112050517557689388554705292091402),(305,11289668611578937106450),(306,11289920813158069854226),(307,11289920815357093109778),(308,1695887),(309,100617462112370),(310,102816485367922),(311,102816619585650),(313,100067639189619),(314,8523413677836462268531),(315,108203104115611853010952271),(319,252569993410476455371309637666),(321,563013182588420158),(323,8671010171516301705330),(324,126034796609696959604080660),(328,134702188298408),(330,7969808679346279465096),(336,12416393279),(338,188022327394326),(343,639039),(344,12349530255),(345,6899906540717217112215),(352,6368961373795883989433495803322417),(358,8412701704137785655410),(359,837770147750158451),(361,391858252256100374),(364,18740527172059267785285654),(365,55315034689386229911437448),(366,8670960626972464095346),(367,2940990),(369,11878719520),(370,3449203),(373,6491138614733418638985928229855264),(375,7505387856700126030729720984199195),(376,1414163272303001642),(377,1414163272303001626),(378,1414163272302936090),(379,32039412254177977467813903),(380,1414162721943142426),(382,8634062633025789968498),(394,896344759624742151614636867626),(395,14020088509751536082989),(398,15089999657227509891106),(402,2515266397298923014271456770277404),(408,62126568177696),(410,103371644007166290231484498),(414,6174277663),(415,3357586677029776121870),(418,1053944579131490446),(419,32342566113845914806902846),(422,1080983771161509969),(423,101167352111167),(427,2515288693821595278891962281033762),(432,14794739153262386675778),(435,14430052505),(441,1085463728604979342),(442,129205167054999),(445,59485062437019639940397353020015870024),(446,1085494518957334697),(448,69823878784447326914224270),(450,188022327492630),(452,1085468127255675049),(459,1589839391898402848),(460,12214255646),(465,986406529921523826),(466,127008157278374),(468,8670996655769617293516),(469,131956899176623),(470,130300517253179),(471,1558295504352788506),(472,1139544861982818365),(473,87421241008155),(474,65289669010057027776749704),(476,3506334),(479,10200817688),(481,13355924648406880313355),(482,12175328513094859710474),(483,13892722831),(488,27649507360),(491,1053921485226065969),(492,409869901449396250),(493,4026982432),(496,4612194968620151078941),(497,1855545174051389472),(498,8080367506460315484182),(503,968376734893449369),(506,1504246261309063182),(507,1425470),(508,8670956117324985655441),(509,8043618172539943247899),(511,1044962119492493487),(515,3210102807980673679430),(516,8523229028602338467990),(517,1504245711217672206),(518,279240771163570190),(519,8597025012095827361942),(520,3547423),(521,455617245100933824002987909146),(522,7708211984171665776226566818062434),(523,4612194975766976880672),(526,1017933926738837618),(529,3691380761),(531,544759810254353795049513738282),(534,131951865233441),(535,118761685901495),(536,14315123807346273828881),(542,7600878292668978028559),(543,11584825526706189361181),(544,118211795869846),(546,1085492868750647441),(547,309515236398254127625273671714),(549,8670987648569691291822),(551,927827290380279867),(555,8670987648019868377263),(558,12470404365078758055954),(559,4612203994514123636796),(560,1049465171444301974),(562,118211795902578),(563,120410819158130),(564,120410953375858),(566,117661972979827),(567,981902930159517811),(568,119861130453107),(572,100615649869887),(574,2028471240184721324206693776793610),(576,2535581007550024074616926728634400),(578,8523413676186657874035),(582,977391082450165909),(583,16926990841650492131688462),(584,86441110967250403264249873),(585,1616854393935183942),(587,1040432130981044275),(588,37782916774058281973399612),(589,68727194763320),(590,819738699226284064),(591,279253966913945622),(596,119857237147681),(597,12282159167),(601,1085481321462358161),(602,1012672734756932090187254874144),(603,14564376728),(604,307043588298061411506450841632),(605,391847256133091353),(607,124258908258418),(608,7785136184),(609,3539006),(610,3440702),(611,3407934),(612,810742502202261534),(618,1072109273214080734491128037431),(624,819754099772031033),(625,4243237584543737692202),(627,1425463),(629,15052993575241854238749),(631,2515266406971510306941989988876316),(638,3506238),(639,767579045237236939775961128998),(641,11806704430571552440352),(642,1040432681274695830),(644,563013731203137596),(645,106394770212927811797835808),(646,1080977170870444062),(647,27808245609429035710103574),(648,8634058125027579388063),(649,12765628834750780792858),(650,10551929453568162258958),(651,1504245711217238030),(652,3210048751038095417370),(653,103371644061222680973434967),(655,3473470),(656,23623073824),(657,32438948806682),(658,279240771163602966),(659,3506207),(662,194620672491619),(663,70730646877534465519370282),(664,842273747377504319),(665,129208120270962),(666,15705358563),(667,15436898419),(668,15705333875),(679,127008090284182),(680,1040455771086053551),(681,14315123812294747291714),(683,1504253408134668358),(684,17780412345093373533916038015064621066),(686,792729752825061391),(687,8855148803290304872478),(688,1080990919330308294),(692,2535548812947498975712473898024977),(695,32989308665882),(702,203967796502584),(703,3383355),(704,128108541313192),(705,131957033337000),(707,1657393389933232205),(708,277330306866190676790396420130),(711,8855256897383848738846),(712,96723363565939879458504734),(715,130305953980587),(719,10552501410720838311962),(726,14942425704639981224002),(727,508963937866727472),(728,277331515939561726011110653986),(729,277331515939561726010775109666),(730,1630361895557636173),(731,307042983687456028022492430370),(732,1080992568865276009),(733,1085496717980852429),(734,14351864159359312584731),(735,563013181917249598),(736,1139539913509134509),(737,4612203986266712891454),(738,72544293987523164351414387),(739,11585118278274758623263),(740,103371201177208933120139334),(741,1135037413930401964),(742,510086307623423279368828608538),(747,767611684168092490685460398120),(752,1058442131310518414),(753,120411020517490),(755,37782289436121743336136726),(759,968391028141899890),(760,508963387439628313),(761,70730204169238078947467406),(764,47525012556328940686151559836126920736),(766,8375673092609590755485),(768,134705409843314),(769,134704402956403),(770,134704335839346),(771,124808731189362),(772,134155586912370),(773,134155586650226),(774,134154512908402),(775,1062978720179241074),(780,139104664330354),(784,13724936101522781667380),(785,986406529451376754),(786,9334903784442890092658),(787,10604380193),(788,539798078894364325772527927310),(789,1135031362992357490),(790,1245217),(795,1135031365140103282),(797,127008761307319),(798,842273746773524594),(805,8043753311868605218931),(807,569518308771681508285745709098),(808,103375185313601849316196424),(810,1139532214310420634),(811,68723436552224),(813,101167352135855),(814,5369217056),(817,1751936541212688394),(818,8523422700980246069390),(819,1769950939722170378),(820,13960339607),(821,1787965338231652362),(822,14315123789751604543522),(823,2312442300355490579888528234397714),(824,1823994135250616330),(825,109412145684622),(826,1842008533760098314),(827,15089887040847405711394),(828,12765561280205473407007),(829,34155991687202664580775968),(830,3514655),(831,3547451),(832,68723436568618),(833,8634112154473641828406),(835,23576488605835282576695306),(836,1139534964968824946),(837,960738188240652334562134982673),(840,517946946456313882),(842,3449113),(843,3514649),(844,3547417),(845,522480785270915134),(847,63777043578912),(850,932341891634380959),(851,1058448728514674830),(852,14499591230488700059682),(853,4026990623),(854,14794739135668052885538),(855,14499591248083033849922),(856,1441249195926708280),(857,126454307012641),(858,10884029392041627942946),(862,986391135013691551),(865,3350827),(866,277328793864097631546246447120),(867,9003029041347177382002),(868,3186995),(871,3350835),(872,3187015),(873,2892087),(875,3449143),(877,3547447),(878,3383611),(879,16926990841650492131713038),(880,119861197004915),(881,101167352037535),(882,1491118),(883,14832820437),(884,2515266397298923009767857142906908),(885,16443400371),(891,3547457),(892,3219787),(893,623994324019996184869802205299),(894,101167352119471),(895,3285329),(896,14942313105852063088706),(897,9298176929482153582706),(898,15052993570294320398402),(899,10551929453568162258970),(901,108205613165563492789141574),(902,355818457503318033),(903,1135020363647705166),(904,47833453879327),(905,120410617364555),(906,8338914727845095194738),(907,7896044177063005339680),(908,111225787617547597250273360),(911,1040450275608510671),(912,3514703),(913,1017933926738862194),(914,127007553347729),(916,119861331779699),(918,3514715),(919,10671562897),(920,1288059732078305294),(922,10551947470165694996502),(924,837770147146154099),(926,1695918),(928,1099002568590942322),(930,8043618185727237677083),(931,1693480466773229624),(932,1441184320109928477),(934,102816686727282),(936,9297969755651815940211),(937,1558314196654440474),(938,259998541189180248672323338274),(940,644048833722179606),(941,1099002566443196530),(942,67133518563449852033142546417290903586),(944,1441220604195176496),(945,846779546565165170),(946,170427993702438),(947,282280554095039643588122443794),(948,2941275),(949,118211460325521),(952,8412701699742960402574),(953,3416427),(954,1040432681274720431),(955,3481963),(956,62129319690296),(957,6979829816),(958,277331515939597768003812868140),(959,4243233078743140909098),(960,96217939026073),(962,1040455773166624934),(963,842274297670320242),(964,1040428282691272873),(965,50582904094752),(966,1053956124741918895),(967,3383667),(968,284758551601733291994249576486),(969,1053962173465280654),(973,1139531114798792861),(976,113811266068649),(977,114363102445727),(979,391857152744226838),(980,360331405865566240),(981,8338770595064497520754),(982,986407080079573106),(985,120410483581133),(988,1049459124130234482),(989,1017933376915914866),(990,68725584150560),(991,16913219758),(992,247615514129579597174357114890),(993,2951758292564691861526),(994,63779258556478),(995,414381199000338458),(996,9298239940289618231352),(997,3959816221),(998,138554908508349),(999,10201727009),(1000,1099007517198532722),(1003,916151800253308249208303517746),(1008,932341340804661275),(1012,69823878640316744065187990),(1015,64986662710820437214060659),(1017,990912328974811250),(1019,68915708536074926610923634),(1026,842273747041992818),(1027,8634062632476034154611),(1032,134702389682291),(1034,1058472920119394418),(1035,1058473471284396146),(1040,842273197286178931),(1041,102816619290738),(1046,15369388146),(1048,109413957820530),(1051,118209782366383),(1063,8523287577596651708530),(1065,94909974516707936260407322),(1075,8670811988390866919538),(1078,851283145722814619),(1080,188030649032774),(1083,837770147750133875),(1088,8338910223695779127410),(1093,12416557119),(1100,120410952818802),(1104,544759510679549847462653173900),(1111,13208386732862775025702),(1120,279804675123404140096965189666),(1129,508950193568792608),(1131,8043744286519219970071),(1132,8855364999162565705760),(1134,522480784197009458),(1135,96218407903247),(1138,170436316160055),(1147,1058448729051619470),(1151,819740902477447200),(1152,131953543487632),(1162,14564303000),(1164,8855256853947636695072),(1166,563013181514432572),(1167,125359158403281),(1170,1504246261309063238),(1171,1504264403250921542),(1172,196819561537571),(1173,522479686094815280),(1174,1058466322848489614),(1175,12482723873),(1176,120402764980251),(1177,1085494518957351078),(1179,3383583),(1180,2629919),(1181,270246216292581401),(1182,34088887386144),(1183,131957033476273),(1184,1058459725644046478),(1185,8412692696942356586638),(1186,18740416455553384058142734),(1187,102816283074587),(1188,3449209),(1189,67962582269071984779177599206112215050),(1190,62127709077536),(1195,14497276047),(1196,118761685909711),(1198,3691380768),(1199,1026940026482163865),(1200,68723637944349),(1201,34088149114895),(1202,309520375071023889232731373602),(1204,32989308600346),(1205,114363102445713),(1206,188022327369750),(1209,62128581632062),(1210,206715971575911),(1211,409860003831472150),(1212,4422025854441995381651382982664214),(1214,468430992672538662),(1215,3088695),(1216,193522435358749),(1217,12987642854858214735904),(1218,68723637747741),(1219,9297870661063897899023),(1220,8375664079363223412878),(1222,132506655146159),(1223,594245071879327059109264850984),(1225,3481959),(1226,113813011087511),(1227,1026940026280878283),(1229,8412692695292820635790),(1230,1026937277300465809),(1231,101167352111254),(1232,3039553),(1234,11437499272096421175334),(1237,1504264403250921486),(1240,12483674175),(1241,47833453936662),(1242,127558852591791),(1243,91268995072049),(1244,968374535870169230),(1245,1044962121573064870),(1248,856725236208822013031818412063),(1249,128107534688406),(1251,127005875388566),(1253,2629947),(1254,132505044328590),(1255,1044962122311065775),(1257,1139513522008596634),(1258,193522435842080),(1260,3514721),(1262,3481935),(1264,37783211921947516931080224),(1265,3383643),(1267,3416379),(1270,26297162157928485549760526),(1271,1139531116141191322),(1273,3383607),(1275,37783174879837282938126358),(1276,132503701938349),(1277,3449175),(1279,86441110967250403264217105),(1280,3383639),(1281,2547999),(1283,96768768688143),(1285,1040432131183337622),(1286,1139536064883155144),(1287,4169428079254237208608),(1288,3416445),(1289,963869287847886934),(1290,14315123807345938333762),(1291,1135006073687965820),(1295,986391133402873998),(1296,1585317101915709472),(1299,932341340804694166),(1300,1558295504352665629),(1302,4243215057748434214974),(1303,3383631),(1304,508950193300045838),(1305,11437373169657520209951),(1306,3416411),(1307,8855274911783164182555),(1309,118208171557006),(1310,1085494517078286505),(1311,2435231450700189941770),(1312,118761685827751),(1315,1040432130981970062),(1316,138550948626493),(1318,68916852234211894783967389),(1319,1585329197416046624),(1320,8633787858466026315806),(1323,842260552030011537),(1324,6174670910),(1325,1540278906819895321),(1326,8855414550312466382990),(1328,1026938926433222798),(1329,986406529787338927),(1330,131955691233424),(1332,247715023680618510),(1333,127007553347726),(1334,3948017612972844769342),(1335,986375740105891990),(1336,968361341596418201),(1338,1053962723422486682),(1339,96218006151321),(1340,12214329398),(1341,3039543),(1342,118211393175694),(1343,11812593834),(1344,3039294),(1346,102816753819802),(1347,100617260753049),(1349,4612194984015327379516),(1351,11585073225236054728730),(1352,206715904237624),(1354,3416435),(1355,1134993975368638494),(1357,1666400589322010674),(1359,96768768655519),(1360,1085463729074913439),(1362,34088887451696),(1364,819754099772031039),(1365,1085492868750647503),(1366,1058448728514699406),(1369,206715971100697),(1371,1058466322848465038),(1372,102816753819818),(1374,206715770167352),(1375,1139543212648317098),(1376,3408030),(1377,14430126223),(1378,96218408665131),(1379,117570471175457090184601610),(1380,1058448728581857422),(1381,127008760971335),(1383,13651108582383788974135),(1384,9335079442422691348680),(1385,1080990919330029743),(1386,1540347077950365775),(1387,842269349196808334),(1388,96218677321870),(1390,121510666354899),(1391,837765749569536142),(1392,1558314196654506058),(1393,1139539913509036205),(1395,1523886),(1397,127005338452110),(1398,2809918),(1401,3449191),(1402,131955220938833),(1404,14430126247),(1405,139103590645948),(1407,62870636585529175610343564),(1409,127005405601937),(1410,118211594494102),(1411,120410617782426),(1413,118211594543254),(1415,13356171447),(1416,3984978655114472964138),(1417,12215115839),(1420,132506654728337),(1422,819741997626818590),(1424,176477455400982),(1425,47834259308606),(1427,1026938926232289433),(1430,1058466322915647686),(1432,32040223802816536584192010),(1433,27506087995559712257204238),(1434,1040433231030460559),(1435,1040455772025577647),(1436,6973711533054328791094),(1437,1040450275608232111),(1438,562999986703908926),(1440,8634067138824709456076),(1442,11806479191216153165853),(1443,127008023134231),(1445,93698355346359405259448351),(1448,206716575572024),(1451,1932107468168159302),(1452,100617260753046),(1453,34088887451680),(1455,12765664862997775466522),(1456,68916704768358342830153928),(1457,1040449725517127830),(1459,113810192195738),(1460,113810124955710),(1462,1135036313881764015),(1463,1491007),(1464,8855274888140710928435),(1465,13893189713),(1467,1058448728715903038),(1470,127007485984943),(1471,932347937874485393),(1472,986376289995956366),(1473,1044962121573015718),(1474,76171182131347190535807180),(1475,26296202859679909463449626),(1476,2515308503280075497729613917339700),(1477,132503030603838),(1479,1657386792527921231),(1480,15571149026),(1481,193519348686880),(1483,96768768680081),(1484,10671570977),(1485,8670996655768945770638),(1486,277330306866150144393750085666),(1488,96722736381154319212675104),(1489,284756435391235138336973930506),(1490,8043708243432173977632),(1492,100616052662414),(1493,118209849516198),(1494,1612350795918622790),(1495,123323420671525001649209376),(1498,4612208498113751007292),(1499,102815075917981),(1500,1085496717980590253),(1501,1085492866602901679),(1502,1040418382992457758),(1503,87971601793169),(1504,11806974655895043506208),(1505,6174498848),(1506,1058466323049865370),(1509,7674638264415596781713),(1512,3514711),(1513,11437499272096421175318),(1514,481939041164967978),(1515,1585329197415661585),(1516,2312442301262406305528384630046738),(1517,13960339658),(1519,129206576603341),(1521,8412710711340798935190),(1523,1135020365459718225),(1524,127008761307311),(1525,98967724851368),(1528,96768767614991),(1529,193521630437408),(1531,1657386792527913008),(1533,127007485976746),(1534,562993938047434781),(1535,175926021685273),(1539,562999986569592864),(1540,7018293144695921571928420030791706),(1541,1139535512979595432),(1543,1135026962529230864),(1544,1026942225773822109),(1546,990912328639144093),(1548,100066161795102),(1550,8117553796211801309340),(1552,1193225992035504769351963476334033625973735442),(1555,87421711761553),(1558,127008090284215),(1559,131957033476264),(1560,1441220604195176480),(1561,1441220604195110944),(1562,1135026963468754974),(1564,8375664084311025746090),(1565,3357640722424327807002),(1566,21542699040),(1569,1135033558256984169),(1570,127005942538393),(1572,589388002770738416113124974973249449615389),(1573,824246153520562329),(1576,34456821090472030252523530),(1578,1044962122311327951),(1579,1058466323519676623),(1581,101167352111263),(1585,8412701696994047139994),(1586,8855419042361449373723),(1587,9335115471769533120691),(1588,9298086840444423487520),(1589,129207314809039),(1590,113811266068646),(1591,13355924648408021327914),(1592,1711436585595797564),(1594,517946396431958042),(1595,15089945614031377539106),(1596,1612345298024587305),(1597,129205167063215),(1598,199027308986435),(1599,113810125045910),(1604,8412557571359201657000),(1605,14564376781),(1606,86441553801713007995387935),(1607,13873086550601439871092),(1608,163425616602537183590800834570),(1609,1693417239149862968),(1610,122105197404644304371384354),(1611,1540278906014588953),(1613,596756014607177867081553363110),(1615,8412557571909225906343),(1616,1135026966689980494),(1617,131953946189936),(1618,113811198918822),(1621,1062978719843836079),(1625,6174523424),(1627,102264782405689),(1629,1035926881885814886),(1630,1441185968370745361),(1631,8043708259925788049435),(1632,8855477611151603654824),(1634,968374536943951935),(1635,6863017558368784269427),(1637,94911671576630870917136428),(1638,1294399),(1640,102266795671609),(1641,1085463728873529489),(1642,50031738748957),(1644,3383358),(1645,161635054788647),(1646,14955417426364607916704153666395979791),(1647,206715971313737),(1648,824254949747793983),(1649,1040432681274704047),(1650,34088618950688),(1652,8634112156672665083962),(1653,1441220604195168288),(1656,12215058489),(1657,824254950418817166),(1658,1085492866602901649),(1659,15369650290),(1660,100065222270992),(1661,1540287703248683087),(1662,3080293),(1663,1053962173465026702),(1665,10470162465),(1666,9298212923639857995875),(1667,25233784887),(1668,13208332681419566997542),(1669,100615985537169),(1670,8634058125026035843231),(1672,113261912113209),(1673,113260167282721),(1674,1135035763588415581),(1675,1058455326389821582),(1676,1026919682966642856),(1677,708177872841491411418101317646),(1678,131951596797985),(1679,10604445729),(1680,1080962878159519856),(1681,8855473096552094556231),(1682,810742502202146832),(1683,9298140900131283918875),(1688,8486322015906839584791),(1689,1040450275608486038),(1691,1080972771884908625),(1692,10604478497),(1693,127005942538399),(1694,113260301500449),(1695,1139531116342124698),(1696,126454441230369),(1697,6368939089060312379133258705018920),(1698,123616354679162591376637986),(1699,203417369329699),(1700,837748700964577338),(1701,8892357580805170086086),(1702,2312442299146564760276648040136722),(1703,277328794048578585831271579664),(1704,86871619608606),(1705,109412029908202684592807978),(1706,6641625099887354978334),(1707,15369224225),(1711,120409073909919),(1712,2547774),(1713,131953610063929),(1714,1058470171273437386),(1715,93468018327601),(1717,16617236411973846406574652797659201545),(1718,1932087675817869326),(1719,1441185969646002208),(1721,1080950781652107297),(1722,68725584298046),(1725,12765556771658043711519),(1726,6715326480294837747742),(1727,104576326557677776622018591),(1728,128652524994593),(1729,119857371365409),(1730,128653464518689),(1731,128653061865505),(1732,102265252167713),(1733,1053956124741918782),(1734,128656753508535),(1736,11437445230550092947478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457767 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a443bd839b09dd 0x221c447812519e2 0x13144a481230242 0x5a4659865d07be) (w 0x12f4448895f024b 0xea40c8413b825e 0x10ac4448097812e 0x12dc070818b0fb2)) (q (w 0x48c448813b0036 0x5a432e812f097a 0x22441fe80968277 0x134204bc12f097a) (w 0x2224077889315aa 0x22444af801b012e 0x27ec0b48cb309ae 0x4ec0918113098a))) (q (q (w 0x4bc25e8125025e 0x1cbc070409794f2 0x25c48a81230316 0x3be48a809681c3) (w 0x226c223856906a5 0x10d444b865f197a 0x336432e86ed086e 0x221c42a888f1966)) (q (w 0x62c3ec8b6f02d2 0x296052812301de 0x1f64127818b1795 0x107c4a6842b112e) (w 0x2252077c1690cba 0xebc4a085f717aa 0xb43ec888905f2 0x424024804d0056)))) (q (q (q (w 0x11c2638a3513ce 0x2222092c169067e 0x21ac09180ef14c6 0x2dbc04b89151916) (w 0x38420c843c81df 0xcfc023865d083e 0x223405288851072 0x48e0b48b6f01de)) (q (w 0xedc218808f0cc5 0x136407081230fb2 0x1974077888d024a 0x20e405288851966) (w 0x5a44438855111e 0x25e00c8b6f012e 0x2960b489191111 0x130c37686b109a9))) (q (q (w 0x386189833919b2 0x291a077c1fd0a71 0x2a82091ca0b0602 0x14e2092c1ad038e) (w 0x17c575412f8d4e 0x64622a8a5a8277 0x57c0e7811710e9 0x1d2c02380a71402)) (q (w 0x10a45f98a310f4e 0xdc40a180270302 0x21cc0df81e90ace 0x1fe4372865f10fe) (w 0x271a013c3f70542 0x21e40138c890196 0x32c3f440278dca 0x9e3728879004e))))) (q (q (q (q (w 0x54a0cec1fd0275 0x9c32f819d0a72 0x2fec0778be8804f 0x6c56589b281df) (w 0x6fe0ce85391626 0x45c0b0895d1811 0x28d40af815d01e6 0x29c0df41e9898e)) (q (w 0x674589801b03d2 0x3bc0e382350472 0x4bc24240ef80be 0x3be02f80ef038a) (w 0x57c5428b3517d5 0x1b9443c80cb0fd2 0x9c07787bf022e 0x3b607688f8804f))) (q (q (w 0x138a077cc3d1add 0x15cc318412f8b4a 0x16c50788fc833b 0x32ec1578ce10cbe) (w 0x1d6c22a8547139e 0x331450985450a96 0x6ac0d48339114e 0x23a403a8905034a)) (q (w 0x333419c88a70d7a 0x6ac0d28aa917d6 0x95c30541bf8352 0x8ae0df83f683d3) (w 0x202213cc1bf1ac1 0x29c059884714de 0x20a413c82a91466 0x95c0df84e112c2)))) (q (q (q (w 0x6a43a08a13105a 0x1d6c44881a50356 0x196a13cc5450a96 0x17ec12b849b057e) (w 0x23e429584c505ca 0x8ac4e78cab1976 0x15242a385450ea2 0x69450b8279037e)) (q (w 0x126a146c1ab0352 0x285c13c828f837e 0xa340d281ab09c2 0x60c67242798352) (w 0x6fc11c824f0fce 0x1f9c0c1878a851b 0x355a17cc41f037e 0xbe4603805b0e5e))) (q (q (w 0x151c14685ed083e 0x9e447484dd037e 0x6ac0d481a5142e 0x69414e84e10a92) (w 0x236a146c1a90356 0xafc2e181c31756 0xa3c50b42f9837e 0xbe40d581a50352)) (q (w 0x22444e78cbb0a56 0x151465588f9051a 0x69450b85490a8e 0x9e447481ab0352) (w 0x2dca146c1bf07ee 0x29b4465878b07aa 0x32ac0c688f91aae 0x33dc363844d0456)))))) (q (q (q (q (q (w 0x9e447484dd051a 0xdb41b5854b0a8a 0x69450b81bf0a92 0x30ca13cc1ab0352) (w 0x8dc11c805f1aae 0x1a0437681ed045e 0x69450b81bf19b2 0x9e445381ab0352)) (q (w 0x20b412b82710386 0x2242146c2790356 0x1a042138257150e 0x1424474891d09ae) (w 0x33643768bff1012 0x2242147c313037e 0x113412f8b410f1a 0x23e4295869b0bf6))) (q (q (w 0x23a414781ed0b3a 0x131428484d705ca 0x15141468751123a 0xc4c0df854906d6) (w 0x69450b8279114e 0x6fc1fb81ab0352 0x6ac138882c851b 0x224427080e104e3)) (q (w 0xa3447a822b139e 0x9e445385470a8a 0x6ac0d481a5142e 0x316c6ab40e18cbe) (w 0x32ec3bc84b9057e 0x6ac138822b139e 0x14ec0d481a50a8a 0x23f40df88b90a8e)))) (q (q (q (w 0x331a115c63901c2 0x32ec0e18779057e 0x6942a281ab139e 0x23f40df85470352) (w 0xcc2115c22b01c2 0x44c0ad42718592 0x60c6ab88291a4a 0x6ac0d2816102f6)) (q (w 0x9c444842798352 0x38447e81bf0456 0x34443b428d84f2 0x23f40df8330851f) (w 0x6940d584e101c2 0x16a17cc1a9053a 0xbe40b08d5714ee 0xa34474822b1122))) (q (q (w 0xa36068846e8457 0x19840df822b07ed 0xfbc414422b81c2 0x6040bd8d571012) (w 0x6fc65942f98456 0x13821a1c2f90633 0x2d6c11c82bf0dfa 0x135c57d830b06a6)) (q (w 0x6ac0d282f90686 0x6fc66c86ed0352 0x6fc1fb80e10cc2 0x224402288ca85f3) (w 0x20a40bd8271129a 0x15242a58659065e 0x8ac07088fd037e 0x230432e434385f2))))) (q (q (q (q (w 0x14ec5ad893d0502 0x23f40df88b910be 0x6a40d28a1709ca 0x135c1a180e10356) (w 0x32ac47c8bb504f2 0x23f40df85490a8a 0x1374474822b01c2 0x69426b8343142e)) (q (w 0x6fc1fb81ab0352 0x5846af8d5684f3 0x137447482818456 0x69426b8343142e) (w 0x4fa1a5c1ab0352 0x6240c280430146 0xdac0d481ab1abe 0x2d2a051c11506da))) (q (q (w 0x120441688910692 0x132460a846d0eb6 0xc2c320834b0146 0x20a426186db04f2) (w 0x285c26e84ed11d2 0x152c2a284d70686 0x22e442f853b06da 0x8ac07088fd037e)) (q (w 0x6ac0d482f91426 0xa0418c80a3834a 0x6fc4b988ca827f 0x62605180e111fa) (w 0x285c1918a8b01d9 0x151441485010686 0x6942a4836d06d6 0x23f40df81a90356)))) (q (q (q (w 0x4fc051822b01c2 0x6fc6ab8cb281db 0x10dc3c5413f8146 0x4fc5bf87e70306) (w 0x8ac051818901da 0x28e0df80e111fa 0xabc070caed0709 0x210422680a707fa)) (q (w 0x4fe251842e81db 0x2adc6c540ed81da 0xff415780450016 0x4e44bc4189827e) (w 0xabc021801b031e 0x2c841aa404387fa 0x6b413582b7057e 0x2b7c11c804319e6))) (q (q (w 0x47c00d873d046a 0xff415780450016 0x44076844d014e 0x11ac243836915ba) (w 0x28c09f818908e2 0x31468f4043818a 0xabc16940438086 0x29c00d844d07fa)) (q (w 0x10e02184a706e2 0xff415780e10035 0x25aa070c44d014e 0x119425380ed933a) (w 0x38209cc0a301c2 0xabc32e413f818e 0x4e40bf818987fa 0x3842518959083e))))))) (q (q (q (q (q (q (w 0xfec2874139827e 0x20ec16389f6834b 0x69441c88510fea 0x47c0c7821f02a2) (w 0x197c0bf80a706ea 0x256420f8a6507ee 0xda402183fd055e 0x4e43258483090e)) (q (w 0x31c07084a3094e 0x107c0c4411f81c2 0x47e08f80e10ed6 0x47e08f813f1a3d) (w 0x129c08f800b156d 0x129c4ca411f81c2 0x244648413981c2 0x17fc177802904fa))) (q (q (w 0x1a0c20685250d36 0x21544438169112a 0x131c3b984c505ca 0x6265628592827f) (w 0x43c33a84eb17ad 0x62445e87eb121e 0x150c0cb826104be 0x33643a5869b0bfe)) (q (w 0x131c3b984c505ca 0x31b411c8422821f 0x202a0c7c80d0313 0x43c0c7852b0312) (w 0x5fc20685250052 0x14e43c280a7018e 0xfdc09f83fd055e 0x29c1fe82af0016)))) (q (q (q (w 0xe4c1db84bd089a 0x1e1423183c906de 0x47c29c81390022 0x28c07084690086) (w 0x43c5558668821f 0x3b405180e108c6 0x28c0708463094e 0x7b4410883a81db)) (q (w 0x1dcc2ff859304be 0x13142638a5105ca 0x3b441c884b1092 0xedc26680110f0a) (w 0xabc23485390272 0x384021844d07fa 0x2c3c94011823e 0x47c0708011094e))) (q (q (w 0x10e02387928023 0x4600880cd01c1 0x28c25284b11335 0x3b6051836e81c3) (w 0x257a087c0a3132d 0x28c506411f8146 0x4fe0518b268273 0x266a0c4c0a316c1)) (q (w 0x28c0d6418f8146 0x6a6051891e834b 0x29820d5c0a31821 0x28c33241ad8146) (w 0x87e0518770837f 0xa1a115c0a315a1 0x28c4a142798146 0xa1e0518aaa8503))))) (q (q (q (q (w 0x327a15bc0a31911 0x28c5f142ef8146 0xb3605182cc85f3 0x352a18cc0a318c5) (w 0x28c3fb43238146 0xd2e0518cf48687 0x29321a9c0a30889 0x28c68c43638146)) (q (w 0xdae051899c86d3 0x2eea1b6c0a31935 0x28c1c0436f8146 0xe060518b9a86ef) (w 0x4aa056c0a30159 0x28c092412b8146 0x3646b580da8147 0xa8c672412587be))) (q (q (w 0xd741af809a8727 0x1c7c0088d328743 0x7b4503840a874f 0xd6427e8bd50e42) (w 0x230a1d4c35f06b6 0xcec1d443bb8cbe 0x2494034895c8753 0xd6427e87210816)) (q (w 0x93c3ee833b06b6 0x22cc37283a90472 0x17ac5354069853a 0x139c1d4c06316fa) (w 0xc4440f406980d2 0x5740798185151e 0x20f43ff8065144e 0x25b405380bb0166)))) (q (q (q (w 0x1e643cb867f17a2 0xd741af825f0bfe 0x1c1c17683508167 0xb2419d8a3302e2) (w 0x1cdc37b84110db6 0xa42176c0bb12da 0x1f4440a8bb906fa 0x2272148c4690a66)) (q (w 0x22da1becba11862 0x1e3c1d0829115c2 0xb241be86ed13c6 0xd741ad865f1186) (w 0xa461a08069117a 0x230c1eac3131add 0x93c564889d0cbe 0x11c02586f70fba))) (q (q (w 0x2ec4b689ed0e6e 0xd640b88291116a 0xd0403488bd06ba 0xe9c17688b48523) (w 0x14cc2dd827885db 0xf3c62b832284f3 0xcc45a88b70716 0xbb413c825f0166)) (q (w 0x1a445e835d06be 0x2272019c2911166 0x1a445e803318f6 0xe844d0837c8167) (w 0x1794461860f0592 0x1a445e81fd0cbe 0x93c3ee816d0682 0xcc44e40b38166)))))) (q (q (q (q (q (w 0xd7c56740338166 0xd6c6bd40b386ba 0xcc437427986ba 0x205c472860a8067) (w 0x341c319856b0c22 0x1cdc50086db0f4a 0xd741ac82c9028a 0x22d403488bd0a66)) (q (w 0xa440c6886e8523 0xbd2176c033107a 0x19fc0f683d50766 0x1d0c30780c30dee) (w 0x740fd85a30ffe 0x230c18984dd0932 0xce41ae835b0cbe 0x1c5445b8033107a))) (q (q (w 0xa7403488bd0a66 0xce14882ed113a 0x230c164857d0741 0x16fa019c0330cbe) (w 0x1f72034c35d06be 0x17b4109834b0856 0x16642ca88b30112 0x188c5e283a30c6e)) (q (w 0x135c0d584f30f72 0xd6c1ac8c15022a 0x29c43ff40c388d2 0x2d6c41e81810226) (w 0x30c44e83130d56 0xd741ad8b3d116e 0x197c4618961103e 0x60623482148187)))) (q (q (q (w 0x30c29a8b3d116e 0x197c461835d06b6 0x7ec59188b483f7 0xcec46182c900d2) (w 0xcc1ae83590cbe 0xebc3f0883c8067 0x1a61ae835b04f2 0x512059ca810165)) (q (w 0x63a0fdc35d06b2 0x6b20c7c063071a 0x29c034421380c6 0xd6427e82d30e5a) (w 0x1a61fe82af06ba 0xd642628af31759 0xcc45f821586be 0xa4645d83fd055e))) (q (q (w 0x852059c3390165 0xcc45f88bb0672 0x1a9c63e4215913a 0x24940d780470ba2) (w 0x1ddc2aa855b0816 0x131428f8af313ba 0x21bc1af835b06b2 0x22cc01988bf1176)) (q (w 0x85619d82150522 0xa464938bfb1165 0x2fea176c33b09f9 0x7b45fd42f583fa) (w 0xd6c17a88bd17aa 0x21bc10a833b06be 0xd0654085fe85eb 0x2ce17a80b31139))))) (q (q (q (q (w 0x22cc1768721124d 0xd6401988bf0166 0x2fa443740b386b6 0x2ce10a80b30a66) (w 0xd6405989271165 0x1c8401988bf06b6 0x7b414840b385da 0x1c8405988bd17aa)) (q (w 0xd6c1ac821505da 0x21bc01988bf06be 0x11a410240338676 0xd6421484068167) (w 0x85645a835d06b6 0xa4601988870402 0xbb626289fb03f5 0x22d4148889d0672))) (q (q (w 0x81445d4291917e 0x249c38e8af3175a 0x221c1af835b06b2 0xa4423488bf0066) (w 0xbd403988b285eb 0xcc443829108d2 0x1ffc16b80c28523 0x33342f183cd023e)) (q (w 0x1f2061c7f30522 0xf9c1f687dd0696 0xf4c391870d0012 0x1cc29a84af1166) (w 0x221c44c820501a2 0xa44666883d0066 0x11a426880f30fe6 0x13dc08c40098186)))) (q (q (q (w 0x344166863d05f2 0x11a4019888715f2 0x25841dd40098012 0x2c3c40f82bf0442) (w 0x33c16684af0226 0xcc44384690012 0x45c0ef40098522 0x340c4c0881e80e7)) (q (w 0x2ffc3ff872f14de 0x1cc44e83390626 0x280437b874b0196 0x197c46181fb0e6e) (w 0x2445a8033110e 0x2f441dc40738522 0x1cc00488b503f6 0x1ce12682348013))) (q (q (w 0x230c03ac0751679 0x22dc1ae835b0cbe 0x30e4381407d8012 0x10a402d87a88187) (w 0x2445b835b06b2 0x221a02dc07d117e 0x22fc10a803301a2 0x804443421580fa)) (q (w 0x18f210ac2150066 0xcc44382150392 0x22ec2498bac842b 0xd7c1ad8359042a) (w 0x221c100807d117e 0x14cc56942158066 0x22740348ae68443 0x22d400488b7042a)))))))) (q (q (q (q (q (q (q (w 0x5c459940699166 0x2445b835d06b6 0x20f2148c215113a 0x22cc023829100c2) (w 0xebc3b48bac80c3 0x26e40df80f31176 0xd7c1ad8359019e 0x22fc019888706ba)) (q (w 0x22cc00488b700fa 0x6fa148c06100d2 0x264c5d688bb01a2 0xa4441e82790e7e) (w 0xd64459806900c2 0x22dc019888706be 0x227403e88bf0012 0x249c45f4061842a))) (q (q (w 0x9e439f89dd00fa 0x85444e8009116e 0x1a61ad835900c2 0x16c0c280c102a9) (w 0xebc51480f3103e 0xd64493871b146a 0x85444e835d06b6 0x22fc0308009116e)) (q (w 0x221c034883d00fa 0x312c02d40698066 0x20f40798033110e 0xebc07f881f04f2) (w 0x22dc10a889d06ba 0x102c38d8a350012 0xd640308069008e 0x10ac3d4400986b6)))) (q (q (q (w 0x5640b081870fba 0x221c067835b06b2 0x1ca4256405b8066 0x44439c8af9002a) (w 0x221c06780090226 0x16e02d80618066 0x16c459806510dd 0xcc44380611372)) (q (w 0xff41578b2280b7 0x16c45a835d06b2 0x16c17688b480c3 0x1f740c3815a80cb) (w 0x21bc08884070856 0x22cc0328339113a 0xd6402d88b500c2 0x22f202dc35d06b6))) (q (q (w 0x334c0f681fd0b26 0x1ccc45f87dd0eee 0x101c0a288d30856 0x22744378cc5116a) (w 0xd6c1ac8339055e 0xcc443835d06be 0x1960bd82ed00c3 0x241ae835f0681)) (q (w 0x5ec030825700d3 0x21ba03ec05b103e 0xb7c2ad40c19416 0x22ea07fc35f06b2) (w 0xaf40d780ff0182 0x19445a80cf00fa 0x16c40f817b00c2 0x22d202dc033110e))))) (q (q (q (q (w 0xc4421f406183f6 0xb4c06888b480cb 0x16c666835d06b2 0x1f60538033110e) (w 0x131412b8af30e15 0xd6445d807d00d2 0x221c02d8ccd06be 0x624268407d8066)) (q (w 0x29c3ac40c1879a 0x95c0f68a0b148e 0xd7c1ad806917aa 0x16c41e8171199a) (w 0x21bc03e8033110e 0x18d415f850480d3 0x7144dd856b01a2 0x93c4ff87dc81ff))) (q (q (w 0x33342828ce3014e 0x221c02d883d02e2 0xeea0aac07d0066 0x22fc0aa82bf06fa) (w 0x33341ad8359124e 0x21bc02d883d02e2 0x22ca034c069117a 0x1e94030806901fe)) (q (w 0x1bdc20889dd17a2 0x1e643ca87970f1e 0xd741af82570bfe 0x221c03e886f0012) (w 0x237c09940098066 0x1a637b841106aa 0x1a439b883700c1 0x282c3ba80a7057e)))) (q (q (q (w 0x20f40b88ccd0012 0xcc44381c500b6 0x52a004c07d10de 0x1ca019c04d020e) (w 0x17f41a1405b8376 0x122c27d865880c3 0x1d3406183f680e7 0x33343b180fd0656)) (q (w 0x5b4672407d8222 0x72c45640c38486 0xf3c6b28c6a81fb 0xf3407640ff970a) (w 0x7241d284630632 0x13420aacc2d040a 0x28ea0adc4630dce 0x14c0af416d822e))) (q (q (w 0x5ee1e7862280a7 0x2e220c4c0930709 0x6ee00484db09b2 0x32cc32e84df0699) (w 0x7ee05381be8397 0x21fa102c5710c5d 0xb9a07ec33901fa 0x85615e82a10516)) (q (w 0xcec44281c31361 0x85415d42798672 0x221466682790196 0x333210ac33b0672) (w 0x221410a81b70dc6 0x9e619c89b10676 0x8540db8a9f1999 0x26c419d8339110a)))))) (q (q (q (q (q (w 0x6de10a827903c6 0x26e210acd3b1999 0xaec3a687ef001a 0x360db8ccd019e) (w 0x9e60db8a1f1999 0x11543c885c110f9 0x95c13c87bf10ea 0x32c15c82b105de)) (q (w 0x6dc66682af035e 0x14dc43d800d10e6 0x3666686e3042a 0xd3c006874d036d) (w 0x12ac29881b6801b 0x197c2f880fc842b 0xabc1bc863d035e 0x1efc00682a10ff2))) (q (q (w 0x5cc06f4279836e 0x3415087f901bf 0x32c43a881904f2 0x44408b80f3042a) (w 0x206213ccccd036e 0xa843fc887501be 0x44408b80f3001a 0x30ea06fcccd036e)) (q (w 0x23ac41583bd02e6 0x23dc09189071016 0xa8415780cb00be 0x44408b80f3001a) (w 0x9e406f8ccd036e 0x2d640e4887a81bf 0x37c13780cb0c7a 0x6c66681b704f2)))) (q (q (q (w 0x37e0068ccd009e 0x3334006804f0035 0x5ce06f84788247 0x280407e87a51579) (w 0xff43df851b0cbe 0x48c00682bf055e 0x28c415741c990f6 0x1134036427982c2)) (q (w 0x28042058cfb076e 0x220c5a887a5145e 0x56413c80fd0cbe 0x3415f8ccd0392) (w 0xde406f81b703be 0x11c157812310f6 0x85466681730196 0x13c445802680db))) (q (q (w 0x333406581df001a 0x6403680df036e 0x2182006cccd0676 0x13e0c981991a12) (w 0xfda036c00d12f9 0x3432e40df801a 0x48e0068b8a81fb 0x10940198ac70aa5)) (q (w 0x13f432e8cb30cfa 0x4c20acc00d0012 0x5ce00682a91406 0x2e0a0ccc00d1781) (w 0x345bb41b79386 0x340cd8b5a8393 0x26cc201865c83bf 0x203c058840d001a))))) (q (q (q (q (w 0x856006817111c2 0x9e60068d630f91 0x131a148c1711099 0x14ac48742a1801a) (w 0xae60068cb2855f 0x145216fc00d16d1 0xb9e0068d6f1272 0x5ca176c00d0981)) (q (w 0xbbe4568c6504be 0x14844ea827d0375 0xe544a4874b0c66 0x1f0c5c386a3126e) (w 0x3405d87070a32 0x23ec6b181710377 0x3438b42f5912e 0xce6006835485f3))) (q (q (w 0x4ca098c00d0261 0x340a54133801a 0x536006814c8297 0xaaa154c00d0551) (w 0x341a842ab801a 0xa9e00682a68677 0x1032156c00d0559 0x345a24341801a)) (q (w 0xd3e006849a8697 0x1ef21a8c00d0e19 0x3424f4355801a 0xd6e00684ba86b3) (w 0x33621aec00d0f85 0x344b9435f801a 0xe8600684c286fb 0x13f21d1c00d0989)))) (q (q (q (w 0x3428f43a5801a 0xee60068a6c8767 0x21ddc0090cd5 0x2433840018012) (w 0xf56004867487a7 0xf9e00680091295 0xd821f4c00909dd 0x2438043618012)) (q (w 0x101e0048a1487ef 0x1aba205c0090e09 0x24331440d8012 0x109e00486668847) (w 0x1242217c00d0a49 0x344f04431801a 0x10ee0068a2c886b 0xea00ec00d0039))) (q (q (w 0x34041403b801a 0x10fe00489648107 0x28fa01cc0090071 0x243aa44458012) (w 0x1126006869a888f 0x1f1222cc00d0f15 0x243be446d801a 0x11c600485ac88df)) (q (w 0x9120abc00902ad 0x3449e42458012 0x11e60048ac688eb 0x1dfa240c0090b79) (w 0x342844483801a 0x121e00484ea890b 0x258a244c00d12c1 0x341ec448b801a))))))) (q (q (q (q (q (q (w 0x12460048c5087b3 0x12e2249c00919b9 0x1de224cc009001a 0x343bd449b801a) (w 0x128e0068984893f 0x2532252c00d0cf5 0x3419844a7801a 0x42e006810a8663)) (q (w 0x39a255c00d0a05 0x346c840e78012 0x12e60068a58896f 0x11f225dc00d19c9) (w 0x24610447d8012 0x34004825c8983 0x3d600480f484bb 0x21600680090109))) (q (q (w 0x32f2141c00d0505 0x3434544c3801a 0xbae00682ea898b 0x2c42263c00d17a9) (w 0x345fe44c9801a 0xd1e00683468997 0x26ca1f2c00d07c9 0x2434344cd801a)) (q (w 0x240068c4889bf 0x104e006841289c3 0x2372273c00d18d1 0x345d244eb801a) (w 0x13c600685cc89df 0x2302279c00d16b5 0x3419f44fb8012 0x13f60048bae867f)))) (q (q (q (w 0x105a280c00d0bf1 0x340b74417801a 0x140e0068d7482df 0x1a284c00d1acd) (w 0x344db4007801a 0x96600682588a1f 0xf82047c00d011d 0x342d743e1801a)) (q (w 0x2400685688a33 0x2400685588a37 0x149600485528a3f 0x70216cc00d05b1) (w 0x3422f41c1801a 0x12d600684b488bf 0x3ba24ec00d0939 0x3413840ef801a))) (q (q (w 0x14c60068d6e84e3 0x18a2097c00d025d 0x34169453b801a 0x151600688d885a7) (w 0x138a2a3c00d180d 0x3432744e3801a 0x152e0068aa48a93 0x2922a9c00d0bad)) (q (w 0x3409e40a5801a 0x24092413d8012 0x49600683928013 0xca034c00d00d1) (w 0x340614033801a 0xe4e00689448187 0x72a035c00d00d5 0x63406f400d801a))))) (q (q (q (q (w 0x1f603e88048397 0x21439880290261 0x1d5c37b84110d32 0x225c40785210592) (w 0x29c06880c709ae 0x219447d82cd09a2 0x14822acc17108d2 0x1a543a580d9024e)) (q (w 0x24ec0b186a3126e 0x49e0b882c7015e 0x58e13780d10579 0x91c12587231a41) (w 0xf3457f853501be 0x59411587ed07da 0xe4448b835109ea 0x2c2c257848911a2))) (q (q (w 0xd9c063811f1ac6 0x4544178127101e 0x22640a1855901e6 0x2be40b188970bc6) (w 0x5b4426412788d2 0x2572093c899024e 0x20c400a88970a1e 0x21320b1c4ad12ae)) (q (w 0x10b468e817107de 0x5b635380de82cb 0x52a0b1c16502c5 0x108c081808f0802) (w 0x149452b884d0066 0x2bd4212882f0cfa 0x3f400683a50572 0x49c477886511f6)))) (q (q (q (w 0x37a006c8d102ca 0x342208127831e 0x3541ac400d82c6 0x251c27940d585da) (w 0x95c0b2813102c7 0x358c1d283590cfa 0x213444b800d014e 0x3665180df031a)) (q (w 0x33520c6c14307f5 0x1134169416782ce 0xcec1218cf8831f 0xb1e1d086f708ea) (w 0x22aa1f6c4ed0869 0xfbe489889519d6 0x5221fdc4030549 0x8345ce440397ce))) (q (q (w 0x1aac25d8425050a 0x5c407e82ed093e 0x226c1648869050b 0x10d623484d0885b) (w 0x2a441308423080d 0x15406f42618552 0x162c1058444880f 0x37a105c3bd18de)) (q (w 0x7f406f4441868a 0x11160e180de83fb 0x37a276c30b09e5 0x29dc06f405f80be) (w 0x156621580fc89eb 0x24e1ca83df0125 0xb2431985f50551 0x159611b80de8ab7)))))) (q (q (q (q (q (w 0x12ec19082d50cd9 0xd7c376803b08ea 0x15c656f80de8ad3 0x6921b9c05506e5) (w 0x8d415d857983c6 0x164e5e883a48afb 0xf0a2ccc0d10359 0x96c14443c18782)) (q (w 0xc34168861f0132 0x1adc213840d0d52 0x1e0440740998366 0x11e4211884d0156) (w 0x22b40cd830d0cda 0xbca055c86511f6 0x10ba0cdc2f1005e 0x6a0d9c56f053e))) (q (q (w 0xbbc5c380a7037e 0x96e63288ad04be 0x1b6c0f882eb04b9 0xe8463a833f0dda) (w 0x219447d895d0afe 0xc3c27941f1921e 0x22b463288ef03e2 0xe7426d847c83e3)) (q (w 0x36c06c85210292 0xa436c869713b2 0x5ac36f82a902e6 0x41c004425d815e) (w 0x276409885210292 0x2bc0b586970cfa 0x136c2fa87c68013 0x108c1b08267020e)))) (q (q (q (w 0x274346868f0d92 0x3641cf808708fe 0x21e13e816b01b6 0x136c1cd82610921) (w 0x4c42908149020e 0x1a4c34c89370eae 0x2acc31a827d010e 0x97400487af0db2)) (q (w 0x37a004c16b015e 0x5c441d408789aa 0x3660b88850813b 0x36e01f83330281) (w 0x20d460c834f02ad 0xe94388872117a2 0x142a0abc3790a06 0x1694264416b93b2))) (q (q (w 0x9862d184e284bb 0x9f61bc8d6d0749 0xa264078d23192d 0x225a14fc6db0741) (w 0x102428242ef96e2 0x2a3c4e5853085e7 0x2e4c23c852486c3 0x240c33e89d90066)) (q (w 0x137a1cdc4dd10d2 0x58c0a5439d805a 0x19f4092848b0546 0x338c06f4125874a) (w 0x109c05e41638472 0xa8e0198735017b 0xc3418781cd0d89 0xe7e298895d0eca))))) (q (q (q (q (w 0xa521e1c2470c4d 0x37a14ac0c7003e 0xa2c306405980b2 0xeac06f428b852e) (w 0x8b611680de852f 0x3860df80e1074d 0xb721d5c3c301bd 0x8bc06f42dd8356)) (q (w 0x2041f980788787 0x17c0b0815c80f3 0x17c0ae40cd819a 0x104203807a8813) (w 0x7c69c8161023e 0x10360668d1f0c4e 0x3b40d283870769 0x1ea01fc041007e))) (q (q (w 0x3c4050803f12ae 0x7c206829501d6 0x347c69c8627018e 0x189a01fc0cd02c2) (w 0x7c68f407b819a 0xda203dc0cd00f6 0x8de11a823703c6 0x2e5c06f436981be)) (q (w 0x6921dac1e3070f 0xa5407881e30756 0x255c1b380ed00f2 0x1ec06380eb0142) (w 0x5843138d391a3e 0xed40d240a1819a 0x38c06d81410526 0xfcc0d48d3902c2)))) (q (q (q (w 0x12c41a98661023e 0x347c050803f0c4e 0xe1c31340db819a 0x1bc0ee801681c7) (w 0x198419981a501c6 0x3a404f862706a6 0x1be68f8d3902c2 0x22846a0846d02c9)) (q (w 0x180c30084690ac2 0x27c03786590c22 0x58425080db01d2 0x6a40638d3900f6) (w 0x198408f83f107e6 0xfc31384b106a6 0x1be0668d1f0142 0x2284308892b02c9))) (q (q (w 0xfcc69c841f0cb2 0x6a4267866107e2 0x2b0c03c8239021e 0x35040b0811f00f6) (w 0x31c03784af0722 0x347c05084b106a6 0x36e01f80cd0c4e 0x694071c24b01bd)) (q (w 0x347c0b080e9013e 0x15e204fc6271a72 0x36c199809f0526 0x19840378ac300f2) (w 0x31c69c807b02c2 0x47c31384b106a6 0xfc0668d1f0142 0x1be58280ec807f))))))))) (q (q (q (q (q (q (q (q (w 0x102a03cccd301bd 0x2ab406f407b8cee 0x1c603880de813f 0x2862568281095d) (w 0x1922066c0450f19 0x176c0cf851d041a 0x161c21f83f70bb2 0x1c6425c40db8c36)) (q (w 0xb0c31780db0866 0x28443c187a50596 0x36e150835f093e 0x3a6392838f0be5) (w 0x36146c3872f1b01 0x43e1e981f481d7 0x233a0a0c15912ed 0x3cc1f24165894e))) (q (q (w 0x77612680de8353 0xbe0178031098d 0x37a0f1cad701bd 0x7dc06f41f58492) (w 0x9261a180de83ef 0x37a0dec1bd01bd 0xc4c04141db83b6 0x9360e280de8497)) (q (w 0x37a140c39713a9 0x12ac06f415382a6 0xd045e883fa8527 0xd0a14ac0fd074a) (w 0xe12030c0610656 0x252436b89fb0ab6 0x149c09e8b568587 0xb2e3ba80de827b)))) (q (q (q (w 0xe5401483df0311 0x10bc1a082b917a2 0x239c07e83a5099a 0x24a0c4c06b10ba) (w 0xae407e88c910b2 0x10bc1a08029052a 0xa941d28bd1070a 0x37a014c3a517a2)) (q (w 0x6bc155409390ce 0x7643688524854b 0x3f45e881cf072a 0x210a0e7c3a50572) (w 0x2104424883f0876 0xcae62d80de83b3 0x1340a5803104f9 0x155c2128cfb1746))) (q (q (w 0x3f420889fb13ba 0xe841d183b30572 0xbdc0a5427d86f2 0x1cb433e83d916be) (w 0xd2416042f7874a 0x67c18784c48583 0x1bdc26183d30846 0x52408081050eae)) (q (w 0x223c3ec842b06a2 0x33020cfc88910aa 0x9c4477427584ea 0x18d44bf89a48667) (w 0x23ec13e43438ad6 0x2bcc02784a71212 0x21a409e43538746 0xcc4426436793aa))))) (q (q (q (q (w 0x215c13e43859832 0x6c41d889f114a 0x23342538908871f 0x2bcc027827c872f) (w 0x4f4477427d8746 0x73c47543ab90ca 0xfc621980fc876b 0x1bb432b82c11861)) (q (w 0xb0615089e706be 0x23c444d8c8d1161 0xfde59b80de87e7 0x73a1fdc0bb00d5) (w 0x6c1508a950192 0x10363838c08839f 0x6ea21fc2370a09 0x223c24c447d8592))) (q (q (w 0x91c0fc447f9126 0x36e2b680da83f3 0x122e4288c35082d 0x22521a3c429068d) (w 0x128626384bb0592 0x2212255c0bb085d 0xdc444419f833e 0x1ad42a940378176)) (q (w 0x13266be88508973 0xbce0e282f3087d 0x53e22c8401029d 0x52c053804705e5) (w 0x10fe1d2867d085e 0x2212266c3551a4d 0xe7a267c8a502b2 0xe6c44d44d584be)))) (q (q (q (w 0x52c217814f09ba 0x26320a7c3a50cfa 0x2754693439b8a66 0x136c21f814e89b7) (w 0x27640a18ac1146a 0x53e06f865f074a 0x29a43a984010a05 0x28d408481690176)) (q (w 0xfc00d81431582 0xc4c0f6896889b7 0x93c26d81c5045e 0x37c0a181090c4e) (w 0x53c04e865f01b2 0x58c446409d8286 0x1bdc3558531057e 0x23c41d086570626))) (q (q (w 0x360c0a7c8a30cbe 0x2cc204ec143013a 0x29c0964163911e 0x179c24b85c6825b) (w 0x8be39a86a113ce 0xd8224bc1cd0971 0x4b411744db8626 0x7ea096c1090626)) (q (w 0x10fc06f41fb808e 0x140e09e801a845f 0x10fa096c12d01bd 0x133632f80df099a) (w 0x227c4448ceb11a9 0x33441a788b08a0b 0x25dc0fd833e8aaf 0x14140e7855703f7)))))) (q (q (q (q (q (w 0x197c26683a10dee 0x32522adc09d0a9a 0xf4c26284c3061e 0xbcc06f44c38846) (w 0x4b609688d4898b 0xc4c0968d1109e5 0x197c04e889f11aa 0x3634299863a825b)) (q (w 0xc8c1f585ec8ac3 0x47c11c856b050e 0x1ff419c86350962 0x1d3c00486f71292) (w 0x22944ea84890eae 0x22c44428cd110ae 0xe2c031841a8013 0x2d8c053835c8647))) (q (q (w 0xc8c20f828708ca 0xe9c1c580090212 0x1334096865f0ab6 0x341c0eb866e8013) (w 0x252419083391466 0x40c30e86f70db6 0x3743ab874f01de 0x6c4ea84dd0376)) (q (w 0x22146688857114a 0x133432f855b1162 0x240c23e889a81df 0x6c32f810906aa) (w 0x156c00480ef099a 0x6bc1a1400981be 0x13ca077c78518aa 0x240a7412d8626)))) (q (q (q (w 0x53e0a18d3c8013 0x37c0ddc24f0965 0x189c04e814f0647 0x10fa004c0090286) (w 0x282a04ec0df0212 0x344179414f814e 0xfae0e287388687 0x119646384a711dd)) (q (w 0x11f60048545013a 0x50223cc4790cd9 0x2444b886511f6 0x344419844b1894e) (w 0x151425888d10967 0x24232800908fa 0x10de21b83d088cb 0x3843fe8cb70109))) (q (q (w 0xd0403580470036 0x19f434b8857114a 0x1ae1d086f7074a 0x29c06f805d05e5) (w 0x10dc3ed810700d6 0x228c456822f06be 0x1ae04e84650012 0xd0c05381890035)) (q (w 0x1f8c06f805d05e6 0x23bc232835f086e 0xcfa035c06b0012 0x22b46b1825b008e) (w 0x1ac2328009112e 0x2766688330810b 0xff42a681cf03f6 0x216042806b08ca))))) (q (q (q (q (w 0x21447782711119 0x1ae0b8806b0012 0x21619f804701c1 0x1b32070c141112d) (w 0x37a0c4c26507a6 0x129c46341cf8442 0x1194035856083f7 0x3a602e80e88443)) (q (w 0x37a12dc09d1159 0x1ac299846517d2 0x884004825a85e7 0x3a40318a5c8687) (w 0x3a606f83a70716 0x2407482f50035 0xbcc110846500d6 0x33c2035c3430212))) (q (q (w 0x1302042c331010a 0x10cc05b840b1a8a 0x3f44bb83d909b2 0x223c42a88951786) (w 0x42416482d105aa 0x1ac042801b0662 0xd0c179822108ca 0x1f8c02e81be80d7)) (q (w 0x30c06f80a711ae 0x23bc44682c905b2 0x1194110806b1146 0x2b4c06f40098012) (w 0x1ae0e2834480bb 0x14a43dd405580aa 0x30e11c8230810b 0x145a004c1710011)))) (q (q (q (w 0x8bc025816f1262 0xe94390889f0fb6 0x8d42f483fe8097 0xd040348047057e) (w 0xe840e283eb014e 0x13a40ff40e981be 0x197c2ab416f8842 0x257444d41bf81d2)) (q (w 0x29ec2a941ff8cae 0xd42110c6bb0eba 0x2d411083d3020a 0xb2411d823f091e) (w 0x21a448187f104be 0x20a117c54d1136 0xc4c074819f05a2 0xb24041419f837e))) (q (q (w 0x7fc1178313033e 0x161407481bf0cbe 0x136c0a389f68107 0x20c21e89870592) (w 0x3a40df865f0286 0x222416088d48107 0x3a42c280831192 0x2a2041c65f037e)) (q (w 0x25244ec8c711726 0x1bbc37886f51422 0x19142bf87b6833f 0x30c40e986c5041e) (w 0x184c0cf803b1866 0x223c42a889b0626 0x30418c419f8a9a 0xe4c2ae88528183))))))) (q (q (q (q (q (q (w 0x6dc0d580c101e6 0x6bc053801b1066 0x1d945e98a3300ca 0xce437689f30dba) (w 0x2692032c2c904be 0xc3436281cd053e 0xb2403385cf061e 0x882060c90310d2)) (q (w 0xbc40e6820707a6 0x1bb44f986dd0eca 0x41408080c10a62 0xb2412f85850a9a) (w 0x43a060c90310d2 0x279c0a58853009a 0x269436c86d50cfa 0xc3405a86c5039a))) (q (q (w 0x3041b08173061e 0x1614434890300ca 0x37c12780670b9e 0xb2412582c904be) (w 0x19c0df865f033e 0x242e780e90106 0x344412588d480cb 0x3a40df865f00ca)) (q (w 0x37a041c54500cb 0x28dc0aa8215059e 0x194004814301e6 0xb5c622880e8183) (w 0x24dc3768339057e 0x71439c80a70262 0x30603280c101be 0x37c0e280e50e71)))) (q (q (q (w 0x30625380c10472 0x28cc00d83910e8d 0x37c4f98949038e 0x3a619c86ed0de2) (w 0x1e6436d8cdb0ec9 0x1d7c35d852d0bfe 0x34fc226803907a6 0x3cc0828101146e)) (q (w 0x43e43285850286 0x30bc1a88b970fd9 0x71c1c8854f0ace 0x5cc06f801b014e) (w 0x3a411c810f170e 0x2417788971ac6 0x19406084a70a9a 0xb3c40040838106))) (q (q (w 0x234419882d70183 0x234406f84b301d3 0x1982041c0650106 0x37a032c08300ca) (w 0x90425c408384ea 0x37a087c30f061a 0x55603281318736 0x5560aa8065039d)) (q (w 0x1c5400d80370529 0x194299800902aa 0x23440aa84b2806f 0xde03280370262) (w 0x37a032c3a901bd 0x19401b415590ee 0xb0a01bc037052e 0xb2416c41738176))))) (q (q (q (q (w 0xde0b88036833f 0x15420d5c4d70571 0x15ac31a80df057e 0x14e41af87a51722) (w 0x240c26a41b7806e 0x353a0dfc89b10d2 0xec18b888f10aa 0x6fc3098ceb1862)) (q (w 0xd7c3db86ed0ab2 0x155c0ff83a30dae 0x173c32f850507de 0xdc0db835f0dda) (w 0xdc29c8082837f 0xc6c63b41c5837e 0xc3424b41cf890e 0x257429889a5061e))) (q (q (w 0x23ec44b8d6305de 0x1b5c1af86ed10ca 0x15045c742158746 0x129c10a42218a7e) (w 0x97c087422f8a9a 0x344444486ab0672 0x1bb411788c910b2 0x8541d186d706be)) (q (w 0x6fc0e285450a9a 0x1394107846e821f 0x43e0b8810e837f 0x127c10686170b11) (w 0x3f44ae853105da 0x153442b888519a2 0x25c16480ee838b 0x337c0544097874e)))) (q (q (q (w 0x5cc32f889b0c26 0x173c2a680fd0a42 0xd7c3d2874b0746 0x71429c80970036) (w 0x173c1d086f7036e 0x51204bc10f006e 0x106c1f4837108a2 0xf8c20f843319fa)) (q (w 0x1e943a580fd0a42 0x2a61d28bd106be 0xdc29c80970105 0x30cc3e580a88107) (w 0x12f41bb847309f6 0xd7c3d28cfd0dda 0xb443ec83c701fa 0x215444b8331086e))) (q (q (w 0x96c1af83a302e6 0x25c0f0801b0106 0x43c01b85390012 0x2c6406f408382e2) (w 0x2a601b8d8c812f 0x3e418881b30e91 0x12a077c35f0dda 0x37a025c009012e)) (q (w 0x11a412c804700d6 0x22b421482f9113e 0x20c01b889f0096 0xc4c5f3404b8012) (w 0x197c15f86ab01fa 0x20c06f812b1632 0x181c0a7404b8096 0x135c07984d107ca)))))) (q (q (q (q (q (w 0x2cc00d82b9087e 0x20c00480df15a6 0x15406f404b8096 0xdc0a1804b0c4e) (w 0x227c66882848097 0x173c025854d10ae 0x2e4c5ce849e80ab 0xc344ec88d510d2)) (q (w 0x1aac293820d0626 0x197c01a82c903fe 0x67a035c5cf0a9a 0xe426040b38176) (w 0xec122885505aa 0x2ec05b83131862 0x33f414a842d084a 0x1bb43d2850507de))) (q (q (w 0x153415c80fd06be 0x197c01b801b0096 0x20c004805500d6 0x96a01cc5cf0096) (w 0xb6202ac0390096 0xd41648469168e 0x6c05980a480d7 0x20c004805500d6)) (q (w 0xe60b880390096 0x10ba025c0cd01bd 0x2a401c40558352 0x2d8c05380d480d7) (w 0x2a601a84690592 0x146c06f81bb0fb1 0x221442a889b03fe 0x15407e8cfd0176)))) (q (q (q (w 0xd7c3d280a90036 0xe400480830cbe 0x107c33440a980d6 0x2ce05380f306ba) (w 0x6bc29086d30555 0x1ee421a89bb09ae 0xb245b180a70166 0x1f62059c03508d2)) (q (w 0x3f421b841f0e4a 0x1ac054889706be 0x2ec02a40a98072 0x2cc00d80a900ab) (w 0x24041806b0072 0x117c44d400982e2 0x270444f40398a62 0x1524297406b9146))) (q (q (w 0x2a611c84748107 0x65441288270281 0x2a3c63a80ef089e 0xe94396818d00d6) (w 0x1ba2035c3a10cfe 0x354c63c8359040e 0x33a4267895d0a62 0x227c4558cd11152)) (q (w 0xa7445188a510ae 0xe8c579835f0dda 0x240a18ac10ee6 0x37a035c06b0242) (w 0x2ce63a80470462 0x140a066c109067e 0x166206ac857114a 0x151406a809d00ae))))) (q (q (q (q (w 0x228c1af84370fb6 0x4f204ec65f115a 0xd341d584a710b2 0xb9400d80c901fa) (w 0xa3c05240d58746 0x43e32f80df01aa 0x319424082210cd9 0x31d2095c143197e)) (q (w 0x734095814b0aba 0xc3418781af0326 0x257429887650472 0x197c087825f01be) (w 0x19f41af87830dda 0x43e1d186d7074a 0xfa2095c0b705ed 0x24a427d8d7f0f96))) (q (q (w 0x15b41688615076e 0xcc44ba8bdb0866 0x107c1ef83ab076a 0x6c06480fd0a42) (w 0xd7c3d2874b051a 0xb9457983a50e5a 0xdea0a7c3fd0746 0x13642fb85f5040a)) (q (w 0xac33c83af0a46 0x1cb41af87a5005a 0xb61d18af3074a 0x23c34286f90789) (w 0x4ac01684df00a2 0xcfc4bb83d9086e 0x22343a288970ada 0xd7c449888f10aa)))) (q (q (q (w 0x239c336402d8012 0x52a028c1090902 0x64c0e680510166 0x8e4186830f035e) (w 0x97c4ae85310eca 0xd7c376814f005a 0xe8c36b83a50cfa 0x18e408783fd0012)) (q (w 0xb604e85850cbe 0xfe2028c65f0a89 0x10dc2ec87db083e 0x166c2d1835f0f06) (w 0x15b4028844b079e 0xb429b88ad1152 0x6a028c0090cbe 0xa3c06f409d86a6))) (q (q (w 0x10c408280aa8167 0x26941cf830f0362 0xbbc06f853105b2 0x27405988971ac6) (w 0x234443288fb1212 0xe9433e857f0dda 0x4ae00483a30dae 0x27401480b10181)) (q (w 0x9fa04ec28f0036 0x14c43b2823d0482 0x2184449825f12ba 0x15fc37680b191e6) (w 0x12ca060c3a30dae 0x4ac06f809d094e 0x14600480510cbe 0x8ac1b888710035)))))))) (q (q (q (q (q (q (w 0x18c4968ab714fa 0x107c07e409d879e 0xe020b9cc6b029f 0x107c635418d81e6) (w 0x14404e844a833f 0xb429b83a517a2 0x2cc06a402d8012 0x1ac44240518cbe)) (q (w 0x144087802d0c72 0x1440168d8c80a3 0x358c0f8889680d7 0x10e1b88042813b) (w 0x1a0c29d80d5975a 0xe8c57981431126 0xb4028806b013a 0x274138865f0012))) (q (q (w 0x14632f802d00d6 0x2424059827d0035 0xfa2035c8d111f6 0x33f44ba81210c2a) (w 0x4641ef8433072e 0xa3c403852101fa 0x18e40a1806b01be 0xb41af87a50e96)) (q (w 0x14425e865f0012 0xf0418780aa80a3 0x14ac16c84f318f2 0x24244878d63112e) (w 0x1dcc1d18af311a2 0x2406f81431582 0x8f4120809880d7 0x293c28c83c10b6a)))) (q (q (q (w 0x1a0c4578b930852 0x1d2c44a8889111e 0x15b4494877306be 0x30413883a315e6) (w 0x2b04028854500d6 0x2432f802d0286 0x1ae0d6801a80a3 0xd7c37680b11211)) (q (w 0x1aa04cc3a30dae 0xb645198063014e 0x358c177889701be 0x25aa031c3a30dae) (w 0x1a0c5d68371029e 0x2641af84370fb2 0x9c400483a315e6 0x1446c6825b00c6))) (q (q (w 0x12d2016c65f005a 0x2cc4428cd1033a 0x227c1c7861309fa 0x229442b88b11152) (w 0xd7c3d2874b0286 0x1912028c009005a 0x15643f840638b62 0x37c035c1c306e6)) (q (w 0x191c0df8644813b 0x184c0b783130cae 0x173c2c28b93013a 0x2761af87b70e96) (w 0x191416a84e90b61 0x30c432b803b0c8e 0x216446a870f0626 0x1bb42e78585013a))))) (q (q (q (q (w 0x10c204ec35f0f6e 0x734362866d0902 0x14c43b2830d061e 0x226c481886904be) (w 0x215416a85b08157 0xc4c618803b0c8a 0x2ac3098ceb02de 0x14404e850503fe)) (q (w 0x1edc3a586ed0b9e 0x1b5c1d2867d06be 0x1462c2802d0746 0x22c41aa81731145) (w 0xac1758478813b 0x14c4429830d061e 0x6c2cc81ff1136 0x346c4bb8367008e))) (q (q (w 0x23c4693890310d2 0xd7c3a586ed0286 0xe8c36b83a50cfa 0x16ca055c3a10cfe) (w 0xb54274820f10ba 0xec19e8645090a 0x184c18986571862 0xd7c3db86ed0156)) (q (w 0xb42c2809d02e6 0x11b2028c0510b9e 0x22b445888a90c26 0x1bec0bb844a813b) (w 0x245c25388d50156 0x23ba055c09d0a6e 0xc4c0e888eb08da 0x3f2058c0090c26)))) (q (q (q (w 0x195c3db86450baa 0x14dc07f812b06be 0x2ac05886130626 0xb40288009013a) (w 0x16a428d843880a3 0x13f42b4828308b2 0x1b3c36486ff08e2 0x155a055c6cb0d9a)) (q (w 0x2540558263053a 0xb9401d82050bf6 0x173c37b89d90f4a 0xe94224835f0746) (w 0x33a404e83a10c26 0x215c45588b11152 0x1ac46a4095914a 0x1172035c0df0f1a))) (q (q (w 0x11dc33b80cd0e56 0xc3418781af016a 0xd6451985ff0bf6 0x14c44d28c790472) (w 0x226c0ff825f0592 0x1b6c57982e500d6 0xe8429583a30dee 0x243448188691226)) (q (w 0x240168051012a 0x7bc2d5858c80d7 0xb4416a8062813b 0xcf427987b709d2) (w 0x218c189835f0cae 0xafc37e80de80c7 0x195c055c4f30472 0x81403d40b18626)))))) (q (q (q (q (q (w 0xc5c449888f10aa 0x139416482d105aa 0x18c3d287b709d2 0xc4c1af833d09e6) (w 0x173c03580b10c26 0x240168051012a 0x7c062801680c7 0xb5c46a881300ae)) (q (w 0x15e6218635094e 0xdc402b82711135 0x22bc5d687f1035e 0x244c48b852b086e) (w 0x2bcc1af87a5121a 0x43448740578746 0x2424102898e80d7 0x1394107806b08be))) (q (q (w 0xec19e864509d2 0x195c61881d30c26 0x1e943db80570626 0x254031835f0dda) (w 0xb6028802d0012 0x1460f7820f0b19 0x2fdc2ef821106ad 0x15b416882d50692)) (q (w 0x18e1ea84fc80af 0x349c32f849918c9 0x2401688a9114a 0x197c24c88ee80d7) (w 0x42447588e71a4e 0x1ae016800900d6 0x197c45688a50931 0xb400488b11152)))) (q (q (q (w 0x2560d5843480f7 0x33ec46a83cf1b19 0x1344269889b089a 0x14841f284d70176) (w 0x1d2c07980950036 0x24341d28bd106be 0x24016806b0cbe 0x267c23f8d628163)) (q (w 0x11ec17682bf01be 0x11340a2839507d2 0xf7c05380bb09a2 0x148467e83e509ae) (w 0x12f404a801b01fa 0xd7c3d2874b01f2 0x3cc03d83a517a2 0x2c4004802d00d6))) (q (q (w 0x25606882cc80d7 0xb5c4cf80c51001 0x8da058c0df057e 0x70c41b82bb04d6) (w 0x84c06f40c181a2 0x130a07cc0d1019b 0x11c06040498092 0x70c11b40c181be)) (q (w 0x30c291410d933e 0x20dc15f82570976 0x104a061c99f0386 0x9ac15e410f857e) (w 0x29c06f81c3021a 0x19f40a58047085e 0x1ac016810d874a 0x23ec07088ee8233))))) (w 0x1262070c4a710ca 0x38446888cd1192 0x197c01680090232 0xe180f6)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220454363217930),(2,1277980),(3,15975272211790069760031),(4,15503671327),(6,1080982120619196528),(8,14161666199),(12,12215115830),(13,1753174),(14,6174507033),(16,13893034017),(17,13893034160),(19,8523359635189951357043),(20,927789354141868054),(22,102262299164703),(23,58830448975883),(25,10551947481160811274251),(26,986406528108871734),(27,129208119935007),(28,792357794184411916490458497056),(29,175930249486368),(30,4611951757196500664346),(31,1761313),(33,1053962173464240143),(34,117661637238967),(36,6490618679009301973763124526981135),(37,128657223442615),(39,1612415116274950179),(40,13355924648405873598509),(41,87421510402193),(42,986336150841196575),(43,7464233777429623068103405361111074),(44,10671497359),(45,1085494515534733454),(46,131956899332279),(47,1302671),(48,68613440133636077340803186),(49,871547570278475288497010917386),(50,16175128783),(52,130872677081337733121826838),(53,837737702559571995),(54,57181517660198),(55,968390482211733654),(56,842260001467932702),(57,9335115470120399896733),(58,68725584314442),(60,132502560956561),(61,837737704304410655),(62,842273747042017394),(65,579425459663894030720105799722),(66,981902378457251939),(67,130872713745144500380434487),(68,102816485294234),(69,1630431714076123171),(71,409868250168680467),(73,1058448729051570290),(74,986406528176308338),(75,16175128721),(76,72544035498870017821728800),(77,1666400589322141778),(78,13356005718149585920045),(79,129205167005838),(80,968387732626915470),(81,8892371074009718390943),(82,131955221250102),(84,11878760480),(85,100609340874784),(86,6752305564330484818070),(88,113261979222073),(89,118209983733875),(94,25993897523210070901538826),(95,96217939001497),(96,118209781841935),(97,532369531705996931303100121114),(100,1666451723256750181),(102,14430101654),(106,886435798332492456024043438095),(107,1139531114798727325),(108,138549069316129),(109,37783101291043560960049185),(110,63777848885280),(111,174),(112,76472601798885218806136863),(113,11879653521),(114,11812593815),(115,2170445636063934488356869393055761),(116,594273485399705735720824586272),(117,15704342561),(118,14228750536),(119,265742616732360733),(122,1012721392360838498943123038222),(123,1139531115805499549),(124,14430101687),(126,655392),(127,9298240006267967594703),(133,1441251946517626912),(134,824221406119321626),(135,55310570122401846132989978),(140,837770144326615071),(143,119311441690777),(145,16174686353),(146,56523849355593576647745559),(147,119311441756367),(148,13651113095330943262770),(150,68723436617760),(151,4612203994514123972650),(152,132506923622514),(153,1288047087694561294),(154,127558852731055),(155,53199193202680189032800401),(156,139103053766856),(157,127005338452127),(158,34760307072610727811612703),(159,118211191816345),(160,247615513834323594056525152287),(162,188022327492678),(164,23622975520),(165,1288047087694594062),(166,1288046537603203086),(167,1712160),(168,138553096110173),(169,16108019938),(170,102266863534195),(171,3691789774699750481420966173466679),(172,247615513834305568113009352727),(173,120410953392282),(177,450642212826580781818586660874),(178,1053955570086527008),(179,50031738740765),(180,12214255649),(181,129666592240509423410929696),(182,129205166981262),(186,1693422187086413880),(188,1085463728873414798),(189,8670956121173276180594),(190,86866787565598),(191,86871620321313),(192,1135031365609906290),(196,34456378341592112562323466),(198,1058466322848006171),(199,116004315774998),(200,12618090910408098897945),(204,1441281085924638752),(205,1414163272303001611),(207,129207314800721),(210,12081004712),(214,118211392749710),(217,18136064266755552825303066),(218,161635054714919),(222,132503702003885),(224,83016886444082),(228,129205167079578),(229,14429937823),(231,279804675455404998278110265373),(234,68726725247035),(236,69521278372140895469199390),(237,129205234262170),(238,16174686377),(239,8855274910680699306016),(241,102815948292238),(242,127006882013353),(243,102816619552927),(244,134155586125875),(245,16108036233),(249,1342104577746755594),(250,16174686381),(251,12550774955),(252,129204361732241),(253,981897976048468000),(254,15772115115),(255,1135007165615308832),(256,102816619053134),(261,896300930824261719805153918986),(267,450647957179610338971116322833),(268,1080994218401956011),(271,986402131404865678),(272,202317723639887),(273,4612167953620597448730),(274,981904030208155763),(277,1139531116342493384),(278,96768433111182),(281,69823841746828046554751146),(290,1837537374155546696),(292,846779545558401138),(293,563013179299790880),(294,15503646887),(296,72845455256526777952116878),(301,1080966177364590624),(302,4612194984015260409898),(304,1067416340786896938),(306,11289920813158069854226),(307,11289920815357093109778),(308,1695887),(309,100617462112370),(310,102816485367922),(311,102816619585650),(312,7583752224),(313,100067639189619),(315,108203104115611853010952271),(316,1135039059707453552),(320,562999985160257568),(323,132505379938511),(324,846823530906807084781516021815),(325,115461137539186),(328,131951999451169),(329,175933269409824),(331,16108019919),(336,416),(337,389298149470488493894053819065873750753298),(338,1396207697464320022),(339,1396146674501828646),(340,1396146674501828630),(342,1396146124410372118),(343,8855491060922825105507),(344,12349530255),(345,6899906540717217112215),(347,842273747646120104),(348,753696),(353,1896078670880497686),(355,819734304602423328),(357,127005942538418),(358,986406526230118514),(361,47834259308566),(365,55315034689386229911437448),(366,71032472544650382047158386),(367,13892837519),(369,11878719520),(370,3449203),(371,3210003715041821712398),(374,950328),(382,8634062633025789968498),(394,896344759624742151614636867626),(398,15089999657227509891106),(401,16174932113),(402,2515266397298923014271456770277404),(405,12349530271),(408,7583760416),(409,1080983763376594976),(410,103371644007166290231484498),(412,175925618933792),(413,175925887434784),(415,409860003831472142),(416,17594266599438),(419,4169446102449443758159),(421,1441220603993653277),(423,8389550136),(426,8389353504),(428,30790016974870),(429,47832447205401),(431,413),(433,8080516178031825715357),(436,101716906524814),(437,116562259992721),(438,72844680538322124993282214),(439,132503232192687),(441,132502896558225),(442,129205167054999),(446,7584055375),(450,1080963976730509342),(451,11812544657),(452,1085468127255675049),(459,1080990368231374880),(460,12214255646),(462,2878029864163648602127),(464,432),(465,420),(466,428),(470,130300517253179),(472,1139544861982818365),(473,424),(476,481935743771099215),(477,218255339962378),(479,10200817688),(481,11812552870),(483,13892722831),(488,27649507360),(490,224852409729034),(491,1053921485226065969),(493,4026982432),(496,563012081130143773),(498,986372986628210710),(499,1012721393541430119660534218762),(502,4612208468973270073373),(503,96723363782128063191269408),(504,7583899680),(505,5801393134317497750423480742182943),(506,1504246261309063182),(507,127008761233591),(509,517963990765592607),(513,12987642848256984055840),(515,1187983),(516,10738720918),(517,1837523629186318408),(518,470998320466051795553780915749505871372314),(519,8597025012095827361942),(520,3547423),(522,7708211984171665776226566818062434),(523,563012082002780192),(526,1017933926738837618),(529,213857293451274),(531,216056316706826),(535,17594266632214),(538,990912328974418034),(539,226506978885649),(541,517970588104056911),(544,128655344058510),(546,1499303),(547,31738103172507353634668578),(548,63779392733266),(555,8670987648019868377263),(556,6174670880),(560,1049465171444301974),(563,120410819158130),(564,120410953375858),(570,4026925088),(575,69519949801193041362862112),(577,517972787932512298),(578,68727262109756),(579,1837523629790265373),(580,8389066781),(581,76170370127768642862186526),(582,977391082450165909),(584,4206118886174890352650),(585,1825612476385536330874805383479311),(588,4575306002766809038880),(589,7584145464),(590,100065759068192),(591,852024),(592,70728875503692085631205408),(593,8388870173),(594,4169432579003828797472),(595,7583948832),(596,119857237147681),(597,391843406298734618),(602,123617277192004462493057056),(603,1396172513025007638),(604,51509653890049997393332488773183012898),(605,3758489632),(607,124258908258418),(610,127005875159182),(611,58830449360938),(612,9297978755147173724190),(613,68724845707293),(615,3772978823959487820298184087035927),(623,2877845207782699163658),(624,8782565635006407011434389515264029),(625,517973337956999210),(627,1135020366265188384),(629,63779392602162),(630,12684034080),(631,981897978934591520),(632,62266394973562410019053594),(633,4026990624),(634,10738720921),(638,15054128499942016802848),(639,767579045237236939775961128998),(640,5801393134317497642352485331558432),(642,96723363656027273624666144),(644,11409670193),(645,106394770212927811797835808),(646,1080977170870444062),(647,11141234737),(648,8634058125027579388063),(649,12765628834750780792858),(650,10551929453568162258958),(655,264948790447315174917683691530),(656,23623073824),(658,1747451637243011144),(664,175925887426592),(665,129208120270962),(666,15705358563),(667,15436898419),(668,15705333875),(675,68725584298016),(677,4026990640),(684,5301862417),(687,8855148803290304872478),(690,11409866894),(695,32989308665882),(696,102266192576654),(702,55314997863460324112515214),(703,3383355),(704,128108541313192),(705,131957033337000),(708,277330306866190676790396420130),(711,8855256897383848738846),(712,96723363565939879458504734),(713,343),(715,130305953980587),(716,118211393020046),(719,10552501410720838311962),(730,1630361895557636173),(731,307042983687456028022492430370),(732,1080992568865276009),(738,72544293987523164351414387),(740,103371201177208933120139334),(741,1135037413930401964),(752,1058442131310518414),(753,120411020517490),(759,968391028141899890),(768,134705409843314),(770,134704335839346),(772,134155586912370),(773,134155586650226),(774,134154512908402),(780,139104664330354),(784,13724936101522781667380),(786,9334903784442890092658),(787,10604380193),(789,1135031362992357490),(790,1245217),(798,842273746773524594),(808,103375185313601849316196424),(810,1139532214310420634),(811,68723436552224),(825,109412145684622),(830,3514655),(831,3547451),(832,68723436568618),(833,8634112154473641828406),(836,1139534964968824946),(840,517946946456313882),(847,63777043578912),(850,932341891634380959),(852,14499591230488700059682),(854,14794739135668052885538),(857,126454307012641),(865,3350827),(866,277328793864097631546246447120),(871,3350835),(875,3449143),(877,3547447),(880,119861197004915),(885,16443400371),(891,3547457),(899,10551929453568162258970),(903,1135020363647705166),(904,47833453879327),(905,120410617364555),(906,8338914727845095194738),(912,3514703),(916,119861331779699),(918,3514715),(919,10671562897),(928,1099002568590942322),(930,8043618185727237677083),(944,1441220604195176496),(945,846779546565165170),(946,170427993702438),(947,282280554095039643588122443794),(953,3416427),(955,3481963),(963,842274297670320242),(964,1040428282691272873),(966,1053956124741918895),(969,1053962173465280654),(973,1139531114798792861),(976,113811266068649),(977,114363102445727),(981,8338770595064497520754),(982,986407080079573106),(985,120410483581133),(989,1017933376915914866),(992,247615514129579597174357114890),(998,138554908508349),(999,10201727009),(1003,916151800253308249208303517746),(1017,990912328974811250),(1026,842273747041992818),(1027,8634062632476034154611),(1032,134702389682291),(1040,842273197286178931),(1041,102816619290738),(1048,109413957820530),(1051,118209782366383),(1063,8523287577596651708530),(1078,851283145722814619),(1088,8338910223695779127410),(1100,120410952818802),(1111,13208386732862775025702),(1151,819740902477447200),(1152,131953543487632),(1175,12482723873),(1177,1085494518957351078),(1183,131957033476273),(1198,3691380768),(1204,32989308600346),(1210,206715971575911),(1216,193522435358749),(1217,12987642854858214735904),(1220,8375664079363223412878),(1222,132506655146159),(1223,594245071879327059109264850984),(1225,3481959),(1231,101167352111254),(1234,11437499272096421175334),(1237,1504264403250921486),(1242,127558852591791),(1254,132505044328590),(1257,1139513522008596634),(1260,3514721),(1267,3416379),(1271,1139531116141191322),(1276,132503701938349),(1277,3449175),(1291,1135006073687965820),(1296,1585317101915709472),(1305,11437373169657520209951),(1310,1085494517078286505),(1312,118761685827751),(1316,138550948626493),(1319,1585329197416046624),(1320,8633787858466026315806),(1329,986406529787338927),(1338,1053962723422486682),(1343,11812593834),(1346,102816753819802),(1355,1134993975368638494),(1357,1666400589322010674),(1372,102816753819818),(1375,1139543212648317098),(1376,3408030),(1377,14430126223),(1388,96218677321870),(1393,1139539913509036205),(1401,3449191),(1402,131955220938833),(1409,127005405601937),(1410,118211594494102),(1411,120410617782426),(1422,819741997626818590),(1430,1058466322915647686),(1436,6973711533054328791094),(1437,1040450275608232111),(1459,113810192195738),(1462,1135036313881764015),(1472,986376289995956366),(1481,193519348686880),(1484,10671570977),(1492,100616052662414),(1494,1612350795918622790),(1499,102815075917981),(1502,1040418382992457758),(1503,87971601793169),(1509,7674638264415596781713),(1512,3514711),(1516,2312442301262406305528384630046738),(1517,13960339658),(1519,129206576603341),(1528,96768767614991),(1541,1139535512979595432),(1543,1135026962529230864),(1548,100066161795102),(1550,8117553796211801309340),(1555,87421711761553),(1560,1441220604195176480),(1562,1135026963468754974),(1564,8375664084311025746090),(1570,127005942538393),(1587,9335115471769533120691),(1589,129207314809039),(1590,113811266068646),(1591,13355924648408021327914),(1594,517946396431958042),(1596,1612345298024587305),(1599,113810125045910),(1607,13873086550601439871092),(1609,1693417239149862968),(1616,1135026966689980494),(1617,131953946189936),(1618,113811198918822),(1621,1062978719843836079),(1631,8043708259925788049435),(1637,94911671576630870917136428),(1640,102266795671609),(1653,1441220604195168288),(1656,12215058489),(1657,824254950418817166),(1660,100065222270992),(1661,1540287703248683087),(1663,1053962173465026702),(1665,10470162465),(1666,9298212923639857995875),(1667,25233784887),(1669,100615985537169),(1670,8634058125026035843231),(1672,113261912113209),(1673,113260167282721),(1674,1135035763588415581),(1675,1058455326389821582),(1678,131951596797985),(1679,10604445729),(1688,8486322015906839584791),(1691,1080972771884908625),(1692,10604478497),(1694,113260301500449),(1695,1139531116342124698),(1696,126454441230369),(1697,6368939089060312379133258705018920),(1699,203417369329699),(1700,837748700964577338),(1702,2312442299146564760276648040136722),(1704,86871619608606),(1705,109412029908202684592807978),(1706,6641625099887354978334),(1713,131953610063929),(1721,1080950781652107297),(1729,119857371365409),(1732,102265252167713),(1734,128656753508535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457767 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95c2ca83b10add 0x113430c860d0c12 0xdc41c1814501da 0x107c5ef8bdb0836) (w 0x6c290814909ae 0x2f441af874b0b32 0x52c0238d8d074a 0x1ec07083a50cfa)) (q (w 0x692095c06b005a 0x5be06f85e119e6 0x10bc07080a70199 0x11fc44b40e180d6) (w 0x38400d870702e7 0x19f4035865f005a 0x386004812b074a 0x10bc05380c301bd))) (q (q (w 0xb6c1298a168187 0x62c00f82510102 0x5240248c0f083e 0x6c28080b70a42) (w 0x50c0b388330186 0xcfc02388691206 0xd7c3a586ed11e2 0x10bc05383a50cfa)) (q (w 0x30c24c89168187 0x243403d8903005a 0x30e035800901c2 0x21a4481814111a9) (w 0x94076412b91e2 0xdac03f80810082 0x1fc42f7818b0256 0x6c41980491026)))) (q (q (q (w 0x3bc05a80af0472 0x30c44d81ff07e6 0x11c376867d014e 0xcfc1af83a5085e) (w 0x384481886911e2 0x9603d806b005a 0xf342ca807300dd 0x4e4115830b183a)) (q (w 0x1eb458285310a6a 0x10623480350e2a 0x34c44478499112d 0x197c020801b0e0e) (w 0x1bb401680250286 0xe9433e80a706be 0x1ac0048119085e 0x14d416e811e8083))) (q (q (w 0x11a438a87ad160a 0x2bc419801b1026 0x22c444d80ef0176 0x46421780a70082) (w 0x94035802d0012 0x1060cf8148804b 0x40c024c74b00c5 0x215c451835f020e)) (q (w 0xd7c024406b914a 0x414080885d11ce 0x1ae03580498212 0x4ca037c3551145) (w 0x12542cc8047017a 0x13cc33e82d7053a 0x414080885d074a 0x32fc03783130212))))) (q (q (q (q (w 0x13ca035c14300d6 0x1ee1898073821e 0xb4012806b0219 0x1d14675806e80d7) (w 0x228a03fc35f0dda 0x58a040c857099e 0x30c4675896905aa 0x134040831303fe)) (q (w 0xd7c376803b0b0a 0x19f403f814b085e 0x9431c806b074a 0x106420f85468103) (w 0x1ff42f780ed0796 0xdfc4518885015e 0x2f2050c0a70142 0xb5c42a808d0056))) (q (q (w 0x30c4675856f12d2 0x20428280a10626 0x1fc217814b008e 0xd7c1d286ed0cfa) (w 0x9431c849500d6 0x6246a1406b805a 0x195c61888e705aa 0xc4c08481050202)) (q (w 0xb42c2804f00de 0x19fc1d18af30036 0xd7c376803b0742 0xa74012800900d6) (w 0x195c11c802280ff 0x1fc65f806f0103 0x1ba03fc0250286 0x1ee012807f00f6)))) (q (q (q (w 0x1c1c51981070921 0xb4451888519a2 0x25a405b8d4c80ff 0x1d14447842f0ade) (w 0x7fc6188ceb05aa 0xec03d807f0626 0xe8c376867d0dae 0x1ac00d835f074a)) (q (w 0x1ae0128639005a 0x32fa03dc99f01bd 0x1cc0a180490102 0x126012806f0626) (w 0x1ce25b8bd90551 0x1d12037c06f0049 0xa8c446408199d6 0x65c046802b09be))) (q (q (w 0x15bc4b4814b0366 0x34c0408217085e 0x1bc1898c3119e2 0xfbc1d2867d092a) (w 0x9431c835f0dda 0x1fa035c04900d6 0xd54446406f8076 0x1bc040870700ff)) (q (w 0x19f436b806b0036 0xd7c1d283a30dda 0x3632024c0250092 0x33ec1b8889f165a) (w 0x107c268844d028a 0x22a429080fd09ae 0xd7c1d28bd10e96 0x3cc04a801b01e6)))))) (q (q (q (q (q (w 0x1ae004802d0092 0x227c031c04d00c5 0x1d2c42b88a50082 0x30400d80b706be) (w 0x10bc1d2867d0296 0x18c3c6889e80df 0x1bc06f8857114a 0x52c060801b016e)) (q (w 0x1d2c33e806b085e 0xb4012835f074a 0x3cc04a40638092 0x1a041038cca80d7) (w 0x435f86cb04ca 0x2bcc32b804f0776 0xb441d0867f0746 0xa74058831309e6))) (q (q (w 0x1614020831309e6 0xd7c3a58101020a 0xa4053807a8003 0x12c18984f3057e) (w 0x6035801b0002 0xa62a185410c89 0x12401680090001 0x1d9a000c02500c6)) (q (w 0xb4404682070052 0x15bc4b481d30f6e 0x195c1af84f3085e 0x18c0008313053a) (w 0x124a000c025005a 0x12e1ac83410122 0x215c31c85070242 0x56c44f80a7110a)))) (q (q (q (w 0x10d4583853502f6 0x242348715059a 0xb402484bd004a 0x13e079800119a2) (w 0xc8404884b717b1 0xe8c27983590dae 0x94027801b0176 0x22a442b88a5005a)) (q (w 0x466888850012 0x2072031c42f009f 0xf3424487f309ee 0x2bc3d687fd023e) (w 0x1c5429a8063014e 0x124012802d0012 0x18e0008cd1110a 0x13c03184ab0035))) (q (q (w 0xb32027c001110a 0xd40d980f3018e 0x51201ac31309e6 0xf9c2268245072a) (w 0xf9426b814709a2 0x33ac42a852101fa 0x1d2c37680f3020a 0xa41d28bd10cfa)) (q (w 0xd400d835f0f6e 0x13c18984f319e2 0xb401280490002 0xb440468d4c8003) (w 0x6cc2b78969085e 0x74c3db80290002 0xc4c32b835f09e6 0x60168025009e))))) (q (q (q (q (w 0x2012c0211a79 0x5e406f400182e2 0xb1412083388053 0xd658180de805b) (w 0x12c21740498472 0xd045f882ac8097 0x26aa027c3a30dae 0xc6026814b0062)) (q (w 0x1962026c4d708b1 0x143407e40638b46 0x143461a845880d7 0x2334387812880df) (w 0x206650852080f7 0x236409819111e1 0x17fc2268713098d 0x37a048c3a305ca))) (q (q (w 0x6e406f4095838e 0x2be4da80de8143 0x37a058c23501bd 0x89c06f40bd8452) (w 0x30e12380de8183 0x37a063cad901bd 0x262406f40d3947a 0x3be28880de81c3)) (q (w 0x37a080c78901bd 0x115c06f410394fe 0x41e41b80de820b 0x37a072c0e501bd) (w 0x329406f41099872 0x43e1c480de821b 0x37a08ccb3b01bd 0x1a9406f411f826a)))) (q (q (q (w 0x4ae5e580de8253 0x37a099ccab01bd 0xacc06f413595c6 0x50643680de8273) (w 0x37a0a1c36d01bd 0x2fc06f414594c6 0x51e3d080de817f 0x37a0adc36f01bd)) (q (w 0x345c06f4137826e 0x59e6aa80de82c7 0x37a0b8cd0d01bd 0x2db406f40ad815a) (w 0x5e60f380de82ef 0x37a0bdc98d01bd 0xdd406f418998da 0x64611980de8317))) (q (q (w 0x37a0cec9f901bd 0x4ec06f40a38146 0x1a603480de8277 0x37a02dc05b01bd) (w 0x15f406f406180c2 0x6a61b980de833f 0x37a027c04f01bd 0x3a406f41ab83f2)) (q (w 0x3a601f801a81bf 0x211441a80db10a1 0x21c3d8863281b7 0x306424d884c810f) (w 0x6ce0008849053a 0x36c27941b78cbe 0x36e41d88510626 0x30c437a89d90081))))))) (q (q (q (q (q (q (w 0x6e6000883b1832 0x6e4313844318d5 0x210c60c82808373 0x110c091812a8377) (w 0x1fd40dd81610c4e 0xc4c0dc8c35003a 0x4426883b10a2 0x14741d685ec803b)) (q (w 0xbb423b8157083e 0x8e46838cfb0ad6 0x152c3d28bd101d2 0x20fc1af83a509e6) (w 0xc4c06d884d003a 0x212460c81b710a2 0x76000829d1076 0x1d940d782df0161))) (q (q (w 0xe844ae86db0472 0x34dc0a440db84be 0x2c40ae8015030e 0x1d2c19c823901ca) (w 0x126c456412b8dda 0x6bc28741b79152 0xe8436d89a50976 0x33440db41b98592)) (q (w 0x4ac0ef41b7853a 0x58427a862c8257 0x188423b86508377 0x1ab4354879d0e12) (w 0x120dfc30f061a 0xd7c09541c38622 0xb24138812b80be 0x13d41df41c5803a)))) (q (q (q (w 0x740dd81c4838f 0x11d20e8c65f038b 0x53c3d141d38616 0x8e4058801503bf) (w 0x78600e82df12ba 0x13f425a8573093d 0x22c444f835f0e96 0xb2442b88a51152)) (q (w 0x341c2b986c483cf 0x8343d2830d0ab2 0x24344ae835f09e6 0x173c434890311aa) (w 0x7840f382c9038a 0x79c164812d03a2 0x72096c1d103c2 0x13d200ec12d0376))) (q (q (w 0x61427a412d82c2 0x7160d78564830b 0x7462a1853d0bf5 0xe1209fc38d027d) (w 0x7401b825b01b6 0x2bd407e40db853a 0x6e206dc0db03c3 0x96c1c280db00b2)) (q (w 0x36e00e8037053a 0xc340e681930971 0x13cc25d89a5061e 0xb940e883a10db6) (w 0x64e164825f0746 0x109c354830f0335 0x185c27f81b50d6e 0x279c36d80b90aee))))) (q (q (q (q (w 0xe841ac849f05da 0x153405cc25f1582 0xa7460c80db01d2 0x211441a883b109a) (w 0x71a0cdc01d006e 0x97c074816106b6 0x36c0cd8d89036b 0x197c125885081b7)) (q (w 0x21a0cdc29d1832 0x197c4288a970626 0x30640cd86270246 0x7401b883b053a) (w 0x309c6a4403781b6 0x228c6358113113e 0x37434f84dd083e 0x2072043c29d19a2))) (q (q (w 0x184c0438a4907da 0xa74668865f1162 0x742a6819301b6 0x25c3e74087806e) (w 0x36c00e8087025a 0x4c40a94037806e 0x7601b801d0a66 0x1b6c30881e9054d)) (q (w 0x20ea01bc3a105da 0x70c34840878002 0x29c63f80f30226 0x1b6c22081af055a) (w 0xb7c12f801d0742 0x3cc0098c7e812f 0x5c40f6879318ea 0x25e00e82df012e)))) (q (q (q (w 0x148206dc165121d 0x1444c740dd89ae 0x234463c86171726 0x14842da827112ba) (w 0x1dcc579835f0e96 0x17ec2ff84770542 0xb9414e80990a56 0x25c06d825f0746)) (q (w 0x6ec0db81b3003a 0xabc48440518366 0x17540e98658812f 0xac28983f509ae) (w 0x116c308851f005e 0x1cb439085ff0bf6 0x354c1d182e5074a 0xef42c585a70b46))) (q (q (w 0x2162015c2a10ee6 0xbe0ca885d1aa6 0x64a04cc29d04b5 0x4b602880990a9a) (w 0x306441a80b91099 0x1442a6829d0012 0x24bc12f81d101d2 0x6d41d182e5025a)) (q (w 0x262004c12d125e 0xa942204051925e 0x11ec2234099814e 0x341c17680b987be) (w 0x83418685210292 0x24246b1895d0a62 0x14414e827110ca 0xd7c3d2874b0dda)))))) (q (q (q (q (q (w 0x212460c849a825b 0x18444ba86b28263 0x95c3dd860b1702 0x14d400482c906b2) (w 0x7401f835f0f4a 0x58402f815d014e 0x4b414e80010262 0x213427a8d1c8293)) (q (w 0x584000814902cb 0x4c4426412d825a 0x8e401a82c68263 0xa746b1812a806b) (w 0x5261388001109a 0x6bc2c68529006d 0x174c284850f03da 0x152a01bc2a10ee6))) (q (q (w 0xff41e38037037e 0xe945e8854d0c72 0x64e17685770aea 0x152c2ee830b00c5) (w 0xdf426b8407006e 0x18440c98d3d0a1a 0x20d44228d0705da 0x3a414e86271832)) (q (w 0x3ac1af87a50f06 0x17c04a8440806f 0x240968051006e 0x594000801d0292) (w 0x26000814902c2 0xde02f809902b9 0xda004c0090cc1 0x2201bc161003a)))) (q (q (q (w 0x18fc17640518cbe 0xa7466885310572 0x144458835f0dda 0xa7400084c880c7) (w 0xae204cc06300a2 0x323c24f80fd0172 0xc3c524830d030a 0x21a448682c90a62)) (q (w 0xd7c3d286ed053a 0x33ac04c806300a2 0x266031835f0dda 0x14740ea40b9925e) (w 0x186c36281570b56 0x34f40eb82ed0c3a 0xc8c0338d070ec2 0x350460c8835108a))) (q (q (w 0x173c14e862701b2 0x3a41af87a50dda 0xb2401b406781d6 0x1b6c0048067006f) (w 0x26400e80510742 0x127a033c0b90002 0xc3c18680fd0b12 0x21a4164853103fe)) (q (w 0x19c2a685cf053a 0x144004835f0dda 0xd7c3768ceb00c6 0x14a40f4406380c6) (w 0x1b140f7809d0d02 0xd3c31986110c3a 0x173c0c18d0703ae 0xa843b9835f0f4a))))) (q (q (q (q (w 0x20d442288510b22 0xa740438c191096 0x241af86ed0002 0x26031801d00a2) (w 0xe8403186db006d 0x15c23a40098012 0x8c3c182390936 0x20d4422883b0afe)) (q (w 0x2441c884d1092 0x32c0aa401d8002 0x2431c801d0032 0x122c41d401d8b0a) (w 0x137420b4037909a 0x221444b889b111a 0x24040cf40518012 0x61c22280230ae2))) (q (q (w 0x31fc08e82df02ba 0x3fc01b80510196 0x7629b8001003a 0x40048d8d1071) (w 0x15541b881de806f 0x225c44986830ada 0xdc1d18af30012 0x7600e8d8d003a)) (q (w 0x211433086390931 0x74000884d1092 0x8c056810c803b 0x64028c0cb088a) (w 0x6200ec009003a 0x31146a840578012 0x20e44268331057e 0x18e00e80010012)))) (q (q (q (w 0xb7c02b80cb0989 0x2ea200ec01d00c6 0x840b4406380be 0x76004801d0043) (w 0x19e00480010731 0xd5401e818d1085 0x8e40f6865f10a2 0x111401182690aca)) (q (w 0x441d8067003a 0x840338051006e 0x342c08e401d8012 0x1aa010c0cb00a6) (w 0x292011c01d0002 0x37a01bc01d0012 0xf62538037003a 0x2bd416b872f101d))) (q (q (w 0x7401e80fd0256 0x9ac1b4403d8046 0x32c02f832b057a 0xf401b8023088a) (w 0x5bc101822c8047 0x101c0b38445026e 0x5a4062801f05b6 0x34e431381610012)) (q (w 0x7e00080231a3e 0x240b4816100c5 0x6a200fc023003e 0x2441c8023888a) (w 0x5f201bc001003e 0x7441f842b0002 0xde00080370fa6 0x20e400f80230c4d)))))))) (q (q (q (q (q (q (q (w 0x601b80090002 0x15a01bc65f003d 0x16409180b1088a 0x57a00fc01f0002) (w 0xf61f280a700be 0x6c27380518226 0x14e02b801d0166 0x7600e874b1305)) (q (w 0x7c01b805306be 0x15643f5401f8002 0x18c0b44053919e 0x260b080010012) (w 0x33c166401f803e 0x15c028801a80af 0x40338113003e 0x19c0558474803f))) (q (q (w 0x7e00f80371492 0x7c01b80210039 0x24000806706be 0x3442004c2e90003) (w 0x7e6b1801d894e 0x6646b180410039 0x1bb40fe80d71a72 0x86000835f0e96)) (q (w 0x45411c8d3908e9 0xc0c184830b0282 0x198201bc00103fa 0x38c57a40218042) (w 0xdc3c182b70bba 0x411c8ca306be 0x4d42d183c3079e 0x4cc22281770b42)))) (q (q (q (w 0x401081fd0a6e 0x9bc3128660806f 0x8401b87630126 0x16da010c00103fa) (w 0xc7c26383dd0636 0x25c63c84e30a62 0x2194484882f121e 0x264c1af86ed112e)) (q (w 0x171432c40378766 0x13e469f89ef0dd6 0x408a832f0f36 0x69411c81468083) (w 0x7dc185832908ea 0x37432c40518002 0x14400083051022 0xd7c3a589ef0b8a))) (q (q (w 0x8e424e40518002 0x6b40a2813f01ca 0xe74241405784d2 0x224c44a80b7086e) (w 0x1c1c0a5842f10aa 0x3cc02b801b070a 0x7b41fe835f00a2 0xdc01083a10822)) (q (w 0x7b401086390082 0x101407a848680a3 0x73c5274057949e 0x23344ae85311726) (w 0x34fc2cb8c6680b3 0xcbc07b879b09f2 0x134a031c001022a 0x2441db82570caa))))) (q (q (q (q (w 0x162033c001098e 0x19c29e86830a56 0x1bb453a844d1a8e 0xe8c172835f0e96) (w 0x20fc092842e80cf 0x22bc25380011112 0x162043c3b31326 0x21c449886111e6)) (q (w 0x1bb403380f30602 0x140f6835f0e96 0x18c01b800100c6 0x8431c805101b6) (w 0x104031405183da 0x10601080511a72 0x1f6445783c70389 0xb2421b8893112a))) (q (q (w 0xd7c37682931ac6 0x14669c83b31326 0x34e4028801f0525 0xd7c376804101ae) (w 0x5d200fc0010042 0x225448985b90592 0x15a020c35f0f4a 0x150444d885110d2)) (q (w 0x4bc18a84c7175a 0xd7c3a5852b09c6 0x1ddc4c983a10822 0x233202bc3f10766) (w 0x15e02b890d07c2 0x132c263840101e9 0x213448b809709fa 0x225c43288fb11a2)))) (q (q (q (w 0x10441af874b00ae 0x7c33040578742 0x1664108000803f 0x2031c26d0001) (w 0x7f40004067864e 0x24608a8000810f 0x2049c1170001 0x44400040978602)) (q (w 0x27618180008133 0x2055c3070001 0xcbc00040ad860a 0x2de18480008167) (w 0x7ca05cc00904cd 0x9bc00040c58012 0x33e0fb80008197 0x206ec2fb0001))) (q (q (w 0xbfc00040df865a 0x3de31e800081eb 0x2070c0e10001 0x41400040ff9672) (w 0x4460b68000820b 0x2089c1e30001 0x2a1400040d781ae 0x45e55c8000822b)) (q (w 0x208ec2b70001 0x1eac00041258f0e 0x42608480008257 0x2096c0090649) (w 0x24073412f8492 0x4d6402800081cf 0x209bc1db0001 0xd8c000413f8392)))))) (q (q (q (q (q (w 0x5266518000828b 0x2099c1330001 0x664000409f813e 0x4e609c800082ab) (w 0x20abc2010001 0x302c00041658f36 0x5060a0800082cf 0x20b6c00909c1)) (q (w 0x208c00041438286 0x5d6418800082df 0x2038c0710001 0x58c000417d909e) (w 0x60e207800082c7 0x20bbc1770001 0x2204000417982f2 0x1160228000830f))) (q (q (w 0x20c6c1bd0001 0x1054000418b8316 0x6460c880008327 0x2044c0890001) (w 0x6740004195976e 0x66e0e580008333 0x2013c0270001 0x1f4000406180c2)) (q (w 0x36006800080fb 0x20cec0090415 0x24025400193a6 0x1ce00480728097) (w 0x692004c0090055 0x224089802b818e 0x14540798047018f 0x181432c41138e0e)))) (q (q (q (w 0x13e44f78d3f0432 0x67e04880b302ca 0x6b63a0864d0869 0x6b400d805508fd) (w 0x1c1c23f41ad8c72 0x3cc04b841d0036 0x104431c8535035a 0x5b400d41ad8742)) (q (w 0x225c0068d63105e 0xe141d0819f035a 0x206a0b6c021003e 0x19820d6c89b1302) (w 0x25c17e416d82da 0x1541c241b3883a 0xe1a02ac01b014a 0x6cc02a41b581c6))) (q (q (w 0x8429a801f02da 0x1a2409385e282db 0xe140898172824f 0x49c00d83a10822) (w 0x7c01085350c72 0x9a4063412782da 0xe120b9c1ad0122 0x60400d81730226)) (q (w 0xd7c1d0874b0822 0x5b400f80210a6a 0x34446494113824e 0xd7c3d284a7119a) (w 0x14d400687410c22 0x44c00f802100aa 0x44e185853080ab 0x35a093c8ff1135))))) (q (q (q (q (w 0x7c3308d39033e 0x63a00fc02100aa 0x1c41bc8a750176 0x189c6a08d3d0122) (w 0x840b480e91a72 0x11200fc01f00aa 0x14ac1cb404581f2 0x41c22682570bfe)) (q (w 0xe8c172880714ea 0x29c217806a80ab 0x1540798097057a 0x55a02ac44501b6) (w 0x1140a48055094e 0x13ca02ac01f0042 0xc2c06882bb057e 0x157a035c0ab100e))) (q (q (w 0x104402384070296 0x159206bc5650742 0x3cc06b82bf0562 0x522035c44500d6) (w 0x1140358157094e 0x156010801f00aa 0x1ae69c81650cc1 0x1ac06582770049)) (q (w 0xecc4c980eb0292 0x7c02a8d4101d2 0x107c026401f8042 0xe34231841b09a2) (w 0x960ee81468043 0x1bb43a585310359 0x940d2806706be 0xc2c00f81990cbe)))) (q (q (q (w 0xcd400d404d815a 0x1a0c04d889a80ab 0xd7c376811280d7 0xe8c172865f00d6) (w 0x2b40268a75089a 0x106a026c087003e 0x9a41c6809b829e 0x3e6251885081af)) (q (w 0x6b4089c707000a 0x1d2c20880d70036 0x7c32f835f0742 0x51e32f801e81af) (w 0x17b20a7c1b509cd 0x107c486891304c2 0x7b423080fd0946 0x3e20abc0e5010e))) (q (q (w 0x140ab801b0e0e 0x51c0a7812705c6 0x35c1d08411003e 0x13602680f30122) (w 0xa1c4e687b301d9 0x164c02a40d784d2 0x113423380d701f3 0x13420e801f097e)) (q (w 0x13a026c0870a6a 0x84076404f8176 0x1a0a010c21f0792 0xce42508c190e22) (w 0x17b420d823906e2 0xd7c37680fd083e 0x6c134808703da 0xedc0d185810042))))))) (q (q (q (q (q (q (w 0x9cc4e6865f0b96 0x9a410f83c9010e 0x7c0cc804d012e 0x184c682890c8043) (w 0x13ac17285ff0cbe 0x8453a844d0746 0x25c12b8087003e 0x113407c4021809a)) (q (w 0x4bc0128a750366 0x13404b80dd0042 0x8600f80870a6a 0x49a012c167157d) (w 0x244081865f05c6 0x136010801f00b2 0x2dc18580a90281 0x56c08140a9813a))) (q (q (w 0x8402680a900c6 0x101c0144021803e 0x7c04380298c4e 0x29d41bc818e809b) (w 0x1c405d83231a7a 0x34e43138d410122 0x840748169009a 0x44c0934021803e)) (q (w 0xad2026c3a10822 0xcdc08b818b088a 0x7d408e809d004a 0x21c08781450206) (w 0x2a60228020804b 0x6a412b8a9b0805 0xd7c3a58445020e 0x113432f83a305ca)))) (q (q (q (w 0x94403802514ea 0x32c095862a81af 0x14d406b80ed8cbe 0x184c22440d7804a) (w 0x29d432f844d01b2 0x35c0758d410a56 0x9429a80a901da 0xaf2012c021003e)) (q (w 0x40c04b844501ca 0x139a054c021004a 0x34e40548123028e 0x7c01280450122) (w 0x194c099401f8042 0x622010c537026e 0x84012c26919fe 0x172400d40a9803e))) (q (q (w 0xdc41d28bd1071a 0x8405480c10f26 0x2cc02840a9803e 0x8601080a90156) (w 0x2cc19d801d006d 0x18e41d086f70616 0x2940278384803b 0x89452040378036)) (q (w 0x1b84058804f802a 0x2b412b803700a3 0x14dc08281ed003a 0xf4200ec01f0042) (w 0xce46b18d110852 0xd7c37b801d0472 0x360a00ec0210742 0x3ac69e8d411aa6))))) (q (q (q (q (w 0xecc3bb81ed003a 0x7c29b8021020a 0x14c444b401d80b2 0x198201bc0390043) (w 0x129c03d401d803a 0xe61d182e50fae 0x169c44d802d0259 0xe413d81970b4a)) (q (w 0x1bdc02b803704f2 0x10404185410742 0x223407f82b8805b 0xe8437b830b0a62) (w 0x6c388847e806f 0x1e4c2c78371071a 0xdc0978269036a 0x1c00d40398c72))) (q (q (w 0x213444b8d63001a 0xe604383a10072 0x189c05981b5025d 0x7c01c40419a72) (w 0x69201cc01d0082 0x2ac08680df0142 0x1a201cc0390112 0x1f8c3f287df02b2)) (q (w 0x163c67c87d50fb2 0x10dc05083a1036a 0x1061af8037025e 0x2e4c00d87c100a9) (w 0x234400680331442 0x219447d884d11de 0x104400e801f0082 0x2f441af874b0742)))) (q (q (q (w 0xa4200ec039074a 0x34f46a08d83068e 0x7c00e80e901d6 0xda00ec0870072) (w 0x2ac00f80b31a72 0x232200ec661003a 0x8e401240378442 0x106043803992ba)) (q (w 0x224c34180d50295 0x264c1d084111072 0x21c07980410766 0x10401c88968083) (w 0x10600e801f010e 0x33400d80bb08fd 0x167a02ac42f014e 0x154006c897001a))) (q (q (w 0x10440798639070a 0x106020801d0742 0x1982006c00d1099 0x10c0a640418082) (w 0x4c404380bb0e22 0x104402080e902d2 0x74079801f0742 0x43405e8cfe8083)) (q (w 0x5404d40438206 0x56020810d04d2 0x4c2015c0630055 0x5a40748d8307f6) (w 0x6ac015809c80ab 0x34e431380b3078e 0x6bc2b6806c8057 0x9a40888d410522)))))) (q (q (q (q (q (w 0xae01581770a52 0x154015801f0085 0x5600f8041002a 0x224c4468d531111) (w 0x184426b86588057 0x174c2ea863108b2 0x1062d1835f0f4a 0x24244778d5311a1)) (q (w 0x257416480408087 0x36c041802b0086 0x7b404380f5005a 0x7c1d98777003a) (w 0x13c2b2402d802a 0x10340a5801b008e 0xe9439683a10822 0x10e4ae88388083))) (q (q (w 0x3cc08182390082 0x5429b8105005a 0x292016c01f003a 0xe84208800d04e2) (w 0x74079802d002a 0xde43888070801b 0x3a46a08d3d0c4e 0x54006801d82d2)) (q (w 0xc4047819c801b 0x21c02c40158a56 0xc629b8104805b 0xe8416486f702a9) (w 0x1fa027c89b0083 0x3432f804f0082 0x340438029003e 0x13e32f800c8053)))) (q (q (q (w 0xe600f80290071 0x15644683551135 0x189c00f804f0072 0xc72006c00d0646) (w 0x14c429584fd18f2 0x239c47588ed11e2 0x1bdc44688c710ba 0x264c1af874b0742)) (q (w 0x14400d40398766 0xb244ae8239000e 0x1b0c06240078742 0xcc27e84850412) (w 0x222444d86130056 0xe4003888f112a 0xd7c3a583a10822 0x12d2003c3b30eee))) (q (q (w 0x20fc52884fd18f2 0x20d4422884910a2 0xd7c3a580071072 0x7c02783b31326) (w 0x1d92003c029001a 0x1b3c05a81b10172 0xec1a5804b063a 0x23c4164853109fa)) (q (w 0x231c42e88e711d6 0x1d2c1d086db0dee 0x564039402b86be 0x244c46a83bd011e) (w 0x1b6c4348903121a 0x14c410683550742 0xe8437b82c912ba 0xae2015c0550056))))) (q (q (q (q (w 0x13c003802b186a 0x74014800d003e 0x360228007801a 0x7600f8537020a) (w 0x7409a807d0235 0x76003801f010e 0x12ba014c1fb0291 0xae06884ad0e52)) (q (w 0x5201dc13d1189 0xdc4015803b077a 0x1044295802f175a 0x264c1d287210742) (w 0x52401b83b30eee 0xa41cb835f0f06 0x210412b8106802b 0x20fc52882770012))) (q (q (w 0x36c01480151092 0x260a483b31326 0x544678d15149d 0xd7c3a5800900de) (w 0x9dc69e40098292 0x2407480eb1a82 0x261d989930292 0x5646385590fc5)) (q (w 0xee2014c8590075 0x108c205852508a6 0xcc5c9808f07aa 0xa41de808b1442) (w 0x10440648053002a 0x1ddc1af874b0742 0x561d182e50766 0x41c02881dd0239)))) (q (q (q (w 0x540ec4029831a 0x8c31380230052 0x74003801f0012 0x41c0c34009801a) (w 0x7429a80090196 0xb2003c007003e 0xb0c3a740098126 0x6426884d70a42)) (q (w 0x6c63f80a70022 0x201c003819b0126 0x1c0cd80090126 0x5845b38806801b) (w 0x66c0498009001a 0x1dc0ae4009800e 0x27c3d1818b04aa 0xb7c10e85e502c6))) (q (q (w 0x21c09980310252 0x257400c400d8a6e 0x2400680250472 0x10ec4684015800e) (w 0x2941388333072e 0x760cd801b0cbe 0x23200fc3551225 0xee403a8151030a)) (q (w 0x1154035801f077a 0x6c00e80810072 0xb941af874b13f6 0x540cd800d0746) (w 0x3ba00ac0070012 0x12a200ec2df0ce6 0x6543598d130876 0x7400d8161000e))))))))) (q (q (q (q (q (q (w 0x66c006801502c2 0x6a004c0070012 0x1c049819b007a 0x3600380931732) (w 0x5600380410031 0x7629a80970f75 0x3bc0cd801318fe 0x24006801502e2)) (q (w 0x13b4056401f800e 0x57c67881c104ae 0x292011c05f017e 0x7c01180258cbe) (w 0x9c41444029800e 0x2f4427780790e5e 0xa404c801d074a 0x240cd801b004a))) (q (q (w 0x1c00a801f001a 0x5601180068013 0x5404c81510571 0x1c00680090032) (w 0x1a004c0070376 0x40a003c00902f2 0x1f3430540098436 0x24469c400d81ba)) (q (w 0x33c0da81a4802b 0x38c061811c8033 0x7e14b8006803b 0x8e29c8153000d) (w 0x9743f14025827e 0xa63f883d70fbe 0x1bdc010803508e9 0x1c056830b0742)))) (q (q (q (w 0x1fac0c980288043 0x152c12180190fe2 0x5a418581ed0592 0xecc3bb835f0f6e) (w 0x43158529027e 0x60568d3900ce 0x19c00080191ae5 0x9405680211a72)) (q (w 0x8a000c0b7003e 0x189c0f04021810e 0x8403182970032 0x164011c001000e) (w 0xa604a83c2804b 0x2601180090155 0x31c080800f03c9 0x40318009034a))) (q (q (w 0x60118007004a 0x223440d80fb0445 0x20e444a889b1112 0x8e07387d28013) (w 0x4012c53902f5 0xae02c8087000e 0xb60008065000d 0x17a4057837105a5)) (q (w 0x2ec173804701c2 0xbc251889a805f 0x2c7432f8061000a 0x1600d80ad0616) (w 0xbe02d800f01a5 0x1134233800d000a 0x1c32f8a7505fa 0x2b4043802d0002))))) (q (q (q (q (w 0xbc0d240058056 0x261ed8008801b 0x1400480670019 0x1c32f80ad0616) (w 0xb406780870002 0x374017812e800b 0x19c00c4009800e 0x2b40028d390c4e)) (q (w 0x16000802b0012 0x14044815b0051 0x10a000c0070002 0x92002c58f0092) (w 0x260038021010e 0x860038065003d 0x29c0a58047002d 0x141d2842f0cfa))) (q (q (w 0x25408f839103d6 0x16003800101e6 0x6c05284ab0709 0x8400080f3000a) (w 0x47c2f480e0800b 0x6a00bc17b1132 0x3cc0488017009a 0x24002865f0002)) (q (w 0xafc24f4017800e 0x123456186010536 0x15ec2f4811901c2 0xbc08f81a50ad6) (w 0x25c07a80cf02f6 0x1c00480050002 0x9600b80010236 0x210c41f8c350045)))) (q (q (q (w 0x6a42788835177a 0x40798121012a 0x24002865f0042 0x9400d8017000e) (w 0x197c012801b009a 0x5e00080f3000a 0x360c69e808518dd 0xecc3bb803f01d6)) (q (w 0x5404b81ed003e 0x21c00480170002 0x40d486268003 0x60038017012a) (w 0x3c004c5e9015d 0x5e08180950aca 0x159c170893f01e1 0xc0bf890103ca))) (q (q (w 0x1594203800b001e 0x140b08103012a 0x1a001c001000e 0x60008003002e) (w 0x2ac10d81090561 0x14e408880870786 0x1c000824d00ba 0x159c2b584a48007)) (q (w 0x3c15f862715ea 0x43400181390576 0xf0c0c88239003a 0x93429c80870222) (w 0x1c000805d0292 0x4540b783688007 0x12ea002c24d024a 0x160c1b2846b002a)))))) (q (q (q (q (w 0x143c0be85670516 0x140b7817506d2 0x32c09282bf020e 0x1c000824d0006) (w 0xfdc00981828007 0x21c06785390ac6 0x160038001049a 0x7d416581091265)) (q (w 0x93400283c30286 0x1600380010006 0x3dc0ba800901c9 0x41268003000a) (w 0x642b24001800e 0xe0038095080e 0x4ea002c01118fd 0x260008007019e))) (q (q (w 0x4c204816103c1 0x3840d2800303ca 0x4ec14b815300be 0xe00080070012) (w 0x1bb411c81bb0215 0x384480872f06be 0xc09d815300be 0x340a001c001000e)) (q (w 0x28a004c161177e 0x1c01381a70342 0x2e00180010336 0xc00380cf0019) (w 0x3600380010276 0x13cc678872f0a15 0x141d289d90616 0x19c03182990c1a)))) (q (q (w 0x66c00d81a3025e 0x4005865f001a 0x4bc03380090006 0x340d180010016) (w 0x340c0b583a4800b 0x26404a80650352 0x6c001865f000a 0x5e4000819b000e)) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h23 h32 h44 h48 h55 h59 h60 h61 h67 h95 h96 h97 h112 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457767 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3928,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R (R Z1072 u69 69) u81 81),Z1962,Z2946⟩,⟨⟨Z404,(R Z4031 u23 23),Z404,Z404⟩,(R u18 Z1303 18),(R u98 Z2145 98),Z3341⟩,⟨⟨Z630,Z4148,Z630,Z630⟩,Z1490,(R Z2377 u112 112),Z3637⟩,⟨(R u48 (R u32 Z796 32) 48),Z1778,(R Z2697 u124 124),Z3823⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3949,(R u67 Z175 67),(R u67 Z175 67)⟩,(R u82 Z1121 82),(R u48 Z2013 48),Z2990⟩,⟨⟨Z498,Z4054,Z498,Z498⟩,Z1346,Z2198,Z3462⟩,⟨Z671,(R u32 Z1515 32),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3686⟩,⟨(R u82 Z906 82),(R Z1824 u44 44),(R (R Z2752 u119 119) u125 125),Z3849⟩⟩,⟨⟨⟨Z288,Z3970,Z288,Z288⟩,(R u32 Z1200 32),Z2044,Z3197⟩,⟨⟨Z544,Z4097,Z544,Z544⟩,(R u32 Z1395 32),(R Z2297 u61 61),Z3524⟩,⟨Z723,(R u63 Z1572 63),(R u34 (R u18 Z2560 18) 34),Z3739⟩,⟨(R u67 Z953 67),Z1868,Z2788,Z3880⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4005,(R u67 Z344 67),(R u67 Z344 67)⟩,Z1251,Z2089,(R u128 (R (R (R Z3316 u96 96) u112 112) u124 124) 128)⟩,⟨⟨Z606,Z4120,Z606,Z606⟩,(R (R Z1442 u96 96) u124 124),Z2337,Z3593⟩,⟨Z777,(R u34 (R Z1729 u2 2) 34),(R (R Z2641 u119 119) u123 123),Z3784⟩,⟨(R u82 Z1000 82),(R u34 Z1917 34),Z2898,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3933,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u18 Z1081 18),(R Z1982 u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z415 1),Z4038,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1311,(R u98 Z2154 98),Z3395⟩,⟨⟨Z634,Z4154,Z634,Z634⟩,(R (R Z1499 u95 95) u125 125),(R u63 (R u48 Z2385 48) 63),Z3644⟩,⟨Z808,(R u67 Z1782 67),Z2707,Z3830⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3954,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1161,(R u48 Z2019 48),(R Z3015 u124 124)⟩,⟨⟨Z513,Z4059,Z513,Z513⟩,(R Z1364 u59 59),(R (R Z2217 u111 111) u123 123),Z3488⟩,⟨Z694,Z1533,Z2488,Z3703⟩,⟨(R u82 Z912 82),(R u98 Z1836 98),Z2761,Z3860⟩⟩,⟨⟨⟨Z302,Z3975,Z302,Z302⟩,Z1212,(R Z2058 u112 112),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z548,Z4106,Z548,Z548⟩,(R u60 (R u32 Z1401 32) 60),Z2309,Z3553⟩,⟨Z747,(R u32 Z1617 32),(R u98 (R u82 Z2586 82) 98),Z3756⟩,⟨(R u67 Z963 67),Z1880,Z2802,Z3884⟩⟩,⟨⟨⟨Z362,Z4015,Z362,Z362⟩,Z1262,Z2102,Z3320⟩,⟨⟨Z612,Z4126,Z612,Z612⟩,Z1447,(R u48 Z2343 48),Z3602⟩,⟨(R u32 Z783 32),(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3791⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),(R u128 Z2903 128),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3937,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u18 Z1094 18),Z1988,Z2965⟩,⟨⟨(R u1 Z423 1),Z4043,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1323 82),(R u98 Z2163 98),Z3424⟩,⟨⟨Z647,Z4159,Z647,Z647⟩,(R u32 Z1503 32),(R u63 Z2394 63),Z3663⟩,⟨(R (R Z829 u96 96) u112 112),(R u67 Z1792 67),(R Z2725 u61 61),Z3835⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3958,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1178 u119 119),(R u48 Z2026 48),(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨⟨Z519,Z4064,Z519,Z519⟩,Z1375,Z2253,Z3495⟩,⟨Z704,Z1545,Z2513,Z3719⟩,⟨Z926,(R u98 Z1840 98),Z2773,Z3864⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u23 23),Z3980,(R (R Z323 u3 3) u23 23),(R (R Z323 u3 3) u23 23)⟩,Z1224,Z2067,(R u128 Z3217 128)⟩,⟨⟨(R u67 Z558 67),Z4110,(R u67 Z558 67),(R u67 Z558 67)⟩,(R u60 (R u32 Z1407 32) 60),(R (R Z2325 u111 111) u125 125),Z3564⟩,⟨Z751,(R (R u32 Z1629 32) u64 64),Z2598,Z3761⟩,⟨(R u18 Z973 18),(R (R Z1900 u69 69) u97 97),Z2871,Z3896⟩⟩,⟨⟨⟨Z391,(R Z4022 u23 23),Z391,Z391⟩,(R (R Z1282 u73 73) u81 81),(R (R Z2116 u73 73) u97 97),Z3325⟩,⟨⟨Z616,Z4132,Z616,Z616⟩,(R Z1469 u61 61),Z2361,Z3616⟩,⟨(R u48 (R u32 Z787 32) 48),Z1746,(R u60 Z2655 60),Z3801⟩,⟨Z1043,(R u98 Z1943 98),Z2920,Z3917⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z3943 u23 23),Z158,Z158⟩,(R u82 Z1109 82),(R (R Z2008 u111 111) u119 119),Z2971⟩,⟨⟨Z469,Z4047,Z469,Z469⟩,(R u82 Z1332 82),(R (R Z2191 u44 44) u59 59),Z3439⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4166,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1510,(R u63 Z2401 63),Z3680⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1803 34),Z2745,Z3841⟩⟩,⟨⟨⟨Z251,Z3964,Z251,Z251⟩,Z1182,Z2034,Z3177⟩,⟨⟨Z528,Z4088,Z528,Z528⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2274 u112 112) u124 124),Z3503⟩,⟨Z719,(R u63 (R u32 Z1557 32) 63),(R (R Z2539 u81 81) u97 97),Z3733⟩,⟨(R u67 Z949 67),Z1854,Z2781,Z3874⟩⟩,⟨⟨⟨Z334,Z3993,Z334,Z334⟩,Z1236,Z2080,(R Z3228 u125 125)⟩,⟨⟨(R Z588 u44 44),Z4116,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u60 Z1414 60),(R u48 Z2330 48),Z3578⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),(R (R Z2880 u55 55) u64 64),Z3901⟩⟩,⟨⟨⟨Z400,(R Z4027 u23 23),Z400,Z400⟩,(R u18 Z1290 18),(R u34 Z2126 34),Z3333⟩,⟨⟨Z621,Z4144,Z621,Z621⟩,(R Z1473 u61 61),Z2365,Z3620⟩,⟨(R u48 Z792 48),Z1763,Z2670,Z3810⟩,⟨Z1053,(R u98 Z1950 98),(R (R Z2933 u59 59) u61 61),(R Z3922 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3929,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R (R Z1074 u69 69) u81 81),Z1965,Z2947⟩,⟨⟨(R u1 Z408 1),(R Z4033 u23 23),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1305 18),(R u98 Z2148 98),Z3352⟩,⟨⟨Z631,Z4151,Z631,Z631⟩,(R (R Z1495 u95 95) u125 125),(R Z2378 u112 112),Z3639⟩,⟨(R u48 (R u32 Z797 32) 48),(R u67 Z1779 67),(R Z2699 u124 124),Z3826⟩⟩,⟨⟨⟨Z184,Z3950,Z184,Z184⟩,Z1126,Z2014,Z2997⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4055,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1349,Z2200,Z3463⟩,⟨Z674,(R u32 Z1516 32),(R (R u48 Z2459 48) u64 64),Z3688⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),Z2753,Z3854⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3971,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u32 Z1202 32),Z2047,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z545,Z4101,Z545,Z545⟩,(R u60 Z1398 60),(R Z2299 u61 61),Z3525⟩,⟨Z724,(R u32 Z1608 32),(R u34 (R u18 Z2561 18) 34),Z3741⟩,⟨(R u67 Z960 67),Z1874,Z2789,Z3881⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4007,(R u67 Z345 67),(R u67 Z345 67)⟩,Z1256,Z2091,Z3317⟩,⟨⟨Z607,Z4121,Z607,Z607⟩,(R (R Z1443 u96 96) u124 124),Z2339,Z3594⟩,⟨Z778,(R u98 Z1735 98),(R (R Z2642 u119 119) u123 123),Z3786⟩,⟨(R u82 Z1007 82),(R u34 Z1922 34),(R u128 Z2899 128),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3934,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u18 Z1083 18),(R Z1983 u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4039,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1316 82),(R u98 Z2157 98),Z3399⟩,⟨⟨Z637,Z4155,Z637,Z637⟩,Z1500,(R u63 (R u48 Z2388 48) 63),Z3649⟩,⟨Z814,Z1789,(R (R Z2721 u55 55) u61 61),Z3831⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3955,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1167,(R u48 Z2020 48),(R Z3017 u124 124)⟩,⟨⟨Z515,Z4060,Z515,Z515⟩,(R Z1366 u59 59),(R (R Z2219 u111 111) u123 123),Z3489⟩,⟨Z695,Z1534,Z2499,Z3706⟩,⟨(R u82 Z914 82),(R u98 Z1837 98),Z2762,Z3861⟩⟩,⟨⟨⟨Z309,Z3976,Z309,Z309⟩,Z1214,(R Z2063 u112 112),(R u128 Z3214 128)⟩,⟨⟨(R u67 Z555 67),Z4107,(R u67 Z555 67),(R u67 Z555 67)⟩,(R u60 Z1403 60),Z2311,Z3559⟩,⟨Z748,(R u32 Z1618 32),(R u98 (R u82 Z2587 82) 98),Z3758⟩,⟨Z970,Z1881,Z2804,Z3885⟩⟩,⟨⟨⟨Z377,(R Z4017 u23 23),Z377,Z377⟩,Z1265,(R (R Z2112 u73 73) u97 97),Z3321⟩,⟨⟨Z613,Z4127,Z613,Z613⟩,Z1452,(R u48 Z2344 48),Z3613⟩,⟨(R u48 Z784 48),(R u98 Z1740 98),Z2647,Z3794⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),(R u128 Z2905 128),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3939,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R u82 Z1103 82),Z1997,(R u60 Z2966 60)⟩,⟨⟨(R u1 Z424 1),Z4044,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1325 82),Z2166,Z3432⟩,⟨⟨Z648,Z4161,Z648,Z648⟩,(R u32 Z1504 32),(R u63 Z2396 63),Z3665⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,(R (R Z2726 u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3960,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1179 u95 95) u119 119),(R u48 Z2028 48),(R (R u60 (R (R Z3094 u44 44) u59 59) 60) u64 64)⟩,⟨⟨Z522,Z4079,Z522,Z522⟩,Z1381,Z2258,Z3496⟩,⟨Z706,Z1546,Z2525,Z3721⟩,⟨(R (R Z938 u3 3) u23 23),(R u98 Z1841 98),Z2776,Z3866⟩⟩,⟨⟨⟨(R u67 Z331 67),(R Z3981 u23 23),(R u67 Z331 67),(R u67 Z331 67)⟩,Z1227,Z2070,(R u128 Z3218 128)⟩,⟨⟨Z565,Z4111,Z565,Z565⟩,(R u32 Z1411 32),(R (R Z2326 u111 111) u125 125),Z3572⟩,⟨Z752,(R (R u32 Z1630 32) u64 64),Z2604,Z3762⟩,⟨(R u18 Z981 18),(R (R Z1901 u69 69) u97 97),Z2872,Z3897⟩⟩,⟨⟨⟨Z395,(R Z4023 u23 23),Z395,Z395⟩,(R (R Z1285 u73 73) u81 81),Z2117,Z3326⟩,⟨⟨Z618,Z4141,Z618,Z618⟩,(R Z1470 u61 61),Z2362,Z3617⟩,⟨(R u32 Z789 32),Z1751,(R u60 Z2656 60),Z3803⟩,⟨(R Z1044 u23 23),(R u98 Z1944 98),Z2921,Z3918⟩⟩⟩,⟨⟨⟨⟨Z159,Z3944,Z159,Z159⟩,(R u82 Z1113 82),(R (R Z2009 u111 111) u119 119),(R u60 Z2977 60)⟩,⟨⟨(R Z483 u2 2),Z4049,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1337,(R (R Z2193 u44 44) u59 59),Z3445⟩,⟨(R (R Z666 u69 69) u73 73),(R u32 Z1512 32),(R u63 Z2402 63),Z3682⟩,⟨(R u18 Z890 18),(R u34 Z1811 34),(R (R Z2747 u119 119) u125 125),Z3842⟩⟩,⟨⟨⟨Z261,Z3965,Z261,Z261⟩,(R u32 Z1196 32),Z2040,Z3194⟩,⟨⟨Z531,Z4091,Z531,Z531⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2275 u112 112) u124 124),Z3505⟩,⟨Z720,(R u63 (R u32 Z1560 32) 63),Z2541,Z3735⟩,⟨Z950,Z1861,Z2782,Z3875⟩⟩,⟨⟨⟨Z335,Z3995,Z335,Z335⟩,Z1241,Z2083,(R u63 Z3246 63)⟩,⟨⟨(R Z590 u44 44),Z4117,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1423,(R u48 Z2331 48),Z3579⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),(R (R Z2620 u55 55) u59 59),Z3767⟩,⟨(R u18 Z986 18),(R u34 Z1910 34),(R (R Z2881 u55 55) u64 64),Z3902⟩⟩,⟨⟨⟨Z401,(R Z4028 u23 23),Z401,Z401⟩,(R u18 Z1293 18),(R u34 Z2134 34),Z3335⟩,⟨⟨Z622,Z4145,Z622,Z622⟩,Z1478,Z2374,Z3632⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z1768 u3 3),Z2679,Z3813⟩,⟨Z1058,Z1955,(R (R Z2934 u59 59) u61 61),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3930,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1076,Z1971,Z2948⟩,⟨⟨(R u1 Z411 1),Z4034,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1306 18),(R u98 Z2151 98),Z3384⟩,⟨⟨Z632,Z4152,Z632,Z632⟩,(R (R Z1496 u95 95) u125 125),(R Z2379 u112 112),Z3641⟩,⟨Z804,Z1780,Z2700,Z3828⟩⟩,⟨⟨⟨Z185,Z3951,Z185,Z185⟩,Z1156,(R u48 Z2016 48),Z2998⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4057,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1358,Z2205,Z3465⟩,⟨Z675,Z1525,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3692⟩,⟨(R u82 Z909 82),(R u98 Z1827 98),Z2755,Z3858⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3973,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R Z1205 u23 23),Z2053,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u67 Z546 67),Z4103,(R u67 Z546 67),(R u67 Z546 67)⟩,(R u32 Z1399 32),(R Z2300 u61 61),Z3546⟩,⟨Z729,(R u32 Z1611 32),(R u98 (R u82 Z2577 82) 98),Z3745⟩,⟨Z961,Z1875,Z2800,Z3882⟩⟩,⟨⟨⟨Z346,Z4009,Z346,Z346⟩,Z1259,Z2093,Z3318⟩,⟨⟨Z609,Z4123,Z609,Z609⟩,(R (R Z1445 u96 96) u124 124),(R u48 Z2341 48),Z3595⟩,⟨(R u32 Z780 32),(R u98 Z1736 98),(R Z2644 u123 123),Z3787⟩,⟨(R u82 Z1009 82),Z1929,(R u128 Z2900 128),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3935,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u18 Z1087 18),(R Z1984 u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4040,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1319 82),(R u98 Z2158 98),Z3412⟩,⟨⟨Z639,Z4157,Z639,Z639⟩,(R u32 Z1501 32),(R u63 (R u48 Z2390 48) 63),Z3654⟩,⟨(R (R Z826 u96 96) u112 112),(R u67 Z1790 67),(R (R Z2722 u55 55) u61 61),Z3832⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3956,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1176 u95 95),Z2021,(R u60 Z3086 60)⟩,⟨⟨Z516,Z4061,Z516,Z516⟩,(R Z1367 u59 59),(R (R Z2221 u111 111) u123 123),Z3491⟩,⟨Z701,Z1535,Z2511,Z3716⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1838 98),Z2767,Z3862⟩⟩,⟨⟨⟨Z315,Z3977,Z315,Z315⟩,Z1215,Z2064,(R u128 Z3215 128)⟩,⟨⟨(R u67 Z556 67),Z4108,(R u67 Z556 67),(R u67 Z556 67)⟩,(R u60 Z1404 60),Z2320,Z3560⟩,⟨Z749,(R u32 Z1623 32),Z2594,Z3759⟩,⟨(R u18 Z971 18),Z1886,Z2805,Z3886⟩⟩,⟨⟨⟨Z379,(R Z4018 u23 23),Z379,Z379⟩,Z1268,(R (R Z2114 u73 73) u97 97),Z3323⟩,⟨⟨Z614,Z4128,Z614,Z614⟩,Z1453,(R u48 Z2345 48),Z3614⟩,⟨(R u32 Z785 32),(R u98 Z1742 98),(R u60 Z2652 60),Z3799⟩,⟨Z1023,(R u98 Z1938 98),(R Z2908 u119 119),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3940,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u82 Z1107 82),(R (R Z2005 u111 111) u119 119),(R u60 Z2968 60)⟩,⟨⟨(R u1 Z426 1),Z4045,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1328 82),Z2170,Z3434⟩,⟨⟨Z654,Z4162,Z654,Z654⟩,Z1507,(R u63 Z2398 63),Z3670⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),Z2732,Z3839⟩⟩,⟨⟨⟨Z247,Z3961,Z247,Z247⟩,(R (R Z1180 u95 95) u119 119),(R u48 Z2029 48),(R (R u60 (R (R Z3096 u44 44) u59 59) 60) u64 64)⟩,⟨⟨Z524,Z4081,Z524,Z524⟩,(R Z1388 u95 95),(R (R Z2270 u112 112) u124 124),Z3498⟩,⟨Z713,(R Z1548 u96 96),(R (R Z2537 u81 81) u97 97),Z3722⟩,⟨(R (R Z940 u3 3) u23 23),Z1850,Z2778,Z3868⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3983,(R u67 Z332 67),(R u67 Z332 67)⟩,(R Z1234 u96 96),Z2076,(R u128 Z3219 128)⟩,⟨⟨Z571,Z4113,Z571,Z571⟩,(R u60 (R u32 Z1412 32) 60),(R (R Z2328 u111 111) u125 125),Z3574⟩,⟨(R Z771 u95 95),(R (R u32 Z1631 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3763⟩,⟨(R u18 Z982 18),(R (R Z1903 u69 69) u97 97),Z2875,Z3898⟩⟩,⟨⟨⟨Z397,(R Z4024 u23 23),Z397,Z397⟩,(R (R Z1286 u73 73) u81 81),(R u34 Z2122 34),Z3327⟩,⟨⟨Z619,Z4142,Z619,Z619⟩,(R Z1471 u61 61),Z2363,Z3618⟩,⟨(R u48 Z790 48),Z1752,(R u60 Z2664 60),Z3805⟩,⟨(R Z1046 u23 23),(R u98 Z1948 98),Z2922,Z3919⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3945,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u82 Z1115 82),(R (R Z2010 u111 111) u119 119),(R u60 Z2978 60)⟩,⟨⟨(R Z484 u2 2),Z4051,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1341,(R (R Z2195 u44 44) u59 59),Z3458⟩,⟨(R (R Z669 u69 69) u73 73),(R u32 Z1513 32),(R u48 Z2450 48),Z3683⟩,⟨(R u18 Z891 18),(R u34 Z1812 34),(R (R Z2748 u119 119) u125 125),Z3847⟩⟩,⟨⟨⟨Z262,Z3967,Z262,Z262⟩,(R u32 Z1197 32),Z2041,Z3195⟩,⟨⟨(R Z536 u3 3),Z4093,(R Z536 u3 3),(R Z536 u3 3)⟩,(R (R Z1393 u95 95) u123 123),Z2276,Z3506⟩,⟨Z721,(R u63 (R u32 Z1563 32) 63),(R u34 (R u18 Z2551 18) 34),Z3737⟩,⟨(R u67 Z951 67),Z1866,Z2783,Z3876⟩⟩,⟨⟨⟨Z336,Z3997,Z336,Z336⟩,Z1247,Z2086,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z598,Z4118,Z598,Z598⟩,Z1428,(R u48 Z2332 48),Z3589⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2630,Z3773⟩,⟨(R u82 Z997 82),(R u34 Z1911 34),(R (R Z2883 u55 55) u64 64),Z3904⟩⟩,⟨⟨⟨Z402,(R Z4029 u23 23),Z402,Z402⟩,(R u18 Z1297 18),(R u34 Z2135 34),Z3337⟩,⟨⟨Z625,Z4146,Z625,Z625⟩,Z1479,Z2375,Z3633⟩,⟨(R u32 Z794 32),(R Z1769 u3 3),Z2680,Z3816⟩,⟨Z1064,Z1958,(R (R Z2935 u59 59) u61 61),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3932,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u18 Z1077 18),(R Z1979 u55 55),Z2958⟩,⟨⟨(R u1 Z414 1),Z4036,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1308 18),(R u98 Z2152 98),Z3385⟩,⟨⟨Z633,Z4153,Z633,Z633⟩,(R (R Z1497 u95 95) u125 125),(R Z2381 u112 112),Z3642⟩,⟨Z805,(R u67 Z1781 67),Z2706,Z3829⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3953,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1158,Z2017,Z3001⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,(R Z1363 u59 59),Z2211,Z3467⟩,⟨Z690,Z1532,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3697⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),Z2757,Z3859⟩⟩,⟨⟨⟨Z300,Z3974,Z300,Z300⟩,Z1211,Z2056,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u67 Z547 67),Z4104,(R u67 Z547 67),(R u67 Z547 67)⟩,(R u32 Z1400 32),(R Z2302 u61 61),Z3547⟩,⟨Z735,(R u32 Z1612 32),(R u98 (R u82 Z2583 82) 98),Z3749⟩,⟨(R u67 Z962 67),Z1877,Z2801,Z3883⟩⟩,⟨⟨⟨Z353,Z4011,Z353,Z353⟩,Z1260,Z2096,Z3319⟩,⟨⟨Z610,Z4125,Z610,Z610⟩,(R (R Z1446 u96 96) u124 124),(R u48 Z2342 48),Z3596⟩,⟨(R u48 Z781 48),(R u98 Z1737 98),(R (R Z2645 u119 119) u123 123),Z3789⟩,⟨(R u82 Z1010 82),(R u98 Z1932 98),(R u128 Z2902 128),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3936,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R u18 Z1089 18),Z1985,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),Z4042,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1322 82),(R u98 Z2160 98),Z3417⟩,⟨⟨Z643,Z4158,Z643,Z643⟩,(R u32 Z1502 32),(R u63 (R u48 Z2392 48) 63),Z3661⟩,⟨(R (R Z828 u96 96) u112 112),(R u67 Z1791 67),(R (R Z2724 u55 55) u61 61),Z3833⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3957,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1177 u95 95) u119 119),(R u48 Z2025 48),(R (R u60 (R (R Z3092 u44 44) u59 59) 60) u64 64)⟩,⟨⟨Z518,Z4062,Z518,Z518⟩,Z1370,(R (R Z2222 u111 111) u123 123),Z3493⟩,⟨Z703,Z1536,Z2512,Z3718⟩,⟨Z917,(R u98 Z1839 98),Z2768,Z3863⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u23 23),Z3978,(R (R Z321 u3 3) u23 23),(R (R Z321 u3 3) u23 23)⟩,Z1218,Z2065,(R u128 Z3216 128)⟩,⟨⟨Z557,Z4109,Z557,Z557⟩,(R u32 Z1406 32),(R (R Z2323 u111 111) u125 125),Z3561⟩,⟨Z750,(R (R u32 Z1628 32) u64 64),Z2597,Z3760⟩,⟨(R u18 Z972 18),Z1892,Z2859,Z3895⟩⟩,⟨⟨⟨Z389,(R Z4020 u23 23),Z389,Z389⟩,Z1274,(R (R Z2115 u73 73) u97 97),Z3324⟩,⟨⟨Z615,Z4129,Z615,Z615⟩,Z1464,Z2354,Z3615⟩,⟨(R u48 Z786 48),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2653,Z3800⟩,⟨Z1032,(R u98 Z1942 98),Z2912,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3941,(R u67 Z139 67),(R u67 Z139 67)⟩,(R u82 Z1108 82),(R Z2006 u111 111),(R u60 Z2969 60)⟩,⟨⟨Z460,Z4046,Z460,Z460⟩,(R u82 Z1329 82),Z2185,Z3437⟩,⟨⟨Z660,Z4164,Z660,Z660⟩,Z1509,(R u63 Z2399 63),Z3672⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),Z2736,Z3840⟩⟩,⟨⟨⟨Z249,(R Z3963 u23 23),Z249,Z249⟩,(R (R Z1181 u95 95) u119 119),(R u48 Z2031 48),(R (R u60 (R Z3097 u44 44) 60) u64 64)⟩,⟨⟨Z525,Z4083,Z525,Z525⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2272 u112 112) u124 124),Z3500⟩,⟨Z718,(R Z1552 u96 96),(R (R Z2538 u81 81) u97 97),Z3724⟩,⟨Z948,Z1852,Z2779,Z3873⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3985,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1235,Z2077,Z3222⟩,⟨⟨(R Z587 u44 44),Z4114,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u60 (R u32 Z1413 32) 60),Z2329,Z3575⟩,⟨(R Z772 u111 111),(R (R u32 Z1632 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3764⟩,⟨(R u18 Z983 18),Z1905,Z2878,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z399,(R Z4026 u23 23),Z399,Z399⟩,Z1288,(R u34 Z2125 34),Z3328⟩,⟨⟨Z620,Z4143,Z620,Z620⟩,(R Z1472 u61 61),Z2364,Z3619⟩,⟨(R u32 Z791 32),Z1754,(R u60 Z2665 60),Z3806⟩,⟨Z1051,(R u98 Z1949 98),Z2932,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z3947,(R u67 Z172 67),(R u67 Z172 67)⟩,(R u82 Z1119 82),Z2011,(R u60 Z2981 60)⟩,⟨⟨Z497,Z4053,Z497,Z497⟩,Z1344,(R Z2196 u59 59),Z3460⟩,⟨(R (R Z670 u69 69) u73 73),(R u32 Z1514 32),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3684⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),(R (R Z2750 u119 119) u125 125),Z3848⟩⟩,⟨⟨⟨Z287,Z3969,Z287,Z287⟩,(R u32 Z1199 32),Z2043,Z3196⟩,⟨⟨(R u67 Z543 67),Z4095,(R u67 Z543 67),(R u67 Z543 67)⟩,Z1394,Z2281,Z3521⟩,⟨Z722,(R u63 Z1569 63),(R u34 (R u18 Z2557 18) 34),Z3738⟩,⟨Z952,Z1867,Z2787,Z3878⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4002,(R u67 Z343 67),(R u67 Z343 67)⟩,Z1248,Z2088,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z604,Z4119,Z604,Z604⟩,(R Z1441 u96 96),(R u48 Z2333 48),Z3591⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z2636,Z3774⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),(R (R Z2884 u55 55) u64 64),Z3906⟩⟩,⟨⟨⟨Z403,(R Z4030 u23 23),Z403,Z403⟩,(R u18 Z1299 18),(R u34 Z2137 34),Z3339⟩,⟨⟨Z628,Z4147,Z628,Z628⟩,Z1481,(R Z2376 u112 112),Z3635⟩,⟨(R u48 Z795 48),Z1777,Z2683,Z3817⟩,⟨(R (R Z1070 u69 69) u81 81),Z1959,(R (R Z2938 u59 59) u61 61),Z3926⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
