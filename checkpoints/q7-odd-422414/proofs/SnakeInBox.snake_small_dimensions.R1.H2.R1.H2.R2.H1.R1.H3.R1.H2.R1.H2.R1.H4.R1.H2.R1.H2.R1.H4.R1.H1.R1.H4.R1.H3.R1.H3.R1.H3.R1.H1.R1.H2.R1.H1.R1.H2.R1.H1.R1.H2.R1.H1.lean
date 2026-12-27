import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2501434 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1966110) (lf 155659) (lf 155659)) (lf 96768768655502) (lf 123709085573265) (lf 2039929)) (node (node (lf 116560313385109) (lf 16912449603) (lf 116560313385109) (lf 116560313385109)) (lf 100617260679318) (lf 53332287332377) (lf 3522847)) (node (lf 86441664369572614550798350) (lf 516143) (lf 139103053717661) (lf 3359063)) (node (lf 12416524455) (lf 58829979639883) (lf 136904835915945) (lf 83572547584016))) (node (node (node (lf 11342651529) (lf 100067235512366) (lf 11342651529) (lf 11342651529)) (lf 797232803100295312) (lf 6107586579) (lf 68727329235005)) (node (node (lf 118209782161559) (lf 128657222615126) (lf 118209782161559) (lf 118209782161559)) (lf 101717107875993) (lf 136903762026649) (lf 3457327)) (node (lf 2214797329) (lf 1441184869865881632) (lf 53332287299617) (lf 3162467)) (node (lf 58827831861259) (lf 6241755211) (lf 130307900137643) (lf 136349106503696))) (node (node (node (lf 43432789811215) (lf 113261912113206) (lf 43432789811215) (lf 43432789811215)) (lf 12483723443) (lf 14295916693) (lf 138555110064352)) (node (node (lf 32437673631771) (lf 16107962464) (lf 32437673631771) (lf 32437673631771)) (lf 11584834533905444192282) (lf 120960977617098) (lf 3522875)) (node (lf 1876137) (lf 47834058006599) (lf 860261) (lf 3244397)) (node (lf 4094042157) (lf 8707854109071898132620) (lf 139104127639725) (lf 16107372568))) (node (node (node (lf 114910844690577) (lf 12483076154) (lf 114910844690577) (lf 114910844690577)) (lf 12685058197) (lf 119311441649815) (lf 3244303)) (node (node (lf 85837127663781805736280076) (lf 138553901154406) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8389107765) (lf 68725987057741) (lf 3162439)) (node (lf 127005875314855) (lf 5973286983) (lf 128108608643239) (lf 3449251)) (node (lf 26941189349415) (lf 113813011087502) (lf 7852417075) (lf 16107405340)))) (node (node (node (node (lf 1368201) (lf 12214255651) (lf 1368201) (lf 1368201)) (lf 3288719401) (lf 132505178579089) (lf 1693419988130267224)) (node (node (lf 47830433718291) (lf 13825253454) (lf 47830433718291) (lf 47830433718291)) (lf 3825655833) (lf 66526963769369) (lf 3260709)) (node (lf 2214846493) (lf 4228341791) (lf 6510338127) (lf 3211609)) (node (lf 15637815465) (lf 99739700883462732043010058) (lf 9150634525732254580904) (lf 100065222246416))) (node (node (node (lf 2885804043) (lf 117659421818926) (lf 2885804043) (lf 2885804043)) (lf 1080961228892078224) (lf 14631469267) (lf 1711436585662906428)) (node (node (lf 84628054252200188107210772) (lf 123159932829786) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614182553) (lf 9150593986187843240088) (lf 3277107)) (node (lf 88521223381137) (lf 811075) (lf 12986944728738332016672) (lf 3359079)) (node (lf 102816082665643) (lf 7315529805) (lf 1062978719843958954) (lf 95667712540696))) (node (node (node (lf 43433863536651) (lf 12214640694) (lf 43433863536651) (lf 43433863536651)) (lf 7852171315) (lf 16443416725) (lf 3227907)) (node (node (lf 50029859659795) (lf 15436914790) (lf 50029859659795) (lf 50029859659795)) (lf 103366643826842) (lf 990912328639266970) (lf 3408193)) (node (lf 125356406571176) (lf 12027736546106405347394) (lf 1908965) (lf 3482023)) (node (lf 11879686315) (lf 44535523106831) (lf 8855504637150434525356) (lf 10469269532))) (node (node (node (lf 7674638256168252850316) (lf 16107651130) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 31339772698647) (lf 972895731106496662) (lf 3277079)) (node (node (lf 121508719730837) (lf 16644964472) (lf 121508719730837) (lf 121508719730837)) (lf 95509714816837451367415836) (lf 105181121517887267174711324) (lf 3342667)) (node (lf 15503581351) (lf 7047159881) (lf 127558852821158) (lf 3219847)) (node (lf 11142112670088899674150) (lf 53331750412305) (lf 203417436438578) (lf 11677319198)))) (node (node (node (node (lf 1630351) (lf 14630469667) (lf 1630351) (lf 1630351)) (lf 11215841098488869093392) (lf 8855446076609772716176) (lf 16712016089)) (node (node (lf 30238650327059) (lf 16107814990) (lf 30238650327059) (lf 30238650327059)) (lf 3825639449) (lf 136903762043093) (lf 3211559)) (node (lf 53328528793625) (lf 4094107697) (lf 6376087583) (lf 3244381)) (node (lf 8560118009301034123400) (lf 129207314784459) (lf 59930565173291) (lf 117657408552976))) (node (node (node (lf 9887797121271134789642) (lf 15369355310) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 3959857203) (lf 6241820755) (lf 778303)) (node (node (lf 7969714099905612644488) (lf 128657491050586) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33539064487979) (lf 51133398278171) (lf 3408183)) (node (lf 123156108083344) (lf 1679561) (lf 15101206689) (lf 3211625)) (node (lf 102266259734699) (lf 14027432139) (lf 68726792478797) (lf 113259898847256))) (node (node (node (lf 13892722831) (lf 16107618358) (lf 13892722831) (lf 13892722831)) (lf 4094074901) (lf 48934106488855) (lf 3350935)) (node (node (lf 85232590831888008332066826) (lf 1966309) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 4094124085) (lf 53332555817037) (lf 3522881)) (node (lf 56628540153895) (lf 13893181639) (lf 57731273482311) (lf 3506547)) (node (lf 12685025453) (lf 12322848423588720590862) (lf 16175177937) (lf 10469531676))) (node (node (node (lf 1812127763) (lf 14362001475) (lf 1812127763) (lf 1812127763)) (lf 11437260579666835849238) (lf 53332287348821) (lf 3277083)) (node (lf 8117414157133615939724) (lf 139100906021037) (lf 123709890977949) (lf 3539279)) (node (lf 3825541159) (lf 14564335817) (lf 66527500755017) (lf 3539325)) (node (lf 97318524510375) (lf 12396644407632368042000) (lf 8121131093) (lf 13825064990)))) (node (node (node (node (lf 891803995751956616) (lf 15704342563) (lf 891803995751956616) (lf 891803995751956616)) (lf 132503030849705) (lf 5704933395) (lf 1121530463204868280)) (node (node (lf 10256632915856673923090) (lf 123159664394326) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 8120639513) (lf 136903762043081) (lf 3309867)) (node (lf 2214830105) (lf 1441185969646010416) (lf 1843297) (lf 3440993)) (node (lf 58827831877675) (lf 128657491853515) (lf 1630362445917470762) (lf 15369109520))) (node (node (node (lf 112161730035853) (lf 136351119769646) (lf 112161730035853) (lf 112161730035853)) (lf 3691405331) (lf 7852499029) (lf 2072801)) (node (node (lf 7969822190145161560200) (lf 15033213024) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 94902964506261946789871642) (lf 12765570287405265141786) (lf 3211577)) (node (lf 811043) (lf 1876173) (lf 106993846205060452603936802) (lf 3391851)) (node (lf 3288703019) (lf 14832771277) (lf 139104396091627) (lf 10201374744))) (node (node (node (lf 1187857) (lf 113262180548666) (lf 1187857) (lf 1187857)) (lf 12148170901) (lf 12617996333166656798742) (lf 3514795)) (node (node (lf 14631010459) (lf 16913309820) (lf 14631010459) (lf 14631010459)) (lf 68723570860085) (lf 68725718605901) (lf 3227973)) (node (lf 100617059377319) (lf 14430101703) (lf 1612345848116297766) (lf 3342709)) (node (lf 15906349229) (lf 114363102478534) (lf 16175145137) (lf 123155772080156))) (node (node (node (lf 5570256915) (lf 15435874371) (lf 5570256915) (lf 5570256915)) (lf 101167352135846) (lf 53332287348761) (lf 3359007)) (node (lf 18144022454287) (lf 1135011022429913260) (lf 121510733389981) (lf 3162451)) (node (lf 7046832169) (lf 15638012041) (lf 136905372803303) (lf 3441023)) (node (lf 792729753094504590) (lf 123709085573321) (lf 68727597867061) (lf 827422))))) (node (node (node (node (node (lf 1161964990027153418) (lf 16643981342) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 96218677297294) (lf 132505178595473) (lf 66528306077785)) (node (node (lf 116560313417877) (lf 117661569302606) (lf 116560313417877) (lf 116560313417877)) (lf 1515577) (lf 66526426865689) (lf 3178789)) (node (lf 86441664369572614550765582) (lf 516127) (lf 139103053652125) (lf 3408215)) (node (lf 15637749927) (lf 50033081278475) (lf 9150666052579048063176) (lf 85771570872336))) (node (node (node (lf 13490135177) (lf 102266258800686) (lf 13490135177) (lf 13490135177)) (lf 1080961229026328744) (lf 102157552558725185994768402) (lf 68726792364093)) (node (node (lf 14429905047) (lf 16107880534) (lf 14429905047) (lf 14429905047)) (lf 136901614297257) (lf 123709622395033) (lf 3522863)) (node (lf 53328528744465) (lf 581699) (lf 12986944728738600517712) (lf 3228003)) (node (lf 90067113590792198824411146) (lf 7315497035) (lf 129207851638955) (lf 138548129792016))) (node (node (node (lf 43433863553039) (lf 117659958689846) (lf 43433863553039) (lf 43433863553039)) (lf 1482805) (lf 14832836821) (lf 3162371)) (node (node (lf 50029859676187) (lf 136354475212896) (lf 50029859676187) (lf 50029859676187)) (lf 103916399648939) (lf 990912328639266970) (lf 3277117)) (node (lf 1482925) (lf 56630687899719) (lf 893029) (lf 3309933)) (node (lf 3288702989) (lf 1695823) (lf 130307900154029) (lf 136349643374616))) (node (node (node (lf 6493974569610265067656) (lf 15369453626) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1499191) (lf 118211661586583) (lf 3457297)) (node (node (lf 103914386186389) (lf 16108044394) (lf 103914386186389) (lf 103914386186389)) (lf 4094009373) (lf 53332555702301) (lf 3211591)) (node (lf 15503532199) (lf 7047028807) (lf 128108608413863) (lf 3506553)) (node (lf 26941189349391) (lf 1712209) (lf 6644457523) (lf 136349911810076)))) (node (node (node (node (lf 1630345) (lf 12482723875) (lf 1630345) (lf 1630345)) (lf 3288719377) (lf 123709085524113) (lf 1693419988130267192)) (node (node (lf 30238650343447) (lf 15369617486) (lf 30238650343447) (lf 30238650343447)) (lf 8120639543) (lf 66526426767385) (lf 3309861)) (node (lf 53328528793629) (lf 4228309039) (lf 6510338079) (lf 3359067)) (node (lf 12416524425) (lf 99740291233316286277107722) (lf 9150666052578913616040) (lf 102264245534736))) (node (node (node (lf 5033287691) (lf 119858445107246) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 14631485651) (lf 1711436585126035516)) (node (node (lf 84628054252200188107210760) (lf 14630559834) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1116994424628740264) (lf 9150593986187843141784) (lf 3309875)) (node (lf 123705863938193) (lf 696397) (lf 12986944727638820388896) (lf 3424615)) (node (lf 129204361732267) (lf 5436448781) (lf 129758144315562) (lf 100065759117336))) (node (node (node (lf 43433863667727) (lf 15369420854) (lf 43433863667727) (lf 43433863667727)) (lf 4094107701) (lf 1761367) (lf 3260675)) (node (node (lf 32437673615371) (lf 15704342629) (lf 32437673615371) (lf 32437673615371)) (lf 103366643761306) (lf 120410617757850) (lf 3440961)) (node (lf 1368103) (lf 12027736550504451858498) (lf 1941733) (lf 3359091)) (node (lf 12684992683) (lf 43435743043599) (lf 9298226494919463764140) (lf 95667980976156))) (node (node (node (lf 7674638256168252850312) (lf 136351925076026) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 30239992635415) (lf 118761685827734) (lf 3293463)) (node (node (lf 6936696433977169445004) (lf 16913399932) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399665309) (lf 123709890978005) (lf 3359055)) (node (lf 15503646887) (lf 14027399367) (lf 127558852591782) (lf 3375485)) (node (lf 11142112670088899674126) (lf 53331750395921) (lf 203416228479026) (lf 12214255646)))) (node (node (node (node (lf 1368215) (lf 15033172003) (lf 1368215) (lf 1368215)) (lf 97318524526737) (lf 1728595) (lf 16712016057)) (node (node (lf 47830836371475) (lf 136353267253326) (lf 47830836371475) (lf 47830836371475)) (lf 8120639541) (lf 119311441764505) (lf 3309863)) (node (lf 2214846481) (lf 4094107681) (lf 6376054863) (lf 3318163)) (node (lf 1400875) (lf 129207314800843) (lf 59930564976683) (lf 119856431841296))) (node (node (node (lf 95118293082253) (lf 126455514972206) (lf 95118293082253) (lf 95118293082253)) (lf 3557187603) (lf 7852433491) (lf 25636356158)) (node (node (lf 7969822190145161576596) (lf 16107913306) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33539064487963) (lf 12765570287955625001034) (lf 3424567)) (node (lf 319523) (lf 1745097) (lf 1013430876934635680) (lf 3309929)) (node (lf 128654538801323) (lf 14832738507) (lf 68726792478765) (lf 117657945423896))) (node (node (node (lf 113811198713999) (lf 136351656640566) (lf 113811198713999) (lf 113811198713999)) (lf 7852236853) (lf 47834326425623) (lf 3416479)) (node (node (lf 85232590957988797898440714) (lf 16643981413) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 4094124077) (lf 68725987057755) (lf 3547567)) (node (lf 56628540203047) (lf 127008023060679) (lf 57731273482279) (lf 3539315)) (node (lf 11879686285) (lf 12322848423038629232654) (lf 16175177905) (lf 113260167282716))) (node (node (node (lf 3422740499) (lf 14630469699) (lf 3422740499) (lf 3422740499)) (lf 11437260579116744491030) (lf 66526426882133) (lf 3293467)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 139103053766869) (lf 3211601)) (node (lf 7046766631) (lf 15638077641) (lf 66527500754985) (lf 3359103)) (node (lf 97318524510351) (lf 123709085573325) (lf 8121131061) (lf 14362001438)))) (node (node (node (node (lf 10268844169) (lf 1966115) (lf 10268844169) (lf 10268844169)) (lf 132503030849681) (lf 6107619411) (lf 2072701)) (node (node (lf 10256777044238889312274) (lf 14362124374) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 94300641405253634983526424) (lf 119311441666201) (lf 3326251)) (node (lf 53328528777241) (lf 1441185969646010400) (lf 53332555800657) (lf 3490145)) (node (lf 32438747488267) (lf 128657491869899) (lf 1630362445917274154) (lf 126453501706256))) (node (node (node (lf 1171471) (lf 138550143057966) (lf 1171471) (lf 1171471)) (lf 92484965266054652776169490) (lf 14564368595) (lf 2040049)) (node (node (lf 1269787) (lf 15369764960) (lf 1269787) (lf 1269787)) (lf 11584834534455804051498) (lf 121510733439179) (lf 3359035)) (node (lf 10773348927599370633250) (lf 1876181) (lf 15436906723) (lf 3441003)) (node (lf 4094009387) (lf 15906513101) (lf 132507057873101) (lf 15369175064))) (node (node (node (lf 82209907429036952849072140) (lf 117660227125306) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16443154611) (lf 12617996332616565440534) (lf 3547567)) (node (node (lf 14631256219) (lf 128658296356966) (lf 14631256219) (lf 14631256219)) (lf 68723570860077) (lf 68725718605853) (lf 3260741)) (node (lf 11745435815) (lf 15503843527) (lf 1612345848116068390) (lf 3252619)) (node (lf 15906218125) (lf 936862535504150670) (lf 16174948529) (lf 10469810204))) (node (node (node (lf 5570453523) (lf 15704342595) (lf 5570453523) (lf 5570453523)) (lf 101167352135830) (lf 66526426882121) (lf 3408159)) (node (lf 18144022421519) (lf 1135011022027194524) (lf 139103053766813) (lf 3277139)) (node (lf 3825541129) (lf 8560262142083443769480) (lf 132506789404873) (lf 3473791)) (node (lf 96768768688294) (lf 132505178595529) (lf 112434676557187076642734132) (lf 1875998))))) (node (node (node (node (node (lf 1171593) (lf 16912449566) (lf 1171593) (lf 1171593)) (lf 1450033) (lf 132506252353741) (lf 66528306077753)) (node (node (lf 1237015) (lf 119860592590926) (lf 1237015) (lf 1237015)) (lf 3825655861) (lf 66526963769417) (lf 3195173)) (node (lf 86441664369572064459407374) (lf 4228341815) (lf 6510338139) (lf 3424599)) (node (lf 12416589993) (lf 58829174300683) (lf 9150666052579048063144) (lf 9663922192))) (node (node (node (lf 92919001391241) (lf 11677491246) (lf 92919001391241) (lf 92919001391241)) (lf 1080961229026328720) (lf 120410953392339) (lf 1711436585663037532)) (node (node (lf 117659959230615) (lf 136353804124246) (lf 117659959230615) (lf 117659959230615)) (lf 136901614297241) (lf 136903761928345) (lf 3211569)) (node (lf 6509830169) (lf 614467) (lf 12986944728738600517664) (lf 3309923)) (node (lf 90068884478223274941366282) (lf 5167996941) (lf 129758144512202) (lf 85772107743256))) (node (node (node (lf 25840603750411) (lf 119858981978166) (lf 25840603750411) (lf 25840603750411)) (lf 3825639475) (lf 14564368533) (lf 3187075)) (node (node (lf 50031738724379) (lf 138553498501216) (lf 50031738724379) (lf 50031738724379)) (lf 102816351084699) (lf 120960977617050) (lf 3350935)) (node (lf 1876141) (lf 56630687948871) (lf 958565) (lf 3342701)) (node (lf 7315267629) (lf 44535523139655) (lf 9298240007368016167116) (lf 138548666662936))) (node (node (node (lf 7674566190327676371080) (lf 126456320278586) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 31339772796967) (lf 118761685926086) (lf 3490065)) (node (node (lf 121506572230797) (lf 136355146301546) (lf 121506572230797) (lf 121506572230797)) (lf 8389107757) (lf 68725987057693) (lf 3342663)) (node (lf 12282355879) (lf 5973352521) (lf 127008828350631) (lf 3539321)) (node (lf 26941189316623) (lf 53331750412365) (lf 203417436569682) (lf 138548935098396)))) (node (node (node (node (lf 1237135) (lf 13825064995) (lf 1237135) (lf 1237135)) (lf 3288702993) (lf 132505178546321) (lf 1693419988130136120)) (node (node (lf 47830836387863) (lf 126457662455886) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136297) (lf 103972048106303450790821912) (lf 3326245)) (node (lf 18144022437905) (lf 4228309023) (lf 6376087639) (lf 3391835)) (node (lf 15637881001) (lf 120410416455883) (lf 1925227) (lf 9664225296))) (node (node (node (lf 2885902347) (lf 123156980039726) (lf 2885902347) (lf 2885902347)) (lf 32439284441139) (lf 1744981) (lf 16980484285)) (node (node (lf 101715631349911) (lf 15369715802) (lf 101715631349911) (lf 101715631349911)) (lf 1116994424494424216) (lf 9150593986187708924056) (lf 3326259)) (node (lf 123705863905425) (lf 827477) (lf 15101305049) (lf 3457383)) (node (lf 129205167038635) (lf 7315628109) (lf 129207784521898) (lf 102264782405656))) (node (node (node (lf 9961593105863934074890) (lf 126456051843126) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 3825639445) (lf 48934106587207) (lf 3293443)) (node (node (lf 50029859659787) (lf 15705350250) (lf 50029859659787) (lf 50029859659787)) (lf 102816283967642) (lf 1810525) (lf 3473729)) (node (lf 30239724216359) (lf 118211393167559) (lf 2007269) (lf 3391859)) (node (lf 11611234445) (lf 12322848423588720623686) (lf 9298240007367613317292) (lf 100066027552796))) (node (node (node (lf 7674638256168252833928) (lf 138550948364346) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11437260579666835947558) (lf 118211594469526) (lf 3490073)) (node (node (lf 8117288054694580748428) (lf 138555109113976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021045) (lf 123709890977997) (lf 3457359)) (node (lf 1384489) (lf 14564270279) (lf 127008761233574) (lf 3391869)) (node (lf 11142112670088899641358) (lf 53331750363153) (lf 2007157) (lf 12482723870)))) (node (node (node (node (lf 1630359) (lf 1876003) (lf 1630359) (lf 1630359)) (lf 132503030849709) (lf 5839167571) (lf 16711884985)) (node (node (lf 47832446984211) (lf 138552290541646) (lf 47832446984211) (lf 47832446984211)) (lf 3825541145) (lf 123709622509769) (lf 3162411)) (node (lf 53328528793617) (lf 4094042145) (lf 6376054815) (lf 3375457)) (node (lf 32438747504683) (lf 119860593524939) (lf 58830516477995) (lf 123154966773776))) (node (node (node (lf 112710479126669) (lf 128654538260526) (lf 112710479126669) (lf 112710479126669)) (lf 32439284424723) (lf 6241853525) (lf 2072825)) (node (node (lf 7969822186296669536392) (lf 136354072559706) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064422427) (lf 12765570287955625000986) (lf 3506487)) (node (lf 352291) (lf 1876169) (lf 1859683) (lf 3342697)) (node (lf 128655344107691) (lf 15906480331) (lf 13429720636300764741676) (lf 119856968712216))) (node (node (node (lf 13892968591) (lf 138550679928886) (lf 13892968591) (lf 13892968591)) (lf 12416622771) (lf 12617996333166656897094) (lf 3449251)) (node (node (lf 120409073885339) (lf 16644874360) (lf 120409073885339) (lf 120409073885339)) (lf 4094124061) (lf 53332555816989) (lf 3178821)) (node (lf 10847144907794660253730) (lf 14430052551) (lf 56631493189671) (lf 3178869)) (node (lf 15906250925) (lf 114912858300615) (lf 132507057660081) (lf 117658213859356))) (node (node (node (lf 5570224147) (lf 15033172035) (lf 5570224147) (lf 5570224147)) (lf 100617327796375) (lf 53332287348809) (lf 3391773)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 121510733455517) (lf 3244369)) (node (lf 3825606697) (lf 15638143177) (lf 13282128667113555558440) (lf 3383707)) (node (lf 97318524477583) (lf 132505178595533) (lf 8389566549) (lf 14630469662)))) (node (node (node (node (lf 11342585993) (lf 16643981347) (lf 11342585993) (lf 11342585993)) (lf 132503030833297) (lf 50033618214931) (lf 68727329366109)) (node (node (lf 12282175639) (lf 15369683030) (lf 12282175639) (lf 12282175639)) (lf 101717107974297) (lf 136903762043033) (lf 3359023)) (node (lf 2214830097) (lf 1441185969645944864) (lf 53332555800609) (lf 3514795)) (node (lf 58827831894059) (lf 1679437) (lf 1630361895557480490) (lf 128652524994576))) (node (node (node (lf 17043571204107) (lf 102266795671606) (lf 17043571204107) (lf 17043571204107)) (lf 102816619602099) (lf 14832804051) (lf 2040033)) (node (node (lf 17044376608787) (lf 126458870415456) (lf 17044376608787) (lf 17044376608787)) (lf 11584834534455804051482) (lf 121510733373595) (lf 3391803)) (node (lf 1417385) (lf 125358554317000) (lf 15705342179) (lf 3457387)) (node (lf 3020251149) (lf 15906611405) (lf 132507057873069) (lf 126454038577176))) (node (node (node (lf 82209907429036952849055752) (lf 119859250413626) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12685090997) (lf 119311441748167) (lf 3383707)) (node (node (lf 1286173) (lf 16108011622) (lf 1286173) (lf 1286173)) (lf 68723570860061) (lf 68725987057749) (lf 3293509)) (node (lf 127005338443943) (lf 15503909063) (lf 1612345298024710182) (lf 3375481)) (node (lf 8707709976289488486540) (lf 114363102478478) (lf 1085497268139327664) (lf 15369207836))) (node (node (node (lf 99516339658901) (lf 1966147) (lf 99516339658901) (lf 99516339658901)) (lf 828762948696850582) (lf 66526426882073) (lf 3440927)) (node (lf 17044242358287) (lf 516155) (lf 123709890928797) (lf 3293523)) (node (lf 7046897705) (lf 1663051) (lf 132506789404841) (lf 3506559)) (node (lf 792729753094504590) (lf 114912858284177) (lf 1117027413064843444) (lf 15435874334))))) (node (node (node (node (node (lf 1237129) (lf 11677319203) (lf 1237129) (lf 1237129)) (lf 3288719405) (lf 123709085556881) (lf 66528305946681)) (node (node (lf 17044108140563) (lf 123159127523406) (lf 17044108140563) (lf 17044108140563)) (lf 3825655849) (lf 53332287234073) (lf 3227941)) (node (lf 1318945) (lf 4228341807) (lf 6510338135) (lf 3490135)) (node (lf 11879653513) (lf 58829979607051) (lf 8855486620552901755048) (lf 9663963152))) (node (node (node (lf 1812062219) (lf 113261375242286) (lf 1812062219) (lf 1812062219)) (lf 1080961229026295952) (lf 14363033811) (lf 1711436585663037500)) (node (node (lf 1253401) (lf 138552827412566) (lf 1253401) (lf 1253401)) (lf 136901614280857) (lf 9150593986187843240136) (lf 3162419)) (node (lf 6509830161) (lf 680003) (lf 12986944728738600452128) (lf 3342691)) (node (lf 90068884532266470469812234) (lf 6241787981) (lf 129758144512170) (lf 10200793112))) (node (node (node (lf 43432789794827) (lf 123157516910646) (lf 43432789794827) (lf 43432789794827)) (lf 4094074931) (lf 14832803989) (lf 3195139)) (node (node (lf 32437673615379) (lf 15435874405) (lf 32437673615379) (lf 32437673615379)) (lf 103366643826858) (lf 120960977551514) (lf 3375425)) (node (lf 1876149) (lf 12027664488512367419458) (lf 1876195) (lf 3285391)) (node (lf 7315365933) (lf 44535523139599) (lf 9298240007368016167084) (lf 10469228572))) (node (node (node (lf 7674638247921714299016) (lf 128655343566906) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 31339772796951) (lf 118761685926038) (lf 3211543)) (node (node (lf 121506572181645) (lf 138554169589866) (lf 121506572181645) (lf 121506572181645)) (lf 8389107741) (lf 105180088500219139439820828) (lf 3244363)) (node (lf 127005875364007) (lf 7047094345) (lf 127558852821190) (lf 3187075)) (node (lf 25841409253391) (lf 53331750412361) (lf 203417436569650) (lf 286750)))) (node (node (node (node (lf 1368207) (lf 14362001443) (lf 1368207) (lf 1368207)) (lf 3288670225) (lf 132506252353681) (lf 1693419987324829752)) (node (node (lf 47832447000599) (lf 128656685744206) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136281) (lf 123709622509781) (lf 3162407)) (node (lf 2214846489) (lf 4228243487) (lf 6376087631) (lf 3490139)) (node (lf 15637749897) (lf 129206509478091) (lf 59930565173323) (lf 113259361976336))) (node (node (node (lf 5033385995) (lf 11677769774) (lf 5033385995) (lf 5033385995)) (lf 3691421747) (lf 5973385299) (lf 1139544861982818492)) (node (node (lf 6789122479188201341064) (lf 126458467762266) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 1794139) (lf 3359031)) (node (lf 123156108116120) (lf 11953940565911115726914) (lf 15101305041) (lf 3178857)) (node (lf 129205167055019) (lf 7315496973) (lf 1941613) (lf 10201096216))) (node (node (node (lf 11745239183) (lf 128655075131446) (lf 11745239183) (lf 11745239183)) (lf 7852204085) (lf 48934106587159) (lf 3326211)) (node (node (lf 50031738740763) (lf 1966181) (lf 50031738740763) (lf 50031738740763)) (lf 1548349) (lf 53332555817045) (lf 3506497)) (node (lf 56628003282983) (lf 127007486189767) (lf 1892455) (lf 3424627)) (node (lf 15906218155) (lf 12322848423588720623630) (lf 132507057856689) (lf 102265050841116))) (node (node (node (lf 1812111379) (lf 13825065027) (lf 1812111379) (lf 1812111379)) (lf 11437260579666835947542) (lf 1777753) (lf 3244315)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 139103322218715) (lf 3490127)) (node (lf 3288670247) (lf 15638012103) (lf 1908841) (lf 3416479)) (node (lf 11142112669538808283150) (lf 12396576851988690042896) (lf 8389599349) (lf 548894)))) (node (node (node (node (lf 1630375) (lf 15435874339) (lf 1630375) (lf 1630375)) (lf 97318524493969) (lf 6107603027) (lf 136904835801273)) (node (node (lf 47832447049751) (lf 119861129461846) (lf 47832447049751) (lf 47832447049751)) (lf 8120639529) (lf 123709622509721) (lf 3244331)) (node (lf 6509830175) (lf 3825606689) (lf 6375989279) (lf 3408225)) (node (lf 58827026571307) (lf 128656686547147) (lf 1630362445917470794) (lf 9664503824))) (node (node (node (lf 112161729937549) (lf 16107552814) (lf 112161729937549) (lf 112161729937549)) (lf 3959873587) (lf 5973385237) (lf 2072817)) (node (node (lf 7969822190145161576584) (lf 138553095848026) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 32439015923739) (lf 12765570287955624935450) (lf 3522871)) (node (lf 417827) (lf 1745101) (lf 7181492323) (lf 3359083)) (node (lf 1417261) (lf 13758980237) (lf 13429788191944442740780) (lf 123155503644696))) (node (node (node (lf 113261375783055) (lf 12482797626) (lf 113261375783055) (lf 113261375783055)) (lf 12685058227) (lf 12617996333166656897046) (lf 3482023)) (node (node (lf 12483526811) (lf 16912449637) (lf 12483526811) (lf 12483526811)) (lf 8389107771) (lf 68725718605909) (lf 3195205)) (node (lf 10847144912192706764834) (lf 127008023109831) (lf 1612345848116297798) (lf 3277173)) (node (lf 12684992653) (lf 113813078204559) (lf 16175145169) (lf 119857237147676))) (node (node (node (lf 3422773267) (lf 1876035) (lf 3422773267) (lf 3422773267)) (lf 828762948696850582) (lf 66526963769431) (lf 3490077)) (node (lf 18144022454295) (lf 139100905906333) (lf 139103053766861) (lf 3260753)) (node (lf 3288670217) (lf 14564270217) (lf 13282196222757233557544) (lf 3408255)) (node (lf 96218744414351) (lf 114912858316945) (lf 8389566517) (lf 15033171998)))) (node (node (node (node (lf 13490069641) (lf 16912449571) (lf 13490069641) (lf 13490069641)) (lf 132503030800529) (lf 5839151123) (lf 68727329366077)) (node (node (lf 14429659287) (lf 126458199326806) (lf 14429659287) (lf 14429659287)) (lf 136901614297269) (lf 123709622493337) (lf 3440943)) (node (lf 6509830173) (lf 1441185969377509408) (lf 53332555735073) (lf 3539297)) (node (lf 58827026554891) (lf 5436448843) (lf 130307900334283) (lf 16107307024))) (node (node (node (lf 25840603766799) (lf 12214362166) (lf 25840603766799) (lf 25840603766799)) (lf 12215287987) (lf 16443416787) (lf 1974497)) (node (node (lf 17044376608779) (lf 128657893703776) (lf 17044376608779) (lf 17044376608779)) (lf 11584834534455803985946) (lf 120410684874907) (lf 3506491)) (node (lf 1482921) (lf 1630279) (lf 827491) (lf 3178861)) (node (lf 7315234859) (lf 15906480269) (lf 139104127639757) (lf 128653061865496))) (node (node (node (lf 114910844559501) (lf 123157785346106) (lf 114910844559501) (lf 114910844559501)) (lf 12416622741) (lf 119311441748119) (lf 3178765)) (node (node (lf 85837127663781805736280084) (lf 136354877866086) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4094074909) (lf 53332555767837) (lf 3342661)) (node (lf 12282306727) (lf 5436416071) (lf 128108608643271) (lf 3424633)) (node (lf 1433647) (lf 114363102445710) (lf 7852548147) (lf 126454307012636))) (node (node (node (lf 117108525703317) (lf 16643981379) (lf 117108525703317) (lf 117108525703317)) (lf 101167352037526) (lf 66526963769429) (lf 3490079)) (node (lf 86441664369572614550798358) (lf 516151) (lf 123709890863261) (lf 3342675)) (node (lf 11879653543) (lf 50033081294923) (lf 136904835915977) (lf 3539327)) (node (lf 96768768688270) (lf 132506252353743) (lf 1135041811574325428) (lf 15704342558))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf72477c3710679 0x1ca2478c3e106d6 0x1dd433c47298eea 0x1a7a47ac6c711e7) (w 0x1dd4363469f8ec2 0x23e647a831c91ef 0x23a446084890f81 0xc0c06780fe91f7)) (q (w 0x23fe1fb83dc91fb 0x1b3a368c65b0da1 0x240633f831f0cb2 0x1d7a481c0bb0591) (w 0x241e36589058ec2 0xcf2484c0cf10bd 0x1dd434e490b8936 0xc0417f88208d3b))) (q (q (w 0x1d7c3b08718921b 0x1834487c5290ebf 0x45c28585289223 0x22bc06788649227) (w 0x245e4798714922b 0x246632e87730c65 0x1c5248dc7750eb9 0x1dd43b9491d8eea)) (q (w 0x18cc490c715123f 0x1aea492c5291247 0x195c39649278eea 0x1d72494c55d0e5b) (w 0x24ae319891f923e 0x130248dc91b0d5d 0xa0c13d492d8726 0x24c60c1858a925f)))) (q (q (q (w 0x23ba499c00d07bd 0x24de1ef89358762 0x24e61fb83fd0679 0x199249dc65b0d01) (w 0x6bc10146658e3a 0x24fe0a981e8927b 0x18ca4a0c16504fd 0x196c3bf49438efa)) (q (w 0xf82340c6810c66 0xb543f04945867e 0x252619f83de928f 0x252e3f481af0fd9) (w 0xa024a6c08504f5 0x11aa4a7c55d0296 0x33c0804951813e 0x24de49b83e092a7))) (q (q (w 0x5842b5818d04f1 0x141428587f492ab 0x22a428887f692af 0x6740f5495792ae) (w 0x256e3f487ed12b3 0x257608b81130f29 0x217c43584771249 0x5a42b5495f90b6)) (q (w 0x258e20083de92c3 0x9b2353c7670d4d 0xb5c18c49658516 0xdac1b8846a92cf) (w 0x25ae1fa833c92d3 0x1b1a481c2cf1205 0xc6c15d896d924e 0x7b24b7c11705ae))))) (q (q (q (q (w 0x24d24b8c6570d42 0x1d6c36c49738876 0x139e273832f0e22 0x23124bac1670ad1) (w 0x23d408149778c6e 0x1c5a4bcc303063a 0x1daa4bdc76d0ede 0xa84057497d8cba)) (q (w 0x260617e831c92ff 0x1b3c38dc71d0e35 0x1bb63a486ec9307 0x1aca377c71d0ddd) (w 0x25f433c46558caa 0x261648b85268cf3 0x261e3b6876f0d91 0x1dd43854989863a))) (q (q (w 0x1af24c6c7151317 0x263e33d86bd8ede 0x1a3419786510dbd 0x264e1fc833c9323) (w 0x264a4cac35707b1 0x1de4319499389da 0x13dc1c684c68ef3 0x242e249890a932f)) (q (w 0x1b3232bc6570d41 0x1504305497192e2 0x266e1f9833c9333 0x1832357c7750d5d) (w 0x1abc363499d920e 0x14fc2a18596933f 0x1c163b087049343 0x1dd438049a38cfa)))) (q (q (q (w 0x269632a867c8e03 0x18cc35087490ef5 0x1a8a4d3c1ed0d43 0xa2c45246a38cb6) (w 0x59c14049a99086 0x26b627b833c9357 0x214a4d7c23704e5 0x26c6423884308ee)) (q (w 0x1db24d9c7010e29 0x196433f49b58ede 0x197435d82bc8cb3 0xa2c461465d8d8e) (w 0xc144d7467f908e 0x1ae43b486848d77 0x22740a446b98276 0x26de36a832e935f))) (q (q (w 0x1a324dcc8d90291 0x1b7c328c13b0ca2 0x17a2126c32f049a 0x1faa346c6530e9a) (w 0x141c3fb49bb85fe 0x11dc45c49bd8a2a 0x27064918526937f 0x216a4e1c9830639)) (q (w 0x1ac24e2c85f0a0e 0x8dc15e49c78d7a 0x25c64b8831c9393 0x1bae38a87750dd5) (w 0x1c0c4e5c76f0e19 0x23842bc88ea8e07 0x1a7e34f86b2939b 0x98422380e90105)))))) (q (q (q (q (q (w 0x1fa4184882281d3 0xc3c18387ec888f 0x59c2b54447888e 0x273e0b382028d67) (w 0x1f924e8c41b115d 0x1dca4e9c2d705aa 0x2756319831d11ee 0xb9c41d49d785ce)) (q (w 0xc043f449d98f96 0x240408149db8606 0x1ae414d49dd8606 0x142c3f9429b91a6) (w 0x1ff235cc9bd1132 0x1ffa4dec8bd0a16 0x14dc45f49df8a6e 0x278e4ef850b13c3))) (q (q (w 0x22ea4f2c2590105 0x3b24f3c7fb0a16 0x30c45449e989f2 0x1c743be49eb8fb2) (w 0x1a0634081028efb 0xf841b883b10821 0x11dc41c49ed87be 0x136c45449ef9052)) (q (w 0x17324f8c7d9118a 0x10424f9c54b0776 0x1cda4fac333066e 0xd6c1ef47378eea) (w 0xb740ce82be93ef 0x27ee105831e93f3 0x1d3a4fec4130995 0xec41cc474f8ec2)))) (q (q (q (w 0x1dd63ba874a93ff 0xaae09e81430555 0x131426583b3072d 0x280e2f786289403) (w 0x882329c6530eda 0x261c18d4221830a 0x1dbc3584a058c52 0x25f43a54a078e9a)) (q (w 0x25f61ac83e08e97 0xdea295c75f0a55 0x1d743074a09831a 0x28361f183de9417) (w 0xb222e5c54b0b95 0xc6a507c25504ba 0x1a7c0f7465d8cba 0x28463b386428d3f))) (q (q (w 0x284e09d80030d06 0x182a50ac197033e 0x17c43064a178ade 0x286e244860c9433) (w 0x1d3250ec5ef1005 0x6740f7474d8ede 0x288614588e4943f 0x9da50eca1d1009)) (q (w 0x190c0014a238456 0x541ef46438c8a 0x28962f785e88c8b 0x289e138891b0c1d) (w 0x9ba514c1c90369 0xa2c3e14a2b846e 0x25b415f4a2d8512 0x21ac0ce8838945f))))) (q (q (q (q (w 0x28ce14588209463 0xb0251ac3fb0679 0x1b0251bc631046e 0xe4c2d2465b8cb6) (w 0x14ac1478a1a8d83 0x54c2ae452b8912 0x14ee2a3853a9437 0xf8251cc9270ed5)) (q (w 0x16e42d34a3b8726 0x142428587f08b73 0x221c28b87f6947b 0x255c1c98a3d947a) (w 0x29060c98202947f 0x290e3d3850b0f6d 0x2916423850b0fd5 0x1304279c4f31359))) (q (q (w 0x1be43b38682935b 0x142c3f44a478276 0x142c3ff4a49905a 0x1d2439e4a4b917e) (w 0x72c0e881fe8e7b 0x293e0bf81fe949b 0x1ce22fec25b0bf9 0x10fc21347398ede)) (q (w 0x294e1fd83de94a3 0x1be252ac65b0575 0x295e36a86f98ece 0x264a52cc5ef1129) (w 0xe4c265499389d6 0x2976105879e94b7 0x1d843954a5f906e 0x1d861ab83e08e57)))) (q (q (q (w 0xcf2530c4ed098d 0x13b42604a6389da 0x4c00b846c94cb 0x29a6221833c94cf) (w 0x11aa535c34d07b1 0xecc2624a6d802e 0x29c60a1822894df 0x11aa539c48f08d5)) (q (w 0x125419e497392e6 0xd642364a75891e 0x29e621e833c94ef 0x183253dc4eb14c5) (w 0x4f41124a7d88fa 0x271c1374225844e 0xf561ea8464844f 0x266a4e3c73d0b35))) (q (q (w 0x8dc113499b87f2 0x1b52113c631146e 0x1b5619780031422 0x8d611682351425) (w 0x109a4c8c9910275 0x270c2924a118876 0x13dc1c884c69387 0x29fe4858950946f)) (q (w 0x1e22540c39307b1 0x29bc2654a83807e 0x145404680fe94df 0x2a1e3b7867a950b) (w 0x44c15e898f0201 0x1832544c30905ae 0x17bc48fc633123e 0x248e49185249517))))))) (q (q (q (q (q (q (w 0x12cc546c9cb0eed 0x14142698a8f8c66 0xdfc1c186d49523 0xdcc1b5856a9527) (w 0x2a5e1cb84c0952b 0x2a6613789a50205 0xc6a54dc2e70635 0xadc2f54a9d933a)) (q (w 0x2a1c3864a9f8b3a 0x128c24f833c8e1b 0x1494189860c893f 0x40448b85288947) (w 0x3fa48bc04107d2 0xe52543c3090182 0x1a2550c33d084a 0x11b2551c06d000a))) (q (q (w 0x134c25b4aa586ae 0x293e5278202954f 0x18ca554c63905f5 0x16fc2d24aab8eee) (w 0xb2a557c38f155b 0x26941374ab1859e 0x2ad61f385289567 0x1df6319877d0e0d)) (q (w 0x13944914ab788b2 0x57c150827e9573 0x2af626989229577 0x18cc3b6876f0eed) (w 0xcba3bbc6250edb 0x25ec31246df8dbe 0x2b0616b8822957f 0x148e3b9891d0a45)))) (q (q (q (w 0x2ada383c71d0e0d 0x1dfa3b9c097061a 0x18cc160891d8cb6 0x1ade36986b6956f) (w 0x1b4e319826f0efe 0x2b0e232801508cd 0x2b161ee801107b1 0xd64563c00d07c1)) (q (w 0xffc5624ac994ee 0x2b3635b82729597 0x2b3e13c801304f5 0x9fa568c09701fd) (w 0x1c1422b4ad3830a 0x5414047198e32 0x2b5e0b0856895ab 0x15a236cc6d9065d))) (q (q (w 0x15b256cc567002e 0x24c42b64adb86b6 0x3c1ef49318ace 0x2b7e06782c095bb) (w 0x161a532c39114c9 0x1b741974ae18306 0x2b8e28886328dbb 0x15da572c75f0c11)) (q (w 0x5ce2ab855d02e6 0x18ca573c1170fd1 0x1bac29345238a46 0x295e52b832e8dd7) (w 0x18ca387c71d0e1d 0x23dc385491d923a 0x23de04b826e8e17 0xaf2574c3950b49))))) (q (q (q (q (w 0x241c18d491d923a 0x2b8c4908526920f 0x2a3425a492189a6 0x15bc3044a8d8c66) (w 0x2bae1ab846495c7 0x40251cca390c51 0x15342ff4aed8082 0x17262a585c88bff)) (q (w 0x160a2c2c5490b09 0x15242c345838a92 0x162e2a4858a8b0f 0x17122e6c54b0b99) (w 0x152c2e345c58a96 0x16262a485888b8f 0x6922fec54d0bf9 0x15042ba41a5826a))) (q (q (w 0xd2e191834a8aeb 0xe221c5c3250715 0x4d40d34389864a 0x15de2a08576834f) (w 0x8ea2fdc5450bf5 0x150c2db423b826e 0x16d62a185b48b6f 0x68a211c3270845)) (q (w 0x4cc0ab41a3826a 0x556099815482af 0xd1a1a4c3230691 0x4e429c43478646) (w 0x23f628888fc8a73 0x2a9a55dc09d1575 0xbf44b34aa78a0a 0x259617f896492cf)))) (q (q (q (w 0xa6a568c30d15a1 0x111c4ad429b903a 0x256e181896e888f 0x2a624b7c1351429) (w 0xc945494a15861a 0x245e28b89169527 0x248254cc5051579 0x193400149218a16)) (q (w 0x193e32780028c9b 0xa323c6470005 0x192c00146498c92 0x192e341813a8007) (w 0x4ea341c6850275 0x1a2409d46858d0e 0x4ee345813a8d0f 0xcba344c6d7065d))) (q (q (w 0x1dfc319432f8db6 0x18ce3bd86328d17 0x198a33ac76f0ce9 0x1c7433646638e92) (w 0x19de38e86768cdb 0x1b8236bc7670e41 0x1d9c34746db8ece 0x1a563b386948d1f)) (q (w 0x1a0a323c7690c8d 0x1da434446838ed2 0x1b863ad87228d13 0x1a12324c75b0c91) (w 0x1d6c36c46858eb6 0x1bde3a386f68db3 0x1a1a001c7470005 0x1d1c19746878e8e)))))) (q (q (q (q (q (w 0x19ae389866a865f 0x1bf2339c7130ce5 0x1c4c32646fd8e26 0x1b7638986dc8c9b) (w 0x1ab234dc6c50d35 0x1b1432746ad8d8a 0x14fc19485388c9f 0x14f62a3853c8a73)) (q (w 0x2b42362c43f0bf9 0xc1c4fc47138a2a 0x1c8608a89168e3b 0x257a391c5150ee5) (w 0x3f41e94747938a 0x1c1437684b908b6 0x2aac3bc86331396 0x1d6e00782808e93))) (q (q (w 0x26423b3c2d50635 0x6ca3b4c5710ae6 0x72e16682c90396 0x2b123b7c9190d8d) (w 0x4043f44773871a 0x1dfe1cc83d88ef7 0x40c48bc0930c9d 0x2716172865092bf)) (q (w 0xc7a4fcc3410da9 0x6342c54abd8ede 0x2bbe0bc865095a3 0x208a497c22b125d) (w 0xc6c3e582d701aa 0x104c26248239536 0xd742364af18176 0x250c32c80fe95e7)))) (q (q (q (w 0x2bde4da862895eb 0xc6a57cc4211525 0x18fc41b4afb8da2 0x2ba62d78ae895fb) (w 0x2aaa57fc76f0635 0x17843144b0195ee 0xb9c4c486289607 0x173226dc5ef09b6)) (q (w 0x16942d68989839e 0x2c1e042846a960b 0x2a4a4a6c22b1299 0x1b743a14b098682) (w 0x2c360e38b0b8b6a 0x2c3e34187310ae9 0x9ec0428af50fd1 0x1b1c41182831466))) (q (q (w 0x9e2411c0bb1232 0x12fc5624a338482 0x2c4e4da86269623 0x1b9632786e50691) (w 0xdf458ac0bb098d 0x2c661c98b04962f 0x119a58dc0bb0e25 0xb5c4ea4b1d8826)) (q (w 0x2c8604080f4963f 0x2a3a591c01108d9 0x52c2b44a8f8702 0x2c9e0be8574964b) (w 0xcf2594c91f0c12 0x17aa280c5010a06 0x3e43f445038a6a 0x1c6c25b83cf0a4e))))) (q (q (q (q (w 0x2aac4a189cb0dde 0x19443a24b2b8702 0x2cb6092831a8e8b 0x1192597c5ef0eed) (w 0x71c2da4b318852 0x16d2599c6250c52 0xf945864b358e82 0x17bc29386250c52)) (q (w 0x20bc31b883b15ce 0x2aac4da8837104a 0x2cde41c847f090a 0x2ce61a9857b0acd) (w 0x20943f480cd0c9d 0x2cac1f286df100e 0xe0454784b70842 0x20bc242847f166e))) (q (q (w 0x250c38d870f104a 0x128c3144b2b9072 0x128e31b883b0bde 0x1c6c48289b51656) (w 0x20e44a187791556 0x14e42f34b2b906e 0x2cee31b883a966f 0x2cae41b8b2b09a6)) (q (w 0xf3259ec2e50275 0xd744a8434b8696 0x2d06050846a967f 0x2cf25a1c3530ad5) (w 0x5f42b8824b0dba 0x17bc54586090c4e 0x16bc31b883b09c2 0x24144038825105e)))) (q (q (q (w 0x11542188aab136a 0x2d161a287790e0a 0x2d1e1d383a10799 0xf441e6802b0c9d) (w 0xa4c59e831c9693 0xf8c28f85dd040a 0x15c436e86df1692 0x2a2c304817d0ade)) (q (w 0x2d1c31b883b0bde 0x11642188075168a 0x1c1448286ef08aa 0x1a2c3bc89430da2) (w 0x201c412882f068a 0x2cf64f788291072 0xe5a5a2c0fb0fd1 0x24145944b49876a))) (q (q (w 0x2ca634487310ef2 0x14a422c8b4507a1 0x17bc59483e70682 0x20bc31b883b09c2) (w 0x27bc4148839104a 0x1bbc3bc8705167a 0x2cea59ec9430e36 0x183259ecb3d09ba)) (q (w 0x8ea593c609164e 0x1cc45934b4584ce 0x1c4427447318d12 0x2cf441b44e98db2) (w 0x179403d84228e23 0xe442d24b3d8bce 0x2b9c2944b4b8b76 0x20bc2f78b2907ce)))))))) (q (q (q (q (q (q (q (w 0x153c4a1871b104a 0x2ca626e84e11072 0xb9431381c50639 0x20bc28f82930276) (w 0xac1c5451f900e 0x14dc5a6c3d1079a 0x1be428f8b3d0aa2 0x1b6436e89b70dce)) (q (w 0x17bc30485730ae2 0x1b44412882f1516 0x1de4482874f0d16 0x250c3778aab136a) (w 0x19228fc4dd09c2 0x147c4194b4f876e 0x1c4422588391652 0x147e41b8b3b1656))) (q (q (w 0x20ca579c0a315e5 0x11bc24487a9167e 0xe444188a7e9653 0x2d3419f895096a3) (w 0x1b9c28d8b290a6e 0x11fc412882f0db2 0x11bc24487a9090a 0x1d3c3778b3d09c2)) (q (w 0x26dc37c87791286 0x209441784e10bde 0x254623f84850896 0x20ec594c637106d) (w 0x1c4441c851f12a2 0xe842cb451f9656 0x1c6c2514711875a 0x2aac4a18905136a)))) (q (q (q (w 0x147c41b88390ef2 0x2d36328873492a3 0x18a44bdc97b0a49 0x2d562378ac296a7) (w 0x14e4599874b1679 0x26dc39287430df2 0xd4c53f47438dba 0x10943a1839d067a)) (q (w 0x20bc418858d16aa 0x11fc23b8485104a 0x17bc24487a91056 0xb2456047438a9e) (w 0x104c2f4822b1046 0x1de43a785ef16aa 0x163c1a58521059e 0x26dc37186f9167a))) (q (q (w 0x189431485b10d12 0x250c3a789b50dde 0x1d0c41a87791556 0x20ac412882f0a9e) (w 0x17bc23f8477090a 0x2a841aa8b508697 0x12243d4883116aa 0x16bc1e185a50722)) (q (w 0x2cf2290c5ef0c4a 0x14dc2d8874394ae 0x26d43128521106a 0x14ec3bc8aab0e9e) (w 0x20bc2f7834b1066 0x11dc242882b104a 0x2cac4f7851f08fe 0x20dc59d883912a2))))) (q (q (q (q (w 0x147e01281908697 0x14862b6836f0ad1 0x1d2e16682f10365 0xb2238cc7190a49) (w 0x814035482381aa 0x2b061ae846a92a3 0xb2c595c257047d 0xd542354b33859a)) (q (w 0x26164c280fe9677 0x29925a8c6c7063d 0x20b2532c337084e 0x189a1a5c34b0c7e) (w 0xd1422a4b5585ae 0x2d66303862896af 0x2c721a5c34b106d 0xdf42634b1d810a))) (q (q (w 0xe5e1cb84c696b7 0x1b7a1a5c63b0695 0xd2c41b4b5d89c2 0x13e427a833c8697) (w 0x16b41de898896bf 0x1a5c0d249898b4a 0x18ec41b4b618d0a 0x2d9630e859696c7)) (q (w 0xa0413f82550481 0x116a5b4c16b16cf 0x16925b5c41f0126 0x124419e4b6d8b76) (w 0x170c0d84b6f8932 0x159a2e1c5a50b5a 0x28c5604b718afe 0x1294250833c96e7)))) (q (q (q (w 0x110c1dc88ee894b 0x2dd621384c091df 0xc6a2dfc5bf0679 0xb5c4c04b7785ae) (w 0xf145b28b3c96f3 0x2ab21e2c173068a 0x8fc1634aad8722 0x1de43a785e496cb)) (q (w 0x2df601280b696f7 0x270a57cc41715f1 0x106c5ab4b7f85ae 0x13023bec77d16af) (w 0xcf21dec3bd076a 0x133458a43b98772 0x18e0198062962b 0x115c25a80f70fd1))) (q (q (w 0x159a5c0c7070e1e 0x10ec4964b8386ae 0x250c5c08922970b 0x1dee01d877a9703) (w 0x2e025c3c38d16e9 0xe3c19e4b818836 0x2e2e0e781b09713 0x84610886830d49)) (q (w 0x1a0e1ac893308d5 0x2702352c337170d 0x2fc4af4b8d87c6 0x2c05a40bf8202) (w 0x2d7c2634b8f802a 0x17dc11785e69723 0x2e561a484549727 0xf625c2c4431709)))))) (q (q (q (q (q (w 0x1b143174b97869e 0x11ac04f87a89733 0x1a0a5cdc46f0912 0x209c573852508de) (w 0x2e764a1871b0696 0x2e741f18ae70a4d 0x2e7641689430e36 0x2b125b6c38f16d9)) (q (w 0x2c442634b9f8726 0x2d4a588c393125a 0x20ec2f78ae713b2 0xd3c58884f316be) (w 0x2e04415839307b2 0x20a41a588271062 0x11543bd894493b3 0x24b426384130176))) (q (q (w 0xf8c291477b8726 0x1dac251452393b2 0x20da251c7150eba 0xe4c2d28b9f0ba2) (w 0x148c29d8b811056 0x209c5ce882913de 0x2d8c41c882d0696 0x17461ab8adc8a47)) (q (w 0x17442eb83731261 0x20c41ab8b830ada 0x27665738922928b 0x27625c0c75f0a49) (w 0xd2c413894513de 0x148c29e8b63105a 0x2766209846c928b 0x2464251c4a3106d)))) (q (q (q (w 0x104c04f8466973b 0x18dc41d85ef0bca 0x11bc24487a9106e 0x1ea63bc874f173a) (w 0x24643d489ef0945 0x20d44a288330a6e 0x2d8c41c882d0a46 0x15cc0a885588947)) (q (w 0x1ea604b81028a47 0x2a624a2c37d07b9 0xe3c47f4b63822e 0x2e761c783d891ff) (w 0x29aa51ac3f51469 0xcdc2534a6b87f6 0xecc53c4ba18662 0x2e8e354823a94f3))) (q (q (w 0x17aa5d2c1930b39 0x11dc2944ba78456 0x15e62bc8b829753 0x243e30483e3121d) (w 0xf825cdc3571735 0x1c043bd4bab86b6 0x14a438f87151276 0x133458883e3105a)) (q (w 0x1dee1a588270946 0x1dec4f7c63b13dd 0xfec19e84251052 0x20c4588892d07ea) (w 0x128c269882b099a 0x1dee1a58827105a 0x20e42e885ef121d 0x2e0c2bc856d0ade))))) (q (q (q (q (w 0xd9c52b45d186ae 0x20e42f78609167a 0x1d743a685290c76 0x14dc48c8aab0e2a) (w 0x209441785d11066 0x128c26984e109ba 0x20a441a883b105a 0x20e22e8c34b104e)) (q (w 0x1d0a2bcc5791736 0x18ec41c85ef090a 0x20cc29b8aab0e9a 0x20bc41485d10af2) (w 0x134c27084dd104a 0xd2c413882d0946 0x1cc22bcc8351076 0x159a2e8c60906ce))) (q (q (w 0x1cc6304856f06b6 0xd6c1ef800f0ad9 0x1d8c38d852907c6 0x17bc1a588270e62) (w 0x14f431d8839105a 0x1cc641b883b0ef6 0x155c3218367136d 0x2bd408084530052)) (q (w 0x1ec20984c50176 0x165c30e85e70bca 0xf8c562837d0b3a 0x1ce43a6872b0a52) (w 0x2aac3bc87150cb2 0x20cc29b89191286 0x201c412882f0e62 0x20ac27084dd099a)))) (q (q (q (w 0x209c41684a309a6 0x14f42bc88350696 0x27bc41b883b0ef6 0x1dec29e85790896) (w 0x1fa441d882d106e 0x114e0b58ada8697 0x128e0b5835b0ad5 0x2a942bcc43b0851)) (q (w 0xd2e594834a8e63 0x1d0e2b383751261 0x1d423b1cae50a51 0xd3c5b8477b8e0e) (w 0x201e20d84568fd3 0xd2e4168ae70695 0xd2a413c41b08a9 0x17bc54e434b95fa))) (q (q (w 0xf641c7853c9057 0x20be1158278905b 0x9c2418c65b057d 0x194c38b48338d6e) (w 0x6242c546538a4a 0x18dc428471786ea 0x11aa41cc855106b 0xbcc3e6483b86b2)) (q (w 0x243e26984d510aa 0x9324f7c4d316fd 0x5d40e183ab086e 0x215206fc0e101be) (w 0x125c23541c38c6e 0xeae31f8850849b 0x10de17384e51385 0xb3252bc29910a5))))))) (q (q (q (q (q (q (w 0x4c1004ae5835e 0xf841fb839895cf 0x2bf631d885087ef 0x10ec49b4b1190a6) (w 0x2ca653b835908d6 0x214a5b8c4891245 0x32c3274b7f8bde 0xb8418d4b9b818e)) (q (w 0x93c3144bad8526 0x192a5d7c2e10636 0x2de25d8c2070412 0x1932517c2d7145e) (w 0xcf25d9c0c9019a 0xc6a5dac4ff09fa 0x4ea5dbc2d10522 0xb325dcc2070412))) (q (q (w 0xb2a5ddc2cb04ae 0x13c1004bbd81aa 0x2f0631f8846977f 0x7fa5e1c2d71405) (w 0x6bc1654bc58436 0x2f262f78608978f 0x298a5e5c2990c19 0x28a41014a638886)) (q (w 0x86c1004a298402 0x12e43818454979b 0x169c1da83948e07 0xccc2554bcf8b5a) (w 0x212c0a444a98952 0x2f4618189428957 0xda5e9c00b00c9 0x2f5607680ef03ae)))) (q (q (q (w 0x185613f861508d5 0x64c0ce82031491 0x29dc042800d044e 0xa3c25f80bb14ce) (w 0x242c5218b6f1006 0x1ae44ab8a3d071a 0x28fc525850b13ce 0x2f5e31b8800844f)) (q (w 0x28742728a0d0a55 0x2f5c08d8803100a 0x1f1c1ac8a77001a 0x12fc11387ed01aa) (w 0xe344858a4316de 0x279c35c8957147a 0x14f42b6411b8a16 0xcf41fa8800844f))) (q (q (w 0x34212852b92d2 0x26541ab83e11592 0x255c51e86b913ce 0x14ac56249698a16) (w 0x255c2858a77084a 0x1fdc4f386b9147a 0xd6402883da8a57 0x8142b785dc87b7)) (q (w 0x2f6e29d85c297b3 0x2f761ac805107bd 0x13125efc4f30989 0x1ae25f0c33d0886) (w 0x46c5228be38146 0x46e35c846508da 0x11b25f2c4c506b2 0x2f9e51e86b91266))))) (q (q (q (q (w 0x2fa651e8ac90d71 0x23bc5f4811b0989 0x11943fb895717ce 0x28f41ac89e70d72) (w 0x8dc2f3411b8d72 0x2fae1fd83d897cf 0x2fb651e83590d71 0x11bc3ba875d1795)) (q (w 0x29fc34185e51486 0xe3431d8803143a 0x255c35c89e707b2 0x279c5f68a35147a) (w 0x278c2128413147a 0x46e35c89570236 0x28f41f0800d0a55 0x46e08d88008a57))) (q (q (w 0xeec4f98a6b0679 0x16b40e78bed1502 0x279c212853b0b4a 0x28fc4ab8a3d0d72) (w 0x2a04477846493e7 0x28fc5644bcb925a 0x46c4f98a3d0d72 0x1a14373411b8a9e)) (q (w 0x28f41ac852a93e7 0x46a564c6b90a57 0x2f94260411b97ae 0x2f964ab8a3d0d72) (w 0x13cc1ba853d1705 0x279c5758bcb17ca 0x46c3fe83570fee 0x2f964ab86b9147a)))) (q (q (q (w 0x2dbc19e8b390e85 0x279c51f838d0a7a 0x28f408d87fd06ae 0x2fb64ab86b9084a) (w 0x46c3fe87f712d2 0x4c290496997ca 0x28fc1c6853d067a 0x10944b4846b1592)) (q (w 0xd5c4ab89e717ca 0x1ae451e811b0ffa 0x2b26009846a92d3 0x29143b2828f1065) (w 0x290c0428be30c12 0x242c5528803143a 0x2b242378bed16de 0x159c2b6856f0296))) (q (q (w 0xd5c4f386310a7a 0x25a435c811b0ffa 0x28f44ab838d147e 0x289a08dc6b90a56) (w 0x159c2b6856f0296 0x290c461828f0a7a 0x2f2c31884930922 0x2f8c522846f010a)) (q (w 0x46c285835715d6 0x1ae455289e712ae 0xe345f44491947a 0x14f42b38375067a) (w 0xd5c5758bcb0922 0x255c51e86b913ce 0x8042ed88c08923 0x54c524800d07be)))))) (q (q (q (q (q (w 0x12444de863104e2 0x2dbc461828f010a 0x290c2368be3148a 0x28f45f4838d1216) (w 0x46c28589e712ae 0x25da248c6b908ca 0x1834460852b8bde 0x142c419c6af0eba)) (q (w 0x12424b4c46f0236 0x18c44b482710296 0x2dbc461828f010a 0x290c2368be3148a) (w 0x11945f4838d1216 0x28f44ab811b0a16 0x1ae41ac89e70d72 0x15449b4491947a))) (q (q (w 0x255c2128a3d13ce 0x25a624886b908ba 0xb2c13f81d10441 0x64c0ce85dd10be) (w 0x8862cb859d0b5e 0x1cec3a7852b0bc9 0x278c5b788c30826 0xe3419e8b39137a)) (q (w 0x23044f38425147a 0x124408d850b0a7a 0x14ae51f86b912ae 0xa3c045883304e1) (w 0x14ac1108a4502a6 0x230c00789bd13c6 0x2f745218b3906ea 0x14f4485833d16de)))) (q (q (q (w 0xe3425f89351496 0x11bc318837d147e 0x24dc4b48a4908be 0x279c4ab84251182) (w 0x117408d850b147a 0x25aa110c4910d72 0x230411083d914d6 0x142c51e89e708ba)) (q (w 0x1ae424884250236 0x2b1c235422192ae 0xd6451e82210d72 0x2302295c6b9147a) (w 0x10941c6833d07f6 0x46c2858a3d13ce 0x14ac35c89570922 0x1ae451e82210d06))) (q (q (w 0x74412b82fa8237 0xfee2bc846a8443 0x132c263843d0771 0xf7a1b5c36b0773) (w 0x25cc1ef449193fe 0x1ae62d986268a57 0x2f8239dc1bb1425 0x59c13f483394de)) (q (w 0x255e11b826c926b 0x25a616a811d1301 0xd6453b843b08d5 0x25ce201879492d7) (w 0x16924c0c5350b39 0x15aa4dec5ad1716 0xd5c2b649e386ea 0xf841b583dc93cf))))) (q (q (q (q (w 0x27fe1c985ac86d7 0x284a513c4130bd5 0x25ac214414f829e 0x14dc2f24a3d94ee) (w 0x290e34a864a947f 0x2322522c6a303d1 0x29262a385491706 0xd5c3b0852b1549)) (q (w 0x10ec22e89368a57 0xca429f8a128ec3 0x29ae1ab856a9497 0x2e2e1ba836f08d5) (w 0x17325e5c6371129 0x442b64be183b2 0xd4c4194be3801e 0xc72419c46d08ce))) (q (q (w 0x15b25f2c20b05ae 0x10f42134be9802a 0x1d2c1644bed898e 0x2fb65f684ca8e97) (w 0x9fa4a2c3e31289 0x52c4174bef802e 0x1a8c32d81e90576 0x294e1a88a5297e3)) (q (w 0xc1411682d90575 0xb6600583de845b 0x46a182c5ef116d 0xb141404bf38c7e) (w 0x2fde29b85e697eb 0x2fe62d383b50b59 0x10e021804b0f09 0x10c3f8803f0f1d)))) (q (q (q (w 0x2fee1a283d08087 0x115a5fec04b0d01 0xb9c3ec4bff812e 0xe445304c01918a) (w 0x1fc406087d294c3 0x3043f04c0390b2 0x1492602c8691002 0x16f42d34c0789ca)) (q (w 0x302e04b8a149813 0x224446e834507a5 0x169c5f082ca981b 0x29543454be197f2) (w 0x1a62607c2d714ab 0x522608c1a30c9a 0x1c6c3a84c1390c6 0x305600781fa8ea3))) (q (q (w 0x8fc1644c1783fe 0x306e0d48c169833 0x26ea60ec7fb0292 0x30744ed49bb8606) (w 0xbf43f682a1053a 0x8544004c1f9376 0x52260fc9db183e 0xa7460f8c218ff6)) (q (w 0xa0260fc9bb0542 0x307a611c165013a 0x2e043064c1f8606 0x30961ad80189703) (w 0x7ea613c25d058d 0x2d92614c1850302 0x8c0584c2b85e2 0x80c0d58a28985b))))))))) (q (q (q (q (q (q (q (q (w 0x17062e085a6985f 0x30c60d48a4d0595 0x2242613c255184d 0x13543f24c3387d2) (w 0x59410144d589a6 0x30de0b28b66986b 0x30e63f184890f49 0x30ee45a84890f69)) (q (w 0xa0261ecb8b0b11 0xe041e64c3f84aa 0x310e0b282809883 0xfee00883fb1645) (w 0x22da60cca0f1831 0x135626a87d709ca 0x2102622c5ef0f45 0x14dc4264c47868a))) (q (q (w 0x312e2b785689893 0x1f325e7c1af179d 0x6bc2d64c4d85fe 0x135626a89f0989f) (w 0x2f8c4f8c1690401 0x314e0ad8bbe98a3 0x7fa62ac1a91842 0x85c09f8c55009e)) (q (w 0x101c205833c98ab 0x2b9e0068ae6880f 0x315e10c82151841 0x1ff262cc1ab1811) (w 0x6d46144c5b8ab2 0xbcc5de41b5827a 0x9140398b44977b 0x250c37783ce968b)))) (q (q (q (w 0x12da62ec50f0702 0x103419e4c5f8702 0x318606a84c4881b 0xb5c3e380d50fd9) (w 0x46c4f74c6385ce 0xdd42c549ef8a32 0x319e30b818d18cb 0x1fd2634c19d0b31)) (q (w 0x16042b44c6b89a6 0x31be309827e98db 0xf72638c6a70c95 0x14c1ee4c738726) (w 0xa2455e4c758802 0x24a43194c77824a 0xdcc2c549298a6e 0x11dc23e87b698f3))) (q (q (w 0x1f0c23c88c298f7 0x12243d94c7b98f6 0x12243d34c7d9132 0x31ec63e88a498ff) (w 0x320623b87f298fb 0x320e1ff840f0085 0x106c403877b0bd5 0x6240c182008ef7)) (q (w 0xcc41cc88f0990b 0x11641a289d0990f 0xbfc4214c8988ae 0x1e1409387f69917) (w 0xc4c57b495d92ba 0x134c54c8aab123e 0x3236025884095ef 0x2b8224ac49514c5))))) (q (q (q (q (w 0x14545ff4a638a92 0x201e286880695c3 0x2bb25ffc0a31885 0x14444a94aed8a2e) (w 0x2d5e2878b5692a7 0x2eda5b5c51516d5 0x14543d44bb785fa 0x2f462858bd08f53)) (q (w 0x1df2525c1391495 0xbf4517477d8a1e 0x2f961808be4945f 0x10da608c1351821) (w 0x345914437823e 0x1c0e28687029647 0x303a58fc2fd163d 0x4cc0a74c0f85fa))) (q (q (w 0x1da62a08768829f 0x257a621c2ff18ed 0x145c3a4495f8a2a 0xc1e1838bf08e93) (w 0x209a184c30912a5 0xc343d448278a1a 0x254e2878a8e8f53 0x132547c1cf0b91)) (q (w 0xe62026c6490cc2 0x542b54661897a 0x31de26684c497e3 0xdaa647c5370ab1) (w 0xfa43d14c918726 0xfa43e94c93912a 0x52c1004c958f06 0xd144704c978076)))) (q (q (q (w 0xdf43814c99912a 0x162a381c3dd067e 0x239a64dc5690a42 0x14c1ef4c9d8a6e) (w 0x32860b08a32993f 0x2cda651c1b10b4d 0x90413b4b378dae 0x329e02a8644994b)) (q (w 0xcfc1a286b30ff9 0x169c5fc85cc8d67 0x32ae46a81489953 0x32b645488071131) (w 0x1672657c5ef114d 0x6bc60b4cb18702 0x32d61df80389967 0x29d265bc41b0bc9))) (q (q (w 0x17bc46c4cb989fe 0x32f60a48cbb91aa 0x52265fc5470291 0x10fc2ff4cc1847a) (w 0x33162f788ea9987 0xb2a361c6870d85 0x2344034cc781b2 0x2eae02a8baa9993)) (q (w 0x131a665c1690a75 0xbbc6604ccd81aa 0x80a667c2cd0596 0x5413f4cd1809e) (w 0x57c660827a99a7 0xa7c13c4cd58026 0x335e3fd8c211982 0xa0262bcc5713b5)))))) (q (q (q (q (q (w 0x6a43fd8cc115ce 0x276c17e87ed1376 0x18345eb8a1c99b3 0x1c0466ec75d19b7) (w 0x104c5004cdf9006 0x1acc5ab84550fea 0x276c0d789bb0c62 0x18c63f882fd0fda)) (q (w 0x27642f5877519b9 0x2ffc100822b0022 0xa0c4ed8ae702ca 0x336a4ecc9bb1006) (w 0x1fc25abc8030506 0x1ca462d4cdb87c2 0x33643ae814b02ce 0x26ec2b7818d0c1e))) (q (q (w 0x316e401828313b6 0x33764dd816513b5 0x2b9c008846f08d5 0x2f8c3fe89df13b2) (w 0x6bc66e853d0402 0x27664ed82fd0fda 0x276466bc2a319ad 0x276c0d489bb19ba)) (q (w 0x1fb24ecc2fd0fda 0x18c266bc2fd19ae 0x337c5738281058a 0x336423e818d00aa) (w 0x2f8c3fe8cd71006 0xa0c0d489bb0402 0x6bc29e8c1f0f4e 0x1fcc4ed82fd0fda)))) (q (q (q (w 0xdf466d463193b2 0x15742ce833f0d66 0x2d5c3ae87290e6e 0x277c401847d18b6) (w 0x7dc61087fd053e 0x18c40a5815902ce 0x1ffc0d481931376 0x276c17e87ed035e)) (q (w 0x27643f98c1f0f4e 0x1ace3288b5c8c63 0x119c236836d14d1 0x74460a8a4c8e53) (w 0x1fb412e8c210352 0x200239bc9db05fa 0x50c60e89d998ae 0x2d5e4ed82fd0fda))) (q (q (w 0xc844038c630fe9 0x1d943ae86d10e02 0x4843f9847d0c1a 0x21410d878517fe) (w 0x8140f882811002 0x1e9c1418631143a 0x276c401861b183e 0xbf43f682c70592)) (q (w 0x2d5c6608c21053e 0xbf43f687fb0e6e 0xc865eb880483e3 0x18c40fd41f183e2) (w 0x7c44ed81850302 0x3413f41819376 0x8f42ff41f1801e 0x18c631f87f68bff))))) (q (q (q (q (w 0x1cde65481d50b4d 0x9e4100823d13b1 0x26ec0c0816503e2 0x60617e87ed13b6) (w 0x9e24ecc37d0995 0x104c63b49db82ce 0x9fc0b08cc096af 0x1db45014b5d84f6)) (q (w 0x30765ab85e8982b 0x1fc262bc0a304fd 0x30a465f4c5b868a 0xbb41644c63984e) (w 0x250c37783d298ef 0x336631f87c099af 0x336e23284bb07b1 0x52266ec7bb0291))) (q (q (w 0x54c4204cdf9116 0x3043eb4ce1911a 0x221c1c088a899c7 0x338e0678ce299cb) (w 0x339e0a5819303f5 0x33a604b808b0f65 0x33ae41e819d109d 0x46c42f8b710f59)) (q (w 0x255e17e895696e3 0x31606280cf0f8d 0x210a676c0c30f9d 0x33a667487ab011a) (w 0x43608681110f29 0x522677c8bb0291 0x29143454cf19192 0x33ce04b8270948b)))) (q (q (q (w 0x7b40f480290e75 0x247617e891c99eb 0x7a22e0c1ad0b81 0x177267bc2cb0326) (w 0x174c39b4cf98806 0x335413f45d38b4e 0xefe1df85cc99f7 0x15140b8824f0275)) (q (w 0x33fe025888699fb 0x602656c7071959 0xc3c0c04d018606 0x213c0a988da9a07) (w 0x88a682c1ed12b2 0x61e0348065030e 0x1a255ec28b1579 0x802683c1db03aa))) (q (q (w 0xfc3f9415b82b6 0x163c2d288a09a13 0x163e1be85350b5e 0x24ae657892b0c15) (w 0x220c1f186eb0799 0x16bc2c78cf90bba 0x2fcc3f981170eee 0x18dc453863f1132)) (q (w 0x1da43b78bac8b1f 0x163c23f84e10a3a 0x229440788710c06 0x229c31f889917e6) (w 0x15462a8856f0c6e 0x4ec36e83a9165d 0x1a2c3688bad0a4e 0x121423f89430e36))))))) (q (q (q (q (q (q (w 0x180e08b87f28b1f 0x163a375c63f1132 0x12143758bad0d66 0x203c44d887108fe) (w 0x229c31f8899114a 0x2fcc31b868b0da2 0x2fcc37589228d67 0x2f22597c63f1132)) (q (w 0x17e448f4bc98ed2 0x138426e8bc90526 0x1de448286b3165e 0x21c41808209040e) (w 0x22645f988a5101e 0x17e631b88a70c7e 0xa5c31b8bf31255 0x216a359c8a50ae6))) (q (q (w 0x18dc45382d71966 0x181c0e286269257 0x1b745d6831b0276 0x26d450184e10a3a) (w 0x11fc3458aab0da2 0x226c43886b3090a 0x22645f988a5101e 0x17e4414892b114e)) (q (w 0x18fc4508637040a 0x1b72597cd011146 0xa645964cf989ba 0x7142f78626965b) (w 0x137454582931792 0x26d44828a0309c2 0x203c4388aab0ef2 0x18fc44c8bf3114a)))) (q (q (q (w 0x17e4414892b114e 0x34044508637040a 0x18a22fcc8a3165e 0x2cbe18e85ef0a3a) (w 0x1e4442d8127163d 0x2f262e9821b035e 0x1a2c36886030639 0x18fc44c8bf31256)) (q (w 0x2fcc45085351792 0x18dc453863f1132 0x228a5e4c5f91146 0x154430546b38d66) (w 0x163c09383130f22 0x17bc09d86dd09c2 0x241459782e105ca 0x2aac3bc86d1136a))) (q (q (w 0x203c44d88710d16 0x17e431b88a717e6 0x2264242847f0d66 0x154645288a30c7e) (w 0x163a4e2c2e11389 0x1b7430584e10626 0x7a42f7813b0aa6 0x2cbc0c982e105ca)) (q (w 0x11fc24285510ba6 0x14d4407889b10e2 0x18fc44c88a1114a 0x1acc2fc8637114e) (w 0x1a2c36886330cae 0x1de44828aab136a 0x2f2441488a317e6 0x163e375831c8aa3))))) (q (q (q (q (w 0x225c2a980d519ed 0x216c2f78af70c12 0x1f542c782cf05ae 0x1b444828551086e) (w 0x18cc34587790cae 0x2fcc4528bc91052 0x18dc453863f1132 0x10de68085f91146)) (q (w 0x15460d785d3182d 0xc7a2c7c09d19f5 0x2e342ee45d38c06 0x17e65f985af0c46) (w 0x7ea311c4e10ed1 0x14dc21b46b382ca 0x2bde01481a6886f 0x10dc597c63b1145))) (q (q (w 0x138426e86de886f 0x7a457b81ec971b 0x2f2631f88a295ef 0x2ad267bc4d3112d) (w 0x138467c4ab5890a 0x342e3018b7899f3 0x1b1c5e4811b1231 0x343e04e827e9a1b)) (q (w 0x210c3d98d1182d6 0xb943288287052a 0x174c141831d05c2 0x3434301880f1136) (w 0x1c9c44f8bc91132 0x15d2421c4370a72 0x24d25e4c60b090a 0x26a4689c16717d2)))) (q (q (q (w 0x2264301831b0506 0x14d441488a30c7e 0x343459782d7113e 0x1bac5d64d15886e) (w 0x229468a8bb11146 0x1b5c407889b165e 0x343442184370a72 0xc6c0b389a88dd7)) (q (w 0x20a40d7892b03f6 0x22943018bad1762 0x228c31f863b1132 0x226c68686eb10b6) (w 0x1b5c450889f101e 0x210c10284370a72 0x210e30d8cae8dd7 0x2292495c16915b5))) (q (q (w 0x276c4d448439086 0x2b6e301831b0506 0x244c68ac3670c11 0x2ee467c87f3090a) (w 0x203c44d88710462 0x1d741158adb1052 0x164448c8c0f0e2a 0x10dc44f86270c52)) (q (w 0x342c4218bf30dd6 0x18ec31f8899114a 0x343442d82d71146 0x1db64518bf30eda) (w 0x14a256dcae71269 0x18a467c84851a2a 0x246438a875d0ed6 0x26a456d88291772)))))) (q (q (q (q (q (w 0xc6c10288430506 0x2264301831d175a 0x2294451863f17e6 0x203c44d8871165e) (w 0x210e6868437113e 0x14d44ba85d915b5 0x7a2685c437113e 0x35467b4d1782ae)) (q (w 0x64c2c882cb0eee 0x20a434586a31a2e 0x32bc325868f1a16 0xa0c4d4828b052e) (w 0x18fc5f988990ba6 0x186c407889b1146 0xb9c3ea8b2f114a 0x210c16782e105ca))) (q (q (w 0x10dc3758d0d0eda 0x227c29a8c508b23 0x1cd45e446eb886e 0x17bc328875d123e) (w 0x1bac41482091232 0x228c31f8bf31132 0x22942c882050622 0x210c17082e5165e)) (q (w 0x164621b880f1136 0x164445386371145 0x15a46428c9a8b23 0x15b400882008dd7) (w 0x20a44ba81670bb2 0x16444518c8b0602 0x10de29a8437113e 0x1646325868f1a2d)))) (q (q (q (w 0x8ea3b6c4130bc9 0x1444fb482998e2 0x26a639e85989087 0x2c7a589cb130d91) (w 0x1ec4144b2f8c06 0x2eb42f3829705ca 0x1b1c3a685d3063a 0x2dec48c8aab157a)) (q (w 0x2fcc21b880f1136 0x20a602a8a288ba7 0x18fc44c8bf3165d 0x216c4518637114e) (w 0xabc2e988a6965f 0x18fc44c8b2f0c06 0x18dc31d88a5195e 0xa0c41745d39146))) (q (q (w 0x802597c167105f 0x31c602a8bc982ca 0x291a645c1f11791 0x189c59e8175038a) (w 0x134c26e8bad0636 0x3054363876b0e9a 0x180c65789191556 0x2fcc21b880f1136)) (q (w 0x18ec452863f1132 0x285c2fc44378ba6 0x2fcc48c875d0c3e 0x18dc21b88a68bf3) (w 0x5e409d44379146 0x1d743bb8cf90c16 0x247c48c85f9090a 0x10dc17082e50622))))) (q (q (q (q (w 0x174c1028603195e 0x2fcc407889b10e2 0x18dc453863f1132 0x3404451863b114a) (w 0x174e10c86b2886f 0x31b2301c0cb0c85 0x1a1459a46b382ba 0x203e418868a8d0b)) (q (w 0x20c6285811715fd 0x285e2dd83910b55 0x1dca523c03b0401 0x13b45c34b3587e6) (w 0x52c0fc4b87866e 0x7f60c981fc83f3 0x7f2636c3f3093d 0x10cc2fd4caf8076))) (q (q (w 0x33de347864a8bf7 0x24724e4c2fd1391 0xd8c2bb4d0b846e 0x9ca686c5590aba) (w 0x180a68bc1ef01fa 0x34663258603818e 0x8b468b82db029a 0x1adc3518ab70576)) (q (w 0x8b617e868b0cb6 0x295268bc0910c85 0x17aa52ac2fd033a 0x14e42fdc5e70bf6) (w 0x192c32886d70eb2 0x14e42f985e68daf 0x193268dc7250276 0x6540f44d1d808a)))) (q (q (q (w 0x348667487f29a3f 0x123634487090919 0x7560e481d50b55 0xaea204c4090819) (w 0x14dc2f5440d833a 0x2b5e0c68ad68e13 0x16da691c14b04f9 0x1ce42ce47458e8a)) (q (w 0x28ca692c5371556 0x1cd46864a3382b2 0x9e2694c6511a4f 0xc2212bc25704ba) (w 0xbf448c4d2b8096 0x34be68e8bb89a5b 0x1f32698c5ef0fc9 0x134c45a4d338516))) (q (q (w 0xfa44494d3591da 0x34de292852708ee 0x34e324866f01a5 0x116a337c0550401) (w 0xd2a69cc323064e 0xec0a581e50402 0x1544f84d3b840a 0x34f6107831e93e3)) (q (w 0x2ace04b8ab30e25 0x18a2174c6c305d1 0xb9c3e946c389a6 0x3506142864a9a7f) (w 0x33426a1c04701a5 0x1541014cd1835e 0x351e23b87a09a8b 0x2ea269bcd370a4a)))))))) (q (q (q (q (q (q (q (w 0x2ea26a4c7e3192a 0x352427288ed1926 0x16042b54ba99a6e 0x34de02086808b03) (w 0x7fa580c4d31601 0x1faa6a4c1a90426 0x295c3d54c8d991a 0x20440694a57945a)) (q (w 0x33a404787a69a97 0x12c081408f8896 0x85c0ac82009a9b 0x16fc5c485a49a9f) (w 0x269e0a989a68b7f 0x2e2610e821f0291 0x2bd438384b108ad 0x1e22258c9431246))) (q (q (w 0x82c6a8c7a10516 0x2d226a9c31d0636 0x50c11f45a18b42 0x1e8c26987929693) (w 0x31ae63588049aab 0x355e3f082e711d5 0x137e27184df0dbd 0x1b7a271c0cf15e9)) (q (w 0x78c1844d5992be 0x250c58f880f0cb2 0x18226adc0cf05ae 0x9fa6aec5450a82) (w 0x7b418f814b0506 0x1fac1458afe9abf 0x25c4224aff9006 0x32436a4d61912e)))) (q (q (q (w 0x18a41d48b0c9ac7 0xe7c25b4b0d8c4a 0x134455589c11396 0x1440b58c249acb) (w 0x3c2612c01b013a 0x355c18d4d678066 0x35ae4e28b8c9ad3 0x3b26b6c0cf1079)) (q (w 0xbdc6b34d6f806a 0x359e03e80ae85ef 0xbd603e82f501dd 0x35c636c86f507dd) (w 0x2df2518ca3111c9 0xd742b54b7d8542 0x26e333809a9ae7 0x2ca333c6a103dd))) (q (q (w 0x1a3c0ab46a180fa 0x1a7c1394d759762 0x356e1818d5a8d3f 0xcc0d685bd03b9) (w 0x12dc57c84b49aef 0x2a4620d8a9095f3 0x19326bcc3450ab9 0xbac6104d7b8052)) (q (w 0x34cc3f14d7d85de 0x210414588929a67 0x12ac1458caa9aff 0x25c618089708957) (w 0x22ac40888731321 0x233c43e89909b03 0x75c07649919036 0x58c2b64d8385f2))))) (q (q (q (q (w 0x361620a86d482c7 0x12e256fc19d15bd 0x5221c3c0cd070e 0x54c6474d878392) (w 0x362e00980b09b13 0x1f8c40180c10e39 0x238a38ec86b11da 0x20126c6c869033a)) (q (w 0x13226c7c86d0612 0x12c3f644c986fa 0x42c5434d9190b2 0x45c09287a69b27) (w 0x11e404684b0824b 0x365646881488963 0x224a6cbc34511b9 0x5226ccc7b10912))) (q (q (w 0x12243c04d9b915a 0x149c6cc83e90f42 0xfc3c54d9d8a4a 0x1f1424488ec9b3f) (w 0x368e27287e29b43 0x36963e984e51129 0x369e47584e50fc1 0x36a63e28479114d)) (q (w 0x14926d1cda311d9 0x1e9a28cc51911f6 0x1e026d5c1150246 0x36ae6d587850222) (w 0x40c07f804b1805 0x363e6c788b69b5b 0x36be43680cf116d 0x12b26d8c74308d5)))) (q (q (q (w 0x340c6d644ad866e 0x1c7638e88e49b5b 0x36c61ab8a491b61 0x36ce436819d11cd) (w 0x326a6dacc7907bd 0x153c6d84db78026 0x328609f8ca09b63 0x11aa6dcc5490acd)) (q (w 0x24645054dbb86ae 0x36f61c989bc9417 0x2fda6dfc241159d 0x1f5a5fbc8e3198a) (w 0x34a3ebca8711fa 0x26245ba4dc1883e 0x32524c4c3370722 0x228a64acc9309ca))) (q (q (w 0x216a6e1c7c108f2 0x1f526e2c7ad08f2 0x341a3eac7a508f2 0x171e2e385c50776) (w 0x32d2330c3b30cc1 0x76c1df4cb583b6 0xefe0998cfc83b7 0xaf2047c263011d)) (q (w 0xbf415f42bd85fa 0xb0617e82c0857f 0xaea15cc2fd0571 0xbf44ac42bb85fa) (w 0x144e2898bfa92b3 0x364a5fdc50f1881 0x14441c34c418a16 0x14262848ab4870f)))))) (q (q (q (q (q (w 0x35da4fdc30113f5 0xbf44f7421d843a 0x2ad62a18b0a93df 0x1a12585c5151815) (w 0xc3455946858a86 0x302e4398d4a9567 0x1d124d3c30b134d 0xbf455b47458a86)) (q (w 0x142e2858984956f 0x2af24c2c2fd1a09 0x4dc11a4abd85fe 0x2ff628b8bfc846b) (w 0x1a7a407c2fd101d 0x143c66b469f8616 0x2fe28a80be99af 0x2bfa283c5071751))) (q (q (w 0xc346794aff8302 0x28ae17e8a2a9753 0x87247bc30d11ed 0x143c62f421d85de) (w 0x103617e840c98bf 0x1dea56fc2fd15bd 0xc0c418450d8a1a 0x14162828b008ef7)) (q (w 0x2622418c30f17f9 0x143c57c49899696 0x2be61f483ce8a1f 0x109c21e8337072d) (w 0x331453e43979402 0x29f63e088e91146 0x6ca0e7c1cf0291 0x316c3fe4b018392)))) (q (q (q (w 0x1e8423e878097fb 0x33ce2f1859c98b7 0x21c267ec08d150d 0x7646544d059a72) (w 0x341e0b38c9a83b3 0x216e42d847710bd 0x229a5d1c0031745 0x2c1a69cc8c508ee)) (q (w 0x30e43ec4b07867e 0x35de0f983dc9a97 0x36da519c13f1465 0x2e0c4f38db10306) (w 0x364e06082bc8307 0x1a8c4ac42dd85ba 0x111e22387fe9b6f 0x26bc655847719dd))) (q (q (w 0x372623b88c09b8f 0x21aa6e5c8e91146 0x17cc3b4485b90b6 0x1ff454387de9b9b) (w 0x37460d481489b9f 0x25ee269897b0d85 0x1c626e9c0a1086d 0x132c2638413099a)) (q (w 0x11dc23384368997 0x4a4075471988de 0x47c08b87c69bab 0x376608b87f09baf) (w 0x1ff26edc4fb0989 0x35ec09d4ddd822e 0xc043b789fa9af7 0x377e31b8c6a8edf))))) (q (q (q (q (w 0x378609b81390bd5 0x34f2384c41b0e11 0x1d3c5124d3d852e 0x379651a83d89bc7) (w 0x317e3ff8c5f0fe1 0x1fc26f3c5371961 0x1fd43ff89df1962 0x2f160298bc49bd3)) (q (w 0xf7a6f5c1170ff5 0x18dc4764ded8806 0x361620f8d849bdf 0xee61c983b91501) (w 0x14ea6f8c25d04ed 0xe4c51d89bd06b6 0x10dc28a88009be7 0x29d26facbf30a2b))) (q (q (w 0x20a26fbc11b11a2 0x145c4484df982ca 0x43c3d845179002 0x80c0c28dd09bf7) (w 0xd741134dd18402 0x2d74120422782d6 0x319c09f813d04fa 0x2002633c5490b16)) (q (w 0x1302288c8b30a22 0x104c51f43d587aa 0x37f622080b0947f 0x266a3a1cdb90e85) (w 0x2b5c6504db9884a 0x46c31f85169bff 0x38062098a248a2f 0x46c468838d14e9)))) (q (q (q (w 0x130422e83d89c07 0x117628b8bf31c06 0x37d422e86830a2d 0x1094468899a88bb) (w 0xfcc1ff8df707aa 0xf5608d851708ba 0x46c22e83ff0a29 0x14421eac3d50a2e)) (q (w 0xf561ea845d97e6 0x34821c7c38f14e9 0x234419e408f811e 0x14b466d834d0a23) (w 0x46c27584ed0c7e 0xf521a6c3d50a2e 0x37d41a6811b0a5e 0x54c4b2411b88ba))) (q (q (w 0xf5629c8b3c869b 0x23a222ec22f12c9 0xd3446e44eb8c7e 0x74c01c434d90a2) (w 0x20da276c06500d6 0x18fc468434d869a 0x2dc12f80828a2b 0xeec2d240838162)) (q (w 0x145e08d89188777 0x14b6008800d08d5 0x14be08981090f05 0x12d608d80cf0969) (w 0x1fda41bc0410f45 0x4366d587b7021a 0x22fa48ccdd9110d 0xbf45bb4bf3822e))))))) (q (q (q (q (q (q (w 0x336e08b87f496ef 0x1e92690cbf30ffd 0x26d45ac4dab821e 0x46c55589230ef6) (w 0x46c0a9866696b3 0x376666d88a88ccf 0x1e3a6d5c1091b55 0x29fa6fac7f10226)) (q (w 0x4243fb4df786aa 0x192a701cdd70fb2 0x28c59d4e058526 0x381e06282bc9677) (w 0x1f1a704ca57063d 0x4666d587a70232 0x2efa69fcd3f1129 0x5742c04bbf82d2))) (q (q (w 0xd740b4856c82bb 0xf4c1c088e28b03 0x81460b4dab8236 0x10f42218ac29c17) (w 0x23740a988509c1b 0x384612982e89c1f 0x4763e3811d0f09 0x1d02705ce0b063d)) (q (w 0x45c40146e18dc2 0x45c3f54e139186 0x46c5464e15908e 0x46c4ee87f0951b) (w 0x476297811c9c2f 0x2e02297ca591125 0x8ac32e4b818236 0x59c49a82810506)))) (q (q (q (w 0x3fe08d80fe8cbb 0x1152081c11b0205 0x46c29444558236 0x149608d85248a53) (w 0x412080c11b0201 0x46c25b41058236 0x12ce08d84b2896f 0x1162293c11b0a4d)) (q (w 0x46c22d44598236 0x115e08d845688b7 0xf3a25cc11b0971 0x46c1e843cf8236) (w 0xf3608d83cc87a3 0x25e21e9c11b07a5 0x46c34049798236 0x277608d89dc8d03))) (q (q (w 0x28524ebc11b13ad 0x46c4914a158236 0x270e08d89c29247 0x2a2a544c11b1511) (w 0x46c5434a8b8236 0x1b4e08d86d2950f 0x1a2a48fc11b123d 0x46c3bc468b8236)) (q (w 0x2aae08d8aaa8ef3 0x18ca4a1c11b1285 0x46c55b46338236 0x2bd608d8af4956f) (w 0x34b25a3c11b168d 0x46c1a54d2d8236 0x2e5608d8b948697 0x2c7a606c11b1819))))) (q (q (q (q (w 0x46c4924b1f8236 0x303e08d8c0e924b 0x2dea494c11b1251 0x46c3b14b7b8236) (w 0x244608d89108ec7 0x2702621c11b1885 0x46c3bb49c18236 0x305608d8c148eef)) (q (w 0x2af248ec11b1239 0x46c52a4abd8236 0x275608d89d494ab 0x3492116c11b0459) (w 0x46c5224d258236 0x2bfe08d8afe948b 0x34ea4d3c11b134d 0x46c6b24d3b8236))) (q (q (w 0x203e08d880e9acb 0x367269bc11b1a6d 0x46c28c4d9d8236 0x356e08d8d5a8a33) (w 0x342a258c11b0961 0x46c6444d0b8236 0x2be608d8af89913 0x33f23ebc11b0fad)) (q (w 0x46c6034cfd8236 0x282e08d8a0a980f 0x2ae26d6c11b1b59 0x46c6824ab98236) (w 0x194e08d86529a0b 0x25ea3b7c11b0edd 0x46c5a9497b8236 0x138e08d84e296a7)))) (q (q (q (w 0x132a6a6c11b1a99 0x46c6e744cb8236 0x9d400682028237 0x373e387894284eb) (w 0x1faa70cc70708b1 0x334a047cce9011e 0x268c22d4cd3802e 0x386e1a2845a9347)) (q (w 0x33b607f88fd19d9 0x40a684cd090f21 0x6bc6634e1d8082 0xfee00683fa9c3f) (w 0x1b7a583cb0707a1 0x14a2240c481090e 0x2efa243c31f1306 0x23d40804bbf8426))) (q (q (w 0x20ea4b4c0c112d2 0x12c1e8483b8146 0xf9426885269c43 0x119c12d8cc29c47) (w 0x40212dc63504f6 0x21c3274cc38182 0x389e06a8cce9c4b 0x14a2519c1851465)) (q (w 0x1b52714c8f30e2a 0x7a2715c43100f2 0x5c439d41e982e2 0x7b40f58071005a) (w 0x24ec35181030202 0xb4327473b8496 0x353408081eb00e2 0x1a7602588f30d3a)))))) (q (q (q (q (q (w 0x5842be82a10a3d 0x7a60f485908a3f 0x1b4418f873b0639 0x2a403780fe8afb) (w 0x1a8c6af406f810e 0x96c30c40878da2 0xdbc531827e84b7 0x1274152846b04b6)) (q (w 0xa14168831886df 0x6540cd864d0276 0x1a8c0f681eb029a 0x3d22c8c2ff0da2) (w 0x24ec34540f580be 0x2aaa531c1050e77 0x18d42fe4d4d936a 0x67455b45fd8c5e))) (q (q (w 0x38b612c82409abf 0x38be1b8836d1501 0xf82718c1651279 0x59c2b644918922) (w 0x96e24e825a9c67 0x209a71ac41b1519 0x106c25c4e378e0e 0x38ee29b88e49c73)) (q (w 0x19a386c70d0971 0x35dc0d94cb5996a 0x5226bbc1c90732 0xb2a71ec2a9054e) (w 0x8dc4344e3f85e2 0x390e4c787129c83 0xafa722c73f0b6d 0x116a723c1c7037e)))) (q (q (q (w 0x8dc1604e498836 0x6d60da834a9c97 0x4025a8c51716a1 0x269c41e4e4d807e) (w 0x1f624c2c98510ca 0x21723b3c85f0ece 0x306a3ebc7d719da 0x1d3c3bc4c1b842a)) (q (w 0x393e0d78e0a99db 0x2e52728c3430aad 0x43c5424b958836 0x394e04b8af4950b) (w 0x358a346c68d1555 0x136426b84b9070e 0x2aac4a983411396 0x2dea1c3c3810e92))) (q (q (w 0x16726b1c5450a7e 0xe1a72ac1350272 0x106c3a48d630646 0xe0455587391caa) (w 0x1d260258104870f 0x12e408283cb08b5 0x332e6658cd09ac7 0xd2a57dcafb0d15)) (q (w 0x1aa72bc9fb1c9e 0x18ca72cc04f0036 0x13fc6b749c7938e 0x8404e897e89ff) (w 0x25fe26985248043 0x88a6b7c8f501fd 0x40272dc13f0286 0x1cf43194e5d8096))))) (q (q (q (q (w 0x39860b48d449cbf 0x3432587c179161d 0x1bbc4a14e6384ca 0x271e1c089c69ccb) (w 0x12e2733c4d31381 0x39ae20d8e698702 0x39b64228841109e 0x1fc43fa8e6b0ffd)) (q (w 0x35366a6862a9cd7 0x1b7a737c39f0711 0x2702738c47108ea 0x38644a14e7389ca) (w 0x284a73ac3451c33 0x2a40bb81c104a2 0x1be055831f00de 0x1dda054c2d71a99))) (q (q (w 0x83c70240ab8bde 0x5de18e831b041a 0x9461f583ed136d 0x7ec61481d11b29) (w 0x2ec165425d84ba 0xc7c36388f315da 0x34040fd825d040a 0x44c02a88910506)) (q (w 0x3744027879f1002 0x23444a0823d02ca 0x94c1d1874484bb 0x16642ce861b0bce) (w 0x8345fb85370636 0x23743a786d10e7a 0x1de4345863316a2 0x14f46608be302da)))) (q (q (q (w 0x64c0d781a911c6 0x1e7c400811304ba 0x234440d8dd1009e 0xa0c11e822b1a02) (w 0x1dde0b288e91282 0xa8c6ca81a904b9 0xa0411e89410eee 0x1bc18d425d82ca)) (q (w 0x9c33686590d8e 0x1a044a1851715ea 0x21f44008d01021e 0xc6a037c8cf1036) (w 0xa64037466d9ade 0x28c3e088a308fa 0x9744748085013a 0x115c55c8dc080df))) (q (q (w 0x2743e08dc30962 0x45c57a8681004e 0x18d431e88eb1182 0xabc40d887d0896) (w 0x1c1c037825d010a 0x97405188a31286 0x2aaa037c8011a02 0x4244eb425d9a02)) (q (w 0x284e38389428eef 0x1fd25fbce5f0b39 0x353641384591ac2 0x2d426b7c28b10d5) (w 0x2f4c1ef4dc18506 0x127c1db80510802 0x74c5da803897a7 0x6c1ef806506a2)))))))))) (q (q (q (q (q (q (w 0x14cc1d9840100a2 0x2b121d9c40117a6 0x1f8a1d9c3b30802 0x33c4344bd38212) (w 0xeb43424e5f9166 0x1a2a73cc6271cef 0x8dc55b4acd959a 0x39ee4c782dc956f)) (q (w 0x267e515899f16ed 0x4024b4c2fd12d1 0xa1414382d31a32 0x1a2c5a889d51276) (w 0xaf4168864a9cfb 0x350273fc0fd1a2e 0x39fc57a86d30c06 0x8d6345865b046a))) (q (q (w 0x8d26a0c1c51ced 0x39f41698287008e 0x145c363831d063e 0x9b4158831a9cef) (w 0x60273ec16f02ea 0xec45a74e7f861a 0x23c61c988f0969f 0x31842fe843f0c5d)) (q (w 0x24f221fc2f309f6 0x7fe0d781ff02fe 0x2bc059837714d1 0x102451a80568167) (w 0x3d603080f494d3 0x2c52740c04b07a5 0x8f413d4b1586fa 0x8540a44e83853a)))) (q (q (q (w 0x3a1611e85d303f6 0x4943db810f0fed 0x27864f088bc9d0f 0x1c14069807908ad) (w 0x1de43408af5008a 0x225c45484791572 0x3a2668187b50fea 0x261e18e89870d85)) (q (w 0x1c144918b5708ad 0x2ec6e18e8b8ef2 0x10dc092880115ea 0x28c04e80850c76) (w 0x18ec4604d039a06 0x1ba681cd031d1b 0x340c680834b0c76 0x3a264088e889a07))) (q (q (w 0x1c6c7448dc312fd 0x1c1468281251286 0x201a682cd010ef2 0x1c1468288b71b52) (w 0xd2c4608d010ef2 0x18ec31a843700de 0x28c04e8085055e 0x3922681cd011a06)) (q (w 0xedc01c4d05868a 0x19c0e681b29c93 0x340e31e8d029d13 0x2302747c3011285) (w 0x355c18e4dc39b86 0x3a4e63587f69d23 0x22ea2ffc5ff0c31 0x6bc2d34e959bd6))))) (q (q (q (q (w 0x3a6622084269d2f 0x21b43f28cc31009 0x3a7639d83089d37 0x381a271c2fd09c5) (w 0x1fdc4548cfd131e 0x217c3db88990fb2 0x24ec07f88009133 0x381e1f1892499fb)) (q (w 0x21a2531ce7f14c5 0xec41ef4e7f8c7e 0x39ec5434e9f87c2 0x2b7600b8adc9cf7) (w 0x316e01f8c5b1a11 0x12d625a85e10d85 0x1af44e589b5057a 0x134c18480cf0cf6))) (q (q (w 0x2bd44a6891c9d43 0x340e681827e929b 0x1a926fdcdfb0fe1 0x50c61544f789ee) (w 0x30ae097806c8d4b 0x172654786a50b91 0xf82352cb490365 0x2d2602a8359071a)) (q (w 0x14a2751c4770a49 0x10945ef4ea588ee 0xa8c6814ea78666 0x6c0974ea982be) (w 0x294a034c06900ce 0x152c0e74eab80a2 0x3ab66ed8e02839f 0x3022411c2f31045)))) (q (q (q (w 0x87c28f4c09835a 0x24fe185893e8a3f 0x13fa542c3031509 0xbf466144ff8256) (w 0x37de1988df69987 0x3a9a1d9c12d0765 0x2ab44c44ea78676 0x2ab609a8b609313)) (q (w 0x25a23bbc3030eed 0x150458749698212 0x2a617e80a8961f 0x171213ac2c504e9) (w 0x44425845c58b92 0x17261938e2a8963 0x35325b0c3011aa5 0xc9c6c24d4d8896))) (q (q (w 0x35a61808d689aa7 0x19726c2c30119f9 0xc0c2be465d85fa 0x21e18080868afb) (w 0x199a6fbc3351bed 0x2841b746678616 0xc3e187869c86df 0x2d621bac37518cd)) (q (w 0x23e408043038606 0x23e601f820b0d3b 0x2d6606980270f51 0x56a633c3510679) (w 0x1c0c84e2b80aa 0x3ac623b8b809d5f 0xbb617882ed197d 0x27c40c480551b69)))))) (q (q (q (q (q (w 0x1faa0c4c35b12c2 0x81c58742f18516 0x260e4c18ea29b6b 0x2ea270dc0971c35) (w 0x8145234eb39a76 0xb6e16d86b8948f 0x201235cc41b1449 0x32544914837906e)) (q (w 0x134c3da4c95924a 0x14a429384791b52 0x360c0774eb58896 0x1eb414c886a9b07) (w 0xa3e147891e9d6f 0x1fc444280cf10b1 0x39a60678e689d73 0x317a569c17f15a5))) (q (q (w 0x26ec3fa8e931b9e 0x4541f489c098bf 0x3af668089d49d77 0x3afe08380f11c05) (w 0x20f2760c2f11005 0xa2c4744d6f9ade 0xa2c5bb4ec390a2 0x38a671481009d8b)) (q (w 0x225267fccff0fed 0x12c4484ec789a6 0x21b2765c8011d93 0x274e4e987cf05ce) (w 0x1152763cec71109 0xd40784ecd868a 0x16940e785ac9d9f 0x365e6cb8890839f)))) (q (q (q (w 0x3b4642680970ff9 0x3b42543c097150d 0x115c22a8ae1188e 0x2752570c45517fa) (w 0xf9c5c64c4794be 0x192a768c5250a52 0x5d43158baf038a 0x2ab2769c31d0636)) (q (w 0xaf415d802d0372 0x1e9c14c88029dab 0x37e1b280de9daf 0x81c0ca82d3060d) (w 0x60008098860f 0x3b6610982171841 0x139a76dc63f1001 0x103c40044e7875a))) (q (q (w 0x41c004806b1dbb 0x3a1c0278201009e 0x3b8610d88009dbf 0x3b7472c4edf9dbe) (w 0x3b840838edf1c06 0x86c66587369dbb 0xabc0ef894b1966 0x100c0b28c5e8e6f)) (q (w 0x13c72c8201081e 0x252e10d80bb01aa 0x3bc01a8ae70165 0x86c4a580eb141e) (w 0x1fec083807d1002 0x3b746be87371dbe 0x13c2e340b398aa 0x6a401981dd1836))))) (q (q (q (q (w 0x41c0598ed91842 0x3b7462a8d7d0e6e 0x97c05840b397ae 0x3143e7425f816e) (w 0x316671885d0186 0x223a39bc2d50fa5 0x674407494b833a 0x317e14487b498ab)) (q (w 0x2112665c1130f25 0x4243f04ce39ada 0x1c2446e4d6d9002 0x35f645188b311c6) (w 0x3b660e980650449 0x3b76401847d0f4d 0x137a76fc2a51a21 0x3b86293891308ea))) (q (q (w 0x192a771c2990f49 0xa141438bb11a3e 0xe7c1d485969a3f 0x5f40b885589dcb) (w 0x2b5e56b8c9a9dcf 0x3ba6433853710c9 0x2492624cc49109d 0x5c2484eeb88ee)) (q (w 0x3bbe0ce893e9ddb 0x3bc65c28e2f0679 0xafa779c3f51739 0x1cd42bb42bf9472) (w 0x3bd637783d29473 0x297277bc699034d 0xa0277cc40107fe 0x168c0ee4efb9982)))) (q (q (q (w 0x13c4073877f0b3e 0xf64299856d01d2 0x5ac058801900ae 0x200202bc2ab013a) (w 0x343a074c79f0226 0x18443a14d0f854a 0x6c6c545678ace 0x98613080f08c23)) (q (w 0x48e1f481231249 0x33426880fd1ab1 0x12cc22d851d08ea 0x1d0e20d88270972) (w 0x17aa6acc0cf0971 0x1547184ced99da 0x1cee39d81009b17 0x283c06a811d16a1))) (q (q (w 0x80410282831ba2 0x121e14c84869c63 0x3bf63de88df117a 0x23943df8487117d) (w 0x257463d8efd1a4a 0xf841f183ff06fa 0x9dc04e8015194e 0x340409f823d0452)) (w 0x8146a281a90326 0x14f422980550402 0x121e0b28d031b16 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10256632915856673923083),(1,1805979736741134346),(16,824251651280019604),(33,113259361722383),(38,193138595101796551330933891082),(43,12455186037271655928934516655495209296122922935848128478314632),(49,53199119357155448965939336),(52,67707520536673203013140620),(55,131953946189999),(65,65289816399338940839149704),(67,130872972157180921396854798),(71,117659959230487),(77,14462634693044667080722),(84,68726725247035),(85,563016481123303486),(89,842269347316768798),(95,67962582269071984779177599206112337934),(98,981886983817388059),(105,222849156487367541195838472202),(111,25942769225122153660669548427196984680334556897306),(116,16107307041),(122,66498631664601462463430801),(127,10551816850933027127318),(128,10551816850933027127310),(129,10551816850933027094542),(130,10551816850382935736334),(134,123155504037921),(140,10470228001),(141,86446682307337513307734038),(142,10470162465),(145,3579064710501731868689),(146,10201341985),(157,14905419600110310195234),(167,2089335797133173826439968242941962),(170,1324114368627277863),(171,1324114369164148775),(173,96768768680078),(174,1121523314097250473),(177,127008761233577),(185,891425031574011810672575840326),(187,7870367244415686439280907911430161),(192,516126),(193,9150666051479267893455),(195,594274089419844137426158207116),(196,1117024664487059631),(209,10994520702001000833034),(210,10994736874783114616842),(211,10994736881380184383498),(218,8633913997742928543790),(225,132503365976118),(229,1053945129088696474),(231,1058470170803470504),(234,129206173704365),(236,76171182140359338062487722),(237,138554573168781),(244,3367551376800435435113348226649338853659590690),(248,12349530255),(252,792729753094307879),(254,792729752825872427),(255,1058448728514699406),(264,247603725700719154157431570448),(270,8892389092256384262289),(272,1135011021960126620),(274,131953275027600),(275,128658364358839),(278,20771215838525594552040946039781605407),(282,1115127104774112050517557689388554705292091402),(285,11289668611578937106450),(294,1013428126947156118),(296,117269494288329120636485649),(299,103916131229862),(301,75264192528635954593996950),(302,416),(303,7969808679346279465096),(304,66497598520821549844570252),(314,6899906540717217112215),(327,4464634531777159290905),(333,614054529363309102598229131288),(341,136351858475181),(348,11584825526706189451290),(349,1414163272303001642),(350,1414163272303001626),(351,37783211921946417352228890),(352,1414162721943142426),(364,114363101986953),(365,14020088509751536082989),(366,11585118260681968443421),(372,2515266397298923014271456770277404),(374,1139535512979595432),(376,100063678767134),(378,76472675473257231524511897),(379,76472675437228434505547921),(385,37783396411922744837668895),(386,1135026960985923674),(387,15975709130773181620269),(388,10551947470165694996494),(391,8377647825138995449960361045000223),(400,1015838),(407,14794739153262386675778),(419,1468220762757857351),(420,1468229558850879559),(421,11677450286),(422,93700606493217123155779634),(437,8412701699742960402574),(439,9187559539076192723097),(442,614090803631948683272315519126),(451,37782879876064335702245407),(452,12175256455500821782538),(453,12175328519691929477130),(455,71032804631086303169601739),(459,1053962723690922138),(469,15100985398),(473,8412728721339046895761),(476,71032804604059206840533146),(477,1058470171273437386),(478,130306826453197),(479,1819518574713471015),(482,152227352245898735853438927593588259653467480052457842288022380616),(486,1504246261309063238),(487,1504246261309063182),(488,1504246261309030414),(489,1504245711217672206),(490,7505368117057443985594019069214804),(493,968388282987135121),(507,70730204169238078947467406),(509,14631493775),(515,1026944424327389329),(516,1085492868750647441),(518,11585037196439035723823),(529,12470404365078758055954),(539,1753174),(543,9335115471218166620317),(547,91282533294896190184472590),(553,127008761307319),(554,1540279456911474758),(555,1540279456911474710),(556,1540279456911376406),(557,1540278906820018198),(558,1396182408629755942),(576,123314123386405014953541657),(579,512563700335440495096626282583),(582,2434136767347830231678982132613144),(584,1053962173465280654),(586,8412728729038447386839),(591,1026944424662892697),(593,127558852665527),(594,1121521666105114777),(596,1117015867454570648),(597,9150404814659709632569),(598,9150593986187239162008),(600,3579078225698660540441),(601,1558296054712647754),(602,63145347823020697107979014712485896223),(603,1558296054712582170),(604,1558295504352788506),(612,990912328638873675),(613,542278793642921171429886263318),(618,1135030266030686301),(621,37783396384884653593722909),(623,123314123386407213708361757),(625,409860003831472150),(627,2211030263823540322784191168659484),(628,2515266406971510306941989988876316),(629,16644841592),(630,62871669612204502599975048),(633,1139536064883155144),(635,1139531116610969805),(639,8301958157414907936913),(640,1139536064882999453),(641,203424885522482),(642,4612208489316584243260),(643,7140032177226189398194071995605024),(644,12987052816778052313120),(645,240188175866973202366140203030),(646,3615971714397513334806),(647,856684733725584296523751243802),(648,131955624083656),(649,12322888959833724805134),(650,1876193),(651,3383358),(652,106394622792095407274688544),(655,8892371075658583056529),(656,127008761258150),(657,13208413748962376736809),(658,1585320401323098144),(659,1585320401323032608),(660,1585320401054597152),(661,8523422700980246069390),(662,14497276047),(663,1135043459364593742),(668,194620672491619),(669,1884387),(670,1917155),(680,1135036313881764015),(691,1080990919330308294),(698,1621353597059530792),(699,1621361843598065704),(700,14631510227),(702,8782530966338077492384473463119886),(704,127008761372847),(705,1117024664621465800),(706,1117024664621465768),(707,1080992019110232232),(708,1117020816129196200),(709,1117024664621220008),(711,8412557571909225906329),(712,71946493676244855658828510660783128590),(720,130305953980587),(730,1639370194860736556),(731,1639378441399271468),(732,1139543212648317098),(735,76473229087284912872612040),(736,1139539913509134509),(737,8670987640872774353070),(738,8855504637148823773366),(739,76171182140358783877128334),(740,247616118444883924500303011850),(741,1135037413930401964),(742,1135039063399170220),(744,62476170260686008290953803965177364546),(745,1085468127255675049),(764,40046563386632417214437304985979387936),(765,112443752373287389384572978),(766,9335115471769600229555),(767,5111783784385452552165879436468403),(769,14351864159359312584731),(776,7969745628951496261777),(778,9187446931491174793366),(785,170161290163813531935665755039884986646562),(792,16174022686),(793,3473470),(801,1751936541212688394),(802,114363102060686),(803,1769950939722170378),(804,1787965338231652362),(805,14315123789751604543522),(806,1823994135250616330),(807,1842008533760098314),(808,15089887040847405711394),(809,37783396411922746716946464),(810,3449143),(811,3481903),(812,3514655),(813,3547451),(814,571983612963129055019895357466),(816,128657693171867),(817,3481873),(818,3514641),(819,463901001343385614),(821,3318039),(822,18740564065534770753519638),(823,113811266068646),(825,3318043),(826,3416349),(827,3514653),(828,3121439),(831,1117015865104793657),(832,279240771163570190),(833,118761685909711),(834,32947139636544433371283490),(835,14794739135668052885538),(836,14499591248083033849922),(837,3539006),(838,63777177845810),(839,3186983),(842,3186987),(845,3350827),(846,18740564029505973734555662),(847,16624574905800796888285198),(848,65288783476248604570755222),(849,3547439),(850,1053942380376735915),(851,3186995),(854,3350835),(855,3383607),(857,1121523315976298665),(859,3547447),(860,13651153631025050607666),(861,1396148323769171990),(862,3416379),(864,1062978719844098255),(865,14020088509750865256508),(866,136355885244595),(872,3547457),(873,279253966913945622),(874,247613398103517356855681761290),(875,503638508511075218679651362702857299361826),(876,14647165200672710262850),(877,3187015),(878,14942313105852063088706),(879,15052993570294320398402),(880,2990435),(882,252563344724350999822212415498),(885,74962256293718159898493070),(886,3481935),(887,3514703),(891,3285329),(892,3187027),(894,3318099),(896,3383639),(897,4219253764885110406635521900691482),(898,3449175),(899,3514711),(900,13651072556336153288754),(901,2842945),(902,1292583126337929242),(903,3514715),(904,1630361895557636173),(905,10551929453568162258970),(907,1117024664621359281),(908,945838393240854617),(909,3514721),(910,777502516148493539412450148399),(912,29319698108430187871027217),(913,396364600662482975),(916,8412710711340798935190),(917,3449191),(918,3481959),(920,8523377666084021330070),(923,927827290380279867),(924,3416427),(925,279240771163602958),(926,3481963),(929,258939180843084754270878627466641612148047331908141087),(930,37480722140563735033741346),(931,614085967227491212646754500640),(932,86441110967258649601458198),(933,9335106446426121814170),(934,3416435),(935,3449203),(936,3039585),(941,100617260548239),(943,3088737),(944,8412692696942356586638),(945,36574286156395326617550880),(947,792349331851433204911765389344),(948,2454431560583041301546289728946210),(950,203423812059234),(951,30789479956497),(953,120410483581133),(954,3383667),(955,68722698215453),(956,3440702),(957,53330340937759),(958,3800439155134609088574),(959,8634058125577939419334),(980,10551929453568162258958),(1002,7895909108658951888924),(1003,708167595791297905581151739926),(1012,1121523315976560841),(1027,1540281106246066198),(1031,32989308600346),(1041,1139531114798792861),(1043,1540281106246066246),(1044,1053956124741853350),(1045,37783396371373855517114400),(1046,1022431478515605702),(1047,100616454479923),(1048,355810211233259542),(1049,69823878784448976383066262),(1050,16980033590),(1051,1134986279256711183),(1052,12214829110),(1053,118761685901495),(1057,127007553347729),(1069,9150593984536695742522),(1100,37222805977165798126282607023404498976),(1143,125359158403281),(1144,1058466322848489614),(1145,3383583),(1146,2629919),(1147,11437373169657520209951),(1148,18740564025002374107185169),(1149,1117024664016846937),(1150,10551947470165694996502),(1151,1058459725644046478),(1152,1292567181674283040),(1153,102816283074587),(1154,3449209),(1155,1697891148406128672),(1156,8264979067335235330075),(1157,1026940026482163865),(1158,12215238719),(1159,57128644878783260614418486),(1160,36574286124865180886564896),(1161,1585320401054597151),(1162,8486484160886587252763),(1163,123615875086320927760375818),(1164,123159127375905),(1165,3088695),(1166,32989308665882),(1167,544999332492329016),(1168,37782510941179012079419423),(1169,436899747295903776),(1170,436897547735777312),(1171,3383611),(1172,481941789675601958),(1173,127008761307311),(1174,1058466873409683663),(1175,100615380738099),(1176,74962256293719262832951494),(1177,114363102445719),(1178,1040432681274695830),(1179,8412692695292820635790),(1180,1026937277300465809),(1181,3547423),(1182,1058448728514674830),(1183,11142297321521979711530),(1184,101167352111254),(1185,3506238),(1186,113808983597131),(1187,131951864815675),(1188,114363101986887),(1189,8634004010904221769771),(1190,455617245100933824002987909146),(1191,108205613165563492789141574),(1192,7674566190327676338225),(1193,3948017612972844769342),(1194,1040440377856114857),(1195,1396148323836420134),(1196,11142315338119512449038),(1197,37782510797050629058805791),(1198,15033565217),(1199,67962582269071984779177599206112215050),(1200,127558852591791),(1201,1013423728900579470),(1202,1396182408629731366),(1203,1441220604195176496),(1204,2176931990524217401358),(1205,118211795869846),(1206,2629947),(1207,264949393987766175309473579026),(1208,2213825487468333629454),(1209,8892339564757392293904),(1210,1044962122311065775),(1211,132506184548448),(1212,2213825479221526577166),(1213,37783211944481459865616416),(1214,118211393175694),(1215,12987070831177367224352),(1216,1630427866859126826),(1217,11843354684208932642848),(1218,747786514375157185341655736334),(1219,309520072249192104925478649888),(1220,1058470171944599757),(1221,3383643),(1222,2892123),(1223,2580767),(1224,72538648572195291275821096),(1225,8412728729038447321295),(1226,1040449725382910154),(1227,1139531116141191322),(1228,1693419988130242616),(1229,1026944424327389391),(1230,1445722008624758840),(1231,4611951761595419590678),(1232,199018786103370),(1233,1292580927314640918),(1234,2547999),(1235,463901001410535438),(1236,1914089222441812010),(1237,1040432131183337622),(1238,9335079442422691348680),(1239,963869287847886934),(1240,9150593984536427307062),(1241,2892119),(1242,3416445),(1243,14315123807345938333762),(1244,1135006073687965820),(1245,1491007),(1246,1058470170803519662),(1247,1008872843763195991),(1248,436899746759032864),(1249,29319845722915176140111904),(1250,15089999657227509891106),(1251,3984978655114472964138),(1252,1414163272303042586),(1253,3416411),(1254,1135044010932404326),(1255,1040432130981970062),(1256,1035947767908458579),(1257,138550948626493),(1258,34088887386144),(1259,562984041503260701),(1260,120410617364555),(1261,1040432681274720431),(1262,2066251526631850164238),(1263,128649773473822),(1264,1053968771675086944),(1265,1040450824424702118),(1266,116560246309013),(1267,1040455773166624934),(1268,66196252509633430609363084),(1269,8265123215508995563547),(1270,72543814295617704243101838),(1271,37782510941183409924735008),(1272,127007485984943),(1273,12212194965348715659298),(1274,1080987070167130256),(1275,127007553347726),(1276,16617114724944771795730637837180223498),(1277,1441182670238515217),(1278,120410080493651),(1279,1058470171944542378),(1280,1053962723422486682),(1281,1711436585998450748),(1282,37783211921947516931080224),(1283,3039543),(1284,65289669010057027776749704),(1285,544992735422562360),(1286,113812742193233),(1287,102816753819802),(1288,14564376787),(1289,2809918),(1290,16926990841650492131688462),(1291,1085496717511073962),(1292,1693419986251063352),(1293,13208332681418425950255),(1294,138555109056542),(1295,91277847263391892178780174),(1296,1117021357562339383),(1297,828762947891413043),(1298,1666400589724663858),(1299,203423811911730),(1300,1053944579131490446),(1301,1396148323836420118),(1302,136349642858551),(1303,4611951757196500664346),(1304,9150639005139001606187),(1305,837770147884556457),(1306,1085492868750647503),(1307,1139539913039519898),(1308,1837534625711849512),(1309,1058466322848465038),(1310,119861197529238),(1311,1666447868389318759),(1312,96218408665131),(1313,11031603344631304355874),(1314,279249568330498086),(1315,96218407903247),(1316,125908511481958),(1317,3652689537967054798858),(1318,103915594293390),(1319,96218677321870),(1320,16443424979),(1321,132505044328590),(1322,481918149437308975),(1323,136351656902713),(1324,1135020363916157006),(1325,1058466323049865370),(1326,131951059410991),(1327,131953073455153),(1328,1058469622188712090),(1329,247715023680618510),(1330,1058469622188785869),(1331,14430126247),(1332,8892357580805304074383),(1333,1044962121573064870),(1334,118761685573782),(1335,120410617782426),(1336,1080963428250878096),(1337,1013428127954157718),(1338,1026944424662982860),(1339,118211594543254),(1340,1026942225236975816),(1341,1026944424931451080),(1342,113648325319812955382153272),(1343,1026938926232289433),(1344,1058466322915647686),(1345,6715263390866586460175),(1346,1288077324264357913),(1347,86441406101657428185833501),(1348,37781108803954884980383758),(1349,563016479780880440),(1350,414381199000584218),(1351,1080994218401956011),(1352,4612122917624860983358),(1353,247615514018881117783834509330),(1354,127007620407462),(1355,8634067138824709456076),(1356,4612122917624927993888),(1357,11806479191216153165853),(1358,36574286084318489246892064),(1359,916185040805901156987932467227),(1360,68916704768358342830153928),(1361,936845490254913676),(1362,1040449725517127830),(1363,12765709902292852490266),(1364,1013413832088191132),(1365,3407934),(1366,262473513392659557448776220682),(1367,1139539913509298381),(1368,102815746965565),(1369,26296202859679909463449626),(1370,32947139672586426409041964),(1371,32439284351002),(1372,4612122915973915475997),(1373,12282306713),(1374,66524144861216),(1375,1589839395724034140),(1376,127008090284182),(1377,14497276114),(1378,13960339658),(1379,113813011087511),(1380,118761685827751),(1381,132506252337354),(1382,279253416822489110),(1383,12349530290),(1384,1117024664621220025),(1385,100617193595030),(1386,109413689344166),(1387,74962256293718160569720998),(1388,15571149026),(1389,1040432681274704047),(1390,13960339623),(1391,94904624852840169098043423),(1392,103371644007166285533864018),(1393,1693481561117065304),(1394,1058448728716075162),(1395,11812593815),(1396,8670987648019868516461),(1397,1040450275608510671),(1398,86441110967250403264249873),(1399,123616539322239865447612450),(1400,120960976576539),(1401,127008023134391),(1402,279240771163602966),(1403,6126025544605040431963892701560870),(1404,12322861933837510909966),(1405,34088887451680),(1406,16711598134),(1407,1116992767172804638),(1408,128654740144299),(1409,14020088496555785945139),(1410,9298240006267967471818),(1411,100953275899579284265820174),(1412,2028466291749552967052931537059858),(1413,26296202859679909463449614),(1414,63140865388218089759925032312006836290),(1415,31738066224962816346259490),(1416,12214796342),(1417,1445724207648178236),(1418,120402764980251),(1419,120960976511003),(1420,76171182131347190535807180),(1421,10552235715936553009183),(1422,118761684885527),(1423,68723436552224),(1424,544757697290793403921059741836),(1425,14430126223),(1426,127558852821031),(1427,113652309244507546731610184),(1428,1026938926433222798),(1429,12685066419),(1430,11806461196059500052505),(1431,1040432130981044275),(1432,981903480452710598),(1433,102816552403098),(1434,123709756661965),(1435,14353233284986947026994),(1436,1085494518957662409),(1437,118761685852343),(1438,111838108835818465202454612),(1439,127008090284185),(1440,972895730301067417),(1441,1044962121573015718),(1442,1378133375638200343),(1443,1504253408134668358),(1444,986406529787338927),(1445,1085496717980950733),(1446,13318999609771288756258),(1447,7564079388915934544008),(1448,34088618950688),(1449,37783211944482009621430304),(1450,1711436585663037499),(1451,120406858768467),(1452,3189129079498663883898924197570815715130433554),(1453,120960977158219),(1454,69823878640316744065187990),(1455,1026942225773822109),(1456,96723215973965194959642656),(1457,4612122917624927993887),(1458,846779546498138282),(1459,102266863665302),(1460,127006076756118),(1461,1540278906014392339),(1462,1085496717980852429),(1463,1121521666105204940),(1464,554653358258817627955743113248),(1465,127008090284215),(1466,990912328907784394),(1467,1441220604195176480),(1468,1441220604195110944),(1469,63778251751486),(1470,65288746528717261354746001),(1471,1116992771535577142),(1472,36574286124867380446691360),(1473,1044962122311327951),(1474,1058466323519676623),(1475,1013430327044595917),(1476,1085492866602901649),(1477,128107534688406),(1478,123315045737123898500644930),(1479,972886933268275348),(1480,8412701696994047139994),(1481,1666400588180938805),(1482,846849518089044367295929499720),(1483,1040445877025063113),(1484,76473708738656327737770163),(1485,15089733922307694649371),(1486,1058460275534569670),(1487,129207314809039),(1488,1117015867454570701),(1489,163425616602537183590800834570),(1490,1630397080533745738),(1491,203421664428114),(1492,11437373169657520111647),(1493,127007486197935),(1494,11806479223652149010464),(1495,114859759342597480827494432),(1496,14315123789751940145186),(1497,14942272563556993196059),(1498,1026944424931295389),(1499,1441184319908610073),(1500,14905419600110645796898),(1501,102816485294234),(1502,1139531114798727325),(1503,127005338476689),(1504,132503365746742),(1505,1711436585998450747),(1506,1085481321395208337),(1507,1058449279075868826),(1508,100617126535310),(1509,132504976588878),(1510,1085463728604979342),(1511,8670987648019868377263),(1512,28723388447),(1513,1116978477548183583),(1514,66498447071048940483936400),(1515,2072606),(1516,1085497266527871025),(1517,8671005655271283835054),(1518,118211460325521),(1519,9335079442422691332250),(1520,76171182131347188388020378),(1521,15503999119),(1522,11806479189566281744401),(1523,1666395640378646583),(1524,127008760971415),(1525,1085481323207401670),(1526,120410886193306),(1527,109413756493974),(1528,127558852329623),(1529,1053965465220816927),(1530,6899906536318566621334),(1531,481939041164967978),(1532,129207784546474),(1533,12322906976431257542726),(1534,1035941169831927838),(1535,118209782366383),(1536,1135030261869445181),(1537,927843788289327131),(1538,131953878859803),(1539,12987070831177165439005),(1540,1085496717980688557),(1541,65889777844154731103141898),(1542,100954161410918086504693774),(1543,68723436568618),(1544,19949416053143706691321866),(1545,837768498281513018),(1546,563016480049315900),(1547,11812593834),(1548,846779546699481242),(1549,132503701938349),(1550,13651576987533643063346),(1551,12416393279),(1552,98967590600734),(1553,100617260753049),(1554,1040445325658235025),(1555,102816753819818),(1556,101716571013289),(1557,554660008236426882932139982984),(1558,7969898751338826875028),(1559,837765749569536142),(1560,842269349196808334),(1561,1080977166776803345),(1562,100617059385486),(1563,102266863739030),(1564,9150287705671201398812),(1565,9150566928848098377817),(1566,9150634525731381903510),(1567,833266548525547670),(1568,10551974491763392094230),(1569,53330005327897),(1570,1134986279055695888),(1571,8855220860884745682976),(1572,1053968768856514614),(1573,127008760971369),(1574,100066027626524),(1575,1058470170803527855),(1576,127008761053359),(1577,96768768680081),(1578,481918149437284378),(1579,118209849516198),(1580,1085496717980590253),(1581,614082942625356764696279244815),(1582,3948013103325701980174),(1583,981868287690743863),(1584,990912328639144093),(1585,8375664084311025746090),(1586,1117024664621359272),(1587,1026937277166223559),(1588,13355929156955920621615),(1589,1135026959375114270),(1590,8412728726838752960665),(1591,1121524412602171542),(1592,113811735838895),(1593,1058466322915647630),(1594,1013423729169260689),(1595,1139513522210095258),(1596,1117024664621293736),(1598,1117015867252736089),(1599,684613670324084766),(1600,963836847221055518),(1601,1085491219280551951),(1602,128104850071694),(1603,1053962173465305230),(1604,103371644061157803948630038),(1605,101167352119471),(1606,927841582420713487),(1607,1612347497450889254),(1608,8670996655768945770638),(1609,9298086833846011830353),(1610,623984045235574534627597467680),(1611,96768767614991),(1612,9298194954321929101383),(1613,9150666051479267508390),(1614,1135035757280157795),(1615,936862535235526801),(1616,1040433780853498025),(1617,8707921672960638042284),(1618,6863017558368784269462),(1619,114363102257303),(1620,9298240006267967209642),(1621,1116991675178483832),(1622,129665559276916373820473366),(1623,792729752825061391),(1624,13355924648408021327914),(1625,129205167063215),(1626,71636529450420747830935688),(1627,1666395640378908759),(1628,8412728729038313152669),(1629,138555109974133),(1630,9298276004824792498293),(1631,124806650757288),(1632,8412557571359201657000),(1633,10551803340134145040398),(1634,138554572218485),(1635,981888085410529436),(1636,12617982822367774367769),(1637,981863889644036127),(1638,990912328102273181),(1639,68915671624569631903293594),(1640,1058448728514674833),(1641,13356171447),(1642,8412557571909225906343),(1643,3357663246472329019406),(1644,15100739608),(1645,119853277724705),(1646,810742502202212376),(1647,927840490828922958),(1648,8486430115490425069607),(1649,8043618185727237677083),(1650,8265123242997524987979),(1651,96768767647783),(1652,963870386016215063),(1653,8633913996085943459883),(1654,53881573195826),(1655,1008905284121591904),(1656,1035926881885814886),(1657,13355924640160543039530),(1658,3367548648892281095422663763606074239930875922),(1659,10884029392041627942946),(1660,122408351372412926619615298),(1661,8412557571909225906326),(1662,15975961265830048776214),(1663,1008919572671488015),(1664,63),(1665,1121499123901980838),(1666,12618036867212570648598),(1667,74962256293718160435437736),(1668,963849490866233359),(1669,32989308706842),(1670,108816532174561988472799270),(1671,136901479940249),(1672,127005942538393),(1673,1040455771086053551),(1674,13872496542762075299913),(1675,117570471175457090184601610),(1676,2028404386283927211470834052096027),(1677,67133518578305132504567109716080394274),(1678,122406174417886809864421391),(1679,64473683330875471024555292341729280034),(1680,128657893703713),(1681,828762948696719399),(1682,481941789944037418),(1683,123323642009937538569273382),(1684,59485386955573298366970991795922845730),(1685,86441553765684210439553055),(1686,3383355),(1687,2028404384168196360188290884845583),(1688,1134992876125462556),(1689,1116992773615460380),(1690,9298276025712023183453),(1691,2914864804417272725521),(1692,9298167937122211668057),(1693,34088149114895),(1694,11806461176816637050897),(1695,1135020366264647741),(1696,32947139713105627372126242),(1697,14955417426364607916704153666395979791),(1698,113811198918822),(1699,9150233632238566301712),(1700,842269349196734606),(1701,9150593952648576835612),(1702,12618554831197564493894),(1703,824254950418817166),(1704,1116992772810154000),(1705,30226355597675110175358986),(1706,9298140877039728304144),(1707,138554572505149),(1708,12765556771658043711519),(1709,4612095878432226017311),(1710,206716307021912),(1711,481917599077490714),(1712,8043744286519219970071),(1713,471007626116393116615566973361070117437462),(1714,3579078220201102409754),(1715,55617266144289887205113992),(1716,96723363809133159824875552),(1717,2535548817784198423396314847182882),(1718,16107405345),(1719,1116994974383554617),(1720,247613398288011824690650169360),(1721,127558852731046),(1722,2069053383902744706180982057000994),(1723,70730204164734479723012267),(1724,13208332681419566997542),(1725,2028404384168011874736454016057359),(1726,111834493805477350518472754),(1727,1117005969499996217),(1728,539769061058762446553242501160),(1729,623988277582909994478114914452),(1730,15975961257583711567894),(1731,1026919682966642856),(1732,13208350699117684908079),(1733,1058459724436398255),(1734,1080992565912002603),(1735,86447494243346117275418638),(1736,927843781712404495),(1737,11584825526706189361181),(1738,131953476337832),(1739,1080990368231252039),(1740,9150512885652569923662),(1741,981883686357368922),(1742,871584748658467005220858331168),(1743,6862837345655286128655),(1744,9298275989428407902297),(1745,9298275991627162722397),(1746,9298086840441269624910),(1747,1135039057962475613),(1748,9298122867041077305433),(1749,100954161428869262558674958),(1750,708163969013839053447290413078),(1751,9298140900131283918875),(1752,74962256293718162583183510),(1753,9298212957725321977899),(1754,31738066224962816346284066),(1755,15975362285431414972430),(1756,68917073739273562312286415),(1757,1040450275608486038),(1758,8670987648569691291822),(1759,102266930913460),(1760,101708986712096),(1761,1080987070233772121),(1762,7896044216647773003834),(1763,74961665921321318558793817),(1764,1080987063992131671),(1765,1117024664017354841),(1766,2454461271749148072789298374869026),(1767,2842686),(1768,68915671633582329186009230),(1769,100615582834774),(1770,56825306493165181198278796),(1771,10469777441),(1772,123159932780577),(1773,1139531116342124698),(1774,126450683093025),(1775,1085487363474038814),(1776,24830951459),(1777,1896084170720559154),(1778,8892357580805170086086),(1779,13355924651156800397354),(1780,109416420733248411758051358),(1781,15368724513),(1782,1085481322938507406),(1783,136355616096376),(1784,6973693518111768363158),(1785,8670956116773820547214),(1786,113259361976353),(1787,14430052505),(1788,1053956124741918895),(1789,113259898847265),(1790,65289853522512868277403784),(1791,1040455771220271273),(1792,1666447868993413170),(1793,15033663521),(1794,117270269065076169429549090),(1795,941305654340468768),(1796,96723215973969593140379680),(1797,11806704430571552440352),(1798,14832820437),(1799,1080990366620311591),(1800,2515308499047396165929477815418908),(1801,136354475212833),(1802,123157516566561),(1803,62262557654456870746898446),(1804,396364600662540310),(1805,103366957998188231465033759),(1806,86441110967250403264217105),(1807,8670951602728899829916),(1808,12322785372643577421855),(1809,12986944727088460570656),(1810,123615100178952994213257226),(1811,68916852234211894783967389),(1812,240186966941153587736965496846),(1813,113811266068649),(1814,12483715221),(1815,1058466323519627465),(1816,4624931663893896003732769481015358),(1817,1040455772025577647),(1818,414381199336128538),(1819,1932094273827299398),(1820,1558295504688332826),(1821,1117021358502240355),(1822,1121521663957368985),(1823,1139513521673158810),(1824,131953878032435),(1825,11621840609843316252698),(1826,1747464832456163372),(1827,1414190210337841178),(1828,111611974221965),(1829,1414162722278686746),(1830,86440483710397902728937489),(1831,96722736381154319212675104),(1832,13208337187768711700553),(1833,3210012722241076453402),(1834,199018785882147),(1835,96722736381092196402855953),(1836,7674638264415596781713),(1837,131953543487662),(1838,86441110967258649668608026),(1839,1080983769818849307),(1840,127007485976746),(1841,7302553858654304744000000899833896),(1842,2744382),(1843,4612122917624391122976),(1844,104576031409769848825667615),(1845,104580717454789893985386522),(1846,856725237389638863758914142234),(1847,12175256457150223441930),(1848,123314123386405015691821122),(1849,4612122911575868964893),(1850,3800425643785434152982),(1851,16616952421096962606098828193041743903),(1852,63140865388218089501526482497327923234),(1853,37781108803955435071840278),(1854,6491138614733418638985928229855264),(1855,15101018170),(1856,12322780866295170981919),(1857,842273747780182166),(1858,596756014607177867081553363110),(1859,15033630753),(1860,579418809022215563668775616648),(1861,542264284430116438528821035030),(1862,16711942240),(1863,3506223),(1864,96723363809133160227536928),(1865,1135030266030170142),(1866,15369764897),(1867,1062978719843836079),(1868,14363025557),(1869,708177871660764664016010477582),(1870,3357586677029776121870),(1871,113813212414094),(1872,309514329630048393312789061646),(1873,12987052816778924843040),(1874,12987052816778589241376),(1875,1139531116678127770),(1876,136901748514985),(1877,132505044328593),(1878,9335061428024181473313),(1879,8560118009301034123415),(1880,36574286124867380379582496),(1881,767549120781160885580982378511),(1882,871585958027008451779867836448),(1883,1116994972370288697),(1884,981897980947316763),(1885,3579082724900241399825),(1886,4026925088),(1887,8265132240304329556001),(1888,136351656124446),(1889,136355549462585),(1890,11806479223651947700256),(1891,9298140911124588765262),(1892,1080977163420950543),(1893,131955220144143),(1894,12618036865563303231567),(1895,66498484090639526938230929),(1896,8276094665860160089353458796740640),(1897,64475265903537215234865255472750149664),(1898,52174349017582079009859655311515041832),(1899,136349642858526),(1900,594274089530533616215502471304),(1901,1843230),(1902,1116976276444995614),(1903,136904701304985),(1904,67797767440828522424378892325744795677),(1905,702645112874147868),(1906,1630361895557537869),(1907,1612345298024603689),(1908,1053968769124950074),(1909,4464548962835691454496),(1910,1053962173465026702),(1911,91277847448039477437923375),(1912,8670996655769617293516),(1913,1085496716705767622),(1914,1932087675817869326),(1915,14905446625006609326090),(1916,1013424829015400495),(1917,68915671624570731414995094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501434,get4 s2501434 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501434 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf84162801504ed 0x5946a2805517da 0x52410c806e98f7 0x8046a281a9090e) (w 0x3404718816500aa 0x31ea243c05502ca 0x44c1be8b510506 0x232446687fb1a4a)) (q (w 0x35140c98d010f32 0x1540b28201040a 0x31ee6c5853d08a6 0x121e63d8487086d) (w 0xe8c0e389f30711 0xb8c3ef49f38a86 0x166429f853703d2 0xac099817113e6))) (q (q (w 0x1a2c35181eb148a 0x92c68086330e7a 0x1e6c1d2805c93e7 0x3b9c0bd8e6f0712) (w 0x107c327896f0dd2 0x8ac2f385eb0a8a 0x64c2ca819f058e 0x18cc39689f3026a)) (q (w 0x2d441258aab0e9a 0xc9468089d5059e 0x5ee01f857c80bb 0x2e9a02ec11d00b9) (w 0x64c4b782c7083e 0x1cb429b8d251dce 0xe26555874d0c66 0x1a2c1c4817b0ff9)))) (q (q (q (w 0x27541678b510496 0xe96319873d1caa 0xe961d28e4d0fdd 0xe943c683890f35) (w 0xb3c5a8824b086e 0x47402e89a113aa 0x12bc05d80d5086e 0x17668086330e7a)) (q (w 0x150c194838903d1 0x166c5fb81b71a12 0xb2c0c981b303d6 0x2d444ea824b059e) (w 0x1a2c351834b04c6 0x6ce319873d1caa 0x13c42628e9917a9 0x6cc083895d023a))) (q (q (w 0x1745f6837d071a 0x3a3c32c866504c6 0x121c1a5853d08a6 0x245a02ec3c31a02) (w 0x3b8457a8101008a 0xf8c08e87830f0a 0x2b1405d80d50f2a 0x1e5c6808bed1596)) (q (w 0x6ce3c887870f1a 0x25742d88bad0ed1 0x28d43d187a1085a 0x18fc2ee86370c76) (w 0x7842d785590ade 0x6cc1be8d250b2e 0x1e343c3879b0a6e 0x297410582070f32))))) (q (q (q (q (w 0x1c6c32c805d040a 0x1cb434586d11d1e 0x14f422986330e7a 0x17668084870696) (w 0x44c0bdc20b02f5 0x232c40c879d0ffe 0xd2c345805d10f6 0x2bda02ecd01090e)) (q (w 0x1a643cd82df029e 0xd6c6238a5d05c6 0x1e1c0d987830c9a 0x11451d87970f1a) (w 0x404049803b007e 0x196438d86a3086e 0xabc747868b15ea 0x2ec2c68d010696))) (q (q (w 0xe4c5f680d5023a 0x7c46378ad08367 0x2a5451d85d7001a 0x2b140b5835b0946) (w 0x275c19041e98726 0x6cc3c287c70416 0xe4c5f680d5023a 0x3404243834b00ba)) (q (w 0x545fa85ac80bb 0x28ec5f6853b002e 0x6ce028839303d2 0x104c21b8dcb08a9) (w 0x8f415641e9867e 0xa0413f801b0316 0x372c492418b8032 0x112430c424b9182)))) (q (q (q (w 0x27400d82a5016a 0x3aa42c38dc30643 0x1c6c294824b08de 0x234449c83fd1286) (w 0x114c1f184030802 0x2c21c4cd010a7a 0x318403f83a58876 0x3a1c701809d0036)) (q (w 0x234449c8389020e 0xe2620184011182 0x13345af8e031381 0x100446888c10712) (w 0x34041f1840307fa 0x2e2440043898366 0x2cc0e5806b047a 0x49408b80d50036))) (q (q (w 0x4960838deb1bae 0x13c42998a110989 0x389c10f88c0885b 0x6c692806b0326) (w 0x3a1c45d88bf117a 0x3545f6837d085a 0x14f422980511a02 0x13b2224c1070366)) (q (w 0x380c08c8b870036 0x14408381250892 0x49602e83890366 0x3a2216cc05105b1) (w 0x2fbc4b144499602 0x35a4141864500a2 0x1a2c36880510696 0xa6465544879a02)))))) (q (q (q (q (q (w 0x340c13b823d19ba 0x85c1028b510506 0x5941008d49194e 0x13b40968d01090e) (w 0x10b2243c05105b2 0x18fc24380d50256 0x49402e8389170e 0x80422482ca890f)) (q (w 0x2d4457d8205059e 0x2c00a827f0506 0x14468083df002e 0x1741c481b301aa) (w 0x32d42ee4449824a 0xa0c2c48b51040a 0x54097827f1576 0x1dcc1ef84ed002e))) (q (q (w 0x1446808eab0c76 0x4be16c853d08a6 0xf7c16cc28319a5 0x13b602e80510712) (w 0x8146b48bc90695 0x4bc3458b510da2 0x340409284870892 0x6cc1c484ed00a2)) (q (w 0x40416f8d2e824b 0x200445187e10126 0x361443e88cf1036 0x3514165834b0176) (w 0xb3c0348039039a 0x380c5a88afb040a 0x13dc1c484ed00a2 0x1a2c4a18659024a)))) (q (q (q (w 0x2a3c21f40699a02 0x6cc0348823177a 0x49431b812509ee 0xe2456e81250c72) (w 0x3942fe405d80ba 0xccc66382cb03ba 0x634660858b05da 0x340f885a30502)) (q (w 0x15240b589f7158a 0x14f431a86370946 0x7c474f406988a6 0x2a5463c8411031a) (w 0x396251835b02d6 0x394562859f00d1 0x18dc31a8639044a 0x1a6229853d1b16))) (q (q (w 0x1432072c6131a05 0x22cc474808508fa 0x25545ae87c10456 0x31e409e818d1576) (w 0x5ac07285490bae 0x395c622860a824b 0x1d4c3ba86d10eba 0x179c20d8304825f)) (q (w 0x12ca097c12f0bd6 0x34d420d89fb0e16 0x4bc45a87a11186 0x15c08e412f92ba) (w 0x89452e8b51020e 0xab4097863f093e 0x634613822b1982 0xdf42d182810506))))) (q (q (q (q (w 0x2e74002800d03e2 0x39409289f7158a 0x362c1a5843700d2 0x15bc2a485350a7a) (w 0x5ac1ad84a308a6 0x330202bc05d1a02 0x343ad877f1812 0x175c1988a5306a2)) (q (w 0x14ec30985850b12 0x15c02e818d0a92 0x160c754858680d3 0x22ac65b889a824b) (w 0x209a097c5450a7e 0x1ae43d141b388ee 0x4920eec7930f42 0x334c1ef83730bae))) (q (q (w 0x1a602b806903e2 0x2b3c4f689f50bfd 0x334c1ef86350c7a 0x5ec400412583e2) (w 0x77443e881b01d2 0x4bc345834b086e 0x4946808aab0e9a 0x362c567822b00d2)) (q (w 0xf8402e8e9f0732 0x3302092c1f119a6 0x18e42e08411066a 0x15c29d8acf024a) (w 0x17474f839907be 0x4960f88cd307c2 0x5040af8eaf19f5 0x1a41128125027a)))) (q (q (q (w 0x17474f83991b16 0x4960f88cd307c2 0x1c13c81911981 0x23620c8ccfb19aa) (w 0x64445688bb1522 0x18fc31b85db1812 0xf841cc837d024a 0x7c46698e9f07be)) (q (w 0x15c29d805d1a02 0x3ac202bc43700d2 0x235465d812709a6 0x1e6445688bb11b2) (w 0x124411e8ad480d3 0x1540b28d8b1ba2 0x2a643b78d46824b 0x8963b787948323))) (q (q (w 0x1e4a182c76f0f45 0x89418281910ede 0x1a4092834b12ba 0x340431f86370c76) (w 0x332c3fa40698506 0x29740748b508323 0x50411442259a02 0x351409282010352)) (q (w 0xd2a092c05502ca 0xa0c0348125044a 0x174680843700ae 0x1fd438487fe80af) (w 0x2ec71c40698ffa 0x4962d682cb06fa 0x8963cf803f1001 0xc164a189251959))))))) (q (q (q (q (q (q (w 0x227c46f8ea51179 0xa040c68cc0866b 0x92a1b9c54904fe 0xf8c20184011d0e) (w 0x37321c4cd0100ae 0x21f440d81c10872 0x183c5968b510c1a 0x1d7434586d10532)) (q (w 0x249449183a70a2e 0x11262588802887f 0x17421f88a5116a 0x3a1c46087c11a02) (w 0x29f221fc8dd18fa 0x145c3ae82990c72 0x200a21fcd01087e 0x229445a87c31992))) (q (q (w 0x121c21f87c0890f 0x10fe02e8e8f0e0e 0x23a43e0847d1145 0x43c401443f887e) (w 0x43c400447d8f86 0x340421f834a8963 0x13b631f8e86887f 0xd0c1d384cf1ae1)) (q (w 0x1edc41389251246 0x1c1c276863f18fa 0x1ee43de87af1d1e 0xf0c68087b50f66) (w 0xd0e02e805700b2 0x34045098949104d 0x8242f98d8089ef 0x10e41b383a70382)))) (q (q (q (w 0x2bec5a8891f1416 0x14364548923124a 0x31f428684f7086d 0x15c0288d011d0e) (w 0x13de1a1829900ba 0x229445a84491185 0x10fc1a1863f09ee 0x174680834b0712)) (q (w 0x209c23887428687 0x2f4432c87070e1e 0x22d440e88c31006 0xe2645288d310fe) (w 0x3dc2be812912a1 0x38e422d80fd13d6 0x21d440987f70836 0x1c3c3a6812f0366))) (q (q (w 0x3a3c3458aab0e0e 0xf7c19f837d0712 0x2b1400d8d010806 0x17402b80510806) (w 0x11dc16c850c8367 0xe240d988a919b6 0xf7c19f8ac506fa 0x17402b80510806)) (q (w 0x34041a584371a02 0x88a0d9c63f0686 0x1ac1d98ed90282 0x319a16cc401025a) (w 0x2df400c8ba1088a 0x88c0a0817f0042 0xb6404e806b1db2 0x163a0bfc0510036))))) (q (q (q (q (w 0x1b44102831f0506 0x5fc0838d010d16 0xe261a180570366 0xe220e4c1c9198d) (w 0xb3c0e482230282 0x340402e820513aa 0x6cc0bf8129020e 0x2b120e4c34300ae)) (q (w 0x73416543899c92 0x724033838903ae 0x1740bf812901b2 0x15c028801b0366) (w 0x45c46040678686 0x92c0bfc80101b3 0x6cc16c806707c6 0x15c02883430036))) (q (q (w 0x31f418240679a02 0x1741f184011d0e 0x62c0428c251a02 0x19c1ad805102d6) (w 0x14403389f700ae 0xa6466e406780ae 0xa0c13c8487047a 0x35247438c7d16a2)) (q (w 0x250c3838201040a 0x14403381651a9e 0x62e680805d00ae 0x35dc65383391df5) (w 0x353c6688d450802 0x1446a481650402 0x15c02e818b0367 0x2d3c6bb418b80ce)))) (q (q (q (w 0x726200812d18ea 0x361c660829d04ed 0x22b46e38826839b 0x7240e68147113a) (w 0x27400d8019067e 0x35244a187070316 0x35146688d4f0402 0x174680806702ca)) (q (w 0x2912033c05700a2 0x26e20c5c193040a 0x18d4677846f16c6 0x22b43fd863d0c32) (w 0x7262a681450a92 0x3a7c49c84a50641 0x161a0ebc05115ba 0x4a44f283330c76))) (q (q (w 0x24da125c0b7016a 0x1440eb824b0942 0x15c00d8c251d52 0x334c04e827b1a06) (w 0x7220ebc067054a 0x9ec11e81d71a02 0x3aa402e809d054a 0x3ad446041c980ce)) (q (w 0x3a1c1f18e8f0e36 0x258c31d863515ba 0x1746818cd3086e 0x724033805700a2) (w 0x4920ebcd010696 0x18f47434125835a 0x1dc0448cfc8497 0x91c5d886a70476)))))) (q (q (q (q (q (w 0x1a2c57d82631afa 0x228c555874d025e 0x22cc0928b511036 0x1c3c16787c11146) (w 0x18ec29d8e8f15f6 0x75c141829f0292 0xd2c754805d055e 0x19c0e4824b1a02)) (q (w 0x5ac07284a28113 0x26e2044c0670112 0x33bc31a847912fe 0x7243dd88ad1d0e) (w 0x51444e8e8f0e36 0xd2c0a380671d52 0x18f402e80891a02 0x3a1c6e0408980ce))) (q (q (w 0x8040d98d03040a 0x19c0e4808902ca 0x340402e805700a2 0x26e44f78d9a80af) (w 0x11e431d86351632 0x33746098cbf0672 0x30bc21b814919de 0x80410280571452)) (q (w 0x176743805502ca 0x13544e989c31131 0x15c519805c80cf 0x17602a81650402) (w 0x329c030805f01d5 0x4fc02a82010452 0x9e412c827f04ae 0x30bc31d8165053e)))) (q (q (q (w 0x28a46698a3b01b6 0x17414f805502ca 0x39ec3d3405f80ae 0x36a43ea84791b8a) (w 0x17c4e980671132 0x80410284371a02 0x8ac13f80851d0e 0xa7c6698a3b04f2)) (q (w 0x59402b8a2900ba 0x594687863500aa 0x17e0bd868a80bb 0x8ac46682d714a9) (w 0x18d456785a711b2 0x5142a588630362 0x38b456740618a8e 0xd2c03084a5016a))) (q (q (w 0x3c74f80571a02 0x343c004805d002e 0x2a12030c2a5013a 0x2edc5d888010c06) (w 0x21f4467881b10d2 0x2d4432c86d10f82 0x19e1a58e8f0d16 0x24941f18cd307bd)) (q (w 0x1846e181f11a02 0xa0c03340899182 0x17403084370112 0x23f202ec0571a02) (w 0x1e8a033cb7711ea 0x343224089807e 0x4961c6857881d7 0x2b1451e838d0a21))))) (q (q (q (q (w 0x1264051896b07c6 0x18ec31e805d1076 0x20ec2378d01124a 0x5ee31d863d00ba) (w 0x29dc49c812507b5 0x20ec5b780a312d6 0x49631e817b1176 0x20ec1ac863b13d9)) (q (w 0x1852092c1250c7a 0x28c1ac8125001e 0x17631d863d00ba 0x3a1c030849d1075) (w 0xf6a02ec63d00ba 0xd6453f8939169e 0x41c74a801b00a2 0x359a030c09d12d6))) (q (q (w 0x110c07a4125853a 0x19449c807f0162 0x18e031803303a2 0x6403f8351094d) (w 0x5240af802116fa 0x380c74a812500c6 0x2574028801b00c2 0x8604e805d020e)) (q (w 0xdea030c4410749 0x29da011c3510046 0x8474340638146 0x284536827e8043) (w 0x6a410a81fa82bf 0x4243ee417b82ca 0xecc03541b38ff6 0x1ae20080510036)))) (q (q (q (w 0x47408c8e03020e 0x1f820d9c7d30366 0x284c22d41c98c76 0x95e09f8a7083af) (w 0x2bec49186070a09 0xc862de85aa85b3 0xd0e16782cb13a5 0x15a21a8cac3086d)) (q (w 0x2f8c100837b8bb2 0x4c5f4438982d2 0x2f8c0b486ea874b 0x5ac56b827e8767) (w 0xde40c7858a887f 0xa0c13f8d32831f 0x3acc3d443798392 0x1b4449d86b7063e))) (q (q (w 0x11bc23b83508887 0x313460f815e86a3 0x182c31180aa82bf 0xb84102875d0bf2) (w 0x2bec5a8851705ca 0x1f94698837902be 0x5c3ef87e10c6e 0x10dc04f846b1582)) (q (w 0x1f2423b8c3908fe 0x11bc0e487e30fa2 0xde631f87e082bf 0x57e0af84458fb2) (w 0x57c224c3791c05 0x1f9431b87e082bf 0x7243f184799516 0x2502243cd0102be)))))))) (q (q (q (q (q (q (q (w 0x27461b4499813a 0x3b8c24c8d328943 0x7243f184870506 0x180c72e87d2890f) (w 0xc1c1f1864b15ba 0x3a3c34589250cb2 0xde43ec809d16ce 0x1f443e487db0f9e)) (q (w 0x1f2c3e38d0102be 0xa5c1498ee30506 0xc1e0e48d330fc6 0x1f4c31b8ed10fc9) (w 0x1c6c1f18add0fc2 0x57c3e88e8f124a 0x19443e5827f1a02 0x3b8c04e8cfb036e))) (q (q (w 0xa0c24383070fba 0x1f243ed82971a66 0x11140e487e30526 0x57c0e487e308f2) (w 0x23da0afc4491a02 0x7642d341c98516 0xc1e0098b2883b3 0x12ca1bcc9e7001e)) (q (w 0x14e45bd4445931a 0x193454987250bea 0x3ada224c3830702 0x32c440c44798c7a) (w 0x3fa243c1350272 0x346217ec2fd0c06 0x11dc6034499976e 0x13de27d8ccc894f)))) (q (q (q (w 0x249426783e70dbd 0x1c6c71184811246 0x1d425c450d9286 0x250c38780c915ea) (w 0x2bec33b80de8a23 0x13944a18ab91ce6 0x4c006893c8a9b 0xb744c78cc28b07)) (q (w 0x10740498d6285bb 0x161612a89aa883b 0x2bea2c7ce250901 0x2c3a2cac9c50516) (w 0x11fc491459b86ce 0xfac09d8cf90dba 0x2eb469e820d07da 0xf7a2cfc5170d8e))) (q (q (w 0x2faa2dec201002e 0xfcc5ce45c1869e 0x17f60b48cd087e7 0x2bd457d82b30da5) (w 0x181e3028afa8bff 0x1b6411984190bd5 0x1d1439f87410c86 0xac0e281790b6e)) (q (w 0x323c0f78a4506c6 0x18cc396868b0d46 0x2fdc1d18aab0e9a 0x2d6407f42338a6e) (w 0x184e1ff86828833 0x2b0a30ac28315b5 0x2c1c70e46238852 0x339c15d46458082))))) (q (q (q (q (w 0x8dc35b865b12ae 0x203c18a8a448ccb 0x133c26889b68d73 0x255c0f082ba8dd3) (w 0x67411646eb846e 0x2adc578868c845b 0x1044204709846e 0x104449470b8f12)) (q (w 0x24943fb47418f42 0x3046cf41818302 0x33623a1caf50d02 0x13bc26247538116) (w 0x6bc69288e48eff 0xdf468088df0326 0x1e461ac805507c2 0x23543c883071a89))) (q (q (w 0x28ec06d430780aa 0x23b23c8c35900aa 0x16bc30f85ed0c5e 0x1d3c39e85970bce) (w 0x342c16787790c66 0x37e442982370a6e 0x340446f88e50cc2 0x1541f0837d0176)) (q (w 0xc1c3c8886b06b2 0x15c7298852860f 0x229468080bb0896 0x293a183ce61060e) (w 0x154526479180aa 0x1e445dd82cb1956 0xbac5e983068f5f 0x305c3c881d11956)))) (q (q (q (w 0x24057847c8f67 0x96418381070026 0x35143c88cab04aa 0x9563d787b3058e) (w 0x84c3d08113060d 0x200c3d78c1704aa 0x239462e88b48427 0xc1e10281fa84ab)) (q (w 0x13c3d0811313a9 0xc1c4018d01186a 0xb2c1678b2b02ca 0x11f60d78307859a) (w 0x1cea3c8ce8511d1 0xc3423e80bb0226 0x1e443d0880310a6 0xec65981f5009e))) (q (q (w 0x1a72186c1af11aa 0x200c60b82050226 0xb3c23e80bb0076 0x1e840d7830d058e) (w 0x230a186cd01009e 0x9541f488e90c7e 0x1e84089880284ab 0x2be458b8aec88fb)) (q (w 0x250c26686ed0cb2 0x1a761f489c10c66 0x1e46186853d0b01 0x190c26682e71da5) (w 0xe1447684c701a6 0x64c5fb863906fa 0x1e4446f83070a6e 0x230c57680bb00e2)))))) (q (q (q (q (q (w 0x1a74363876b0cb2 0xabc28b89431a6e 0x2074469887f0076 0x224c4018d0111ca) (w 0x11f43d084af061a 0x2ec1cb469d809e 0x250c32c8aed0f23 0xc3444988031a02)) (q (w 0x1a74027847d0f42 0x340401d825488fb 0x95623e830d1126 0x1e82186c63f1c25) (w 0x95602a8255009e 0x275223ec7190a49 0x1a7643489471ada 0x2474546876b1605))) (q (q (w 0x63405c47198a2e 0x1cea0c7c18f0b16 0x356c42c473b8096 0x1ebe39d8895110a) (w 0x1ece40289670fd9 0x238c47583871165 0x39b23dccd011002 0x71434247c98e26)) (q (w 0x74c0e88b208f97 0x1e14087878083a7 0x48408987a68f03 0x4cc34f41218f02) (w 0x2d9234fc135026e 0x187c2cb4781835a 0x1f562f78b7a8c3f 0xb5c15e47db8836)))) (q (q (q (w 0xe0c25c47dd819e 0x32420e4383819a 0x1f7e58483ce883b 0x5d411b82851da9) (w 0x8dc0f38acc8ff7 0x2e02185c30b156e 0x200a43dc52f1d8e 0x6e418e489998fe)) (q (w 0x99c32582d30572 0x196c3688287050a 0xae64a3886884cf 0x299a44dc12913d1) (w 0x15e600b8ac90af2 0x2ada44fc41306a1 0x295c5a848d98176 0x251e11b86d2922f))) (q (q (w 0x252631985371351 0x254645484771169 0x1a324aac4131cd1 0x196c118840d04a6) (w 0xec506440d8d16 0x21946c4883c92d7 0x1334491498d90ce 0x26a63ab85fa9343)) (q (w 0x70a085c10b0fd5 0x1f3423788511572 0x70e3e6810b1376 0x2ae2256c3310959) (w 0x1f3423788470216 0x26ec41a863d10aa 0x214420285dc8217 0x1ddc31382050b5e))))) (q (q (q (q (w 0x101624f856f05ce 0x270e4298a571515 0x26ec41a88550216 0x211c3f5840508de) (w 0x214c5bf86090386 0x145c3ae876b0216 0x1f344dd883510aa 0x189a085c46f1096)) (q (w 0x70e2f78a0309ce 0xb22202ca13100d 0x354077808104b2 0x270a273c43b0216) (w 0x33a474549c388de 0xedc5b749e5886e 0x215404080ed1386 0x10ec27382f305d6))) (q (q (w 0x26ec4258ccd18c2 0x27944d0810b01aa 0x211c23787ab0222 0x42c06a89bb0756) (w 0x18245ec88508223 0x21545bf811713aa 0x3c43ae82cf05e6 0xec41da83b70a2e)) (q (w 0x127427c8b9110a6 0x11bc425890b0936 0x3544dd83ab108e 0x3182088c1110216) (w 0x11bc49184cd1422 0x42c4dd83ab108e 0x4441d58847022e 0xec60158e388223)))) (q (q (q (w 0x1ba432180cd0202 0x24c492892306be 0x250c3878659080a 0x1c1c6a68117076b) (w 0x202442484371286 0xeac423846f107e 0x211a1dbc8450fd6 0x20e2273c3ab022e)) (q (w 0x211c23784e71532 0x21143f589bb0756 0x1942088c7eb0222 0x2c7c5c68627038a) (w 0x214431b885505ae 0x212414982970c0a 0x214c41e883f1012 0x211c49185170ed6))) (q (q (w 0x139e1b3846f0756 0x20e227ccb771071 0x13e427386090bde 0x1d743638853107a) (w 0x2d42273c46f0a2e 0x181436f82d315de 0x13e62f885f30c0e 0x1c5408b84e71225)) (q (w 0xeac423846f0a2e 0x139e08887eb1376 0x16f2302c3ab1c29 0x17722dec0530806) (w 0x17ea1e6c3cd07c6 0x19443ab87351cc6 0x181e14282870d0e 0x1d9a3abc2091a51))))))) (q (q (q (q (q (q (w 0x241c30547678cfe 0x30c39d49078516 0x55413649a18212 0xdb61b689e293ab) (w 0x3ab2185c30b14c5 0x193c240477f8efe 0x27961418b7693c7 0xfd61c683f51589)) (q (w 0x33ac30e876d18c1 0x2b141be8d250b2e 0x2aac266874f0e72 0x213462489230ef2) (w 0x211c085846f0c0a 0xfd4778884f0756 0x1ccc59343f59096 0x137448285d08c3b))) (q (q (w 0x248c3bc8925074e 0x153c31d885316fe 0x11bc302883f1092 0x27ae42883ab108e) (w 0x21444f58e0707e9 0xeac423846f0c0a 0x105421c8b7a87eb 0x10e61b38e50882b)) (q (w 0x107c3b482db0475 0x2dec2f38609048a 0x1b745bf8a8b0d56 0x312420a843909d2) (w 0x20fc4048849109a 0x248c1d3810b01ba 0x211c2378605124a 0x1d3c39589050756)))) (q (q (q (w 0x214c55589b50ef2 0x2dfc2e84245909e 0x11bc41f884909ba 0x214c1d383ab108e) (w 0x33e45bf861c882b 0x10e6429883f1092 0x174641c8d0113d5 0x384230ec3b51a99)) (q (w 0x5e40e0836709f2 0x38245968a0b123e 0x10dc48587ab14ae 0x1b1c42987eb0c3a) (w 0x2bf454c84d10e0a 0x248c3bc8517124a 0x212423788451376 0x212c302883f1012))) (q (q (w 0xeac423810b01ba 0x282c1b384e889f3 0x21244e18a571432 0x241408580dd107e) (w 0x248c49283a70ef2 0x181423783ab108e 0x12bc425890b10a6 0x139a30ecafd09f2)) (q (w 0x3bc412247ab95fa 0x1e241f488410ba2 0x10dc25487ab0252 0x12bc085884b0c3a) (w 0x11bc302892509f2 0x26ec57e83ab108e 0x42c09484e6848b 0x12a612283ab095a))))) (q (q (q (q (w 0x1bec59e85370829 0x24143048367065e 0xe74424892510a6 0x13743bc874f107e) (w 0x211c54c8b7f1246 0x2e84225860508de 0x214220ac3ab048a 0x14d420a884f1696)) (q (w 0xd9c19786fb167a 0x1374482874f0c12 0x248c3bc8925108a 0x2dfc22583011532) (w 0x212423788531742 0xeac4238605107e 0x20e44108245073a 0x2d2c4f58c4886cf))) (q (q (w 0x2a6442282450a6a 0x11bc41c83ab108e 0x213220ac8510c0a 0x180442789eb078a) (w 0x1de43a7872b06ce 0x1ccc20a8aab0e72 0xf9c19786fb19f2 0x211441083f51082)) (q (w 0x137442489251532 0x211c302846f1246 0x9141ce88390756 0x16ec1e04367907e) (w 0x1e2401a83670722 0x21441fa884107d2 0x249442284cd07c6 0x18142378a991246)))) (q (q (q (w 0x9141d588470216 0xd9e48688391042 0x9141d58afd0959 0x9143b983b6873b) (w 0x26ec302892507c6 0xede1d5884708de 0x21546b5859f0639 0x127442986371a7a)) (q (w 0xfb44208851076e 0x145c49286c707d2 0x2024424846f1246 0xeac4238605107e) (w 0xe7409487891376 0x3962088c1110216 0x21443c4821b0252 0x181449283e307d2))) (q (q (w 0x2fdc427439d88de 0xb0425c88ff0bc6 0xa401587891082 0x1af4067803d008e) (w 0x3a7401d8aab1396 0x2d2442042c18c0a 0x2e841b3810b073a 0x26ec57e8245095a)) (q (w 0x1c2a085c3ab108e 0x24941f184a907ba 0x20f43f58e9d0076 0x211c08588450222) (w 0x11bc4dd8afd0756 0x144432143678c0a 0xd9c3c4837d04a2 0x211416084cf0952)))))) (q (q (q (q (q (w 0x2bf449189250216 0x11bc3f58111107a 0x181441f88091092 0x26ec12283ab108e) (w 0x3bc12c823e8217 0x11d454941118592 0x9464d98528848b 0x230a043c085010d)) (q (w 0x340c65042c19a6a 0xa2c18d436782c2 0x14e437085b4873b 0xf1623d8b0e876f) (w 0x182a1f6c9830739 0x2c940f643f58ae6 0x10562a485470096 0x14ca254c4f118c1))) (q (q (w 0x151c36044e787c6 0xc4c60a44f98a96 0xd442668a8b1246 0x23342d382c5098a) (w 0x28942f384130a6e 0x152c2a387790e9e 0x23544dc85151176 0x5040a28147197a)) (q (w 0x15a21a8c22b1a02 0x151c1a888c902d6 0x26ba1a8c63b0a92 0x1eec04280a108b2) (w 0x2a2c141829904f6 0x1c140a281470282 0xa022b4cd010ef2 0x12243dd80a114da)))) (q (q (q (w 0x51c2b4846f1b8e 0x145445d81450282 0x11ac6e3448991aa 0xab4545809d08de) (w 0x122419f8acf0506 0x14540a28141028e 0x18ec1a88d0111aa 0x51c0a281411372)) (q (w 0x2c3c2fc8948855b 0x2d440c982e5040a 0x3a54705831b175a 0x241436384850c16) (w 0x20543bc85171516 0x235428a88bb1a02 0x152c2a38e97119a 0x51c25589b9197a))) (q (q (w 0xd460a282ad0282 0x62c1be83cd1115 0x23342d381cf09f2 0x214235833f1252) (w 0x1bb42378dc704e2 0x18cc54581530caa 0xd2c56c8cf10ef2 0x151c46a84ab06a2)) (q (w 0x1454680854b0a92 0x5044dc82ad1096 0x62e31d8147028a 0x86c3cc812716a1) (w 0x145445d8d01040a 0xf8c74a8e66824f 0x34042a481270bba 0x145445d818b115a))))) (q (q (q (q (w 0x51c0a281411372 0x18ec25541278a96 0x51c0a08263024e 0x315c44e4127828a) (w 0x18ec46a87db02ca 0x2dea156cd010506 0x235465e8a8b113e 0x145445d8d010c76)) (q (w 0x51c0a081451372 0x25d46788537055a 0x3a5c46681271096 0x26e42a585490a8e) (w 0x22b40a381450282 0x105461041278316 0x2924305888b161e 0x121417282e1120a))) (q (q (w 0x30543bc86a31b8e 0x50440a868b1516 0x134c6808145028e 0x232446a85151176) (w 0x2702156cd010696 0x182c3b48e950752 0x11fc17282e1120a 0x2a2c60a80ab0ef2)) (q (w 0x18ec46a8cbd055a 0x22b42698877102a 0x26e428a88bb0316 0x49c0a381450282) (w 0x1c6c23e41279a02 0x30544a1809d0626 0xa643dd842909a6 0xcec31d88d50956)))) (q (q (q (w 0x22b40a281470282 0x49c68085151176 0x5140a089b90316 0x308c4254127828e) (w 0x133460787090456 0x1eec28288ad182a 0x340428b86c7165a 0x62e28a88bb05ae)) (q (w 0x8dc54b8df91095 0x14dc5bd85e70826 0x62c0c985a7119a 0x1414266874f115a) (w 0x151c65e8c150ef2 0x22ec680854b0672 0x49c43182d70a2a 0x51c0a281411372))) (q (q (w 0x13220c5c63b11aa 0x2dec5fb88ad0826 0x305429b8505099a 0x67462a80bb197a) (w 0x62c1a58ca3119a 0x22ec680854b0a8e 0x49c43182d70a2a 0x51c0a281411372)) (q (w 0x2322093c63b11aa 0x151c2a4812715b2 0x28c61b41278c6e 0x5160518a3c8283) (w 0x51e05082a504b5 0x3b72093c12711a1 0x115a0c5c09d00ba 0x214680818b1426))))))))) (q (q (q (q (q (q (q (q (w 0x149a0c5c7f30826 0x117c41d425b888a 0x4720c5c18b055b 0x1c32076c10701da) (w 0x31f219cc8fd019e 0x1c1422b8c5b0802 0x37e41a586810ef2 0x3407584371476)) (q (w 0x214680805d00ae 0x274156818b0826 0x14f20c5c2ad0856 0xab6006856d1476) (w 0x3a1c090800d12c5 0x217a0c5c18b013a 0x14ca19cc8a90672 0x62a19dc401025a))) (q (q (w 0x35445a8418b802a 0x34042008ef9007e 0x1d0c337834a86a3 0xf366808257141e) (w 0xd440a48c190369 0x57c08183cd1552 0x2e45ea82ab023a 0x11044a186590a62)) (q (w 0x10044cd83ff097e 0xf8474f899318da 0x2940428d0101d6 0x5451d80070026) (w 0x6d6093818b001a 0x6d407583ff1001 0x18ec20841b58c7a 0x3474f80eb036a)))) (q (q (q (w 0xaae2138333002a 0x37421a8cc850b0d 0xd4430c8829054e 0x1a940e54351824e) (w 0x380c6b441cb9666 0xa0c05682a71b06 0x383c64740ad8c32 0x41c094811b11c6)) (q (w 0x161c4c682a90172 0xd2c0e580ad0ade 0x1964368872b06a2 0x18d44a1868b0ef2) (w 0xccc22082ab0806 0x214680842714a2 0x6d451d80070026 0xf8425d84bf01d6))) (q (q (w 0x3474f80a5094a 0x296093818b002a 0x2d82056cd3911d9 0x2e61a585170d8e) (w 0x2b9a08dc63713e9 0x2dea0e5c0eb0bb6 0x115c29b80ad0c3e 0x1c543838739066a)) (q (w 0x2e428b8e8f1556 0x27d408d81cb0696 0x104c0428d01084e 0xdf407583e3086e) (w 0x62c006801507c2 0x2e60da895d014a 0x22fc23b825108ad 0x257405c811b91ca))))) (q (q (q (q (w 0x28ec21b8413010a 0xf8c0da800d002a 0x384a05cc0a501d6 0x1d1a0e5c4371b92) (w 0x64c2f582371666 0x46c19a8d250a6e 0x1d3c22b89b10396 0x250c3bc87150e0e)) (q (w 0x29405c84030a2e 0x10dc20980851a02 0x3ac1f181b51476 0x541f084bf06fa) (w 0x4c156818b001a 0x10f45ea40a5802a 0x355429340b9866e 0xdf412d411b8f2a))) (q (q (w 0x5407583e107c6 0x2942154015801a 0x6d62698014814b 0x72e19c80c50a15) (w 0x1e9c3f68289133d 0x13540e587eb100a 0x160c06d813117aa 0xdf40868413010a)) (q (w 0x31ac00a41318c6e 0x27720e5c7f70fea 0x1e4c62f803f0416 0xa244ee4251908a) (w 0x1e8c12dc03f0416 0x1eda144c7c510aa 0x6d4423879504b6 0xd2c0e582510512)))) (q (q (q (w 0xf8c4fa86370262 0x434006868307c2 0x62c20980851a02 0x2cc421e8441066e) (w 0x27c052845f08c6 0x27c052410d814a 0x207c46b89e28263 0x248426887c51102)) (q (w 0x2bd42888027124a 0x21468080150d02 0x72c45983e31182 0x4345ee84030826) (w 0x4c400683e106fa 0x249200ac0a508c6 0x18d44608d0111f6 0x2f741f18403002a))) (q (q (w 0x5608680a50262 0x5600a81311d0d 0x118c00a800d1475 0x118c5634015814a) (w 0x454081410d814a 0xd2c3cf88c1044a 0x4564a18659010a 0x9c12480771745)) (q (w 0x2bd45bd85eb153e 0x18144278c490d02 0x1de43a78809107e 0x1672098caab0e72) (w 0x2aac39c88e31482 0x19bc1028c42836b 0x1ef2124c7bf0397 0x278412485370396)))))) (q (q (q (q (q (w 0x14f44f3809f036a 0x3408a81311a02 0xdf420980851a02 0x14f4086801313ce) (w 0x456052818b002a 0x109408a8a3501d5 0x24ca075c127014a 0x109423180eb1272)) (q (w 0x1fb2075c127014a 0x167411b81931666 0x277c3a787390bd6 0x1ffc3fe87791556) (w 0x4c4f380eb0fd6 0x14f4086837d097e 0x2940c584131a02 0x3424840eb802a))) (q (q (w 0x5405280eb08c6 0x3ae31b8804802b 0x1244086cdb907bd 0x540528463001a) (w 0x49c0864115824e 0x8144e98ebc821b 0x14c433780ed0172 0x80c0d580370c72)) (q (w 0x11041fc8a790802 0x36c093893d1336 0x3a7c1f08a3b127a 0x484704403787be) (w 0x1b1c2008d011df2 0xdc1a5863d0a2e 0x45400683df013e 0x118c0c58d010026)))) (q (q (q (w 0x24da009c015014a 0x5609384610926 0x182c30785ef0159 0x296093833c806f) (w 0x13ca05cc1271215 0x49c53f40ed824e 0x4c60938a74822b 0x24c20c5c1271541)) (q (w 0x49c24f41ab824e 0x5260938148836b 0x23ba0e5c12716dd 0x49c5af4249824e) (w 0x96e09384a484a3 0x1402144c1271651 0x49c29542a9824e 0xab6093836a8557))) (q (q (w 0x2f7a19cc1271359 0x49c419433d824e 0xdae093876086a3 0x264a1e6c127080d) (w 0x49c6604407824e 0x10560938cce8823 0x1ca2214c12719a9 0x49c5ae442b824e)) (q (w 0x11160938cfa887b 0x379222fc1271721 0x49c1dc4461824e 0xe3e093838e8773) (w 0x32e223ec12714f5 0x49c5da4489824e 0x12960938e3c893f 0x389a204c1270811))))) (q (q (q (q (w 0x49c6c344ab824e 0x134609389388993 0x3a1226ac1270b7d 0x49c53444f3824e) (w 0x14060938c9089f3 0x1aa1bcc12706f1 0x49c0e6406b824e 0x142e0938ef0839b)) (q (w 0x23da093c1270929 0x1f7c1e844958cfe 0x1456059895c87a3 0x50c14f84291a05) (w 0x14ae1348b508853 0x14c657580131b75 0x176c4fb45478396 0xe722a4c05513e2))) (q (q (w 0x2e14230454b85ae 0x161e7328e808ad3 0x16d619383251ab1 0x161e19283230b0d) (w 0xe4c29883570ad1 0x16ee2c3886e8ad3 0xbfc43f87d51101 0xc9c194863b0c6e)) (q (w 0xc9c19487d485ff 0xbfe17f887c8b7f 0x15422e8c0550511 0xfcc09845db8c6a) (w 0xc9c1948cec87e7 0x364a30ec22b0bf3 0x28c43842d585aa 0xc9e193832303ae)))) (q (q (q (w 0x21417f883f1a02 0x8ac395894e8c3f 0x21e430f85f90ef2 0x20fc68083290646) (w 0x373c2da432985fe 0x21f22dac7ef1a02 0xfc639878d0806 0x21f22fcc7ef0076)) (q (w 0x117c27a834f08c2 0x4043e880bb098e 0x2f4432c85f91986 0x21d43f781171a02) (w 0x16d443983930652 0x62c262446190ae 0x11842dd418b8722 0x161a230c7ef1a02))) (q (q (w 0x265227ac7ef1a02 0xdd2124c5310492 0x2dcc0b584a30ad2 0x13d4437805d00ae) (w 0x118419482ff107e 0xca4398853089eb 0xc8c0258cd68b0f 0x21cc3f78d01064a)) (q (w 0x15c41f432389ea 0xc8c437858705fe 0xc8e30f846109ea 0xca417f8453107d) (w 0x1fbc2dd83230a7a 0xa0c49a43239a02 0x11bc2b780a30c1e 0xc960b3853114d6))))))) (q (q (q (q (q (q (w 0x24ec18f8a470205 0x18744d544618da2 0xca419188251a02 0xc9a191c2ff107e) (w 0x20fc6808323010a 0xe3c4ca42ff85fe 0x220468085be8647 0xbfc31e863910fe)) (q (w 0x11c066810085ff 0xca617f8e24864f 0xe3e55181d10445 0xbe40c380d507f5) (w 0x77c1c7813f027a 0x18fc31c812b006a 0x2c8472d8aa2827b 0x77c095863f027a))) (q (q (w 0x522095c035066e 0xa740a4413d9d52 0xa764808100830f 0x9fc18e82751561) (w 0x23cc14186c704f2 0xec1028101053a 0x59c0d7893d03f6 0x9e66f882c684eb)) (q (w 0x183c30685f3161d 0xcde278853285f3 0x2c641c983bb173d 0x81c1048650871f) (w 0x117c1c880a48777 0x2bcc0b5836d084a 0x3834262436d96e6 0x35c26344f5884a)))) (q (q (q (w 0x10ae25d842a81af 0x7fc6188bbb0291 0x100c5ee41ff835e 0x161e2e484568977) (w 0x16d62698abf12fd 0xcfc1ab8723086d 0x71410487448b77 0x23a42a588688b7f)) (q (w 0x2bea2a5c8eb10a2 0x15f2180c3011d86 0x7b4099852b1092 0x195c34588310096) (w 0x190a2fcc2ff0c66 0x345a30ec2ff0092 0x187e17f873b005a 0x64c15882c710d1))) (q (q (w 0x91c5d8861d03de 0x9b455e822b00e6 0x383c4748ec304e2 0x2244467881b10a2) (w 0x18cc32b87790caa 0x402158c301059e 0x345c68e81ef005a 0x91c5d88bb91002)) (q (w 0x19641a6827100e6 0xc0455e86550cae 0x383c3bc86331286 0x214440d88cf03be) (w 0xd3617f8ec311d2 0x10ec05c84d11059 0x36c43e08dbb06ae 0x2140458437154a))))) (q (q (q (q (w 0x196442886810f52 0x91c32546839286 0x114138826d1a2e 0x2974104868303ca) (w 0xc0455e8655040e 0x214440d88cf0ef2 0xbfc1a68ec311d2 0xd3604282aa8603)) (q (w 0x3243724683886e 0x2bd40eb8475004e 0xbfc20d84050d02 0x155c1b086088d4b) (w 0x5945e645578ae2 0x4f6214813c8ae3 0x12e40138b470da9 0x11cc5498cd70966))) (q (q (w 0x340417f841b08f6 0x1b563838d048d83 0x4cc09c8d79102d 0x1b9668089428dc3) (w 0x2492345cd010d15 0x345c37447099a02 0x248c32c83e7064e 0x340417f8943124a)) (q (w 0x1ca617f89f88e1b 0x1c4c01d80bb03fd 0x269407f47318f52 0x2d0a3a1cd0104de) (w 0x1bbc74747479716 0xbbc3c047619c42 0x40433c862a8f03 0x23ac4008d6d1aae)))) (q (q (q (w 0xebc342462b9a02 0x206c31580e1175e 0x19ec4da86751aae 0x1f844758a9b02ea) (w 0x40447986c71d22 0x18ac0e28d011002 0x40447986c71d22 0x2302070cd011002)) (q (w 0xae457d43af8c72 0x78c661462b9a02 0x250c34e880f0cb2 0xae43f088691002) (w 0x330a33acd011ada 0x8c40dc81751af6 0x203c315869d0cb2 0x233c40d8943123a))) (q (q (w 0xae43f088691002 0xae668082ff1ada 0x3752315c7350ae9 0xf244924679806a) (w 0x370c1e4cd011c32 0x228c3e0808d0d02 0x1a7668088c1022e 0x23dc139864d077d)) (q (w 0xefe68082ff012e 0xae23c6c1171001 0x34bc52242b9980a 0xbfc3198657143e) (w 0x301407047999a02 0x1eae31e88c08f4f 0x23aa3dbc53711c5 0x1a7444847bb8c72)))))) (q (q (q (q (q (w 0x2d1c4e047bd9002 0x39c40aa83e5068a 0xf24326864f0d26 0x20c457a86810196) (w 0xbfc68089430dde 0x31044c782d48f7f 0x145e68085168fa3 0x34044a186ef07a1)) (q (w 0x1f7e68089228fab 0x140a3f7cd011c69 0xf8c3ea45038826 0x205623787228fab) (w 0x21a472f82370e85 0xc9c01e83ee9043 0x1ba436c8d170dea 0xf617f8d01099e))) (q (q (w 0x7aa0f6cd0103d9 0x34040f741eb9a02 0xc7e680831e83df 0xc6218ecd010639) (w 0x340407f43199a02 0x40e680810281ff 0x412080cd010201 0x340413741059a02)) (q (w 0x9c6680827084df 0x9b218dcd010635 0x3404139426d9a02 0x133e680868084e7) (w 0x25ba340cd0113ad 0x340454e46d985fe 0x20966808a9a8deb 0x1c82414cd011515)))) (q (q (q (w 0x340454c47219a02 0x1b4e68086d2905b 0x136a419cd01123d 0x34043bc44db9a02) (w 0x18ce68086328ef3 0x192241ccd0112a5 0xbfc001464985fe 0x193617f864c8007)) (q (w 0x257a327c2ff0c9d 0x13a241fcd0105fe 0xbfc19744e985fe 0x1b7617f86dc865f) (w 0x1b7a425c2ff136d 0xbfc34446df85fe 0x190e17f86428d13 0x2bd2323c2ff0c8d))) (q (q (w 0x340457648579a02 0x21be6808a0490c7 0xd2a3becd010ef9 0xbfc5d9434b9a02) (w 0x21ce6808bae90e3 0x20aa43acd011759 0xbfc5cd482b9a02 0x21e617f8c1090ef)) (q (w 0x1da20a7c2ff029d 0x3404494476985fe 0x21fe6808b7a90fb 0x2bda440cd011381) (w 0xbfc55a488b9a02 0x227e17f8cf8913b 0x22b668082ff19e9 0x305245dcd0116e1))))) (q (q (q (q (w 0xbfc5c648c99a02 0x234617f8d1c919b 0x180a46ac2ff1a2d 0x3404692460385fe) (w 0x23ee6808a4491df 0x137a282cd010a09 0xbfc06944df85fe 0x240617f8b0c81a7)) (q (w 0x3592485cd011a75 0x340405f490d9a02 0xbfc6a140bf85fe 0x24866808a0a923f) (w 0x382a491cd011571 0x340454649259a02 0x15f617f857c9253 0x38723ebcd010fad))) (q (q (w 0xbfc24049319a02 0x24ce6808b508903 0xc3a2c8c2ff0b21 0xbfc11a430f85fe) (w 0x340405542359a02 0x24de6808d3c8157 0x39d20bbcd0102ed 0x340473b49399a02)) (q (w 0xbfc246494385fe 0x253e6808e7c891b 0x39c21c3cd01070d 0x34045fb495385fe) (w 0x25be68089c692bf 0x39ca4c1cd011c9d 0x3404745498d9a02 0x264e6808e18931f)))) (q (q (q (w 0x3a6a026c2ff0099 0x34044a6499b9a02 0x26966808c94929b 0x261a346cd010d19) (w 0x340447c49879a02 0x26ae6808e9091f3 0x2bea4d6cd011c51 0xbfc06f49af9a02)) (q (w 0xa3e680828e81bf 0x3b424d9cd011d39 0x340476949b785fe 0x27066808d1e9377) (w 0x17e68082ff00bd 0x39324e1cd011d75 0x340416c49c79a02 0xbfc680850c85b3))) (q (q (w 0x126617f84988a1b 0x112617f8d010891 0x48a4ebc2ff1745 0x34042a641239a02) (w 0x3404221454d85fe 0xc1668083048887 0x144217ec2ff05f9 0x34043d745119a02)) (q (w 0x1c6668087188f5f 0x8ca35ccd010d71 0x167a119c2ff1a02 0x1cea2cfc2ff1a02) (w 0x340420c473b9a02 0x3404133441985fe 0x277617f8d6a84cf 0x163a374c2ff0dd1)))))))) (q (q (q (q (q (q (w 0x34042ff458f85fe 0x1f6e68087da8bff 0x19124f1cd011dd5 0x340420e46459a02) (w 0x8b617f822c883b 0x245a2cacd010b29 0x34041f649179a02 0x241e680890687db)) (q (w 0x70a1cecd010739 0x34040eb41c385fe 0x251e680894683af 0x399a202cd010809) (w 0x34043a449eb9a02 0x252668089488e93 0x10324f6cd01143d 0x34044ea440d9a02))) (q (q (w 0xbfc68083b493ab 0xed668089a085ff 0x1182295cd010a55 0x340419344619a02) (w 0x19b6680866c864f 0x9d214ecd010539 0x34043b342759a02 0x152e680854a8ecf)) (q (w 0x187a2fccd010bf1 0x3404158461f9a02 0xc0668083008563 0x842352cd010d49) (w 0x4024d0c5b302ea 0x240c4d749ef878e 0x74e0a181d29207 0xd2a0a1c1430f01)))) (q (q (q (w 0x6346524781986e 0x7aa4f8cc79027e 0x40415ac31d056a 0x1a2c32c86d10d46) (w 0x82c22349f39d1e 0x2572223c34b0f0a 0x23e43fb49f58c7e 0x81475e49f78f2a)) (q (w 0x25c4d1871293f3 0x219c76288e49347 0x20124fdc8e7109e 0x28163fb87c7131a) (w 0x972505c23904e5 0x11c42744a0d8e9a 0x22044898b4708ea 0x145c38a86330dda))) (q (q (w 0x13a6649852888eb 0x94c489c1c1161d 0x24843bd893307ce 0x94e08b89e31066) (w 0x21e2509c6ef0dc9 0xe046588597037e 0x323c39686328b2f 0x20dc5098512943f)) (q (w 0x284e45383e900b2 0x28a61af83a70b91 0xa2c30685e104dd 0x28ce04e8b688bc3) (w 0x24cc17282970c95 0x145c36388751d7a 0x29060278bcc946b 0x7542c583310729))))) (q (q (q (q (w 0x18fc56983730c7a 0x6bc0fd853b0ad6 0x340088165179e 0x7560068c3700aa) (w 0x5222c5c00d186d 0x5ec2e984f304f2 0x9d4400427982ca 0x1544165853b0176)) (q (w 0x12ac31c81d1023a 0x9e412b8c290292 0x7ec027800d03aa 0x7c40b2858b035e) (w 0x32940c28148801b 0x30fc4a041d58402 0x3449e8c2f03aa 0xa5424c41d582ca))) (q (q (w 0x1f1446b881f01fe 0x11e458f82d3100a 0x1b1c49d8ebd1266 0x80410285170d16) (w 0x24f40ea809d010a 0x303a13ac165001a 0x1eb43e28967105e 0x9e628b86c7021e)) (q (w 0x1b1c13c8ed70f65 0x64c13a863d0a2e 0x27410082050406 0x594006893d03aa) (w 0x28c144400d8c72 0x9d6602867483ab 0xb4432588d51001 0x9e640d88cf10d2)))) (q (q (q (w 0x11e615d802d0579 0xb4c396874f0c0d 0x18cc3bc89330a6e 0x238c55e8b1f1d7a) (w 0x1a0a2c5c81b119e 0x21a411b88211566 0xa455646759cbe 0x247455b89b305a6)) (q (w 0x1ece1428287046e 0x1adc0d0894f0469 0x1a2c55b89b30d8e 0x233c46e858b1a5a) (w 0x14920d0c8e31036 0x1c0438d845716ae 0x192a380c6c70d9e 0x45c3f6482f8c86))) (q (q (w 0x291608b88049283 0x11a2523c4cd0fdd 0x8cc4a44a49810a 0x1a2437983f08467) (w 0x1a2628e87ee87e3 0xb9e173854d1d79 0x1b922a6c5af1291 0x1a2a379c3451dea)) (q (w 0x12b42854a4d8d6e 0x390442844ad8a62 0x26764ce831e949f 0xe722c2c5851269) (w 0x1ba24b6c9c912da 0x1c6c193850911aa 0x134c40f88d70cb2 0x299e587860a94a3)))))) (q (q (q (q (q (w 0x1dec75e867701bd 0x37e5e887df1102 0x240c08046778186 0x1964295890b04d2) (w 0xe8444049038dca 0x1b9437783e5079e 0xa44123831a9217 0x36ac4594a698476)) (q (w 0x40401e850e94d7 0x191c04d403d90ae 0x143e26980aa8137 0x2354386847f1095) (w 0x29b63728659064e 0x19641f283e70079 0x84201ec6e50e1e 0x259416882d302de))) (q (q (w 0xd2a538c39d157a 0xd742b64a758e76 0x15f43454a7782d6 0x27c00d825e94f3) (w 0xa3e2f7828e84bf 0x192a526ca4d12ad 0x66c2f386430a8a 0x29ee09a8237032a)) (q (w 0xa3e435828f10d9 0x1a12371c6470dc5 0x37f423341bf837e 0x5429840838106) (w 0x27c61640158556 0xd4c0524a7d8936 0x217c6db868a94ff 0x37dc1284a85917e)))) (q (q (q (w 0x932545ce871c06 0x11f408c8355013e 0x27a2545ca8b09e2 0x396c1a580810256) (w 0x18fc032806d009e 0x4840988035091e 0x2a2c29984970232 0x98427f49e9820e)) (q (w 0x2adc1474261806a 0x3540038b670c0a 0x80c0c982610176 0x2a8c0e982230292) (w 0x27a400e8009000a 0x4c408c8121006a 0x11bc24b8cd9091e 0x18e431f863d0a66))) (q (q (w 0x2612147ca8b020e 0x2d9c2b584bf17b6 0x44007803b1646 0x1a2c351809f0696) (w 0x194102804f01aa 0x380c05c803500da 0x2574743801b020e 0x173c38b400f851e)) (q (w 0x2c8c25f83c1001e 0x194036849d1516 0x41c70180b9006a 0xa3c4ae8e870036) (w 0x52410f817e801f 0x226c078807d03a2 0x2e401a806d001e 0x6c7018a8b020e))))) (q (q (q (w 0x3e1478e8712ba 0x2940a483551411 0x192078c0350066 0x1fc078821f8a5a) (w 0x3c12f80b1016e 0x380c4ae809f0036 0x3e083828f1d0e 0xa3e083801b043d)) (q (w 0x25742998df7093d 0x87a147c107051e 0x484299849f003e 0x7e083828f1d0e) (w 0x3a1c29984fd0c45 0x29f210fc00f020e 0x39e299849f01ce 0x2dc058807f01e1))) (w 0x39c4ae801b04be 0x41c00f821f013e 0x3f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10256632915856673923083),(1,220454363217930),(6,129207717257391),(7,120410953351201),(9,14161666199),(10,1040449725315358862),(15,972895730971942945),(16,123159195344929),(17,8560262142083846447257),(27,931007081019835672894481694776),(30,16617317566372573435948397728767402010),(33,113259361722383),(38,23575750736072334194630666),(43,117661637238967),(46,16711803063),(47,3689560502618242146321),(48,7859263322892843270280),(49,118211594543287),(51,37782289436121743336136726),(52,111834272426527461632000030),(53,1013423726350508177),(55,131953946189999),(65,65289927079803383096459400),(67,130872971697813208642543630),(68,9297807599668830658575),(71,117659959230487),(77,25993897523210070901538826),(82,14228750536),(84,68726725247035),(85,68727597793372),(86,9298276029016866521177),(89,842269347316768798),(92,119311441690777),(95,1012721393541430119660534341646),(98,981886983817388059),(105,27202970916779489044348938),(107,990912328102264988),(108,131956427989023),(111,2028481148540296019733353320390682),(112,623994321104870119437204930574),(114,1121524412870746278),(116,16107307041),(117,16174252062),(118,139103053766856),(122,66498631664601462463430801),(127,1288047087694594070),(128,1288047087694594062),(129,1288047087694561294),(130,1288046537603203086),(133,14564114486),(134,68010157995617108115374222),(136,66497856896849516015362202),(138,118211191816345),(140,10470228001),(141,871585958248666644077842006032),(142,10470162465),(144,10201727009),(145,436897547668365329),(146,55315034689386229911437448),(147,1013431426891849943),(149,37389000043940650892118541474141970479),(151,203424282624101),(152,123709622509772),(157,14905419600110310195234),(158,136901748514988),(160,118209983733935),(161,1058448728984494237),(162,119861197529271),(163,1121523864993980569),(164,12081004712),(167,255045873156951779398740230154),(170,1324114368627277863),(171,1324114369164148775),(173,96768768680078),(174,1121523314097250473),(175,1277980),(177,127008761233577),(185,891425031574011810672575840326),(187,960738189015586722443776229393),(189,1085470326815842477),(191,16107962401),(192,1008854700411584542),(193,9150666051479267893455),(195,833266547921584281),(196,1117024664487059631),(197,581898317464849825275187888282),(199,614090803631881119930512515220),(200,119856431841313),(208,39881586526874653988628097601168990234),(209,10994520702001000833034),(210,10994736874783114616842),(211,10994736881380184383498),(213,9150666051479267770566),(217,85767141728284),(218,123709622419609),(223,32947139636544433304174626),(225,63140865400595676616466453327700787228),(228,11437526309087281037343),(229,136903762043084),(230,3793263735438554786575352534868118),(231,1058470170803470504),(233,66498742295524109997809816),(234,118211393020046),(235,47834259308566),(236,9298240006267967348906),(237,138554573168781),(238,916151800548384049512738865168),(244,103372308243098424609235143),(245,1360113478899417102),(246,1360113478899384334),(247,1360112928808026126),(248,12349530255),(252,792729753094307879),(254,792729752825872427),(255,1058448728514576526),(264,247603725700719154157431570448),(265,9150517408498885935224),(270,8892389092256384262289),(272,1135011021960126620),(274,131951059394575),(275,128658364358839),(278,2535566149850188328264132368547871),(281,2515283741154743727621145616498722),(282,16616546745664767841152858179516882954),(285,11289668611578937106450),(290,16617317566374991582866161297560715282),(292,1040453024387555530),(293,16711352353),(294,1013428126947156118),(296,121510733349021),(297,2454424131129564483342029243564063),(298,1116995523670302840),(299,131953543487632),(301,136903761952921),(302,416),(304,557139516162480238034152538257),(307,71952335094390630085134960507564015639),(310,1396146674501828646),(311,1396146674501828630),(312,1396146674501730326),(313,1396146124410372118),(314,131953878859823),(316,594267436158345111372214493194),(324,118211392749710),(333,614054529363309102598229131288),(334,2066251526631850197006),(340,139103053611165),(341,1040449725315334286),(342,986402131404865678),(344,74962256289203565623631904),(346,792372901218956279758641651726),(348,131953878859794),(349,1414163272303001642),(350,1414163272303001626),(351,37783211921946417352228890),(352,9298276029017134923869),(362,1414162721943052317),(364,37783396411922746918273056),(365,14020088509751536082989),(366,37781108803955435071840270),(371,37782621648639761320222746),(372,2515266397298923014271456770277404),(374,1139535512979595432),(376,100063678767134),(378,76472675473257231524511897),(379,76472675437228434505547921),(380,7626485623293390492850671692644386),(382,117578587760863920963969046),(383,2028481148239097821210044690333727),(384,74962256185607570994757663),(385,37783396411922744837668895),(386,67707889642654075285930006),(387,9150427329908933083256),(388,10551947470165694996494),(389,2176963524517836308502),(390,136355616063521),(391,1022662088029581465168818470943),(396,175925887434800),(397,175925887434784),(398,175925887369248),(399,175925618933792),(400,1085496716369961130),(401,71032915311550745426919631),(402,113647550407924927855714425),(403,10551947481160811274251),(404,15089589791725851959306),(407,1805998431794724936),(410,871584749544235018415329902624),(411,8302021240248908120221),(412,1139531116342493384),(413,8302025743848468324497),(414,1139531116342476954),(417,1135000575055970365),(419,1468220762757857351),(420,1468229558850879559),(421,1425454),(422,1040449725315268631),(424,8523382168583801094294),(435,1121523313157791913),(437,977399330801049742),(438,71032915284528046003167386),(439,9187559539076192723097),(441,8597025012095827361942),(442,614090803631948683272315519126),(444,127008761372879),(445,1085494518957351078),(449,12765556771658379026443),(451,4612167953621134729247),(452,132506655146159),(453,12175328519691929477130),(455,9298240006267967594703),(459,1053962723690922138),(462,1441218405239021600),(466,15503999127),(469,15100985398),(471,16980508768),(472,12765556774403601195019),(473,1117024664487215279),(474,409870999954382877),(475,4021867645710920941612),(476,8670956116774760267930),(477,15089887040847741313058),(478,130306826453197),(479,51509958094007308731010578846201298954),(482,2454431560280994363615268649140258),(484,29319698144468330805903375),(486,123709286916241),(487,1504246261309063182),(488,55497297290311987246705503494408912910),(489,1504245711217672206),(490,7505368117057443985594019069214804),(493,968388282987135121),(502,36573585126071830688751648),(504,30226687643574785622474768),(505,8670983143871089336518),(506,13872496542763081728041),(507,70730204169238078947467406),(509,14631493775),(514,50033685356566),(515,1013431426891784399),(516,132505379938449),(518,481930244065239087),(520,842273747646120104),(522,6899906535768945041562),(524,389297983337219435691907692157065935110162),(526,856757880895007686586643243027),(529,12470404365078758055954),(532,136901748514997),(533,8154447287109207810198),(534,68010157991111856066109594),(539,1753174),(540,62478746290120708636058139310286241846),(542,8523238036351483216022),(543,9150666051479267631254),(545,15975272211790069760031),(546,842274297670369430),(547,91282533294896196626923534),(548,20771256487534396929599369425507860498),(553,127008761307319),(554,1540279456911474758),(555,1540279456911474710),(556,1540279456911376406),(557,1540278906820018198),(558,1396182408629755942),(559,986399382491603098),(560,130872677081337733121826838),(570,168796671310349376384616913939609449390108),(572,1414163272303001611),(574,123709890977992),(576,15052993577442018426905),(579,1630431714076123171),(580,1013431426757615773),(582,297135835857889432578000748568),(584,1053962173465280654),(586,6288161063098064325695458599387167),(588,53171148218447224378777976373722177561),(591,123709890822301),(592,102266863739033),(593,127558852665527),(594,136901614207129),(595,106390084357094681826557981),(596,1013430326775996573),(597,8080516178031825715357),(598,614089292400855664595276783768),(600,16106397721),(601,1558296054712647754),(602,63145347823020697107979014712485896223),(603,1558296054712582170),(604,1558295504352788506),(605,132505581248657),(612,98967926169768),(613,542278793642921171429886263318),(615,17594266599438),(616,116562259992721),(618,9335110971468507898056),(621,4612231004013300285469),(623,15052993577442286829597),(625,409860003831472150),(627,1013430876934242385),(628,871585957584250580057897762848),(629,16644841592),(630,16174481441),(633,72844680538322124993282214),(634,120410953392282),(635,1139531115805499549),(636,1085484072456011919),(639,8301958157414907936913),(640,1058466322848104590),(641,203424886579250),(642,563013731606028348),(643,7140032177226189398194071995605024),(644,12987052816778052313120),(645,1058466323519627468),(646,123314123386406114666217497),(647,563016481123344475),(648,409868250168680467),(649,12322888959833724805134),(650,1008909132612509726),(651,413),(652,106394622792095407274688544),(655,8892371075658583056529),(656,127008761258150),(657,13208413748962376736809),(658,1585320401323098144),(659,1585320401323032608),(660,1585320401054597152),(661,247724370401951767),(662,14497276047),(663,1135043459364593742),(664,127008090284239),(668,194620672491619),(669,1884387),(670,1917155),(675,1121523315238363340),(676,132506654990511),(677,96723363845208145057464352),(678,130299309383722),(680,1135036313881764015),(683,113652235457531251960594505),(691,1080990919330308294),(692,8892389116448727556303),(696,1085468127255470222),(698,1621353597059530792),(699,1621361843598065704),(700,14631493799),(702,1072086298937728802744458010638),(704,127008761372847),(705,129205167054999),(706,1040432131384664214),(707,465522895184273126349768142905644115214346),(708,1117020816129196200),(709,72544182717007447456088096),(711,2028481147634191950832189986496522),(712,8782530964222715566986650928168974),(714,1012672735531866478068896120864),(715,7342497225312352008643822783447050),(717,31738066265495212992593954),(719,2535600812172690388554471153336337),(720,130305953980587),(730,37783211994024354503131168),(731,1639378441399271468),(732,1139543212648317098),(733,8523328116583991533599),(734,1085481321462358161),(735,37480722140563735369343010),(736,1085494517682487497),(737,8670987640872774353070),(738,8855504637148823773366),(739,76171182140358783877128334),(740,247616118444883924500303011850),(741,1135037413930401964),(742,1135039063399170220),(744,118211392954518),(745,1085468127255675049),(749,1121525514999652527),(752,113650464570084781338320918),(764,6714970653592272502815),(765,112443752373287389384572978),(766,1058472918575866001),(767,2176968032515577339926),(769,1751932692922097691),(770,12214255649),(771,503677388511116228506872133475945861709858),(776,7969745628951496261777),(777,1085491219751690447),(778,1040432131049119801),(782,14351922699557398528015),(783,7890052946971171092316472484290583),(789,1837526379173314600),(792,16174022686),(793,424),(801,213857293451274),(802,6775032974612055878588697816588305),(803,216056316706826),(804,218255339962378),(805,14315123789751604543522),(806,222653386473482),(807,224852409729034),(808,15089887040847405711394),(809,37783396411922746716946464),(810,3449143),(811,3481903),(812,3514655),(813,3547451),(814,571983612963129055019895357466),(816,128657693171867),(817,3481873),(818,130872714015360478022664247),(819,463901001343385614),(821,3318039),(822,2213861508018545573910),(823,113811266068646),(825,3318043),(826,39881525649970345625401337896323252255),(827,2028481148541439834960613202976797),(828,61964384938171274156474513),(831,1117015865104793657),(832,68722698223645),(833,1040445322906222615),(834,32947139636544433371283490),(835,14794739135668052885538),(836,3579078226799849906202),(837,432),(838,7785300018),(839,3186983),(842,3186987),(845,3350827),(846,8855446079355061133343),(847,247723820377620494),(848,65288783476248604570755222),(849,3547439),(850,2069045967446364228017054028128278),(851,3186995),(854,3350835),(855,3383607),(857,1121523315976298665),(859,3547447),(860,2176927492972508094490),(861,1396148323769171990),(862,3416379),(864,471006293541822031227059696517468152676370),(865,14020088509750865256508),(866,136355885244595),(872,3547457),(873,30790016974870),(874,15827770336038032629782),(875,503638508511075218679651362702857299361826),(876,32342455257719094366240786),(877,3187015),(878,1824012830304206920),(879,1837523629186318408),(880,1612415116274950179),(881,179772432990218),(882,428),(884,14315123814493904920648),(885,777520038636113978410867761199),(886,3481935),(887,3514703),(889,463918595677175822),(890,4464634531777025081376),(891,3285329),(892,3187027),(894,3318099),(896,794823699591872109683300106262),(897,4219253764885110406635521900691482),(898,3449175),(899,3514711),(900,53332220182560),(901,7600878292668978028559),(902,16617317566374689056132723329823137815),(903,3514715),(904,1630361895557636173),(905,10551929453568162258970),(908,4612100399624912068634),(909,3514721),(910,777502516148493539412450148399),(912,3579064710499651502097),(913,396364600662482975),(916,2028456387322359838346022978994186),(917,3449191),(918,3481959),(920,708172733763010338040922243103),(923,927827290380279867),(924,3416427),(925,355810211233259546),(926,3481963),(928,9150512881256066441231),(929,16926990841650492131721238),(930,37480722140563735033741346),(931,1040449724912812182),(932,10551893420373029634070),(933,9335106446426121814170),(934,3416435),(935,3449203),(936,3039585),(937,1013393482733314071),(939,487304289940056460222226387314046782455842),(941,100617260548239),(943,3088737),(944,360331405596942367),(945,36574286156395326617550880),(947,792356586808438597562869219360),(948,299613227610234533879222730786),(950,203423812059234),(951,30789479956497),(953,120410483581133),(954,3383667),(955,68722698215453),(956,420),(957,53330340937759),(958,463920795304517711),(959,1139531116342100001),(960,102266863534126),(966,16106922017),(968,1053962723690922011),(972,17780452830676257372643791779796344850),(979,623994322211899951541754527758),(980,10551929453568162258958),(981,16712073312),(983,623987673857896909578877263898),(985,17614299410433421391972911759120130074),(987,131957099651171),(988,9298240005717673828431),(989,16107970684),(990,1080987070234214552),(991,1115169303941853391809273635642691675551350802),(996,57494912166266088324436131545224568858),(997,32947139636544433706827810),(1000,3578934090167539179542),(1002,4239271222677328702707396220436494),(1003,86446239720617418101612566),(1005,563016480452206679),(1006,11585118278274758623263),(1007,53332488683552),(1012,1121523315976560841),(1015,50583642497050),(1021,6368939089060312379136007819632686),(1027,1540281106246066198),(1031,32989308600346),(1034,977328952593276959),(1040,594277112176592556479404564502),(1041,1139531114798792861),(1042,1441220603993653277),(1043,1540281106246066246),(1044,68727597629496),(1045,4612231002364838346784),(1046,563003285842886688),(1047,30225064149929771279728650),(1048,355810211233259542),(1049,66528238829624),(1050,16980033590),(1051,1134986279256711183),(1052,481935743771099215),(1053,118761685901495),(1055,1012721393541430119660534218762),(1057,127007553347729),(1061,1747451636638908488),(1067,17594266632214),(1069,9150593984536695742522),(1073,10551893412126692425745),(1079,4612208486565724749856),(1080,1824007879146070043),(1081,14020966716625668972576),(1082,1441220608355901472),(1083,1842004685469507611),(1084,2140029502325308669962),(1085,41875712444610676883419977960978317344),(1086,58830784872486),(1087,7785431122),(1088,53332488618016),(1093,747805852612901954708832616486),(1100,1116976276981882910),(1102,4021867635813772754988),(1103,14942425704640249831496),(1110,50180385232885341968731617219062284306),(1117,67706708771828323725033504),(1124,68727597662268),(1126,15053106169082507141192),(1128,14942074387581001416719),(1130,14351814606019314769930),(1132,85216111026218),(1143,58830784905258),(1144,1058466322848489614),(1145,3383583),(1146,2629919),(1147,11437373169657520209951),(1148,2213820975621899239441),(1149,26391433527334),(1150,10551947470165694996502),(1151,1058459725644046478),(1152,7707625169460216035147098670899272),(1153,56523849355593576647745559),(1154,3449209),(1155,4464634540573118095392),(1156,8264979067335235330075),(1157,436892599731879950),(1158,436899196801646618),(1159,57128644878783260614418486),(1160,36574286124865180886564896),(1161,31738066224967764349952034),(1162,8486484160886587252763),(1163,1116992773346951200),(1164,123159127375905),(1165,3088695),(1166,32989308665882),(1167,1825612476385536330874805383479311),(1168,66527433523256),(1169,563003285641101341),(1170,1441248099434954784),(1171,3383611),(1172,50583642456090),(1173,127008761307311),(1174,1058466873409683663),(1175,100615380738099),(1176,10551893412126692392977),(1177,3758489632),(1178,1040432681274695830),(1179,1441218403963764753),(1180,463919145969901590),(1181,3547423),(1182,1058448728514674830),(1183,11142297321521979711530),(1184,102261091418145),(1185,247611886318976968973818789919),(1186,113808983597131),(1187,32439351566358),(1188,59380809392170),(1189,8634004010904221769771),(1190,55617339480852335115362330),(1191,792375319070627035314632597536),(1192,9150593986729276547159),(1193,15052993577442018517068),(1194,104579868404599722252656671),(1195,1396148323836420134),(1196,11142315338119512449038),(1197,37782510797050629058805791),(1198,15033565217),(1199,58830449360938),(1200,127558852591791),(1201,1013423728900579470),(1202,1396182408629731366),(1203,1441220604195176496),(1204,2176931990524217401358),(1205,113812741693455),(1206,4464382314254637989914),(1207,486447589735653418),(1208,2213825487468333629454),(1209,8892339564757392293904),(1210,1044962122311065775),(1211,132506184548448),(1212,2213825479221526577166),(1213,37783211944481459865616416),(1214,118211393175694),(1215,12987070831177367224352),(1216,1630427866859126826),(1217,11806974655902626807840),(1219,37783211944481457986469920),(1220,1058470171944599757),(1221,3383643),(1222,563003285104230429),(1223,66194370657973198062354454),(1224,72538648572195291275821096),(1225,48384350666774),(1226,1040449725382910154),(1227,1139531116141191322),(1228,1693419988130242616),(1229,86447494099214436525146126),(1230,4464634531776756580384),(1231,4611951761595419590678),(1232,20771398481735502201922978649685114896),(1233,26297162157928485549760538),(1234,76169927396920719559032864),(1235,463901001410535438),(1236,120906233110589793607516210),(1237,11807051246232075108384),(1238,29319698112917294823981070),(1239,4026990624),(1240,9150593984536427307062),(1241,409860003831472142),(1242,3416445),(1243,1010265462141132823407404638240),(1244,1135006073687965820),(1245,7870515857365382719099762496520224),(1246,1058470170803519662),(1247,1008872843763195991),(1248,7870322672225898957079418149060642),(1249,436899746691670033),(1250,15089999657227509891106),(1251,10551749296938616569873),(1252,1414163272303042586),(1253,3416411),(1254,1135044010932404326),(1255,1040432130981970062),(1256,1035947767908458579),(1257,138550948626493),(1258,767611684168065468537604784168),(1259,17531416866987304116437002),(1260,120410617364555),(1261,1040432681274720431),(1262,309515236545922659105659748386),(1263,128649773473822),(1264,1053968771675086944),(1265,544988887064903712),(1266,1441253593973219360),(1267,1040455773166624934),(1269,563003285842821152),(1270,11142315338119445266446),(1271,86441184830811531334901786),(1272,614090803631849587038083137686),(1273,2176931999320511864846),(1274,16174415905),(1275,67705158993091014865190938),(1276,11878760480),(1277,792357796619918102712984354848),(1278,120410080493651),(1279,1058470171944542378),(1280,1053962723422486682),(1281,1711436585998450748),(1282,9298167905233420943390),(1283,3039543),(1285,1396146123604934675),(1286,371),(1287,102816753819802),(1288,14564376787),(1289,76170222400688170847559697),(1290,16926990841650492131688462),(1291,1085496717511073962),(1292,1693419986251063352),(1293,13208332681418425950255),(1294,138555109056542),(1295,58830852251686),(1296,1117021357562339383),(1297,828762947891413043),(1298,1666400589724663858),(1299,203423811911730),(1300,247616118444906441948684050442),(1301,1396148323836420118),(1302,136349642858551),(1303,4611951757196500664346),(1304,9150639005139001606187),(1305,127006076756121),(1306,117270416733627991049125920),(1307,1139539913039519898),(1308,1837534625711849512),(1309,1058466322848465038),(1310,119861197529238),(1311,1666447868389318759),(1312,132502896558225),(1313,11031603344631304355874),(1314,138546787393569),(1315,121502142488602),(1316,972895731106496535),(1317,3652689537967054798858),(1318,32439351566374),(1319,131953879072819),(1320,583966414772609378673503750622413647503383),(1321,132505044328590),(1322,481918149437308975),(1323,136351656902713),(1324,1135020363916157006),(1325,1058466323049865370),(1326,131951059410991),(1327,131953073455153),(1328,1058469622188712090),(1329,247715023680618510),(1330,1058469622188785869),(1331,62476170260686007257792003055032827938),(1332,792374110107909430037184716818),(1333,100954161428939081547038734),(1334,1349331213576606419231832020547063060069867543),(1335,120410617782426),(1336,435612939698057066606588923758007199989776),(1337,1013428127954157718),(1338,783669768019501082),(1339,127008761372855),(1340,30224916589484681816432654),(1341,7504734207432503206771273614295058),(1343,1040449725651321031),(1344,1058466322915647686),(1345,6715263390866586460175),(1346,70730425426523139070091278),(1347,86441406101657428185833501),(1348,37781108803954884980383758),(1361,936845490254913676),(1362,1040449725517127830),(1363,12765709902292852490266),(1366,262473513392659557448776220682),(1367,1139539913509298381),(1369,26296202859679909463449626),(1371,32439284351002),(1373,12282306713),(1374,66524144861216),(1376,127008090284182),(1377,14497276114),(1378,13960339658),(1388,15571149026),(1389,1040432681274704047),(1391,94904624852840169098043423),(1392,103371644007166285533864018),(1393,1693481561117065304),(1394,1058448728716075162),(1395,11812593815),(1396,8670987648019868516461),(1404,12322861933837510909966),(1407,1116992767172804638),(1410,9298240006267967471818),(1412,2028466291749552967052931537059858),(1413,26296202859679909463449614),(1415,31738066224962816346259490),(1416,12214796342),(1417,1445724207648178236),(1418,120402764980251),(1421,10552235715936553009183),(1422,118761684885527),(1423,68723436552224),(1427,113652309244507546731610184),(1431,1040432130981044275),(1433,102816552403098),(1434,123709756661965),(1435,14353233284986947026994),(1436,1085494518957662409),(1437,118761685852343),(1438,111838108835818465202454612),(1439,127008090284185),(1440,972895730301067417),(1442,1378133375638200343),(1443,1504253408134668358),(1444,986406529787338927),(1445,1085496717980950733),(1446,13318999609771288756258),(1449,37783211944482009621430304),(1450,1711436585663037499),(1451,120406858768467),(1453,120960977158219),(1458,846779546498138282),(1459,102266863665302),(1461,1540278906014392339),(1462,1085496717980852429),(1465,127008090284215),(1466,990912328907784394),(1467,1441220604195176480),(1468,1441220604195110944),(1471,1116992771535577142),(1472,36574286124867380446691360),(1473,1044962122311327951),(1479,972886933268275348),(1481,1666400588180938805),(1482,846849518089044367295929499720),(1483,1040445877025063113),(1484,76473708738656327737770163),(1486,1058460275534569670),(1487,129207314809039),(1490,1630397080533745738),(1492,11437373169657520111647),(1493,127007486197935),(1496,14315123789751940145186),(1499,1441184319908610073),(1500,14905419600110645796898),(1501,102816485294234),(1502,1139531114798727325),(1503,127005338476689),(1504,132503365746742),(1505,1711436585998450747),(1506,1085481321395208337),(1507,1058449279075868826),(1509,132504976588878),(1510,1085463728604979342),(1511,8670987648019868377263),(1512,28723388447),(1515,2072606),(1518,118211460325521),(1520,76171182131347188388020378),(1521,15503999119),(1522,11806479189566281744401),(1523,1666395640378646583),(1526,120410886193306),(1528,127558852329623),(1529,1053965465220816927),(1532,129207784546474),(1533,12322906976431257542726),(1534,1035941169831927838),(1535,118209782366383),(1536,1135030261869445181),(1537,927843788289327131),(1538,131953878859803),(1540,1085496717980688557),(1541,65889777844154731103141898),(1542,100954161410918086504693774),(1543,68723436568618),(1547,11812593834),(1548,846779546699481242),(1549,132503701938349),(1550,13651576987533643063346),(1554,1040445325658235025),(1555,102816753819818),(1557,554660008236426882932139982984),(1561,1080977166776803345),(1563,102266863739030),(1565,9150566928848098377817),(1566,9150634525731381903510),(1568,10551974491763392094230),(1570,1134986279055695888),(1572,1053968768856514614),(1573,127008760971369),(1575,1058470170803527855),(1576,127008761053359),(1577,96768768680081),(1578,481918149437284378),(1580,1085496717980590253),(1584,990912328639144093),(1585,8375664084311025746090),(1586,1117024664621359272),(1588,13355929156955920621615),(1589,1135026959375114270),(1592,113811735838895),(1593,1058466322915647630),(1594,1013423729169260689),(1595,1139513522210095258),(1600,963836847221055518),(1601,1085491219280551951),(1603,1053962173465305230),(1604,103371644061157803948630038),(1605,101167352119471),(1606,927841582420713487),(1611,96768767614991),(1612,9298194954321929101383),(1613,9150666051479267508390),(1614,1135035757280157795),(1615,936862535235526801),(1617,8707921672960638042284),(1619,114363102257303),(1620,9298240006267967209642),(1621,1116991675178483832),(1623,792729752825061391),(1625,129205167063215),(1631,124806650757288),(1634,138554572218485),(1638,990912328102273181),(1641,13356171447),(1644,15100739608),(1647,927840490828922958),(1648,8486430115490425069607),(1649,8043618185727237677083),(1650,8265123242997524987979),(1655,1008905284121591904),(1656,1035926881885814886),(1657,13355924640160543039530),(1659,10884029392041627942946),(1663,1008919572671488015),(1665,1121499123901980838),(1666,12618036867212570648598),(1667,74962256293718160435437736),(1669,32989308706842),(1670,108816532174561988472799270),(1671,136901479940249),(1672,127005942538393),(1673,1040455771086053551),(1674,13872496542762075299913),(1677,67133518578305132504567109716080394274),(1680,128657893703713),(1681,828762948696719399),(1683,123323642009937538569273382),(1684,59485386955573298366970991795922845730),(1685,86441553765684210439553055),(1686,3383355),(1689,1116992773615460380),(1690,9298276025712023183453),(1692,9298167937122211668057),(1695,1135020366264647741),(1696,32947139713105627372126242),(1698,113811198918822),(1701,9150593952648576835612),(1702,12618554831197564493894),(1704,1116992772810154000),(1705,30226355597675110175358986),(1707,138554572505149),(1709,4612095878432226017311),(1710,206716307021912),(1711,481917599077490714),(1712,8043744286519219970071),(1716,96723363809133159824875552),(1719,1116994974383554617),(1721,127558852731046),(1722,2069053383902744706180982057000994),(1727,1117005969499996217),(1732,13208350699117684908079),(1734,1080992565912002603),(1735,86447494243346117275418638),(1736,927843781712404495),(1738,131953476337832),(1739,1080990368231252039),(1740,9150512885652569923662),(1742,871584748658467005220858331168),(1744,9298275989428407902297),(1745,9298275991627162722397),(1746,9298086840441269624910),(1747,1135039057962475613),(1750,708163969013839053447290413078),(1751,9298140900131283918875),(1752,74962256293718162583183510),(1753,9298212957725321977899),(1754,31738066224962816346284066),(1758,8670987648569691291822),(1759,102266930913460),(1765,1117024664017354841),(1769,100615582834774),(1772,123159932780577),(1773,1139531116342124698),(1774,126450683093025),(1775,1085487363474038814),(1776,24830951459),(1777,1896084170720559154),(1779,13355924651156800397354),(1780,109416420733248411758051358),(1782,1085481322938507406),(1783,136355616096376),(1785,8670956116773820547214),(1786,113259361976353),(1787,14430052505),(1788,1053956124741918895),(1789,113259898847265),(1791,1040455771220271273),(1792,1666447868993413170),(1793,15033663521),(1794,117270269065076169429549090),(1799,1080990366620311591),(1801,136354475212833),(1803,62262557654456870746898446),(1805,103366957998188231465033759),(1807,8670951602728899829916),(1809,12986944727088460570656),(1813,113811266068649),(1815,1058466323519627465),(1817,1040455772025577647),(1819,1932094273827299398),(1820,1558295504688332826),(1821,1117021358502240355),(1823,1139513521673158810),(1825,11621840609843316252698),(1826,1747464832456163372),(1827,1414190210337841178),(1829,1414162722278686746),(1834,199018785882147),(1837,131953543487662),(1839,1080983769818849307),(1840,127007485976746),(1844,104576031409769848825667615),(1845,104580717454789893985386522),(1852,63140865388218089501526482497327923234),(1855,15101018170),(1856,12322780866295170981919),(1857,842273747780182166),(1859,15033630753),(1862,16711942240),(1863,3506223),(1865,1135030266030170142),(1867,1062978719843836079),(1868,14363025557),(1871,113813212414094),(1872,309514329630048393312789061646),(1873,12987052816778924843040),(1874,12987052816778589241376),(1875,1139531116678127770),(1876,136901748514985),(1884,981897980947316763),(1886,4026925088),(1887,8265132240304329556001),(1888,136351656124446),(1889,136355549462585),(1890,11806479223651947700256),(1891,9298140911124588765262),(1892,1080977163420950543),(1893,131955220144143),(1894,12618036865563303231567),(1895,66498484090639526938230929),(1898,52174349017582079009859655311515041832),(1899,136349642858526),(1901,1843230),(1903,136904701304985),(1906,1630361895557537869),(1907,1612345298024603689),(1908,1053968769124950074),(1910,1053962173465026702),(1911,91277847448039477437923375),(1913,1085496716705767622),(1915,14905446625006609326090),(1916,1013424829015400495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501434 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47404f801b0105 0x7e083801f0232 0x217a073cddd1179 0x3c1fd40f19282) (w 0xd4083801b00ca 0x125c4ae8e030172 0x20427f421f803e 0x13c1a58e5b0256)) (q (w 0x1224247806500da 0x4c431f8121006a 0x4640838e87003e 0x171c1e04065843e) (w 0x98406d893d0736 0x2a8c0e982230292 0x19400e8009000a 0x122401a863f17ba))) (q (q (w 0x48431c848f0262 0x7c10f8e870232 0x2572007c107001e 0x1c0058121049a) (w 0x3a1c53983cc803f 0x2c003801f0036 0x103c2584007801e 0x7e007812119b2)) (q (w 0x80410181850991 0x1fc1e680e8806b 0x41c24b809f0162 0x7c31f800f000e) (w 0x7c04f84970106 0x5fa00fc007020e 0x2c403f80658812 0x380c003800f020e)))) (q (q (q (w 0x7c743809f12ba 0x25742498064800f 0x7c7438007001e 0x3e52288c4800f) (w 0x232200fc46f0a61 0xc4c4a3406585ae 0x4240af406d9a16 0x36e5e2834a813f)) (q (w 0x2d52095c0cf0e31 0x194436f41858bde 0x87e10d834a83a7 0x3b02111c4cd1191) (w 0x1c6212fcd510226 0x11b2130c2d709a6 0xe62147c46b06d6 0xd6c1fb4355897e))) (q (q (w 0x99415d436b9086 0x187432589c1032a 0xa1c14283130b22 0x28aa0cac6a3062e) (w 0x2c744944265812e 0x1b9c1c5439b90ae 0x388c536438b8c92 0xf0628b871509c6)) (q (w 0x254c22c835f0a51 0xd221fbc4e1119a 0x215a204c84b0db6 0xbc4af440f8192) (w 0x21c45dc446d805a 0x85610a834a8913 0xd2a0d4c1a90695 0x5741a5417b82f6))))) (q (q (q (q (w 0x123e40388b482bb 0x20aa1e4c3c9099d 0xecc1a544b185ae 0x20cc31089ae8767) (w 0x1f62264c2990fbe 0x24941a544fd89f6 0x7fe0ff834a89ff 0x224a2c8c9830fd9)) (q (w 0x239440188ed070e 0x178422b45c7916a 0x173e48286550e0a 0xbfe5e882ff1c6d) (w 0xd7c01383a70b0d 0x215c26787df0e0e 0xc1445486e51326 0xc1620288111156))) (q (q (w 0x1c24444880d1451 0x133c01383c90fbe 0x1b94383845710ae 0x1c1c4438459004f) (w 0x22f222cc6e51272 0x116622c888d0792 0x1ba22c3c9830695 0x209c1af8b950db6)) (q (w 0x1b943ef87090e0e 0x1fc43be87f486bf 0x1f7a2f0c7f30ffa 0x2ff44c9461d899a) (w 0xbc379445988b2 0x3b346a980470202 0x1c143768b4707ce 0x18cc3ef87091276)))) (q (q (q (w 0x18861a2868b0ef2 0x1a4a311cc4f0695 0x1b9e0aa86db8c9a 0x1fea376c9091151) (w 0x32c53147178622 0x5543488647008e 0x8dc5158273051a 0x1a820aac68b0d6e)) (q (w 0x2ec4d642a7854e 0x4ec16981768d43 0x1b4449b864d0c86 0x14a406380cb0e3e) (w 0x21243c483e90e42 0x260a0bbc8411012 0x173c247471991ea 0x37fc683448f8e0a))) (q (q (w 0x1c6638c87308e0b 0x15bc307891b12ad 0x1aee04b86ba8c1f 0x372c46e88cf0c41) (w 0x1cc63bc872b0dc2 0x217442d882d10d9 0x25fc40f82fe8fe7 0x11dc41647fb88ee)) (q (w 0x202c42d8620900f 0x10dc3f6885910c2 0x254c049864e9137 0x23d61af86a5121a) (w 0x25c40486211081 0x22ca484c0971092 0x2372486c81b05fe 0x15f222cc4591212)))))) (q (q (q (q (q (w 0x2426345834b14ba 0x2dda48dc64d1771 0x145c3638b1f0e2e 0x2112492c25d0d7a) (w 0x14ca4a0c84f070e 0x75c23780f7148e 0x1b943838107104e 0x4cc0f748278836)) (q (w 0x127c2994983826a 0x16467628590893f 0x338c47a83b11365 0x1b943878847107a) (w 0x106c12e874d1bc2 0x1c4c35286ec8763 0x4bc6f083b1012e 0x1b9412e86590e9a))) (q (q (w 0x24d21d8c4370836 0x28844274935806a 0x214a4c2c95f1266 0x5de41e89b102ee) (w 0x1d0423b80270e45 0x19640bb80970f52 0x2bfa013c4370dca 0x2a243d0472385ae)) (q (w 0x1ea24c9c86b1006 0x9c43a88530e82 0x1a2c36886e50cb2 0x1c8c3f64027886e) (w 0x33dc4ea4027804e 0x27a643a8bb08e47 0x234a504cd8d03dd 0x161449a4a299aba)))) (q (q (q (w 0xf1c25b458582ce 0x2f343a049359102 0xec2c24a458076 0x196442b8101010a) (w 0x2845b34a478dca 0x1fcc6d784d31176 0x59c067886b0c6e 0x18523f9ca470dda)) (q (w 0x22dc58f8b77040a 0x1b443f9885d0c6e 0x255423346158d16 0x29c23f9c10b109e) (w 0xb9453348bb846e 0x21d4499850912ab 0x35bc435839d0bde 0x33c6718daf1016))) (q (q (w 0x1b44372871b0dda 0x299e28b875d0d16 0xb042698a5110a9 0x19640808857126a) (w 0x3b1446249358dca 0x217c4618a51908e 0x153c31b8a67126a 0x1a2c368825d1396)) (q (w 0x11bc3224a678c2a 0xbe46b083e90c8b 0xe740e0894714e2 0x250c1458509046e) (w 0x22a442e88b5108a 0x185453388111156 0x1c6c37786590a9e 0x1a2c35b86d10dca))))) (q (q (q (q (w 0x18560ef85170eba 0x6143ed8e47076d 0x12e41bf8637001e 0x384c20d80cf1cd2) (w 0x1c21b8dd901e2 0x272c35e854f0c2a 0x1b7a1bfc25d136a 0x20b416c89c508fe)) (q (w 0x82431b8d8f09a6 0x21ac71185090afa 0x1cec18486ed10c2 0x260c372871b0cb2) (w 0x1a8c1bf834b0096 0x18dc00742d98d16 0x193c39385390fb6 0x106c20e8e690706))) (q (q (w 0x1c21b80f11c26 0x9744e5854f05b2 0x260c37287070cb2 0x1a8c1bf834b0096) (w 0x241c0ab42d98d16 0x1a442ba85f105a2 0x191c39a86df1762 0xc26104864f0c86)) (q (w 0x7bc15b864d1a35 0x81c18489ed056f 0xad406580c70412 0x22d4284890b0e76) (w 0x22ac4548dd910ba 0xd2c025898305b2 0x1c6c36886a306fe 0x974372868b0e9a)))) (q (q (q (w 0x28c32e42d98a9e 0x23b416b89c886ff 0x18fc16c43b790a6 0x1856042865c85b3) (w 0x1f72062c0c50fae 0x19ec35e8067165e 0xb5c4b6406791fa 0x2b6c5df81868cbb)) (q (w 0x19a0c3c21b0a3e 0x19e06782d70c2a 0x1ed461d82991055 0x3740624615916a) (w 0x120c47989b50386 0x1bd436386c90916 0x1ed430a829916ee 0x22dc2f782d70942))) (q (q (w 0x22d442e88ab0c6e 0x120e31f8dd8818b 0x24ca1a6c03b0699 0x25cc1ee448b852e) (w 0x38e46f0837d11ea 0xaac21b812f0836 0x21401d8045007e 0x138c4d989cb0e9a)) (q (w 0x1bd6067854f04ba 0x3ae452387af0695 0xc9442d473585b2 0x36bc376886b105a) (w 0x145c3ae8a47019e 0x11fc0e3889c864b 0x143c36183650752 0x217c2f789eb105a))))))) (q (q (q (q (q (q (w 0xd2c37a886b10da 0xb6412e89b5064a 0x71e2c686370e6a 0xc8e1ff83230c25) (w 0x20b20e3c63f038d 0x33c6d786ed10b6 0xc960b38a4713ce 0x1f7c1d4c01f086d)) (q (w 0x21b442f87fb09a6 0xd2c37a886110d6 0xb64372871b064a 0x71c29e86370e6a) (w 0x3b1444a41c78c7e 0xc9642c88931082 0x21ac6b7882910d9 0x138c1a689b28c27))) (q (q (w 0xd36298846f0c26 0xc941a6863f0761 0x18dc0e3868b0da2 0xf7a0e3c2d90a9e) (w 0x19c1a5434d8e06 0x2244d640679ab6 0x2261a583e30806 0x19fa1d8c63f1189)) (q (w 0xec4f646f5954e 0x1c0e2b683df0296 0x2e424984f91739 0xc8c4548615002a) (w 0x3442191c53106ae 0x185416b882b0506 0xc8c21b89511152 0x18fc42e82d7116a)))) (q (q (q (w 0x124e3018bb08647 0x295458f8c550462 0x3141a583231162 0x22dc16b88ab1022) (w 0xb64442863710ba 0x52c30740c5838e 0x14c44f38b8308de 0x20ac00f8d608647)) (q (w 0x18dc45b82d7133e 0xa2c42e82d9110a 0x71c45a80c5108a 0x31631f8918803f) (w 0x210a0e3c63f01e1 0x3144fa84f98806 0x16f200fc01f05b2 0x33c52342d98436))) (q (q (w 0xd2a2dec0cf14ea 0x28c2c2460f948e 0x18562de88908b0b 0x2d9a307c73b0c1d) (w 0x1854459473582ce 0x1f5e00f861590d2 0x1c3247ec8d50c95 0x3b0c41083c1090a)) (q (w 0x23a4428881b119e 0x1f5c4348891003e 0x22cc00f88c1003e 0x7c43443c1803e) (w 0x19c31c88948e1b 0x16f61e0870d0b7a 0x33c428865d0f75 0x7c1e085bd10d2))))) (q (q (q (q (w 0x7c459801f11d2 0xaac47a84368783 0xd2c042803b008a 0x11bc298885a8b7b) (w 0x20862d189ce8faf 0x16f247ac0a30555 0x153c4d984e3148e 0x206c46780cf0786)) (q (w 0x14c421b45bd9182 0x16f24b9c46f08ee 0x16f638683c1003e 0x16f62de801f1165) (w 0x1c342de80670f75 0x19e00f88b3003e 0x3b0c33a803b1365 0xf0400f885110d2))) (q (q (w 0x19e00f88b300ce 0xf06298835707e5 0x64c3138bf915d1 0x1f6c407876b0a6a) (w 0x1ee416b83f38a2e 0x23a431c88eb198a 0x22444348e5f1166 0x45c21b801f1182)) (q (w 0x348a2dec067000e 0x33fc3a481ed010a 0x247411589db0696 0x45c1418313062e) (w 0x19d6345893b0d46 0x1022386c3e3104d 0x75c202836108e6 0xe84345893b0e92)))) (q (q (q (w 0x106c372870f0972 0xa2c4a343a18fde 0x19c00f80d88813 0x3a461287c08fb7) (w 0x7c033810f0b7a 0x1e2c03587ac803f 0x28ac50381dc8f5b 0x1c21b825f0c72)) (q (w 0x127a0eec605046e 0xd341ef846f069e 0xd2c0ee840100a6 0x6cc3d680cf0616) (w 0x106c00f8605012e 0x4240898437020e 0xf0c0338007021e 0x1ed200fc7db0b7a))) (q (q (w 0x1f6c00f819100d6 0x19c083810f0b7a 0x270c58a8af8803f 0x217c3c5860f0082) (w 0x14e37286ef10b2 0x8042ec8cd312c1 0x133c230803b0506 0x1a2c0b38735010a)) (q (w 0x31c18482b680cf 0x1a2c35189830196 0x242c39d82070412 0x1e843cb806b8a12) (w 0x27cc10587950f1e 0x14c033834b0086 0x145c12e87150e9a 0x14e00f858d0a9e)))))) (q (q (q (q (q (w 0x19e1f284e10a4d 0x19440c8c481136d 0x25c20d9c0670522 0xa5414881571772) (w 0x19c2c789b683bb 0x7745bb86cf0e36 0xca4323864d0d22 0x6cc14d41dd85ae)) (q (w 0x244c30542918462 0x17bc43a831f0636 0x18dc56d886d0506 0xade405854f0436) (w 0x1f3c4e984e51191 0x227c055434d90da 0x21b443a8bb90d0a 0x242c10482070c6e))) (q (q (w 0xadc1a58d910afa 0x2164435885f0a12 0x1b442c688611016 0x145c3ae87150d16) (w 0x2b6c4f288ec856f 0x21ca230c21b0c6e 0xa6c2fb8231183a 0x8241038b7703ba)) (q (w 0x20c402589f311da 0x31c230834b0c6e 0x230c30780bb0196 0x153c469881d1126) (w 0x1dac34586d104c6 0x118612e874d0a2e 0x203a24fc1671481 0x235c035458f83c6)))) (q (q (q (w 0x1ae28b8715112a 0x232431384e10d09 0x1ac16b85ef10ea 0x260c15a8209040e) (w 0x1dac34586a30da2 0x27a458f406b8a2e 0x222440688950c06 0x39e446445bd8096)) (q (w 0xb5c2f7864790ea 0x1ac1048207118a 0x1b442de8983056a 0x145c3b5868b0d46) (w 0xb5c2c78b1e80d7 0x1ac3078101112a 0x118424f834b0c6e 0x97449d874d056e))) (q (q (w 0x7c2a780530d16 0x1b1c32340538b1a 0xade33d88f3136a 0x270c242820f13b9) (w 0x21843098abd0ef6 0x35bc41e886b1016 0x1d7c305446190da 0xb844ee8b0f0a4e)) (q (w 0x216224fc911090a 0x1e2c31b885f08c2 0x6f4018446180a6 0xaec02d80670cbe) (w 0x249c331871b11aa 0x1b1c36686cf0196 0xb5c5bc899312f2 0x23b411b83e912d2))))) (q (q (q (q (w 0x207442987a10e82 0x2c7c55e88548063 0x224a018c03100b7 0xbf2018c03100b6) (w 0x192c32c81bd91aa 0x83438b82850d7e 0x193434c42fd841e 0x256c0d2c1a50b1f)) (q (w 0x264c06580c705fa 0x1d044768237041a 0x234c40e88530f42 0x24ec377864485fb) (w 0x191634586e50e12 0x1a4c68d8a0713a9 0x1c842378ac08c8f 0x244323864d0196))) (q (q (w 0x2c2c50a8437010a 0x8dc145820d041e 0x215440f88d70f46 0x1914013465f8a9e) (w 0xa4c415402787d2 0x21456081771362 0x83410782b71262 0x1634404810b0f12)) (q (w 0x17bc23082d700a6 0x6e444f864682ef 0x15040bc8369026a 0x241c4ad882b10de) (w 0x17bc0bb82370516 0xbf42a7865f05ae 0x14c23086370062 0x3f44cf41778b1a)))) (q (q (q (w 0x1c2c41b828b0cba 0x18dc01882fd02ee 0xc62c6805308c2 0x21040bbc9251129) (w 0x14c2c680311112 0x70a018c63708c2 0x1b2421a8369136a 0x20ac4378907041f)) (q (w 0x17bc11b8ec505ba 0x211c33f804105ae 0x230c4438795118a 0x17c3d040419172) (w 0x1aa16ec8d3103a 0x1ae39d825d0e9a 0x2224406805f0f1d 0x10401882dd00d6))) (q (q (w 0x12bc2a784610c6e 0xc6029858d003e 0x2552020cabd10d5 0x26bc3ae848505c2) (w 0x35bc40585170c26 0xb76435886d0bde 0x20f442f86370082 0xbf6029854f0083)) (q (w 0x23b4469858d1249 0x187c4e0446190a6 0x26bc60782690d46 0xb5c23088310d16) (w 0x224c42988ed046e 0xf52230c8d3103a 0xcbc23b87250df6 0x142426e8439113e)))))))) (q (q (q (q (q (q (q (w 0x241438d8a0300ce 0x1b2c3678775136a 0x17bc42486c70d92 0x189c696876a865f) (w 0x2ddc0ba8211038a 0x17bc197887516f2 0x2124404885505ae 0xcbe2c684af0a9e)) (q (w 0x392a0c5c18b08bd 0x62c05d829d195e 0x10dc3f2874704a2 0x23dc16a814b010a) (w 0x1abc49389651456 0xa2c11b831f0d8e 0x8440b78a4c85ab 0xa2c02c82d305a2))) (q (q (w 0x191a1eac8d7103e 0xaec0b781b90c9a 0x1b1c357892712ca 0x32c06383d5073a) (w 0xa2c11b858d0a9e 0x6921eac8d7103e 0x1af40808e4b008e 0x255c35a86b10cb2)) (q (w 0xb44048821102de 0xf544b6874305a6 0x163440f88d705aa 0x8dc1a5821b00b2) (w 0x193c466421b8516 0x31c09a84850a82 0x20ac483886f0196 0xb5c2f7865d12b6)))) (q (q (q (w 0xcbc11b828b0436 0x18dc230858d00d6 0x14c018805905fa 0x1722018c54f003e) (w 0x32c512848509c2 0x19743ba882b10de 0x2254363823705ae 0xc944208d7f0a5e)) (q (w 0x11840188889101a 0xc602982fd0c6e 0x241c43780c1041d 0x17bc32e8ec51056) (w 0x2314423867f05ae 0x18dc01888b91186 0x7c257805305fa 0x1c12029c8690063))) (q (q (w 0xec025834b1042 0x12844f9834a841f 0x131c107836d0d3a 0x14c05d8c0509f6) (w 0x1f0210dc031003e 0xc7c14182991a22 0x21407f88f30d8e 0x1cec1a5816716ce)) (q (w 0x21fa10dc0310436 0x14e41a58bb90be6 0x193434e87270942 0x376c209836d10ee) (w 0x2ec06580c7180a 0x233c40d858d0a9e 0x59c5738b6685ab 0x81416a873b0696))))) (q (q (q (q (w 0x14c018801f0436 0x250a10dc03111d2 0x17aa16ac8cf1036 0x21dc3938539141a) (w 0x2ec6028ddb0826 0x1e7a17ec81b0b1a 0x11bc632872118a6 0x5a41ae8ac10ad6)) (q (w 0x1d0c1a58437010a 0x81417e873b1566 0x293c4288ec305aa 0xc410d854f003e) (w 0x14e018889100a6 0x230402980310c81 0xb40f740318062 0x180c702405382ae))) (q (q (w 0x1a8c514898304a6 0x1a2c10482070eba 0x12c39d89f30a2e 0x19c4a9421b88ee) (w 0x145c42b871510ee 0x100c5cf42d58792 0x23e405d8bec85fb 0xbf41a583930f42)) (q (w 0x23b416b85690a92 0x1d8a17ec86b0c6e 0x2e7c1f184a30ade 0x30dc044432f8bde) (w 0x24b45cf80bb0026 0x18dc1c9825108be 0x22430e80d68113 0x15a421b8477065e)))) (q (q (q (w 0x35a044c3930b82 0x35e42f82d70446 0x2e7c05d840313ed 0x15241a580d708be) (w 0x224462885f05ae 0xe4c17e85c10c6e 0x1a82044c031003e 0xee406bc03b07c6)) (q (w 0x23d44ca846f0936 0xe4c256853106ae 0xcbe04488e885fb 0x2e7c06bc0d71be5) (w 0x10dc23b839317da 0x2240c4832f05fa 0x224460801f0062 0x18dc72183b68113))) (q (q (w 0x1f443f1845f0176 0x15a411b8437012e 0x22443588531186 0xc400f83930b82) (w 0x132c33e8b1a8313 0x15a421b80970b9e 0xbf61c987d7107a 0x8dc14580bb1565)) (q (w 0xb5c4e9885508be 0x194c1f68854865f 0x2eaa197c32f08ee 0x35c263436d8726) (w 0xcbc23b84cd173e 0xdb42b48637086e 0xe4c2e0808905fa 0x35e0c48031003e)))))) (q (q (q (q (q (w 0x10dc4628097133d 0x211c33f85690c6e 0x7c01880d710be 0x25c2e740d78112) (w 0x2eac180834a8313 0xc404480d70726 0x2262758031803e 0x13bc4e988c910d9)) (q (w 0x183a06bc4cd09e2 0x216406b84c70176 0x21414c866c81af 0x2d0423580c119b2) (w 0x49c1a9815f13a6 0x7c23e84f109de 0x12c43078894824f 0x18e424b8cd90532))) (q (q (w 0x131c05d8b7308de 0xc404480d7024e 0x4c45b94089803e 0x7c01880890722) (w 0x49e31f80308113 0x22440af80c10c1d 0x224217ec01f09e2 0x341a5832f8e76)) (q (w 0x35c17e84c70176 0x7c018812711d2 0xbf6042873481af 0x10b21b6c12710d1) (w 0x1f041e7812907c6 0x23452f86ef0fc2 0x27cc37280bb0182 0x341a5873b1062)))) (q (q (q (w 0x22421b8031041e 0x7c06b837d024e 0x36093889106da 0x932044c9d3135d) (w 0x251c042875306ba 0xdb401883ab0516 0x35e006812711d2 0x1b4c06e8239123d)) (q (w 0x18e40448857099e 0x216441e8d6f012e 0x1022044c4af1016 0x10dc04483ab012e) (w 0x3409388e901ae 0x2e5a006c031003e 0x27c2044c47d080e 0x24b40098b9f0c7e))) (q (q (w 0xe4c044816b0946 0x35bc04b830a81af 0xec06b829d0756 0x2eac52f83e10696) (w 0x10041ad80bb07fe 0x10dc0448b9f098e 0xc400683930782 0x31c0aa400d803e)) (q (w 0x18dc5e1800e8063 0x11cc3944089899a 0x131420981d708ae 0x1d2405d80cb018e) (w 0x35e37287070cb2 0xc6430582310789 0x19d415e8e471052 0x189c1d680d701ee))))) (q (q (q (q (w 0x3c16b85ef1192 0x1dac32d80890c6e 0x34b434586c70eba 0x7c2a781870696) (w 0x384c0788e87086e 0x22e4409800712ba 0x23040068919022e 0x251a044c00d022e)) (q (w 0x181406bc67f012e 0x3c421b8089024f 0x2260068117000e 0x5561a783fd07b1) (w 0x83e009801b00c1 0x554128892d16ea 0x41c00f80890726 0x25747018e87000e))) (q (q (w 0x43c3e04089801a 0x28cc00680890c7e 0x97c4a3878a849b 0x39fc044425f8c0a) (w 0xc2e52b8946853b 0x6c3088bf10161 0x102c1e6807f031e 0xc2c27881b50a66)) (q (w 0x181404b825f053a 0x44c21b8107049a 0x2994084815f0c7e 0x22400f800d000e) (w 0x3b459c885a801b 0x21ac42f834d0fbe 0x266a03fc4cd0a7a 0x1c7446488950096)))) (q (q (q (w 0x8141418adb0696 0x3af44d786590cb6 0x18dc4e986e50d16 0x183a044c4cd001a) (w 0x1cdc06f40b1980a 0x203444387d31806 0x22443480b11112 0x2a1c3f14089899a)) (q (w 0x1d9c3ef8ea31362 0x1b9436387150cb2 0x2152058c4371a5a 0x3044e483b71192) (w 0x1a2c4d7865b1a66 0x2ce406fc0ed13a6 0x3429e807f0162 0x1fe044801f099a))) (q (q (w 0x1f8c3e980310f99 0x310442b8dad1bc2 0x11ac23280850826 0x1de43a786e50cb2) (w 0xc41a980de8063 0x1c543b3852508de 0x21a469680b10d8e 0x7c2a7808900fe)) (q (w 0x3a8c42f4031899a 0x12c4f6407f90d6 0x27b2044c89311ca 0x22475188bf19fe) (w 0x1a2c38a86a300fe 0x25d40a5834b0a2e 0x2ce42bd8521086e 0x216c309407f8a7a))))))) (q (q (q (q (q (q (w 0x23b404b82d48113 0x234c40e88531186 0x2c47518a508163 0x145c3638715064a) (w 0x2ce403f84370112 0x2d0203fc00d0a7a 0xd4c46085190936 0x37e75188e88163)) (q (w 0x1c5405884371182 0x1b1c2a540b18a2e 0x94403f80b10a2e 0x133400f803109f6) (w 0x13ec03288c48063 0x3c47098e03022e 0xc600f84cd0062 0x1f7c032c46f16e5))) (q (q (w 0x194593407f90be 0x153c03f889f0e66 0x1d742f7885f10c2 0x2b6203fc86b0a2e) (w 0x142403f885b15c6 0x17bc28b871b0eba 0x21ac42f886d17a2 0x1fe29e863710b2)) (q (w 0x40a058c46316cd 0xf4c378893b05fa 0x291405884c306fa 0x38cc0b380bb067e) (w 0x77404d418f86fe 0x63c1a5804b1062 0x183c16b80cb018e 0x207444988c311da)))) (q (q (q (w 0x98c29e854f11a6 0x2c4262418f8896 0x291c71981650176 0x1b6c0ab40b18a7a) (w 0x31c4ac898302de 0x183c02589ed0196 0x1a8c131854f00d6 0x124c407406b8d16)) (q (w 0x67416b8b1f10ea 0x2224406888f112a 0x1ae28b86c700d6 0x63c03580b10695) (w 0x3400f80310c6e 0x2c64a989b68063 0x19c06580fd107e 0x230c476860f05aa))) (q (q (w 0x1c54469881d1126 0x63e37286590a2e 0xdc1a582831a25 0x2b642b7818f00d6) (w 0x145c3ae8031086e 0x3403f853d0c6e 0x84402c80268063 0x303c0ba82850332)) (q (w 0x250c16b8b7714aa 0x214c46188ed046e 0xc94469881d10d6 0x3428b86c713f6) (w 0xb7455e40278062 0x191202cc85f107a 0x235c45d406b87d2 0x84203fc855103e))))) (q (q (q (q (w 0x2124404818f852e 0x3b145bb887505b6 0x2cf20eec07f0bde 0x1bec2a2853f065a) (w 0x32c06380030612 0x27b439d89831216 0x142403581dd0096 0x145c3b587150d8e)) (q (w 0x1a8c3bc874f0caa 0x294402d844b0d16 0xc944fd802700b2 0x7c257854f0c6e) (w 0x3401885170d8e 0x278c1f481dc803f 0x145c3b586c70436 0x294402d87790caa))) (q (q (w 0xc944fd80270112 0x1b1c00f84370c6e 0x342a780310a2e 0x238c18489ec803f) (w 0x242c06580c7119e 0x183c28489f31306 0x1a2c351854f0096 0x230444885170e2a)) (q (w 0x1c141a588e910d2 0x9e00f800d0a7a 0x1a3c301873b13a9 0xb4c168816f0c96) (w 0x293c55e839d12ae 0x206c46788511d86 0x195428b86c71122 0x9c47488690ef2)))) (q (q (q (w 0x227200fc54f003e 0xda013c4dd038a 0x27b418b814b1896 0x18dc1a5804b150a) (w 0x1d7408b853d030e 0x1c34586a30a2e 0x3c409384368063 0xc44604059800e)) (q (w 0x348448c811700b2 0x3a1c0788e1312ba 0x26da00fc00d003e 0x19c28486df08fe) (w 0x22629e84528063 0x66415d4127801a 0x32c143823505a6 0x10dc38987a911ee))) (q (q (w 0x196432a865b06f2 0x1b943bc868b046e 0x21ac472812710a6 0x3429e88d3103a) (w 0x22b43498156824f 0x61e4f98ebd11a2 0xa4c0c38d750f31 0x7a0c3c19d052e)) (q (w 0x166a0eec00d0112 0x20cc49081c10be6 0x35bc3848abd073a 0x202c42f87d7107a) (w 0xa2c191421b8a9e 0x10e2126c5310216 0x21542f7825f9a2a 0x3a8c23b81890c6e)))))) (q (q (q (q (q (w 0x1c543bc854f13c6 0x93421b85170eba 0x35c423429d8a7a 0x86c1268437053a) (w 0x49c34586d103ba 0x35e00f800d0a7a 0x1de423b818910a1 0x211c33f8264824f)) (q (w 0x77443488e9024e 0x60c21b87790caa 0x7c006853d01ae 0x49e27c895c81af) (w 0x45c0eec02100b1 0x357a00fc01f01ae 0xce405d837d19e6 0x35e209819d067a))) (q (q (w 0x86e42b80bb131d 0x7a126c87710ad 0x260c24942658c7e 0x7a14ec101056a) (w 0x16f442b42b58c72 0x196428b86c70206 0x61c5bb42dd8dca 0x31c47588cf11c6)) (q (w 0xad476481011306 0x1c141a588e910d2 0x1b1c32c86a304ca 0x153c28b86e50d16) (w 0x61e006853d04c6 0x3e4025894b0d71 0x1a2c35188691412 0x52c6ff8c9a85fb)))) (q (q (q (w 0x14f4382834b05fa 0x61c00f800d0c7e 0x152a0c3c00d0112 0x99428b86c7056a) (w 0x251c4344265830e 0x10dc04b86051d86 0x18fc0c38605000e 0xd2a00fc01f04ca)) (q (w 0x2adc01d818783fa 0x8dc06789b315be 0x21a20fec68b0cb6 0x397c19742658c6e) (w 0x4bc23b890c856b 0x1de43a782fd886e 0xc240a088508613 0x18dc47482b50696))) (q (q (w 0x4046578ab68613 0x2594102814b1cbe 0xac41a588e9157a 0x18dc1848263046e) (w 0x1de432a86e50cb2 0xc2631b88c1003e 0x1de43a7814505f9 0x180c455864a85fb)) (q (w 0x7940c3430b819e 0xc2c0808ab70076 0xb4c0a5813302de 0xe744b2820505a2) (w 0xbf44288237157a 0x196428b86c711d2 0x23043bc86550dca 0x61e13286370612))))) (q (q (q (q (w 0x26a17ec731086d 0x32c0638309976e 0x20c4765873b053a 0x1b1c13181410696) (w 0x1a8c37286591a5a 0x233c40d88910d16 0x32c13c430b8896 0x29c4169815110c6)) (q (w 0x293c1ce85ff12ae 0xc2c15888511d86 0x206c46788dd05fa 0x196469686c71122) (w 0x7c3bc86550dca 0x99431b88e902a3 0x25f40f4833884cb 0xe4c02a88f11476))) (q (q (w 0x10dc1f189e283d3 0x14ec6de8141173e 0xbf605d850084f3 0x36f2185c3e3173d) (w 0x1b94383826503d2 0x7c31b81870a76 0x75c07e86f283d3 0x376c263841306fa)) (q (w 0x2ec06087d909f6 0x7a44604319868a 0xad41a541e98c6e 0x16fc2458744856b) (w 0x104c05d840d1c8e 0xdf41d184c1098e 0x14dc27d895f0b32 0x237447182751b1a)))) (q (q (q (w 0x1a2c32d861b1036 0x21a4474825d0e72 0x9d600f8df90696 0x1540428289086d) (w 0x21441a585ff11ee 0x19541808ec3149e 0x99413a88690ef2 0x23040c3863703d2)) (q (w 0x11fc48041878c6e 0x134c4f5882d0a12 0x21b442e88590bde 0x1dac38a886110d6) (w 0x33c13041e98a2e 0xd2a132c8b511da 0x98401d88370ae2 0x196406789b31a56))) (q (q (w 0xa5c0df42758dca 0x21d43138877101e 0x19c01882d716ee 0x204445588b70bde) (w 0x1dac38a86c704ea 0x2f0c44a41bf8a2e 0x7a413281bf1d8e 0x63a0dfc5170ed6)) (q (w 0x2ddc58f88751c8e 0x221c6958863030a 0x204c45c88c3118a 0x1b1c45486ed10be) (w 0x1b9432c85170ed6 0x63e0c3868b0cb6 0x1b9438780cf1269 0x22dc762884484eb))))))))) (q (q (q (q (q (q (q (q (w 0x6fc132832504ea 0x145c363818f03d2 0x8ec700418f830e 0x1cec05d8071098a) (w 0xd2c4de842b1062 0x14ec13181410146 0x35bc1fa8594837f 0x21d435681bf107a)) (q (w 0x216444d85ef0062 0x202c435886d10ca 0x1d7438a86c710c2 0x61c3bc874f0a2e) (w 0x17dc76a41bf803e 0x1d3c13d822b0bce 0x7a6345865b0ef2 0x177c132c7cb0c4d))) (q (q (w 0x64c2e942759daa 0x90c1188cab181e 0x316457381e904ea 0x1dac2c6853b03be) (w 0x2074469868b0cb6 0xb5c38a889300ce 0x1b1c5bb81750506 0x7a658f82050a2e)) (q (w 0x8c44398b570d19 0x2ec0d9829b0bee 0x7a41a5873b040e 0x224c5bb8b1f02ea) (w 0x1b1c469881d11da 0x98c28b876b0e2a 0xa5c723865083d3 0x2ddc43a862710ee)))) (q (q (q (w 0x23842f7803105ae 0x1e8a13ac8c7102e 0x50452082899426 0x1bcc184432382ca) (w 0xdf406580c7053a 0x26f416e873b0096 0x235c40f83230696 0x1a8c37286590a76)) (q (w 0x1a2c32d827504c6 0x145c36387150ed6 0x18a4013862684eb 0x17bc03382d7163e) (w 0x1c542c6850904ea 0x1f2a013c5170ed6 0x18a4313829709c2 0xb5c5bb8b1f10ea))) (q (q (w 0x9c40688950a5e 0x1dac363858d03d2 0x187c5d840278a2e 0x24941428c0f1062) (w 0x214c5bb8b1f046e 0x1b1c469881d11da 0x180c43141e98a2e 0x5bc0a982110c96)) (q (w 0xe744b282d105a6 0x215446b881f046e 0xa5c3e5427591c2 0x2ddc43a86271012) (w 0x17bc762806705ae 0xc940f4805b04ea 0x1c5436381bf004e 0x1b9432c85170ed6))))) (q (q (q (q (w 0x2d2c0c387790caa 0x7c29d858d031e 0x189c14b8d40804f 0x2ddc58f88750c52) (w 0x230c46285ef05ae 0x9c0c7c85f1026 0x61c28b86c70ed6 0x34d409540278b1a)) (q (w 0x214a095c8ed116a 0x36f40ef892518e2 0xb5c58f82050256 0x1634469886b11da) (w 0x11fc24289008257 0x1dac26989eb105a 0x15cc4ee41bf8a2e 0x12141ce860b0156))) (q (q (w 0x184c41e8d6f0b5e 0x21741c982790b4a 0x21b443285ef037e 0x163429d88611016) (w 0x7a628b875d0d8e 0xb4c014894f11f9 0x21541ce8e4b05a2 0xec21b81d500b6)) (q (w 0x207c6c784e30ff6 0x1b1c45b8daf11ae 0x1b9432c85170e2a 0x1a2c32d87790caa) (w 0x714408868484eb 0x189c282829709c2 0x2c7c5bb88750606 0x1b1c13a85ef05ae)))) (q (q (q (w 0x192a13ac5170ed6 0x24dc10682d10c06 0x215403f839d1c96 0x64c0c288d7103e) (w 0x16942d6805b0b5e 0x36f41c9827903be 0x14ec09581e904ea 0x145c3b586c70b1a)) (q (w 0x1a2c32d87790caa 0x1b1c3b5818f003e 0x9c2c681870a2e 0x26d425a87dc804f) (w 0x1b1c36489271316 0x2743c0407f85ae 0x21d414b8aac8257 0x21bc42480290372))) (q (q (w 0x261c32e82bf00fe 0x17bc06784d31d42 0x22ca03fcd5b05ae 0x51415a418592f6) (w 0x1fc459418f8282 0x61423b8437031e 0x1fe47485ef05ae 0x23a429d838f02a1)) (q (w 0x7c43488eb00fe 0x23040c3858d004e 0x167c1f74027804e 0x28d405588810b62) (w 0x1a9c37b889f0062 0x1fe35486ab0d5a 0x11fc3b48ee51101 0x184c30582e513ba)))))) (q (q (q (q (q (w 0x98c145839d0a46 0x179c03d807f0476 0x1d3c39c88750aae 0x1b4438d875d0e56) (w 0x21fc28b877904ba 0x3ba434585ef0dca 0x21ac433886d10ca 0x225203fc8611016)) (q (w 0x5464708df90646 0x27cc39f82070b6d 0x61639d804b0c06 0x61444a84031589) (w 0x257c3d183a306fa 0xd2c6d9805f18d2 0x14dc40f88d702a2 0x97439c88e111ce))) (q (q (w 0x7f437f842282a3 0x52c04884330ca2 0x17ac2f382d105a6 0x148c10286d311ee) (w 0x8dc145839d12ae 0x1d3c0a8885500b6 0x1de436886b70e56 0x207c473868b0a6e)) (q (w 0x1fc47088ed11ae 0x16e00f8187004e 0x234c16d82910bcd 0x16cc2cc4151903a) (w 0x17dc14d41858332 0x207446981510366 0x63e1028c7082a3 0x31c118814f0f31)))) (q (q (q (w 0x28c462a8a550196 0x239440e88d30696 0x5440c788928333 0x5d43bc874f04c6) (w 0x54658f82d7135e 0xa1406581bd0c95 0x6640a88853076e 0x196c39c8175030a)) (q (w 0x26bc32c871b0ed6 0x14dc345825d163e 0x237c47286e51a5a 0x16c16b88d3103a) (w 0x7c0c3802700fe 0xa4c14b826482a3 0xc0c4d7876b09c2 0x63e16b8517163e))) (q (q (w 0x63a0cccdf90695 0x4dc417418f9032 0x315452a80cb018e 0x7140c78c8b0696) (w 0xa4c14b86270a86 0x26bc3b582050506 0x6f616b8517163e 0x2124404855703a5)) (q (w 0xa5c16d8c49109a 0x138426e828b0526 0x63c3ae876b0e56 0x145c3bc8303135e) (w 0x17bc0de85ef05ae 0x9c03f805b02a2 0x155a02dc01f030e 0x238c46e89910a6e))))) (q (q (q (q (w 0x189c27084dd038a 0x23a42f788750606 0xb5c58f8b7702ea 0x1d743b5872b11d6) (w 0x16c28b87790d8e 0x9c0c3801f00fe 0x1c4421881d280b7 0x21d42ab82db02ea)) (q (w 0x1cac39c89af1192 0x21fc363875d0ed6 0x1de412e82d7163e 0x22f446285ef1a5a) (w 0x217c40988b91186 0x9c02d89e1117e 0x18fc013c01f030e 0x23ac31c802680b7))) (q (q (w 0x2c4c18d402780b6 0x5d440d868480ff 0x23241d689af0526 0x145c3b58627038a) (w 0x2c7c47485ef05ae 0x155c218899082a3 0x54446e853710fe 0xa4c31383ad038a)) (q (w 0x1d743b5872b02ea 0x1de458f89af1192 0x21a416b85ef0a2e 0x9c00f805b11d2) (w 0x16e1be83e0804f 0x70a0a8c4dd0ed1 0x30415988c90862 0xd9448040c1819e)))) (q (q (q (w 0x22f20bac5270a4a 0x13bc27e41878c7e 0x6f631c88bc831f 0xd2a0e2c2831299) (w 0xc2c75241e98ba2 0x13e027834a83fb 0x3af20e2c1c5135d 0x31c41a5420d85ca)) (q (w 0x20b4237839a8463 0x2ee451a426589a6 0x21d402288d10c86 0xe2a13ac5170d8e) (w 0x144c1e9839f005e 0x15142a1862684f3 0xa6e02a81d48523 0x1df41a2841d0d81))) (q (q (w 0x1c3c38386ef0cb2 0x8448c429d8dca 0x7c0738059053a 0x45c45c88131c26) (w 0x37640138007086e 0x341445a4059804e 0xb5c0e142b391be 0x11cc48a8d0510ba)) (q (w 0x18e46d782b308f6 0x10dc07b8eb91912 0x145c3b581170212 0x1d3c09786e50e0e) (w 0x1f5215ac0070ef2 0x1df4413843501f6 0xd143f78d05083a 0x207446f88b51126))))))) (q (q (q (q (q (q (w 0x1c3c3838659086e 0x1de43a7812f0dca 0x17bc1f942bf800e 0x39a447088db05ae) (w 0x219445789d1037a 0x1b943878117086e 0x16415a82bf000e 0x22ca0dec01f004e)) (q (w 0x6f414e82db8c7e 0x4bc39584370dc2 0xafc00387790e9e 0x7c0138059056a) (w 0x6f40628890837b 0x71c43441bd804e 0x71c06782da838f 0x3a20e3c02700b2))) (q (q (w 0xdf431f8ac50802 0x1c3c00384371c72 0x6f40e382db0dca 0x29202cc059004e) (w 0x1840c684d10046 0x94009846f016e 0x33bc48c838d08ae 0xbdc18c84c70826)) (q (w 0x41c0c7877f05ea 0x1b943838007086e 0x2ec4ae8e031d0e 0xe7c1f8402381ee) (w 0x144c379847b08e6 0x1bbc00384371272 0x155c06040258dca 0x2e7c4f0887f0bce)))) (q (q (q (w 0x145c3b5875d0bde 0x100c3bc874f0e56 0x3c012891912ba 0x22e407b80f90046) (w 0x44c084811701ce 0x8e08b88c11c26 0x9c08b86371181 0x354a012c027001e)) (q (w 0x24e422d804708f6 0x3482030c345020a 0x1bcc1be85930b52 0xeb42d7806101f6) (w 0x14ec2f788c90c4e 0x145c3b58007086e 0x39c37287070cb2 0x45c45c88130326))) (q (q (w 0x2462060c2d7101e 0x8c01280c103ba 0x7c08b885f1c26 0x1eea011c059004e) (w 0x8a012c0230c7e 0x18fc46e40c189d6 0xcda082c023003e 0x24e4289846f07c6)) (q (w 0x22440038437020e 0x1bbc07b80f9020a 0x4240af863f0dca 0x44e02c80270046) (w 0x169c379859311c5 0x16bc0c9806101f6 0x2324313880f075a 0x1b8443482d70522))))) (q (q (q (q (w 0x196428b876b086e 0x1de439586e50e0e 0x9c011863f000e 0x942f7801f0a76) (w 0x224408281130182 0x1f02012c0230c7e 0x100419b8773036a 0x940af810701d2)) (q (w 0x43c08480230c7e 0x18ec011c059004e 0x9e31a8022804b 0x16635189830af9) (w 0x342a030ca230579 0x23ac434885105ae 0x9c30a80c19cbe 0x18d447540e9804a))) (q (q (w 0x8c43480cf04c2 0x41601288b3004a 0x18d446282d70389 0x414376885f0046) (w 0x8140c981f8820b 0x1ecc4a18e4b04da 0x235c40f834b046e 0x9943d78855112a)) (q (w 0x19544d980cf0076 0x18d4345865b0ef2 0x2102087c0230b1a 0x11c40498de1048a) (w 0x106c04b8e3908b2 0x33c0878437025e 0x18ec43488b309c6 0x1b943bc870f0e9e)))) (q (q (q (w 0x43e08280e90046 0x1fcc4e482d30341 0x1a2c32d86e50e1e 0x22442718085019e) (w 0x196406787c9086e 0x21a445986e50e1e 0x43c08280e9004a 0x99c5bb8976819f)) (q (w 0x1b1c02388d51182 0x145c34584e31366 0x221c45486ed108e 0x33c42f88131172) (w 0x5ac6b940cf820a 0x416012886881d3 0x43e26682510f4d 0x3866028da701c1))) (q (q (w 0x19ec35e861700c1 0x28c05d8b730202 0x163408780e10316 0x153c4e682d70afe) (w 0x12c2c2834a80c3 0x29dc2b080610076 0x9408280e90046 0x18611380cf004e)) (q (w 0x23ac03388770161 0x1c5431a881b119e 0x18421b860f0a2e 0x224401281050046) (w 0x146c4804061804a 0x3864a986208163 0x81c46784990f81 0x1cec4c189f30412)))))) (q (q (q (q (q (w 0x5041a5836f0096 0x145c34586c70d46 0x18401288690046 0x21dc46780e0821f) (w 0x1b9432c890b0202 0x3741f284748227 0x2dac46782b901c2 0x5063728707068a)) (q (w 0xb5c033829101c1 0x44c023864f0282 0x1dac38a834516d6 0x237437287070a2e) (w 0x10dc3bc872b0dc2 0x12bc0128869021e 0x2242023c061019e 0x8a023c047004a))) (q (q (w 0x17ea023c0471d1a 0xa143ac87bf0a7e 0x23dc12680c702e2 0x8dc04b87130d76) (w 0x1d3c32a86e50cb2 0x249447340618ef2 0xa4416a40cf9196 0x1dac04b806105ae)) (q (w 0x233c4a140618a2e 0x11c0128850821f 0x6e4063882e808f 0x342c23c8287050a) (w 0x43c16b8b77181e 0x1b1c40d88cf11d6 0x8dc345865b0a2e 0x940138047020a)))) (q (q (q (w 0x182013c0251122 0x195443486bb0266 0x4cc37340478ef2 0x3b45ad406182e2) (w 0x3b619f83531d02 0x119c235842514fd 0x43e23b821a820b 0x28ac063806104e5)) (q (w 0x25ac3844061846e 0x412063c5bb099e 0x29ec46c41138172 0x104c20f824f14b6) (w 0x1aec2f585e7029a 0x1de436986550e9e 0x23ba0a0c097046e 0x6ec0d2417186fa))) (q (q (w 0x2adc04881350052 0x325c13940299a16 0x62e3bc8655099e 0x3820c6c4310fbd) (w 0x1b8c1a340e1907e 0x1b620c7c0970122 0x19541398239045e 0x193477b41a18ef2)) (q (w 0x199c4d3802d0372 0x22020d2c09101fa 0x3a8c1d441bd899a 0x716372871b0fbe) (w 0x5d20dfc5ef037d 0x14e42f5417588fe 0x104c4ec895e838f 0x7763bc874f0bd6))))) (q (q (q (q (w 0x1e0c6a581230fa5 0x13946ce41238f4a 0x48e4d281231b42 0x1ff44ef8a1d17cd) (w 0x5641a541f98fda 0x6be0d7834a82b3 0xd2a0b2c1650695 0x5a41a5405580aa)) (q (w 0x86e4b0834a82d3 0xd2a0fdc1fb0695 0x8641a542018402 0x6c60ef81b08433) (w 0xd2a101c2030695 0x7dc1a5416782ce 0x7d60fa834a83ef 0xd2a0f9c1f30695))) (q (q (w 0x77c2e14217842e 0x9360ef874a848b 0xd2a127cc170695 0x24f41a54261979e) (w 0xad65ff834a84cf 0xd2a15ccc750695 0x329c1a542bd95ce 0xb6e4ba834a85ab)) (q (w 0xd2a0adc15b0695 0x77c65142dd98c6 0xbde6a2834a85eb 0xd2a181c1df1b79) (w 0x1acc1a543098ba6 0xc662c0834a8617 0xd2a191ce1f0695 0x2b941a54325978e)))) (q (q (q (w 0x1be037834a865b 0xd2a197ce970695 0x39841a543399966 0xd1e4ed834a867b) (w 0xd2a1a6c4f30695 0x38ac1a543539692 0x2ce059834a86db 0xd2a1bfcc530695)) (q (w 0x15441a5438b98a2 0xe261c4834a8737 0xd2a1cfc66f0695 0x17f41a543a98b06) (w 0xc1e183834a8773 0xd2a12ac2550695 0x19941a542138426 0xf16495834a8783))) (q (q (w 0xd2a1e4cc1b0695 0x176c1a543cd8a2a 0xf560ef844687a7 0x24221f2c5910695) (w 0xd41a541df83be 0xfb6520834a806b 0xd2a1f7c7190695 0x327c1a5418b8316)) (q (w 0xfce5d5834a87e3 0xd2a14dc29b0695 0x1c21b42d985b2 0xf043b2860c8697) (w 0xc0c281892c8783 0xff6011880087eb 0x147441444018c6e 0x201416b88c9135e)))))))) (q (q (q (q (q (w 0x98c76084010fda 0x100601187f71006 0x1002204c2cf1d79 0x18d4200c0231db6) (w 0x151429f85e6881b 0x10ac49288ea8857 0x10342c687790e9e 0x2002216c869046e)) (q (w 0x98c18184338182 0x200221cc53b081a 0x10b421c8027804e 0x2a42668ebe885b) (w 0x169c0ec85af03b6 0x303c68581930176 0x3c411b800f05ae 0x2a6216853b081a))) (q (q (w 0x190c393841f038d 0x2a20e3c6510c96 0x215a054c4010c7a 0x20146c78daf0052) (w 0x24ec3a7842b124a 0xa611b868b0ef2 0x4520ecc0170401 0x18ec200411586b2)) (q (w 0x5da054c0a903b7 0x8dc3bc874f0856 0x344001867082ef 0x1b4c48e8479012a) (w 0x1c8a04ac68b0cb6 0xb4c168816f0266 0x1adc4d7893312ae 0x1de43a7842b0d16)))) (q (q (q (w 0x34400416f846e 0x12c407542d18152 0x11bc59f88988803 0xbc431b88050962) (w 0x10363fb82631006 0x10da200c4770801 0x200c1788401081a 0x2012200c7f704c6)) (q (w 0x11dc206c6371052 0x287416b83c0885b 0x11dc10f8637100a 0x1fdc200834b12ba) (w 0x18fc131880305e2 0xb44054800d0fda 0x100631f82d08783 0x1adc32d86eb12cd))) (q (q (w 0x10221cc2d70da2 0x106054854f04c6 0x1b1c31b8ec51009 0x2a400680411a5a) (w 0x1c429c8a7a888f 0x78432882730e4e 0x303c1038209050a 0x23b41db8b7916ee)) (q (w 0x10ac223881d0c6e 0x1b1c35b865b0e9e 0x8dc696868b0ef2 0x153c2c682630082) (w 0x100416883c10152 0xede266886e8083 0xd2c145842d0fed 0xb44054800d1006))))) (q (q (q (q (w 0x10e4402400d8082 0x18fc00640418d16 0xb4631a800d85a2 0x1fb442f804710b1) (w 0x1b5a1e0c00d0c02 0xb4c0b7881f050e 0x8dc21582bb124a 0x2a42a7858d0782)) (q (w 0x1a2c32d82d10c02 0xe3c00687790e9e 0xc2c0a482430326 0xb44054863b1952) (w 0x303a0b7c00d086e 0x5bc078800f046e 0x173417a83190326 0x34168863b1952))) (q (q (w 0x91418c416f8152 0x2a40b783911312 0x17ac05d89fc82df 0x1de43a78237156e) (w 0x14d40c985a310d2 0x18642af8464848b 0x17ac14185ed0826 0x14d411b8a2b0bce)) (q (w 0x1de43a7868b0d6e 0x414042816f10d2 0xbd6054800d0396 0xfce054839307e5) (w 0x23121e0c0f10781 0x5dc4928805008e 0x10ac16886010b1a 0x1de43a783c1046e)))) (w 0x47801a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,10256632915856673923083),(1,220454363217930),(3,1761313),(6,136355213951031),(7,138553498501153),(9,14161666199),(10,1040449725315358862),(15,136354945515551),(16,123159195344929),(17,16644522015),(18,16174759967),(19,1080987069697179680),(20,623987673119666865258918952992),(24,1010265462141227400649450840096),(26,833264898251276334),(27,931007081019835672894481694776),(30,16617317566372573435948397728767402010),(32,9297424756317645824030),(33,113259361722383),(35,4868360204402311825171508153925664),(38,23575750736072334194630666),(39,9731956782),(41,6126015639875505131857889691025419),(42,13892706350),(43,117661637238967),(44,130869909538296972857040910),(45,113812742193227),(46,16711803063),(47,3689560502618242146321),(48,6287799534733717237346242798993418),(49,118211594543287),(50,127008022913113),(51,12987070831176561827872),(52,111834272426527461632000030),(53,7932536844291819167761),(54,265742616799428630),(55,131953946189870),(63,4612208495361817772064),(65,65289927079803383096459400),(67,130872971697813208642543630),(68,128658364293303),(71,117659959230487),(74,14955579670786459701862723332285382684),(77,25993897523210070901538826),(79,10469253151),(82,14228750536),(84,129208052826167),(85,68727597793372),(86,9298276029016866521177),(88,63140865388218089759947553059124158536),(89,842252847998574622),(92,119311441690777),(95,1012721393541430119660534341646),(96,9298239996919434100767),(98,132504976212001),(99,571990863640075441368765554710),(103,76170960189362133862301728),(105,27202970916779489044348938),(107,896345061081280627361966415919),(108,131956427989023),(109,1085481321059459118),(111,106394622792065170369339424),(112,3189146776342368092355003171307484664834408458),(114,1121524412870746278),(115,126458870415393),(116,127558852731063),(117,16174252062),(118,55500400845644456337817044060641550367),(120,123157785034785),(122,66498631664601462463430801),(127,1288047087694594070),(128,1288047087694594062),(129,1288047087694561294),(130,8523382169133892862102),(133,14564114486),(134,68010157995617108115374222),(135,66193153172863779785138198),(136,66497856896849516015362202),(137,8523382168583398432918),(138,118211393192089),(140,10470228001),(141,871585958248666644077842006032),(142,10470162465),(144,10201727009),(145,58491143595842385560922584426161643552),(146,55315034689386229911437448),(147,1085494518823378977),(149,102266863558702),(151,203424282624101),(152,123709622509772),(157,14905419600110310195234),(158,136901748514988),(160,4766908537160876664929123597410335),(161,1058448728984494237),(162,119861197529271),(163,1121523864993980569),(164,12081004712),(167,255045873156951779398740230154),(168,20771641865699894035115444214281109538),(170,1040445326933696657),(171,1324114369164148775),(172,100616656707630),(173,96768365805614),(174,1121523314097201198),(175,1277980),(177,127008761233577),(178,12282290222),(179,127005875298350),(180,15503515694),(183,71032730839607506269208631),(184,111607611711530),(185,891425031574011810672575840326),(186,517287686287241817771462964808039732551712),(189,1085470326815825966),(191,16107962401),(192,1008854700411584542),(193,9150666051479267893455),(194,13356005718149585920045),(195,132506587021408),(196,15532703494002704834591),(197,53194765430097064021450774),(198,436897548071493664),(199,193140409412957761349448032266),(200,8276094665860160089348510792810521),(202,589421233734336549391709442841101262397458),(204,1053956124741918766),(208,264949393581915285490501992470),(209,10994520702001000833034),(210,2150190451166623591223145204506647),(211,10994736881380184383498),(212,102815948431406),(213,9150666051479267770566),(215,129205167022126),(216,102266125508655),(217,479138343840596640478122039811007288967193),(218,123709622419609),(222,121502545084448),(223,37783396452459542014025760),(225,63140865400595676616466453327700787228),(226,8523328073703642333216),(227,503635517382986469937493116946188775735306),(228,11437526309087281037343),(229,136903762043084),(230,3793263735438554786575352534868118),(231,1058470170803470504),(233,247613398103517349159771635746),(234,118211393020046),(235,47834259308566),(236,109413219287086),(237,16174759991),(238,8080367517457847828522),(239,594254743876049161220111196174),(244,118211392749614),(245,1360113478899417102),(246,1360113478899384334),(247,1360112928808026126),(248,12349530255),(249,97318255845422),(250,97317987409966),(251,94019452526638),(252,916151800548456154392420605982),(253,96768433111086),(254,871580820129416288927610495008),(255,1058448727105191982),(256,96768164479022),(257,93469629595694),(262,68722698330144),(263,7859263348731836309649),(264,247603725700719154157431570448),(265,9150517408498549981230),(266,132503030833198),(267,97318121644078),(268,132503030800430),(269,127558852591662),(270,8892389092256384262289),(271,132503030603822),(272,1135011021960126620),(273,121504424468540),(274,131951059394575),(275,128658364358839),(278,2535566149850188328264132368547871),(280,113811735838766),(281,2515283741154743727621145616498722),(282,16616546745664767841152858179516882954),(285,11289668611578937106450),(290,72544220169029918391623735),(292,1040453024387555530),(293,16711352353),(294,9335106446426121650223),(295,11812552750),(296,121510733349021),(297,2454424131129564483342029243564063),(298,1116995521522630702),(299,131953543487632),(301,136903761952921),(302,416),(303,4192877687674215226488315389636610410433617974),(304,8670987648019868377134),(306,64984374927203939310100506),(307,1058448727910498350),(310,1396146674501828646),(311,1396146674501828630),(312,1396146674501730326),(313,1396146124410372118),(314,2535600812170845502468571661484047),(316,454634856566628982002629350540937854599182),(324,76170222490771708669861967),(327,968387732626915470),(328,208915598712892),(333,118211393019950),(334,299612623036675793368895471647),(339,75263602079690012673384598),(340,139103053611165),(341,1040449725315334286),(342,986402131404865678),(344,74962256289203565623631904),(345,846825948758500339641530048534),(346,118209782366254),(347,47688589949600865666037906261630271520),(348,1013423729169014830),(349,1414163272303001642),(350,11812397102),(351,5030607102133806601611896508637210),(352,9298276029017134923869),(360,139103993020471),(362,114363102060590),(364,132505043869742),(365,1044962122311065646),(366,8375664084310824402990),(371,37782621648639761320222746),(372,2515266397298923014271456770277404),(374,1139535512979595432),(376,100063678767134),(378,4868360204402791571186144018530359),(379,113810863341614),(380,7626485623293390492850671692644386),(382,1058466322848006171),(383,247617327665905495750696239135),(384,74962256185607570994757663),(385,8670987648569691291695),(386,554663031952622188590629380118),(387,9150427327159079993390),(388,1085468126920122414),(389,1121523315976249390),(390,136355616063521),(391,1022662088029581465168818470943),(396,127008761372718),(397,175925887434784),(398,175925887369248),(399,175925618933792),(400,1085496716369961130),(401,8670951602728899674158),(402,1058449279075696686),(403,10551947481160811274251),(404,15089589791725851959306),(406,1058448728715903022),(407,1062978719843835950),(410,871584749544235018415329902624),(411,8302021240248908120221),(412,129205167063086),(413,8302025743848468324497),(414,127007485935662),(417,1135000575055970365),(419,1040432681274720302),(420,1468229558850879559),(421,704545),(422,72844680538322124657705006),(424,8523382168583801094294),(425,986406529787338798),(426,1053958324973297819),(431,252569994738786168058883457056),(435,1121523313157791913),(437,8634116677870652891278),(438,113811266019374),(439,9187559539076192723097),(441,8597025012095827361942),(442,614090803631948683272315519126),(444,127008761372879),(445,1085494518957351078),(447,96768365830190),(449,12765556771658379026443),(451,4612167953621134729247),(452,132506655146030),(453,127008761053230),(455,9298240006267967594703),(459,1053962723690922138),(461,1135036313881763886),(462,1441218405239021600),(463,113811265994798),(464,2454424132036369528499849518071830),(466,15503999127),(468,129205166858286),(469,15100985398),(471,16980508768),(472,138554639351904),(473,1117024664487215150),(474,409870999954382877),(475,8154023894308744527904),(476,1058472918575620142),(477,15089887040847741313058),(478,130306826453197),(479,51509958094007308731010578846201298954),(480,594282251513954080221131391031),(482,127008761307182),(484,132503701921838),(486,1008909123955466270),(487,1504246261309063182),(488,55497297290311987246705503494408912910),(489,1121525514999652398),(490,91282533294879697442947086),(493,968388282987135121),(498,6490952942770394891647141210751006),(502,132502292406318),(503,581888338956181413760757661727),(504,936862535235280942),(505,8670956116773819572270),(506,916146661580637557451898896431),(507,67797768039999964398932169738355474454),(509,14631493775),(510,16644964538),(514,50033685356566),(515,1013431426891784399),(516,12683968544),(518,1085434036555808798),(519,409845160357314579),(520,842273747646120104),(522,6899906535768945041562),(524,389297983337219435691907692157065935110162),(526,856757880895007686586643243027),(529,12470404365078758055954),(532,136901748514997),(533,24831107122),(534,8891875632415068586014),(537,1135039062123954358),(539,1753174),(540,15975443350225244577839),(542,8523238036351483216022),(543,9150666051479267631254),(545,15975272211790069760031),(546,842274297670369430),(548,20771256487534396929599369425507860498),(553,127008761307319),(554,1540279456911474758),(555,1540279456911474710),(557,1540278906820018198),(558,1396182408629755942),(559,986399382491603098),(566,58830448975883),(572,1414163272303001611),(576,15052993577442018426905),(577,132505781616673),(579,1630431714076123171),(580,247615512838154373681889140763),(582,297135835857889432578000748568),(583,127248593081333383692738582),(584,1053962173465280654),(586,6288161063098064325695458599387167),(591,93547158688892175056152168894401340796468004322033696),(593,127558852665527),(594,136901614207129),(595,106390084357094681826557981),(596,1013430326775996573),(597,8080516178031825715357),(601,1558296054712647754),(603,1558296054712582170),(604,1558295504352788506),(605,132505581248657),(612,4612231007314519523353),(615,17594266599438),(616,116562259992721),(618,9335110971468507898056),(621,4612231004013300285469),(623,15052993577442286829597),(627,1013430876934242385),(628,871585957584250580057897762848),(630,16174481441),(634,120410953392282),(635,1139531115805499549),(636,132506654990481),(639,1441245343005392928),(640,1058466322848104590),(642,563013731606028348),(643,7140032177226189398194071995605024),(644,12987052816778052313120),(645,1058466323519627468),(646,123314123386406114666217497),(647,563016481123344475),(648,409868250168680467),(651,413),(655,8892371075658583056529),(657,13208413748962376736809),(660,1585320401054597152),(661,247724370401951767),(662,14497276047),(663,1135043459364593742),(664,127008090284239),(668,194620672491619),(669,1884387),(670,1917155),(675,1121523315238363340),(678,130299309383722),(683,113652235457531251960594505),(691,1080990919330308294),(692,8892389116448727556303),(698,1621353597059530792),(699,1621361843598065704),(700,14631493799),(702,1072086298937728802744458010638),(707,11806974655894640771104),(708,1117020816129196200),(709,72544182717007447456088096),(711,164379270201354),(714,1012672735531866478068896120864),(715,7342497225312352008643822783447050),(719,2535600812172690388554471153336337),(720,130305953980587),(730,37783211994024354503131168),(732,1139543212648317098),(738,8855504637148823773366),(739,76171477274744371341623383),(740,247616118444883924500303011850),(741,1135037413930401964),(742,1135039063399170220),(752,8486484176286729830430),(764,6714970653592272502815),(765,112443752373287389384572978),(769,1751932692922097691),(770,12214255649),(771,503677388511116228506872133475945861709858),(775,8523219964218478682138),(785,1058470170803527726),(789,1837526379173314600),(792,16174022686),(793,424),(801,213857293451274),(804,218255339962378),(805,14315123789751604543522),(806,222653386473482),(807,224852409729034),(808,15089887040847405711394),(809,37783396411922746716946464),(810,3449143),(811,3481903),(812,3514655),(813,3547451),(816,128657693171867),(819,463901001343385614),(821,3318039),(825,3318043),(827,2028481148541439834960613202976797),(828,61964384938171274156474513),(831,1117015865104793657),(832,68722698223645),(833,1040445322906222615),(834,32947139636544433371283490),(835,14794739135668052885538),(836,3579078226799849906202),(837,432),(838,7785300018),(839,3186983),(842,3186987),(845,3350827),(847,247723820377620494),(849,3547439),(850,2069045967446364228017054028128278),(851,3186995),(859,3547447),(861,11437373171306787553311),(865,14020088509750865256508),(866,136355885244595),(872,3547457),(874,15827770336038032629782),(876,32342455257719094366240786),(878,1824012830304206920),(879,1837523629186318408),(881,179772432990218),(882,428),(884,14315123814493904920648),(887,3514703),(889,463918595677175822),(890,7018327808829524591564149137809434),(892,3187027),(894,3318099),(896,794823699591872109683300106262),(897,6125859696912937899834266526113839),(899,3514711),(900,53332220182560),(902,68005435052602008715665439),(903,3514715),(905,10551929453568162258970),(909,3514721),(916,2028456387322359838346022978994186),(917,3449191),(918,3481959),(924,3416427),(925,355810211233259546),(926,3481963),(928,9150512881256066441231),(930,37480722140563735033741346),(935,3449203),(936,3039585),(937,1013393482733314071),(939,487304289940056460222226387314046782455842),(941,100617260548239),(944,360331405596942367),(948,299613227610234533879222730786),(950,203423812059234),(951,30789479956497),(954,3383667),(955,68722698215453),(956,420),(957,53330340937759),(958,463920795304517711),(966,16106922017),(968,1053962723690922011),(980,10551929453568162258958),(981,16712073312),(987,131957099651171),(988,9298240005717673828431),(990,1080987070234214552),(996,57494912166266088324436131545224568858),(1007,53332488683552),(1012,1121523315976560841),(1027,4612231007314721300512),(1031,32989308600346),(1034,977328952593276959),(1041,1139531114798792861),(1042,1441220603993653277),(1043,68009751608732953795108895),(1044,68727597629496),(1045,4612231002364838346784),(1046,563003285842886688),(1047,30225064149929771279728650),(1048,355810211233259542),(1049,66528238829624),(1050,16980033590),(1052,481935743771099215),(1053,118761685901495),(1057,127007553347729),(1061,1747451636638908488),(1067,17594266632214),(1073,10551893412126692425745),(1079,4612208486565724749856),(1080,1824007879146070043),(1081,14020966716625668972576),(1082,1441220608355901472),(1084,2140029502325308669962),(1085,41875712444610676883419977960978317344),(1086,58830784872486),(1087,7785431122),(1088,53332488618016),(1093,747805852612901954708832616486),(1103,14942425704640249831496),(1124,68727597662268),(1126,15053106169082507141192),(1128,14942074387581001416719),(1130,14351814606019314769930),(1143,58830784905258),(1145,3383583),(1146,1040449725315604622),(1147,11437373169657520209951),(1149,26391433527334),(1150,2028377149487147582856308617043978),(1151,1058459725644046478),(1153,56523849355593576647745559),(1154,3449209),(1157,436892599731879950),(1159,57128644878783260614418486),(1163,1116992773346951200),(1164,123159127375905),(1165,30225064172451617707278346),(1166,32989308665882),(1168,66527433523256),(1169,563003285641101341),(1172,50583642456090),(1175,100615380738099),(1177,3758489632),(1179,1441218403963764753),(1180,463919145969901590),(1181,3547423),(1183,11142297321521979711530),(1184,579421831557904806560567574559),(1186,113808983597131),(1188,59380809392170),(1191,792375319070627035314632597536),(1192,9150593986729276547159),(1195,1396148323836420134),(1198,15033565217),(1199,58830449360938),(1201,1013423728900579470),(1202,1396182408629731366),(1207,486447589735653418),(1209,1040445321497026649),(1215,12987070831177367224352),(1216,1630427866859126826),(1217,166029410197518),(1218,614088988361052308435596820512),(1219,37783211944481457986469920),(1221,3383643),(1222,563003285104230429),(1226,1040449725382910154),(1227,1139531116141191322),(1228,1693419988130242616),(1230,4464634531776756580384),(1232,20771398481735502201922978649685114896),(1233,26297162157928485549760538),(1234,76169927396920719559032864),(1235,463901001410535438),(1236,120906233110589793607516210),(1237,11807051246232075108384),(1239,4026990624),(1240,9150593984536427307062),(1242,3416445),(1243,1010265462141132823407404638240),(1244,1135006073687965820),(1245,7870515857365382719099762496520224),(1247,1008872843763195991),(1249,436899746691670033),(1250,15089999657227509891106),(1251,10551749296938616569873),(1256,1035947767908458579),(1259,17531416866987304116437002),(1263,128649773473822),(1264,1053968771675086944),(1265,544988887064903712),(1269,563003285842821152),(1271,86441184830811531334901786),(1274,16174415905),(1276,11878760480),(1279,1058470171944542378),(1280,1053962723422486682),(1281,1711436585998450748),(1282,9298167905233420943390),(1285,1396146123604934675),(1287,102816753819802),(1288,14564376787),(1291,1085496717511073962),(1292,1693419986251063352),(1293,13208332681418425950255),(1294,138555109056542),(1295,58830852251686),(1296,1117021357562339383),(1298,1666400589724663858),(1299,203423811911730),(1300,206724829847640),(1302,136349642858551),(1303,4611951757196500664346),(1307,1139539913039519898),(1308,1837534625711849512),(1310,119861197529238),(1311,1666447868389318759),(1313,11031603344631304355874),(1316,972895731106496535),(1317,3652689537967054798858),(1319,131953879072819),(1321,132505044328590),(1322,481918149437308975),(1323,136351656902713),(1324,1135020363916157006),(1325,1058466323049865370),(1326,131951059410991),(1328,1058469622188712090),(1329,247715023680618510),(1332,792374110107909430037184716818),(1333,100954161428939081547038734),(1334,1349331213576606419231832020547063060069867543),(1335,120410617782426),(1340,30224916589484681816432654),(1344,1058466322915647686),(1345,6715263390866586460175),(1362,1040449725517127830),(1363,12765709902292852490266),(1366,262473513392659557448776220682),(1367,1139539913509298381),(1373,12282306713),(1374,66524144861216),(1377,14497276114),(1378,13960339658),(1392,103371644007166285533864018),(1407,1116992767172804638),(1410,9298240006267967471818),(1412,2028466291749552967052931537059858),(1416,12214796342),(1423,68723436552224),(1433,102816552403098),(1434,123709756661965),(1435,14353233284986947026994),(1436,1085494518957662409),(1437,118761685852343),(1439,127008090284185),(1442,1378133375638200343),(1445,1085496717980950733),(1446,13318999609771288756258),(1449,37783211944482009621430304),(1458,846779546498138282),(1461,1540278906014392339),(1462,1085496717980852429),(1465,127008090284215),(1467,1441220604195176480),(1471,1116992771535577142),(1472,36574286124867380446691360),(1479,972886933268275348),(1481,1666400588180938805),(1484,76473708738656327737770163),(1490,1630397080533745738),(1492,11437373169657520111647),(1496,14315123789751940145186),(1500,14905419600110645796898),(1501,102816485294234),(1502,1139531114798727325),(1504,132503365746742),(1509,132504976588878),(1515,2072606),(1520,76171182131347188388020378),(1521,15503999119),(1522,11806479189566281744401),(1526,120410886193306),(1529,1053965465220816927),(1532,129207784546474),(1533,12322906976431257542726),(1536,1135030261869445181),(1540,1085496717980688557),(1541,65889777844154731103141898),(1542,100954161410918086504693774),(1543,68723436568618),(1548,846779546699481242),(1555,102816753819818),(1557,554660008236426882932139982984),(1561,1080977166776803345),(1566,9150634525731381903510),(1570,1134986279055695888),(1572,1053968768856514614),(1578,481918149437284378),(1584,990912328639144093),(1589,1135026959375114270),(1593,1058466322915647630),(1595,1139513522210095258),(1600,963836847221055518),(1601,1085491219280551951),(1603,1053962173465305230),(1606,927841582420713487),(1612,9298194954321929101383),(1614,1135035757280157795),(1621,1116991675178483832),(1631,124806650757288),(1634,138554572218485),(1638,990912328102273181),(1647,927840490828922958),(1648,8486430115490425069607),(1650,8265123242997524987979),(1656,1035926881885814886),(1663,1008919572671488015),(1665,1121499123901980838),(1666,12618036867212570648598),(1669,32989308706842),(1670,108816532174561988472799270),(1671,136901479940249),(1672,127005942538393),(1677,67133518578305132504567109716080394274),(1680,128657893703713),(1683,123323642009937538569273382),(1684,59485386955573298366970991795922845730),(1686,3383355),(1690,9298276025712023183453),(1692,9298167937122211668057),(1695,1135020366264647741),(1702,12618554831197564493894),(1707,138554572505149),(1710,206716307021912),(1716,96723363809133159824875552),(1727,1117005969499996217),(1732,13208350699117684908079),(1738,131953476337832),(1739,1080990368231252039),(1740,9150512885652569923662),(1744,9298275989428407902297),(1745,9298275991627162722397),(1746,9298086840441269624910),(1747,1135039057962475613),(1752,74962256293718162583183510),(1754,31738066224962816346284066),(1759,102266930913460),(1769,100615582834774),(1772,123159932780577),(1773,1139531116342124698),(1774,126450683093025),(1775,1085487363474038814),(1776,24830951459),(1777,1896084170720559154),(1779,13355924651156800397354),(1780,109416420733248411758051358),(1782,1085481322938507406),(1783,136355616096376),(1786,113259361976353),(1787,14430052505),(1789,113259898847265),(1793,15033663521),(1799,1080990366620311591),(1801,136354475212833),(1803,62262557654456870746898446),(1805,103366957998188231465033759),(1809,12986944727088460570656),(1815,1058466323519627465),(1821,1117021358502240355),(1823,1139513521673158810),(1826,1747464832456163372),(1834,199018785882147),(1845,104580717454789893985386522),(1856,12322780866295170981919),(1857,842273747780182166),(1859,15033630753),(1863,3506223),(1865,1135030266030170142),(1868,14363025557),(1871,113813212414094),(1873,12987052816778924843040),(1875,1139531116678127770),(1876,136901748514985),(1886,4026925088),(1888,136351656124446),(1889,136355549462585),(1891,9298140911124588765262),(1892,1080977163420950543),(1893,131955220144143),(1894,12618036865563303231567),(1895,66498484090639526938230929),(1899,136349642858526),(1903,136904701304985),(1907,1612345298024603689),(1910,1053962173465026702),(1911,91277847448039477437923375),(1913,1085496716705767622),(1916,1013424829015400495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2501434 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c685847900c1 0x3c3c687f705ae 0x153c1e08237008e 0x196c35b82d10152) (w 0x16aa023c3f30d16 0x10e20bbc3930362 0x24643c68813032a 0x10ac20f8027001e)) (q (w 0xb441e082370bd6 0x1d3c345865b0a6a 0x5bc02381770ef2 0xb442e682f5086e) (w 0x16aa023c00d0c76 0x11c1c8816f048a 0x1d3c52785ea82ef 0x5dc1de84130ef2))) (q (q (w 0x11c0b7853504c6 0xa2023c00d0c76 0x10ca014c2d10b1a 0x11c0b7c2d104c6) (w 0xa2023c00d0c76 0x14a2014c86907e6 0x11bc1f183f50ea2 0xe4c29889950492)) (q (w 0x5dc0a0843682ef 0xc0c29a8869046e 0x2a4014816f1182 0x9c006863b1002) (w 0x2ab2014c00d0c76 0x2540168285050e 0x1fe416b8c0f123a 0xd2c2c6800f0fce)))) (q (q (q (w 0x25608b811f095e 0x10ac15d8135038d 0xc4c142828708f2 0x1de4020865b0e9e) (w 0x163408b80950d16 0x3c446082370696 0x11c0db82d10a9e 0x3431d80a90052)) (q (w 0x3431d816e8053 0x36006863d0052 0xd4c00981cb08c9 0xff4009c1e906b2) (w 0x10631a83fc8053 0x8d429b81850bf5 0x32c03082850eaa 0x1ea438988f70c06))) (q (q (w 0x1a2c35b893b012e 0x8dc215825d0e72 0x303c4a787790e9e 0x237447588010b16) (w 0x145c36380cf1036 0x10411b868b0d6e 0x34014843710d2 0xa601383fd0c02)) (q (w 0x10401482630181 0x32c03640299002 0x25c35d8133077e 0x8dc1a5868b0d6e) (w 0x97439c81851002 0x14dc2f5841f0bce 0xd2c11b87790e9e 0x11c020800e808f))))) (q (q (q (q (w 0xa469080e701e2 0x10631c8029801a 0x2872023c7b711b9 0x8c0fc40618046) (w 0x3402087790e9e 0x26a2014c0290c7a 0x10636c86870472 0x255a036c00d11c5)) (q (w 0x29540a98eef0622 0x21a403688dd046e 0xa434586b70d46 0xa400f88008053) (w 0xe2a036c635003f 0x14f44758b1f040a 0x21a4006806d0052 0x18f400f402982fe))) (q (q (w 0x8b4471401f8052 0x2004215881b11d6 0x1d3c0368869046e 0x36006801f0ef2) (w 0x13ec6ed8e9901dd 0xd5c74f8546803f 0x1b65a685768053 0x2560cb8207127d)) (q (w 0xc6c49982e10ead 0x1de439585170d8e 0x3061438d288153 0x32065c9c50c55) (w 0x33e428800d83b6 0x8c00681990fd5 0x33c02e83fc81e3 0x33c01287ea819f)))) (q (q (q (w 0xbf43fa4025801a 0x18dc402882d145e 0x80c23b82050326 0x59421b823100aa) (w 0x200c01280cf0536 0x8c31880230fda 0x3c4067863b019e 0x3a4a078c0cf0c76)) (q (w 0x18fc010411f8c7e 0x3c430280cf0267 0x7f46ef40cf801a 0x200c0ea84371d46) (w 0x343f586e50e36 0x8c1fe863f0fee 0x1e145f280ea81e3 0x1b1c3f680f100a2))) (q (q (w 0x8c1fe80cf0a2e 0xf8c0b88ac481e3 0x1fdc0ea843713c6 0x200c1fe87fd0c7e) (w 0x1ffc0ce800d0fd6 0x8c3f680cf01e2 0xec02883d48283 0x1a2c35180f10282)) (q (w 0xff2028c023019e 0x3402886050266 0x1c0c1be898080a3 0x4ce0ce8357132a) (w 0xcfc1a780d708a9 0x14f41af87030fea 0x1c1c3fc854f0786 0x1ce434586a30dca)))))) (q (q (q (q (q (w 0x1c241f187ff04ba 0xfdc00080d081af 0x1dc328866b0ce6 0x315410382091772) (w 0x303c4bf892310ea 0x201416b8b1f0992 0xf8c099843701ae 0x1c6c36386a30e72)) (q (w 0x9740e287090e0e 0x1f9c37285170d16 0x3c43ff819d0ff2 0x25cc00680cf0fda) (w 0x18c4011880300a2 0x1fac01080231002 0xff431f8023001a 0x6ac1fc83de8003))) (q (q (w 0x9402e800080a3 0xff2012c0270003 0x36fa012c0250c7a 0x41c04e801b024a) (w 0xa94701800d0c0a 0x9400686051d0e 0x9e1fe863d07fa 0x941fe863d12b9)) (q (w 0x33e3c687aa804b 0x902012c0270049 0x27400d827d024a 0x34302810702d6) (w 0x2760b283ec804f 0x280c068c89f1771 0x35e58f887505ae 0x34011809d0fd5)))) (q (q (q (w 0x18dc01240f1804a 0x1dac28480d7100a 0x3a3c696871b0d8e 0x1f9c3f6880301e2) (w 0x1fdc00087f10ff2 0x35e01280230c7e 0x8c006812b0fd5 0x3b5c5bb80ea81e3)) (q (w 0x9428b86c701e2 0x74a075c0230fda 0xa5c169848508fe 0x242c75e81810526) (w 0x1fe43f388030ede 0x1fc43fb83e90416 0x1fb400087850086 0x94075863f0046))) (q (q (w 0x2744fa40d781ae 0x3401187eb004a 0xbc40740eb81ae 0x1240f586f3062a) (w 0x26433480030336 0x1c1c3518ecd00ea 0x34747868b1272 0x200c3fb84770696)) (q (w 0x43f887e70fda 0x1ff407580d70696 0x9431f80a70046 0x606b802509da) (w 0x94419863700c1 0x36011880308ee 0xd2c0068283004d 0x8c4ae87f71c06))))) (q (q (q (q (w 0x406b80250c7e 0x601280d709da 0x6000863b0049 0x278a006c0670321) (w 0x223c3ce802387d2 0x1b745dc402591ca 0x239c64c887c804f 0xa24470406191c2)) (q (w 0x29e15780008133 0x145c3638ec30b0d 0x2ef470180d78002 0x40d7853b0736) (w 0x1be037800081d7 0x14ec31140eb81d6 0xf4a078c0010726 0x3ae00080eb0a76))) (q (q (w 0x257c1d182df0e89 0x25241ce812585c6 0x1f8447180470a46 0x214440d88dd11d2) (w 0x18cc39685170d8e 0x1b142e2862e8257 0x208c27d8ddb132e 0x4ce00080d505e6)) (q (w 0x64c075861b0256 0x376c2d08b988283 0xbcc27b882309f6 0x4ac0b7c00101aa) (w 0x64c075861b0282 0x380c099816e8283 0x13fa099c0eb0282 0x145c36381419d86)))) (q (q (q (w 0x380c0a041779c06 0x145c3638133177a 0x2099c6410002 0x18d409941419666) (w 0x23740b88bec8303 0x64c06a801302e3 0x14dc47040138002 0x26ec05e8642830b)) (q (w 0x369c6ab82e708da 0x233c47580470fc2 0x145c3b586c71036 0x3ac47188010026) (w 0x230406781810266 0x8f400040138266 0x6561758000817b 0x20ccc1ad0001))) (q (q (w 0x354000419b835e 0x676162800081ab 0x20d6c2c70001 0xb2400041af8596) (w 0x6de17980008363 0x69a0e2c2cd0001 0x29c11d41a7814e 0x68e05381a2838f)) (q (w 0x20d4c1a90001 0xbbc00041d38586 0x7e6487800083b7 0x20fecbe10001) (w 0x29c43c422d849a 0x8d660c80008463 0x2d1211bc2610001 0x99c000423b814e))))))) (q (q (q (q (q (q (w 0x9066308000847b 0x2122cbbd0001 0x309c0004249941e 0x9862088000849b) (w 0x222a133c4150001 0x10f4000427d814e 0xabe22280008513 0x215dcc770001)) (q (w 0x29c17442c385ba 0xb1e0538c0a858b 0x2069c0a701a5 0x3334000421d843a) (w 0xb2e5b280008593 0x2166c3230001 0xcb400042d1864a 0xb5e255800085a7))) (q (q (w 0x216ec32f0001 0x161c00042df8672 0xba6176800085c7 0x2175cea90001) (w 0xd3400042ed9a06 0xbce604800085df 0x217ace830001 0xdcc00040b38166)) (q (w 0xc0e05389d685fb 0x218ac39b0001 0x39400041cd839a 0x15e02b800081cb) (w 0x20bdc17b0001 0xee400043238752 0xcb60538418864b 0x2183c3070001)))) (q (q (q (w 0x954000432f9776 0x84e109800084ab 0x2088c1110001 0x12a400043398792) (w 0xd3e1e68000869b 0x21afc4290001 0x7fc000413d827a 0xdce71f800083ff)) (q (w 0x165a0a1c1430001 0x29c534439b814e 0xee61f780008753 0x692000c9030001) (w 0x3ac47140a7814e 0x220406989ee834b 0xb240ee84cd0472 0x24ec25780dd01aa))) (q (q (w 0x257c1c2837d0d16 0x270c143821081bb 0x369c4d5882510e6 0x25242d980dd0fc2) (w 0x224446e88eb008e 0x1b1c428881b119e 0x230440085170ed6 0x64c07581a50302)) (q (w 0x4e09980cf0026 0x1cc03a8c490bd5 0x3540a040dd8122 0x23ac17387e081d7) (w 0x35440d88cf1182 0x4c31a81410176 0x4e09980cf0266 0x214c42a84a70f99))))) (q (q (q (q (w 0x60610b837e8267 0x212442a82e70f99 0xa6c02b41a59012 0x4e03780128423) (w 0x24ec01d81011001 0x564176429b8d16 0xf8c0de41598546 0xd6421283df098a)) (q (w 0xdb610c836c837b 0xe7451088ef11bd 0x1c540998aff0ef6 0x65421b85170d8e) (w 0x18dc0de836d0292 0xab41be838d014a 0x4c19c805514a6 0x6c4167819b0326))) (q (q (w 0xdfe33f89ae86db 0x200c46f8e1b1125 0x10dc57089b108ee 0x14b41ce810a877b) (w 0x52410c815b04aa 0x145c36382cf032a 0x17921dfc3390362 0xf06624885516fe)) (q (w 0x252403589a10ef5 0x239444988ed0eee 0xe74469880311be 0x64c0a4824302be) (w 0x66c28b86c7059e 0x1ac09f82fa80d7 0xef431b83bf0782 0x1de4383874f1bc2)))) (q (q (q (w 0xdb450084130dca 0xce40d882cf06fe 0x215a035c19b0026 0x1c24502846f1492) (w 0x2941ef842507c6 0xd4e02a835306b2 0x1f9c3fc82e71009 0xdb6389815f05cf)) (q (w 0x24ec1a984370266 0x294c28b868b0e2a 0xdfa099c01300aa 0x4c31b81331802) (w 0xd4e31b80128267 0x1ff450e8a3f0ffd 0x10dc237810108d2 0x141c4d2803b0022))) (q (q (w 0x8640c0815b057a 0x1a2c49d85170e2a 0x4020adc7790e9e 0xc7c55e8ec10e82) (w 0x17720c0c205043e 0xf8c47088e70a9a 0x11aa1dfc7091246 0xefc237852d03b2)) (q (w 0xaf40cd8193187a 0x10dc38982e683b3 0x6940c0815f03b2 0x1b1c009835302b6) (w 0x4cc345893b0a2e 0x56e0cd80bb01aa 0x252441285230249 0x19fc4f0837f0fb2)))))) (q (q (q (q (q (w 0x230c45e8813117e 0x1b1c396815b108e 0x1ac06a85170c66 0x62a035c19b0326) (w 0x6f40524125812e 0x23920adc2ad071a 0x62e4f1833511de 0x2d476088151891)) (q (w 0x2c48b831f130a 0x17741ef8205067e 0x1c540c583e305aa 0x66c0c985170d8e) (w 0x8d40ad843700aa 0xdf409f858904b2 0x74c52986370b96 0xab41c6819b047e))) (q (q (w 0xce4035819d00aa 0x27840ee400b8026 0x38ec46f40b5917e 0x17bc64e88e0827f) (w 0x1d3c2f58637027e 0x280420987790d1a 0x64c00980b50016 0x1ac0ce822b0336)) (q (w 0x1ae17485b88017 0x211a0adc6d10639 0x6040d2418b8302 0x1b1c32c818b0c6e) (w 0x93c09985170dca 0x4c0a080bb01aa 0x3ac701400b8016 0x1db450040eb8336)))) (q (q (q (w 0x1d3c00782d90bde 0x384c29b87790c6e 0x39c4ae8e0301aa 0x4c00580eb1a42) (w 0x231404c88948017 0x2c31d80128133 0x24ec1b681a48017 0x1a2c0ad8c010d16)) (q (w 0xc8c0b2827681d7 0x6b403582fb049a 0xb5c127821504c2 0x2a035c19b0612) (w 0x11bc27441338422 0x95429680b5144a 0xad41f682010456 0x1d3c28b871502ca))) (q (q (w 0x64c31b863b0ef2 0xe5c0358a010826 0x5940fd40b580d6 0x10240d840b5816a) (w 0x81410a821904c2 0x17bc43f40b5816a 0x280431b8413001e 0x384c69080e70a6e)) (q (w 0x1ac31d8133016a 0xa02035c00b0026 0x93c0ce8165057a 0x73205ac00b00d6) (w 0x1c5409185071ba6 0x1ddc3ec41238a2e 0xb3c0d641338fee 0x26409989f90246))))) (q (q (q (q (w 0x86413082b506a6 0x2d41028215043e 0x59410880d51c06 0x2c009863b00d6) (w 0xb4431682dc8017 0x3bb41cf40138a76 0x2c009806b80aa 0x35342378b8e8133)) (q (w 0xd6411f843704b2 0x3af414182cf0362 0x1c1c3688917063e 0xcfc102868b0dca) (w 0x4c04c81f30922 0xaa408840b58016 0x2d40838e03036e 0x4c04c81f3190e))) (q (q (w 0x6dc0bb40138016 0x4aa009c013035e 0x200204cc61b036e 0x2d621b8851024a) (w 0x48e1fd85790401 0x2640d8822b016a 0x4c29d82370326 0x3b0c18f40998016)) (q (w 0x1a2c3688099040a 0x39c6f38dd88133 0x64c04c8d211232 0x4c11b86330e7a) (w 0x4e0a0800b0a76 0x190204cc39d10a1 0x8ac0d840138026 0x49616781ae816b)))) (q (q (q (w 0x21143e681f90ced 0xe7457f88091092 0x1a2c36882cf036e 0x2af4102806a8257) (w 0x56e0cd88510267 0x1244000833f10f9 0x237c42988e510ae 0x2c0ad880304aa)) (q (w 0x66c009819d0176 0x353434489508003 0x2c02a8491067e 0x66c37287070176) (w 0x600980010696 0x12dc1f884cd01e9 0x95c12c88b3002e 0xb340d682cb05ee))) (q (q (w 0x1b94095870f05be 0xc542d6837d0426 0x3bb200bc0bb0a76 0x5c12782f703ea) (w 0x5e00080130016 0x376440080970809 0xd2c23b86050696 0x2c00080170426)) (q (w 0x21146f388408003 0x379c4484017909a 0x3d647188dd1166 0x18cc39e81930336) (w 0x80a095c0010016 0x40421b803b0af2 0x1c3c345893b0f92 0x2af43f5415b8dca)))))))) (q (q (q (q (q (q (q (w 0x93c102815b02ef 0x8dc09580bb11d2 0x2c00980010a76 0x4ae20d88b28027) (w 0xd2c3728707077a 0x2c0008013000e 0x14ec11b40019182 0x60609581d68027)) (q (w 0x1ea401d8491067e 0x62e345893b012e 0x5ca0cec6350001 0x23540c781738e5e) (w 0x190c19f8172834b 0x694267803b0922 0x23ac4f5882d06ca 0x233c46e8851008e))) (q (q (w 0x180406480cd1036 0xc54319872d0786 0x7a20b9c8b30a76 0x24ec0b980ff010a) (w 0x62c42841738d16 0x14ec18a8173086e 0x674000800b1002 0x22441cd88e28003)) (q (w 0x99406480cd008e 0x18cc39e853b062a 0x12cc1e3804c82e7 0x106c3d480c9019a) (w 0x4d40b984370f92 0x27ac2698c3301ea 0x1c3c39e88eb1166 0x1b9431988511276)))) (q (q (q (w 0x14ec40083150d16 0x2ec01d81fe809b 0x1320b9c0ff0206 0x6005819d0002) (w 0x23040008117069d 0x182c27081508003 0xb844da89050c4a 0x1fc36486cb05ca)) (q (w 0x22dc2f7828b05c6 0x1364228811115e 0x2ec23483d703fd 0xdf425984b70826) (w 0x62e0cd814082a3 0xec1ac85d507bd 0x62c05d8101049e 0xee4363843711e6))) (q (q (w 0x62e0cd828b05c6 0x262c0b9808502a1 0x1dc43b584371276 0x16d4312846f08ee) (w 0x21520a8c5ef09a6 0x16bc02681510316 0x18dc29d85a70b5a 0x2c000819b0426)) (q (w 0x3b0436883e4809b 0x28742d786250ee2 0x66c109853b0b4e 0x31ac31b88050fd6) (w 0x2c0008637009a 0x1da2026c0010c76 0x189430584d909ae 0xb9417089b5120a))))) (q (q (q (q (w 0xb8c03f86c90d96 0x169c2f785af0cfe 0x231440988bd0a76 0x66c10988a90c6e) (w 0x2c000804d0c76 0x13406d895c809b 0x2c009819b0002 0x1fe31b8000809b)) (q (w 0x27142ab88cd1101 0x14dc2f789370b3e 0x22dc3c98abd073a 0x204445588af1162) (w 0x1d7434586d1116a 0x36e319872d0a2e 0x64c4f5894512bd 0x84c476813f11ca))) (q (q (w 0xb6406d813304aa 0x2c026807f0002 0x21d449b865081b7 0x121423f86df0da2) (w 0x27ac1f5868b0b66 0x21543c4850f105a 0x21244278853108a 0x416c80db1012)) (q (w 0x18ec005804d00fe 0x4cc46140db8002 0x2c06d863b108e 0xb644ae8001009a) (w 0x148c4e240db8002 0x22dc1ce85370062 0x204445588af1162 0x1b444228885116a)))) (q (q (q (w 0x1cb428b87150d16 0x48c21b41338c66 0xa2c55e82050886 0x10841cd41518d16) (w 0x239409f8839064e 0x24ec0a88d351126 0x4cc319873d0d16 0x6ec34d81a282a3)) (q (w 0x5c19380310a0a 0x214c420885516fe 0x4cc0a88849109e 0x145c38a868b1276) (w 0x165200bc6330e7a 0x1fc44ef80310a46 0x1fe43fe8803100a 0x1c5400b87eb0fce))) (q (q (w 0x1fc319872d0a2e 0x5e02680db0016 0xc9c0e082311bcd 0x144449d873d157a) (w 0xdfc672868b0c66 0x22a444388bf1186 0x5c42387f7117a 0x18ec02680db0016)) (q (w 0x25c36a40018002 0x257448c80b30dca 0xd2c30280e71bb2 0x600580db0002) (w 0x14ec11b80178422 0x94450404d8016 0x1e4c0118896804b 0x11dc17f4023910a)))))) (q (q (q (q (q (w 0x36e406888300ff 0x1b7c37484171071 0x1424288864f0c86 0xe042438e23064e) (w 0x4bc012802301b6 0x145c38a868b1276 0x1de43a786330e7a 0x48c10c82608047)) (q (w 0x1782012c17b056a 0x27401280231902 0x64c0b282028047 0x22d444988e51bce) (w 0x18cc39e825511be 0x2744ae8022804b 0x4005806f004a 0xe6a011c017009a))) (q (q (w 0xa741a58511064e 0x230c4f08ce5110e 0x22e440988a9117e 0x1cf401187f7117a) (w 0x5c34586331276 0x1ba005c00b009a 0x6000800b0c76 0x7dc0a4829f05d9)) (q (w 0x522005c1590352 0x131200bc19503b6 0xd641ef810d080e 0x8c0b888e28047) (w 0x1540a081930c7e 0x612011c00101e2 0x6c411581dd144a 0x238c4748099059e)))) (q (q (q (w 0x1de43a785170d8e 0x280420986390c7e 0x8c0a081930336 0x18e418a40238002) (w 0x2af41d540258a76 0x94035820511d2 0x431f80010046 0x1cf40c980f4809b)) (q (w 0x1ff2035c0250c66 0x18fc035409d9bd2 0x8e0008023009a 0x262026ceed05ed) (w 0x145c3638307024a 0x8e000863f0046 0x11a2035c1771005 0x10dc24b8359021a))) (q (q (w 0x215c04287130ea6 0x200404cc6e50cb2 0x2ec000805510a2 0xd6424840db8046) (w 0x404389803b086e 0x214437286590176 0x8c06d88010336 0x20a06dc0010c7e)) (q (w 0x125c3cf801b025a 0x215c43180850ea6 0x1c4c21b86e50cb2 0x196442888911002) (w 0x35431f80838dca 0x36c01180bb0002 0x18cc39e80f481e3 0x66c06d80f10c7e))))) (q (q (q (q (w 0x214206dc0010326 0x1964080803b0132 0x431f88010dca 0x204cc0230176) (w 0x35404c80bb0106 0x20e000863f0046 0x132012c0250001 0x4012863f0536)) (q (w 0x20c06d80230176 0x2ec009815a809b 0x20c02680db0046 0x4e000863f1002) (w 0x1600280090479 0xbc440288250f8d 0x85c09040239006 0x76c1618cbf015e))) (q (q (w 0x136083819501c6 0x502041c00702e1 0x18fc47180830326 0xcfc02a84908107) (w 0x25c20d870708b6 0xd2c40088b30dca 0x20c02ac63f0c0a 0x20e0008013004a)) (q (w 0xcea034c1c900d1 0x4740da82b9097a 0x459a80d50232 0x4c012808300aa) (w 0x1c1cb40558002 0x20e01280550026 0x22cc6f3838711c1 0x18e431f88e31122)))) (q (q (q (w 0x4c1a58001013a 0x9402a86330e7a 0x8ac03440998106 0x2640c98307038a) (w 0x4c302834b0106 0x1de43a7868b0d6e 0x4240594069804a 0x20e06a815f023a)) (q (w 0x4ac04b8d9703ad 0x2ec31f80831cd6 0x4372870f00d2 0x15400986050696) (w 0x1bc000863d004a 0x75a000c0010c7e 0x25444d8841b012e 0x1b9438384371a9a))) (q (q (w 0x14f41d980008027 0x211a02ac19b004b 0x1540a04069892a 0x418c83968107) (w 0x210204cc19b0a7a 0xe2204ec8551282 0x404180b38a7a 0x2ca041c1410336)) (q (w 0x15600080550336 0x2ce02a833d0001 0x86a012c0d70049 0x5a410180110bb2) (w 0x402a8025049e 0x95c02682ca804b 0x93c1928323000a 0x1600080d5046e))))))) (q (q (q (q (q (q (w 0x400283250239 0x2cc01280550106 0x1429e83b2800b 0x87c12740058002) (w 0x154012800513ea 0xdea012c06f000b 0xbbc10a83470586 0x940b3805503f6)) (q (w 0x9ba002c001000a 0x178c09d80fd050e 0xf426988711072 0x25bc5fd85b314d6) (w 0x23ac459838112be 0x206c46788e31122 0x230437786b710a2 0x64c372868b1002))) (q (q (w 0x25c0c040258336 0x10dc19f8801013a 0xf1418c856d0132 0x4002863502d2) (w 0x3aa01ec19b0a7a 0xc641c58437040a 0x66c29e863501aa 0x401e863d0176)) (q (w 0xcfc012403d800a 0x18d40b483c50ada 0x14f418581490486 0x18f401e81a90336) (w 0x2ba012c0050002 0x129400d807d074a 0x41c7018e8712ba 0xc2c0a4863d004a)))) (q (q (q (w 0x40cd81a90a7a 0x744165401b800a 0x440ae822904ae 0x5a410181fb009e) (w 0x18ec00080050036 0x99c1104011800a 0xb6a00dc2d305a2 0x7ec00d853d01ca)) (q (w 0xd4005863502b2 0x140b382ed053e 0xa6a00dc0110002 0x6c05d82a50496) (w 0x14176829f006a 0x6e000801102ce 0x7ec00d82150291 0xbb414f80350016))) (q (q (w 0x14008816702b2 0x3b0c5d440018002 0xac2002c8011c1e 0x46400800b8602) (w 0x441a580050c09 0x6e00087790caa 0x9626780a70201 0x1de401ac6550009)) (q (w 0x290c13e403d8c0a 0x13e31a801a809b 0x156117828504d9 0x2ee475e82e504f9) (w 0x144432488d10d2e 0x23fc4598b0506fa 0xec7658045071e 0x1e7c475858d004a))))) (q (q (q (q (w 0x233c400881b00be 0x2a2037c6330cae 0x11c47180950182 0x195402a806f0107) (w 0x1de432c86570e5a 0x23ac7078e8f0c66 0x206c467885111ba 0x1804000853b009e)) (q (w 0x18f4690404f8036 0x6c067804e812b 0x7e0db801e8037 0x2ee44b2823911a1) (w 0x13e40c88e51196 0xdf411983e11019 0x287c4af833f0a82 0x12c027853710fa))) (q (q (w 0x195c333893f0076 0x1de432a80550c66 0x287c2a086d8809f 0x269c01280dd0412) (w 0x1d3c3728659099e 0x4d43bc865500aa 0x234c09f86068133 0x24cc75e8abd0376)) (q (w 0x13c09a809903c6 0x1de43a786330e5a 0x79c0f08058809f 0x1aa41d485e68133) (w 0x1b64001809b0be6 0x27631b801a8007 0x257c1d186431c89 0x23545d840a79292)))) (q (q (q (w 0x9402a8271008a 0x207c46b828b157a 0x1954372865911da 0x92054c1530ef2) (w 0x195c37286591306 0x4e413a40258c66 0xcfc2ad855d0a82 0x1cb40428091051e)) (q (w 0x9c401d81530c66 0x54c2c680250516 0x2be00087790caa 0x2af45d888d504e1) (w 0x35fc444880d00aa 0x11402587790caa 0x10dc1458ba88167 0x1de432a80b3015e))) (q (q (w 0x9404e80a902a6 0x832057c0010b1a 0x15744688a4b1772 0xf7c1be833f0a22) (w 0x140420188b507ba 0x224c3d0805502da 0x2bc469881d1956 0xec0258045007e)) (q (w 0x40a980a9004a 0x14ec179858d013a 0x1954319872d0036 0xda406540af8ef2) (w 0x5b4060c8290c16 0x33c42f7828b073a 0x205c46388df11c2 0x145c363875d015e)))))) (q (q (q (q (q (w 0x14ec00d82f3013a 0x1d74060839c815f 0x2592060c28b0d8e 0x1de41678655016a) (w 0x200c1788153135e 0x2be00080af0ffa 0x21147408a5b1afd 0x1554438802f0c16)) (q (w 0x2124404814f0aa6 0xb40d340d790a6 0x179c20980d703de 0x1a5435381c70d1a) (w 0x1c41038bb91762 0x1634267810100b2 0x196434588491012 0x145c3ae86e50dde))) (q (q (w 0x1de43a786330cae 0xf741be851081af 0x9d42808403108a 0x21d406b803b191a) (w 0x145c02f86c70f12 0x1fac42a885316fe 0x2bc4048849109a 0x2be04e801b0002)) (q (w 0x67c0cb88fd0341 0x14dc43e85230466 0x1cb440f88d711ce 0x19540a9845d0c66) (w 0x150409d40db8ef2 0x14dc6c4864d0a46 0x9406e819f032e 0x195c26789830cce)))) (q (q (q (w 0x11743a786330e5a 0x38e3bc865502a6 0x5e40cf864f1a4d 0x133c4d3866701ba) (w 0x54c2ac87790e9e 0x108a075c6330e5a 0x1cbc39986f910e2 0x1a3421783690aea)) (q (w 0x9a413588290c16 0x17bc28b875d029a 0xa340bc860a81e3 0x11740f681ef0db2) (w 0x266413a40f181e2 0x145c3ae80dd0516 0x38c2f787790e9e 0xa2c138826d026e))) (q (q (w 0x54c3bc865501b6 0x12c6f6889281b7 0x3ac3d0833f0076 0x4fc472805f1436) (w 0x1cb406d88d3103a 0x82406040db8c66 0x237c47085ef157a 0x145c06d8817118e)) (q (w 0xac41740e38002 0x199c4a4895f0b66 0x179c22e82390db2 0x20144ef81530a46) (w 0x1ff450e88030ffe 0x1cb407187e70ff2 0x1de43a786550c66 0xeb42e4402b8002))))) (q (q (q (q (w 0xc0c12388c90c4e 0x1964080846d00f6 0x1d3c2f3876b0dca 0x18cc39685570ef2) (w 0x2322071c5170eba 0x193c4238247119a 0x38c022863f0606 0x213c2f3855700f6)) (q (w 0x2154624885316fe 0x212442687eb0782 0x1cb43a7802b1012 0x145c31987790eba) (w 0x27400d8001015e 0x320c201811a80f7 0x428083df07c6 0x65c036409d8076))) (q (q (w 0x1b64d3866702f2 0xd8c0bc864f1471 0x2be43e8a1f03da 0x1ee00d863b00f5) (w 0x4a075c317134d 0x18fc28083df067e 0xec02580c50806 0x9c400389f501d6)) (q (w 0xd2c04b87790caa 0x18ec302800102a6 0x61a07ac01b00f6 0x6c07a810d9bba) (w 0x3b9c68640f580f6 0x18ec51085370516 0x8e407588d10e66 0x54c1388273026e)))) (q (q (q (w 0x1cb41a58605012e 0x43bc86550c66 0x1ec00d80f5021a 0xbc4216863081d7) (w 0x3ac31d834b1006 0xcba00dc01b00f6 0x45452b407b8326 0x8ac158826d155e)) (q (w 0x195400d853b0576 0x3ae00081530ef2 0x19540758005086d 0x18d446e80010ef2) (w 0x19640a9806e800b 0x14ec00288dd0dca 0x2144000801b0486 0x1be1b1818e800b))) (q (q (w 0x23aa005c6350015 0x180440d88cf0106 0x90c0a9800b0022 0x2374319872d0cae) (w 0x400288511002 0x54c47d40058036 0x18cc32b81ea8017 0x20e31d80048023)) (q (w 0x3ae016858f034d 0x3d60418abd11bd 0x3d410485170181 0x205c00088e10bde) (w 0x18dc04188df118e 0x234c02640f5800a 0x3af455e828705ca 0x54c00581351266))))))))) (q (q (q (q (q (q (q (q (w 0x163405486330cae 0x244505404d8002 0x2740598892822b 0x454525855d067e) (w 0x20c0268209040e 0x940258045007e 0x1634002801b0486 0x1cb4372871b02a6)) (q (w 0x3d43bc86550c66 0x1ec005404d8002 0x25940ca80b480f7 0x13404188030046) (w 0x145c36381530036 0x407a87790caa 0x2112026c0050c6e 0xec64681bf0a02))) (q (q (w 0x90c1d580d7108e 0x43f588490b1a 0x20c42a8b7f10a6 0x18dc026884d0036) (w 0x18ec015404d800a 0x1431b804d000a 0x65c06e814e8057 0x440f684cf033e)) (q (w 0x1de43a786330cae 0xdf45d2832e8107 0x3234541840307ba 0x1fac319873d0076) (w 0x2dfc07140b5909e 0x2d431d88530782 0x20243bc874f10aa 0x31243f5884d1092)))) (q (q (q (w 0x26443e40b5909e 0xf7c1be833f0b3a 0x3234541840307ba 0x1a2c12180830076) (w 0x213442486330e7a 0x20e4278c490fd6 0x40406e846d0c99 0x1d3c3728659099e)) (q (w 0x8cc2ae40998ef2 0x2ee404c81e503c6 0x213c05a861b0106 0x212442687eb1892) (w 0x18cc396802b1012 0x90c0008005009a 0x1ec08640058036 0x6c00286050002))) (q (q (w 0x195418b8ba88057 0x408681530ef2 0x13600286050696 0x200c33c825b054d) (w 0x380c216819500fa 0x214047863f0fee 0x1de43c2865504e2 0x1ff40a9820b062e)) (q (w 0x41c00d8001009a 0x14302834b000e 0x33c01a401b8056 0x14302834b0ef2) (w 0x25fa002c0010036 0x19ec4da84d302ea 0xc7a015c8f30e2a 0xa2c30580c102f2))))) (q (q (q (q (w 0x1b1c31d88df0bde 0x40433e88f3120a 0x2ec47088c7102e 0x27444d14035800a) (w 0x13425d8436809b 0x100c63983df067e 0xd401d803f0f36 0x2ec000873b111a)) (q (w 0x17bc0604035800a 0x1e5c13a87a0809b 0x224a03dc03f0f0e 0x222440682750c76) (w 0x18fc37a407d912a 0x9d45d888b51266 0x286c09c853f11aa 0xf7c1ee833f06fa))) (q (q (w 0x15403d840318e6 0xec0a9863b0152 0x1c3c2c68025008a 0x1954319872d1d1e) (w 0x442b80910ef2 0x9442b809100fa 0x2ec000873b006a 0x12da012c58d000a)) (q (w 0xd61be87f5023e 0x1405d85ad13fe 0xd41ee407b8a76 0xec3c2840318e6) (w 0x64c00586670416 0x1405d800100f6 0x18ec011400b8ffa 0x2fe42d6839501aa)))) (q (q (q (w 0x14ec00286670326 0x1c3c00585170d8e 0x9400087fd1d1e 0xd611c864c8047) (w 0x1ac7608bb904da 0x1fc401180490c76 0x1c3c32a80550016 0x1ff40a98e8f0ef2)) (q (w 0x401287e70ff2 0xdf45538bc08017 0xec63983dd108a 0x196438784030202) (w 0x17c74788410f12 0x21243f588550e76 0x2ec000800b1012 0xe3c51e400b800a))) (q (q (w 0x1c4c21b8857010a 0x405d8e8f0cb2 0x2ec29d81011d96 0x2c7478659000a) (w 0x214400588010002 0x18d4180400b8016 0x400586370047 0x1b9432c81011d96)) (q (w 0x1405d80010c6e 0x2e0058bd70016 0x11c50d806f0ab1 0x54c319872d1036) (w 0x237425d879a804b 0x271c39d8049911a 0x2ec37286590002 0x1bc31d80da80df)))))) (q (q (q (q (q (w 0x1b9432c8713086e 0x14000800b0176 0x11421b806f004a 0x1cec42b81010e26) (w 0x1b9432c80050176 0x1b62012c0010016 0x17bc29185e70472 0x1d3c5c9866700da)) (q (w 0x54c43e83630ef2 0x1be319872d1b12 0xd541cc82411409 0x1ee1f183ff0cc2) (w 0x1be3fc87e700dd 0xf8474f807b07bd 0x78c31d806a80f7 0x1ec3f883cb0b3a))) (q (q (w 0x277c39e806f0076 0x21f419f8633100a 0x20043fe81530ffe 0x40058005004a) (w 0x1be119887c804b 0x54c30d8635009d 0x271c39d84370092 0x1a2c49d80bb0e26)) (q (w 0x5f402040498002 0x1d3c0f18abd1266 0x65c3bc872b1b12 0x1adc0a9805500de) (w 0xd44b240418d16 0x1040f68bb900da 0x1a2c35b86a300aa 0x36241b1806f033e)))) (q (q (q (w 0x54c43e87790e56 0x1f9c3fc87ff13be 0x9430d80490ffa 0x960058001000a) (w 0x9d45884035906a 0xd442a88491012 0x1fac42b810101ba 0x1de449d874f004a)) (q (w 0x1400580bb0d16 0xaac448400b8002 0x215c3898085086e 0x1a2c49d804b0076) (w 0xd60148182804b 0x476480230001 0x215c38986828047 0x2af2020c68b1276))) (q (q (w 0x12c44980b303ca 0x13e0f282708093 0xd2011c6370045 0x233c5dc403597c6) (w 0x7b40cf864d00aa 0x133c04886b703de 0x434586a31306 0xcfc0768a6a80ab)) (q (w 0x2484474406d8002 0x11ac2b7846f093a 0x22443e0806d0ad6 0x1bbc02a814b04d2) (w 0x2ec04580850dca 0xd4345893b0202 0x14f42678097086e 0x7b202ac63711c6))))) (q (q (q (q (w 0x8c02a406f8a56 0x20d431b88010016 0x22cc51b81128047 0xebc485850914da) (w 0x2ec46788e90f82 0x25c39d8983086e 0x1c5435180850116 0x145c34584cf1122)) (q (w 0x2f5c00580230002 0x45eb80490c6e 0x18dc18040238c6a 0x18d40118bd70002) (w 0x15604b84ce8047 0x1adc027407b886e 0x13e516868b122e 0x2cfa011c0231069))) (q (q (w 0x133c04587c1093a 0x2ee429c8b9280fb 0x10da041c8710e4a 0x23a202ac05500fa) (w 0x82440d88cf009a 0x224428b85f911d6 0x153c000805500fb 0x15640080230016)) (q (w 0x7b40f781b901d5 0x7bc13585ea811f 0x29bc29a81930826 0x1a2c3518b4b142e) (w 0x1f0a04cc7790e9e 0x11bc3e28a2d1052 0x404c81050226 0x8bc68d4099810a)))) (q (q (q (w 0xed4438839d058a 0x2a646b88b711da 0x20e46980831169 0xa2c2f789990099) (w 0x8243ae80830167 0x20c05488948107 0x2ec10382090132 0x1d3c080806f1306)) (q (w 0x22c32c86d10d46 0x1b9434585170ef2 0x16342a78001099e 0x132041c63b00f6) (w 0x34fc1db404d8412 0xcc41c8845f098e 0x2a04cc8950226 0x20e02a80230106))) (q (q (w 0x1aa02ac63b00a9 0x145c3fc87e7009a 0x201402a804d9006 0x2c2a780010106) (w 0x18ec76540558046 0x124035c0550002 0x13202ac0550002 0x402a880500d6)) (q (w 0x156011800b0a9e 0x1ae5d882851049 0xe141c088d501a6 0x1274235833f1d02) (w 0x1bc46788e30f82 0x22c04880851306 0x23ac08086d10dde 0x1b9432c87a9086e))))))) (q (q (q (q (q (q (w 0x15434586a3099e 0x3b2c44880010046 0x153c03e40838002 0x8c00580830002) (w 0xbe42378b3e80fb 0x22c3e2854f0a12 0xa2c55e82070762 0x1d74372871b0002)) (q (w 0x44c188ed0a2e 0x20e267868b0d46 0x1f8c09482511d9d 0x1b444d78825059e) (w 0x1b640f740a98d16 0x3061428269016b 0x21c445a80a90225 0x3044d782e11772))) (q (q (w 0x239446987c30f42 0x22c04880851306 0x1b9432c81010176 0x133c03782090416) (w 0x2cc000868b0d46 0x1d742a7806f0412 0x44c184cf0a2e 0x18ec041868b0d46)) (q (w 0x19643d484371672 0x224a037c53d0dca 0x223c44a852f01e2 0x260c048806f1112) (w 0x153c26787a90202 0x1adc35186e50cb2 0x18ec28b875d0d16 0x1f431d80490002)))) (q (q (q (w 0x15400080230016 0x13202ac8010093 0x153c02a804d8c76 0x8c40280010016) (w 0x9ac04740498092 0x2a9429a84130bd6 0x40440d8437006a 0x1d3c0428091012e)) (q (w 0x1de426786590d46 0x163400086e50d16 0x14f401a807a80ab 0x54027405580aa) (w 0x2c02480010052 0x1a943d540158076 0x5421b88b30602 0x2ec07e881b0a02))) (q (q (w 0xf0c2a78001004a 0x2c02480550076 0x263408a832c8053 0x258c1f1814b1182) (w 0x12bc1ad88430ada 0x1a2c35b86e50cb2 0x3f440d822506d6 0x14f401a8025086e)) (q (w 0x402a803b0052 0x2c011804911d6 0xd246f086e2804b 0x25441b0844d081e) (w 0x1de43a783050026 0x15a451e4013886e 0x133c0428097086e 0xa60058049004a))))) (q (q (q (q (w 0xb1c321806b0d01 0x116c20d8811116e 0xcfc097843716d6 0x3f404e8501002a) (w 0x1c6c368874f0176 0x1a2c3bc80410e0e 0x8c02480250dca 0xfc022803b0016)) (q (w 0x1e8200ac0010052 0x31c462402989f2 0xd621b8097015a 0x13e472810f117d) (w 0x22e4034823904e9 0x13c72a8029021e 0x1ce405d82ad06fa 0x1a2c12e80410d6e))) (q (q (w 0x25c267803f0076 0x429e8379086e 0x14f431d8379006a 0xf0c00940298c7e) (w 0x18fc0228437012e 0x18ec2a784cf0052 0x10dc04b8023004a 0x12400a853d06f2)) (q (w 0x2004009c0010016 0x40098805009a 0x4e011800b0a9e 0x1b442fc88750775) (w 0x212440480310d16 0x1b9438d87eb10a6 0x2f0442a88410c76 0x8c009800110a2)))) (q (q (q (w 0x960098850802b 0x26c44f1825f1d45 0x2dfc4298437108e 0x145c38a875d0c7e) (w 0x5429880250c76 0x8c009810b10aa 0x3a2005c00b0a9e 0x5ac0518b7306ea)) (q (w 0xa6468887b08027 0x5bc12240158506 0x18d400984368047 0x37c28484de804b) (w 0x224446088e9017e 0x206c01288cf1d96 0x437286590e36 0x2c31a802302be))) (q (q (w 0x2c31a8012804b 0x23a403f88b28053 0x1d3c40d812f1182 0x9401484370ef2) (w 0x39407440258c6a 0x3b7c3de402982d6 0x2c01286410052 0xa61518366804b)) (q (w 0x12c34580871061 0x4e31e8012806b 0xa842d182d71ad1 0x10fc3e08bed0506) (w 0x21404680bb04fe 0x5ac267860f0da2 0x10dc76588910d16 0x18f431c80010026)))))) (q (q (q (q (q (w 0x52201fc00b004a 0x71412481610332 0x92020c27b0502 0x1222009c00b0026) (w 0x23a4459804590ea 0x1b4401a860f11d6 0x2244024c68b1036 0x4c3bc874f025e)) (q (w 0x9431c863d007e 0x4e400800b0002 0x72c1ca84bf1585 0x73c0cc81fd17f2) (w 0x18d4175835f027a 0x9600580130a76 0xdc41bb8df71855 0x28dc05280391676))) (q (q (w 0x26a011c0231d4e 0x1c4066864f0a1a 0x8c0cc83728073 0x81405d80391166) (w 0x133c53c873b03be 0x206c76588911182 0x40058263119e 0xc2011c0250896)) (q (w 0x29e401cc8750776 0x224447588c111d2 0x1b4440d88cf1d96 0x8c372868b0e36) (w 0x18e4011c001004a 0xfe59d80a4804b 0x2ec53084f50262 0x1b9432c8ecb0202)))) (q (q (q (w 0x136000800b0046 0x22cc080804514f1 0x233c76588eb11d2 0x1964368881b009a) (w 0x18f401286e50d16 0x382011c0010046 0x30344858101005e 0x224446088a311ba)) (q (w 0x1bbc40d88cf1d96 0x4c00086e50cb2 0x9e2012c63d0046 0x228c46e829d1b2e) (w 0x1cec03888cf11d2 0x1b94377804b1062 0x8c012881b1122 0x2004009858d0002))) (q (q (w 0x1b42b3846a8027 0x133c04286ef0a7a 0x4372873b0176 0xe5c45940239122) (w 0x233c01188a300fe 0x2ec47488c11036 0x8e00088910e76 0x212c149847f1431)) (q (w 0x11c23686430c96 0x82403885090046 0x1cec38d875d040e 0x145c53c890b099e) (w 0x238c31a88e90dca 0x206c76588911182 0x8e0098001119e 0xa940a3856305d9))))) (q (q (q (q (w 0x120423787c108d6 0x9646088cf136e 0x10940798edf0101 0x369c12080170066) (w 0x17dc6ca8629099a 0x2ec01286510486 0x23cc0818101010a 0x206c467831b0d8e)) (q (w 0x8241038a5d0052 0x1c7c03387710002 0x1f02017c8eb1182 0x26dc24080250142) (w 0x964608067119e 0xbc2fb86c31165 0x1dc401289c50ca2 0x23ac40d88cf0e3e))) (q (q (w 0x410482071182 0x64c0ab81ee805f 0x22ca019c26305ae 0x2ec4347803310e2) (w 0x35a408082e11772 0x1b44351893b0636 0x224440d88cf005e 0x824014854f11d6)) (q (w 0x158c23540298002 0xbe24e81470142 0xa4141816b05d9 0xbb401787c08053) (w 0xc7c4e28283052a 0x9418786c7063a 0x401480590e3e 0x23ac448881b119e)))) (q (q (q (w 0x1ee43c8873a804b 0x642014c8911146 0x1f0438d846d0652 0x1b9448584cf0e76) (w 0x4012804706de 0x23ac448881b119e 0xe2012c8e31182 0x1b9453c86d10e36)) (q (w 0xa401288e90d16 0x3b2c44888eb1182 0x2c01188cf1036 0x122011c0130002) (w 0x71c51284131402 0x23ac43a8bb10d4e 0x1d3c05d80710c72 0x29e4267873b0da2))) (q (q (w 0x18f4474868b0ef2 0x206c467800104c6 0x38c43f40259122 0x18e466288eb0053) (w 0x11c46e863d11d2 0x206c76588e3004a 0x2c1318023119e 0x4e40080130002)) (q (w 0x11b405381e1015d 0x1a8c4c180710a6e 0x271418d40238d16 0x3410382090366) (w 0x2d2006c6c70e2a 0x8245d8868f02ae 0xbe31d8012804b 0x8ac512841306a1)))))))) (q (q (q (q (w 0x6342f440338082 0x346c36e85f108fe 0x2314476890b0a12 0x1d3c21586e50e36) (w 0xf9c24640398ef2 0x179c44087df0bea 0xbcc10e85351b46 0x343e1851f1956)) (q (w 0x145c46187a11216 0x1de43a7842b0416 0x1a2c35189830072 0x18dc2c682070412) (w 0x2cdc5d840458a9e 0xe402288750bde 0x10411580bd0856 0x2ec10382091306))) (q (q (w 0x1b44351874f010a 0x1de4418873b006a 0x12c2a7844b0d16 0x94a022c6370b1a) (w 0x23b469c8039125e 0x11447404039918a 0xc846d1837d0fbe 0xbd46558199043a)) (q (w 0x230c3d087c30a3e 0x23404286e50dde 0x82c02284371062 0x14a024c637006a) (w 0x2ee45d8864d0d1e 0x3572026c9830412 0x12443a804d137e 0x81c10489830072)))) (q (q (q (w 0x1a8c3ae80850126 0x20c439d80350da2 0x11421b868b0a2e 0x18dc2a782630b1a) (w 0x89c01cc0010096 0x232414880d0808b 0x14246da860b0622 0x1dac3ae86e50e36)) (q (w 0x1a2c36888750a2e 0xa4c01240498bde 0x239c4538d3904a6 0x260c46b88c511da) (w 0x13e025868b0d46 0x2ec45283970b8d 0x22e401288be80a7 0x13c02988750092))) (q (w 0x1c44c18035008a 0x20c439d86d10d46 0xbc13180390d16 0x2c00986370a9e) (w 0x1cc0010096 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,18582182821589607741987048283370101026443461554727579111538698),(2,15436529818),(3,1761313),(5,1490976),(6,68457777331740951136357032616815493145),(7,138553498501153),(8,26391433527310),(9,16107814944),(10,8523323604190485921849),(11,12684951709),(13,132506587676826),(15,9335038907273910132890),(16,123159195344929),(17,20605468088768934285378951231251341326),(18,411078879733990671016301320377988903223310),(19,247613398103517349160107237410),(20,1393961290849730092317044405274838179273498638),(21,5821361077832136922145761643946016),(23,16711794720),(24,1010265462141227400649450840096),(25,61481561743303712035744487192107393145),(26,6751864141739691606047),(27,931007081019835672894481694776),(28,8523404681625343361055),(30,74962256289190365108756513),(31,972895731240763575),(32,8671010146774672425110),(33,113259361722383),(35,131957100691555),(38,50180425894264476946824897506767421454),(40,614090803558139193378997846158),(43,14362992823),(45,113812742193227),(46,16711803063),(47,3689560502618242146321),(48,76170960747889306391732262),(49,118211594543287),(50,127008022913113),(68,128658364293303),(74,136904902000673),(76,23021271439979847322487061504941525002703721660448),(79,10469253151),(82,14228750536),(83,2515283741154669819044911523184650),(85,68727597793372),(87,50180790994983312383661144132842274826),(88,63140865388218089759947553059124158536),(92,119311441690777),(94,12282405043),(98,132504976212001),(101,309516747887696143326615240738),(103,16712073249),(106,14698127515),(108,131956427989023),(115,126458870415393),(116,127558852731063),(127,1288047087694594070),(128,1288047087694594062),(129,1288047087694561294),(134,132506587021345),(136,8117414169228445196442),(147,1085494518823378977),(151,203424282624101),(159,1117021365884354659),(161,129204831494301),(162,119861197529271),(164,12081004712),(167,255045873156951779398740230154),(170,1040445326933696657),(175,1277980),(177,127008761233577),(191,16107962401),(196,15532703494002704834591),(202,12685058205),(204,15772000427),(211,1342130966025822218),(213,9150666051479267770566),(215,12617859226),(216,12617924762),(225,63140865400595676616466453327700787228),(226,11946770586),(227,1378131176279400466),(234,118211393020046),(235,47834259308566),(247,1360112928808026126),(248,12349530255),(263,7859263348731836309649),(270,1085496714423672977),(273,121504424468540),(278,1139539360531824687),(285,168229104672791),(288,120960977617053),(292,12416622746),(296,121510733349021),(304,100617327837352),(314,2535600812170845502468571661484047),(316,454634856566628982002629350540937854599182),(324,1040432681274671254),(328,208915598712892),(334,299612623036675793368895471647),(343,101167352086678),(345,846825948758500339641530048534),(347,47688589949600865666037906261630271520),(351,5030607102133806601611896508637210),(352,9298276029017134923869),(356,120960977551517),(363,986388935117963421),(376,100063678767134),(377,132506923581613),(378,100617461899414),(382,1049439330035351702),(385,1992482575181083197450),(390,136355616063521),(399,175925618933792),(403,10551947481160811274251),(411,8302021240248908120221),(417,1135000575055970365),(421,704545),(422,123709756686493),(449,12765556771658379026443),(451,4612167953621134729247),(455,9298240006267967594703),(459,1053962723690922138),(464,2454424132036369528499849518071830),(471,16980508768),(487,1504246261309063182),(488,55497297290311987246705503494408912910),(493,968388282987135121),(514,50033685356566),(518,1085434036555808798),(526,856757880895007686586643243027),(529,12470404365078758055954),(533,24831107122),(539,1753174),(548,20771256487534396929599369425507860498),(553,127008761307319),(555,1540279456911474710),(559,986399382491603098),(566,58830448975883),(577,132505781616673),(580,247615512838154373681889140763),(583,127248593081333383692738582),(591,93547158688892175056152168894401340796468004322033696),(593,127558852665527),(601,1558296054712647754),(604,1558295504352788506),(605,132505581248657),(615,17594266599438),(616,116562259992721),(618,9335110971468507898056),(621,4612231004013300285469),(627,1013430876934242385),(634,120410953392282),(636,132506654990481),(642,563013731606028348),(644,12987052816778052313120),(645,1058466323519627468),(651,413),(655,8892371075658583056529),(663,1135043459364593742),(664,127008090284239),(669,1884387),(670,1917155),(692,8892389116448727556303),(702,1072086298937728802744458010638),(752,8486484176286729830430),(770,12214255649),(792,16174022686),(806,222653386473482),(808,15089887040847405711394),(809,37783396411922746716946464),(812,3514655),(831,1117015865104793657),(834,32947139636544433371283490),(837,432),(838,7785300018),(842,3186987),(847,247723820377620494),(849,3547439),(851,3186995),(859,3547447),(872,3547457),(882,428),(887,3514703),(889,463918595677175822),(894,3318099),(896,794823699591872109683300106262),(899,3514711),(902,68005435052602008715665439),(903,3514715),(909,3514721),(916,2028456387322359838346022978994186),(925,355810211233259546),(935,3449203),(941,100617260548239),(944,360331405596942367),(951,30789479956497),(954,3383667),(956,420),(958,463920795304517711),(1012,1121523315976560841),(1027,4612231007314721300512),(1043,68009751608732953795108895),(1045,4612231002364838346784),(1048,355810211233259542),(1049,66528238829624),(1053,118761685901495),(1067,17594266632214),(1079,4612208486565724749856),(1081,14020966716625668972576),(1082,1441220608355901472),(1085,41875712444610676883419977960978317344),(1087,7785431122),(1128,14942074387581001416719),(1145,3383583),(1146,1040449725315604622),(1154,3449209),(1157,436892599731879950),(1164,123159127375905),(1165,30225064172451617707278346),(1172,50583642456090),(1177,3758489632),(1181,3547423),(1198,15033565217),(1217,166029410197518),(1219,37783211944481457986469920),(1230,4464634531776756580384),(1239,4026990624),(1242,3416445),(1244,1135006073687965820),(1251,10551749296938616569873),(1274,16174415905),(1281,1711436585998450748),(1288,14564376787),(1294,138555109056542),(1298,1666400589724663858),(1299,203423811911730),(1300,206724829847640),(1324,1135020363916157006),(1329,247715023680618510),(1340,30224916589484681816432654),(1344,1058466322915647686),(1362,1040449725517127830),(1373,12282306713),(1412,2028466291749552967052931537059858),(1445,1085496717980950733),(1449,37783211944482009621430304),(1462,1085496717980852429),(1465,127008090284215),(1472,36574286124867380446691360),(1492,11437373169657520111647),(1496,14315123789751940145186),(1500,14905419600110645796898),(1509,132504976588878),(1521,15503999119),(1526,120410886193306),(1529,1053965465220816927),(1570,1134986279055695888),(1634,138554572218485),(1647,927840490828922958),(1648,8486430115490425069607),(1663,1008919572671488015),(1666,12618036867212570648598),(1671,136901479940249),(1695,1135020366264647741),(1727,1117005969499996217),(1740,9150512885652569923662),(1744,9298275989428407902297),(1746,9298086840441269624910),(1752,74962256293718162583183510),(1772,123159932780577),(1777,1896084170720559154),(1783,136355616096376),(1786,113259361976353),(1789,113259898847265),(1793,15033663521),(1801,136354475212833),(1803,62262557654456870746898446),(1815,1058466323519627465),(1859,15033630753),(1865,1135030266030170142),(1886,4026925088),(1888,136351656124446),(1891,9298140911124588765262),(1894,12618036865563303231567),(1899,136349642858526),(1913,1085496716705767622),(1916,1013424829015400495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2501434 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x132022c1a703dd 0x1594179404980e2 0xa0c235828904fe 0xb845a9886f08de) (w 0x18fc01c404d8bee 0x260c01240398026 0x13e025868b0d46 0x127c242847f0161)) (q (w 0x26d448283110c1a 0x14e33d867d056e 0x1de403c80771bc5 0x14c08180ff04ea) (w 0x385a02ac2070412 0x2846cc4059802a 0x1dd448280330c1a 0x224c18f86c70d96))) (q (q (w 0x22544498a59002a 0x5418f40678c6e 0x220c23b870100d3 0x62035c89300ce) (w 0x5ac1ae80a3003a 0x8740d880bd0292 0x261c21b815f059e 0x1ac44288070186)) (q (w 0x22542c680550176 0x2034449863714b2 0x66000854f1112 0x3fc47986c700d1) (w 0x16401d80430032 0x22242a7800100aa 0xbc4498a59101a 0x163431b8039112a)))) (q (q (q (w 0x366200cc00b0026 0x76449860d0132 0xa24501821d1b49 0x1dac00e82830622) (w 0x296401987750eba 0x1e3c31b88951126 0x194a00ec0010416 0x66410e83431b4a)) (q (w 0x1ec428f82f519be 0x18dc44a808d08ee 0x1342444033810a 0x10dc00e8ec7110a) (w 0x203444480bb0066 0x21431b88951126 0x76000820b0f1e 0x1d3c03980751449))) (q (q (w 0x74080877904ea 0x4103820900a6 0x296440688890a9e 0x163431b88951126) (w 0x11dc00a899c803b 0x296403380339106 0x2ec00e86371126 0x5ac17e80e88087)) (q (w 0x10dc16781af0332 0x10c4428807130e 0x22544498a590176 0x10e00e80850c6e) (w 0x5469f846f1055 0x224c03380d516e6 0x29640198637112a 0x21ea00ac6371126))))) (q (q (q (q (w 0x874144828300ca 0x10dc4e3815f0f1e 0x2214403802b09b6 0x21400e8043002a) (w 0x2224000858d0032 0x2254017889314b2 0x2c00986370072 0x1e403b8a24802b)) (q (w 0x1d3c42b84cf04ea 0x1c401240198ef2 0x1d4346401d81fa 0x2344080402580e6) (w 0x640128bb9003a 0x7413a8a78803b 0x24ec43a8019004a 0x223c34586d10d46))) (q (q (w 0x153c1318001002a 0x224c52c880d1112 0x18dc01c8895005e 0x221a00ac00b0026) (w 0x4c01c80150c7e 0x17cc2f88026802b 0x26e455d8da0803b 0xa0c124801d1066)) (q (w 0x14244c18a79055e 0x21405d871b0d46 0x1cec372868b1216 0x235c6f782f31062) (w 0x14ec000804b0c6e 0x2f2c31f8637118a 0x5401780130016 0x15f41038022803b)))) (q (q (q (w 0x20c446988e511be 0x1a8c02589830e76 0x18400140238d16 0x82423680a703c2) (w 0x239c2be8537040e 0x8c31b88e111ae 0x20c439d898300e2 0x1a8c36882630096)) (q (w 0x43bc874f0d16 0x4c005801d1796 0x122001c02f002a 0x231c46f857d10ea) (w 0x7635189830da2 0x8e27a80b9007d 0x9e038834504f1 0x18fc3e1800d1185))) (q (q (w 0x2d2c01388a50046 0x4025858d095e 0x246a006c8d30176 0x234c30d82c110e6) (w 0x3445a83270c7e 0x1bbc32c88d30afa 0x145c3b586d10dca 0x7403886a31306)) (q (w 0x1a2c02588310e76 0x2aa006c00104c6 0x108c19584310d0a 0x1bf435381c7144a) (w 0x81c1048bb91762 0x21d435189830afa 0xc4401a40238da2 0x8c2a082910c16)))))) (q (q (q (q (q (w 0x1b943778263004e 0x1d3c28b876b0eba 0x1a8c02589830ef2 0x20c439d80710d16) (w 0x1a5402240278bde 0x15f41038bb1029e 0x10aa015c6a31306 0x9c193802b0606)) (q (w 0x1c400e800d10ea 0x12c418873b1306 0x1b9432c853b04c6 0x1d3c34586a30da2) (w 0x362c680010ef2 0x179c22785530c11 0x8c0f781c7144a 0x2ec4066802d0d4e))) (q (q (w 0x1964080857d0056 0x145c3ae86a30dca 0x1b4443a87790e9e 0x7600c80250d16) (w 0x14bc00c802504ea 0x2234444880d1126 0x4131858d001a 0x8ec4d7400d8c36)) (q (w 0x17dc17086ab0bce 0x81c057814f0c9a 0x237c09f857d08da 0x1de43a788d311ca) (w 0x1a2c351804b1306 0x8e418873b00e2 0x231c46d804f0af9 0x1a2c351804b1306)))) (q (q (q (w 0x9e418873b00e2 0x260c00e85370051 0x762f7868b0d46 0x232c215846d0605) (w 0x21d4013801d0a7e 0x1cec4c180710046 0x1a8c368804b1062 0x8e3bc874f0d16)) (q (w 0x7400c802504e9 0x222440688930a5e 0x186c0068023111a 0x401780150006) (w 0xe009800b04c6 0x18c2006c6370025 0x82400ac6510062 0x663fc87e7040e))) (q (q (w 0x24cc17282970029 0x201443a80191d7a 0x1a2c38d86d1001a 0x1fe43f380130dca) (w 0xbc40180010fe2 0x2c02e80038006 0x14d41158a26801b 0x15c6d88041154a)) (q (w 0x1d3c04281010176 0x1b943bc84cf0cb2 0x4e001800b001a 0x4c01d88f500ad) (w 0xc04480030016 0x13541c740138016 0x20ec0a284251c5e 0x5629d805700c6))))) (q (q (q (q (w 0x331411584bf0459 0x134443f85eb07b6 0x17c474879f008e 0x104c21d846f1452) (w 0x15c031883b028a 0x1d743a7881b002a 0x400985170ef2 0x4e006800b0006)) (q (w 0x15c0a285d71501 0x2c044835b0946 0x51200ac0030026 0x2db402b883b0a16) (w 0xc00a853b0033 0x4fa00ec0130016 0x17ac2f4876f188a 0x1d6c0f8822b0506))) (q (q (w 0x18c05181d50826 0x4011c6370976 0x543bc874f0026 0x740058003001a) (w 0x36001800b00ae 0x3b5c5c040139002 0x3bcc2378e930172 0x200c1ab85310ad2)) (q (w 0x18fc50e80570fee 0x34009863b0c6e 0x200200ac0030016 0xc00a853b0032) (w 0xa006c00b001a 0x3429e800b08a6 0x1d3c31d8022802b 0x5400980570ef2)))) (q (q (q (w 0x40058003001a 0x2e31e88c48007 0x7a006c0cf0005 0xe84449401381aa) (w 0x4c7014015910a 0xc00381070c72 0x168c0b181488027 0x65419f823f038a)) (q (w 0xb2408881d70286 0x19041a684f10826 0x41c009815f01aa 0x341a58605012e) (w 0xeba00cc0030212 0x7e320801d822e 0x12cc1e784cd09cd 0x10740eb83610892))) (q (q (w 0x41c02588b30836 0x1c3c38386ef0cb2 0x4467881b0dca 0x25c3bc848f08de) (w 0x23ac00f88910696 0x3400c801d803a 0x362a780030c0a 0x1c0af80d5072d)) (q (w 0x660018109001a 0x18f448c83871bb1 0xd2c04a86350016 0x6400e8003022e) (w 0x153c0018605001a 0x53406581c28017 0xdc5d4847308f6 0x18ec709867f0312))))))) (q (q (q (q (q (q (w 0x153c003800f1172 0x25c34f8109022e 0x314025834b0c0a 0x1adc3ae876b0c7e) (w 0x4c34585170ef2 0x40058003095e 0xf441d384b2801b 0xc3200cc7291612)) (q (w 0x4bc31d801908e6 0x1d3c06480cd03ae 0x106c20286ef0e1e 0x120c372877914c6) (w 0x314025869f001a 0x25c00380010016 0x2e001834b0c0a 0x33845d4863d1afd))) (q (q (w 0x298c35b804b19fe 0x181404b81170d16 0x2ec00080030696 0x6aa005c00b000a) (w 0x14bc20585e50a6a 0x12c1e7400d9bea 0xcdc1f1800d003b 0x75c22b833f08de)) (q (w 0xdf41a68413020e 0x1c1c37784f10592 0xd2c3bc874f0dca 0xf8c5088532801b) (w 0xdf40038107079e 0x1bbc00680fb1122 0xd3427882c90dca 0x42406c815f0c7a)))) (q (q (q (w 0x3600080030026 0x7e001863d01b1 0x12ca011c09f0005 0xd8400c8449086a) (w 0x1c3c377840503ae 0xf4200cc41b0dca 0x112426b83410e1a 0x6407b84b91252)) (q (w 0x22cc20d841d0706 0x1bbc32c854f11d6 0x206c372870f0e0e 0xd2c3bc874f025e) (w 0x3406c8639000e 0x52012c8910006 0x9402580fb01f2 0x1de43a7812f003e))) (q (q (w 0xd2c0038001001a 0xe5a006c54f0006 0xb5c0d882610332 0x3a1c06a851f002e) (w 0x56003863f1c06 0x21410e82f50291 0x147c1c3801917e6 0x153c7018e87001e)) (q (w 0x107420d83830c6e 0x1c3c24180c50cb2 0x1d3c09786e50e0e 0x27d400a834b0ef2) (w 0x1a8c4c1863f000e 0x34062804b0d16 0x3600580030002 0x12c379837d17d9))))) (q (q (q (q (w 0x39c701891901aa 0x37ea007c34b000e 0xf8c00b8abb003a 0x10ec220833701de) (w 0x13c45f6842706fa 0x1bbc01180d5069a 0x1c083800f0dca 0x4006800b0006)) (q (w 0x343c00480b6801f 0x384c042846f054a 0x376414e8d050efa 0x41c07389191d0e) (w 0x1d3c09786e50e0e 0x26003834b0ef2 0x1c1c15980f7057d 0x237200bc34b0dca))) (q (q (w 0x18f44598017053a 0x1c3bc874f025e 0x3c1a5881b0012 0x2244001800b001a) (w 0x260c4138008802f 0x1a2c3b086a307c6 0xd14025800f0906 0x3400b810d018a)) (q (w 0xc1a580010016 0x3540aa845e8013 0x29410782408017 0x380c4ae810704a2) (w 0x1fa4320400d9d0e 0xe4c1c6853d001a 0x4c4ae80090016 0x12005c0031c06)))) (q (q (q (w 0x380c06a800b0042 0x6aa005c0090006 0x14f4213833306b6 0xd3427882c90726) (w 0xc00380230c7a 0x12005c00b0012 0x2c01180d500ae 0x160048003000e)) (q (w 0x298c25c803b00b5 0xa005c6e50e1e 0x3be41ec400d82fe 0x7140c985a30022) (w 0x1d3c29a85eb0456 0x2f8c028400f8ef2 0x44007853c8023 0xcfc00580bb01f2))) (q (q (w 0x4459841b03ae 0x141a58605012e 0x3400180090c7a 0x3e0038056800b) (w 0xc00380570011 0xcfc0054005800a 0x1401e400b83ae 0xc31e834b0002)) (q (w 0xc004800f001a 0x409380088003 0x106c00540058006 0x25c05d80d50906) (w 0x241a586050036 0x400180051c06 0x18fc00180090042 0x1640080018002)))))) (q (q (q (w 0x1fd44028a1d0a09 0xbc418980150c6e 0x18ec4018477081a 0x43fb84f90696) (w 0x26006800312ba 0x104c40282230481 0x178476683130026 0x18ec4018477081a)) (q (w 0x380c3fb80070fe2 0x1ff43728707001a 0xc1a580010012 0x2631d800c800f) (w 0x11dc0108ec10819 0x3400380091006 0x4001834b0fee 0x431f80048003))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h56 h57 h59 h61 h67 h69 h73 h79 h95 h96 h97 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2501434 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3977 u56 56) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1180 u95 95) u119 119),Z2046,Z3071⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4101,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R (R Z1393 u95 95) u123 123),Z2236,Z3467⟩,⟨Z748,(R u63 (R u32 Z1562 32) 63),Z2374,Z3716⟩,⟨(R u82 Z998 82),Z1866,Z2682,Z3895⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4017,(R u67 Z175 67),(R u67 Z175 67)⟩,(R Z1229 u96 96),(R u57 Z2083 57),Z3196⟩,⟨⟨Z548,Z4119,Z548,Z548⟩,Z1428,Z2265,Z3540⟩,⟨(R u32 Z794 32),(R (R u32 Z1632 32) u64 64),Z2453,Z3765⟩,⟨Z1043,(R u34 Z1910 34),Z2736,Z3916⟩⟩,⟨⟨⟨Z309,Z4038,Z309,Z309⟩,(R (R (R Z1286 u73 73) u81 81) u121 121),(R u98 Z2152 98),(R u128 (R Z3316 u96 96) 128)⟩,⟨⟨Z621,(R Z4137 u56 56),Z621,Z621⟩,(R Z1473 u61 61),(R (R Z2323 u111 111) u125 125),Z3596⟩,⟨(R u82 Z909 82),Z1751,(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨(R u18 Z1087 18),Z1955,Z2788,(R Z3936 u56 56)⟩⟩,⟨⟨⟨Z399,Z4057,Z399,Z399⟩,(R u82 Z1331 82),Z2205,Z3385⟩,⟨⟨Z695,Z4157,Z695,Z695⟩,(R u32 Z1513 32),Z2343,Z3642⟩,⟨Z952,(R u34 Z1801 34),Z2624,Z3861⟩,⟨Z1130,(R (R Z2010 u111 111) u119 119),(R u57 Z2922 57),(R Z3957 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3983,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u32 Z1187 32),Z2053,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z516,Z4106,Z516,Z516⟩,(R u32 Z1400 32),Z2242,Z3493⟩,⟨(R u32 Z780 32),(R u63 Z1569 63),(R u63 Z2390 63),Z3726⟩,⟨(R u82 Z1009 82),Z1874,Z2697,Z3901⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4023,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1234 u96 96),(R (R (R Z2115 u73 73) u97 97) u121 121),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z588,Z4124,Z588,Z588⟩,Z1440,Z2272,Z3559⟩,⟨Z814,(R u34 (R u1 Z1669 1) 34),(R Z2460 u64 64),Z3784⟩,⟨Z1051,(R u34 Z1917 34),(R Z2749 u119 119),Z3922⟩⟩,⟨⟨⟨Z316,Z4042,Z316,Z316⟩,(R u18 Z1297 18),(R u98 Z2163 98),Z3321⟩,⟨⟨Z631,Z4142,Z631,Z631⟩,(R (R Z1496 u95 95) u125 125),(R Z2327 u125 125),Z3615⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z1769 u3 3),(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨(R u82 Z1103 82),Z1965,Z2802,Z3941⟩⟩,⟨⟨⟨Z403,(R Z4061 u56 56),Z403,Z403⟩,Z1349,(R Z2220 u123 123),Z3427⟩,⟨⟨Z716,(R Z4163 u56 56),Z716,Z716⟩,Z1525,Z2354,Z3670⟩,⟨(R u67 Z962 67),(R u34 Z1813 34),(R (R Z2642 u119 119) u123 123),Z3868⟩,⟨(R Z1151 u55 55),Z2020,(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3997,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R Z1205 u56 56),Z2063,(R u128 Z3114 128)⟩,⟨⟨Z524,(R Z4110 u56 56),Z524,Z524⟩,(R u32 Z1406 32),Z2252,Z3500⟩,⟨Z784,(R u32 Z1617 32),(R u63 Z2398 63),Z3745⟩,⟨Z1021,Z1886,Z2707,Z3907⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4027,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u57 Z1242 57),(R u34 Z2122 34),(R u63 Z3246 63)⟩,⟨⟨Z613,Z4128,Z613,Z613⟩,Z1452,Z2283,Z3574⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1735 98),(R u128 Z2481 128),Z3794⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z1932 98),Z2761,Z3928⟩⟩,⟨⟨⟨(R u67 Z333 67),(R Z4046 u56 56),(R u67 Z333 67),(R u67 Z333 67)⟩,(R u18 Z1305 18),Z2179,Z3328⟩,⟨⟨Z640,(R Z4146 u56 56),Z640,Z640⟩,(R u32 Z1501 32),Z2331,Z3619⟩,⟨Z926,(R u67 Z1779 67),Z2597,Z3840⟩,⟨(R u82 Z1113 82),(R Z1983 u55 55),(R u128 Z2899 128),Z3947⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4081,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1366 u59 59),Z2224,Z3446⟩,⟨Z721,Z1535,Z2359,Z3688⟩,⟨(R u18 Z972 18),(R u98 Z1836 98),Z2655,Z3879⟩,⟨Z1156,(R Z2037 u56 56),(R u57 Z2968 57),(R Z3969 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4007,(R u67 Z139 67),(R u67 Z139 67)⟩,Z1215,(R u57 Z2074 57),(R Z3121 u123 123)⟩,⟨⟨(R Z533 u3 3),Z4115,(R Z533 u3 3),(R Z533 u3 3)⟩,(R u32 Z1413 32),Z2257,Z3524⟩,⟨(R u32 Z789 32),(R (R u32 Z1628 32) u64 64),Z2435,Z3760⟩,⟨Z1032,(R (R Z1903 u69 69) u97 97),(R (R Z2722 u55 55) u61 61),Z3911⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4032,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u57 Z1251 57),(R u34 Z2134 34),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z617,Z4133,Z617,Z617⟩,Z1468,(R Z2302 u61 61),Z3582⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1740 98),Z2511,Z3803⟩,⟨(R u18 Z1077 18),(R u98 Z1942 98),Z2781,Z3932⟩⟩,⟨⟨⟨Z353,Z4053,Z353,Z353⟩,(R u82 Z1322 82),(R Z2195 u59 59),Z3337⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z4152,(R (R (R Z666 u69 69) u73 73) u79 79),(R (R (R Z666 u69 69) u73 73) u79 79)⟩,Z1507,Z2337,Z3635⟩,⟨Z948,(R u67 Z1790 67),(R (R Z2616 u55 55) u59 59),Z3849⟩,⟨(R u82 Z1120 82),(R (R Z2005 u111 111) u119 119),(R u128 Z2903 128),Z3952⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4091,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1389 u95 95) u123 123),Z2230,Z3460⟩,⟨Z726,(R Z1548 u96 96),Z2364,Z3697⟩,⟨(R u18 Z983 18),(R u98 Z1841 98),Z2678,Z3883⟩,⟨(R Z1176 u95 95),Z2042,Z2978,(R Z3973 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z3979 u79 79),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R (R Z1181 u95 95) u119 119),Z2047,Z3085⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4103,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1394,Z2239,Z3488⟩,⟨Z749,(R u63 (R u32 Z1563 32) 63),Z2375,Z3718⟩,⟨(R u82 Z1000 82),Z1867,Z2694,Z3896⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4018,(R u67 Z176 67),(R u67 Z176 67)⟩,(R Z1230 u96 96),Z2086,Z3197⟩,⟨⟨(R u67 Z558 67),(R Z4120 u56 56),(R u67 Z558 67),(R u67 Z558 67)⟩,Z1429,Z2267,Z3543⟩,⟨Z795,(R u34 (R u1 Z1663 1) 34),(R Z2456 u64 64),Z3769⟩,⟨Z1044,(R u34 Z1911 34),Z2745,Z3917⟩⟩,⟨⟨⟨Z310,Z4039,Z310,Z310⟩,Z1288,(R u98 Z2154 98),Z3317⟩,⟨⟨Z622,Z4139,Z622,Z622⟩,Z1478,(R Z2324 u111 111),Z3602⟩,⟨(R u82 Z910 82),Z1754,(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨(R u18 Z1088 18),Z1958,Z2789,Z3938⟩⟩,⟨⟨⟨Z400,Z4058,Z400,Z400⟩,Z1341,Z2211,Z3395⟩,⟨⟨Z703,(R Z4158 u56 56),Z703,Z703⟩,(R u32 Z1514 32),Z2344,Z3644⟩,⟨(R u67 Z953 67),(R u34 Z1802 34),Z2630,Z3863⟩,⟨Z1132,Z2011,(R u57 Z2932 57),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3985,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u32 Z1190 32),Z2055,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z518,Z4107,Z518,Z518⟩,(R u32 Z1401 32),Z2243,Z3495⟩,⟨Z781,(R u63 Z1571 63),(R u63 Z2392 63),Z3733⟩,⟨(R u82 Z1010 82),Z1877,Z2699,Z3902⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4024,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,(R (R (R Z2116 u73 73) u97 97) u121 121),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z590,Z4125,Z590,Z590⟩,(R Z1442 u96 96),Z2274,Z3560⟩,⟨Z818,(R u34 Z1723 34),(R Z2461 u64 64),Z3787⟩,⟨Z1053,(R u34 Z1918 34),(R (R Z2750 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨Z320,Z4043,Z320,Z320⟩,(R u18 Z1299 18),Z2170,Z3323⟩,⟨⟨Z632,Z4143,Z632,Z632⟩,(R (R Z1497 u95 95) u125 125),(R (R Z2328 u111 111) u125 125),Z3616⟩,⟨Z917,(R Z1770 u3 3),(R u98 (R u82 Z2586 82) 98),Z3833⟩,⟨(R u82 Z1107 82),Z1971,Z2804,Z3943⟩⟩,⟨⟨⟨Z404,Z4063,Z404,Z404⟩,Z1355,(R (R Z2221 u111 111) u123 123),Z3428⟩,⟨⟨Z718,(R Z4164 u56 56),Z718,Z718⟩,Z1532,Z2356,Z3680⟩,⟨(R u67 Z963 67),(R u98 Z1826 98),(R (R Z2645 u119 119) u123 123),Z3873⟩,⟨(R Z1153 u55 55),Z2026,(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3999,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1211,Z2064,(R u128 Z3115 128)⟩,⟨⟨Z525,Z4112,Z525,Z525⟩,(R u32 Z1407 32),Z2253,Z3505⟩,⟨(R u32 Z785 32),(R u32 Z1618 32),(R u63 Z2399 63),Z3756⟩,⟨Z1023,Z1892,Z2710,Z3908⟩⟩,⟨⟨⟨Z287,Z4028,Z287,Z287⟩,(R u57 Z1245 57),(R u34 Z2125 34),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z614,(R Z4129 u56 56),Z614,Z614⟩,Z1453,(R Z2297 u61 61),Z3575⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),(R Z2483 u111 111),Z3799⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z1936 98),Z2762,Z3929⟩⟩,⟨⟨⟨Z336,Z4048,Z336,Z336⟩,(R u18 Z1306 18),Z2185,Z3331⟩,⟨⟨Z643,Z4149,Z643,Z643⟩,(R u32 Z1502 32),Z2332,Z3620⟩,⟨Z935,Z1780,Z2598,Z3841⟩,⟨(R u82 Z1114 82),(R Z1984 u55 55),(R u128 Z2900 128),Z3949⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4083,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1367 u59 59),Z2226,Z3447⟩,⟨Z722,Z1536,Z2361,Z3690⟩,⟨(R u18 Z974 18),(R u98 Z1837 98),Z2656,Z3880⟩,⟨Z1158,Z2039,(R u57 Z2969 57),(R Z3970 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),(R Z4009 u56 56),(R u67 Z172 67),(R u67 Z172 67)⟩,Z1218,(R u57 Z2076 57),Z3177⟩,⟨⟨(R Z536 u3 3),Z4116,(R Z536 u3 3),(R Z536 u3 3)⟩,Z1418,Z2258,Z3525⟩,⟨Z790,(R (R u32 Z1629 32) u64 64),Z2446,Z3762⟩,⟨Z1037,(R (R Z1904 u69 69) u97 97),(R (R Z2724 u55 55) u61 61),Z3912⟩⟩,⟨⟨⟨Z300,Z4033,Z300,Z300⟩,Z1256,(R u98 Z2145 98),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z618,Z4134,Z618,Z618⟩,(R Z1469 u61 61),Z2307,Z3589⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1742 98),(R (R (R Z2538 u81 81) u97 97) u121 121),Z3805⟩,⟨(R u18 Z1081 18),(R u98 Z1943 98),Z2782,Z3933⟩⟩,⟨⟨⟨Z377,Z4054,Z377,Z377⟩,(R u82 Z1323 82),(R Z2196 u59 59),Z3339⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z4153,(R (R (R Z670 u69 69) u73 73) u79 79),(R (R (R Z670 u69 69) u73 73) u79 79)⟩,Z1509,Z2339,Z3637⟩,⟨(R u67 Z949 67),(R u67 Z1791 67),(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨(R u82 Z1121 82),(R Z2006 u111 111),(R u128 Z2905 128),Z3953⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4093,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1390 u95 95) u123 123),Z2231,Z3462⟩,⟨Z729,(R Z1552 u96 96),Z2365,Z3703⟩,⟨(R u18 Z984 18),Z1850,Z2679,Z3884⟩,⟨(R (R Z1177 u95 95) u119 119),Z2043,Z2991,(R Z3974 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z3980 u79 79),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1182,Z2051,Z3086⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,(R u32 Z1395 32),Z2240,Z3489⟩,⟨Z750,(R u63 Z1566 63),(R u63 Z2385 63),Z3719⟩,⟨(R u82 Z1007 82),Z1868,Z2695,(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z184,Z4020,Z184,Z184⟩,(R Z1232 u96 96),Z2091,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R (R Z561 u73 73) u79 79),Z4122,(R (R Z561 u73 73) u79 79),(R (R Z561 u73 73) u79 79)⟩,Z1430,Z2269,Z3546⟩,⟨(R u32 Z796 32),(R u34 (R u1 Z1666 1) 34),(R Z2458 u64 64),Z3773⟩,⟨Z1046,(R u34 Z1912 34),(R (R Z2747 u119 119) u125 125),Z3918⟩⟩,⟨⟨⟨Z314,Z4040,Z314,Z314⟩,(R u18 Z1290 18),(R u98 Z2158 98),Z3318⟩,⟨⟨Z628,Z4140,Z628,Z628⟩,Z1490,(R (R Z2325 u111 111) u125 125),Z3613⟩,⟨(R u82 Z912 82),Z1763,(R u34 (R u18 Z2561 18) 34),Z3817⟩,⟨(R u18 Z1089 18),Z1959,Z2800,Z3939⟩⟩,⟨⟨⟨Z401,Z4059,Z401,Z401⟩,Z1343,(R (R Z2217 u111 111) u123 123),Z3397⟩,⟨⟨Z706,Z4160,Z706,Z706⟩,(R u32 Z1515 32),Z2345,Z3651⟩,⟨(R u67 Z960 67),(R u34 Z1810 34),Z2636,Z3864⟩,⟨Z1135,Z2013,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3993,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u32 Z1196 32),Z2056,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z519,Z4108,Z519,Z519⟩,Z1403,Z2247,Z3496⟩,⟨Z782,(R u63 Z1572 63),(R u63 Z2394 63),Z3735⟩,⟨(R u82 Z1011 82),Z1880,Z2700,Z3904⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4025,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1236,Z2117,(R u128 Z3218 128)⟩,⟨⟨Z597,Z4126,Z597,Z597⟩,(R Z1446 u96 96),Z2275,Z3561⟩,⟨Z821,(R u34 Z1726 34),(R u128 Z2473 128),Z3789⟩,⟨Z1058,(R u34 Z1922 34),(R (R Z2752 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4044,(R Z323 u3 3),(R Z323 u3 3)⟩,(R u18 Z1302 18),Z2172,Z3325⟩,⟨⟨Z633,Z4144,Z633,Z633⟩,(R (R Z1499 u95 95) u125 125),Z2329,Z3617⟩,⟨Z922,Z1777,(R u98 (R u82 Z2587 82) 98),Z3835⟩,⟨(R u82 Z1108 82),(R Z1979 u55 55),Z2805,Z3944⟩⟩,⟨⟨⟨Z405,Z4064,Z405,Z405⟩,(R Z1363 u59 59),(R (R Z2222 u111 111) u123 123),Z3437⟩,⟨⟨Z719,Z4167,Z719,Z719⟩,Z1533,Z2357,Z3684⟩,⟨Z970,(R u98 Z1827 98),(R (R Z2646 u119 119) u123 123),Z3874⟩,⟨(R Z1154 u55 55),Z2029,Z2965,(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4002,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1212,(R u57 Z2067 57),(R u128 Z3116 128)⟩,⟨⟨Z528,Z4113,Z528,Z528⟩,(R u32 Z1411 32),Z2254,Z3517⟩,⟨Z786,(R u32 Z1620 32),(R u63 Z2401 63),Z3758⟩,⟨Z1025,(R (R Z1900 u69 69) u97 97),Z2719,Z3909⟩⟩,⟨⟨⟨Z288,Z4029,Z288,Z288⟩,Z1247,(R u34 Z2128 34),(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z615,Z4131,Z615,Z615⟩,Z1455,(R Z2299 u61 61),Z3578⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),Z2488,Z3800⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z1937 98),(R Z2776 u56 56),Z3930⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4049,(R u67 Z345 67),(R u67 Z345 67)⟩,(R u82 Z1316 82),(R Z2191 u59 59),Z3333⟩,⟨⟨Z654,Z4150,Z654,Z654⟩,(R u32 Z1503 32),Z2333,Z3632⟩,⟨(R Z940 u3 3),(R u67 Z1781 67),Z2610,Z3842⟩,⟨(R u82 Z1115 82),Z1985,Z2901,Z3950⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4085,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1381,Z2228,Z3452⟩,⟨Z723,Z1545,Z2362,Z3691⟩,⟨(R u18 Z981 18),(R u98 Z1839 98),(R Z2670 u56 56),Z3881⟩,⟨Z1161,Z2040,(R u57 Z2971 57),(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4013,(R u67 Z173 67),(R u67 Z173 67)⟩,Z1224,Z2077,Z3194⟩,⟨⟨(R u67 Z546 67),Z4117,(R u67 Z546 67),(R u67 Z546 67)⟩,Z1423,Z2259,Z3536⟩,⟨(R u32 Z791 32),(R (R u32 Z1630 32) u64 64),Z2448,Z3763⟩,⟨Z1038,Z1905,(R (R Z2726 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨Z302,Z4034,Z302,Z302⟩,Z1262,(R u98 Z2148 98),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z619,Z4135,Z619,Z619⟩,(R Z1470 u61 61),Z2311,Z3591⟩,⟨(R u82 Z906 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R Z2539 u81 81) u97 97) u121 121),Z3806⟩,⟨(R u18 Z1082 18),(R u98 Z1948 98),Z2783,Z3934⟩⟩,⟨⟨⟨Z379,Z4055,Z379,Z379⟩,(R u82 Z1325 82),Z2198,Z3341⟩,⟨⟨Z671,(R Z4154 u56 56),Z671,Z671⟩,Z1510,Z2341,Z3639⟩,⟨Z950,(R u67 Z1792 67),(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨Z1126,(R (R Z2008 u111 111) u119 119),(R Z2908 u119 119),Z3954⟩⟩,⟨⟨⟨Z497,(R Z4095 u56 56),Z497,Z497⟩,(R Z1391 u123 123),Z2233,Z3463⟩,⟨Z735,(R u63 (R u32 Z1557 32) 63),Z2368,Z3704⟩,⟨(R u18 Z985 18),Z1852,Z2680,Z3885⟩,⟨(R Z1178 u119 119),Z2044,(R Z3015 u121 121),(R Z3975 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3981,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u32 Z1184 32),Z2052,Z3087⟩,⟨⟨Z513,Z4105,Z513,Z513⟩,(R u32 Z1399 32),Z2241,Z3491⟩,⟨Z777,(R u63 Z1568 63),(R u63 Z2388 63),Z3722⟩,⟨(R u82 Z1008 82),Z1872,Z2696,Z3898⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4022,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1233 u96 96),(R (R (R Z2114 u73 73) u97 97) u121 121),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z565,Z4123,Z565,Z565⟩,Z1436,Z2270,Z3553⟩,⟨(R u32 Z797 32),(R u34 (R u1 Z1668 1) 34),(R Z2459 u64 64),Z3774⟩,⟨Z1048,(R u34 Z1916 34),(R (R Z2748 u119 119) u125 125),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z315,Z4041,Z315,Z315⟩,(R u18 Z1293 18),(R u98 Z2161 98),Z3319⟩,⟨⟨Z630,Z4141,Z630,Z630⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2326 u111 111) u125 125),Z3614⟩,⟨(R u82 Z914 82),(R Z1768 u3 3),(R u98 (R u82 Z2577 82) 98),Z3823⟩,⟨(R u18 Z1094 18),Z1962,Z2801,(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z402,Z4060,Z402,Z402⟩,Z1344,(R (R Z2219 u111 111) u123 123),Z3424⟩,⟨⟨Z715,Z4161,Z715,Z715⟩,(R u32 Z1516 32),Z2351,Z3665⟩,⟨Z961,(R u34 Z1811 34),(R (R Z2641 u119 119) u123 123),Z3866⟩,⟨Z1141,Z2016,(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3995,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u32 Z1199 32),Z2057,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z522,Z4109,Z522,Z522⟩,Z1404,Z2250,Z3498⟩,⟨(R u32 Z783 32),(R u63 Z1573 63),(R u63 Z2396 63),Z3739⟩,⟨(R u82 Z1012 82),Z1881,Z2706,Z3906⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4026,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u57 Z1239 57),(R u34 Z2119 34),(R Z3228 u125 125)⟩,⟨⟨Z612,Z4127,Z612,Z612⟩,Z1447,Z2276,Z3572⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 (R Z1729 u2 2) 34),(R u128 Z2475 128),Z3793⟩,⟨Z1064,(R u34 Z1924 34),Z2753,Z3926⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4045,(R u67 Z332 67),(R u67 Z332 67)⟩,(R u18 Z1303 18),Z2174,Z3327⟩,⟨⟨Z634,(R Z4145 u56 56),Z634,Z634⟩,Z1500,Z2330,Z3618⟩,⟨Z924,Z1778,Z2594,Z3837⟩,⟨(R u82 Z1109 82),(R Z1982 u55 55),Z2898,Z3945⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4079,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1364 u59 59),Z2223,Z3445⟩,⟨Z720,Z1534,Z2358,Z3686⟩,⟨(R u18 Z971 18),(R u98 Z1828 98),Z2647,Z3875⟩,⟨(R Z1155 u55 55),(R Z2034 u56 56),(R u57 Z2966 57),(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4005,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1214,(R u57 Z2070 57),Z3117⟩,⟨⟨Z531,Z4114,Z531,Z531⟩,(R u32 Z1412 32),Z2256,Z3521⟩,⟨(R u32 Z787 32),(R u32 Z1623 32),(R u63 Z2402 63),Z3759⟩,⟨Z1027,(R (R Z1901 u69 69) u97 97),(R (R Z2721 u55 55) u61 61),Z3910⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4030 u56 56),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u57 Z1248 57),(R u34 Z2132 34),(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z616,Z4132,Z616,Z616⟩,Z1464,(R Z2300 u61 61),Z3579⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),(R u57 Z2499 57),Z3801⟩,⟨Z1076,(R u98 Z1938 98),(R Z2779 u56 56),Z3931⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u79 79),Z4051,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u82 Z1319 82),(R Z2193 u59 59),Z3335⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z4151,(R (R (R Z665 u69 69) u73 73) u79 79),(R (R (R Z665 u69 69) u73 73) u79 79)⟩,(R u32 Z1504 32),Z2335,Z3633⟩,⟨(R Z941 u3 3),Z1789,(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨(R u82 Z1119 82),Z1997,(R u128 Z2902 128),Z3951⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4088,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1388 u95 95),Z2229,Z3456⟩,⟨Z725,Z1546,Z2363,Z3692⟩,⟨(R u18 Z982 18),(R u98 Z1840 98),(R Z2673 u56 56),Z3882⟩,⟨Z1167,Z2041,(R u57 Z2972 57),(R Z3972 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),Z4015,(R u67 Z174 67),(R u67 Z174 67)⟩,Z1227,(R u57 Z2080 57),Z3195⟩,⟨⟨(R u67 Z547 67),Z4118,(R u67 Z547 67),(R u67 Z547 67)⟩,Z1424,Z2262,Z3539⟩,⟨(R u32 Z793 32),(R (R u32 Z1631 32) u64 64),Z2450,Z3764⟩,⟨Z1039,(R u34 Z1906 34),Z2732,(R Z3914 u56 56)⟩⟩,⟨⟨⟨Z308,Z4036,Z308,Z308⟩,(R (R (R Z1285 u73 73) u81 81) u121 121),(R u98 Z2151 98),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z620,Z4136,Z620,Z620⟩,(R Z1471 u61 61),Z2320,Z3595⟩,⟨(R u82 Z907 82),Z1746,(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨(R u18 Z1083 18),(R u98 Z1950 98),Z2787,Z3935⟩⟩,⟨⟨⟨Z395,Z4056,Z395,Z395⟩,(R u82 Z1328 82),Z2200,Z3372⟩,⟨⟨Z694,Z4156,Z694,Z694⟩,(R u32 Z1512 32),Z2342,Z3641⟩,⟨(R u67 Z951 67),(R u34 Z1800 34),Z2623,Z3860⟩,⟨Z1129,(R (R Z2009 u111 111) u119 119),(R u57 Z2921 57),Z3955⟩⟩,⟨⟨⟨Z498,Z4099,Z498,Z498⟩,(R (R Z1392 u95 95) u123 123),Z2235,Z3465⟩,⟨Z747,(R u63 (R u32 Z1560 32) 63),Z2370,Z3706⟩,⟨(R u82 Z997 82),Z1854,Z2681,Z3886⟩,⟨(R (R Z1179 u95 95) u119 119),Z2045,(R Z3016 u121 121),(R Z3976 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
