import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2404632 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 1425504) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 3825639445) (lf 9003002018649834406036) (lf 1711436585126035516)) (node (node (lf 47832446984211) (lf 131955757547606) (lf 47832446984211) (lf 47832446984211)) (lf 1548349) (lf 53332555767837) (lf 3359035)) (node (lf 53328528744465) (lf 127008023060679) (lf 66527500755017) (lf 3424615)) (node (lf 1417261) (lf 114912858300615) (lf 132507057660081) (lf 117657408552976))) (node (node (node (lf 1663131) (lf 15369420854) (lf 1663131) (lf 1663131)) (lf 11437260579666835947558) (lf 972895731106496662) (lf 3227907)) (node (node (lf 7969822190145161576596) (lf 15704342624) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 139100906021021) (lf 6510338127) (lf 3260741)) (node (lf 1876137) (lf 15638012103) (lf 1925227) (lf 3285391)) (node (lf 97318524510375) (lf 62127843434513) (lf 134706483585203) (lf 113259898847256))) (node (node (node (lf 113811198713999) (lf 131953878499386) (lf 113811198713999) (lf 113811198713999)) (lf 8120639543) (lf 136903762043093) (lf 3522841)) (node (node (lf 1794203) (lf 16913309820) (lf 1794203) (lf 1794203)) (lf 1441185969645944864) (lf 106994141370980030466244642) (lf 3490127)) (node (lf 126456052383911) (lf 13893214411) (lf 1062978719843958954) (lf 3342709)) (node (lf 132503030849709) (lf 63228026216531) (lf 112434676543674628493180980) (lf 113260167282716))) (node (node (node (lf 5570207763) (lf 119860592590926) (lf 5570207763) (lf 5570207763)) (lf 1531963) (lf 121510733439179) (lf 3326247)) (node (lf 8117414157133615890572) (lf 1876181) (lf 57731273482279) (lf 3539291)) (node (lf 15637881001) (lf 14027432139) (lf 139104127639757) (lf 3539325)) (node (lf 92484965266054652776169490) (lf 6241820755) (lf 1693419988130267192) (lf 14362001443)))) (node (node (node (node (lf 4764852231) (lf 15704899690) (lf 4764852231) (lf 4764852231)) (lf 12685058227) (lf 48934106488855) (lf 16980484317)) (node (node (lf 14429659287) (lf 14630518874) (lf 14429659287) (lf 14429659287)) (lf 8389107771) (lf 68725718491165) (lf 3522875)) (node (lf 10805813393) (lf 126458200129735) (lf 108807456308923179341512744) (lf 3309929)) (node (lf 4094042157) (lf 936862535504150670) (lf 16174948529) (lf 15369109520))) (node (node (node (lf 10537279629) (lf 133053121708086) (lf 10537279629) (lf 10537279629)) (lf 101717107957927) (lf 53332287348821) (lf 3318163)) (node (node (lf 50029725442067) (lf 16912449632) (lf 50029725442067) (lf 50029725442067)) (lf 1135011022027194524) (lf 53332555800657) (lf 3211591)) (node (lf 125356406571176) (lf 15638143177) (lf 58830516477995) (lf 3457393)) (node (lf 96768768688294) (lf 53331750363153) (lf 134156727763122) (lf 15369175064))) (node (node (node (lf 13892968591) (lf 13825065027) (lf 13892968591) (lf 13892968591)) (lf 8120639529) (lf 136903762043033) (lf 3375389)) (node (node (lf 33537319477275) (lf 136354877866086) (lf 33537319477275) (lf 33537319477275)) (lf 614467) (lf 133056612303075) (lf 3359063)) (node (lf 7046766631) (lf 15772278987) (lf 62129722712141) (lf 3424633)) (node (lf 132503030833297) (lf 102158438002440724053245970) (lf 136905641320629) (lf 10469810204))) (node (node (node (lf 5570256915) (lf 126457662455886) (lf 5570256915) (lf 5570256915)) (lf 11584834534455804051498) (lf 120960977551514) (lf 3309867)) (node (lf 87971266216078) (lf 56630151028807) (lf 1612345298024710182) (lf 3375457)) (node (lf 1342104577746755618) (lf 15906513101) (lf 9298240007367613317292) (lf 3441023)) (node (lf 133602945179827) (lf 5973385237) (lf 16712114361) (lf 15435874339)))) (node (node (node (node (lf 109962438312073) (lf 16912859260) (lf 109962438312073) (lf 109962438312073)) (lf 16443187381) (lf 12617996333166656798742) (lf 778303)) (node (node (lf 1253401) (lf 128657491050586) (lf 1253401) (lf 1253401)) (lf 4094074909) (lf 139103053766861) (lf 3440961)) (node (lf 319523) (lf 7047028807) (lf 132506789404873) (lf 3441003)) (node (lf 7315234829) (lf 1712209) (lf 64329148555315) (lf 133050571571216))) (node (node (node (lf 1171471) (lf 113262180548666) (lf 1171471) (lf 1171471)) (lf 101167352135846) (lf 48934106505241) (lf 3482023)) (node (node (lf 1270064574820999186) (lf 15705350250) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 4228358201) (lf 12986944728738600517712) (lf 3162443)) (node (lf 10846928731713944436742) (lf 50033081294923) (lf 1630361895557480490) (lf 3391859)) (node (lf 1450033) (lf 132505178595529) (lf 68727597867123) (lf 133051108442136))) (node (node (node (lf 44533509398541) (lf 1876035) (lf 44533509398541) (lf 44533509398541)) (lf 136901614297269) (lf 1117012018962432152) (lf 3195173)) (node (node (lf 103914386186389) (lf 136355146301546) (lf 103914386186389) (lf 103914386186389)) (lf 696393) (lf 893029) (lf 3490135)) (node (lf 7046766601) (lf 5436448843) (lf 68727060930637) (lf 3187075)) (node (lf 1080961228892078224) (lf 133605361361107) (lf 9298262528114529304756) (lf 131951865233436))) (node (node (node (lf 99516339658901) (lf 136353267253326) (lf 99516339658901) (lf 99516339658901)) (lf 103916399648939) (lf 53332555817045) (lf 3162419)) (node (lf 10738647182) (lf 47834057990151) (lf 127558852821190) (lf 3490145)) (node (lf 129204361732267) (lf 15906480269) (lf 62129722499121) (lf 83572547584016)) (node (lf 133053122248883) (lf 14832804051) (lf 2072701) (lf 16643981347)))) (node (node (node (node (lf 1269903) (lf 117659958689846) (lf 1269903) (lf 1269903)) (lf 1499191) (lf 119311441649815) (lf 2040049)) (node (node (lf 84628054252200188107210760) (lf 138553095848026) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103916399665309) (lf 1135028616763637916) (lf 3547567)) (node (lf 434217) (lf 7047028745) (lf 136905372803273) (lf 3178861)) (node (lf 12685025453) (lf 53331750412361) (lf 1666395641519685682) (lf 11678187544))) (node (node (node (lf 11745239183) (lf 12483076154) (lf 11745239183) (lf 11745239183)) (lf 1515577) (lf 66526963769417) (lf 3244303)) (node (node (lf 12550643867) (lf 16242221170) (lf 12550643867) (lf 12550643867)) (lf 4094042145) (lf 1859683) (lf 3359055)) (node (lf 127005875314855) (lf 12175328513094859710530) (lf 129207851638955) (lf 3539315)) (node (lf 7583703081) (lf 1728595) (lf 68727329415221) (lf 11678220316))) (node (node (node (lf 7674566190327676371080) (lf 16241279043) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 136901614280857) (lf 12765570287955625001034) (lf 3326245)) (node (node (lf 121508719730837) (lf 138554572243056) (lf 121508719730837) (lf 121508719730837)) (lf 1745097) (lf 1941733) (lf 3391835)) (node (lf 15637749927) (lf 5436448781) (lf 110016824881924623227781164) (lf 3416479)) (node (lf 32439284424723) (lf 133055538430163) (lf 66528306077753) (lf 1425443))) (node (node (node (lf 1237015) (lf 14362124374) (lf 1237015) (lf 1237015)) (lf 103366643826858) (lf 68725718605909) (lf 3424567)) (node (lf 53328528777241) (lf 98531217785703672605851654) (lf 1908841) (lf 3309923)) (node (lf 129205167055019) (lf 12322848423588720623686) (lf 1657386792527724592) (lf 100065222246416)) (node (lf 3825639475) (lf 16443449557) (lf 68726792364093) (lf 1425475))))) (node (node (node (node (node (lf 1006706695) (lf 1425509) (lf 1006706695) (lf 1006706695)) (lf 7852204085) (lf 1761367) (lf 16980549869)) (node (node (lf 47832446984199) (lf 133055269191766) (lf 47832446984199) (lf 47832446984199)) (lf 4094124085) (lf 68725987057741) (lf 3391803)) (node (lf 6509830169) (lf 127008023109831) (lf 66527500754985) (lf 3457383)) (node (lf 3288703019) (lf 114912858300559) (lf 16175145169) (lf 119856431841296))) (node (node (node (lf 1663147) (lf 126456051843126) (lf 1663147) (lf 1663147)) (lf 11437260579666835947542) (lf 118761685827734) (lf 3260675)) (node (node (lf 7969822186296669536392) (lf 16107044960) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139100905971869) (lf 6376087639) (lf 3293509)) (node (lf 1482925) (lf 13490512009) (lf 59930565173323) (lf 3375473)) (node (lf 97318524477583) (lf 62128917192781) (lf 133605898215603) (lf 117657945423896))) (node (node (node (lf 1433743) (lf 133053390143546) (lf 1433743) (lf 1433743)) (lf 66524279136281) (lf 119311441764505) (lf 3244315)) (node (node (lf 14698373275) (lf 128658296356966) (lf 14698373275) (lf 14698373275)) (lf 1441185969377509408) (lf 133606435250403) (lf 3162451)) (node (lf 3288670247) (lf 129207314784459) (lf 129207784521898) (lf 3252619)) (node (lf 97318524493969) (lf 50033618214931) (lf 112434676557187076642734132) (lf 117658213859356))) (node (node (node (lf 3422740499) (lf 13825212494) (lf 3422740499) (lf 3422740499)) (lf 33539064487979) (lf 120960977617098) (lf 3162411)) (node (lf 10805797015) (lf 125358554317000) (lf 1612345848116297798) (lf 3244381)) (node (lf 15637749897) (lf 14832738507) (lf 139104127639725) (lf 3359103)) (node (lf 92487031301390908245950482) (lf 7852433491) (lf 1693419988130136120) (lf 14630469667)))) (node (node (node (node (lf 2617434119) (lf 16107552880) (lf 2617434119) (lf 2617434119)) (lf 12148170901) (lf 12617996333166656897094) (lf 16980484285)) (node (node (lf 118209782161559) (lf 14630559834) (lf 118209782161559) (lf 118209782161559)) (lf 68723570860085) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 10805780625) (lf 1646665) (lf 108807751456828358694338600) (lf 3342697)) (node (lf 3288702989) (lf 114363102478478) (lf 1085497268139327664) (lf 126453501706256))) (node (node (node (lf 11611021453) (lf 136351656640566) (lf 11611021453) (lf 11611021453)) (lf 101717107957911) (lf 53332287348809) (lf 3326211)) (node (node (lf 50031738724379) (lf 15435874405) (lf 50031738724379) (lf 50031738724379)) (lf 516155) (lf 53332555800609) (lf 3293511)) (node (lf 1368103) (lf 15638012041) (lf 1630362445917470794) (lf 3482023)) (node (lf 96768768688270) (lf 62128917192721) (lf 1099011914909499570) (lf 126454038577176))) (node (node (node (lf 1187857) (lf 14362001475) (lf 1187857) (lf 1187857)) (lf 8120639513) (lf 136903762026649) (lf 3490077)) (node (node (lf 33537319477261) (lf 138553901154406) (lf 33537319477261) (lf 33537319477261)) (lf 680003) (lf 1876069) (lf 3408215)) (node (lf 3825606697) (lf 15772377291) (lf 62129722712109) (lf 3449251)) (node (lf 132503030800529) (lf 102158438020455122562727954) (lf 139104664576213) (lf 15369207836))) (node (node (node (lf 5570453523) (lf 128656685744206) (lf 5570453523) (lf 5570453523)) (lf 11584834534455804051482) (lf 990912328639266970) (lf 3326251)) (node (lf 87971266216078) (lf 56630687899719) (lf 128108608643271) (lf 3408225)) (node (lf 1342130966025822242) (lf 14027432077) (lf 1974385) (lf 3473791)) (node (lf 133603213615283) (lf 7852499029) (lf 136905641238745) (lf 15704342563)))) (node (node (node (node (lf 1269901) (lf 102266795671606) (lf 1269901) (lf 1269901)) (lf 12685058197) (lf 12617996332616565440534) (lf 25636356158)) (node (node (lf 31338296188951) (lf 131956025983066) (lf 31338296188951) (lf 31338296188951)) (lf 8389107765) (lf 121510733389981) (lf 3473729)) (node (lf 352291) (lf 5973352521) (lf 132506789404841) (lf 3457387)) (node (lf 11879686315) (lf 53331750412365) (lf 64329148424243) (lf 136349106503696))) (node (node (node (lf 43431850270727) (lf 117660227125306) (lf 43431850270727) (lf 43431850270727)) (lf 101167352135830) (lf 66526426882073) (lf 3514795)) (node (node (lf 1286299) (lf 16107044965) (lf 1286299) (lf 1286299)) (lf 4228325409) (lf 12986944728738600517664) (lf 3244363)) (node (lf 10847144904496058220550) (lf 58829174317131) (lf 130307900334283) (lf 3424627)) (node (lf 3288702993) (lf 114912858284177) (lf 66528306159701) (lf 136349643374616))) (node (node (node (lf 82209907429036952849072140) (lf 15435874371) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 101717107875993) (lf 1117012018828214424) (lf 3227941)) (node (node (lf 103914654638221) (lf 138554169589866) (lf 103914654638221) (lf 103914654638221)) (lf 696397) (lf 958565) (lf 3539287)) (node (lf 11879653543) (lf 6241755211) (lf 68727060930605) (lf 3219847)) (node (lf 1466419) (lf 133605361377491) (lf 9298276040562678857908) (lf 133051376877596))) (node (node (node (lf 117108525703317) (lf 138552290541646) (lf 117108525703317) (lf 117108525703317)) (lf 103916399648923) (lf 53332555817037) (lf 3277107)) (node (lf 10335993998) (lf 56630151012359) (lf 127558852821158) (lf 3514795)) (node (lf 12550774955) (lf 8707854109071898132620) (lf 62129454063665) (lf 85771570872336)) (node (lf 133053390684339) (lf 16443416787) (lf 68727329366109) (lf 16912449571)))) (node (node (node (node (lf 1400975) (lf 119858981978166) (lf 1400975) (lf 1400975)) (lf 31339772796967) (lf 118211661586583) (lf 16913465584)) (node (node (lf 101715631349911) (lf 827488) (lf 101715631349911) (lf 101715631349911)) (lf 139100906021045) (lf 1135028616360984732) (lf 3178821)) (node (lf 10773348927599370633250) (lf 99135754527527676485877768) (lf 8855486620552901755048) (lf 3244397)) (node (lf 15906250925) (lf 62127843434569) (lf 1666395090623021106) (lf 100065759117336))) (node (node (node (lf 13892722831) (lf 15369453626) (lf 13892722831) (lf 13892722831)) (lf 3825655861) (lf 53332287234073) (lf 3457297)) (node (node (lf 14698127515) (lf 16643981413) (lf 14698127515) (lf 14698127515)) (lf 3825606689) (lf 63229100089443) (lf 3408207)) (node (lf 127005875364007) (lf 12175328519691929477186) (lf 129758144512202) (lf 3178869)) (node (lf 7583703057) (lf 50033618231379) (lf 68727597867093) (lf 100066027552796))) (node (node (node (lf 7674638247921714299016) (lf 16643981379) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 136901614182553) (lf 12765570287955625000986) (lf 3162407)) (node (node (lf 8117288054694580748428) (lf 136355683172466) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1876169) (lf 2007269) (lf 3440987)) (node (lf 12416589993) (lf 7315628109) (lf 139104396091627) (lf 3441021)) (node (lf 63225878470707) (lf 133055538446547) (lf 66528305946681) (lf 12214255651))) (node (node (node (lf 47830433718291) (lf 15369683030) (lf 47830433718291) (lf 47830433718291)) (lf 103366643826842) (lf 68725718605901) (lf 3473719)) (node (lf 2214830097) (lf 98531217821732469624815622) (lf 66528037642343) (lf 3342691)) (node (lf 15772016811) (lf 12322848423588720623630) (lf 1657386792259289136) (lf 102264245534736)) (node (lf 4094074931) (lf 16443482325) (lf 1711436585663037532) (lf 13825851470))))) (node (node (node (node (node (lf 1543626759) (lf 1876142) (lf 1543626759) (lf 1543626759)) (lf 7852236853) (lf 48934106587207) (lf 16980549853)) (node (node (lf 10256632912558071889926) (lf 136353804124246) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 4094124077) (lf 53332555702301) (lf 3473723)) (node (lf 6509830161) (lf 117661570236615) (lf 66528037642313) (lf 3506535)) (node (lf 4094009387) (lf 113813078204559) (lf 16175145137) (lf 9664462864))) (node (node (node (lf 909820593553129612) (lf 128655075131446) (lf 909820593553129612) (lf 909820593553129612)) (lf 11437260579666835849238) (lf 118211594469526) (lf 3285391)) (node (node (lf 7969822190145161576584) (lf 16241279072) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139100905906333) (lf 6376087631) (lf 3342661)) (node (lf 1876141) (lf 14564335817) (lf 59930565173291) (lf 3408241)) (node (lf 96218744414351) (lf 53331750395921) (lf 134156727894226) (lf 119856968712216))) (node (node (node (lf 1695887) (lf 136351925076026) (lf 1695887) (lf 1695887)) (lf 3825639449) (lf 136903762043081) (lf 3277083)) (node (node (lf 14698373275) (lf 131956831289446) (lf 14698373275) (lf 14698373275)) (lf 1441184869865881632) (lf 128658297356515) (lf 3277139)) (node (lf 3825541159) (lf 129207314800843) (lf 1941613) (lf 3375481)) (node (lf 132503030849705) (lf 63227757748243) (lf 139104933028083) (lf 119857237147676))) (node (node (node (lf 5570224147) (lf 13825253454) (lf 5570224147) (lf 5570224147)) (lf 33539064422427) (lf 990912328639266970) (lf 3195179)) (node (lf 10805797007) (lf 1630279) (lf 1612345848116297766) (lf 3342685)) (node (lf 1400875) (lf 15906480331) (lf 130307900154029) (lf 3383707)) (node (lf 92487031319405306755432466) (lf 6241853525) (lf 1693419987324829752) (lf 786467)))) (node (node (node (node (lf 4764917767) (lf 16241770610) (lf 4764917767) (lf 4764917767)) (lf 16443154611) (lf 103366625961301253300994070) (lf 139104664395965)) (node (node (lf 14429905047) (lf 15369715802) (lf 14429905047) (lf 14429905047)) (lf 68723570860077) (lf 139103053766869) (lf 3375425)) (node (lf 88521223381137) (lf 5436416071) (lf 108807751488355205353373736) (lf 3359083)) (node (lf 7315267629) (lf 114363102445710) (lf 1990771) (lf 128652524994576))) (node (node (node (lf 11611119757) (lf 138550679928886) (lf 11611119757) (lf 11611119757)) (lf 101717107859607) (lf 66526963769431) (lf 3350935)) (node (node (lf 50031738707987) (lf 15436914790) (lf 50031738707987) (lf 50031738707987)) (lf 516151) (lf 53332555735073) (lf 3342663)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 1630362445917470762) (lf 3506545)) (node (lf 96768768655502) (lf 132505178595533) (lf 133605831098546) (lf 128653061865496))) (node (node (node (lf 26940249612303) (lf 14630469699) (lf 26940249612303) (lf 26940249612303)) (lf 94300641405253634983526424) (lf 136903761928345) (lf 3522845)) (node (node (lf 85837127663781805736280084) (lf 131957099724906) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 811075) (lf 827491) (lf 3424599)) (node (lf 7046832169) (lf 1053962173398221003) (lf 68726792478797) (lf 3473785)) (node (lf 1080961229026328720) (lf 120410953392339) (lf 139104664576181) (lf 126454307012636))) (node (node (node (lf 15944596496403) (lf 131955220676686) (lf 15944596496403) (lf 15944596496403)) (lf 11584834534455803985946) (lf 120410617757850) (lf 3211569)) (node (lf 10738679958) (lf 56629748359175) (lf 128108608413863) (lf 3440993)) (node (lf 102816082665643) (lf 15906611405) (lf 62129722695761) (lf 3506559)) (node (lf 133603213631667) (lf 7852433429) (lf 16712016057) (lf 16107044899)))) (node (node (node (node (lf 1400973) (lf 12214362166) (lf 1400973) (lf 1400973)) (lf 16443220149) (lf 119311441748167) (lf 2072825)) (node (node (lf 48932092846101) (lf 133055537627226) (lf 48932092846101) (lf 48932092846101)) (lf 8389107757) (lf 139103053766813) (lf 3506497)) (node (lf 417827) (lf 7047094345) (lf 136904835915977) (lf 3506539)) (node (lf 12684992683) (lf 62127843434573) (lf 1666395641519816786) (lf 138548129792016))) (node (node (node (lf 148435143614470) (lf 119859250413626) (lf 148435143614470) (lf 148435143614470)) (lf 101167352037526) (lf 66526963769429) (lf 3547567)) (node (node (lf 12550643867) (lf 16108003440) (lf 12550643867) (lf 12550643867)) (lf 4094107697) (lf 12986944728738600452128) (lf 3342667)) (node (lf 100617059377319) (lf 58829979639883) (lf 130307900334251) (lf 3473779)) (node (lf 7583703085) (lf 132505178595473) (lf 66528306159669) (lf 138548666662936))) (node (node (node (lf 114910844690577) (lf 15704342595) (lf 114910844690577) (lf 114910844690577)) (lf 136901614297257) (lf 1794139) (lf 3260709)) (node (node (lf 121506840682637) (lf 133057014022256) (lf 121506840682637) (lf 121506840682637)) (lf 11953940565911115726914) (lf 1876195) (lf 3211609)) (node (lf 12416524455) (lf 7315497035) (lf 110016382146554406048989228) (lf 3375485)) (node (lf 32439284441139) (lf 119861130461395) (lf 2039929) (lf 136349911810076))) (node (node (node (lf 116560313385109) (lf 119861129461846) (lf 116560313385109) (lf 116560313385109)) (lf 102816351084699) (lf 68725987057755) (lf 3326259)) (node (lf 1318945) (lf 56630687883271) (lf 127558852591782) (lf 3539297)) (node (lf 129205167038635) (lf 1695823) (lf 1657386792527921232) (lf 9663963152)) (node (lf 133053390700723) (lf 14295916693) (lf 68727329366077) (lf 12215238710)))) (node (node (node (node (lf 1663119) (lf 12214599734) (lf 1663119) (lf 1663119)) (lf 34638441930791) (lf 118761685926086) (lf 3162371)) (node (node (lf 119307817394327) (lf 1876064) (lf 119307817394327) (lf 119307817394327)) (lf 103916399599773) (lf 6510338139) (lf 3195205)) (node (lf 1417385) (lf 14027399367) (lf 9150634525732254580904) (lf 3309933)) (node (lf 15906349229) (lf 62128917192783) (lf 134706483716307) (lf 102264782405656))) (node (node (node (lf 11745239183) (lf 126456320278586) (lf 11745239183) (lf 11745239183)) (lf 3825655849) (lf 66526963769369) (lf 3277077)) (node (node (lf 120409073885339) (lf 16644874360) (lf 120409073885339) (lf 120409073885339)) (lf 1441185969646010416) (lf 106993846205060452603936802) (lf 3440975)) (node (lf 100067236446375) (lf 120410416455883) (lf 129758144512170) (lf 3277173)) (node (lf 11216124826914660876304) (lf 63227757764691) (lf 68727597867061) (lf 102265050841116))) (node (node (node (lf 7674638256168252850316) (lf 16912449603) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 833265998702641304) (lf 12765570287955624935450) (lf 3260711)) (node (node (lf 8117414157133615939732) (lf 138554706460786) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1745101) (lf 1892455) (lf 3473755)) (node (lf 15637815465) (lf 7315496973) (lf 132507057873101) (lf 3473789)) (node (lf 63225610002451) (lf 1744981) (lf 66527500640313) (lf 12482723875))) (node (node (node (lf 47830433718279) (lf 126458199326806) (lf 47830433718279) (lf 47830433718279)) (lf 103366643761306) (lf 68725718605853) (lf 3522871)) (node (lf 6509830173) (lf 118211393167559) (lf 62129454243913) (lf 3359079)) (node (lf 15772115115) (lf 12322848423588720590862) (lf 16175177937) (lf 9664225296)) (node (lf 7852171315) (lf 14832803989) (lf 1711436585663037500) (lf 14362722390))))) (node (node (node (node (node (lf 2617368583) (lf 15436464230) (lf 2617368583) (lf 2617368583)) (lf 12416622771) (lf 48934106587159) (lf 16980549821)) (node (node (lf 12282175639) (lf 138552827412566) (lf 12282175639) (lf 12282175639)) (lf 4094124061) (lf 68725987057693) (lf 3506491)) (node (lf 10805813401) (lf 126457663258823) (lf 66528037642281) (lf 3211625)) (node (lf 7315234859) (lf 114363102478534) (lf 132506789224625) (lf 9664503824))) (node (node (node (lf 1155085) (lf 131953610063926) (lf 1155085) (lf 1155085)) (lf 11437260579116744491030) (lf 1777753) (lf 3293443)) (node (node (lf 1269787) (lf 16643981408) (lf 1269787) (lf 1269787)) (lf 1135011022429913260) (lf 6376054863) (lf 3162439)) (node (lf 1876149) (lf 15638077641) (lf 59930564976683) (lf 3441009)) (node (lf 792729753094504590) (lf 62128917192777) (lf 134156727894194) (lf 10201333784))) (node (node (node (lf 13892968591) (lf 138550948364346) (lf 13892968591) (lf 13892968591)) (lf 8120639541) (lf 119311441666201) (lf 3326235)) (node (node (lf 1286173) (lf 133056342933606) (lf 1286173) (lf 1286173)) (lf 581699) (lf 133056343867619) (lf 3342675)) (node (lf 2751782921) (lf 14698537163) (lf 68727060930667) (lf 3408249)) (node (lf 132503030849681) (lf 102157552558725185994768402) (lf 136905641320661) (lf 10469769244))) (node (node (node (lf 3422773267) (lf 15369617486) (lf 3422773267) (lf 3422773267)) (lf 32439015923739) (lf 120960977617050) (lf 3244331)) (node (lf 10403111055) (lf 47834058006599) (lf 1612345848116068390) (lf 3318163)) (node (lf 58827831877675) (lf 14832771277) (lf 9298226494919463764140) (lf 3408255)) (node (lf 102816619602099) (lf 7852466261) (lf 16712114409) (lf 1876003)))) (node (node (node (node (lf 4765048839) (lf 16644423800) (lf 4765048839) (lf 4765048839)) (lf 12685090997) (lf 12617996333166656897046) (lf 1139544861982818492)) (node (node (lf 117659959230615) (lf 126458467762266) (lf 117659959230615) (lf 117659959230615)) (lf 68723570860061) (lf 121510733455517) (lf 3408193)) (node (lf 88521156264080) (lf 5973286983) (lf 136905372803303) (lf 3391851)) (node (lf 7315365933) (lf 113813011087502) (lf 64329148555347) (lf 131951059927056))) (node (node (node (lf 918828892453732493) (lf 12482797626) (lf 918828892453732493) (lf 918828892453732493)) (lf 100617327796375) (lf 53332287348761) (lf 3449251)) (node (node (lf 1270046982634954770) (lf 15704342629) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 4228341815) (lf 53332287299617) (lf 3424585)) (node (lf 56628540137479) (lf 1663051) (lf 1630362445917274154) (lf 3359091)) (node (lf 96218677297294) (lf 114912858316945) (lf 2007157) (lf 131951596797976))) (node (node (node (lf 44532435656719) (lf 786499) (lf 44532435656719) (lf 44532435656719)) (lf 101717107974297) (lf 977398781112287384) (lf 3178789)) (node (node (lf 85837127663781805736280076) (lf 133056611369066) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 630857) (lf 860261) (lf 3473751)) (node (lf 7046897705) (lf 1679437) (lf 68726792478765) (lf 3506553)) (node (lf 1080961229026295952) (lf 133605092925651) (lf 134706483601589) (lf 128653330300956))) (node (node (node (lf 10182981059645284720658) (lf 133054732320846) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 11584834533905444192282) (lf 1810525) (lf 3244337)) (node (lf 10738679950) (lf 56630687948871) (lf 127008828350631) (lf 3473761)) (node (lf 11745468587) (lf 14832738445) (lf 62129722695729) (lf 3539327)) (node (lf 102266796671155) (lf 14564368595) (lf 1121530463204868280) (lf 16241279011)))) (node (node (node (node (lf 1663117) (lf 113261912113206) (lf 1663117) (lf 1663117)) (lf 9002857885867424759956) (lf 119311441748119) (lf 2072817)) (node (node (lf 84628054252200188107210772) (lf 136354072559706) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8389107741) (lf 1135028616763703500) (lf 3522881)) (node (lf 811043) (lf 7047159881) (lf 136904835915945) (lf 3539307)) (node (lf 15906218155) (lf 44535523155985) (lf 1666395641519816754) (lf 85772107743256))) (node (node (node (lf 1187983) (lf 12483035194) (lf 1187983) (lf 1187983)) (lf 100617260679318) (lf 53332287332377) (lf 3383707)) (node (node (lf 14698127515) (lf 16241279077) (lf 14698127515) (lf 14698127515)) (lf 4094107681) (lf 12986944728738332016672) (lf 3375437)) (node (lf 127005338443943) (lf 12175256455500821782594) (lf 130307900137643) (lf 3506547)) (node (lf 3288670225) (lf 1080978823225868432) (lf 68727329415253) (lf 10469269532))) (node (node (node (lf 6493974569610265067656) (lf 16107044931) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 136901614297241) (lf 51133398278219) (lf 3309861)) (node (node (lf 121508719763613) (lf 136355548954736) (lf 121508719763613) (lf 121508719763613)) (lf 1679561) (lf 1908965) (lf 3359067)) (node (lf 11342766217) (lf 6241787981) (lf 110016824868412175078228012) (lf 3391869)) (node (lf 63225878454323) (lf 133055269994707) (lf 66528306077785) (lf 138548935098396))) (node (node (node (lf 116560313417877) (lf 14362083414) (lf 116560313417877) (lf 116560313417877)) (lf 846779546229620890) (lf 53332555816989) (lf 3359031)) (node (lf 2214830105) (lf 98530627489893313900199942) (lf 127008761233574) (lf 3162467)) (node (lf 12550791339) (lf 44535523139655) (lf 1657386792527921200) (lf 11678122000)) (node (lf 1482805) (lf 14832836821) (lf 68727329235005) (lf 12483674170)))) (node (node (node (node (lf 1400987) (lf 12214640694) (lf 1400987) (lf 1400987)) (lf 31339772698647) (lf 118761685926038) (lf 3187075)) (node (node (lf 101715094462601) (lf 15435874400) (lf 101715094462601) (lf 101715094462601)) (lf 139100906021037) (lf 6510338135) (lf 3227973)) (node (lf 1482921) (lf 14564270279) (lf 9150666052578913616040) (lf 3342701)) (node (lf 15906218125) (lf 53331750412305) (lf 134706483716275) (lf 10201096216))) (node (node (node (lf 13892722831) (lf 128655343566906) (lf 13892722831) (lf 13892722831)) (lf 3825655833) (lf 103972048106303450790821912) (lf 3277079)) (node (node (lf 1532059) (lf 16912449637) (lf 1532059) (lf 1532059)) (lf 1441185969646010400) (lf 106994141352965631956762658) (lf 3457359)) (node (lf 126455515512999) (lf 129206509478091) (lf 129758144315562) (lf 3309941)) (node (lf 97318524526737) (lf 63228026200147) (lf 112434528969722038816768052) (lf 10469531676))) (node (node (node (lf 7674638256168252833928) (lf 117661569302606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1116994424494424216) (lf 12765570287405265141786) (lf 3309863)) (node (node (lf 8117414155484147122316) (lf 138555109113976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1876173) (lf 57731273482311) (lf 3490139)) (node (lf 12416524425) (lf 100344827939109294114947084) (lf 132507057873069) (lf 3506557)) (node (lf 63225878437907) (lf 5973385299) (lf 1693419988130267224) (lf 13825064995))) (node (node (node (lf 47832447000599) (lf 128657222615126) (lf 47832447000599) (lf 47832447000599)) (lf 102816283967642) (lf 68725987057749) (lf 3211577)) (node (lf 2214797329) (lf 127007486189767) (lf 62129454243881) (lf 3408231)) (node (lf 1053944579064430763) (lf 12322848423038629232654) (lf 16175177905) (lf 113259361976336)) (node (lf 4094107701) (lf 16443416725) (lf 1711436585662906428) (lf 14631157850))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155a470c3d30839 0x6ec3bb48e389a2 0x15ec0c6855691cb 0x12841bc48e78aea) (w 0x134447348e9873a 0x45c27248e78aea 0xc9417148eb8222 0xe3c1c6833f11db)) (q (w 0x23c61c8838a91df 0x23ce1c7831d0715 0x15ea47ac1bb0f25 0x1d9437e48f791ca) (w 0x23ee044841e91f3 0xb8c19f853b0b3a 0x180c26d85cb05fa 0xebc08748fd884e))) (q (q (w 0x1d41c580ef01be 0x23fe00d801f002a 0x240644f84fb114d 0x1a32481c43d0f55) (w 0x10f43d749058eca 0xe2a483c8d71146 0x23fc29f49098036 0xebc1c5490b867e)) (q (w 0x1a5a487c041121b 0x244616186978c6a 0x240e4648903113d 0xbf417188fd1215) (w 0x181c302860309b6 0x1d2247ec5cd0b96 0x244e348890b8e96 0x24563a4874b0e4d)))) (q (q (q (w 0x167448bc3490a75 0x109c47e841d1233 0x6ec16148fd8c06 0x107419284529237) (w 0x185429d83870b3a 0x13c248ec5cb0c06 0xd2448e491f8986 0xcfc00d853e923b)) (q (w 0x107422388ef05c6 0x248622382e291df 0x180c26d891911dd 0xab43fa48ef8b96) (w 0x248e3a586ec9233 0x249e25b89258e92 0x13ec2ef49298bc6 0x23be477891c9257))) (q (q (w 0x184a48ec76d0c25 0x1d14496c6370ec6 0x24c63b28744925f 0x1d8a499c7650dd1) (w 0x24d630986e90eca 0x23e43a24937896e 0x13ec49584e31273 0x1a063b286809277)) (q (w 0xeac3c5493d8dd2 0x5ec407493f918a 0x1b9c32b49419276 0xb544a1c11b0d46) (w 0x251e49785e2928b 0x252624e82ad0482 0x250446b8893104e 0x252441149418b5e))))) (q (q (q (q (w 0x16bc4a088c9111e 0xc0c17286170c2a 0x180c29d84b90a7e 0xb8c19f860508c6) (w 0x1c0a4a0c4db05fa 0x252e27489498c62 0x4fa4a6c1550465 0x8cc0aa812902e2)) (q (w 0x22c47f494f846e 0xc0c3038941129e 0xcfc30286030a7e 0x23fe26d82fd05c6) (w 0x228c453893b113d 0x12e42ce859f11fe 0xbf4171833f0a76 0x23f447782e50606))) (q (q (w 0x185c30a85af09b6 0x23be2e685cb0c06 0x178247ec92f1255 0x24c433b48ff8e8a) (w 0x245e30189169263 0x1e8c4a0c0870465 0x24ac2f0843d0472 0x6c1c7494f89f6)) (q (w 0xaac30949518a72 0xb944a882791066 0x18dc37e876309c6 0x13ec25c894f0e8a) (w 0x25461a28462929f 0xab4120892f0bc1 0x254c4a7881892a7 0x13ec4a88875093a)))) (q (q (q (w 0x130c2ce859f10fa 0x221443b8881122e 0x185c30a85af11de 0x4fa477c6070c0a) (w 0x139c172838f0086 0x8dc119812b02aa 0x1bf404684fb09ba 0x253e11c8232922f)) (q (w 0x18dc3a2808d0bc2 0x147a48bc4fb122e 0x13c41c38139064e 0x245c461830309ee) (w 0x185c46685af09b6 0x147a48bc61511a2 0xe1c193895582b2 0x185418184f709e2))) (q (q (w 0x254c41249578c2e 0x234427d85af122e 0x21fc4ab88c30c2a 0x127430b88cd09b6) (w 0x114a48bc8ef1142 0xe1c19289538112 0x256e20e842512b3 0x107c3d6808b1049)) (q (w 0x1784213843d0482 0x1e324aec4fb1256 0xeac1c5895f807e 0x187c38c88e70722) (w 0x1c9c27184c10dee 0x1d2431b862f0dfa 0xb8c1a7895d0e8a 0x16844ad82e505fa)))))) (q (q (q (q (q (w 0x17c42c685af122e 0x22bc42a87eb0b96 0x185446884fb1142 0x136c43f89571186) (w 0x239e30b88ef119a 0x224448bc3d308c5 0x23bc43f860511ce 0x255e1b088ec91cf)) (q (w 0x256e20e801d071a 0xbf44aec34105c5 0x172c26d895b12c3 0x258e47388ef10fe) (w 0x1d8c4b2c7650e45 0x13ec309857b12cf 0x13c415581bb1186 0xecc193883f0f1a))) (q (q (w 0x841c6827b0722 0x25841a082e3003a 0xf4c2d08891093a 0x181c26d88e712c6) (w 0x234430b88cd0b96 0x23bc43f88a10c2a 0x10944ad895891cf 0x13142ce8303083a)) (q (w 0x136c477887f11ce 0x2022473c5cb0c2a 0x23be41284f50276 0x177c461824109f2) (w 0x18bc3a4892b0bc6 0x256608284b70dda 0x256e1d783b305c5 0xe1c1c889590f1a)))) (q (q (q (w 0x46a4acc5af09b6 0x4e432b81290302 0x209435182350c52 0x904123850505aa) (w 0x1e4461814f0472 0x24ac2f185df0776 0x1b243a4840b0822 0x1ba437686370c5e)) (q (w 0xebc3c68105096e 0xe4418e82e3069e 0x21543f585af09b6 0xb9424f842d115e) (w 0xbfc1b982e28c53 0x24ac02988c3004e 0x18bc31887490c76 0x6ec25b86ed0dde))) (q (q (w 0x257c2d784db020a 0x9e018849f085a 0xe2c01383ab12bd 0x118c44889590c52) (w 0x17342e586050c06 0x23442168617119a 0x239c450849f0c2a 0x230c17f895c804f)) (q (w 0x1d141b9c92b00a7 0x14a314c5af09b6 0x187c37b84c11276 0xe9c1d182d50d36) (w 0x1fac2c685af09b6 0x14e17288af10aa 0x1bb4317874906e5 0x102c1dd8053096e))))) (q (q (q (q (w 0x136c31486370d92 0x185c46685cb0b5e 0x127c30a88d1085a 0xb9401388e71142) (w 0xdce01080ee80a7 0xd1c448805301ea 0x23ba029c027070a 0x24ac2f188c30482)) (q (w 0x12dc376862f0e92 0xecc193878d020a 0xd041c682e30722 0x14c2d784db003a) (w 0x185c46685cb004e 0x127c30a88d1085a 0x11a2013c8e71142 0xe161a380538182))) (q (q (w 0x172c302802707aa 0xc22013c8e70806 0x130c314c38f11e6 0xd2429f853b0036) (w 0x1d0c38d463b8806 0x46c2ab865311df 0x155c477869e92b3 0x5e40d748ef85aa)) (q (w 0x257e1c8893692bb 0x9c301863b11cd 0x224c23b87d0804f 0x18ee172838e8c07) (w 0x204a473c2870fa1 0x21d24b0c2ab055a 0x22224b1c49d093e 0x258e4b188770946)))) (q (q (q (w 0xd1c1c7801908d1 0x13d40b0823092d3 0x13ec47b496b8272 0x25b615587f691ef) (w 0x12dc4b7c5dd0af5 0x1a3437487230586 0x21d4181888e92e3 0x19c63a8867092e7)) (q (w 0x78e08d81e30c9e 0x8824bac08d01e5 0x13b428e49778482 0xa2415e44ed8642) (w 0x25e610885d28a3b 0x25ee2de828b0bf9 0x25f618e83250845 0x15d44b2c9650df9))) (q (q (w 0xc1c1d682e292ff 0x81c0f74981863a 0x2616340868c9307 0x1f143e083450f9d) (w 0x255e1f78956930f 0x1baa4c4c13b09e5 0x3c24c5c7570eb2 0x224076498d8112)) (q (w 0x20624c8c7fd131f 0x264e07680870112 0x1fd24cac04901dd 0x10c40849978086) (w 0x266e31b87549333 0x1bc24cec2ab0581 0x268634a899f8de6 0x1cac35f49a3896a))))))) (q (q (q (q (q (q (w 0x1b0637986c0934b 0x1a3a33cc62f0cf1 0x1b5a4d3c7570eb2 0x26ae37489a98eca) (w 0x1a0a319c6330d0d 0x18cc36f49ad8eb2 0x268e4d182c08c67 0x46c31e87210ca9)) (q (w 0x18b4352406f80de 0x26be32c82d50c7b 0x184a4d8c303070d 0xcf423449b38ed2) (w 0x110c49049b58922 0x26de02288629243 0x26e625084a710ed 0x26ee43183470049))) (q (q (w 0x178a4dec7650ced 0x26f434649bf9226 0x1b324e1c2251383 0x1d9436449c58e96) (w 0x2726395876a938f 0x22124e5c9c50d79 0x8da4e6c8190482 0x124417149cf8276)) (q (w 0x2064216882a8923 0x271c37449d1903a 0x27563ac875693a7 0x275e40e8241114d) (w 0x46c33f87530ca1 0x276e02280ee93b3 0x19ca4eec0490355 0x189632a81e50c4a)))) (q (q (q (w 0xb52339c87b0251 0x230409449df8d36 0x46c316865893c3 0xb5410089428c5b) (w 0x250e1a384688cb3 0x169a4f1c04301dd 0x279e26a89e589b6 0x27a6236841b071d)) (q (w 0x27ae13d801f04f1 0x3ca4f6c9a10581 0x5dc40049ef8186 0x11402187fa93e3) (w 0x27d602180f293e7 0x12407949f7817e 0x27ee261853c93f3 0x1ae24fec49f0969))) (q (q (w 0x280637489ff8eca 0x1d6436c4a0386fa 0xe32503c6cb140b 0x25243674a098606) (w 0x1da505c41109ce 0x36610983fd01b2 0x13d2109c34708c5 0x4ec0d743fd8276)) (q (w 0xc24507c023141b 0x2846023838d0716 0x284e46383c1111d 0x285614482870fad) (w 0x184c16089050ec5 0x210a50cc297142f 0x6ba50dc7d3050e 0xa5c4084a1d82ee))))) (q (q (q (q (w 0x13ec2734a1f8f72 0x27664ec824c9443 0x1da511c4bb1141 0x136c2d240778416) (w 0x5dc0d54a2589aa 0x1ca2514c047144f 0x10b44074a2b8c62 0x11f44444a2d8ffa)) (q (w 0x14fa517c7c71152 0x15a2518c195033a 0xeda519c4d906d2 0x1c3251ac2d905ba) (w 0x1d2c3994a378eca 0x28e63b2872e8e67 0x22451dc10701d9 0x1c36482870c947b))) (q (q (w 0x24162ff89a7057d 0x17fc397c99b0e5d 0x28fe3a285e49337 0x1d242ff862f0eb5) (w 0x159e26c85668c5f 0x2906103820f04f5 0x22224c2c98504d5 0x1872521c863094a)) (q (w 0x43278a458ea2 0x10f42f14a478236 0x292e3ac87309493 0x1bfa526ca390e89) (w 0x166c27487310eb2 0x187c30e80008dff 0x187e4ea87248c3b 0x1cc611289310bc9)))) (q (q (q (w 0x1eca498c3f10935 0x1fd2527c23f0482 0x12844374a518482 0x128440b4a53914a) (w 0x12844384a55903a 0x12844544a57914e 0x12844304a5990e6 0xb8a521ca43093a)) (q (w 0x18d43444a5b8762 0x29261218a488c6b 0x131a52ec07901e5 0x1a043aa44c789aa) (w 0x19ea530c26b14bf 0x842a1467b8c62 0x29842ff4a63803e 0x6c00e854294c3))) (q (q (w 0x218c24f885e94cb 0x29a649285e494cf 0x14f2535c4fb0bc9 0x18c43494a6d8ab6) (w 0x29be0b281ae8c63 0x166a318c6310e51 0x12342484a7183b6 0x11b2539c4630923)) (q (w 0x26e45334a758182 0xafc4e082229373 0x29de17e849094cf 0x1a1453cc72b0e25) (w 0x6540cc81aa8d0b 0x29f60a981aa94f7 0x9aa33dc67b0e05 0x12743ff4a7f83b6)))))) (q (q (q (q (q (w 0x1c3e3ac870e9503 0x1a1613686850a59 0x43a541c63504d1 0x11452a4a85807e) (w 0x227c24e888e950f 0x295e1208a569513 0x1a6c361c7510d85 0x1ac63a886b09517)) (q (w 0x2a3616a83370d36 0x246a547c4f90bc9 0x2394405491b8c22 0x2a4e2a386009523) (w 0xc1a54ac9c70e45 0x2a5e212841f063e 0x15e254cc3d308d9 0x1d2c3804a9b8a8e))) (q (q (w 0x25364a6813e953b 0xe2a54fc303071d 0x7c0774aa18032 0xfdc1714aa38356) (w 0x2a9e024838a954b 0x742554c36308cd 0x255c2114aab8246 0x293652685e292af)) (q (w 0x1b2a12fc11d04bd 0x10cc2f14aad8eb2 0x73c08e81cc955f 0x73e3088684839b) (w 0x1c8a342c99b0b31 0x2594273499b937a 0x5ec0d749658af6 0x2ace024838e9563)))) (q (q (q (w 0x15ea55ac94d046d 0x1d5430047278e4e 0x291434d46378c6e 0x291a522c2d50002) (w 0x3ba0ecc1d503b2 0x7b411b4a47806e 0x1fec25387fc956f 0x2aee0f6827e9573)) (q (w 0x2af63fe84a30ffd 0x2afe30682150551 0x2282262c4d50989 0x2002560c86b0942) (w 0xc12561c7fb0942 0x27b42594ac5863e 0x2b1e1d584b693db 0x4a2564c6f30e59))) (q (q (w 0x8dc107817502aa 0x7b413d827f0466 0x2b361e9841e9597 0x119c567c3fb0b49) (w 0x26144ce4ad187a2 0x27041614985850e 0x189408d4ad38446 0xd740c889448c4b)) (q (w 0x1804123824907da 0xafc06680cf0bfe 0x64634686490eaa 0x16b21aecaa908d9) (w 0x13bc2634aa983da 0x2b5e2d8894695ab 0x1d9a56cc9350965 0x184c22c8adb940a))))) (q (q (q (q (w 0x2b7e24e847515bb 0x13d2570c3311489 0x118a571c327063a 0x2b9e2338ae58042) (w 0xafa574c297057d 0x30c13d49bf937e 0x2bb648c861295d7 0x2bbe29882670b35)) (q (w 0x18de22c86370dad 0x169427c85af0bbd 0x151c2954af189e2 0x57c191801095e7) (w 0x10444e984b695eb 0xf0c1dd8a4495ef 0x138c27f813095f3 0xadc2f14afb89d2))) (q (q (w 0x1cac36e4afd8966 0x1c4e29884590e26 0x85413c4aff866a 0x249c2f24b01841a) (w 0x229a493c4fb087a 0x1092581c8a90c2a 0x11d422e4b058606 0x2c2601385a8960f)) (q (w 0x2a8253eca7d035d 0x26ac2594aa18042 0x1a2c3a04b0b88b6 0x91c09885c10cc2) (w 0x10b449585e50492 0x13ec40187d90776 0x2c3e12585e4961b 0x107404584270f32)))) (q (q (q (w 0x3c58687fd084a 0x1c0427184e505ca 0x1da43b2874b0e8a 0x201c27d86130ec6) (w 0x7b425c84c312da 0x16340138b090b4a 0x185440788090772 0x200424e86171016)) (q (w 0x14ea584c2191022 0xfc1c64b0d8ac2 0x102c589c2e51623 0x1d943bb86c9162b) (w 0x249c3a283910756 0x13ec12581030bca 0x2c6608580f0962f 0x2b243784b1b807e))) (q (q (w 0x41456388f71593 0x18a247bc7770756 0xfc08580ef0042 0x243619e890c963b) (w 0x13fc58fc1b90aed 0x1a8c37386570236 0xf9c102829505aa 0x1c8c3aa85fb0c02)) (q (w 0x2c8e0f685a69643 0xafc406891912da 0xa4c2d782030b72 0xfc1a3838a964b) (w 0x12d415c8600964f 0xa4c59285fc9653 0x13f41d38574964b 0x2cb605a80ee9657)))))))) (q (q (q (q (q (q (q (w 0x287c01f8b2f8212 0xb143fd877712da 0x53c1ce83ab0586 0x1a340dc85770af2) (w 0x2cbc50f4b318e46 0xfc3ff84750c02 0x2cbe2f8896d164e 0x2cce24e8b270ffd)) (q (w 0xb5423f8b210966 0x1b9c38386a30a16 0x46c32886570ea6 0xb0c16081ff052a) (w 0xe9c3fd8777165e 0xe441ce83a30756 0x1f643fc85770af2 0x15ac30d85d51006))) (q (q (w 0x1d5439186e90d1a 0x26ba597c5f11662 0x2cc4259811b07ce 0x1ba440187d90ff2) (w 0x2cb24d7c3a70746 0x17ea596c0f5007e 0x2ccc3aa8811135e 0xe743fd83ab0eee)) (q (w 0x141c58f49af8722 0x1a8c37386570236 0x1854407843505aa 0x200c3ec87f9135e) (w 0x12cc1d383a30e46 0xeac3bb8b330dd2 0x26be1c8839d0ff6 0x42458fc0b701dd)))) (q (q (q (w 0x1ffc01f8a1f1663 0x204424e8ac30c02 0x26bc14986009667 0x2cbc4728b33096a) (w 0x26be3aa86e91022 0x147a597c0891635 0x173c2e381290abe 0x12dc50083789667)) (q (w 0x2cde23b87b8966b 0x204259cc28104f9 0x12ca59dc80b0ab6 0x15d2491c6cd1246) (w 0x11dc56c4b3d873a 0x2d060be8aba967f 0x2d0e09c851309e5 0x12ca5a2c399096d))) (q (q (w 0xe744054b47887a 0x2044374855b096e 0x2b643b184750eca 0x13042714b498c26) (w 0x1d9c3094b4b8df2 0x2d3e2438ad8969b 0x11dc40882a10f71 0x11d456c4b5188ea)) (q (w 0x2d56564857496a7 0x2d5e3ab87590ecd 0x2d6e2fd8b598c26 0x1e62352c6a505a9) (w 0x28604980f50142 0x178c25984110472 0x1d643a386eb0d96 0x204423a85fb0eae))))) (q (q (q (q (w 0x16bc1fc85cb07fe 0x11d41ce8b3a96bb 0x104259dc4b3096e 0x17ec03c8757155a) (w 0x172c408847516ba 0x1d542fe4aad8b5e 0x2d7e08e851a96bb 0x17bc30c86150ad2)) (q (w 0x11042d4841f0456 0x107a5b0c2dd0b8e 0x92c4934b63811a 0x15f4221880b0f32) (w 0xe2c20f80f50722 0x1274022808d01e2 0x27243814b65900e 0x202c27d84e30c26))) (q (q (w 0x2d9e04587989393 0x2d844078b651001 0x186428d4b61900a 0x7bc4c1811f0bde) (w 0x26c04f805696cb 0x2a8400c825d076e 0x67c28d827d0bde 0x15a408e819b033a)) (q (w 0x2d940f586190c2a 0x16942d4841f0a6a 0x2da616e85c70882 0x29245b5c0890f31) (w 0x1d5c3ac874716db 0x1fd42a284750bf6 0x20042e588110b5e 0x17925b7c3f9083e)))) (q (q (q (w 0x202c27d84e31272 0x24cc33b4b71900e 0x2dce02280f28cef 0x269c3004b75817e) (w 0xabc1448103057e 0x204423a8b750fee 0x10941728b710ab6 0xe3a4d3c2430a8a)) (q (w 0x269c20c8b75808a 0x1fd421384430f32 0x10665b785a50972 0x1cac4d3c76b0c25) (w 0x27264e4880696ef 0xe2c121857d16e1 0x1fd404480450f32 0x2de620f841d05ca))) (q (q (w 0x2de45bdc43d16d5 0x169425c8419083e 0x20145b4880f16de 0x138a20cc7ff16c2) (w 0x1064400497f92fe 0x2d8614487f68833 0x106620c830916e9 0x129448c81031691)) (q (w 0x110c400808d0f32 0x110e212841d084e 0x15e25b4c0f501d9 0x1ba439187551652) (w 0x184c3b187651653 0x246430a881108ea 0x12942a2880b073a 0x24cc2584b6f8c32)))))) (q (q (q (q (q (w 0x184c23a89338ec6 0x129430a896d1022 0x17ba5bcc80b073a 0x185412b856916be) (w 0x2de4213842f0f32 0x7b430c82dd100a 0x16a440085c716de 0xe744bf4b5f8b8e)) (q (w 0x1bcc3684b6f89f6 0x2b840538b0696f3 0x204041839901da 0x1bc420884b100f2) (w 0x1bcc07a86d10dbe 0x1fd448c891d1692 0x129440187d90ff2 0x202c2ad881108ea))) (q (q (w 0x1b462a282ef16de 0x2d263098b570c01 0x7b43fb896d0512 0x204423a86d116af) (w 0x12e45b7880b0ab6 0x2ab41ee85a50b52 0x1b462a284a505de 0x200440787fd145a)) (q (w 0xc1c22187fd16be 0x201c3ff84190ff6 0x9bc31a876e8833 0x297c300426f8c26) (w 0x106653a84188887 0x297e20e8349060d 0x1b445afc3490ff5 0x14cc2d285c7101e)))) (q (q (q (w 0x1b463ff88071002 0x1b445beca2d1001 0x1ff429985a50b8e 0x16941fc8a5f0696) (w 0x15d220cc4190a66 0x202c27d892b122a 0x1a5c57446d1900e 0x3d407749158dea)) (q (w 0x19f634c867c96ff 0x2e0630982230ede 0x2b625c1c01d01dd 0x95c2f74b858206) (w 0x26ba5c4c799170f 0x2d43b287b901fa 0x674576827d0ec6 0x186440585690302))) (q (q (w 0xb742a2880516ca 0x2e2e2e384750be2 0x184a5c6c6151459 0x1bac2f184b30566) (w 0x1d5c3ac87470ece 0x203c2d784750bf6 0x2e3e2e588110b8e 0x1bc4379875f0c01)) (q (w 0xa3c1354b918966 0x202c1ce86d09727 0x15d456484b08da3 0x2e5e13c87f6972b) (w 0x15a40948b4303dd 0x2e66261819702fa 0x13cc09c8b6d0fe9 0x202c2af81290a26))))) (q (q (q (q (w 0x1d643a386bb11d2 0x201423a85fb0eae 0x150c19788010a8a 0xb9418187fb1732) (w 0x201416e841d083e 0x16b41fc85cf0b5e 0x172c40885c7101e 0x2db620c84c30b4a)) (q (w 0x150c27883490609 0x4740cb8b331733 0x28b45564b338986 0x144c27882e51002) (w 0x2af459985690252 0x15143ff8b6d0ffa 0x203c2e7880505ba 0x130c2d285cb0b8e))) (q (q (w 0x2b945684aad8832 0x130c2d283fb155a 0xc1c20e44198832 0x6c402e8776955b) (w 0x136018804d01ea 0xeac568c03b0eed 0x1d8c3b286e90962 0x2cac5904ae58c26)) (q (w 0x1d8c3b287231667 0x1fe448c861315ca 0x201c40588030fb2 0x2ccc2584ae58716) (w 0x1d8c3b286e90e46 0x1f643fc89190c26 0xe74403880b1006 0x202c572cae50ff6)))) (q (q (q (w 0x2db618483869667 0x2cca5cdc0450715 0x2cce23a849d16ae 0x8c4472815700bd) (w 0x203c2e4812904aa 0x15e407a84fb0362 0x1fec1ce84b50aea 0x1bac3928aed1736)) (q (w 0x17ec3ab87590ece 0x151459985a90b5e 0x15941b48365069e 0x1574403880b06e2) (w 0x15844088475093a 0x2cce402841905c6 0x20025abc13f0461 0x47c09f4b339666))) (q (q (w 0x118c3ff4b9d8462 0xb8c1b683651666 0x7ba599c8050832 0x2e7e279813902fa) (w 0x83409485d30a2e 0x130c2d285ad0a86 0xd942b085651666 0x1066402841905c6)) (q (w 0x2b96405854515c9 0xaac144844304d1 0x7b42a187f702ca 0x10642a281d30b46) (w 0x26ae4d584b48887 0x17a4119808d07a9 0xa245cb4b3388aa 0x13e45c44b978502))))))) (q (q (q (q (q (q (w 0x12d42ba84270206 0x1d6437587250962 0x14d45cb86010eae 0xe742218b330b4e) (w 0x11d45728b9b0ff6 0xd3c2b083691022 0x127420c854505ba 0x25b45ac44439016)) (q (w 0x168c5cb82790c02 0x11d40cb819d0a86 0x110c30a88110ad2 0x127420c8545100a) (w 0x14d62b0861a8887 0x102a392c8010886 0xe741778575152a 0x8e403c80a0952b))) (q (q (w 0x1bbc2f2840f096e 0x1ca4395874d0d9e 0x1fec5b683910aea 0xfbc3fe8a2d152a) (w 0x1c9417183cf07ea 0x202c221880f09f6 0x10641dc8545100a 0x286400849d100e)) (q (w 0x29c06480dd0f71 0x116c064c0f50502 0x1d5436d8b3b0c02 0x1b343b2874b0dd2) (w 0x1fec177840b0d92 0x1864516857d16da 0xf3c1fa83f10ffa 0x157440882e308ea)))) (q (q (q (w 0x151440280a10ab6 0x127440384190772 0x7b44b640a19002 0x20445c58adf01bb) (w 0xfbc24e83b90c2a 0x2a545af44438832 0x110c4078a2d09f6 0x12741dc85451016)) (q (w 0xfcc2d38537065e 0xb8c1e787fd0a66 0x201c20c880506ca 0x102c1778b5e8887) (w 0x1d643658619145a 0x204423a84590db2 0xf3c3fe84430ab6 0x284197836505c6))) (q (q (w 0x10641dc8805093a 0xdf2050c801100e 0x1af425b8579009a 0x1d943a586e90e46) (w 0x127c20586c90d9a 0x7c2a1404d873a 0xd941b684690b3a 0x1ffc40283d105c6)) (q (w 0x1ee2221c4190142 0x127c5728487016e 0xd941a7836d08d2 0x1ff41b485611022) (w 0xb8c2ae880107a6 0x106405087ff07a2 0x109c2218b87100a 0x25fc27c842f0f32))))) (q (q (q (q (w 0x1a8c37386f90982 0x134215842905aa 0x163429087f90772 0xe7417788030fb2) (w 0xd3c1b88b6d0ff6 0x202c400836506d2 0x20141e882e30aba 0x2843ff83d30ffa)) (q (w 0x1362a288070832 0x13ec54a8b6d0ff5 0x202c026880f145a 0x127c1b2855d06d2) (w 0xf4c1e887fd05c6 0x201440080a10ffe 0x201c20c83b90a8a 0x2864b38612809b))) (q (q (w 0x1a6a221c3070845 0x158616a86f70ea2 0x138a34dc6e70e7d 0x2714207472589f6) (w 0x8a44c1474d8dda 0x185440849678bde 0xb8c2b2812892ff 0x13ca2b2c3f30b92)) (q (w 0x2b9628b8a958272 0x2cce2e481e90b4d 0xeac07a805f0eed 0x1d6437584b10966) (w 0x127423a85fb0eae 0x2cee00f846880bf 0x55c0a9805f0ffe 0xda41b884f30a86)))) (q (q (q (w 0x204428b836506da 0xfcc2e2856505c6 0x10642a288050b5e 0x259a02fc04d0986) (w 0x13c4279841502fa 0x1fec1ce8b9509f2 0xd941b489b10a86 0x151440282e307aa)) (q (w 0x134261805f0b4e 0x1a6c355405f8832 0x81400682f90b7e 0x102c207839d074e) (w 0x1d5436584b10bf6 0x1b643b287590dd2 0xcbc22c86370dae 0x15a43fe81970a86))) (q (q (w 0x17c16e83dd079e 0x1fe422a849d08ea 0x15142c688051006 0x130c26e84190772) (w 0x17c42ea880b009a 0xdb459d854280bf 0xdc61e882e306ca 0x17c2e2c7ff0986)) (q (w 0x106430a8811009a 0xb5202fc801100a 0x1d9c576469b8d3e 0x17ec57287570eb2) (w 0x130c2a285af0aca 0x204423a849d009a 0x159640284190c2a 0x1d8c57680dd0c25)))))) (q (q (q (q (q (w 0x1fec1ce8b290eca 0xf541b283691362 0x1154026854505c6 0x18544088475093a) (w 0x1ee234fc419100a 0x12d406580f501c2 0x1a8416a83a306be 0x8142df873d0e42)) (q (w 0x1adc37487550bf6 0x116431b86d70eca 0x67c2158543065e 0x15a43fe8197033a) (w 0xf741e783f507e2 0x15942d3869f05ba 0x200c3fc849d08ea 0x130c1dc85450b1a))) (q (q (w 0x17c2ea880b009a 0x201420c86151022 0xdc43ff405f9002 0x130c20c880500be) (w 0x14d4171405f809a 0x2e62065c05f100a 0x38608e81970a3e 0x4a427981e90279)) (q (w 0x130c5cf435f8a3e 0x1ba42584371823e 0x1b245cd87650722 0x56427b82e50816) (w 0x1274402835f06e2 0x13c229ac4c30a86 0x2e5427c8565860a 0x14d234fc7fb073a)))) (q (q (q (w 0xee42a2869f0692 0x28b43fe849d1016 0xf3c07083f30b4e 0x130c02f84190196) (w 0x12da29ac805009a 0xe4406d86e901ea 0xe2c00f80150eca 0xb94205801b0d92)) (q (w 0x150c1b8815909ee 0x130c1af83490986 0x1cac367840a81b7 0x15d427b872905ca) (w 0x159427c851f02b2 0x1ee406d87fb073a 0x169c070853508ee 0xfcc1f887fd145a))) (q (q (w 0x201406583cf07ea 0x130c20c83b90a8a 0x127402f880b009a 0x13c44aa84f680bf) (w 0x36e27c85748197 0x13420c805f0b89 0x1d645a6405f900a 0xd7e13680e18d06)) (q (w 0x20021b8c21504f5 0x24242a1405f80be 0x171626185358692 0x7a4182813d09ed) (w 0x130c2b285130252 0x1a0c2be85c48d07 0xb8c1e783f30b4e 0x201402f855f0aba))))) (q (q (q (q (w 0x13602684c30832 0x17e1c8832f16d9 0x246220cc28904d1 0x1bcc3b6861312ea) (w 0x204423a84b10de2 0x6c1c583910c2a 0xcfc29f849d003e 0xeac568838a8abf)) (q (w 0x1dda341c3910b8b 0x2e6c1d7869f820a 0x1d943748683096a 0x127423a86130ec6) (w 0x23448c897f067e 0x1342af8427083e 0x234212455f9016 0x1db43098919060e))) (q (q (w 0x11d425886f10de6 0x202c3fd839d093a 0x157c4bf8aad084e 0xd722afc80505c6) (w 0x157c341c7ff0182 0x157e400880505c6 0x1d9408286e913f9 0xe441d787630eee)) (q (w 0xcfc48c8b6d0c26 0x104a35bc7fd093e 0x4bc57c8ae10102 0x1b9c37c84c109d2) (w 0x10ac21482d50d46 0x1c0435f84b111d2 0x1d2c39586e90d9a 0x1d8c3b4876b0eca)))) (q (q (q (w 0x2bb41ce82ef093e 0x1fe435b87fb0daf 0xd3c29088030fb2 0x201c405880505c6) (w 0x11d43fe849f0fea 0x1a0e40282e30d06 0x2b8407680a708b9 0x163434188008d6f)) (q (w 0x25b2341c97f0abe 0x1db4394c61302fa 0x4144fe86f10de6 0x14fc1c883af0eee) (w 0x127c026833f16da 0x1c27449558ffa 0x1be432f84c115f6 0x10a416a86a30dce))) (q (q (w 0x1afc258837d0856 0x1d2c39586e90e02 0x1d8c3b4876b0eca 0x127c40187d90ff2) (w 0x2d2a4b3c39d05de 0x2be431384fd0dce 0x10441e180050002 0x1ae4364837d0816)) (q (w 0x1ba437987650e0a 0xbbc24f84b10de2 0x56428d49fd873a 0x21c06e823295db) (w 0x27f4217879904ae 0x25543fd89670c26 0x163440187d90ff2 0x201c405834f0a42))))))))) (q (q (q (q (q (q (q (q (w 0x11d43fe849f0432 0x2bee061896c92ab 0x184c40282e306ba 0x1fec4b387fd093e) (w 0x118c237836716da 0x16344aa87ff0686 0x2014171834f0a42 0x201c405855f0ffa)) (q (w 0x16a22afc6830432 0x2002341c5c903d2 0x1fd22afc97f0abe 0x200c3ec87f90dae) (w 0x255625c84e28daf 0x259e20889d30961 0x25fe157817d0fed 0xb9420e89530849))) (q (q (w 0x1d2c380895389c6 0x14fc4bf86130ed2 0xb8c19f853b0972 0x114a4bfc04d100a) (w 0x2ca620e84250116 0x12c459783ab0eed 0x23420f842708a6 0x138c37e87650dd2)) (q (w 0x25fc3fa8b2905ca 0x203c27d849d08ea 0xcfc29d84b91002 0x25fe026880505c6) (w 0x1ffc597c01f06b9 0x13419f853f12fe 0xb524bfc80505c6 0x1b9c1748b3b8d46)))) (q (q (q (w 0x46c25c865709c6 0x16ec2de814b0b4a 0x24ac2f2857b0b5e 0x1bcc3a787050e5a) (w 0x2e5425885530de2 0x118a396c39d09f6 0x11bc23a87ff0686 0x2b0c55684270e5a)) (q (w 0x1fe4400897f0ff6 0xd3c40388030fb2 0x203c405880505c6 0x242429f497f8abe) (w 0x2d7e25c85a49697 0x24ac2718b878b5e 0x1d943a587450e02 0x2e2627d87630ed2))) (q (q (w 0x16942d6820d0ba5 0xb5431e86609717 0xbd410e81450262 0x138c27285bb05d6) (w 0x1c1449585e50c26 0x1bc4379874f0eda 0xcfc5b683910962 0x28b423a872d0ff6)) (q (w 0xd3c40187d90ff2 0x128c403880f09f6 0x2e742e9421d8ffa 0x25b40f685a912f2) (w 0x874400463d9232 0x2e2c25c880b05c6 0x25fc402855f0be2 0x2ae4516872c843b))))) (q (q (q (q (w 0xd9c5b688010ff6 0x1ffc1a1846308de 0x1f643fc897f043a 0xb8c1a788071006) (w 0x157c407880b100a 0x1cac3b58728843b 0x12e44a987298e06 0x13419f853f0a76)) (q (w 0x200424e880505c6 0x1d2c0c687268edb 0x1b4438c87490aae 0x1bdc2d787510bbe) (w 0x1fe425c84c10b4a 0x14842c688030fb2 0x202c1ce880709f6 0x1ba415984b68aaf))) (q (q (w 0x2dc437e87650c26 0x201c27d8b8909c6 0xace405839d093a 0xacc17280890849) (w 0x2ab421384530aae 0xd3c400876d0ff6 0x203c27d880505c6 0x874403880b0abe)) (q (w 0x1c9e1a18a728da3 0xcfc5b683af11ed 0x155c159476d900e 0x28b43b687fb05de) (w 0x203c405834f100e 0x1c9c55e87fd0ffe 0x2122abc8051022 0x155c400476d8122)))) (q (q (q (w 0x204439387ff0da2 0x157c40282e3043a 0x155e0c688ee843b 0x138c27481490a19) (w 0x157e30c821c8293 0x2b2a368c10515a1 0xeb45a54727817e 0xb8c026833f12a7)) (q (w 0x184a4bfc21d100a 0x2cc3dc49339266 0x100c07a80fd1322 0x25b4043872694e7) (w 0x114c5398ad91232 0x20044028aad084e 0x1e400586b688a7 0x13a41cc83c30776))) (q (q (w 0x1c04258840b0822 0x1d2c37486d90d9a 0x1da407a87650eb2 0x184c56c87630ece) (w 0x127440187d90ff2 0x28b431e86b785de 0x25fc3fd84530ffa 0x201c400849d08ea)) (q (w 0x17c42af8b8b0972 0x185c4084453900a 0x87610e84530abf 0x114e1bd8a010969) (w 0x2c1e183bb15c1 0x13a41bc840b0a02 0x1c1435c86c909c6 0x1bc437486f30eca)))))) (q (q (q (q (q (w 0x18f617784b112ce 0xd0c0268b2f0a7d 0x8743ff880505c6 0x1ae654582d4843b) (w 0x280c25b46c98796 0x5f40468b648e4f 0x110420f8a5f0a7e 0x88c3fa4967900a)) (q (w 0x1b7e37986de92ff 0x3f43fb8b2d0f71 0x1ba434484b50832 0x1d8c3b787650d32) (w 0x185440884750c26 0x37606e89189407 0x2db41c88a03076d 0x18644008455157a))) (q (q (w 0x23a419886d69407 0x7b450187fb05de 0x14fc0b284190fee 0x74c02685210b1a) (w 0x1a2440084751016 0x1cac35f876f0d32 0x1ff406e86130ed6 0x186430a8811100e)) (q (w 0x2c82344c455157a 0x10141d184e30ada 0x1ba456c84b50856 0x1d2c38087630eca) (w 0x1dda36bc6130ed2 0x3d40828763948e 0x2c1c22c80a70dae 0x1d6436c8689065e)))) (q (q (q (w 0x11d406e86130ece 0x185430c88111016 0x200c3ec87f91002 0x1ff422a8abd05ba) (w 0x12e40268967100e 0x8742e385a90b4a 0x1b5e062846c8d13 0x297c29f801f08d9)) (q (w 0x9bc3fb46d98882 0x594053876784ea 0x259e0e9853f08da 0xbbc4748b770d7d) (w 0x259c19783450ff6 0x127c2e385a901ba 0x200440586d90ffa 0x13434487ff0c32))) (q (q (w 0x202a344c21d100e 0x15444fe46d991fa 0x1b6440349fd88ea 0x280e2a88b948db3) (w 0x1ada545c0730801 0x200423a8a2d01ba 0x3ba35bc7fd100e 0xeda55cc0b513e6)) (q (w 0x2af65b6838f007e 0x1e43bb8b1b0f31 0x12cc20883ab0126 0x1cac37486cf0962) (w 0x138c37e87030eca 0x201c40584fb16e2 0x9a449e84b08dfb 0x14fc5b681650722))))) (q (q (q (q (w 0x1d9648a84b28e07 0x2ae406b817d04f9 0xd243814915816a 0x126448a87f70512) (w 0x1fec2f881d3009a 0x2d4a24cc0dd1002 0x245606e87b901fa 0x1e6449ec10316a5)) (q (w 0x1264200891500e6 0x200423a8a2d01ba 0x1a2410e82dd0d6e 0x169425c85a908aa) (w 0x201c17782b28933 0x92c08189268567 0xb941c687990722 0x1ff437e803f163a))) (q (q (w 0x201c405880111ee 0x2c2458b49158c2e 0x2d4403981ef0f32 0x100430787b90416) (w 0x1fec48a846f08ee 0x202c4008a2d0566 0x12e424c88110c2e 0x13429085a50b52)) (q (w 0x1a24407821d100e 0x8c29d40738ffa 0x177a24cc53d0417 0x162c3ac84f90e8e) (w 0x4a42ff81cb0eae 0x1c742aa8181031e 0xb543bb86a30dce 0xe441cc8393073e)))) (q (q (q (w 0x27f425c880b0c7a 0x1f643fc87fb0932 0x11d429088051006 0x2c1c06485fe8d47) (w 0x1bb436d875b0966 0x167c24c40c988ea 0x32402f84b08db7 0x1e6202fc4750dda)) (q (w 0x29441258233010e 0x1d2c3a485e30472 0x2e3c35186db00be 0xfec4088801145a) (w 0x16bc2e785cb07fe 0xf74026858d00e6 0x201c344880f043a 0x4145a9405f8ffa))) (q (q (w 0x114406e8b1d0eee 0x109c35b87fb1002 0x173e070826a80e7 0x23dc1598b1d0ff5) (w 0x185c405880108a2 0x16a425c80731022 0x17c21383f90b4a 0x1a24407821d0ffa)) (q (w 0x23448c405f900e 0x201c392880a80e7 0x1a1c06e84188567 0x10f425886f10de6) (w 0xe2c1c880890f32 0x5940be801b0fee 0x2ab420f8a5f0a7e 0x2004344880f009a))))))) (q (q (q (q (q (q (w 0x280a20cc5a903a6 0x114627d872d073a 0x24843cc80dd1279 0x20142d48419084e) (w 0x200423a821d05ba 0x92c5b3441980be 0x1b441c546a394a2 0x12cc19783910d6f)) (q (w 0x1d2c37680c90962 0x2dec35185e30e92 0xffc1fd8aad083e 0x11d420c85af07f2) (w 0x1a24407821d1002 0x1ca429f40c980be 0x10741728a5f0566 0x203c30b805f009a))) (q (q (w 0x172c2d284b90d12 0xace10e80c91022 0x40c2f28913057d 0x183c3cc82810496) (w 0xacc21383f71242 0x16a440084fb01ba 0x204430b85cb1016 0x134402805f0192)) (q (w 0x1a24407821d05ba 0x17cc49d405f900e 0x326177845116de 0x11bc37e82e51579) (w 0x3243fd8951068a 0xb7440187d90ff2 0x28b42d284b9100e 0x17c3ff87fd1002)))) (q (q (q (w 0x202c344821d101e 0x1ee407e8b348193 0x1fec06882ef073a 0x119c4a8860f065e) (w 0x2044246840108c6 0x201c026880b0192 0x1ffc3fe8801145a 0x326344821d00be)) (q (w 0x19428083930d91 0x104420584e306f2 0x1cac36687010d7e 0xbbc3b4876b0e96) (w 0x259c19780d18c26 0xf742c688030ff2 0x1c0c3fb42b38ffe 0x14fc2368a1f04ea))) (q (q (w 0x25441a2846f091e 0x185c06e82b30ff6 0x74c4008a2d0192 0x1342d285a90972) (w 0x201c344880f043a 0x3263fe805f0ffe 0x163440187f901a1 0x1a24407821d07ba)) (q (w 0x1ffc57d8807065e 0x5943b340d180be 0x12e42d6853d03a6 0x20045168afb01a2) (w 0x119c4a880a70ff6 0x13406483fb08c6 0x17c3ff8689043a 0x2bec15940c98ffa))))) (q (q (q (q (w 0x254425c88010ff6 0xfdc2d285a908ce 0x1ff4064842707f2 0x203c10e8807009a) (w 0x32602f87ff0d12 0xfdc068c34b08c5 0x17c3ff80c9155a 0xd1453a40c9843a)) (q (w 0x17c3ff80c9043b 0x127410e87fe80bf 0x17e02f8ac31002 0x3263098adb08b5) (w 0x23a210ec2ef06f1 0x130c105427585de 0x13402f820b93f6 0xace27c85de80bf))) (q (q (w 0xf764078565145a 0x26fa1fdc3030839 0x136c2e843ff8496 0x106626b84ec8803) (w 0x174a228c4db12f1 0x135c28d448d89b6 0x146e26b851e89db 0x5aa28fc4d90ad1)) (q (w 0x133c284416b8226 0x15a626985c08a13 0xcea17dc2c705f5 0xb2419c433b8592) (w 0xcde16483368673 0x1432285c4cf0a15 0x134c2e1450d899e 0x16fe26985be8b83)))) (q (q (q (w 0x7820f2c11503c9 0x44409841e1822a 0x156626885588263 0xf2a2aac4d10aa9) (w 0xb2c1e343cb8596 0xf2616583c8878f 0x4ca0b4c11302d1 0xb1c17c41338222)) (q (w 0xbde16382f685f3 0x12f225fc117097d 0x45c26044bd822e 0x170e0218ab08983) (w 0x14722e8c49d160d 0xab44bb451d8556 0x78e08a81e28ba7 0x2b82344c49f15ed))) (q (q (w 0x128459a46bf8592 0x1b3624e8b528d93 0x2c2a36dc2cb15f1 0x10b431e46f1893a) (w 0x189e31380008c7b 0x2315c62b0001 0x188c00046218c42 0x188e327811a8003)) (q (w 0x46a327c6510235 0x195408d46518ca6 0x46e32b811a8ca7 0xb5232ac69d05a9) (w 0x1abc18d42d58d42 0x184e3b786128637 0x192a18dc74b0635 0x1a64320464b8de6)))))) (q (q (q (q (q (w 0x193634c864c8c83 0x1a9a32bc7510ded 0x1d4432d46998ea2 0x198e3a886628cb7) (w 0x193a332c7530cc9 0x1d4c32a464f8ea6 0x18863a186208cab 0x1a6a328c7430ca1)) (q (w 0x1c8432e469b8e86 0x639080008cbb 0xb52329c7210ca5 0x1b9c35542d58e42) (w 0x189e37386268d3b 0x191a350c6e71675 0x1a2c33046478d16 0x19ae345866a8cc3))) (q (q (w 0x18aa33ac68b0ce9 0xb3425f462b8d16 0x12f616684bc897f 0x12fa260c2cd0981) (w 0x133425e44bf899a 0x130626684c0897b 0x1062264c4d50991 0x129c31e441982b2)) (q (w 0x1a2e17283868c7b 0x1aea10ec3350439 0x2ac5c946a7940a 0x1abe11589828d57) (w 0x2512373c287057d 0x140c4a246f38626 0x24b434646f78a02 0x1c0605085788dfb)))) (q (q (q (w 0x8d2381c0450719 0xd041c547218256 0xcf45b64729808a 0x1cb64e5837e8e57) (w 0x16b23a1c3f1159d 0x117a3a3c5a707e6 0x2b40b44749940e 0x2bcc53c89a68e97)) (q (w 0x18723a8c8091016 0x1a844ef86690e96 0xbc4173818706b6 0x14ac298845908be) (w 0x269453c86df06f2 0x1fe440189a7123a 0x9ea0c3c3350fb2 0xa543164669816a))) (q (q (w 0x1d4e05f80ee8e97 0x2d7a3abc2e50195 0x11450447598772 0x1da637e82c28ecf) (w 0x3c23b5c3b90b51 0x59c4a2476f8062 0x202c2a38b4891ef 0x74c4a749139012)) (q (w 0x1c062a38700922b 0x1ee414480bd0fed 0x119a49dcae9057e 0x253e053893d8772) (w 0xdf24b3c3eb1289 0x1162179c03305e6 0xb941bc46a78d4e 0x25e634b82be92ef))))) (q (q (q (q (w 0x3b417280790825 0x151c19a86369307 0x27f637e82be937f 0x17fc355859308b5) (w 0x164e2c985fe8d57 0xee422b89770839 0x280e0cb851e92ef 0x201a504c53b0a86)) (q (w 0x1fc2074a5f8196 0x18be31785e294eb 0x2ac62d8847d052e 0x1c7255cc6a10e11) (w 0x2af60c785550d42 0x2b2e32787070a11 0x11a2567cb8308d1 0x25045284adb8186))) (q (q (w 0x24b4346893b0472 0xb941778a5e9277 0x7cc1184a5f900a 0x2bde1e68ae695c3) (w 0x204257cc0c101dd 0x15444a24afb8b62 0x2842ba4b078aa6 0x2c262a385748143)) (q (w 0x2822585c32f08c5 0xee420f4a09868a 0x11f405586aa962f 0x23a417886da8d57) (w 0x1f644018335030e 0x61e48e86c1073a 0x297a58ec8050251 0x102c17788070986)))) (q (q (q (w 0x2b7252fc05f0772 0xddc2584add866a 0x28144cf840b08b2 0x26cc5a6891d138a) (w 0x2600482fa965b 0xbee1ce837b11d2 0x1422597c39d1265 0x2cd64a385df029e)) (q (w 0x23ea59dc3c11659 0x2d2e56e8b498772 0xee429d832f08b1 0x15d25a9c05f0986) (w 0x14ac17d88e909be 0x24b438786c10e46 0x202419a8b4d123a 0x10b421c8545009a))) (q (q (w 0x1c7e316871e85f7 0xdec1bc86a90011 0x2d7e21c84a90caa 0x17ea5b2c103057d) (w 0x52c2f04b6793aa 0x17ea5b7c5070af6 0x29cc3cc4b718a8e 0x12d4516843d16ef)) (q (w 0x2dee1ce880f165e 0x2e0e078801901d9 0x1ff41e0840f00f2 0x12dc081879914e6) (w 0x16640fd82be9713 0x6e408d85b5048e 0x25dc3508971036a 0x109c51684390956)))))))) (q (q (q (q (q (q (w 0x2dec23984711712 0x2de4360892d073a 0x184c34b891d133e 0x1f6440789b30e66) (w 0x25c24bbc8030ff2 0x1ee43cc810d11ca 0x12d425b8477087a 0xee420e4b7b81ea)) (q (w 0x267c5bd89769713 0x203c1ce892d123a 0x2e3e0a1811a92ef 0x15525c9c3d90839) (w 0x2e5e2fd85ff031e 0x12d41cf810b0eed 0x1c6c2aa4b9981ea 0x17fc1c98abc8aab))) (q (q (w 0x29cc2d884b50bf6 0x1fe440186171022 0x28b45a689d51016 0x10f43cc84350872) (w 0x14442784abd901e 0x2d2c55e4b9d8602 0x109c516843d0f32 0x203c48e899f12ee)) (q (w 0x16c457e85fe957b 0x2af457ec6171022 0x2d344cf890b13aa 0x202c407891d1366) (w 0x22c09e4abd92ee 0x2dde0818b76973f 0x202c55e84750abd 0xc04278497792ee)))) (q (q (q (w 0x24d453984b4957b 0x1e64516880b073a 0x2e72539c80f087a 0x1a41e44b9d8986) (w 0x2e8604484228793 0x1325d1c2950235 0xf2422c4ba5973a 0x241bc43c98ba2)) (q (w 0xddc271400986f6 0x1b1437c83c90982 0x175c1c982d50d42 0x27544cf85fb096a) (w 0x2d3448e8a9d140a 0x15145d288071366 0x202440687f91006 0x10d421e87991696))) (q (q (w 0x2e962138439085a 0x17742c581b10585 0x2e9e1bb84e309f2 0x2d4c25a88070722) (w 0x1a5c54e8a05133e 0x26cc5a6891d15be 0x130402f83b90c26 0xb8c1a786a10df2)) (q (w 0x200c402805f079e 0x2d2c404880d0ff2 0x10e421a843d0f32 0xf225a9cba5084e) (w 0xe4c16a86c5174e 0x28144cf84b50722 0x2d3448e8697153a 0x201c25c86131366))))) (q (q (q (q (w 0x2e945a98b9d0932 0x1fe44018b4b1012 0x10b421c8427101a 0x2ddc21e8799086a) (w 0x28b453986171022 0x2cbc1e4c977101e 0x2d2e5bb8ad894e7 0x130c5c54b538792)) (q (w 0x13a4005861c973b 0x277c37c84c10822 0x267c25883930d42 0x26cc48e89c5153a) (w 0xbbc59683bb0786 0xc2c5ce8807174b 0x14842ad804d05b2 0x1f643fc8803100a))) (q (q (w 0x29cc4058977101a 0x2d4c3fe8b2d0772 0x141bf4a738792 0x1b6c5d3c2f10822) (w 0x267c25883990726 0x26cc48e89c50d82 0x200c5398809066a 0x2d4c3fe8b2d0fb2)) (q (w 0x130c4034a738792 0x17c1858499174a 0x1f643fc88030a42 0x2e9659683b9101a) (w 0xe4c4ef8ba70c39 0x1b044cf84b10732 0xcd44d9891d138a 0xeec5398ba51012)))) (q (q (q (w 0x2d4c3fe8b2d0786 0x25dc3ec87f91006 0x247c40443c98792 0x2d7c180833514e7) (w 0x15d427c84fb100e 0x24744d386c11456 0x1aa4254842d05f6 0x1fe440184390caa)) (q (w 0xbee2a2847108e6 0x41c596c08901d5 0xc45a4845f014e 0x247450286c106f6) (w 0x156c4048335169a 0x11d440882fb1016 0x12a421384770f72 0x14ea17dc43d0f32))) (q (q (w 0xcd4404855b8986 0x200c4038b5f065e 0x10b423884730ff2 0x117c0538b2c96a7) (w 0xcd41bd80311692 0x15d42bd818d11c6 0x28ac5bd8b5309f6 0x24b450286c1133e)) (q (w 0x11d45a6891d134e 0x10f43cc84a9084e 0x200c21c869b0e36 0xbec23884730ff2) (w 0x185c40542fb901a 0x11d440882fb165b 0xf244078977145a 0x2d4e180842285f7)))))) (q (q (q (q (q (w 0x2dee2f282030ad1 0x267c5d2cb77096d 0xbec405839d123a 0x2dee5bd85de974f) (w 0x11d44088617174d 0x115c4744ba78792 0x61c5394ba98816 0x1be44068807097e)) (q (w 0xbbc3fc88030d42 0xb5439e8b7b09f2 0x1b045d482e505ce 0x26cc48e89c51216) (w 0x11d423987f91006 0x2e9c3fe8b2d08e2 0xf2423a8811101e 0x169a0c3c2fb12ee))) (q (q (w 0x8d217dc1e90b9a 0x2c7411c86a30272 0xa0415282a3057e 0x17362ce8b288793) (w 0x51c001821f0261 0xc6c1be84e70bca 0x197416a83990a02 0x242c54e87f91006)) (q (w 0x7fc3508ba28007 0x177c2fe814f0a02 0x1b141e585b115ae 0x185c40884830006) (w 0x1f643fc88030a8a 0x1b045a689d51216 0x104403283e1123a 0xbbc4d989c50816)))) (q (q (q (w 0xd5c1a98378828f 0xdf4002862a843f 0x91c5d182c08637 0xe44256858b0362) (w 0x140435086a50636 0x2b5c2ef814f09f2 0xf2c30b88110b62 0x51c10f80030d8a)) (q (w 0x102c20883e100ca 0x1a5c4e2890b0d82 0xbbc30989b3123a 0x203c3ec87f91006) (w 0xe51687fd030e 0x4640a78569128d 0x1c1c39f8b7b0a12 0x26cc48586550d42))) (q (q (w 0x104403283ca8233 0xf1418d41478816 0x1a6c173840b0822 0x142624586e30dca) (w 0x13c439d84f916f5 0x12e440384bf0cae 0x3ae05b80ea8cbb 0x1941e5831b0d8d)) (q (w 0x14aa1e5c40b0822 0x2bc426188091616 0x1c3c4d9890b0772 0xb9440687ff169a) (w 0x134288891e8dcb 0x25dc295880892ef 0x12fc0a382e506ee 0x1a844ef86f90d86))))) (q (q (q (q (w 0x201c3fc88030732 0x11a2539c80d0a8a 0x2dc5674b0b803a 0x29cc25b80f51747) (w 0xe643504a738ffe 0xadc14a84b70236 0x2b5c2fe8249048e 0x11fc3dc8a730b62)) (q (w 0x185c40884870906 0x1f643fc88030a8a 0x1ff42378187101e 0x26cc4e28003145a) (w 0x267c5a689d50e1e 0xb9c1e54a73923a 0x2dc2334ba78732 0x242c59a4ba98772))) (q (q (w 0x7a458e4b359366 0x46c11985130302 0x52c11c8a510b16 0x17dc16082bf0362) (w 0x103c03c8b350b7a 0x200c1c884ad1752 0x1a5c2b5846f0fb2 0x201c4d989c50c26)) (q (w 0x3aa0c0c4870f72 0x3ae03c80f50062 0xcbc5d4c0b708d1 0x103c075837b1757) (w 0x2cd42f986e5175b 0x51c3dc8181096e 0x1be43618487097e 0x1a844ef81190e0e)))) (q (q (q (w 0x15ac23788030caa 0x1ffc406899f100e 0x271448e86c1174e 0x4663fc87d91366) (w 0x46608c84830abd 0x60632a87071669 0x12dc20880eb06f9 0x1ee40c0839905ce)) (q (w 0x204424384830b62 0x1fe440181190c2e 0x1ff40c387ff101e 0x2714001856b145a) (w 0x24744cf86c11366 0x11fc2af400394e6 0xd2c23440038006 0x51a372c0bb0233))) (q (q (w 0xc2c16a47078d72 0x51c1dc86c500be 0x20343fc88030816 0xb8c1e8805e8d8b) (w 0x6242fe4a73900a 0x7e408d85530af2 0x1a8437c84bd0b2e 0x2b5c5b785df0a0a)) (w 0x26cc48587330b62 0x269c5158b4d13aa 0x16df 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(1,5030634333488501071652578610765886),(4,6775131975356348764950071230414920),(19,1139545412208287850),(38,1094505017351143598),(41,14765744330),(47,1094503916161794222),(55,2028448950009426134912252296470546),(57,118209178165311),(59,116560246309013),(80,4169450606599028211774),(100,3468402267056396288026),(101,74962256293719262832951494),(104,129207382008018),(108,14832607381),(109,1657452763561164880),(110,133602676686911),(112,21140062270),(117,986374632271699983),(140,129207382007962),(141,14905419600110310195234),(152,1324087979945549830),(153,1324114368224616454),(163,6937420966373282454330931436748870),(164,7302553858654636807934968194465862),(180,163831125213227),(181,163834346438699),(192,1349352994140615009894773513191915568402808894),(195,74959820719945506764742718),(200,37635061122558941113532725040695399767889152286746),(230,131953275027600),(231,267427390867306544109615136794),(236,2028404386284037923462673126932486),(240,11289668611578937106450),(241,282280554095039643588122443794),(242,11289920815357093109778),(261,133606502392039),(265,120960977617103),(270,826976288808761382545797021775),(271,12322848430735546228806),(303,1116994424494465176),(311,3468267141473241481242),(314,100949475365906288218857546),(345,1693481561117065304),(362,14794739153262386675778),(377,100949106390483070995275783),(379,12027664488512367419398),(380,12027736546106405347334),(381,1139544311555612853),(397,67963555842068352477073370509482319890),(411,1486237360290627659),(412,1486246156383649867),(413,1486246157188956235),(430,120410617782426),(431,3468267142023601274906),(440,1103484725191131290),(441,13624410254),(450,14765744335),(483,12470404365078758055954),(484,435603471179936920986525930695827493732384),(485,31243321877580584061201579937868077580969868541986),(494,62478746411469361995532299337028501601),(509,1040450275608510671),(510,1044962120432017583),(511,36574286084318489246695449),(512,1135041812513849524),(524,136355079839911),(545,8486475169637231820950),(552,1135043461982617785),(553,240188780772685958084458446862),(582,1135043461982617780),(584,1139536064883155144),(588,15839617250),(606,194620672491619),(607,194621209362531),(608,194621209395299),(610,15705358563),(611,16242229475),(612,16242262243),(630,1080992019110232232),(644,140707412827003920436571246590026510160034605582316032367201107996),(645,13282196222757367775272),(646,13282196226605859799080),(653,1117024664621220008),(654,1441220604195176496),(655,1135039063399170220),(666,129207784571087),(682,14610325769466728251436),(683,2515288693821595292415957181939761),(684,13429788193594314162220),(685,1094504467595583690),(687,16174661756),(688,13097638698481107927106),(690,8560329705974331457736),(691,1135037413930401964),(692,13724936101522781667380),(713,114852565067372739238002739),(735,13724918087124272185396),(736,13724936103172250435636),(737,15772016806),(738,62871780481830022663643217),(742,5030644245775483433262286930231479),(743,3468267142023601340442),(744,12765709902292852490266),(745,1396182408629731366),(769,8855419025868775497821),(777,28991799358),(782,1751936541212688390),(783,3121521),(784,1787965338231652358),(785,14315123789751604543522),(786,2312442300355490579888528234397714),(787,1823994135250616326),(788,1035945575932575886),(789,1842008533760098310),(790,15089887040847405711394),(791,37783396497491139636985912),(792,3023169),(793,2842939),(794,3547451),(795,309517654286876930768894509116),(797,113813010628679),(798,1349335297463611990350640413746811213680492578),(800,3547417),(803,3350811),(805,3514653),(806,3547421),(807,14499591230488700059682),(808,14647165183078376472610),(809,14794739135668052885538),(810,14499591248083033849922),(811,3187043),(812,16617053857906804222971012032785301525),(813,3186983),(814,62477732149833183893568794835211190356),(816,3350823),(817,3186987),(818,3219755),(820,103366643826845),(821,3350827),(824,3186995),(825,963869287847886934),(826,3350835),(827,2892087),(828,3449143),(829,2941239),(830,3547447),(832,3383611),(833,1121529911972389045),(834,37783212025546802511446066),(836,29319698144468883111936022),(837,114363102478407),(843,3547457),(844,3187015),(845,14647165200672710262850),(846,3318087),(847,95667176087585),(848,14942313105852063088706),(849,968369587530702905),(850,15052993570294320398402),(851,12359741918334014865482),(853,517286693199630297392364062807907637878813),(855,102266997989527),(856,3187019),(859,7674777890848391307297),(860,12507342888122402275394),(863,2028466290842674116885172300431366),(864,3514703),(865,3187027),(866,465545327549641549699088304010208299548742),(868,29319698112943136233275424),(870,4612122917624927993888),(872,932340789974671393),(875,120410617757883),(876,594280738511622310112944390206),(877,247615514129579597174357114886),(879,3514715),(882,129207382007965),(883,11806195462790361382941),(888,29319845736440270149648410),(889,16617155289764583561958767352223170594),(891,20106703344301110340738612848971055138),(894,21542715454),(895,34760417784597621097512998),(896,37783101309054662612598832),(897,13960339654),(899,3813582614325309221811945441273082303073534018),(902,2974017),(903,3416427),(905,264948790558054204299589271594),(911,13466573562360965169186),(912,101167351906343),(914,13208413754460270772294),(915,240188780625112005494513598478),(916,13960339661),(917,69521315265630145689002184),(918,12654889816365401161742),(919,3121523),(920,299612924825278217823925354518),(921,3449203),(929,133605831188693),(931,133605831123122),(932,12654889822963007832090),(933,123617277192007761833295906),(934,13023824702788267032598),(936,594281947437459929245023813694),(937,12550668430),(939,74962256293719262832951367),(940,134156726853715),(945,95668250296336),(946,2535541389237231524970940831367197),(947,127008023118031),(948,423372453591777312),(949,134156727500883),(950,10257078785413855985670),(951,10738647055),(1136,1094495120471548102),(1137,13429788191944845393964),(1138,95667176218673),(1139,1080949679992578107),(1140,12322934001327489499206),(1141,196819561537571),(1142,1026940026280878284),(1143,2515288693821595292415957181939756),(1144,113813010628689),(1145,113813011112078),(1146,1116971880479072305),(1147,145657470096019569166547312004427082432546),(1148,3383655),(1149,118761685926041),(1150,36574286196931022201487422),(1151,1855549574715605048),(1152,1117019159009239136),(1153,1117019161626460249),(1154,37783211921947516931080224),(1155,1117024659184681049),(1156,114363102478507),(1157,3449209),(1158,986402131606118542),(1159,932357836364963985),(1160,1950092727270375456),(1161,594281947437459927045866242108),(1162,100615380738099),(1163,1094495670428688586),(1164,12215238719),(1165,11806425166162566578193),(1166,28723363902),(1167,1094503917638443206),(1168,1026940026482163865),(1169,12654903335411828588576),(1170,3088737),(1171,2454451367624149564049094705676313),(1172,299616551934922587820161171488),(1173,13872496542763753201752),(1174,27716730942),(1175,25300811838),(1176,1135028616293875868),(1177,3579091739248066953278),(1178,23690199102),(1179,3579091737048506679328),(1180,3088743),(1181,36391227084371507210166286466624765984),(1182,120960977158227),(1183,8855473062466563088465),(1184,101167352135833),(1185,120960977592474),(1186,2028448957264014187371642338213922),(1187,4464634535077439062072),(1188,3481959),(1189,1914086473058533414),(1190,8486326530506415726742),(1191,120960976576539),(1192,1058466873409683663),(1193,8892393622246572794058),(1194,1612413468148555846),(1195,68916704768359992030445718),(1196,2515288693821595256373964144181282),(1197,1026937277300465809),(1198,1058448728514674830),(1199,7711175923657400107040),(1200,12483739711),(1201,14631485535),(1202,34155991790795352554471462),(1203,19441987909594579362542394847122489378),(1204,120960977592518),(1205,1040440377856114857),(1206,12483674175),(1207,111225640025567413313937456),(1208,8356652372349728772538716555444256),(1209,8043712770668483002454),(1210,118209782169742),(1211,73451135939714570174120110),(1212,1950092727538876448),(1213,14020088512500382261301),(1214,118211527385238),(1215,93698466418637015097950230),(1216,8892366596800853450951),(1217,103370500101852739922485330),(1218,18740527145033821730349082),(1219,7490080713748104462364),(1220,1044962122311065775),(1221,3121505),(1222,118208238657678),(1223,118208238665881),(1224,783714306428706902),(1225,720660613042978870),(1226,113811198836890),(1227,12214984758),(1228,16912605308),(1229,3023159),(1230,1441184870067208224),(1231,3514721),(1232,2892097),(1233,240188780772685948737670217760),(1234,3481935),(1235,28454928446),(1236,3383643),(1237,12802477288001504935968),(1238,3416379),(1239,8356976731076730650163936391168032),(1240,1040449725382910154),(1241,28186492990),(1242,1139531116141191322),(1243,9597354062),(1244,14362984543),(1245,66194961210518425899368526),(1246,3383607),(1247,2535581007247571375893920432644156),(1248,2629943),(1249,11843088949288445984790),(1250,3449175),(1251,3383639),(1252,594280738511622300217339592766),(1253,2810191),(1254,1117010367546572857),(1255,1040432131183337622),(1256,1117010367546597430),(1257,2892119),(1258,3416445),(1259,136351656443961),(1260,2434136757675242939008448914014232),(1261,13892845722),(1262,113811266068650),(1263,14315123807345938333762),(1264,1135006073687965820),(1265,11745362074),(1266,133606032556210),(1267,16309330098),(1268,66196621656208826298458254),(1269,12617998514),(1270,240188780772721977534689181728),(1271,120409073827982),(1272,12550758496),(1273,1171534),(1274,11745312918),(1275,12550791318),(1276,113811198787734),(1277,1094504467595583658),(1278,423372453860278304),(1279,3383631),(1280,2892111),(1281,1135039063399170219),(1282,3416411),(1283,2842967),(1284,76171182131347190535807180),(1285,257522661479598424338324570134),(1286,1040432130981970062),(1287,1040443126635159694),(1288,7896143326083057901743),(1289,8929260079443331440723),(1290,138548934582331),(1291,423372453860212768),(1292,4612109390880442679325),(1293,1089973374874959933),(1294,102816082608270),(1295,138550143320125),(1296,13208413754460270542886),(1297,1053905541636317280),(1298,16309330130),(1299,102816149790862),(1300,113812004274351),(1301,3481969),(1302,1117010367009792089),(1303,1135026963334561885),(1304,129206173802669),(1305,1135039063399211180),(1306,131955691233424),(1307,3383659),(1308,3383667),(1309,86321998798998),(1310,118208037339289),(1311,1855549573910167608),(1312,102816753819802),(1313,14631419999),(1314,247613398103517356855681761286),(1315,10738679953),(1316,13872496542762679066649),(1317,3416435),(1318,1670901989993283640),(1319,136349642858551),(1320,100067236061241),(1321,133054732320863),(1322,113261912252470),(1323,1117005963661353015),(1324,138552290541663),(1325,8892357580805304344780),(1326,10335928343),(1327,465547488944932966347940760203627195981903),(1328,309520072064594058699610669082),(1329,15772434587),(1330,15772434575),(1331,18740564065547416412356630),(1332,1589837195895308344),(1333,13872496541113814548536),(1334,1139543212648317098),(1335,96218408665131),(1336,13651108582383788974135),(1337,8966176086145489240238),(1338,103366625961301253300871193),(1339,76472970801338835457925319),(1340,3481963),(1341,103915594293390),(1342,96218677321870),(1343,94904919870141509616984090),(1344,119858445164639),(1345,15975159623998677336106),(1346,932333644021956751),(1347,100065155473462),(1348,126458467762271),(1349,73752592536779443454320793),(1350,247615211787421711076870914114),(1351,1693481561116835896),(1352,131953073455153),(1353,14020088508102268911676),(1354,1044962122311065769),(1355,1035946125889749142),(1356,1094495120404332698),(1357,13577366650333239574576),(1358,3449191),(1359,1040449725315760270),(1360,13960339611),(1361,96768768606350),(1362,1026942225639637192),(1363,114363102478511),(1364,1094498968359362743),(1365,1080963428250878096),(1366,8486475169637500305608),(1367,13872496542762007986201),(1368,37783396492986990253768733),(1369,113813011087535),(1370,1035928531555958934),(1371,1094477526070509718),(1372,13318999627365622546498),(1373,1094477526070542490),(1374,1044962122311327945),(1375,1103503417425625244),(1376,128656685744223),(1377,13825851487),(1378,119311374598343),(1379,106389641527148872540094481),(1380,3023201),(1381,2271889873848535090615370251567138),(1382,1094495120471548054),(1383,120960977207450),(1384,113811131588624),(1385,18740416487088478195286038),(1386,133056142303399),(1387,37783396492988639521259576),(1388,3579091739248066805792),(1389,120960977551547),(1390,32342234076958386819817534),(1391,4612122917624525439038),(1392,8929061902373466046630),(1393,127007620407462),(1394,1121523315976364201),(1395,14765744338),(1396,11806479191216153165853),(1397,120409141239986),(1398,8855486620552901755047),(1399,7505387856700126030729720984199195),(1400,931004360309561246478112858200),(1401,13356005721448725102666),(1402,109413823348873),(1403,120960977658069),(1404,14698152078),(1405,1135002771730112627),(1406,517291678575633275687417208019551269912664),(1407,264948790558054204299589312554),(1408,134702725243050),(1409,8322482272),(1410,1040449725517127830),(1411,20771479616325677961960456857401491490),(1412,13577366650333239771216),(1413,120960977158287),(1414,1139539913509281994),(1415,1693419987324829721),(1416,114363102445713),(1417,114363102011463),(1418,846813858651425188892761579602),(1419,118761685434451),(1420,84122707042446),(1421,113809722359953),(1422,98967724851368),(1423,120407261945998),(1424,4594123670858305032133095369521813458191400994),(1425,1099011914909311159),(1426,940931152261170195635915628576),(1427,120410483581073),(1428,74961333870937287085834423),(1429,13577312604388663763017),(1430,16979968112),(1431,34155733495852522252394558),(1432,120407060521102),(1433,1121529913046130869),(1434,7301967073867089713563138001535038),(1435,783712103579754587),(1436,102815746965565),(1437,2332717293200714834256562932539454),(1438,13577312604388730871887),(1439,29319919523416563645677597),(1440,1094503914618151066),(1441,1085494518957400233),(1442,106389051217824415813804064),(1443,106389936675054052161355801),(1444,118761685459027),(1445,64986182708124816140599358),(1446,27918057534),(1447,37782510954694209008042013),(1448,6973711528656550731867),(1449,1040450275608436886),(1450,1589832798117363792),(1451,8486331036855090659496),(1452,25569247294),(1453,4612208495364099768382),(1454,1855551773738893372),(1455,249939525740289495380121032521997821027691764835237954),(1456,102266259349565),(1457,118761685926071),(1458,11806353090426855424025),(1459,1878069771875745884),(1460,10335993889),(1461,118209178165272),(1462,8486466158589753508040),(1463,766338323888183507993017032952278412076187955102375985186),(1464,14020088509751939129436),(1465,13892796566),(1466,13893189830),(1467,118209177722913),(1468,3514711),(1469,931043344219167655751412547668),(1470,136353804566617),(1471,10335928353),(1472,3468267139824309649430),(1473,1310870),(1474,3579091739248066805785),(1475,133604756594787),(1476,118761685827667),(1477,76171477315282266889027794),(1478,1139528365146644569),(1479,122105197364106410166902818),(1480,309517654397566402960564912160),(1481,8929206035155875692742),(1482,279807093712985205293582057552),(1483,940944446718682437742161002572),(1484,871562381870601645708169412687),(1485,13960339658),(1486,623996742166823858302160109778),(1487,7932883670400454828183),(1488,118761685827737),(1489,120960977207453),(1490,106393405009718730266706000),(1491,31243321877581082602834589758426393108004337106978),(1492,120960977551517),(1493,120960977182795),(1494,3813882082749155051519766453165102595333283873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404632,get4 s2404632 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404632 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ebe2ba85f30bbd 0x203436282e5123d 0x1fe4401852116de 0x201c4d989c50fb2) (w 0x2ece15d8ad69763 0x60c08d897b02d1 0x15e45d984bf0a5a 0x200c5d888090a8e)) (q (w 0x2d344ea870f0fb2 0x1be440589a71456 0x1a6c350866709f6 0x2ebc27c85070a0a) (w 0x1fe4401848308fe 0x269c51589b31216 0xe7448e899f096e 0xaec2bc4baf9016))) (q (q (w 0x200c07e850906b6 0x2ec61ce87d90ff2 0x1fe440180fd0a11 0xee406845098fb2) (w 0x1ee41bd80eb081e 0x1424237848506a6 0x1b044d989c50ffe 0xe7448e899f096e)) (q (w 0x8e4052879881a3 0x103c2f280790126 0xee427c832b0652 0xb9452f8af109e2) (w 0x34440683cb0986 0x242c4e287d90ff2 0x12dc07a86c11366 0x202c1ce891d133e)))) (q (q (q (w 0x1ff45168003175e 0x103a049c187101e 0xdec29580eb0b1e 0x12141ad83530f72) (w 0x1ffc5d889470a12 0x2d3438789b3138a 0x12dc4d38a2b0d82 0x2961ce891d133e)) (q (w 0x34634d86e30915 0xd6c1a9865d0a55 0x1fe440180fd01a2 0x2945d383cb05ca) (w 0x1fe440380931012 0x26cc48589c50fb2 0x12dc3608b4d0e1e 0x202c1ce891d133e))) (q (q (w 0x1ff45168003175e 0xf2a049c187101e 0x24ac4e4840b0b1e 0x1fe404984dd05de) (w 0x1ff40c3880f0fb2 0x242c4e2839d145a 0x202c48e86c11366 0xcbc02940938006)) (q (w 0xf845d687b8814b 0x267c25b80930902 0x26cc48e89c50d82 0x28b4001880b073a) (w 0x11bc0c387ff0ffa 0x165403583c68007 0xd0c29d40938b2e 0xe645d240eb8aba))))) (q (q (q (q (w 0x1fe440185b10302 0x13742b5891d133e 0x14261e98ae68917 0x11bc407848b101a) (w 0x120c0c387ff0006 0x634160448b88fe 0x91c08d82950bfa 0x15763ec8803095a)) (q (w 0x12ec32ec33b06f1 0x1b0c2ae809309be 0x1a6c35089df0d66 0x16c42ef85030a02) (w 0x1a5c3fc880315ae 0x26cc48587330c26 0x24743608b4d13aa 0x14222aec47f0906))) (q (q (w 0x15740c046e388de 0x1fe44018399073a 0x6062d8847f0906 0x203c245855d100d) (w 0xc371880d0806 0x15e2245c1870ffe 0x24ac5b785471766 0x60425b848b1016)) (q (w 0x11fc371880d0b62 0x1f643fc88030906 0x100c0c387ff101e 0x267c4d9890b0006) (w 0x157c4d38a2b123a 0x202c1ce8ba48303 0x24744cf80030302 0x200c5d58b5e8303)))) (q (q (q (w 0x11bc21a84030ff2 0x12ec37288088917 0x120c3ff846f0916 0x1b0404984870f72) (w 0x1b0c4d9891d0e66 0x200c24185b113be 0x10d421c84030ff2 0x2d7c359833a8917)) (q (w 0x157621a84390d36 0x15742428ba90f71 0x1fe440185210696 0x157623787ff0806) (w 0x1fe440180a516bd 0x1b0421a840308de 0x75c0b440a5923a 0x60c2cc86650236))) (q (q (w 0x175c28386a90d3a 0x15e4004852f0772 0xd6c1a98ae70aea 0x202c2ae8809014a) (w 0x100c3ec88030c2e 0x26cc39984a90872 0x24743608b4d0e1e 0x122c40889a71456)) (q (w 0x11bc001880f0302 0x155a052c1870ffe 0x13ec2ba857b06b6 0x200c2908b2d0aaf) (w 0x1576408880f0ff2 0x19961ad83530a55 0x15d42bd854b171d 0x175c27286171016)))))) (q (q (q (q (q (w 0x277c36180930b6a 0x202425d86650d42 0x1c3c51580a50aba 0x2d344d38a9d0e66) (w 0x200c24588111366 0xc20187d90ff2 0x12a421a8439030e 0x1424406880f0302)) (q (w 0x61c3ff846f0006 0x27544cf8afc8007 0x26cc5a6891d1216 0xc597880b101e) (w 0x606316870a814b 0x7fc0a7830b1595 0x177c2f183dd031e 0x1f6440185fb0bfe))) (q (q (w 0x29ca1eec807101e 0x14442ad848b8686 0x1b12288c91f12ee 0x14441ee82e50b76) (w 0x1ff43ff880f0986 0xf764058807101a 0x1c2c2a781ff0c59 0x17ec2ff85df029e)) (q (w 0x26cc4858947166a 0xaf2288cb4d13aa 0x46c12485e5029a 0xddc29585f50a9e) (w 0x1be436184bf028e 0x16f42dd86a113be 0x200c1ee88090a22 0x203c1ba87d90ff2)))) (q (q (q (w 0x29459787fd030e 0x242c4e286130d2e 0x2d344ea870f1366 0x267c25883930732) (w 0x17fa1bbc003123a 0x2d344ea8947056e 0xf742dd870687bb 0x1fe4401837705de)) (q (w 0x2943fe8187101e 0xe644d989c515b2 0x24744cf84b10726 0x2cbc405855f0006) (w 0x2ec24d40a58006 0xc5a543779532 0x262c25940a5814a 0x12ca24dc5ff07bb))) (q (q (w 0x17a288c2bf1342 0x15764028b9d05b2 0x1fdc14781db14c1 0x29c05d80c50f72) (w 0x22c1a587f508da 0x10f43cc8427083e 0x1cbc04945d78b62 0x1c7436184bd172e)) (q (w 0x1c1e35089df0df2 0xd3c17183011741 0x14842eb83cd0e0e 0x109c3fc8803100a) (w 0x1ffc21a842d0872 0x16c42b5843d0f32 0x109c47d434f89ba 0x2d822ebc43d0f32))))) (q (q (q (q (w 0x16640e9893b04f6 0x10f43cc85d70772 0xa044d987330b62 0x24c2918009095e) (w 0x19544ef86a90d86 0x1b042fd85ff0a9a 0x2d3448e873313aa 0x13741a788091366)) (q (w 0x10e43ff87f91006 0x20342d88435085a 0x15141a5853a869f 0x24a383c5b10bf6) (w 0x202425d854d0d72 0x1ccc4ea85fb0e0e 0x201c26389b3169a 0x200c40685b1069e))) (q (q (w 0x10b421c87ff0ff2 0xb641bb434f886a 0xf4c02f834b05ae 0xd3c1e985d686ef) (w 0x61c3ff8a2d0006 0x61e2af880f014a 0x12d40528b771459 0xe74001891d133e)) (q (w 0x28a001c1871016 0xb5c28f40a580ee 0x156c2a1804d032e 0xc8427941878986) (w 0x2a3c27a434f89ee 0x175e3a684b28abf 0x9fc13e820903e1 0x5f405c827c8d73)))) (q (q (q (w 0x1c765ac85fe8e0f 0x1d3614486fd1339 0x102a49dc2ef0815 0x247c40349778772) (w 0xe542a885749317 0xb641808b929343 0x297e0f689ea8603 0x8c2530c3d715cd)) (q (w 0xa7c58e4a8f83da 0xe001880095e3 0x123c1714b2d8c32 0x2dc52344938926) (w 0x4143dc8777166b 0x280a5afc0f501fa 0x280e29d854306da 0x199e328866702d5))) (q (q (w 0x12d25b0c0c10231 0x202c1ce8b6f926a 0x2d842378b8f965a 0x4043bb4b979002) (w 0x26440778799006e 0x2d7c5cb499181ea 0x1ac44ef4b5f9002 0xbbc1a98b978cba)) (q (w 0xf941ce82750856 0x2d7e5af87fe973b 0x120c5d2cab90a15 0x12dc0a6831708fe) (w 0x267c2ba8579096a 0x151c4d3891d1456 0x137430c880b073a 0xc2ea87f91006))))))) (q (q (q (q (q (q (w 0x14aa5d4c8111012 0x4245674bab8be6 0x2eac2ca4acf816e 0x119c23483b9065e) (w 0x2eae24387b9016e 0x12d41ce8b2d1015 0x1ccc387899f1756 0x12ec4d98b4d123a)) (q (w 0x20243ff8ba9100e 0x2d7c400880d1022 0x2ea630c880a965b 0x3f43dc4bab873a) (w 0xdf25d1c0f51746 0xc40774bad8062 0x13c4172837d0182 0x202c2a3857509f2))) (q (q (w 0x3d44d28a2b0c32 0x1ffc5d18b2c975f 0x81c0f94b2d9002 0x2cb25d1c237046a) (w 0x12d2596c0030c2a 0x269c48e899f175e 0xc5d580031012 0x2eb25d7c81108de)) (q (w 0x3d44c880ef05de 0x26945c78bab0182 0xc5d78807134e 0x1324596861508de) (w 0x1ffc400800316be 0x2d7e1dc8462965b 0x2e3e222844105c5 0x12c255ec5151579)))) (q (q (q (w 0x15925d5c47f0852 0x18b25d6c4f1063e 0x15e435284ff036a 0x200c5958b250aea) (w 0x23b2592c7d90ff2 0x118a476c3f706ce 0xa2415f446387ae 0x2e960a68ba4975f)) (q (w 0x2ec62ba8579062e 0x2c325d9c2891339 0x7c413c4b0d8686 0x2ed62b8860083e3) (w 0x5a6311866302d1 0x198e4d987330b29 0x1d8a5dbc4f909e1 0x2e6422d8105014e))) (q (q (w 0x247437486df096a 0x1864405839d125a 0xf0459d842f0f32 0x204423a880d0006) (w 0x2dba59dc801165a 0x202c1ce8b9996ee 0x2cec3fe8bb98c32 0x2cb440884750006)) (q (w 0x2cb600186151002 0xa9615182a51639 0x27b259dcb2f1751 0x20435f4bbb8512) (w 0x24ee1e0893a977b 0x2efe00184751675 0x17a5e0c0a701d9 0x130c18f8bad082a))))) (q (q (q (q (w 0x122c0c34415923e 0x2b2425a448b8a2a 0x16fc168850a8a2b 0x2eb608184b685a3) (w 0x2eb25e1c36705c5 0x2eb612b8799085e 0x20025e2c1ed04f5 0x2cea5dfc427177e)) (q (w 0x109c40080030dc6 0x1b8e5968bbf0ffe 0x252427184b90a75 0x201c177840b0d9e) (w 0x29cc1dc83430ab6 0x2cee3ff805f009a 0x1692584c39d1611 0x201c26282ef12ee))) (q (q (w 0x2de4584880b0a1e 0x2024496891d0e46 0x13e419485eb1676 0x2efc21388010006) (w 0x17ae37187fd165a 0x1b045bc847f0795 0xe74177891d165e 0x16343ec87f91677)) (q (w 0x201c5df84271002 0xdd459685eb082a 0xc5d486e30ffa 0x120c5d38ba4882b) (w 0x2cec5978bab0af2 0x1ba41ce85471612 0x2de4360892d0e46 0x20245d485eb923a)))) (q (q (q (w 0x2efc37187fd082a 0x1f643fc88031022 0xc596858d0baa 0xc30a84271002) (w 0x20242a2820a882b 0x1c8c1ce8b090aea 0x13e4287892d1016 0x1b8e4008b2d0006)) (q (w 0xe745d2cb770969 0xa5d3c6191016 0x1ff440084751772 0xcc43504bb99022) (w 0x102c22c842b0852 0x13042d286f90772 0x2efe25c858d0a42 0xe641c980071489))) (q (q (w 0x8741bf83bb0786 0x1b0423a833515ba 0x2efa003c2ef123a 0x139c00388090bce) (w 0x1b7c54e82ef09c6 0x24744d9880716f2 0x1fe440184f90dc6 0x11d40018b2d0fb2)) (q (w 0x7bc3b540079002 0x291c05380b508b6 0x1e643bb87b904b2 0x10bc07a810501fa) (w 0xe7459784b5175a 0x2cb42f786191016 0x1ba420a88010006 0x179e48e86df125a)))))) (q (q (q (q (q (w 0x2c1c15c84ff0af5 0xa4c25a8bab0856 0x1864405839d165e 0x1fe4401820b100e) (w 0x1ba459680030fb2 0x17ec2a285ff0e46 0x1d5400385e70b5e 0x82e4008475125a)) (q (w 0x82c40485471751 0x1d542f385af0bf6 0x200423a8003125a 0x1e4088bb9000e) (w 0x1ba44008ba70005 0x2554075420b925a 0x14644038a7305de 0x1ee2075c4f90a1e))) (q (q (w 0x3d447280fd166a 0xbbc24588068a33 0x10ac34d86b30cba 0xe7459789a11756) (w 0x200c29080eb1016 0x204440080030ff2 0x1ba459680070ffe 0x2474360892d0e46)) (q (w 0x82c3fe89b3153a 0x2c245d440eb89f2 0xc27c80eb1012 0x24b439188111002) (w 0x1fdc05e876281d7 0xaf428e8a1f020a 0x20442f785190472 0xbbc4c5451981ea)))) (q (q (q (w 0x15445cb45e785ca 0x10ac28c85af0bf6 0xe7459784b51756 0x200400187f91006) (w 0x1c3ff8811082a 0x24b43aa86e90d1a 0x179c290891d0d82 0x2cb410587fd01d6)) (q (w 0x1462105c0031752 0x151c25a85fb0b5e 0x10544008003073a 0x1a3400387ff1022) (w 0x3ac49687550dd2 0xc5d4820b1012 0x201c5ce8b3a81d7 0x15ac58488090916))) (q (q (w 0x16343ec87f91006 0x24b439188111002 0x14243fe891d0d82 0x1ffc00180eb08de) (w 0x2ea427c8b2d000e 0x10ac34d420b8006 0x179c32e86c50d66 0x16343fc88030a42)) (q (w 0x13742628b24882b 0x151c2f58bb10956 0x200c1ce84151012 0x16342ea87d90ff2) (w 0x24b43aa87230d1a 0x11fc48e8b790d82 0x1ff440088110906 0xc075846f0a12))))) (q (q (q (q (w 0x82c59680070ffe 0x1302003c0031752 0x2f407740eb8ac2 0x82e07a80fd0f72) (w 0x1a20ac20f15e1 0x1692001c0030c2a 0x7b45ab400787aa 0x130432b86228917)) (q (w 0x102c197868a8a33 0x1aaa2a8c3c115be 0x42407745e7851e 0xb7423145eb807e) (w 0x2f02231ca091406 0x1b7c207845b00f2 0x1542345c0f516f2 0x1ba45bc84b10722))) (q (q (w 0x13c22a8c92d123a 0xfc07746ab8606 0x1ee43bb80b70d67 0x3e607a80f90202) (w 0x1a2e48e868b15b1 0x2ddc36646e38782 0x1b8c3fe4763884e 0x1d8e40684270ec6)) (q (w 0x1ddc2268493159d 0x3f408287990f72 0x1ffc56c880501f2 0x109c30a88110ec6) (w 0x3e640080030ff6 0x19b2226c1431289 0xe3a336c1bd0c9e 0x28d401d87638692)))) (q (q (q (w 0x11541818b930c32 0x11641978b7492ab 0x14ea4c5c41d0772 0x1ba44d4898b0702) (w 0xe4400187fb096a 0x1bac2a28b669317 0x262e1c884b51316 0xce64ef86b10671)) (q (w 0x3d40538983070d 0x166c0fe85c09307 0x1b4407741fd8b2a 0x280e2178a749343) (w 0x166c3fa81dd0c55 0xbdc1dc808b0d5a 0xc3c007841d0846 0x1fe427184e505ca))) (q (q (w 0x36a0eec7fd0fb2 0x1bbc2a386ab1456 0x255425a88090992 0x1ffc40087670722) (w 0x151c24c880881b7 0xe9c1d18b210a8a 0x1b3449686e9096a 0x2ddc06d8807098e)) (q (w 0x1fec3ec87f91006 0x202c07c88010006 0x1ffc30a88110c32 0x12d41d1833881b7) (w 0x1ba4197845b1306 0x2714502842b0852 0x2d342a8892d15be 0x1fec3fc88031366)))))))) (q (q (q (q (q (q (q (w 0x17ba07cc3c10006 0x3e219cc5af0472 0x204430c880b0a42 0x1adc4d740f98c2a) (w 0x24b456f8295065e 0x3e440489130a8e 0x186440580030ff6 0x3e61e086151022)) (q (w 0x12d405380f51341 0x24b450286e908b6 0x154600187fb169a 0x1ee4356c0b301dd) (w 0x1ade07a86d101fa 0xf0407c83910aa1 0x20043ff80db0ffa 0xe445b740db901a))) (q (q (w 0x1ba42e284b481f3 0x171600187fb125a 0x1712231c34508c5 0xc3fd83450d6e) (w 0x82a2e2c6191016 0xa543fb89af0da2 0x244c2a3892d0512 0x202c00187fb1012)) (q (w 0x3e42e2420b9022 0x185406d820b0d6e 0x200400187fb0c32 0x102c00682f881b7) (w 0xbf45c9400d881e 0x16c44c5420b85b2 0xc3b387fa85f3 0x2e4c01d8a348b8b)))) (q (q (q (w 0x109c49949558606 0xe4400187fb12aa 0x2a7a4c1c8010b8a 0xc3fd89830692) (w 0xc29a87fa9307 0xe445d2498b898e 0x24744cf898b1343 0x17124c1c8011306)) (q (w 0x14d22e2cb7701f2 0x131c56c842705f2 0x185c5bb88110b8a 0xc3fd87ff1306) (w 0x36c407880d1002 0xd140228a9e85f3 0xbe42e2c0030ff6 0x15d45bb85149307))) (q (q (w 0x1514403880b09f6 0x14ec29a857d0722 0xbe41a28983098e 0x1fec06d880f1002) (w 0x2a8423442f98006 0x287c24d4983868a 0x124c40885b10da2 0xe2c17f89830922)) (q (w 0x1b8c3ff8345070e 0xc3fd880d100a 0x11431d498b8ffa 0xd144a883b90816) (w 0x24ce1c889328c77 0x1d5457e498b9316 0x102a4d7c6e90e8a 0x13ec5ca4a75938e))))) (q (q (q (q (w 0x14d41c8857d1016 0x1ffc1a2853b0a8a 0x262c40384c70dc6 0x1fec17c87fd145a) (w 0x203c40688010006 0x2e7c3cc42f981b6 0x15f6213843d0846 0x32a371c5b10bfd)) (q (w 0x1aac3b38583064e 0x2b624c5c8050606 0x1ade00187fb0d6e 0x1ada492c9250965) (w 0xc3fd898b145a 0xbe426480db1002 0x3c35482f68d6f 0xe8c2d984e50caa))) (q (q (w 0x272436c84fb074e 0xc3fc88031016 0x262e4d98a9d100e 0x152c2bb81830a59) (w 0x139435081450236 0xe8c2d985b50bca 0x202c36c84fb074e 0x12ec3ec87f91006)) (q (w 0x2a7449687450e46 0x201c5a6870f1366 0x12c44d7898a8a97 0x1aa24c5c92d0dd2) (w 0x13ec0ee46a98caa 0x2a7440380031016 0x1e6421389b30e66 0x27ac3fb41dd887a)))) (q (q (q (w 0x165c140828903a6 0x185c40885b10bfe 0x1d54201898b03ba 0x7764d98733125a) (w 0x28b425889af0a95 0x12ec49686e903ba 0xbe440486b7100e 0x203406d880f1002)) (q (w 0x6d40dc862c81b7 0x140c09684e483bb 0x1ade197838a85f3 0xee456f898b8076) (w 0x26be38182fd00be 0xe2a578c2fd00bd 0x1fec3688afd8692 0x12c41c884b30006))) (q (q (w 0x1162592c801126a 0xb423accaf30eb2 0x624316870b0e82 0x8142ba8579029a) (w 0x1a8439f85be85a3 0xec35b8758965b 0x16941e987ff0d6f 0x1b7c38785fb0b5e)) (q (w 0x24b448e8b4d0eaa 0xc3fd8767098a 0x1d6640588090a8e 0x81459683e31629) (w 0x24743aa8b790bf6 0x1fe44018913125a 0x20242a380030ff6 0x1ddc3ac87fd1016)))))) (q (q (q (q (q (w 0xe441d583a3074e 0x204459289350962 0x202c06d858d1002 0xd8e1b18aa48eb3) (w 0x1d6640786150eb1 0x1ba425883910e05 0x1fec1818801125a 0xee43454aa58006)) (q (w 0xe2a2aec7fd0aba 0x1adc3bb4b15807e 0x17ec1c883ab0b5e 0x1d5436f870f0962) (w 0x24b448e8b4d0dd2 0x202c2ae88090a8e 0x157600187fb1022 0x1d4235bc345030d))) (q (q (w 0x195c35884bf066e 0xe8c1d385bb13be 0x1ba43aa84b10bf6 0x1adc4048547125a) (w 0x1374552855d0ffe 0xc3fd87f91006 0x20442ea880b0b1a 0x157640080db0eb2)) (q (w 0x1ddc4d782b71225 0x12c42f283910756 0x1b3449686e90e8a 0x201c27d80030ff6) (w 0xddc4a846b19016 0x16bc36c437787a6 0xf4c1bb84c50b4a 0xc3fd86b10ffe)))) (q (q (q (w 0x200406d87591022 0x6242bb46b18aba 0x514583811b0c02 0xe8c1d384e50d42) (w 0x169425885e50972 0x1c8c3a28755153a 0xeec2d785bd0dd2 0x1b6449689b30772)) (q (w 0x1f643fc88030d16 0x516405880709f6 0xe8c1c382e50d89 0x1ba45bc84b10722) (w 0x1b64496891d0b76 0x1fec3ff83451016 0x18b235bc58d0006 0x15dc2f281890296))) (q (q (w 0x1d141d183a70d4a 0x2e542de85bb0e46 0x151c36c892d1226 0x1ff40a286b71012) (w 0x157440384fb0d62 0x1f643fc88031022 0x1d6440580db1002 0x15760468b04828b)) (q (w 0xee416c87570815 0x271c01385a5000e 0xc3fd88050dd2 0x148422a85d50ffa) (w 0xe4429a46b18986 0x1fec26186b10962 0x262c29545358006 0x1cf425f8b7b0ada))))) (q (q (q (q (w 0x1ddc4ef82d50cae 0xe441d583a3074e 0x1ba43a2870f0962 0x1a2c4968b4d0776) (w 0x1fe440185351012 0x13742f8880b0b1a 0x14d63fe80030ff6 0xe441d58b270eed)) (q (w 0x14d43ff89350962 0x200400187fb154a 0x36c0a287591016 0x1b645c389c8828b) (w 0x14d45bc89768a6b 0xec1c682e5123a 0x12c41c883ab0eee 0x202c00187fb126a))) (q (q (w 0x1d640a28b4b0ffa 0x2cb20a2c0db1002 0x17ec16882050746 0x14d64d0876685a3) (w 0xb420c3c349030d 0x244c49687230eaa 0x200c0c388090a8e 0x202c2c687d90ff2)) (q (w 0x1ff4214842b09ba 0x1fec40889350a6a 0xf9c59641878006 0xec57e42d1840a) (w 0xe441d587770a6b 0x180416885fa8d17 0x1ac6578841c85a3 0x29c34589910969)))) (q (q (q (w 0x1b7c35883b908b6 0x1ff41bb87ff123a 0x36c40080030ff6 0xdde0a284271016) (w 0xcbc1a28adf0ffd 0x138c1728405070e 0x1a842b686f90982 0x200c1c883a305a2)) (q (w 0x10a421585210ff2 0x1a2e1d98534880b 0x1a2c02f83b90aa1 0x4143bb80030ff6) (w 0xe2c1d78a728aa3 0x1ffc1a2803b0d16 0x12d408287770aa2 0x26cc3aa8a9d080a))) (q (q (w 0x201c405858d125a 0x24d41bb80030ff6 0x36c0a28811030e 0x62432943af9002) (w 0x15d42bc873d09fe 0xf9c10283a30b7e 0x1d5459585fb05a2 0x151c49689130e46)) (q (w 0x61c40383af1012 0x1f643fc88031022 0x202c06d858d1002 0x61e4078615028a) (w 0x28b43b383911731 0xebe00187fb0baa 0x61c216893506ed 0x2c821bbc801028a))))))) (q (q (q (q (q (q (w 0x24b439185750746 0x20441bb88090a8e 0x10e43ec87f91006 0x5141d7880709f6) (w 0xdde0c3880b1002 0x23ec1dc898b08b1 0x2e641c883ab0eee 0x1e6448e86df1016)) (q (w 0x109c2ea8a2d087a 0x14221d7c0030ff6 0x101640288e114ee 0xddc20283af0ffd) (w 0x109c0c385d5145a 0x200400187fb028a 0xeb452d414581b6 0xfec2ce86aa830f))) (q (q (w 0x1344a982e286ef 0xebe35883cf100a 0x10160a28619101d 0x17a284c9110de9) (w 0x17e40282e3079e 0x162a2a8c373071d 0x2b6440045fb8a8a 0x2a84077468b884e)) (q (w 0x2004358c0f50da2 0x24cc00187fb0d16 0x61a345c801084e 0x20141fd8767079e) (w 0x1b1617e87028d6f 0x17e1d7833f00bd 0x17c1d7c3b10d89 0x1a8c0e9897e80bf)))) (q (q (q (w 0x107c2d680790116 0xf3c39482e28d47 0x10f41c887990d46 0x131440284b3096a) (w 0x24b437489b30cf2 0xc3fd86b700be 0xc3fd83af16ee 0x1fec3588ad880bf)) (q (w 0x24cc2ea8a2d0006 0x1a2c02f85d5145a 0x10140a280db1002 0x36e350873e80bf) (w 0x1aaa0a2c42d096d 0x144c2be43af8a1e 0x101618186ab09ee 0x12dc37489c70c75))) (q (q (w 0x11bc4c183911002 0x144e00187fb00be 0xebe1d78405101d 0x250a202c3b90425) (w 0x1ee400187fb0176 0x204423a87ff090e 0x2ee02f846f1002 0x203a1d9c3b311c9)) (q (w 0xfbc1ec457d8c2a 0x12dc1c887668c77 0x1a8e30a80ca8d17 0x200449686e90d15) (w 0x1a2e3fe80030ff6 0x1ac6400854b0af9 0x1ddc35885351011 0x1ba425b8ac70722))))) (q (q (q (q (w 0x200405d880b125a 0x1a2c30b80030ff6 0x1d8a345c0bb101a 0xc0c3b3861712aa) (w 0x10e42ab46b1884e 0x24b4391857d0952 0x1ac440386171016 0x17c43fc88030a42)) (q (w 0x17c40087ff08e2 0x1a8a358c0030ff6 0x20141818301075e 0x27242be43af884e) (w 0x15f640384bb0176 0x139427d8b8903f9 0x1a6439f82f7001e 0xb9418789df0d42))) (q (q (w 0x1fe4401880b0afa 0x11c423980bb0be2 0xc3fe880100be 0x2d3452584bb084e) (w 0x185c40389b3153a 0x1ac440484c9075e 0xc3fd87fd0d16 0x20043ff880d0176)) (q (w 0x13c419480ca83fb 0x15f630a80ba875f 0x364ef86990019 0x1dda345cb790e6d) (w 0x2b1c20583911626 0x24743748b79096e 0x1fec30b880b125a 0xf0440080bb0006)))) (q (q (q (w 0x1a8e3ff880d03fa 0x2de425b83a70019 0x202c496891d0dd2 0x3600187f91006) (w 0x100c351857d1459 0xe3a0fec80103fa 0xb8c19e89b50032 0x1aac3b3832715ee)) (q (w 0x201418185c50992 0x2ec0fe805f08de 0x144a2bec0030ff6 0x2ec0fe8801171a) (w 0x1012289c57d0ffa 0x1fec0fe805f08de 0x54c09e44058006 0x13c42d982b28b8b))) (q (q (w 0x102c1ab82e5001a 0x1ba43a28b79096e 0x185c407892d123a 0x17c40084050c2a) (w 0x15f43fe84dd0176 0x2e3440685130992 0xace05d88010afa 0x14ec25b854516a9)) (q (w 0x10164c183450722 0x1014404854b126d 0x185c407880b09f6 0x200400187fb0c2a) (w 0x2ec0fe805f08de 0x20341598807098e 0x144e1b482e2880b 0x2c34171808912f9)))))) (q (q (q (q (q (w 0x1fec23788051306 0xb944b4454b8006 0x152c40484bb1392 0x28b421e8af70f32) (w 0x11bc30a8617101e 0x7f400187fb101a 0xacc26388070176 0x7f602f84051002)) (q (w 0x183c1b483651361 0x2ca42d1896b054a 0x201416b82dd0196 0xa9618186170c2a) (w 0x151417183b30af1 0xf242ae860f079e 0x1bd437786971456 0xa943b38391096e))) (q (q (w 0x11dc3dc846f100a 0x203c400805f0ffe 0x1fec0fe880b0c2a 0xa9605d86170006) (w 0xdda159c5cd0195 0xacc3b38325064e 0x185440282a50b96 0x2ec0fe86170606)) (q (w 0xb0a152c0030ff6 0x1a3425b85e50ae6 0x26cc496899f1216 0xa9452882b3923a) (w 0x202c30a880f1002 0x108a152c0bb0c2e 0xa94213843d16d6 0x200400187fb0606)))) (q (q (q (w 0xa9605d8615101e 0xb6402683490ab5 0x14842618027000e 0x2dec2b6852a800f) (w 0x1a8432b873f097e 0x1c3c25b83a713be 0x2d3422b899f1216 0x2024006891d1366)) (q (w 0xa943fe8a2d000e 0x1fec3fc880309ba 0x7f42c685f10006 0x17c3ff847108e6) (w 0x202c30a880f1002 0x2dea003c0bb0c2e 0xe9c350873f125e 0x1782006c935096e))) (q (q (w 0x91c15f804d840a 0x25c40da81b90c5a 0x26cc496890b0d1a 0x11cc25484390d4a) (w 0x13ec00684fb08e2 0x203c4058007100e 0x11cc23886150c2e 0x1f643fc88030ffe)) (q (w 0x16342f8805f1002 0x84a003c0bb03fa 0x7f402f846f07a6 0x3600187fb000e) (w 0x2b42152caa11369 0xbfc1c68935158e 0x200440282a505c6 0xc3fd80070176))))) (q (q (q (q (w 0xa941e88212854b 0x185c405805f08de 0x1fec00381fd0176 0x2e34400895f0006) (w 0xa9600680bb1002 0x2b1c1bbcac90af5 0x1ddc47283b38756 0xb8c1a388f28793)) (q (w 0x20141e8803b121a 0x202c27d83c90426 0x200430a8617101e 0x2ec0fe805f08de) (w 0x201c00187fb000e 0x2ec0068b8d054a 0xf0420740079002 0x2ee1e0840a801b))) (q (q (w 0x11dc3dc80b30bd5 0xc3fd880100be 0x20043ff80070d3e 0x3f456787b88007) (w 0x17c23780070006 0x1c400869f1002 0x116450384128007 0x17e219880e800f)) (q (w 0x9d20fec4871721 0x121c24d4213865e 0x101604380f0854b 0x116a2a5c5b10c5d) (w 0x10bc3fe455d8156 0x172e4eb85e08afb 0x1eec4b08b3f1035 0x173605980bf0182)))) (q (q (q (w 0x29ec10481530251 0x9f413f81af0356 0x54e48c896102ee 0x185c3dd84871059) (w 0xe743bc88270212 0x54c40b8937073e 0x11a400e834701de 0x1a7e2e6882108de)) (q (w 0x1734410815315b1 0x9f4409469f8d3e 0x265c34f46a38502 0x1fd44cb81aa8d3f) (w 0x265c0a946b18362 0x4243bc46b79042 0x1ba423b8ac70f76 0x265c077892d15b2))) (q (q (w 0x1b344168617104e 0x173434f881b0d6e 0xd1c4f480f28b9b 0x127c40d88190182) (w 0x1a7e5438a55093a 0x1b4629f857f0355 0x14fa36cc4751775 0x1a7c2e6472982f6)) (q (w 0x804030806e8b9b 0x52c0c5809507d2 0x267406780cd08b6 0x1a5c32689a9057e) (w 0x18614386f50dd2 0x26a43cd8b4908b5 0x20ac4e88191087a 0x209c30b8619105a))))))))) (q (q (q (q (q (q (q (q (w 0xc4c5508817073a 0x109c03084b50722 0x206c14384770b9a 0x3043dd881312c2) (w 0x205405380b3017e 0x1be34f881f0fb6 0x62c1ac83e90cb1 0x25606780cd0296)) (q (w 0x1eec0c5c0370d59 0x3d408280fd0ef2 0xb045d986a28323 0xd6624387648403) (w 0xfa614b848713d9 0x1e6a32cc24b1055 0x5e413f46a38112 0x1d4630a882c8e7f))) (q (q (w 0x20ac4e8843d0d45 0x1be0c8806e8d47 0x20720c8c4c30a85 0x1bf428e406f80de) (w 0x9f40bb87f48eaf 0x1d8e0be827e8eb3 0x20b435886fd0401 0x8c2e686a30c2a)) (q (w 0x3cc41081530d3e 0x265c03780ef01ea 0x54e4cb838b103a 0x1bc07780f50b99) (w 0x268a100c81d132e 0x1de43dd81bb090e 0x1ac607a810b020e 0x52c1228b070c01)))) (q (q (q (w 0x1a5c4ea82bf0582 0x205425a86f50dd6 0x1e6c07a881f0fb6 0x3bc40e86b70d62) (w 0x206a37ec99700de 0x1bc23784751286 0x10dc37e4765903a 0x3bc358879b0876)) (q (w 0x1adc3518619104e 0x1bc4cb80f3103a 0xa243ac88128d63 0x1d9435882810dfb) (w 0x54c1c8806f0402 0x80634f881c82a7 0x185434fc6a30b99 0x3cc0a9882d0eb3))) (q (q (w 0x265c03780ef01ea 0x3ca0a9c201103a 0x265c07780f50d3e 0x2a6a34fc06f103a) (w 0x209416086318c62 0x11a43bc834b0376 0x11d43dd881b0212 0x804358846f090e)) (q (w 0x3bc07a85cd0d6e 0x209c1ce899700de 0x54c40b869f0c32 0x54e34f8751103a) (w 0x3bc07a875901e5 0x80640e899700de 0xa0410086fd1059 0x78a037c06f02a6))))) (q (q (q (q (w 0x92c288406780ce 0xa4c15f4153887a 0x80c2ff41e3848e 0xafa100c293057e) (w 0x243a122c283048a 0x82413f4511867e 0x4a234fc27d0b9b 0x16c42ca46b19042)) (q (w 0x1bf605e827c8d6f 0x1bc20d1c1a30b89 0x12e45db45c588ee 0xfe41f785a48eb3) (w 0x1d96150827c87f3 0xfe23edc1c70355 0x7040d543f98986 0x207e2c481aa902f))) (q (q (w 0x243653e8141035d 0x71c0d6490f82f6 0x244e024838c9223 0x1b22497c9c7147d) (w 0x1cb449d4933873e 0x1d2449d472d85de 0x36c5bd47498782 0x250e02081ac81b7)) (q (w 0x13ec2f2893909cd 0x17242d349398496 0x4dc0d445c983d6 0x255617f82e292a7) (w 0x8fc4eb84490f4d 0x25a609581ae92bf 0xe3c476801908c9 0x165a1c3c347070e)))) (q (q (q (w 0x4ac398446583b6 0x1cc627884f709f2 0x119a476c6171151 0x19ec27443f787ee) (w 0x25de2c381aa8cf7 0xb8a4bfcaf31151 0x107c18f835d07ee 0x6c44c243f7884a)) (q (w 0x290a4c1c0f50c22 0x8fc53349858182 0x824154498b8c22 0x262a4d0c1991323) (w 0x3d403c87c7050e 0x1e9c0468a5501de 0x10c4c280f30112 0x246c45149a39372))) (q (q (w 0x26f452c868d0c2e 0x8fc4c582230512 0x18444d181090f0a 0x295407780f500f2) (w 0x3cc04487a7011a 0x268e4dc8043130a 0x296411f82891209 0x119c2d7860508de)) (q (w 0x76c45283d30b52 0x3d430889a303a6 0x290c0468a5501de 0x261407980890f4e) (w 0x262a302c9b90086 0x9fc14089a383a6 0x20dc4f889af84fa 0x3d452a87a70c0a)))))) (q (q (q (q (q (w 0x3bc03c808d0112 0x10c4dc898501e6 0xdac2c483b68c0b 0x28a44dd8aa711e6) (w 0xdd408589f1068e 0x27c413f436b8186 0x1e407a898b03a6 0x30c079836b0f4e)) (q (w 0xdae0218605106e 0x6bc4c5c22f04fd 0xdac03789f1136b 0x20dc02180c301e6) (w 0x1e9c4d1827e86d7 0x234044881d13e2 0x268e07a807901c6 0x268c4dcc0bf01e5))) (q (q (w 0x20dc021836b12c6 0x268e4dc883686d7 0x268c07189f104f9 0x2b4a4d1c8370086) (w 0x5dc13e49bb847e 0xdac14089a29393 0x268e4e182c286d7 0x10c1b58753106d)) (q (w 0x11a41f88bc286d7 0x27b618e89d188da 0xd1c0608ab3154e 0x28d24f8c605113a) (w 0x281e02a85898b12 0x16b42d2820d03dd 0x296600f890c94a3 0x240452dc2570465)))) (q (q (q (w 0x228c4b281d3021e 0x26040d880551306 0xe4455981ab05ca 0xdac5508021003e) (w 0x181407980a701e2 0x2a243e3889d0086 0x8454f496593e2 0x259450381aa9303)) (q (w 0x260452c8aa1003e 0x258c09580f101e6 0x2cc021860513e2 0x43a4b2c04301e6) (w 0x7c0d7498184ae 0x10c0798965140f 0x255e4ab838c92cb 0x2292533c54f0bf9))) (q (q (w 0x88c0e981db0b5a 0x8fc161868d137a 0x3d4181841b098a 0x7c01180ef1566) (w 0x6b40d785c30362 0x2243d380790c22 0x27c44b1808d103a 0x10c302836b12ca)) (q (w 0x228c14488ec94e7 0x26f4346891b057e 0x3d43c2823f044a 0x184405980ef0bd6) (w 0x207404487a700f2 0x25944f88963011a 0x4ac021860506d6 0x270c15f48ed94e6))))) (q (q (q (q (w 0x246e3088287047e 0x2243d3807901ea 0x258c4b2808d103a 0x23b43e38a730256) (w 0x24321b5c36b13e2 0x8400f8ab30606 0x2341b588ed81de 0x18144f8896312ca)) (q (w 0x2be4521436b8086 0x8342d646058086 0x16b24b1c3d30b4a 0x258e1e9896303de) (w 0x26ea4b2c1770d71 0x2243d089bb8c22 0x6c400f80f300f2 0x128442f81ad035e))) (q (q (w 0x181407a836b093e 0x270e52981db0086 0x270c41880c312c9 0x864521836b0942) (w 0x27c601181ae9387 0x290c4e18a99003a 0xdac24f84a110be 0x6ec3188bb29387)) (q (w 0x2eca318c0f50756 0x295c0d882251382 0xd740118b8f0356 0x219c308841708da) (w 0xdac24f84a110be 0x4ac30280f51486 0x10c07980791386 0x13bc26249c1930a)))) (q (q (q (w 0x2eba539c96311c2 0x3d4308861914ae 0x76c11389bd0d1a 0x18444e08a7314a6) (w 0x4ac10c86051486 0x10c07980791386 0x20c424f885f130a 0x21b24e0c36b0942)) (q (w 0x18143bf89c10c62 0x2b041b584a11062 0x42448d87c08c63 0x6c40d5491b81ea) (w 0x26f4011868d0586 0x8fc24a822508d2 0x181407a8611021e 0x1e8403c89c30256))) (q (q (w 0x261402180f30112 0xdac250849f10be 0x246c31888731486 0x217c04487a11062) (w 0x10c0798079093e 0x18144c289c30256 0xba318c36b0942 0x941b6819b01aa)) (q (w 0x5ec29f81ab08d2 0x20c448d86310696 0x270c09586051486 0x3cc04487a100f2) (w 0x127c42f89850086 0x26ba017c36b0942 0x2243d0802f02ee 0x261402180f300f2))))))) (q (q (q (q (q (q (w 0xdac24f84a110be 0x25d2017c60501ea 0x29544c280d58086 0x127c250885f005e) (w 0x4ec11a402f86d6 0x18c643d89d08c0b 0x124079841b08d9 0xc7431883471566)) (q (w 0x127c1a38ab3154e 0x18c6060802f06d6 0xbc024802101e5 0x29c0e989829237) (w 0x2cc3e280bf106a 0x3cc00f80f10356 0x1274318802f0092 0x13ec449498386d6))) (q (q (w 0x4a447c81c109ce 0x225c161824f0d1a 0x8cc11c8981021e 0x4ac0d880551306) (w 0x6bc53e890d0356 0x25cc18180b3003e 0x246c5598aa705ca 0x184407880f301ea)) (q (w 0x223424f88750092 0xbc1b5849d0c62 0xc0c011890c9237 0x7424c0c38d0716) (w 0x16b444a49838c32 0x1e44dd81d303b6 0x20d440d80890f4a 0x106c0bd84c502ee)))) (q (q (q (w 0x23448680231566 0x21d448d802f0092 0xdac24f849d0c62 0x268a4c2c1b101ea) (w 0x6bc09589a3847e 0x26141818ab30046 0x1e402486110362 0x23440d80890f4a)) (q (w 0x18c424f88751236 0x3d4017836b093a 0x12ec33d8226930b 0x7bc2d6889503b6) (w 0x106c0a084c5023e 0x2acc17289730606 0x4ac0bd80231122 0x28a40d681ab106a))) (q (q (w 0x1e40248611130a 0x21d448d808d1036 0xdac24e8631093e 0x246c04688ed005e) (w 0xbc024863110ea 0xbe1b5849f093a 0x4f20a0c0450aa1 0xdae27884f702b2)) (q (w 0x20722a8c02f0ffd 0x1274400463192be 0xbc40045518aa2 0x23b61b6851e8cf7) (w 0x19ec250802f0ff5 0x257e18184f69237 0x1ff248dc0451235 0x19ee33d849f005e))))) (q (q (q (q (w 0x25ce1c789ed0715 0x2a021b5c30306d5 0xbc400802f0182 0xb1c35482f6930b) (w 0xd9e1b383b68d53 0x27a24d7ca4b0b31 0xbc2a88985068e 0x26ee0ed82208aa3)) (q (w 0x15464c2855101e5 0x135426b86ab1159 0x2a7c4ab8b04930b 0xc0c27a49578606) (w 0xca419084229383 0x1a344de82209387 0x65c0cf802493a3 0xbc2a88ac2833f))) (q (q (w 0x25f4362402f9236 0xbe017867a8aa3 0x11a233dc1fb1289 0x1b1636b83d707e2) (w 0xc221ebc3f107ad 0xa2c13443b18762 0xc22145c2af03aa 0xc7c18442af8642)) (q (w 0x2a403680cc8613 0x33625d859680db 0xd9629e83650a85 0x15ea48dc2ef06f9) (w 0x121c25949e98742 0x290e1ce837a93db 0x294e19283270bdd 0x29561448a830c25)))) (q (q (q (w 0x184423b89ab08b9 0x295e41d81289357 0x6aa539c0c304fd 0x2fc13e4a778032) (w 0x2a0e53b827c9503 0x1142543c1c114ed 0x26aa228c5a70e8e 0x6a24d5c335073e)) (q (w 0x178a544c1c102de 0xcd42294925924a 0xc12229c611073e 0x130c2794aa5869e) (w 0x2b0e10782789583 0x2b260ad81550351 0x7c228ac4770a29 0xbbc53a41f1853e))) (q (q (w 0x5c42b1853c94eb 0x5b453d827c8ac7 0x1bb4485855e959f 0x11dc23487fe8abf) (w 0x1b8c4cc46ed88de 0x7b41408415101a 0x95c407827f04fa 0x93c58e896d02e6)) (q (w 0x12d437589d504a6 0x20041cf801d0dda 0x41c08587b90eee 0x1fec30880ed01ea) (w 0x2b4607989f5008a 0x2b44569c2ad00dd 0x26c4cb80ee95a3 0x26e1568ad1010e)))))) (q (q (q (q (q (w 0x69a561c2071585 0x21b2568c15b02aa 0x1f5a578c39f0756 0x20d257bc47508ee) (w 0x20c43bd87bd1356 0x29c05f80c1107e 0x2c1605f88369357 0x15ec3de85151069)) (q (w 0xeac08280b30182 0x210441e877b09f6 0x14561558611108a 0x6fc09d8b05017e) (w 0x6ac0d781b10382 0x2b4c12b809b0556 0x3ae28080ea961b 0x25b2586c0431619))) (q (q (w 0x26c5868b13817e 0x2c3405f8a56961b 0x94c127809b0556 0x26e04d801f15a6) (w 0x21140df825114ad 0x1714087843d00b6 0x1ef404d879d01ea 0x2bd4183831d160a)) (q (w 0x2cc053809b0846 0x55400c80f10026 0x25b409d8a970772 0x3041558835011a) (w 0x109c2e28b04860f 0xaac3de8835060e 0x2cc0538a970772 0x6407880f50182)))) (q (q (q (w 0xc1e4b6813b011a 0x2a8453b8055021d 0x7c04d896d060e 0x23400c80f10166) (w 0x1f5421e8796860f 0x225c21e87a495eb 0xc1c0d7896c960b 0x1c9a183c019003e)) (q (w 0x1712393c611073e 0xc1c06a45c58156 0x2c361d58926860f 0x2c32183c30712d9) (w 0x200440581018202 0x203c3cc8777100e 0x2c861558a56961b 0x2c9641b84770f79))) (q (q (w 0xde225fc6fb097d 0xc1c4b04b27866a 0x81c1078276860f 0xc1a568cad104ba) (w 0xab44cb4b2982ee 0x10c4ba8ad0932f 0x26c1838b29017e 0x2ca605f827e95a3)) (q (w 0x2b4448c83070452 0x2c7414e810e966b 0x2cee48c809b04aa 0x200421e8b510a95) (w 0x1e6440887ff101a 0xa0404d8239101e 0x2cec04d810f0542 0x3b41038ab7006e))))) (q (q (q (q (w 0x8dc183827301e6 0x152e5688919011a 0x152c08780d71615 0x9cc079803701da) (w 0xc1c04d808d046e 0x9f2139cad11232 0x9cc540454b8186 0x3ca139c307166a)) (q (w 0x9cc59ac08d0036 0xc1c05f8ad11232 0x1844353837e84e7 0x1f142438898860f) (w 0x184449246a795ee 0x3bc00d827c95a3 0x248c0064af7817e 0x2cee30885d69247))) (q (q (w 0x9e259fc3310db5 0x265c0774b498536 0x2d2e15686b0932f 0x265a5aac2ad0f75) (w 0x5e42a14997817e 0x1dae2d7876a96af 0x135416d84d70ac9 0x2dae156882896cf)) (q (w 0xaf2517c6a7145d 0xe7425a49d193a2 0x2b2400d81ac96ef 0xde25bdc15b02aa) (w 0x1bf24e5c40b1396 0x1b041bd46fd8542 0x2e1e2528335123a 0x11325c4c0310355)))) (q (q (q (w 0xcd422e444d86a2 0x2e4605e8466971b 0x1b62050c5470141 0xc7c48f46d9805e) (w 0x145c2794b938652 0x19c63388622972b 0x1da25ccc3450715 0x269a5cec103047e)) (q (w 0x1a4a5c4bb1296 0x10cc3ce4b9f8782 0xc9c28d4ba5908a 0x10b421987a6974f) (w 0x1ecc21788a69753 0x10f43d14bab9752 0x16840f94bad90ee 0x25dc27645a1841a))) (q (q (w 0x2eb44424977864e 0xcd44694bb19756 0x1e84217885e976f 0x1cbe39785fc9773) (w 0x2ab620e83211559 0x26025ddc01b0351 0x2eec0d64981808e 0x34345859a9777)) (q (w 0x5640d6468b8782 0x2fc4ba4bbf82ba 0xabc4bb838c9783 0x2a8400f881e855f) (w 0x25de0218a26903f 0x20625e1c2ef0d11 0x119c5174bc7855a 0xb742274bc988de)))))))) (q (q (q (q (q (q (w 0x135c576444f85ae 0x2ea65d48bac95db 0x872006c4a30019 0x129449d421d894a) (w 0x91615582449277 0x2cb25c5ca251715 0x3f41f44b2d89a6 0x2bfe2528afe87d3)) (q (w 0x2c1a395c2d70e55 0x12943a44b0789a2 0x1e25180068e93 0x268a3a6c2ab0e99) (w 0xaac52a49a3855a 0x1bde26786f694ab 0x272a586c02f1619 0xab45ce49cb894e))) (q (q (w 0x1861558060973b 0x2ea501c49f1405 0x111410540bb8946 0x11162508a428417) (w 0x2cba521c4a116ed 0x129456e4b2f8942 0x54e081815295bb 0x2e7a396c4a70e59)) (q (w 0x29f41574b778946 0x1860558060855f 0x169a5cfc287142d 0x2972246c747091a) (w 0x11bc2334a5d8062 0x2f2e0c78944975b 0x4c20fec61103f9 0xe7c3ca4bcd801e)))) (q (q (q (w 0xe7c3e04bcf90e6 0xec45594bd18ee6 0xbbc46543b1954e 0x18441524bd390e6) (w 0x2f560118628854b 0x282a53bc01f14ed 0xd3c28d4a0b8c22 0x24bc208451b89e6)) (q (w 0x2f5e30882ef09f6 0x237a5ecc39d1785 0x1ab25edc8cb09f6 0x10c5514bdd8086) (w 0x2f7e2d184c69547 0x3b25f0c0410719 0x6042854be3810e 0x1e141d088628303))) (q (q (w 0x14f41b2851e8a17 0x231c27d88da97cb 0x230c27d88d097cf 0x2fae45e812897d3) (w 0x18a2552caa509ed 0xd1c4b94bed8692 0x13242d1846c97df 0x220c2d8888697e3)) (q (w 0x2fd619a853097e7 0x8ca5fbc39f1785 0x5e45414bf984e6 0x2ff621e8ad097f7) (w 0xe32008c32b0021 0x8ca195c1ad0832 0x7b422844198116 0x30061e0859497ff))))) (q (q (q (q (w 0x22f445c85b11181 0x13540944c038252 0x301e0f38128980b 0x23521f9c3f30801) (w 0x5a2604c8d90b62 0x13ec2f04185830a 0x16961e985a49817 0x2a4a606c0bd08d1)) (q (w 0x187c54d4c0f852e 0xa74603461f9526 0x9da608c27f04fa 0x1a92609c29903ce) (w 0x18445a34c1583ba 0x305e219800c968f 0x306613f801914f5 0x9e2609c0b91825))) (q (q (w 0x66c29e42799832 0x57428d4c1997ca 0x307609d82309837 0x301a60fc3b91759) (w 0x308611982350272 0x17fa5accb590dc5 0x1b7c3aa845b0ed6 0xf2a3b5c91d125a)) (q (w 0x23430243cb85de 0x30960ed82229847 0x3012397c72f0b2d 0x3012561cac31592) (w 0x1cba613c25104aa 0x9ea397c28903b6 0xdc45914c298536 0x7c0118a9886e3)))) (q (q (q (w 0x30b6024832a9857 0xa617c7a90251 0x2ae42864c3192da 0x218c19a88889573) (w 0x4ac0b281a89867 0x30de03c841e986b 0x20dc3ce843d15b1 0xaac4dd4c39805e)) (q (w 0x30ee44e81289377 0x14ba61ec8ad0251 0xf4c1fb4c3f865e 0xc8419488e087ef) (w 0xc7419288e08643 0x13ac1a38aac863b 0xb8c1b1874311c2 0x119c1ae8a990642))) (q (q (w 0xaac4d3432187a6 0xca615585ce864b 0x5f42a18bdf04fd 0x2c8a1aec6d7018a) (w 0x162a1b1cbff0bd2 0x15fc60c45cf876a 0x5ac134457f8a7a 0xcd4461416b8556)) (q (w 0x17a61be837b05de 0x16a23b4c2410ed1 0xf43ed48e183da 0x97e091825e8fb7) (w 0x1514291853b10fd 0x2822556c32f0972 0xe441ce885f0e56 0x19f42e9472b9102)))))) (q (q (q (q (q (w 0x21c01b80f097bf 0x17d42ed89fc97ff 0x27f607a8bfe8beb 0x195c2ef85b10981) (w 0x173a60cc6230dee 0x6ac1c5832b0a6e 0x20ca195c3b50082 0xa242d78bf31646)) (q (w 0x1a5c48582bf0bc2 0x221c01786131366 0x169c5f945378c2e 0x174c2f081d30b5e) (w 0x184c4d9867d1216 0x14da2e7c02f0c2e 0x173c40c8aa301ea 0x221428181430492))) (q (q (w 0x1240784c418362 0x16f428c4c43810e 0x2fec41945198b62 0x185c44382810512) (w 0x18040c6851897f7 0x6342fe45198bfe 0xafc08d85db188b 0x120c25586a103c6)) (q (w 0x2d3434b89d50a32 0x310421c84350c26 0x22143f088791096 0x2fec4438877005e) (w 0x21fc30b81b10ffa 0x20ca255c8810972 0x12ac623c2ab12ee 0x1a82255c7fd0362)))) (q (q (q (w 0x92c5b24c4988fe 0x179456b80ea9897 0x13041cc856081d7 0x17f419585b110be) (w 0x24dc0d9818d0f02 0x3ac12382bb1832 0x242c28c848308fe 0x31045a689b313aa)) (q (w 0x22143f088791096 0x2fec4438877005e 0x21fc30b81b10ffa 0x1ff42558c470972) (w 0x1d32075c8810362 0x5e43c08833020a 0x2a8a195c57f038e 0x184c34b82c101ea))) (q (q (w 0x12e4195802f17f6 0x221c43b802f10fe 0x3ae07588810c2e 0x7944de80630449) (w 0x79615e89d10d1a 0x7940e981f70919 0xa4c3a541e593a2 0x1e8c4fe87808657)) (q (w 0x312c4e684ab820a 0x21dc44282bd0582 0x3ae07587fc8a33 0x5e42b0c57f12ed) (w 0x3ac15588330ffa 0x21fc25c88810c2e 0x15ac2f8861a81d7 0x2a0a4e8c0eb0e97))))) (w 0xa2441981790afe 0x4fec5f10502 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134342),(1,11677712446),(3,27808651550416138681237526),(4,6775131975356348764950071230414920),(6,12618090910408166268950),(8,128104380170377),(19,1139545412208287850),(23,95),(38,13872496536163193389109),(41,14765744330),(47,1116988371072901145),(48,58654213787730314096133783631901753373),(51,282280554095039643588122443803),(54,703177750965524787600633831443),(55,1490998),(57,118209178165311),(59,116560246309013),(73,916177787583101432530488442964),(74,212523165492200682788326650029407069528578917757329434),(77,12416393279),(80,37783101309060161110409278),(82,534854176828931903333271257224),(93,12618090910408166268998),(100,3468402267056396288026),(101,74962256293719262832951494),(102,13651113095330943262770),(104,2515266406971510306941989988876316),(106,118209782341786),(108,14832607381),(109,511805285337479959051515661745160391819330),(110,133602676686911),(112,21140062270),(117,74961296527031995814666326),(124,7711175923657668542496),(128,299615645461932319828600889361),(140,129207382007962),(141,14905419600110310195234),(152,1324087979945549830),(153,1324114368224616454),(160,13893157024),(162,106389936675054051826204704),(163,6937420966373282454330931436748870),(164,7302553858654636807934968194465862),(169,36573585135081778856820761),(180,30225285546889652440727586),(181,94911671576630870917136428),(192,2434149150677748454006948261855266),(194,30225396254380090508771362),(195,1085492868750647503),(197,10738704529),(200,1094503917571096746),(207,1067464173972308110),(209,100067437764751),(230,131953275027600),(231,267427390867306544109615136794),(236,2028404386284037923462673126932486),(238,15089945614031377539106),(240,11289668611578937106450),(241,11806479223652149010464),(242,27954029045449021039211067996306987226161094197286),(248,76473487157030168680571050),(254,309517654397539365418002808861),(256,114859759342597480827494432),(261,9187568539678377894089),(265,100952795824878851417890895),(270,100949254004974105169363023),(271,12322848430735546228806),(290,1441184319908610073),(303,136351858401432),(311,3468267141473241481242),(313,14429921343),(314,100949475365906288218857546),(316,842270998598623402),(325,11585118260682304167978),(338,309520072249178594676352221213),(343,70428415458710187276583054),(345,299615645240557876847072182304),(360,517249969341432039186687935647780430217282),(362,14794739153262386675778),(377,100949106390483070995275783),(379,12027664488512367419398),(380,13208413748962376736809),(381,1139544311555612853),(384,8929264583050610270409),(387,227808473316528056540720521230),(388,126458401571015),(397,67963555842068352477073370509482319890),(398,1094495120404390089),(400,8966167083895043580058),(402,28454928443),(404,423371354281492506),(405,15089999657227509891106),(411,1486237360290627659),(412,1121523865060548665),(413,1486246157188956235),(423,127008761258150),(428,309514329740854960195490807837),(430,1058472370967756987),(431,3468267142023601274906),(433,9298253512116429856951),(434,129207784546474),(435,1080985420631179408),(437,8523413693780991590574),(440,73450582312183786861117594),(441,13624410254),(443,1589832797848731696),(450,14765744335),(451,8412701705241055846598),(471,74962256293719262833090758),(472,8892366589103936454831),(473,279805884528897659532103385105),(483,12470404365078758055954),(484,430846659170251050667412750368),(485,31243321877582079523831428445331070963849705832482),(491,133055739773139),(494,14056855885013754511392),(500,37782510954694209008173085),(505,1135041812513841332),(507,8966144560948835467414),(508,1094503917571219669),(509,1040450275608510671),(510,1044962120432017583),(511,36574286084318489246695449),(512,1135041812513849524),(514,100616052613262),(522,9334903784443359903912),(524,968375087236792473),(545,8486475169637231820950),(546,12322934001327489499150),(550,136126905305392017666793401822978867781666),(551,119311374590104),(552,9298276039463032791218),(553,2170458015767001613512579800506382),(561,623994928667413969166757707983),(562,13651113095330338922551),(581,73450729886136926427529384),(582,9298276039463032750258),(584,1139536064883155144),(585,1026942225773822109),(588,15839617250),(589,309520072249205632218914324512),(597,7896030675611582472216),(606,194620672491619),(607,224308023312483),(608,194621209395299),(610,15705358563),(611,16242229475),(612,16242262243),(630,1080992019110232232),(644,1589804757080735776),(645,927820695659610193),(646,13282196226605859799080),(648,1058459725644292241),(649,1067478470241165512),(650,5030631862444568762444580987068464),(652,96723216118048497332617264),(653,9150666051479267508390),(654,1441220604195176496),(655,1135039063399170220),(666,129206576603281),(667,40047577727484665583713614193423220768),(677,120409141239978),(680,118211393167510),(682,14610325769466728251436),(683,4103505916690493054526937070523963172245274690),(684,13429788193594314162220),(685,1094504467595583690),(686,104575551798932480008347677),(687,106696226868557072286023736),(688,9298217483319410811050),(689,1139539913509036205),(690,8560329705974331457736),(691,1135037413930401964),(692,13724936101522781667380),(702,963865984279191577),(703,1135036313881682090),(708,117112015560848),(713,114852565067372739238002739),(720,134704335896755),(722,1099011914909573335),(735,13724918087124272185396),(736,13724936103172250435636),(737,15772016806),(738,29319808829438023770046493),(740,1121529913046163637),(741,113648177448557362780373088),(742,851283146058317978),(743,40047577727465926606239210947255656486),(744,12765709902292852490266),(745,1396182408629731366),(747,240188780772721991280060792854),(755,63145348290970495287153816260730904605),(756,6774904233074746505169469876854798),(757,113809990828177),(762,309521584144417468547754082336),(765,1085495067505197165),(769,8855419025868775497821),(770,1040432681274695830),(777,28991799358),(782,1751936541212688390),(783,37783101309053563100954672),(784,1787965338231652358),(785,14315123789751604543522),(786,2312442300355490579888528234397714),(787,1823994135250616326),(788,1035945575932575886),(789,1842008533760098310),(790,15089887040847405711394),(791,37783396497491139636985912),(792,977399328853983289),(793,2842939),(794,3547451),(795,309517654286876930768894509116),(797,133055538471123),(798,1349335297463611990350640413746811213680492578),(800,3547417),(803,3350811),(805,3514653),(806,3547421),(807,14499591230488700059682),(808,14647165183078376472610),(809,14794739135668052885538),(810,14499591248083033849922),(811,3187043),(812,1116992766971658265),(813,3186983),(814,6775141880085588885621298107613254),(816,3350823),(817,4280162592940142247998),(818,1630361895557636173),(819,32040223802813787805122594),(820,103366643826845),(821,3350827),(822,277328793864097631546246447120),(824,11326751249810657181730),(825,963869287847886934),(826,3350835),(827,2892087),(828,3449143),(829,16617053857906804222989030279853965346),(830,3547447),(832,3383611),(833,1121529911972389045),(834,37783212025546802511446066),(836,29319698144468883111936022),(837,284755831186615783449415794710),(843,3547457),(844,3187015),(845,14647165200672710262850),(846,3318087),(847,102816485294234),(848,14942313105852063088706),(849,9150404798711757217846),(850,15052993570294320398402),(851,1135026963334570077),(852,247614002861602096447494873094),(853,1044962122311327951),(854,10738704526),(855,102266997989527),(856,819754099772031030),(857,113810192154769),(859,13651153631026661310546),(860,1089973926376063130),(863,2028466290842674116885172300431366),(864,3514703),(865,3187027),(866,8929210537655118815386),(868,29319698112943136233275424),(870,4612122917624927993888),(872,8892389100502855794830),(875,120410617757883),(876,309514329630174495753434955808),(877,247615514129579597174357114886),(879,3514715),(881,14020088512500852293692),(882,129207382007965),(883,11806195462790361382941),(886,7453268316782726979613),(888,29319845736440270149648410),(889,16617155289764583561958767352223170594),(891,2454431560583041301546289728946210),(894,1139531114798727325),(895,34760417784597621097512998),(896,37783101309054662612598832),(897,13960339654),(899,129205234262173),(902,2974017),(903,3416427),(905,264948790558054204299589271594),(910,4612208487667383910460),(911,13466573562360965169186),(912,101167351906343),(914,13208413754460270772294),(915,240186966904296145429062623246),(916,129758144315567),(917,41875550227431066435042967408639393873),(918,284757342233196325944452268046),(919,37783212025555599678201911),(920,4685796227187585439156907138277398),(921,3449203),(927,1058448728716075162),(929,133605831188693),(931,133605831123122),(932,284757342233196325944452268058),(933,16644022385),(934,563001634427633696),(936,136901412487222),(937,12550668430),(939,4612109390881181073456),(940,127006881423459),(945,129205167079578),(946,1139513521471725722),(947,127008023118031),(948,4464535438291236159520),(949,4929066278123741773621262914387994),(950,10257078785413855985670),(951,10738647055),(1005,132502896590993),(1035,1085463729074946190),(1039,1085481321395085454),(1136,1099011913835569335),(1137,13429788191944845393964),(1138,95667176218673),(1139,1080949679992578107),(1140,12322934001327489499206),(1141,196819561537571),(1142,1135039063399309484),(1143,2515288693821595292415957181939756),(1144,113813010628689),(1145,113813011112078),(1146,1116971880479072305),(1147,145657470096019569166547312004427082432546),(1148,3383655),(1149,118761685926041),(1150,36574286196931022201487422),(1151,1855549574715605048),(1152,1117019159009239136),(1153,1117019161626460249),(1154,37783211921947516931080224),(1155,1117024659184681049),(1156,114363102478507),(1157,3449209),(1158,1035927981598785678),(1159,1058472368484507790),(1160,1085463728604979342),(1161,114363102445743),(1162,100615380738099),(1163,1094495670428688586),(1164,12215238719),(1165,100949106390486919353589774),(1166,28723363902),(1167,1094503917638443206),(1168,1026940026482163865),(1169,2332717293200714834256562932154390),(1170,299616551934922590019721297952),(1171,2454451367624149564049094705676313),(1172,299616551934922587820161171488),(1173,13872496542763753201752),(1174,27716730942),(1175,1544801199621603384),(1176,1135028616293875868),(1177,29319698108436787558088721),(1178,23690199102),(1179,3579091737048506679328),(1180,36574175471422335722242073),(1181,103367400792108542938767439),(1182,120960977158227),(1183,8855473062466563088465),(1184,101167352135833),(1185,932341891634348177),(1186,2028448957264014187371642338213922),(1187,4464634535077439062072),(1188,3481959),(1189,34760565381074805980643366),(1190,8486326530506415726742),(1191,120960976576539),(1192,1058466873409683663),(1193,1040428282691272873),(1194,8523422699330979070151),(1195,8523422700980246069390),(1196,2515288693821595256373964144181282),(1197,1026937277300465809),(1198,1058448728514674830),(1199,1040455773166624934),(1200,12483739711),(1201,8966135553749580988598),(1202,1089973926376104090),(1203,19441987909594579362542394847122489378),(1204,96218677100583),(1205,1040440377856114857),(1206,12483674175),(1207,111225640025567413313937456),(1208,8356652372349728772538716555444256),(1209,8412701699742960402574),(1210,118209782169742),(1211,12550799535),(1212,1950092727538876448),(1213,14020088512500382261301),(1214,118211527385238),(1215,109417084343102678267330634),(1216,968388282986971311),(1217,1121493625538412688),(1218,125908511481958),(1219,7490080713748104462364),(1220,1044962122311065775),(1221,6899906535768877908119),(1222,118208238657678),(1223,118208238665881),(1224,1135011021960085660),(1225,720660613042978870),(1226,113811198836890),(1227,102816552321087),(1228,16912605308),(1229,3023159),(1230,1441184870067208224),(1231,3514721),(1232,1135011021960126620),(1233,2029358041783033077782),(1234,3481935),(1235,28454928446),(1236,3383643),(1237,4746593925704502560081979898282016),(1238,3416379),(1239,1878064824006098994),(1240,1040449725382910154),(1241,28186492990),(1242,56524034363538295227605134),(1243,9597354062),(1244,12550586510),(1245,11437499272096421175334),(1246,3383607),(1247,2535581007247571375893920432644156),(1248,1044962121573064870),(1249,128107534688406),(1250,3449175),(1251,3383639),(1252,103366643802266),(1253,26599578134329822517215302),(1254,1117010367546572857),(1255,1040432131183337622),(1256,74961296585578790970482774),(1257,2892119),(1258,3416445),(1259,136351656443961),(1260,2434136757675242939008448914014232),(1261,13892845722),(1262,113811266068650),(1263,14315123807345938333762),(1264,1135006073687965820),(1265,11745362074),(1266,133606032556210),(1267,16309330098),(1268,13577312602188029493265),(1269,12617998514),(1270,106390084249006641569333277),(1271,120409073827982),(1272,111612175630478),(1273,1171534),(1274,11745312918),(1275,12550791318),(1276,113811198787734),(1277,1094504467595583658),(1278,71032730794547316645347389),(1279,3383631),(1280,2892111),(1281,12618009843415447429145),(1282,3416411),(1283,96218408771726),(1284,76171182131347190535807180),(1285,257522661258232982507863982102),(1286,1040432130981970062),(1287,1040443126635159694),(1288,7896143326083057901743),(1289,8929260079443331440723),(1290,138548934582331),(1291,423372453860212768),(1292,4612109390880442679325),(1293,1089973374874959933),(1294,102816082608270),(1295,138550143320125),(1296,13208413754460270542886),(1297,1053905541636317280),(1298,16309330130),(1299,102816149790862),(1300,113812004274351),(1301,3481969),(1302,1117010367009792089),(1303,138553096110173),(1304,129206173802669),(1305,1135039063399211180),(1306,131955691233424),(1307,3383659),(1308,3383667),(1309,86321998798998),(1310,118208037339289),(1311,1855549573910167608),(1312,102816753819802),(1313,12987016787981905813536),(1314,247613398103517356855681761286),(1315,10738679953),(1316,13872496542762679066649),(1317,3416435),(1318,1670901989993283640),(1319,136349642858551),(1320,1094498968359354550),(1321,1121530461661241528),(1322,563001634427650090),(1323,837768498281513018),(1324,1035927981598662798),(1325,1121496924475826326),(1326,10334953487),(1327,133603280773303),(1328,1089992070801309908),(1329,15772434587),(1330,15772434575),(1331,14020088509751536091181),(1332,1589837195895308344),(1333,13872496541113814548536),(1334,1139543212648317098),(1335,96218408665131),(1336,13651108582383788974135),(1337,120409074057386),(1338,124825391327876395779637327),(1339,11812593819),(1340,3481963),(1341,103915594293390),(1342,96218677321870),(1343,94904919870141509616984090),(1344,12617998506),(1345,846779546095444138),(1346,932333644021956751),(1347,1085463729074946203),(1348,132502896615590),(1349,73752592536779443454320793),(1350,247615211787421711076870914114),(1351,1094477526137757862),(1352,131953073455153),(1353,14020088508102268911676),(1354,1044962122311065769),(1355,1035946125889749142),(1356,1094495120404332698),(1357,13577366650333239574576),(1358,3449191),(1359,1040449725315760270),(1360,13960339611),(1361,11812593824),(1362,1040455773099507878),(1363,114363102478511),(1364,1094498968359362743),(1365,1080963428250878096),(1366,963830250285482059),(1367,13872496542762007986201),(1368,37783396492986990253768733),(1369,113813011087535),(1370,1035928531555958934),(1371,1094477526070509718),(1372,2434166482744992868098160277864488),(1373,1094477526070542490),(1374,1121523315976626377),(1375,1103503417425625244),(1376,1094503917638443174),(1377,8375664084311025746090),(1378,119311374598343),(1379,106389641527148872540094481),(1380,101716571013289),(1381,2271889873848535090615370251567138),(1382,1094495120471548054),(1383,842269349196808334),(1384,299616551934913580619765579808),(1385,1491007),(1386,133056142303399),(1387,37783396492988639521259576),(1388,3579091739248066805792),(1389,120960977551547),(1390,3948017612972844769342),(1391,4612122917624525439038),(1392,8929061902373466046630),(1393,127007620407462),(1394,1121523315976364201),(1395,14765744338),(1396,11806479191216153165853),(1397,120409141239986),(1398,1080992019110232231),(1399,7505387856700126030729720984199195),(1400,1080977166776803345),(1401,13356005721448725102666),(1402,9150287705671201398812),(1403,12617998496),(1404,14698152078),(1405,1135002771730112627),(1406,129206576603278),(1407,32342381650910976496230442),(1408,134702725243050),(1409,8322482272),(1410,9150566928848098377817),(1411,2535581007851665260734022372622370),(1412,111225787599529900205940815),(1413,120960977158287),(1414,74962256289185971425116216),(1415,1693419987324829721),(1416,114363102445713),(1417,11678212159),(1418,114363102478481),(1419,118761685434451),(1420,84122707042446),(1421,113809722359953),(1422,98967724851368),(1423,120407261945998),(1424,837768498281513023),(1425,1099011914909311159),(1426,837755298839748666),(1427,100949253964441708053258310),(1428,12550815914),(1429,13577312604388663763017),(1430,297140974714950986839901093940),(1431,4169401060405654708286),(1432,120407060521102),(1433,1121529913046130869),(1434,118209782309018),(1435,783712103579754587),(1436,102815746965565),(1437,240188176162233725026115518486),(1438,13577312604388730871887),(1439,2028466291749516073564784185065478),(1440,1094503914618151066),(1441,1085494518957400233),(1442,106389051217824415813804064),(1443,106389936675052950703570969),(1444,1139513522210095274),(1445,819754099772031039),(1446,27918057534),(1447,37782510954694209008042013),(1448,6973711528656550731867),(1449,1040450275608436886),(1450,100066027626524),(1451,1058470170803527855),(1452,37783396492988639789695036),(1453,4612208495364099768382),(1454,1855551773738893372),(1455,120960977551443),(1456,15772385499),(1457,118761685926071),(1458,11806353090426855424025),(1459,127008962691278),(1460,10335993889),(1461,133053121708095),(1462,8486466158589753508040),(1463,3579091739247529934880),(1464,14020088509751939129436),(1465,13892796566),(1466,13893189830),(1467,34760011924705551143452694),(1468,3514711),(1469,12416573609),(1470,136353804566617),(1471,10335928353),(1472,3468267139824309649430),(1473,1310870),(1474,3579091739248066805785),(1475,3948013103325701980174),(1476,96768768688143),(1477,9298276039463033012434),(1478,104576031423286146071388186),(1479,1121521666105204940),(1480,990912328639144093),(1481,1094503917571219657),(1482,1121523315976249510),(1483,3724368744495445259213762556098501381221564482),(1484,1058466322915647630),(1485,13960339658),(1486,436900844592824345),(1487,3468267141473107181597),(1488,118761685827737),(1489,1089973376687325334),(1490,9150422813659485626426),(1491,1117024664621293736),(1492,117657945710681),(1493,136349643120727),(1494,120410617364573),(1495,11806479191216354689056),(1496,136353804386393),(1497,1441220604195110944),(1498,114852565058365539849044017),(1499,9298212923638247186507),(1500,7896134288640320413774),(1501,11812593830),(1502,136128068501605072126751667837006543773702),(1503,128104850071694),(1504,118210050842766),(1505,255044967790932805512935505942),(1506,1094478076094898330),(1507,117659958689855),(1508,1135022565288525917),(1509,18112759891526742782501747786997104674),(1510,1324097326733918247),(1511,9298086833846011830353),(1512,7600761199081552486428),(1513,9298194954321929101383),(1514,1035945575932321934),(1515,2454451367623817491130021256298518),(1516,279805582297415733729370046486),(1517,9298276032309361516649),(1518,11745362077),(1519,1950125162796302374),(1520,936862535235526801),(1521,100616052621465),(1522,9298240006267967209642),(1523,9150675058121249792105),(1524,9150639029324163661929),(1525,1116991675178483832),(1526,1058472370632253582),(1527,1026941125456511118),(1528,8634098664021563957402),(1529,9298249001915302977622),(1530,13355924648408021327914),(1531,255044967790932804960025493521),(1532,968374537145204799),(1533,72846451565363140290592829),(1534,299616551934913566875400273945),(1535,100616052613265),(1536,13651113095330339184727),(1537,76171477310752275358351477),(1538,124806650757288),(1539,8412557571359201657000),(1540,9298249016208954138736),(1541,13872496542763753201720),(1542,990912328102273181),(1543,14020088508102268911645),(1544,68915671624569631903293594),(1545,842273747780321437),(1546,2292159898610742275262896285294626),(1547,103367622207080622914215958),(1549,74962256302728111354945702),(1550,1040432681274720431),(1551,120406858768467),(1552,69823878640316744065187990),(1553,1040449723772100783),(1554,93695994050526330485137430),(1555,1121521114201645228),(1556,1139513522210095258),(1557,133605361377451),(1558,9150634513636217192623),(1559,810742502202212376),(1560,12483674206),(1561,981897975645864011),(1562,96768767647783),(1563,118761685925911),(1564,56220658967264800935460896),(1565,98967590600800),(1566,1035926881885814886),(1567,1630414672786972714),(1569,932345739924996249),(1570,14020088509748381884461),(1572,1002769214442806694868157005890),(1573,11806461196059500052505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404632 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d43d18c4310bd 0xb04625839d139a 0x28ac34b857b057a 0x306644289a70c26) (w 0xbc44280eb09f6 0xefc2604c4190ee 0x195c34d847108b2 0xd1438c871b10ea)) (q (w 0x63c42f853b11c6 0xe8c1ce8545155a 0x1b7c2bd8577074e 0x212c4d3891d1456) (w 0xbc43f84b910f2 0xf435643bf90ee 0x3f43c087c30d37 0x2f2a38cc0f5020a))) (q (q (w 0x1c6e2bd85770746 0x13ec4e883bf1881 0xefe3fe888501d6 0x21dc309871912f1) (w 0x155c25a48e3805e 0x10d421c86a50746 0xe9c1d186a49797 0x2f2c49589370b66)) (q (w 0x26cc515899f1216 0xbc43b89a7123a 0x77437d84c113a2 0x212c47182470576) (w 0x1ff444287e110f2 0x18b2471c0eb077e 0x17942f08bcb040a 0x26cc515899f1216)))) (q (q (q (w 0xbc43b89a7123a 0x238c15c82b513fa 0x12e43f088791096 0x6d444284fb10fe) (w 0x3ac1df87fd0372 0x10d421c86a0877f 0x15fc0ce8a8291c7 0x27460bc853d17ca)) (q (w 0x20cc2b58bcb8ffa 0x182c5404c418556 0x1ff4621c1790a7a 0xefc15588331882) (w 0x3ae25c887f01d6 0xa0441980f515ed 0xefe15e851d0586 0x6aa620c1771505))) (q (q (w 0x31360b28c47807a 0x186a627c12b1775 0x59461f4c518ad6 0x30fe02081ab0716) (w 0x10d449583eb15b1 0xb0c0ff82490e36 0x21e442587191832 0x242c30986970fc2)) (q (w 0x13ec2bd83a71366 0x30664d38a2b110a 0x12be16184af0bc9 0xbc43b8c190ff9) (w 0x31560ee874098a7 0x178421a82050ad2 0x238a62bc2bf0bca 0x28ac2ba89370a92))))) (q (q (q (q (w 0x30fc42f48e3934e 0x238c1c88571073a 0x1c6462b82470236 0x6d40dc87fd0f02) (w 0x242c62981b10376 0x184c4d98a790d2e 0x1f8443c884b134e 0x221427d80eb0976)) (q (w 0x314443b802f0be2 0x221c144851898a7 0x3141ea45198c2e 0x12341b8874718b3) (w 0x316e41981ed1552 0x221c1df89cd0a32 0x1c643fe45198c2e 0x317e14482bf18bb))) (q (q (w 0x14bc5b7844d0b9d 0x10e42fa85f71032 0x17942f08537086a 0x21dc3f088791096) (w 0x26cc48589a714f2 0x1a5c15f818903c6 0xbc30b88870c26 0x17e407c858a889b)) (q (w 0x1bda07cc02f0a8a 0x24dc5b784350906 0x159c16b8b6c8a6f 0xe441cf858b10be) (w 0x3e4297832f0a6e 0x140c328866f037a 0x5940b6844d09f2 0xafc14081891506)))) (q (q (q (w 0x21e4425871903c6 0x29e429084dd0fc2 0x317c41981b1134e 0x221c01786130d2e) (w 0x3e644088770c2e 0x5b63e180b5148d 0xb5e15f80f501fa 0x146444280f90ff9)) (q (w 0x220401786130d2e 0x3ac25d888318a6 0x19c13640f98972 0x19e292818d14aa) (w 0x6f2226c01d0355 0x46c33786a10752 0x74c52a81830ca2 0x176c24185a7096e))) (q (q (w 0x17f430085af0b76 0x184c31a84b900ce 0x2d344ea891d133e 0x91c15a82490482) (w 0x3e44e68c5b0576 0x221c30986970a32 0x220430b802f10ee 0x1f8443c884b18a6)) (q (w 0x12ec44188850972 0x316413d406781d6 0x181c10a848c81f3 0x7b4554874701f2) (w 0xaac4198bc71646 0x12ec4418067037b 0x184a033c4b901d6 0x140e34b80eb805e)))))) (q (q (q (q (q (w 0x2eca28ccbcb1065 0x1464443852598ba 0x186430a88770a06 0x146625c887f00ce) (w 0x24b43aa8bb516dd 0x29540eb8b068a6f 0x14f44748165061e 0x1f844258545155a)) (q (w 0xc944d288770972 0x221c30c8881005e 0x2e5a0ebc0670c2a 0x75c2ba8b2b09be) (w 0x212c441846310be 0xc944d28a2b10f2 0x21d43958881005e 0x186430a887710fe))) (q (q (w 0x75e25c84dd00ce 0x19ac0ee81f902d5 0x75c2c684c10df6 0x11fc43a872b126e) (w 0x18d429b84750906 0x13743f088790c26 0x20cc0dc81b5005e 0x1c6428182bf13a2)) (q (w 0x14643fe89fd10ee 0x185444386191102 0x75e25c887f00ce 0xa245d984ad1525) (w 0x1c8c54d87550d1a 0x6fc0e1867288c7 0x20cc2e487fd187e 0xeac42f878108c6)))) (q (q (q (w 0x29e454d8391073a 0x12e449689a70e46 0x221c2a38877005e 0x19c30c88810c2a) (w 0x137e0eb84bb1106 0x2cb2255c1030955 0xafc241847f0406 0x14662a38a930bfa)) (q (w 0x159e241847f0d49 0x2b641d183e71659 0x7742b38b6f16b6 0x1d5459585190526) (w 0x151c496868d0e46 0x217c1c88c3e8a33 0x80c62a85be8b77 0x1ff438c85188b9f))) (q (q (w 0x212c0eb84bb09be 0xbc2ea87e110f2 0x220430a888710ee 0x19ca0ebc0670c32) (w 0x25dc07c81350332 0x2aa41b185c70462 0x220c2e48b2303da 0x1ff44e8887f0976)) (q (w 0x75c1558bc71066 0x12e403386190c2a 0x3e60b28be480cf 0x31220ebc4391689) (w 0x2cc4c943638906 0x21dc281852489bf 0x792292c8330a33 0x20644e68bf30b62))))) (q (q (q (q (w 0x1514095813b0bfa 0x14f42bf81a9110a 0x12e44e881790c32 0x19d443f85f110fa) (w 0x98403384bd0df6 0x1a3c4ea87fd0a4a 0x7944fe87fc83cb 0x1e020f2c87f0972)) (q (w 0x3d408280fd02da 0xa5c38387c282db 0x17260b682c10502 0x21fc43b852503ca) (w 0x7e4070816a83cb 0x7743fe8719057e 0xbc43b8881036a 0x19ac3f088790c32))) (q (q (w 0x4ec5dd40e18512 0xafc292c9cd02d7 0x21f43fe88770e32 0x140c07082890362) (w 0x19c25e86fb03ca 0xafc09d89cc8beb 0x1ff40bc8bfb0352 0x2f2c30c887702da)) (q (w 0x12e428185f51066 0x19c43f85f110fa 0x2b820f2c1e50362 0x5ac43e45f58b1a) (w 0x137c3e1466b80ce 0x19be017892c89bf 0x19d6337846310ed 0xc5c49b46fb83ca)))) (q (q (q (w 0x7742b383a70142 0x2a4c2fe82bf0406 0xbc43b87550e32 0x1f8443c884b0cde) (w 0x1bec395c7fd0a8e 0xa2428181e51102 0x3f426f46fb9066 0x14745d9824101ea)) (q (w 0x19ac4e682be9327 0x264c0d887fd0e32 0x21dc4428c4b0f46 0x20cc14486fb0c32) (w 0x1cac160466b8a06 0x186443b888102da 0x27340b587fc8df7 0x5b416082bf0362))) (q (q (w 0x19c43e86fb10ee 0x264e335850303ca 0x15dc1d3814f0301 0x1f8443c83bf1536) (w 0x16ec25a4aa98a8e 0x303443a45bb9486 0xcbc2dd846f08ea 0x1e0454181650a5e)) (q (w 0x2aa40d881bb0ffa 0x5b42a389a714f2 0x21dc44086e90e46 0x175430c866f005e) (w 0x262409d8c1a9553 0x2aa430d4aad82d6 0xa4c14a82970f86 0x140c33589930502))))))) (q (q (q (q (q (q (w 0x2d160f285f100ce 0x12e44c4858502d5 0x27343fe806710fa 0x1f0c5548b45077e) (w 0xa041498295052e 0x794281866b1326 0x31043fe41e580ce 0x264c14081e50362)) (q (w 0x12e455641e58cd6 0x185430b806710fa 0x264e28182c28cd7 0x1c6430a866b139a) (w 0x2aa60f2888710ee 0x12fa5a2c00b0265 0xa0c09581dd1376 0x1a340d882bf1776))) (q (q (w 0x26cc49687690cf2 0x1c643358819139a 0xbc03387e110f2 0x221430b888110ee) (w 0x20cc0f288870c2a 0x137e26f87a2897f 0x9f225fc4bf0ff9 0x310a305c60b0042)) (q (w 0x1ff40f288870972 0x177a335c87f097e 0x1c6e38d84350b66 0x2d123d1caa90ff9) (w 0x2aa62e982230cb6 0x178410285910c46 0x2db60dc81b518ae 0xd4c21a867b0ba5)))) (q (q (q (w 0x16ec29789370256 0x14142b7857309e6 0x19f453c8b6d09f2 0x21e44258613134e) (w 0x19ac0b6802f0fc2 0x1ba440c81b9036a 0xa0454181650e8a 0x2214337868d05ae)) (q (w 0x19c43e8aad139a 0x6ec3c086150972 0x1ff425f81b110ee 0x221c30b88810f46) (w 0x40c26f41e583ca 0x146a25fc0f501fa 0x1a8226fc4f3177e 0x2fc567466b886a))) (q (q (w 0x17b41188c070086 0x2b943fe89890276 0x21f425c887b178e 0x794155883300ce) (w 0x2f1c55687fc8bdb 0x794033887d0972 0x2a9233dc56b0bda 0x4ec2c28583185a)) (q (w 0x22045e387fd1312 0x21f40f285ed0cf6 0x285a033c4b900ce 0x1854443802f13fa) (w 0x14b20f2c8770e32 0x2a9451b804714de 0x4ec27c85770e46 0xe7454645839312))))) (q (q (q (q (w 0x2cac23a848308fe 0x28ac5798a931536 0x1a3c3498a3713aa 0x151c1448bb308c6) (w 0xa5427f816888c7 0xb042bb852d0526 0x269c346872314f2 0x9e20b4c547125a)) (q (w 0x118c0b4427982ee 0x21fc2a3858310fa 0x21dc443871903ca 0x21e44258615005e) (w 0x21da0b4c0670fc2 0x2ab443e802f1832 0x20ca0b4c56b02d2 0xbc2b589d10e9a))) (q (q (w 0x21dc38c8615110e 0x185433a888683cb 0x8f411d818488c7 0x29e41df82c10a5a) (w 0x21e449689a70d1a 0x118c2a380670fc2 0x221c38c81e510fe 0x206430a802f10ee)) (q (w 0x1c64017876883cb 0x20640f2888510ee 0x10dc56c416982d2 0x19fc1b186a1049a) (w 0xa4c14a864f0236 0xb0418a83a3029e 0x1a342bb8579077e 0x212c4d3892d1456)))) (q (q (q (w 0xbc2ea87e110f2 0x2b620f2c877097e 0xd8c3508b5b07ce 0xa541d183a70236) (w 0x1bec54d823d0476 0x1a34391816d077e 0x19bc01788771066 0x1f8443c884b0cea)) (q (w 0xf44171424d8a8e 0x5a60b487fc88c7 0x10450685390715 0x160e1c883ab0f02) (w 0xeac1c680410f01 0x2fcc23245858722 0x1045cc44659106 0xe741d5885f0f02))) (q (q (w 0x19c40f045ed8722 0xe742c1885e83c3 0xb0414089ea8b07 0x21c302464f83da) (w 0x161417f8a108ce3 0x1ff41ce885f0722 0x146628c888685ff 0x1a3443f85c910ed)) (q (w 0x146441988870cde 0xb0c32789cc8a33 0x198c1f08ad88b0b 0x46c2ec85dd0d42) (w 0x7fc14282490e36 0xb0416183a3074e 0x21e44258c5d12e2 0x1c8c34680670fc2)))))) (q (q (q (q (q (w 0xa144ac45c98e8a 0x91c12484ab0582 0x15dc1d184af139a 0x130c43e84fb0af6) (w 0x1f8443c85c91106 0x1d14391868d02d2 0x21dc01785f10cde 0x21fc28c8615110a)) (q (w 0x217c29a87808957 0x25c41c8839d0756 0x2214255883302da 0x146430a802f10ee) (w 0x792255c87f0cde 0x18544438547049a 0xb0c17f89cc83cb 0x19bc3468c5d12e2))) (q (q (w 0x22140b48521098a 0x21dc01784ab03ca 0x2544231888282d3 0x17cc42f80930a22) (w 0xc5c18785750cba 0x1b1c2f6830b126e 0x38443a86a50d6a 0x11bc23a848308fe)) (q (w 0x28ac4d286971496 0xc943098b4d0a6e 0x21ec43c884b0512 0xbc0dd878100ce) (w 0x21dc38c8615110e 0x24e43f81690ffa 0x24c4198179188d 0x6ec3c087fd0362)))) (q (q (q (w 0x23fa049c87f02d2 0x11943978a390ade 0x221c0338819139a 0x3864428bf31106) (w 0x29c0f2c03d01dd 0x2aa217fc0f5049b 0x16f42d3862303a6 0x242c33c85e10b5e)) (q (w 0x1c945e684e48617 0x24c628446389f6 0x4ac4a1885e88cb 0x19c39284e505d2) (w 0xf40d644ab89f6 0x188c32d8132895f 0xafc4dd82830016 0x184c5c086970cfa))) (q (q (w 0x9c42f451983b6 0x1a940e9821f0b4e 0xb9409584350ba6 0x13c4279893716de) (w 0x13e42b9850503ba 0x242c15f8c570506 0x26cc34b867d134a 0x22144258613134e)) (q (w 0x273428c88830be2 0x15ac0498aad1032 0x1ff443b871909ba 0x6d40dc8465005e) (w 0x9e43c87e102d2 0x6aa1adc35b11dd 0x16f6532853782f6 0x24dc2e4c43506b5))))) (q (q (q (q (w 0x217c1ce8b3d1486 0x12ac09581ad0082 0x1ba4391894909ca 0x21e4425892d134e) (w 0x1e040da81b100ce 0x1c6401785f10376 0x5a43fe846510ee 0x17b6049888509f6)) (q (w 0x17942ba85c90969 0x242c515899f0956 0x1a44349869511f2 0x13ec43c884b0d1a) (w 0x17b62f6887c8b93 0xd4c2224027804e 0x10d421c885f0d4a 0x24dc5b780310082))) (q (q (w 0x4ec2c181dd035a 0x146415f88190506 0x6c43f088791096 0x6ec3c081b9036a) (w 0x13740b487fd0e32 0x269c4d286130d2e 0x6c429284c31106 0x160e44281690ffa)) (q (w 0x17b217bc39d05ed 0xbc43b80270b06 0xb5a013c87f0126 0xe7443e89cd0b92) (w 0x19cc42f8137026a 0xa0414f829b0082 0x5e454181a90356 0x21dc38c80271066)))) (q (q (q (w 0x221423285f1005e 0x1ff40da81b10126 0x21fc0b481bb0f02 0x13dc0208304804f) (w 0x612049c1ad069e 0x1cac29682930512 0x19bc4d3868d14f2 0x185401788870a8e)) (q (w 0x6e403387e110f2 0x1d2c0c2c02702d2 0x1a7417b88e285af 0x118c272800f0cbe) (w 0x1c644a487250956 0x212c0178877134e 0x6e40d8806710f2 0x86401381bb0f02))) (q (q (w 0x1ff4556887d09f6 0x614442856b02d2 0x14141a9896685ef 0x2bcc300897b0bfa) (w 0x26cc53c89d50616 0xa242a38325169a 0x1c5c17f89788617 0x6ac0b2852d039e)) (q (w 0xa24070830b007a 0x21e442585f10a8e 0x6d40d880670fc2 0x6ec3c087fd0372) (w 0x273440c888502d2 0x386013818505ee 0x315c131856f0a59 0x242c28c82bf0ba6)))))))) (q (q (q (q (q (q (q (w 0x1c6434b867d14f2 0x21dc30989a71366 0x24c09580e1005e 0x19c3f0887910fa) (w 0x1ff40dc81b50362 0x22140b481bb0f02 0x61417b89cd1032 0xe8c4714093804e)) (q (w 0x16cc0ee811b0d4a 0x12ac62b85e10506 0x1a5c4a4890b057e 0x184c4d389b30e32) (w 0x13ec16b802f10ee 0x1f8443c884b0126 0x1ff40dc81b50362 0x9c0b481bb0f02))) (q (q (w 0x61417b89cd110a 0x38601e8a268127 0x6ec3c080931066 0x24e0b487fd0362) (w 0x19aa0e7c47716dd 0x46c2dd89370cca 0xa0c2b785730a0a 0x21e442582bf18ae)) (q (w 0x6d40d880670fc2 0x22140dd87810372 0x24c264858d030a 0x1ff443b87190a42) (w 0x29e4309869702d2 0x267c4d9890b134e 0x9c16b802f123a 0x5a43fe81b10a4a)))) (q (q (q (w 0x148404984c5030a 0x6c40704027804e 0x5a40dd87810ffa 0x14b2013c0271066) (w 0x11d425a409394f2 0x6160bd89dc82d3 0x221c16bc02f0e99 0x220443b87190c2e)) (q (w 0xd2c1ae42f7804e 0x1864281858485ff 0x9c44088770e32 0x16f217bc2f71066) (w 0x90425f430b8afe 0x7821aec74d0eae 0x165c124829500d6 0x292c1df82c103c6))) (q (q (w 0x1ae5a687690d1a 0x221443b802f06b9 0x220430b88870c32 0x1ff20f0c833004e) (w 0x1ac331429585ee 0x19c3f08879125a 0x5b41308887005e 0x2fcc441887703c2)) (q (w 0x185c30c8885052a 0x17ea035c0271102 0x176449b85fd0722 0x4ac27284f90bba) (w 0x27340b5887d1776 0x1a343aa8949057e 0xbc033892d134e 0x1ac0d88619110a))))) (q (q (q (q (w 0x185c44388330512 0x9c44088770e32 0x6c44bb40278ffa 0x9e3fe802700d6) (w 0x20cc0f680bf0e7d 0x9c3fe8bc70556 0x2f1c09d85c280d7 0x15820f0c0270ffa)) (q (w 0x5e403581e1098e 0x9c3fe82ab1066 0x97c0bb8ac280d7 0x4ec55b8a8f010e) (w 0xaac41981bd098a 0x6f601387fd178e 0x2ec40f0c09b1281 0x267c2cb84b303a6))) (q (q (w 0x1b8c3aa875f1472 0x714226425f8c22 0x29e429881651822 0xee419785950e6a) (w 0x1f0c05e8b9108d2 0x11bc23a848710ea 0x6f44418bf304be 0x19c43d8619110a)) (q (w 0x1ac43f87fd178e 0xaac419816d0be2 0x2a9c42f41bd804e 0x12d4521832f0722) (w 0x1d7c51b899f15e6 0x18440338a930eaa 0x17c4035887f0ffa 0x9c155883302da)))) (q (q (q (w 0x9fa0b6c1bd1102 0x9860f6825f82ee 0x21d405e87fd178e 0x9c155883308ea) (w 0x97a14ac4870f86 0x1ccc441859b03a6 0xcbc5798711052a 0x2f45c884690772)) (q (w 0x11d424388750f86 0x6f4440816d08de 0x1ff4155883300ce 0x17c4035887f004e) (w 0x6944dc406790ee 0x20cc0bb8b2880d7 0x5b601387fd0556 0xaac41981770ff9))) (q (q (w 0x10c0d741a5804e 0x2a0214ac135037b 0x69414a8c07053e 0x21ec5e387fd02da) (w 0x5b601382ab1066 0x1f0c0d2c0b51391 0x9c1558833052e 0x5b444380670502)) (q (w 0x4dc5ca40278ffa 0x5b6328855480cf 0xa562a380930649 0x27e217bc1b10a39) (w 0x29c079435d814e 0x11360dd89e8877f 0x118e2d6874707a9 0x1196300852708b9)))))) (q (q (q (q (q (w 0x174a0b4c3ab02d1 0xe8c60a44ab8256 0x1466155892c897f 0x1702292c4770ab9) (w 0x196c311452787c6 0x15761558a7e8aab 0xe2a2b0c68d0d02 0x73a1b3c8f306ce)) (q (w 0xc4428641cf8556 0x166a286c4e509d2 0x12f4293c5970a4e 0x188c31686570e82) (w 0x11462288232897b 0x10fa2bfc4c31549 0x14fa21fc6550daa 0x166a2c1c1930336))) (q (q (w 0x58454a45858976 0x17941f385688b5b 0x1c7c2ac45698bc2 0xe2619783888ab3) (w 0x826104820f0461 0x1f5a2d9c13515c1 0xa2ddc7d30b62 0x9043dd45c99232)) (q (w 0x2e605c8c108bdb 0x12d4216839f10e1 0x65415446118966 0x104a309c27b04fe) (w 0xa327c2c70596 0x6c4018812b035a 0x19560db82c28ca3 0x17fa32bc04714f9)))) (q (q (q (w 0xe64344465f88ea 0x1e4a173c2e70856 0x184630884b3085a 0x19ae3ea8bd10289) (w 0x121c46f8bcf0289 0x1e3a0a2c6110cd6 0x1846578877f073a 0x285a335c51709e9)) (q (w 0xe7c43046758362 0x12cc25b84750cf7 0x1a3e23a871c8cff 0x1e6a348c1bf0355) (w 0x6b232cca4f0cb2 0x30ea34ec1c3026a 0x4a236ac29f0536 0x22e20e4c1c90396))) (q (q (w 0x9043bc41cb944a 0xd2c29f46fb8f26 0x203449d88068e23 0x271c38cc7ff0ff6) (w 0xddc521471b8dd2 0x11d43c14377873a 0x1204352471d8f2a 0xa4415f4481890a)) (q (w 0x12160e983288523 0x2b8238fc4711289 0x133c2ef472b8272 0x74c20c472f89a6) (w 0x28141a8845c8e6b 0xd462398b4d16de 0x30a23a3c1e704fd 0x159a3a5c129180e))))) (q (q (q (q (w 0x7a420c47578656 0xc54596424f849e 0x1e060ed83288ef3 0x190e3108643015d) (w 0x1e6e07e81050ee5 0xf2e4ff89c70795 0x1e8e120842d0bc9 0x21b23f0c2ef09d1)) (q (w 0x1f5240cc86b0a8e 0x9045f545ed8bda 0x8ec31646b18d62 0x238e07e87c090fb) (w 0x141c28284730e3d 0xf042cd4505965e 0x3f45cf450783b6 0x1f8c42689448e3f))) (q (q (w 0x215c4a248ef9116 0x15ea47fc7ed1166 0x4fa282c39d0a0a 0x11d4448415782ae) (w 0x12ec37f491991a6 0x67429e46ff85de 0x11ae237846a9277 0x4a24a1c3bd1489)) (q (w 0x21c11a41938326 0x22c052841892a3 0x256608187ae814b 0x23124b3c8b50251) (w 0x10f4438497b85de 0x223409449cd8f42 0x289e21e884493fb 0x1e4c522c43d0ee1)))) (q (q (q (w 0x12cc25a89cd073e 0x29fe3c4812894df 0x156e0c881970ab5 0x2a363da843d11bd) (w 0x1f52513ca270f39 0x121c4394a95890e 0x11d45e74aa98f82 0x1f42561c4b70966)) (q (w 0x2a32570c8d9090e 0x221a578ca6f08ea 0x237a5b6c7b5085e 0x2bc45614a95952a) (w 0x27341ce890695e3 0x1eaa5cac4b3096a 0xfac06d47ab885e 0x2e665328bec81b7))) (q (q (w 0x19fa5dac39d126d 0x2bc438e8899160a 0xd1c4d8467f94de 0xebc0658ba70602) (w 0x137418189850d56 0xc0608f872a8197 0x108a1d7ca330a7d 0x24b451f472b8606)) (q (w 0x218423b87c09363 0x29be27d89b0947f 0x20f442081010ef5 0x2c9441a4101908a) (w 0xe8c1d380da95e3 0x24dc56c88fd0e8a 0x33206dc4fb125a 0x33646a88cd1812))))))) (q (q (q (q (q (q (w 0x2d6a47ec3ab1535 0xd1c5cd4b258a8e 0x2f3c2438bd096b7 0x2f1e56c8937174f) (w 0x2f2e3d7842f1101 0x2f363b983ab0fa1 0x276a5e7ca931125 0x10bc4194be58166)) (q (w 0x10bc3e14bf38f3a 0x2cc0764bfb8f2e 0x303601b8af89813 0x3c21b9c03706e5) (w 0x1e7260cc037011a 0x30e442241018202 0x30451283f69837 0x2345c14a2587a6))) (q (q (w 0x460b180109707 0xc820b1c08d17f1 0xaac135432189ae 0x9b6155826c84d7) (w 0x246a134c2ab04d1 0x1294593491b894e 0x149624e8524964f 0xdc20c5c1090315)) (q (w 0x12840eb437183ce 0x5a624e816883af 0x602250c2ab0db1 0x13440b64181899e) (w 0xd6e268835a82db 0x9ba2acc4d10ab1 0x128c2f4426f8556 0x1b6615687688bd3)))) (q (q (q (w 0xd7a08ac11503b1 0x127449141d98556 0x179e15585e686bf 0x2e7a3b4c2ab1355) (w 0x127c0a249238556 0xf2e25383ca828b 0x309224fc047103d 0x12945c644a78556)) (q (w 0x128e251868a894b 0xd6224ec49d0d1d 0x74362435981fa 0x235c06688c48d17) (w 0x3960728bc0819b 0x1a3e3c184770ee5 0xeca0cbc1970251 0x151c45043b389f6))) (q (q (w 0x26ae0e9826a903f 0x9da5c6c4bb0945 0x2e944194b9f83a6 0x2fe605587d6974b) (w 0x309641a847d0f79 0x22944548a2f16b1 0xbbc4474c29914e 0x30fe327884a985b)) (q (w 0x146a620c47506bd 0xecc41b451b8276 0xaac420883d0ef6 0x20cc21688368767) (w 0x232c5e9894a9067 0x310e46e888711a6 0x221a5f6c04717d9 0x1aa2623c8a9085a))))) (q (q (q (q (w 0x2f02007c4e5001e 0x13f44a246a98086 0x2bd43e34c4989fe 0x16ce08f85b298a3) (w 0x1aac4af81590195 0x2c5e2138b168197 0x19cc5f5842d1875 0x220421688a297d7)) (q (w 0x20cc4224c5391ae 0x31660958a2098af 0xebe1a483af15f9 0x2eea57ec34b0989) (w 0xe429b4c5b826a 0x1e641258b0c98bb 0x317e081879c961b 0x13141b8c3710919))) (q (q (w 0x2ada630c1ed1682 0x28ca4a6c1ed129a 0x6ac29f838b0336 0x66e0bd8349008e) (w 0x223c3d2824b14dd 0x318e04389f69467 0x21c632c04301e1 0x2c1a634c0f518cf)) (q (w 0x2c62635c7eb10aa 0xf7432f4b19807a 0x6ec1d943dd88ea 0xa402e43b38ef6) (w 0x1ffa014c10d0072 0x305c20780bf127a 0x2f043fe89b900f2 0x1fec5a3803f08de)))) (q (q (q (w 0x1d3c1ce89c7133e 0x2c342f289270e8a 0x20343cc81030496 0x2f8a02ec80709f6) (w 0x1d3e085865f817e 0x1d3c3bb81050791 0x17640384fb00ba 0x23941bb86ed0f71)) (q (w 0x6400e80f5020e 0x2f045c1874f13e6 0x17421e8b7d0f32 0x11a202ec80709f6) (w 0x8c59184630c1a 0x2d0413d827f098a 0x7b40b180bf0793 0x1d2a02ec61b00ba))) (q (q (w 0x26d2306c27d053e 0x239605f874f8086 0x2ec2586c17713ee 0x1725a3c6a918c6) (w 0x4ac4f8405d961a 0x244c55382e51272 0xf41c8839d1062 0x1e741258101124e)) (q (w 0xeca080c2ab107a 0x25b408080871632 0x1452080c2ab00ba 0x35458c877b0376) (w 0xaac5138c57010e 0x4046348c5e8767 0xaac02e896d0766 0x43c0e181a680bb)))))) (q (q (q (q (q (w 0x3bc30682a1045e 0x2fc02189c904fe 0x318c4fb88b502ee 0xaac02e88411016) (w 0x7b41e4405d8c36 0x18340b9874a8203 0xf2602e80028767 0xdc00d8765021d)) (q (w 0x175a28ac0f301da 0x11b423483b908de 0x2cc04387968baf 0x36c48988688c1b) (w 0x30fc208800d05ca 0x1d145bc83910e5e 0x24b448e8937176a 0x28cc49e840e8e97))) (q (q (w 0x2b643a58b7908de 0x2ec401385f1123a 0x3cc4ba8079010e 0xf2402e861b0086) (w 0x2ed451f8ad88e97 0x288438f87cc8ecb 0x6bc0d5812b0362 0xe2c1c6802305ca)) (q (w 0x2a743b28af1008e 0x24dc1c88ad91366 0x24e662a85688ecb 0x178415f82c3040a) (w 0x2e8c11a858d0472 0x2884392812b099a 0x1d1454e84fb11d6 0x23ae49689b30d1a)))) (q (q (q (w 0x11dc49f80610969 0x240c3e6888f0216 0x23ac3f488ab107a 0x234078842305ca) (w 0x1d94213842d004e 0x6405f80b30182 0xf2402e861b0be2 0x3d44f140618e96)) (q (w 0x1e5a3a5c0610792 0x31a405980fd0206 0x1d2e1e480610e96 0xbbc1c8891310d9) (w 0x314c208893705ca 0x25d45bc80791102 0x2314021891d01e6 0x1d963a583c900ba))) (q (q (w 0x73c3248051019d 0x1e3c143892d0e3e 0x54c3d780871632 0x1f444498603050e) (w 0x2fc05980c11082 0xf2402e8765014e 0xa1437b40518e96 0x92c62582451362)) (q (w 0x256202ec92d0d1a 0xf243a5805118d2 0x2c34067c80f00a3 0xf7c0fc8c148793) (w 0x2b641a88329074e 0x2ac0e78525057e 0x1a3414384770e3e 0xaac48e86df125a))))) (q (q (q (q (w 0x1e4c5d88ac6839f 0x1ba44f185eb020e 0x73c3ea82ab125a 0x216c45d8845112e) (w 0x33c02389750fe2 0x7e602883c911ae 0x15ec23984711891 0x7e4438839d1486)) (q (w 0x1fc450b82850506 0x1c8c37488bb10b6 0xaac46b88c9125a 0x14444b83c9108a) (w 0xd460c5879283f3 0x73c3ea81f90376 0x22ec42d87f1112e 0x14446b83c9108a))) (q (q (w 0x22f40238bee83f3 0x33e0fc8051019e 0x7413a8975004d 0x290c2378469065e) (w 0x1b040fc80cf10e2 0x2324496891d0dd2 0xf2442282ab11ae 0x2c5c22d40cf80a2)) (q (w 0x7e648e86df15b2 0x33a080c10118c1 0x2cc3ea43c9817e 0x216c3f88897039e) (w 0xf2406088451176 0x33e02888d7019e 0x3f408283510fa9 0x1ff2028c051019e)))) (q (q (q (w 0xe344e382e50822 0x43c25983b50dd2 0x3cc03c80871762 0x12ca067c04501de) (w 0x33c5be87fd0e36 0x1f6c043810e819f 0xd460bb89f713c6 0x4040678b370ffd)) (q (w 0x2d445cf40cf86a2 0x1ff425d835f0946 0x2ec4403880d1012 0x3cc011810700f2) (w 0xd4602286290d5a 0x1ddc17783351265 0x2df440487fd0ff6 0x41c5f143c9900e))) (q (q (w 0x3cc01189b487bf 0x11431483510c93 0xd460288101019e 0xf240bb874f13ed) (w 0x144067818b06a2 0x284c177886e86a3 0x271c2078411001a 0x19fc03c86e9004e)) (q (w 0x29945cc8a6d01e6 0x62c263835102fa 0x40406783df1762 0x7044fe410180a2) (w 0x10c4bb8a7d1826 0x33c08087ff02ee 0xfbc22140cf80a2 0x40654b83d905b2))))))))) (q (q (q (q (q (q (q (q (w 0x3540468045129a 0x2422067c0cf12ea 0xf042c243518046 0x131430b83708793) (w 0xdc60f6827f02f2 0x211a1ecc6171131 0x1e459d84750c2e 0x9c62b80f30782)) (q (w 0x25b442180d50086 0xc3436d43ef8556 0x104420787ef05ea 0x110e00688c7001a) (w 0x27d22c2c0cf1861 0x1cbc221871b80f2 0x24dc5bc890b08e6 0x10b448e89b315b2))) (q (q (w 0x92432a4443804e 0xfbc06a84428cab 0xfbe2c28051019e 0x4a2221c9351585) (w 0x8bc0d68a89038a 0xee42d785ab03d2 0x1e7459d824b17fa 0x21c0138c5700f2)) (q (w 0x20ec06a804313ea 0xcbc55388308e97 0x107c1dc8adf15ba 0x109c62b808b0722) (w 0x1d2c3668c3916de 0x131441f884708ea 0xaac366474f8c2e 0x1741ef87b48ecb)))) (q (q (q (w 0x2b642388473145e 0x1d9446587f310ba 0x9a02ec2ab085a 0x1d3c02e88eb81aa) (w 0x33c02885850c2e 0x12e43a5405d87de 0x20c41cf891d0c7a 0x20bc41c802717da)) (q (w 0x1f6c3bd883d0fba 0x185c423847502f6 0x2a9c2c0853e8c7b 0x6160bd8349030a) (w 0x12d44cf80d50c79 0x1dec4188475073e 0x5ec3ed8617108e 0xaac2214581830a))) (q (q (w 0x1d3e0e28c5a8c7b 0x23aa185c17b0615 0x160431e88eb885a 0x185c0c2817b0fb6) (w 0x1441f7805d0b0a 0xac4568405d819e 0x16c423a83dd0563 0xf761558843108e)) (q (w 0x1bda1f7c61700a1 0x78c2ef85fd031a 0x11fc2d882890e9a 0x24b43aa87450d1a) (w 0xaac49b8ad906ae 0x223c3f1884d07b2 0x9c2168895106a 0x4d40d443d980a2))))) (q (q (q (q (w 0xc342734581838a 0x213437b88ef061b 0xa43c145858fc6 0x2eec09585850366) (w 0x9243d281b10722 0x11fc0f182bf1896 0x1a3454e8a2f0906 0x26cc56c89370e9a)) (q (w 0x226414482ab125a 0x9c2168c310c2e 0x30c2014c835111e 0x33c02e802901aa) (w 0x8c362405d80a2 0xd2c36240cf8a96 0x18f61258a4c8b0b 0xf7c1dc87990b2a))) (q (q (w 0x126c3dc846f1722 0x201c25d85b1054a 0x1e9640688091022 0x1926362801d0c91) (w 0x17406782810f4a 0x19d633a81aa8fc7 0x223e362801d0046 0x177c2fe84f90bf5)) (q (w 0x2724140888e8bf7 0x161402e87e30006 0x6c59c47e380ba 0x17435489750f4a) (w 0x1f8e00187a58fc6 0x19d224dc5b10935 0x11bc2348177003a 0x1f8c4e4828115b2)))) (q (q (q (w 0x17417f805d0f4a 0xf340ab80a48f4b 0x2341ef88fb046a 0x109c3cc8b7d04e6) (w 0x1e9421e805d0006 0x1a162d88684814b 0xfbc3d28b470149 0x126a1f7cc31014b)) (q (w 0x1e72158c5b10562 0xee41ef85950c7a 0x11bc24384670f7a 0x20fc2d884bb0562) (w 0xaac41e8843108e 0x18b46228a168b2b 0x45c16685670656 0x119c18a83b90cc6))) (q (q (w 0x91c12485df0e5e 0x2b5c3a2875508de 0x16c44968ad9126e 0xc341b145df8b2a) (w 0x59c0d4811b0256 0x1764197852f02ca 0x17ec23482490be6 0x11bc1c881e3057e)) (q (w 0x1d143aa8a9d0e1e 0x2b6449b81b10d1a 0x1d3449689b3169a 0x21643f788cf0512) (w 0x177c42188c7116e 0x9242ac430d8b2a 0x16d41318167057e 0x198c2cd85310a56)))))) (q (q (q (q (q (w 0x119c23483b9065e 0x1ccc387846f06ae 0x2b6449b84bb0d1a 0x234c49689b3169a) (w 0x232c3f988dd108e 0x98e2b58595061a 0x462186c39f0ef5 0x211c158811988de)) (q (w 0x2b62158c2ab1086 0xfbc13182b10232 0x23ac028805d014a 0x29d441840a587de) (w 0x118425983b10dd2 0x4661dc883d08de 0x28e18f83230145 0x29602886170149))) (q (q (w 0x98e3bd807917ed 0xd1c3ed89f51062 0xac6155883d0046 0x24745bc871b081d) (w 0x14463080270562 0x3184013842d1862 0x119c23483b907a6 0x2d8a18fc05d014a)) (q (w 0x109c216802707a6 0x11bc02e80a515b2 0x31846184323863e 0x2bf43a543b1814a) (w 0x3184155846f08da 0x315c08c802687df 0x14415583ef07a6 0xec4191805d18c2)))) (q (q (q (w 0x14430b80a5063e 0x30c4052c0bf00bb 0xf743668c428233 0x8405283d90c52) (w 0x46400c81af0256 0x402052c05d003e 0xc8e24f831f811a 0x14402e8119014a)) (q (w 0x10b41918026814b 0x14408c805d014a 0x2f1c1c88aa0814b 0x3040524323926e) (w 0x1742638a6300ba 0xec633d8782814b 0xf6601080190c51 0x29602886170149))) (q (q (w 0x7c58086170919 0x17402881ed1646 0x1da21eec4c5014a 0x2cc00f87db07b2) (w 0x1f6c1ec844287df 0x30c430b83ef003e 0x1440148027085a 0x30c2014c3dd00ba)) (q (w 0x7a40b143ef87ba 0x2cc19144439642 0x27841278a8c8647 0x7e623a81f888c3) (w 0x2340fc874d1069 0x6c4221832308c2 0x1d3c3ed81ab150e 0x1740538019003e))))) (q (q (q (q (w 0x2941f786170052 0x172014c3dd00a2 0x1b42014c0290182 0x4640108019003e) (w 0xa6028805d0052 0x17608281030ee1 0x3b407a8087148e 0x40c30640a581ea)) (q (w 0x3d400c80f101fa 0x46405280288233 0x46640780298052 0xd7c23a861711bd) (w 0x21143b288de83f3 0x7e446d83710c2e 0x221403c80871762 0x14408c80d513ea))) (q (q (w 0x7e60148897014a 0xc8e0678b350a95 0xbd417583c51285 0x2de41ab8411081e) (w 0xaac48e893715b2 0x1fc446d8649108a 0x221446488bb10b6 0x27d40438bb100f2)) (q (w 0xa2433a42eb81aa 0x211446f80230562 0xbac1b886170bae 0x221403c80871762) (w 0x46406a804313ea 0x7e4052802900a2 0xafc48a826a814b 0x25aa08cc6950d0e)))) (q (q (q (w 0x3045b941f983da 0xac606089f484d7 0x37a175c08d152d 0x31436242f580ea) (w 0x30458580f286e3 0x92c55843dd811a 0xc062d6830087df 0x31aa221c34706e1)) (q (w 0x22458c44618a8e 0x15660dd861e891b 0x16560248a5901dd 0x3ba2acc2970ab1) (w 0x6ac00145ad94ca 0x1ef22ecc02f0362 0x22622efc79d01ee 0x2f3c44845f397f2))) (q (q (w 0x183608287828bf7 0x2eba30fc1050f19 0xaac56c463d8556 0x12143b54649805e) (w 0x18f2242c02f0556 0x187c45046758d2e 0x19ee0448c088c3f 0x1743d380ff0f09)) (q (w 0x1a1e01789be80bb 0x1212362c24b0c79 0x1d62242c28f0156 0x2c9c2958b0905ca) (w 0x1d744ff8a371456 0x2a4c2a3839d0eaa 0x95c20c46d1866a 0x19ee083867a8833))))))) (q (q (q (q (q (q (w 0x224a38dc81f1145 0x2bca397c861073a 0x3f43e2474b866a 0x2cbc07e87d08e9b) (w 0x1d660178ad911c6 0x17223aec6590585 0xe842ac45c9805e 0x1d960178c308ab3)) (q (w 0x21123c1c18b0ef5 0x4dc33547a58c32 0x1c6e38d88a88cd7 0xa2001c02f0005) (w 0xa045414029805e 0x1ea23f1c2bf0362 0x1f8c161481f931e 0x1f4407e88a28fc7))) (q (q (w 0x32601780c8910b 0x102a447c02f1249 0xbc25b440b805e 0x12ce01784b2896f) (w 0x116a22ec02f08b9 0xbc22c445b805e 0x12d601784b488b3 0x1042258c02f0961)) (q (w 0xbc2094411805e 0x103e017840e8827 0x103222fc02f08bd 0xbc4b8440d805e) (w 0xdee017837a9123 0xde21bec02f06f9 0xbc1bf4379805e 0x238e0178a1886ff)))) (q (q (q (w 0x2b6231bc02f0c6d 0xbc56348eb805e 0x23ee0178ad691df 0x2e02481c02f124d) (w 0xbc4a34909805e 0x249601789b2922b 0x2472493c02f1699 0xbc4d3491d805e)) (q (w 0x1976017865c925b 0xc6a004c02f0011 0xbc137431b805e 0x51e017814684df) (w 0xbca2f3c02f0bcd 0xbc10f42f3805e 0x24ce0178b96843f 0x54a28cc02f0a31))) (q (q (w 0xbc3894153805e 0x24d601789368e27 0xfa249bc02f14a9 0xbc05043e9805e) (w 0x24f6017894a8143 0x24a2331c02f0cc5 0xbc5c24929805e 0x250e0178b9c927f)) (q (w 0x2dba491c02f1245 0xbc5ac4947805e 0xca601783289297 0x1b623b5c02f0ed5) (w 0xbc19246d9805e 0xa560178294864b 0x1c02232c02f08c9 0xbc50b4701805e))))) (q (q (q (q (w 0xd66017835892b3 0x762328c02f0ca1 0xbc32741d9805e 0x25ae0178b948c9f) (w 0x1e0238fc02f0e3d 0xbc06d4781805e 0x25c60178a6e81b7 0x30a24c7c02f1649)) (q (w 0xbc4f649a7805e 0x19fe017867e9367 0x2d3a4d8c02f1361 0xbc61f49b5805e) (w 0x126e017849a937f 0x182028c02f00a1 0xbc5da4061805e 0xace01782b293db))) (q (q (w 0x73a2ebc02f0bad 0xbc05241cf805e 0x296053845e805f 0x1b6a4f8c6df1239) (w 0x8741bf83970066 0xa1cbc2ef066a 0x2de420846db8356 0x285e0d680029427)) (q (w 0x17a619a85e910fd 0xa43fc32f08b1 0x186446a4a199632 0x10dc21d86a49467) (w 0x6c40b58002886f 0x11cc25a4a3f8582 0x8341f94a4d8726 0x17bc30a8233083e)))) (q (q (q (w 0xfce2378a92841b 0x3042276c9c309d9 0x280425a49c3817a 0x145605f851494ab) (w 0x29b605a810901d9 0x2c1a537c14f0301 0x62c3c84a7587c6 0x2a0e07e81050fa6)) (q (w 0x10b448e899f0961 0x205e0218816950f 0x14fa3b1c0bf0ec5 0x2754493436986d2) (w 0x2b0e12088289563 0x2b1e15580bf1085 0x1f4a541ca831149 0x5e453e4ad18316))) (q (q (w 0x12dc500837c95af 0x2a140764a01873a 0x11d422c4a8581e6 0x2b761dc88e095b3) (w 0x69a1f9c28107e5 0x271c20841a79342 0x29f4567812895fb 0x281422c4b0782ee)) (q (w 0x30c3454b0b8d96 0x2c5e19a8306961b 0xeda58cc5b1155d 0x2e0c4cb43b780aa) (w 0x26864d081aa932f 0xde2590c3c10191 0xf0422f4b258722 0x2cd64898002965f)))))) (q (q (q (q (q (w 0x2cde0bf804717a9 0x9f25a3c0a708b5 0x28340014b4d853e 0x2d660d78002969f) (w 0xdc25b1c0470005 0xc41df4b6f8046 0x5fa1dfc72d0e92 0x2fc1d9472d96de)) (q (w 0x1d261e0845a8767 0x2dbe4218b771069 0x104a5bec90d0005 0x1b9c3e34b818782) (w 0x1ccc4924b85906e 0x1e8612587a0972b 0x15e25cbc1790fc5 0x28ac4b74b998376))) (q (q (w 0x12124b7c92d1326 0xa8c10b448588fa 0x5c4348407180e2 0xa8e2f4837a842f) (w 0x3aa1bdc9af124d 0xd1423645e992f2 0x1a4623a84b2868b 0x2d724bcca791259)) (q (w 0x1d4a4d7c5470cde 0xcf44aa4b5d8216 0xcf64ad838b071a 0x18924aac3ab0969) (w 0x88411281fb00c6 0x6d434b867d057e 0x18e4c980eb0372 0x11720fdc39d096d)))) (q (q (q (w 0x6ec47e462588ee 0x2b2e0a68aca91fb 0x1432255c1d30955 0x1b0448e421b8436) (w 0x68e0d1838c8a1b 0x251a4d9ca691365 0x2ac43004a6988ea 0x153c2a686f2973b)) (q (w 0x18044a388eb0b6e 0x153633787550bfe 0x1bce214842b0d49 0x1a9210ec50d0439) (w 0x12da1cac39b072a 0x274c006439b885e 0x251a5cfc42f096e 0x2ac3124baf890e))) (q (q (w 0x3ec14389588c4b 0xbbc509891c976b 0x2f1e15589349427 0x1425cec2891739) (w 0x1444514bcf8c0a 0x8ca5fcc13b0c2a 0x22d46038967041e 0x2f242a64bfd826a)) (q (w 0x165c1dc85b91146 0x8e411981d30b36 0x1a5c27282bf029a 0x3ac4718a9d0e66) (w 0x215c46684bb124a 0x231409588b30fda 0x23543e8828111b2 0x11f41e08b168a9b))))) (q (q (q (q (w 0x2c34436889305de 0x3cc4fc88810062 0x2334442854d0d52 0x2aec46a84c70a7a) (w 0x65414e87d1017e 0x4ec4628bfd033a 0x2fc4e48bf911b2 0x259a440c2350a9b)) (q (w 0x83c0d48ac90332 0x220644081770a9a 0x22040d780191391 0xefa2a6c54d02ee) (w 0xe40e843bf866a 0x1532440cbbb035e 0x2c2a2a6c17711ca 0x2472471c0bb0782))) (q (q (w 0x259e20588e596f2 0x21124bcc9790a61 0x76c1374ac98482 0xb34295885484df) (w 0xfac2df452b8592 0x1d541448b9d0bfa 0x5ec2a14b0b8cde 0x185c46a4b178692)) (q (w 0x103c4e984b697f3 0x19a6150866897fb 0x240a540c17d1501 0xb943444903873a) (w 0x6c450b4c098722 0x11a4498846c942f 0x304e0e081289263 0x16060f385810352)))) (q (q (q (w 0x217a60ac39d0e01 0x21bc43588690792 0x288c44f43c990c2 0x21dc251888890bf) (w 0x10bc3b84a23914a 0x23ac60f840e982f 0x3260fc925138a 0x2e02006c89916da)) (q (w 0x5d429f4b8185de 0xda61b0836882eb 0x1ffa2c0c1770b01 0x1ff44048807171a) (w 0x15f44004b8d901a 0x217c511457d8f32 0x11450e4a23914a 0x1e40e98b8c9853))) (q (q (w 0x7b4046822f1852 0x2f2e5e588a2971b 0x21c046857d1719 0x1ffa5c6c22f1852) (w 0x15f440687fd11c6 0x7360e6818b145e 0xae016802b021d 0x3bc08781cd00b5)) (q (w 0x2fc012832f0022 0x2fc26b8c108023 0x941c0801102e6 0xecc09481730056) (w 0x13cc57282e509ae 0x3bc6148b8d09ee 0x186411781e7008a 0x132405f8087011a)))))))) (q (q (q (q (q (q (q (w 0x40c5cf401183da 0x202c3ff8801073a 0x1fec3cc880d0ffa 0x44043808d00f2) (w 0x6f2008c1ed0c32 0x8bc008802b82ee 0x40c5a8835e8023 0x1e643fe88010afa)) (q (w 0x2a0440687ff005b 0x1e40f680110b86 0x46043808d045e 0x1fec403842f17b1) (w 0x2a94400880b0f32 0x110c07a8027035e 0x1324138868b01de 0x2fc0088585019e))) (q (q (w 0x1e40f6808d010e 0x251a008c619045e 0x142c45141bd88ee 0xd2426441cd8c22) (w 0x14f227bc95f153e 0x2904094450b82f2 0x5dc001461182aa 0x238e09d8aa48d17)) (q (w 0x8c3ff88f1173d 0x21c3fe80cf0f32 0x114079897500f2 0x2c4c57b827d01ea) (w 0x1fec40682ab0fee 0xb403c8a84819f 0x23c60438b72805b 0xb428ac0730a29)))) (q (q (q (w 0x1fdc150880d11e2 0x1454221402d8556 0x1ffc47882ab0fee 0x1fec0678b13005a) (w 0x181c2d4402d9002 0x8c3768b3b0772 0x3cc03c80870afa 0x200407e8abb0ffa)) (q (w 0x7b433487b902c6 0x11415587f7178a 0x1fdc05f802d0ff6 0x15f4620402d8556) (w 0x163422187ff1002 0x1e440882ab0fee 0x3bc07a808d0ffa 0x1a22067c7f5008a))) (q (q (w 0xe4417288010afa 0x8c07a8351071e 0x3bc067880d1576 0x1e404680450ffa) (w 0x2dcc3fa82ab0fee 0x1fec0168b1311e2 0x2832016c2ad0fea 0x1240468bed02f6)) (q (w 0x5dc4c58c28819f 0x14560168ad3017e 0x181e5598c09154d 0x18544218c41108d) (w 0x8bc262802f08c6 0xd1c0d78a0d106a 0x2fcc30380210046 0x17428a8837004e))))) (q (q (q (q (w 0x1e40468087019e 0xb40248ad30556 0x181e05989f88a2b 0x43c04d860507b1) (w 0x12407889f90c0e 0x11241d68bce8c0f 0x116c1dc841f1242 0xe4425a86e91352)) (q (w 0x2a8441a8af1021e 0x181c13980c10166 0x29c155883b106e 0x12407880f513f2) (w 0xb4569851513ee 0x7c50683d8875b 0xd4402a81ac8a2b 0x2dba303ca0d0276))) (q (q (w 0x17bc0138bc91602 0x19a61558b330c2a 0x227c45189011415 0x19a45d8802f10ee) (w 0xb6416d83d50252 0x244c50882e50612 0x6fc02a812b045a 0x27740d782af0fb6)) (q (w 0x18a41978023068e 0x14544ca8607098a 0x23404380cf0316 0xabe024869d00f2) (w 0xb6e53b80551541 0xabc4fc804901e2 0xabe569802d075a 0xabc41889f70059)))) (q (q (q (w 0x287441843098556 0xabc01689f30556 0xc2405f81771316 0xb456982af1062) (w 0x316c09442af8556 0xe3c1b0838c8613 0xeb65178a9286c3 0x24b2303c0110469)) (q (w 0x7b459446699292 0x2792345c2af0d16 0x65430886ed980a 0x83c0aa81ed1576) (w 0x7b41198237178a 0x7c609181f08feb 0x12ca3fbc42d1255 0x10b425b47fb885a))) (q (q (w 0x8c6303823090ef 0x4a20cbc4d9032d 0xb400146078dda 0x105620a8764805b) (w 0xaba376c16f102d 0x1c9c1574307860e 0x161606185848e4f 0xaba373c2ab0dcd)) (q (w 0x2f0c157445388a6 0x23c65eb82ae902f 0xaba38fc2ab0e3d 0x44c333492197b2) (w 0x24ae1558bb48ccf 0x2e724f2c4cf1595 0x6428a49f38556 0xc8e05f83228a2b)))))) (q (q (q (q (q (w 0x462505c0bf160d 0x3f40e741198556 0xa62ea8028839f 0x182505c0431415) (w 0x11d436840618baa 0x2a1603c85d68da3 0xa51dc0b71475 0x2b2e16181b113ba)) (q (w 0x301257bc42d111d 0x97a14dc29f0536 0x90c4474b01818a 0x23cc289838a8487) (w 0xa361468a668a27 0x21d2447c0ab0f8d 0xa8e151837d185a 0x20dc44484850f8d))) (q (q (w 0x2ebc5fd44859152 0x23aa43ac93516da 0x16a2479c935174e 0x10bc36446af8d5e) (w 0x2c1e28f849894cf 0x237c3da8a491059 0x92c4224a499152 0xa840d24b138f3a)) (q (w 0x2ca623b8152834b 0x25ba59dcbb71131 0x24042e5496f8376 0x204a2e5c8a3114e) (w 0x90446b4ac99592 0x27b446b4b51904e 0x25ac4cf891c971b 0x2e76120863c92d7)))) (q (q (q (w 0x21ca5cfc1bb12b1 0xa5c4234ba788ea 0x218250aca150f7a 0x7146094ba7974e) (w 0x2ed6177840a838b 0xf5e23483d708d9 0x65e29d81970a85 0x2764fc809d1329)) (q (w 0x2d624bdc97b10d9 0x3ec3c24b598256 0x210207dc79b0f8e 0xb24499479b873a) (w 0x2ed25dbc37906a6 0x22025e1c1fb13a6 0x41c58f488182f6 0x12dc1cc85669793))) (q (q (w 0x60c3334bcf8966 0x234119418384d2 0xc4c04a4bd78472 0x2f6633e80ea812b) (w 0x2422558cab11525 0x1c842734bed80f2 0x2fee319855c8e43 0x302617784bb0e49)) (q (w 0x138a608c1d30651 0x2e34453400f801e 0x3f44534b8d90e2 0x2ac14381d89827) (w 0x229c08287929853 0x2f4423b83b0985b 0x1e4a1d8c8eb126a 0x1a925e8c7d50212))))) (q (q (q (q (w 0xf9c3928549061e 0x13ec60584bb0aea 0x188c32d813312e2 0x129c141800b03ba) (w 0x242c075867d1376 0x19bc3918925153a 0x4ce0dc81b5055a 0x196e3d98a4f16c9)) (q (w 0x302e3cb80fd0f4d 0x302c08180f70f8d 0x20fc25d883c9863 0x31062168934987f) (w 0x1f6a621c0491219 0x1502622c1e5003e 0x104a624c991033a 0xd2455948e591ca))) (q (q (w 0xfe45c982e29897 0x2e4e30a8bea87f3 0x228c450885f12fd 0x22dc600887892ff) (w 0x21e626984cd1116 0x264a445c42d0815 0x6ec4954c018472 0x31560f684629257)) (q (w 0x2d3a1ffcba907fd 0xabc5b14c5b8032 0x1ca61a4872896c7 0x9fa590c0a71641) (w 0x68405f89f70022 0x1ef43dc823112ee 0x27ca0d0c2ab16aa 0x317e16b89470ae2)))) (q (q (q (w 0x3d40818be31815 0x318638087ce97c7 0x1d543de8b391525 0x1f442a3866f13e6) (w 0x28bc30a87d70c32 0x1f3c1c583471673 0x14d455083510076 0x185430c8391179a)) (q (w 0x1f3a29ac1a10f8e 0x8c1a483471672 0x2ce60d086150042 0x28a44b98a150759) (w 0xc3b9803914ee 0x19bc0d881bb0eaa 0x18643e887cb0e02 0x14d40d086150fae))) (q (q (w 0x1acc07d43ad9672 0x11a435346b381ea 0x1acc4a3897388de 0x160c36d46b38c2a) (w 0x1acc00f8019075e 0x185459c83ad0f9e 0x14d40d086190f8e 0x3d41b980fa875b)) (q (w 0x302c01b898c86e7 0xebe07a810301f6 0x14d623780530d4d 0x1daa359c7c70c2a) (w 0x2fc50a87bd1356 0xdc3e280ef014e 0x18d407a80fb181a 0x1f5c35980eb128e))))))) (q (q (q (q (w 0x1f041ce81a10c2a 0x1f1c30c87d1075a 0xe740d089468db7 0x18643e883ad0f82) (w 0x1c023b5c3730f8e 0x1a9c1a587cf0bb2 0x1f5c011801d0ed6 0x1f041ce81a10c2a)) (q (w 0x1f1c30c87d1075a 0x1dac29a87c68ed7 0x2c843e245358c2a 0xdc60687c301de) (w 0x251c07a80fb075e 0x1dac36d87d30a6a 0x6841d687c1073a 0x68630c87d10f8e))) (q (q (w 0xe440d8858318c1 0x4c04f805900ae 0x96c07780f10252 0x3ec605803704b2) (w 0x1f1c3e580f50206 0x18543eb86190fa2 0x3843b940138342 0x6c40dd80030f7a)) (q (w 0x18643e882c30c7a 0x68411c86150fae 0xe4458a8bcc80af 0x267c52184b50f82) (w 0x1f1c00980570d2a 0x282a009c6190fa2 0x1ef402cc7b904a2 0x1f2c00982ab16aa)))) (w 0x1742009c6b30342 0x1dca04fc7c513e2 0x1f044c3803f11fa 0xfe1978031088a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979736741134342),(1,1425470),(3,27808651550416138681237526),(4,827042477460455760500823244872),(6,56829608526831814055728477041100251158),(7,59485062437019639940397353020015870024),(8,1121499123834839191),(9,136902754926620),(19,1753174),(20,126456119107681),(21,12550791334),(22,1425486),(23,1117019163707261025),(31,61151262633564559144657902464953696284),(38,13872496536163193389109),(40,1117024664419754081),(41,14765744330),(43,11807037689247396266012),(44,75264044828583125107048476),(46,10201727009),(47,1116988371072901145),(48,72544035503376916722491424),(49,18943791099827012174991782748983935008),(51,1121523315976298665),(53,842269349062697110),(54,703177750965524787600633831443),(55,1490998),(56,76473560930495114746503321),(57,118209178165311),(59,116560246309013),(73,1914089222441812010),(74,25942769225122153660669548427196984680334556897306),(77,12416393279),(78,977394930338185369),(79,539789009847513678671165751322),(80,4612194984016132833342),(81,7416487435122425118868),(82,1558330689328922698),(92,8412557571358597644445),(93,12618090910408166268998),(100,414381199000584218),(101,74962330121229603585056975),(102,7505115550093248009750285254524978),(103,1058459724167897239),(104,2515266406971510306941989988876316),(106,118209782341786),(108,14832607381),(109,168800160878696225129110040429047577034784),(110,133602676686911),(112,102816149790865),(114,968376736504094875),(117,3539006),(124,9298240006267967209515),(125,10470162465),(128,8929260079450915717270),(138,247607957310063223078939590662),(140,129361814882669232803545114),(141,14905419600110310195234),(152,1324087979945549830),(153,11053888578989279130892864307442473995776033169442),(160,13893157024),(162,7140032177226189398194071995605024),(163,846853145309220565352855535686),(164,7302553858654636807934968194465862),(169,4464548965583262547993),(171,126455515504777),(177,118209782366271),(180,106390084321065885076029457),(181,127005875372207),(182,277331515939561726010775109666),(186,1062978718233223341),(192,297137347494716228791800496162),(193,6368939089060312379133258705018920),(194,132506923425967),(195,1085492868750647503),(197,1286289),(200,1094503917571096746),(201,1026919682966642856),(203,1058470170803470504),(205,1135039063264977071),(207,1067464173972308110),(208,136901546967068),(209,7674777888649905578151),(210,139100771704989),(211,623978908149531051570102501518),(222,3579078221850369851421),(226,1085492866602901679),(228,1085492866602901649),(229,15369650290),(230,131955220938833),(231,279804675603064522010156875805),(235,12987052816778052313120),(236,32989308600346),(238,15089945614031377539106),(240,100617260572735),(241,11806479223652149010464),(242,96218006110353),(248,9335142475223409205418),(252,8966158060200966676649),(253,12987016787981637378080),(254,309517654397539365418002808861),(256,114859759342597480827494432),(260,103916131229862),(261,9187568539678377894089),(262,616567288136468207895427080342),(265,100952795824878851417890895),(267,1058442131310518414),(269,59822521210098784730594229708680224808),(270,32342566113845914806902846),(271,1504253408134668358),(280,1121499123901980838),(289,299616551934913580619228512281),(290,1441184319908610073),(294,96218006036507),(295,1094492919233421465),(303,102816284008602),(304,1094477526070583450),(305,30907613902407310180356840959578161184),(308,1414163272303001642),(309,14698537110),(310,1414163272302936090),(311,517946396431958042),(313,14429921343),(314,100949475365906288218857546),(316,102816284008621),(325,11585118260682304167978),(326,14020088509751536082989),(328,11806195461140892614685),(330,4612194984015730008106),(333,1139535512979595432),(337,827014676889565655717609332750),(338,309520072249178594676352221213),(343,639039),(344,14698274966),(345,36574175444400737421295648),(360,517249969341432039186687935647780430217282),(362,14794739153262386675778),(363,68723436552224),(365,932341340938920081),(371,3579060206902842753046),(373,1035946125889749175),(377,12322888955985366491143),(378,544757697290793402271590973580),(379,1441249195926708280),(380,13208413748962376736809),(381,1139544311555612853),(383,129208053096635),(384,8929264587446643253417),(387,27808651527893742229381134),(388,8412539555311223431340),(389,138554237534383),(390,6862837367098044964922),(397,8296332496021207130562548075782162),(398,1094495120404390089),(399,8929260079450915717303),(400,1094502817254269082),(401,1089991518964900023),(402,3473467),(404,32989308665882),(405,15089999657227509891106),(411,1486237360290627659),(412,1121523865060548665),(413,1486246157188956235),(414,69823878784447326914224270),(418,1058466323049865370),(423,127008761258150),(424,13960339627),(428,4612122915973915672605),(429,307042076882487431396084695084),(430,113811198754843),(431,284755528881373903497283764246),(432,113813212414094),(433,122408351372412926619615298),(434,129207784546474),(435,8855432564711244300430),(436,129206643695786),(437,8523413693780991590574),(440,1089991520709853371),(441,13624377377),(443,34155991763780352463994912),(444,1504246261309063238),(445,522480784197009458),(446,1504246261309030414),(447,1504245711217672206),(450,14765744335),(451,8412701705241055846598),(452,936862535235256395),(458,123314603015258981840576578),(459,454635022720153215127120197213664087130129),(461,12986944724889504055321),(471,118207969763361),(472,539804122564168675934457020448),(473,1139536062601158824),(475,8855378519866314465441),(479,371416772350995155627658633295),(483,12470404365078758055954),(484,7505090787060779112545627602010162),(485,562165413741641321675455296180960576946210),(491,1089991520709853338),(492,126458200187035),(494,120960977658039),(495,100615851294873),(500,4612122915973915607069),(503,37783396492986990253547545),(505,14020520895449146466411),(507,8966144560948835467414),(508,8966176092744169758924),(509,1040450275608510671),(510,1044962120432017583),(511,529884280459922631048837726233),(512,1135041812513849524),(514,100616052613262),(517,1540279456911474758),(518,12617969311018801217558),(519,1540279456911474710),(520,1540279456911376406),(521,1540278906820018198),(522,1139514621990125736),(524,1121514516997619865),(539,123314123386405014953541657),(543,2434136767347830231678982132613144),(545,1089991520709894331),(546,12322934001327489499150),(550,1657386792259280913),(551,119311374590104),(552,76171477315281164491440278),(553,264948488252807805351311319054),(556,1558296054712647754),(557,1558296054712647706),(558,1558296054712582170),(559,1558295504352788506),(560,579393721486876025016562384936),(561,1094498968896454834),(562,7708172341677700124820318760296474),(565,986403780672307293),(576,123314123386407213708361757),(578,9298253507718315999328),(581,73450729886136926427529384),(582,118209245290641),(584,1139536064883155144),(585,1026942225773822109),(588,15839617250),(589,309521584070576447957808676896),(590,4612208489316584243260),(591,132505044115611),(592,37782510941183409924735008),(593,34760233285634986286137366),(594,12765628834750780792858),(595,11437499272096421175318),(597,1396214301983711287),(599,96768768655505),(600,1585320401323098192),(601,1585320401323098144),(602,1585320401323032608),(603,1585320401054597152),(606,4125806661722910743014263376384913609589063714),(607,18777373921608059924081185396179214370),(608,194621209395299),(610,15705358563),(611,16242229475),(612,16242262243),(623,74962256293718159898493070),(630,8855486620552029077654),(635,8929264581400738447502),(641,2629694),(642,275381346365599951972068345757134925950460077673906210),(643,111829881506892948957519927),(644,1589804757080735776),(645,1062978719843836079),(646,2744382),(648,1058459725644292241),(649,8744783628215493673102),(650,963884131993116827),(652,3383355),(653,74962256293718160435437736),(654,1441220604195176496),(655,1135039063399170220),(658,12765583798204147130397),(659,921139219441970303187357696050),(661,199027308986435),(667,129204428857486),(677,120409141239978),(678,1080966727188471920),(680,118211393167510),(682,10884029392041627942946),(683,4103505916690493054526937070523963172245274690),(684,37783101309053563033591825),(685,1094503917571096749),(686,11585073225236054728730),(687,106696226868557072286023736),(688,11843327642267988451354),(689,1139539913509036205),(690,8560329705974331457736),(691,123315045737123898500644930),(692,931043344219167655751412285492),(702,117659422359641),(703,8966176092743230144678),(704,72846193189352766977728678),(706,1090000317138518203),(708,117112015560848),(713,114852565067372739238002739),(714,1035941725963935904),(720,134704335896755),(722,1099011914909573335),(726,129207784177818),(729,8929061902373466005673),(733,9298248970029465772060),(734,129207784308911),(735,13724918087124272185396),(736,13724936103172250435636),(737,15772016806),(738,29319808829438023770046493),(740,1491118),(741,113648177709826068980858976),(742,851283146058317978),(743,2434178864865948503441732438204450),(744,12765709902292852490266),(745,1396182408629731366),(747,542278793642921171429886263318),(748,93468018327601),(751,837755302798901281),(755,940939013525403965817992208413),(756,34088887451680),(757,113809990828177),(758,1116992773615460380),(761,9298140883638609731611),(762,6863017558368784269427),(765,940906974040123966614305194044),(769,8855419025868775497821),(770,1040432681274695830),(771,1094473677444317352),(773,1139541011477258410),(774,981863890114265121),(776,8412557572458243481754),(777,9298001285247925452954),(782,1751936541212688390),(783,128652524994593),(784,1787965338231652358),(785,14315123789751604543522),(786,12765583798203610259485),(787,1823994135250616326),(788,1035945575932575886),(789,1842008533760098310),(790,15089887040847405711394),(791,37783396497491139636985912),(792,977399328853983289),(793,2842939),(794,3547451),(795,37782916774058281973399612),(797,133055538471123),(798,1441220604195176480),(800,3547417),(801,19949415999091713996111878),(803,3350811),(804,436899747295879200),(805,3514653),(806,3547421),(807,188022327369750),(808,34088149114895),(809,14794739135668052885538),(810,11806461176816637050897),(811,113811198918825),(812,136351656902713),(813,792356584151810166637734625335),(814,827043686533867342118183862342),(815,102816619430041),(816,3350823),(817,522480785270915134),(818,1630361895557636173),(819,3911160132179417456680),(820,2940990),(821,1121523314097250473),(822,277328793864097631546246447120),(823,3383358),(824,1040432681274695833),(825,963869287847886934),(826,1950127362088042528),(827,2892087),(828,3449143),(829,14429692057),(830,3547447),(831,7140032177226632345236223594078240),(832,3383611),(833,1121529911972389045),(834,37783396492987539606962226),(835,309519165923766794971811274812),(836,29319698144468883111936022),(837,133603213631566),(839,8043483056850581823504),(840,12987070831177367224352),(843,3547457),(844,3187015),(845,96218006134929),(846,824254950418817166),(847,102816485294234),(848,14942313105852063088706),(849,9150404798711757217846),(850,15052993570294320398402),(851,1135026963334570077),(852,118210050842799),(853,1044962122311327951),(854,10738704526),(855,9003105598140916899991),(856,9150404814659709632569),(859,13651153631026661310546),(860,1089973926376063130),(863,2028466290842674116885172300431366),(864,3514703),(865,3187027),(866,11806479223651947511833),(868,29319698112943136233275424),(870,4612122917624927993888),(872,571966081251154743316013768764),(874,1139514622124294240),(875,120410617757883),(876,66524144861216),(879,3514715),(881,14020088512500852293692),(882,129207382007965),(883,1441184320109936669),(886,16174669997),(888,29319845736440270149648410),(889,123314123386405015691821122),(891,2454431560583041301546289728946210),(893,1116992772810154000),(894,1139531114798727325),(895,284758551601733291994249576486),(896,4612194984014522073136),(897,13960339654),(899,129205234262173),(902,2974017),(903,3416427),(904,129758144454826),(905,32342381650910976496189482),(908,846824135369770964982606528599),(909,1135039063197065312),(910,9298140877039728304144),(911,53330273763357),(912,108205650081569638412247110),(914,13208413754460270772294),(915,29319698067898341047541774),(916,129758144356527),(917,1040450275608486038),(918,73148646149317538956542123),(919,8855419053355559501905),(920,4685796227187585439156907138277398),(921,3449203),(922,968375087236587571),(927,1058448728716075162),(929,133605831188693),(931,842273747780321434),(932,12765664863547799822362),(933,109412398870107956041179215),(934,981870487184031777),(935,132503433502889),(936,136901412487222),(937,12550668430),(939,2535548817784198423396314847182882),(940,72543149938050993176117310),(942,96723215973969593140379680),(945,15772115122),(946,1523886),(947,127008023118031),(948,579418203821350410166257311776),(950,10257078785413855985670),(951,10738647055),(956,2434178864865653283477311055216692),(960,517946946456313882),(961,102265117949968),(973,8855274878243026100282),(976,927825094242844729),(977,13872496536165609562167),(978,132503634378810),(981,8486186877131357364311),(1005,132502896590993),(1008,13208332681419566997542),(1009,96720965439677298788204576),(1018,1094477526070411414),(1019,113643491678320666228826199),(1021,12987052816778924843040),(1035,255044967790932805511861764118),(1036,8855491110951476633678),(1039,1031442522906509336),(1049,963872582959571002),(1071,1053968764360220768),(1082,623986463087249792682428973088),(1083,12987052816778589241376),(1084,1666464917665529957),(1086,123616354661145993307029538),(1087,1558357077675171922),(1088,8855495597511828373670),(1090,131951865233441),(1093,12618117935304398225478),(1095,702614324535320603),(1096,1020099166546597742856253079584),(1136,1099011913835569335),(1137,8523413693231168676015),(1138,391858252256100374),(1139,1080949679992578107),(1140,12322934001327489499206),(1141,436899747295903776),(1142,1135039063399309484),(1143,12987016787981636993041),(1144,299615645461891783584133873686),(1145,623984045235574534627597467680),(1146,1116971880479072305),(1147,145657470096019569166547312004427082432546),(1148,3383655),(1149,4612231017210124419128),(1150,13577366650333239713809),(1151,594245071879327059109264850984),(1152,1117019159009239136),(1153,299615645461932311582263738393),(1154,37783211921947516931080224),(1155,1117024659184681049),(1156,279253966913945622),(1157,3449209),(1158,1035927981598785678),(1159,1058472368484507790),(1160,1085463728604979342),(1161,114363102445743),(1162,544999332492329016),(1163,1094495670428688586),(1164,9298212975316300472413),(1165,12322888959833724805134),(1166,3506238),(1167,1094503917638443206),(1168,279805582297415733728296304662),(1169,32438814507037),(1170,3440702),(1171,3407934),(1172,36574286124865180886564896),(1173,62126366629905),(1174,3473470),(1175,1544801199621603384),(1176,9298145413631751454874),(1177,454634856505781752285016908601761049657410),(1178,436897547735777312),(1179,68723436568618),(1180,511805285337479961771746383858466466177058),(1181,1058470169930997930),(1182,4243233078742872473638),(1183,436899747295903769),(1184,101167352135833),(1185,53330005327897),(1186,2028448957264014187371642338213922),(1187,436899746759032864),(1188,3481959),(1189,4612231017210392854588),(1190,8966153550553756844182),(1191,120960976576539),(1192,101167352037529),(1193,1040428282691272873),(1194,12987016787981905428497),(1195,8523422700980246069390),(1196,34088887386144),(1197,1026937277300465809),(1198,1058448728514674830),(1199,1040455773166624934),(1200,12483739711),(1201,8966135553749580988598),(1202,1089973926376104090),(1203,396364601467912254),(1204,96218677100583),(1205,614090802635468652944632037408),(1206,12483674175),(1207,36574175408367542355623953),(1208,4464621029226359275576),(1209,9298068826046585380957),(1210,118209782169742),(1211,12550799535),(1212,481939041164967978),(1213,8855473096552094556231),(1214,118211527385238),(1215,896344759624742164809917399114),(1216,968388282986971311),(1217,1121493625538412688),(1218,125908511481958),(1220,1044962122311065775),(1221,6899906535768877908119),(1223,4612208498113751253054),(1224,1135011021960085660),(1225,34088618950688),(1226,113811198836890),(1227,118210050654271),(1228,16912605308),(1229,3023159),(1230,1441184870067208224),(1231,3514721),(1232,76169300311222052193534094),(1233,2029358041783033077782),(1234,3481935),(1235,623996742129853767720530067516),(1236,3383643),(1238,3416379),(1239,4612208498113751007292),(1240,544992735422562360),(1241,309521583664748076135027572765),(1242,4612122915973915475997),(1243,9597354062),(1244,12550586510),(1245,11437499272096421175334),(1246,3383607),(1247,188030850195478),(1248,1044962121573064870),(1249,68916852234211894783967389),(1250,3449175),(1251,3383639),(1252,103366643802266),(1253,26599578134329822517215302),(1254,9150512885652569923662),(1255,1040432131183337622),(1256,9298240006267967332527),(1257,2892119),(1258,3416445),(1259,136351656443961),(1260,2434136757675242939008448914014232),(1261,13892845722),(1262,113811266068650),(1263,14315123807345938333762),(1264,1135006073687965820),(1265,11745362074),(1266,277330306866150144393750085666),(1267,16309330098),(1268,13577312602188029493265),(1269,12617998514),(1270,4169401058206027333664),(1271,120409073827982),(1273,68726725247035),(1274,11745312918),(1275,12550791318),(1276,113811198787734),(1277,1094504467595583658),(1278,981883686357368922),(1279,3383631),(1280,34155733468823776454246414),(1281,12618009843415447429145),(1282,3416411),(1283,96218408771726),(1284,76171182131347190535807180),(1285,125356876398767),(1286,1040432130981970062),(1287,1040443126635159694),(1288,7896143326083057901743),(1289,3800425643785434152982),(1290,138550948626493),(1291,91268995072049),(1292,84122707042366),(1293,1089973374874959933),(1294,102816082608270),(1295,138550143320125),(1296,13208413754460270542886),(1297,4908922549543368172644305232871446),(1298,133605361377430),(1299,9150422813660022513722),(1301,3481969),(1302,1117010367009792089),(1303,138553096110173),(1304,129206173802669),(1305,136905438937200),(1306,131955691233424),(1307,3383659),(1308,3383667),(1309,120407060586646),(1310,118208037339289),(1311,11806956639297510801440),(1312,102816753819802),(1313,12987016787981905813536),(1314,5608458783281008812048),(1315,10738679953),(1316,113648325319781065383968884),(1317,3416435),(1318,12986944727088460570656),(1319,136349642858551),(1320,1094498968359354550),(1321,1121530461661241528),(1322,1508759207657734176),(1323,837768498281513018),(1324,1035927981598662798),(1325,1121496924475826326),(1326,10334953487),(1327,133603280773303),(1328,1089992070801309908),(1329,15772434587),(1330,15772434575),(1331,240186664709775268365698596889),(1332,4612122917624391122976),(1333,13872496541113814548536),(1334,102814874517649),(1335,297137347494716231541116469282),(1336,13651108582383788974135),(1337,120409074057386),(1338,20771560755870332929125839613823615010),(1339,11812593819),(1340,3481963),(1341,103915594293390),(1342,96218677321870),(1343,810742502202146832),(1344,15772123323),(1345,16241279009),(1346,542278793643164370757634154528),(1347,4464548965584940433470),(1348,132502896615590),(1349,73752592536779443454320793),(1350,9298275989428407902297),(1351,1094477526137757862),(1352,131953073455153),(1353,14020088508102268911676),(1354,9298275991627162722397),(1355,1035946125889749142),(1356,1094495120404332698),(1357,13577366650333239574576),(1358,3449191),(1359,1040449725315760270),(1360,13960339611),(1361,11812593824),(1362,1040455773099507878),(1363,114363102478511),(1364,9298086840441269624910),(1365,1080963428250878096),(1366,9150666051479267631279),(1367,13872496542762007986201),(1368,4612194984015327379516),(1369,113813011087535),(1370,1035928531555958934),(1371,1094477526070509718),(1372,2434166482744992868098160277864488),(1373,1094477526070542490),(1374,1121523315976626377),(1375,1103503417425625244),(1376,1094503917638443174),(1377,1089971173502894137),(1378,119311374598343),(1379,133051309768767),(1380,1116994974383554617),(1381,11806848545759628296224),(1382,1094495120471548054),(1383,842269349196808334),(1384,133050638680092),(1385,1491007),(1386,133056142303399),(1387,1058448728514699406),(1388,12765709902292852555850),(1389,120960977551547),(1390,1099011912292032595),(1391,4612122917624525439038),(1392,9298239962829606887517),(1393,127007620407462),(1394,1121523315976364201),(1395,14765744338),(1396,11806479191216153165853),(1397,120409141239986),(1398,1080992019110232231),(1399,7505387856700126030729720984199195),(1400,981886983817895994),(1401,13356005721448725102666),(1402,9150287705671201398812),(1403,36574286124867380379582496),(1404,14698152078),(1405,1135002771730112627),(1406,1860035030454681622),(1407,32342381650910976496230442),(1408,120409074057391),(1409,8322482272),(1410,9150566928848098377817),(1411,9298240006267967471788),(1412,111225787599529900205940815),(1413,921065172587917929112259747892),(1414,1089991520709730447),(1415,1693419987324829721),(1416,114363102445713),(1417,1116994972370288697),(1419,129207784562863),(1420,113643639274792352479641625),(1421,113809722359953),(1422,98967724851368),(1423,120407261945998),(1425,1099011914909311159),(1426,1504317179809054790),(1427,12322906976431257542726),(1428,36573585121554487165820953),(1429,13577312604388663763017),(1430,297140974714950986839901093940),(1431,12765664862997775466522),(1432,120407060521102),(1433,1121529913046130869),(1434,114363102445630),(1435,70730646913613845308473515),(1437,9298212975317508284491),(1438,13577312604388730871887),(1439,2028466291749516073564784185065478),(1440,1094503914618151066),(1441,1085494518957400233),(1442,1324114368224616471),(1443,1558330689396105298),(1444,1139513522210095274),(1445,819754099772031039),(1446,1139513521673158810),(1447,1040432130646196286),(1448,1117024661197946937),(1449,1040450275608436886),(1450,100066027626524),(1451,1058470170803527855),(1452,93468018327591),(1453,14698545359),(1454,102814606041230),(1455,120960977551443),(1456,15772385499),(1457,13892706382),(1458,11806353090426855424025),(1459,127008962691278),(1460,10335993889),(1461,133053121708095),(1462,9298122867041077305433),(1463,4908882922159277873238764220268566),(1464,14020088509751939129436),(1465,13892796566),(1466,13893189830),(1467,34760011924705551143452694),(1468,3514711),(1469,12416573609),(1470,1035927981263011902),(1471,10335928353),(1472,103367400792108542871592982),(1473,14429905056),(1474,96720928460580076518834208),(1475,3948013103325701980174),(1476,96768768688143),(1477,9298276039463033012434),(1478,74962256181069889258635296),(1479,1121521666105204940),(1480,990912328639144093),(1481,9335016370584881004633),(1482,3039294),(1483,96722736381154319212675104),(1484,1657386792527724561),(1485,13960339658),(1486,11806479223651947700256),(1487,508940846780121105),(1488,118761685827737),(1489,1089973376687325334),(1490,9150548933144977547322),(1491,9298140911124588765262),(1492,117657945710681),(1493,136349643120727),(1494,120410617364573),(1495,4612122911575868964893),(1496,136353804386393),(1497,1441220604195110944),(1498,12618036865563303231567),(1499,55497419007054343473973257905663180870),(1500,7896134288640320413774),(1501,11812593830),(1502,136128068501605072126751667837006543773702),(1503,128104850071694),(1504,118210050842766),(1505,279805582297415733729571758112),(1506,1094478076094898330),(1507,436897547735752736),(1508,120407060586638),(1509,1080981568514555993),(1511,8276094665860160089353458796740640),(1512,1116981226327212048),(1513,9298194954321929101383),(1514,1035945575932321934),(1515,118209782366265),(1516,2547774),(1517,9298276032309361516649),(1518,11745362077),(1519,1950125162796302374),(1520,936862535235526801),(1521,824244504051327009),(1522,13892845725),(1523,9150675058121249792105),(1524,9150639029324163661929),(1525,9150548929847785488473),(1526,680077632351952946),(1527,1026941125456511118),(1528,8634098664021563957402),(1529,7896044216647773003834),(1530,13355924648408021327914),(1531,255044967790932804960025493521),(1532,139104462192752),(1533,12802558334100885135386),(1534,29319698144469983294652438),(1535,100616052613265),(1536,101708986712096),(1537,76171477310752275358351477),(1538,124806650757288),(1539,8412557571359201657000),(1540,886401642377635721902182555727),(1541,85772107784216),(1542,14698152081),(1543,14020088508102268911645),(1544,98410317701146),(1545,136347495178269),(1546,37783101309056311812931632),(1547,5608458770086332391440),(1548,118209782218897),(1549,74960263689500153841401888),(1550,1040432681274720431),(1551,542264284430116438528821035030),(1552,69823878640316744065187990),(1553,1040449723772100783),(1554,8043618171438351753274),(1555,1121521114201645228),(1556,50031738830877),(1557,133605361377451),(1558,136349106503713),(1559,810742502202212376),(1560,10470228001),(1561,981897975645864011),(1562,96768767647783),(1563,118761685925911),(1564,56220658967264800935460896),(1565,98967590600800),(1566,1035926881885814886),(1567,8634112156672665083962),(1568,4464548962835691454496),(1569,1035941725963935914),(1570,132502896509073),(1571,1135024762164027481),(1572,623992812530572170370481471644),(1573,129206509420719),(1574,96768768483371),(1575,11812593703),(1576,1116978479696125980),(1577,1117024663345430617),(1578,8966135553199758074039),(1579,1117010367815032890),(1580,13208620924441847455814),(1581,1040432130646302782),(1582,129204428857489),(1583,37783101264017565619281952),(1585,102816619552921),(1586,11745362070),(1587,100617059303577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404632 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e400882230f75 0x184c0e9803f01e6 0x28ac2e887c50186 0x1a4c4de89ff1352) (w 0x18643e887c70d1a 0x68411c86150fae 0xfe02b8013065e 0xfc52080c3013d)) (q (w 0x68430a87d70f8e 0x2d5201fc013065e 0x15e0d087cb00b2 0xa02cc3730025) (w 0x7413e82a9159e 0x290400986150046 0x15c02c803f014e 0xdcc2f4403f8342))) (q (q (w 0xfc50a87bd0556 0x18540d082390026 0x1ee43a38a0a8027 0x1f2c1558b550f7a) (w 0xa01fc0230042 0x3d415e81b11546 0x17b407585e90d2e 0x47c55540578026)) (q (w 0x15ac009861a80b3 0x282c08f83b2813f 0xaac5aa87bd0f72 0x1a7c50541a18f96) (w 0x256212cc177017e 0x2eec00c81b117c6 0x15c014813b141a 0x6843e380130faa)))) (q (q (q (w 0x285c4ac425b813e 0x15c0148be30276 0x4c3ea801b003e 0x96c04f81a10f8e) (w 0x27ec305819080af 0x3ec5ff879684b7 0xa15ec0f50206 0x15e04f81a100ae)) (q (w 0x2f7a04fc2bd0f8d 0x640d780eb0256 0x5dc4f5827d03a6 0x1eec14087d5142a) (w 0x96200cc01316aa 0x10b428242bd8f96 0x1c8c60687c30f8a 0x19bc07a80fb075e))) (q (q (w 0x1ef414282830db2 0x1efc3db87c9057a 0x4c5aa87bb0faa 0xaf602b87b90f8e) (w 0x9c48b84730f89 0x10b421c846f0d4a 0x251c0ee87d3086a 0x8c1418133126a)) (q (w 0x31742ec87bd0f9e 0xae43b9803901c2 0xe7415e81b10376 0x1eec5aa85ed0f8e) (w 0x1f543df87b70f92 0x3863dc80570026 0x2eec0d8866f1121 0x27c1ce80290276))))) (q (q (q (q (w 0x4c3ea81a10f8e 0x285204fc0e10f72 0x15c3dc809f04b2 0x9643dc40578f96) (w 0x2d8c3e0409f8f7a 0x316450b40e180ae 0xebc49689931292 0x1f3402886290bda)) (q (w 0xabc2b580130faa 0x1f041c782e50f8e 0x1e458d413380ae 0x30c44e280fb0822) (w 0x1f0c2168925126a 0xe441728133153e 0x4c3ea838b071e 0x1f1c02b87c1055e))) (q (q (w 0x17642bd40e181c2 0xb945ac8a208267 0x25240998391071a 0x13ec337892d0e46) (w 0x4ce00987d50f9a 0x10b4208807916e5 0x271401080130faa 0x1f0c1c682e5124a)) (q (w 0x7409983910ece 0x1f0407082af0046 0x2242099c7c700ae 0x4cc2ec87c716fe) (w 0xabc00987d50cde 0x38400e80230042 0x297c50a405780ae 0xfc5a740e18502)))) (q (q (q (w 0x11a401fc023003a 0xa423786a70182 0x185c00987d50f8e 0xa2099c0570fa2) (w 0x4c3ea87c7007e 0x1fd432487bc807f 0x1f0c21685d700f2 0x1f1c060803f1532)) (q (w 0xfe09980130faa 0x17a447585db0939 0x4c3ea87c70fae 0x15c3e8861701c2) (w 0xfe01f87c50266 0x27e3e582ab013d 0x27ac13c82090551 0xc30b813b0b02))) (q (q (w 0x1f443e380290f96 0x27c00987d500ae 0x27c62d89728267 0x4c3ea87c70052) (w 0x252c02b87d10c2e 0x1f4c3eb80130faa 0x4cc50a809f007e 0x68602b87d10c2e)) (q (w 0x18d4013873504d1 0x1d842168af50472 0x25cc2ff849b120a 0x28540d08165003e) (w 0x1f4c2dd81330f7a 0x1f1c00987d5007e 0x15c3e886170fae 0x745a7403f813e)))))) (q (q (q (q (q (w 0x1f54014803f0046 0xfe04f87c70026 0xfc04f80190005 0x17a402b87d10c2e) (w 0x27c009803f0bda 0x3ec62280028027 0x1f4404f801301ea 0x10b44d8401380ae)) (q (w 0x5dc2e6401989f6 0x2da201fc9c91416 0x161c0d14057814e 0x27e18186ab12be) (w 0xde2099c36105c5 0x1e520d0c6e913fe 0x261409941a38376 0xfec1e781338606))) (q (q (w 0x9e635785ee8413 0x203a15cc7ab113d 0xaf63dc879907de 0x1d541b9c6e3101d) (w 0x116440589a90a1e 0x287c19a847d0d0e 0xeb62f888090f72 0x2c4c1d7c6191081)) (q (w 0x1a5c3aa82c5181e 0x177c5fa8717146e 0x5dc41f87bd184a 0x3840d88a0d02ca) (w 0x11540438bbb0086 0x132425c82af0556 0x1212070c5f10276 0x4a454488410da2)))) (q (q (q (w 0x2dec0f4883f142a 0x38430289cf156e 0xabc15584550992 0x170c09d84d50be2) (w 0x1c4a070cad30276 0x184c0b2821515ba 0x7b452f80bf1576 0x130c40482af066a)) (q (w 0x1ee44b6880d08fa 0x2b4c2f884b901c2 0x7b40b18c5481c3 0x2a921f7c96d101a) (w 0x4ec24dc2af06ea 0x143e1398c228a0b 0xfbc29ac13b154a 0xdd422a8ad301c2))) (q (q (w 0xdd429a40e1855e 0x2ec415e4535855e 0x2024343880b0c32 0x1ee423e87fd0782) (w 0x1d8c15ec5f1143e 0x25b404d849b0452 0x160615780e10a6a 0x2a040be893b180d)) (q (w 0x160e40281390ec6 0x78416c80770145 0xaf42b284f1010e 0x160424d8583075a) (w 0xabc1ba87fd0782 0x1de070853512da 0x1ee423e84531001 0xaf64b6899701ea))))) (q (q (q (q (w 0x1ddc15e85831011 0x8d45e08031006e 0x25b403b8273011a 0x18ec21240778a6a) (w 0x23411a8ad50846 0x1b7c43f42bd84e6 0x166c54087371462 0xeb61198c2103a6)) (q (w 0x108e4b682290ec5 0x203c2a28175184d 0x116458c8601065e 0x28e436f87450eaa) (w 0x8dc0e9859b0e6e 0x8e404d87990846 0x287c26a84b9075a 0xf0426487b908fa))) (q (q (w 0x1dc4b682bd0ffa 0x38422a85f10b1a 0x4402f84a282eb 0x21c3cc876303a6) (w 0xaf43fe817500f2 0x132425c845512da 0x17e070858d00ee 0x5d62c685c30991)) (q (w 0x38403b805f0276 0x14d202fc2ad00de 0x170c13080778992 0x1dea070c13b016a) (w 0xe5401988411222 0x191c178837906fe 0x1b7c25280af0c86 0xeec1e187150d82)))) (q (q (q (w 0x28340b28aff17ea 0xcd428284b90086 0x1f7409d82af107e 0x9c155882f1072) (w 0x4ec07085c30a1e 0x1f43214033818e 0xf041af86f100f6 0x267c08184b280f7)) (q (w 0x2fd438a88010afa 0xfbc0b181650972 0x11542c680dd1576 0x2d41ef8799055e) (w 0x2e2057c80912da 0x234610811d02e6 0x15f403d40b984e6 0x203407a807b9002))) (q (q (w 0x31c15587f501da 0xf7c3cc87d90ff2 0x9863fe896d016a 0x1f643fc82ab00f5) (w 0x2ba03dc7fd0f32 0x3fc03d880d1682 0x1e6405c818b0eee 0x20144b680b507be)) (q (w 0x2b4c02f80c70066 0x200407088368067 0x17c569803308ea 0x2fcc13140338556) (w 0xf7c4fa818b01ea 0x35401382af13c6 0x258405982ab106e 0x17e01982ab107a))))))) (q (q (q (q (q (q (w 0x170c5d8802f1445 0x1e40e9822f0022 0x2aec1ef89f504fe 0x1ee35480b502ee) (w 0x2b4a035c06b04fd 0xcc22a805f00f6 0xc1c52e800680bf 0x2a743a58148800f)) (q (w 0x1aec35e87090e1e 0x10c4219837f0d42 0x12ec07983bf0062 0xf04003847908f6) (w 0x1ee157833505de 0x69a057c2ef16ed 0x2fc4e4827f045e 0x17c2f8804302ee))) (q (q (w 0x2e6156806f13ee 0x2c4c2d585af0c5d 0x7a41dc8ba5108a 0x4a40038b6f1666) (w 0x9c3a786ed05de 0x1e4046808701c6 0x20ec4b082af08aa 0x7a423140e18556)) (q (w 0x71c3b4883681c7 0xabc1ba89f514ee 0x20f407085210556 0x285422a82ab184a) (w 0x3d402f85f10172 0x148426282af066a 0x290c41b40e18066 0x2a4c0d3c75f133e)))) (q (q (q (w 0x309415780e11082 0x2e450a84550556 0x38607a805f0be2 0x3d415581a7055d) (w 0x13fc10189d8834f 0x27a404882c509f6 0xabc3bd810f0376 0xaac41c87dd055a)) (q (w 0x29d422c426381ea 0xddc19784fd09fe 0x31740bd81b10a7e 0x85c34e8a5703ee) (w 0x26a45158263007a 0x1bd437486ef0d2e 0x15142a988371486 0xabc0d386010bfe))) (q (q (w 0x1f744b08033107a 0x285422a8c25105e 0x20fc07a805f0be2 0x38615580b901c2) (w 0x18640d3c0291089 0x258401988370556 0xaac05c80e11082 0x21043b78a0081c3)) (q (w 0x271c20880790c32 0x30942ef84b30dd2 0x9c177845500be 0x2fcc1578033107a) (w 0x25840708b830556 0x1afc59242638172 0x140442081b10b16 0x26cc48182c509f2))))) (q (q (q (q (w 0x1f413188451626 0x1b45da841107c6 0x1a5c32689ff138e 0x7f437a86e90a8a) (w 0x1f745f984b3054a 0x115461287bd1072 0x2e0c01382ef142a 0x20f44b085f101c2)) (q (w 0x17c2ef82af0066 0x20dc15580b90f3a 0x258202fc2ab0172 0x2e4070805f18ce) (w 0x25b432f85c880bf 0x2a5c3fe406d80be 0xabc1ba83b90782 0xba4018837c80fb))) (q (q (w 0x29c05486bf01e6 0x16dc03e845b08b2 0x26a44ea82f30bfe 0x12d437486eb13fe) (w 0x42c4008777073e 0x2534406806d01ea 0x201c2e482af010e 0x1f64401896d0066)) (q (w 0x1ee423e85f1143e 0x2a04404406d80be 0x4743fe82a90dfe 0x79c095813f0202) (w 0x1f4119823503a6 0x1724157837508aa 0x1f62c6896d100e 0x1804054c5450a81)))) (q (q (q (w 0x1b2c40489d502fa 0x1c209832f066a 0x1cc3fe82ef0782 0x25b440382af00f2) (w 0x1ee423e85f1143e 0xcc2c684c700be 0x6c6248a8080e7 0x1c03d832f1012)) (q (w 0x9cc3fe82ef0782 0x1cc079807d156a 0x1724157858d098e 0x200c4b68033100e) (w 0x1e6423e85f10ff2 0x1e02f87b900da 0xfbc55d817d0989 0x1b64b685c9101a))) (q (q (w 0x17c0198455000e 0x1e02f896d017e 0xabc1ba831f0ff9 0x1ce036858d0b92) (w 0x1ee02f84751001 0x1d8c140801106e5 0xcd44ea88090e0e 0x1e420980af0d96)) (q (w 0xabc40382ef0b92 0x2d403680730782 0xcc02f896d000e 0x1ec130807b08aa) (w 0x1c05a80730806 0xcc02f85c912da 0x1d04585400788aa 0x24dc0ee85910067)))))) (q (q (q (q (q (w 0x29e42a3828b0a5a 0x26bc0758635064a 0xca02fc2ab0512 0x15da019c2ab03ba) (w 0x24dc02f85910ef2 0x29e4515828b0a5a 0xfac0758635064a 0xd5c1558289135e)) (q (w 0x23da03dc54713e6 0x8f41ab807b062a 0x28ac28e87010aee 0xfac0758697064a) (w 0x27cc1558289135e 0x32c013407b8a8e 0x163c1bc840b10e2 0x16345bc86c10a52))) (q (q (w 0xdf4002841080fb 0x1a419b83c70c4e 0x1f42cd8af308ae 0xc4418b84fd1192) (w 0x22ec42d87f10d4a 0x29e448e8b790d82 0x15ac4938a4b064a 0xaac14489af07d6)) (q (w 0x1ad4422854713e6 0x12ec0c0407d8d8e 0x15cc03e82cf0cca 0x7744f9832514f2) (w 0x46c42285470066 0x22ec0dc87f1036a 0xe544ee887080fb 0x1574264807d0142)))) (q (q (q (w 0xc0b2858d03b6 0x6c402f81dd0066 0x22ec42d87f100f6 0x26bc1f580eb0c6a) (w 0x151c4f982ab0512 0x15a02fc84511a2 0x18f4111832900f2 0x1a5c02f823b03aa)) (q (w 0xa2415580eb0cfa 0x10c0d5405f908a 0x1f640781650362 0x79415580f512b1) (w 0x29c3c98c4d0362 0x2be407884504ca 0xaac4ac8105114d 0x211413280af00fa))) (q (q (w 0x92c21988f080fb 0x9fc0bb880c815f 0x203205cc2ab1086 0x38615588431392) (w 0x231c46d80af0f61 0x283403c80870022 0x1aa4441804301e6 0xab440682711052)) (q (w 0x2e4155884301c2 0x2fc05c40e1958e 0x6aa05cc2ab1086 0x10c0e289c904e2) (w 0xaac42188b903ce 0x38446a8ac70172 0x1a9205cc80d16d6 0x23ac49a84710732))))) (q (q (q (q (w 0x24744cf8a4d086e 0x17a4325809481c3 0x121c48e89b5175e 0x185421c88da8303) (w 0xc5c2ee8ab883cf 0x185446d414f829e 0xeac05c893512de 0x62c5408a1a84c3)) (q (w 0x98445242638502 0x2a0c46a82630f22 0x1fbc15a893884c7 0x41c5ee4265916e) (w 0x2032145c80d04e3 0x17a2152c8b904b2 0x2a0c16b42a9847e 0xaf6152884311ba))) (q (q (w 0x6c4120816b1051 0x203405c82d70bd2 0xb3e42188dd0512 0xa0c311814d0ad1) (w 0x17a448581890512 0x22dc3f789250db2 0x2eba178c73b0172 0x2f9c2bd4307873a)) (q (w 0xe74204837c8623 0x81c4e7431f93da 0x6f607e81bc840f 0x2b42192c023071d) (w 0x2a0c05c894708ee 0x11d413088dc866f 0x1e4454180b9128e 0x313c2724261866e)))) (q (q (q (w 0x2e8219bc80d0a46 0x2cf419b88e905ca 0x249454e88c717ce 0x24b44d2866f0e46) (w 0x1ec42168883084e 0x2e449a88db087a 0xbc403143379506 0x2422286990ca2)) (q (w 0x24b44d288b70fde 0x224449a8439085a 0x90405c866f1506 0xcbc53b84688013) (w 0x137455688290012 0x251c237880d066e 0x225446784c90ad6 0x2e430a88db04c2))) (q (q (w 0x91c14840099506 0x152435080d10236 0x2f9c2ba81b50372 0x2443780cb0622) (w 0x236c21684391106 0x22dc42c87ef0c2a 0xf9433787230d1a 0x2a0c05c8935128e)) (q (w 0x233c26482610ad6 0x80c2f440098be2 0x18e0ee832b135e 0x251c49a83170ace) (w 0x2a6c050814d10b2 0x2446e866f0e46 0x22dc05c8a83119e 0x1b943e940098fde)))))))) (q (q (q (q (q (q (q (w 0x251c23788dd175e 0x22540048a830172 0x28fc56140d184c2 0x155c46382630bd2) (w 0x22dc42c861511b6 0x19bc391868d1506 0x17c4290856b0172 0xf9400480d103ce)) (q (w 0x2a0c05c8935128e 0x2e5c31e88428013 0x346541880d0172 0x2fe20a6c16b0051) (w 0x2451941e78012 0x91e14587b08013 0x1f4c00488db087a 0x24d40f388dd175e))) (q (q (w 0xa2004ca830172 0x20a411c808b0c0a 0x6c440686d91326 0x1ec421688830012) (w 0x2a0c05c8935087a 0x15e451941e791b6 0x256430a88dd0bf2 0x251c00481b103ce)) (q (w 0x2e433787231506 0x79e30a82bc8013 0x79c46d824b048d 0x264c4ac82a51436) (w 0x20320f3ca830172 0x236c0f381b1029a 0x91e18a89e4829b 0x15cc026857304c9)))) (q (q (q (w 0x90415f861711aa 0x242c541814d1052 0x2e4337868d124a 0x236c2f881e70012) (w 0x21bc5f08790809b 0xe44406839d0756 0x13630a804c829b 0x23aa01cc0391019)) (q (w 0x46c1b186a1086a 0x19540d983a9074a 0x986337868d03c6 0x29b2131c13b0051) (w 0x8943e9884300f2 0x20a41208ae90c7a 0xe40d6812b04c6 0x20340d889250cf2))) (q (q (w 0x9843c8866f0d1a 0x13446e861911b6 0x2e4541800903ce 0xe63f78859116e) (w 0x8ec42182cf0065 0x4ec06889d11052 0x139c29788c7119e 0xcbc0958ad502ca)) (q (w 0x1041c581ad0356 0x534437879105ca 0xe741d585710ae6 0x13446e803911aa) (w 0x22dc3f781e70362 0x249454e8a83101a 0x24b453c866f0d1a 0x2600483910172))))) (q (q (q (q (w 0xe65598ad50a85 0x2a92004c0091149 0x7a40e2404d8092 0x9f205ccc1d02d6) (w 0xcbc0b2846907e6 0x3462a38af30a5a 0x26ba0a6c28f1295 0x143459341e78b62)) (q (w 0x26ec61a826884c3 0x9960ed867d0c6a 0x302a0d0c1a10961 0xa2e3cc80f517ba) (w 0x256c17182fd1621 0x9bc4a7837a8523 0x45413442a583b6 0xaf606089e2822b))) (q (q (w 0x164a167c03d01e5 0x19bc19480c90eaa 0xbc600388468193 0x198a17ecbe91199) (w 0x8ec0c143118b62 0x220a5c14b03b6 0xf4c004418393f6 0x7ce2c681f2862b)) (q (w 0x220f4c1e90011 0x169c00441eb83d6 0xd7e2d48008866f 0x10021b9c4c30011) (w 0x163426443778b1a 0xe562cf800886fb 0x221d6c5a30011 0xf3c00443bb8b3a)))) (q (q (q (w 0xf1e1e880088787 0x221e7c58d07b5 0x171c00441ed83da 0xf4e54c800887a3) (w 0x221edc58d098d 0x37400443ef9716 0xfce5a0800881bb 0x22200cab70011)) (q (w 0x247c00444138d06 0x10963a180088847 0x22218c58d14c1 0x163410544378916) (w 0x11164b180088417 0x2592229c58d1745 0x169400444578b1a 0x11e62c68c0288b7))) (q (q (w 0x2223dcb230011 0x2384004448b951e 0x129652880088947 0x22258cc2b0011) (w 0xc8400444c3959a 0xc7618e80088643 0x221fbc3f70011 0xbec00444c79666)) (q (w 0x118e231800885f7 0x220c8c1910011 0x93c004445188a2 0x13262c68718849f) (w 0x32a272c55b0011 0x16344d340cb8b1a 0x3362c680cc89e3 0x16ca27eca250011)))))) (q (q (q (q (q (w 0x163458645018b1a 0x4062c681008a0b 0xc02191c58d0645 0x16341b843018b1a) (w 0x110e2c6844286e3 0x1612287ca5f0011 0x2aec00445238b1a 0x14be2c6872c8a53)) (q (w 0x22106c58d0419 0x2f1400445359582 0x150e34580088a83 0x221e4c58d0791) (w 0x1fd400445498c0e 0x156e2c686b88aa7 0x13da242c4850011 0x279c00444f78b1a))) (q (q (w 0x7c62c681f08acb 0x221ebc58d07ad 0x16340fa41f983f2 0x15d64a6800883eb) (w 0x2212dc25b0011 0xfe400440e381c6 0x1de2c6807687f3 0x222c0c58d10f1)) (q (w 0x824004427984f2 0xe62c680388413 0x2205cc0b90011 0x239c42040098afe) (w 0x1136480844c8aff 0x255a2c1c0f51325 0x179c24245858092 0x28144d68837018e)))) (q (q (q (w 0x2224003892713aa 0x22a2242c7c71152 0x13c62788889000e 0x22a22c6cc3312fd) (w 0x109c2f7458f928e 0xc540e5803e8b23 0x72e05f80d508ae 0x2b3c602825b0615)) (q (w 0x115c0218ad7121a 0xd3212dc1770d3e 0x135416f81d1013e 0x9644bb890d14fa) (w 0x62c06a825b0396 0x9f40698025053a 0x5dc02180bf13c6 0x9f413f80431342))) (q (q (w 0x30ba04fc0bf02ee 0xab436a89fd1652 0x4c53e803f117a 0x69414f861500de) (w 0x1a7c0e58281013e 0x354021817704fa 0x27e4fb8089017e 0x11f4147846504d9)) (q (w 0x6fc09440d38156 0x10c48741cb8386 0x96e05989f484b3 0x3d45ee80891861) (w 0x26ea147c0f518ca 0x8c4ee434d97b2 0x892232c049153e 0x29dc4fa807917b2))))) (q (q (q (q (w 0x4ac15689930362 0x2241a685de88fb 0x11f407a80f117ba 0x4ac1568043013e) (w 0x7c2c189e2869b 0xd345dd81af0362 0x264a1a6c2ad0086 0x185432c447d8cb2)) (q (w 0x27d404480d50b07 0x1ed414489588b27 0x278c07a89610b26 0x27c11f879d01aa) (w 0x7c1a689f50112 0x4ac5dd81af0362 0x10c0ed8bd9044e 0x22403c823f0f3a))) (q (q (w 0x164e04f808d12c2 0xd322cec1db1211 0x12ec049434d8b26 0x10b444b4093925a) (w 0x1c3ff45939112 0x20d22cfc8110006 0x1f52178c2ab05e2 0x12fa2d1c8a70a4a)) (q (w 0x40c14544bf874e 0x23aa2d3cc3b0b4b 0x1b222d4c83715e2 0x27b441845ab873a) (w 0x12ba2d9c841106e 0xa9a0e1c1370386 0x5942ec42a78332 0x12be14482d703b2)))) (q (q (q (w 0x172203ec07d04d1 0x304c3ea45b78432 0x1ef407e88368b77 0x211441985a88b8f) (w 0x168e2d188968b9b 0x149a2eec16f13b9 0x18b439e870b0436 0x86e11d823d0ca6)) (q (w 0x2222293c9d71709 0x2d1411045df911e 0x10c29b45e78446 0x1f3209ec11f027a) (w 0x2ed229bc89f01fa 0x271c1ce83cb07c6 0xef41f586628bf3 0xca410285c0877b))) (q (q (w 0x2b60ef80ad0b32 0x8820efcbbf0251 0x9bc15b816512d2 0x26b449286790aba) (w 0x992102c1db124e 0x19bc075868d05ee 0x115a132c2890556 0x25741be42f7817e)) (q (w 0x12f614284bc88af 0x218a2cccbfb0a49 0x305c3c245c19772 0x182e1e08a028c0f) (w 0x2d9c12a82510251 0x2ec06187fe8c4f 0xc403c89c701e6 0x7ec50086890dd2))))))) (q (q (q (q (q (q (w 0x2ee0168103073a 0x13d421982e51002 0x95409c8161101e 0x172430b880b0ffa) (w 0xecc001809b0f32 0x157a317c5c9100a 0x40c05d81fb05ca 0x20041258433005a)) (q (w 0x4e4118880f005b 0x308404387990766 0x1ff430b880b0c5e 0x2ab205dc5c9100a) (w 0x185c09d861502ea 0x13602684de82eb 0x2ee05d817505ed 0x28320bac241057d))) (q (q (w 0xbde17b804902ee 0x1d4a1bdc3c106f5 0x25dc0d8895901ea 0x207226fcad30502) (w 0x19e43748227028a 0x42c0e989250cde 0x9dc03c80f5020e 0x27dc05f89e3011e)) (q (w 0x2b4c013812b02ee 0x10c17b84df143a 0x42c4c142778176 0x25dc05f89e3011e) (w 0x137e1be80671372 0x2b5c09480bf0d3d 0x9dc5b384df02f2 0x238a13bc04305ee)))) (q (q (q (w 0x10c13b813b08ae 0xb43cc427785ee 0x2b94043880b101e 0x301c07981391686) (w 0x14bc53985050ab6 0x30c3fe880506fa 0x148c05d82770b3e 0xb605d82770b3e)) (q (w 0x2f0a049c5470125 0x1ea42d288b5085e 0x30f41578c630c2e 0xf0444e84d71312) (w 0x19cc26a84db08f6 0x494155883b0d52 0x1c4608121024e 0x275406840bb911a))) (q (q (w 0x1bac4f088b5146e 0x12cc30a86190dd2 0x1ea445e8103085e 0x10c4631802908de) (w 0xb8444e80bb0186 0x22c425d86a90ce6 0x136c23d84d90a16 0x262461e82ab1076)) (q (w 0x48409284d509ae 0x4845a58b1d024e 0x17a405dc125024e 0x9de05d800281a3) (w 0x1ea2170c0bb17b1 0x88c03c807f1476 0x2fac1ac87cb05c2 0x227405d86190d62))))) (q (q (q (q (w 0x116c339856503a6 0x20840908127024a 0xb8626a84db08f6 0x1ccc2cb81d31601) (w 0x30f445884bb124a 0x11e413b89890a16 0x136426b84d50c32 0x4844f082e10176)) (q (w 0x2faa17bc127024a 0x49c09088fb013e 0x22f417080bb024a 0x48409386b113c2) (w 0x2ec001812505ee 0x4144c942e18c32 0x2ec0d881c70f12 0x4144a342f7913a))) (q (q (w 0xe4444e80bb0f12 0xc45ae85a68863 0xed44338b8714d2 0xbdc2c583910862) (w 0x223423a80bb09ae 0x4844f0889d05c2 0x142c4588127024a 0x1ac2170c4d909aa)) (q (w 0x48410c82e10c32 0x22f2170c125024e 0x262444e86190052 0x135c26a82e11042) (w 0x7ba170c0bb0006 0x227409385650052 0x186445e84dd05c2 0x10c6014882085ef)))) (q (q (q (w 0x252c23784dd054a 0xa2405d849d111a 0x76c21842a5913a 0x14f445884bb0b2e) (w 0x249439982a502ca 0x136426a82f708f2 0xb8441d889d0176 0x49c092812113c2)) (q (w 0xa9630c88bd09ba 0x7be09381ef0ac9 0x262441086b104ca 0x186415288ad04ee) (w 0xb8441d84d709aa 0x49c092812113c2 0x14444e42658c2e 0x135426b898904ca))) (q (q (w 0x9dc30a81ef054b 0x6411c85f485c3 0x30f430a88bd04c6 0x48426a81271312) (w 0x227405d84d7024a 0xb861708265116a 0xbde120842d0565 0x1f2c53f80b703c9)) (q (w 0x48407a80fd020a 0x10c644e8125024e 0x11bc36c84bf128d 0x10d414082830c1e) (w 0x132c26d82b301a2 0x2ec42887e709b2 0x22f413288b5113a 0x86409081270d62)))))) (q (q (q (q (q (w 0x123453f40d1824a 0x49c09081050b4e 0x34222bc89d024a 0x185415240d18c2a) (w 0x21ec22b80d11042 0x185445e40d19076 0x22d444e80bb05ee 0x1a6c53f42a584ca)) (q (w 0x3d407e81050f96 0x4841708821054a 0x34444e8125024e 0x169a068c0bb0006) (w 0x317c05387cb147a 0x132c23a80c9039e 0x227405d88510fce 0x20ec06889e10512))) (q (q (w 0x22d40938121024a 0x40c40f42a584ca 0x2082170c89d01ea 0x7cc11987a9047e) (w 0x119c2f784170892 0x317c31e846f0472 0x2ec26b84db05c2 0x49409089e1113a)) (q (w 0x20ec28c868d024e 0x994068861b116a 0x8e4073823283e7 0x1ea40818b65095e) (w 0xca441081d30832 0x186c0f980a70f02 0x2784144889d0176 0x494093812101a2)))) (q (q (q (w 0x99441d85190d1a 0x159a073c2a5111a 0x132c2a380631656 0x227405d88510fce) (w 0x7ce13288b50372 0x28240cb821310cd 0x11d444681f31162 0xb7c26a8c5f1766)) (q (w 0x2474360883b113a 0x3444f08265116a 0x2ec09381250242 0x11d412680c883e7) (w 0x2ec01e8bc9111a 0x3d406889e10512 0x3f43e581030f52 0x19cc0f9810514fe))) (q (q (w 0x1464346872301ce 0x48444e8c3d1076 0x2ec0018127024a 0x39e07c89368193) (w 0x3444f0883b04ca 0x135409381250242 0x9dc4c4882103b6 0x32441d84d709aa)) (q (w 0x8e42c884b681f3 0x1ec1108431097e 0x13cc410812b03b6 0x132c26d84d51312) (w 0x32442887e709ae 0x79c45e891d133e 0x19f44d785b908fe 0x2ac423a888d01d6))))) (q (q (q (q (w 0x20ec14480f91162 0x227413288b50176 0x49409080d113c2 0x32605d8003024e) (w 0x7cc07a8043163d 0x19cc0018989187a 0x22343e5845b03de 0x11d4243868d0e46)) (q (w 0x136c26a8ab10cde 0x22d444e80bb09ae 0x3444f0828904ca 0x20ec09281270242) (w 0x74c07340f98192 0x32407c88b10aca 0x3444f0826509aa 0x20ec09281270242))) (q (q (w 0x182068c09f0193 0x34400140619312 0x18400140d18176 0x22f407e82f71042) (w 0x183c15086150f96 0x136426b84db09aa 0x99445a889d0176 0x49406886730192)) (q (w 0x24d2030c121024e 0x80c25f81dd0de6 0x1f9c26585e912b2 0x19cc45a80bb10a2) (w 0x2784241847f01a2 0x227409381250242 0x10c4237806104ca 0x135428588b1135e)))) (q (q (q (w 0x99445a80bb09b2 0x278423a888d0192 0x494090846f00c2 0x2ec001889d024e) (w 0x152c0118ada81cf 0x79e1d58b9881f3 0x2234073828101f1 0x11bc03089e108ea)) (q (w 0x49c09280c9113a 0x12fc60040618242 0x2fac21482010bde 0x251c3468755084e) (w 0x132c26d866f11d6 0x2ec42887e709ae 0x19cc13288b5113a 0x484093812501a2))) (q (q (w 0x49c5c940c980c2 0x23ac06881250242 0x227405d80c91182 0x62c53f406180c2) (w 0x18407e81050f96 0x227409281270242 0x150c22183ce80c3 0x24bc20740bb86ea)) (q (w 0x3461c885788193 0x137427b8ae30411 0xdd415788e481cf 0x311c46f40f985ca) (w 0x1e1438e84b48243 0xabc6258002824b 0xc940d7412786ea 0x7ce046802683df))))))))) (q (q (q (q (q (q (q (q (w 0x6b42ee813b166d 0xf52100c04913ba 0x2842101c06117de 0x80c16c82dd076e) (w 0x2ec28a80ef0402 0x84e0468049019e 0x88625b89d30819 0xdd415782130005)) (q (w 0x1743038bfc8427 0x9361dc8391076a 0x12cc51785eb0e39 0x2eac20689c70dd2) (w 0xb9430b80f50c32 0x2d6c550838d01de 0x21c1dc8079049a 0x936022821303e6))) (q (q (w 0x131401783cf098d 0x14541c783fd068e 0x88430c8bb084cb 0xe442c3826505ca) (w 0x4a410182d91422 0x1d3c28a86ed0402 0xabc0828003019e 0x21c1dc807906ea)) (q (w 0x2ec022821303e6 0x80e030824d011a 0xc0d880cf0401 0x92c36986970586) (w 0x18645d588a7081a 0x7cc1dc8079055e 0x21c3d383750426 0x80604682030176)))) (q (q (q (w 0xf5416c8a111001 0x80c0468381068e 0x8041da805c849b 0x21c172824d0716) (w 0xdd410189b70426 0x92c33a86d28403 0x18645d588a7081e 0x50407a86171152)) (q (w 0x1e9c05d88370402 0x2340f982130406 0x2ee1dc8079010e 0xdd415785031595) (w 0x20743d3823f0046 0x2ec04741f38176 0x11dc06f8af48403 0x12dc25a8281160a))) (q (q (w 0x80e34686e9057e 0x80c4de8b590449 0xf3401080170046 0x61c1c183f507e2) (w 0x1841ba82af0722 0x1e41ba82af166a 0x7cc30c82010836 0x11d43a886a2830f)) (q (w 0x1b7c4cf8459096e 0x80434a8aca8403 0x8c1c6881b0722 0xabc20d8045068e) (w 0xcbc05d83b906ea 0x7cc05d8187011e 0x61c30c8658830f 0xabc5be41878176))))) (q (q (q (q (w 0x80602280bb06ea 0xc9c23283b713c5 0x12d2101c6ab06d6 0x293c23782250cee) (w 0x1d453d8a5301be 0x744087806f04ba 0x119453e89e300b2 0xe440228375055e)) (q (w 0x82414880030786 0x80c1be83bb0786 0x13743b380e70256 0x1e41ba82af0402) (w 0x18402284170176 0x841a080170046 0x23c0c381f30692 0x168c42240e78176))) (q (q (w 0x1c0c2c489dc830f 0xabc47282e50006 0x3bc08583b906ea 0x1141ea802700f2) (w 0x39c04480230042 0x9a073cb75068e 0x39c172841b11ca 0xee403c8375055e)) (q (w 0x23c20d814081cf 0x2ee07380f50176 0x1e407c80f50281 0x2ec04480270772) (w 0x16c409040bb81ce 0xb8a073c5e10bca 0x18424840f980c2 0x4a603081288243)))) (q (q (q (w 0x124a0a0c061171d 0x1841c341f380c2 0x80e0308c208403 0x722104c06107ed) (w 0x1844e141c980c2 0x93603083b28427 0xc220c9c0610325 0x184308425d80c2)) (q (w 0x9de030851284cb 0xcf20e2c0610389 0x1841fc429180c2 0xfe030803e8543) (w 0x161205cc0610171 0x1840e542a580c2 0x18603081de8397 0x173a0efc32f154d))) (q (q (w 0x2ac42f4895907d6 0xb3435b42d9935e 0x2ec39542df8596 0x2e241bf42e187f6) (w 0x24744bc86c102ca 0xb8e16682c9058e 0xb8a184c61910b5 0x1b6418442e3855a)) (q (w 0x1b041bf8379009e 0xab416482c7123a 0xb8c0d881c70efa 0x13e10c88490b92) (w 0x16dc0e2817712a5 0x7142ee42e383d6 0xc9e170884a838b 0xb8c09481c50b91)))))) (q (q (q (q (q (w 0x716027821903d6 0x213a0f5c14105c1 0x127c13f42e395be 0x7142db8177009e) (w 0x109c2168326838b 0xb7c51c87450bc6 0x213c42e82410b62 0x13c30c861710b6)) (q (w 0x10b418441c5838a 0x1efc427884d0b8a 0x1e7c07a81070182 0x1e403f89f901e2) (w 0x1d94024882f0596 0x2132193c04f038a 0xb24053845f0182 0x1b9c3df433d8596))) (q (q (w 0x186442d81070482 0x1d944ca80f5105e 0xcf44fc808f009e 0x1b4c3658697140a) (w 0x1d9410c83270c9e 0xc9e201804f038a 0x27043cf812b1345 0x161c03c808900ba)) (q (w 0xa9448981b1038e 0xc9c425830308ca 0x13e02781c50eca 0x7165cb863d105d) (w 0x29c20e3c28902e9 0xcda152c2cb059a 0x13e42d785350956 0x19f43a287a30bc6)))) (q (q (q (w 0x10b420586d3138e 0x186442d884f0482 0x21541b982cb058e 0x1fe2193c84b009e) (w 0x9b219ec327013e 0x18d40b281c700ae 0x1b840c180890d2e 0x54c22c85450f3e)) (q (w 0x217414484750c6e 0x186430b885b109e 0x213415582cb0592 0x13c42a8373088a) (w 0xc9c19e882f0432 0x1fe414781c480af 0x1d142f1842d1096 0x16c439c8a390d2e))) (q (q (w 0x213c42e824105be 0x186430b82ad10b6 0x13e027885500ae 0x15e16582cd0621) (w 0x2242618adf1099 0x185c42e82cb0592 0x213c21e879f084e 0x2b620a9c61910b6)) (q (w 0x1df20c1c2cb0592 0x162c0d081c9073e 0x14e429988490d3e 0xf4c1a2831d07de) (w 0x11bc0f9848f0642 0xb241638b91017a 0x28f43cf40bd862a 0xa242f48103016e))))) (q (q (q (q (w 0x2b7c42680bd105e 0xd643df82cb0592 0x213c30c815310ba 0x109457340bd8c2e) (w 0x2b7c426831507de 0xb2c16480bd098a 0x185c42e884f0c32 0x212c2168966817b)) (q (w 0x21741208057017a 0x185c156885b109e 0x13c16582c70c32 0xb241ae845e809f) (w 0x2e5415240578596 0x102c216884e817b 0x54e42582cb058e 0x68616582c71115))) (q (q (w 0x5944bc825910a9 0xb341648049121a 0xdd415787f90432 0x1b7c03c8056838b) (w 0xb2c163891d11ca 0x2f20e3c375055e 0x23a442740bd8556 0xb1c49689a50393)) (q (w 0xaac0e288490592 0x7ce417804f10ae 0xc42b6895d0a55 0x13a41bf83790256) (w 0x2a744d28a7909c6 0xb241638925125a 0x215c42987f9059a 0x7cc0e28849009e)))) (q (q (q (w 0xe7407e8a54838b 0x125442787bf11d2 0x7ce16482c708de 0x21720e2c2ad0389) (w 0x3f43f1428f8c2a 0x185442d8241109e 0x1a5c0b286fd0f7e 0xb2415680eb12f2)) (q (w 0x802152c7f9059a 0x23a442482e10606 0x215c16482c7109e 0x54c18a81c5009e) (w 0x80630a885a82a7 0x24743608b7902a6 0x2154152882f0556 0xa96156891c82a7))) (q (q (w 0x29c22f80c51099 0x31616582c90e7e 0x195c0f88b490251 0x59453c8af310ba) (w 0x31442a8979125a 0x215c10c82cd0592 0xa9436f82ad009e 0x2e542cd40c58ff2)) (q (w 0x31416fc1d303e3 0x31615682cb059a 0x2f606280bd105d 0x2f4062c1c91091) (w 0x13c42b82c9058e 0x1fe205ec2a50d82 0x71405e8373162e 0x215c16482c7018a))))))) (q (q (q (q (q (q (w 0x31615286c1009e 0x99c02b824117d9 0x21243df81a5105e 0x216c42788e908ee) (w 0x213422f84590c2a 0x29e4579885d02a6 0x31442a8979125a 0xa9436086df017a)) (q (w 0xb2c16682c9058e 0xab43fc804f10ae 0x216c03c8a5a809f 0x10bc21689bf0f3e) (w 0xe7435e89cb138a 0xb2c16482c711d2 0x2f6425804f102a 0x13c40a81ed0a86))) (q (q (w 0x143447440c5909e 0x20bc15582c9058e 0x4a4272885482a7 0x8d41a38af30272) (w 0x296c12b885d03d2 0x10bc42d879f0c2a 0x271403c840b0342 0x24b449288e514f2)) (q (w 0xb2c16682c9058e 0x6960278815109e 0x10bc11a82570f3d 0x13a4205885b0256) (w 0x25244e280790e4a 0x214c496892511ca 0xaac0a98849034a 0xb3416380c5105e)))) (q (q (q (w 0x213c02788150596 0x2bcc14740c59096 0x316062885682a7 0xdcc572834b032d) (w 0x13c40a83150826 0x69618a82ea832f 0xdd4062804f102a 0x65c0a98854838b)) (q (w 0x1c3c06282cd038a 0xb2442788e90d76 0x2b9a0a9c2c710ae 0x2154579885d03e6) (w 0x213c47486bb0e1e 0xb3442b82c70592 0x6420cbc0c5062a 0x214c0cb84b10696))) (q (q (w 0x2a740a9885b0e4a 0xb2416388e90d7a 0x31442b884f059a 0xd1c06083d282a7) (w 0x31606281531092 0x20540a9c08d09f9 0x98c5034191809e 0x1864021885b01e6)) (q (w 0x13c40a884f0eca 0x30c2a94197818a 0x65e0278815032e 0x8c1cf87db0ef9) (w 0x212423482210ff2 0xe14060842f0206 0x65c03c80870f3e 0x205442782cb058e))))) (q (q (q (q (w 0x3140c8884b009e 0x7160438a3a832f 0x3f408187bf0f3e 0x1fea0e4c04f102a) (w 0x72418481a113a6 0x314427819708de 0xb8a062c1911096 0xb2430b885d000e)) (q (w 0x646062884d0596 0x5fc287820f0405 0x5fe0f48123139e 0x213c1ce85a514cd) (w 0x64442b82c9058e 0x1c28641978f3e 0x1854427885d11d2 0x213416482c70a86))) (q (q (w 0x20540c88857018a 0x2942a941a1809e 0x23944938079140a 0x205416582c9058e) (w 0x3144268007009e 0x214c1b98854800f 0x252453c872515e6 0x1144053845f0dba)) (q (w 0xb3416482c70aa6 0x7b40c888570596 0x68442d804f102a 0x234062884d10ba) (w 0x205442e80071096 0x23440a4007809e 0x2f442740a5809e 0x7b40c88857014a)))) (q (q (q (w 0x2052052c04f102a 0x296052804f0a86 0x8cc0aa829b0a1d 0x143a05ec40103da) (w 0x2f417d8129053e 0x7b41198155000e 0x13c40a80a50802 0x1c0e38764800f)) (q (w 0x212442580c5109a 0x1efc1438118814b 0x96c05380f50dbe 0x23406a80f100ae) (w 0x3144268007105e 0x13c40a80a51092 0x21243fc80470ff2 0x41c04380e880af))) (q (q (w 0x1efc4ba884b032e 0x281422f8525014e 0xb1c42788e90d76 0x1c41782cb0592) (w 0x215c02b80c5109a 0x29602788150322 0x205442583df032d 0x2ac3df80a7009e)) (q (w 0x1c41782cb08be 0x1aec50280c5109a 0x15c052803106fe 0x80205ec2c9058e) (w 0x1e7c2d285ab087a 0x60c42e80bd147a 0x29c05587bf109e 0xdfc35d8a0508be)))))) (q (q (q (q (q (w 0x20bc02b80a50062 0x21340c88857000e 0xb2c16482c7018a 0x205406a87f8800f) (w 0x102a02bc0b3009e 0x24743cf8b79085e 0xdd45f282af020e 0x15c42582cb058e)) (q (w 0xb2c1638966814b 0x31602b884b017b 0x1e7c04382df14b5 0x314216842f10b6) (w 0x13c40a82cb059a 0x31600380571096 0x20bc2178c630f3d 0x13c40a87f90556))) (q (q (w 0x60e08481e481d3 0x3a44e5839f0efa 0xaac41787f9016a 0x212c0528849018a) (w 0xb2c16482c700ae 0x14c442a4057909e 0x29e43ed816502f2 0xe7c36788570efa)) (q (w 0x3a44e5840b0b56 0x20bc3fc86a91096 0xb2416382ab055e 0x13c40a82cb059a) (w 0x2d607e80bd014b 0x1c16582cd03e1 0x21c52d800783a6 0x10b4217885b0f3e)))) (q (q (q (w 0x205407e80a5016a 0x29400340b5809e 0x213c02b87bf01fa 0x2f64e787f8800f) (w 0xb34163866909d1 0x31405e8852818b 0x23400382370256 0x3f405280b51096)) (q (w 0x13c40a80570f7e 0x15344204007909e 0x15e0848c18809f 0x2963d3807f1211) (w 0x2d6082850912a9 0x2d4a05ec0f70dcd 0x107a062c0f90542 0x31615080c50786))) (q (q (w 0x3a60bd817d0ec9 0x3161b980c506ca 0x3e622e83910711 0x13e155804f1015) (w 0x20da0bcc2bd12d9 0x211400f8a0d0052 0x25b4156881313c6 0x7e4b680430556)) (q (w 0x5e60bc82f10c2a 0x64622a861705e1 0x6440278bc3106d 0x5e407a82ad1026) (w 0xaac41e82af0782 0x65e30a82f08323 0xf448882630f49 0x1ba425b839f0ef6))))) (q (q (q (q (w 0xab440982af138e 0xb3a0d0c96d0556 0x43a0e3c96d0182 0x405b863f0eda) (w 0x1c9c018800501e6 0xf1403c81c70ef6 0x20dc0d0840b0822 0xbbc07a87dd055a)) (q (w 0x1c15782ab107a 0x43a0d0c2ab106a 0xd4042804b0122 0x3cc31c863f016e) (w 0x1e400286210002 0x280449083c50062 0x68402788371786 0xabc1778191106a))) (q (q (w 0x3d43ee82ad1026 0x1c155883d02f2 0x2341588100806b 0xaac40982af06ea) (w 0x315a025c96d055a 0xac44b640858556 0x21c5f988368123 0x12c01380350122)) (q (w 0x65c15682ab1026 0x12c0138035010a 0x1ad45b8833a806b 0x275431582d308fe) (w 0x19400285f90796 0x16ac40b86e90dd6 0xe745008bc303f6 0x1600382af05de)))) (q (q (q (w 0x12025c25712a1 0x211c3ee802717e6 0xebc17884550556 0x65a002c6150556) (w 0xaac409803502a6 0x3040794091855a 0x10c30a82f10323 0x21c00241a192da)) (q (w 0x20f40bc80f50342 0xaac4098091006a 0x161558837055a 0xaac4098837034e) (w 0x8c5424035855a 0x2834079802717e6 0x20dc02180c102a6 0x4ec025817901ea))) (q (q (w 0xaac409803512da 0x1da025c197055a 0x4ec02580918b86 0xab41558813006a) (w 0xd544a2404b92da 0x63c18c815107da 0x25c29685310bc6 0x29e43a282c50132)) (q (w 0x1b3c4e386970c82 0x1f7420780c90da6 0x20fc42280f51072 0x9c0fb81650362) (w 0x5fc03c8179010a 0x281c4ba8aa50972 0x2c4c3ce82af06ea 0x28340c981e903c2)))))))) (q (q (q (q (q (w 0x170c03b8bbb0086 0x204c01a896d0276 0x1c02582ab055a 0x12c1dc835e8097) (w 0x64c0f48c1d0422 0x170c5dd8a0d00ee 0x204c01a813b0086 0xd64b682ad0556)) (q (w 0xe841728689106d 0x9c5d284f501fe 0x57403c879d009e 0x181433880b91846) (w 0xabc03b8b7b04ba 0x204c09a811d023e 0x25b40e1877b055a 0x4d42e182ab006a))) (q (q (w 0xaac409896d006a 0xe542f7404b855a 0x140460e8c23158a 0x19c12a85170cd6) (w 0x204c15783750096 0xd44b682ad0556 0x2e94478804e8097 0x2343a78b13004e)) (q (w 0x4d411a8079010e 0x25b41568813006a 0xaac41e82ab108a 0xabc481883680cf) (w 0x3d4155879d108a 0x204c3a7803480ef 0x2164b682ad0556 0x2140278077003d)))) (q (q (q (w 0x14033823904a6 0x204c01a804b107a 0x175a002c2ad0556 0x4c07b88010afa) (w 0x1ff412682990b3e 0x5cc2a480230f32 0x30740f0813900f2 0x7b424585530a52)) (q (w 0x7e00280bf0a82 0x3d42a38a2d03f9 0x20443dc88010022 0x5ac40489ef01de) (w 0x148c00e82810c26 0x48c14f829d0332 0xb41e783710646 0xd600280bf003e))) (q (q (w 0x203c485824b1631 0x21c008875b0f32 0x11bc3dc89ef181e 0x2b9c10985051012) (w 0x9342cf88110a46 0xb408e803502e6 0x167a008c7fd000a 0x440b9824d14e6)) (q (w 0x46002802d023a 0x46008813b0121 0x8544c581730251 0x8cc09c850f017e) (w 0x4425181ed0916 0x27ba008c005006a 0xb428281731316 0x4e4126859f003e))))) (q (w 0x167a00fc005017e 0x126c1be86170a46 0x13c002801f0916 0x24405c401f8022) (w 0x44027801f0276 0x23 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805979736741134342),(1,1425470),(2,1523775),(3,67),(4,8671010163818981802098),(6,56829608526831814055728477041100251158),(7,59485062437019639940397353020015870024),(8,1040449174016286783),(9,1277980),(12,36574175471427284665614392),(19,1753174),(20,126456119107681),(21,12550791334),(22,1040449174217523315),(23,1117019163707261025),(25,20771621605576233810990787261303758882),(28,71032029764229323174502515),(31,12550791322),(38,74962256293718162515812518),(39,131953677172799),(40,1117024664419754081),(41,14765744330),(43,118209782194321),(44,131953543487632),(46,10201727009),(47,74962034730071763123576887),(48,1049437680969285774),(49,67959316865511071794808827680395640864),(53,6899884020519520125078),(54,8486484154293007827007),(55,1490998),(56,76473560930495114746503321),(57,8486484154293007597631),(61,170161124172583240076407416432733221945378),(62,777501304934764180010028122139),(73,37783175123059703584112682),(74,25942769225122153660669548427196984680334556897306),(77,12416393279),(78,977394930338185369),(79,14429937839),(80,4612194984016132833342),(81,7416487435122425118868),(82,45942723312065317072986162),(84,1058470170803388525),(86,61816606602597340968607646540515205139),(87,36574175471421785496559638),(90,34155733486828828175499281),(92,8892371076209278574706),(93,14161666199),(94,1441184320109912089),(98,1058472920454709362),(101,74962256293718162583183475),(102,7505115550093174195750185911320626),(103,1058459724167897239),(104,1657439569421631536),(105,940939013525403961419945697309),(106,118209782341786),(108,14832607381),(109,168800160878696225129110040429047577034784),(110,98417968562239),(112,8275470735617547397922289581555737),(113,8338910223695510675570),(114,968376736504094875),(115,931007081019790585770514645048),(116,1925291),(117,3539006),(124,856717076402198422209696505882),(125,10470162465),(128,8486484176836486152307),(138,52174227238944534428444760434744295430),(140,129361814882669232803545114),(141,14905419600110310195234),(144,139103053766856),(146,106394770266964405961097232),(147,15772278982),(148,12081004712),(152,1324087979945549830),(153,69823399137573463825432678),(158,1058445980138340519),(160,136903762043084),(162,7140032177226189398194071995605024),(163,846853145309220565352855535686),(164,7302553858654636807934968194465862),(165,6368961373795883989433495803322417),(166,37783396492987538264776733),(167,277330306792439746886575341625),(171,126455515504777),(177,118209782366271),(180,106390084321065885076029457),(182,277331515939561726010775109666),(186,11806461176817912307744),(192,170157800777973701560060336633980609863706),(193,96217804783761),(194,132506923425967),(195,104581233963612967367802962),(197,1286289),(200,14698070158),(201,98967926169768),(205,1135039063264977071),(207,1067464173972308110),(209,1134986279256989745),(210,8486488680436113793138),(222,436899197003218973),(225,127005338443921),(226,120408805449881),(229,98967926202513),(230,131955220938833),(231,279804675603064522010156875805),(235,12987052816778052313120),(236,32989308600346),(238,15089945614031377539106),(239,114363102257227),(241,11806479223652149010464),(243,1657386792527863825),(244,100617462112370),(245,1121523315238363340),(246,102816619585650),(247,932353986262253710),(250,102266796662899),(252,8523287577596651708530),(253,12987016787981637378080),(257,8523238036351483216022),(258,433321934859509808119773667354),(259,8523229028602338467990),(260,986406526230118514),(261,9187460451637516640371),(262,616564265231618840321659682931),(265,8080516178031825715357),(267,1058442131310518414),(269,33801217365467661710479232388333880489371964375074),(270,32342566113845914806902846),(271,1504253408134668358),(280,1121499123901980838),(289,299616551934913580619228512281),(290,1441184319908610073),(291,277330306866190676790396420130),(294,139100771770536),(295,968374537346556018),(300,129208052793519),(301,11745337494),(302,824257699667894444),(303,102816284008602),(304,3948013103325702045758),(305,824254950284402785),(306,842274846687944858),(308,1414163272303001642),(309,14698537110),(310,1414163272302936090),(311,517946396431958042),(312,11745337497),(313,14429921343),(314,100949475365906288218857546),(315,1067469673812541582),(316,616567892599378012461369319538),(325,10200817688),(326,14020088509751536082989),(328,8523382166934332252302),(330,4612194984015730008106),(337,827014676889565655717609332750),(339,1135011022429913265),(340,279256165937053721),(343,639039),(345,36574175444400737421295648),(348,1035911484024758359),(350,14698274976),(360,517249969341432039186687935647780430217282),(362,14794739153262386675778),(363,68723436552224),(364,20771621605576233774097300763688845344),(365,932341340938920081),(368,127008090284239),(371,3579060206902842753046),(377,12322888955985366491143),(378,544757697290793402271590973580),(379,36574175444400187665473568),(380,13208413748962376736809),(382,9150666053128802877545),(383,129208053096635),(384,8523413677836462268531),(387,37783101264010418793480221),(389,138554237534383),(390,6862837367098044964922),(394,120410953375858),(397,8296332496021207130562548075782162),(399,6774604611388197632482549650612238),(401,986391685038006387),(402,113812742430862),(404,32989308665882),(405,15089999657227509891106),(411,134155586650226),(412,1121523865060548665),(422,968370137286467639),(423,127008761258150),(424,13960339627),(429,307042076882487431396084695084),(431,134154512908402),(432,113813212414094),(433,122408351372412926619615298),(434,129207784546474),(435,8855432564711244300430),(436,129206643695786),(441,129208120270962),(443,1135041810500321395),(444,1504246261309063238),(445,4280162589091381624882),(446,15705333875),(458,134705409581170),(459,454635022720153215127120197213664087130129),(461,12986944724889504055321),(470,124808731189362),(472,539804122564168675934457020448),(478,4243192540849809039422),(479,371416772350995155627658633295),(483,120410819158130),(484,7505070978810781986970028349177906),(488,136905641074802),(491,986405979695562867),(492,126458200187035),(493,15436898419),(494,120960977658039),(495,100615851294873),(500,4612122915973915607069),(505,1058448729051447410),(511,529884280459922631048837726233),(514,100616052613262),(520,1540279456911376406),(522,1139514621990125736),(524,1121514516997619865),(529,1058473471284658290),(539,69520134538887693346340978),(543,2434136767347830231678982132613144),(546,8338914727845095194738),(550,111230326025496487155851281),(551,119311374590104),(553,837770147146154099),(556,1558296054712647754),(560,579393721486876025016562384936),(561,1017933376915914866),(565,986403780672307293),(573,1099002566443196530),(574,9150404799259163885600),(576,123314123386407213708361757),(578,1135026965348319328),(582,118209245290641),(588,15839617250),(590,4612208489316584243260),(591,132505044115611),(592,37782510941183409924735008),(594,1017928976990388338),(595,11437499272096421175318),(601,1585320401323098144),(602,1585320401323032608),(603,1585320401054597152),(606,33798608172834084806772845579677294219875745857570),(607,2292159902540046377448017102250018),(608,194621209395299),(609,986407080079573106),(610,15705358563),(611,1121520564311597170),(612,846820508149536202534379257943),(630,8855486620552029077654),(632,76171477202652686336131132),(638,120410952876146),(640,6863017558368448749683),(642,986405978688839795),(643,111829881506892948957519927),(647,103366643867762),(648,1058459725644292241),(652,3383355),(653,74962256293718160435437736),(654,1441220604195176496),(655,1135039063399170220),(657,1058466323318136947),(659,792356585406468019264755843104),(660,842273747041992818),(663,70730241085226080816947315),(667,126454307012641),(672,846779546565034098),(680,118211393167510),(681,842273745968218226),(682,10884029392041627942946),(683,4103505916690493054526937070523963172245274690),(684,37783101309053563033591825),(686,11585073225236054728730),(688,11843327642267988451354),(689,1139539913509036205),(691,123315045737123898500644930),(692,931043344219167655751412285492),(698,8486344547653704138866),(702,117659422359641),(703,1080966175620202557),(704,1666451723256750181),(705,139100435972153),(710,60152678570769512973758263825886175328),(711,9297717510086312050720),(713,1117012560395837527),(714,1035941725963935904),(716,2332717292293651395036583345496090),(718,4243030392569445408790),(719,16913219758),(720,134704335896755),(724,65893320060402634517332000),(726,129207784177818),(729,72543150073154032181395488),(733,136349911810081),(734,129207784308911),(735,13724918087124272185396),(736,963883580156223566),(737,15772016806),(739,102265050841121),(741,113648177709826068980858976),(742,614084153838761832484434296864),(744,12765709902292852490266),(745,1396182408629731366),(747,542278793642921171429886263318),(748,93468018327601),(750,113811266068653),(751,981870487116668955),(755,767611684168092490685460398120),(756,34088887451680),(758,1116992773615460380),(761,9298140883638609731611),(762,6863017558368784269427),(765,940906974040123966614305194044),(769,8855419025868775497821),(770,1040432681274695830),(771,684626314170916880),(773,103367400765086945107173401),(774,981863890114265121),(782,1751936541212688390),(783,128652524994593),(785,14315123789751604543522),(786,12765583798203610259485),(787,75264155630656302309892268),(788,1035945575932575886),(790,15089887040847405711394),(792,977399328853983289),(793,2842939),(794,3547451),(798,1441220604195176480),(805,3514653),(809,14794739135668052885538),(810,11806461176816637050897),(812,136351656902713),(813,792356584151810166637734625335),(814,827043686533867342118183862342),(816,3350823),(818,1630361895557636173),(819,3911160132179417456680),(821,1121523314097250473),(822,277328793864097631546246447120),(823,3383358),(824,1040432681274695833),(828,3449143),(829,14429692057),(830,3547447),(831,7140032177226632345236223594078240),(832,3383611),(834,37783396492987539606962226),(839,8043483056850581823504),(840,12987070831177367224352),(843,3547457),(848,14942313105852063088706),(850,15052993570294320398402),(851,1135026963334570077),(854,10738704526),(864,3514703),(865,3187027),(866,11806479223651947511833),(870,4612122917624927993888),(875,120410617757883),(876,66524144861216),(879,3514715),(881,14020088512500852293692),(883,1441184320109936669),(889,123314123386405015691821122),(891,2454431560583041301546289728946210),(893,1116992772810154000),(895,284758551601733291994249576486),(896,4612194984014522073136),(902,2974017),(903,3416427),(904,129758144454826),(909,1135039063197065312),(910,9298140877039728304144),(911,53330273763357),(912,108205650081569638412247110),(914,13208413754460270772294),(916,129758144356527),(919,8855419053355559501905),(920,4685796227187585439156907138277398),(921,3449203),(932,12765664863547799822362),(934,981870487184031777),(935,132503433502889),(939,2535548817784198423396314847182882),(940,72543149938050993176117310),(942,96723215973969593140379680),(945,15772115122),(960,517946946456313882),(961,102265117949968),(973,8855274878243026100282),(976,927825094242844729),(977,13872496536165609562167),(1005,132502896590993),(1008,13208332681419566997542),(1019,113643491678320666228826199),(1021,12987052816778924843040),(1036,8855491110951476633678),(1071,1053968764360220768),(1082,623986463087249792682428973088),(1083,12987052816778589241376),(1086,123616354661145993307029538),(1088,8855495597511828373670),(1090,131951865233441),(1096,1020099166546597742856253079584),(1137,8523413693231168676015),(1138,391858252256100374),(1141,436899747295903776),(1142,1135039063399309484),(1143,12987016787981636993041),(1145,623984045235574534627597467680),(1146,1116971880479072305),(1148,3383655),(1149,4612231017210124419128),(1150,13577366650333239713809),(1151,594245071879327059109264850984),(1152,1117019159009239136),(1154,37783211921947516931080224),(1155,1117024659184681049),(1156,279253966913945622),(1158,1035927981598785678),(1162,544999332492329016),(1164,9298212975316300472413),(1165,12322888959833724805134),(1166,3506238),(1169,32438814507037),(1170,3440702),(1171,3407934),(1172,36574286124865180886564896),(1173,62126366629905),(1174,3473470),(1176,9298145413631751454874),(1177,454634856505781752285016908601761049657410),(1178,436897547735777312),(1179,68723436568618),(1182,4243233078742872473638),(1183,436899747295903769),(1184,101167352135833),(1185,53330005327897),(1187,436899746759032864),(1188,3481959),(1189,4612231017210392854588),(1196,34088887386144),(1199,1040455773166624934),(1205,614090802635468652944632037408),(1207,36574175408367542355623953),(1208,4464621029226359275576),(1210,118209782169742),(1213,8855473096552094556231),(1214,118211527385238),(1215,896344759624742164809917399114),(1216,968388282986971311),(1220,1044962122311065775),(1223,4612208498113751253054),(1224,1135011021960085660),(1225,34088618950688),(1228,16912605308),(1229,3023159),(1230,1441184870067208224),(1231,3514721),(1234,3481935),(1236,3383643),(1238,3416379),(1239,4612208498113751007292),(1240,544992735422562360),(1242,4612122915973915475997),(1245,11437499272096421175334),(1246,3383607),(1250,3449175),(1251,3383639),(1254,9150512885652569923662),(1259,136351656443961),(1261,13892845722),(1262,113811266068650),(1263,14315123807345938333762),(1265,11745362074),(1270,4169401058206027333664),(1271,120409073827982),(1273,68726725247035),(1274,11745312918),(1275,12550791318),(1281,12618009843415447429145),(1283,96218408771726),(1286,1040432130981970062),(1287,1040443126635159694),(1288,7896143326083057901743),(1289,3800425643785434152982),(1290,138550948626493),(1291,91268995072049),(1292,84122707042366),(1299,9150422813660022513722),(1301,3481969),(1303,138553096110173),(1306,131955691233424),(1309,120407060586646),(1311,11806956639297510801440),(1312,102816753819802),(1313,12987016787981905813536),(1314,5608458783281008812048),(1315,10738679953),(1316,113648325319781065383968884),(1318,12986944727088460570656),(1319,136349642858551),(1324,1035927981598662798),(1329,15772434587),(1330,15772434575),(1332,4612122917624391122976),(1333,13872496541113814548536),(1335,297137347494716231541116469282),(1337,120409074057386),(1339,11812593819),(1340,3481963),(1347,4464548965584940433470),(1349,73752592536779443454320793),(1350,9298275989428407902297),(1352,131953073455153),(1354,9298275991627162722397),(1355,1035946125889749142),(1358,3449191),(1362,1040455773099507878),(1364,9298086840441269624910),(1367,13872496542762007986201),(1368,4612194984015327379516),(1370,1035928531555958934),(1374,1121523315976626377),(1375,1103503417425625244),(1378,119311374598343),(1380,1116994974383554617),(1389,120960977551547),(1392,9298239962829606887517),(1393,127007620407462),(1395,14765744338),(1396,11806479191216153165853),(1397,120409141239986),(1398,1080992019110232231),(1399,7505387856700126030729720984199195),(1401,13356005721448725102666),(1403,36574286124867380379582496),(1404,14698152078),(1405,1135002771730112627),(1406,1860035030454681622),(1409,8322482272),(1411,9298240006267967471788),(1412,111225787599529900205940815),(1415,1693419987324829721),(1422,98967724851368),(1423,120407261945998),(1429,13577312604388663763017),(1430,297140974714950986839901093940),(1431,12765664862997775466522),(1432,120407060521102),(1437,9298212975317508284491),(1438,13577312604388730871887),(1439,2028466291749516073564784185065478),(1443,1558330689396105298),(1446,1139513521673158810),(1448,1117024661197946937),(1451,1058470170803527855),(1455,120960977551443),(1456,15772385499),(1462,9298122867041077305433),(1465,13892796566),(1466,13893189830),(1468,3514711),(1472,103367400792108542871592982),(1473,14429905056),(1474,96720928460580076518834208),(1478,74962256181069889258635296),(1485,13960339658),(1486,11806479223651947700256),(1487,508940846780121105),(1491,9298140911124588765262),(1492,117657945710681),(1493,136349643120727),(1494,120410617364573),(1495,4612122911575868964893),(1496,136353804386393),(1497,1441220604195110944),(1499,55497419007054343473973257905663180870),(1500,7896134288640320413774),(1501,11812593830),(1502,136128068501605072126751667837006543773702),(1507,436897547735752736),(1508,120407060586638),(1509,1080981568514555993),(1511,8276094665860160089353458796740640),(1512,1116981226327212048),(1513,9298194954321929101383),(1514,1035945575932321934),(1515,118209782366265),(1517,9298276032309361516649),(1518,11745362077),(1522,13892845725),(1528,8634098664021563957402),(1529,7896044216647773003834),(1530,13355924648408021327914),(1531,255044967790932804960025493521),(1540,886401642377635721902182555727),(1542,14698152081),(1544,98410317701146),(1546,37783101309056311812931632),(1548,118209782218897),(1549,74960263689500153841401888),(1550,1040432681274720431),(1551,542264284430116438528821035030),(1555,1121521114201645228),(1556,50031738830877),(1558,136349106503713),(1560,10470228001),(1563,118761685925911),(1564,56220658967264800935460896),(1567,8634112156672665083962),(1568,4464548962835691454496),(1569,1035941725963935914),(1570,132502896509073),(1576,1116978479696125980),(1577,1117024663345430617),(1579,1117010367815032890),(1582,129204428857489),(1583,37783101264017565619281952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404632 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c30c8685101d 0x11bc29f88090ab2 0xa040ce87b90772 0x84c36b8adb0eee) (w 0x204400e80370646 0x39412689750b3e 0x74c06e811d02e6 0x2e0c0b1809f0406)) (q (w 0x141578011011a 0x25f4051832c8023 0x2644090810f088e 0x4740ac80d901ae) (w 0xdc09f83dd0646 0x3940ab897500e6 0x58c04f82350aea 0x14201808d1706))) (q (q (w 0x14144f7401d8022 0x2994079401f800a 0x1ffc1e086ff1012 0x201c00e87fd003e) (w 0x1405f83db055e 0x7e0088ab503a6 0x2e043ff852f14e5 0x12ec274870516f2)) (q (w 0x1e411787631012 0x1409f811d003e 0x201c00e87fd05de 0x7609582af0022) (w 0x200200fc9ef0009 0x74118880f0052 0x2afa00ec011000a 0x11ec077846901ae)))) (q (q (q (w 0x14a4262801b0046 0x47405f83f300da 0x4400284370a1e 0x1ffc53c8bf48023) (w 0x7400840358d9e 0x7600289f70023 0x8bc008825f0009 0xac00280bf003a)) (q (w 0x15f2008c011000a 0x76008809b04e6 0x9a015c0bf0009 0x1201bc01104e6) (w 0x162c548404b82ee 0x14b407f8545058a 0x16c34b8a790eee 0x104457186d30d9e))) (q (q (w 0x57c0fc82e5060a 0xa04094815b02c2 0x150425c8a4100f2 0xdd40168aa50aa6) (w 0xac1398239055e 0x26c3cc8165006e 0x202400a81730022 0x16e025800502fa)) (q (w 0x154c3a288f91811 0x2bc27d80790bca 0x4411c8005055e 0x19e01b84330056) (w 0x7c26484bb0069 0x1415783750aa6 0x7e40380370056 0x16bc23d861715f5))))) (q (q (q (q (w 0x10444e38745155e 0x19c027801f00f2 0x16c40384c505de 0xdc11c82af0866) (w 0x4404d879902ca 0x12c002817d1012 0x9541288128803f 0x140b9801f101e)) (q (w 0x29aa00fc04b0022 0x185c4e3804f0e8a 0xabc1ba859f0992 0x201c01b80110472) (w 0x6e00d801e806b 0x203c21985230069 0x14a41398b1d04aa 0x290401b809b0f32))) (q (q (w 0x44002802b0036 0xa7c17f859e803f 0x1400d827d003e 0x741df401f8056) (w 0x1415785050ffe 0x202401b801104e6 0xac002852901e6 0x7600f88070036)) (q (w 0x167a00fc27f0009 0xb40798b4d0a0a 0x9cc00f822b003a 0x44015801b0a52) (w 0x8ac4fb401d800a 0x1400d801104fe 0x1aa00dc01d0056 0x4400d822d0452)))) (q (q (q (w 0x9ea00ec02b000a 0x5540158005082a 0x74008801b0452 0x2bac0ca8264805b) (w 0x7400f802d0b3e 0x44015801b0452 0x16156806f000a 0x4440058bbd0261)) (q (w 0x138c274814909fe 0x198437c87090982 0xcd417786a50d42 0x1fa2005c0070662) (w 0x4608881170fc2 0x181a001c0050005 0x1443a88f3073e 0x1462088708037))) (q (q (w 0x7e0028934803b 0xae17084490195 0xb6002857f0bd1 0xaa201ac005124d) (w 0x1450c4037800a 0x13e00288ea8097 0xb0a02dc0051229 0x141604067800a)) (q (w 0x1b6002822280d7 0xafa039c0050449 0x144484077800a 0x2460028226810b) (w 0x23ea04bc00515d1 0x143664099800a 0x27e00289088137 0x3aa051c0050cdd)))))) (q (q (q (q (q (w 0x1449240af800a 0x35e002891c8193 0x206cc0051259 0x1c2ab4001800e) (w 0x39600382d481bb 0x1a92075c00713bd 0x1c30e40f3800e 0x3fe003831a81ef)) (q (w 0x2cb208ec00705a1 0x14482411f800e 0x4c600389328243 0x1bda09ac00503c5) (w 0x143984139800e 0x52600283e8827f 0x24f2050c0050141 0x1449f4151800a))) (q (q (w 0x556002894682a7 0x30e20abc00706c5 0x144a54159800a 0x57e003856682bb) (w 0x25620b0c0050e01 0x1c1ad4163800a 0x5ce002849c82d7 0x36a0bcc0070901)) (q (w 0x25c206dc007000a 0x144c7417d800a 0x65600289b082ff 0x27b20cbc0051369) (w 0x141594199800a 0x68600381ce833b 0x1d720d3c0050eb1 0x1451f41c7800a)))) (q (q (q (w 0x73e0028a868393 0x2e120f0c0051325 0x1432a41e3800a 0x7c60028a1283cb) (w 0x26ba0f9c007087d 0x1c37941f7800a 0x7f60028bae83f3 0x307a100c0050439)) (q (w 0x144794203800a 0x84600283b0841f 0x25aa109c0051719 0x145cf4215800a) (w 0x88600285e8843b 0x12fa111c00512dd 0x1c04a4225800e 0x89e0038bce812b))) (q (q (w 0x317a114c0051835 0x1c03d422b800a 0x1c00280e080f7 0x8b6002865a81c3) (w 0x53a118c0050bb1 0x141ff414f800e 0x1c00281808467 0x8de0028a168303)) (q (w 0x6f2126c005060d 0x1460a41bd800a 0x18e002806284a3 0x452129c0070ead) (w 0x141304007800e 0x97e002831e822b 0x11f2130c0051881 0x1417b4265800a))))) (q (q (q (q (w 0x5d6002817484cf 0x24a00cc0050031 0x140a64093800a 0x9ce00288e4829b) (w 0x81213dc0050b39 0x142d44205800a 0xa3e00285b284fb 0x2ac214cc00514d1)) (q (w 0x142f3429b800a 0xa7e00285cc853b 0xef2150c0050b1d 0x1416c42a5800a) (w 0xaae00285268553 0x2d2052c0050149 0x141bd40b5800a 0xfe05f803e800b))) (q (q (w 0x53a156c1770005 0x2ec236414f899e 0x9ae1a380c104d6 0x1bea157ca0d0005) (w 0x1a5c0b180770376 0x121c0904077815e 0x20fc5ce88d08243 0x35a158c8d3104a)) (q (w 0xab413f42b38d82 0x2fda0f6c1ed017e 0x1fc13fc88716da 0x2cea156c8870f6a) (w 0xc07782590182 0xde4018821909ba 0xbbc1cf82b31236 0x6f444c42bf910e)))) (q (q (q (w 0xb061cf81070fae 0x24c41b781770049 0x7e2012c0c315b6 0x7c0d981b710fa) (w 0x234c49183330442 0x211c1cf87f3117e 0x4c41a982a08187 0xde445f842b0852)) (q (w 0x14845e3888705de 0x944238a150186 0xde419782c108aa 0xc08387d705de) (w 0x221c1cf82ad057e 0xacc48d40258566 0x221c1cf80250062 0x27bc5ab8b3a804b))) (q (q (w 0xde40018031065e 0x7b41ed82b31236 0x221c17784dd073e 0x2cea061c025105a) (w 0x1cf405641778322 0x101c07f80e50016 0x2524399842b0852 0x324130801f03f2)) (q (w 0x64444c833101b2 0xacc48d83790062 0x22fc03c80c3108e 0x221c177839f0fe6) (w 0x4c429081768017 0xde410f8b3f0062 0x554139891b05e6 0x2fdc04384290566))))))) (q (q (q (q (q (q (w 0x20b4005827f05ce 0x1fcc45f82ef004a 0x7e2005c39f110e 0x20420480ff043e) (w 0x211c38f88a8804b 0x6c405987d7017e 0x6bc00140ad94ee 0x30e0d881e0817f)) (q (w 0x86a072c56100d5 0x12ec14289490e66 0x58c06c80c903c2 0x22cc46686d905ae) (w 0x3dc31140ff8fda 0xf4024877e8263 0x5de62280028093 0x1d220c8c3730949))) (q (q (w 0x2420dbc26d0c66 0x6040b141ed80f2 0x5ec3884181852e 0x67c30488ec82f7) (w 0x5ec1a580c10086 0xc5c537419f96c2 0x19c0fd81ff0437 0x7fe34686e900d6)) (q (w 0x1812136c4e10b2d 0x90c3ce4207840e 0x7fa121c845144e 0x9fe2bd8579031e) (w 0xa10bc2170005 0x10c001403d807a 0xa5e5ee80028087 0x12a08dc1570235)))) (q (q (q (w 0x6a400141578112 0x1e5408288a88353 0x6bc0ad81928543 0xab600181af835a) (w 0xa5a0e5c1cb0005 0x28543c042b381ea 0x30c40ab80fa857f 0x1f6c00142c18566)) (q (w 0x17e02f88de8587 0x9ee3c082b704f5 0x3ca15bc30b0005 0x62c3e742c58c5a) (w 0xa163c61f01fa 0x19f403642c993c6 0x22640a4888880db 0x70400141498f8a))) (q (q (w 0xb2e33580028383 0x2672166c289006d 0x4ec00142cf850a 0xb4e60e800285a3) (w 0x7220d5c1ab0005 0x4dc00141c98512 0xb560958072826f 0x3aa16cc8e30005)) (q (w 0x11fc1cc81470d86 0x7c4e289a5043e 0x3ae06480d9009e 0x52a0a3c1f1113d) (w 0xc0428d414b856a 0xad61338892843f 0x231216fc4bd00d5 0x9d2171c8690332))))) (q (q (q (q (w 0x164c43888d1066a 0x7a173c42d18a6 0x52c31e42eb874e 0x26b4051868d05ae) (w 0x315c14742f1806a 0x6be0d7860485ef 0x228417dc2890551 0x1f9444d88a31152)) (q (w 0x23441ce820085ff 0x21c444b88d71192 0xc0612b86708403 0x21c203dc03300f5) (w 0xa72182ca430ff6 0x81c0d7429d8aaa 0x92c05e41af8276 0x81e0458452817b))) (q (q (w 0x20ac46f82890ab9 0x2b2404c8846860f 0x81c4e64099908a 0x6be0d78002840f) (w 0x2832184c68f0f09 0x1a42023c047064a 0xa185c83718ae 0x114a023c303008e)) (q (w 0xeac04243118276 0xb8462b40858376 0x67441b4319884e 0xc6418dc8451592) (w 0xe740ff857a8633 0xc6618c884083ff 0xc761c984830969 0x1ef450a848702b9)))) (q (q (q (w 0x1b64416415d908e 0xbc4439431f85ae 0x7fe39181fe8643 0x21c42168207004d) (w 0x14040918880840f 0x81c0ce82390bea 0x48e438886d0276 0xa7209dc21f0005)) (q (w 0x81e14282830372 0x7fe34682cf03fd 0xa10fc3110005 0xc1446b42cf9312) (w 0xdf409d43118ff6 0x133c2688b3c8277 0x81e10381748647 0x47e08f828d0c59))) (q (q (w 0xa4205cc0b90005 0x90402f40418082 0x404013428d96a2 0x2d60dd80b48523) (w 0x290c0eb843501b9 0x376191839d0332 0x81a0f7c1ef0005 0x208c0ed86d90482)) (q (w 0x1a3446288ab0fd2 0x81e06486790146 0xc960b3854f0a59 0x1082193c02911bd) (w 0x39c03c83b9084e 0x90404f859b033a 0xb94193882d03b6 0x236425d8bdb0e4a)))))) (q (q (q (q (q (w 0x1d1446588df11a6 0x3243998a9d0146 0x59c0c6852c81cf 0x18b43a0856882cf) (w 0x8c60b28230831b 0xa18ac315152d 0x13442fe419b8336 0x3e40e7432789a6)) (q (w 0x73e0dc806681f3 0xcb641a8299108d 0x73a198c79b1061 0x13e419c41cf847a) (w 0xa2405081f70c7a 0xcce178889883ef 0x234a12ac2550a01 0x58a19cc8af05e2))) (q (q (w 0x9fe051872304fe 0x45c3f582950fe5 0x1a4439741138226 0x11040994117896e) (w 0x2282099c4dd05c2 0xee42354295858e 0x4761d1811c858f 0x1742175c43905d5)) (q (w 0xcb4423839103be 0xc2c42341df906a 0x964001430b906a 0xcee05d84a484b3) (w 0x210219ec5950005 0x20d43bd884702d2 0x55424681cc82d3 0xc8c5db4215842a)))) (q (q (q (w 0x10a41ce8a4305de 0x298c2d643458856 0xa3e513828e868f 0x3a196c3310659) (w 0x13ec239847105d6 0x218443688710976 0x32454e886910ca 0xaf615e8002801f)) (q (w 0x1f42175cc0d0399 0xcc439788d901a6 0x1b7c35381551486 0x2bc31a80d7133e) (w 0x9f21a4c0a30eaa 0x26c075427d944e 0x82e105813281d7 0xd2e3da860b1131))) (q (q (w 0x6e107801b0b81 0x1ef4418839f03f9 0x1782107c8470ef6 0x76c2d889bb04da) (w 0xd4e1cb879284db 0xa0b8c1710005 0x6fc00141ad835a 0x5be0b78002837f)) (q (w 0xa1aaca110005 0x144400143598b86 0xd764c0800286b7 0xa1b1ca590005) (w 0x127c001436b9776 0xdc62de800286df 0xa06ac0d50005 0x614001437593ea))))) (q (q (q (q (w 0xde63a78002830b 0xa1bdcc5d0005 0x158c001437f93ba 0xb6e16d80028703) (w 0xa12ec25d0005 0x27400140cf819e 0xe0e3948002813b 0xa1c2cc430005)) (q (w 0xfc0014387921a 0xe601c8002807f 0xa131c2630005 0x9c4001404d809a) (w 0x816102800284e3 0xa030c0610005 0x70c001434d869a 0xe262ee80028387))) (q (q (w 0xa12dc25b0005 0x60c001438d940e 0x2b605680028307 0xa180c3010005) (w 0x5ec001419f833e 0x126024800282f7 0xa10ac2150005 0x283c001425584aa)) (q (w 0x48e0918002871f 0xa0efc1df0005 0xb0401340038082 0x12e428383728083) (w 0xe5e05689da8727 0x21021ccc1b106fd 0x6641b883d0032 0x26ec0f0812b046d)))) (q (q (q (w 0x2f921d0c0af0cfa 0xe8452783a3820e 0xf43c943ab808a 0xebe0f083a10376) (w 0x289c1d8c1570ef5 0x10401380850767 0x20dc00c80a302fa 0x2b244228841107a)) (q (w 0x86412c40198432 0x6d4141818c82fb 0x1b6411087450372 0x24040c6c2410146) (w 0xed6143801284b3 0x9663f2889b04b1 0xe620b5c18f02d5 0x26641d0418f82ca))) (q (q (w 0xea408d43998482 0xb5c00f804f0366 0x1e4c01e8bc88753 0x26c1d487d5112e) (w 0xea645d87f1032e 0x1e721dbc0f50579 0x1cc03c807f0096 0x6ec0d6877b0256)) (q (w 0x2bc33e81e10362 0xef60a581fe8777 0xefe26984cd0b2d 0xeec0dd803d0ef5) (w 0x6ec3c143bb83c2 0x1a3404b81e10f7a 0xe8c50a40978146 0x2a619780a88787)))))))) (q (q (q (q (q (q (q (w 0x20dc2e381050f05 0x8160538204820b 0x1b20c0c0a70301 0x1ed4369823f00fe) (w 0x17cc2cc406d8696 0x1b41d18a150fae 0x76c45488990782 0x12c107406d908e)) (q (w 0xefc190407f9476 0x83e0ed80c90e66 0x18b20bbc10b02ed 0x9144dd8285025a) (w 0x1a34070823f006e 0xefc057867d0146 0x3860ed80c90e66 0x4b616b89430f69))) (q (q (w 0x20c05880010c89 0x604f83290102 0x49a01bca15006d 0x1c7c2f640818606) (w 0xeac1d082ab0296 0x1a3431a87330b02 0x148405180af0192 0x225a041c0450432)) (q (w 0x20a058c889056a 0x8640be831904d6 0xec2040c17d0102 0xc6c14782f70446) (w 0x20dc1988841108a 0xebc0dd8a448107 0x9c432c8265120e 0x49e0c58219003e)))) (q (q (q (w 0x228c3c281bb03c1 0x734093822393ae 0x4a093c2190316 0x55430183091256) (w 0x19641d04265839a 0xaac132803d02ae 0x67c28c868d024e 0x49e04082190106)) (q (w 0x1fc446b83bd075d 0x1374290801d04c2 0xefc05786350a32 0x20c0ed80c90e66) (w 0x760be82190102 0x2040e682190446 0x88e05b8183033f 0x7425482410425))) (q (q (w 0xf415583110742 0x14640cf868d0dd2 0x7604082190106 0xc1a111c0270446) (w 0x293c12081f500e2 0xe8405381290472 0xf40c185af042e 0x67c00286350386)) (q (w 0x88c05881db015e 0x5f40408083004e 0x49c013801d0432 0x50c088829c800b) (w 0x7844dd82850506 0xefc057867d0442 0x760ed80c90e66 0x8ec0a587f105bd))))) (q (q (q (q (w 0xbc400e8241047a 0x1a3431a8733077e 0x76c28c80af0192 0x174c095835880e3) (w 0x2060ed80af0cfa 0x30b401e8205148d 0xd62040c0f50102 0x8601080e90072)) (q (w 0x1600280810209 0xe7c41a826b1061 0x289c121892908ea 0x20dc0c5877b0cf6) (w 0xe610c8ac9108a 0x2dc41881830619 0x24a423a883504d6 0xe40138c5715ee))) (q (q (w 0x8645648845106e 0x285409087bc8073 0x185c42385b10072 0x86441b88451592) (w 0x13742908071000a 0x5dc618403982fa 0x1401c82b301f6 0x1cc4cd8576800b)) (q (w 0x6c42a284f9120e 0x1264211813f0256 0x196420d835906e2 0x31403c80890322) (w 0x5f400283730432 0xdd4085808e8073 0x4f4531834703a2 0xe0402681370252)))) (q (q (q (w 0x250a026c3730c2e 0xe458187b30362 0x134062808906e2 0x8640be83730c2e) (w 0xada01cc5f1000a 0x5f401c804d86e6 0xe630a8005800a 0xee42f784eb0839)) (q (w 0x165c2cd82390b5e 0x19f425c81db094e 0x1c60648733015e 0x186401c851f02f5) (w 0xdb40294081800a 0x14e040834302f6 0x20601c851f0705 0x1c2047c32d106d))) (q (q (w 0x166c1dc8141186e 0x32439981db0972 0x9c1e0833280e3 0x148425c859b00e2) (w 0x1ccc1df803902fa 0x2c1c00281db0192 0xe4029808f0072 0x62c3a640718102)) (q (w 0x12641c988890c1a 0x324399804102fa 0x41401c851f00a6 0xf0c035407180e2) (w 0x1bd411f86970f3a 0x11d40b480b50376 0x20dc42388350ef6 0x6dc0a440819082)))))) (q (q (q (q (q (w 0xe8c0538a15145e 0x17bc213844f013a 0x74402c815b06ee 0x13ac27781ad0362) (w 0xd6c1b4853b02ca 0x9dc1058b9b16ea 0x9c19f82dd008a 0x1404080450416)) (q (w 0x1c41ad80530072 0xe8c07d409d82fa 0x1c41ad809d00ba 0x22a40ff88d8813b) (w 0xefc178814b0fe6 0x83c00e86350e66 0x76c05180af0192 0x1374290808f016b))) (q (q (w 0xe400285d502fa 0x60c0538328818b 0x22243a682890c1a 0x2b452340fb9132) (w 0xd92090c0f50542 0xe4c090893702ca 0x104064873301f6 0x274062810503b6)) (q (w 0x14c01c817d00e2 0xdfa029c0050c32 0x5c401c8081037e 0x82a038c26b00a6) (w 0x9ac002817d008a 0x26f40f68b728103 0x2ecc072868d014e 0x2fc14481b10256)))) (q (q (q (w 0x9c022806d06fe 0x9ac03881db0102 0x1864029803902e2 0x60c3bd4071800a) (w 0x9fc3de81bb016e 0x211c4188331049a 0x2063ee8841106e 0x1ad4079830f0cb9)) (q (w 0x20429080b4813b 0xe403884dd0baa 0x1c4062817d000a 0xedc038c0050c32) (w 0x11641c980a88103 0xa2423a83c10c02 0x3ec3aa86df0e66 0x28c06b80c90242))) (q (q (w 0x1212054c1db0082 0x5c408280a9052e 0x3d4029803902fa 0x13201cc08100e2) (w 0xe40be80050c2a 0xe6595811a800b 0xe1a00cc6150031 0x24c3bd8165007a)) (q (w 0x20dc00c884711fa 0x86441e883f1082 0x6600280a30e46 0x29c05b83b50f01) (w 0x2f540448582809b 0x29c5b98079094e 0x1141c2816504de 0x14e057867d0432))))) (q (q (q (q (w 0x234443580dd1185 0x1c8c37488a1119a 0x13423340718146 0x8541888026809b) (w 0x166c1dc804c8103 0x1360ed80c90e66 0xaaa054c2071191 0x13423784950102)) (q (w 0x86403880a90976 0x17c405186e90d1a 0x1854002801900a6 0x6d41418130809b) (w 0x884088812f00ca 0x19f44dd84a703c2 0x1ccc0ed83bf015e 0x28c34681cf0192))) (q (q (w 0x7cc174811480cb 0x1942ed823f112e 0x1ba400781fb073a 0x166c1f183bf0146) (w 0x76c06487330b2e 0x12ec01a870f0cca 0x802007c2190152 0x23fa007c00f04ce)) (q (w 0xbe42da81d702ce 0x3c46b80ff10da 0x28c37480810cca 0xf8c01a870f153a) (w 0x2a425d85970b36 0x76c06487330432 0x275c03288a2801f 0x2a425d859b001e)))) (q (q (q (w 0x324399821900e2 0x62c0e6400f83b6 0x13430a800e80cb 0x6400285f100a6) (w 0x29c05b82be801f 0x166c19782c6809b 0x2a4136805e80a7 0x864066828d01ce)) (q (w 0x2bc33e80a30e8a 0x76c00280c90e66 0x1ba45d68a4280bf 0x12ec2cd83b90146) (w 0x1c60ed80c90e66 0x151c11585b90071 0x165c0388873064a 0xd438787230976))) (q (q (w 0x32439981db077e 0xe6051868d039e 0x8ec58481b50435 0xb8c43488cb03fe) (w 0x1c8c0898039003a 0xe62ea83390146 0x3dc113831305e5 0xf8c03488ff0cda)) (q (w 0x8ec11e86230c5a 0xc742cd85970f02 0x12ec144863d02ce 0x231446c80ff10da) (w 0x1a3402f80390fda 0x35c36080a30dd2 0x1ccc1df80350e1e 0x13413583390192))))))) (q (q (q (q (q (q (w 0x64002800f03b6 0x25fc02989f28073 0xe438d88a910be 0x1c3c0648733009a) (w 0x640ed8005006a 0x16403a4039801e 0x6b451a836701be 0x4ac1ae8023002a)) (q (w 0x60c03c809117aa 0xa0450a8b730746 0x5941378269014e 0x19f410c8045070a) (w 0x640ed80af0c6a 0x9c43da404d801e 0x21cc44c834901c2 0x14e00283391196))) (q (q (w 0x1e0451780a70305 0x23f4144822b0e3a 0x28c391811300a6 0x3c01c804d0672) (w 0xa62029c019000a 0x21b4449834900ca 0x13419c805311b2 0x64002800f0072)) (q (w 0xe402683390b1a 0xd43878019001e 0x1e413d400f800a 0x3d407880ef014e) (w 0xf40e682a28033 0x1b041e480190062 0xb04064873301ae 0x41419e83b703b6)))) (q (q (q (w 0x1410c800f01ea 0x5d403e8780801f 0x2bc31a80a30d1a 0x32c041403983b6) (w 0x86456483bb004e 0x2104007800506fa 0x9c43ea404d8c2a 0x90401c8a4f050e)) (q (w 0x1dc2029c4dd003a 0x18c43d7803b11de 0xb840158133084e 0x12c3c2402b957a) (w 0x13430a805280bf 0x10c00c404d801e 0x1360268019820a 0x29c06081df011d))) (q (q (w 0x1dec3ce810b148e 0x20dc04b88fd047e 0x35c36f80a30e46 0x211c4208005107e) (w 0x55c0d14065809a 0x22a443987b503fe 0x1e04053837480d3 0x28c08980690512)) (q (w 0x1c600e823f0482 0xb5c49b80430461 0xd34038807d91b2 0x28c37482190056) (w 0x137400e823f03b6 0x8c449b402b86fa 0x114135806d05ae 0x5e43eb406d83b6))))) (q (q (q (q (w 0x7fc138842b03ba 0x21cc3da81fb1486 0x1e12038c6e91152 0xf4024809104be) (w 0x6a40d5812b0062 0x24dc0d881bb02ca 0x44c036807105ae 0x1b04057867d0146)) (q (w 0x1ccc0ed83bf01ae 0x8ec12080050192 0x9c03e801d047e 0x3c26e80530056) (w 0x1940ed8005009a 0xecc62b400f8032 0x20dc422831b010a 0x210430a801d8146))) (q (q (w 0xf9c2df402b8432 0x1260bf804f0063 0xe9c00f83170141 0xcac3a0804904a6) (w 0x742ea82a90526 0x73c41c87dd106e 0x210442380a30d1a 0xac0078005107e)) (q (w 0xd840f5401d8432 0xe32015c0450606 0x72024c07905aa 0x13ec0c6401d820a) (w 0xbf40c688d0809b 0x2dca032c8af0fd6 0x86402283630676 0x132036c005098a)))) (q (q (q (w 0x6ec3c587870eea 0x1f2406d404d8db2 0x62c3e687c718a2 0x904373804d02ae) (w 0x250a03ec0a30d1a 0xba43c981f30376 0x11c43ea81150316 0x8540d0839d149a)) (q (w 0x229c109889710e2 0x1f445d88c90fe2 0x1ba4013844500da 0x86426280650146) (w 0x14007801d0be2 0x13408482aa80cb 0x28c346821904ce 0x71a026c00f003a))) (q (q (w 0x31c1d18bd10376 0x1dc085822c80fb 0x229c03e87d5050e 0x1a3410c833d009a) (w 0x962026c01d0146 0x2d7c139408384ce 0x9d42378025065e 0xb9c040839d05de)) (q (w 0x1fc4453821310e2 0x13404188bb1192 0x17c400e80650806 0x1b0405186e9001e) (w 0x23fa026c00501ae 0x11c43c781d703ca 0x62c449886d08e6 0x3c222806d042a)))))) (q (q (q (q (q (w 0xb445186e9098a 0x1b640c4821916a2 0x1a3446b81750506 0x13400e80050146) (w 0xd5c1f5813880cb 0x21dc3d1805b00db 0x1940138c530ff6 0x1b640ba81890506)) (q (w 0x231445188d716a2 0x7410c804d0fda 0x28c3a286e90d1a 0x14dc3fb85ca809b) (w 0x118c19b8b1f0b5e 0x3c120809f03a6 0xb040518745098a 0x3c403c80050082))) (q (q (w 0x19610c80f50086 0x16ec4538b1f0401 0x864021833d00ca 0x13402080f5000a) (w 0x20614b888480cb 0x13602680f500ca 0x1e143b8843d0339 0x6ec00982710316)) (q (w 0x1a3412086d90dce 0x23d40e340658146 0x8b2041c2710316 0x1f54143807702ae) (w 0x28c34682190106 0x1f43564083914e 0x9c45d8407d808a 0x2be203ec07d0426)))) (q (q (q (w 0x8b4058803d0216 0x1f5414381a100ee 0x229c041802700fa 0x1a3403288bb0fe2) (w 0x19600e82190146 0x96c1b5807905a9 0x1b64016867d0362 0x8645a888d7015e)) (q (w 0x3e40d3406580ca 0x118c23b842d09de 0x74c00985bb0e9a 0x1cc04880b313ae) (w 0x29c1c6812b15f2 0x10c07880ef00f2 0x3d40078219009a 0x2bc33e80410582))) (q (q (w 0x185403280d70dbe 0x3c402480ee809b 0x13430d40498086 0x12607a804880cb) (w 0x123c22583c71515 0x139a001c00307a2 0x15bc461812f05da 0x11fc333800708c2)) (q (w 0x8ac0da803305f6 0x2a7405786350226 0xa2419382d70192 0x18f411e823b0eaa) (w 0xb12003c0a30d1a 0x11cc0da82450876 0x7c09687b507ca 0x22641c8808902aa))))) (q (q (q (q (w 0x1114056835d06ea 0x131400e800f0432 0x23640e788bf0fe6 0x13400280a30d1a) (w 0x1e540dd806a80ef 0x1f6083810b142a 0x280c1cd83e10449 0x1ed45b68153048a)) (q (w 0x1f6013807d025a 0x1a3400e839700ee 0x35c5bc80a30dd2 0x13446c88bf0fe6) (w 0x62c0d1812c80ef 0x864222834904e2 0x234c262801d001e 0x1dc43988d9000a))) (q (q (w 0xee45734083809a 0x9d401282731676 0x11bc041802717a6 0x21cc0cc839d1486) (w 0x1fcc45f88d900ee 0x1b0405186e91196 0x1de002804d01ae 0xc4c1d283e711fd)) (q (w 0x65c0fe85ff0366 0x42c3e88ae10f1e 0x1d5410c833d0746 0x8f411d82d70512) (w 0x1ebc051868d0c7a 0x175403b8007059a 0x3c00e804d00ca 0x73414c4083800a)))) (q (q (q (w 0x21622281571126 0x7e42158429023d 0x9c17780eb011f 0x20c436831d010a) (w 0x1fb446288cd0f5e 0xc9c11d823d000e 0x1dc14482cd0c7a 0x28c34686e90eaa)) (q (w 0x740078219098a 0x1942ea8005009a 0xe5c015807c800f 0x1fcc0038065003a) (w 0x1ba434688d9117e 0x13406b8b790146 0x1a40c580368057 0x1ca01bc0a30fe6))) (q (q (w 0x10bc03880250476 0x6b40958037004e 0x6c40dd8795007a 0x6641ce81ff1486) (w 0x19f4360802b10e6 0x28c05780d70dd2 0x743f988bf11b2 0x137403285d5009a)) (q (w 0x27440c4025800e 0x1eb43c6801f0006 0x120c2b889190f9e 0xbec243847f08ea) (w 0x8ac10e803303ba 0x1b0416b85d50226 0x28c3aa832701ae 0x34c2fd40038512))))))))) (q (q (q (q (q (q (q (w 0xe8c3e88ae104d6 0x2bc31a80a30eaa 0x1ebc46680d70dbe 0xa24110823b0006) (w 0xb340078065000e 0x14026801d004a 0x13f414c88928057 0xde0ab8089039a)) (q (w 0x73408682eb022d 0x23c0cb801f0fa2 0x21b418e8037004e 0x1fb446687af0056) (w 0x8ec11e83270006 0xb3411086e90eaa 0x14026800f0146 0xa2400380650baa))) (q (q (w 0x3c17f801d004a 0x1754002804d003a 0x9c43eb400380ca 0xcc0ea8000800f) (w 0x12b423a81610576 0x3f408985470536 0x28c3aa8289064e 0xa2c00380810082)) (q (w 0xa5407a810301fa 0x6ec03c805e8003 0x75428e809f014a 0x1c6c454807b0476) (w 0x43f2889b1146 0x10414a80a30d1a 0x13403285d50006 0x600e800f000a)))) (q (q (q (w 0xe022838d16e5 0x572003c6170001 0x20dc62b8a270cf6 0x1c10c88450132) (w 0xa241cc88de801f 0x1864003800f0072 0x16a007c0190002 0x9c451381590bee)) (q (w 0x21145648175142a 0x211c051868d0432 0x186400cc837000e 0x1b4027401d8002) (w 0x2a345248195003e 0xa1450a828304e2 0x232c46f824102ea 0x1a3410c87f31152))) (q (q (w 0x7400380a30e8a 0x11140478026804b 0x5cc2ff88970906 0x6cc329873d0062) (w 0x8f40bb83a90f26 0x1fc4453822d0476 0xc9c5ce82d70c7a 0x86415880250512)) (q (w 0x1a3400784c50002 0x1400380a30eaa 0x160008619003a 0x30b2007c6190001) (w 0x1241208a4f02ee 0x2bc00ec67d0002 0x652002c00f000a 0x9c4546801f048e))))) (q (q (q (q (w 0xc7c1428a150506 0x22a446f824102ea 0x13742b582190fe6 0x4051868d000a) (w 0x2a52007c019000e 0x28c3aa85ff04e2 0x1cf40d98652804b 0x940bb80310f26)) (q (w 0x8b411d823d0752 0xb5c31e88a70fe2 0x3c1448327173a 0x405187550d1a) (w 0x1400c8053000e 0x430c80af003a 0x206c23a822a8003 0x204c413881d105a))) (q (q (w 0x8c40b140058002 0x1e00982871852 0x652007c00100dd 0x1e9c046824b1752) (w 0x2222009c3a304b6 0x2404009826b000e 0x14441b88a3114e 0x6ba003c045001e)) (q (w 0x4e022800f019e 0x267c13484b7106d 0x1ac34686950d02 0xb4c06f81d30502) (w 0x16451a82ad00ea 0xe4402a810f06ce 0xd444ed81b11762 0x2340438165002a)))) (q (q (q (w 0xabc1c6838f035a 0x11400782d1035e 0x18540024007800e 0x66a002c00704d6) (w 0x7600380198c2a 0x35c36f8aef165d 0xd438780c90e66 0x6c406840258782)) (q (w 0x1dec01d81ab0716 0x2bcc47e8165065e 0x20dc61f85470126 0x20fc420883d108e) (w 0xd438780a30e46 0x234c48c822a8057 0x63c0ec4031919a 0x96c0538a1502c6))) (q (q (w 0xce022808d12ea 0x1e404382d70019 0x8c1bf8b730362 0x18a4197897f07b2) (w 0x2de43878033004e 0x11406b80350056 0x1c135801d0c2a 0x2cac08e400d801e)) (q (w 0x151c23a82990136 0x20f44238837106a 0x1c8c41c883f1082 0x97200ec0a30eaa) (w 0x16842f7402b8712 0x112411a841f15da 0x43c20c82570116 0x3c412d855105b6)))))) (q (q (q (q (q (w 0xce022808d12ea 0x43c1e8849705e9 0x2ec043822f06be 0x2dcc15381cb017e) (w 0xac01180170682 0xcc31483d90592 0x9ac00c84c5098e 0x34022800f0c2a)) (q (w 0xa9c06f400d800e 0x1641b3810f00ea 0xd4400a8055146a 0x2fc0d6838f13b6) (w 0x18540228301071a 0x1c006800505a2 0x3d41ec82c8800b 0x276a003c0050582))) (q (q (w 0x361688043071a 0x1407a806f000e 0x9445040058002 0xbc41b885f1112) (w 0x9c314832f07b2 0x33c0108b72800f 0xdbc4ba4015801e 0x1400a826b000e)) (q (w 0x1430c8045001e 0x4a40e0802a800f 0x43a00ac00506f2 0x93c078825b05b6) (w 0x38c022808d12ea 0x614262826b002a 0x1e0078007000a 0x161c1aa40138026)))) (q (q (q (w 0xb3c4af834f06d6 0xb44002801306fa 0x1a32009c00f000e 0xb945d8806715fa) (w 0x7bc03c80870362 0x9c0228003035a 0x2e411c82d1008e 0x3c00280070026)) (q (w 0x1a001c0050c32 0xc03780f5001a 0x62c3e340038002 0x254259400580ba) (w 0x1b9c23b80ab037a 0x267c32582870e3e 0x1f54051868d01ae 0x22ec3f888970166))) (q (q (w 0x462003c029005e 0x23410f400d8dbe 0x48c028401380a2 0x58a00ac00f0006) (w 0x6ec0f382d702d6 0x10ac043804b0f26 0x9845d88c570852 0xc1400a839d0332)) (q (w 0xc05186e90e46 0x14840078013004e 0xdf416c8050802b 0x98c1ac40178006) (w 0x4c00b801511ae 0xf740924013801e 0x78450a81bb00ae 0x11bc10682390442))))) (q (q (q (q (w 0x7c0aa86e9084e 0x954276808d0146 0x3c04680130c2a 0x56007808d043e) (w 0x15c4ba81810f81 0x1f7c4328873007a 0xc00a839d039a 0x5600780130c2a)) (q (w 0x2ee45d381c51551 0x21c0258794802f 0x2e46587b50016 0xd143e682710571) (w 0x5c005829903fa 0x1ba400f81550736 0x35c36080a30e46 0x2e9c5988aa88033))) (q (q (w 0x734439822b007a 0x86001839d0662 0xc045b681c917e5 0x1a34010801f0032) (w 0x9601380030146 0x4c2908615002a 0x3041ba402b801e 0x5a017c101011a)) (q (w 0xc00f81550c2a 0xd6043804a8067 0x3c01986150041 0x18a019c013002a) (w 0x2c128815f0372 0xe6c21586150032 0x440cc8a430646 0x1c8c54e8033073a)))) (q (q (q (w 0xb6405180c90dd2 0xac1be8015004e 0x4600780130006 0x23422982d1005d) (w 0x3a40d540158006 0x236416b81b10086 0x2f2c0f8402b8c2a 0x114c017c079010e)) (q (w 0xac46681510256 0x21b442088c512f6 0x4400a80270006 0xdf2008c00f0026) (w 0x4416882d906b2 0x46001800f002a 0x4e00080151039 0xd45d58b0f0f4d))) (q (q (w 0x229c22689010f0a 0xb441ac813a8067 0x218c000881d0066 0x9c05187450e46) (w 0x4400188a30026 0x6ec1bd8784806f 0x185445482d70362 0xb5c2b981f68073)) (q (w 0x7c421386151152 0x138c095845300f2 0x227c177885f02a2 0x1a340018863106e) (w 0x20740648a9d0146 0xb6201dc8a10002 0xdc01c803b06fa 0x20dc4518013004e))))))) (q (q (q (q (q (q (w 0xc0008011103a 0x4e02181ae8023 0x7a01bc08d00a2 0x18542618021084e) (w 0x440078037011a 0x55412d8a2e8077 0x23401d86150042 0x35201dc00f006e)) (q (w 0x23454b83b9168e 0x116028800e8083 0x78410981990f41 0x6bc11b80871756) (w 0xb4401d80270086 0x1160018045001e 0x11430a85210049 0x1e72012c03b001e))) (q (q (w 0x5c00581f700fe 0x55400c839b084e 0x8434686e9003e 0x185400180270146) (w 0x11e01d800f008a 0x109c00b81f70015 0x1ba400f81550736 0x8400e80310d1a)) (q (w 0xc2ea80270146 0xec00780450c2a 0x2e02380250022 0x109c5f981f716d9) (w 0x84346801f0032 0x185400180270146 0x2c043803b008a 0x2b14165400b801e)))) (q (q (q (w 0xe540c9806104f2 0x309c16981e9075a 0x10c1b582af02de 0x2c1688013154a) (w 0xc01d800f008a 0x62c016400b8022 0x73401a87af0496 0x235c01b802704c2)) (q (w 0x400588270006 0x2c0158840802f 0x26a40204019802e 0x7623a84b50dd2) (w 0x1f44053800d0c49 0x73401e805712ea 0xcd446c8289003a 0x23418a88930c2a))) (q (q (w 0x53c390400d90da 0x10a431e831d04ae 0x252434b86e91796 0x2bc05188d901d6) (w 0x18544bd802f01b2 0x22cc462800d004e 0x4413886d1082 0x233400180170022)) (q (w 0xb4a006c00b0032 0x1284313889317e2 0xe3c1c681b102de 0x2a94021836b055e) (w 0x18540468bcb11b2 0x3416880130602 0x210400180170032 0x2e000800b104e))))) (q (q (q (q (w 0x55c3e380bd0f4d 0xcc3c2802700ae 0x28ac34b8745089a 0x229c06c80af0146) (w 0x218c41b8001103a 0xe4450400d8006 0x20dc30a88a905f6 0x342ea87e51136)) (q (w 0x3600588a30022 0x1e9c453824b03c1 0x2ecc386852c802f 0x5c30a88a90e36) (w 0x12e415781b102ca 0x2a94021836b1142 0x4c04680870012 0x2074001883705a2))) (q (q (w 0x3400880010016 0x40d2806e8013 0x10c202400b8006 0x31c0818004801b) (w 0x3d4006828b1862 0x24000c00100de 0x12004c619000b 0x8c1eb400d8c2e)) (q (w 0x1416180c1002a 0x13c400382288023 0x62c50a8011145e 0x140bb800f001a) (w 0x6cc0b685fc8023 0x12242d881350492 0x78c3c2899d029a 0x1f9445387c71152)))) (q (q (q (w 0x1ba43aa8145106e 0x15ac00180a30d1a 0x9c009ca15000a 0x3c04380151476) (w 0x66043825a802f 0x6400180130521 0x4e0078087002e 0xa4438839f17a1)) (q (w 0x12dc101807901da 0x28c37480b7018e 0xa242d88232802f 0x20dc45388a90f4e) (w 0x7400b801a803b 0xc00a80271762 0x6e2908013001e 0x229c45486c50f4d))) (q (q (w 0x1ba433f801d906e 0x28c00fc0030d1a 0x148400680130036 0xe7c13040138022) (w 0x6e468886b0f1a 0x61a010c0030201 0x1fc443888c906a6 0x6c216842b0b26)) (q (w 0x84401080270b02 0x35c36f80d9134a 0x6e00180c90e66 0xc00b810f0579) (w 0x1ba40a280191762 0x5401380030146 0x4e42714021801e 0x1b8c1928665054a)))))) (q (q (q (q (w 0x2284144813505de 0x229c44f88a910be 0x8441b87e510c6 0x1a340078015004e) (w 0x29e44a480a30eaa 0x13c2010c00301b2 0x21c00c8a150036 0x28c0068021003e)) (q (w 0x46008800f0026 0xb62009c2d106b1 0x3c009837d002a 0x3062008c0110006) (w 0x4e14f827d0216 0x2600480010021 0x218c3e0819710e5 0x5604682088023))) (q (q (w 0xf7c00180170039 0x9c051868d016e 0xf7c00480151762 0x56006800f016e) (w 0x42005c0090015 0x8c5d885d7028e 0xdd40d58079010e 0x58c0d880c10086)) (q (w 0xc007800b004e 0x2e00a800d142a 0x62c0518019003d 0x3c00580050c2e) (w 0x4e00380128023 0x107c1dc8029030d 0xc0098211084e 0xe04680d70dbe)))) (q (q (w 0x177c1438c1117ad 0xc41b87c703c6 0x28c346800b0022 0x1c1854003801e) (w 0x28c374800b001a 0x2502001c003001e 0x8e419487a703a6 0x78c2ef8287017a)) (q (w 0x229c41b80110f8e 0x3c051868d0006 0x30c1b540038016 0x1405c82d10472) (w 0x40048003001e 0x1f80050c32 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h23 h32 h55 h59 h61 h67 h69 h73 h79 h95 h96 h97 h112 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404632 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z4025 u23 23) u112 112),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u18 Z1302 18),Z2166,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z528,Z4120,Z528,Z528⟩,Z1500,Z2342,Z3589⟩,⟨Z795,Z1780,Z2655,Z3787⟩,⟨Z1076,Z1985,Z2901,Z3907⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4043,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R Z1363 u59 59),(R Z2220 u123 123),Z3321⟩,⟨⟨Z614,(R Z4136 u112 112),Z614,Z614⟩,Z1536,(R u63 Z2390 63),Z3637⟩,⟨(R u82 Z909 82),(R u98 Z1828 98),Z2700,Z3823⟩,⟨Z1156,Z2021,Z2948,Z3928⟩⟩,⟨⟨⟨Z336,Z4061,Z336,Z336⟩,(R u32 Z1401 32),Z2252,Z3439⟩,⟨⟨(R u79 (R u69 Z659 69) 79),Z4152,(R u79 (R u69 Z659 69) 79),(R u79 (R u69 Z659 69) 79)⟩,(R (R u32 Z1630 32) u64 64),Z2513,Z3686⟩,⟨(R (R Z967 u67 67) u81 81),(R u69 Z1882 69),(R Z2751 u125 125),Z3849⟩,⟨Z1212,Z2076,Z2990,Z3949⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4104,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1447,Z2307,Z3506⟩,⟨Z723,(R u98 Z1742 98),Z2598,Z3741⟩,⟨(R u82 Z1011 82),(R u98 Z1932 98),Z2787,Z3879⟩,⟨Z1256,(R u34 Z2122 34),(R (R Z3093 u59 59) u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4029 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1319 82),Z2179,(R u128 Z3217 128)⟩,⟨⟨(R u79 Z545 79),(R Z4124 u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u32 Z1504 32),Z2349,Z3596⟩,⟨(R u79 Z805 79),(R (R Z1796 u67 67) u97 97),Z2670,Z3799⟩,⟨(R u18 Z1087 18),(R Z2006 u111 111),(R u128 Z2905 128),Z3911⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4047,(R u69 Z275 69),(R u69 Z275 69)⟩,Z1369,Z2224,Z3326⟩,⟨⟨Z625,(R Z4140 u112 112),Z625,Z625⟩,(R Z1552 u96 96),Z2446,Z3644⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1839 98),Z2719,Z3829⟩,⟨(R (R Z1177 u95 95) u119 119),Z2029,(R (R Z2961 u123 123) u125 125),Z3933⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4079,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u32 Z1412 32),Z2259,Z3451⟩,⟨⟨Z674,Z4156,Z674,Z674⟩,(R u34 (R u1 Z1666 1) 34),(R (R Z2539 u81 81) u97 97),Z3716⟩,⟨(R u18 Z974 18),(R u69 Z1894 69),Z2756,Z3860⟩,⟨Z1224,Z2088,Z2995,Z3953⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4108,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1469 u61 61),(R (R Z2326 u111 111) u125 125),Z3524⟩,⟨(R (R u79 Z771 79) u95 95),Z1752,(R (R Z2620 u55 55) u59 59),Z3758⟩,⟨(R (R Z1044 u5 5) u23 23),(R u98 Z1943 98),Z2805,Z3883⟩,⟨Z1265,(R u34 Z2132 34),(R u128 Z3110 128),Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4033 u23 23),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u82 Z1329 82),(R Z2195 u59 59),(R u63 Z3246 63)⟩,⟨⟨Z565,Z4128,Z565,Z565⟩,(R u32 Z1512 32),Z2363,Z3616⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),Z2679,Z3805⟩,⟨(R u18 Z1095 18),Z2011,Z2921,Z3915⟩⟩,⟨⟨⟨Z300,Z4053,Z300,Z300⟩,(R (R Z1389 u95 95) u123 123),Z2232,Z3335⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4144,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R u32 Z1607 32),(R Z2456 u64 64),Z3661⟩,⟨(R Z938 u23 23),Z1854,(R (R Z2726 u55 55) u61 61),Z3835⟩,⟨Z1182,Z2043,Z2966,Z3937⟩⟩,⟨⟨⟨Z369,Z4088,Z369,Z369⟩,Z1424,(R Z2274 u112 112),Z3489⟩,⟨⟨Z703,Z4160,Z703,Z703⟩,(R u34 Z1720 34),(R u34 (R u18 Z2560 18) 34),Z3722⟩,⟨(R u18 Z986 18),(R u34 Z1906 34),Z2767,Z3866⟩,⟨(R Z1234 u96 96),Z2096,Z3016,Z3957⟩⟩,⟨⟨⟨Z497,Z4112,Z497,Z497⟩,Z1478,Z2330,Z3553⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1764,(R (R Z2641 u119 119) u123 123),Z3762⟩,⟨Z1053,(R u98 Z1950 98),Z2875,Z3895⟩,⟨(R (R Z1285 u73 73) u81 81),(R u98 Z2148 98),Z3177,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4039,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,Z1341,Z2205,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z590,Z4132,Z590,Z590⟩,Z1532,(R Z2379 u112 112),Z3620⟩,⟨(R u18 Z891 18),(R u34 Z1815 34),Z2690,Z3810⟩,⟨(R u82 Z1113 82),Z2016,(R (R Z2935 u59 59) u61 61),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4057,(R u69 Z329 69),(R u69 Z329 69)⟩,Z1394,Z2240,Z3385⟩,⟨⟨(R u69 Z652 69),Z4148,(R u69 Z652 69),(R u69 Z652 69)⟩,(R u32 Z1620 32),Z2488,Z3680⟩,⟨Z952,(R Z1875 u5 5),Z2745,Z3841⟩,⟨(R u32 Z1200 32),Z2064,Z2972,(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z401,Z4097,Z401,Z401⟩,Z1436,(R Z2297 u61 61),Z3496⟩,⟨⟨Z716,Z4164,Z716,Z716⟩,(R u98 Z1736 98),(R u98 (R u82 Z2586 82) 98),Z3735⟩,⟨(R u82 Z1000 82),(R u34 Z1918 34),Z2779,Z3875⟩,⟨Z1247,(R (R Z2115 u73 73) u97 97),Z3086,(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z512,Z4116,Z512,Z512⟩,(R (R Z1495 u95 95) u125 125),Z2335,Z3575⟩,⟨Z790,Z1769,Z2647,Z3773⟩,⟨Z1064,(R Z1979 u55 55),(R (R Z2883 u55 55) u64 64),Z3901⟩,⟨(R u18 Z1290 18),(R u98 Z2157 98),Z3197,(R Z4020 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R Z4026 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1303 18),Z2170,(R u128 Z3214 128)⟩,⟨⟨Z532,Z4121,Z532,Z532⟩,(R u32 Z1501 32),Z2343,Z3591⟩,⟨(R u32 Z796 32),Z1789,Z2656,Z3789⟩,⟨(R u18 Z1077 18),Z1988,(R u128 Z2902 128),Z3908⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4044,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R Z1364 u59 59),(R (R Z2221 u111 111) u123 123),Z3323⟩,⟨⟨Z615,(R Z4137 u112 112),Z615,Z615⟩,Z1545,(R u63 Z2394 63),Z3639⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),Z2706,Z3826⟩,⟨Z1161,Z2025,Z2958,Z3929⟩⟩,⟨⟨⟨(R u79 (R u69 Z340 69) 79),Z4062,(R u79 (R u69 Z340 69) 79),(R u79 (R u69 Z340 69) 79)⟩,Z1404,Z2253,Z3445⟩,⟨⟨(R u79 Z660 79),Z4153,(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R u32 Z1631 32) u64 64),Z2525,Z3697⟩,⟨(R u18 Z971 18),Z1886,(R (R Z2752 u119 119) u125 125),Z3854⟩,⟨Z1214,Z2077,Z2991,Z3950⟩⟩,⟨⟨⟨(R u1 Z420 1),(R Z4105 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1452,(R (R Z2323 u111 111) u125 125),Z3517⟩,⟨(R u79 Z751 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2615 u55 55) u59 59),Z3745⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),Z2788,Z3880⟩,⟨Z1259,(R u34 Z2125 34),(R (R Z3094 u59 59) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4030 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1322 82),(R Z2191 u59 59),(R u128 Z3218 128)⟩,⟨⟨Z548,Z4125,Z548,Z548⟩,Z1507,Z2354,Z3613⟩,⟨(R u79 Z808 79),Z1799,Z2671,Z3800⟩,⟨(R u18 Z1088 18),(R (R Z2008 u111 111) u119 119),(R Z2908 u119 119),Z3912⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4048,(R u69 Z276 69),(R u69 Z276 69)⟩,Z1370,Z2228,Z3327⟩,⟨⟨Z628,Z4141,Z628,Z628⟩,(R u63 (R u32 Z1557 32) 63),Z2448,Z3649⟩,⟨Z917,(R u98 Z1841 98),(R (R Z2721 u55 55) u61 61),Z3830⟩,⟨(R (R Z1179 u95 95) u119 119),Z2031,(R Z2962 u123 123),Z3934⟩⟩,⟨⟨⟨Z353,Z4081,Z353,Z353⟩,(R u32 Z1413 32),Z2265,Z3456⟩,⟨⟨Z685,Z4157,Z685,Z685⟩,(R u34 (R u1 Z1668 1) 34),Z2541,Z3718⟩,⟨(R u18 Z981 18),(R u69 Z1898 69),Z2757,Z3861⟩,⟨Z1227,Z2089,Z2997,Z3954⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4109,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1470 u61 61),(R Z2327 u125 125),Z3525⟩,⟨(R (R u79 Z772 79) u111 111),Z1754,Z2623,Z3759⟩,⟨(R (R Z1046 u5 5) u23 23),(R u98 Z1944 98),Z2859,Z3884⟩,⟨Z1268,(R u34 Z2134 34),Z3111,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4034,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u82 Z1331 82),(R Z2196 u59 59),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z571,Z4129,Z571,Z571⟩,(R u32 Z1513 32),Z2364,Z3617⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1810 34),Z2680,Z3806⟩,⟨(R u82 Z1103 82),Z2013,Z2922,Z3916⟩⟩,⟨⟨⟨Z307,Z4054,Z307,Z307⟩,(R (R Z1390 u95 95) u123 123),Z2233,Z3337⟩,⟨⟨(R u79 (R u69 Z646 69) 79),Z4145,(R u79 (R u69 Z646 69) 79),(R u79 (R u69 Z646 69) 79)⟩,(R u32 Z1612 32),(R Z2458 u64 64),Z3665⟩,⟨(R Z940 u23 23),Z1855,Z2732,Z3837⟩,⟨(R u32 Z1196 32),Z2044,Z2968,Z3938⟩⟩,⟨⟨⟨Z377,Z4091,Z377,Z377⟩,Z1428,(R Z2275 u112 112),Z3491⟩,⟨⟨Z711,Z4161,Z711,Z711⟩,(R u34 Z1723 34),(R u34 (R u18 Z2561 18) 34),Z3724⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z2768,Z3868⟩,⟨Z1235,Z2102,Z3017,Z3958⟩⟩,⟨⟨⟨Z498,Z4113,Z498,Z498⟩,Z1479,Z2331,Z3559⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1765,(R (R Z2642 u119 119) u123 123),Z3763⟩,⟨(R u69 Z1057 69),Z1955,Z2878,Z3896⟩,⟨(R (R Z1286 u73 73) u81 81),(R u98 Z2151 98),Z3194,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4040,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,Z1343,Z2211,(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩,⟨⟨Z597,(R Z4133 u112 112),Z597,Z597⟩,Z1533,(R Z2381 u112 112),Z3632⟩,⟨(R u18 (R Z900 u2 2) 18),Z1824,Z2696,Z3813⟩,⟨(R u82 Z1115 82),Z2017,(R (R Z2938 u59 59) u61 61),Z3923⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4058,(R u69 Z330 69),(R u69 Z330 69)⟩,(R u32 Z1395 32),Z2241,Z3395⟩,⟨⟨(R u69 Z653 69),Z4149,(R u69 Z653 69),(R u69 Z653 69)⟩,(R u32 Z1623 32),Z2499,Z3682⟩,⟨Z961,(R Z1877 u5 5),(R (R Z2747 u119 119) u125 125),Z3842⟩,⟨(R u32 Z1202 32),Z2065,Z2977,Z3944⟩⟩,⟨⟨⟨Z402,Z4099,Z402,Z402⟩,Z1440,(R Z2299 u61 61),Z3498⟩,⟨⟨Z719,Z4165,Z719,Z719⟩,(R u98 Z1737 98),(R u98 (R u82 Z2587 82) 98),Z3737⟩,⟨(R u82 Z1007 82),(R u34 Z1922 34),Z2781,Z3876⟩,⟨Z1248,(R (R Z2116 u73 73) u97 97),Z3087,Z3983⟩⟩,⟨⟨⟨Z516,Z4117,Z516,Z516⟩,(R (R Z1496 u95 95) u125 125),Z2337,Z3577⟩,⟨(R u32 Z791 32),Z1770,Z2652,Z3774⟩,⟨(R u69 Z1065 69),(R Z1982 u55 55),(R (R Z2884 u55 55) u64 64),Z3902⟩,⟨(R u18 Z1293 18),(R u98 Z2160 98),(R (R Z3198 u61 61) u64 64),(R Z4022 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),(R Z4027 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1306 18),Z2172,(R u128 Z3215 128)⟩,⟨⟨(R Z533 u15 15),Z4122,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u32 Z1502 32),Z2344,Z3594⟩,⟨(R u32 Z797 32),(R (R Z1794 u67 67) u97 97),Z2664,Z3791⟩,⟨(R u18 Z1081 18),Z1997,(R u128 Z2903 128),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4045,(R u69 Z244 69),(R u69 Z244 69)⟩,(R Z1366 u59 59),(R (R Z2222 u111 111) u123 123),Z3324⟩,⟨⟨Z616,(R Z4138 u112 112),Z616,Z616⟩,Z1546,(R u63 Z2396 63),Z3641⟩,⟨(R u82 Z912 82),(R u98 Z1836 98),Z2707,Z3827⟩,⟨Z1167,Z2026,(R (R Z2959 u123 123) u125 125),Z3930⟩⟩,⟨⟨⟨(R u79 (R u69 Z341 69) 79),Z4063,(R u79 (R u69 Z341 69) 79),(R u79 (R u69 Z341 69) 79)⟩,(R u32 Z1406 32),Z2257,Z3446⟩,⟨⟨(R u69 Z664 69),Z4154,(R u69 Z664 69),(R u69 Z664 69)⟩,(R (R u32 Z1632 32) u64 64),(R (R Z2537 u81 81) u97 97),Z3703⟩,⟨(R u18 Z972 18),Z1892,Z2753,Z3858⟩,⟨Z1215,Z2080,Z2992,Z3951⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4106,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1455,(R Z2324 u111 111),Z3519⟩,⟨(R u79 Z752 79),Z1746,(R (R Z2616 u55 55) u59 59),Z3749⟩,⟨Z1023,(R u98 Z1937 98),Z2789,Z3881⟩,⟨Z1260,(R u34 Z2128 34),(R (R Z3096 u59 59) u64 64),(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4031 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1323 82),Z2192,Z3222⟩,⟨⟨(R u79 Z557 79),Z4126,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1509,Z2361,Z3614⟩,⟨Z814,(R u34 Z1800 34),Z2673,Z3801⟩,⟨(R u18 Z1089 18),(R (R Z2009 u111 111) u119 119),Z2912,Z3913⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4049,(R u69 Z281 69),(R u69 Z281 69)⟩,Z1375,Z2229,Z3328⟩,⟨⟨Z637,Z4142,Z637,Z637⟩,(R u63 (R u32 Z1560 32) 63),Z2450,Z3651⟩,⟨Z926,Z1850,(R (R Z2722 u55 55) u61 61),Z3831⟩,⟨(R (R Z1180 u95 95) u119 119),Z2040,(R (R Z2964 u123 123) u125 125),Z3935⟩⟩,⟨⟨⟨Z361,Z4083,Z361,Z361⟩,Z1418,Z2269,Z3458⟩,⟨⟨Z694,Z4158,Z694,Z694⟩,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3719⟩,⟨(R u18 Z983 18),(R Z1899 u97 97),Z2761,Z3862⟩,⟨(R Z1232 u96 96),Z2091,Z2998,Z3955⟩⟩,⟨⟨⟨Z460,Z4110,Z460,Z460⟩,(R Z1471 u61 61),(R (R Z2328 u111 111) u125 125),Z3546⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1756,Z2630,Z3760⟩,⟨Z1051,(R u98 Z1948 98),Z2871,Z3885⟩,⟨Z1274,(R u34 Z2137 34),(R u128 Z3115 128),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4036,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u82 Z1332 82),Z2198,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z581,Z4130,Z581,Z581⟩,(R u32 Z1515 32),Z2365,Z3618⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),Z2681,Z3808⟩,⟨(R u82 Z1107 82),Z2014,(R (R Z2933 u59 59) u61 61),Z3917⟩⟩,⟨⟨⟨(R (R (R Z321 u5 5) u15 15) u23 23),Z4055,(R (R (R Z321 u5 5) u15 15) u23 23),(R (R (R Z321 u5 5) u15 15) u23 23)⟩,(R (R Z1392 u95 95) u123 123),Z2235,Z3339⟩,⟨⟨(R u79 Z647 79),Z4146,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u32 Z1617 32),(R Z2459 u64 64),Z3670⟩,⟨Z948,Z1866,Z2733,Z3839⟩,⟨(R u32 Z1197 32),Z2047,Z2969,Z3939⟩⟩,⟨⟨⟨Z399,Z4093,Z399,Z399⟩,Z1429,Z2276,Z3493⟩,⟨⟨Z712,Z4162,Z712,Z712⟩,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2577 82) 98),Z3726⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),Z2776,Z3873⟩,⟨Z1236,(R (R Z2112 u73 73) u97 97),Z3071,Z3959⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z4114,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1490,Z2332,Z3561⟩,⟨Z777,Z1766,(R (R Z2645 u119 119) u123 123),Z3764⟩,⟨Z1058,Z1958,(R (R Z2880 u55 55) u64 64),Z3898⟩,⟨(R (R Z1287 u73 73) u81 81),(R u98 Z2152 98),Z3195,(R Z4017 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R Z4041 u112 112),(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,Z1346,(R (R Z2217 u111 111) u123 123),Z3317⟩,⟨⟨Z598,(R Z4134 u112 112),Z598,Z598⟩,Z1534,(R u63 Z2385 63),Z3633⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),Z2697,Z3816⟩,⟨(R u82 Z1120 82),Z2019,Z2946,Z3924⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4059,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u32 Z1399 32),Z2242,Z3417⟩,⟨⟨Z654,Z4150,Z654,Z654⟩,(R (R u32 Z1628 32) u64 64),Z2511,Z3683⟩,⟨(R (R Z964 u67 67) u81 81),Z1880,(R (R Z2748 u119 119) u125 125),Z3847⟩,⟨(R Z1205 u23 23),Z2067,Z2978,Z3945⟩⟩,⟨⟨⟨Z403,Z4101,Z403,Z403⟩,(R Z1441 u96 96),(R Z2300 u61 61),Z3503⟩,⟨⟨Z720,Z4166,Z720,Z720⟩,(R u98 Z1739 98),Z2594,Z3738⟩,⟨(R u82 Z1009 82),(R u34 Z1924 34),Z2782,Z3877⟩,⟨Z1251,Z2117,Z3091,Z3985⟩⟩,⟨⟨⟨Z521,Z4118,Z521,Z521⟩,(R (R Z1497 u95 95) u125 125),Z2339,Z3579⟩,⟨(R u32 Z793 32),Z1777,Z2653,Z3784⟩,⟨(R u69 Z1069 69),(R Z1983 u55 55),(R u128 Z2899 128),Z3904⟩,⟨(R u18 Z1297 18),(R u98 Z2161 98),(R (R Z3199 u61 61) u64 64),(R Z4023 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),(R Z4028 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1316 82),Z2174,(R u128 Z3216 128)⟩,⟨⟨(R u79 Z544 79),Z4123,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u32 Z1503 32),Z2345,Z3595⟩,⟨(R u79 Z804 79),(R (R Z1795 u67 67) u97 97),Z2665,Z3794⟩,⟨(R u18 Z1083 18),(R (R Z2005 u111 111) u119 119),Z2904,Z3910⟩⟩,⟨⟨⟨Z247,Z4046,Z247,Z247⟩,(R Z1367 u59 59),Z2223,Z3325⟩,⟨⟨Z618,(R Z4139 u112 112),Z618,Z618⟩,(R Z1548 u96 96),(R u63 Z2399 63),Z3642⟩,⟨(R u82 Z914 82),(R u98 Z1837 98),Z2710,Z3828⟩,⟨(R Z1176 u95 95),Z2028,(R (R Z2960 u123 123) u125 125),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u69 Z342 69),Z4064,(R u69 Z342 69),(R u69 Z342 69)⟩,(R u32 Z1407 32),Z2258,Z3449⟩,⟨⟨Z671,Z4155,Z671,Z671⟩,(R u34 (R u1 Z1663 1) 34),(R (R Z2538 u81 81) u97 97),Z3706⟩,⟨(R u18 Z973 18),(R u69 Z1893 69),Z2755,Z3859⟩,⟨Z1218,Z2086,Z2994,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4107,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1464,(R (R Z2325 u111 111) u125 125),Z3521⟩,⟨(R u79 Z761 79),Z1751,(R (R Z2619 u55 55) u59 59),Z3756⟩,⟨Z1032,(R u98 Z1942 98),Z2804,Z3882⟩,⟨Z1262,(R u34 Z2131 34),(R u128 Z3108 128),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4032 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1325 82),(R Z2193 u59 59),(R Z3228 u125 125)⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4127,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1510,Z2362,Z3615⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1801 34),Z2678,Z3803⟩,⟨(R u18 Z1094 18),(R (R Z2010 u111 111) u119 119),Z2920,Z3914⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4051,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1381,Z2230,Z3333⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4143,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R u63 Z1566 63),Z2453,Z3654⟩,⟨Z937,Z1852,(R (R Z2724 u55 55) u61 61),Z3833⟩,⟨(R (R Z1181 u95 95) u119 119),Z2041,Z2965,Z3936⟩⟩,⟨⟨⟨Z362,(R Z4085 u112 112),Z362,Z362⟩,Z1423,(R Z2271 u112 112),Z3488⟩,⟨⟨Z695,Z4159,Z695,Z695⟩,(R u34 Z1719 34),(R u34 (R u18 Z2557 18) 34),Z3721⟩,⟨(R u18 Z985 18),Z1905,Z2762,Z3863⟩,⟨(R Z1233 u96 96),Z2093,Z3001,Z3956⟩⟩,⟨⟨⟨(R Z483 u2 2),Z4111,(R Z483 u2 2),(R Z483 u2 2)⟩,(R Z1473 u61 61),Z2329,Z3547⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1763,Z2636,Z3761⟩,⟨(R u69 Z1052 69),(R u98 Z1949 98),Z2872,Z3886⟩,⟨(R (R Z1282 u73 73) u81 81),(R u98 Z2145 98),(R Z3121 u123 123),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4038,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1337,Z2200,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z588,Z4131,Z588,Z588⟩,(R u32 Z1516 32),(R Z2376 u112 112),Z3619⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1813 34),Z2682,Z3809⟩,⟨(R u82 Z1109 82),Z2015,(R (R Z2934 u59 59) u61 61),Z3918⟩⟩,⟨⟨⟨(R u79 (R u69 Z328 69) 79),(R Z4056 u112 112),(R u79 (R u69 Z328 69) 79),(R u79 (R u69 Z328 69) 79)⟩,(R (R Z1393 u95 95) u123 123),Z2236,Z3341⟩,⟨⟨(R u79 Z648 79),Z4147,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u32 Z1618 32),(R Z2460 u64 64),Z3671⟩,⟨Z950,(R Z1874 u5 5),Z2736,Z3840⟩,⟨(R u32 Z1199 32),(R Z2063 u112 112),Z2971,Z3941⟩⟩,⟨⟨⟨Z400,Z4095,Z400,Z400⟩,Z1430,Z2281,Z3495⟩,⟨⟨Z713,Z4163,Z713,Z713⟩,(R u98 Z1735 98),(R u98 (R u82 Z2583 82) 98),Z3733⟩,⟨(R u82 Z999 82),(R u34 Z1916 34),Z2778,Z3874⟩,⟨Z1242,(R (R Z2114 u73 73) u97 97),Z3085,Z3960⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),(R Z4115 u112 112),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R Z1494 u95 95),Z2333,Z3572⟩,⟨(R u32 Z789 32),Z1768,(R (R Z2646 u119 119) u123 123),Z3765⟩,⟨(R u69 Z1063 69),Z1959,(R (R Z2881 u55 55) u64 64),(R Z3900 u23 23)⟩,⟨Z1288,(R u98 Z2154 98),Z3196,(R Z4018 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4042,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1349,(R (R Z2219 u111 111) u123 123),Z3318⟩,⟨⟨Z599,(R Z4135 u112 112),Z599,Z599⟩,Z1535,(R u63 Z2388 63),Z3635⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),Z2699,Z3817⟩,⟨(R u82 Z1121 82),Z2020,Z2947,Z3926⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4060,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u32 Z1400 32),Z2247,Z3427⟩,⟨⟨(R u79 (R u69 Z658 69) 79),Z4151,(R u79 (R u69 Z658 69) 79),(R u79 (R u69 Z658 69) 79)⟩,(R (R u32 Z1629 32) u64 64),Z2512,Z3684⟩,⟨(R (R Z966 u67 67) u81 81),Z1881,(R (R Z2750 u119 119) u125 125),Z3848⟩,⟨Z1211,Z2070,Z2989,Z3947⟩⟩,⟨⟨⟨Z405,Z4103,Z405,Z405⟩,(R Z1446 u96 96),(R Z2302 u61 61),Z3505⟩,⟨⟨Z722,Z4167,Z722,Z722⟩,(R u98 Z1740 98),Z2597,Z3739⟩,⟨(R u82 Z1010 82),Z1929,Z2783,Z3878⟩,⟨Z1254,(R u34 Z2119 34),(R (R Z3092 u59 59) u64 64),Z3993⟩⟩,⟨⟨⟨Z522,Z4119,Z522,Z522⟩,(R (R Z1499 u95 95) u125 125),Z2341,Z3582⟩,⟨(R u32 Z794 32),Z1778,Z2654,Z3786⟩,⟨(R Z1071 u81 81),(R Z1984 u55 55),(R u128 Z2900 128),Z3906⟩,⟨(R u18 Z1299 18),(R u98 Z2163 98),(R (R Z3200 u61 61) u64 64),(R Z4024 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
