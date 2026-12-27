import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128657893703776) (lf 90119) (lf 90119)) (lf 7315365933) (lf 53331750412305) (lf 136905641074869)) (node (lf 96216999387275) (lf 133602945179827) (lf 14430134471) (lf 3309867)) (node (lf 963870386017198214) (lf 1116994424494424216) (lf 6376087639) (lf 3457383)) (node (lf 30239724199943) (lf 1646791) (lf 1630361895557480490) (lf 119856968712216))) (node (node (lf 10134610055) (lf 1360113478899417102) (lf 132506252353741) (lf 1990843)) (node (lf 6493974569610265067656) (lf 16443154611) (lf 16711950537) (lf 3473723)) (node (lf 10404368996933625331722) (lf 4094124077) (lf 63229100089443) (lf 3457393)) (node (lf 1035923583082487942) (lf 120410282221707) (lf 132507057873101) (lf 136349911810076))) (node (node (lf 2885902347) (lf 7583703087) (lf 12470404365078758055954) (lf 3227907)) (node (lf 12013723795) (lf 101717107957911) (lf 14832853195) (lf 3162439)) (node (lf 8117414157133615939732) (lf 175925887434784) (lf 1044962122311188646) (lf 3473785)) (node (lf 12416524425) (lf 14832738507) (lf 132506990739664) (lf 119858981978166))) (node (node (lf 95117487743115) (lf 1080961229026328744) (lf 7852499029) (lf 3293467)) (node (lf 1237015) (lf 66524279136281) (lf 6510321741) (lf 3391835)) (node (lf 88521223381137) (lf 118211393167559) (lf 132506789404841) (lf 3539327)) (node (lf 129204361732267) (lf 12322848423588720623630) (lf 16309313747) (lf 123159127523406)))) (node (node (node (node (lf 1204359) (lf 128658296356966) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 53331750363153) (lf 2039929)) (node (lf 113811198713999) (lf 133603213631667) (lf 15101255893) (lf 3457327)) (node (lf 10268893333) (lf 1414163272303001642) (lf 53332555735073) (lf 3309929)) (node (lf 10847144907794660253702) (lf 15638077641) (lf 15772442795) (lf 131951596797976))) (node (node (lf 13355901063) (lf 97318524510351) (lf 123709085524113) (lf 133056612221114)) (node (lf 7674638256168252850312) (lf 12685058197) (lf 1117015867253227720) (lf 3375425)) (node (lf 120407060603019) (lf 4094124061) (lf 133606435250403) (lf 3391859)) (node (lf 3825541159) (lf 129206509461643) (lf 130307833036972) (lf 1687630))) (node (node (lf 10403029131) (lf 3288670225) (lf 133605092925651) (lf 3449251)) (node (lf 14161436819) (lf 101167352135846) (lf 14698504347) (lf 3457359)) (node (lf 1318945) (lf 1679561) (lf 66528037642343) (lf 3375485)) (node (lf 32438747504683) (lf 15906513101) (lf 132506722107568) (lf 131953610063926))) (node (node (lf 112710479126669) (lf 1466419) (lf 2007253) (lf 3293473)) (node (lf 47832446984199) (lf 8120639513) (lf 6241755165) (lf 3375457)) (node (lf 88521156264080) (lf 127008023109831) (lf 136905372803241) (lf 100065222246416)) (node (lf 129204361715851) (lf 114912858267791) (lf 1099011914909499570) (lf 136353267253326)))) (node (node (node (node (lf 1543626759) (lf 131957099724906) (lf 1543626759) (lf 1543626759)) (lf 12684992653) (lf 132505178595533) (lf 206716307144760)) (node (lf 927820697673220230) (lf 1482805) (lf 16711950551) (lf 3309875)) (node (lf 10268876937) (lf 12685107379) (lf 1585320401457250336) (lf 3441003)) (node (lf 127005338443943) (lf 58829174317131) (lf 1941613) (lf 100066027552796))) (node (node (lf 92919001325703) (lf 792729753094504590) (lf 8855446076609772716176) (lf 208914994790492)) (node (lf 3422740499) (lf 1499191) (lf 52233044189267) (lf 3506497)) (node (lf 981886983818403978) (lf 103916399665309) (lf 1892455) (lf 3539315)) (node (lf 7046897705) (lf 1679437) (lf 62129722499121) (lf 1884262))) (node (node (lf 11476787339) (lf 97318524526737) (lf 120410953375891) (lf 3383707)) (node (lf 99516071190675) (lf 100617260679318) (lf 53332555817037) (lf 3162451)) (node (lf 2214830097) (lf 1630279) (lf 66527500754985) (lf 3506557)) (node (lf 58827831894059) (lf 15906480269) (lf 64329148555315) (lf 123157785346106))) (node (node (lf 918828891648401546) (lf 32439284424723) (lf 1761367) (lf 3227941)) (node (lf 100615582834823) (lf 136901614297257) (lf 121510733389981) (lf 3514795)) (node (lf 1417385) (lf 963883583378350214) (lf 1117020816129196200) (lf 126453501706256)) (node (lf 1053937981860438154) (lf 114363102478478) (lf 66528306159669) (lf 128657222615126)))) (node (node (node (node (lf 4764917767) (lf 136355548954736) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 114912858284177) (lf 16712016057)) (node (lf 114908697059469) (lf 7852204085) (lf 16711868569) (lf 3424567)) (node (lf 50031738724379) (lf 12550758555) (lf 123709890896033) (lf 3309933)) (node (lf 127005875364007) (lf 12175328513094859710474) (lf 7315742765) (lf 123155772080156))) (node (node (lf 1138699) (lf 1450033) (lf 63228026200147) (lf 3129438)) (node (lf 5570453523) (lf 1396146674501828630) (lf 12765570287955625000986) (lf 3195205)) (node (lf 85837127663781805736280076) (lf 4094107681) (lf 1612345298024710182) (lf 3375481)) (node (lf 15637749927) (lf 6241787981) (lf 1657386792527724592) (lf 2031736))) (node (node (lf 13624500363) (lf 132503030849681) (lf 981902380739747986) (lf 3293463)) (node (lf 117108525703317) (lf 3825655849) (lf 6241869901) (lf 3424599)) (node (lf 53328528744465) (lf 56630151012359) (lf 13282196222757367775272) (lf 3408255)) (node (lf 10994736874783114616842) (lf 44535523106831) (lf 1666395641519685682) (lf 133053390143546))) (node (node (lf 43433863553039) (lf 11289668611578937106450) (lf 1540282755446358038) (lf 3211559)) (node (lf 118209782145159) (lf 833265998702641304) (lf 995415378645057692) (lf 3342691)) (node (lf 1368103) (lf 5436416071) (lf 59930564976683) (lf 1245208)) (node (lf 4094009387) (lf 62127843434573) (lf 8121131061) (lf 126458467762266))))) (node (node (node (node (node (lf 155659) (lf 131956428636256) (lf 155659) (lf 155659)) (lf 11879686315) (lf 62127843434513) (lf 136355885498580)) (node (lf 113809185431691) (lf 102816485367955) (lf 14430134423) (lf 3359023)) (node (lf 963870385950048390) (lf 1531963) (lf 6376087631) (lf 3506535)) (node (lf 56628540203047) (lf 15638012103) (lf 15906726091) (lf 123155503644696))) (node (node (lf 11208351879) (lf 1360113478899384334) (lf 123709085556881) (lf 1925339)) (node (lf 7674566190327676371080) (lf 12685090997) (lf 15101141145) (lf 3506491)) (node (lf 102814874558611) (lf 4094124061) (lf 194620672491619) (lf 3482023)) (node (lf 1035927981128999046) (lf 129206375243915) (lf 132507057873069) (lf 1425454))) (node (node (lf 5033385995) (lf 62125695688721) (lf 12470512451469814947858) (lf 3260675)) (node (lf 14161207443) (lf 101717107859607) (lf 14832853147) (lf 3211591)) (node (lf 8117414157133615939724) (lf 175925887369248) (lf 127558852591782) (lf 3539321)) (node (lf 15637881001) (lf 15906480331) (lf 132506990739632) (lf 123157516910646))) (node (node (lf 112709673787531) (lf 1080961229026328720) (lf 1745107) (lf 3522845)) (node (lf 47830433718279) (lf 3825639449) (lf 53332555702301) (lf 3490139)) (node (lf 123705863938201) (lf 127007486189767) (lf 136904835915977) (lf 85771570872336)) (node (lf 102815948431499) (lf 12322848423588720590862) (lf 16309313715) (lf 126457662455886)))) (node (node (node (node (lf 1204363) (lf 131956831289446) (lf 1204363) (lf 1204363)) (lf 12685025453) (lf 62128917192721) (lf 66528306077753)) (node (lf 113811198697611) (lf 133602945163411) (lf 16711868629) (lf 3522863)) (node (lf 10805780631) (lf 1414163272303001626) (lf 1585320401457348688) (lf 3342697)) (node (lf 10847144912192706764806) (lf 1908937) (lf 129207851638955) (lf 133051108442136))) (node (node (lf 13356032135) (lf 97318524477583) (lf 132505178546321) (lf 7852630109)) (node (lf 7674638256168252833928) (lf 16443220149) (lf 1008923978503880856) (lf 3408193)) (node (lf 120409073868947) (lf 499765) (lf 15705358563) (lf 3424627)) (node (lf 7046766631) (lf 1053955576194228362) (lf 131957301805228) (lf 1753174))) (node (node (lf 11476770955) (lf 7583703081) (lf 120410819158163) (lf 3482023)) (node (lf 7748434236364146507923) (lf 101167352135830) (lf 990912328639266970) (lf 3490127)) (node (lf 18143888220177) (lf 1745097) (lf 62129454243913) (lf 3391869)) (node (lf 58827026571307) (lf 14027432077) (lf 1085497268139327664) (lf 136351656640566))) (node (node (lf 112711552868493) (lf 32439284441139) (lf 1745045) (lf 3326241)) (node (lf 10256632912558071889926) (lf 101717107974297) (lf 123709890978005) (lf 3408225)) (node (lf 123156108083344) (lf 118211393151111) (lf 136904835670185) (lf 102264245534736)) (node (lf 129205167022219) (lf 113813078204559) (lf 2007157) (lf 119861129461846)))) (node (node (node (node (lf 2617368583) (lf 133056611369066) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 114912858316945) (lf 206716307046456)) (node (lf 927837190347636870) (lf 3825639475) (lf 15101255833) (lf 3326259)) (node (lf 12416458905) (lf 12685107371) (lf 1585320401323032608) (lf 3457387)) (node (lf 100616656707719) (lf 58829979639883) (lf 7584194667) (lf 102265050841116))) (node (node (lf 92919001391241) (lf 96768768688270) (lf 1728595) (lf 208914994790460)) (node (lf 5570224147) (lf 31339772796967) (lf 52233044189211) (lf 3522881)) (node (lf 981886983751221386) (lf 103916399599773) (lf 1612345848116297798) (lf 3309941)) (node (lf 11879653543) (lf 5436448843) (lf 62129454063665) (lf 1917034))) (node (node (lf 13624270987) (lf 132503030849709) (lf 133605092909203) (lf 3211535)) (node (lf 99516339626131) (lf 1515577) (lf 6510321755) (lf 3293523)) (node (lf 53328528777233) (lf 47834058006599) (lf 66528037642313) (lf 3539325)) (node (lf 58827026554891) (lf 8707854109071898132620) (lf 64329148424243) (lf 126456320278586))) (node (node (lf 918828892453707914) (lf 63225878470707) (lf 52232641470535) (lf 3309861)) (node (lf 118207768879239) (lf 136901614297241) (lf 123709890928797) (lf 3539297)) (node (lf 1482921) (lf 1035941177416278150) (lf 1117024664621220008) (lf 128652524994576)) (node (lf 1053944578930204810) (lf 114363102445710) (lf 7852679253) (lf 133055269191766)))) (node (node (node (lf 4765048839) (lf 26941189349415) (lf 132506252353743) (lf 136905574121656)) (node (lf 97317584773263) (lf 12416622771) (lf 16711950549) (lf 3522871)) (node (lf 50031738707987) (lf 846779546229620890) (lf 15101206689) (lf 3285391)) (node (lf 127005338427527) (lf 120410416455883) (lf 7584194637) (lf 126454307012636))) (node (node (lf 1812062219) (lf 3288719405) (lf 63228026216531) (lf 3162371)) (node (lf 10403094675) (lf 1396146674501730326) (lf 12765570287955624935450) (lf 3227973)) (node (lf 121508719730843) (lf 4094042145) (lf 128108608413863) (lf 3408249)) (node (lf 12416589993) (lf 7315529805) (lf 1657386792259289136) (lf 131953073193006))) (node (node (lf 7453250302387237781643) (lf 132503030833297) (lf 1089988771796639890) (lf 3162395)) (node (lf 117110136348821) (lf 3825655833) (lf 6241869853) (lf 3490135)) (node (lf 6509830169) (lf 56630687883271) (lf 13282196226605859799080) (lf 3441023)) (node (lf 10994736881380184383498) (lf 52232104534087) (lf 1666395090623021106) (lf 136351925076026))) (node (node (lf 43433863536651) (lf 11289920813158069854226) (lf 1540278906820018198) (lf 3309863)) (node (lf 819738705199775878) (lf 1116994424628740264) (lf 6510338139) (lf 3359079)) (node (lf 30239724216359) (lf 7047028807) (lf 1630362445917470794) (lf 100065759117336)) (node (lf 7315234859) (lf 53331750412361) (lf 13724918087124272185396) (lf 133055537627226))))) (node (node (node (node (node (lf 141838208024582) (lf 133055940280416) (lf 141838208024582) (lf 141838208024582)) (lf 12684992683) (lf 62128917192781) (lf 134706416484532)) (node (lf 96216999387271) (lf 133602810945683) (lf 14430036119) (lf 3408175)) (node (lf 1253401) (lf 33539064487979) (lf 6376054863) (lf 3539303)) (node (lf 56628003266567) (lf 13490512009) (lf 15906726059) (lf 126454038577176))) (node (node (lf 13355835527) (lf 1360112928808026126) (lf 132505178579089) (lf 1925307)) (node (lf 7674638247921714299016) (lf 12416622741) (lf 16711950489) (lf 3522875)) (node (lf 120407060603027) (lf 499771) (lf 194621209362531) (lf 3506545)) (node (lf 1035927981531652230) (lf 129207314800843) (lf 132507057627309) (lf 1490998))) (node (node (lf 5033517067) (lf 3288702993) (lf 12470512453668838203410) (lf 3293443)) (node (lf 12013756563) (lf 100617327796375) (lf 14698569931) (lf 3162443)) (node (lf 8117414155484147122316) (lf 175925618933792) (lf 127008761233574) (lf 3187075)) (node (lf 8560118009301034123400) (lf 13758980237) (lf 1085497268139327664) (lf 126456051843126))) (node (node (lf 112710479093899) (lf 1080961229026295952) (lf 14832804051) (lf 3178785)) (node (lf 47832447000599) (lf 8120639541) (lf 6510321693) (lf 3539291)) (node (lf 123705863938193) (lf 113812943986823) (lf 136904835915945) (lf 1179664)) (node (lf 102816082649227) (lf 12322848423038629232654) (lf 16309182643) (lf 128656685744206)))) (node (node (node (node (lf 9799024774) (lf 133056342933606) (lf 9799024774) (lf 9799024774)) (lf 11879686285) (lf 101553310987325458780586000) (lf 206716307144808)) (node (lf 113811198697607) (lf 1089971177462849682) (lf 14430150809) (lf 3211569)) (node (lf 10268893321) (lf 1414163272302936090) (lf 1585320401457348640) (lf 3359083)) (node (lf 100617059377319) (lf 1646729) (lf 15772246187) (lf 136349643374616))) (node (node (lf 7305658333200028598407) (lf 96218744414351) (lf 132506252353681) (lf 7852630077)) (node (lf 1204243) (lf 16443154581) (lf 1117010369560772760) (lf 3440961)) (node (lf 120409073868939) (lf 499757) (lf 16242229475) (lf 3473779)) (node (lf 3825606697) (lf 1053962173263995018) (lf 1974385) (lf 1785946))) (node (node (lf 13624254603) (lf 7583703057) (lf 133604958691475) (lf 3514795)) (node (lf 46732801187861) (lf 828762948696850582) (lf 1810525) (lf 3539279)) (node (lf 2214830105) (lf 1745101) (lf 62129454243881) (lf 3416479)) (node (lf 58827831877675) (lf 15906611405) (lf 1990771) (lf 113262180548666))) (node (node (lf 112711552966797) (lf 63225610018867) (lf 16443482325) (lf 3178789)) (node (lf 100615582834835) (lf 136901614297269) (lf 123709890977997) (lf 3440993)) (node (lf 434217) (lf 127007486173319) (lf 1117024664621465800) (lf 119856431841296)) (node (lf 837765199746654346) (lf 114363102478534) (lf 8121131123) (lf 123159664394326)))) (node (node (node (node (lf 4764852231) (lf 136355146301546) (lf 4764852231) (lf 4764852231)) (lf 15906218125) (lf 123709085573321) (lf 16712114409)) (node (lf 1187857) (lf 7852171315) (lf 16711868617) (lf 3359031)) (node (lf 6789122479188201341064) (lf 12685107355) (lf 15101305041) (lf 3506539)) (node (lf 127005875314855) (lf 58829174300683) (lf 62129722712109) (lf 113260167282716))) (node (node (lf 110511187435657) (lf 96768768655502) (lf 50033618231379) (lf 208914994659388)) (node (lf 3422773267) (lf 31339772796951) (lf 51133398278171) (lf 3547567)) (node (lf 1286173) (lf 103916332548268) (lf 1612345848116297766) (lf 3342709)) (node (lf 12416524455) (lf 6241755211) (lf 1657386792527921232) (lf 1966192))) (node (node (lf 11476885643) (lf 97318524493969) (lf 133605361344659) (lf 3211543)) (node (lf 117108525670547) (lf 3825655861) (lf 53332555816989) (lf 3359063)) (node (lf 6509830173) (lf 56630687899719) (lf 66528037642281) (lf 3359103)) (node (lf 58827831861259) (lf 1695823) (lf 1666395641519816786) (lf 128655343566906))) (node (node (lf 918828892453732493) (lf 63225610002451) (lf 52232641470487) (lf 3326245)) (node (lf 118209782161559) (lf 136901614280857) (lf 123709890863261) (lf 3162467)) (node (lf 1482925) (lf 1035945575462789254) (lf 1925227) (lf 131951059927056)) (node (lf 1417261) (lf 113813011087502) (lf 7852679221) (lf 136353804124246)))) (node (node (node (lf 11208302727) (lf 26941189349391) (lf 123709085573265) (lf 1990891)) (node (lf 114910844559501) (lf 12685058227) (lf 15101239449) (lf 3359035)) (node (lf 50031738707979) (lf 1548349) (lf 123709823778976) (lf 3375473)) (node (lf 127005875298439) (lf 129206509478091) (lf 7584194605) (lf 128653330300956))) (node (node (lf 2885804043) (lf 3288719401) (lf 63227757748243) (lf 3187075)) (node (lf 12013707411) (lf 1396146124410372118) (lf 12765570287405265141786) (lf 3293509)) (node (lf 6936696433977169445004) (lf 3825606689) (lf 127558852821190) (lf 3424633)) (node (lf 11879653513) (lf 7315628109) (lf 132507057856689) (lf 102266795671606))) (node (node (lf 1155085) (lf 132503030800529) (lf 1089990970819895442) (lf 3244315)) (node (lf 954848893111279762) (lf 8120639543) (lf 6510321749) (lf 3539287)) (node (lf 6509830161) (lf 12027664488512367419398) (lf 136905372803303) (lf 3473791)) (node (lf 102816082665643) (lf 43435743043599) (lf 16443662563) (lf 117661569302606))) (node (node (lf 43433863536647) (lf 102816619602099) (lf 1540282755446259734) (lf 3162411)) (node (lf 963853893275631750) (lf 1116994424628740248) (lf 6510338135) (lf 3408231)) (node (lf 56628003282983) (lf 7047094345) (lf 1630362445917470762) (lf 102264782405656)) (node (lf 4094042157) (lf 62127843434569) (lf 136905641320661) (lf 136354072559706))))) (node (node (node (node (node (lf 1138823) (lf 136354475212896) (lf 1138823) (lf 1138823)) (lf 11611234445) (lf 62128917192777) (lf 136355885252788)) (node (lf 113809185431687) (lf 102816619585683) (lf 118211594469526) (lf 3440943)) (node (lf 84122774184073) (lf 32439015923739) (lf 1843297) (lf 3211625)) (node (lf 56628540137479) (lf 1712329) (lf 130307900137643) (lf 128653061865496))) (node (node (lf 11208417415) (lf 97318524510375) (lf 132506252353737) (lf 1794235)) (node (lf 7674638256168252850316) (lf 16443187381) (lf 16711753881) (lf 3350935)) (node (lf 102814874558603) (lf 4094124085) (lf 194621209395299) (lf 3359091)) (node (lf 3288670247) (lf 120410416439435) (lf 131957302050988) (lf 1523770))) (node (node (lf 9597722763) (lf 7583703085) (lf 120410953392339) (lf 3350935)) (node (lf 14161240211) (lf 828762948696850582) (lf 14698569883) (lf 3244363)) (node (lf 8117414157133615890572) (lf 178126521466952) (lf 1908841) (lf 3219847)) (node (lf 1400875) (lf 14832771277) (lf 132506990543024) (lf 128655075131446))) (node (node (lf 95118293082253) (lf 1080961228892078224) (lf 1810645) (lf 3244321)) (node (lf 47832446984211) (lf 8120639529) (lf 6241820701) (lf 3318163)) (node (lf 123705863905425) (lf 127008023060679) (lf 136905372803273) (lf 95667175669776)) (node (lf 129205167055019) (lf 114912858300615) (lf 133605898215603) (lf 133054732320846)))) (node (node (node (node (lf 1105927) (lf 136354877866086) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 123709085573325) (lf 1693419988130267192)) (node (lf 783705509597364358) (lf 1089973376486105234) (lf 15101255881) (lf 3162419)) (node (lf 10805780629) (lf 1414162721943142426) (lf 12986944728738600452128) (lf 3391851)) (node (lf 96218610196615) (lf 1663051) (lf 1062978719843958954) (lf 1277980))) (node (node (lf 84122371432583) (lf 96768768688294) (lf 8855378520966094717072) (lf 7852499005)) (node (lf 1812127763) (lf 9002857885867424759956) (lf 1794139) (lf 3473729)) (node (lf 981886983818403986) (lf 499741) (lf 16242262243) (lf 3506547)) (node (lf 7046832169) (lf 1053962173398212746) (lf 62129722695729) (lf 1835104))) (node (node (lf 10403045515) (lf 91882494582086001678942224) (lf 133605361377491) (lf 3547567)) (node (lf 86321931657363) (lf 101167352037526) (lf 53332555817045) (lf 3244369)) (node (lf 53328528777241) (lf 14228750536) (lf 66527500755017) (lf 3441021)) (node (lf 32438747488267) (lf 14832738445) (lf 64329148555347) (lf 119859250413626))) (node (node (lf 774704907479523466) (lf 63225878454323) (lf 14832803989) (lf 3195173)) (node (lf 118207768879251) (lf 101717107875993) (lf 121510733455517) (lf 3490145)) (node (lf 160532187676712) (lf 127008023044231) (lf 1080992019110232232) (lf 123154966773776)) (node (lf 1053944579064430763) (lf 936862535504150670) (lf 66528306159701) (lf 126458199326806)))) (node (node (node (node (lf 2617434119) (lf 133057014022256) (lf 2617434119) (lf 2617434119)) (lf 8707709976289488486540) (lf 132505178595529) (lf 16712114361)) (node (lf 44533509398543) (lf 4094107701) (lf 14430052505) (lf 3408183)) (node (lf 1269787) (lf 12550824107) (lf 15101304993) (lf 3539307)) (node (lf 100617059360903) (lf 12175256455500821782538) (lf 7315742797) (lf 119857237147676))) (node (node (lf 900812294652502150) (lf 96218677297294) (lf 63227757764691) (lf 208914457788476)) (node (lf 5570256915) (lf 1396146674501828646) (lf 12765570287955625001034) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 4094107697) (lf 1612345848116068390) (lf 3252619)) (node (lf 11342766217) (lf 7315497035) (lf 1657386792527921200) (lf 1982578))) (node (node (lf 13624369291) (lf 132503030849705) (lf 1089990970954121427) (lf 3277079)) (node (lf 99516339658901) (lf 66524279136309) (lf 6241869909) (lf 3408215)) (node (lf 2214797329) (lf 56630687948871) (lf 13282160193960348811304) (lf 3383707)) (node (lf 10994520702001000833034) (lf 44535523139655) (lf 1666395641519816754) (lf 131953878499386))) (node (node (lf 1171471) (lf 63225878437907) (lf 1540282755446358086) (lf 3162407)) (node (lf 118209782145171) (lf 136901614182553) (lf 1008927827197329612) (lf 3309923)) (node (lf 12081004712) (lf 1646665) (lf 59930565173323) (lf 136349106503696)) (node (lf 3288703019) (lf 1712209) (lf 8121131093) (lf 123159932829786)))) (node (node (node (lf 13355786375) (lf 1360113478899417126) (lf 132505178595473) (lf 1990875)) (node (lf 114910844690577) (lf 12148170901) (lf 16711852185) (lf 3391803)) (node (lf 10404224881745549475850) (lf 4094124085) (lf 1859683) (lf 3441009)) (node (lf 819750800968704134) (lf 113813212455051) (lf 13429734148749316948012) (lf 131951865233436))) (node (node (lf 5033287691) (lf 3288719377) (lf 63228026183699) (lf 3195139)) (node (lf 10403111059) (lf 101717107957927) (lf 14832853203) (lf 3342661)) (node (lf 8117288054694580748428) (lf 175925887434800) (lf 127558852821158) (lf 3449251)) (node (lf 15637815465) (lf 14027432139) (lf 132506789224625) (lf 113261912113206))) (node (node (lf 86321394720907) (lf 797232803100295312) (lf 6241820755) (lf 3277083)) (node (lf 954862087250813074) (lf 66524279136297) (lf 53332555767837) (lf 3359067)) (node (lf 10625756950164750401552) (lf 12027736546106405347334) (lf 132506789404873) (lf 3506559)) (node (lf 96218878664843) (lf 12322848423588720623686) (lf 16443662515) (lf 119860592590926))) (node (node (lf 9961593089371192508422) (lf 100617462112403) (lf 12617996332616565440534) (lf 3244331)) (node (lf 963870386017198226) (lf 1116994424628641944) (lf 6510338127) (lf 3424615)) (node (lf 56628540153895) (lf 14027399367) (lf 1630362445917274154) (lf 113259898847256)) (node (lf 7315267629) (lf 62128917192783) (lf 136905641320629) (lf 126458870415456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d9e12682410ecd 0x206e1ff84ff07bd 0xfc240ec387069d 0x14ca40fc3f506fe) (w 0x1d5c37d482186a2 0x1a1e39f86868df7 0xfc2411c7570d51 0x209e04488258826)) (q (w 0x1cf2359c64f0d65 0x20ae35688298e7e 0x1c7a416c3450c1e 0xd12417c73d0e7e) (w 0x14a429e4831849a 0x20d624b834e9067 0x1bb241bc7570d05 0x152430646ed8e7e))) (q (q (w 0x20ee3af86389073 0x1d5431c483d8c9a 0x210639c883f8ca2 0x1842421c7570e71) (w 0x1ba239ec6490e7a 0x1d5c3aa48458eae 0x1444423c6390dd2 0x212e37d87389093)) (q (w 0x21362a488390a66 0x1d9234ec7570d39 0x19ca427c7b50816 0xd1c0b786bd0dce) (w 0x214e420861090a3 0x14e4380c64b0e01 0xb2a42bc74110ab 0x210441c4859836a)))) (q (q (q (w 0x217639c860e90b7 0x1a52341c8230d05 0x6e42b948439086 0x20761df881c90bf) (w 0x1d5c38e486187e6 0x16ec432c75510c7 0xeb2433c5490c72 0x10641a748698692)) (q (w 0xa2c165486b8826 0x79c11b486d81da 0x21c60c1821e90df 0x87c439c8370e39) (w 0x21de120834490eb 0x21e631c864f0ec1 0x21ee3d181e70f4d 0x1eb2430c86107e9))) (q (q (w 0x88243ec7af09f6 0x22063d3887f83a2 0x1d1434748838f46 0x5bc13d866d0d1f) (w 0x221e16e82b6910b 0x22261c1853b0ae1 0x1044445c39f07d9 0x223e192833e911b)) (q (w 0x170a153c2a70c0d 0x16da303c5c90792 0x164c2a48613105e 0x224e231881c9123) (w 0x14fa44ac7370d75 0x1d3437548978332 0x19443a448998e96 0x227617781149137))))) (q (q (q (q (w 0x1ac444fc6f10ddd 0x1b22451c50f1143 0x1bc436548a58e46 0x192632486988d97) (w 0x229e3a5874d0d55 0x32454c5010f59 0x1b7a455c1250252 0x22be37488ad8eae)) (q (w 0x1a7a326c64d0d45 0x193437146a38e9a 0x22c645587ce8c9b 0x22ce09181270019) (w 0x22b43a448b19162 0x22de20a834e916b 0x22da45cc36907d9 0x1d6c31c48b789da))) (q (q (w 0x21e643c869a8eb7 0x1a2241ac48d1069 0x1abc11188bb8c96 0x4c4005812e917b) (w 0x4c6207834e825f 0x22fe3d485050f55 0x184234ac7570d29 0x1a5435448c19056)) (q (w 0x230e39f86d88d2b 0x1d7236ac7570da9 0x1a2631c86890e46 0x193c34548c58446) (w 0x231e0cc82d08d17 0x201a464c74d0e95 0xb2a465c7c305ba 0x1adc1a348cd85e6)))) (q (q (q (w 0x5bc3238674919f 0x19d627e87ae8c8f 0x144a468c8a10685 0x1d3437048999132) (w 0x1b5e25c86d70dc3 0x234e3db843b0f59 0x23a343c6870d31 0x1a661f983ed00a6)) (q (w 0x14741f683c1069d 0x22a43d548d5881e 0x235e0cc85429153 0x16446cc199046d) (w 0x22c1f983f106ea 0xd0c411875491b7 0x237619788238c72 0x234e313862111a5))) (q (q (w 0x8ba46fc32f0f39 0x106c12985c70412 0x238e2a4853691c3 0x1eca33ac6750f55) (w 0x239e3db88e58a42 0x8ca474c4f1027d 0x15c2475c08b03ca 0x23b62e385c30712)) (q (w 0x177e15085df051d 0xb2a3afc6f10ebd 0x1722477c0ed050e 0x1c82478c3870716) (w 0x136c3fb464b8c96 0xf242d547218f32 0xd2c1a684308b57 0x23d63ab870c91e7)))))) (q (q (q (q (q (w 0x20bc30948f78e72 0xdb41f948f98b6a 0xca40e8830c91f7 0xbfc0b982fc91fb) (w 0xbfe11f834485fb 0xeb2395c73f0e55 0xfcc1fa88ff877e 0x12c02880a09203)) (q (w 0x16dc431870c9207 0x1d5e3ab87268e1b 0x229c1a048638d52 0x23d43a449058c6a) (w 0x1c72484c57b120f 0x1d3434b490b8eae 0x226c39346978e52 0xca42eb86351137))) (q (q (w 0x1ce4309490d84e6 0x164c2a488f8921f 0x2446354834091f3 0x7441128687056d) (w 0x1d1431d468784e6 0x5bc002866d1227 0x74e0e581d3122b 0x1ca248bc5ed0f71)) (q (w 0x1d5c39c47298e9a 0x175c34b82b89233 0x194439c86108d2f 0x210c308491b8e4e) (w 0x246c2ec84750572 0x210e11c85c688eb 0x14e248ec1d10449 0xb7440a491f82f2)))) (q (q (q (w 0x88434183429243 0x18f431d80048d07 0xdfe1bf83748c77 0xfca31ec73d0e9d) (w 0xb8423a473d8052 0x24962f685d89247 0xdfe1fa837f07e1 0x1a12493c20303e5)) (q (w 0xb8447c49298e9a 0xb6c16e878c91f3 0x1a5e13986969257 0x1a92496c417069d) (w 0x17b431a464f8c9e 0x139419486348d4b 0x24c60c18538925f 0x11d2499c3a507e9))) (q (q (w 0x243a23ac2730bda 0x90c2dd490f8a92 0x152430949358816 0x1ebc27f87a8926f) (w 0x24ee43e83a51273 0x24f61a086950571 0x1a84389c7230e25 0x8141058232927f)) (q (w 0x250e0d982329283 0xc324a2c1d10afd 0x251e0e8857f127e 0x15f24a4c74d0e1d) (w 0xfca49fc30d127e 0x193c184494b882e 0x21ce4398220929b 0x1b42387c9290e1d))))) (q (q (q (q (w 0x1104368c6b70e8a 0x1d143624441868e 0x22de27588b68d8b 0x1dd63dd823f0ee9) (w 0x1dd23ddc2190482 0x164c31b47758ece 0xd84244834e9253 0xe041b9494f890e)) (q (w 0x118c1a74373890e 0xfca4a8c48f129e 0x164c2dc49538046 0x1bfe39f86fe92ab) (w 0xfd239fc8590341 0x13c1f8485986d2 0x2566276834e92af 0xe1c4adc467069d))) (q (q (w 0xac1f7495d878e 0xd841f6495f8046 0x171c0df857092c3 0x123c1a749638b82) (w 0xdac24349658912 0x25a6250834e92cf 0xc02421c5911085 0x1c9c2ea496b82e2)) (q (w 0xd3a393c5210ca2 0x13ac4ac496d88ca 0x25be2f6861092b3 0x98e132817104c5) (w 0x15fa132c9090c6d 0x105409849098e26 0x105620d83ec8263 0xb424b8c1b50341)))) (q (q (q (w 0x1d2431b473f8e7e 0x244c35b46518ca2 0x245235bc347000a 0xd3a489c26b04e2) (w 0x74449f4427884e 0x25d61c3851c92e7 0x14324bbc38106e1 0x1bc439248d191a2)) (q (w 0x25e61d283ec8e4b 0x25ee11c82330ee9 0x214a4bec27f0595 0x211c286497f8bda) (w 0x260e37087589303 0x134c4c2c639096e 0x23041a0498789f6 0x26261e685a89183))) (q (q (w 0xc1e2c083070bb5 0x194625b86510dbd 0xda36fc5930af5 0x70400fc01f070a) (w 0x262e2ae85c8870b 0x10341a388950d9d 0x128c24e834e881b 0x8e42a385c88d9f)) (q (w 0xba41a28613112b 0x25a624d8968931b 0x2622213c421084d 0x263e2e485c1041e) (w 0x20741a783c90b1d 0xda4243481d870e 0x264e26984ba9323 0x1a624a1c943046d))))))) (q (q (q (q (q (q (w 0x255a4cac3f30046 0x1d6431c495780ae 0x12e4457850c8eb3 0x20f641e86e2915f) (w 0x16d2377c7250ddd 0xae2392c54b080e 0x1d7431c487990f2 0x1b2636487230ebb)) (q (w 0x1bb4286472387ca 0x17c02d46d98db2 0x6542b0853e8ddb 0x26661fd8510932f) (w 0x1b6a4cdc1b30341 0x26023afc6390ebe 0x1d343ac499d89ca 0x18c43a5c74b0e9b))) (q (q (w 0x64c17782ce933f 0x268e26989809343 0x45235fc6bf068d 0x229c31b49a5805e) (w 0x1d54422850a914f 0x1b6e37886da8eab 0x18e4187864f0ec1 0x20e441785b4908b)) (q (w 0x1ad434d49a78a92 0xfc401283ec8d37 0xdac01083f49353 0xca418549ab92ce) (w 0x26be01483f4935b 0x14724d8c41b1351 0x1a6c15e49b38292 0xfb44d48374936b)))) (q (q (q (w 0x26e61ff85b8936f 0xb2416580270341 0x219643286389377 0xb3a4dec5490a65) (w 0x30c16549bf8376 0x270e0ca853e9383 0xdc235dc6bb068d 0x14f44e2c53f0056)) (q (w 0x27261b68544938f 0x217e29e885f0a89 0xc3434fc74d0d3d 0x272e1ce89b68e9b) (w 0x15ba4e6c34f0262 0x1af41a349cf8372 0x1d563aa86388d7b 0x1b8a368c6d1068d))) (q (q (w 0x1a7c18546e38de2 0x1bc6423850e8d3f 0x211e31c89830971 0xf7a4c1c4670a39) (w 0xd5c40d49d186ae 0x274e2a3860c9037 0xb224eac55d0b81 0x26824ebc2cb004e)) (q (w 0x13ec4c949a181e2 0x268e27d89a29327 0x2352457c4fb115d 0x191400248d58692) (w 0x18fe31f80048c8b 0x12320c6410009 0x19b40b740058c86 0x19b6337816e8c87))))) (q (q (q (q (w 0x5ba337c67102dd 0x1ae41a3416f8ce6 0x18e63b08638868f 0x1bd2331c6b50cc5) (w 0x1d1436046718e8a 0x196e3a2865a8ce7 0x19f233bc7450ced 0x1d1c31f467d8e8a)) (q (w 0x19b63a3866c8c7f 0x19021a3c747068d 0x1cdc33746418e6e 0x1ad639b86ba8cdf) (w 0x1962002c71b0009 0x1b9c33046598dce 0x19a637386688cc3 0x191235cc6e70da5))) (q (q (w 0x1b9c35e46458dce 0x19ae353866a8d77 0x2222349c6a70d25 0x1c46d46a78372) (w 0x1b061a883ec8d7b 0x1722369c39313a1 0x16a410781710ae2 0x26b237ac9630dcf)) (q (w 0x740d0471b8232 0x1cde1918340803b 0x1d162a7855110a1 0x1cfa3a3c97105a1) (w 0x1aa23b0c0090186 0x21942dc4889907e 0x26b60bc82ce91b7 0x16e24e8c39b136d)))) (q (q (q (w 0x14c1d649d9849a 0x27761f983ed13b7 0x17042e4820f0b51 0x2786196864693bf) (w 0x46431b88b50975 0x16d245ac32909b6 0xcbc31b49e390ca 0x279e444834493cb)) (q (w 0x1162453c8a70685 0x1b241f049e98186 0x108c0b2851c8d93 0x1440f8416589ea) (w 0xd14415861293d7 0x170411c854713db 0x5e42a149ef8b8e 0x27ce1a889f18a8e))) (q (q (w 0x263a4fac1cd10a1 0x8e445349f78aba 0x15742e085c90b22 0x236e2c988da914f) (w 0x121a4fcc453090d 0x1d2c31a49fb86de 0x164c1c9865093fb 0x12dc37187028ca3)) (q (w 0x1c0e1c983570a66 0x171a444c8890681 0x8e431b89ff8b22 0x17542bb86309403) (w 0xfca2bbc8c9096e 0xeb4029800706ea 0x1c6c2e984b89407 0x39423c45d38c6a)))))) (q (q (q (q (q (w 0x281e011800c940b 0x1c62384c6bb0e11 0x155a2cfc59f0d76 0x1b7a2abc66d0e0e) (w 0x17b4290883911ee 0x23de2c8858e8e33 0x28262ce859b10a1 0x282e17483251181)) (q (w 0x15744e34a0d8bda 0x28461928822941f 0x174e26d81190ba5 0x121a3b0c0c90ec1) (w 0x151c2e04a13804a 0x26161c98984942b 0x285e2a381790a7d 0x1d5250cc89f0a15))) (q (q (w 0x56c1a0475587fe 0x28762c986309437 0xd9e1b3855f0a79 0x149422186b90ded) (w 0xee41da83de8887 0x11f405984448def 0xf0c1d5444588ee 0xad615a82788757)) (q (w 0x28a50fc0f3090d 0x3e44fd4a21878a 0x289619286329447 0xed61de83b50af5) (w 0x2872513c6470e15 0xcc0e24a1d8bda 0x15141c1853e838b 0x285650a85329453)))) (q (q (q (w 0x32a515c6a90689 0x109c28e4a2d819e 0x28c61c589de945f 0x28ce12582e7111d) (w 0x11da51ac5910b95 0x92c19f4a3786ae 0x17e42fb8a0905ce 0x16d251cc6370c6a)) (q (w 0x12245174a3b8b36 0x28d62a38a34947b 0x28fe1a4855f13bd 0xd3a520c2890591) (w 0x186a521c4f109de 0xd0431a82d30bd6 0x1bcc37586b31192 0x229e45383f70a1e))) (q (q (w 0x766337867f03b1 0x1562453c55d114d 0xac0cf47098e12 0xa3a522c53f0a7a) (w 0x291e16882cf0536 0xd3a524c2d30c35 0x122c1a74a4b8ace 0x158c29e4a4d892a)) (q (w 0x294626e850a949f 0x271e29e8381138d 0x294e253849f069d 0x5da52ac5a10b81) (w 0xc941a04a578376 0x296e192834294b3 0x19f40eb4a5d8d66 0x1cac2ea4a5f8c86))))) (q (q (q (q (w 0xa1c1684a618eb6 0x299619288d094c7 0x295251bc43b146d 0x1d7c51b4a55884e) (w 0x229e19288a68ebf 0x121a51bc387147d 0x19c0504a6781c2 0x149c338864294d3)) (q (w 0x19c61c786c08a4f 0x12da2e9c3290ba5 0x1b5445684770ce2 0x29b62d0834e94d7) (w 0x26da537c3690a79 0x1a32538c3ed0702 0x32127c24f0cda 0x29ce043868d8106))) (q (q (w 0xe6646786c50731 0x1b162b4855d0341 0x175a53ac24b0c8d 0xd7a53bc5f504da) (w 0xd7e23c84770032 0x29e62f683250c69 0x1b0a53dc05107e1 0x91c53a4347868e)) (q (w 0x15440bf85348d87 0x1546159860e82ff 0x2212535c43b14d5 0x1ccc2fd4a758526) (w 0xf044ad47338d76 0x27c64f8861294fb 0x209253fc38307d9 0xf0c2e04825873a)))) (q (q (q (w 0x10442ae88b91503 0x2a161ce83ec9507 0x277a496c4111259 0xd3c543c4170ace) (w 0x2a2e20b89609513 0xfca4e5c3491395 0x276e1b488b913b6 0x12a24f8c9f10575)) (q (w 0x2772546c349069a 0x1b9a547c34906c2 0x2a044ef46e78786 0x1b9e37389629503) (w 0x18744ee838313bd 0x2a4620b83490c3e 0x184a4b6c3c112d9 0xfac26548419082))) (q (q (w 0xdf42994a93890e 0x2a5e0ea8580952b 0x150a4e4c19d1391 0x117254cc19d06da) (w 0x2fc4c84a9b88c6 0xe2c42f4a9d818e 0x1b6c3974a9f8a7a 0x293e1b18a4e8e5f)) (q (w 0xd12550c1b3033d 0x1aa428886130b66 0x1d6c41f889f1052 0xd941f945b39076) (w 0x2a9621d84789547 0x2302553c43b08ed 0x20fc48748c18bda 0x2aa6326830c921f)))))))) (q (q (q (q (q (q (q (w 0xd8c555c4c107d9 0x1c563658714955b 0x1702557c69b0575 0x14f2558c34f079a) (w 0x103c4b44ab38aba 0x18162348604956b 0x17dc5044ab78c36 0xf140384ab98bf2)) (q (w 0x2af608c84b89577 0x76e321867d03b5 0x234233ec4d314c9 0x1f2a55fc32f09ca) (w 0xa5c0b74ac185d2 0x296a100c20105ce 0xeb2451c4d31146 0x2182561c3f50826))) (q (q (w 0x2b164b3836b08c6 0x2b1e2a985551411 0x2b26041841f07e1 0xd02565c08b07e1) (w 0x190a566c2e50656 0xd3a567c23b047a 0xd02568c4f509e6 0x5ba569c31f05c6)) (q (w 0x209a56ac23b047a 0x8ac5504ad7873a 0x187c4ee4aa18046 0x21411a4ad9869a) (w 0x2b76129823295b7 0xfd256fc61f0a5d 0x68c11b4ae18116 0x10ec36b4ae39286)))) (q (q (q (w 0x249c11b46d7954e 0xa142f44927846a 0x126c52a8968850b 0x2b960c8853e94ab) (w 0x1b3a4f4c46313d1 0x48c0a04ae782ca 0x15244f64ae981a6 0x212c29b49ed8482)) (q (w 0x2ec0a3484b8c26 0x6e40d14aeb8286 0x2bbe0c8822e95db 0x4fc0a0821100e1) (w 0x2bce08c88fc95e3 0xd3a31ec2d30c79 0x12643c14af586c6 0x1e8a57bc2db1196))) (q (q (w 0x131c4d54af9846e 0xda41fa804f001a 0x21f449c8675153a 0x2bf616887a495f7) (w 0x1ee442f87190f61 0x24e41c783e7149a 0x1edc3d986750f6a 0x21f4311861f0a5e)) (q (w 0x2bec4d387b095ff 0x293426587b9122e 0xfdc43e867512ba 0x1ecc3db859315fe) (w 0x1ed422386230c3e 0x104c20c841f069e 0x106643e89390cea 0x269e26580bf0019))))) (q (q (q (q (w 0x1ee429089171099 0x2c0630f87b695ff 0x188c3d94b0395fe 0x1ecc3608b02960b) (w 0x22e43d88a4d0c46 0x1ed433a84191272 0xca43c746c190fa 0x744006893f024a)) (q (w 0x255c3d388e70b26 0x187c3d981171352 0x21f431184cb0c4e 0x19d449c88b90f62) (w 0x24a4483857c9607 0x239c194859303a2 0x188c30f87a70f66 0x25ca483c87d0c4e))) (q (q (w 0x241c3c749738652 0x1e8c58184cd1486 0x1ec443e86c1104e 0x24e420c87b51172) (w 0x24e433a89610cea 0x20c1f846c18832 0xfba483c4191272 0x15f24b0c36b010e)) (q (w 0x1a2c4a482211086 0x74429987050dfa 0x1e9c3d988e70a8e 0x132c3138623131e) (w 0xd4445c87b10c3e 0x24e41f683f100ee 0x285237ec87d0cea 0x25cc35085910e02)))) (q (q (q (w 0x187c3d988e711fa 0x1e9c3c7887d0c46 0x1bf408b812b024a 0xfc41a880890f46) (w 0x21f422886c107da 0x106449c88b90f62 0x241c00646a18cea 0x24e433a89610d42)) (q (w 0x21c1f946a18832 0x122c37346c186d6 0xda41b08843869e 0x106449d839b07e6) (w 0x19d443e89390d42 0x1a1c0bc854491fb 0x14bc31387a70dce 0xe6c1a78ad90f6e))) (q (q (w 0x1dc49d87b31462 0x1ee417080890f46 0xe6c41a8779149a 0xfac24380f70f4a) (w 0x1b04006845111fa 0x1a841d386750832 0x88a20cc93910fa 0x3e4006468782f2)) (q (w 0x241e33a88fd81ee 0x2bfa4b9c32f0f1d 0xd3c30f87b70916 0xd441b483610f62) (w 0x24e443e839b0cea 0x24ec3d984190f6a 0x1c64580448b8d42 0xe3c33a8a4d0f72)))))) (q (q (q (q (q (w 0x1ecc49c887d0736 0x10643da86a11276 0x293456f8a9e942b 0x1ec256cc87d0cea) (w 0x10642458ad9142a 0x24e4350893b0736 0x28c4373441990fa 0x19d44d589a68917)) (q (w 0x1a5a350c87d1272 0x1edc47387a7122e 0x1e94170861f0c4e 0x121c070887d120e) (w 0x20d43bc8a4d0f72 0x13c26546978cea 0xe9c1f683f512ba 0x21f449c8697134f))) (q (q (w 0x269c4ae86a08d2f 0x121c34b839b07da 0x1a5e43e89390cea 0x1ed437588c91251) (w 0x1a861fb84110a26 0x226620588991251 0x18dc02e859107a5 0x1bac33188c90272)) (q (w 0x834037405d8de6 0x19ba037c5c707a6 0x14cc35a80cd0356 0x1bec36381370a72) (w 0x1d4c3a483970cc6 0x24fc31b81d5039a 0x1024037859104ca 0xec4350805d0a26)))) (q (q (q (w 0x139444c87b507aa 0x1d943c7832902a6 0xb4437d891e80bb 0x243449787a50e92) (w 0x139402e8a4d122e 0x1e9c3db88e70f1e 0x187c08b80c5024a 0x21f425784cb0c4e)) (q (w 0xd443d984190f5e 0x121449c836b001a 0x1c1202ec6750d2e 0x151c11c853314ba) (w 0x22643da85c10b8e 0x239c31387a70652 0x1e3c1e681530c3e 0x25742338a43069e))) (q (q (w 0x1ebc43e805d099a 0xd443d984190eca 0x24e433a869706c2 0x1ed437e87a280bb) (w 0x25741f888990116 0x1ecc31387a70652 0x1e3c0a984cd00ba 0x24e434b83611486)) (q (w 0x1d943d7887d0cea 0x1be43e84c30832 0x29344648917125d 0x139428986a10dd6) (w 0x1e3c1fb832902a6 0x4a44ab87a70f6e 0x1bc26586270c3e 0x21f449c867500ba))))) (q (q (q (q (w 0x1ecc20c87650f5e 0x164c42187b480bb 0x14c4272832904ca 0xd841cd83e7071e) (w 0x33613985d680df 0x1e3c06a816b15e1 0x13043d388e700de 0x1234313861f0992)) (q (w 0xe6c1d3834f001a 0x1a5c1b5836100ba 0x1ebc43e89390cea 0x16d202ec7b30832) (w 0x245c2a485d51216 0x9cc57e406f8f72 0x14d42ed817904d2 0x16d438e86fb0eae))) (q (q (w 0x17d42f98850826f 0x1d5c2be85d5039a 0x234006413991ea 0x7563d181538116) (w 0x4e438e89550486 0x218409b854d0a96 0xd3c1d884810906 0x1e9c22384511272)) (q (w 0x102c3d985930c4e 0x1ed43d784190eca 0x21f422787b711ce 0x125402e84330cea) (w 0x1ed4205859300de 0x1ecc20c87650f5e 0x113c47387b70866 0x1be02e887d0cea)))) (q (q (q (w 0x14ca09bc41707d9 0x1a2c37f8883112a 0x15f209cc7170e22 0xf4c0e881390b22) (w 0x3404580470f46 0xfc44d4835100ee 0x2a2c1a7841107da 0x12fc26287a700de)) (q (w 0x11443d989390c4e 0x17422788e7088e 0x21f4311867510fa 0x1be150828c80bb) (w 0x29341a78367153d 0xda449d839b0a5e 0x113c49c805d0f62 0x4e643e8675088e))) (q (q (w 0x1e943a182e1155d 0x1de407089070c1a 0x20d44c887b9122e 0x151c0bc8139149a) (w 0x1edc297853d0a8a 0x19d402e87b106d2 0x21f41d3839b1276 0x4e643e861f1272)) (q (w 0x257400684510995 0xfd445c887d0046 0x2bec49c867506d2 0x99602e87b10272) (w 0x15141b3c6230a5d 0x24e41b48265072f 0x21f402e87b10c3e 0x187c1cb42658cea))))))) (q (q (q (q (q (q (w 0x1ec433a836910fa 0x1ed21cbc93900ba 0xd3c38e888d126a 0x8942a38389106e) (w 0x1ecc29781d10a7a 0x1d9431386230f4e 0x187c03b88b90832 0x22c3d1887d0f5e)) (q (w 0xda409c83f504ca 0x24e402e87b10cea 0x269a09cc39702f2 0xda41328139088e) (w 0x24e433a805d0f62 0x16fc119405d90fa 0x99611c8a5a8273 0xe5e4aa81d110e5))) (q (q (w 0x106619182db1279 0x3225fca9b12cd 0x23fc1f944c38182 0x144e44983f2898b) (w 0x24522a6c45106e5 0x664167466383f2 0xda402c8ae28cdf 0x67a33ac3f307e2)) (q (w 0x1a5e29e85450372 0x259a350caf70f85 0x107c3b746c788c6 0x1bae120823f1006) (w 0x15fa379c51f0b01 0xe2c2a146fd8e1e 0x1c3e1b485448e0b 0xb2a3b7c3690d2d)))) (q (q (q (w 0x6840b981b5051e 0x2a6c24347c3948e 0x6140be89149087 0x21ce29085d482fb) (w 0x176243ec2430ed5 0xd1c1ae488d84e6 0x224e1e38430868f 0x87a44cc7290bb1)) (q (w 0x9cc15b48ff8d16 0x21642898990920f 0x1204430451386d2 0x942a2490b88c6) (w 0x17b4307490d8046 0x24be11f8a5a923f 0x151249ac3f70b71 0xd944a549398a5e))) (q (q (w 0x277c1c183f29277 0x157429f493d882e 0x9ac1938308927f 0x269e53e851c9297) (w 0x29b2382c3630e09 0x9cc20c49ab91e2 0x277e1e083ac8833 0x18ca50ac38306e9)) (q (w 0xe041ba4a5d8b26 0x2abe29085d694db 0x1d9256cc5670b81 0x22fa56fc7a900f2) (w 0x16ea57bc05d0922 0x1a241124afb8806 0x2bf61ff83e08d13 0xc944a6c94d0c71))))) (q (q (q (q (w 0x75c322868095ff 0x8bc0278a068d03 0x18841464a078466 0xf242d44b038636) (w 0x2c262e185c9160f 0xb2585c319046d 0x28a41b84b0d86da 0x2c3e294854486e3)) (q (w 0x2c4611b81e1124d 0x15c245ac3931169 0x109c2e44b138716 0x2c5e14d82d0962b) (w 0x2c6632386f90a49 0xdca58dc39307bd 0x65c1684b1d88a6 0x2c8618b82d0963f))) (q (q (w 0x2c8e26984e50f2d 0x210a592c5ed0fcd 0x30458148438c42 0x1b645524b278636) (w 0xd241a584f88db3 0x1c86591872089f3 0x1eca27cc4f912e9 0x79c58449758b26)) (q (w 0x66c11a4b23845e 0x63c56d4b29921a 0x7740f2800d02ee 0x214040800c831f) (w 0x63e0c782331657 0x1894310852f0a7d 0x108c214834e965b 0x8401382348847)))) (q (q (q (w 0x2cbe12981768853 0x18742964b3184ae 0xe2c4e74b338b1e 0x2cde3028b358c36) (w 0x16da59cc2270591 0x2cf61208b3b8a92 0x2cfe12d825d02ed 0x2c614980b10569)) (q (w 0xad61a58427147d 0x170a5a0c6730c85 0xe4c3644b438aba 0xe4c3d646c98a06) (w 0x2d1e1c984ba968b 0x278a5a4c42b069d 0x17433e49e38b26 0xe2c2b9467d8a0e))) (q (q (w 0x9ea5a5c6190386 0x19ec348818b02da 0xc3400980b50c8a 0x1a7410f82210612) (w 0x74419f86a9106e 0x88401d830c82db 0x5b435488370d3a 0x15f20b6c1d1067e)) (q (w 0x134c3d6469183a2 0x2d3e2b2853e969b 0x2d4620e808907e1 0x26dc1ba83c113b9) (w 0x148442a875c96a7 0x2d561c4857290ab 0x15ba5abc21311d9 0x10ba09cc3890272)))))) (q (q (q (q (q (w 0xb22217c34b069a 0xe842654b598542 0x1441174b5b89da 0xb24060828e96bb) (w 0x22c33a40c1859e 0x2d765ae82348ceb 0x2b7a5afc3490d9d 0x1eda5b0c41b085a)) (q (w 0x11a44d54b638c3a 0x176a4d5cb090c36 0x1cbe21d8aa50e5e 0x4e650a813907e5) (w 0x207a49ec3491279 0x2c225b2c349075a 0xd4c3844b678ad2 0x1d940ae87ae86a7))) (q (q (w 0x2da602680728e13 0x27a25b5c48f12b1 0x13455d49e98906 0x2ba61988ae89577) (w 0x2a9220bc41715b1 0x78456e4aa58a02 0x2c7e07c8b1e95b3 0x2942369c5030da5)) (q (w 0xd3446a4a5189fa 0x1d7e281875e91ab 0x106233ac0070ce9 0x55455f4419829a) (w 0x2d9e0b88b66957f 0x27421a9c35706a5 0x13ec45149d18692 0x1c0e28287029147)))) (q (q (q (w 0x3fe07f80090201 0x2a9a080c4fd1409 0x13fc57e44fd8a02 0x210e3138842940b) (w 0x26123aac4ff0ea9 0x140436b49858a06 0x4e64a181388daf 0x284a535c50114d5)) (q (w 0x65c5234a138042 0x20cc29489c4954f 0x271629085349067 0x2bf6015853b15d9) (w 0x2db63b184010f29 0x8bc5ae820903e5 0x2dc61a485a896df 0x6825b9c29d0595))) (q (q (w 0x15125bac28f0012 0x2dc42b84b7787d2 0x2de60cc8b3496e3 0xdfa5bdcb6506e9) (w 0x2de41674b7d80b2 0x2dfe02a8a0696f3 0x15ca2c4c5890a5d 0x7b25c0c53f1452)) (q (w 0x289c2ac41ed8406 0x1b5e39086d68ab3 0x325c1c2ab0c35 0x23439e4b858116) (w 0x186c15082ca970f 0x2e2e140852e9713 0x2e3640485491029 0xdfa1b8c3710a89))))) (q (q (q (q (w 0x1fb25c7c0070752 0x201640287f7154a 0xb2a5c8c3930b01 0x9f40bb4b9381ea) (w 0x2e5e2f68816972b 0xaba5ccc1f914bd 0xe2453f40dd81ba 0x146c5384a7f8ade)) (q (w 0x2e6e2a4860e8a37 0x3aa5cec32f1251 0x8ca32ac63f0caa 0x9f418d4b9f84b2) (w 0xa41674ba18662 0x290401382ca9747 0x2e541654ba58512 0x1e9a013c0270326))) (q (q (w 0x18942974ba78c4a 0x325d5c5451753 0x18843d34bad809e 0x2ec631387ac975f) (w 0x2ece243838112b5 0x2ed60118021059d 0x2ede24884a501f9 0xb2a5d0c1271741)) (q (w 0x2ee6143831b017e 0x1de25d6c0211759 0x10ec3814bbb81ea 0x2dc65b88b088e07) (w 0xb225dec0f70595 0x226c3524bbf8332 0x1d2e3a586a49137 0x1eca5e0c3570f51)))) (q (q (q (w 0x2f163db8bc38c3a 0xae2563cac70c19 0xbc40bb4bc784e6 0x2ab41a74bc985da) (w 0xcfa556c4eb09da 0x9fc1644bcb917a 0x1c0e2908702979b 0x1bf60e886fd10fd)) (q (w 0x1fe2522c55d1489 0x10941a74bcf8a42 0x2f4e08c878e97a3 0x18e25eac5030f51) (w 0x107c2e448ff91fe 0x87c01e866297af 0x11a415346638446 0x2f6e120834297b3))) (q (q (w 0x5ba5eec2710579 0x180a5efc1a90532 0x1a427b4be188d2 0x20125f1c141027a) (w 0x10ec44648058db6 0x17ec3498734911b 0x202213dc29504f6 0xf8c1f083570726)) (q (w 0x1f1c0c188088d27 0x1a425f2c22310fe 0x13d43674be78b26 0x28c0de826097d3) (w 0xb744f341bd814e 0x25ae0ba896a93cf 0x12ea5f5c40311b5 0x83c0534aa99552))))))))) (q (q (q (q (q (q (q (q (w 0x13340a14215842a 0x2fbe26e86ba97db 0x278250dc2e91435 0x101451d49e18656) (w 0x81e10381f2880b 0x1d1251dc6c30e69 0x137435f4bf189c2 0x28ec2fd4bf389c2)) (q (w 0x27843194a3b8532 0x2fbe2708bee97eb 0x6745fbc0f1059d 0x2fee2e680c097f3) (w 0x2c662f685f91631 0x62a5fec5530d7d 0x62e10f82210026 0x3200bc0170311))) (q (q (w 0x182c3194bff8246 0x17c09e4c018b6e 0x190c33b818a9807 0x12c422f8440980b) (w 0x12c604388fa8883 0x15f2603c1e90465 0x134c2874c098e26 0x302e04582328a1f)) (q (w 0x26643238bf31301 0x1aa441f86e9159a 0xe9c1f84c0d907e 0x157430d4c0f8106) (w 0x2d3e0c88b4e9823 0x304e5a182091611 0x22a260ac42d0b8d 0x2bea60bc8bf074a)))) (q (q (q (w 0x5e415e4c19849a 0x18dc2bc84ba9837 0x307e24d8426983b 0x143a610c40f13a1) (w 0xb6c15c450f8816 0x8c60e382309847 0x2bb2612c40f0d9d 0x19dc3214aed8046)) (q (w 0x159e2b38b148cef 0x51a58ac49b145d 0x12742114c2788d6 0x9cc34f4c298a3a) (w 0x207c44983f09857 0x30b61208a109127 0x156a617c61f1151 0x30c629a853906f6))) (q (q (w 0x30ce2d0842513a9 0x23c461ac3cd069d 0x260c5178c378b8e 0x25360e8894c9873) (w 0x30ee28e84f512d1 0x30da61ec1c9043d 0x106c2e44c3788ce 0x31065f78ad4987f)) (q (w 0x22140be823d043d 0x17242d28a4a9887 0x10945a44a4b8b8e 0xc22622ca4b1693) (w 0x2d453a4c4783a2 0x29a53ac30d0612 0x10a42614c4980ce 0x66433782c916ba))))) (q (q (q (q (w 0x2cd41508b368853 0x313629085da9897 0x313e5ae81f3045d 0x270a628c0ed0019) (w 0x10ac2e449c38386 0x904411442b8abe 0x314e1c783ee8abf 0x14843ac89490b01)) (q (w 0x191c3858c3098ab 0xa7415182c88e17 0x25161c9894498af 0x30a262cc18d0181) (w 0x109c61d4c2982ce 0x26ac2e1442789e6 0x1e4616e879089e7 0x26ae198833302ed))) (q (q (w 0x206262dc3510a85 0x8d43d149ff93fe 0x317e11f868298bb 0x24c2630c4d30c69) (w 0x82c5a14c6386ae 0x23411b4c658426 0x15962b2854298cf 0xbfe41f86a905fd)) (q (w 0x134c634c4010fbd 0x12aa635c50d0a22 0x31b630d84670716 0x17224fec4d313f9) (w 0x31be20f856904ba 0x774638c2510465 0x24ac560877a98e7 0x316e0bc8c5a9583)))) (q (q (q (w 0x8d263ac0e50ef1 0x231263bc255031a 0xd4427e48c58306 0x60c1ab885498f3) (w 0x8fc03c868298f7 0x1ddc16e876898fb 0x31fe16e88888ed3 0xeae02c85870755)) (q (w 0x1db22c3c2411371 0x137c35f49b989a6 0x31fc3dc44df89c6 0xb9c4f044e38f4a) (w 0x1f7c08c879498ff 0x320e0ca80c09903 0xb3a642c3790889 0x88c1a2817905a6))) (q (q (w 0x312612d8c48990f 0x3c4043819d1619 0x27845f94b0d805e 0x1c00481329913) (w 0x13bc06c813e9917 0x323606b811489df 0x323e17582811725 0x279a399c37d0e65)) (q (w 0x197408f4c918482 0x5743b1411f8c82 0xfec285464182aa 0x1d8e16e86128cbb) (w 0x1e82649c95d027d 0x10ec2ed47918f22 0x1dc0534c9584e6 0x6dc00e4c978472)))))) (q (q (q (q (q (w 0xcd4108813e803b 0x46c08e86448423 0x326e03b83ee9933 0x195264ec4370d6d) (w 0x195623e84770166 0x2712101c20302ed 0x7444084c9f8306 0xe5c3da4ca18fae)) (q (w 0x21f43eb43978f4e 0x328e0ad877890fb 0x5663b281590ef1 0x32963bf814f0f29) (w 0x1e7e3c4814f0f3d 0x4f40a1846f01bd 0x329e1e0805a88df 0x132a030c0610149))) (q (q (w 0xda454f4ca98252 0x320e0b98c829957 0x2c22656c36910c1 0xf0c4ee4caf8ac2) (w 0x32c61b488b90b8e 0x25da4cac9950e1d 0x25f24bbc029090a 0x219457d497d81da)) (q (w 0xac0d048658486 0x26ec5ba80c09967 0x20445cb8aae8183 0x17b452e4b75902e) (w 0x2976405880d1012 0x267a65ac40b12a9 0x6fc29f4cb78b26 0xe9c0064cb9832a)))) (q (q (q (w 0x21242728b6c9977 0x17b442d4cbd9302 0x1e7c3aa8ca4997f 0x140c58d47559302) (w 0x2c6e1768b888f3f 0x143a4ccc4ff1331 0xa8c5b9450f89f6 0x159e1a5856696e7)) (q (w 0x1b62349c5010d25 0x141463d46d989f6 0x1c8e28187228a0b 0x19725c4c0bf1759) (w 0x140c5a344ff89fe 0x1406280872e8a07 0x27f232ec25b1889 0x2dd440544fb89f6))) (q (q (w 0x2a6c509472f9032 0x2d1e104817693fb 0x15de37087290aed 0x166421b826f0e89) (w 0x1a4453085d70b2e 0x1d7438985ed0a42 0x1ec22cbc75b0e56 0x90c3b94b759782)) (q (w 0x12b2121c1d11942 0x118c26547739306 0x2f062668c28975b 0x1fe224ec49d145d) (w 0x20bc41c4c4586ae 0xa1c006482f9676 0x32960cc8b8098f7 0x23b252ec32914b9))))) (q (q (q (q (w 0x28542e44b7196e2 0x190632087ae9983 0x1e4a661c08b171d 0x2dc2662c7d1133a) (w 0x6e46274b5796ae 0xd1a0dccb0916e2 0x1e6a00dc5350036 0xfc21a3c7d314ba)) (q (w 0x316252ecb330452 0x100c1cb4c5982e6 0x1ecc3dd87650f52 0x26521cbc7b515be) (w 0x1eca4cac3690836 0x52c3b24cc79106 0x1d120a5c7790f1e 0x2f4c3d64cc98be2))) (q (q (w 0x33360c68b5c9997 0x301a667c28b1779 0xba44f64c078102 0x334e390898099a3) (w 0x87a66ac1b70341 0x141c6694cd78482 0x56e0ad877c99a7 0x1cfa66cc61f0f9d)) (q (w 0x16aa66dc28701ee 0x8cc59983f1041e 0xea60f483a90116 0x3b4477897114c5) (w 0x1ec465f87b68b57 0x2b5441148ef8f6a 0x26045f98bef13c2 0x298e31088ee92e3)))) (q (q (q (w 0x32fe16880c9148d 0x2cec2dd84071571 0x20fc38e854910b6 0x2e3a66ec90f05ce) (w 0x268c66c4b8f8106 0x91c566885099b3 0x138426e84070496 0x26044248a110d52)) (q (w 0x337266cccd9107e 0x33643d8890f067a 0x29a477ca6311de 0x298e0b0808100be) (w 0xb42477c8ef0f69 0x17343e14cd98bca 0x33c0b0811499bb 0x266c66a80a499bf))) (q (q (w 0x33861ce83d29337 0x1e3a671c1610279 0x524601815582aa 0x300e147829d053e) (w 0x1ee25ffcbff02a9 0x2f642f448ef91de 0x1d6208807497b3 0x2e7a53dc05914f5)) (q (w 0x10ec6264b9f8102 0xb9c2a78970989b 0x17b44bf8acd0c1a 0x20fc354875b1052) (w 0x339e54d837299cb 0x1eca674c16b0281 0x3332675c7a9130a 0xf0c4b14ccd84ae))))))) (q (q (q (q (q (q (w 0x33b64ee83ed0692 0x183431981ff0e89 0x17b41928a11159a 0x1d2439c86a909ba) (w 0x21244c083b9107e 0x95c0c6822e99df 0x1fec67787f899e3 0x25c435c8c848ff7)) (q (w 0x1374566823d15aa 0x1aa442489811422 0x1f3c41d86db107e 0xde429b46b98b9a) (w 0x1db2428c74510a2 0x5e4428824514c6 0x298e11c83f716ba 0x1e04531886d0019))) (q (q (w 0xd0450d82d305ce 0x1c8427084dd159a 0x212450886a90dfe 0x141c41f875b1302) (w 0x1eac35c87a3064a 0x214235cc7cf0ff2 0x8ec11e8a750436 0x284456684dd0682)) (q (w 0x1bfc41f86a9064a 0xee431c864f0eb6 0x173415889811092 0x1fe63e787a30ff2) (w 0x1fca428c9a30f59 0x1fbe23c87ef19ca 0x18ca531cc0d1649 0x214251ac60d146a)))) (q (q (q (w 0x18bc4294b258c4e 0x1aa44c082e91436 0x33943c54c0d907e 0x1fbc07a8c0d0f0a) (w 0x10cc3b087c301c2 0x20ec36d87a30996 0x25c23c5c981099a 0x210437382e706ee)) (q (w 0x1e2c5668a810a8e 0x1aa4477884907ee 0x1e8c4288623107e 0x16445fa478b964a) (w 0x151c1be85c117e6 0x17b44bf860d05ce 0x20fc39c83f70e92 0x1a9c1f68a628fdf))) (q (q (w 0x172451a81f516de 0x8e417381b90b8e 0x1f641928a110682 0x26043a486a90fde) (w 0x20fc39c884907ee 0x15fc0e686468d4f 0xddc3ec881317e6 0x1b9c173862b0bda)) (q (w 0x2a042a388410c1a 0xfdc56686a7071e 0x212435487391292 0xdde41f87591302) (w 0xdda353c0c91381 0x2144592878b0c46 0x1d843e1437791de 0x214430f83768ec3))))) (q (q (q (q (w 0x1e2e49683ec86ef 0x334a3ecc12719a5 0x1f641bb800d0246 0x323ecc62906ee) (w 0x1e72095c12b025a 0xc943a681d1133a 0x255a3f7c507198a 0x2e7c4248cbd07ee)) (q (w 0x15409487ef0f46 0x17b451a47ef822e 0x8e40d681f7110a 0x208c3a683410526) (w 0x1d241fb83250d3e 0x331442486a90e72 0x2b40928507107e 0x45c15887ef001a))) (q (q (w 0xddc47787d90256 0x22c2149c6250257 0xa4c09789a30ff6 0x4ae095862306ee) (w 0xdfa149cc690ed9 0x4aa3b6c057009e 0x268c35c47d98c42 0x1fe235cc7d90256)) (q (w 0x1f6609587d91346 0xfdc4dc895718d5 0x20fc42489810dd2 0xddc0068055173e) (w 0x2ef23ecc8ef0fb2 0x31406387ef97b2 0x4ac1bb86b90fb2 0x1874095861f0a56)))) (q (q (q (w 0x140c3d4412b8256 0x1d7c3d443778f66 0x1ae63d687b10f6e 0x33b23ecc91714c1) (w 0x1eac35c841f14da 0x4ac47785070e12 0x245c19284fa8d73 0x1fe63d687b70f4e)) (q (w 0x1c2235cc6b90c4a 0xb323fdc507167e 0x1fec5d082eb1806 0x29ec04180a71336) (w 0x34673805f083e 0x55428387090292 0x1fe2409cca301ea 0x23bc35c881319b6))) (q (q (w 0x49c5ff46b98256 0x1ae43fc881382aa 0xb9c42046b98256 0x1d3405a8745110a) (w 0xc940e8894d0b32 0x61411d8c3c9163 0xd5c27f86550b3e 0x22c43d98b8f0f52)) (q (w 0x18dc2fc85f70776 0x2d34285832509f6 0x230c41f87490dd2 0xe431c868b0eb6) (w 0xac43d587a70f5a 0x141c38485cd0b5a 0x13fe3d88ca3020a 0xe3c2198ac906e5)))))) (q (q (q (q (q (w 0x12e626989930972 0x7444a685991885 0x46c2fc8bc3064a 0xc9425c84fb0c6e) (w 0x20fc3a485cd169a 0x1d6437086390d16 0x3d43d387ad0072 0x23bc158800d09fe)) (q (w 0x1ec428387091946 0x12f225cc12b0237 0xfb4002838f023a 0x3ac3d48657083e) (w 0xd6c1ab87ad0f4e 0x1eac23b847906a2 0x33c065843308a6 0x12e4056828b01da))) (q (q (w 0x1d6c3ac88c30dc2 0x5543d881050c42 0xac43d18ca30e12 0x1ae409588ef0a0e) (w 0x4ac409811a86b7 0xb3466a81148237 0x31405f80bb0e8e 0xd6c65187a30236)) (q (w 0x2ee09581490d72 0x46e20f83a707d9 0x1ea21adc0f50e7d 0x46e1a883570236) (w 0x14e419e85cf0c21 0x195400881850446 0xe408d847d08ee 0x46c1ad87aa8237)))) (q (q (q (w 0x1ce446186ff0d16 0x1edc41f875b0c72 0xac400686271806 0x414283870911de) (w 0x2ec3d187b11946 0x16ac651411b8256 0x18342cb8b04830b 0x1e8c41f8739122e)) (q (w 0xe6c265435b8f4e 0x114441a84cd06e6 0xd6c19287ab0e96 0x3b40c287b70f4e) (w 0x2ec3d88ca30236 0x22ac05d861f0256 0x2ee09580bb02aa 0x2c2208dc5211721))) (q (q (w 0x240c0ef80350ae2 0x5246668b9f180e 0x141c38482591946 0x1edc47387d8830b) (w 0x189414380cb0866 0x3406780ed0f62 0x1fe41adc1551946 0x23bc09580bb030a)) (q (w 0xf1c2b885c48973 0x84c09f84f70692 0xbac5f1833500ce 0xb44165844d031a) (w 0x12e4310828b0196 0x61400680ed019e 0x328c384815504b2 0x2ec09581490a0e))))) (q (q (q (q (w 0x2dfc006418591de 0x264c1d987448973 0x1b842fc85f70a16 0x1d6442988410dd2) (w 0x5dc0fa84d3107e 0x63416982eb0f5a 0x31405f82d10596 0x1c243d882590972)) (q (w 0x141c0c281171946 0x61647780bb0256 0x13bc053803517a1 0x2e7c02f80811206) (w 0x18841ad44b984b2 0x141c38481550972 0x52405d81851946 0xfca1adc8ef0256))) (q (q (w 0x2fc227fc089083e 0x10dc3a5863303f6 0x17641928aff05ca 0x1ce448b88530c1a) (w 0x1d6c395883f0e92 0x28d420f83728b2f 0x245c2cb83250f56 0x3b412c80cb04d2)) (q (w 0x20fc3a48739019e 0x12e400687a70f6e 0x141c38481550292 0xd6c47780bb1946) (w 0xd6e09581850f62 0xd441ab84ff0f51 0x10cc22887ab08ee 0x343ad88c306b6)))) (q (q (q (w 0x5543d881490972 0x2ec65185070e12 0xd6e095818511de 0xd6c22a828b0195) (w 0x12e400680ed019e 0x328c05d814911de 0x6140aa85070e12 0x6140aa88ab0256)) (q (w 0x10f464e40bb8256 0x61620f8c0e8257 0x188c5238021124d 0x24003861f0c4e) (w 0x187c523435b832e 0x165e1cd896889ff 0x16ae5f385930e19 0x22fc2e2cc2112d1))) (q (q (w 0x188c29789c900ba 0x17424888bf0c3e 0x2f543d645cf9152 0x17424885ce8bb3) (w 0x19560dd82668b9f 0x26c420d893b0dcd 0x15242d546b980ba 0x148435c87b50482)) (q (w 0x173c3dc88bf0f62 0x14bc4e487b30f6e 0x22fc3d3861f0c46 0x8427f45ab8f46) (w 0xd6c00485ab0046 0x259402e44ff8c4e 0x65c04689268b57 0x90448b882e8d73)))))))) (q (q (q (q (q (q (q (w 0x1ed43db87b30b26 0x1ec42e787b90f46 0x13fc07c8009154e 0x1eec448470d8c3e) (w 0x1d1e3da87b30f46 0x1edc3d98917155d 0x1c36313870c8fb3 0x1e9c2fb81c90e89)) (q (w 0x20a410f86110c26 0xd1435486ad106e 0x16940bb829105d2 0x2c4c30389630472) (w 0x2452381790326 0xec41a487b10f72 0x187c51781490842 0xd3424987790b9e))) (q (q (w 0x17407c85ab09da 0x173e38687a309fe 0x1edc3c7832f1181 0xd6c31385ce8e1b) (w 0xdbc227893886b7 0x13fc1ad819d1446 0x113e454835b8c46 0x113c07c8cd912cd)) (q (w 0x13fc011890a89ff 0x117422780f912ce 0x1764363800912ce 0xd6e22780f906b6) (w 0x27f2227c009097d 0x2d2c16644bf8012 0x13fe38785e70a86 0x1224242813107d9)))) (q (q (q (w 0x222c4b245cf80ba 0x3dc006805d090a 0x25922f3c5d906b6 0x17642f38745881e) (w 0x179e30f88a900ba 0x103c0988449129d 0x124424482a68ff3 0xa2c2298ccf0bd2)) (q (w 0xe7c56542a780ba 0x11242f2834f0e7e 0x20c17487468893 0x1ee43bc83f10116) (w 0x253c2488493073e 0x14ac153800d0892 0xd6c3d887f90c3a 0x22a402e85e7091e))) (q (q (w 0xa9e30f85d90c3e 0x1edc224c7190f69 0x11cc39345e58f62 0x245c41c884d0e72) (w 0x1ecc3dc87b711ce 0x1d3c414860c88e7 0x1c9e50e85e78a92 0x17b443989191071)) (q (w 0x1d1e02e84910f72 0x1eaa393c5ed0e4d 0xa9c3d887b508e6 0x5e442544738c46) (w 0x31416582d105a6 0x1204265804f001a 0xfc42e783ed06a2 0xd6c02e89650736))))) (q (q (q (q (w 0x19c6338884c8ff3 0x122409885490ff1 0x123c4ac87b900ba 0x215c30847f980ba) (w 0xb2c16882d302f2 0x2a4c027800d018a 0xfb42e783510902 0x1744b2839b07e2)) (q (w 0x14844ac813106b6 0x20644088b97102e 0x123c24486230ff2 0x18f416547f980ba) (w 0x3409280c5068e 0x173c2408a93009e 0x25941cd83f107da 0x188c313835b00ba))) (q (q (w 0x4c4153880d0bda 0x123c3fc880f12b2 0x11cc153805d0912 0x18f611987a2868f) (w 0x1f3445583290f29 0x10cc1ed838f0996 0x14843a3884d0e32 0x179c26686330bda)) (q (w 0x1ee42f687270b26 0x1ec43da87b30f6e 0xa9c1ad8473068e 0x1721a3c6230c4e) (w 0x17424883470b8a 0xd1e1a38af7068e 0x121c1edc0f70019 0x1764454835b1116)))) (q (q (q (w 0x21cc54287b288e7 0x176445484330902 0x20c4192876a8bcf 0x1e8a38cc2d31182) (w 0xb4c38c8b5113da 0x1ecc1678625073a 0x2134471852102f2 0x179c2398351090a)) (q (w 0x1ce435986fb0eae 0x5242f6860d0e86 0x12244b281310a3a 0x1edc2ec88a900ba) (w 0x1ed415387b10a92 0x52c38c4473868e 0x2d440f680aa8bcf 0x5e416783850bce))) (q (q (w 0x1acc37d805111c6 0x1d0c39c83511666 0xf341e783f10b9e 0x29f430688d509ea) (w 0x124c28a851712ca 0x18942f6854900ba 0x11cc26687270f66 0x123c3db87b50f62)) (q (w 0x17415388a90bb2 0x12443dc41ed868e 0x1741a388a903da 0x146c60b848a83db) (w 0x17420d89d112d2 0x305c51842a79152 0x274428e8a7112b2 0xd1e454805d0836)))))) (q (q (q (q (q (w 0x1bd2153c1ed054e 0x33b41b08963079a 0x20c0a28168870b 0x3419a80df12ae) (w 0xd6c310828b0502 0x2aba1e7c05d0a3a 0xf3c3db85ed1236 0xf3e3bc82e904d2)) (q (w 0xb440c6822b16e1 0xfc42e783cf0e7e 0xf341e183d10f66 0x1ee44b185a10b4a) (w 0x124c244848f12ca 0x7b402e841b0922 0xa9e1ad87b1054e 0x3dc2a643cf917e))) (q (q (w 0x89c115805a88e7 0x120c3e18a470372 0x1c320dcc3a116b6 0x7b40dc812905d2) (w 0x11cc00689650f72 0x124c3bc814906b6 0xa9c2ec861f00ba 0x16941e88627079e)) (q (w 0x123c4b289630b42 0x1740f684910a3a 0x2dac15383cf0bb2 0xf3c153805d0bb2) (w 0x10844b283ce8373 0x6e602e81ed0372 0x1edc0f6ca0d0ef1 0x52408582a78f4e)))) (q (q (q (w 0x44c353410b8f72 0xf3e231845b095a 0x122e1d389570995 0x1741cd86cf054d) (w 0x1ee40a488a9117e 0x1740b382a6895b 0x12b41f8454d8292 0x1ee42a688bf011e)) (q (w 0x19bc4e18ca4895b 0x42c1e7848b095a 0x187c2978a9f06c6 0x6e4313835b0c46) (w 0x17428e88a9117e 0x153619287a68217 0x6643d182411796 0x1a9c16882d302f2))) (q (q (w 0x189c22d80c30192 0x6e4454861f00ee 0x21dc12088bc8187 0x5e40cc82d30f46) (w 0x2fc06282d10596 0x30c24584cb001a 0x126c28e814906b6 0x25a41cd83f100ee)) (q (w 0x22fc0dc88a900ba 0x17455687b50216 0x30e0dc88bf1152 0xf3c24586270959) (w 0x187c28e8623147e 0x22a40dc805d0186 0xa9a085c35b117e 0x23840bb8bcd05d6))))) (q (q (q (q (w 0x122c006810b0332 0x28fc29783cf132e 0x189c1ad86230c3e 0x52445f88a90372) (w 0x1ee402e80c30a3a 0x2c22d848a8217 0x187c2978897011e 0xf0c2e483f10136)) (q (w 0x157424d896914aa 0xd6c28e810b13aa 0x30c0dc88bf1152 0x305c09b410b80ba) (w 0x13ac1a782b506c6 0x22a4061810b09da 0x30e0dc805d117e 0x14bc00688fd13f1))) (q (q (w 0x32c404d89948217 0x217c51e870f0332 0x29f41cd8a850216 0x14c248848f12ca) (w 0x17445c836907e6 0x42e06181b906b6 0x189c3db854d1181 0x5243dc82e90c3e)) (q (w 0x17424987790a3a 0x30c02e8b6b0186 0x1764061805d0922 0x259445f40c38216) (w 0x30c02e841b0842 0x225c5a5866e8217 0x108c24283970f46 0x14bc2488489153e)))) (q (q (q (w 0x6e402e86270c46 0x176445f810b0186 0x1d1409bc5d90c3e 0x2552153c05d0186) (w 0x7443d3439790ea 0x5e41cbc7bb072e 0x3f446c8a470f46 0x6e41ad800b00aa)) (q (w 0x17409b841d07ee 0xf3e08587b50186 0x5e40cc83970f45 0x3405f80c505a2) (w 0xfa41f384cb079e 0x2ad43678a9f08c6 0x10740dc83f706b6 0x42c3da88a9081e))) (q (q (w 0x4dc02e80c30262 0x189c31187b30a5e 0x172085c2a71152 0x30e08580c30a2a) (w 0x30e06182a7185d 0x1e92085c9c31905 0x5240f641378186 0x124428e87b90926)) (q (w 0x6e63d388bf00ba 0x22fc02e842112c9 0xadc50b85b483db 0x1cc4396869b0c96) (w 0x1102153c2e1124a 0x28742da80b30aa6 0x1a6c464864b178e 0x18443a1873b0e82))))))) (q (q (q (q (q (q (w 0xec42f682e1054e 0x124c4b287b90ef2 0x22fc238805d0922 0x164c1fb813704e6) (w 0x14bc0dc81ed0f6a 0x1ecc3db86270f4e 0x23e43bc42a78c46 0x1ec424884930f72)) (q (w 0xfdc0f687b5054e 0x189c31187b30372 0x4dc3db88bf00ba 0x7b643185d48373) (w 0x4da153c6b3111d 0xe6c4b2435b85ba 0x30c505877a872f 0x1d5c3ec43b18bda))) (q (q (w 0x1ec449586110e72 0x188c2f683b104e6 0x1e9c3db87b90292 0x22e402e851d0c4e) (w 0x124c24881b9072e 0xb7423a439780ba 0x1e3a1d8c0c30f4a 0x132c00681250832)) (q (w 0x26a406187a50916 0x1a6c16d8bc6879f 0xf3c219847b0dba 0x31d43bc83ed06a2) (w 0xec43dc8597094a 0x1eac3d387a50f6e 0x6e4061805d072e 0x4c402e43978c4e)))) (q (q (q (w 0x248a1d8c05d0912 0x245c3dc877904e6 0x2ad436787a50f6e 0x103c1d887ab0f4e) (w 0x6e4061805d072e 0x17b43db41b98c4e 0xf0c55085c6872f 0x22e43878cad13b6)) (q (w 0x1140c18b988763 0x9b429c86330af6 0x16440bf857d04e6 0x258c2908aaf06a2) (w 0x23241d887b119da 0x1cec37d88f50eae 0x1de417086110e72 0x1742498489091e))) (q (q (w 0x4dc2ec88a90186 0x1ecc3db87b90bda 0x17921d8c52f0372 0x1ed42f685d90ce2) (w 0x32ac3db87b10a42 0x1ee42ec88a90762 0xec629781b90f66 0x20a429a8551155d)) (q (w 0x1c7438f86fb0eae 0x1ec42a485210b6a 0x106c3da8cab0b26 0x1ecc29783b107ee) (w 0x4dc2ec88a900ba 0x6e43db87b90bda 0xf3e1ce89648763 0x22e44b185a112c9))))) (q (q (q (q (w 0x22e21f3c48f079e 0x1daa20cc05d079e 0x1acc3128a0b1062 0x14740a488390e86) (w 0x60c3d18ad700ba 0xd4437d896511c6 0x1de41f6873905c2 0x17424983cf1072)) (q (w 0x1ec42ec81371152 0x1741f387b50832 0x1ee42f685d91152 0xec60dc83b10f6e) (w 0xf3e0dc85ab1151 0xf3a1f3c24d0ec9 0x176402e83b1081e 0x22a402e84910372))) (q (q (w 0xec630f81b98372 0x27ba1e7cc750f55 0x176445c84218786 0x124c3bc82e112ca) (w 0x4dc45484910f72 0x17428e81490762 0x18dc25987ac8883 0x9a434e88c90616)) (q (w 0xd042f486a90d56 0x164450583250bd6 0x14ac67689630902 0xb8424785d90882) (w 0x12443dc84930ef2 0x14740a481371152 0x6e431087a700ba 0x20a44f844418762)))) (q (q (q (w 0x1c5c38880e10d36 0x147c2f086df1322 0x22e41b48a9f071e 0x8bc10383d288eb) (w 0x60c3d1867516de 0xfb41a888e302f2 0x299c15d40c38186 0xfac006817908a6)) (q (w 0x1e8c119808d045e 0xe7c2bf81c703a2 0x1bec47a80c3071e 0x1d0c39c82390d36) (w 0x11d43d889371122 0x1e9c22087b50b26 0x1ecc0dc85d90c42 0x124c3bc82e112ca))) (q (q (w 0x22a402e84910f72 0x1743a283b1026e 0x30e1d888a90bb2 0x30e061861d0371) (w 0x6e60618b6b00b9 0x164c38283470f69 0x232415d863102f2 0x18443a1873b0d36)) (q (w 0xf3c4bc82e10f66 0x145c36783810ef2 0x22fc45b8137099a 0x30c27584ed069e) (w 0x6e61cb81b900ba 0x13b40dc89690f71 0x6e630f805d0186 0xe1445c83c113b5)))))) (q (q (q (q (q (w 0x22a4061805d0836 0x1ec2103c1b90bb2 0x81c3da8cab0e4e 0x1ee426687b30a5e) (w 0x30c45485d90f6e 0x22e44b143478372 0x2e9a1c2c3c1079a 0x25921cbc69b178e)) (q (w 0x30c454841b070a 0xe160dc85d900ba 0x1d0c3278ccb061d 0x71c13981b91072) (w 0x13d43128b330f4e 0x17b409b83c1079a 0x1ed43d8805d0186 0x183c1cb8742861f))) (q (q (w 0x2ecc070813706b6 0x1524187834f08ca 0x30c2f684190f62 0xd1c1c287b50f72) (w 0x17445485d9091e 0x17428a81b90f6e 0xc94494430f8186 0x1cec31088c90f4e)) (q (w 0x22e417087b1126e 0x13342498a7d0ef2 0xc3c3dc81370bb2 0x81c3da87b31152) (w 0x2a3c0dc805d0186 0x14540dc85d91152 0xc3c30e80c300ba 0x1740dc88a90922)))) (q (q (q (w 0x30e136888680bb 0x1ca09bc62513b9 0x1ce05180a9041a 0x2d9a0dcc55d138d) (w 0x157429f82078366 0x79457142e1948a 0xd1e1d683f4861f 0x24421adc05d107d)) (q (w 0x28421c2c30d0d3a 0xec63d3839780ba 0xc9427143eb8472 0x22d220cc7a700ba) (w 0x1ecc3c787b50b26 0x110602e87ad0f52 0x1de2232cceb0f59 0x2804447447582ae))) (q (q (w 0x11ee19286a90e92 0x11ea0acc1590f5d 0x1e943dc883f05ba 0xffc3da447b80ba) (w 0x22b44648c1c8917 0xe1452c86a90d56 0x1dfc56882e91902 0x124c24783250fd2)) (q (w 0x1f843f287df0922 0x9921c2c05d099a 0x2f4c28186e50d66 0x30dc56887ad0f66) (w 0x1ebc2668515091e 0x1102132c61d070a 0x18741c2c48f15a2 0x1e52132c2650f5e))))) (q (q (q (q (w 0x123c568877f029a 0x20f2220c7e10926 0x2aa2256c50300ba 0x1eb402e839317a6) (w 0x1e8c3d981d1064a 0x30dc568814b04b2 0x133428a8493091e 0x1eba0a5c4410f5e)) (q (w 0x1874132814b070a 0x99650c87508297 0x11ea1c2c05d14c9 0x328c24c87fb191e) (w 0x133461b8239070a 0x119c28384f7078e 0x1744c043858296 0xffc13289288883))) (q (q (w 0x1ecc02e83250f6a 0x187426683850f52 0x52e31087a70296 0x1a22132c239072d) (w 0x19421c2c05d0306 0x25d43da447b80ba 0x138e3a48c608967 0x1b7a28ac5931289)) (q (w 0x5543d745178726 0x153612c823482ab 0x1ea2215c2590855 0x26f43d8448b8916) (w 0x16ae56083448aa3 0x1e822e7c05d1045 0x17444445d9865e 0x1de40a6878e8bc3)))) (q (q (q (w 0x179e0b88cae8bcb 0x1592318c19b15b5 0x60c3e441918322 0x1743ad45659016) (w 0x19c602e89e68ca3 0x5463c781510ec9 0x1eca33ac05d108d 0x27a41654689968a)) (q (w 0xb4458f83da8d3b 0x11de02e847687b7 0x1432288c05d0a21 0x17425d450d80ba) (w 0x12de02e84b68977 0x11f2285c05d0a15 0x17423f447d80ba 0x11e602e847888ff))) (q (q (w 0xf8225ec05d0979 0x1741f143e180ba 0xf7e02e83de87c7 0x23721f2c05d07c9) (w 0x17446846ab80ba 0x1b9602e897e8dbb 0x214a37dc05d10f1 0x17431c470580ba)) (q (w 0x1c3602e87588c73 0x1d72388c05d1075 0x174422471780ba 0x111602e84448e33) (w 0x1bda2e9c05d0ba5 0x17445346f780ba 0xd7e02e835e8e3f 0x2bfa393c05d1091)))))))))) (q (q (q (w 0x17455f472d80ba 0x1d0602e8abc8e7f 0x21523a1c05d13c5 0x174530474580ba) (w 0x1bc602e86f08e8f 0x267a3a8c05d10b5 0x1743a5475780ba 0x1a7e02e869e8e97)) (q (w 0x30723acc05d17d5 0x1744a6475b80ba 0x1dee02e88da8ebb 0x31523bfc05d1859) (w 0x17447f479580ba 0x1f0e02e88c48f43 0x32423a6c05d0e99 0x1742af47d980ba))) (w 0x1fe602e8c2a8abf 0x32da3fdc05d121d 0x174432480d80ba 0x20be02e88409047)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(11,10847144907794660253719),(13,59485062437019035034756677438475403335),(14,126455515504777),(15,109412682498185),(19,6899911046515666509959),(46,95),(48,62870636653077122505597064),(55,1103514961828012178),(57,515044717463179285298995609736),(58,72845492303143909704466573),(88,1378133375638200343),(93,74961887142613322434355294),(96,599232499111769452597506064552),(97,11437526324480443850790),(102,13651113095330338922551),(110,4949432886693967323635782427803794),(127,117659959230615),(128,12618009843415447429145),(133,8929264587446643253417),(141,109412029908202684592807978),(143,2139948428184489377798),(149,34759827421229969580310534),(151,119859250954395),(152,123709286916303),(155,8043717278673002873019),(156,576949579437753854169768378502),(165,1094496220117393614),(168,10470162465),(169,113811198722191),(170,15033663521),(172,123155504037921),(173,837753100084658209),(178,123708816728209),(182,2312459644814519774913872125100079),(183,222104838832168),(190,31131758528153741401669642),(191,13208413748962376736809),(194,1085487920612253835),(197,747804643539490373091471999016),(199,6899893028269067485329),(200,1121523314097250473),(220,9187564043226314358990),(222,594274089419844137426158207116),(226,70124486732194071539032209),(233,32340684347767820887670790),(234,113809252540462),(236,32038452888361113923944458),(237,32038674276311596202786826),(246,1445719259778662482),(256,1819520777226526777),(257,98967926169768),(259,1121528814071259303),(264,544750745893543643508466991252),(266,8744693534779314937998),(280,792729752825872427),(289,594281947880267333963476230187),(295,33851841631294956146851856),(305,131953275027600),(306,11878752288),(317,36272091640008663909163026),(322,9003105606938620502163),(329,8043708236831950323793),(339,238048227295280),(346,1085496168560730313),(368,75264524655623515695136942),(382,136351858475160),(383,423369154452783121),(387,7505387856700126030729720984199195),(391,69520134529876093897367686),(419,70730204160229230425260170),(425,297137346941367964621597106216),(429,413),(431,103375185313601849316196424),(435,16242204891),(440,8523413693231168536710),(441,8486470663288824971398),(443,12766200854575686836250),(447,8486466158039661658246),(450,463901001343385614),(459,3959816224),(460,32039633624114613744893962),(468,8855495627750747005067),(469,130305953980587),(472,12482641952),(474,1630361895557636173),(487,117657945169943),(493,7932924208295196278922),(495,1504246261309063238),(496,1504246261309063182),(497,1504246261309030414),(498,1504245711217672206),(499,9664602161),(501,12483698720),(514,1657386792259428429),(518,29017319088589939268976656),(522,1085491219147604166),(523,1121528814205788361),(524,136351925583904),(528,72845455400665603111321632),(529,123709286916241),(531,9187564039927443488925),(532,1040432681274704047),(533,1085494517279613073),(535,1080981022584717456),(544,6510313504),(545,34458149440711615975153682),(546,103375628089504463476916294),(548,8854982154164596695114),(551,8929206034605582499975),(562,1053962173397303378),(567,465519862336850895076083253388),(569,69521315270132644193656966),(570,10200817681),(571,188022327492678),(572,188022327492630),(573,34156102421726247030218812),(574,188022327394326),(575,1540278906820018198),(581,131955220553809),(590,1085491220019675289),(598,481935743771074586),(600,1040445877024596103),(601,16108044397),(603,1558296054712647754),(604,4888602985113667842125120987603083),(605,1558296054712582170),(606,1558295504352788506),(607,1089990971020664967),(609,98416425255046),(610,70730204160228680669446282),(623,1837521980522823709),(625,1855546824661360700),(631,66196547657538609962229900),(633,9187564043773251289260),(636,1013429776415981724),(637,63778184716348),(638,1540294300586926150),(639,40380168722264981738463213210089865366),(640,4243192539750297124886),(641,12765628834750780792858),(642,34760565381070958293868591),(645,193520556802128),(646,193520556802080),(647,12987016787981838319633),(648,193520556703776),(649,1040449725315334286),(650,109411956121219791879364655),(651,13355951674954057736271),(653,8486515701484189466785),(659,4206335084795594637352),(678,1085463728604979342),(680,13208904651218371756102),(683,33853797224871843798024232),(684,36271648864101102147436584),(687,62126433886240),(690,8855473083357954695207),(691,1121528813467541680),(699,1032477055856009047308482863186),(707,13577312604388260962351),(708,16242204843),(715,1121520016971915467),(719,33853944816845430664527916),(725,11807033199947459985440),(729,4464621025928226996256),(738,9187514500331408638159),(743,4026925088),(745,114860719424482289627127837),(748,136349911810109),(751,134702658117778),(752,4026990624),(754,10470228001),(755,1085496168560328873),(770,16443654324),(771,132506722082992),(792,1040428282691068039),(796,432),(797,213856219643910),(798,96768432914478),(799,216055242899462),(800,123155772473377),(801,213308745809960),(802,222652312666118),(803,224853617901608),(804,3449143),(805,3481969),(806,2842939),(807,3547451),(808,420),(810,1080965627274166416),(812,3318039),(813,3186971),(814,1121528812594897041),(816,3318043),(817,6125438744705404038538038238920710),(820,3318049),(821,3350817),(822,216057524879400),(823,1040432681274695830),(824,66524144861216),(825,3187015),(826,50583642456090),(827,162181455118376),(830,436899195593818144),(832,17531121683048928624328710),(833,2213825487468602064910),(835,1360178899908419598),(836,128657490829387),(837,3547439),(838,932325396946477190),(839,3186995),(840,13355929156955920621615),(841,827014676888993628745944915982),(842,2629943),(843,8523413684433464967302),(844,7674777888649368436870),(845,3547447),(846,981900729593028786),(847,32989308665882),(848,1008924526245576761),(849,3416379),(850,1711434386572542012),(851,116010826260627),(853,3221487645),(857,3547457),(858,218258695880776),(859,3099395317538511470598),(860,70729798237272470224715911),(861,222656742391880),(862,64685206127272410331078795),(863,224306009833544),(864,968388282986668167),(865,224857711607857),(866,9187564044322335940742),(867,968391031765778567),(868,481935193277063182),(869,3514703),(871,15101165721),(872,186372858675272),(873,100949254004974105169363023),(874,3383639),(875,554663029812921475432974958618),(876,34760196396652087761698838),(877,3514711),(878,436899745416740896),(879,1630365194696540234),(880,3416411),(881,3514715),(882,8121114680),(883,74962293200719307437859016),(885,8265082711149895884847),(886,61057026490673648194666635),(887,3023201),(888,53332488618016),(889,1630427866859126826),(890,74962293200719307437867208),(891,1504253408134668358),(893,30790016974870),(894,32644945066125572801159182),(895,3449191),(896,3481959),(897,284758551638698843234070356047),(898,8121122872),(900,15033565217),(901,7261399777570449922909246547361830),(902,416),(903,1040455773166624934),(904,428),(905,3481963),(906,2974031),(907,424),(908,32438948806682),(909,1414180314733232157),(911,75264524642039040540368928),(912,123159933321309),(913,409871001766641678),(914,13577312604388663763017),(915,6510215200),(916,3416435),(917,3449203),(918,3959832618),(919,916150591401302634678472015922),(921,297140974715045566830726447156),(923,1441184320109936669),(926,936862532081139847),(927,6509953053),(928,12765561280206010277917),(929,62129588469840),(930,517972787932479526),(931,63779392733266),(933,66528171753532),(934,32989308600346),(936,66528239034471),(938,72543149938081230081474652),(939,7785513052),(940,508965587066945553),(941,940939005888303287318314573850),(942,481918149437308975),(943,517970588104056911),(944,599232500034115663481835536518),(945,206716307046455),(947,95667176218673),(948,1116992772810154000),(950,8486466158036507517062),(951,69823804979453883109982342),(953,74961702814824861019668632),(954,131953073455153),(957,62129588273200),(959,62126366777376),(965,1085484072322023622),(968,1116992773615460380),(970,517972787932512298),(975,12322906976431257542726),(976,26391433527334),(989,131951059410991),(993,463901001410535438),(1004,544997681010171936),(1015,614091710067986915769934299283),(1020,517946946456313882),(1021,66528037625912),(1026,129666223386726832070721558),(1030,63779258589276),(1033,842258351462817825),(1037,100949475365906288218857546),(1038,1058470171474796714),(1039,113813011112078),(1040,1612398074985767010),(1041,508963937799495697),(1042,1058459725644046478),(1043,932357836364963985),(1044,3449209),(1045,3088705),(1046,4464634540572849602592),(1047,8121024568),(1049,73450914556265487358607560),(1050,14430077081),(1051,3383599),(1052,1693419988130340967),(1057,968382784086392978),(1063,131951059804241),(1064,14630527008),(1068,1040449725315760270),(1070,1855549574715605048),(1072,116562125701262),(1075,4464621029226762076208),(1076,1053962173196869770),(1077,116562259992721),(1078,1094475876802961555),(1079,1058448728514674830),(1080,11142297321521979711530),(1083,1441214006924009504),(1085,129204092354606),(1086,8855274904080005603375),(1087,11142315338119512449038),(1088,11142671148878353784846),(1089,11142671185715952746510),(1090,34456378341592113233592338),(1091,1396182408629731366),(1094,111829918476942290041921591),(1095,175925820325936),(1097,72543814313632103021019278),(1098,132505110650929),(1099,1044962122311065775),(1100,1878064824006098994),(1101,1670901989926207548),(1102,55314591967526261657600136),(1103,3514721),(1104,2892097),(1105,3579078221850168655904),(1106,3481935),(1109,120407060603014),(1111,3579082731498653351962),(1113,102814874558598),(1115,1013431426891784399),(1116,1040449725382910154),(1117,3481903),(1120,544998780857417760),(1121,3449175),(1123,1040432131183337622),(1124,3416445),(1125,1117015865104793657),(1126,1121496924475826326),(1127,213310893555784),(1129,12550070355),(1130,1013423729370775712),(1131,1044962120432017583),(1132,1040432130981970062),(1135,128653330300989),(1137,13208413754460270542886),(1138,128650578813027),(1139,133056611278947),(1140,66196252509633430609363084),(1141,932347939015483531),(1142,9150670557827942449320),(1143,1117024664419049566),(1144,16174882992),(1145,1080987070167130256),(1147,1058470170803388525),(1149,1040445877024571527),(1150,118209782145162),(1152,8634058125027579117706),(1153,6494024117452704669832),(1154,522468138336845856),(1155,11437499272096421175334),(1156,1914089222441615402),(1157,118211661652110),(1158,127008760782983),(1161,17833685210871661313736710),(1162,1918659564040838266886),(1163,16643956851),(1166,11142315338119445266446),(1167,1693419988063158328),(1168,1117021357562339383),(1171,8633913992245169733770),(1172,1711429987989159996),(1174,132505379938511),(1175,1441184319505956881),(1176,13208332681418425950255),(1177,1058466322848465038),(1178,1657439569421631536),(1181,1085481323139809415),(1182,1085496166949920910),(1183,1121528813870399654),(1184,103915594293390),(1185,96218677321870),(1187,32644945066126123295170586),(1188,3416427),(1189,1414162722278776874),(1192,1013428127551553686),(1193,936862535235461255),(1194,1657386792460615728),(1195,114363102093451),(1196,123709890977992),(1197,14832730312),(1198,1810641),(1199,936862535503896711),(1200,7933036814230610911367),(1201,9150670557827942711496),(1202,15101255884),(1203,968389382498336903),(1204,16711950540),(1205,136351858401432),(1206,121510196502728),(1207,206716307136568),(1209,1278013),(1211,13826056343),(1213,1080957378722119729),(1214,828762948898070675),(1217,123709354016928),(1218,481935743771099215),(1219,53332421525578),(1220,130307833176236),(1221,1121528813870252208),(1222,113650834045464184061427737),(1223,1085496168627806416),(1224,1040449725517127830),(1227,1085494518957400233),(1228,1585320400450560032),(1230,53332622442525),(1232,100616656593031),(1233,6510305312),(1234,55616491349509745386070151),(1235,1013424278992388256),(1236,114363102478471),(1237,103916399558813),(1238,101167351906343),(1239,932356183674699911),(1240,1085491219147604103),(1241,123709823778849),(1242,1950088878576943126),(1243,8486466158589753508040),(1245,8486331036855090659496),(1246,13208413754460270772294),(1247,824256049930616982),(1250,13208386729564038815782),(1252,1040455772629557383),(1253,8671005660219488985293),(1254,71032878418060948539039944),(1255,1080992019110232231),(1256,8486488679886492393677),(1257,206723823378548),(1258,1121528814205984976),(1259,101167352135815),(1260,1657386792527724561),(1262,8634058125577939419334),(1263,1053963823470960778),(1264,27448025128),(1266,208914457788445),(1269,1053937981860438159),(1270,4464621029224211669024),(1273,127000640020519),(1274,264944558653512676857186967592),(1275,9187564044875917402320),(1277,1040449725516660871),(1279,9150521906047507890285),(1281,4746653365566915466453483746058440),(1282,12322934001327489499150),(1283,792729753094414482),(1284,4169455099202062680104),(1287,75264524642109967228846280),(1289,118211594018951),(1290,1049465171377447046),(1293,1441218407722090521),(1294,14020070494803673833564),(1295,968389381894381703),(1296,62871706699349633019265160),(1298,208914994790459),(1299,198465338834984),(1300,127008761258150),(1301,226503153811488),(1302,63475173277808086433841299),(1303,1085491220020101280),(1305,1441218408795824169),(1307,132506856513737),(1308,114859759324594629203525692),(1309,36272091640024608841080881),(1312,1094477526137757862),(1313,121510733349021),(1315,8929061901822569136274),(1316,136905574121529),(1317,9187564032779745624237),(1318,16711868620),(1319,1121523315976560841),(1320,1585320400987529296),(1321,16711778457),(1322,1121528814138884321),(1323,101716906614956),(1324,175925820325920),(1325,175925820260384),(1326,584378731421040985658298343599),(1327,17531343052985563827470346),(1332,53199119357155448965939336),(1333,124829265653053476420935767),(1334,126458200121478),(1335,1044962122311327951),(1336,1035945575999725770),(1337,113809252556943),(1338,6368958884011645846577117779017768),(1339,1666395090622799925),(1340,1711434386572542011),(1341,114363102224523),(1342,14832722120),(1343,8855486620551492485288),(1344,1085496168627699915),(1345,9187564043225576104141),(1346,1058460275534569670),(1347,9187564044874306650313),(1348,9187564044874642219212),(1349,1085485721589465289),(1350,136354475983053),(1352,133606837706953),(1354,13208332681419164295238),(1355,13355924648406880313355),(1356,1044962121035997319),(1357,133055538421906),(1358,1040449725315375251),(1359,1117024664487215302),(1360,100067437764751),(1361,936862535436583047),(1362,1540294300586926102),(1363,73146875099735434166681735),(1365,995415928132460742),(1367,13651113095330943262770),(1368,8892375600151817486536),(1369,1121528813870399686),(1370,136904298864847),(1371,1121529363692978356),(1372,4464639049123836264488),(1373,111611974123661),(1376,136351656902713),(1377,579421832554398342737652990090),(1378,968387729405624455),(1379,113643491678320666631372852),(1382,175929981050912),(1383,213308745850927),(1384,123709890822301),(1385,1441184319908610073),(1386,222104838873135),(1387,1058459725644292241),(1388,1085496714558021774),(1390,1085463729074946190),(1391,113259361722383),(1392,932356186829086859),(1393,8486322025257252274310),(1394,1044962122311000233),(1395,123705595469969),(1396,8117409665079062012051),(1397,8117414157133615882380),(1398,1049465169229701263),(1399,1040428282691272873),(1400,544755278406032920444406988938),(1401,11585037213481465929757),(1402,1040448076048335047),(1404,93469629595694),(1405,13577312602188029493265),(1406,128106460790951),(1408,1794162),(1409,56826413423925238221193362),(1411,130307833077932),(1412,1085496168627437740),(1413,842269348727054478),(1414,8523328107792261324935),(1415,1094503917571063974),(1416,6862977020473640075402),(1417,136355080093864),(1418,1121528813467697312),(1419,833266548525547670),(1420,4464639043075850993704),(1421,1121523862846480534),(1422,73450730012249808406995078),(1424,842273747109200022),(1425,72846340763301508094984358),(1427,56826413423925238221193367),(1428,1040455770549117063),(1429,96217066512527),(1430,127558852501670),(1431,1085466478122492072),(1432,132503232192687),(1434,9187577558973266985127),(1435,75264561576132708304060583),(1436,6789226075725338370219),(1437,13577348635934797389872),(1438,13577348635934797389871),(1439,132503232192657),(1440,179773641162792),(1441,1121528814205984944),(1442,119853948723275),(1443,130304208887976),(1444,132505379938449),(1445,16108036281),(1446,14630527069),(1447,1121523315976298665),(1448,1013423729169260689),(1449,4746653366473757432139193024839814),(1450,1117024664621293736),(1451,74962293200719306162569384),(1452,1103483076057931942),(1454,96768768655499),(1455,15101141145),(1456,1085491219280551951),(1457,1925234),(1458,8634058125027780444298),(1459,1121528814071316649),(1460,918845935957803149),(1461,123709890978007),(1462,7600761199081552486428),(1463,8744810635517526139046),(1464,74962293200719305290121384),(1465,103916131229846),(1466,126457662332999),(1467,8523413690482456576143),(1468,75264635363083714307678358),(1469,4746653365566915461945481910894726),(1470,69521130766643865874161798),(1471,792729752087707787),(1472,9150666051479267508390),(1473,1121523863249158325),(1474,932341339932188806),(1475,936862533691826311),(1476,10403111055),(1477,1053967119656853683),(1478,9150639029324163661929),(1479,8671005660219421368459),(1480,13355924648408021327914),(1481,968375087236792473),(1482,842273747646120104),(1484,18438258805648117498970122),(1485,13872496542763753201720),(1486,1711429987989159965),(1489,896317493198766215),(1490,1094477526137757831),(1491,1925178),(1492,16242204859),(1493,1089998116705755302),(1494,990912328840593562),(1495,1990714),(1496,1531994),(1498,101167351849095),(1499,1121520012408012934),(1500,6936818046012461760659),(1501,118209782145048),(1502,968375087236792467),(1503,1040432681274720431),(1504,123705326968925),(1505,1990762),(1506,933994),(1507,11437499272096421175318),(1508,136901614297260),(1510,828762948898177171),(1511,8486484121854260568154),(1513,85768014356507),(1515,1085495067438088337),(1517,1441214007192444960),(1518,11437247068317056942099),(1519,1819518574713471015),(1520,16645005554),(1521,4543799557155107736773363735101585),(1522,747786514375139103323181146126),(1524,123709890470041),(1526,6936696433977169379421),(1527,222657614946376),(1529,224306882388040),(1531,828762947891437703),(1532,1040432681274515591),(1533,6863017558368784269427),(1534,15053088161831360036940),(1536,940945655496914586780666634288),(1538,6125540256393235927987932551790632),(1540,1914089222441812010),(1541,932341891634380939),(1544,1121530463808970936),(1545,75264524655624065786445995),(1546,1085497267669303441),(1548,1657386792259280913),(1549,1396207697397170198),(1551,136905372737745),(1553,1396146124410265622),(1554,123709085573273),(1555,8117526762517664342156),(1556,123709823328401),(1560,891425031574052344718489354278),(1561,9187564045425673085073),(1562,130306960687304),(1563,132505983910064),(1564,1085491219214500000),(1565,1121520016233332893),(1566,11142099159290017587238),(1567,1085495068646301872),(1568,3579087224650907131951),(1570,8486484108109022879815),(1571,11585037196439035723823),(1572,72845455256526777952116878),(1573,75264561576132708304052391),(1574,111829881547431942942285874),(1575,8633913992795529773222),(1576,824242854582894726),(1577,936862535235256395),(1579,103916131229862),(1580,8929061902373466005673),(1581,127558851551271),(1582,96768164479022),(1583,2213820981119524413454),(1584,1711431636585504828),(1585,108202661326189092844003375),(1586,1121528813870096557),(1587,932341341542989959),(1590,75264635291046463315312792),(1591,1121528812259319953),(1592,788225053955334286),(1593,842269349196734606),(1595,824254950418817166),(1596,1540340481685938263),(1597,842273747645841542),(1598,2914855805465093472273),(1599,224858248552505),(1601,8929264565456276480169),(1603,792372905794208177751364730894),(1604,436900295977967656),(1605,119859250946183),(1606,55617266144289887205113992),(1609,7711459685072970612876),(1610,111829881506892948957519927),(1611,7674566190327541407759),(1612,1824007880823758854),(1613,936862535504150543),(1615,108203104088588605979025455),(1616,8855491099955487432747),(1617,10201341985),(1618,74962256293718160435437736),(1619,66800715464475091397607563),(1620,8117553796212875042955),(1621,9150666051479267893455),(1625,1035937327380496551),(1626,13577312603838504894481),(1628,1040455771018895529),(1629,986402131471908998),(1631,8929174493463661822102),(1632,72846267097939996992471174),(1633,8671005660219421614219),(1635,11142887365099632590862),(1636,299616854830509825973505589292),(1637,119857236893723),(1638,1085468127255666827),(1639,1094492919300546707),(1640,4464621029223607566361),(1643,1360149213027319846),(1645,69521167570066619963170950),(1646,569508639874179046496250413171),(1647,55616380669045303061651592),(1648,71335294317884045920936076),(1649,56825306493165181198278796),(1651,599232500292500697545736077446),(1652,554663635456612089288302166160),(1654,614091105900292572028834799814),(1656,1085468127255675049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d52418c05d1339 0x1742bb475580ba 0x2ee02e80ba8aef 0x23ba17fc05d05fd) (w 0x1742d9483b80ba 0x17602e88668b67 0x280a302c6051821 0x106c2e389b70786)) (q (w 0x20fe36d847c907b 0x29c21e7c3cf0f49 0x165e248841b0b2e 0x2e8a34ec69d0bd1) (w 0x21161f988418056 0x1a74145800d176a 0x21260e88870908f 0x277a37ec3930df9))) (q (q (w 0x212e5a989b7000e 0x1d02426c0230345 0x2bb4119464d8c9a 0x1a4c3f84741845e) (w 0x5e461846938726 0x85e0ee82168fe3 0xf8a429c05f027d 0x81c596485586a2)) (q (w 0x1e8a103c55d0c4a 0xb4c11c88578852 0xd0c5ed834110b7 0xdc40f0852e90bf) (w 0x218e1288631045e 0x21960ce836d1755 0x2ef2433c08307e5 0x19c10b427f84fe)))) (q (q (q (w 0x6ec62c42178666 0xbb45ac8c1090e7 0x1c00580fc90eb 0x117c05b86b690f3) (w 0x87e0d4821e816f 0x6542b082ef0389 0x2754107898a838b 0x222e2d18b429113)) (q (w 0x30122acc1b10ab1 0x1a2c643421f843e 0xc7c19f48918d66 0x73c322816f05aa) (w 0x8840bd81810392 0x5ee359868b0446 0x229e285835b0dd1 0x51a454c95d0155))) (q (q (w 0x19a40b748ad813a 0x1acc3a48a388cd3 0x22c6192863906b6 0xcfc45ac35b0d51) (w 0x22fe464870c917b 0x2aa462c00b16fd 0x2346034813f0222 0x173a46dc38d006d)) (q (w 0x74438c48dd8472 0x23861978bda8e33 0x2402477cc671709 0x1d402d48f5845a) (w 0x6642a2407587e2 0x23fe20d888891f3 0x12f233ac43b0ce9 0x157452a490f8876))))) (q (q (q (q (w 0x246611187a29223 0x2df248dcad902ed 0x248e0f889eb000e 0x24b41a789d51395) (w 0x8bc3d14925882e 0x24de03b8c529257 0x1ef249cc35b1455 0x25165f287d30f86)) (q (w 0x24e223fc43b08fd 0x1cdc3cc494d85a6 0x1c1a347998fa2 0x19421a3c6c50056) (w 0xd6c38e494f8e56 0x1b6c38849718b76 0x25e60f08c7092eb 0x217a4bfc8bf0c65))) (q (q (w 0x90449c4981916a 0x1a4e34983e09327 0x1e8a44cc8990e19 0x229438b49958cde) (w 0x267620f85c69337 0x2a24cfc23f0b9d 0x1c5a4dcc085005e 0x2b4424e49099212)) (q (w 0x3c444e449d96be 0x134c28640318062 0x270604c8c92913b 0x2aa4e1c5610b91) (w 0x4fa4e3c069084a 0xa8c5c149db819e 0x278e389871693bf 0x150a4f3c59312fd)))) (q (q (q (w 0x2134117485590aa 0x1c0438b484d8466 0xfcc1cd8af493d3 0xa324f5c86b07e2) (w 0xffc28840c98192 0x27c61268cb493df 0xfc22abc1af0aad 0x12724fcca811542)) (q (w 0xd6c42e449d82c6 0x8e42a3882c90bb 0x2422416c5c70b82 0xe4c25e49098726) (w 0x1eb43d987b70876 0x22fc31b49fd8f52 0x894121887c9403 0x266c36942438446))) (q (q (w 0x1aa439c898c8da7 0xff41fc86be90fb 0x139627286f087f3 0xd5c41fc83f0e21) (w 0x280e1928a00931b 0x29f2505c5ed0ead 0xe061f883f30702 0x2d7411b808104cd)) (q (w 0x253e4a785d6941b 0x147420e80890701 0x136c3ce4a11883a 0x16064f185808f3b) (w 0x1f6a4f1c4fd0f59 0x128c4d34a1785ba 0x128c4ac49a7883a 0x278c3db4a199852)))))) (q (q (q (q (q (w 0x18743d587110db6 0x286454283510926 0x173a511c6cf083a 0x15e45054a2b92e6) (w 0x1eac21d84b70f72 0x1b8411087ad0f6e 0x1ecc31c870d0d16 0x29043d24a31899a)) (q (w 0x88c44182dd02f2 0x18e4359868b067e 0x1ee43c787b3065e 0x288c51884a50f46) (w 0x124c5738a190472 0x1e8c03b8c29094a 0xcbc45e48839422 0x8e444182d30f1e))) (q (q (w 0x269c20e83f115ce 0x26d64da86389107 0x1a565e3869514b1 0x2492508c3870861) (w 0x11842fd49258b42 0x1d241928a030c66 0xefc51045fb86b6 0x4541c6895a9443)) (q (w 0x256e091813c871b 0x30da456c09f1159 0xe2c2b74a2392ba 0xe2e13e8289156e) (w 0x9f46788b2f045d 0x28d61ff877a9463 0x28e63d5898d0f61 0x28f63da8afb0ec9)))) (q (q (q (w 0x1f943f18c4d0fb9 0x1eba3eec7df0fce 0x9044aa47df9946 0x1cac48087dc8fcf) (w 0x14bc2a28a390ca2 0xb1407082690c4a 0x189c01480f9176a 0x28e61608c7b0512)) (q (w 0x16da51fc16512d1 0x11fa522c7b50966 0xf145b44a6186ae 0x17d421f817c94c7) (w 0x1eb42eb85db0a6a 0x1edc312862711ce 0x1c3438b87290e02 0x7d40f18a310f46))) (q (q (w 0x151c2b487b102ee 0x9f41348ab70c0a 0xb0451c8039058a 0x294c07e4a658512) (w 0x50c07ec065149a 0x299e003812715a2 0x299c547c4a50bc9 0x15ae0a4856b14cf)) (q (w 0x15ac1c5856314cd 0x9f41438289156e 0xb040a48a651472 0x17c084813c8513) (w 0x1f7c0aa8709024e 0xa2651c81490512 0x1334160c4410f5d 0x11ac06f438b8512))))) (q (q (q (q (w 0xa1c0a28143021e 0xa1c09380fd04fa 0x3f651c80070716 0x3f431387210581) (w 0xa1c5db40fd8512 0x3f607e8a39000e 0x3f2144c55f0f69 0x2d343d740fd8622)) (q (w 0x52405087088583 0xe2e16086f08623 0x253a2b5c8bf1251 0x253e3db87b111ce) (w 0x291251cc3cb07dd 0x1ed2532c35b0e3a 0xbe243bc6b310ee 0x19742fe8c11093e))) (q (q (w 0x222217cc17102ea 0xdf42ac4a67983e 0xbb42ff8c108ab3 0xa042ff869c9527) (w 0x185434e4aa185da 0x4c455189cc8d3b 0x257e4af82ce9547 0x1db2554c0070ed9)) (q (w 0x29b23b6c05511b2 0x6346274aad890a 0xefc1f94abd82ee 0x21a453f43bf87ea) (w 0x32cc4a94869939e 0x3f416749538342 0x114c07b848681fb 0x23c41a749cf86d2)))) (q (q (q (w 0x3f607e82c891e3 0x3f253fc5690b91 0x1a6255fc19305e2 0x904650469990ce) (w 0x2b260c9895290cf 0x25f2565c0f118a1 0x2466d497d85d6 0x11ce004847295b3)) (q (w 0x20d20e2c25d0389 0x59c4414adb8692 0x1db6027876c9107 0x234234cc0070d31) (w 0x13fc4c848d182c2 0x12e60b084b889ff 0x2ab234ec6190d39 0x182405d4aad8052))) (q (q (w 0x18160ba86048177 0x13fa3b6c0070ed9 0x4a425c44ff86d2 0x2bb61b2834e8973) (w 0x2d0c4c582f9160d 0x2bd61e183ac85f3 0x155a57bc2dd0f49 0x21ac36045578476)) (q (w 0xf8c62287ea95f7 0x45c5f646938d26 0x1f4225bc4bd096e 0xb6c2f0415b82b6) (w 0x2c164d187ae95ff 0x1240a34b078f5a 0x502097c133025e 0x6cc2f342118422))))))) (q (q (q (q (q (q (w 0x6fc577419f833e 0x228c3d34ae595ca 0x6cc4df48a38f5a 0x2bbe0278132937f) (w 0x246004800b0121 0x2c7e0a4814302a9 0x1ef2592caf70f71 0x2e6c3dc4a17942e)) (q (w 0xb7452c4b2f8f62 0x15ec38a83e09667 0xf9e1f387b48e2b 0x3bc66f48a39146) (w 0x2d6607780ca96a7 0x1e4e192832f0f25 0x11da097c12f0281 0x23bc11b4b5b86ae))) (q (q (w 0x3b426181e911df 0x130e3378bbf0332 0x29c0528161003d 0x123e2478962803f) (w 0x2ac6233895d1561 0x29fa1ffc3ff0fad 0x944384425784ae 0x28360f48a0c94ff)) (q (w 0x2fca3bac7750b9d 0x1436286851107f6 0xc2402081f703b1 0xba43dc41d98616) (w 0xb4c5c981f78ef2 0xc00080ea96d3 0x94412a81768003 0x2df65fe882e8007)))) (q (q (q (w 0x24a419f84e10d86 0x17e42fb88c90d52 0x1ecc4f3870d06b6 0x21ec11744e18f6a) (w 0x70c3dc8b2309c2 0x86416982f7036a 0x138217bc30302e2 0x6444e187b9164a)) (q (w 0x1eac4e0898d0f62 0x2d4c0708acb12ee 0x1ebc01982f719be 0x55406781230016) (w 0xbde04487a90292 0x63c17b83130465 0x1386001831d0c4a 0x171c3da848b0ef5))) (q (q (w 0x1ecc3d782f70676 0x214040800d0112 0x50409e89890132 0x204409800d019e) (w 0x5543d78171010a 0x50204cc6250292 0x48c06782f792ba 0xc01980a9031e)) (q (w 0xc0aa84e10132 0x12943dc40998292 0x1edc61484cd0e96 0x2b9c3c7832f0c42) (w 0xba437240998132 0xa7c09e44e18f72 0x49c0f2805f0636 0x28fc27087b69027))))) (q (q (q (q (w 0x17943bc87df0c42 0x21ee4d38b5089c3 0x1ed460a85911401 0x1ecc19784db0ad6) (w 0x1e3c31386250f5a 0x5cc04c49a782aa 0x136c2b5409989c2 0xcbc3da87b31762)) (q (w 0x1e3c4d382590c4a 0x24a428487ae934f 0xcf419c84a50ef6 0x45407082b9164a) (w 0x194401788c90c92 0xa6c3d2800d0e1a 0x524134827d0506 0x33c4ad411581ae))) (q (q (w 0x5dc0c7806712b7 0x1ed20c7c9ab0006 0x119448b899d101a 0x1eac15788d305ea) (w 0x2f8c4c4848d08da 0x1ecc0918ae90506 0x2b9c16086210f6e 0x119606b81750c4e)) (q (w 0x26e4119831905ed 0x1894232800d010a 0x2032119c81301ae 0x1ee417a82af0bd6) (w 0x1ed425981151416 0x35c409823304b2 0x2b9c3db82c1031e 0x18943d986210c4e)))) (q (q (q (w 0x269c4d5814909c2 0x5944b240998132 0x5e430c82c8822b 0x148438b87010a6a) (w 0x187c34e41658a8e 0x1ecc3d881650f6e 0x25d455241658a56 0x12441e787ab031f)) (q (w 0x1e9c31387ad094a 0x17a2119c7a504e6 0x11e454084330c2a 0x12441e787ab136e) (w 0xbde30e852b094a 0xc36194875b0619 0x1de41e782691845 0x1924252849105ee))) (q (q (w 0x1edc38886510db6 0x239c28042f78f4a 0xf3c3d589cb0f5a 0x1ec425284910b2e) (w 0xd2417b82330b9a 0x9a40b2423392d2 0x146c3d58a81189a 0x1c3439487b30922)) (q (w 0x5963d682330f62 0x8ce28e84911095 0x20f20b2c59702ca 0x18843d382650922) (w 0x8cc0a481650f6e 0xd2454341658b2e 0x21d41e7847c8467 0x21fc3d18b310456)))))) (q (q (q (q (q (w 0x296c35488370daa 0xbde03b87ab0472 0x2cb4103822b04bd 0x26c2ae82f70f4e) (w 0xfc4252814906a2 0x2a04248851d082a 0x15744ea88891312 0x1ecc11981651316)) (q (w 0x14bc31083b082cb 0x124428e81b90292 0x275444482391312 0x14da119c1651316) (w 0x17242a38619135a 0x234c3d383970472 0x1b6c07083cf08ee 0x1c5c388898d0e02))) (q (q (w 0x12943d5814916ea 0x1ec43d484910a3a 0x1b8c5e9850285ef 0x1edc31087110f4e) (w 0x1eac2a387ad0e06 0x124455884f509da 0x1ea43d989690942 0x8cc17b84cd0f62)) (q (w 0x185c2f4416582ca 0x317a119c28b199e 0x1e8c3b2870903a2 0xbde03b815314e6) (w 0x273c29582330fdd 0x1de2119c28b08a6 0xbdc34181570926 0x1e8c3b281d1047e)))) (q (q (q (w 0x54e03b815314e6 0x54a0abc3e70b9d 0x188411987a70f26 0x22fc5ce41538f66) (w 0x1e3c26687b505ef 0x1574558446595a2 0x12942f2898088db 0x1ed4568878f065e)) (q (w 0xcbc3a544e188da 0x146e3dc878f0a03 0x10a45df82811661 0x1a8c5798bae8d07) (w 0xb4c34187a30e1a 0x2f0c232878f0f5a 0x2b44270851b0f6e 0x54234ec4cd12b2))) (q (q (w 0xd042c88239182a 0x23243548637067e 0xcbc381c70d06b6 0x1edc5e184650f1e) (w 0x133456884e10a36 0x17ac60844e18d3a 0x23241698b250c6a 0xcbc232870d0e06)) (q (w 0x1384568878f099a 0xbdc3d944659786 0x1ed4568878f099a 0x1b842e98ba685ef) (w 0x193c4ac87ad0e1a 0x1edc568878f0c72 0x119417b835b0e92 0x13343a587b689c3))))) (q (q (q (q (w 0x1384232846d0f72 0x1196568878f065e 0x2b443c784cd0a01 0x1ea2270c7b70f72) (w 0x29f43d5875f14e2 0x25643d6849112ba 0x13843db84650f62 0x594280c61d09c3)) (q (w 0x146e3698bc282cb 0x5941fb841b0f52 0x25643d684910f56 0x59627084650f62) (w 0x279228dc3f70a35 0x146c3c789630b22 0x52c3d5835b0e92 0x1ec427081650f52))) (q (q (w 0x2b444ac87ad08ca 0x30d44b144e1899a 0x1194270841b1306 0x13344f244e182ca) (w 0x258c2c88ad10f1e 0x22fc28c846502ca 0x140417b416589c2 0x30643da42f782ca)) (q (w 0xe4c1f044658eca 0xd5c29089bc89c3 0x14660e8874c8a03 0x11fa28dc99b0d25) (w 0x11fe3d687b716ea 0x65452081c30a85 0x1ee45ba85508d27 0x100c4ec45518f6a)))) (q (q (q (w 0x83405182628d3b 0x6e00d853284c7 0x2fe2381c5890a89 0x2458e475b85e6) (w 0x2db426a82928fdf 0x190a149c4410e4e 0xb5416c8acf187a 0x20360738bdc89ab)) (q (w 0xece1d983bb0af5 0x6a60d881a90a69 0x204e0a4851d0e11 0x20de5a183c91315) (w 0x223a473c34d1249 0x1d743d086a90566 0x249619281d106b6 0x26063ea85210fa5))) (q (q (w 0x26d24c1c6cb07c9 0xd6435b49a782f2 0x10fc21c8b910082 0x140c1f283b306f2) (w 0xe4c27089850a42 0x1b8c38b8713114a 0x2e5416843b38e22 0x13861798bf687cb)) (q (w 0x229a281c5ed1119 0x151c41046b789a6 0x70413e83009043 0xb416882cf005e) (w 0xc0639388028383 0x257a3cdc32f0f35 0x2192446c3ef0052 0x186458948658c42)))))))) (q (q (q (q (q (q (q (w 0x18941d649ad8386 0x171c2d283ac936b 0x26b24dcc0071352 0x189443449ad90ca) (w 0x21a60038abf01fa 0xd241b28389026d 0xd1a09bc8690ada 0x2ed40cb802b077e)) (q (w 0x2c1a1a3c0fd0c4a 0x6fc41e89a102b2 0x4dc1a38b650ae2 0x189c4d6800710ca) (w 0x4de31289ad176a 0x30ea0acc917165d 0xd1e0a481bf956a 0x1c243da815102b2))) (q (q (w 0xd6c49c87390f6e 0xb4c43286210f76 0x8d40ee86548713 0x1e8c046819718ce) (w 0x844af43898712 0x31343d9456d911a 0x1eac32ac7b10f5a 0x189c432870d0e52)) (q (w 0x275a394c6210f6e 0x18941c4872904d2 0x1c4439388048713 0x201639387ae8e53) (w 0xe2420d870907ee 0x22361e189b490d3 0x1c43489a90b82 0x4de1c481370c4e)))) (q (q (q (w 0xb3c16881c31729 0x201c4f688028713 0x201c66887829007 0x1f7c39383010ffe) (w 0x4dc1fb841f083a 0xba440143018f46 0x3322401c8070f06 0x184440b81fd08c2)) (q (w 0x184c6688a1b1272 0x1ce431c86b305d2 0x1c9c22083b906b6 0x1aec10048178f72) (w 0x157c59e85b3080e 0x1e043c68789099e 0x1c9c22083b9102e 0x189c1ad871d1006))) (q (q (w 0xba42d942018fbe 0x203c40587ff0f0a 0x1032100c7df0402 0x20e41aa83bb0bde) (w 0x13f4120805d167a 0xba43fd87b486ab 0x1e041aa8788881b 0x1edc3d887b9081a)) (q (w 0x1ce410085070f56 0x1c441ad86db0e3a 0xf543d18137012a 0x21f2100c6270c42) (w 0xd563bc87df06b6 0x26c449d888d12c5 0x4dc0438627000e 0x10341aa87b8881b))))) (q (q (q (q (w 0x1eda100c3010402 0xd4438886db09fa 0x4dc043841f07e6 0x282a180c6270f5a) (w 0x1fb44b1859109a6 0x1ee418087f30fd6 0x188404386271276 0x1ca180c137083e)) (q (w 0x59c4d8849d1442 0x21c003841f0602 0x1ce09b8201005e 0x10740b388830151) (w 0x2a342358aec82cf 0x9840d98031005a 0x59c07880a904c6 0xefa0b3c087005e))) (q (q (w 0x1c31283ad1082 0x8e41a282d30ada 0x21c31386390d66 0x4dc03981670292) (w 0x298c4d441b38402 0x18941d689a884c3 0x6cc052826100d6 0x189c003816702c2)) (q (w 0x4dc043802f00e6 0x1743d8406b8402 0xfdc3da87b90482 0x1ae3d1807300d6) (w 0x2d543ef86930e51 0x189c1fb841f083a 0x7040708b0d1532 0x1ac1b68087033a)))) (q (q (q (w 0x21c03588fb026e 0x2e54164406b826e 0x31cc3ef893905a6 0x65c63b82350472) (w 0x1ce09b808700d6 0x31dc20e8b8707c9 0x59e0438c73032e 0x1ce035813700e6)) (q (w 0x80c5ca82eb058d 0x8d4639807301e2 0x1ac0cb8c6718ee 0x2182035c137010e) (w 0x4dc0438073893e 0x6ce03582f31082 0x107c3128b3f1371 0x26ec013827d1896))) (q (q (w 0x4dc3138ba501fa 0x1792013c06b157e 0x26e20e0c7df147e 0x107c12d899d0b46) (w 0x98643b86388403 0xb4c17681770402 0x1e8c55f8627004e 0x4dc03581b30382)) (q (w 0x7063108ba8804f 0x2532013c865004d 0x59c07e82390fbe 0x6cc0138197046a) (w 0x9e09b808700d6 0x1c0138b1102ed 0x1eba035c08d032e 0x4de39087930dba)))))) (q (q (q (q (q (w 0x11bc55d8a3900e1 0x24cc19a8c8b026e 0x6ec63b884102d6 0x249c588800900d6) (w 0x8d411c8007004e 0x1ae3ef808d032e 0x2e1c04f809d0279 0x5cc046823504ce)) (q (w 0xb2414f82cf18ae 0x33a2038c19705da 0x2c44038854d18da 0xb2414f82a118ae) (w 0x249c42089331916 0x1ac176808d032e 0x8e409b8027000e 0x210449987df046a))) (q (q (w 0x9c493806b05da 0x13840468007032e 0xf044d4406b832e 0x2cfc38483b080e3) (w 0x1c204ec5c70472 0x8c0394071878e 0x1e8a039c4e10056 0xfdc422409f84c2)) (q (w 0x4de3d78bb50e4e 0x1ac09b82d3013d 0x59e2ae8a98826f 0x1acc1698a590f4d) (w 0x1e9a0d9c0270c72 0x187c1b34201804e 0x13fc22742619392 0x98e0ce800711fa)))) (q (q (q (w 0x2774218808707e9 0x1cc255834d075a 0x2a642b1836d000e 0xb1e0b3826104c6) (w 0x37c0a2831d0ee9 0x322c5bc82cd0502 0x126c1308263004e 0x23540b4814900e2)) (q (w 0x129400481671696 0x26a41e284b10c2a 0x2c3c1638969156a 0x8454c836d033a) (w 0x2c3c1638ab511f6 0x802038c36d033a 0x25c2100c6b314b6 0x1ac3d187b50482))) (q (q (w 0x2a642a383f7156a 0xb1e0b3826104c6 0x1e8c12082010c71 0x98c03987df00d6) (w 0x59c3da816704c2 0x59c542896882cf 0x2724038852f058e 0x242ef407186da)) (q (w 0x806098884482cf 0x80401080230599 0x212a0b3c5fd02ce 0x59a100c00716ca) (w 0x2a0404f41678c2e 0x52449382d3013f 0x147401588410c32 0x2a8c10083f31352))))) (q (q (q (q (w 0xae098800700e2 0x204c1698619013d 0x14ac42589a9108e 0x1c03884a1139a) (w 0x234043813102ce 0x2a9a015c49b0056 0x16344d7409f8012 0x65c633809f124e)) (q (w 0x27320b3c007011a 0x8e42b3883d0936 0x1acc1928a5b0512 0x59c3d180710c72) (w 0x1792015c7a70056 0x12940158149037e 0x13b44b4402b8922 0x1c42e2802a82cf))) (q (q (w 0x1cf2015c491004e 0x254c16781bf8042 0x26a41d28a810ad2 0x6cc015806b00e2) (w 0x6ce01580730fbe 0x291c30e8af50139 0x1c417682f112a6 0x1ac01380070012)) (q (w 0x6fc4d481b30056 0x27456482ce813b 0xac0358071037e 0x37c09f8152813b) (w 0x14ac3108aa11916 0xe6c54283c51536 0x126424a896d02d6 0x2b1436089a9149a)))) (q (q (q (w 0x3e41b589670d8e 0xac0388009013a 0x1c42088a4c80e3 0x37e192899e813b) (w 0x1c9c3e886eb072d 0x1ac03987a30fbe 0x1c41fb809d004e 0x1c9c427806b8056)) (q (w 0x1ac015813680e3 0x3e43638afa80d7 0xac3d7807100d6 0x1ac03987de80d7) (w 0x28844b0402b8056 0xbc043883510d6 0x1ae07886c70292 0x22b2038c2eb1919))) (q (q (w 0x28c43580d908ce 0x1ce53480670416 0xb406c83650951 0x1cc0bb81930062) (w 0xbc035815500e2 0xac0a48709010e 0x24b4676402d81e2 0x1ae00386b88063)) (q (w 0xc3a016c02d0fbd 0x1792039c0070116 0x16a04ec1550926 0x255c1cf806314f6) (w 0x16c450140638106 0x178209bc3970de2 0x70c5c041538f26 0x16bc31941938a7e))))))) (q (q (q (q (q (q (w 0x3c404f41b3867e 0x70e612851c837f 0x2962100c7430f69 0xefc1a742619142) (w 0xa16229828484c7 0x291a131c36904c5 0xdc400480291642 0x15da163c5890e06)) (q (w 0x1ecc46987b7122e 0xda447a43018c42 0x12b43f0430f8e1e 0x1cd42fd43559002) (w 0x1cb436185d106cb 0x1c4c2c9894b0afa 0x279c31c864f0e2e 0x1b0c1b24367864a))) (q (q (w 0x174439985b686cb 0x252c2be872d06ce 0x193c38b87130c96 0xc944f384610c72) (w 0xd9e2c98a030772 0xee41b3837d13e9 0x223c3bd85b705b2 0x18e435987170c96)) (q (w 0x280c19289e708c2 0x10d44c243678b26 0x59c58a436b89ae 0x30a44418a2282cf) (w 0xe961138b0886fb 0x231a1d6c2f5055d 0x16448043b18536 0x1645b243b987ea)))) (q (q (q (w 0x1bc202cc37506fe 0xa642f043bf89a6 0xf1636189e113ce 0x2ea1f2c55d1825) (w 0x14f2206c1970332 0x10c64c5855d07d2 0x1e7a207c40f1509 0xc9442f44359336)) (q (w 0x114e13285c6889f 0x25aa235c60b0bc1 0x11be0f9800d01da 0x2a7a255c3970ef9) (w 0xca43a544ad8a3e 0x13862f689e68653 0x263a276c6210f6d 0x148428b44ff8706))) (q (q (w 0x192c23585b68a2f 0xd0c45f86af0c66 0x159e12c8bd688d7 0xf7e1ef85090975) (w 0x133e26784d1119d 0x9cc483821b0611 0x15a6139872c89a3 0x2b7a2b6c6cd07c5)) (q (w 0x30e22d1c07707e6 0x106c1f845af8836 0xd2c1c180308b63 0x244c18440318ae2) (w 0x205436487fc8ae3 0x261431587468bbf 0xe4c38b87130af6 0x1ad454a84348bdf))))) (q (q (q (q (w 0x75c340867f06b2 0x194437f83930b02 0xfdc20189fe83af 0x20543fe85df1212) (w 0x177e3f787b686b3 0xaba2fdc3e71271 0x20ba089c11317c2 0xabe1fe85bb067a)) (q (w 0xaba1fec2f71851 0xabe1ad871d0aa6 0xb941738a091801 0x2d7c1fe433f867e) (w 0x17942ddc15107fb 0xa30bc1550c2b 0x18765df84290502 0xe5a30fc88f0f4d))) (q (q (w 0x11d43b2462187ce 0x19fe5c6881088eb 0x1a4e21d85ed0e8d 0x136626c859b0ead) (w 0x6b413982d503b1 0x1abe04086ec83b3 0x1ae61d38a431951 0x1eda147c5cd051d)) (q (w 0x17fc3db42818502 0x17a62f487b68bff 0x180a294c5290f6d 0x173429746038b9a) (w 0x178e2f187b68a5f 0xa322eec5dd0f6d 0x173422e428d8b9a 0x113622687b688bb)))) (q (q (q (w 0x116a22bc5cd08ad 0x11543db445b8b9a 0x18a62e6862888ab 0x1eda2fec5fd0f6d) (w 0x1734296428b8516 0x1b0654887b68a5b 0x2cda363c5cd148d 0x20cc3db46cd8b9a)) (q (w 0x16262e685888dbb 0x1eda375c5cd1895 0x173406046ed90da 0x1c0e2e6872e8183) (w 0x3162394c5cd1905 0x17343b0472f8b9a 0x12fe2e684be8e67 0x339a39ac5cd197d))) (q (q (w 0x1734085473d8b9a 0x52e0a587b68217 0x21ca302c5cd0c09 0x173443147438b9a) (w 0x1be2e6806e8eaf 0x1eda3b0c5cd13f9 0xbe43db47759526 0x1e062e68ab685f3)) (q (w 0x1f723c2c5cd1535 0x17344a747898b9a 0x1e7e55087b68f1b 0x1eda3eec9cf0f6d) (w 0x173423f42338466 0xa1614287b688ff 0x6fa04fc5cd013d 0x173406441bf8b9a)))))) (q (q (q (q (q (w 0xb1e2e682c68193 0x44a341c6830f6d 0x18743db41138b9a 0x18763b389188b9b) (w 0xc323b3c16111d1 0x1c6a08cc11909b6 0x24243df430d8c9a 0xb1e0cc82c68c9b)) (q (w 0x1c6e38b85211811 0x15f23dbc7e30fca 0x1c5c3898909179e 0x18ca3dfc1c70b22) (w 0x260439683250ba2 0x1c5c3a487130afa 0x16443df862706b6 0x16143db8585038e))) (q (q (w 0x116a2e8c591038e 0x26242d484cb069a 0x15400582090b0a 0x1efe2f68a248f6f) (w 0x1f861ad87490b22 0x17462c285d10f65 0x66447c84850d8d 0x8240f7800b0a5e)) (q (w 0xf6c16347e58b0a 0x34c0a242c78332 0x24fc11383e48fd7 0x1f6c2b487ca844f) (w 0x285c192897e8ad3 0xe961d2853e8f97 0x15a42f687cb10b9 0x1f9411383a50a8e)))) (q (q (q (w 0x164431485a70f6e 0x174429783ab038e 0xeae2c2820903de 0x1f3a06dc0db0289) (w 0x2b7a2b4c7cd1212 0x176431b47b7803e 0x1c841ad87491416 0x124c17e80dc8bb3)) (q (w 0x1dda06ec6030bb2 0x2b0441787e906b2 0x51406b801f0f6e 0x2d1c3d1862701ba) (w 0xdc42a385610b7a 0xb840cf86970a7e 0x174429781c70b22 0x12c02a800b000e))) (q (q (w 0x79418b831300a2 0x16a41e4834d1312 0x8242c283ab0b4e 0x3760bc87a0803f) (w 0x29411c85bd165a 0x12c0e381690f46 0x236c51781e500a2 0x7c4cb89890792)) (q (w 0x1c2d385d10a5e 0x8241d585a9069a 0x43c08941698b0a 0xc4c5178169094a) (w 0x16a41a68989062e 0x14bc00f8997168e 0x16141d585a70ba2 0x16442ec410f8412))))) (q (q (q (q (w 0x25dc58d41698c4e 0x5a217ec55d1566 0x265c5a382fd021e 0xeac10485a7003e) (w 0x43e2c2852f0ba2 0x294112853b0b45 0x18e411c868b1612 0xb243d181790f42)) (q (w 0x51406b82a5006e 0x7c4cb8b47021e 0x16a42d383490792 0xc4c18b81e51312) (w 0x15402580510756 0x14bc10481c7000e 0x1ee200fc5d10b0a 0x28ba052cac10c26))) (q (q (w 0x29406885d90226 0x189c2c886511052 0xc5c1638227069a 0x2ca400687eb0a8e) (w 0xe942b08b470b7a 0x169c2e8852f03e2 0xc4c4c485a907a2 0x161400f81f30632)) (q (w 0x15a43ea401f8412 0x2dc41408b38814b 0x7cc6668683168e 0x16142d384ed03de) (w 0x151c30940d18412 0x44e32687c6821f 0x292087c739021d 0x2c2411c80a5911e)))) (q (q (q (w 0x71c2c886a9021e 0x16142d384ed1602 0x43e1ad801f0412 0x71c2c882dd0225) (w 0x43c16980d10b0a 0xb743e04113803e 0x43c16980d10226 0x1ff2068c01f1602)) (q (w 0x3443f488151212 0x2c042c281c70b22 0x14ac3cf40d1803e 0x292089c775021f) (w 0x304411c82d3116a 0x95c5a385ff07ca 0x3442d483c903de 0x13b458082090b4e))) (q (q (w 0x16440e38585003e 0x16f452480a482d3 0x18e45b786b30472 0x71c2c881690346) (w 0x44c2ff81f3000e 0x13b40f78257168e 0x169c06885a90792 0x161400f8b010412)) (q (w 0x1ec44728532803f 0x151c1a887170e02 0x7c41f882291612 0x104453d81f309da) (w 0x16a41a683c30f16 0x2962c2801f0412 0x136c180873b0c19 0x13b448b878f0f56))))))))) (q (q (q (q (q (q (q (q (w 0x1ee45a387eb0f5a 0x29418782270bce 0xc4c584852f0a8e 0x3418c862709da) (w 0x26a40f981f10452 0xf0c1e88a7b07e2 0x16144c485a90822 0x1f4a00fc01f0412)) (q (w 0x169a052c7d50e8a 0x7e2c28209003e 0x1ec43d988e50d21 0x2bac099814281a3) (w 0x7be2a489c482d3 0x7c62dc85590b6d 0x1f543e98c9f0f79 0x826139871883e7))) (q (q (w 0xf3a0a7c14f1061 0x44405142a5894a 0xbf611c887e858f 0xbea180c20b0669) (w 0xc942f042a38546 0x58c5f481c285f7 0x16a41e183ee82c7 0x107c5eb899d15fa)) (q (w 0x22620e1c089046a 0xfdc21a430f84e6 0xc5e48387a68627 0x1c2a1acc1df1815) (w 0x77442643ab847a 0x232c3cc43c382e2 0xae400b82b68793 0x96c03380aa802f)))) (q (q (q (w 0x10dc23087468573 0xd7e21d835e87a3 0x115a21ac259106d 0x226c281445788c6) (w 0x12a441b834e8a07 0x156616e83408953 0x2ea2b0c5930e35 0x3e404f456980d6)) (q (w 0x168e34687088b0b 0x11e22e8c84f1145 0x1eac21986511186 0x1f5a241c48301c2) (w 0x15c09f45d99326 0x58442945e7809a 0x80420587ae8c07 0x8063d987650f6a))) (q (q (w 0x179e0a485e702a9 0x2c02309c3b9046d 0x143a22cc45908b6 0x102e20589550dde) (w 0x143e242848d10c1 0x17a65b1852b0bd1 0x50a326c45d0295 0x1932346c065194e)) (q (w 0x2dc2278c34d09e2 0x23b42d288ed0b42 0x193606b813c8b4b 0x28ea10bc251042d) (w 0x15ac2f085cf08c2 0xf9c1a1425193ce 0x1c6604c87088ddf 0x29b239dc09902a1))))) (q (q (q (q (w 0x2a0c52647778902 0x290c09281408f6f 0x29640ec8a5a8f97 0x7e40ed41d9864a) (w 0x7e6207896483b7 0x171a207c95d1171 0xbac0bb47db9692 0x1fae08a84748fcb)) (q (w 0x1fbe3ef87ed8bca 0x1f5a0a6c14d0e6d 0x1cde3e488191666 0x1fce03e807b0c75) (w 0x1e623fec54f0c19 0x2f345fd479985d2 0x20c4b28a108fff 0x21621fac3f507da))) (q (q (w 0x126465544c5898a 0xd040d68a749003 0x6b6359864f0686 0x2bc2401c5211021) (w 0x109c58a40d581aa 0x67e0cf81a4884f 0x1e9a0d2c7851321 0x1a62407c76501be)) (q (w 0x16fc1f8481386c6 0x664045889716ba 0x16c438480de902f 0x88206fc185074e) (w 0x74406f8077047e 0x205c31c868b0f46 0x2c0429787b3074e 0x6143b240df8f4e)))) (q (q (q (w 0x1eba06fc62701be 0xfb42d183f70de2 0x13fc1ba4817882a 0x132c266881707d2) (w 0xdfc0458cdd0906 0x2c00384711552 0x331a27fcb01074e 0x205e3d18765047e)) (q (w 0x1dc04586390d16 0x1e643c14819830a 0x29342468511100e 0x1c4431c889f0d66) (w 0x104422386b90c82 0x16c41f883f7125a 0x13fc3d58a8b030a 0x189c40c83a701be))) (q (q (w 0x237446240df8c46 0x1e8c06f828889ff 0x29a27fc79309fe 0x5442f2841d1106) (w 0x12427f814902aa 0x13843dc4049809e 0x17943d984a509ff 0x2c0431187b502aa)) (q (w 0x1e4c144464181be 0x190406f808b0f46 0x1d0c13347838f26 0x12162428b1a8e87) (w 0x1e4c32080df02ad 0x1e4c32082888f33 0xdfa144c0df0f46 0x1eba403c3a7000e)))))) (q (q (q (q (q (w 0x119c26548199076 0xd3c1d38807088e 0x66446e8b5c9067 0xa24413881f1066) (w 0x12432087830f32 0x1dda024c3a70f26 0x1ae424187350332 0x1c0458ae1103e)) (q (w 0xa260248b01074e 0x1ae41a4836107e9 0x120c3994349874e 0xd8658080070692) (w 0x20c34587bb198d 0xd84403863900ee 0x14f21b0c7a30c46 0xd8c52783ed16aa))) (q (q (w 0x1dc041824287eb 0x116e231845a8487 0x14bc08583f50d72 0x2c041d3800b0c46) (w 0x37c024828906c2 0x50c14e828e87eb 0x20045a5816b0596 0x4c4241852f14de)) (q (w 0x20c02384630c46 0x216420788b90692 0x4a4144836107ea 0x2c041d3800b0092) (w 0x1792023c62701be 0x5240aa815110f6 0x1c02a8ae28093 0x11c04583a710b2)))) (q (q (q (w 0x1243c985ce81bf 0xe9c40f8a430513 0x11c039808b0472 0xd243bb84ca8693) (w 0x37c42c8ae1000e 0x132a1a4c08b074e 0x207c4ac8131088e 0xd861d3808b07e2)) (q (w 0x13340a486f10791 0x23cc35c84cb0142 0xfc41fb881f088e 0x6d436681b70096) (w 0x18e435981a302e6 0x2b845ae8afd1612 0xd240038ae303be 0x37c580862306c2))) (q (q (w 0x22c1d3885900e6 0x9343b4404b808e 0x18e435985cf0682 0x1acc0528737064a) (w 0x12c43587090c72 0x6d40b98b090d9a 0x2d740bc81a315fa 0x2b8c0ef83610692)) (q (w 0x1c06f8b010c46 0x1cc1f88ae106a2 0x11c04583a710b2 0x4b409482888097) (w 0x4c2039c8c50472 0xfc440f8959175a 0x29604583a700e6 0x23cc44984590995))))) (q (q (q (q (w 0x22c06fc3f10016 0x68e039804b074e 0x6d65ae8afd1611 0xe9403a84630d71) (w 0x11c57081b50b7e 0x24b43118b010a5e 0x207c025837f07e2 0xe9c0398185000e)) (q (w 0x94c1ac404b8116 0x83402d404b8096 0x25745d6405b83be 0x6161f8886b00eb) (w 0x1ce04583a700e6 0x12c03980a50345 0xe9c2758bac8097 0x296470878e80e7))) (q (q (w 0xe9c039813107e1 0x11c41d380de80e7 0x242c26540df80e6 0xe9c06f87ab1126) (w 0x1d4496407380e6 0x1ce1d3807307e2 0x1ce03983a70309 0x12c4ac88b71025)) (q (w 0x4c63dd894481bf 0x106c34b86390d16 0x1e8c023800707d2 0x1cc04180770096) (w 0x2c04311852f0c4e 0x1a64240845a830b 0x2c2658b01030a 0x4c20c2c04b074e)))) (q (q (q (w 0x18e41c1868b131e 0x1e8c31386231556 0x256404180770096 0x61406f8047116e) (w 0x3440f940df80e6 0x1c344a486510dfe 0x4c604187ba81a3 0x17242c8854701a1)) (q (w 0x8e4098892d0b8e 0x1dbc31c868b128a 0x111c31186270a5e 0x12c3d18047000e) (w 0x346580807300ee 0x251411c8a230261 0x132c20786390d16 0xe9c06886270c46))) (q (q (w 0x1dc02587a3008e 0xfa466040d180e6 0xfb403a878a830b 0x251411c8131030a) (w 0x1dc02386390d16 0x188c313804b0f46 0xe9c003807301a2 0x14fc2a3820080eb)) (q (w 0x18e4345824302f2 0x1ee2041c0830f46 0xd6c39c89170c1a 0xb8429f80d18a8e) (w 0x14bc03a8083033e 0x1c31186271602 0x11c06f80730096 0x1ebc272878e80e7))))))) (q (q (q (q (q (q (w 0x1e9c1048b0080eb 0x11c31187a50f66 0x4b408b804b0f46 0x9a4065404780e6) (w 0x8fc03c82208097 0x20e0cc887480e7 0x147206fc9e91389 0x2242a6412d8702)) (q (w 0xf9c30f41318332 0x20bc44a888e830b 0xd6c35487b903ee 0xcb41738642833f) (w 0x1aa456685cf1272 0x11fc3d541a386b6 0x216042854c836b 0x2d8c0108625013d))) (q (q (w 0x8d452b82ce8043 0x65c0038b11162e 0x65c010886f059e 0x21bc1f58234813f) (w 0x187a0dbc1970042 0x28fc1ad86a903ee 0x8e40db84750bca 0x21bc04f80f1046a)) (q (w 0x2b12010c1970042 0xe5454b409f81f2 0xc24020830a81f3 0x8060708a60836f) (w 0x8261ab89830e21 0x1de2121c0f503ed 0x20dc526424d8932 0x157430284f28513)))) (q (q (q (w 0xd261d8866e8617 0x5da1b0c8d70f45 0xc4409f803301ae 0x17c0408149118a) (w 0x1d521c1c1550e12 0x151c42a43958e42 0xe9638889710d96 0x144a1d3c0f31349)) (q (w 0x2fbc0b743b18a1e 0x2a41e580a08793 0x2a649387a28143 0x5541f5cadb1485) (w 0x26cc1facb6b0fbe 0x28c2638a12888f 0x5240aa883500d2 0x111c38487df005e))) (q (q (w 0x35c313830088b3 0x2ac22c87670286 0xfd40a4883500d2 0x1f7c384802f02aa) (w 0xa8c0a343f5888e 0x5dc06b8071074e 0x126407982b904ba 0x1a40a4802f0156)) (q (w 0x124c3848155106a 0xf4c10785a68547 0x13c41518b63075e 0x240038a13097e) (w 0x28c04380ab07ea 0x20d40348149005e 0x1fbc249870902aa 0xe9e24987088547))))) (q (q (q (q (w 0x122421143f588ea 0xa8c1fa802f0fbe 0x11660ac87b4888f 0x8d411b81bb0405) (w 0x116e24987ec846f 0x2843d8823900b9 0xfdc0a4802506de 0x20d424c87b9088e)) (q (w 0x1f7c2468b490f6a 0x96151845b0e12 0x118e22d8a1f0fbd 0x15243fd833d12e1) (w 0x12643dc83f708ff 0x1f7c2468b490f6a 0x1206151845b0e12 0x150428f8b450e29))) (q (q (w 0x5c403b80230ae6 0x164c18083350142 0x2d8c09f87b301ae 0xfdc0a4845d0266) (w 0x12641c38155088e 0x1ed443587a90796 0x1c384848d1692 0xa8c4ae84810f62)) (q (w 0x20d401284630012 0x1d1a011c45b0fbe 0x8c58085ed095a 0x118c21984810f62) (w 0x2d2424c87b9004a 0xa8c38487df091a 0x96276802388b6 0x943d8878513f5)))) (q (q (q (w 0x24011862708fe 0x12643dc80f307ee 0x1f7c2468b490f6a 0x8e151845b0e12) (w 0xe4c38886e3096d 0x10cc22e8b630f66 0x11fc3d8836f090e 0xfdc00486270f5a)) (q (w 0x1ed424c87b901e6 0x123443587a91692 0xf2c0a480230e12 0x1f7c0aa82a3106a) (w 0xc3c50b402588b6 0x118c0ce84330f4a 0x1ec42a3836f0a86 0x1b942f6847f0c1a))) (q (q (w 0x5a4580835b0e72 0xf2c3da8023004a 0x123441a87b91692 0x554384895d0932) (w 0xa8c1fb845b0fbe 0x1382011c149000e 0x4a43d98143063a 0x5540a4805f0c46)) (q (w 0x49426540258e12 0x12643dc40a188a2 0x84c3ed87b5004a 0x50c06b8301066a) (w 0x17c094860309de 0x52458080a1001a 0x1c240aa87df0046 0x941f587de804b)))))) (q (q (q (q (q (w 0x35c180402582aa 0x28602f86030286 0x3ce3ef83a11069 0xfac0a0829d0421) (w 0x34067845116b2 0x1f7c011814901e6 0x55401288ab02aa 0x1fac24980258046)) (q (w 0x28640a840f3804a 0x9601280f30bca 0x1792079c3250e95 0x332c3fc4129822a) (w 0xf2c4ed845c8267 0x1eb20b8c34d078e 0xd443d480250626 0xcf426b833e8427))) (q (q (w 0x1d2c359871d0e92 0xabc31c835b0dca 0x1ecc5b183250f6a 0x12645a487b90426) (w 0x1e9c38487df091a 0x116c3d480250f5a 0x5c4063845c8427 0x1ecc160847a82e3)) (q (w 0x1ed421987ad16c6 0x5242438171064a 0x12343848b4902aa 0xc420b8c7df106a) (w 0xc7457788bd0472 0x1e94097813f05ba 0x43407a80ef0212 0x554012814902e2)))) (q (q (q (w 0x1ee410987a90f4e 0x20d41e5895d0932 0x17a2084c45b0fbe 0x104c41a412f8bfa) (w 0x5c608487df0e12 0x107423a816302a1 0x1e8a084c10902e2 0x2ec3d741718112)) (q (w 0x124c3dc80230427 0x151c30387b4853b 0x1f0c47185370472 0x2094542807706a2) (w 0xa8e0c186510dfe 0x1ecc4248c971239 0xa743d281830546 0x5243d186390d16))) (q (q (w 0xd3c03487b10f4e 0x4241fa8497091a 0xa7624987b902aa 0x5dc15584490509) (w 0xcc12c8a7f02d2 0xe043d9852b071e 0x2b5c41380a3014e 0x18c006829d0112)) (q (w 0x1ec401280230292 0x12341a780690f72 0x55408483f5092e 0x4a43ef41698926) (w 0x1ed2094c3f502d2 0x164424b875112c6 0x1fbc08485ed0f7e 0xd6c3a487b90f4e))))) (q (q (q (q (w 0x3bc2ef41698f62 0x1fec19e8b3a850b 0xf4c2c885a10f6a 0x1ee41ad871d0746) (w 0x2c9411c88bc853b 0xc7408b80bb11a2 0xe4c25b84bd0f5e 0x52441a829d0f66)) (q (w 0x1ec438886e30046 0x10cc384805f0f72 0x1eb40a5810906e6 0xa1400687a9004a) (w 0x185c01181290fde 0x1f0c3d1429d82d2 0x28c11c800300ee 0x17c06b81070156))) (q (q (w 0x2bbc08680a28157 0x3d43d280ab027e 0x1ec4006805f053a 0x42401181490e12) (w 0xa14012814b0c2e 0x124c09487ef02d2 0x12643ef40ab8fde 0x1ee2055c0ab0922)) (q (w 0x103c0a5849901e6 0x941a787a70782 0x41e26680ab091a 0x12f42bd845f0885) (w 0x1c3437189490976 0xe4c1e985910e22 0x14c45b187b3075e 0x1eb408b80ad0016)))) (q (q (q (w 0xf7c3d7410d8f52 0xe3c38886cb0dc6 0xd4408687e107a6 0x1eb43dc84870f52) (w 0x45c0638a9d0f4e 0x1a409f84930932 0x11c424b834f020e 0x3bc08480250292)) (q (w 0xe9c06780ab091a 0x9643d1409d813a 0xb1a083c94701df 0x52458f814715de) (w 0x52a086c70902aa 0x133453e840f01e6 0x125c0558109021a 0x12643dc80250f4e))) (q (q (w 0x8c04e800d00be 0x3ce249870902aa 0x2342086c4cd0d49 0x1c34464810d0142) (w 0x28638481550292 0x1ecc2c882390df9 0x52c5b183d311a2 0x2bbc3d487a30142)) (q (w 0x1dc2d180530102 0x943d687a70212 0x1ee42468497069e 0x274006805f0932) (w 0x124c38481550046 0x169a029c0f3063a 0xf4c1c98591020e 0x180c2f387b3022e)))))))) (q (q (q (q (q (q (q (w 0x17c3d6814b16c6 0x41e3d4870902aa 0x55402f85e707a5 0x4ec050410d8e12) (w 0x82c08387e1021a 0x98c05180a70222 0x17c079831d00a6 0x1e9c006834f0f72)) (q (w 0x125c24c81550e12 0x52404e8493091a 0x2ac08480250046 0x14e27680258fde) (w 0x27606b83310279 0x1ea403b83930e45 0x2574031868d06a2 0x1eb427b88430f66))) (q (q (w 0x2c0c31380f50c4a 0x78c0a1813d01b2 0xccc4ad800d024e 0x8c0a4817500ce) (w 0x1c240aa87df004a 0x3d44df88a88143 0x9404e81431606 0x271a055c0330292)) (q (w 0x18943d940d984ba 0x1ee406c87b509c2 0x14c0a48499106a 0x1f7c05081770066) (w 0x554012831d0e12 0x5dc00587090156 0x1f7c0aa8127013a 0x14e0508149004a)))) (q (q (q (w 0x9741fb877b0f69 0x240c3d980a30472 0xcc02981eb00a2 0x524093809d02ee) (w 0x1c240aa87df004a 0x6ec45440518142 0x4fc0bb803316a6 0x3409180cf013a)) (q (w 0x94011814900a2 0x28438481550fbe 0x8c03488348047 0x8e3ef81550e12) (w 0x8a012c1b30c1d 0x7f431b402388b6 0x16d42db816f0a12 0x17dc2028ab90d76))) (q (q (w 0x229c31585b48067 0xb5c3068033080e 0x232438e873905be 0xce386835b105e) (w 0x1c258836d1585 0x7241598308800f 0x5ec3f9864309aa 0xcf416c82d50672)) (q (w 0xde428840518d16 0x1e8a029cbf308fa 0x543a240a196de 0x10c2c040138026) (w 0x1cfc3fb40158082 0x94c3d140a38f2e 0x3660ee87a28157 0x2bfa079c1910f45))))) (q (q (q (q (w 0xc944604107864a 0x436190821e8213 0x1782088c2611139 0xba422087050c5e) (w 0xd7c33984ce8253 0x1c9c36d84fd06f2 0x1eb209dc7110882 0x1eac3d887a90ebe)) (q (w 0xfdc11c898a8287 0xfec36884448297 0x230c45286f709ba 0x194438b84410e4e) (w 0x31942338c2682d3 0x1e8a0bdc0670cba 0x95c3d1419195ba 0x42e0858ca48367))) (q (q (w 0x4da0ddc55d0acd 0x94c1e141dd8582 0x68e56781a283c7 0x1eb43d9843b0bdd) (w 0x7620f5c7ab11ca 0x1c34351835b0d52 0x19ba0fec77f03b3 0xc94128420b846e)) (q (w 0xce2a48032843f 0x94616083250ad5 0x94e237828b118d 0x1f2212ec2f30851) (w 0x9863de87c7043e 0x28b2131c36506cd 0x115414580ed024a 0x5e33b8016850b)))) (q (q (q (w 0x18e40d6c23b0359 0xa76192839703a2 0x89611288670445 0x82e0cc83490415) (w 0x54a0a6c2e90299 0x244363415385a6 0x10a43ab87e48123 0xa8e12c8199038a)) (q (w 0x8bc5b182530019 0x6643418b5d0c62 0x31e41f6422f84b2 0x22c1dc88d884a7) (w 0x2772155c06b001a 0xace20d84150842 0xfcc0bc80771239 0x20ac30642c78a8a))) (q (q (w 0x170411c854714b6 0x183216bc5ed0b8e 0x1acc4148a5b112a 0x164431987530e9e) (w 0xb5e2f6832505ae 0xaae1b487dd0555 0x6b631c81ad072d 0x22412c8c490385)) (q (w 0x162c46c41c3883e 0x2d4408580890a5e 0x18e4359844e85bf 0x7e61b481f8861f) (w 0x3ea188c20b0f45 0x144c1d884c50016 0x1932003c089000e 0x15402f887918ae)))))) (q (q (q (q (q (w 0x249c46c820b0006 0x22402ac199046a 0x664048820a8113 0xb8c323850c8123) (w 0x42e08587a28417 0x2b1a11ac4cd14f1 0x17b42eb83d104de 0x1944395835b0e72)) (q (w 0xcd647c87a28627 0xd7e0cc87ff0019 0xd3c3ae844b0095 0x4fc1b1831d00d2) (w 0x1a2c11a82c70282 0x1e8c1ad86390e92 0x524297808901da 0x33c3d987a70046))) (q (q (w 0x12c400681250fbe 0x5540238709083e 0x4fe11787a28097 0x1ee2117c2850019) (w 0x8c43d1423585ba 0x1a9c16987fa8463 0xa162c283730e7a 0x1e8a0bec27702f9)) (q (w 0x2d041ae42778c26 0x7342cc857c86bb 0xd8e2b487a2839b 0x1c6a1b2c72517e5) (w 0x151c2c880df0436 0xdb611c8c3f133a 0x16c2035c06b0f45 0xdbe20d893d0dce)))) (q (q (q (w 0x9617285f90049 0xbd62ff82f50c35 0x1f3a125c24b0689 0xffc3e64379877e) (w 0x92e16c824a8703 0x5da13fc2ed04fd 0x95e12b83a18cba 0xe8e4bc8c7702ed)) (q (w 0xde21d3c01f0b8d 0xb4c18543798702 0x1aa452d8a590472 0xbc4397438186b6) (w 0xec60e8872c875f 0xbe21b2c3c506c9 0x157412c842b0dba 0xc3626d830c84b3))) (q (q (w 0x9be13783270eb9 0x4403f863f0ca5 0xd4454083ec8023 0x7cc3e989310a8e) (w 0x122c1c5407f9302 0x1fa42f68aae83e7 0x268c0b443278fc6 0xe2e29185da82d3)) (q (w 0xefe3dd8adf0f85 0x1ec447289170199 0x13e417b40cd8f4e 0xf062138b1502ce) (w 0x1e8a1e1c8e712d1 0x7a43d1418d831a 0x7860f087a283d3 0x1e8a0f3c1e70f45))))) (q (q (q (q (w 0x2343d14197832e 0x66e0cd87a2811b 0x97a047c219011d 0x7943d1425f8432) (w 0x6660cc87a283cb 0x1e8a116c22d0f45 0x864049422b8456 0x22e04587a28127)) (q (w 0x1e8a114c2290f45 0x9543d140818102 0x77e0ef87a284ab 0x6821e2c8eb0f45) (w 0x1af43d141a18432 0xf464a087a28797 0x1e8a1e9c9430f45 0x86466e43df95ae))) (q (q (w 0xfb658587a287d7 0x1e8a1facb310f45 0x2d743d143fb940e 0x101610c86c487ff) (w 0x1e8a207c8d90f45 0x225c3d141398272 0x6f610c81bc8827 0x1e8a20acc770f45)) (q (w 0x32943d1442198e6 0x30610c80c08853 0x2b62219ca5d0f45 0x2b843d144438432) (w 0x111e67887a2888b 0x1e8a1d4c3a90f45 0x33343d144499986 0x113e25c87a28897)))) (q (q (q (w 0xb8200ec2190039 0x2d3c3d142e18432 0x10ae21587a288a3 0x1e8a1edc3db0f45) (w 0x1d043d1445b9236 0x117e10c892288bb 0x1e8a231c7570f45 0x21343d14467918e)) (q (w 0x11ee3b687a288df 0x1e8a23fcabd0f45 0x28c43d14481977e 0x121e10c89528907) (w 0x1e8a04cc0990f45 0x23bc3d144898986 0x124e59587a2891b 0x1e8a24bca0d0f45))) (q (q (w 0x2b943d140038006 0x6fe0df87a2895b 0x1e8a25bc6af0f45 0x17343d144b98d06) (w 0x12fe10c861c8977 0x1e8a206c40d0f45 0x10d43d141e383c6 0xd661ac87a2886b)) (q (w 0x1e8a113c2270f45 0x1c643d14217842e 0x131639d87a28987 0x1e8a263c7430f45) (w 0x86440b40498092 0x4c609887a28433 0x1e8a041c0830f45 0x6ec3d1405b80b6))))))) (q (q (q (q (q (w 0x8de11b87a28377 0x1e8a265ca7f0f45 0xd243d14085810a 0x8601087a28693) (w 0x1e8a1c1c3830f45 0x2443d1425d84ba 0xe8e1d187a28123 0x1e8a12bc2570f45)) (q (w 0xa143d143af875e 0x1e00387a2850b 0x1e8a1afc35f0f45 0x9643d142a38546) (w 0xb7e16f87a284b3 0x1e8a155c2ab0f45 0x2243d141c38386 0x15602a87a28113))) (q (q (w 0x14a2267c0230f55 0x5ba26ec51f192a 0xcc2f0416f9932 0x133a019c7a7064a) (w 0x1eb416089050a06 0xeec2cf44e5864a 0x280c0ff85f70a9e 0x22f427d86b7105e)) (q (w 0x188c3d682c1064a 0x1ec43dc87af0aea 0x2c9401987a7164a 0xac43d787b90f62) (w 0x7fe22a8a2c8067 0x1ec21ddc2b10831 0x127423a44198ff6 0x8e461c8617085a)))) (q (q (q (w 0x11561928149117a 0xac459284190f6a 0x1ee43d380330776 0x203407486628067) (w 0xc161828183057a 0x1f0c438803d03b5 0x3a431d41db8fa6 0xb540ed44eb901a)) (q (w 0x1764120855f0496 0x1a2c1ad86a90fae 0x15d40ec41db8c72 0x1ed2278c7a709df) (w 0x15d40ed84f38efe 0xe3c47b41db89e2 0x1cb44c38a03038e 0x1eb421d87af0582))) (q (q (w 0x188c27bc273099e 0x76c27cc52d0f4e 0x1be421e838a8a07 0xe2e32386430c76) (w 0x1e9c19283470265 0x143e1a380488a13 0x144627880330a06 0x28fc61d842f1039)) (q (w 0x1cb409981c7085f 0x9cc2888623064a 0xcc281852d0f4e 0x18ea288c4f10292) (w 0xaf440680e9036e 0x39c0da451389aa 0xc9445e87a900a2 0x188c3d382410a12))))) (q (q (q (w 0x18e432785030f6a 0xcc28887110db6 0x1460ed84cf0046 0x2d8a0edc1f30f5d) (w 0x2c14090405180a2 0x190c05781350cb6 0x1fe409981b7057a 0x60c11d823d05aa)) (q (w 0x1ec41cb8a59064a 0x1e9c13984ef0c46 0x193c34d835b0d52 0xc12057cb630c72) (w 0x24e4438829705b2 0x18e434d868b0b9e 0xe7421985c683e7 0x2ba182c5a10822))) (q (q (w 0xf0a057cb6309f2 0x39434a43c38046 0x1432f40e585b6 0x6dc07380e90242) (w 0x18e432786fb0d3e 0x135427582bc8867 0x1f4c63187cc89d7 0x6dc10d84ea89f3)) (q (w 0xc941cb872d14b2 0x1e9c13984910f56 0x1aa4345869b0c9e 0xcc278835b0c72) (w 0x275cb63015e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1252030384833749003),(1,98967925956654),(2,220453289410566),(3,4746655841447030926193632056844334),(8,2877795668186798088202),(9,517972787932028935),(10,58830448975883),(11,6287799533827022899667315317899304),(13,7261360160768925175141195976376392),(14,126455045496879),(15,1941675),(16,1058469619772219438),(17,1761313),(18,114861826256151609975734325),(19,963884132261617799),(21,136903090692231),(22,1008920128266493985),(24,614091105900306089425457766568),(25,1117021915640709175),(35,14698537099),(36,113809922834465),(37,328071086316452669345437689933314806145057),(40,1080993118621745207),(41,1010265470147006238399377178646),(42,38884604643221791435288119481166053422),(44,4746653365566915461945483857084550),(45,61057284817148273964965934),(46,544997684231667760),(48,62870636653077122505597064),(49,936862535705043083),(53,8634008573885799260206),(55,1103481976277581939),(56,55315034689386229911437448),(57,1360130521329647633),(58,123155771949088),(63,3992161461623277672976926547451250510894915631),(64,79724190720046),(65,9187564043223428407342),(66,1085458779393286190),(68,38884604643228138406625145168092864558),(69,113809051181102),(70,113809051148334),(71,648596970684858415),(72,571990564692568877030691463214),(73,927820147581829167),(76,102814068359201),(78,56523960509000859153277068),(79,968387731620216967),(80,8744810635517526065198),(81,1008926173768138800),(82,1441237650249211936),(84,8633913987295756763182),(85,132503030833198),(87,1058472371303170103),(88,1378133375638200343),(91,28110587807869520008265734),(93,1035928528602734689),(96,569508639911113083534466506799),(97,11437526324480443850790),(100,950359589014364275),(102,111834788953382527723003959),(104,16644907123),(106,4462657536921223530864991035064458),(108,102815948431406),(109,66498779238556251163148428),(110,91812442529834),(111,517972787999858726),(114,4243142982560062373913),(119,132503030603822),(121,1121523314097201198),(124,13355924648407215857675),(126,1121499123901980838),(127,117659959230615),(128,12618009843415447429145),(131,32439284269081),(132,544998780790308896),(133,614090803558139171936909811758),(134,50180425797706665224329715836525076522),(135,75264266383184935540662386),(136,436899195593883680),(137,75264524655616365983866994),(138,123709487816849),(140,114860719424477891580616733),(141,109412029908202684592807978),(143,2139948428184489377798),(148,66526963302425),(149,34759827421229969580310534),(150,1013424279260496014),(151,9187514493733734596722),(152,8892371088853662048302),(153,8043483040905179914295),(155,508960090381312032),(156,576949579437753851419110195246),(157,34760380886610822994444320),(159,614091105789413929957291081774),(161,1035947775425626227),(165,1121528813869211697),(166,1441218405171699737),(167,6509797401),(168,10470162465),(169,102266997800992),(170,15033663521),(171,131951059501088),(172,13873068562588726337592),(173,1008908581313396769),(177,123708950945945),(178,132506252452040),(179,1121528813467689120),(180,4206294545803690688544),(182,2312459644814519774913872125100079),(183,27505239346244884015308806),(184,113809185431598),(189,75264524642080826546430097),(190,2332732137901609417499431710023690),(191,13208413748962376736809),(194,1441283834637320248),(197,747804643539490373091471999016),(198,100616656707630),(199,63228026216470),(200,1085462629361762350),(201,9150666051479267647654),(203,100616522227758),(204,127005875298350),(205,127004801294382),(207,1117025212698918971),(208,1035920284480225327),(209,1747463179363278880),(210,69823509831548701609443443),(212,1612345298024603689),(214,34456599734047844608589856),(217,1121528812326428718),(218,103371644061227081167429654),(219,1414163272303001611),(220,9187564043226314358990),(221,9187564043225038725166),(222,594274089346003109689253003311),(223,6863013038273462165550),(224,1859771),(225,596757828733772537927501488174),(226,8892371075658583056529),(230,1630361895557357613),(233,32340684347767820887670790),(234,113809252540462),(235,1193230080741448620356065272052773300587347978),(236,4243228550952982528032),(237,1080987070502649888),(238,8265123191869562904608),(239,95119232557102),(240,129204227498030),(241,8892366574258851520558),(242,102815813951534),(243,129205167022126),(244,129204093018158),(245,8634058128870299459663),(246,1445719259778662482),(247,108203325485551235583762470),(248,7464223873909382567510261274902572),(249,31133049854288144516898848),(251,16644243513),(252,1058472921126330575),(254,4243260101989165883424),(255,542271540198940689014212157554),(256,103368729011731642826022991),(257,98967926169768),(259,1121528813870080169),(260,463918595677175822),(261,871539107022875661303279779865),(264,66497783078335928956305556),(265,1035951071879544953),(266,8744693534779314937998),(267,8707705471039519727662),(268,11142887365097619316750),(271,4427732050177400725536),(274,91282754872004453815599118),(275,75264524655623515695046702),(276,97318255845422),(277,97317987409966),(278,94019452526638),(279,66195440839381188409868402),(280,792724803412148267),(281,8634044614227690414194),(282,16643465271),(283,833264898251276334),(289,1117010917370028089),(293,1441214006856851488),(294,16711868440),(295,33851841631294956146851856),(296,1008926170882596923),(297,103370832354941638869213271),(298,97318121644078),(299,75264524556531676421955630),(300,5050916748231563705905338003636270),(302,9187518980838405644334),(303,797231703320035375),(304,594281947880438504288783089696),(305,297140067983800891153215578164),(306,11878752288),(311,517972784979550255),(315,70730204160225929742893102),(317,36272091640008663909163026),(319,1121514516997644435),(320,100617462112370),(322,2564882459782157743283722497386442398364393518),(324,1121528813870309552),(325,100617327632498),(326,819754100241612915),(327,837768498751094899),(329,8043708243432174264352),(334,4206339566405123694624),(337,4888632707463334650042174317420590),(338,1121520016636166167),(339,238048227295280),(341,4746655841447030926187035053932590),(343,544997682620997665),(345,4888640138428559196232951429267488),(346,1085496168560730313),(348,72845455256526777952116872),(352,15034171485),(355,6125859696912937899834266526113839),(363,8892267458778668425248),(367,41210936219633576325908592764962889774),(368,75264524655623515695136815),(378,1121523862712033394),(379,15101305032),(380,616566985978867816384903127154),(381,3959881760),(382,11142630616482445647886),(383,30789479956497),(384,103916332548273),(386,8892389115898166353966),(387,7505387856700126030729720984199195),(389,9187564043223495475315),(390,409872650027286557),(391,1040432126820311072),(392,1040432129304018990),(393,299616250293831054014414512187),(395,11437819058456290058278),(403,916150590958427589092915658802),(404,544998783004925981),(410,1040455772025577518),(415,7708226869975078991171395145662512),(419,1121520016166199329),(420,1040432131384459310),(425,297137346941367964621597106216),(426,70730425516595134570651674),(428,932341891499909166),(429,413),(430,212949263467218823329530314758),(431,571984519989683820992238870574),(432,1044962120432017454),(433,579425459257975626490215931950),(434,61146779985818733844116040999527317536),(435,36271944034517133012926512),(437,481935193746874447),(438,4888617850064992232106215659151407),(439,74962293200719308578742414),(440,8523413693231168536710),(441,8486470663288824971398),(443,12766200854575686836250),(444,72543592885137672176615456),(446,1085491219147202705),(447,8486466158039661658246),(448,9187564043218864005152),(449,554663635013957784963054420001),(450,463901001343385614),(452,8597025012095827361942),(453,503637012845616318142613956946020192567302),(454,66800678634040638034854036),(458,72543814300120751296151649),(459,3959816224),(460,32039633624114613744893962),(464,9187564032777866510481),(465,8670793972341076508718),(466,69821590910728050070388750),(467,132505111232683),(468,8855495627750746710062),(469,59485386977857125768472550465236992038),(470,75264635128894884081246356),(471,9187316318854703898670),(472,58827831918639),(473,34760565381073707878440974),(474,1630361895557636173),(476,8634058125027579355278),(477,136351924543520),(479,8855364976075572961327),(480,136905372737696),(481,9187564045425270448161),(482,932347939015188526),(484,3579087224650907090984),(485,64685206127272410330783790),(487,117659959230487),(488,103915459821614),(489,93469830922286),(493,7932924208294592069678),(495,1058459725644046382),(496,1504246261309063182),(497,1504246261309030414),(498,9187564044875917033643),(499,16107307057),(501,569508639874070957905364803631),(502,842264400186425390),(506,132503232192558),(508,1837530776011939919),(509,792727003308638254),(510,15100747921),(511,96768164454446),(514,9187564044321865908271),(517,34156102444244242884984849),(518,824250549150687278),(519,1040432130646196270),(521,1044962122311065646),(522,824251650273296430),(523,1121528814205788361),(524,126451958292536),(528,842268247806033966),(529,123709286916241),(531,1121528813467205789),(532,74962256293718160435380270),(533,1085494517279367214),(535,5050914273560853762198775147004061),(536,75264524642109966758838415),(537,222855503421820099679570247708),(538,9187564043224904507438),(544,6510313504),(545,8486470650642897723439),(546,932356186828791854),(547,1085468126920122414),(548,8671005660219421319214),(549,1085468126852767790),(550,117112149532786),(551,72845861012834956428271662),(552,1121523315976249390),(553,1085497266527494176),(554,1085491209214296097),(555,119861130453107),(556,13873068568094002012216),(557,8892389088407757897774),(558,8597218666330316947502),(559,70730646913613844368941103),(561,571992983282032842037309366318),(562,1657456613932204111),(563,1040432131183132718),(565,4464621031973259182112),(566,1121528813870358728),(567,8486322025807008301102),(569,8486488680436113793171),(570,10201727009),(571,188022327492678),(572,188022327492630),(573,7896138809286270738478),(574,188022327394326),(575,70729023460508926341382190),(576,1040432681274720302),(577,72844680538322124657705006),(578,9187523502031762809013),(579,8486439136439615938607),(580,581901641567992283500200902702),(581,131955220553809),(582,932338592495321134),(583,74962293209726507833549008),(585,80274080784430),(587,72544219921303899997298734),(590,132506251927705),(596,72846304036467440092774576),(597,837753096796110872),(598,1040455770146414638),(600,1040445877024596103),(601,16108044397),(603,61057026490673648194641966),(604,8892371076209278074926),(605,8523224525000294678574),(606,1558295504352788506),(607,11142482000992471924750),(609,123157852045345),(610,102814806556705),(611,594267440659900174887608541230),(613,1008903634920259617),(615,704545),(616,6369444173129812637842476311650351),(618,117276946601783268303298598),(620,63779258458189),(622,916146661986501892092209881143),(623,1837521980522823709),(624,544998784414605372),(625,1855546824661360700),(626,554663028521653907065194086455),(629,1058472368751960096),(630,1532018),(631,8670487661039921250336),(632,8670807447399790133280),(633,131945355141152),(635,581900131038060148717483647009),(636,7261672152791911627048988138987567),(637,63778184716348),(638,1540294300586926150),(639,1116955937090658364),(640,886401642377635721902182555727),(642,34760565381070958293868591),(644,616562149685185463313370636321),(645,193520556802128),(646,1837662168523857952),(647,1121520016165290017),(649,427446166563038495605777920413343106326566),(650,109411956121219791879364655),(651,109412029935226482185691215),(652,481918149437284378),(653,70730646931632084994351118),(659,4206335084795594637352),(663,15705333875),(680,108208011521560239305146455),(683,33853797224871843798065199),(684,1441218405239021600),(687,62126433886240),(688,517976086736068650),(690,8855473083357954695207),(693,62129588371516),(694,1945599024791339022),(696,6368825186185023938097789209231366),(699,126034796857422979273547858),(704,58830449360938),(707,13577312604388260962351),(708,15235113075),(715,9187564042676491477199),(722,9150670554527729844392),(725,11807033199947459985440),(727,1085491219147391136),(728,1085491219147604110),(729,544997683828817952),(733,123705528360993),(738,9187514500331408638159),(743,4026925088),(744,8855419042363597398048),(745,114860719424482289627127837),(750,16443531378),(752,4026990624),(753,15235178610),(765,131951059468320),(766,136905641074802),(767,136905640812658),(771,132506722082992),(778,15100772385),(779,1277985),(783,175934343151664),(784,131951059492896),(788,128657491705971),(796,432),(797,213856219643910),(798,96768432914478),(799,216055242899462),(802,222652312666118),(803,224853617901608),(804,3449143),(805,3481969),(807,3547451),(808,420),(810,111834272426527463511351346),(812,3318039),(816,3318043),(820,158882920235048),(821,3350817),(822,216057524879400),(824,66524144861216),(826,517964540790104090),(830,436899195593818144),(831,9150666053128802877545),(832,17531121683048928624328710),(835,1360178899908419598),(836,128657490829387),(837,3547439),(839,3186995),(840,13355929156955920621615),(841,544998783407841367),(845,3547447),(846,1657386792527716369),(848,1008924526245576761),(849,3416379),(850,1711434386572542012),(853,3221487645),(857,3547457),(858,218258695880776),(863,224306009833544),(864,132505044328562),(865,224857711607857),(867,6863013045421294633075),(868,481935193277063182),(869,3514703),(870,75264487744095128156168307),(871,15101165721),(873,3948067152569081397327),(874,3383639),(875,554663029812921475432974958618),(876,34760196396652087761698838),(877,3514711),(879,1630365194696540234),(880,3416411),(881,3514715),(882,8121114680),(885,75264487744095128089059443),(886,828762947018973298),(887,1441283831818059808),(889,1630427866859126826),(890,74962293200719307437867208),(893,30790016974870),(895,3449191),(896,3481959),(897,916150591327488634579128811570),(898,8121122872),(900,15033565217),(901,7261399777570449922909246547361830),(902,416),(903,1040455773166624934),(904,428),(905,3481963),(907,424),(909,517973337956999210),(911,75264524642039040540368928),(912,123159933321309),(913,409871001766641678),(914,13577312604388663763017),(915,6510215200),(916,8523233532751855820915),(917,3449203),(918,3959832618),(926,569518312461471699435135221875),(930,517972787932479526),(931,63779392733266),(933,66528171753532),(934,32989308600346),(940,508965587066945553),(941,1121523313090437255),(942,481918149437308975),(944,104580717454789895864901658),(945,206716307046455),(953,74961702814824861019668632),(954,9187564043223428407410),(959,62126366777376),(960,1121523862913581171),(964,7505070978810781986970028349177906),(966,1053968764427460658),(968,1116992773615460380),(969,12483526717),(970,517972787932512298),(973,126454307012669),(974,1053928081825964123),(975,9187496482082192269426),(976,26391433527334),(987,1121528813870309583),(993,463901001410535438),(997,66196068168295132548989075),(1004,544997681010171936),(1007,15033630753),(1011,1657386792460615727),(1016,891425033308082321392344514600),(1017,1751943688910684175),(1020,517946946456313882),(1021,66528037625912),(1022,1693419988130259017),(1023,6863017558367844589683),(1024,8855477611153751400601),(1025,8855491060922825105507),(1026,15033040928),(1030,11437373171306787553299),(1031,102264245444640),(1036,136355549855968),(1037,100949475365906288218857546),(1040,1612416773058781282),(1041,508963937799495697),(1044,3449209),(1046,72846488431799449416040480),(1047,8121024568),(1048,6509821981),(1051,1121528813870227632),(1052,1693419988130340967),(1054,4888640139939974774716667598012592),(1055,5839044630),(1057,968382784086392978),(1060,91277847448039477437923375),(1063,131951059804241),(1064,14630527008),(1067,1040432681274703918),(1069,1040432123062132782),(1072,116562125701262),(1077,116562259992721),(1080,11142297321521979711530),(1084,117657945956491),(1086,15201202598604196544537),(1088,11142671148878353784846),(1090,34456378341592113233592338),(1091,1396182408629731366),(1092,1121528813870252205),(1093,9187564045425672847533),(1095,175925820325936),(1096,130872972157180921396854798),(1100,63779392602162),(1102,193520556793888),(1103,3514721),(1106,3481935),(1107,6510313552),(1111,3579082731498653351962),(1112,544997683493404731),(1113,102814874558598),(1116,1040449725382910154),(1117,3481903),(1118,4026990640),(1124,3416445),(1126,1121496924475826326),(1135,128653330300989),(1137,13208413754460270542886),(1138,128650578813027),(1144,132505379897520),(1151,9187564043226247192749),(1152,8634058125027579117706),(1155,11437499272096421175334),(1156,486447589735653418),(1158,127008760782983),(1159,12765664862997775466522),(1160,1121528814138876129),(1162,1918659564040838266886),(1163,16643956851),(1167,1693419988063158328),(1168,1117021357562339383),(1170,481917599413043247),(1172,1711429987989159996),(1173,96768433111086),(1174,132505379938511),(1175,1441184319505956881),(1176,13208332681418425950255),(1178,1657439569421631536),(1179,936862535234707471),(1180,3758489632),(1181,1085481323139809415),(1182,1085496166949920910),(1183,1121528813870399654),(1188,3416427),(1189,1414162722278776874),(1192,1013428127551553686),(1195,114363102093451),(1198,1810641),(1201,9150670557827942711496),(1204,16711950540),(1207,206716307136568),(1208,62129386946608),(1209,1278013),(1210,343),(1213,1080957378722119729),(1214,100617461899411),(1216,8634112156672665083962),(1219,53332421525578),(1221,1121528813870252208),(1222,56630687948822),(1224,1040449725517127830),(1225,62126165450784),(1226,1040432681274490926),(1227,1085494518957400233),(1228,1585320400450560032),(1232,100616656593031),(1233,6510305312),(1235,91812912316438),(1236,114363102478471),(1237,103916399558813),(1243,8486466158589753508040),(1246,13208413754460270772294),(1250,13208386729564038815782),(1253,8671005660219488985293),(1256,8486488679886492393677),(1257,206723823378548),(1258,1121528814205984976),(1263,136904768463029),(1264,27448025128),(1265,1540350927046369350),(1267,63779258589244),(1269,8523382166934332252302),(1271,1585329197751590944),(1272,1657386792460754961),(1273,127000640020519),(1275,9187564044875917402320),(1276,596757829656226861043491938471),(1281,7248511035),(1282,12322934001327489499150),(1287,75264524642109967228846280),(1290,1049465171377447046),(1292,123709756219537),(1294,14020070494803673833564),(1299,198465338834984),(1300,127008761258150),(1301,10469376032),(1305,1441218408795824169),(1306,508965588275159088),(1307,132506856513737),(1310,13577884581332616077360),(1311,136904298438801),(1313,121510733349021),(1314,1657456619972001840),(1317,9187564032779745624237),(1318,16711868620),(1319,1121523315976560841),(1320,1585320400987529296),(1321,16711778457),(1322,1121528814138884321),(1324,175925820325920),(1327,17531343052985563827470346),(1328,103367400792108542871592982),(1330,131957099659312),(1331,1121528813870391469),(1333,124829265653053476420935767),(1334,126458200121478),(1335,1044962122311327951),(1336,1035945575999725770),(1337,113809252556943),(1339,1666395090622799925),(1341,114363102224523),(1342,14832722120),(1344,1085496168627699915),(1346,1058460275534569670),(1348,9187564044874642219212),(1351,136904298430497),(1358,1040449725315375251),(1366,15436669079),(1368,132506722214088),(1369,1121528813870399686),(1370,136904298864847),(1379,113643491678320666631372852),(1381,100615582834826),(1382,175929981050912),(1383,213308745850927),(1384,123709890822301),(1385,1441184319908610073),(1386,222104838873135),(1391,113259361722383),(1395,123705595469969),(1396,8117409665079062012051),(1403,12214804537),(1404,93469629595694),(1407,32989040082969),(1408,1794162),(1409,56826413423925238221193362),(1412,1085496168627437740),(1418,1121528813467697312),(1420,4464639043075850993704),(1421,1121523862846480534),(1426,16644489273),(1427,56826413423925238221193367),(1430,127558852501670),(1434,9187577558973266985127),(1439,132503232192657),(1441,1121528814205984944),(1446,14630527069),(1451,74962293200719306162569384),(1453,1540287703248683087),(1456,1085491219280551951),(1457,1925234),(1459,1121528814071316649),(1460,1117010917370249273),(1465,103916131229846),(1466,126457662332999),(1467,8523413690482456576143),(1469,4746653365566915461945481910894726),(1470,15053088161829950685240),(1476,10403111055),(1477,1053967119656853683),(1479,8671005660219421368459),(1481,968375087236792473),(1482,842273747646120104),(1484,18438258805648117498970122),(1500,6936818046012461760659),(1501,118209782145048),(1504,123705326968925),(1506,933994),(1508,136901614297260),(1519,1819518574713471015),(1521,4543799557155107736773363735101585),(1536,940945655496914586780666634288),(1538,6125540256393235927987932551790632),(1544,1121530463808970936),(1548,1657386792259280913),(1549,1396207697397170198),(1551,136905372737745),(1560,891425031574052344718489354278),(1561,9187564045425673085073),(1564,1085491219214500000),(1565,1121520016233332893),(1568,3579087224650907131951),(1571,11585037196439035723823),(1574,111829881547431942942285874),(1581,127558851551271),(1582,96768164479022),(1584,1711431636585504828),(1591,1121528812259319953),(1596,1540340481685938263),(1597,842273747645841542),(1598,2914855805465093472273),(1599,224858248552505),(1604,436900295977967656),(1610,111829881506892948957519927),(1613,936862535504150543),(1615,108203104088588605979025455),(1628,1040455771018895529),(1629,986402131471908998),(1643,1360149213027319846),(1647,55616380669045303061651592),(1648,71335294317884045920936076),(1649,56825306493165181198278796),(1654,614091105900292572028834799814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59c3d387930265 0x14405784eb0292 0x13ac0a484270066 0x2d8c0288033015e) (w 0x1ed40fe87a68067 0x69c00b40518aea 0x24e44838321063e 0x9cc31c869b0bc2)) (q (w 0x19b419081b6802f 0xc5c0c486790c7e 0x3a407385550be2 0x20bc38286a30d36) (w 0x9cc38686390df6 0x1ee448b84e4815f 0x2bdc05784ce81cf 0x1ee43da87a70562))) (q (q (w 0x14401980af8a62 0x2bdc31180e68313 0x1ee2073c2b10f72 0x10ac3b941a78212) (w 0x8c0a48475085a 0xc5e24e85ba83fb 0x39c0d3842b83fa 0xac43dc8af70f4e)) (q (w 0x223a073c1890066 0x1acc34d864f09a2 0x60415e4189864a 0x7241c541a781d2) (w 0xe2e0c486388393 0x1e9c07382b1164a 0x13743d640e796c6 0x13bc26ec4f709a3)))) (q (q (q (w 0x1396328872b0066 0x10ec0808a530ef9 0x1f443e78a4d0f56 0x139436d862301ce) (w 0x29343d586230e22 0xde43e8410181ce 0x1374267437989de 0x137601986510e56)) (q (w 0x13c2272c5d10f5d 0x40608083df0e12 0xde41efc4dd0f4d 0x1e9a080c6230202) (w 0x6dc0e4437989e6 0xce416a82d90612 0x193c39581a70716 0x133c31c86510d36))) (q (q (w 0xf7c1bc41c984e6 0x1f3a080c6230202 0x134c38f43099346 0x1f7c21a8a5287bf) (w 0xcc08084f10e12 0xc243e8443581ce 0x188c07380330702 0x30cc3b543098202)) (q (w 0x1f440ad815d14a6 0x14c42ba81c889a7 0x40421a830909a6 0x1e3a080c0e70066) (w 0x1de421d8163061a 0x12443d580e50f5a 0x9cc07381010c46 0x40431185090f4e))))) (q (q (q (q (w 0x27cc1f140e581ce 0xe043d341c98446 0x146019805101ce 0x71c09984d1085d) (w 0x1944396872b064a 0x188c13981490066 0x133c07381010f4e 0x40448880e500a2)) (q (w 0xce5b1803301ce 0x17d40e687250791 0x23943c684b3026e 0x1aa412587b10f5e) (w 0x1c344a4835b0e3a 0x1e9c3da81d904e6 0xcf421940518066 0x17d43da832506ce))) (q (q (w 0x14842eb8c950bda 0x133c13986510e56 0x1ec43d38155026a 0x14601980510f66) (w 0x297a072c32b1731 0x17842e782d5048e 0x158436f804501ca 0x26043ea87d70496)) (q (w 0x25241ad86a90fa6 0x202a022c0330e1a 0x41c3bc40e59006 0x40619286ee81cf) (w 0xd6c35480e71432 0x1eaa073c04500a2 0x245c3d68c4d0922 0x1cac3d885210bae)))) (q (q (q (w 0x39c13981d90ca2 0x332022c04500a2 0x332073c0330a1e 0x76601986510e56) (w 0xe440c3854b016d 0x1d1429987f91252 0x2dd407c83250dbe 0x1d2429085db0f52)) (q (w 0x1c344a486ff06b6 0x19443958273099e 0x39c3d987b10f6a 0x1e9c328872b00a2) (w 0x241a022c033008a 0x1d740c18849066e 0xfbc3e6405184e6 0xe3c1ee83f700ee))) (q (q (w 0x1b7c3f3822506a2 0x1f543eb81831262 0xd6c38e87d31302 0x194437f86390d16) (w 0x114019870d1292 0xcc3bf8810816f 0xec2073c0b7008a 0x144c267418784e6)) (q (w 0x39c0c483250306 0x2dc13981871012 0x1a2c34d864f008a 0x5a022c0330c72) (w 0x1ea205bc531046a 0x1ba43d787b513de 0x127c4f540e786b6 0x1ed40b88137169a)))))) (q (q (q (q (q (w 0x39c08087af0ef2 0x5c16d835b0d52 0x1143d380b70a62 0x2b9c50c8132816f) (w 0x2dc0808779064a 0x14c43d3801705b6 0x5e1ad86a9008a 0xcc3d984ff0f69)) (q (w 0x94205bc7a7064a 0xd9c19e8433095e 0x4d426789e70bea 0x1ed4139832502aa) (w 0xcc3d980b70c12 0x11205bc0170f4e 0x11d2022c017015e 0x1474252849b0846))) (q (q (w 0x1ed41928929099a 0x1e9c05b80450f66 0xd6c3a480170292 0xcb40f840178066) (w 0xec43d940458b26 0x1e9c13980170066 0xcb438e81f0802f 0x264c2af835b05aa)) (q (w 0xf82057c7d90482 0x1a7403c84030af2 0x2c04344407380e6 0x4ce03b8a05016f) (w 0xd6c354823514b1 0x1ecc5808250844b 0x1ed401980170f4e 0x6060c082ba846b)))) (q (q (q (w 0x87e3da821f0f65 0x5c3d383bb0c12 0xed45be424b8066 0x279c36184611632) (w 0x944948531048e 0x106430f8a33064a 0x2c943dc87b50f66 0x23244a487a70562)) (q (w 0xd6c39c86a90e1a 0xa9437d43098066 0x279c131829904d6 0x1ed43d983250b26) (w 0x5c15883090c12 0x92c01182350f4e 0x3a40c040178066 0x8d6513855a8303))) (q (q (w 0x92e0e5823b10e1 0x52e393814b1271 0x7cc31d8337036d 0x12643d580e9101a) (w 0x14415e878709aa 0x193c34d868b0306 0x14616d82730c72 0x8e40e38b6708dd)) (q (w 0x1e9c13983970e5a 0x76401980170562 0x24e419583aa83e7 0x1bfc1ad86a90682) (w 0xb6438542638ca2 0x92c13182d504d7 0x1f544c087d30306 0x18e434580170b5a))))) (q (q (q (q (w 0xa6601986510dfe 0x61c40480510311 0x76430481f30532 0x482028c0330c72) (w 0x1d143fc8bdf0cc2 0x3e41ab83250866 0x175c2ed87a9087a 0x313409a81c3039a)) (q (w 0x1ec40aa87090a42 0x133c0a480170562 0x194439580510f66 0x9cc019870d1292) (w 0x1ecc3d381870f4e 0xcc06641d98066 0x1cac0ec80170782 0x3360f981490ca2))) (q (q (w 0x260427c841b00fd 0x1bfc00b81d90562 0x133c06680330ca2 0x203431d407f80a2) (w 0xc940c184d5036e 0x69c0c388090312 0x144267807f04e6 0x1a2c34d864f019a)) (q (w 0x292a028c0330c72 0x2c043d6407f8156 0x1ebc0c3c9a3019b 0x12943bc418980a2) (w 0x1e9c0c48225020e 0x24b44e88a88820f 0x29c03485a88313 0x8242e38077042a)))) (q (q (q (w 0x1eb4369839307ee 0x70c07787a91602 0x52430b87090f62 0x5c15887b3099e) (w 0x146083803300a2 0xec15d87f30021 0x146419e8271159e 0x1cb44a58183070a)) (q (w 0x1ec404a8325124a 0x18e4327869b0e12 0x1ecc3d3805103a2 0x1152008c1070066) (w 0x1e9c00b82b1164a 0x185c2138011020e 0x5c00881070292 0x10b40778c388023))) (q (q (w 0x93c0fa8b088077 0x151c0d786110bf2 0x1ce42d6815d0ec6 0x542028c23906b6) (w 0x5460fe8107893a 0x187c028842b0f5d 0x441588b250f72 0xcc00b835b0d52)) (q (w 0x6042b840518776 0x191c37c8525002a 0x252c11d823d0a32 0x7441c58925064a) (w 0x4429882dd0f4e 0x133c31c864f0d36 0xeec01987b300a2 0x6ec12c40158f72))))))) (q (q (q (q (q (q (w 0x440a5801680a3 0x1024644414b802a 0x1c9c22085cf0ed6 0xb64185823901de) (w 0x5c3e8814b05a6 0xfc20c0c011002a 0xe040c041a78736 0x60600a8011002e)) (q (w 0x8c0dc81bb0e11 0x44019852f0302 0x12a20c0c017002a 0x17f42ff849907ea) (w 0xb6c608877d146e 0xcc3e8814b05a6 0x60400b8011002a 0x20da0ddc2fb036f))) (q (q (w 0x28dc2fe834f04ca 0x6ec0e1c2d31822 0x5c00a8033036e 0x1c220dbc1810022) (w 0x6040db802300a2 0x5400b80110562 0xb4c2ee8c1080a3 0xb8429787d10296)) (q (w 0xac4008801700a2 0xbea0a5c033002a 0xb84297814b0386 0xac4008801700a2) (w 0xbe20a5c033002a 0x57417a876b167e 0x14bc2ae87d102b6 0x4400b805105c2)))) (q (q (q (w 0x52c01980150562 0x2d0c11c89248297 0x25240a586910b22 0xb8428f87b30e1a) (w 0xcc00b82b100a2 0x12aa028c0150022 0x8e449c84a505b6 0x15740198a671612)) (q (w 0x14400b8011002a 0x2c5460f89f68297 0x54028814b0292 0x4600b80110066) (w 0x562ae89f91315 0x5e29784910371 0x1ed43d381dd0f5d 0x1eba028c6230067))) (q (q (w 0x443d287b906c6 0x12220adc0510297 0xb4c0fb899501e2 0x1ed43dc87af0b66) (w 0x5760ad80110f4a 0x574297810b0f49 0x12ea0aec15b0022 0x1c9c2d9884f05a6)) (q (w 0x1e943da87b90f5e 0x56e008815b02ba 0xb4c0f0897b1271 0x2c6c3c083a302ee) (w 0x15bc015800d01ee 0xd9207bc3a9092a 0x164c1cb81370352 0x1b8c183890e826f))))) (q (q (q (q (w 0x2524328872b0e22 0x17ea0aec43b0e1a 0x8e449a418185a6 0x1dac0b8863d07e2) (w 0x1b7c4f881c7071e 0x1f444c085930ac2 0x1c743ea87d70fa6 0x6de386894906b6)) (q (w 0x1ecc472813705f5 0x6dc3da87b10f5e 0xd6c328871d0dfe 0xd6423f405180a2) (w 0x1445808032826f 0x14600887a48067 0x7a410182ed06bd 0x6641d7840f18ba))) (q (q (w 0x5c431184e4836f 0xcc028802b036e 0x127c43541bb82b6 0x77c53d8879098e) (w 0xc4420780a918ba 0x70e0cc852f0e1e 0x1e9c1af82d305f5 0xac0dd81c30116)) (q (w 0x6ee0ad803300a2 0x6ec5b1860904c1 0x11420ecc01102b6 0x120414081770bc6) (w 0x2a40ef887905e6 0x2c041558311081e 0xcc0ec819916c6 0x1392019c15b0376)))) (q (q (q (w 0x6ec580803302e2 0x5c44be83a28067 0xb438487df001a 0x1e94011815b8892) (w 0x5da0ddc0110066 0x32ec31e897d0996 0x5743ca87ad038e 0x5c4290837f071e)) (q (w 0x8c38487df0f62 0x24020aec4cf005a 0x132c1ac863d00b2 0x574580879f02ee) (w 0x14ac3848171082a 0x8c0dd87b31032 0xcc3d2802d0f4e 0xbac24440598022))) (q (q (w 0x1c243ef81710746 0x2240aa41bb805a 0x6ec01181490e12 0x1640ecc0110f4a) (w 0x25f40fb40338066 0x4040ac800d0746 0x1acc3da80210752 0xcc1ad87390c72)) (q (w 0x40202cc0510f4e 0x18e4359805902e2 0xe744b440598f4e 0xebc01080f706fe) (w 0x16602c80510066 0x1640b886210f4d 0x245c41c405996c6 0x3de1ad87390f72)))))) (q (q (q (q (q (w 0x143c3da81dd8f62 0x7da0efc03300b2 0x3420c82d30dda 0x143c0ef87b90f6a) (w 0x8c3d284490042 0x166019801100b2 0x77e054804704ed 0xc8c0fb81630f1d)) (q (w 0x77c0b881570bf6 0x2714299817906a2 0x19442a485210dfe 0x1e9c3d987b10f6a) (w 0x77e02c80330f72 0x77c31484910b89 0x55a0efc0590066 0xc942b581f71782))) (q (q (w 0x1e9c3d987b505f6 0x24020f9c03300b2 0x8cc00641fd96f6 0x85610f87a68407) (w 0x1640f9821f8c12 0xf9c52241df83be 0x4b20f9c7b50a92 0x1c740f9841d02e2)) (q (w 0x143c3dc87b106b6 0x1640ef82258292 0x10ec0f640598066 0xb7c28f87ad0202) (w 0x42c31189170f4e 0xcc0fc87ab16c6 0x33820efc05900a2 0x8341078969156a)))) (q (q (q (w 0xbdc0bb81e11256 0xebc045835f05da 0x77c2508b63036e 0x1440cc80330042) (w 0x14bc08541b780b2 0xf9c0b88c5c83bf 0x12cc192846b0472 0x6643dc87a70f6a)) (q (w 0x7860db805900a2 0x104c045861906bd 0x6dc035852f0386 0x85402c81e100a2) (w 0x6de0db81e10c12 0x175416982a70e61 0x11d41f3851f0912 0xb7c08589170876))) (q (q (w 0x143c5b186230f5a 0x133c01980210f4e 0x16400881b70f4a 0xc941f38c008387) (w 0x1d2404481850966 0x1ed430b86b30e3a 0x143c3dc863906b6 0x8c0a480330f4e)) (q (w 0x16400881b70f4a 0x188c3d640338386 0xb5a044c9a300b3 0x2243d781858836) (w 0x6de01987b90f4e 0x105c30d8469069d 0xdfc2c685830272 0xac22d82ed149a))))) (q (q (q (q (w 0xb8c0b741c3860a 0x22bc124824501c6 0x1de433e86d90222 0xb043b2843b14a6) (w 0xc1452687ab0f5a 0xebc0e181710c46 0x1e9c0198051036e 0x6dc18289690f5e)) (q (w 0x6143d340e38066 0x38c01987b90296 0x5ac06a80748223 0xfcc1fb841f14a6) (w 0xdfc1ba84c10992 0x3449e8a89149a 0xcc0888629008e 0x1d602880e300d6))) (q (q (w 0x18a403a8411034d 0x35203ac03301c6 0x3561a581251486 0x1ebc3bc814f0f1d) (w 0x2a24529816b01aa 0x9fc0bb40d5808e 0xd34208818900fe 0x1d40b881d501aa)) (q (w 0x4440718629075e 0x18a42cb80510066 0x1d601980e30222 0x1b0458082331079) (w 0x173c1b7823903aa 0x1e9c1928b630296 0x356028803300ea 0x112c0bb80ab026d)))) (q (q (q (w 0x80c0fe40e38066 0x496226812e8223 0x24b403f81b302ed 0x2c04089828b024a) (w 0x4440ea807f96c6 0x2d8c580811301c6 0xcc03a80d50056 0xb4c084407580a2)) (q (w 0x1440db806b06be 0x3563d387b900ea 0x4261ff85bf0795 0x104c3878a2901aa) (w 0x66401981b70a5e 0x222a06ac05100ea 0x24fc0bb852f0156 0x35404183af0223))) (q (q (w 0x14403a81990066 0x1ebc1a882b281ab 0x119c070889d08fa 0x12e4169800d0516) (w 0x4963d687b916c6 0x38c18882eb10f1 0x1b5444f81250116 0x1e9c52c86a90d62)) (q (w 0x1eac03584b905a6 0x3545b18b010556 0x1ae03a80510066 0xd8411b83e91111) (w 0x1ac2ae80831792 0x1d40cc80d50972 0x4b2035c03300a2 0xb410940758836)))))))) (q (q (q (q (q (q (q (w 0x272c367847481ab 0x1ee406a841b0076 0x592092c0230292 0xec28e84750946) (w 0xcc092814b0836 0x4403587a50292 0x4c40a881ba824b 0x4be0b2851c825b)) (q (w 0x42405483e903b2 0x14bc19a84131452 0xcc0928199025a 0x1ac3d280230292) (w 0xf0c0ad40a98022 0x5743d941098046 0xcc08487a70a1e 0x1ac3d280a9075e))) (q (q (w 0x20c08841098022 0x2a41d781090332 0x20e00887a50066 0x2a620d82b5025d) (w 0x20c5b1814903b2 0x426019806b024a 0x143c0ec807f0019 0x2d8c580811301c6)) (q (w 0x1e9404181090056 0xce008803300d6 0x7745b1406b86f2 0x1524522407f8f6a) (w 0x1ed43dc87b10482 0xcc03f835b0e3a 0x20e43e877880ff 0xd6c3dc80e3893a)))) (q (q (q (w 0x8fc1be87648213 0xc8c0a683430ef2 0xcc20d81090f1e 0xd6c35487a70f72) (w 0x22604487ae8213 0x258a088c07f0212 0x26a41c7857f0b22 0x252449d872707ee)) (q (w 0x4243d780bb0e1a 0x443d287b900fe 0xcc08887b303a2 0x21c10c41258f4e) (w 0x2ec088812500ee 0x18e434581090f5e 0xcc00887a50f72 0x1b3c0cf408780fe))) (q (q (w 0x1e9c06a841b1396 0x1e94011807f0f72 0xbf2088c011010e 0x35403a85af00ee) (w 0x1fc3dc87a70f66 0x44431c868b0292 0x4404387a50066 0x1dfc0c287b480ff)) (q (w 0xcc3dc87a716c6 0xc7c08640878112 0x18e42af89930d16 0x74429887b50482) (w 0xe3c379410d8f66 0x7441b488b9058e 0x14c00081208223 0x2d432386590cc2))))) (q (q (q (q (w 0x146411d823d15aa 0x1cb444e8831159a 0x1eac19283970252 0x1a2c4a483f70222) (w 0x1c9c36d889f0d52 0xd6c31c870d0882 0x21c3d981d10e22 0x1fc00880330f4e)) (q (w 0x4243d740018f72 0xcc043810d0002 0x63d3801100fe 0x18cc3a584d7158d) (w 0x1eb448b8325004a 0x1aa439c87490c46 0x2d8c3d387b906b6 0xc9453584e280a7))) (q (q (w 0x188c3d68b4d122e 0x1e9c38487af083e 0x1ed45b18001099e 0x1d24352408780a6) (w 0x1eb4266832514d6 0x21c20d86230a3a 0x1ee45b180530f6a 0x426781490f4e)) (q (w 0xc9430589e680a7 0x1ed41208a450c3e 0x1c7435487a70f72 0xcc02987b306b6) (w 0x13f41a882c6810f 0x1e9c02587ad0a5e 0x1a2c38886db099e 0xcc02987b30c72)))) (q (q (q (w 0x1c2420f80110f4a 0x1ee403f80870002 0x3456581fe8097 0x8f430f4109808e) (w 0xa542cc888505ce 0x1eb45a684fb1406 0x45c05a804b0212 0xc94396851904d2)) (q (w 0x1f7c0aa802d0f5e 0x1aa43d381d10f72 0xcc02987b306b6 0x2a400887a50002) (w 0x40a48053010e 0x2a141a7400180fe 0x127c01a8a6d10d6 0x2e3c00680ed19be))) (q (q (w 0x1c240aa80230056 0x142a016c7df05e6 0x227c08e8399080e 0x1c4433a85f3076e) (w 0x2d3427d89871406 0x10ec19287b50f5e 0x1e9c267857507aa 0x2d8c03586230f5a)) (q (w 0x12e1a38a8e806b 0xd6000806b006a 0x1ed2022c2970089 0x1e9c3d981d10ac2) (w 0x8ba029c033006a 0x1ec203fc7df008e 0x151c522405380a6 0x1c740bc80530a7e)))))) (q (q (q (q (q (w 0x904297835b0f42 0xd43d981d10f6a 0x1ed2029c7a70066 0x55403f87b304a2) (w 0x402880530056 0x12c3d3803500d6 0xdfa01ac00100d6 0x107c208808f149a)) (q (w 0x24bc3b840538056 0x107c029838f0f2a 0x2a041f8405383a2 0x11c029845280d7) (w 0x1644428835b0d52 0x401a80510e36 0x1ecc0e887b10f5e 0x61c3d380330112))) (q (q (w 0xf7c3d640478f5e 0x11c1c080539602 0xd400087a70f5e 0x16c404d825e808f) (w 0x262c540852f1972 0x165c2ae88ff1222 0x1e3a043c41b02ce 0x174c044c765147e)) (q (w 0x1c34327892f0dc2 0x18e43d686a90e92 0x6b2043c08706b6 0xa743d9408f864a) (w 0xcc008808716c6 0x14402380350f4e 0x105c4db40478002 0x1c6c3ca8591071e)))) (q (q (q (w 0x127c08983a0810f 0x1ecc0e8808700fe 0x8c01587b1005a 0x31bc20f87df02aa) (w 0x277c0a3402d8e12 0x294c0bb82ad00d2 0x22242538c111562 0x107c637802d0aba)) (q (w 0x55438487a705e6 0xd401980510fbe 0x12c02381490002 0x5da000c001008e) (w 0x4048834908c6 0x316c1f1402d8332 0x407340338446 0x11e448856c806b))) (q (q (w 0x1eac0bc84730d8d 0x188c3d9850101be 0x1ec43dc85490f52 0x14438b87010f6a) (w 0xa140a1407f8002 0x1ec43dc805100fe 0x116203fc7b50002 0x14043d58bbb05d2)) (q (w 0x1ea43dc86230f66 0x1ec41ad87390f6a 0x402887170e02 0x4543c7408780fe) (w 0x21c0da8bbb029a 0x30643b2807f01c2 0x1524354871d0db6 0x1ea43da835b0e22))))) (q (q (q (q (w 0xd43d887b90f4e 0x1ea203fc0510002 0x124401a40878002 0x54c167409180fe) (w 0x2a6070898c8137 0xd5c3a281790136 0x188c51f87b3010e 0x1eac3d3862100a2)) (q (w 0x1ec401a807f0122 0x28fc2e9878e80a3 0x18e432780350f5a 0x1c44371835b0e92) (w 0x1e9c080805100fe 0x1fea028c6390d66 0xff403fc7b903ee 0x192c60c8765010f))) (q (q (w 0x1ea43da87170a92 0xd600080350f72 0x14401a8b63043d 0x1e9a01ac3790f62) (w 0x443d287b5061e 0x21c3d84035806a 0x1c7423240519032 0x43d4835b00a2)) (q (w 0x1463dc87b10a92 0x2b2c1af82ef0059 0x443d281bf0046 0xe0c12a8496805b) (w 0x40cc8463005a 0x1f7c00887a50046 0xc4a016cb63006a 0x11dc1a8853d0a3e)))) (q (q (q (w 0xcc03d807d0256 0x161c4b883bd0a8e 0x1b6c266802d0482 0x229c38e88bb114a) (w 0xd6c38b8711055e 0x122c3d487a716c6 0xd426787af0002 0x1540ef8132805b)) (q (w 0x443d287a90292 0x40118717114a 0xc7c45e4033806a 0x16542aa8c0505ca) (w 0x9042c381d112e2 0x1c5c32588bb0066 0x554245802d0f66 0xd43dc80110f5e))) (q (q (w 0x14c400087a90f4e 0x1624495402d80a2 0x443d281990472 0xc9421b833e8067) (w 0x147c01989170baa 0x443d284cf0216 0x1aa43d487b9055e 0x1e9c1ad87490e3a)) (q (w 0x1445b186510e56 0x19a2019c0350002 0x3004273815f0b3a 0x28cc012833f05d2) (w 0x90430f83251162 0x1c7439c87490066 0x1ee41ad82af0d52 0x43d487a7006a))))))) (q (q (q (q (q (q (w 0x960168507012a 0x12cc28f80b70af5 0x6640ef84bb0326 0x1ecc00887a50f52) (w 0xb600087170e26 0x187c25983251801 0x2324354802d0482 0x1c5c386835b0c96)) (q (w 0x1443d387b9004a 0xe9445d8686804b 0x1440198adf0e2e 0x943b2840307ce) (w 0x1eca016c0010f52 0xf9c3b2802d0eb2 0x1ed400087a9004a 0x1eb410088cc804b))) (q (q (w 0x7a43118af90dd6 0x1ec43ef82f30102 0x25f4366402d899e 0x1ea4016800d0ffe) (w 0x438886db05e6 0x443d28025037e 0xb3a016c0350fbe 0x1ecc3a281790152)) (q (w 0xd5c3ef82f3005a 0x426787b10f52 0x4401a87a5004a 0x3c40cb82ce805b) (w 0x1cb400182308067 0x20416482690502 0xc944f385eb166a 0xbcc01987a7001a)))) (q (q (q (w 0x1e945b187b30fbe 0xb437680350022 0xd43d287df05e6 0x162001c0250022) (w 0x1e941f580e114c2 0x1b6c00087a90022 0xb626787b10e22 0xbc4d080710181)) (q (w 0x443d2814901e2 0x1ecc0e8856080a3 0xb63d887a7005a 0x1ffc076801d19bd) (w 0xbcc0aa8051005a 0xd400887a50fbe 0x1eba00ec003004a 0x311c5e2402d9036))) (q (q (w 0xbcc1648269064a 0x14638686a30fbe 0x1ecc2c785910b0d 0x71c0e8851f0f5e) (w 0xd5c3d38cd70a72 0x15626780010f52 0xe3c02a817900a1 0x1c04001801d005a)) (q (w 0x1c5c32588bb114a 0x133c3d487a70f62 0x9400880350f4a 0x28fc54740038002) (w 0xd40128003003b 0x1c2425284748007 0x2e2a016c035004a 0x3b40068177092e))))) (q (q (q (q (w 0xcc1b884cb04aa 0x66412e89950902 0x1ed400180230002 0x1e943ef82f3005a) (w 0x1460128011006a 0x51c4ae804f0379 0x5d45b980d7027a 0xbcc0a482cb051e)) (q (w 0x9400880350f4a 0xd4c41f404f80be 0x29444b8859b0362 0x223c3d7848b0b0e) (w 0x3402780e10482 0x1ba435481550c12 0x1f7c3ad835b0e3a 0xb400180110f4a))) (q (q (w 0x943da87a9099e 0xd43d380510002 0xf1c18080a6809f 0xd3c0338ce30422) (w 0xb2c2538177018a 0x33c4be8093093e 0x4027800b01da 0x1d6c02881550292)) (q (w 0xb43da80030e52 0xd43d287df05e6 0xa3a005c0250022 0x3c401782cd00e2) (w 0x1e940a48009033a 0x2c5b140098022 0xb242f18370809f 0x1d6c17980010046)))) (q (q (q (w 0xb43da80030016 0x9400887a50fbe 0x14540664003806a 0x5e466b86851292) (w 0x13c3d981d10006 0x14400087a90f4e 0xb400e87b50016 0x212001c035004a)) (q (w 0x3104352400b881a 0x761cb8acd064a 0x5da012c3f70e4d 0x1c401282b91342) (w 0x1ebc05d802f01e2 0x1e943dc8003093a 0x2f409e40258022 0xf6c2498067018a))) (q (q (w 0xffc1758177040a 0x215c49582a318ba 0x1ee4000840d01de 0xc00887a5038a) (w 0x1d244cc801c805b 0x1c441ad889f0d52 0x1ea43d387b9005a 0x9424e87af0002)) (q (w 0x44047401d8006 0x2f1409f81d10f4e 0x1e9401287a7003a 0xbea00ec0030022) (w 0x1e9c00e802583ee 0x740b08024803b 0x1004402401d8f4e 0x1ea4001849d0f5e)))))) (q (q (q (q (q (w 0x7600e87650002 0x1aa400e81f714b1 0x2ea00ec7a706b6 0xff43d7400b8016) (w 0x1ff435f400b8016 0x245c19484e909ce 0x191c32888290f62 0x7dc0058765048a)) (q (w 0x173c00180110f4a 0xc8c2f082e705ca 0x1eb2012c7b90f4e 0x2d8c3d98b010232) (w 0x1a8c37088c9004a 0x173a012c7a70e1a 0x1e9c19185e110b6 0x1e9400e878f004a))) (q (q (w 0x137c22040258022 0x191c1fe87af1332 0xb9c11f823b0eca 0x17842e7889f05ca) (w 0x1e9c19187b90e22 0x17840fb80010f52 0x1e9c00e878f0646 0x41c384401d804a)) (q (w 0x1ee4001800b004b 0x2e00e80110f4a 0xc3ef803b08e9 0xa8c09f402d8292) (w 0x2c01280030002 0x443d28003005a 0x1d32005c01d0046 0x884104833b0086)))) (q (q (q (w 0x195c00281cf00f6 0x1a2c5ad80b301d6 0x1c4431c898d0db6 0x2ec00784cf0022) (w 0x443d287b90f5e 0x7400087a90f4e 0xc5c08287b10016 0x67a002c01d0006)) (q (w 0x3e3ef8475085a 0x743d38003000a 0x9637287b8800b 0x14bc0e880dd06e1) (w 0xbe01180010f66 0xbc3a586230581 0x94169833d0012 0x1c240aa87a70f72))) (q (q (w 0x2419c86e48013 0x8f444240098f72 0x5b414a80b50476 0x1e82012c75d0a32) (w 0xc7c19d8c050356 0x1c1441780250642 0x960e886390d16 0x1f433d80b50c89)) (q (w 0x62c3ae851900f6 0xcf419c82e71102 0x245e281d1004a 0x14c43d387b90022) (w 0x43d486390d16 0x2c00e8003062e 0x1e9c00e800f000a 0x6a410540058006))))) (q (q (q (q (w 0x1ecc4728a59039a 0xd6c37486a90c46 0x61c42887170e02 0x1ea43d3870d1292) (w 0x12643bc87b10002 0x12443d74009800a 0x170a004c0050012 0x14cc0bc85470142)) (q (w 0x188c3d988e50e8a 0x268c1cb87ad0472 0xc38b87010f4e 0x3e40be400b830e) (w 0x763ae8745001f 0x188c3d988e504de 0xc941cb87ad0476 0x1c344a487a71346))) (q (q (w 0x43d48b750016 0x5a400487ab0f62 0x243d58b750f52 0x181c4b4400b8002) (w 0x1ffc1ff800c804b 0x14dc47281790042 0xb4c01285470a66 0x1e9c1cb8a590472)) (q (w 0x1aa43d58b750f62 0x2438b870106b6 0x1e9400587af0002 0x8600280030022) (w 0x8241cb80970111 0x1a243d686d30232 0x845b18b010f66 0x1eac3d887a90f4e)))) (q (q (q (w 0x18e4327835b0e92 0x4004870d0dc2 0x8600587af000a 0x188c3d988e50039) (w 0x1de42e98ad30f5a 0x1d9451f83fd0f1e 0xc941cb892f0476 0x2dd43d887a90f4e)) (q (w 0xd6c3a486a90f56 0x252437086390c9e 0x1400080090e1a 0x76010800b0f5e) (w 0x86c56985270a71 0x1de411d823d03a2 0x203c1fe8397011e 0x2c3d78021003a))) (q (q (w 0xd6c38b86a90e02 0x1ec400487ab16ea 0x2600080110f4e 0x1400483810005) (w 0xf94495400b8f4e 0x1dd45b1819907ea 0x10b402987ae803b 0x31f43b28b3f1316)) (q (w 0x1dd400e81d1064a 0x1e9c3d4800b178a 0x400880090f4a 0x50a004c0050006) (w 0x2e01180010c46 0x113c0bc8acb059d 0x2c3d981eb0e8a 0xbcc1e081550e12))))))))) (q (q (q (q (q (q (q (q (w 0x8c0a48003005a 0x1ea400280110f4a 0x242678b750f62 0x8c0a1400b8002) (w 0x3c3ae401d8002 0x23943a2826f039a 0xc9400e86230f66 0x2dd43d887a90f4e)) (q (w 0x133c000870d1292 0x51a005c00b0012 0x294c4ef80d700d2 0xbcc253878108da) (w 0x1e940a487df02aa 0x2c2ae80110012 0x14bc52a80050006 0x2401180010372))) (q (q (w 0xc00580050aba 0xc1e087088017 0x43c12b400f8292 0x5da00ecb631602) (w 0x863ba817b038a 0x14007800b16c5 0xdac13d40258012 0x2d458087ad18c2)) (q (w 0x943d985190eba 0x1ebc1ad83250e92 0x127c2128021003a 0x1ea43ef87a714a6) (w 0x3c0058617084e 0x240a484cf0f4a 0x400880050c12 0xe18180018006)))) (q (q (q (w 0x2002c6250001 0x248448f40098c4e 0x1ce43e388150cfe 0x9f4000400b86b6) (w 0x461418000801f 0x200ec3310001 0xc54000402183ce 0xb60938000804b)) (q (w 0x2017c3190001 0xc6c00040358246 0x13e00182788087 0x2028c4ed0001) (w 0x794000405381b2 0x19e143800080ab 0x2034c3330001 0x2ba40004071878a))) (q (q (w 0x1f6001868080f7 0x2040c3ed0001 0x2c9c00040859086 0x2265818000810f) (w 0x2047c0030161 0x2e540004091965a 0x2560018a5e8127 0x204bcbb90001)) (q (w 0x1084000409b8382 0x29e001811e8143 0x2054c9ab0001 0x22cc00040b18886) (w 0x2d610380008167 0x205bc0fd0001 0x26400040bb8906 0x3061c480008133))))) (q (q (q (q (w 0x75a013c0270001 0x78c00040038006 0x33610b8000818b 0x2067c4c30001) (w 0x31ec00040d7898a 0x604e800081b3 0x27a04ec3d302ed 0x2da013c027011a)) (q (w 0x1f22046c2f1031a 0x1f1204fc4e10ab2 0x1e9206ec1ef110e 0x117458440df8ce2) (w 0x2442840c5818a 0x277a075c0cf0f5e 0x15423d80430272 0x2840bb81fd0126))) (q (q (w 0x3c6015808d02e2 0x2da050c1710141 0x14c116817705da 0x20841f9408d811a) (w 0x1162035c52100d6 0x15843d940f995ee 0x3f60e387b50f62 0x8a41d34101800a)) (q (w 0x14080841b06de 0x46c3d6410181d6 0x4263d887b30f52 0x422085c6ab0f21) (w 0x71c08087170e26 0x42a080c009000a 0x8e42d5834502c6 0x1c0c06e81791256)))) (q (q (q (w 0x27c18e804304d2 0x1aa43dc80eb0016 0x1c0431c869b06b6 0x404328872b0e2e) (w 0x145c3e0410b800a 0x24ac11c86710f8a 0x1c0c19380dd02f2 0x27c18e804304d2)) (q (w 0x1c4c395810b0016 0x1944354869b0e02 0x141ad86390e2e 0x2e08087b90012) (w 0x27e062823901bd 0x1408087b90016 0x1eb425989088017 0x142062c7b30f52))) (q (q (w 0x376017800b8016 0x6a06fc0f90f71 0x13643fe869309ae 0x1eb44728549143a) (w 0x1ec43d989170f6a 0x1c5c39c87490e02 0x27c3dc83d506b6 0x2406e87b9000a)) (q (w 0xd6c39c80de8037 0x123c1fb86c8813f 0x7ec001803d03d6 0xef421c843f0b22) (w 0xddc47284bd0af6 0x1ea43d686890212 0x1c4c04f87b10f66 0x1438887170dc6)))))) (q (q (q (q (q (w 0x45c07580090036 0x11d2001c0510016 0x2e0a4803b020e 0xe0758003013e) (w 0x1ec43dc809903e5 0xe00180508037 0xee3d881eb0f51 0xea01ec97302ad)) (q (w 0x124407540dd8922 0x1eb207cc00301bf 0x2425283cf031e 0x3e43d580eb0006) (w 0xe4c3ce400380a2 0xb2207cc675121e 0x5dc038818d01b2 0x17842e782d30472))) (q (q (w 0x9c18e801d00d2 0x1407e80508203 0xd14174877881fb 0x10c06c80710472) (w 0x4040b180fd0f72 0x18e4359802701d6 0x2e4c3bc41018006 0xc742f082d305d2)) (q (w 0xe7c4a841078086 0x22c162809d00b6 0x19c06c848d00e2 0x9c0758107001e) (w 0x7da02dc7b90006 0xb2c038800d01da 0x17842e782d30472 0x3b60138043063a)))) (q (q (q (w 0x1e6c17380950f29 0x7d41c7829711be 0x2741bf85cf068a 0xe4038808b0472) (w 0x16c076800f01b2 0x1acc08080fd0f72 0xc02880270c72 0x12440fe4039800a)) (q (w 0x9c0758055011a 0xc740ab405b8006 0x3c402d8043011b 0x1400480eb0922) (w 0x1baa076c0030072 0x3b4033848d057e 0x144002803900b6 0x3ac11280090006))) (q (q (w 0x8b41b74039800a 0x15406c80eb07b6 0x172202dc003004e 0x16c0fe8a150452) (w 0x33b4001802700aa 0xb4202dc0eb0836 0x24c1b7822b155a 0x111c01885c90156)) (q (w 0xc0048ced00b6 0x2da018c0eb0836 0x20f4540822b0c32 0x9c0fe84a114e2) (w 0xc07585970836 0x22c49e83ca80b7 0x106c01880df00b6 0x1400180eb0072))))) (q (q (q (q (w 0xcc07a873c8063 0xce16982e90ef2 0x24ac0cb82c50e79 0x19c01989390472) (w 0x1443dc8023020e 0x2407e80510076 0xce00180050062 0x14401cc00901b9)) (q (w 0xc4075803301b3 0x240844033800a 0x1c5c38981c701bb 0x3b6002803100a2) (w 0xc742e7823916ad 0x1bd41a588f081fb 0x1dc3c4851b07ee 0xb142d2863d0e7a))) (q (q (w 0x19c05d83f5032e 0x3f40218269001e 0x1cac07684470012 0x2c00280310ca2) (w 0xc075803300a2 0x14018803b01be 0xbc018c00900a2 0x18f40b88156805f)) (q (w 0x202019c5cf0472 0x1e6a040c2d11712 0xb4222835111c6 0x9c3da800d00ae) (w 0xb60bc87b90006 0xb404b82d302b1 0xc4019831d0102 0x1c041ad87390f6a)))) (q (q (q (w 0x6c01780030e2e 0xb6002835b0e3a 0x8e407a81f71271 0xc400183fb0e7a) (w 0x31c1b94033805e 0xce0188033017e 0xc404081970076 0xc0028009005a)) (q (w 0x141ad871d0036 0xb648b878c8037 0x144002801b04d2 0xcc5b482b28037) (w 0x1a4c3a287ab06a2 0x1eb43dc87b311ca 0x240bc81970f62 0x2c02880310102))) (q (q (w 0x3ac00180050036 0x19c1fa83fa8067 0xbc00d8033001e 0x25a007c0310006) (w 0x3c423d800d0302 0x9c0048491004a 0xbc007803101d6 0x3c01c8003000a)) (q (w 0xea001c0eb000a 0xc011850f0012 0x144007800501d6 0x37c4ab805a8007) (w 0xc400280eb0836 0x3c06c8003001e 0x1eca001c0eb000a 0x24062400f89c2))))))) (q (q (q (q (q (q (w 0x8b41dc401b838e 0x9601083690e1e 0x8462e853b0771 0x9c1168b76804f) (w 0x14c0108b090b8e 0x1eb426d8674804f 0xc616e86e4805f 0xe63dc80338f4a)) (q (w 0x142005c00b0e11 0x32e442b40398072 0x26c0cc84290326 0x1fd202bc0030072) (w 0x1b54414847d123e 0x8e41a286a90d5a 0x2400f800b004e 0x3841b882d30262))) (q (q (w 0xd44014848107b6 0xcd404985470182 0x15429789970a7e 0x15c0cc802100a6) (w 0x20b200fc0030072 0x14fc48b85bf0b7a 0x120400582d30136 0x24ac05d87b901de)) (q (w 0xe402b8199003e 0x278a005c0510006 0xd4400fc7ab12ea 0x2401280551202) (w 0x96010852f0006 0x14fc2a383e714c9 0x14bc012822d02e2 0x8400d80030042)))) (q (q (q (w 0x2f8c30083ac8037 0x1c24069801d0f96 0x143c52781550fbe 0x52400880030016) (w 0x9601787aa8043 0x9e0d2880101f5 0x5dc1e8808b0019 0x6c04d84ad0112)) (q (w 0x29f406d40298006 0x14ec2228861009a 0x10c037829b0c36 0x26c52784ad0152) (w 0x8e4515808b15f2 0x2c014800d00e2 0x2642014c01b0006 0x1a402180870192))) (q (q (w 0xbe1b480f302ee 0x1ecc3d6840b0ec9 0x2843da83e70f5e 0x269c4954039800a) (w 0x2b441e78145041a 0x2f401c81630f4a 0x5dc054804304d2 0x1429784ad149e)) (q (w 0x6c001800b005e 0xf2017c0290012 0x14bc25681770142 0x6c001802f000a) (w 0xda40038156805f 0x5c404640078006 0x127c00f835110c2 0x1c22b80cb01fe))))) (q (q (q (q (w 0x14021831d0552 0x2c014802f0022 0x222003c0090036 0x3340b5401f8152) (w 0x1b409e8145079a 0x2c24c8a4d0922 0x3a4053402980d2 0x3143b082bd0082)) (q (w 0x18e4371869b0f4a 0x1eac1b881790e22 0x10c13480bd0052 0x7c056817700d2) (w 0x4d4002852f095a 0x1c004801b0006 0x2400381da803f 0x1de2014c00b0922))) (q (q (w 0x76c01e8aff07fa 0x7c3d28043063a 0x7e00d80070012 0x3143b0804100f9) (w 0xa3415e80ad01d2 0x5dc0fa801f04d2 0x1a6c3d5837102f2 0x1c4431c80290dc6)) (q (w 0x1429784ad0f4a 0x1c004801b0006 0x24ac25b8266803f 0x2140a2853b14fa) (w 0x126452680fb00ca 0x2c30d8563001a 0x12940ed40298006 0xdc40bc82bd079e)))) (q (q (q (w 0x1e9431c869b0052 0x4414f82a10536 0x2c00e804304d2 0x5d40b980090006) (w 0x1c00d801f0136 0x12441ca86a08053 0x10404a402f8932 0x1ed40628761048e)) (q (w 0xd0416c802f0f56 0x1e94148831d0b9e 0x18e435987110dc6 0xdc41e78c1a805f) (w 0x9a40ed8491094a 0x18e434d802f0086 0xa4002809b0f4a 0x2c0048007003e))) (q (q (w 0x2cc003c01b0006 0x9e54e8026803f 0x7c01380250f1d 0xc002852f0012) (w 0xdda00fc007022e 0x963d6878f09b6 0x1405987110dc6 0x1c004801f022e)) (q (w 0x2be404d890c800f 0x5c404e401f8336 0x143c38440278142 0x7c2013c00b004e) (w 0x26425983e705aa 0x10c13482b70f6a 0x1a6c0bc87a50152 0x7d41ad871d0c72)))))) (q (q (q (q (q (w 0x9c1b8817701ae 0x14c4002852f095a 0x7c00380230c12 0xa6001800b0036) (w 0x2cc3d480f90f59 0x1401387110dc6 0x133c01481170012 0xc00d801f000e)) (q (w 0x1c2402f8000804f 0x143c024800d0fbe 0x600581490042 0xf3c06784f50719) (w 0xa6c15e81030282 0x10c1348011053e 0x5e43d28149003a 0x14bc011800106e2))) (q (q (w 0x18e434d80d70006 0x6c00f8007004e 0x552000c0050006 0x1c00080b3151e) (w 0xc005801b003e 0xa24507400180a2 0x2ac0c883870862 0x89c05a81771112)) (q (w 0xc00280510a5e 0xa8414d8c10800f 0x1eac36b80a28023 0x563db80150836) (w 0x1c24390829306a9 0x2cc00a80170146 0x3bc0088043022e 0x5d44ef8b090472)))) (q (q (q (w 0x89c1a8819b000e 0x14bc0048ab30122 0x4028855d000a 0x104a000c0030016) (w 0x144002852f0c32 0xc0058199016e 0x326c3d440018002 0xfdc1eb8223071e)) (q (w 0x1f9c12086df06a2 0x1ecc0c188e50e8a 0x1c7445d87b10f4a 0x1c341ad87171292) (w 0xb5415b4003800a 0x9ac131400784da 0x1407288110496 0x22ec3808649000e))) (q (q (w 0x202c2b287170ca2 0x182400080030f92 0xfdc49b4003813e 0x1b7c111835116ea) (w 0x60c3a287e70482 0x143d887b311ca 0x1c5c4a4871d1176 0x133c000870d06b6)) (q (w 0xe00187b50f4a 0x4c2cc803f1229 0x2e1c2871b0b02 0x74c00c8b250575) (w 0x175c06182750016 0x23940c1817f1262 0x1ec448b87b90f66 0x1cac32487170e02))))) (q (q (q (q (w 0x1e94005c0010ca2 0x72c11a4011800a 0x563e18385035e 0x1ac1fb8b611009) (w 0x1ecc00087170e02 0x293200bc0770f62 0x15ec2c885cb084a 0x2dd459f83dd0f56)) (q (w 0x5400b8adf0f52 0x24c42a3837b14ee 0x1ec43d988e5193e 0x194438087130e56) (w 0x16b400080050e2e 0x1e9400180110c12 0xfcc20f87088023 0x1c00a807700ea))) (q (q (w 0xdec3d483510066 0x1ecc64f85050e8a 0x19443808649000a 0x1e943d881830e2e) (w 0x40088149099e 0x932003c0030b5a 0x2dd43d5893905b6 0x1f0c3d98745002e)) (q (w 0x2c00087b10306 0x1c2a008c003000a 0x44472823d0476 0x1c148800b0c12) (w 0x1c5c38080030b5a 0x43d88183000a 0x277c02140038f4a 0x117c13485470f72)))) (q (q (q (w 0xec32a8c9f0066 0x1cac00487b10f66 0x1438b86510e02 0x8c00381750002) (w 0x1e00187a5099e 0x2ba005c0310f71 0x4629887b50966 0xa005c2e10015)) (q (w 0x2c00080050022 0xc00080050a5e 0x65405b40038f4a 0x2b7c25f400b85e2) (w 0x405b8a3f02f2 0x157c38e80448023 0x56304835b1326 0x1ed412080050f66))) (q (q (w 0x1d9200bc5310002 0x1c740fb807307fa 0xd6c4c9868b0d96 0x39c00b86390e22) (w 0x1ed400287b30f52 0x28fc3d740178002 0x412080a5146a 0xf6407a88908033)) (q (w 0x15444de805d0f56 0x1d9400c87b903ee 0x1a2c38e86ff00e6 0x19444c986cb0d66) (w 0x1c44290863906b6 0x1ecc12080170f62 0x400287a90f6a 0x1c1c3f840178006)))))))) (q (q (q (w 0xb4c0d4866d016e 0x173c49c832d0656 0x6632886ff0c12 0x183c19b8c410e95) (w 0x1c4444f89990aae 0x1acc566835b0e72 0x11a00dc5ed0c72 0xfdc11c825b15be)) (q (w 0x5dc16188890512 0x6e41a884850f02 0x2c04d8ab30a7e 0x5c00087a90aba) (w 0x31fc49c400b8006 0x227c286801b0b9e 0x274c29e401b8e22 0x20a00ec72306a2))) (q (q (w 0x7456f8b6107fa 0x2429787ad0d12 0x1ce400d87af000a 0x2c3dc891706b6) (w 0x1ea400b85ad0a62 0x12d41d9400b8002 0x1ecc3d480090f5a 0xecc51f82c08037)) (q (w 0x6c00487ad004a 0x1c4437187b30e8e 0x239400c823f0eca 0x143d4800b0f62) (w 0xc00080170b5a 0x37 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,12214755360),(2,235),(3,126456052269171),(4,219),(5,127007418376224),(7,1053908840976621628),(8,747791047662603372565085003889),(9,517972787932028935),(10,75259801717112562927394848),(11,131955220701216),(12,75262384283801433512738848),(13,9187406354009987219470),(17,1761313),(21,136903090692231),(22,1117021365884313650),(26,10537361555),(37,136904298848289),(39,1378131176279400466),(40,114),(44,1925210),(48,62870636653077122505597064),(49,936862535705043083),(53,7261699395936068790379283141714023),(61,990891434562527379),(63,136349643317351),(71,168229104672791),(77,227),(88,1035946124077326383),(91,136901547188390),(104,16644907123),(106,8486511194034660122657),(110,13356496678136182628394),(113,124528251764374608903348256),(123,136347160289383),(157,34760380886610822994444320),(161,1035947775425626227),(170,15033663521),(208,1035920284480225327),(209,1747463179363278880),(212,1612345298024603689),(220,9187564043226314358990),(228,6775072593222726550616138966229006),(251,16644243513),(289,1117010917370028089),(294,16711868440),(297,103370832354941638869213271),(343,544997682620997665),(352,15034171485),(383,30789479956497),(415,7708226869975078991171395145662512),(429,413),(430,212949263467218823329530314758),(438,4888617850064992232106215659151407),(479,8855364976075572961327),(508,1837530776011939919),(514,9187564044321865908271),(531,1121528813467205789),(570,10201727009),(572,188022327492630),(579,8486439136439615938607),(590,132506251927705),(600,1040445877024596103),(601,16108044397),(615,704545),(620,63779258458189),(637,63778184716348),(645,193520556802128),(663,15705333875),(687,62126433886240),(699,126034796857422979273547858),(707,13577312604388260962351),(752,4026990624),(778,15100772385),(796,432),(808,420),(821,3350817),(822,216057524879400),(837,3547439),(839,3186995),(857,3547457),(858,218258695880776),(863,224306009833544),(869,3514703),(877,3514711),(882,8121114680),(895,3449191),(900,15033565217),(902,416),(904,428),(909,517973337956999210),(917,3449203),(931,63779392733266),(933,66528171753532),(960,1121523862913581171),(987,1121528813870309583),(1007,15033630753),(1041,508963937799495697),(1092,1121528813870252205),(1100,63779392602162),(1103,3514721),(1138,128650578813027),(1163,16643956851),(1180,3758489632),(1188,3416427),(1207,206716307136568),(1219,53332421525578),(1225,62126165450784),(1233,6510305312),(1258,1121528814205984976),(1264,27448025128),(1294,14020070494803673833564),(1310,13577884581332616077360),(1311,136904298438801),(1314,1657456619972001840),(1321,16711778457),(1335,1044962122311327951),(1337,113809252556943),(1369,1121528813870399686),(1379,113643491678320666631372852),(1382,175929981050912),(1391,113259361722383),(1426,16644489273),(1434,9187577558973266985127),(1460,1117010917370249273),(1536,940945655496914586780666634288),(1548,1657386792259280913),(1560,891425031574052344718489354278),(1565,1121520016233332893),(1591,1121528812259319953),(1596,1540340481685938263),(1643,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1c6c169862d0bc1 0x30c40bc821b016e 0x18242fa866d0e0e 0x8f411d86510dfe) (w 0x87406e401d8032 0x252400c801d0036 0x143d988e50e1a 0x400180170b5a)) (q (w 0x68a00bc00b0f62 0x1d1c05c804f0d1e 0x1acc2f68acd005a 0x1ee4002863911ca) (w 0x400587b1002e 0x1e02005c0030562 0x2dc20281a102e6 0x561208014802f))) (q (q (w 0x13642a984d70d7d 0x245c5228a1d13c2 0x1eb400a87b905ce 0x157c38e87490012) (w 0x1ed4120835b1326 0x1429880010f66 0x1edc0688a6e802b 0x54002852f0016)) (q (w 0x2acc63c87ac8037 0x1eac00a852f0012 0x1400d87110db6 0x106c071878e803f) (w 0x4ec2bb87af09b6 0x245c00487ad0876 0xd6c386801f0f72 0x14c400a801b0f56)))) (q (q (q (w 0x143d9800b07aa 0x72c009835c802b 0x14e466b82230a96 0xb3a009c2410a6a) (w 0x4c0bc80b70486 0x4e0d482d308e2 0x17ac48b8b35016d 0x243d6843b0baa)) (q (w 0xb4c14b80130f56 0xf543da89930abe 0x1bfc31c868b11ca 0x543d886510e56) (w 0x2c00080050f66 0x29cc03040138006 0x1d9401b8177083e 0x8fc08282f105da))) (q (q (w 0x93400b800d0472 0x1ec40158019092a 0x1d9200bc0b10b5a 0x1ebc17f893906da) (w 0x1eb413489a316d2 0x239400b8009005a 0x245a00bc7b30f62 0x1eb421d85d5003a)) (q (w 0x16b400b87ab0012 0x2394328872b0026 0x143d980150f62 0xe00080030016) (w 0x11d2005c2f3016d 0x1ed451f801105e6 0xf3403d800c8023 0x2224529817700c6))))) (q (q (q (q (w 0x107c2588c6f13aa 0x31bc243800a801b 0x14259400b883e 0x41ad871d0b0e) (w 0x4e3da87af0f52 0xe3c28583f704a5 0x1b6c3d782c1130e 0x1eb421d8711113e)) (q (w 0x4c00184cf0012 0x5604d81b88027 0x243d6891709f5 0x5e3dc86e50672) (w 0x1b9200ac023002a 0x3400b4019964a 0x1c243d78149002a 0x4c00187df02aa))) (q (q (w 0x8c0048142801b 0x1aa004c003001a 0x1401a87b314e6 0x1f7c0aa800b000e) (w 0x343d886510dfe 0x4c004841f0002 0x62002c0030e12 0x2400287b901aa)) (q (w 0x722002c003001a 0x30ec56f8a3d07ee 0x140a48615147e 0x1a2c38886cb0482) (w 0x1ed41ad871d0c72 0x1e3d480030002 0xcbc31a84e7067d 0x1acc120878f122e)))) (q (q (q (w 0xd6c3a4871d0c72 0x25ba004c7b90002 0x16e2005c7b903ee 0x199c35a83f90b36) (w 0x23c23c400d8cd6 0x3421b86e51132 0x1c4436d86650d1e 0x3062006c35b0e3a)) (q (w 0x57c03c84030392 0x245c0058105001a 0x1ee41578009026a 0x1428387a9000e) (w 0x1a2c38886cb0482 0xd6c39c871d0c72 0xc26780010f6a 0x2b1c26b8058800f))) (q (q (w 0xce4600874b001e 0x245c3dc86e505ca 0x90400280070096 0xd6c3a487390e3a) (w 0x1e00180010f6a 0x28fc00883bf0f49 0x57a005c0010c2a 0x2409a8917001a)) (q (w 0x152415781051046 0x1ea400587b900fe 0x1a2c12080050a0e 0x133c00087b50c72) (w 0x600387b10006 0x1ec4000804b01ed 0x1400187b5000e 0x1ee40fb86e48003)))))) (w 0x430a8427093a 0x1440018149000a 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h31 h32 h55 h59 h61 h62 h79 h95 h96 h97 h108 h123 h125 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4136,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1094 18),Z2020,Z3007⟩,⟨Z329,Z1265,(R u108 Z2198 108),Z3524⟩,⟨(R Z563 u79 79),(R Z1446 u96 96),(R u63 Z2394 63),Z3789⟩,⟨Z934,(R u108 (R u98 Z1827 98) 108),(R (R Z2726 u55 55) u61 61),Z3930⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1153 u31 31) u55 55),Z2051,(R u127 (R u125 Z3163 125) 127)⟩,⟨Z400,(R u82 Z1323 82),(R u108 Z2266 108),Z3594⟩,⟨(R Z640 u15 15),(R u32 Z1502 32),Z2499,Z3829⟩,⟨(R Z966 u81 81),Z1887,Z2782,Z3959⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1191 32),(R Z2086 u33 33),Z3321⟩,⟨(R u65 Z446 65),Z1370,(R u125 Z2310 125),Z3642⟩,⟨Z720,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2644 u123 123),Z3862⟩,⟨(R u82 Z1010 82),(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128),Z4040⟩⟩,⟨⟨Z276,(R Z1230 u96 96),(R u34 Z2134 34),Z3447⟩,⟨Z512,Z1404,(R u62 Z2343 62),Z3735⟩,⟨Z814,Z1777,Z2680,Z3886⟩,⟨Z1053,(R Z1982 u55 55),(R u125 Z2955 125),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4153,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1109 82),Z2029,Z3071⟩,⟨Z336,Z1274,(R u108 Z2250 108),Z3540⟩,⟨(R u108 Z595 108),(R (R Z1469 u31 31) u61 61),Z2450,Z3799⟩,⟨(R Z940 u17 17),(R u98 Z1837 98),(R u125 Z2744 125),Z3936⟩⟩,⟨⟨(R u65 Z129 65),Z1158,Z2055,(R (R u125 Z3175 125) u126 126)⟩,⟨Z404,(R u82 Z1331 82),(R u108 Z2270 108),Z3614⟩,⟨Z653,(R u62 Z1510 62),Z2525,Z3835⟩,⟨(R u18 Z972 18),Z1894,(R (R Z2804 u114 114) u126 126),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1199 32),Z2093,Z3333⟩,⟨(R u65 Z452 65),(R (R Z1389 u95 95) u123 123),(R u125 Z2322 125),Z3684⟩,⟨Z777,(R u98 Z1735 98),Z2652,Z3873⟩,⟨Z1025,(R u98 Z1943 98),(R (R Z2910 u119 119) u128 128),Z4046⟩⟩,⟨⟨Z288,Z1235,(R u108 (R u98 Z2157 98) 108),Z3473⟩,⟨Z532,(R u32 Z1413 32),(R u62 Z2349 62),Z3758⟩,⟨(R (R Z824 u79 79) u96 96),Z1789,Z2691,Z3901⟩,⟨Z1065,Z1991,(R Z2962 u123 123),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4158,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1119 82),Z2040,(R (R (R Z3094 u44 44) u59 59) u64 64)⟩,⟨(R Z348 u79 79),Z1288,(R u108 Z2255 108),Z3560⟩,⟨(R u108 Z606 108),(R u125 Z1480 125),(R (R Z2460 u44 44) u64 64),Z3805⟩,⟨Z950,Z1855,Z2753,Z3944⟩⟩,⟨⟨Z175,(R Z1178 u119 119),Z2063,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨(R u1 Z420 1),Z1341,Z2277,Z3618⟩,⟨(R Z668 u79 79),Z1532,Z2594,Z3841⟩,⟨(R u18 Z985 18),Z1905,Z2875,(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z232 65),Z1211,Z2103,Z3341⟩,⟨Z488,(R (R Z1393 u95 95) u123 123),Z2331,Z3697⟩,⟨(R u32 Z791 32),Z1746,Z2656,Z3878⟩,⟨Z1038,(R u98 Z1950 98),Z2921,Z4056⟩⟩,⟨⟨(R Z296 u66 66),Z1247,Z2170,Z3491⟩,⟨Z546,Z1429,Z2364,Z3763⟩,⟨(R u82 Z906 82),(R Z1794 u97 97),(R Z2697 u114 114),Z3912⟩,⟨(R Z1072 u81 81),(R (R Z2008 u111 111) u119 119),Z2969,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4163,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,Z2044,(R u108 Z3117 108)⟩,⟨Z383,(R u18 Z1303 18),(R u108 Z2259 108),Z3575⟩,⟨Z628,(R u125 Z1493 125),Z2476,Z3816⟩,⟨Z961,(R Z1875 u33 33),(R u62 Z2762 62),Z3952⟩⟩,⟨⟨Z194,Z1182,Z2070,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u1 Z426 1),(R (R Z1364 u31 31) u59 59),(R Z2299 u61 61),Z3633⟩,⟨Z695,(R u32 Z1618 32),(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨(R u82 Z1000 82),(R u34 Z1916 34),(R (R Z2883 u55 55) u64 64),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z239 65),Z1218,(R Z2112 u97 97),Z3428⟩,⟨Z498,(R u32 Z1399 32),(R u62 Z2337 62),Z3719⟩,⟨Z795,Z1765,(R Z2671 u50 50),Z3882⟩,⟨(R Z1046 u17 17),Z1965,(R (R Z2935 u59 59) u61 61),Z4062⟩⟩,⟨⟨Z310,(R Z1256 u17 17),(R (R Z2193 u44 44) u59 59),Z3500⟩,⟨Z558,(R Z1441 u96 96),(R Z2380 u126 126),Z3774⟩,⟨Z917,(R u34 Z1800 34),Z2710,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u18 Z1081 18),Z2014,(R u62 Z2978 62),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4137,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1103 82),Z2021,(R (R Z3012 u114 114) u126 126)⟩,⟨Z330,Z1267,(R u108 Z2200 108),Z3536⟩,⟨(R Z564 u79 79),Z1447,(R u63 Z2396 63),Z3791⟩,⟨Z935,(R u98 Z1828 98),(R u125 Z2734 125),Z3931⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1154 u31 31) u55 55),Z2052,(R u127 (R u125 Z3164 125) 127)⟩,⟨Z401,(R u82 Z1325 82),(R u108 Z2267 108),Z3595⟩,⟨Z650,(R u32 Z1503 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3830⟩,⟨(R Z967 u81 81),Z1888,Z2783,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z212 1),Z1192,(R Z2088 u33 33),Z3323⟩,⟨(R u65 Z447 65),Z1375,(R u125 Z2312 125),Z3644⟩,⟨Z721,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2645 u119 119) u123 123),Z3864⟩,⟨(R u82 Z1011 82),(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128),Z4041⟩⟩,⟨⟨Z277,(R Z1232 u96 96),(R u108 (R u98 Z2145 98) 108),Z3458⟩,⟨Z521,(R u32 Z1406 32),Z2344,Z3739⟩,⟨Z816,Z1778,Z2681,Z3896⟩,⟨Z1057,(R Z1983 u55 55),(R u125 Z2956 125),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4154,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1113 82),Z2031,Z3086⟩,⟨Z342,Z1277,(R u108 Z2252 108),Z3543⟩,⟨(R u108 Z598 108),(R (R Z1470 u31 31) u61 61),(R (R Z2456 u44 44) u64 64),Z3800⟩,⟨(R Z941 u17 17),(R u108 (R u98 Z1839 98) 108),Z2745,Z3937⟩⟩,⟨⟨(R u65 Z130 65),Z1161,Z2056,(R u62 Z3194 62)⟩,⟨Z405,(R u82 Z1332 82),(R u108 Z2271 108),Z3615⟩,⟨Z663,(R u62 (R u32 Z1513 32) 62),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3837⟩,⟨(R u18 Z974 18),(R Z1901 u97 97),(R (R Z2805 u114 114) u126 126),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z226 65),(R u32 Z1200 32),Z2097,Z3335⟩,⟨Z455,(R (R Z1390 u95 95) u123 123),(R Z2324 u111 111),Z3686⟩,⟨Z788,(R u98 Z1736 98),Z2653,Z3874⟩,⟨Z1027,(R u98 Z1944 98),(R Z2911 u128 128),Z4048⟩⟩,⟨⟨Z289,Z1236,(R u108 (R u98 Z2158 98) 108),Z3475⟩,⟨(R Z533 u15 15),Z1423,Z2356,Z3759⟩,⟨(R (R Z828 u79 79) u96 96),Z1790,Z2693,Z3902⟩,⟨Z1069,Z1997,Z2965,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4159,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1120 82),Z2041,(R (R (R Z3096 u44 44) u59 59) u64 64)⟩,⟨(R Z352 u79 79),(R u18 Z1290 18),(R u108 Z2256 108),Z3561⟩,⟨(R u108 Z610 108),(R u125 Z1482 125),(R (R Z2461 u44 44) u64 64),Z3806⟩,⟨Z951,Z1866,(R u62 Z2755 62),Z3945⟩⟩,⟨⟨Z184,(R (R Z1179 u95 95) u119 119),Z2064,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨(R u1 Z421 1),Z1343,Z2280,Z3619⟩,⟨(R Z670 u79 79),Z1534,(R (R Z2615 u55 55) u59 59),Z3848⟩,⟨(R u82 Z997 82),(R u34 Z1906 34),Z2878,(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z233 65),Z1212,Z2106,Z3384⟩,⟨Z491,Z1394,(R u62 Z2332 62),Z3704⟩,⟨Z792,Z1751,Z2664,Z3879⟩,⟨Z1039,Z1955,Z2922,Z4059⟩⟩,⟨⟨(R Z298 u66 66),Z1248,Z2181,Z3495⟩,⟨Z547,Z1430,Z2368,Z3764⟩,⟨(R u82 Z907 82),(R Z1795 u97 97),(R Z2699 u114 114),Z3913⟩,⟨(R Z1074 u81 81),(R (R Z2009 u111 111) u119 119),(R u62 Z2971 62),Z4121⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1130,Z2045,(R (R Z3119 u123 123) u128 128)⟩,⟨Z387,(R u82 Z1316 82),(R u108 Z2261 108),Z3579⟩,⟨Z637,(R Z1494 u95 95),(R u108 Z2479 108),Z3823⟩,⟨Z962,Z1880,(R u62 Z2767 62),Z3955⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1184 32),Z2076,Z3317⟩,⟨(R u65 Z437 65),(R (R Z1366 u31 31) u59 59),(R Z2300 u61 61),Z3635⟩,⟨Z707,(R u32 Z1620 32),Z2630,Z3859⟩,⟨(R u82 Z1007 82),(R u34 Z1917 34),(R (R Z2884 u55 55) u64 64),Z4030⟩⟩,⟨⟨Z244,Z1224,(R Z2114 u97 97),Z3441⟩,⟨Z504,(R u32 Z1400 32),(R u62 Z2339 62),Z3722⟩,⟨(R u32 Z796 32),Z1766,(R Z2673 u50 50),Z3883⟩,⟨(R Z1048 u17 17),Z1969,(R (R Z2938 u59 59) u61 61),Z4063⟩⟩,⟨⟨Z316,(R Z1259 u17 17),(R (R Z2194 u44 44) u59 59),Z3505⟩,⟨(R Z559 u79 79),(R Z1442 u96 96),(R u63 Z2385 63),Z3784⟩,⟨Z922,(R u34 Z1802 34),(R (R Z2721 u55 55) u61 61),Z3923⟩,⟨(R u18 Z1083 18),Z2016,(R Z2989 u50 50),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4138,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1107 82),Z2025,(R (R Z3016 u114 114) u126 126)⟩,⟨Z332,Z1271,(R u108 Z2205 108),Z3538⟩,⟨Z565,Z1452,(R u63 Z2399 63),Z3792⟩,⟨Z936,(R u98 Z1829 98),(R u125 Z2735 125),Z3934⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1155 u31 31) u55 55),Z2053,(R u127 (R u125 Z3165 125) 127)⟩,⟨Z402,(R u82 Z1328 82),(R u108 Z2268 108),Z3596⟩,⟨Z651,(R u62 (R u32 Z1504 32) 62),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3831⟩,⟨(R Z969 u81 81),Z1892,Z2795,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1196 32),(R Z2089 u33 33),Z3325⟩,⟨(R u65 Z449 65),Z1381,(R u125 Z2319 125),Z3661⟩,⟨Z722,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨Z1021,(R u98 Z1938 98),(R Z2908 u119 119),Z4044⟩⟩,⟨⟨Z282,(R Z1233 u96 96),(R u98 Z2148 98),Z3469⟩,⟨Z522,(R u32 Z1407 32),(R u62 Z2345 62),Z3741⟩,⟨Z818,Z1779,Z2682,(R (R Z3897 u15 15) u79 79)⟩,⟨Z1063,(R Z1984 u55 55),(R u125 Z2957 125),Z4109⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4155,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1114 82),Z2033,(R (R (R Z3092 u44 44) u59 59) u64 64)⟩,⟨Z345,(R Z1285 u81 81),(R u108 Z2253 108),Z3546⟩,⟨(R u108 Z600 108),(R (R Z1471 u31 31) u61 61),(R (R Z2458 u44 44) u64 64),Z3801⟩,⟨Z948,(R u108 (R u98 Z1840 98) 108),(R u125 Z2746 125),Z3938⟩⟩,⟨⟨Z139,Z1167,Z2057,(R u62 Z3195 62)⟩,⟨Z406,(R u82 Z1334 82),(R u108 Z2273 108),Z3616⟩,⟨Z664,(R u62 (R u32 Z1515 32) 62),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3839⟩,⟨(R u18 Z981 18),(R Z1903 u97 97),Z2859,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1202 32),Z2100,Z3337⟩,⟨Z478,(R Z1391 u123 123),Z2329,Z3688⟩,⟨(R u32 Z789 32),(R u98 Z1739 98),Z2654,Z3875⟩,⟨Z1032,(R u98 Z1948 98),Z2912,Z4053⟩⟩,⟨⟨Z293,Z1239,(R u98 Z2160 98),Z3488⟩,⟨Z541,Z1424,Z2357,Z3760⟩,⟨(R u18 Z891 18),Z1791,(R Z2694 u114 114),Z3908⟩,⟨(R Z1070 u81 81),(R (R Z2005 u111 111) u119 119),(R u62 Z2966 62),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4160,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1121 82),Z2042,(R u108 Z3111 108)⟩,⟨Z353,(R u18 Z1297 18),(R u108 Z2257 108),Z3572⟩,⟨Z612,(R u125 Z1483 125),(R u108 Z2472 108),Z3808⟩,⟨Z952,Z1868,Z2757,Z3949⟩⟩,⟨⟨Z185,(R (R Z1180 u95 95) u119 119),Z2065,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨(R u1 Z423 1),Z1344,Z2283,Z3620⟩,⟨Z671,(R (R Z1548 u96 96) u126 126),(R (R Z2616 u55 55) u59 59),Z3849⟩,⟨(R u82 Z998 82),(R u34 Z1910 34),(R (R Z2880 u55 55) u64 64),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z237 65),Z1214,Z2109,Z3424⟩,⟨Z492,(R u32 Z1395 32),Z2333,Z3716⟩,⟨(R u32 Z793 32),Z1754,Z2665,Z3880⟩,⟨Z1043,Z1958,(R (R Z2933 u59 59) u61 61),Z4060⟩⟩,⟨⟨(R Z299 u66 66),Z1251,Z2183,Z3496⟩,⟨Z548,Z1436,Z2370,Z3765⟩,⟨(R u82 Z910 82),(R Z1796 u97 97),Z2700,Z3914⟩,⟨Z1076,(R (R Z2010 u111 111) u119 119),(R u62 Z2972 62),Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1132,Z2046,(R u127 (R u125 Z3161 125) 127)⟩,⟨Z395,(R u82 Z1319 82),(R u108 Z2262 108),Z3589⟩,⟨Z638,Z1500,(R (R Z2485 u111 111) u128 128),Z3826⟩,⟨Z963,Z1881,(R u62 Z2768 62),Z3956⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1187 32),Z2080,Z3318⟩,⟨(R u65 Z440 65),(R (R Z1367 u31 31) u59 59),(R Z2302 u61 61),Z3639⟩,⟨Z718,(R u32 Z1623 32),(R (R Z2641 u119 119) u123 123),Z3860⟩,⟨(R u82 Z1008 82),(R u34 Z1922 34),Z2898,Z4034⟩⟩,⟨⟨Z247,Z1227,(R Z2115 u97 97),Z3445⟩,⟨(R Z507 u66 66),(R u32 Z1401 32),(R u62 Z2341 62),Z3724⟩,⟨(R u32 Z797 32),(R Z1768 u33 33),Z2678,Z3884⟩,⟨Z1051,Z1971,(R u125 Z2943 125),Z4103⟩⟩,⟨⟨Z319,Z1262,(R (R Z2195 u44 44) u59 59),Z3517⟩,⟨(R Z560 u79 79),(R Z1443 u96 96),(R u63 Z2388 63),Z3786⟩,⟨Z924,(R u34 Z1811 34),(R (R Z2722 u55 55) u61 61),Z3924⟩,⟨(R u18 Z1087 18),Z2017,Z2994,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4139,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1108 82),Z2028,(R (R Z3017 u114 114) u126 126)⟩,⟨Z333,Z1273,(R (R Z2222 u111 111) u123 123),Z3539⟩,⟨Z593,Z1464,Z2435,Z3794⟩,⟨Z937,(R u108 (R u98 Z1836 98) 108),Z2736,Z3935⟩⟩,⟨⟨(R u65 Z128 65),Z1156,Z2054,(R u127 (R u125 Z3166 125) 127)⟩,⟨Z403,(R u82 Z1329 82),(R u108 Z2269 108),Z3613⟩,⟨Z652,(R u62 Z1507 62),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3833⟩,⟨(R u18 Z971 18),Z1893,(R (R Z2801 u114 114) u126 126),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z221 65),(R u32 Z1197 32),Z2091,Z3328⟩,⟨(R u65 Z450 65),(R Z1388 u95 95),(R u125 Z2321 125),Z3665⟩,⟨Z723,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2647,Z3868⟩,⟨Z1023,(R u98 Z1942 98),(R (R Z2909 u119 119) u128 128),Z4045⟩⟩,⟨⟨Z287,(R Z1234 u96 96),(R u108 (R u98 Z2154 98) 108),Z3471⟩,⟨Z528,(R u32 Z1412 32),(R u62 Z2348 62),Z3756⟩,⟨Z821,Z1780,Z2690,Z3900⟩,⟨Z1064,Z1985,Z2958,Z4111⟩⟩⟩,⟨⟨⟨⟨Z88,Z4156,Z88,Z88⟩,(R u82 Z1115 82),Z2039,(R (R Z3093 u59 59) u64 64)⟩,⟨(R Z347 u79 79),(R Z1286 u81 81),(R u108 Z2254 108),Z3553⟩,⟨(R u108 Z604 108),(R (R Z1473 u31 31) u61 61),(R Z2459 u64 64),Z3803⟩,⟨Z949,Z1852,(R Z2749 u119 119),(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨Z172,(R (R Z1177 u95 95) u119 119),Z2060,(R u62 Z3196 62)⟩,⟨(R u1 Z417 1),Z1337,Z2276,Z3617⟩,⟨(R Z667 u79 79),(R u62 (R u32 Z1516 32) 62),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3840⟩,⟨(R u18 Z983 18),(R Z1904 u97 97),Z2872,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z231 65),Z1205,Z2102,Z3339⟩,⟨Z486,(R (R Z1392 u95 95) u123 123),Z2330,Z3691⟩,⟨Z790,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2655,Z3876⟩,⟨Z1037,(R u98 Z1949 98),Z2920,Z4055⟩⟩,⟨⟨(R Z294 u66 66),Z1242,(R u98 Z2161 98),Z3489⟩,⟨Z542,Z1428,Z2362,Z3762⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1792,(R Z2696 u114 114),Z3909⟩,⟨(R Z1071 u81 81),(R Z2006 u111 111),Z2968,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4162,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1126,Z2043,(R u108 Z3113 108)⟩,⟨Z363,(R u18 Z1299 18),(R u108 Z2258 108),Z3574⟩,⟨Z618,(R u125 Z1491 125),(R u108 Z2474 108),Z3809⟩,⟨Z960,(R Z1874 u33 33),(R u62 Z2761 62),Z3951⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1181 u95 95) u119 119),Z2067,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨(R u1 Z424 1),(R (R Z1363 u31 31) u59 59),(R Z2297 u61 61),Z3632⟩,⟨Z694,(R u32 Z1617 32),(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨(R u82 Z999 82),(R u34 Z1911 34),(R (R Z2881 u55 55) u64 64),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z238 65),Z1215,(R Z2111 u97 97),Z3427⟩,⟨Z497,Z1398,(R u62 Z2335 62),Z3718⟩,⟨(R u32 Z794 32),Z1763,(R Z2670 u50 50),Z3881⟩,⟨(R Z1044 u17 17),Z1959,(R (R Z2934 u59 59) u61 61),Z4061⟩⟩,⟨⟨Z300,Z1254,(R (R Z2191 u44 44) u59 59),Z3498⟩,⟨Z554,Z1440,(R Z2376 u126 126),Z3773⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1799,Z2706,Z3916⟩,⟨(R u18 Z1077 18),Z2011,(R u62 Z2977 62),Z4124⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1151 u31 31) u55 55),Z2047,(R u127 (R u125 Z3162 125) 127)⟩,⟨Z399,(R u82 Z1322 82),(R u108 Z2265 108),Z3591⟩,⟨(R Z639 u15 15),(R u32 Z1501 32),Z2488,Z3828⟩,⟨(R Z964 u81 81),Z1882,(R Z2776 u50 50),Z3957⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1190 32),Z2083,Z3319⟩,⟨(R u65 Z443 65),Z1369,(R u125 Z2308 125),Z3641⟩,⟨Z719,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2642 u119 119) u123 123),Z3861⟩,⟨(R u82 Z1009 82),(R u98 Z1932 98),Z2904,Z4038⟩⟩,⟨⟨Z275,(R Z1229 u96 96),(R u34 Z2122 34),Z3446⟩,⟨(R Z509 u66 66),Z1403,Z2342,Z3733⟩,⟨(R Z799 u15 15),(R Z1769 u33 33),Z2679,Z3885⟩,⟨Z1052,(R Z1979 u55 55),(R u125 Z2945 125),Z4104⟩⟩,⟨⟨(R Z322 u15 15),Z1264,(R Z2196 u59 59),Z3521⟩,⟨(R Z561 u79 79),(R Z1445 u96 96),(R u63 Z2390 63),Z3787⟩,⟨Z926,(R u98 Z1826 98),(R (R Z2724 u55 55) u61 61),Z3928⟩,⟨(R u18 Z1089 18),Z2019,Z2995,Z4135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
