import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2577929 : Store4 := (node (node (node (node (node (lf 90119) (lf 11879686285) (lf 14295916693) (lf 9664413712)) (node (lf 43432789794823) (lf 1482901) (lf 14967038159) (lf 15704342558)) (node (lf 14563877001) (lf 4362567712) (lf 139104127393965) (lf 12482986042)) (node (lf 10773348927599370633250) (lf 927853687049044106) (lf 139104664527069) (lf 786522))) (node (node (lf 4765048839) (lf 1071953480082833550) (lf 122609976631495) (lf 105563317338136)) (node (lf 88520417992845) (lf 136352328122520) (lf 958565) (lf 14362632278)) (node (lf 3394471143134332141580) (lf 1679555) (lf 62129386946608) (lf 12885729344)) (node (lf 96218610196615) (lf 14832738445) (lf 3195173) (lf 15435874405))) (node (node (lf 110511187435657) (lf 97318524526737) (lf 53332287234073) (lf 10940022812)) (node (lf 14161207443) (lf 35738222026781) (lf 1071983720075411622) (lf 13087653934)) (node (lf 35736342749213) (lf 127008023109831) (lf 136905641320629) (lf 15435874371)) (node (lf 1450153) (lf 1712209) (lf 3211591) (lf 133056611369066))) (node (node (lf 7453250302387237781643) (lf 133603213615283) (lf 1810525) (lf 133051376877596)) (node (lf 118207768879251) (lf 139100906021037) (lf 130307900334251) (lf 13825065014)) (node (lf 106113677893785) (lf 15638077641) (lf 843863) (lf 126457662455886)) (node (lf 129204227498123) (lf 1728595) (lf 3252619) (lf 129204227498123)))) (node (node (node (lf 1204359) (lf 15906218125) (lf 14832803989) (lf 128652524994576)) (node (lf 96216999387271) (lf 30239925518358) (lf 53332488618016) (lf 16912449566)) (node (lf 50029859676187) (lf 12953460897) (lf 1135037413527748780) (lf 126456320278586)) (node (lf 1417385) (lf 5436448843) (lf 139104597409980) (lf 15704342618))) (node (node (lf 10134610055) (lf 62125695688749) (lf 999917878962176198) (lf 10201284632)) (node (lf 7674566190327676371080) (lf 32989308600346) (lf 2007269) (lf 15436374118)) (node (lf 121508719730843) (lf 1876169) (lf 134706483716275) (lf 12885819456)) (node (lf 783718705347707014) (lf 43985767317574) (lf 3211559) (lf 1876080))) (node (node (lf 1138699) (lf 106114751766673) (lf 119311441764505) (lf 105563585773596)) (node (lf 7748434236364146507923) (lf 68723570860061) (lf 108807751456828358694338600) (lf 11677728814)) (node (lf 53328528793625) (lf 7896134315035445444742) (lf 139104933028021) (lf 1597552)) (node (lf 1908905) (lf 53331750412305) (lf 3162451) (lf 16643981424))) (node (node (lf 112710479093899) (lf 1089973376486105250) (lf 53332555816989) (lf 11677319198)) (node (lf 117657945956486) (lf 106115557073053) (lf 1071986469458493610) (lf 827446)) (node (lf 105563922071704) (lf 8560262142083443769480) (lf 8121131097) (lf 136353267253326)) (node (lf 129205167022219) (lf 118211795902611) (lf 85771570872336) (lf 129205167022219)))) (node (node (node (lf 1335435) (lf 26391433527334) (lf 5973401683) (lf 138548129792016)) (node (lf 113811198697607) (lf 12953395353) (lf 106994141352965631956762658) (lf 12482723875)) (node (lf 50031738740763) (lf 680003) (lf 16040911055) (lf 136351925076026)) (node (lf 1876141) (lf 14027432139) (lf 1958111) (lf 16912449626))) (node (node (lf 13355901063) (lf 62126769446959) (lf 999917328870719638) (lf 126454038577176)) (node (lf 7674638256168252833928) (lf 103366643826858) (lf 128108608643271) (lf 16241279011)) (node (lf 8117288054694580748428) (lf 1026937276964864194) (lf 134156727894194) (lf 13825065027)) (node (lf 1384489) (lf 122609439694991) (lf 3350935) (lf 16912449637))) (node (node (lf 11476770955) (lf 864788446778294416) (lf 136903762026649) (lf 117658213859356)) (node (lf 99516339658901) (lf 68723839311901) (lf 136904835670185) (lf 11677859886)) (node (lf 53328528777241) (lf 5973286983) (lf 9298276040562678857908) (lf 16644595832)) (node (lf 58827831894059) (lf 62128917192721) (lf 3342691) (lf 138555109113976))) (node (node (lf 918828891648401546) (lf 1482805) (lf 68725987057741) (lf 548894)) (node (lf 84122774184073) (lf 139100905906333) (lf 68727060930667) (lf 917558)) (node (lf 352291) (lf 58829979639883) (lf 16712016089) (lf 14362124374)) (node (lf 1417261) (lf 1089987672217763986) (lf 95667175669776) (lf 1417261)))) (node (node (node (lf 873787397950750854) (lf 96218744414351) (lf 119311441748119) (lf 10939990040)) (node (lf 927837190347636870) (lf 105565197238424) (lf 8929278099347788546210) (lf 1597603)) (node (lf 102265051635858) (lf 1728707) (lf 62129722499121) (lf 113262583201856)) (node (lf 30239724216359) (lf 14832771277) (lf 3326211) (lf 917600))) (node (node (lf 84122371432583) (lf 35737416572945) (lf 53332287348761) (lf 136349643374616)) (node (lf 10403094675) (lf 102816283967642) (lf 1071984270166999238) (lf 16912769148)) (node (lf 8117414157133615890572) (lf 127007486189767) (lf 68727597867123) (lf 737347)) (node (lf 11879653543) (lf 8781587041621250719886) (lf 3260741) (lf 133056342933606))) (node (node (lf 13624270987) (lf 63225878470707) (lf 50583642456138) (lf 15369207836)) (node (lf 17044108140563) (lf 139101174472891) (lf 59380809351242) (lf 12482723894)) (node (lf 53328528744465) (lf 14564270279) (lf 991287) (lf 13825163342)) (node (lf 96218878664843) (lf 114912791199944) (lf 3244397) (lf 96218878664843))) (node (node (lf 43433863553039) (lf 12685058227) (lf 138553297895628) (lf 737310)) (node (lf 10268876937) (lf 9298023808194401632412) (lf 110016824868412175078228012) (lf 105565599039546)) (node (lf 1400995) (lf 129206509478091) (lf 68727262249052) (lf 14362214486)) (node (lf 12684992683) (lf 7852466261) (lf 9664225296) (lf 12684992683))))) (node (node (node (node (lf 155655) (lf 15906250925) (lf 14832836821) (lf 9664462864)) (node (lf 43433863667727) (lf 2007221) (lf 14967029966) (lf 917534)) (node (lf 7969714099905612644488) (lf 35738154827808) (lf 1135037413930598604) (lf 12483035194)) (node (lf 1384611) (lf 1053954476615417994) (lf 139104664527037) (lf 827482))) (node (node (lf 9597689991) (lf 1071952929991475342) (lf 122609976631447) (lf 13087473688)) (node (lf 97316510998665) (lf 1531963) (lf 1876195) (lf 737315)) (node (lf 103914654638235) (lf 1745091) (lf 1990771) (lf 15369502784)) (node (lf 127005338443943) (lf 15906480269) (lf 3227941) (lf 15436914790))) (node (node (lf 900812294115631238) (lf 106114751783081) (lf 66526963769369) (lf 95667980976156)) (node (lf 12013756563) (lf 68723839311931) (lf 1908841) (lf 113261375242286)) (node (lf 53328528793629) (lf 118211393151111) (lf 139104664576213) (lf 15436636262)) (node (lf 11879653513) (lf 53331750412365) (lf 3342663) (lf 136355146301546))) (node (node (lf 9887797121271134789642) (lf 133602810945683) (lf 53332555817045) (lf 136349911810076)) (node (lf 118207768879239) (lf 139100906021021) (lf 130307900137643) (lf 14362001462)) (node (lf 106113677893777) (lf 14027399305) (lf 843831) (lf 128656685744206)) (node (lf 102816082649227) (lf 63228026183699) (lf 3187075) (lf 102816082649227)))) (node (node (node (lf 1335431) (lf 8707709976289488486540) (lf 16443416725) (lf 9664593936)) (node (lf 113809185431687) (lf 12953493657) (lf 53332220182560) (lf 11678277678)) (node (lf 50031738724379) (lf 106115489988768) (lf 16040943847) (lf 128655343566906)) (node (lf 1482921) (lf 6241755211) (lf 139104597278908) (lf 917594))) (node (node (lf 11208351879) (lf 35737416622121) (lf 999917878962176150) (lf 10201333784)) (node (lf 7674638247921714299016) (lf 32438948806682) (lf 1892455) (lf 15704809578)) (node (lf 121508719763613) (lf 1745101) (lf 134706483585203) (lf 133053792796736)) (node (lf 1035923583082487970) (lf 43985767317518) (lf 3309867) (lf 16241279077))) (node (node (lf 5033385995) (lf 106114751733905) (lf 136903762043081) (lf 10469531676)) (node (lf 29138736029715) (lf 35738221977629) (lf 136904835915977) (lf 15369355310)) (node (lf 35736342749201) (lf 8486430125394151096454) (lf 9298276040563618513076) (lf 16241279043)) (node (lf 15637749897) (lf 62127843434513) (lf 3211609) (lf 16912449648))) (node (node (lf 95118293082253) (lf 1089970077883973778) (lf 68725718605901) (lf 442398)) (node (lf 117657878806662) (lf 139101174472877) (lf 1062978719843958954) (lf 1876022)) (node (lf 105563922071696) (lf 1663051) (lf 136905641238745) (lf 138552290541646)) (node (lf 6862972516324592599178) (lf 133604958691475) (lf 9663922192) (lf 6862972516324592599178)))) (node (node (node (lf 1597579) (lf 26391433527310) (lf 5973401671) (lf 85772107743256)) (node (lf 927820697673220230) (lf 16711688361) (lf 133606435250403) (lf 12483584058)) (node (lf 102814874558611) (lf 811075) (lf 16040911023) (lf 138550948364346)) (node (lf 1876149) (lf 14832738507) (lf 1949918) (lf 1876064))) (node (node (lf 13356032135) (lf 62125695688721) (lf 1777753) (lf 128653061865496)) (node (lf 1204243) (lf 103366643826842) (lf 128108608643239) (lf 16241680498)) (node (lf 8117414157133615939732) (lf 1630279) (lf 134156727763122) (lf 13826023502)) (node (lf 3288670247) (lf 122609439662223) (lf 3178821) (lf 16913309820))) (node (node (lf 13624254603) (lf 1466419) (lf 136903761928345) (lf 10469720092)) (node (lf 117108525703317) (lf 106115557187765) (lf 1049465172316979368) (lf 133052584837166)) (node (lf 53328528777233) (lf 5973352521) (lf 991347) (lf 16912449603)) (node (lf 90067113590792198824411146) (lf 101553901283135817486237712) (lf 3211625) (lf 90067113590792198824411146))) (node (node (lf 1171471) (lf 4094074931) (lf 68725987057693) (lf 1597470)) (node (lf 10268893333) (lf 7084401006900703232156) (lf 68726792478765) (lf 16241279030)) (node (lf 417827) (lf 58829174300683) (lf 136905574121688) (lf 15369683030)) (node (lf 4094009387) (lf 1089988771729391762) (lf 9664118800) (lf 4094009387)))) (node (node (node (lf 1105927) (lf 792729753094504590) (lf 122610110881991) (lf 95667712540696)) (node (lf 1187857) (lf 136352328220840) (lf 827491) (lf 13825064995)) (node (lf 102265051635850) (lf 1859779) (lf 62129655578704) (lf 117660629778496)) (node (lf 30239724199943) (lf 15906513101) (lf 3350935) (lf 16241279072))) (node (node (lf 110510650499207) (lf 62126769446953) (lf 66526963769429) (lf 138548666662936)) (node (lf 12013707411) (lf 1548349) (lf 1071984270166999206) (lf 11677384750)) (node (lf 1318945) (lf 127008023060679) (lf 112434528969722038816768052) (lf 1597530)) (node (lf 1384615) (lf 8781650092566125297806) (lf 3293509) (lf 136354877866086))) (node (node (lf 11476885643) (lf 63225878437907) (lf 50583642456090) (lf 126454307012636)) (node (lf 30238650343447) (lf 103916399665309) (lf 59380809351210) (lf 12885426230)) (node (lf 53330676293657) (lf 15638012103) (lf 942183) (lf 13825212494)) (node (lf 129204361732267) (lf 114912791199888) (lf 3309933) (lf 129204361732267))) (node (node (lf 25840603750411) (lf 12148170901) (lf 121510263619740) (lf 786462)) (node (lf 119307280490633) (lf 9298023808193998979228) (lf 139104127639757) (lf 13087752250)) (node (lf 1466531) (lf 113813212455051) (lf 68727262249020) (lf 133055269191766)) (node (lf 11611234445) (lf 14564368595) (lf 13087408144) (lf 11611234445))))) (node (node (node (node (lf 9518817198302440800262) (lf 12684992653) (lf 16443449557) (lf 9664503824)) (node (lf 96216999387275) (lf 16443220149) (lf 53332488683600) (lf 16241279006)) (node (lf 1269787) (lf 4362469408) (lf 1135037413930598572) (lf 12483076154)) (node (lf 1417379) (lf 1053955576127045770) (lf 139104127525053) (lf 1876058))) (node (node (lf 10134560903) (lf 1450033) (lf 118211661586583) (lf 113259898847256)) (node (lf 114910844559497) (lf 32989308665898) (lf 1908965) (lf 1335386)) (node (lf 121506840682651) (lf 1679561) (lf 7718199347) (lf 126456722931776)) (node (lf 127004935774343) (lf 8707854109071898132620) (lf 3309861) (lf 15705350250))) (node (node (lf 900812294652502150) (lf 97318524493969) (lf 103972048106303450790821912) (lf 10469425180)) (node (lf 14161240211) (lf 68723570860085) (lf 66528037642343) (lf 117659421818926)) (node (lf 18144022437905) (lf 127007486173319) (lf 139104664576181) (lf 15705071722)) (node (lf 15637815465) (lf 53331750412361) (lf 3244363) (lf 138554169589866))) (node (node (lf 86321394720907) (lf 133603213598867) (lf 53332555817037) (lf 138548935098396)) (node (lf 83573018345606) (lf 106115557138589) (lf 1071986469458690250) (lf 737334)) (node (lf 106113677861009) (lf 15638143177) (lf 712759) (lf 13825343566)) (node (lf 129205167055019) (lf 102158438002440724053245970) (lf 3219847) (lf 129205167055019)))) (node (node (node (lf 1597575) (lf 1433647) (lf 9003002018649834406036) (lf 133050571571216)) (node (lf 113811198713999) (lf 16711688373) (lf 1859683) (lf 442403)) (node (lf 32437673615379) (lf 581699) (lf 16040943823) (lf 12483166266)) (node (lf 1876137) (lf 5436448781) (lf 139104060407996) (lf 16241279066))) (node (node (lf 13355835527) (lf 62125695688745) (lf 972895731106496662) (lf 10201374744)) (node (lf 7674638256168252850316) (lf 103916399648939) (lf 7047274535) (lf 917539)) (node (lf 121508719730837) (lf 1876173) (lf 133605898215603) (lf 136352327729216)) (node (lf 1035920284480454790) (lf 43985767284750) (lf 3326251) (lf 16242221170))) (node (node (lf 5033517067) (lf 864788446912544936) (lf 119311441666201) (lf 13087506460)) (node (lf 86321931657363) (lf 68723839311925) (lf 136904835915945) (lf 126455514972206)) (node (lf 53328528793617) (lf 1646665) (lf 9150688575524852891828) (lf 16241942642)) (node (lf 1400875) (lf 62128917192781) (lf 3277145) (lf 136355683172466))) (node (node (lf 112710479126669) (lf 8929061900174174208146) (lf 68725718605853) (lf 12482723870)) (node (lf 1253401) (lf 139101174472861) (lf 1071985919098699946) (lf 15435874358)) (node (lf 105563922038928) (lf 50033081294923) (lf 16712114409) (lf 14362034262)) (node (lf 8633859947400709554314) (lf 133605092909203) (lf 9663963152) (lf 8633859947400709554314)))) (node (node (node (lf 1335443) (lf 26391433494542) (lf 122610110882003) (lf 10200793112)) (node (lf 927837190414786698) (lf 16711688345) (lf 8634112179769926238370) (lf 12885426211)) (node (lf 102814874558603) (lf 1630403) (lf 16040714415) (lf 12885450816)) (node (lf 1026919682631073954) (lf 15906480331) (lf 3162371) (lf 15435874400))) (node (node (lf 7305658333200028598407) (lf 62126769446957) (lf 53332287348821) (lf 10201464856)) (node (lf 5570453523) (lf 103366643761306) (lf 131407143526599) (lf 16644333688)) (node (lf 8117414157133615939724) (lf 98531217821732469624815622) (lf 133605831098546) (lf 14362001475)) (node (lf 7046766631) (lf 8781650092566125297862) (lf 3195205) (lf 128658296356966))) (node (node (lf 10403045515) (lf 32439284441139) (lf 977398781112287384) (lf 10469769244)) (node (lf 954862087250813074) (lf 106115557187757) (lf 1117020815994978472) (lf 136351119769646)) (node (lf 53330676293661) (lf 7047159881) (lf 991335) (lf 16913031292)) (node (lf 90068884478223274941366282) (lf 114912858316945) (lf 3309929) (lf 90068884478223274941366282))) (node (node (lf 25840603766799) (lf 7852236853) (lf 139103053717661) (lf 13825064990)) (node (lf 10805780631) (lf 9298023808194401697964) (lf 68727060930637) (lf 16643981366)) (node (lf 811043) (lf 99740291179273090748661770) (lf 2072701) (lf 126458199326806)) (node (lf 4094042157) (lf 5973385299) (lf 102264245534736) (lf 4094042157)))) (node (node (node (lf 4764803079) (lf 1071953480082866342) (lf 122610110881943) (lf 10200989720)) (node (lf 2951623176328392572936) (lf 136352328220824) (lf 860261) (lf 13825761358)) (node (lf 102264984453258) (lf 11953940565911115726914) (lf 62129655578672) (lf 12885639232)) (node (lf 56628540203047) (lf 14027432077) (lf 3326221) (lf 16643981408))) (node (node (lf 110512261111943) (lf 62126769446929) (lf 53332287332377) (lf 10469228572)) (node (lf 10403111059) (lf 35738222026805) (lf 1044962122311188646) (lf 105564793733166)) (node (lf 18144022470681) (lf 118210990497927) (lf 139104933028083) (lf 1597536)) (node (lf 11342766217) (lf 8781650092566125265038) (lf 3342661) (lf 138553901154406))) (node (node (lf 13624369291) (lf 92487031301390908245950482) (lf 50583642390554) (lf 128653330300956)) (node (lf 47830836387863) (lf 139100906021045) (lf 59380809154602) (lf 548918)) (node (lf 53330676293649) (lf 13490512009) (lf 942167) (lf 13825253454)) (node (lf 102815948431499) (lf 114912791167120) (lf 3285391) (lf 102815948431499))) (node (node (lf 43432789794827) (lf 16443154611) (lf 138553297895580) (lf 1875998)) (node (lf 10805780617) (lf 1581121) (lf 139104127639725) (lf 113262180548666)) (node (lf 1859747) (lf 129206375243915) (lf 68727262117948) (lf 136353804124246)) (node (lf 15906218155) (lf 14832804051) (lf 113259361976336) (lf 15906218155))))) (node (node (node (node (lf 1138823) (lf 15906349229) (lf 16443482325) (lf 126453501706256)) (node (lf 113809185431691) (lf 3691405351) (lf 53332488683552) (lf 16643981342)) (node (lf 32437673631771) (lf 12953559217) (lf 1067481769849749676) (lf 15369453626)) (node (lf 1482915) (lf 1679437) (lf 139104597410012) (lf 15435874394))) (node (node (lf 11208302727) (lf 35737416622125) (lf 122609976533143) (lf 117657945423896)) (node (lf 6493974569610265067656) (lf 32989308665882) (lf 1941733) (lf 1335392)) (node (lf 121506572230805) (lf 1745097) (lf 134706483716307) (lf 128655746220096)) (node (lf 127005338427527) (lf 1695823) (lf 3326245) (lf 917605))) (node (node (lf 900812294652559497) (lf 106114751783057) (lf 136903762043093) (lf 102265050841116)) (node (lf 14161436819) (lf 68723570860077) (lf 62129454243913) (lf 11677679662)) (node (lf 35736342749209) (lf 127008023044231) (lf 139104933028053) (lf 917571)) (node (lf 1384585) (lf 62128917192783) (lf 3211601) (lf 16241279088))) (node (node (lf 95117487743115) (lf 837768498751226002) (lf 68725987057755) (lf 1335326)) (node (lf 117657945956498) (lf 139101174472885) (lf 1071986469458690218) (lf 786486)) (node (lf 88521156264080) (lf 15638012041) (lf 2039929) (lf 133054732320846)) (node (lf 129204361715851) (lf 133605092925651) (lf 83572547584016) (lf 129204361715851)))) (node (node (node (lf 1204363) (lf 26941189349415) (lf 1761367) (lf 136349106503696)) (node (lf 113811198697611) (lf 16711590041) (lf 63229100089443) (lf 1335350)) (node (lf 32437673615371) (lf 614467) (lf 16040943791) (lf 133053390143546)) (node (lf 1482925) (lf 7315628109) (lf 1139544861982818492) (lf 16643981402))) (node (node (lf 11208417415) (lf 35737416622097) (lf 999917878962077846) (lf 15369175064)) (node (lf 7674638256168252850312) (lf 102816351084699) (lf 131407277777123) (lf 1335408)) (node (lf 6936696433977169445004) (lf 1876181) (lf 134156727894226) (lf 138551351017536)) (node (lf 1035923583015338118) (lf 43435675926542) (lf 3162419) (lf 16644874360))) (node (node (lf 10403029131) (lf 797232803100295312) (lf 136903762043033) (lf 113260167282716)) (node (lf 117108257235091) (lf 68723839311917) (lf 128108608430249) (lf 128654538260526)) (node (lf 53330676293663) (lf 5436416071) (lf 9298262528114529304756) (lf 16643981379)) (node (lf 58827831877675) (lf 62128917192777) (lf 3318163) (lf 138554706460786))) (node (node (lf 112711552966797) (lf 1089973376418857106) (lf 68725987057749) (lf 12885426206)) (node (lf 88520954929301) (lf 139100905971869) (lf 1941613) (lf 15704342582)) (node (lf 319523) (lf 58829174317131) (lf 16712114393) (lf 14362083414)) (node (lf 8633913990596238000266) (lf 963886882651390098) (lf 10939924496) (lf 8633913990596238000266)))) (node (node (node (lf 1597587) (lf 25841342136334) (lf 119311441748167) (lf 10200834072)) (node (lf 927837190414786694) (lf 16711491737) (lf 8929260084949279064226) (lf 12886237248)) (node (lf 85772310036618) (lf 1663171) (lf 1076488969238724782) (lf 13087801408)) (node (lf 1368103) (lf 13758980237) (lf 3187075) (lf 15704342624))) (node (node (lf 13745036271623) (lf 62125695672337) (lf 53332287348809) (lf 133051108442136)) (node (lf 3025491222364862709779) (lf 846779546229620890) (lf 127008828350631) (lf 16912449571)) (node (lf 8117414155484147122316) (lf 118211393167559) (lf 2007157) (lf 14362894422)) (node (lf 7046832169) (lf 8191291231262545068174) (lf 3227973) (lf 15435956326))) (node (node (lf 11476787339) (lf 32439284424723) (lf 1117012018828214424) (lf 10469810204)) (node (lf 954862087519248530) (lf 106115557187741) (lf 59930564976683) (lf 138550143057966)) (node (lf 35736342700049) (lf 14027399367) (lf 991319) (lf 117661569302606)) (node (lf 102816082665643) (lf 114912858284177) (lf 3342697) (lf 102816082665643))) (node (node (lf 43432789811215) (lf 1482931) (lf 139103053652125) (lf 14362001438)) (node (lf 10268893321) (lf 9298023808194401697948) (lf 110016382146554406048989228) (lf 16912449590)) (node (lf 1368227) (lf 99740291233316286277107722) (lf 68726792364093) (lf 128657222615126)) (node (lf 11879686315) (lf 6241853525) (lf 105562780467216) (lf 11879686315)))) (node (node (node (lf 4764852231) (lf 1071953480082866318) (lf 119311441649815) (lf 102264782405656)) (node (lf 2951695242168969052168) (lf 136351522816152) (lf 893029) (lf 14362001443)) (node (lf 1286173) (lf 1646787) (lf 62129655382064) (lf 12885688384)) (node (lf 88859811120682653817520134) (lf 15906611405) (lf 3178789) (lf 16912449632))) (node (node (lf 92919001391241) (lf 106114751783085) (lf 66526963769417) (lf 10469269532)) (node (lf 12013723795) (lf 35738222026797) (lf 1071984270166769830) (lf 11677491246)) (node (lf 18144022470673) (lf 127007083520135) (lf 136905641320661) (lf 1876163)) (node (lf 15637749927) (lf 8781650092016033906830) (lf 3162439) (lf 15704391786))) (node (node (lf 13624500363) (lf 102816485367955) (lf 50033282596890) (lf 10469900316)) (node (lf 47832447049751) (lf 103916399599773) (lf 58830449360938) (lf 1597494)) (node (lf 88521223381137) (lf 14564335817) (lf 942135) (lf 15369617486)) (node (lf 129205167038635) (lf 114912656949392) (lf 3309941) (lf 129205167038635))) (node (node (lf 25840603750407) (lf 1548469) (lf 138553297830044) (lf 15435874334)) (node (lf 14563942553) (lf 4362567728) (lf 130307900154029) (lf 117660227125306)) (node (lf 368681) (lf 129206509461643) (lf 68726725247036) (lf 138552827412566)) (node (lf 12685025453) (lf 16443416787) (lf 117657408552976) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f4e30182330d91 0x1af23eac49f09f1 0x17da3ebc233047a 0x17c63eb85f10462) (w 0xc123ebc35f0661 0x13143ce47d9845e 0x110c31a44c58f2a 0xaca3edc7c90f32)) (q (w 0x44438147dd820a 0x1f8624984b88fbf 0x122a3f1c44d0661 0xf4430347e5829e) (w 0xf442f547e78f6e 0x6fc26a47e98d06 0x1fb601483bc8fd7 0xef43f7c3910fad))) (q (q (w 0xf541eb83308fe3 0x1fd61d283308fe7 0x13e42db85e10bb1 0x79411144f9863a) (w 0x1fe611883048fef 0x1fee3c584690cbd 0x1ff633481e50cd9 0x1ffe1e881590915)) (q (w 0x1b12400c0e3085d 0x1bd2401c6d50aae 0x1b8a402c5570aca 0x20143bec77d0ab2) (w 0x1fc63f883be900f 0x20262aa85590dd9 0x202437a85630f75 0x202e0e882128f77)))) (q (q (q (w 0x20360a7814b0c05 0x203e0bd82650031 0x9742cf85e30b5d 0xb0c17f425d8302) (w 0x204614185508b5f 0x204e1ab835f085d 0x99a3eec2bb0fb9 0x7f42c4481584ee)) (q (w 0xb0c180481783f2 0x206e29e85329033 0x207639782d70e25 0x1be240fc28b0329) (w 0x207640e82ed05c6 0x208639b86a10031 0x1a9639d86a50031 0x1cee3808113022a))) (q (q (w 0x208e35c87550031 0x1a5e38b86970031 0x1a9e353873d0031 0x1a4e37d86930031) (w 0x169c18e859b0b79 0x20961a083b48df7 0xbac2c682030615 0x207e148881e904f)) (q (w 0x164a3f1c4490fc5 0x3c08c48298a2a 0x94c15341198236 0x129c25485868237) (w 0x1da42ac86e09057 0x20be05e80ea905b 0x20c638d85650db5 0x20ce33585650ced))))) (q (q (q (q (w 0x1a3e36f868f0031 0xbac41ac23f0615 0x20e62b286f6906f 0x20ee3b785570f39) (w 0x20f63d986b9103d 0x65241fc2d505b2 0xc72350c7730d42 0x5ec15848418b66)) (q (w 0x12a42c4484382f2 0x210c40f8845894e 0x1ecc35c8194903f 0xa2c148881f0d73) (w 0x19dc2ab86868f67 0x211e2ac86869087 0x166c2d348498cd6 0x154111459b8302))) (q (q (w 0x128c25485308b4f 0xacc02d82b09097 0x213e02b82b8909b 0x214618a83190861) (w 0x1cb2429c1e509d1 0x1e7242ac6db0ab2 0x216637388578ab2 0x139a42dc53d0a61)) (q (w 0x124c29a485d8926 0x218629e857290bf 0x218e16182c10cc9 0x219633082c10e1d) (w 0x219e18a831b0981 0x16440f185a70569 0x1a2c36080188b4f 0x102409380d690d3)))) (q (q (q (w 0x1a7400c41278172 0x9ec06b469d8e66 0x128c254852e84f7 0x21b60f1821e90d7) (w 0xfa4215486f811e 0x11b43c048718892 0x13a2439c6550f3e 0x142243ac1f9040e)) (q (w 0xf7a43bc4a70736 0xef21efc3270656 0xb441804879868a 0xb240e882a890f7) (w 0xa840c5829c90fb 0x6240c7829e853b 0x21fe12c82a68543 0x22060288057014d))) (q (q (w 0x6aa441c4f109b5 0x13c42bc48858376 0x22260e48368910f 0x222e1e882330a3d) (w 0x223613b827f0565 0x7b2447c1d1042d 0x224615982b903f2 0x142cf85e30b29)) (q (w 0xaec15948938302 0x165c2ca8004912b 0x165e278857e8b2b 0x7ba44bc0310779) (w 0xaec180489983ee 0x227611283049137 0x1b520d5c1770355 0x85a44fc71103a2)))))) (q (q (q (q (q (w 0x13bc2bf48a1833a 0x5f425184969147 0x22962398578892f 0x229e02d805d09d9) (w 0x13b2454c4ef0af5 0x1482455c05700b2 0xb0418048ad8466 0x22c60ce8214915f)) (q (w 0x22ce0fc81ff043d 0x162a45ac1b9043d 0x13bc2c648b785ce 0x22ee203858c9173) (w 0x16ce2d985e30b91 0x172615c81791121 0x182a448c2d90b15 0x8c445ec6d1045e))) (q (q (w 0x17c445e48bf841a 0x145428881ae917b 0x230e278851e9183 0x23162888341077d) (w 0x10c2412c5111049 0xcc2463c02f0066 0x63c12848c98806 0x232e1a1843084a3)) (q (w 0x153a466c3fd0661 0xa62467c5730506 0x72426948d184ee 0x123426c48d38ae6) (w 0x235e278851a91ab 0x186631186190031 0x1252311c27f0615 0x224a46cc5130a1e)))) (q (q (q (w 0x62449c25504ae 0x70414f41838306 0xb5415a48db8616 0x1bee37d818091bb) (w 0x161a46fc5370af9 0x128c24a48e18a7a 0x238e1ac8348892b 0x11f623e832b08fd)) (q (w 0xefa23fc3d10915 0x1f8c40048e580ba 0x23a6203852e91cf 0x1346268844b0ae5) (w 0x2172475c1c90ae5 0x1184243485d8a16 0xd841ab84be91db 0x23c6249852e91df))) (q (q (w 0x161c13f82070329 0xf1c1d548f391d6 0x23de27884d891eb 0x117247cc11108b9) (w 0x137a47dc3710212 0xf2424548fd86e2 0x2b4011804491ff 0xd0421849018162)) (q (w 0x119c22e49038902 0x145445a8222920b 0x241e1e3851a916b 0x14ca484c4670af1) (w 0xf241d5490b84ee 0x1aea487c077121b 0x122a488c6cd0ac6 0x111c46949138292))))) (q (q (q (q (w 0x11a424349158a7e 0x14fc4788914922f 0x24660328060922b 0x121a48dc3c50915) (w 0x1594362491d88ce 0x1b5248ac6cb122a 0x245635d89150ab2 0x164a2dec5bd0639)) (q (w 0x13bc484491f8a1a 0xc02490c6d70a6e 0x2496161892382b6 0x1212493c3c10911) (w 0x7a4407492988ce 0x99c00781ea9257 0xb2408582a6925b 0x24c61e0851a925f))) (q (q (w 0x24ce21480310855 0x10a249ac15b090d 0x15e249bc9330696 0xf1c28f49398a6e) (w 0x24f621984849277 0x24b249fc433090d 0x12e425d80331256 0x9f40ca8551099a)) (q (w 0x142c297853509da 0x13ec27f89110926 0x1a2c48a8331072a 0x116a496c6c10d96) (w 0xdac22c49418222 0x25161e384849287 0x11640fe836b09d9 0x251e1f7832b0a12)))) (q (q (q (w 0x24444a4c50b0b25 0x25360dd84ba9297 0x130c483494f899a 0x120425c86c312a3) (w 0x23cc2c549538842 0x14f419883fb07fa 0x159435d48f389f6 0x16de2db831c92ab)) (q (w 0x1b0449688f31241 0x251a490c68b0d96 0x248429880c712a6 0x142c24983e109de) (w 0x119c4a586d11222 0x1b0449688f30dae 0x1b1c364868b0d96 0x12ec019834891e7))) (q (q (w 0x1fac26049218972 0x108440147eb8972 0x23cc3f5892d1296 0x1b2c48884930a16) (w 0x23ce23384589007 0x24f2496c10508b5 0x119c2444947878e 0x254e08882aa9297)) (q (w 0xc724abc10508b9 0x9f42a845bb8b76 0x121a4acc52f0a6a 0x1dc1d5495b8292) (w 0x257e03b83ac92bb 0x23e22d9c5b30639 0x42c22e496186d6 0x1036069840c92c7))))))) (q (q (q (q (q (q (w 0x139c272805f0701 0x13d4235857892cb 0x13d6230848888d7 0x259e15681f903d5) (w 0x6a24b4c3410851 0x12e425d8033129e 0x14bc2c689590ada 0x217429a805f12ce)) (q (w 0x245419883930d16 0x124c27286cb0d82 0x1a2e488850b1006 0x9ea24bc31b092d) (w 0x5f424a427b8176 0x9b60bd826c892b 0x6ba0d4c1770351 0xc641f741af82ee))) (q (q (w 0x1536254854c87df 0x12622a7c4a90a9d 0xc541a4449982fa 0x9ae0bd826a8693) (w 0x7aa1f8c31907e1 0x5e40f741eb82f2 0x7b60bc81ec83df 0xfca1c0c3170701)) (q (w 0x5dc0d643f38632 0x9be0bd826e835b 0x152a1a5c3150695 0x5ec134454b8952) (w 0x99e0bd826684d3 0x1542408c4a91021 0xc5c1c145518952 0x141e25385068707)))) (q (q (q (w 0x1fba1c2c3170709 0x129426947ef862e 0x135625284d489a7 0x140a284c4a70a11) (w 0x129c2824503894e 0x20560bd88148a0b 0x22f2412c4811049 0x5dc46048bd85fa)) (q (w 0x22160bb88849183 0x236244cc1791131 0xc5447148d982fa 0x24560bd896691c7) (w 0xcd20eac17103a9 0xc3c1bb4335861a 0xdd6187837486ef 0x14ea264c49d0991))) (q (q (w 0x127c27b453b8942 0xf9618883e489ef 0x67a0e9c17103a5 0x5d4248419f82de) (w 0x1246070887082eb 0x232a437c51510dd 0x20fc3d948718902 0x9760b9825c8f67)) (q (w 0x602002c5990009 0x16840c045998b3e 0x16862d181808b3f 0xc720c0c5a50301) (w 0x16e418e45a38b6a 0x16962f185be863b 0x168a2cfc5e50b3d 0x17842d045a38bca))))) (q (q (q (q (w 0x16d62f085b68b43 0x16ea18ec5dd0639 0x16c42ce45b78b9e 0x16b62d885ac8b3b) (w 0x62002c5b10009 0x61c00c417782ee 0x5f60be8018830f 0x620bcc1790031)) (q (w 0x61400c417b82f6 0x16c63338018830b 0x622dcc6a90031 0x1abc00c45bb8d66) (w 0x173e32080188b7f 0x622eec6b50031 0x17bc00c45e18d56 0x2e00581948033))) (q (q (w 0x652008c0110329 0x1a640ca4015802a 0x126c1898174832b 0xc4e18d849482eb) (w 0x236224ac4a30931 0xc6c0be44998946 0x65639f819482fb 0x16e22d8c6730b61)) (q (w 0x1d342dd45b98e86 0x16fe3a485be8b77 0x17722e7c64d0b9d 0x1d142f045dd8ea2) (w 0x662fd80188bc3 0x23fa2f1c2d9103d 0xd1c1f745e5829a 0x14c22f7c0c702f6)))) (q (q (q (w 0x2c0bd45fb818e 0x17ec1f746418022 0xdc422c45fb8a5e 0x199e02d81ec8c9b) (w 0x1a6600780c50b91 0x1aa62be87dd08b5 0xa9a355c2c30605 0xdc422f46af8222)) (q (w 0x1ad61fe88e88d67 0x1cfe29883ff0a69 0xe0a3a4c37111ed 0xef41da87dd80b2) (w 0x232e2888592903f 0x81c28348d98d86 0xb3c2cd48e98b16 0x259e174830a859f))) (q (q (w 0x1b124b5c46d11f5 0xf2c4ae495592aa 0x25be2a8853292db 0x7b24b8c1c909a9) (w 0x2c434497380ae 0x14ca434c011002a 0x25de129897587c2 0x163246ac4ef11a9)) (q (w 0x156435d49799136 0x51c44d46d58daa 0x25f616c858c92f7 0x146a4bfc10b08b5) (w 0xb8c2c5498189de 0x13b40fe85089307 0x261e0158176930b 0x15ea4c4c5b70ba9)))))) (q (q (q (q (q (w 0xdc41d4498b89e2 0x23a64748586931b 0xf84215498f8a8e 0x424236845a9323) (w 0x265601684309327 0x121a365c6cb10d1 0x16cc1f2486982aa 0x16ce4a184e487cb)) (q (w 0x1b424a1c3e10c99 0x7c19a4997928a 0x11d423b8330803f 0x266e1f084589333) (w 0x124c28583e10b65 0xf9c20645b38d16 0x251c368440d8a86 0xccc1f08428928f))) (q (q (w 0x10a406083f0933b 0x176427b499f885e 0x17661f0845a89ef 0x25924d0c33b0971) (w 0x7c1d449a3864a 0xd1c400401f8756 0x1f8628587e09003 0x142c4d2c49309c9)) (q (w 0x150c1f3852e934f 0x26ae1cb80a89353 0x175a4d6c0010669 0xcec21445d78b36) (w 0x26c60a78300935f 0x12ea489c3c71225 0x122a4d9c4c106b6 0xb6415a49b5878e)))) (q (q (q (w 0x26941c98964936f 0x14a42c449658926 0x26ee1a3842e9373 0x26f62a282610a61) (w 0xad24dfc05d0571 0x270e0f489c1822a 0x27161c0800f07dd 0x142234cc0c70d31)) (q (w 0x271e27684e503be 0x272616a81df0569 0x272e193833b133d 0xeaa4e6c37112d9) (w 0x22f418249cf86e2 0x274619388ce917b 0x6a24e9c3c70911 0x275625d84b90066))) (q (q (w 0xcc23f7c3fb0fdd 0x12e24ebc44b088e 0x132c4d049d98996 0x12e41ac89209343) (w 0x114c228833093b7 0x100c1cc87d688a3 0x1f5e27d833088a7 0xbc4eec1bb0351)) (q (w 0x277e19d842f097a 0x278627e82e10b19 0x278e2a482dd0b15 0x279615a80c304d5) (w 0x142c24b49e78562 0xc9c1b088ce93d3 0x27b61e3894a93d7 0x27be369855f0d75))))) (q (q (q (q (w 0x27c627e82f10b19 0x235a4bcc4fb12f1 0x27d636889f3878e 0x27de17782f10d95) (w 0x16324fcc3c71301 0x119c4a349fb8a02 0x16ce40185b2928f 0xd644ed84170d15)) (q (w 0x1b043f084930a16 0x119c26585b2882f 0x1b544f789110dae 0x1a2e4a789d48b67) (w 0x158c36684930a16 0x27bc36a85b30d76 0x24422d9c6c90d8e 0x105e1d38571082e))) (q (q (w 0x132c401896511c1 0x15cc48886c10a16 0x16cc29e83a7082e 0x1b5a20bc6d513de) (w 0x190a2d9c6c9128e 0x1184234858b13ee 0xbb449186bc8d83 0x11a42c586430576)) (q (w 0x113c30d899708c2 0x27bc36a853d0866 0x16ce36485b312aa 0x186e26189f50d9d) (w 0x1b44366c467110d 0x1b5c30d85730a6e 0x1af230dc6d50d9e 0x1b2c32182eb02aa)))) (q (q (q (w 0x1622321c27f13ee 0xf1c24486431302 0x14f42b984c311d6 0x186c36886d513de) (w 0x186c29e88eb0d82 0x1b2436a89ef0b66 0xe641984417882e 0x105e20b86c68b67)) (q (w 0x186e2a082610a65 0xac2321c06b014d 0xb8c23d46c183fe 0x1b2629e88e10b12) (w 0x1b2e249850b1341 0x1b3e28883410971 0x10ba368c1fd03d5 0x162236ac3430fda))) (q (q (w 0x105c46c46d789fa 0x200e4c783308fdb 0x15f2067c0cf0191 0xc9c23d48878a72) (w 0x8d411d859a91b3 0x251e16c82b08b37 0xcc24c0c36b0775 0xac0d4498f87d6)) (q (w 0x16dc2ef853a932f 0x177e1c988c88a77 0x9d613a83f90a75 0x14ba464c35b0769) (w 0x27be1f389db8a7e 0x9d62bf82750af1 0xef23f6c7ed1221 0x1f761a088250fba)))))))) (q (q (q (q (q (q (q (w 0x14ca488c2650571 0xe4c46649f584c6 0x1b0c2408954919b 0x15ca20bc7ed082e) (w 0x3044b447ed8996 0x25561a08481085e 0x1faa4fbc4811195 0x27624fec4b906ca)) (q (w 0x164a4ecc5110672 0xfb413349ff8902 0xcdc1f684289403 0x281640782b29407) (w 0x1622503c02f01c9 0x124c3f54a098406 0xbc06081769417 0x1bdc1718644941b))) (q (q (w 0x84a507c46708d2 0x11a42444a11839a 0x2856221891c9427 0xe0a50bc49309d9) (w 0x1fc250cc3bf07aa 0x21c41a1842f07f6 0x286e21c848a90e3 0xc0a50ec43b0df5)) (q (w 0xb341804a1f8462 0x288e046821e9443 0x602512c2bd0601 0x1a3a513c2270456) (w 0x2c37580150022 0x10141fd852e9453 0x28ae0448220880b 0x1012516c22f0d55)))) (q (q (q (w 0x23c1df4a2f8926 0x28ce1fd83ee9463 0x22d645a81ad0445 0x226611088990445) (w 0x12ea51ac2ef0b15 0xe441c14a378346 0x28ee13082b09473 0x13b427383950701)) (q (w 0x28a63758a28947b 0xaca4b3c24912cd 0xb945144a3f84ca 0x2e409c4a4185d2) (w 0xd9c48040b9826a 0x1632521c0b10396 0x1a3a522c1ff0406 0x2612523c08b010e))) (q (q (w 0x14c24c2c9a50926 0x872524c2610a82 0x30c1584a4b8346 0x42c43e4a4d856a) (w 0x29461b8845c949f 0x294e14582911451 0x18f252ac1530c79 0x74426d4a578592)) (q (w 0xd0c04583b694b3 0xd0c04583bc94b7 0x29760cb82148687 0x10ba26fc48d09bd) (w 0x148252fc429141a 0x9e417d44c5898a 0x9f41334a6183fe 0xef2531c5350a5e))))) (q (q (q (q (w 0x1fbc2174a399472 0x13cc2bd47ef877a 0x10ac1ac834a94cb 0x8f43554a678862) (w 0x5e40bb822294d3 0x13040df81a894d7 0x8c43c54a6d8972 0x29c6118879894df)) (q (w 0x29b243cc51110f1 0xe7c2844a738676 0x13b436884e494eb 0x29de1b284be8da3) (w 0x130253cc3d10bfd 0xcec1984a7b8682 0x29fe1a08a6c94fb 0x11ea540c2330421))) (q (q (w 0x162c2c48a83873e 0x2a1e4318300950b 0x1e8a544c2330be9 0x2a2e25184a50d9e) (w 0xd0446287ef1205 0x240e1a084be8fdf 0x2a361b2835b085d 0x1422547c1d10549)) (q (w 0xb42604a91840e 0xf044c04a938056 0x2a560ce87949303 0xa9254bc2530549) (w 0xc0a54cc255058a 0x123c26d4a9b845e 0x13ac1568266891f 0x161c2c4839304f2)))) (q (q (q (w 0x275c2fd4a9d89f6 0x14bc0638a9d0632 0x2a7e202853d0a62 0x64c25386c904cd) (w 0x31c54e8405153e 0x2a7629e85310a5e 0x190427e82e10b11 0x15cc40a8277094a)) (q (w 0xc640638a9d11d6 0x2a7629e85310a5e 0x2a7e273839509d9 0x17aa550c4150bf5) (w 0x17f2551c0790106 0x2a96551867500ea 0x14841e883c70bf9 0x2aa648e871c954f))) (q (q (w 0x17da54aca950dcd 0x2aae38f866f029a 0x2ab631481490cf1 0x119c31d81490d11) (w 0xf1c242848b155a 0x1b8437886e7155b 0x1e5455687b6955f 0x247c55785630ec2)) (q (w 0x2a742fd844f082a 0x2ab620284330a5e 0x2abe33a81070c9d 0x10142978aa11291) (w 0x15943b64aa1955a 0x2ac64828aad8dca 0x2ac4559c8390efd 0x1b9c2b2876e9563)))))) (q (q (q (q (q (w 0x1de2558cab1156b 0x2ac255bc6f10aca 0xdac54e82b5020a 0x27bc273820709da) (w 0x19040ef8a9f0662 0x31c40a88eb04ee 0x15cc25283190a62 0x2aaa558c52f1542)) (q (w 0x2ae609d80b1101a 0x1ca438f85f1154d 0x19fa553cab9117a 0x2a9c55cc66b0ac6) (w 0x2af602e83809577 0x17ec2c982b50902 0x139c1038ab1064e 0x20540ef8a9f09da))) (q (q (w 0x129447582770c82 0xc640638aa10ae6 0x2a9a558c5310a5e 0x39402a82950156) (w 0x158c37b4aa7830a 0x1f9c28d4abf8f7a 0x2b062b187950f6e 0x1b8437889070dcd)) (q (w 0x2a9c01480ab1582 0x13bc10382b51572 0x2ac55d4aa7902a 0x82c1c082d500b2) (w 0x143c2618aa709d6 0xd841b383250a1a 0x77c28588d3151a 0x23ac13b8641102a)))) (q (q (q (w 0x14c42978319018e 0x16445508573094a 0x2af415a4aa79562 0x77c10181ff09d6) (w 0x13ac02983809577 0x143455d8aa70412 0x2ac428588d3064a 0x9dc320881503be)) (q (w 0x14bc18c80c711d6 0x2a842b984a50a62 0x142c46983270bf6 0x2a842b984a51562) (w 0x139c54882b49543 0x20c3374a91953e 0x91c3954aa78e32 0x2c2dd4abb8c1a))) (q (q (w 0x2a55ec7ad0022 0x1902560c243047e 0x52561c243047e 0x2c3494ac58cfa) (w 0x1a92563c7070022 0x872564c0110016 0x44005817902ee 0x19f40084acb832a)) (q (w 0x19f40054acd8b62 0x23d2562cac5159a 0x11a43724acd86e2 0x87402a8986959f) (w 0x545634987843e 0x2b465268986958f 0xad2565c0151595 0x2b4e0eb8ad195a2))))) (q (q (q (q (w 0x2b56339867d1596 0x1a5a56bc3cb1185 0x1c8c0058011002a 0x14c439f881095b3) (w 0x2b761e4848895b7 0x2b7e15c81f90565 0x2b860dd82770535 0x1302571c3711209)) (q (w 0x9fc1584ae58926 0x7040dd821c95cf 0x2bae17089e695d3 0x1532576c3fd07dd) (w 0xe7c283454d9176 0x141a45dc58b0b12 0x13f42734aef83fa 0x2bce28781db15e3))) (q (q (w 0x2bd60eb88b30569 0x152a573c27715cd 0xf443b2454b8a9a 0x11a4332454d8792) (w 0x12642984af788ce 0x198c221861295f3 0x1e3c221862895f7 0x2bfe289859295fb)) (q (w 0x191a580c3dd0fe9 0x299a581c70308d2 0x9043204a6787da 0x1e02582c7a50c12) (w 0xa62583c75b11fa 0xa4c0054b0991d6 0x28f2586c28d1617 0x119c22d4b0f8a1e)))) (q (q (q (w 0x2c4e28584be9623 0x1e4258ac1dd0569 0x2bde57b865308e6 0x65258bc53d0b11) (w 0xf444a54b198486 0x2c3e0f28b0e9637 0x25d23fbc50f0fed 0x2bdc43949758a6e)) (q (w 0x28fc062853290e7 0x2c76278868095ef 0x39258fc2831175 0x882590c42b1266) (w 0x6845154b23834e 0xe6c1b083d8964b 0xa40178220964f 0x63c56a4b298b22))) (q (q (w 0x81c101850f0312 0xf6c19283dc95ab 0x7f4101821c87b7 0x159433543dd8b22) (w 0x88402b81ee9657 0x6ec0c48ae9165b 0x1040814b2f8382 0x152416e85889663)) (q (w 0x16c57b81169667 0x28ca59ac2b10566 0xd9426a4b3793ae 0x19e22b8c5710392) (w 0xd643f04b3988ce 0x3c3684b3b86ca 0x24ac56281a304ce 0x19cc29785350a82))))))) (q (q (q (q (q (q (w 0x2b1259ec4930a16 0x142c2a08b3f929e 0xcac2fd4b418926 0x2a744c24b438926) (w 0x31c2d8837f1686 0x124c2858b410a62 0x263a5a0c3450682 0x7844d285b106f2)) (q (w 0x19f43398b4103fa 0x263e19c83450a16 0xdfc19883eb0b61 0x19cc4c784ed153e) (w 0xd14249850b0cfa 0x133425d43eb8672 0x13fc59e8ac5131f 0xcc454f8379134e))) (q (q (w 0xfac297853f0a82 0x124c285867d0ce6 0x261219cc339068a 0xaec09b43eb8a16) (w 0x13544ea49858c7a 0xd0419c8842934b 0x68c0e484ba8673 0x124c2858ac503d6)) (q (w 0xcac4ac4b3d80be 0x7e44b283810b1a 0x19cc0638263167a 0xce4249850b0cfa) (w 0x248259ec05f09c6 0xcfc1a3892192e2 0xce402f8b3d0b62 0x2cf628584930ce6)))) (q (q (q (w 0x256252bc13714ad 0xe0419585ef0b1a 0x19cc59e82ad12ca 0xce4249850b0cfa) (w 0xfba2f7c05f09c6 0x16c259ec3490012 0x2cf25a0c34707da 0x14d439f8b411346)) (q (w 0x19cc271805f0bde 0x138e19c84930a16 0x14c0558aa3075d 0x19a41c0836b1156) (w 0x13f456281b90346 0x14bc29a895904fa 0xcec1ae89b3138a 0xccc33e832706ae))) (q (q (w 0x2a7c27383390cea 0x17be249850b09c6 0x15e42bd846d1309 0x14bc34485370816) (w 0x1741a483e71352 0x19e41c0800700a6 0x13bc2f783310d6a 0x19cc27184e7153e)) (q (w 0xce4249850b0cfa 0xcac4d483ea89c7 0x62c4d245ef8926 0x15441338530930b) (w 0x17bc19884fb130a 0x3c0f381e90692 0xce433e8673000e 0x142c27184ed134e))))) (q (q (q (q (w 0x1f5c4ac43498926 0x19f43398b410bde 0x248427189a70926 0x124c28586730692) (w 0xf2c34143498672 0x2ac2f58aa3075a 0x15140dd8ac48bdf 0x142c27689a703fa)) (q (w 0x26cc2fd88110926 0x138c1a483270676 0x2cfa1a4c4930a16 0x27144d384ed03fa) (w 0xce4249850b064a 0x2cf41a485410a7e 0xd2429f83391682 0x68c49581ea89c7))) (q (q (w 0x2b1426684bb0066 0xd24249850b0ce6 0x76c2b689d49023 0xcc454f88110312) (w 0x14fc285867d0ce6 0x124c29a83490a82 0x15ec2308a569023 0x13bc10482070af2)) (q (w 0x6244ea81db09ce 0x19b459f84930a16 0x16c440780c30176 0x14d440884cb067e) (w 0x19cc29b854109c6 0x1a241a484930a16 0xcfe1a484931542 0x2b12271c4931539)))) (q (q (q (w 0x132c4a7868b15aa 0x24ac2738a9f0662 0x19cc29f854104ce 0x1c249850b0cfa) (w 0xd24271833f001e 0xd24249850b1562 0x6e40de85ee9023 0x14456288770cd2)) (q (w 0x6f633a81fd03ce 0x2a7c198833b1389 0x142c33e867309da 0x204439f85350672) (w 0xccc0de45ef8926 0x17c4d388ab0672 0x78456284cd0976 0x1504271833f0bde))) (q (q (w 0x124c1a488110a62 0x79c53641bd8a16 0x6f4249850b000e 0x16c40d381ea8673) (w 0x14bc29880c704c2 0x124c260818f0506 0xcfe2858339037a 0xcfc1ff856d0aa1)) (q (w 0x99a1a4c1bd0fc2 0xd2429843ff818e 0x2b142ba81df07fe 0x142c26081bf067e) (w 0xd260de87e10926 0x17be133800914d9 0x210a408c4610b19 0xd24344853d07da)))))) (q (q (q (q (q (w 0x76c2f785350a62 0x6fc19f8ac503be 0x1f84249850b0982 0x2a042f54843837a) (w 0xd9c2d88a930156 0x1a0c26a884306c2 0x14d41a486890a7a 0x77c33485ef0a62)) (q (w 0x2b140fb81fb03b6 0x65c0e68339067e 0x124c28584c1037e 0x14c219cc1bd0fc2) (w 0x13f4562854504ee 0x6f43f084c1037e 0x142c249833909ce 0x63c56a8266867f))) (q (q (w 0x17ac119851c8693 0x19a45368a930156 0xd9c2a885310692 0x130c26a832706c2) (w 0x6f43f084c1037e 0x80c0c7868309de 0xcfc54f85090412 0x142c249833909ce)) (q (w 0xcc429f8ab0867f 0x2a7c0de87e10996 0x19f4249850b0672 0x282a19fc33f0ce6) (w 0xd2628583270a7e 0xd244ac84cb0661 0x98c2978ac509fa 0x6fc33e8673018e)))) (q (q (q (w 0x139c0de87e10982 0x124c2858339153e 0x13f42a84263867e 0x1514284433f958a) (w 0xcc4265833f031e 0x2a7c13185310e7e 0x13040df833909ce 0x142c24981bd0fc2)) (q (w 0x4720dec67d0ce6 0x16441dc426380ba 0x63c17c4339876e 0x15f437b42f785ee) (w 0xcfe1b084d485f3 0x9f429580c704d9 0xd26287859284db 0x1f121dbc46912fd))) (q (q (w 0xd6c49b43b986e2 0x15c10e45ef8852 0xe8c03848438442 0xa4c1468ac490ef) (w 0x25fe0de86849243 0x68c56549858cfe 0x19ea4d1c4a30626 0x203640685eb02ba)) (q (w 0x22e623088b90a3d 0x1b8248bc143122d 0x28a24d2c6f1078e 0x21f24e2c2490496) (w 0x41c1534a57820e 0x20c3704a818592 0xc9419584549547 0x125618d84949563))))) (q (q (q (q (w 0x283224cc31b0931 0x143c4294a0d8632 0x231624088c490a7 0x177a406c80d1555) (w 0xc6446645df862e 0x25a62408968919b 0x296a1a1c4810685 0x543204a5b8902)) (q (w 0x292e2898a4a8c83 0x103253dc51114f5 0x120436a440d8892 0x2aae18c8b368dab) (w 0x2562473c00d11cd 0xc441f2495990d6 0xf9624087dc8623 0x22d2250c4a10a75))) (q (q (w 0x12043f7453b8a2a 0x1fbe2888a7e8fbb 0x2c12438c00d10e1 0x1c04b48b58e8a) (w 0x240744095812a 0x17c1c0409781ce 0x1902073c4e509ce 0x11d420640e9832a)) (q (w 0x19062408a02881b 0xf92501c26515ed 0x14443ee43e58a22 0x259628589648fbb) (w 0x21c2505c50b1415 0x50c33248718902 0x1c1c5634a7f8f3e 0x1cfc2a88530958f)))) (q (q (q (w 0x2656014899495ab 0x2bde3b583c90c21 0x39a582c3910701 0x2cf61968b37894e) (w 0x31429a4b3f8946 0x2d0e02d89869683 0x2d1625d89b309a9 0x17ea5a3c2050615)) (q (w 0x11b42cb4b498d6a 0x139402f81ea9697 0x175c26441eb89ce 0x180c1e5875a8baf) (w 0x24404785b0969b 0x14540488896969f 0x139c54f8508912f 0x29ae00a8a6a96a3))) (q (q (w 0x90c0ca8ac10022 0x542ee4ac1847e 0x17763d7800b0022 0x45a5a9c37109b9) (w 0xd9c0224b55817a 0xb541698aca96af 0x2f605e82b296b3 0xac2333c6670565)) (q (w 0x2408b4b5b83fa 0x4400a817c96bb 0x5da5afc4a30016 0xf2c3b34b61802a) (w 0x25ac3df4b638c1a 0x1f2c3c587650cbe 0x17408b4b658d06 0x23225b3ca4d056a))))))))) (q (q (q (q (q (q (q (q (w 0x2b42464c4d306c2 0x125a5b4c1e50a1e 0xc844e34497834e 0x165a4e3c31b062e) (w 0x29d42744b6b88ce 0x2db64e9868294eb 0x13aa5b7c0890445 0xc2a4f4c4e913d2)) (q (w 0x2242d84b7182c6 0x2c7e0c78b1e96e7 0x2dd613f82e11589 0xc941418aef0b11) (w 0x2dde0e484d5053e 0xc4c24c8347097d 0xae402a88b296f3 0x7fc4214b7b8562))) (q (q (w 0x2dfe2ec853296fb 0x2e065a8820309cd 0x19e25c1c2330bd5 0x25d42be4b85923a) (w 0x6f4340497588b6 0x1a025c4c685170f 0x11cc0de8b8b8b2e 0x221c1498686971b)) (q (w 0x1a0c55c8b8d0d0a 0x18f415d867b08e6 0x2b1416c868905ae 0x15ea5c6c2d505a6) (w 0x2d7a2bdc4f10a72 0x18625c7c293051a 0x2c3178011002a 0x1a6429946198c5e)))) (q (q (q (w 0x4400585e08d33 0x29323d2c7a5002a 0x2c0bc4b9183ae 0x2d7c56a4b93802a) (w 0x2e5e2408758972b 0x54008800b0d39 0x41c3294b998ebe 0x2e7603a82149737)) (q (w 0x1e025cfc1d109b9 0x2e6a5d0c75b06e2 0xdc447c4b9b8222 0x2e9616c85889747) (w 0x2e9e0c281ad1085 0x189a3dcc5630f71 0x1bba06fc0df01b6 0x1a9a5d4c6d903a2))) (q (q (w 0x2eae00880150016 0x54e0a981510bcd 0x42e08581110c79 0x37c30e80dd0dc5) (w 0x1bbc4e786e081bb 0x5140a4860281bf 0x2eae3c98baa975b 0x4400a800b0b71)) (q (w 0x1d44054baf8f46 0x4c00b811c9763 0x2bc60ef8af09767 0x13225dac1470601) (w 0x5e20dac4ad036a 0x3925dbc0e101c6 0x2ee60078007051e 0x1dea5ddc0830429))))) (q (q (q (q (w 0x15ca5dec55f0aca 0x1ca25dfc4a9094a 0x9322f8c8bf0be2 0x3c13348bf8382) (w 0x2a40e1824c9783 0x91c18541c3815a 0xc641918958849b 0xa5c5cc4bc38636)) (q (w 0x2fc2154bc5851e 0x2f26124830a978f 0x2b25e5c55f0dc5 0x8825e6c2090406) (w 0x11bc2db41a18342 0xb3e16682ce979f 0x2f46238846f0b79 0x246a1fcc3f90941))) (q (q (w 0x11c45e7443f887e 0x146c1aa848a9237 0x10ec2db4bcf879e 0x2dee0f18b7a97a7) (w 0x158c5de84930ee9 0x22e045887897ab 0x87a27cc38f09f1 0x214436487983ce)) (q (w 0x2f5e047821e90db 0x165a5ecc36b11e9 0x43c2ca4bdb88e6 0x263e0d1898e821f) (w 0x13da5eec50f0926 0x2ed431344f78b42 0x2f7e44187788b43 0x1dba357c6af0ed9)))) (q (q (q (w 0xdc426c4be19362 0x19dc1618be089b3 0x15f25f0c6ff0e36 0x1cfc1f74be388ce) (w 0x6e40d64be58a6a 0x2fa61a9831097cf 0x176608885d90a69 0xe241fa83530941)) (q (w 0x15f4244848704aa 0x119c153890508b6 0x2fb617486a097d7 0xc4426b82570555) (w 0x2f541fa82750eee 0x116c243838906a6 0x119c48284890bb2 0x44429187710e6a))) (q (q (w 0x1db43b786e30ab2 0xa4435042578cee 0x584145830b05d2 0x24165968a4a8bb3) (w 0x1bfa01bc0370139 0x8fc350425784ae 0x17662ec828b0486 0x2fb2596cbbd0dc5)) (q (w 0x95c59642e585ca 0x19442ec862684af 0x201a2ecc1430292 0x17643b74bed852a) (w 0x95e12b8be10cee 0x1aba5f0c2c91695 0x1c6c161825704a6 0x2dc25f7c6770dfe)))))) (q (q (q (q (q (w 0xa4c4034bf1848e 0x58c18582e517e7 0xf443bc42e5848e 0x2fd44a5876c97eb) (w 0x2a0432882e50bfe 0x1bfc12b82530bb2 0x95e3b7867717de 0xb9611083b30981)) (q (w 0xaec5f7c3010e35 0x162c29e880697eb 0x2fe612b8bf78efe 0x2dfa5fdcb17100d) (w 0x1db45fd85810222 0x1bfc5fa8bf908c2 0x2dfe33b82570efe 0x57c43b4bf5965a))) (q (q (w 0x9f409981370b1e 0x3c06180bb031e 0x21da134c26f04d2 0x4cc09b815f0412) (w 0x298c00780c30176 0x162c2c6852904da 0xaec160865104d2 0x1dfc37f8bf517de)) (q (w 0x1dea134c71b04ae 0x1bfc129825916fe 0x168433b42598dc6 0x9b415d8bf684db) (w 0x2ef412b82690e36 0x1abc33b42698dc6 0x8e41b883d284db 0x6042cd85c703aa)))) (q (q (q (w 0x16dc2de85a30b56 0x122402683f50712 0xaac47c845b090e 0xd343b78111060a) (w 0xaf432889990eda 0x1cd413682bf0582 0x1cdc34f87730ee2 0x118433b871b041a)) (q (w 0x1dfc37f825904d2 0x53c3b7404d84ae 0x1340c0c71b0cee 0x75629e858a809b) (w 0xdda11cca790911 0xa4c3504259935a 0x201c17382eb04d3 0x9b602682570efe))) (q (q (w 0x201c13681d51659 0x8e2137c2570efe 0x17643bc8461048e 0x8e215fc6770ede) (w 0x288a11cc46102c6 0x14f43ab88170a2a 0x2f2c244877b078e 0xa54350823902ce)) (q (w 0x9b41858293051a 0x1de43b785d9057e 0x19dc230804d100e 0x13612b877f04de) (w 0xa9211cc2310d55 0x9b61088257850e 0x1dbc0a782390ef1 0x19dc3bf871b0d8a))))) (q (q (q (q (w 0xafe1b88b9e84df 0x9bc37f434d89e2 0x8c43bc426f809a 0x163e2778a5886ef) (w 0xa9212bc257042d 0x1de4114822d1126 0x9b434f87710e6a 0x1b1412b807b00fe)) (q (w 0x95e37186ff009a 0xaac086c10d021d 0x43e14381990b32 0x1dc439a82170336) (w 0xb1c37186c50d3e 0x224c144426d858a 0x1de414a822d01ba 0x1a7c3b887350422))) (q (q (w 0x1cd408740dd8dc6 0x37403f869f0ee2 0xb14136807b00fe 0x1b143718257058e) (w 0x9bc37f877f009a 0xcc4265868a80f7 0x2a84285853f153e 0x1ddc2b18bd50eea)) (q (w 0x1dcc03d81cd03a2 0x1b1437186ff0e6e 0x1b8c4038bbd009a 0xddc17f407b8cee) (w 0x1fe38d804d0d8a 0x12342498a590eed 0x75427784750bf6 0x2ef43ba853d162e)))) (q (q (q (w 0xb0432882bb0ac6 0x1bfc38d807f100e 0x1ec02686c50dc6 0x3762b186e280ff) (w 0x2c5a087c2eb171d 0x43e246810f0b1e 0x2a5a108c77710b6 0x1ec271877703a2)) (q (w 0x84402686c50dfe 0x1fc06e877509c6 0x1bfc02686c500f6 0x8463718bbd100e) (w 0x216c297818f07fd 0x1ddc1cf810f0a0e 0x138c29e8b1703aa 0xaec02686c50dfe))) (q (q (w 0x201c03f807b0422 0x1b8c5de80dd0eea 0x1ee15d82a6809b 0x46c233811112e9) (w 0x172c222407f8222 0x80c274410f8b46 0xf0c1fc411b83ee 0x121c510857d078a)) (q (w 0x9fc2c442118912 0x9e445d42578506 0x1de2136c18f0a92 0x152445d426f8ff2) (w 0xa96256821484f3 0x1cba03cc0790425 0x119c3c742ff8602 0x247437243778fa2))))))) (q (q (q (q (q (q (w 0x12b60f189c087f3 0xacc15c81f905f5 0x141e046848285f7 0x163e10381fd0569) (w 0x1e7c38f887b0ca9 0x16ae0488b228b43 0x116a1fcc43307f1 0x2a7a2e5c4870822)) (q (w 0x13fc27445d98926 0x15942ae86f289ff 0x1abe168864e8d3f 0x682362c87b0c89) (w 0x7945b741a1848a 0x1dee43984888dff 0x88a27fc1df09fd 0x159437348778122))) (q (q (w 0x17f41e3860a9127 0x133425f454d8a9a 0x4ac09282b2935b 0x15942b086ec9383) (w 0x75c120821e8ac3 0x1b844da86f09443 0x29e6551866a9447 0x2a5e0ca80111725)) (q (w 0x4944f181d504d5 0x3a2551c2e30226 0x249c0554b23852e 0x4dc27d8070965b) (w 0x7f400780cd03da 0x1c60ea858d04d6 0x20c45b7c7f90de1 0x105c240813b0aca)))) (q (q (q (w 0x2e4e29e85fa96ff 0x2c5a591c28f1645 0x2c8a541c1d51506 0xa5c54b4b23977e) (w 0x29be5378302973f 0x14f442d88eb16bd 0x5400881169797 0xb8416e8baa97df)) (q (w 0x120409d826e97eb 0x12045bf871b082e 0x2fde3ec85ea96ff 0x1e625adc2e116b5) (w 0x1c41594bf98ff2 0x63c0fe89e480e3 0x199e33382b093cb 0x16445af8a9709cd))) (q (q (w 0x24ee118893a97f7 0x2dfc2414bfd8d06 0x15342454bff881e 0x300e2a684889803) (w 0x1e2602c461127d 0x1f642fe4c07845e 0x302e3ec86029813 0xcb4197847b1055)) (q (w 0x1b842b18760981b 0x20c1b883ae981f 0x1b842af87669823 0x9ac29484ec9827) (w 0x16441588a4d16ce 0x30562f8821284d7 0x305e30884670c01 0x1ca2205c40b04f5))))) (q (q (q (q (w 0x302438c4c1993a6 0x2ce659c86889813 0x17341c587210639 0xfdc22283ab0fb2) (w 0x257c2f2830d06a2 0x300c60b8b390792 0x105c55285671812 0x302e605871e9837)) (q (w 0x2dfc09d80ed1836 0x193a5ffc41717fe 0x21ee3b5871910f6 0x306e32f82d10f95) (w 0x306a60ec055022d 0x1e2a60fc3010ff2 0x105a084c65f0212 0x21ec60c813b183e))) (q (q (w 0x57c2d0813b10e6 0x2ffe5bf813b17fe 0x307e0748a970571 0x1a140de8b8b0d05) (w 0xb442b1855f0cfe 0x2e2e344866b0c7a 0x289a610c34b0859 0xc1421d82cd0b6e)) (q (w 0x183c300891d1362 0xf0c2fc85ed0c0a 0x10ee24483c9078a 0x2fdc21d87d90c21) (w 0x10ec3ec8c168877 0x4ec42c8c0910aa 0xb442af82108877 0x1b142ac874f0cc6)))) (q (q (q (w 0xb2c1e18a1c8423 0x121c113822b0bdb 0xc1417f843f0912 0x1ec435b87d10cca) (w 0x21ec42a82110ea6 0x10ec0af85a110e6 0x105c5bf813b17fe 0xb8c03882b48423)) (q (w 0xac40e68c1480e3 0x300c23080711546 0xa3c0b58aa505c6 0x84420b8b7f0276) (w 0xbfe3fc860a80e3 0x105c09d88550fb2 0x105c09d8c0b00e2 0xf1c45c89d280e3))) (q (q (w 0x12c4469443b8462 0xc9c35a83e7085a 0x15cc6068a8303aa 0x3d45e282e10a7a) (w 0x1686227815f1826 0x13f40ef826b0b11 0x2c8c5cf82b084d7 0x23ea2fcc44f051e)) (q (w 0x1e2c3df860588d2 0x1c9a35bc65f0d06 0x1924337871d0c0a 0x17e413586b70ff2) (w 0x1f1a135c28f181a 0xae22fcc6f10abe 0x1caa362ca9717de 0x287c36d874f8abe)))))) (q (q (q (q (q (w 0xb845918bcb0bf2 0xa3c2d0826b0576 0x57c09d8483089e 0x16865fc871e84d7) (w 0x1d92135c13b04d6 0x4ec38c85f98ff2 0x12242f684868ea7 0x89c1158301087e)) (q (w 0x1e9c3e48469060a 0x197c3a3878b0d5a 0x5c40b782168bdb 0x105c21d85ec82e3) (w 0x17b62348c188877 0x10ec3d8c6490e3a 0xaec18087b08877 0x9ac3a985a10876))) (q (q (w 0x105c108807102be 0x22f2038cb7f0276 0x274c3e442118276 0x10ee4e987c684d7) (w 0x1e4235bc7f90d6d 0x1d4e3808601145a 0x1e7c3018a2d0e05 0x21ee08885ca8f63)) (q (w 0x20e245cc5650db1 0x1ec445c887b08ce 0x1c420b813b0ea6 0x1ec63ec85f48ea7) (w 0x138c1178bb10ddd 0x159434f85610be6 0x8be02684170f62 0x1c402687530276)))) (q (q (q (w 0x1d4e038804d1656 0x1ec632982c114dd 0x21ec23485650c89 0x224c20b88b90f62) (w 0x57c5958839809a 0x1c4026813b0ea6 0x22f611886828ea7 0x1c402687531009)) (q (w 0x11a443d47539062 0x28b60748bca943b 0x1e6a537c2c317d5 0x274c3864a838abe) (w 0x1bf43808b031547 0xe342928be89647 0x122424383f5016a 0x11a41db8121054e))) (q (q (w 0x2e5c557864f0582 0x486240840f0eba 0x29bc33284e30d6d 0x158c2af865b0cc2) (w 0x22bc2b3864b0c8a 0x105c09087b10222 0xe3645786528583 0xede32285590cc5)) (q (w 0x23e4243836d17a5 0x118c2db4525887e 0x10fe21f852508ca 0x198c21f8a25144d) (w 0x22bc32586570c7e 0xb041c68121060a 0x1c420b813b1646 0x8440af87530902))))) (q (q (q (q (w 0xb0645786548243 0x8440af81210e06 0x2fda038c0710276 0x48603884170276) (w 0x19e431e846916d9 0x4840af84810cea 0x1d4c09d80710cf6 0x11142b3885480e3)) (q (w 0xd44231831d0b9a 0x1c5439085e50912 0xeac1b683c912be 0x4ec07685f70792) (w 0x1c64337871f081e 0x1922090c71d0902 0x1c74090815f0bda 0x1c438f8719154e))) (q (q (w 0x4ec20b87530902 0xbfc0a787d880e3 0xc12090c14f082e 0x2d6c54b4211829e) (w 0x279407442ff8562 0x12e218ec84505fe 0x1fe21b6c31b062a 0x11163c5838d829e)) (q (w 0x77c4f34525882e 0x1736271831d17f6 0x278c2c681d50639 0xa5c14785cc863b) (w 0x75437b45cd908a 0x17962308467141e 0x168c2e387f907a5 0x10d420884590712)))) (q (q (q (w 0x53c2438489086e 0x1a7c37486dd0bca 0x26c20b85250aca 0x4840a7841704de) (w 0x9be1c687c88243 0x172a090c121100d 0x11a4330438d88ce 0x1c5ae43d38f1a)) (q (w 0x172e07486c48b8f 0xb7c15a81fb025d 0x17b616f8b148bcb 0x120a31fc4730cc1) (w 0x472090c121074e 0x472325c0070012 0x1bda32bc0150022 0xe3437b4665923a))) (q (q (w 0x2b21c6c565155a 0x44436c46b7913a 0x1594556838d0d8b 0x1a9443d8692871b) (w 0x53c1c6804c8e2b 0x21c35b438d8242 0x2cc235bc14f023a 0x2e423b899908a2)) (q (w 0x1ac1788191019a 0x1d4e27e88028e43 0xf5c1ea820b1332 0x2ecc0a786b7113a) (w 0x16c03582f10322 0x53c1178721023a 0x1ade325882f1766 0x129c41581290b11)))))))) (q (q (q (q (q (q (q (w 0xa5c32b47218952 0x195e390828f0d6e 0x1ade00680130e29 0xf5c020889d0161) (w 0x33423086b71332 0xbc4035812f026a 0x4c21ebc14f0322 0x159451446b780da)) (q (w 0x195c1eb828f052e 0x120c0a7804d045e 0x1c60908071071a 0x8be1d280b904c5) (w 0xe36178847713f5 0x484038814f1071 0x844118870c80e3 0x227c3e143d7882e))) (q (q (w 0x9be13784168caf 0x484038804d0aae 0x12e025837480e3 0x105c10882310ec9) (w 0xdd603881218902 0x13da38ac19d1775 0x16f413a83f50c9a 0x121c24483c3078a)) (q (w 0x1ab43a382cf08ce 0x89c118814f0f4e 0x1bc42af82cd0456 0x89e0a783010462) (w 0x11841b889570b1d 0x75458b87bf1176 0x1edc3e385cd0a7a 0x1bc42b1855f0f96)))) (q (q (q (w 0x53c3c582271136 0x105c1ba82110462 0xf1c378422784de 0x1bc42ac822684df) (w 0x89e20b82110462 0x8c438682c30f95 0x1eda1bac4170422 0x13bc15f87bf09c6)) (q (w 0x8c438687c7162e 0x105c10885630abe 0x53c5b783750576 0x1c411385250242) (w 0x1fe43e44211882e 0xc0420b814f0422 0xbc458b4211829e 0x10fc513437589fa))) (q (q (w 0xc3c1d7443f829e 0x5c421f44f7861a 0xc1411887a709ee 0xf5c15e81210106) (w 0x89c1088445029e 0x1c64d8841700e2 0xb6c5d54121956a 0x77c5d5417185be)) (q (w 0x45408986a68423 0xf5e03280a8844f 0x89c5db83470859 0x149c159884d0562) (w 0x16442b989d50a52 0x89e22782970e7a 0x124c42e8a490421 0x147427784f10f2e))))) (q (q (q (q (w 0x1e6c11384c30f32 0x15643ce82970abe 0x1e7414b81710dce 0xc140a086550ab2) (w 0x1d6c04188b10f2a 0x1b9c20b81210902 0x105c53880710f3e 0x132c4cc417180e2)) (q (w 0x19545fa831d0ae6 0x50422782970a7a 0xc143ce87950f36 0x1e4c2ac85630abe) (w 0x29c437387030e7a 0x1c0c20b812102e2 0xe04274417180e2 0x16441c681df09fa))) (q (q (w 0x7244a642118902 0x106c4fe42278b22 0x8bc09a431d8b22 0x5c42d7879e887f) (w 0x1c420b8a7100e2 0x138c4058796888b 0x22c43ca88591506 0x1b9c240875b0106)) (q (w 0x14962aa879489ef 0x4840b884f7082d 0x1c4538844500e2 0xf1c4614071882e) (w 0x19dc0388b2a8243 0x164451e417180e2 0x13de278893a888b 0x1a2424086750d06)))) (q (q (q (w 0x2c5c2778bfc8b9b 0x17342af88490d0a 0x19ac24086750d02 0x158c2af89848b9b) (w 0x5c433585cd0e43 0x2b122e6c0710cd2 0x1d923a3c2df05b6 0x1dd23d8c76309e2)) (q (w 0x274a06ec56101ba 0x542e7456188d2 0x2e2a2e7c0110016 0x1d1c31e846916ea) (w 0x19b433c8849052e 0x19fa2e6c5cd00e2 0x16fa3bac6870aaa 0x1f66008800b002a))) (q (q (w 0x1bea417c1550c9d 0x1a8e3c186a30e72 0x1bee3e284670f11 0x20e617a82050261) (w 0x164427381f903d5 0x227606388149137 0x14c244fc52f0a62 0x137c457c52f07fe)) (q (w 0x16ba26fc53d051e 0xdc426f8689117a 0x157c340868503a2 0xa8c33588490e42) (w 0x5c433c84810cea 0x5c603886690b9a 0x39c27283930b19 0x26e415844df9136)))))) (q (q (q (q (q (w 0x1c40b8867a8b9b 0x5c62c884de80e3 0x2bc226fc5630e49 0x23d439446698b22) (w 0x253626f86da917b 0xb84074495780e2 0xdc445e871892bf 0x2a9c38c87270e3e)) (q (w 0x1c438e80710d7a 0x26e62408830930b 0x269a4c2c071130a 0x1cac28d84ef17b2) (w 0x1c641e386db0abe 0x164434584c30e52 0x2a9c4c289570e3e 0x1d3a345c0710d7a))) (q (q (w 0x26144ab868b0926 0x2a7a345c0710db6 0x1a2c42a46bd9256 0x1c603889b900e2) (w 0x1c92345c3711179 0x19223a7c72d0aaa 0x7444a948bd8286 0x254e26189f29257)) (q (w 0x2a5a4abc1150d2d 0x157c2dd498583ee 0x28a40058011002a 0x26e62af866a8b77) (w 0x156c37649e38d0a 0x1ee437949e58abe 0x50c32347b993ca 0x283e552821493f7)))) (q (q (q (w 0x154c2af82950de9 0x41e08385ce944b 0x17cc1b8896d0de1 0x28940384a278dde) (w 0x156414a87cc944b 0x289651286f300e2 0x1d6c3cc89cd0f01 0x29be14a87ba947b)) (q (w 0xb9c5af4a7180e2 0x15642ee4a8385d6 0xa2c1488a530bbb 0x3841f6842c955f) (w 0x22bc29e8aae9647 0x289403882eb05ce 0x2c1248a0e9657 0x2d1425481970352))) (q (q (w 0xa44145889f044a 0x1644595830b052a 0x29c4512841700e2 0x1e3c2ac86e4941f) (w 0xedc509ca131657 0x5942a6829516bb 0x2aba5bac13b02c2 0x14843054b7f85d6)) (q (w 0xda42618489029a 0x1f8c19d842d01ee 0x2e2e230838d1332 0x2e2c1db814316b9) (w 0x15341ed85890a4e 0x89441382490406 0x201c5bf830b155e 0xc6c25182951092))))) (q (q (q (q (w 0x28940388b75141e 0x5342f44a0f94e2 0xb9c45d4a718286 0xbc0814b75831e) (w 0x15c426a81a906ce 0x14a43dd89d5168a 0x23744a38ba5024e 0x1ecc41381f70406)) (q (w 0xc2c14a82910516 0x49e16c85750b22 0x1a0a2b8c1a91689 0x13d44be4b7f9706) (w 0x14a427a858a9707 0x163c2e381a9168a 0x21142c88b8305fe 0xa2c3d987bb05b2))) (q (q (w 0x5942a682950522 0x2894093813b02c2 0x49e0388a0f0aea 0x2f9217fc1650615) (w 0x293c3c744f581d2 0x1c443e187d10cc6 0x227c25480e88f67 0xe92507cb5f15b6)) (q (w 0x1c2051c0a50146 0x293e40380a5852a 0xc2c1748291141d 0x29fc3444adb8516) (w 0x1c340e887be94ff 0x1efc571878a9707 0x14843e587651717 0xc9c23c8135020a)))) (q (q (q (w 0x153426184d5064a 0x14cc066881489ab 0x106c1a380430206 0x2e5e19d84270842) (w 0x182430888c30c15 0xcc45cb8368973f 0x3e4069822f0aa2 0x10cc2308139026a)) (q (w 0x2e7c0a6848b0912 0xf6c3dd884909aa 0x92410082030a9a 0xa4450783070322) (w 0x2f0c1458adb044a 0x15642b482f8845f 0x121c18582bb0f66 0xbe642483b70286))) (q (q (w 0x153417c8249155d 0x21241db81430912 0x294527822f10e6 0x49c512841700e2) (w 0x5942a6877a814b 0x294117c13b02c2 0x2e52052c12700e2 0x15643e842f981d2)) (q (w 0x4843d445698dee 0x19645ed87a88f67 0xa4441f87a505f2 0xc2c15d82d705aa) (w 0xbe241fc28b052a 0x2e643d286b90f66 0x20fc112828b0522 0x289409380a5052a))))))) (q (q (q (q (q (q (w 0x10cc21647b380e2 0x119c25c84850a5a 0x15a4595834709aa 0x120c40780e30f76) (w 0x15345e18591022a 0xedc5388a1289ab 0xad415884d51092 0x9240fb82010a9a)) (q (w 0xa543d9818905aa 0x2894038883f044a 0x49c1178127014a 0xa5442b40a580e2) (w 0x29403881278dce 0x180c51e8796814b 0x29542f5422f8cf6 0x20c33644d594e2))) (q (q (w 0x2a2438647b38dfa 0x2d442538a96907f 0x215e2c88b5f1136 0x283e239814313a5) (w 0x2af2390c7210cd5 0x129c2c18015115e 0xb9c1758a831136 0x284e1b5896c8b07)) (q (w 0xf62512c0830755 0x2b405383910082 0x21fc2538106947b 0x2b1c5148ac51136) (w 0xbac1768a830b06 0x2c1405841078576 0x28f402c80990046 0x41c42b820510ea)))) (q (q (q (w 0x2942c881650616 0x160e038828b0522 0x13b42df8a130031 0x2a5c00580150022) (w 0x2b145af81eb094e 0x131243fc5911732 0x300c3cc87d3169a 0x1624230854b0926)) (q (w 0x21fc27e81710b1a 0x294083830b0276 0x1c414a828b0522 0x289441641078b06) (w 0xdac42c854d1092 0x105c2c8885710ea 0x21642a68b5c82e3 0x5c4185813b02c2))) (q (q (w 0xa440528583020e 0x41e03882950516 0x129c54b80110889 0x16441248b5f03d6) (w 0x152c24987ba82e3 0x7dc27383070b12 0x5c42c8824f0406 0xa54148828b020e)) (q (w 0x1c420f5c071014a 0x23e4183c6d90ab2 0x1c842b48b2b08ce 0x46c1b581eb10b2) (w 0xa541458171049e 0x164408380710522 0x5841854107814a 0x2cf42e5417185ae))))) (q (q (q (q (w 0x2a5a0f5cb5f0b22 0x2d7c2c88445167a 0x1ea45078658849f 0x2eac35c8b51152e) (w 0xb545c68b9916be 0xb5c2c882d905a6 0x152e145824e898b 0x160e2a683a9181d)) (q (w 0x1d6c3cc8b4d0751 0x3e401a83330b06 0x22141c980e30272 0xc5c1c0817b0906) (w 0xac442e809506d6 0x92408d811313ce 0x27240ef82010406 0x5844e181710a96))) (q (q (w 0x41c14584c50b22 0x7aa0b8c071014a 0x285c3dd41eb8516 0x279c14a859116ce) (w 0x5c40f581df0516 0x41c03880a5098a 0x41e2b08678814b 0x29603882910149)) (q (w 0x180a09fc13f0ca9 0x1d6c33d879912da 0x2942408bec82e3 0x151445d407180e2) (w 0xb545e440a5831e 0xacc426811683d7 0x18d40ad8728898b 0x53c0a486208a97)))) (q (q (q (w 0x53c0ad86148b07 0x1bc42ac87c88e23 0x18742b1863090af 0x22162c8894e90ff) (w 0x13d600a8b5f09e9 0x18624b6c0151591 0x5340a485e70492 0x5240a186129393)) (q (w 0x18540a8863c941f 0x1ea43ec4a0f941e 0x189422187688fb3 0x1f6e4e987da9427) (w 0x179a4b6c78512d9 0x284c1e4860f0886 0x1c72512c4870912 0x2a5c4a34a3d939e))) (q (q (w 0x184c0ac85e8949f 0x110c3e8415382a6 0x1f6c50945e98c76 0x121c2338af68fb7) (w 0x119c2f44a138916 0x9243ec4a55944a 0x284e52a8a1294e3 0x121a52ac9d30f15)) (q (w 0x2a2643987db8fb6 0x5660a681590c29 0x5642f581490bcd 0x2af63d8876a82b3) (w 0x2b1e31a81510cbd 0x15fa564c4930e15 0x306256dc76b0f62 0x2c1638e871908ce)))))) (q (q (q (q (q (w 0x35259ecc190e31 0x102609781350812 0x230a5aec0e910b5 0x2bf25c6c3d10466) (w 0x58c2a6848b1426 0x2bf623389409427 0xc425cac39300c1 0x121c05a843d0882)) (q (w 0x252c1c4892b08b6 0x444233814911f2 0x259e0b18966816b 0x2e5e38981d10f89) (w 0x2a2c4fe89cb0fd5 0x12e25cfc4ab0682 0xd042174bb3894a 0x1624176847a976f))) (q (q (w 0x12a419684a71056 0x6540058b609057 0xbac0744b618022 0x12d44d484569797) (w 0x2f4e215843106b2 0x1b5a504ca091175 0x13f440846d785d6 0xc5c3f8481193a6)) (q (w 0xd0428888c50fe3 0x2c0e581870097b3 0x19d25c2cb850d11 0x1fc41df4bdb96da) (w 0x2f962cb86828fe3 0x1e325f4c4730592 0x19642e74beb88d2 0x18d421c87788b9f)))) (q (q (q (w 0x2fbe2cb878a8cb3 0x1414281839b1799 0x2f362aa878e8a07 0x29c05683630089) (w 0x72e0e58b5686c7 0x2f522f8c20d0be1 0x142c50b4b578aca 0x17b608a85ec942f)) (q (w 0x29c2557c295155d 0x145443b4a718496 0x2f605f80bc90ef 0x160a108c5ed0421) (w 0x12045ec49c99392 0x27ae19489ea97ab 0x268a2ebc49d0bad 0x99434c44998932))) (q (q (w 0x13e624f84f88d33 0x2e9a4d1c14b1535 0x12045cf4ba78312 0x1bfe28786fe973f) (w 0x2a5a1afc35f13d5 0x3a452749eb83fa 0x2f660fb81ec949f 0x2b5a5fbc4f10f2d)) (q (w 0xc642974ad78466 0x2e0c119860897fb 0x81c5a84b8383a2 0x7944e38ad097ff) (w 0x4fc33d49c78a1e 0x139a09fc4d50c06 0xba441a44d58a1e 0x302609e8654906b))))) (q (q (q (q (w 0x302e3db82330c0d 0x305a236c46d12e9 0x15543db4c1387a2 0x2e7e2888b9e982b) (w 0x26424d7c9af0661 0xc0cf49918866 0x5cc2cf825d0b52 0x126c24f8a588007)) (q (w 0x7d413981b30006 0x202c49582a9042e 0x14c2001c11103a2 0x16245af84a701d2) (w 0x11a43c741738dae 0x1e3c4e68768833f 0x6ce3e186870c1e 0x180a0facc150f91))) (q (q (w 0x20c001425d80f2 0xaa61758bc884e7 0x21e224dc1d7152d 0x5e45a8459f810a) (w 0x87c0fd83628b53 0x160c388866e90f3 0x30560a7868294b3 0x255a60cc3c71319)) (q (w 0x19bc0a186490226 0x284650882b892af 0x21c1bf850d0775 0x22f645e866e8777) (w 0x18f2611c515077d 0x22f645e8155029e 0x19d2612c14f0b61 0x19fa613c719029e)))) (q (q (q (w 0x1554614c725029e 0x30b661286969857 0x22f44ab81131849 0x309602080a892af) (w 0x1a1a2cfc50f0b3d 0x5ac0814c2f829e 0x2d060618b409863 0x5760ae815b0bcd)) (q (w 0x30ce3408a510ce9 0x255e45e811512ad 0x1fa61ac6b508f1 0x70424d4c378586) (w 0x14d224dc2210446 0x247c1894c3987da 0xc6418a84289877 0x30fe35586fc987b))) (q (q (w 0x1faa4fecbb313f9 0x29ea5d9c31f062a 0xd044aa8a5f02fa 0x310e4a484949883) (w 0xf96412839307c9 0x16a2622c4f11271 0x60c5a24185830a 0x5f40c245a982ee)) (q (w 0x23ac4688530830b 0x64c0c6829891a3 0x14ee0f1853a988f 0xc6c18c801714c5) (w 0x312e16185969893 0x3136081828101ad 0x1bdc377887d0c89 0x1dac528879090fb)))))))))) (q (q (q (q (q (w 0x2fbc3c44c4f8f8a 0xb4014842e97df 0x1c9c5f0872e98a3 0x2f8639486490e3a) (w 0x191a629ca510cb9 0x1c0437e870b11f6 0x1e4262bc66d18ab 0x1a243e2876b1746)) (q (w 0x1da42aa876098b3 0x31761f0894098b7 0x2e8462fc8f90cf5 0x1aac3374c618f2e) (w 0x18ac5d6867a98c7 0x1c543da4bad82b2 0x1d62632c6810dde 0x1e5a633c75b1296))) (q (q (w 0x1d6a634cba31296 0x53c3934c27984e 0x53c38e4c6b8f2e 0x31be0a3862a98db) (w 0x31c638c82c315b5 0x31ce37785590f85 0x1a0a63acc610f01 0x53c5f24c779746)) (q (w 0x23e43374be58586 0x19e25f2c37117ca 0x31ac3404c6d98da 0x29425f2cbe518f3) (w 0xb0c5f74c7b820a 0x31c43b54c7d8e3a 0x31f45f2848698ff 0x320663b878a97cb)))) (q (q (q (w 0x2cda641c14f13a5 0xc9c23c4b378946 0x55c3014c85864a 0x1e020abc15d0c56) (w 0xe7c61a415d98da 0x10aa61ac9650926 0x188c5d5499b9336 0x2405f8c20990f)) (q (w 0x32262b186e49843 0x205262cc46118b1 0xff420385331842 0x323652886089917) (w 0x31c24d7c86b135d 0x31744d74c7188c2 0x323e57f8416935f 0x31ca648c9410ee9))) (q (q (w 0x32564248c939746 0x20b264bcadd0c11 0x32665958461192a 0x1e743968c370d0d) (w 0x327611988b09937 0x4ec0b18add0c0d 0x328661a87ba993f 0x228c4b24ca39932)) (q (w 0x118416185550f0e 0xd542eb48a38f1e 0x230c24289f3036e 0x1ca4393871f078e) (w 0xb1416386950e32 0x165c64041b78586 0x1c9c6418680858b 0x31d463f82c50f7e))))) (q (q (q (w 0x11842558c35036e 0x1bba0dbcca30ace 0x2052162c7b50ac6 0x10ac29a85d7817e) (w 0x1ed6161894c8d2b 0x234a63fc46111bd 0x328c63f88d3977e 0x6dc3da8c85036e)) (q (w 0x15cc258852e836f 0x1d8c05a86248f6b 0x31fe3ad875d0cea 0x3206341834d0d01) (w 0x18cc1e3814918d1 0x32045d187bf0f2e 0x31a6291829518fe 0x105a63fc14913a5))) (q (q (w 0x11842078aff18d2 0x2eb46018c6098d3 0xa5444f8b5f12ce 0x329614982a3051a) (w 0x1a0a653c7b10af1 0x300c63a4b1d963a 0x105a654c13b02c6 0x320656288351902)) (q (w 0x1e5a655ca510f49 0x1c45d18bad192e 0x4446558967106a 0x15046538ca91902) (w 0x30d46348ca50a6e 0x6dc230829308fa 0xc699946 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2312459644815663473045342135771150),(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,98531217821736868208263240),(27,24179697096512638378147847),(37,12175328513094859710491),(38,14362820694),(56,14966702233),(60,355810761995796497),(61,103907808657434),(63,73446855664506345412321311),(69,8523395675534191108231),(74,113261375783055),(75,14362542231),(81,71334740848004539675189385),(82,1139544312092524725),(90,170160127129874611701270814802008139358233),(92,8117414157133615882380),(94,103366643605651),(103,64383048328715367900954771),(110,1884374),(111,8634004018052456693774),(115,8781713157805590560972),(116,1026919683100868776),(131,4169401053255070629917),(132,85769423413275),(133,85768014356507),(134,117570471193471488694116358),(135,2434136767347830231678982132613144),(140,12483526811),(141,1071985917487882413),(144,4612194984015663063088),(147,12953264224),(159,10470162465),(169,702645114417979425),(171,83572547919905),(172,83572548182049),(174,12885639201),(184,113259362123850),(185,626471413319574983329378107560),(186,194621209362531),(187,873790146729820294),(188,873792345753075846),(189,873796743799586950),(190,124804368777350),(192,117660629778465),(193,873791246241448070),(194,76171108344353298612043910),(195,873797843311214726),(202,107214464712872),(207,1116958684795871261),(208,8781438401939000901767),(212,95668787273862),(213,126455515512999),(214,126455112851590),(215,126455515504774),(217,9150639016132104618097),(218,1621361843598065703),(219,5111768925780435096644601479405627),(222,133606435250206),(225,515041091202301341315915432076),(229,128103306305670),(233,10994520702001000833034),(234,1139547611231649980),(245,869297544030847121),(246,1053937981860438154),(247,1053944578930204810),(250,16644882544),(264,76473229064760865743806621),(275,127008761438377),(279,128656686055520),(284,4612194960923368480800),(294,869298093920878737),(295,71032620078056829302931594),(296,864790646137094288),(299,16980476085),(300,54837267154132689459542323985201561671),(302,5313094682226509340714),(305,111612913737874),(307,102266662445202),(308,9187442425142567075926),(309,9150125545847710670880),(310,1139547610627350707),(311,53331750412342),(313,2312459644815663563120083932143647),(314,20771621605574722358532351492748804162),(316,9335174026259726770348),(317,116560246309013),(334,16644571288),(336,16644415640),(338,472934588944343054),(340,1139516820207960209),(351,3984978655114472939567),(352,702614322790490144),(354,15705358442),(359,123617277192009961460531234),(370,589329282504856493531709431974),(379,1135012671898730652),(380,76171477315282263801692328),(381,76169411027718040785748122),(383,869298093987930257),(387,16644522042),(392,282280555275775397087943393298),(393,15705358563),(398,74961924238814037466095831),(410,12027736550504451858438),(412,936862535504150670),(415,136355079921832),(417,8781618567368733237383),(420,15772401839),(421,1035941177416278150),(422,37783101309053013278023727),(431,1135044011537080521),(433,435805674616520401644369838214),(438,130857454854339),(442,9335174031210683146397),(443,1135043453593067613),(448,113263389532298),(449,128656552321162),(450,128656686538890),(454,139101979648157),(475,16644276252),(476,9298212923638247186507),(477,8670969628123867521163),(489,1089956879381831773),(491,62870046285209169762017416),(493,14027440272),(494,1067475718978773158),(495,14295900304),(498,8634116679520457720015),(501,9298253517067185127626),(503,117661972979858),(504,133055135768722),(505,133055269986450),(508,977349845126135840),(511,116010960453811),(514,133605831155925),(516,465519862336850895076083253388),(517,134702188167317),(518,9335146994218279608473),(523,1425454),(541,8928737595365431828512),(543,4787193422950786419182440184782988),(546,8670987650768647307402),(552,9187505488733100589209),(553,1026942225639678146),(565,563013732679770189),(566,73448811145478948190920730),(574,16913244316),(575,508960090112655377),(583,517973337956999210),(584,999917329071677587),(586,16242262243),(587,1089995916138832007),(588,70730536080009972552138919),(589,71939498824640145560748174),(592,297140974714950986839901093940),(598,846779546028187787),(610,846779546229506194),(612,13282196222757367775272),(616,1121530462063894697),(617,128108541313192),(618,1062978719843737770),(620,486447590205513807),(623,126456722620471),(625,1139547611231772903),(634,8966144558197707735208),(635,37783101309056311812956207),(636,307042076882487431396084695084),(639,8781708637711678005421),(641,9298226494914899878030),(642,138554371817644),(643,1004420376393031823),(644,138554371571884),(658,15436030048),(669,69520872422157040416284806),(677,864774698855833633),(678,113259362132049),(679,1135041812513849524),(680,1135043461982617780),(688,4169401059855294529565),(692,16913465468),(696,74962182506741864993194118),(701,4612231017211802509372),(705,864774697848676383),(711,130304678666394),(714,14351864145614343323654),(715,563012083009683516),(716,14315123789751604543522),(717,123616834470152191827386402),(718,3350797),(719,1058442681200550027),(720,105559559102496),(721,14499591248083033849922),(722,3187015),(723,8228094636420488282251),(724,614090199095229369017886130310),(725,8781690624410935222407),(726,3350827),(727,68723839295536),(728,80273610948638),(729,8412710709691464351938),(730,14647165200672710262850),(731,14942313105852063088706),(732,1035908187906162790),(733,1089996466230231208),(734,15052993570294320398402),(735,80273610948720),(739,10470252679),(740,8633918497494601515146),(741,8412557569709464420508),(742,76473524271219437389439146),(743,810742502202245148),(747,12483715223),(748,8966189605742276354218),(750,1116991675178483767),(751,1026942225639629000),(752,1053922586415644778),(753,1139516821147582617),(754,6899861494274374975636),(756,9298275989428407902297),(758,102815948316811),(759,576949579732942313738684973250),(760,105562780344367),(764,927784408554266656),(765,1099011914909532372),(770,3948040130970779901981),(780,810742502202212376),(781,1121529911972421813),(785,106115020226720),(799,8928926761944420720733),(800,8966090515553747280019),(801,53199119357155448965939336),(805,12483518599),(806,481935743771099215),(811,9150639005139001606187),(812,963853890657984601),(818,9297595912347154038816),(819,8633923006042299809964),(820,9335110971469245931693),(837,58032387381633171166068750),(839,80273610948662),(841,837749804301860922),(842,73450582469827918042906810),(843,864771402066083904),(844,9003105611335123452051),(846,927821796849270862),(847,1982551),(848,963869287847886934),(849,27203930336646697224339496),(850,80273610948698),(851,80273610948704),(852,56523849670887885788373074),(853,562985691509030944),(855,7600761188634916823101),(857,481935193411280922),(858,133605831188693),(859,66498483964537087903039633),(860,1135006073687965820),(862,4929214864178786508055403566620806),(864,842270998732841130),(866,837719562094108699),(868,76473745663678468708729019),(869,9187573052624927908041),(870,4612208498113751294043),(871,1044962122311327951),(872,71939757254709658328088714),(874,8781623074816718921863),(875,1139544861915488429),(893,1135035756072149085),(895,8670811983992216232071),(904,83569393803297),(906,3800385093794521276447),(912,1925150),(925,707150362641645626),(927,133605831123122),(931,851283145185796126),(932,4612194984015730270287),(935,136354878455872),(937,5132066195500704255004026127007917),(954,16644882462),(957,1134992874514546720),(958,16644751446),(978,1053941280395296874),(984,1053955570891857998),(985,927843781712404495),(986,75264635376620353927921863),(988,1982694),(989,2031846),(1001,783705507583754289),(1002,13429788191944845393964),(1003,76473302905787504613982402),(1004,98967590600816),(1005,9150512885652569948192),(1006,8523422700980246069390),(1007,837722313356206107),(1008,1094503917638443206),(1009,8412692696941886718105),(1010,436897547735801887),(1011,1035907085978312785),(1012,79171347423262),(1013,74962182506742967994745030),(1014,1121530463137759433),(1015,8523413693780991524998),(1016,589328375662890811123247399054),(1017,8412670175645416308881),(1018,4787213233618450788608549353701516),(1019,1058448728514674830),(1020,62126769430560),(1021,85769423954013),(1022,1058439924568932382),(1023,508960090112598033),(1024,8523395679932774555783),(1025,626472924144776597936163848386),(1026,2031703),(1027,2031830),(1028,1884281),(1029,481917598943272974),(1030,12886081569),(1031,8965991420966902775942),(1032,626468691207059735142214524960),(1033,999917328803635350),(1034,12483715218),(1035,139104596893867),(1036,68723839295520),(1037,1139547611231568050),(1038,851266649557827642),(1039,71939720343210412343918790),(1040,963850593868234838),(1041,1134987379708313724),(1042,1040449725382910154),(1043,1139531664957218976),(1044,14899863727),(1045,139103590580417),(1046,16644685902),(1047,7600761173241754034209),(1048,14362869824),(1049,1753118),(1050,869290946961080477),(1051,1139516820342284448),(1052,41875144472763757057525538908229812372),(1053,16644751456),(1054,1135013220513423484),(1055,837748699420827695),(1056,14315123807345938333762),(1057,1071953480082833547),(1058,16980418748),(1059,16643448862),(1060,2031646),(1061,16309330098),(1062,103366643826827),(1063,842270997189091467),(1064,122060220686486),(1065,1062978718233223343),(1066,16644571200),(1067,2031728),(1068,2031712),(1069,1139547611231699122),(1070,1094504467595583658),(1071,1094503917571162290),(1072,1139547611231748312),(1073,1134992872366907451),(1074,8929061886975671803965),(1075,130857387450534),(1076,436899747295928349),(1077,16309330130),(1078,8781492448984833335435),(1079,932347939015483531),(1080,71939498950755776856178823),(1081,16912711773),(1082,1071985917487980717),(1083,932341341542989959),(1084,39548103012022795903290971965470392454),(1085,29319845736439718850330655),(1086,76170960414542115163725850),(1087,15436283928),(1088,6494024117452704669832),(1089,563012083009732650),(1090,1121523315976691881),(1091,563016481593065532),(1092,7969930299079226892424),(1093,508966138030710801),(1094,12550840474),(1095,481917598876090382),(1096,1139544860908855483),(1097,786519),(1098,102816283836477),(1099,8191291231260732743815),(1100,71939720181062681064751242),(1101,71335294344913888814252206),(1102,14161494195),(1103,134156727894202),(1104,463901001343385614),(1105,41210997076764698632525800936806293563),(1106,563013732344274973),(1107,1071985919098314891),(1108,130300517449788),(1109,1071985919098216587),(1110,508963937866604561),(1111,1099011914909302964),(1112,463901001410535438),(1113,1071960626908471438),(1114,4746529559774594979481672800354320),(1115,1139544860908855477),(1116,12482961466),(1117,1139544861848338604),(1118,105563586043937),(1119,105564995961004),(1120,131405532422278),(1121,563012083009585200),(1122,1040449725315760270),(1123,999917328870465671),(1124,71939683485758758525157544),(1125,15503966415),(1126,1026942225236975816),(1127,76171514204269013838266580),(1128,75264635376617605148704920),(1129,1121530463070650568),(1130,130307362480202),(1131,563012083009781840),(1132,121509726724252),(1133,9150454358654194024600),(1134,869297544030929050),(1135,134698563764284),(1136,1139547611231781084),(1137,977398780709625990),(1138,71939277553793147855814795),(1139,68916963040788673358667911),(1140,1139544861848600780),(1141,136905573990569),(1142,121502545149984),(1143,1071983718934585510),(1144,1099011915513651410),(1145,563003285842837578),(1146,508960089509019662),(1147,563012083009732682),(1148,414381198463688735),(1149,3948017612972643049501),(1150,481939042305957930),(1151,436897547668422673),(1152,515043509127709532471063355532),(1153,8781695141207319634086),(1154,4827792911429812183138106617438374),(1155,508966138500882511),(1156,563013732344275035),(1157,134156727763125),(1158,436892599530430478),(1159,436892599530545169),(1160,1094477525197996179),(1161,4169401058206027079705),(1162,851278747542053002),(1163,436899197539835933),(1164,61057026490673648194666635),(1165,122408351372412926619615298),(1166,563003285842886688),(1167,15772401871),(1168,136902151077918),(1169,53330676514841),(1170,563003284097818649),(1171,114905475416096),(1172,563003285842886736),(1173,3948013091778883608607),(1174,85218325913682),(1175,562999985160208413),(1176,114906549289064),(1177,999917878962176135),(1178,436899747295928345),(1179,569519521424225367597751271618),(1180,134698563895388),(1181,4169450602749730758703),(1182,119303521927248),(1183,119303521927200),(1184,414381199000559647),(1185,950318351422021711),(1186,508960090381549647),(1187,1139516821147631786),(1188,15772475614),(1189,563003285842821152),(1190,15436611648),(1191,1121527164602957993),(1192,1049400842832846927),(1193,8596745750431660777551),(1194,1040450275608486035),(1195,7084391982655930638369),(1196,9298276039463033012434),(1197,436899747295649817),(1198,360331405865246737),(1199,76472970657206052846985384),(1200,914281307998478367),(1201,414381198463688733),(1202,73450951463264434129584322),(1203,106114483200145),(1204,1040450275608510671),(1205,4612167953620597465117),(1206,98967590600794),(1207,76171477315273469722001586),(1208,16644907208),(1209,1053937981860438159),(1210,73448811145479500027363354),(1211,134156726722611),(1212,9335110968169502089248),(1213,103908211154969),(1214,1139540462862344379),(1215,129208119345182),(1216,8781650092012006416459),(1217,1139544860908806301),(1218,1026919682966642856),(1219,71938244396500788295458962),(1220,13318999627365622546498),(1221,563013732679901244),(1222,481935193277063238),(1223,9187550532427431927977),(1224,999917324843294803),(1225,562999986703556637),(1226,999917328870269063),(1227,95668787273871),(1228,9335079443521531822237),(1229,67103352950408151153991754),(1230,999917878961135687),(1231,8929224049554385174726),(1232,9187550532427432255689),(1233,292766964282286097),(1234,113256207884342),(1235,1094504467595583690),(1236,1139544311555875029),(1237,62871706699349633019265160),(1238,9187550532425552830630),(1239,2709854999418964074720931650454685943593394207),(1240,53330676514847),(1241,1071983720075436198),(1242,508960090113040416),(1243,1139516821147566234),(1244,942110),(1245,8523395679932774531207),(1246,1139544311555645621),(1247,914333540640178315),(1248,995398333932773533),(1249,1058449279075721355),(1250,869293696008462390),(1251,9298217462428689891503),(1252,54408192786748712834834463),(1253,8929264585249633525961),(1254,4169446095851568226321),(1255,481935193277063182),(1256,76171514204269013838266569),(1257,508960090381475872),(1258,8781695141208057561256),(1259,9187505488733838868674),(1260,1121523315976560841),(1261,1121529913046376658),(1262,11678310534),(1263,574474002033427431583712354478),(1264,1139539913106481325),(1265,1982494),(1266,1884275),(1267,1089974476467503274),(1268,1090000867967975594),(1269,1067478468093370536),(1270,4612194978517702271008),(1271,1121529913046393045),(1272,1139539913106366621),(1273,4612194984016132972623),(1274,1099011913835520147),(1275,15503909071),(1276,1067415241073893455),(1277,6862891410292029530143),(1278,9150657044280013168838),(1279,15973671119),(1280,8966086009753687195827),(1281,1099011912359174291),(1282,73449401725068866288173190),(1283,91819422703762),(1284,1139544861848338609),(1285,74962366992199753001402566),(1286,116009685147786),(1287,85772108308513),(1288,6899884008966661201934),(1289,5111781300646507373982773544755232),(1290,4612231007314720849945),(1291,1094503917571096746),(1292,4827792908710577778856812633768074),(1293,436896997979717657),(1294,29319808824921777947009053),(1295,508942496047685664),(1296,8781492448434943303822),(1297,927794855458291744),(1298,74961001559291691874877472),(1299,8633724794875492614175),(1300,98967590600758),(1301,8781442908838572466311),(1302,626472924476817989062301679784),(1303,1094503917571219669),(1304,71939277553795349765021835),(1305,119311374639250),(1306,1139544860908757149),(1307,8781695141208057569449),(1308,589330189051575192122328989834),(1309,1094478076094881962),(1310,7084031653450363699214),(1311,1094478076094660755),(1312,869298643206905910),(1313,70427603630808318149271692),(1314,139102986313901),(1315,932325396946477110),(1316,1121529913046163637),(1317,1040428282691272873),(1318,103366643761299),(1319,76472970675220451356410024),(1320,481935743771074586),(1321,106114416058422),(1322,436899747430260768),(1323,4612167936026263937053),(1324,105563317608481),(1325,7933036814230610911367),(1326,91812442529806),(1327,67103352950434546278785162),(1328,9298023808193931911324),(1329,1094498968359354514),(1330,563013732276863021),(1331,601708380518645410685210747014),(1332,4612194960923368357905),(1333,39549157744366023161490262293113553030),(1334,8781690634857772073094),(1335,15436619929),(1336,869293696008462448),(1337,71939609680764216483889286),(1338,76171108344368145777393834),(1339,8781690629910171271334),(1340,113253321924623),(1341,1040455773166624934),(1342,69823878766432928203858114),(1343,138548935098401),(1344,562982392370028573),(1345,1139535513248047272),(1346,1139544860371943580),(1347,1134992872366891040),(1348,76171477148609493290721312),(1349,125908511481958),(1350,1049460773398061206),(1351,481918149437308975),(1352,76171108344370893549813914),(1353,1071983720074961031),(1354,126450280030247),(1355,1026919682631098536),(1356,562982392705753130),(1357,292766964282294289),(1358,1139547611231772898),(1359,1071985919098724522),(1360,1121530463943221474),(1361,6862625695166645092384),(1362,113259361722383),(1363,927847080649941007),(1364,7084112727590109184032),(1365,9187505488733570433170),(1366,1753178),(1367,12953419929),(1368,119311374590104),(1369,16913186940),(1370,1753184),(1371,1753200),(1372,1884190),(1373,8929021365024385925136),(1374,1135035762783133774),(1375,16913318012),(1376,71939498851661743459262606),(1377,564559297937638673671957897362),(1378,98967590600734),(1379,702645112270495777),(1380,8966158076143817539642),(1381,71939498793112749145948328),(1382,4169446099150908809230),(1383,53332555513885),(1384,71938244450550581296488618),(1385,71938244450550581296488621),(1386,9298276039463032750258),(1387,4612194984014454841361),(1388,864790096045736000),(1389,9298212968718291025980),(1390,436899746691678225),(1391,102816283992218),(1392,136352328212647),(1393,4612167956919938048026),(1394,8966189605742276296870),(1395,12550840490),(1396,130853629149353),(1397,9335142475223274987690),(1398,121510397894802),(1399,130307833036971),(1400,9335124487216131694765),(1401,1139539913509036205),(1402,8781492448434943377550),(1403,9298086833846011830353),(1404,9003105614084372316335),(1405,9150287705671201398812),(1406,4612122917624525316127),(1407,15503966383),(1408,39216850809802348786494260010684645516),(1409,102265051127866),(1410,7600923318222777221152),(1411,927800353687863338),(1412,9187577545776577282200),(1413,9187505475537350262919),(1414,1121521664494239879),(1415,8670987641421523443850),(1416,563003285842837530),(1417,1058473471284658342),(1418,846779545893945483),(1419,1139547611231781052),(1420,7195099482442733838508),(1421,4612194978517701885969),(1422,128651249950750),(1423,139103925928117),(1424,8191327264458147037330),(1425,8966090515553142907027),(1426,8781442908838773792903),(1427,130307765969102),(1428,1004399485672153223),(1429,2031706),(1430,435798722628920782726720356384),(1431,1071985366658310313),(1432,65289410570967669760229521),(1433,1139547610761617589),(1434,9003105586046356045980),(1435,1071985919300059340),(1436,138544975421470),(1437,1094503917571219657),(1438,7600923302829278887968),(1439,130857656164558),(1440,133605830647955),(1441,71938244396500787288752267),(1442,9150657044280012767398),(1443,869291496716894349),(1444,1099011914909589718),(1445,4612194984015260254237),(1446,927820695659610193),(1447,932341339932188702),(1448,9298230999068712468650),(1449,486447589735653418),(1450,85772310077578),(1451,129207851728951),(1452,589328374592853540312551121064),(1453,1139541010403442861),(1454,626472924476817994559859818664),(1455,124806650757288),(1456,1026919682631073959),(1457,8929151952371149840465),(1458,1135035762783518832),(1459,914334090999971996),(1460,8670843516337842946223),(1461,4612194984015663161404),(1462,436899746691678238),(1463,35737752166432),(1464,869298093987963025),(1465,6457018031068129869854),(1466,1139544861848379573),(1467,76473708729656273764966552),(1468,70730720759141332610760839),(1469,8781492450084345192587),(1470,8781501455634198216843),(1471,79168125919262),(1472,9298230999068712509610),(1473,70729023284802011896602667),(1474,1134960438317154334),(1475,133606165790750),(1476,127001244287006),(1477,8633639238028652830746),(1478,4612194984015662800913),(1479,136904432951468),(1480,846779546028318867),(1481,9335174031210079502548),(1482,66800715464475091397607563),(1483,9298212957725321977899),(1484,927840490828922958),(1485,85765866643483),(1486,216198623187427345),(1487,9150675058678522634447),(1488,113256879095883),(1489,3948017612972643278879),(1490,1139544861982597307),(1491,589328979092598282382130430086),(1492,1053944571010342955),(1493,98967590600800),(1494,10201727009),(1495,1035926881885814886),(1496,3947868970543292342289),(1497,9150657044280147460291),(1498,35738154688537),(1499,8523395679932774998166),(1500,136901345599627),(1501,355810761995763743),(1502,16242098231),(1503,16711983320),(1504,102266662445195),(1505,138555110088899),(1506,1121509568456892494),(1507,8191327264458147258515),(1508,869298093786661009),(1509,76472970675221550868095144),(1510,16643842138),(1511,508966138030923808),(1512,123315045737123898500644930),(1513,42041866005990771028660504276531085462),(1514,69823878775441777262977166),(1515,8781582520977380950155),(1516,1053939631262097546),(1517,927794855726546974),(1518,9187573052624927580329),(1519,7895769472331558862890),(1520,9298212961026004484155),(1521,563013731606028348),(1522,579413971437022389027859980347),(1523,126455716831366),(1524,4612167956917790162973),(1525,1089933788496764957),(1526,14362878105),(1527,1053911038456184892),(1528,869298093920854161),(1529,14362878121),(1530,1139514622124294240),(1531,1053911039865626720),(1532,52780920594464),(1533,71335294353921087464898728),(1534,134156727894211),(1535,76171108353383043224281258),(1536,927820694585802784),(1537,927820694585835552),(1538,121510598287392),(1539,355820107844632593),(1540,702614320642777113),(1541,1035907085977919535),(1542,16980418716),(1543,15436726350),(1544,3948013102775342063647),(1545,9297807593624872656977),(1546,61579161247777),(1547,1134986277444886544),(1548,4169446099150908809286),(1549,1134992875521056829),(1550,85772310036623),(1551,8412557569709464420506),(1552,569517707998579937309007175827),(1553,8191286724913870004366),(1554,62871558931738411075223692),(1555,113262583201825),(1556,1035933474257379361),(1557,1035933475532447777),(1558,7084207325725359611937),(1559,1116958684795641889),(1560,534848131166699065170480726152),(1561,8634004018602950508570),(1562,76171292811814381706395842),(1563,73446855664506345747865631),(1564,1094498968694833299),(1565,126459072725199),(1566,122060287959235),(1567,62266542461941661187833888),(1568,571995401502796126497476264070),(1569,133056410968286),(1570,1103450635766685788),(1571,15369502872),(1572,16309051578),(1573,4612194984015327404091),(1574,534854175943384603354314457224),(1575,9298212968720438624282),(1576,999917878961627271),(1577,70727916245988002899394586),(1578,70729761343769473827946527),(1579,8634004070284359598138),(1580,9298212976972279021627),(1581,136354878570574),(1582,950310105017442335),(1583,432396147869958203),(1584,8634004020802041372731),(1585,7084112706696703639582),(1586,8634112112689783636015),(1587,927810248084406304),(1588,343045005842461791221548350433853629489211),(1589,1053947873034772511),(1590,105559626563617),(1591,684599924280795167),(1592,623992510114667842020244570171),(1593,16644915306),(1594,1053955568945561659),(1595,4132552608254710636603),(1596,128655746220065),(1597,698116772289273935),(1598,8633940986350176780347),(1599,4169401060405050335257),(1600,318536366714646437770478626208633936371742),(1601,4169401060405050613791),(1602,16913244361),(1603,7121235940555579719776),(1604,843866),(1605,4929195052906548683484771787538618),(1606,70727473524130233870139408),(1607,15503966254),(1608,9150620939057875271739),(1609,74962034306714703701172255),(1610,9150638953456384729147),(1612,1117021365281079355),(1613,74962366798486687659548731),(1614,4169428061659701846030),(1615,569510754682630045268852834383),(1616,76171477315286114844131522),(1617,76171477315278417256005691),(1619,8634004036746570596430),(1620,70729761375297424360964155),(1621,579410346393877243642778345498)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577929,get4 s2577929 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577929 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14bc298828d1401 0xb24629864e992f 0xf844a08ab898a7 0x1d9458d85fc994b) (w 0x19d2657c75b195b 0x158c3784cb19282 0x329449b4cb38f6e 0x8945d18c64994b)) (q (w 0xba441a830b082e 0xa4c64081111956 0x234c29b8ca71952 0x58c2a68c6698cb) (w 0xc2a633c75b0276 0x2e64640c2e90236 0x1b9a633cc670526 0x17ca653c7950ac6))) (q (q (w 0x327c56e8ca98ac6 0x11840b1813b194e 0xa4c6408bfa993f 0x16446328c67193e) (w 0x15041cf8393194a 0x32144698c8b0662 0xa8c2308c6908fa 0x6de65181b7177e)) (q (w 0x31f25fdc7b50851 0x31960db8461186a 0x319464288df11a5 0x328c230871d0586) (w 0x32243c348df836e 0x52414a862898cb 0x1184633c9d30cf2 0x1d643c08ca311be)))) (q (q (q (w 0x1e020dbc1b70f16 0x259c41e48df98ce 0x319e61a8abe907b 0x1e443448111189e) (w 0x31c20dbc461036e 0x2f9463a4c69986a 0x30d4219846118d2 0x2fdc3cc4be5836e)) (q (w 0x1e04636848697ef 0xc4c4ac83e11922 0x30ac48e4c698866 0x10cc615cc9b0a4a) (w 0x228e451871c98e3 0x100c2308c6918e2 0x18925f2cbe5036e 0x31a63ad8719126a))) (q (q (w 0x3184638ca59090d 0x1e02630c4610866 0x3184314871d126a 0x2f94227843308c2) (w 0x118462f4be5836e 0x1d6c62fc79706e2 0x256c33a4c618f02 0x10cc2308c7d8c4a)) (q (w 0x32264a28cb29903 0x1efc34187a70169 0x2bfc20b89450c6a 0x103c64085231912) (w 0x113c630843308c2 0x256e4ad8678816b 0x326422780b50c52 0x6dc219846118c2))))) (q (q (q (q (w 0x1d641e3878a816b 0x2d461a8ca698c3 0x10cc6448c0e9917 0x18d40a486829923) (w 0x30d46488c8a9937 0x2d605a8461036e 0xa2c41a829116bd 0x30ac4514c8b82c2)) (q (w 0x1c46458be5186a 0x11f4219845712b2 0x100c05a8c85082a 0x32043ad40b5836e) (w 0x251463b87be9147 0x256c3c04be598ea 0x228c5f284610c52 0x2d422784610866))) (q (q (w 0x51c40c48a3836e 0x329c6448c7c92b7 0x2d422788a3186a 0x2d60db843308c2) (w 0x2d605a8c6718b1 0x239a0dbccb10eb1 0x158442c48a3867a 0x258a473c857076e)) (q (w 0x21624b1c6551742 0x19ea5f2c85713a6 0x30ae3cb865511f6 0x1c7c32a81410cf5) (w 0x239c4164141917a 0x1e02633c14118b3 0x504633875914aa 0x31b44e94c6788c2)))) (q (q (q (w 0x1d643c08c6d8f16 0x1c9c302864898ef 0x21ac21084b89903 0x12962c884a3094a) (w 0x317c2308c9316d9 0x384081486b905a 0x53c3a74c5f819a 0x32546134c898eea)) (q (w 0x118463b846110d6 0x26a44d781bc90d7 0x11844b28493073e 0x26a423d49af816a) (w 0x31de4b28493073e 0x25942c08c5d11e1 0x19ec29280b508c2 0x14963c0886b0f3a))) (q (q (w 0x1d6246cc32511b1 0x11844d788f194aa 0x26be292886b0f76 0x9ac2aa89d30f6d) (w 0x118463b8c5b98b6 0x2b842984c5d816a 0x259424985811366 0x164459b84750662)) (q (w 0x14944d78c5d08ee 0x316a4d7c0b510d6 0x14964d7852508c2 0x25942498581113d) (w 0x149442c8c8912cb 0x149605a82a310d6 0x21ae3cb89630f01 0x3dc07a80b11805)))))) (q (q (q (q (q (w 0x205442d84b1085e 0x9fc17981ff0532 0x11ec54283990742 0x23ac5fd83ed07fa) (w 0x118429e857310d6 0x234c15180b50a4a 0x2d429288d90a7a 0xfb440a40f78282)) (q (w 0x132c18985ef0a62 0x2efc15180f71332 0x2d4292853d0ae6 0x14f446c88d281ef) (w 0xc1438f48159292 0x258e4e98c0e90d7 0x250433d49af9966 0x2db40db4b378f02))) (q (q (w 0x6de59b88f11282 0xa3c54e837516bd 0x20540db8b3714b2 0x3dc4a485ef07c2) (w 0x14f42b988eb08c2 0x1c7a07bc0b50a4a 0x175c40d41b78582 0x87403842c18846)) (q (w 0xbcc14c81ff102e 0x10b41fe8a8504fe 0x164444f84b30962 0x17be3da842c85e7) (w 0x14f447582f30ae5 0x236446982a30582 0xc4c44f42f38a7a 0xa8c17989990996)))) (q (q (q (w 0x149429e8573177e 0x234a179c0f7016a 0x1ed629e88d918ee 0x2cdc47889410e41) (w 0x296459b481587c2 0xdd4516828f102a 0x26641ad842d07c2 0x3dc16082f30f6a)) (q (w 0x14f45df857311d6 0x2d415184610a4a 0xbce5cd82aa81ef 0x29b21bac1d111f9) (w 0xcec4d9842f005e 0x2122292c50b0926 0x31cc1db882d0c0a 0x9345d647b590b2))) (q (q (w 0x25943dd48158276 0x259664c80b50546 0x10b2085c10b054d 0xcc41fe84290582) (w 0xc4c1cf84cb0962 0x2d7c54186d7162e 0x15cc4758c97051a 0x3dc4b2853d177e)) (q (w 0x1c6207bc0b50546 0x2a9c47a42a7905e 0xb06393872906e2 0x121415383c70a95) (w 0x250c29742a7890e 0x121618982c5181e 0x19ec08589771281 0x158c322410b8a7a))))) (q (q (q (q (w 0x42c50784868daf 0x42e15d844f0866 0x18a4329815114a9 0x2a1408587590f02) (w 0x2d429e840308c2 0x42e07b8965089e 0x211417689350e45 0x42c4cc87930c5e)) (q (w 0x10cc4b2844f0896 0x2d623080b501ee 0x3de190832308f1 0x2d61518c490169) (w 0x1daa085c30110a9 0x1d2438641518d5e 0xc8637e870b0e26 0x1e62f880790bed))) (q (q (w 0x1b6a317c0831141 0x1abe55387251142 0x1c8e13081d701d1 0x2812392cbc71641) (w 0x2b742f5482f895a 0xad439182b29143 0x24d60d38a2a8e47 0x17224a1cadd1919)) (q (w 0x53c3364965901e 0x21224bbc6f90e06 0x1c5433d4a05829e 0xbe238ac7950dce) (w 0xaca515c66704c2 0xbc4d94a2d925a 0x44c0be4a8394da 0x2db6256882f166f)))) (q (q (q (w 0x216442a8a0517c9 0x230a502c461105a 0x23dc0ba85d10b36 0xdc42cb83c7059a) (w 0x1c4c37c870d0e06 0x1a4437e870b0e0a 0x1d243cc42cd8956 0x1e7c382c7970d23)) (q (w 0x88c0eb8b5e978f 0x10b425f8029099a 0x316e2898347034e 0x109c0f180c902f9) (w 0x23ac25f852915d2 0xb7c5af81a3099a 0x316c5b68129025a 0x136a096c5130c36))) (q (q (w 0x316e3b587630f62 0x28b416d82df16bd 0xf84296852711d6 0x21aa096c461025a) (w 0x414112880d1286 0x1c8c0eb820b0482 0x69c5bc84cd16be 0x26b2516c4a316da)) (q (w 0x31a24d6c5130346 0x26b45af82df145a 0x106c1cf83a10c36 0x10cc22789d7082a) (w 0xb342518aff025a 0x1302096c4610a46 0x28b62898347034e 0x203c08981790561))))))) (q (q (q (q (q (q (w 0x20be256882f16db 0x307c4c7c513131d 0x28b4417812905be 0x1ad45248479065a) (w 0x148c23082cd025a 0x4b623e8a05016a 0xb3615a81cd18b5 0xac415a8115101d)) (q (w 0x10a425a8592983f 0x18940ad87f898bb 0x32263ad87190eca 0x102409d8487178d) (w 0x12340be81151917 0x44c51f4c8d8866 0x45459b4c91991a 0x2c7658e893a966f))) (q (q (w 0x118420b8c911911 0x275c1d0844f0c36 0x250c5e34c918946 0x41409280a9101a) (w 0x105c6448c8b08c2 0xd1c4ca8431004a 0x114c1d08c910012 0x3174219844f13ae)) (q (w 0x123419084a30c36 0x2d423e8a05025a 0x31fc319494388c2 0x118449649958f7e) (w 0x23ac0c78298925b 0x322e49682b298bb 0x322a5fbcbf70f3d 0xc844a183e10a5a)))) (q (q (q (w 0x32224a1c0b5091a 0x14a402885ef191a 0x5f407282610a5a 0x2cdc51f82b3056a) (w 0x12fc26682989917 0x164430d842d005e 0x2d42468321068e 0x31743334c8d80e2)) (q (w 0x1c4646852d0a4e 0x317605a848d0642 0x265652889951865 0x32366448c71178d) (w 0x105c6458c5d0866 0x1234190894300e2 0x2d423e8a05025a 0x2a94508494388c2))) (q (q (w 0x172415c88810be2 0x23ac29488bf038e 0x2d42468321082e 0x10cc2278c8c9423) (w 0x105c09581291422 0x250c16f82db16be 0x2d423e848d0642 0xc860968a0508c2)) (q (w 0x1c3438184f7082d 0x1bf438587130df2 0x454089869c89ef 0x2a5c0d882ce9287) (w 0x1a740ba81dd0ba2 0x250c51f82b5059a 0x1a6c3ae84ab0a46 0x32242cb88010ed6))))) (q (q (q (q (w 0x1d8c38c876b1492 0x2b6a166c6c30eca 0xb3623082cd0576 0x234234dc11516d9) (w 0xa5c59086c38a56 0x203c0ee8a971003 0x1a6c51f82b3056a 0x250e27b8a49065a)) (q (w 0x38c49686c30565 0x250c49989bb07c2 0x165c30846c389ee 0x301c0e1860b0c12) (w 0xae24a1c1cd00ae 0x1e2400c00f1002 0x73402b81c31286 0x29244b280111002))) (q (q (w 0x1e616f82bb082e 0x2c52f84cd0979 0x4ac03c8007068e 0xb34361812905be) (w 0x29241d08399065a 0x4203cc46109ee 0x1a6c4b2412b8bda 0x14ac49685c88387)) (q (w 0x2344017842d07c2 0xb3627b83470982 0xb344b281290385 0x164403888850256) (w 0x13dc524832d00f2 0x18ac0a385a080f3 0x31c4094c71f0cf6 0x113c2198417059b)))) (q (q (q (w 0xc8435a847900f2 0x2d42308a05025a 0x254425f407988fa 0x144c4178347034e) (w 0x4b415d8bee825b 0x4b63c5878909e2 0x1e04096893b0d8d 0x1c743c4878b09e2)) (q (w 0x1e43ac87910e02 0x1e623e80b508c2 0x22340ee8aaf11b5 0xb5c34d8965056a) (w 0x1a4c02481d2825b 0x28b42e883ed0b5a 0x5d40f986b512b2 0x165c47b84dd091a))) (q (q (w 0x1c4c386837109e2 0x148c23086fd0e16 0x12fa024c20d0956 0x20bc1a381a712e2) (w 0x126289804905ae 0x20b4096813b17c9 0x3214024830708c2 0x4b623e8079016a)) (q (w 0x10c420180e308ad 0xf8449641759266 0x5d6642834702ea 0x7dc1858161053d) (w 0xacc0f682610312 0x1c16b8175056a 0x321402480b5060e 0x4b405a807908fa)))))) (q (q (q (q (q (w 0x7041508a2a82eb 0xa840f641d38616 0x12940e98125056a 0x4b4003817500e2) (w 0x3214024830705ae 0x2cac03c847d016a 0x2fc448785f48093 0xdc42cb82bb0cda)) (q (w 0x1bf43d988f4825b 0x1c0c1b8812d082e 0x1bf438587130e1a 0x49441a8b0c825b) (w 0xa4c41784a50e46 0x1daa0bac2d715fe 0x1f4c12e41d3995e 0x74c60181f38f32))) (q (q (w 0x984204813b02c6 0x28fc15981cd00a2 0xb5c34d81c3056a 0x2c320e1c417052a) (w 0x5240e9816303d6 0x1d6c3af86750c4a 0x7340f941d3852a 0xb5c0928163056a)) (q (w 0x7dc63d82b483e7 0x1e5c0f9830b161a 0x7ce16b84610f26 0x118409d81631805) (w 0x4145ec82b484bb 0x7cc12e830b132a 0x11840e1800703a6 0x5d420b829505ae)))) (q (q (q (w 0x1e2a096c461025a 0x4b43ac817591be 0x2d423080790092 0x320c336404988fa) (w 0x1c3437e84610df2 0x158c36c40798e06 0x14ac469412d8e12 0x24e424241c3926e)) (q (w 0xb1455f8cb309e2 0xc2a0e9c4610092 0x74c63241f3824a 0x2d418340498092) (w 0x89415d8ad083a7 0xe4c429425d8602 0x100c49b4321873e 0x3284024440987fa))) (q (q (w 0xcb41978478890b 0x30d405a812c89ef 0x1aa455f45978092 0x234c0e183e10a6e) (w 0x67437845ad926e 0x113c16645c98f6e 0x105c23085ad0866 0x56e0ad89d2859b)) (q (w 0x165c19082cd0909 0x321461a840908f2 0x18bc34142cd8092 0x274a2d6c7b70de2) (w 0x77c58545d18e22 0xfb42a082b102f2 0x270c49b88d30386 0x31f43ad417985ae))))) (q (q (q (q (w 0x8945b887d28387 0x70c65989450e2a 0x5e421981c385ae 0xd242cb8295082e) (w 0x121423e8461059a 0x13dc0248c35190a 0x101c30d8b0882f3 0x101c46942cd87fa)) (q (w 0x13dc642847913ae 0x16b42e88ca6880f 0x105c0e68c0f0d5e 0xe4c19084e900e2) (w 0x11840968407073e 0x12461a8485016a 0x2d7a27bc1790b22 0x10cc46985410526))) (q (q (w 0x139427f84170386 0x101c1cf83930642 0x164427b8597052a 0x121423e846102f2) (w 0x1260248c35190a 0x1e043ac846118d9 0x118424281750092 0x19b2024c0490eb2)) (q (w 0x158c38441758c0a 0x5d60ba86fc82f3 0x1c2a0e1cc7f0c3d 0x2d4323870102ea) (w 0x275c3f6817882eb 0x14f40ba84771332 0x1b64383804903a6 0x1e20bac0b50e06)))) (q (q (q (w 0x50c5514079816a 0x1bf423086470cda 0x14920bcc0b50e06 0x3cc09741d39676) (w 0x2c4053881300aa 0x1a4c0328215044a 0x5342fa804118be 0x58422688a313a6)) (q (w 0x19b43d98c7f0c3e 0x1c340e98709033a 0x1bf42308349082e 0x11dc38181750db2) (w 0xbb405a87071332 0x5d6024807902f2 0x70a0cec14d15b9 0x6742fa8bf100e2))) (q (q (w 0xbb40ba866d0e1a 0x124230807902f2 0x1e605a87030dfa 0x12205ac843101d) (w 0x5e63dd817598ee 0x1e620e1c25d0609 0x9aa0aac65f02aa 0x11844168bf90ab2)) (q (w 0x105c5b78aff082e 0x1e720e9c7bb15fe 0x53c335425d985e 0x156412e426b8dce) (w 0x74e42a81d304d6 0x2c0eb83dd0b99 0x28b45bc84cf014a 0xb8c422882f034e)))))))) (q (q (q (q (q (q (q (w 0x1c43ed8bf88643 0x26643dd8321082e 0x12417181d3108a 0x101e230807918ce) (w 0x28844de81a10015 0x20bc19080890626 0x68617188450b22 0x12163888c6f0cf5)) (q (w 0x101c40681a100e2 0xb8c0e988451332 0x6860248c6700f2 0x3a4122880d0609) (w 0x2b44158822504c2 0x17e2203c2e303ca 0x105c038848517ca 0x11840d08211080e))) (q (q (w 0xb8c0e988450b22 0x21540248c6700f2 0xb6415088ba8343 0x1f6c615878083a7) (w 0x74c2a288db0276 0x1d6a203c2d9105a 0x1ed452a87811856 0xaa42f14485905a)) (q (w 0x121409d813f0553 0x1e40d08461080e 0x5e60bc84078092 0x3941b288c70979) (w 0x14a42958bd30e4a 0x236c0928a3f0566 0x164c16c81d30a8a 0x7dc60f43658676)))) (q (q (q (w 0x584451830b0bc6 0x21144cc847706ca 0x2894653436585b2 0x5e41b287ba890b) (w 0xd9603c80490342 0x164c1b2850b0f75 0xc8619087ba86cb 0xcec18e8a830859)) (q (w 0x14a419084850b22 0x4ec0b189c10a56 0x118405281d311b6 0x2114203899906ca) (w 0x12403c81a105b2 0x1c441a85e283a7 0x1e420381d302c2 0x74e1b280490342))) (q (q (w 0xc7629484e11749 0x2b44130824301d1 0xb6442281e5128e 0x26f427082568643) (w 0xb644a389c111b6 0xda40df803484af 0x160429784150846 0xf6c04a831d01ce)) (q (w 0xf40928163136e 0x203c07488db067a 0x266423b825704c2 0xc8416c89c3108a) (w 0x16440e981790422 0x12403c81a106ca 0x5e4108832100e2 0x1241b2859103a6))))) (q (q (q (q (w 0x243a01ec1a100f2 0x273433d417986e2 0x1e043cb87990c06 0x74e63482a70343) (w 0x7040e981c70161 0x10cc22780e902d2 0xb8419683990742 0x2924542847b11a6)) (q (w 0x164c1898af91352 0x14f403c846115fe 0x74e024803d11b2 0x300a12bc4030599) (w 0x322405881a102a6 0x5a420b88bf038e 0x2e640ad861882a7 0xb7456c8bf50fb2))) (q (q (w 0xe641d0815305c2 0x95c542847b05c2 0xf429e807908c2 0x2a120adc1d30092) (w 0xc4c204885b12be 0x12401e853d00f2 0x2d7c5ae41d391b2 0xff454282e1059b)) (q (w 0x23ac14781d317f6 0x1e40ad844f177e 0x56e024803d0a7a 0x14bc18989ad02a5) (w 0x172c47584150836 0xb7417083990742 0x118412b8a8508f6 0x2b420a9cc0d0a7a)))) (q (q (q (w 0xb840eb8b170406 0xa3c03888eb0b96 0x16446068153089e 0xf429e807902b6) (w 0x55c18141538092 0x2c415385f10e3e 0x113c0b481c1038e 0xe845af88eb0866)) (q (w 0xaec16e82e10732 0x23642048a8508f6 0x1e42308349082e 0x54c54e81750a7a) (w 0x206a0abc049007a 0x172c15688eb082a 0xb74170839309d2 0x14f4542847b0b0a))) (q (q (w 0x100c469415b8b22 0x128c0ab88d902b6 0x1e40a98175153a 0x54e024803d0a7a) (w 0xff42f785c701c9 0x293446c8a8511a6 0xa3414a89eb136e 0x21141cf89d711d6)) (q (w 0x1e40a982d9174a 0x54e024803d0a7a 0x3d40bd8115025d 0x55e54688a301e6) (w 0x55c2c88ad100e1 0x82442d88d104ca 0x22ec5048aef0626 0x21144eb85730996)))))) (q (q (q (q (q (w 0x2d7a0abc53d05c6 0x2a7427e84e115ce 0x14f423b84d102ae 0x55e17188451332) (w 0x27ac50481f3136d 0x13440ab828d02e6 0xb8c36488451332 0x14f40a9847708ea)) (q (w 0xf60248079007a 0x12638c8a1f0ec9 0x1a3a03cc4570859 0x3400980170ab2) (w 0x3dc297853d0ea2 0xf601e831b0632 0x3de2ac855f0f99 0x3dc37985530de9))) (q (q (w 0x16445be85a682a7 0x56e082845e82af 0x23aa0b9c31b17f9 0x8c1b441758a7e) (w 0xac0d64023805a 0xa4c1468aca83a7 0x61e426818683e7 0x10bc07289270115)) (q (w 0x2ef41a0848112aa 0x245c3c642578f72 0x95e4f182570866 0x198412b89d30ecd) (w 0x4ec0b181650f36 0x135c58987c084af 0x84c28f84c3032e 0x1ee44fb8bbc8427)))) (q (q (q (w 0x12046288c40854f 0xc7614a80f68607 0x1fe4190c14f0f35 0x1ee428986d30f8e) (w 0xcb6342831d0e56 0xa9c3068b631159 0xe861e3879a86cb 0x1f1a203c8650601)) (q (w 0x115e36984098ff2 0x1d9c3c684670875 0x194098443b854e 0x10ee21d879a88eb) (w 0xcb407b8c431341 0x1c3a242cbbd0f72 0x76c10889e912c2 0x1214038878d11b2))) (q (q (w 0x278c14785810b76 0x268426584950ae6 0x1ee414b832d0f5a 0x3dc227843b0f9e) (w 0x2baa108c461177a 0x16ec203848583ae 0x1cac3d68071051e 0x10ec3e78297063a)) (q (w 0x2bfc3dc44bd81ee 0x1f3c1088999097a 0x115c3a687ad0876 0x101a108c31d0e56) (w 0xa142dd82f105c2 0xa163d6858d0b0e 0xa5c108831d0e56 0x101e07b843b0f9e))))) (q (q (q (q (w 0x1d3420385010ea5 0xa5c14785bb0422 0x1eb407b843b0f9e 0x125427e8284880f) (w 0x1cac19684071342 0xa3c2dd8211063a 0x1ee421d87cf052e 0x8463d680f7177a)) (q (w 0x1cac108832113c5 0x51c2044211863a 0x16f2142c2110c6e 0x253a18ec43d0882) (w 0x279c2dd81e5092a 0x1f3c3878661071a 0xb3c13882bd0596 0xaec245831d0b36))) (q (q (w 0x1eac3d6823b176a 0x51c07b86b10e96 0x105c28982110c6e 0x1e6c1e387b9050a) (w 0xc141c382a70ece 0xb2e1088637028e 0x16ea190c1470609 0x7940eb8495131e)) (q (w 0x9c415e870f13ce 0xc745da859b0576 0xa1420b87b90d62 0x18dc3cd87ad0642) (w 0x1eac3a580f70422 0x271c40c870e865b 0xcec19885470f9e 0x253c4d688eb092a)))) (q (q (q (w 0x1eb44eb87b90a26 0x101e5de874d01ee 0x10261678bd10911 0x170c4e9838b003d) (w 0x1214387401f878e 0x10243e782bd0b76 0x105c5da82bb080e 0x9c411283c7050a)) (q (w 0x51c11d801f0b36 0x1eb419086b10aca 0x84431b879b0f8e 0x1d2c2b182a70ece) (w 0xb2c220832d0f56 0x1f1c10886370f36 0x1d9c3e383c70916 0x84431b8147054e))) (q (q (w 0xa6200fc9e30f36 0xcac1ec42718506 0xaf61af88cf050b 0xd8a165c2a707b1) (w 0x20c20b8abb126a 0x962196c60d00e6 0x16d42d185c50b82 0x122c23784670882)) (q (w 0x27cc1d683ab13a6 0x18fc12b42598292 0x144c196436382c6 0x964041841706c6) (w 0xb2c1c3839d0f36 0xf041af82bd0986 0x158c3a587ab0f5a 0x18dc15387670aca))))))) (q (q (q (q (q (q (w 0x18344f187c70422 0x1cac3dc80f70526 0x7ca12cc7cf003e 0x144c55d893510f2) (w 0x1eb40398083082e 0x274215ec60d0e56 0x16ea165c9011486 0xb2c5a3832d851a)) (q (w 0x3dc14982110f5a 0xb2c124832c8597 0x183407b82930f5a 0xd8c3cd42cb8e56) (w 0x1f1c3e782590596 0x966306801f0e56 0x58c12b83d30f35 0x95e00f872b0f8e))) (q (q (w 0x132448384d70fa9 0x2eec10b822d0452 0x2aec41b81f28453 0x8411484170a26) (w 0x17542ed85c1066a 0x10f422085b70b46 0xeac4e9848b0716 0xaf43cd8149075a)) (q (w 0x9642ba82570742 0x1d2c3d587ad0526 0x15942ac80f70ac6 0x18dc15387670f72) (w 0x7c39587c70422 0x1e6a010c60d13c6 0x1d9c01084331226 0x1f1c1088637054e)))) (q (q (q (w 0x8dc031402193c6 0x400e809f013a 0x168c2ce85c1066a 0x10f4220838b0b7a) (w 0x59c24589d3023e 0x18dc3a587ab0f36 0xcb2000c3cb0136 0x274c5f58661106a)) (q (w 0x1eb44d6879b0002 0x1ee42b280f70ac6 0x5141d683330756 0xf2c03b82110c6e) (w 0x7c39587c70042 0x6153876713c6 0x8cc1b282131775 0xeac19980010da6))) (q (q (w 0x26c03b83cb075a 0x1d9c3dc87c70042 0x637989e3054e 0x761fa84110621) (w 0xf34244838f0a3d 0x8604183ac803f 0x26e1e184650911 0x10aa04ec4671745)) (q (w 0xeb204fcc210902 0x2a3426940f7878e 0x1606c800483e7 0x2c206cc481176d) (w 0x27a2108c10308a6 0x21c1eb42138736 0x8de0078b428453 0x1b409880fb0161))))) (q (q (q (q (w 0x96604183ae84af 0x2882153c0931165 0x28e461142bd810a 0x1cbc236871c8597) (w 0x9fc2c5432d8c92 0x2c535435f8a92 0x2ec433d43638022 0x2a5a1b2c6030f2e)) (q (w 0x279a1c3c297051e 0x30f439b438b95ce 0xe86088845e871f 0xf2e38f8bb50c55) (w 0xf4e272839101cd 0xf5e2c88ac10441 0x101e277885d0f61 0x2c2204c5910bb1))) (q (q (w 0xb5c5f8403b8076 0x1bfc13084968877 0x11b61488b5888af 0xa44313813d0ced) (w 0xa343be413d8ca2 0xc2c16b813c890b 0x7ac24286a10496 0x4f60c0813b009a)) (q (w 0x1c6a0c0c2d70569 0x17fc33b814b17da 0x51433b414b827a 0x4f42ff814b0c4e) (w 0x2145c88820827b 0x52e5818c54828b 0x19d433d81070d05 0x239c59541078c7a)))) (q (q (q (w 0x1ddc2b286ee890b 0x12c62588572892f 0x13c43bf82e1162d 0x4f418244bd89de) (w 0x135e1e88488899f 0x12f43bf8b330d41 0x147425ec4ef09e2 0x13de26184cd0ef2)) (q (w 0x75c16a823f15a1 0x1cdc28982690a4b 0x133c149871a84d3 0x259c2ff4581900e) (w 0x1de448b865108fe 0x2ab4219813d0ede 0x1c6c14685810d42 0x1dba23fc807099e))) (q (q (w 0x12f43ab851f078e 0x16162c987790a22 0x7343bc84bd09b5 0x275424685290562) (w 0x11fc2b985850b22 0x9a42c086a105aa 0x2ef4267871b051a 0x13406e88070dc6)) (q (w 0xb54350447f8cee 0xa34134458185a6 0x37427b847e8b0b 0x1343718bbd100e) (w 0x77c204833088ff 0x1cdc4ea86a10996 0x9a428589490ee6 0x134267871b1492)))))) (q (q (q (q (q (w 0x3742498aa10a7e 0x1b8c5de847f0eee 0x133c38d8293100e 0x2fcc38d4269900e) (w 0x9a420b87790462 0x21845ef8ab28813 0x8841d9802d11c6 0x26b424b848d039a)) (q (w 0x2f744c78a4b0932 0x1334204851315fe 0x201c06e818b0312 0x9a411286e3177a) (w 0x9c61388572805b 0x98413f8a03030d 0x2d2c55641878a82 0x194442e8ab3092e))) (q (q (w 0xaec16f820705c2 0x1a840eb8a21028a 0x8f42ff8935030e 0x144c13482250e6e) (w 0x2ef401685850e36 0x13406e88070dc6 0x77c52641458ef2 0x24c405541878d32)) (q (w 0x2374105805509de 0x72c41081dd00ce 0x9d455940678986 0x110440b8519079a) (w 0x11a448b82b50912 0x19c0038aad022e 0x1cd43b8856d030e 0x2ef42af8559027a)))) (q (q (q (w 0x19dc01685810dc6 0xa5431389670ca2 0x1343b78807044a 0x8c438d82330bfe) (w 0x19e0a2841704d2 0x22920c3c9170ed9 0x21842b98ab30a6e 0x27545ab8497097a)) (q (w 0x61c219802d00ce 0x259c32888070ede 0x17fc118871b0cee 0x51420b82690466) (w 0x37402686e3177a 0x11cc0ea877e80cf 0x14443ab89d308c2 0x259c328876f00ce))) (q (q (w 0x8cc38d85ff0b02 0x37409e804d0462 0x9a43718bbd100e 0x1de40a28417005a) (w 0x1c6a016c02d0d42 0xb43bc8231051a 0x201c1348145082e 0x19e06283ee805b)) (q (w 0x81c3348203138d 0x87c0e9821c828b 0x80c58b838a830f 0x69c43b41d383ee) (w 0x9e60c7827884d3 0x22442998a0315d9 0x19e1fe80668717 0x85410b8b83107d))))) (q (q (q (q (w 0x10d421b85bc8767 0x10de0e089848813 0x17c1df44738616 0x12f614987d888ff) (w 0x16fa267c4930889 0x1c7a27bc113022a 0x1d464e45198b06 0x160e1c889aa8b03)) (q (w 0x228a2c2c15f1661 0x6e43fb4597864a 0x16de0f2850f043e 0x4ba2e1c0c31839) (w 0x23d43b545cb8226 0x52431845cd8f3e 0x14622e8c67f0f2a 0x51e315867b028e))) (q (q (w 0x27cc34445d994b2 0x176e34086750d06 0x7b605581fb03d9 0xad2109c3910425) (w 0xdf44f445ed80a2 0x17be59c867a86fb 0x504406811508e9 0x2d343cc45ff8276)) (q (w 0x2c74344460d8a9a 0x1a0c33a867b0cde 0x4ec053880c8c63 0x23141bf84948c6f) (w 0x229c548463f94f6 0x1352328c59103d2 0x27fc01e44d583ca 0xf1c3e546618b22)))) (q (q (q (w 0x19de24486698ed6 0x104c1d646858afa 0x1a6e233887a8827 0x116c27885c50095) (w 0x104413a85b508b2 0x274c1e683cf086a 0x155c2ae8489090e 0x119c2b286e90dba)) (q (w 0x12e2b286e70de2 0x105c2f985131441 0x1046039808300ee 0xc5e18a8317077d) (w 0x10d61df83910779 0xd963cc87d306c9 0x16d63cc87d30429 0xcb22e2c53d1411))) (q (q (w 0x2ed4312432d8602 0x1aa625389ea8d43 0x14ba052c2e70149 0x19845a442e78a7a) (w 0x1b0e28a8a308d63 0x8da363c5131269 0x14442d542378026 0x1b262898a368b57)) (q (w 0x2e0a369cc3d14bd 0x51426a46e38546 0x13562408c40828b 0xb2a0cac19506c5) (w 0x31c04f42cb8a2a 0x74e0ff81d2813f 0x165a12bc15f04ad 0x2fc04f43298652))))))))) (q (q (q (q (q (q (q (q (w 0x184411e87ca813f 0xe2a1b1c2250d8e 0xb745af438b85b2 0x1bce2c5859785c2) (w 0x4e412280d11309 0x40a37ac15f014e 0x1b4a37fc06d0fc6 0x2a4c1a0800717aa)) (q (w 0x2992383c7ef14f6 0xf42c3470f858e 0x129e25484a70f5a 0x12a611f88b30615) (w 0x293a2c3c2251015 0x42388c2d9108a 0x93e2c8824f167e 0x2c6238aca5d082d))) (q (q (w 0x247438f471b847e 0x14ca395c72f0e3a 0x10e448e45d78bae 0x1d3628a8bd68e97) (w 0x15f23a8cc810e31 0x2a0416482550942 0x1b941e18443087a 0x1ce43ac86290ca6)) (q (w 0x314c03f425586a6 0x313c244848704aa 0x2e6c439852318ea 0x283c604862a84ab) (w 0xd4c12a8c5686a7 0x1d4e50a86868943 0x1204507846917b5 0x1d5e33c867b0c7a)))) (q (q (q (w 0x1d9e3ab8353090d 0x16de58788ab0b6d 0x2bcc2678bc115a9 0x124c12781db028a) (w 0x50c41a865c8edb 0x2c3a32ec13b18d6 0x1424073476f8ca2 0x1dde32882668ee3)) (q (w 0x1cfc1f58381001e 0xfae19584811352 0x14240fe87770889 0xcac24080e71352) (w 0x1cfc1f5809f0b22 0x1a221f5c405064e 0x185433c867b0ea6 0x169c5f38ad08a13))) (q (q (w 0x1eea2d3c1e30b22 0x72414d475393de 0x1cfc2c88ae10976 0x15a23bbc75313de) (w 0x4e23bccb2b08ce 0x46608e8119009e 0x24a3bec8390265 0x1f6a3bfcac1048e)) (q (w 0x12843ab478d975a 0x2cbc17c44a18902 0x16443c684a112ce 0x15c23c6c32f0902) (w 0x16443bc878d044e 0x26a43a983eb13de 0xf9c3bb8a630012 0xaec2be85688ae3))))) (q (q (q (q (w 0x2caa3c6c165049a 0x1e3409f879b98b2 0x58441a478d80e2 0x1eac439878c8f57) (w 0x7bc525478d80e2 0x1c43bf878d05f2 0x298c004800f0ae2 0xcbc24085910eee)) (q (w 0x14bc29b89ef1352 0x21643a983eb07ce 0x27bc42c41ef93de 0xfae168885485f3) (w 0x2b444178ac3076e 0x16442b48be30576 0x2cac40781e304ca 0x27bc191832f145a))) (q (q (w 0x1d4c1f3852f0a6e 0xbe44d4873f03de 0x283c16b88da8647 0x18822b8c13b14b2) (w 0x248c42a473f9362 0x15c43ed473f8e7e 0xbe419180710ef2 0x12044d489ef03de)) (q (w 0x68c0958a8883df 0x203c21084c114da 0x12042c88bc312b2 0xbe62b884a503de) (w 0x1b240e288670169 0x164435e40b58346 0x15c424087da8647 0xcc42db8a728d7b)))) (q (q (q (w 0x16445788323049e 0x16de25281ef0902 0x14ac19d89fd0859 0x19842c888e90662) (w 0x15645114753894a 0x30443e144438886 0x110c34387690f1e 0x189460c86348eef)) (q (w 0x20ba3bcc6290c66 0x11a4331877f85c6 0x1ddc20b84430f1e 0xc943f583330ef2) (w 0x129424085910ea6 0x7bc2db826501ca 0xbe635e82f90ae2 0xc7c18c831500f1))) (q (q (w 0x99407281ef05f2 0x5cc2b5842c80f3 0x164418c831506da 0x29b4292829885f3) (w 0x129444280e90b22 0x16de13280e505f2 0x15b44ea852504e1 0x16dc20d84210a5e)) (q (w 0x1e444280e905f2 0x994252859101ca 0xbe60218c3080f3 0x109c095840b057a) (w 0xdb425c8295101e 0x113c2c889a100e2 0x15b4252888501d2 0xbe21b6c0790a5e)))))) (q (q (q (q (q (w 0x149409582bd04f6 0xdb418c8423101e 0x22144d0844f01d2 0x1c425281ef0b22) (w 0x1494570427b80f2 0x1c42c8801302ae 0x2ecc40742f981d2 0x1e4252859105f2)) (q (w 0x1e403880b504f6 0x71452540798b22 0xaf40d040b58d92 0x78c05a80e9028a) (w 0x1d6c252859100e2 0x99403c86a70902 0x14940e1871e828b 0xc8c3cb41a18e7a))) (q (q (w 0xcec1d783311742 0x105c53680830666 0x4ac0ee83530342 0x12940f7859101d2) (w 0x1a9c240875b0e7a 0x1e433d814504ca 0x5144428858828b 0x36c144407980f2)) (q (w 0x51633d86e70c56 0x68606d82530511 0x70e03582df026d 0x164426081970341) (w 0x78e03580aa8343 0xf2430285f30c8a 0x133c06f86ef0782 0x85410b8225039a)))) (q (q (q (w 0x1b8420886e50dc2 0x13040cb84810342 0x78c2f341a18b22 0xeac48686130782) (w 0x133c31983710c0a 0x85410b8225039a 0x68431486250106 0x5140138a93000e)) (q (w 0x65c25281a501d2 0x105c2c883470982 0x94c03c8a2d00e2 0x7542ed41a18902) (w 0x6f416f84c31092 0x3a40a281a10eae 0x12e42608197034a 0x1e4516834700e2))) (q (q (w 0x1984240859104a6 0x288420b4079894a 0x2b7c08286b2828b 0x1e444f9878a8343) (w 0x116a0d0c4c30342 0x4140d087890df6 0x2c443b541a195be 0x216c0d081a58eb2)) (q (w 0x108425c8adf020a 0x120429a83e10b22 0xb845ad858c8343 0x229c0ef84ce837b) (w 0x1acc3cb41e38b22 0x78c0d087810eb6 0x2b7c08281bd0aa2 0x12e426081bf16c2))))) (q (q (q (q (w 0x14d429883e10842 0x1984240859100f2 0x184203cc4a503de 0x6862fa85f70d56) (w 0x78e3368c630d11 0x14c213dcba108bd 0x14d421084b90ada 0x44413d42f98b22)) (q (w 0x19ec3c087030f2e 0xc8e08886b284f7 0xedc17889f90b19 0x20b442b864d08d2) (w 0x120413d8b2b18e6 0x6fc5b084c307c2 0x164421084b90982 0x13f444d858c84f7))) (q (q (w 0xbe456a827b0eda 0x12e426081bf16c2 0x12042c885350842 0x9ee03c84a50cc2) (w 0x12ea17cc0791402 0xbac2c6436d8ada 0x724074829b0a02 0x16444d984bb0662)) (q (w 0x312425281ef0cc2 0x14bc29e827b00f2 0x2f2c57043af85f2 0x1d4c280858d044e) (w 0x89c07481a915e6 0x7bc330853d075e 0x24624852f094a 0x1e417c8a63017e)))) (q (q (q (w 0x21cc250422784f6 0x82a205c2e9075f 0x28604982190142 0x21cc3ab82f318a9) (w 0x87c0e681fb026e 0x120433085910142 0x82409b83ae8143 0x8fc205830b0142)) (q (w 0x2860d486610532 0x41c62a8a8717c1 0xa9a10cc8730282 0x1bc3be813702be) (w 0x164405082950432 0x2860d486610902 0x6a405081db099d 0x3a4198836d0902))) (q (q (w 0x89c4ac88851342 0x240078b410176 0xbe42978c4914c6 0x129403c827b04a6) (w 0x296203cc1ef0b22 0xa4c0a340a18526 0x18bc37340a18142 0x51e33d875b0f2a)) (q (w 0x61a113c481181d 0x28413dc24f03b6 0x164413d42a78b22 0x1c3461b872884f7) (w 0x181a179c7cb0f16 0xe5c27242f99952 0x2e021b6c5910746 0x30021d1c591086e))))))) (q (q (q (q (q (q (w 0x2cfc1d1440b8866 0x32ca1d1c4810b22 0x27c29a4411878e 0x4dc3bd442787da) (w 0xdb421380d5023a 0x329c2088771064a 0xa4c15382f5044e 0x2d440f3856f052e)) (q (w 0x1dbc1d1827b0312 0x7bc33084810b22 0x16b2153caa100f2 0x120411386af0ff2) (w 0x2d440e682930142 0x1c403c85910312 0x89a1d1c2a7082e 0x20c607443791ea))) (q (q (w 0x32cc3ab84a5886e 0x2432580d5026e 0x1e40f786610902 0x102a25cc41700e2) (w 0x6140558427175a 0xc9425c8099008a 0x1b441e980e706d6 0x7ec0fe81471892)) (q (w 0x77c0fb81f903c2 0x1c403c8591039a 0x266240824f082e 0x1d5c65984a5194d) (w 0x14c10380d5026e 0x139c00788a706d6 0x93c04c844509da 0xa9c03884170746)))) (q (q (q (w 0x164403c81ef0cc2 0x4dc54440998902 0x51c3b8857106da 0x7340ef82af01aa) (w 0x111448a8071082e 0x22bc1f686510ede 0x26456a855112b2 0x7bc33084810b22)) (q (w 0x19dc3cf409980f2 0x18bc2d840e78af2 0x78634785b90d3a 0x93e1f682650a69) (w 0x1fd2153c2f30f31 0x15408e42af86d2 0x22640ec822285e7 0x1c4c19187c486db))) (q (q (w 0xc8e3b586890f22 0x1e243858c370e4d 0x30dc34943a38d02 0x208c35285b10d2e) (w 0x1c621e9c0850d4e 0x1c74397846713a6 0x203443583050e52 0x2884112840b8902)) (q (w 0x1644459852515a6 0x9041ed82ae888b 0x12960c882010406 0x41c62a8489036d) (w 0xf041ed86f510e6 0x7f40fd8637055e 0x6440c484a5030e 0x6de0c482711166))))) (q (q (q (q (w 0x6dc4b3877b194d 0xf041ed80a70276 0x61c0fe81fb055e 0x19842408591094a) (w 0x10542b681910312 0x22bc2a8800914c6 0x12040038385088a 0x26400680270066)) (q (w 0x6ac0d6802b03de 0x3192013c18900f2 0x119c632403382f2 0x16441b641798646) (w 0x1cc5528417036f 0x1bec46b8abe86db 0x1e46538cb30912 0x329a222c4c30132))) (q (q (w 0x12e603c84330916 0x259c1b683ad044d 0x62414c83af0902 0x8640af809286db) (w 0x1c414a8103036e 0x10b4199835d06da 0x3c05f84b9013e 0x14d453180bb0012)) (q (w 0x26403c848107c2 0x7bc4578551004e 0x24c0078a62813f 0xf6c1b480230842) (w 0x8e24080fd02be 0xe1207ecb4105e5 0x2241e9436d80b2 0x1bc21383a507b6)))) (q (q (q (w 0xebe3308481064a 0xda45d3808907b5 0x3345318421094a 0xcc4011877d01f2) (w 0x1e43308591075e 0xf742278c490322 0x1c40db836d01fa 0x15b42408099004e)) (q (w 0x7bc4578551052a 0x154424082950432 0x8e04c81ef115e 0x39e073868517ed) (w 0x41c62a8be110c6 0x264240814110e6 0x128207cc8af0a6e 0x26443980f9052a))) (q (q (w 0x3e60f788af0aa2 0x89c10cc9d3194d 0x259c03c8bad1966 0x22bc2a8829501f2) (w 0x27c0bc43af83de 0x89c6538c170792 0x120404c8079075e 0xa5407c8967175a)) (q (w 0x27e0f788af0aa2 0x5e6004800f0125 0xebe0b6877d01aa 0xfb409b80bb0a69) (w 0x22410e83d303f2 0x19842c8824100d6 0x153422243d381fa 0xf4c01183ae8843)))))) (q (q (q (q (q (w 0x26401381b701fa 0x19840f780f9013e 0x2ec61c40238902 0x108413841b781aa) (w 0x1df45a08a63082a 0x1204406816d194e 0x15440c480790cc2 0x6dc04f80f9115e)) (q (w 0xebe0f7802300e2 0x32cc22283c70349 0xd84054813b194e 0x105413881cb09a6) (w 0x2d0407e8a6307c2 0x1e424081050c96 0x8c038809f0312 0x1ac0f788af0aa2))) (q (q (w 0x9c207ec0f9075e 0x1241e384450972 0x4ec15d8ca71966 0x1ac07e877d026e) (w 0x1c420b81b7075e 0x154407c809f0046 0x7bc3308481115e 0x5a2011c18900f2)) (q (w 0x303a024c16d0386 0x258c0a3409f878e 0x105c09b887316ca 0xb540e681d703f6) (w 0x120409d804911ba 0x8c04c80790cc2 0x11ca024c1ef036e 0x3e60c888dd05aa)))) (q (q (q (w 0xe942a6803b0661 0xe14244800d0782 0x7ec0ee81e1028e 0xad420b81cd03ee) (w 0x21cc0c881890e46 0x12241e5403b86a6 0x3f404f8b6481fb 0x3e401d82bb0796)) (q (w 0x1794439875706a6 0x1984240858f0092 0x8c127809900f2 0x319201dc1ef036e) (w 0x89c1d582c506e2 0x105c0eb82228093 0x1e4204fc073154a 0x20c0a240f98772))) (q (q (w 0x329a04fc073013e 0x3f62408c0f0822 0x51633c85ef1865 0x3f4024809f181d) (w 0x164401d8105028a 0x9c04c80790902 0x90420540278046 0x75c0c38225047e)) (q (w 0x624011802700e2 0x2d4a011c0790b22 0x1e043ad879717ee 0x1f2c07c85cc804f) (w 0x158c5d7403b8ed6 0x158c34740499452 0x210c044809f8b72 0x32ca07ec2450442))))) (q (q (q (q (w 0x1b940418371086e 0xb142408c0f0cd6 0xdc447a8cb2828b 0x158c33f87870106) (w 0x105c60782c5028a 0x8c024824f01fa 0x164424080790132 0xbe40198ab881fb)) (q (w 0x120407e82c5181e 0x1e4653809900f2 0xcc0dd80488067 0x282019c02300f2) (w 0x1b343ec4049852e 0x2863d286b912da 0x2afc60789ed18c9 0x28402480fd9966))) (q (q (w 0xa4c38f40a18902 0x1c0c3cc898b0586 0x2845d5879f0f2e 0x5160388bac8143) (w 0x22bc29b80a10aa1 0x7bc04c80230066 0x81c074402380f2 0xce42d81d511c2)) (q (w 0x26609d81350281 0x1cb203cc0790f75 0x105447540a184ba 0x198429e82e70066) (w 0x12042918023094e 0x4c2d3402380f2 0xa7a019c1170b8e 0x5b409c407980e2)))) (q (q (q (w 0x2d344ae40d581aa 0x149414d41478c06 0x8c5af831b0b22 0x2b8c639407980f2) (w 0x5a65958569105a 0x15a4416874918e5 0x305a0b6c8571656 0xdc424485ef12ba)) (q (w 0x1e44461878a834b 0x6720dbc80d034a 0x6dc34088b50df6 0x1d920dbc22504ca) (w 0x6dc3b584070a3e 0x894189822f0a9a 0x3520dbcb5f0482 0xc9419588d3089e))) (q (q (w 0x46c019805d0702 0x90410081b70926 0x12042c88ad30a4a 0x1bcc1328b5f0636) (w 0xad433080230a52 0xe5c1c0403380f2 0x13e104804f09d2 0x11c20e841b0069)) (q (w 0xc944b388d3012a 0x1741c08b6702fa 0xd603882b50902 0x319417c8b1b194d) (w 0x2ac023ccb3157e 0xd6c21680e50052 0x234c09d8367164e 0x13a44eb830b0ae6)))))))) (q (q (q (q (q (q (w 0x13c01a84ff0236 0x164424981ab0532 0x2d7c251831b0902 0xad437982650a5a) (w 0x14a4019807100f2 0x1e2a01ac6610046 0x1bec233857312a6 0x3e424584890866)) (q (w 0x222c2fe404f8756 0x13c3b584070eca 0x2a945d6822f0a9a 0xf3413a891c812b) (w 0x1d942338489079e 0x1d643ae876b080e 0x1f2a06ac5230e62 0x20c02783c71716))) (q (q (w 0x18c44b38756809f 0x2542b380d5009e 0x7ac52c404f8902 0x120404a804f0276) (w 0x1e045e3875a809f 0xc4c240804f012b 0xcc0388417006a 0x123415a810500f2)) (q (w 0x8c29486f316be 0x220c37d40338cc2 0x20c47a89d301f2 0x1e2c47e87be806b) (w 0xd62408c5b006a 0x19d433c88fd170d 0xd62408035009f 0x4ec52c81eb1759)))) (q (q (q (w 0x1c420b8095006a 0x7340ef81d70626 0x2d7c24684810066 0x198401185290de6) (w 0x1f8c2b9816c8067 0x5f415e83db074a 0x8741b6802b0966 0x164414c80711166)) (q (w 0x128c246831b0902 0x81453082ad04ca 0x198429486f3040e 0x2d7c01982d505be) (w 0xa6201ac0230626 0x124c13d807980e2 0xb5416f8a61006a 0x120429486f30066))) (q (q (w 0xce0118b5f0cc2 0xd2c2a8856f0859 0xfb4192832b0a66 0x1740be838116aa) (w 0xac416f88750b8e 0x12042c881df0926 0xcc56f8661037a 0x39a01ac02316be)) (q (w 0xaec1f685330a6e 0x75c5bd82b102fa 0xd4240859100f2 0x171c33081bd10e6) (w 0x8c5af803315be 0xac40eb807881ab 0x2d7c01980d505be 0x105429940d58046))))) (q (q (q (q (w 0x259c58040e78ade 0x15cc08b83e70996 0x128c33086990a66 0xc6c292831315be) (w 0x120442683850b22 0xb5415881fb03fa 0x2f4503411781ce 0x2f62c8842d097e)) (q (w 0x2cdc1d28873124d 0x2f419d83470662 0x45c293853f0ada 0xe140fe81fb01ce) (w 0xb54038884d0562 0x12042c880d50a4a 0x6f456f84a30636 0xc4c3308b5f0066))) (q (q (w 0xac205ec023006a 0x288206ac2d508e6 0x296440680710112 0x164409d80d512ae) (w 0x2f40b440d595be 0x414251848101aa 0x2d7c01981bd15be 0x2f601180350cc2)) (q (w 0x1e5c3ad86910f01 0x1e7c2408023091a 0x2d7c05e8661037a 0xce01a80330046) (w 0x121201ac8730942 0x11244b740bd852a 0x2f441640e7882a 0xd601a82950902)))) (q (q (q (w 0x2f633a85ef1141 0x6743048ba30be9 0xdc457b895c822f 0x45c37d8467182e) (w 0x5a4656876a82d3 0x18c01b83348357 0xc74420859d0b4a 0xdcc1b7846f0882)) (q (w 0x24341d684890916 0x180431483c900ee 0x1e0c3c487590f22 0x12ac0f881ab0e72) (w 0x2fc43d580bd006f 0xc4c01a811f05d2 0x2d7c0198481081e 0x124c13d40358046))) (q (q (w 0xba45f8817080c7 0x31d208fc7971742 0xd4381811f10e6 0x2d7c240823f00c6) (w 0x1e5a01ac0330046 0x1e043ad870306ea 0x74447e8c5a823f 0x52c4b3816882e3)) (q (w 0x9520d5c66d0dfa 0x1d8c37d811712ce 0x47c0d581710d02 0x9544b38036822f) (w 0x19e43c8870114ae 0xc4c08f81170f12 0x1b5c32d4037891a 0x25d417c82c912ce)))))) (q (q (w 0x2afc0888467033a 0x2ae46328ca7025a 0x105c01b8493181e 0x1204207803500e2) (w 0xd6019802316be 0x4ec4b388350289 0x12dc5918176822f 0x61c10e802b010a)) (q (w 0xa5403880e71166 0xc2c0fc831b0b22 0x4ec08b813f0492 0xae0118b5f006a) (w 0xac073c3530ead 0x8c5af8035022e 0x57 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(1,2312459644815663473045342135771150),(2,1012654900665982928595003195398),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,34458075608697675058839570),(15,508960089374588960),(16,360331405596942367),(17,1094498969232007348),(19,1135035762783027242),(21,623995230271589484180819820712),(22,1753174),(25,8966122040749796524200),(27,2810224688360029161798438833435790607959580704),(29,1135035762783256590),(30,133605495595214),(35,138553901318176),(36,16711491617),(37,68725584355360),(38,14362820694),(39,8966158064593039343646),(49,4929207434120588480575955872899240),(51,121510397894811),(56,14966702233),(60,1004408282100908200),(61,103907808657434),(63,73446855664506345412321311),(69,8523395675534191108231),(74,1135035762783043680),(75,14362542231),(76,8117432186925086769185),(77,436899196936232992),(78,37782879903088132489699359),(79,126453636219014),(80,136352327729185),(81,71334740848004539675189385),(82,1139544312092565685),(90,1040455770481967273),(92,8117414157133615882380),(94,9298086833844199358494),(103,64383048328715367900954771),(106,564568062428469950298935009313),(108,1040450275608486038),(110,1884374),(111,8634004018052456693774),(115,1004420924873834529),(116,1026919683100868776),(123,508960089508986894),(124,1135035757279961163),(126,1135033563759779872),(131,113260166905886),(132,85769423413275),(133,136352327237664),(134,117570471193471488694116358),(135,2434136767347830231678982132613144),(139,1004408831386820641),(140,66497856892333821424468114),(141,1071985917487882413),(143,8634004070280467316783),(144,4612194984015663063088),(147,12953264224),(148,105563317600303),(149,8412557569709195894923),(150,15436562490),(158,14362001441),(159,10470162465),(160,12886179873),(163,62264992881406170601439263),(165,8634004070284359319583),(168,9298086840439994327101),(169,2031858),(170,85769423691809),(171,8228090126223656927371),(172,83572548182049),(173,85218258731082),(174,12885639201),(180,5111746638325149052323861327634463),(182,1135043461244371042),(185,16376553667),(186,1121529912375287977),(188,113259563843727),(189,873796743799586950),(190,124804368777350),(192,869297543829495962),(193,873791246241448070),(194,76171108344353298612043910),(195,8781686103768810471592),(202,71939498793112199188775054),(206,436899746691670033),(207,1116958684795871261),(208,76169411023194641223909392),(210,623965305077377916170295435296),(212,95668787273862),(214,126455112851590),(215,126455515504774),(217,9150639016132104618097),(218,1621361843598065703),(233,1139547607473201325),(234,1139547611231649980),(241,9298023806535872020510),(245,869297544030847121),(246,4746598883509989897574609851596936),(249,8597218688323166732438),(250,16644882544),(264,310374242490502703344517289643383903584392),(265,1090000316467355818),(268,1035890042876846112),(275,126458804232270),(276,62871780292669494613074056),(279,128656686055520),(283,1071953480082743435),(284,4612194960923368480800),(294,869298093920878737),(295,1094498968694907027),(296,864790646137094288),(299,4462667441652123926058495919726737),(300,355825057190502431),(305,111612913737874),(307,102266662445202),(308,1040445325121503367),(309,4362518561),(310,1139547610627350707),(311,53331750412342),(312,9187523502581048737944),(313,2312459644815663563120083932143647),(314,20771621605574722358532351492748804162),(316,1139547610627408053),(322,117112015798472),(334,16644571288),(336,16644415640),(338,472934588944343054),(339,9298253493424664477727),(340,9334921798840191492241),(343,2631803753350576706432392227539197707133485192),(350,8781492448434943303819),(351,3984978655114472939567),(352,579418205149254745556691451951),(354,15705358442),(357,70730351734178520023285898),(358,76473745663674068514472104),(359,123617277192009961460531234),(370,589329282504856493531709431974),(371,1139547611231699154),(377,102264984453263),(379,1135012671898730652),(380,15436218384),(381,76169411027718040785748122),(383,869298093987930257),(385,69823436044572409724002442),(387,16644522042),(392,282280555275775397087943393298),(393,15705358563),(395,1071978770997993614),(398,123314123386405014953541657),(400,35737349382169),(401,9298212968724599636050),(404,999917328266371207),(406,623995229127724698075595538458),(410,12027736550504451858438),(412,936862535504150670),(415,136355079921832),(417,8781618567368733237383),(420,15772401839),(421,1035941177416278150),(422,37783101309053013278023727),(425,85772107784223),(431,139104932823221),(433,76170849819687851966079025),(434,8633859932002512756783),(442,3948044634570407501871),(443,1135043453593067613),(446,8929287110393857392779),(448,113263389532298),(449,128656552321162),(451,1121521663084945561),(453,76473561196225635710099634),(454,139101979648157),(455,122060287795286),(464,409872651033993247),(465,73450877482608609859551329),(473,8633913975194752696334),(475,16644276252),(477,8670969628123867521163),(491,68916999835184433292689550),(493,14027440272),(494,1067475718978773158),(495,14295900304),(498,8634116679520457720015),(501,1116998269093257245),(503,117661972979858),(504,133055135768722),(505,133055269986450),(508,977349845126135840),(511,116010960453811),(514,133605831155925),(516,123314123386405015691821122),(518,9335146994218279608473),(520,126450347417679),(521,400868200961138702),(523,1425454),(538,8781650092016235233422),(541,869297544165040273),(543,4787193422950786419182440184782988),(545,927808050201624601),(552,9187505488733100589209),(553,1026942225639678146),(555,581900431904289392926215250055),(565,563013732679770189),(566,589328374592853540312551121049),(569,8412584595705812050080),(570,66496823744058005491163275),(574,16913244316),(575,71939277553793148929556619),(583,517973337956999210),(584,999917329071677587),(586,16242262243),(587,15705227370),(588,70730536080009972552138919),(589,71939498824640145560748174),(592,5111768929709702305337174415048796),(596,8781519470032707649678),(598,846779546028187787),(600,9187577554025263595719),(606,1121502422168338544),(610,846779546229506194),(612,13282196222757367775272),(616,1121530462063894697),(618,69823436044572409723961478),(619,508960090381090833),(620,486447590205513807),(623,126456722620471),(625,1139547611231772903),(634,8966144558197707735208),(635,842259452384034928),(636,307042076882487431396084695084),(641,9298226494914899878030),(642,138554371817644),(643,1004420376393031823),(644,1135043455740018718),(652,864774695634083871),(658,8781523983528879317165),(669,69520872422157040416284806),(677,864774698855833633),(678,113259362132049),(679,1135041812513849524),(688,4169401059855294529565),(692,16913465468),(696,9150427332656503726113),(701,4612231017211802509372),(704,4169428061659701960721),(705,7564079388915934544008),(706,65289410557456870878118033),(707,797195961876471822),(714,14351864145614343323654),(715,1139535512979595432),(716,14315123789751604543522),(717,123616834470152191827386402),(719,1058442681200550027),(720,105559559102496),(721,14499591248083033849922),(722,3187015),(724,614090199095229369017886130310),(725,1040445325188653191),(727,68723839295536),(728,80273610948638),(729,8412710709691464351938),(730,6420115508776977874958),(733,1089996466230231208),(734,15052993570294320398402),(735,80273610948720),(737,98416760938639),(738,9335174031210616160433),(739,10470252679),(740,126451353772071),(741,56826413324833400558870668),(743,810742502202245148),(744,126454038577185),(747,1099011913835561111),(748,12886147105),(750,1116991675178483767),(751,1026942225639629000),(752,1053922586415644778),(753,1139516821147582617),(756,9298275989428407902297),(758,846779544618770571),(759,16912195614),(760,105562780344367),(764,927784408554266656),(765,1099011914909532372),(767,8117432186374928293921),(770,3948040130970779901981),(774,13825605713),(780,810742502202212376),(781,1121529911972421813),(785,106115020226720),(799,73148535450834849361936523),(800,8966090515553747280019),(801,53199119357155448965939336),(806,481935743771099215),(811,9150639005139001606187),(812,963853890657984601),(814,70728617587062621224575007),(816,133605629862103),(818,9297595912347154038816),(819,8633923006042299809964),(820,1135020364117319761),(837,58032387381633171166068750),(842,73450582469827918042906810),(844,9003105611335123452051),(845,37782510941182860168790047),(847,1982551),(848,7600743148397011632159),(849,27203930336646697224339496),(851,80273610948704),(852,130304208887976),(856,1099011914909606109),(858,133605831188693),(859,66498483964537087903039633),(860,1135006073687965820),(864,842270998732841130),(865,8191286724913870004363),(866,837719562094108699),(867,1040428282691068039),(868,1044962122311000233),(869,9187573052624927908041),(871,1044962122311327951),(873,8191327264457341853834),(874,8781623074816718921863),(881,8633724777281293246507),(893,1135035756072149085),(895,310373245569466249669661114908320040329352),(898,8633639230332004425807),(899,4827785482884358052858957882056878),(903,563013732276854829),(904,9334921798841533825192),(906,95668719190030),(909,878308042290372783),(912,1925150),(913,73450656103665879947215002),(914,8191327264458147258520),(917,1135012665119735840),(925,707150362641645626),(927,9150449835257786499103),(931,851283145185796126),(933,4612122917624860639257),(934,932341891634380939),(935,136354878455872),(936,579418205149520461234046500895),(939,1004420924873834526),(947,67405547246112382860886104),(954,16644882462),(956,8634004051588702322712),(958,5111711971772808855189187672096916),(959,76473524082046261934661766),(973,136353267548192),(981,869290946961055897),(984,1053955570891857998),(989,2031846),(1003,76473302905787504613982402),(1004,98967590600816),(1005,9150512885652569948192),(1006,8523422700980246069390),(1007,837722313356206107),(1008,1094503917638443206),(1009,8412692696941886718105),(1010,436897547735801887),(1011,1035907085978312785),(1012,79171347423262),(1013,74962182506742967994745030),(1015,8523413693780991524998),(1016,589328375662890811123247399054),(1017,8412670175645416308881),(1020,62126769430560),(1021,85769423954013),(1022,1058439924568932382),(1023,508960090112598033),(1025,626472924144776597936163848386),(1026,2031703),(1027,2031830),(1028,1884281),(1029,481917598943272974),(1030,12886081569),(1031,8965991420966902775942),(1032,626468691207059735142214524960),(1034,869298093920813089),(1035,139104596893867),(1036,68723839295520),(1037,1139547611231568050),(1038,851266649557827642),(1039,71939720343210412343918790),(1041,1134987379708313724),(1042,1040449725382910154),(1043,1139531664957218976),(1044,14899863727),(1045,139103590580417),(1046,16644685902),(1047,73449401725068867697614982),(1048,14362869824),(1049,1753118),(1050,869290946961080477),(1053,16644751456),(1054,9298028294199628144764),(1056,14315123807345938333762),(1057,1071953480082833547),(1058,16980418748),(1059,16643448862),(1060,2031646),(1061,16309330098),(1063,842270997189091467),(1064,122060220686486),(1066,16644571200),(1067,2031728),(1068,2031712),(1069,1139547611231699122),(1070,1094504467595583658),(1071,1094503917571162290),(1072,1139547611231748312),(1073,1134992872366907451),(1076,436899747295928349),(1078,8781492448984833335435),(1079,932347939015483531),(1080,71939498950755776856178823),(1081,16912711773),(1085,29319845736439718850330655),(1086,76170960414542115163725850),(1087,15436283928),(1088,6494024117452704669832),(1091,563016481593065532),(1092,7969930299079226892424),(1093,508966138030710801),(1094,12550840474),(1095,481917598876090382),(1096,1139544860908855483),(1097,786519),(1098,102816283836477),(1099,8191291231260732743815),(1100,71939720181062681064751242),(1102,14161494195),(1103,134156727894202),(1108,130300517449788),(1112,463901001410535438),(1113,1071960626908471438),(1115,1139544860908855477),(1116,12482961466),(1117,1139544861848338604),(1118,105563586043937),(1120,131405532422278),(1121,563012083009585200),(1122,1040449725315760270),(1124,71939683485758758525157544),(1125,15503966415),(1126,1026942225236975816),(1129,1121530463070650568),(1130,130307362480202),(1132,14832705692),(1133,9150454358654194024600),(1134,869297544030929050),(1136,1139547611231781084),(1138,71939277553793147855814795),(1140,1139544861848600780),(1141,136905573990569),(1142,121502545149984),(1143,1071983718934585510),(1144,927794855727022112),(1145,563003285842837578),(1146,508960089509019662),(1147,563012083009732682),(1148,414381198463688735),(1149,3948017612972643049501),(1150,481939042305957930),(1151,436897547668422673),(1153,8781695141207319634086),(1154,4827792911429812183138106617438374),(1155,508966138500882511),(1156,563013732344275035),(1157,134156727763125),(1160,1094477525197996179),(1163,436899197539835933),(1164,61057026490673648194666635),(1165,122408351372412926619615298),(1166,563003285842886688),(1167,15772401871),(1168,136902151077918),(1170,563003284097818649),(1171,114905475416096),(1172,563003285842886736),(1173,3948013091778883608607),(1175,562999985160208413),(1177,999917878962176135),(1181,4169450602749730758703),(1182,119303521927248),(1183,119303521927200),(1184,414381199000559647),(1188,15772475614),(1189,563003285842821152),(1190,15436611648),(1191,1121527164602957993),(1197,562985691508891673),(1200,914281307998478367),(1203,106114483200145),(1204,1040450275608510671),(1205,4612167953620597465117),(1209,1053937981860438159),(1211,105565598990369),(1212,9335110968169502089248),(1213,103908211154969),(1214,1139540462862344379),(1215,129208119345182),(1216,8781650092012006416459),(1217,1139544860908806301),(1218,1026919682966642856),(1219,71938244396500788295458962),(1220,13318999627365622546498),(1222,481935193277063238),(1224,999917324843294803),(1225,562999986703556637),(1227,95668787273871),(1228,9335079443521531822237),(1229,67103352950408151153991754),(1230,999917878961135687),(1231,8929224049554385174726),(1232,9187550532427432255689),(1233,292766964282286097),(1234,113256207884342),(1235,1094504467595583690),(1236,1139544311555875029),(1238,1121523314097250473),(1239,1035941170503188512),(1241,1071983720075436198),(1242,508960090113040416),(1244,942110),(1245,8523395679932774531207),(1246,1139544311555645621),(1247,914333540640178315),(1249,1058449279075721355),(1250,869293696008462390),(1251,9298217462428689891503),(1252,54408192786748712834834463),(1253,8929264585249633525961),(1255,481935193277063182),(1257,508960090381475872),(1259,9187505488733838868674),(1260,1121523315976560841),(1261,1121529913046376658),(1262,11678310534),(1263,574474002033427431583712354478),(1264,1139539913106481325),(1266,1884275),(1267,1089974476467503274),(1270,4612194978517702271008),(1271,1121529913046393045),(1272,1139539913106366621),(1273,4612194984016132972623),(1274,1099011913835520147),(1277,6862891410292029530143),(1280,8966086009753687195827),(1285,74962366992199753001402566),(1286,116009685147786),(1287,85772108308513),(1289,5111781300646507373982773544755232),(1290,4612231007314720849945),(1291,1094503917571096746),(1292,4827792908710577778856812633768074),(1293,436896997979717657),(1294,29319808824921777947009053),(1295,508942496047685664),(1296,8781492448434943303822),(1297,927794855458291744),(1299,8633724794875492614175),(1300,98967590600758),(1303,1094503917571219669),(1305,119311374639250),(1306,1139544860908757149),(1308,589330189051575192122328989834),(1309,1094478076094881962),(1310,7084031653450363699214),(1312,869298643206905910),(1314,139102986313901),(1315,932325396946477110),(1316,1121529913046163637),(1317,1040428282691272873),(1318,103366643761299),(1320,481935743771074586),(1321,106114416058422),(1324,105563317608481),(1325,7933036814230610911367),(1328,9298023808193931911324),(1331,601708380518645410685210747014),(1332,4612194960923368357905),(1334,8781690634857772073094),(1335,15436619929),(1336,869293696008462448),(1338,76171108344368145777393834),(1339,8781690629910171271334),(1340,113253321924623),(1341,1040455773166624934),(1342,69823878766432928203858114),(1343,138548935098401),(1348,76171477148609493290721312),(1349,125908511481958),(1351,481918149437308975),(1352,76171108344370893549813914),(1353,1071983720074961031),(1354,126450280030247),(1356,562982392705753130),(1357,292766964282294289),(1358,1139547611231772898),(1359,1071985919098724522),(1360,1121530463943221474),(1362,113259361722383),(1363,927847080649941007),(1364,7084112727590109184032),(1365,9187505488733570433170),(1366,1753178),(1367,12953419929),(1368,119311374590104),(1369,16913186940),(1370,1753184),(1371,1753200),(1372,1884190),(1374,1135035762783133774),(1375,16913318012),(1378,98967590600734),(1379,702645112270495777),(1380,8966158076143817539642),(1381,71939498793112749145948328),(1382,4169446099150908809230),(1383,53332555513885),(1385,71938244450550581296488621),(1387,4612194984014454841361),(1388,864790096045736000),(1391,102816283992218),(1394,8966189605742276296870),(1395,12550840490),(1396,130853629149353),(1398,121510397894802),(1400,9335124487216131694765),(1401,1139539913509036205),(1402,8781492448434943377550),(1405,9150287705671201398812),(1406,4612122917624525316127),(1407,15503966383),(1410,7600923318222777221152),(1411,927800353687863338),(1418,846779545893945483),(1419,1139547611231781052),(1423,139103925928117),(1424,8191327264458147037330),(1426,8781442908838773792903),(1428,1004399485672153223),(1429,2031706),(1430,435798722628920782726720356384),(1431,1071985366658310313),(1434,9003105586046356045980),(1435,1022419930287661190),(1436,138544975421470),(1437,1094503917571219657),(1438,7600923302829278887968),(1440,133605830647955),(1442,9150657044280012767398),(1446,927820695659610193),(1447,932341339932188702),(1455,124806650757288),(1456,1026919682631073959),(1459,914334090999971996),(1460,8670843516337842946223),(1461,4612194984015663161404),(1465,6457018031068129869854),(1466,1139544861848379573),(1467,76473708729656273764966552),(1468,70730720759141332610760839),(1471,79168125919262),(1472,9298230999068712509610),(1474,1134960438317154334),(1475,133606165790750),(1476,127001244287006),(1478,4612194984015662800913),(1479,136904432951468),(1480,846779546028318867),(1481,9335174031210079502548),(1482,66800715464475091397607563),(1483,9298212957725321977899),(1484,927840490828922958),(1485,85765866643483),(1486,216198623187427345),(1487,9150675058678522634447),(1488,113256879095883),(1489,3948017612972643278879),(1492,1053944571010342955),(1493,98967590600800),(1494,10201727009),(1498,35738154688537),(1500,136901345599627),(1503,16711983320),(1505,138555110088899),(1506,1121509568456892494),(1508,869298093786661009),(1510,16643842138),(1511,508966138030923808),(1512,123315045737123898500644930),(1514,69823878775441777262977166),(1516,1053939631262097546),(1521,563013731606028348),(1524,4612167956917790162973),(1526,14362878105),(1528,869298093920854161),(1535,76171108353383043224281258),(1538,121510598287392),(1541,1035907085977919535),(1543,15436726350),(1545,9297807593624872656977),(1546,61579161247777),(1547,1134986277444886544),(1548,4169446099150908809286),(1549,1134992875521056829),(1553,8191286724913870004366),(1554,62871558931738411075223692),(1555,113262583201825),(1556,1035933474257379361),(1558,7084207325725359611937),(1561,8634004018602950508570),(1563,73446855664506345747865631),(1565,126459072725199),(1566,122060287959235),(1567,62266542461941661187833888),(1570,1103450635766685788),(1571,15369502872),(1572,16309051578),(1573,4612194984015327404091),(1574,534854175943384603354314457224),(1576,999917878961627271),(1583,65289927079803932852248712),(1584,113256207958097),(1586,1884250),(1589,1053947873034772511),(1593,16644915306),(1594,1053955568945561659),(1596,128655746220065),(1599,4169401060405050335257),(1603,7121235940555579719776),(1604,927847086555775023),(1607,15503966254),(1613,83570400698401),(1619,1884256),(1625,1884272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577929 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ec5c38acd0d05 0x197a01ac6750cf2 0x50c32e865316d6 0x61c039803510b2) (w 0x1c414a84a900c6 0xc2c15d81f901ce 0x45c09f8a7f0492 0x2d7c24085910276)) (q (w 0x2e6c03d40358046 0x12840a58165049a 0x1ee439848102f2 0x3fc3b38c750e05) (w 0xf5c25b842d0866 0x18c189807b0952 0x128c2408591047e 0x8c296825316be))) (q (q (w 0xac0198267017e 0x274c113407b90e6 0x124c65388731966 0x1ec0388417006e) (w 0x8c5af8481081e 0x18f203dc0350066 0x19e4344866d125e 0xac129803300f6)) (q (w 0x105c274803680f7 0x824037821f0702 0x5e40b0830903f6 0xba44b38133026e) (w 0x30c05d803500f6 0x103c0158267001e 0x2d7c33084810b22 0x10b2015c0330046)))) (q (q (q (w 0xa7c07f833b01ea 0x149c2a183130662 0x162c0ea84fd0a02 0xac17588270b1a) (w 0x2d7c251831b0cc2 0x81c470402b8046 0x5043cd403583aa 0x4dc3cd403785e2)) (q (w 0x2641ed836901e2 0x3840be8987010a 0x12cc25b81a7085a 0x150c3f18331043e) (w 0x1aa410483dd0a4e 0xdc2c6858b0a02 0x128c18d84810b22 0xd418980710056))) (q (q (w 0x2914330802316be 0xde0118b5f0cc2 0x1be3b58c3f0e31 0x153415388c30745) (w 0x1e440d287c480f7 0x8bc2a6807b0177 0x20340f1880d00de 0x19ea03dc2250482)) (q (w 0x29a43c540bd817a 0x30e380871d0c02 0x39e37e8c370e31 0x1daa061c94b0185) (w 0x8bc2a680c30176 0x4d411b817c8177 0x30e0af806b0172 0xf1c3868ba30f7d))))) (q (q (q (q (w 0x1224630866901ce 0x30c0838873012a 0xc4c24680bb0d8e 0x1b1c06140ff80f6) (w 0x30e07f880d0282 0x2cac41684d918e5 0x19842c880c281ff 0x1c401b807b0626)) (q (w 0x8c5af80330056 0x261c3be40c38902 0x10b407080f501e6 0x164422785730a4e) (w 0xcc011831b0cc2 0x12dc0b680710056 0x7e417b821d0966 0xc4c01b807b0186))) (q (q (w 0x2d7c24684810b22 0x1c401580330046 0x30e1538682806f 0x30c1d588f51699) (w 0x68403b8ab881e7 0x16341b5806f01e6 0x80c0ff811b101a 0x124c03182250482)) (q (w 0x12042c88071006e 0xcc0118b5f0cc2 0x1dc0f140378056 0x684274836b01e6) (w 0x128c4c2820300f6 0x1ee5d6806f16be 0x1ec05dc0630175 0x1c7203dcbad0b22)))) (q (q (q (w 0x2f40b486290642 0x2f65d6848d023e 0x2afc17c84670339 0x22c433f40f398ca) (w 0x3ce65380f30cd6 0x2a9407984930179 0x1204037807b082e 0xdc5d680330046)) (q (w 0xac2f8807b8056 0x2f405d8416817b 0x12045d6807b044a 0xdc01580330046) (w 0x19bc492861480f7 0x2ee33d86890cda 0x2f63b580f911e9 0x3ce38088190e39))) (q (q (w 0x3cc23389d301cd 0x2ec04a80bd817a 0xac019848d0186 0x2d7c1208063006e) (w 0x30e240802300f6 0x1bf438c895b0c49 0x18cc5b5862881cf 0x1c0207ac2c3124a)) (q (w 0x252c38e410793da 0x39c1e3810701ea 0x1e4447e87c481eb 0x2743df411b8ed6) (w 0x39c07a870d0f16 0x73405d80950236 0x16440618073043e 0xcc01b802b091a)))))) (q (q (q (q (q (w 0x1ec5af824100c6 0x329a031c0230902 0x1ee246811f0926 0x31940968c371299) (w 0x2e5c08d40c3957e 0x20c05e82a681eb 0x30c24980f501ce 0x2ec2ec807b091a)) (q (w 0x8c2408063082e 0xac01b85d90066 0x198401a87ba8067 0x156432b88fc80c7) (w 0x1bba03dcb2b18e6 0x1ec37286d90006 0x3fa001c4170106 0x2ed415d858d09de))) (q (q (w 0x156431c40bb90aa 0x124c05d861d017b 0x2124240848d00c6 0xcc0118b5f006a) (w 0xae330802b006e 0x19e43368375170d 0x20643cf40338cea 0x18e0798790806f)) (q (w 0x2ee37e81070e19 0xa9c118812100dd 0x8f42f5406f8746 0x30e0f1866f0d06) (w 0x3ce12285911649 0x87427088e10f75 0x8c24986610b22 0xac0dd802b048a)))) (q (q (q (w 0x50410c8c0e81ff 0x2cdc488410790e6 0x252c632411b83ca 0x17641138411157e) (w 0x317c03687e28243 0x48401f815f0172 0x41c08d82f5194e 0x62425186610902)) (q (w 0xc6c07981830926 0xac122859f0046 0x57c62f40f381fe 0x124c0798cb281ff) (w 0x1f8c62f40f38046 0x46e2238174820f 0x238408d84d10fad 0x128c18d86610a7a))) (q (q (w 0x124c3dd802b0046 0x124c023811b8046 0x11e079880d0046 0xc144a682311965) (w 0x8c24985d9129a 0x11e0238071082e 0x1b62079c4ef1275 0x19ac37286ef04e6)) (q (w 0x1bc07a41218dc2 0x133425f841b10c2 0xac2c885230006 0x47c10683130956) (w 0x8c24685d9008e 0xc4c24680330902 0x6ec24080470046 0x12042ec802b0bf2))))) (q (q (q (q (w 0x1c7416087188007 0x1234240811f0006 0x105a001c023008e 0xac2c88003165e) (w 0x2cbc0384003808e 0x11c01585910006 0xedc3028b2a8007 0x1e5a019c82d18e6)) (q (w 0xce019806f960e 0x3d633787510e39 0x24c07f8033009d 0x2de40e6841b02fa) (w 0x2ba424d8843097e 0x7040e481c7053a 0x128c24684810b22 0xc4c01581a30006))) (q (q (w 0x542019c023008e 0x4141968c1b13a6 0x120443982fb01ea 0xa5c2ec84cd10c2) (w 0x106c47585290006 0xac0238313135a 0x2072027c0230066 0x1c74393872916d6)) (q (w 0x13c41782bb0602 0xa5c2ec831b0546 0xcc2668b790006 0x11c189802b0346) (w 0x2ba40e6806f0046 0xac24684810b22 0x1c9a019c023008e 0x1fe4027c71d0d16)))) (q (q (q (w 0x199a049c5d90252 0x83c15d828904a6 0x36c19088fd176a 0x1e2c3df86350de2) (w 0x123402780930d06 0x8c023802b0312 0x1c420b81290006 0x1c42408c890066)) (q (w 0x1daa001c033082e 0x17643fc404788ce 0x1d92027c481154e 0x13c049c6830106) (w 0xcc03884170006 0x14a433340038902 0x2412019c89105b2 0x6242c883130932))) (q (q (w 0xc148802a809f 0x1fec07b876881b7 0x1bc3ed87790886 0x2de425f882f0666) (w 0x8840e68b7700e6 0x205412184991496 0x224416c80330a7a 0xc6c33084810b22)) (q (w 0xc0158189091a 0x8c08d831301b6 0x13e121804e8067 0x1be149807b1059) (w 0xcc02784170242 0x148c08d83130956 0xac011848d0902 0x120403740338006))))))) (q (q (q (q (q (q (w 0x123424085230242 0x13c20b83130956 0x13e00180230056 0x2e1c3418b6b0d11) (w 0x252037c6790cf6 0xa4c001407b891a 0x284c46d40958056 0x2542b88a8905ae)) (q (w 0xc06d848100f6 0x13e02780330046 0x8c02784931571 0xaec03f861e80f7) (w 0x92c149830b0ae2 0x36c09d8bad0292 0x26bc03d802b0006 0x13c249848108ce))) (q (q (w 0xa4c5e6407b8046 0xa4c3e840958f0e 0x25403d87bd0aaa 0x124c01580330006) (w 0x124c6538023009e 0x1bfa001c023009e 0xb6c41781390072 0x34403881930cc2)) (q (w 0xd7a011c15f0006 0x1c12015c0030cc2 0x1b9c2b187950926 0x12043ad8531091a) (w 0xac3cf80030a82 0x1c7a019c78110b2 0x9dc019404f92b6 0xa3400140338006)))) (q (q (q (w 0x1ec45b856880f7 0xc14180030cc2 0x1a1c63f87c880f7 0x15d43b483770c72) (w 0x285206dc559012b 0x36c372861d0292 0x247204ac849012a 0xa3404a40db8866)) (q (w 0xc240803300f6 0x9841698b3480f7 0xc145807a812b 0x1eec249816c80f7) (w 0x9fc26240f5891a 0xc130853307da 0x227c2c580f481ef 0x120407b827f051e))) (q (q (w 0xc14180030cc2 0x32607080c881eb 0x3de00183ed13e9 0x121c2f483eb15f5) (w 0x1ec0a080330e7e 0x3fe43980f50eae 0x15142c582bb0215 0x504001866101fe)) (q (w 0x50418040ff80f6 0xb44389410b80f6 0x131208dc8630c8e 0x42c15d811b04c2) (w 0x3fc2a080f70056 0xf8448540f78006 0x1c74324872f1326 0x3fc01580f70a82))))) (q (q (q (q (w 0x1ec00180f50eae 0x3d62a28a348057 0xa07bc1190265 0x1bc33f40ff84ee) (w 0x19ac33682c30ac6 0x1c84340406f8d12 0x42e524848d11fa 0x142403881e51865)) (q (w 0xac408281cd0216 0x17bc03782db0566 0x1be33a86790cde 0x31ca023c0470eb1) (w 0x116c52883e110be 0x15a4233810b8f76 0x198407a882d1656 0xacc08284810066))) (q (q (w 0x3fc015800305b6 0xf8422d88f08233 0xd8c182411b8c36 0x1cbc55f84930cce) (w 0x15dc483878a823f 0x119c38e8629176a 0x63c08d8047023e 0xa3c52482b3020a)) (q (w 0x10542a085730986 0x464524861b166e 0x3fc03782db0566 0x1ec015866101ea) (w 0x46624080030066 0xac33080f500c5 0x18e08c800300f6 0x116409683711591)))) (q (q (q (w 0x2f14073411b9282 0xf8408d876b105a 0x1bc0c785310a66 0xac33080f501fe) (w 0x464240800300f6 0xc1c088810a81cf 0x1bc0738541105a 0xac33080f501fe)) (q (w 0x464240800300f6 0xf84191406f80c6 0x150429885330926 0x18c2338abf0ad2) (w 0xcc240811900de 0x1984001802b01ea 0xa3c001403381fe 0x3fc141853280c7))) (q (q (w 0x9fc07b406f8006 0x1bc21183ed0046 0x176406880631786 0x3d4019813b101a) (w 0xc330807b0056 0x8e1458bac8007 0xae39483c70e31 0xb32019c3c70e19)) (q (w 0xf145e8406384fe 0x2b12037c4870916 0x212203dc241048a 0xb5c50740e7852e) (w 0x176207fc67b0bb2 0x3fe07f813b0616 0x3fe07f82470bb1 0xc2c16982d51589)))))) (q (q (q (q (q (w 0x3fc0a082470522 0x39c07f410b8276 0x8343fe8ae681cf 0x115c5c041198546) (w 0x293403d82b10b62 0x1ff42878b691386 0x46e1518673041a 0x9dc15883871091)) (q (w 0x63c07387470cfa 0x140a08fc0ff0216 0x1ac1058b9116e6 0x47c03d8ac503ae) (w 0x1d1c08d813b095a 0x172a08dc10b01ce 0x1d1c58f411f819a 0xe432141198232))) (q (q (w 0x2e442d880898112 0x12b408c807b158a 0x39c08587470236 0x1b9203dc13b01fe) (w 0xa0408140e78abe 0x42e147880681ff 0xb208cc5570e59 0x14f4475411b8d3e)) (q (w 0x4a602c83a48243 0xb32099c6c50dc9 0x16426a41378242 0x51636a8825077a) (w 0x52e004800314cd 0xacc15a826108e5 0x5861aa852082a3 0x7540908bbf00c5)))) (q (q (q (w 0x2cec36989b280c7 0x142c24980030676 0x5b62858ae482d3 0x164a0b8c02b0915) (w 0xd403141758006 0x5e61698a3a82ef 0xe2c0bc829301d1 0x2cec19841798a7a)) (q (w 0x2c944074183945e 0x6761fd8102830f 0x247a0d0cbd903d9 0xdc38141a58902) (w 0x676200819c806f 0x69e003808f0a75 0x139a0d5c18b04a1 0x5d400041b797fe))) (q (q (w 0x8520dec55f02eb 0x6d61198521036a 0x21c20e1c23302c2 0x29ec3f78997005e) (w 0x72621a8330838f 0x5141f28b3b0bbd 0xf41a08003076a 0x14fc2eb842a8397)) (q (w 0x30a20efc00307ce 0x31944a585d1052a 0xb401e81770f7a 0x1eec2af80010aca) (w 0x1d846598795078e 0x24a463241e18ac6 0x1d8465983c70866 0x78e2b181e10f2a))))) (q (q (q (q (w 0x1eec22785630ba1 0x28020f6c565005a 0x7be173853104fe 0x75429e84fb0626) (w 0x275c0f18abf11c2 0x1594016803d03c2 0x1eec151855f0002 0x7862b187430f46)) (q (w 0x227a0f1c53d03dd 0x159401680031876 0x429e81e10546 0x6120f7c7bb0abe) (w 0x143446486d506fe 0x15cc32083610626 0xc469889f11d6 0x157c0008565005a))) (q (q (w 0x158c3a187bb0546 0x121a0c2c1ef03c2 0x119c0c2843303da 0x7bc3de8c650f2a) (w 0x24243ca41858ac6 0x1ef40c2853718ca 0xb120c2c56303de 0xc0c284f1123e)) (q (w 0x7846598565005a 0x42b181ef0f7a 0xc46541858abe 0x78e0f181d483c3) (w 0x7b654585110e0d 0x7261a08a8b0391 0x7be001896907ce 0xc2a0f8c4b10851)))) (q (q (q (w 0x2e044e341f788da 0x6de0f2850f036e 0x164410f83b109d9 0x308c02f82ca83f3) (w 0x16002831c83f7 0x240a100c3c1139d 0x78400042058a22 0x82e1a0814483c3)) (q (w 0x82a107c55f0c39 0x5b4000420b8a22 0x118c232884082db 0x275c0ef83308433) (w 0x87e54e800083bf 0xc2a111c2930c31 0x89e09d82931392 0xa4c4b3828d0c31))) (q (q (w 0x1fe03f8000845f 0x1de2f980770dc1 0xa8211bc5650dbd 0x236a11ec8170a7a) (w 0x63c16c830b03a6 0x183c0a6879c83a7 0x11459642438d0e 0xc2446c85c70b86)) (q (w 0x59c58b820908c2 0x63c14f81d5024a 0x74c09d88dd0312 0x46c5f6823d0562) (w 0x116016889305b2 0x22ec54e84e102f1 0xb64422853d162e 0xa4c388411b808a)))))))) (q (q (q (q (q (q (q (w 0x1164038045051a 0x2a5430180750b69 0x59e2b2802c824b 0x20bcc2d90ccd) (w 0x206c00041898b8a 0x8f601e88e08413 0x2126c5310001 0x52c00042519222)) (q (w 0x94e1228ad88297 0x16241018ad300f1 0xc6c2c88b5f0b2e 0x203203cc0030236) (w 0x61a08dc29504a6 0x203456c871710da 0x9842c8811b052a 0x46c11185188237))) (q (q (w 0x20d41a9411b84c2 0x14920c3c13b0a32 0x6442c881f70e36 0x904044880e83ef) (w 0x203445e8717057a 0x164408d818703ee 0x5240a782610276 0xd4c16b82268237)) (q (w 0x53c08d80710a32 0xc419411b84c2 0xa5c56c411b8236 0x203406a807b029e) (w 0xa54147811b1096 0x283c21d8bac80f7 0x176203dc07b0bb2 0x45c33340d580e2)))) (q (q (q (w 0x1c406a8a0f05ae 0x248203dc11b00f6 0x2eb408b822f0292 0x1bc206aca59141e) (w 0x1b6437282c316d6 0x159403d84971566 0x35414a8831027a 0x141c038407b8006)) (q (w 0x914120819481ab 0x264c32f41178b22 0x46e34187cb0f16 0x246203bc07701bd) (w 0x21740004187810a 0x89e2a0800083ef 0x2117c5330001 0x148c2a742538926))) (q (q (w 0x976407800084ab 0x2130c5230929 0x14b400042778a52 0xa06293800084f7) (w 0x2141c52307e1 0xf9c00042898a7a 0xa7629183f28537 0x214fc3ed0001)) (q (w 0x99400042a18a56 0xa9e470800084cb 0x2156c523133d 0x1f8400042b39352) (w 0xb2620680008583 0x2168c6b50001 0x1b2c00042d393de 0xbee4d3800085ef))))) (q (q (q (q (w 0x2190c5231395 0x282c00043238bf6 0xd6e202800086ab 0x21b1caa10001) (w 0x216c00043679492 0xdb658b800086d3 0x21b9cbc30001 0x26f400043758c36)) (q (w 0xe1634c80008703 0x20eac1d50001 0x285c000438789c6 0xe5e29189e68717) (w 0x2e7a1d1c5230b75 0x2d0400043af8a46 0x54e29181528763 0x201ec03d0001))) (q (q (w 0x1a5400043b5905e 0xef639180008773 0x21e4cc490001 0x2e4c00043cb89ea) (w 0xb9e173800087a7 0x20b9c1730001 0x1ac400043d790c2 0x84e291821287b7)) (q (w 0x18fa1bec52306f9 0xcb400043dd8a46 0xf964ed8000865b 0x201ac0350001) (w 0x1dfc000406380c6 0xb36166800087cf 0x209bc1370001 0x54400040f581ea)))) (q (q (q (w 0x25604a800082a3 0x2090c1210001 0x93c00040038006 0xfae61b8000849f) (w 0x20f1c1e30001 0x72c000416982d2 0x60e0c180008397 0x20f7c1ef0001)) (q (w 0x77c000417782ee 0x296052800083bf 0x211ec23d0001 0x1ec000407980f2) (w 0x1ee0cf879c8003 0x67e12282410021 0x2e605c811d0269 0x1bbc3788c190dc1))) (q (q (w 0x10cc5678486823b 0x19ac22783530c8a 0xb2120c1530dce 0x90612082458aba) (w 0x294a07dc0fb0151 0x18742f983ed92ce 0x5240a686db0c8a 0x19ac373826b0286)) (q (w 0x19ac0a186e687e3 0x1b9c0a6866a87e7 0x9ac1f686da87f7 0xfcc32283fb0be6) (w 0xbd60ff82f484d7 0xf21f6c1c10161 0x201a1f9c80702a6 0x6da1fdc7bb0416)))))) (q (q (q (q (q (w 0xb5c0a841b784a6 0x10cc245415182c6 0x7660ec874c8803 0x2032202cc290f29) (w 0x30b439e40238046 0x41a203c00d0026 0x53400c4107802e 0x132c1eb40198d4e)) (q (w 0xc48f803c8817 0x4c53e8a6c881b 0xd6453b4411800e 0x1056507867a86b3) (w 0x106e32981430f01 0x15740a989d70059 0x1b8220ec6eb0dbe 0x12ac0f6842191fe))) (q (q (w 0x108e1f8826113ca 0xaec1768a9b0db5 0x11dc1f884fb0b1a 0x108c2408420884f) (w 0x1aec19583f1084e 0x120451144218dee 0x1b9a211c3f10866 0x7b44f2442784de)) (q (w 0xde40f6c2610ab6 0x123a1bcc41d0656 0x13bc27d86ef1752 0xde441283a50dda) (w 0x1b41e084270dc2 0x108c21984210be6 0x1bdc1208477048a 0x122c373841d0d76)))) (q (q (q (w 0xde637383f10866 0x7b2210c3f11369 0x1bc421086e10902 0x91421986e70656) (w 0xde4171858d09f6 0x107437b824108ee 0x1b9c1f883f883db 0x2345ea41ed83da)) (q (w 0xf1c1e886e10be6 0x10cc4f2848b0de2 0xcac37386eb07e2 0x7b612281ed083a) (w 0x1f2a120c6650dcd 0xddc3ce4379923a 0x2efc2278c4686ef 0x15942ac87730f5e))) (q (q (w 0xcbc41543f98dd6 0x119c49e432f87f2 0x1d7c3c28bbf078e 0x158c3b987af1516) (w 0x1ae437585650ab2 0x64c0c8818d065e 0xb5c185418d8f52 0x6360c687928323)) (q (w 0x21c0c9cc2d0d4d 0x1fcc19c432f901a 0x130c29043f9810e 0xf7447781ee883b) (w 0x6341fc43dd8956 0x10860af847487f3 0xce2211c51101b9 0x5b406e442787be))))) (q (q (q (q (w 0x10b61958383005e 0xc40148007084e 0x30414e83ef01d6 0x1c21683ee884f) (w 0xa740148031077e 0x45a018c0c101d6 0xc40388b290216 0x25c01484270846)) (q (w 0xc60c680c101d6 0x25e10a851f0b91 0x1bda085c1a50061 0x250438141a59296) (w 0x642d8429d8912 0xc0c47781c887df 0x10640a284ab141a 0x120418c8511084a))) (q (q (w 0x203415c80c28607 0x9ec423829507ae 0x17c02e83610d9e 0x12ac24088c50392) (w 0xc6414d87f30a22 0x107425f4423831a 0x2d3c20b8b7f0e2a 0x1c072842300e6)) (q (w 0xa6c3f986830606 0x5141e0866b0182 0x2ae428884250832 0x63401884810632) (w 0xe84389441d9372 0xe8436c44238f22 0x10b62af84278dca 0x420d7c7ef035d)))) (q (q (q (w 0x68c15e83af1772 0xbc0d788c1034e 0xefc1b5842d031a 0x230440f83df010e) (w 0x10741f086d3005e 0xab4195810b04c2 0xc42408419084a 0x6bc53d89e4835f)) (q (w 0x6be08582610062 0x6040dc81ab0329 0x7ec4378af507ba 0x14440a28115011e) (w 0xf720cac18d0902 0x1fbc13d89dd109e 0x12042888145032a 0x1c07281150842))) (q (q (w 0x109408581af0182 0x6ae18c80310832 0x13c454a83d1012d 0x8cc03a8abf173a) (w 0x32cc162841702ee 0x6ac17c81a70f76 0x42c20c81150842 0x1c0728031083a)) (q (w 0x2a5204bc1af0182 0x85443981ab89ae 0x32cc03a81770466 0x69c20b82f90f76) (w 0xa844748a608373 0x2a40558165137e 0x14c1988b670082 0x21c1fc837b00be))))))) (q (q (q (q (q (q (w 0x2ae0c683190fe6 0x1b3c0fdc27b0571 0xefc0f7805f06c2 0xc6428881450956) (w 0x7ec3f741ef8902 0x7bc003808f00ae 0x7bc02a88e483df 0x25c05581b90a22)) (q (w 0x107408584190902 0xc421281af0536 0x156060800701ca 0xa3c0d4833f097d) (w 0x6e4288814515fe 0x120406b80ab0316 0x25e18c829b000e 0x45409a8051056d))) (q (q (w 0xae44b9847e80a3 0x1fbc13d805105be 0x1c2408511032a 0xbe2028c319022a) (w 0xaec16b894d1346 0x17b409a40ab882e 0x45402881a70156 0x1443f9822880a3)) (q (w 0x15407780f1012e 0x42c21284190632 0xc40d7829b083a 0x634060800701ca) (w 0x57c61288cc80a3 0x1fcc04383f900ca 0xad202ac18d0632 0xce40d3805f0156)))) (q (q (q (w 0x25e08a84810416 0x104402f827b056d 0xf5c3dd8511118a 0x11e41b082e307ce) (w 0x1c04b83990662 0x63408a83190536 0x51447785b280bf 0x25e0c684810a22)) (q (w 0x25c17c81ab1965 0x6042f88215032e 0x1cc0478057082e 0xa6c08a805500be) (w 0x234a02ac4610632 0xe6410587bb0512 0x15423e847b11b2 0x107420c848100a2))) (q (q (w 0xc421281af0536 0x30400380e50632 0x4b44a08c6480a3 0x17e23083e100ab) (w 0xf5c18389411655 0xe64198847906c2 0x118402f8511028a 0xc6414d848107c2)) (q (w 0x12243c0405f831a 0x14440a283c1053a 0xc6424083e100aa 0x29a414a871c80ab) (w 0x5dc3f98791182e 0x1e2c5958511028a 0x12043c0870118ca 0x17c02a83190536))))) (q (q (q (q (w 0x144060800701ca 0x1064212841d035e 0x17ca047c18d0062 0x1b8c11982ab050e) (w 0xa1c49540978a42 0x130c04b86f10f7e 0x1cc1d98197040a 0x1eea04bc111118a)) (q (w 0x119c04b8abf02ee 0xdac361841706ca 0x1c4a04bc4810742 0x1c0c183846702ee) (w 0x25c1b583f88157 0xf8404780ab0742 0x17c02a83190536 0x42c20e81af00a2))) (q (q (w 0x23e0188419084a 0x5dc3738467157d 0xfec0968c65030a 0x15404783c10416) (w 0x14402f84810632 0x1064212841d035e 0x309419840518062 0x21c1fc837b00a6)) (q (w 0x4b2029c18d0fe6 0xa541214055830a 0x14c406805f8ab2 0x394028813b07e2) (w 0x10940608319000e 0x14601881af0536 0x6600c80e31759 0x5840da843d1311)))) (q (q (q (w 0x302c3f3801f0ffe 0x21e3ca87a10e82 0x1ba436e84651311 0x135c220843d0386) (w 0x4943ff83d10b02 0xbe403a8cb3010e 0x105c43f880918ca 0x27c01480e30596)) (q (w 0x109424080c10032 0x144181841d0216 0x6601881af0536 0xae415881230b8d) (w 0x158c46984270542 0x1eea03ac3e10f76 0x56c15c82a111a6 0x1d43c383a10e12))) (q (q (w 0xdac1c183250b06 0xa452d88970342 0x106424083e1004a 0x144181841d0216) (w 0xa6c18c80190fe6 0x27c0c68031035e 0xa6c02883030182 0x28e200cc031035e)) (q (w 0x11243f840258a22 0xc60c68481083e 0x1b9c028c1a50dc9 0xa0c01e407587e2) (w 0x1a45ca8134810f 0x23e195808680d3 0x1f8a04bc18d0661 0x6343f5409f831a)))))) (q (q (q (q (q (w 0x560c680148157 0x2a008c18d0021 0x6344eb400b831a 0x35e0c688028183) (w 0x1142077c18d08a5 0x6341aa410b831a 0x4960c689988247 0x1f720a2c18d10e1)) (q (w 0x634074415b831a 0x57e0c68aaa81d3 0x2b2a0b0c18d0bbd 0x6341d14181831a) (w 0x6560c683bc8317 0x842095c18d0255 0x6341e54197831a 0x69e0c689848343))) (q (q (w 0x2d820d4c18d0fe5 0x63438341ab831a 0x6d60c682cc835f 0xaba09bc18d026d) (w 0x6340e541b9831a 0x60e0c681828387 0x77a0e3c18d038d 0x63408b41cb831a)) (q (w 0x67e0c6819e822f 0x41a0a8c18d02a1 0xc57f4107831a 0x51e0a3875a831b) (w 0x6f655a81bd0dcd 0x6f60de8513194d 0x1cf42b980c11569 0x7541b6839f0512)))) (q (q (q (w 0x132c0e58ab483bf 0xdb41cf873d03be 0x6406c41cb83aa 0xc39a40d992d2) (w 0x19c20efc55f0aca 0x7be187830d04b2 0x164a0fdc0c101b1 0x7bc39841df83be)) (q (w 0x77c2b187410a22 0xd6c0d741ef8d7e 0x1204286825301b2 0x2d40d58b44840b) (w 0x7941c3838115e2 0x2d61298513036e 0x158c3a0851303bd 0x118449341ab83de))) (q (q (w 0x77e1ad8322836f 0x20920d5c1ab0db9 0x20c2077c0d901de 0x79636d855f0006) (w 0x52a0f7c0030905 0x52e14f8431066e 0x2ab2067c3e9019d 0x5c203420b8006)) (q (w 0x115420180d68423 0x484558859106b2 0xa5c0dd828902e6 0xd6c1e942158006) (w 0x85418942338006 0x37210ac1210466 0x2ac414481730306 0x48410a8003052e))))) (q (q (q (q (w 0x77e00181de8307 0x1594559891d0dcd 0x10cc1204215805a 0x82c001802d0aca) (w 0x2aca120c1830092 0xb20c1c1830006 0x1022121c0030e96 0x121c5f182cf08d6)) (q (w 0x18b430b86210c6a 0x23ac29b81b10486 0x6ac2338003005a 0x12414b82930482) (w 0xb4449820b0306 0x15ac1b140498006 0xd1c0b482c10246 0x94c00180071376))) (q (q (w 0x122c2348c608247 0xc4a44169890e 0x11840bb86fa8307 0x82e209848a8363) (w 0x5b2120c1a90775 0x48e091802f068e 0xb640b6cbb50e51 0x75442b42438576)) (q (w 0x944624283807a 0x18d41218282804b 0xa4012868301c6 0x48c0018007068e) (w 0x24741fa84588487 0x52404d84670b46 0xd3c19a87990b82 0x105c0498259139e)))) (q (q (q (w 0xdc412187cb15fe 0x18d434180250eca 0x103c3d3802901c6 0x1c25580030f16) (w 0x48c3df83470036 0x113c64d401b8356 0x10cc2338857090e 0x152c3fd84868487)) (q (w 0xa2422788911306 0x90c3e588570866 0x1e2c001801b1376 0x6e3cc83a7007a) (w 0xc00d88cb0ec9 0xaec14183788037 0x18d43c58683176a 0x113c219854b0e52))) (q (q (w 0x183427b81508487 0x24c30283ab0cbe 0x1efc1b882430d06 0x105c00d878b0a16) (w 0x32cc2c980938eca 0x1e6442b83a70006 0x94c02e8a908487 0x1760f4850b0716)) (q (w 0x1c3212cc8190f95 0x2bfc659428392b6 0xa862af86f0853b 0x1172157c0e10855) (w 0x116c24483110712 0x52421e844108ce 0x38410486350f96 0x2cc219842b017e))))))))) (q (q (q (q (q (q (q (q (w 0x1e64341878b0f4e 0x2adc14f8003081e 0xbb40b642b790ae 0x11843e581d50576) (w 0x245c32f8487123a 0x113c157416d8292 0x215c15b816d0c6a 0x1e2c55b8003053e)) (q (w 0x322157c7990d06 0x6ac2de40c9853e 0xae60d585a2856f 0x9d215ec1ab0b29) (w 0x6ac48d42758356 0x4360d5810c8597 0xc72166c1ab09f1 0x6ac08743038356))) (q (q (w 0x1be0d5806e821f 0x1210cc1ab0431 0x21a439440058356 0xb8c16c865f0ff6) (w 0x6ac47681d48357 0xa0421441ab8f96 0x144425780930ae6 0x24e0018593096a)) (q (w 0xdac1b882fb0f7d 0x6ae48e81aa8503 0x2b1c0aa82950e51 0x1f2c233899a82ab) (w 0x1efc1b881d501ca 0x6c3b2803d049e 0x144c28880931292 0x196400185931966)))) (q (q (q (w 0xc2c14a813b0356 0x24e14684bd05aa 0x6ac09d819102a9 0x562049c0930866) (w 0x556146829514e2 0x6c34185c91739 0xf8408d415989ee 0xc20b81591642)) (q (w 0x8fc0e982b5149a 0x1f640d3865905aa 0x182c1128293052a 0xc24219828d14e2) (w 0x24e04981550356 0x14dc23388950af9 0x1c94104822f0f96 0x46e001893309ee))) (q (q (w 0x16fc02e864d0f7d 0x32cc233829f07c2 0xe9c01e81770f96 0x32cc00d86590866) (w 0x36465941558cb2 0x10cc0aa876502b3 0x24c3c541558cb2 0x32ca049c8570f32)) (q (w 0x305439441918036 0x23cc3e541d38f32 0xdc401e879902ee 0x1d941a581830f7e) (w 0x10bc21583e102b2 0x56642b878b0006 0x10bc0ac833b1965 0x215a0acc1910006))))) (q (q (q (q (w 0x1e2c0ac84330356 0x56604981d30f32 0xa720c8c1e11965 0x90c3b241e18006) (w 0x11620f0c1e10322 0x9d41fa84ef0502 0x26c24483c5021e 0x119c20787a701da)) (q (w 0x46c08482ae845f 0x8bc0aa868301ca 0x159c01e81770f96 0x1e640e981ab0eca) (w 0x78442b8cb30036 0x1e2c04981590322 0x24e1a984148037 0xb92043c08715d9))) (q (q (w 0x52450d41098a22 0x55600183b88237 0x7220acc481035d 0x135c2f941918a22) (w 0xfc20d5c6f10dce 0x20f439741af8abe 0x52431d8a7f029e 0x1a243cf814d0c22)) (q (w 0x24428a8144829b 0x1a241f084228123 0x3e455f83470862 0x24600180910ed6) (w 0xbc55f85131131 0xd2400380910052 0xa9429040038006 0xaec082832c8053)))) (q (q (q (w 0xf5c09081f2805f 0x1a240a7872e8123 0xc5418f80aa828b 0x9844d080d68157) (w 0x7262af86e081af 0x35a0f0c48103de 0x7bc2c889f1071a 0xb3448340d78902)) (q (w 0xc1411d82350992 0x122415c84670ba6 0x110421e89cf0136 0xb3428f409b878e) (w 0x132429041f3931a 0x174c19a81f302fe 0x119410c82b90b4a 0xf1c220843d08ce))) (q (q (w 0x2da0bfc09b0102 0x25e404b40b78196 0x9842a384bf0676 0x13344a788eb0376) (w 0x1b7c230835f0532 0x27940a981ed05fa 0x3b424081ef0abe 0x274c23386f70b22)) (q (w 0x7bc2af86f103c2 0x157c0d240cb8902 0x157c0f086f1078e 0x35a0d2c48103de) (w 0x26842b08645024a 0x28a436f859104c2 0x12040f78293051a 0x1bc440881e10de2)))))) (q (q (q (q (q (w 0xa3451481a505d6 0x54c06581e50526 0x7bc2af81e113ca 0x7bc2af86e50902) (w 0x35c51440cb8902 0x11a437b8645051e 0x1b9436f846108ce 0x54c2af89e5052e)) (q (w 0x83c244848103de 0x9bc24081ef0196 0x12040f7855f03c2 0x35e2af86e68197) (w 0x6bc24081ef0196 0x3fa065c48103de 0x28207fc0e30072 0x27ec33641a5910e))) (q (q (w 0x18e40a486868377 0x7962ac83f083c3 0x259c49041e183c2 0x5240f08a0f175a) (w 0x52414682228293 0x2f45078bad12ce 0x30f205ec14907e2 0x259c64341498196)) (q (w 0x21620f0c0bd0276 0x7860f080bd0526 0x9245d5828d10b1 0x2f605e81e10496) (w 0x24a0f0c55f0079 0x7841f84093817a 0x24e0498bac817b 0xbfc04941e18522)))) (q (q (q (w 0x7cc1748aae83e7 0x17741f841f38126 0x7cc0f0828b0492 0x2eaa0f9c093052a) (w 0x50e2e78ac50286 0xa440a1813b1791 0x211a107c1f30126 0x88e04983f1052a)) (q (w 0x24a0f0c1e10285 0xa440a14127824e 0x29fc03f841a8287 0x50c0dd82bb05d6) (w 0x83c0f98093024e 0x78203fc1af0446 0x83c0f9807f05aa 0x36203fc0930516))) (q (q (w 0xfc2018c15b0062 0x17e03f809300be 0x1fe005801107dd 0x29a049c0cb1291) (w 0x2222057c0af073a 0x1ac04b800b067a 0x2a2093c00d00da 0x4ec065803918a2)) (q (w 0x17c2ec805f101a 0x6ee02f85d88287 0x3fc08180d3024d 0x6ec071880d0072) (w 0x50402f813b0286 0x794050412780be 0x49c02f8143889e 0x2032093c05f0bb2))))) (q (q (q (q (w 0xe42ec41bb80be 0x2e201cc05f0376 0x84c275827b0562 0x16340a688c318f2) (w 0x160c49983c1000e 0x69c112839b073a 0x3fc0e0800b03fe 0x31441948097015e)) (q (w 0x38c08180d303a6 0x340a085d90072 0x17c40680cb024e 0x24cc04b808f0276) (w 0x6a400480cb0652 0x4ec071810301a6 0x20340a085d90072 0x50c093800d00be))) (q (q (w 0x1e7a004c05f0bb2 0x34417a400b828a 0xe60328421026a 0x23e17882ef0021) (w 0x5da057c98d18f1 0x157c05080e3889e 0x3fe02f85d90ab2 0xccc4c6809318f1)) (q (w 0xd2c0ae8c270782 0x24e02f83570012 0x176422785590141 0x10a2081c3f100be) (w 0x49e2af80cb0536 0x31e20a2cbb9033d 0x86c1b881ad03ee 0xe6c082805b08be)))) (q (q (q (w 0x10407883d90262 0x2140a280a7007e 0x19461385d90276 0x2e2202dc80d0282) (w 0x16ba0a2c5ef0c9a 0x16c20b414d8462 0x5140a78799029a 0x15407f80a10016)) (q (w 0x57415680870ab2 0x240c983f1184e 0x10a41f0842f12ee 0x24c065805f0206) (w 0x24c08183f1024e 0x16c070842e80b7 0x176406580930206 0x113c42a805b80be))) (q (q (w 0x2ba043c05f0bb2 0xe441cd81af05f6 0xccc1ab834b012e 0x844613815d0782) (w 0x2a049c05f0012 0x5744bb80ff15fa 0xfc402d866f0e3e 0x10a41f0803d00be)) (q (w 0x157c04980cb010e 0xc9c142405b87e2 0x158c135405b80b6 0xf5404f80d9080a) (w 0x17c2ec880d0422 0xa7c215405b80b6 0x10142aa80a0810f 0x22c420b409380be))))))) (q (q (q (q (q (q (w 0x2a4112819f00e6 0x19406880f10162 0x234c62281d2815f 0x31e402081250016) (w 0x176409d83bb0452 0x1184108880d0282 0x64c070808681ff 0x24065803d01fe)) (q (w 0x6bc02f85d9089e 0x25c06286b6810f 0x38406684910856 0x156c20240c58196) (w 0x28c04b40ff80be 0x4e4131820301a6 0x10417a80390022 0x19411480ad007e))) (q (q (w 0x176409d8193065e 0x28e108880d0282 0x32c070814b0189 0xbd417980ac824f) (w 0x51603280f70842 0x2be09d80af07e1 0x2c405482f30071 0x2bc217834b06ba)) (q (w 0x64c0518065028a 0x3fc0bb828f024e 0x50400480cb010e 0x113c2028211101a) (w 0x17c09d805b0bb2 0x3bc05e40878126 0x124400b80970726 0x1612049c0cb010e)))) (q (q (q (w 0x50c06240a3889a 0x17c09d80a30126 0x203406680e1002e 0x24e02f814100be) (w 0x28e04380d90179 0xfc0ff827f0021 0x3dc17980a9015a 0x19402d813b0262)) (q (w 0x50400480930326 0x2be051805f101a 0x105c1c5880b18f1 0x67c039805900ae) (w 0x3c405880a9044a 0x21c4bb805b0276 0x24049819300ca 0x2bc06881af101a))) (q (q (w 0xfb205ec05f0282 0x4a405640c5807e 0x23c00882f5040e 0x10bc19d8097018a) (w 0xe3c02d813b017a 0x19404380cb081e 0x203400480930326 0x2bc06980d10146)) (q (w 0x10fa047c05f0282 0x10400880970406 0xbcc05480ad007e 0x344069808f0132) (w 0x64c03280a3015e 0x103c1c78141101a 0x2402f813b0196 0x3ea020c09300b6))))) (q (q (q (q (w 0x4ec04c813905e6 0xf2047c80d0282 0x23c0b080ef0aa6 0x844226808700b6) (w 0x64c032844f0142 0x20340a080090126 0x2a047c05f0082 0x5042308125110e)) (q (w 0xafc63c40a38422 0x95c01c84ef09f6 0x25dc09d80a3074a 0xe6406814100ca) (w 0xe2c12b858718f1 0x309c20b8039007a 0x16402b808505e6 0x21c02d8073065e))) (q (q (w 0x113404b815d12ee 0x113c05082110892 0x50400480930326 0xaec02f8041101a) (w 0x4040544039811e 0x20340c980650072 0x4ec04980410282 0x176402d800900be)) (q (w 0xf409a403980be 0x32c08a824100ca 0x322020c0390276 0x64c12e8113019a) (w 0x5042ec80390012 0x101202bc05f0422 0x104171805d0ac6 0x15c1f8880d0422)))) (q (q (q (w 0x10601c805f0282 0xb7c286837f14e9 0xb242ff812f007a 0x4ec0f4804101a6) (w 0x19401c81150bb2 0x17c406814100ae 0x6e419d84048083 0x71404f80971162)) (q (w 0x4ec05883a5044a 0x61c20b83f10422 0xfc2ff80d300e6 0x26416f82db0022) (w 0x24030832f007a 0x15c0328115001e 0x20342ec80390282 0x574282820100be))) (q (q (w 0x309c039804118f2 0xf404c82e305be 0x3c0048061065e 0x203402b8065022a) (w 0x10602f81410072 0x16e06882db025d 0xfc02ec1c11101 0x19402d81dd0022)) (q (w 0x50402b8115101a 0x4ec01c805f0bb2 0xfc0e080a680c3 0x14c19b809680e7) (w 0x4bc034803d01a6 0x1cc00882df026a 0x16c030804100b2 0x4ec02b811500ca)))))) (q (q (q (q (q (w 0x20340a085d90072 0x2c52020c05f0422 0xb7c08f8193022a 0xe4004813b00d6) (w 0x17c40681410bb2 0x15e15a803880a7 0x15ec63c88a906f9 0x23ac05040598a72)) (q (w 0x440e9804100b2 0xcac12a805f00a6 0x16602f80410016 0x17fc14b84610349) (w 0xc843dd40618bb2 0x1a602080cb0ace 0x25c03482970141 0x40c02c806101a6))) (q (q (w 0x15c15d82e30016 0x16c00880410422 0x17c2ec8141022a 0x174029813b0072) (w 0x45402d8011007e 0x5042ec80390276 0x46029805f101a 0x5401f81c1032d)) (q (w 0x384066805b0262 0x4ec00881930226 0x5042ec80390012 0x14c02f8211101a) (w 0x5412f80ce8023 0x3342c2803f012e 0x27c083811301c2 0x44032806d0326)))) (q (q (q (w 0x504406821100a6 0x2402f813b0bb2 0x13ec15340098072 0x22c1a28a188023) (w 0x2424b4007800e 0xfe14a8c728073 0x157c162818d092d 0xe5415340418dde)) (q (w 0x11841e088250df6 0x56413084870916 0x3640fd8433088e 0xb1402080390e8a) (w 0x14441624041892e 0x10cc0d840418082 0x1d8c01c8c7f136a 0x1a0401f86330082))) (q (q (w 0xe6377855f0f7e 0x159430e403f98e6 0xdd2020c0cb0c4e 0x32c03c888d00ce) (w 0x10e4016405387b6 0x14a020c0cb0082 0x32c01640578512 0x15e02b817680b3)) (q (w 0x10606580411569 0x91202dc56507e1 0x201402c405d8196 0x32c02d813c80c3) (w 0x14c43d86d880cb 0x12437280f508c2 0x12c5598299044e 0x32c37389170c8a))))) (q (q (q (q (w 0x1242b286e50082 0x14e02c805d00c2 0x1b0202cc4610069 0x16440ab821d04ba) (w 0x32c419406783ae 0x14e032805300d3 0x72a032c28d00c1 0xd41758461090e)) (q (w 0x32c10a406d808a 0x1940d0806d155a 0x14c016855d0092 0x106065804100c2) (w 0x104029c0cb01b9 0xe601c87968083 0x19617581890615 0x32c016805b0081))) (q (q (w 0x16e3ef87808083 0x76c5798b8103f1 0x5403f406d8b22 0xa44011813f0f56) (w 0x287432240158082 0x159455686e70db2 0x7140844023809a 0x1b40d081a30d92)) (q (w 0x1b602e80cb04a6 0x1ce06588050099 0x1fe06588b90099 0x1bda042c28f0081) (w 0x16634d887b00b2 0xe34092810b0815 0x21e02e8041006a 0x2ab402e856500b1)))) (q (q (q (w 0x13404281a11126 0x1cc03f80490196 0x155c050405980ba 0x1fe02c80cb009a) (w 0xabc38f84611895 0x64c00580010172 0x21c03588b303b2 0x45c0d08c6b0b56)) (q (w 0x1c42c8808500da 0x8440a0813b03de 0x104065880d01aa 0x1644bb815d0222) (w 0x602e807f0092 0x68411080890359 0x1240008085022e 0x50440680d500fe))) (q (q (w 0x32c2c880590276 0x1a402e804100e2 0x188c25481808003 0x54148824701aa) (w 0x1c406585910276 0x1eac0d0400b8082 0x17402080cb0516 0x2c0658022802b)) (q (w 0x1740398049002a 0x20cc02080710002 0xa3c03040018196 0x1e4119400b8082) (w 0x17402480570512 0x2b7c01782b08047 0x1740a0857304ee 0x19c259893f03ae)))))))) (q (q (q (q (q (q (w 0x75c13481410636 0x7bc02480cb0342 0x2c011887300ba 0x4030804100e2) (w 0x31340ce83e4805f 0x17402080cb01d6 0x1741d8825080af 0x15c2b781de80b3)) (q (w 0x75c02c816b0086 0x1c402e80490342 0x10e06580010082 0x276402180d51441) (w 0x6840eb8269005e 0x32c2c881ef0016 0x124020800100e2 0x3112005c05d00c2))) (q (q (w 0x208c2f0817308ce 0x9a41da84f70e76 0x4ac15181ef016a 0x2e440ca81d70046) (w 0x684020807105be 0x32c000800b010a 0x14c02e80610092 0x2c0658ab48017)) (q (w 0x25411380608017 0x8e005800100ba 0x1644292829506e5 0x32c022805d0082) (w 0x6840248804805f 0x1c4017802d0046 0x4005805d0082 0xa4400a40018196)))) (q (q (q (w 0x1c400580010082 0x159402640018082 0x562b2813c8017 0x247a011c0010691) (w 0x457f402f8002 0x10e3fc8041882e 0x215a024c0011291 0x446540438086)) (q (w 0x9400780e480a7 0x234003815b0062 0x2152003c0010a22 0x2441d400f8086) (w 0x4f408c800f029e 0x1222007c00f0012 0x1ba012c3c308e2 0x8c20b40318606))) (q (q (w 0x10e00085928047 0x15e24e849f120d 0x93202cc513082d 0x13cc29b84db091a) (w 0x166202ec1cf0e1e 0x186088810d0f06 0x2472007c00f0f75 0x4233845b1322)) (q (w 0x252c4c088f880cf 0x7b2034c00108ce 0x157c028406b8abe 0x1b62af89a480a3) (w 0x157c36c406f81ae 0x1ce2af813280e3 0x166c1f1825b016d 0x86415b8005057a))))) (q (q (q (q (w 0x204244817f08ca 0x110404d843d00fa 0xd444f8811c800b 0x1194234810f0c8a) (w 0x1e6244846108c6 0x1430e828f0316 0x12ac2b3855f0d1a 0x15c24584cd081e)) (q (w 0x1f6038807301ce 0x62c07680790915 0x1524207856704e2 0x1e62af86e50ae6) (w 0xa5c30e80050fc9 0x157c372868d00f2 0x15c20784ab0ace 0xa8403e807100e6))) (q (q (w 0x35c0e4800f00de 0x1daa002c24500d6 0x1b4028406b9032 0x16002805181ae) (w 0x18d2019c0330df9 0x5dc219844f02da 0x1a82036c00b007a 0x5dc0ea844f0576)) (q (w 0x1b41e3800b007a 0x38a036c9a518c2 0x18ac005806f807a 0x1b9c0e582bb176a) (w 0x8f446a81e280e3 0x1c0437e8371007a 0x1ce36c870b0016 0xf403cc40102ed)))) (q (q (q (w 0x21ec230807880fb 0x1ce039807d009a 0x1bc0ea897b0c51 0x1b40398aad007a) (w 0x962036c38700e2 0xce019806b078e 0xa7c54f81e71045 0xbdc1698155012e)) (q (w 0x1ae289875504a6 0x3e4211899d0751 0x1fe420b800300d6 0x44a5848b0866) (w 0x1f2c3b5894b1566 0xe03680331296 0xb0c5da8bcf021d 0x1224238846f0fca))) (q (q (w 0x159c0c1878909e2 0x1c043c58783001e 0xc3c88aad081e 0x3c002806d0066) (w 0x3c002806d006e 0x1611880288007 0x4600880c102ed 0x2afa014c00313c9)) (q (w 0x37401e801107d6 0xa4632812d0792 0x2afa019c003001e 0x78c1628c0f013a) (w 0x3740968313007a 0x3c019802918ca 0xe0018ca70006 0xa6000844b13bd)))))) (q (q (q (q (q (w 0x214461e844f01c9 0xce000800d002e 0x323a01bc00103e1 0x1b6377806b84e6) (w 0x12241fb83510d45 0x273c1b7805d0916 0x10a414f82671742 0x41d683ab0666)) (q (w 0x24ac630805a80bb 0xa1c0cc805d0556 0xe40e8888f1532 0x2bfc20b80830076) (w 0x44a48001051a 0x2a64163806080b7 0x66401d82ab151e 0x85c0b782870336))) (q (q (w 0x318202ec08303a2 0x26d43e5848b123a 0xe402e8417037a 0x16e02d84330306) (w 0x9d427782fb0f61 0xf341e7836b090e 0x1d944a5846711f2 0x1d643ae875b0ed6)) (q (w 0x2e3a02dc56700b6 0x16c02ec1e3006a 0x2ec389405b807a 0x16c381803d00ba) (w 0x130c160400b8016 0x273c199851b18e6 0x1634041802109de 0xedc57f82ed082e)))) (q (q (q (w 0x2cac244837700f6 0x215c0008859078e 0x2c2ac882d07e6 0x1b9c4d280748017) (w 0x841c3806c8043 0x1b6437286e10956 0x12ac03540218002 0x60c01f405b8002)) (q (w 0x1b9c010880700b6 0x2c36c86e10dca 0x1da010c55f0017 0x16e000834917e2) (w 0x105c041894901bd 0x11a43228a4100b6 0x54c14989a50912 0x8437386e50dc2))) (q (q (w 0x642005c0010016 0xc5c25580d9088e 0x2a010c0010a22 0x2aa005c0011196) (w 0x2400a405b8636 0x2c030c3f1002b 0xfe01f87968017 0xc2a035c00b13c9)) (q (w 0x1eec0b1828d138a 0x222c2bf85f30576 0x1bdc23384f110fa 0x1b9c20b803f0016) (w 0x1b637881330dca 0xb9c1b4829f04cd 0x2943dd80dd00e3 0x1ac005831300da))))) (q (w 0x2472036c00b00aa 0x1ce1e783cd04ea 0x1bdc23384f100ea 0x1ba403681bd007e) (w 0x1bb42ad86e50de2 0x36c00b1012 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,223),(1,7600923351755734122527),(2,4169428075404805398542),(3,70730683811605593160278161),(4,1761313),(5,127006546542623),(7,16644571167),(8,76473745627640875797987442),(10,450593),(12,14161666199),(13,118210050277488),(14,34458075608697675058839570),(15,508960089374588960),(16,9187518998432672448654),(17,1925166),(18,563003285037490208),(19,1135035762783027242),(20,75264192600716640523985070),(21,927847082864812096),(22,1753174),(23,1925327),(24,1010196854678518968820970029081),(25,16711868611),(26,1139547609687761010),(27,75264635322574959376261330),(28,136904902713450),(29,1135035762783256590),(30,121510464962674),(31,15705055338),(32,1892398),(33,238),(34,139102583791803),(35,1135020362305347662),(36,1925351),(37,68725584355360),(38,14362820694),(39,7084112727038406942745),(40,138552290467872),(41,1892559),(42,15436562487),(43,62129185759311),(44,16040910894),(45,136355415646403),(46,76473745560084131131900018),(47,1581089),(48,33),(49,9335174018565024350322),(50,76473745623122429944791154),(51,64985297390511716848369690),(52,4827726035766840427570212727160863),(53,106115355271199),(54,623992509081560028777673916447),(55,9335174015815574036594),(56,76473745587105728426311794),(57,170161124192880507379636700403379284353056),(58,16912089142),(72,626472923997175621550437744754),(75,116561924391106),(82,1139539361538678898),(97,9298023806542314471454),(108,127008090284239),(109,977349845126438944),(110,1884374),(116,98968060395688),(121,8744265651027836411951),(126,1135033563759779872),(133,1121515617918664857),(141,436896997979709465),(144,1139547609419292786),(145,1058472920454586482),(146,1139532215182966941),(150,15436562490),(153,102258205515803),(155,9335174016363585175666),(158,14362001441),(163,7600707138843526643743),(164,14497276099),(168,7121285471904203939954),(169,2031731),(175,1121515618388508818),(179,1753143),(180,927794855458111517),(184,7600923302829010452512),(186,15973671026),(187,1139547609688113266),(188,76473192036149335736828076),(189,873796743799586950),(190,124804368777350),(193,129208120172658),(194,15435522103),(213,79171011657760),(215,942113),(217,9150639016132104618097),(218,9335173996571838972018),(219,121510061416480),(222,1433696),(225,71939609658246218816962674),(227,71939609680764216886542504),(234,1139547609687883890),(245,869297544030847121),(246,14563565622),(250,16644882544),(253,9187518998432672481474),(258,8671010164368804790386),(260,1139547609016713330),(261,3579060207453001220110),(271,1139547610694828146),(283,1597527),(284,4612194960923368480800),(290,1753203),(295,1017931725836279922),(297,129208120270962),(304,15705333875),(306,102816350888050),(310,1139547610627350707),(314,2535598340524258100406781188079688),(316,1139547610627408053),(321,6862751806950387998745),(324,139104933027954),(340,9334921798840191492241),(345,1139534964968824946),(354,15705358442),(357,14942425704640249831496),(359,123617277192009961460531234),(360,124259646742642),(371,1139547610090717298),(380,15436218384),(393,15705358563),(417,8781618567368733237383),(422,37783101309053013278023727),(435,1121520564580032626),(436,1139547610090455154),(438,1139547610761625714),(450,9003065053099081228402),(451,1139547610694869106),(459,846779546363838579),(471,9150625516333104226419),(477,8670969628123867521163),(491,1139547610493419634),(504,442401),(511,116010960453811),(512,119303521828896),(518,129207449084018),(523,1425454),(612,13282196222757367775272),(623,126456722620471),(692,16913465468),(715,1139535512979595432),(720,105559559102496),(724,614090199095229369017886130310),(735,80273610948720),(748,12886147105),(753,1139516821147582617),(871,1044962122311327951),(912,1925150),(917,1135012665119735840),(935,136354878455872),(954,16644882462),(989,2031846),(1012,79171347423262),(1015,8523413693780991524998),(1020,62126769430560),(1027,2031830),(1042,1040449725382910154),(1044,14899863727),(1046,16644685902),(1048,14362869824),(1049,1753118),(1059,16643448862),(1060,2031646),(1066,16644571200),(1067,2031728),(1068,2031712),(1087,15436283928),(1097,786519),(1102,14161494195),(1147,563012083009732682),(1149,3948017612972643049501),(1163,436899197539835933),(1166,563003285842886688),(1181,4169450602749730758703),(1184,414381199000559647),(1188,15772475614),(1189,563003285842821152),(1190,15436611648),(1200,914281307998478367),(1203,106114483200145),(1205,4612167953620597465117),(1214,1139540462862344379),(1215,129208119345182),(1217,1139544860908806301),(1225,562999986703556637),(1234,113256207884342),(1242,508960090113040416),(1257,508960090381475872),(1264,1139539913106481325),(1266,1884275),(1270,4612194978517702271008),(1273,4612194984016132972623),(1295,508942496047685664),(1299,8633724794875492614175),(1300,98967590600758),(1305,119311374639250),(1310,7084031653450363699214),(1315,932325396946477110),(1334,8781690634857772073094),(1335,15436619929),(1340,113253321924623),(1341,1040455773166624934),(1353,1071983720074961031),(1359,1071985919098724522),(1363,927847080649941007),(1364,7084112727590109184032),(1366,1753178),(1369,16913186940),(1372,1884190),(1374,1135035762783133774),(1375,16913318012),(1382,4169446099150908809230),(1387,4612194984014454841361),(1398,121510397894802),(1407,15503966383),(1410,7600923318222777221152),(1424,8191327264458147037330),(1429,2031706),(1436,138544975421470),(1438,7600923302829278887968),(1466,1139544861848379573),(1474,1134960438317154334),(1478,4612194984015662800913),(1479,136904432951468),(1484,927840490828922958),(1488,113256879095883),(1511,508966138030923808),(1524,4612167956917790162973),(1538,121510598287392),(1543,15436726350),(1545,9297807593624872656977),(1586,1884250),(1599,4169401060405050335257),(1607,15503966254),(1619,1884256),(1625,1884272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577929 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x37403680a500e1 0xc4c376855b0f76 0xf3413a406d8016 0x2c02a806c80e3) (w 0x1de00480dc80db 0x152036c00b00da 0x4455f40798016 0x1b7c4d2803d1296)) (q (w 0x24203dc7bb0dca 0x19c55f8011180a 0x291a033c0010f76 0x6ac4a0801d0166) (w 0x1a448e83cd079e 0x1ba437b807508ce 0x7637286f10dce 0x6ac1dd834302f5))) (q (q (w 0x82423081b7017e 0x143400c801d0022 0x374372807b00ce 0x1b9c03581330f76) (w 0x2c03680790dbe 0x4b400580770002 0x289c370400b8016 0x2274173401d8dca)) (q (w 0xe640e1406786d2 0x2e1433d406980ba 0x1a406c84330016 0x157c288804d03f6) (w 0x2c02a88470aca 0x134005866a809b 0x1a60058720809b 0x2e3a035c00b108d)))) (q (q (q (w 0x1a4035806700ca 0x2ce44e940658abe 0x2c33a868300cf 0x9a036c065009a) (w 0x1c0c0de841703a2 0xfc026806500da 0xf402e402780d2 0x13600588471066)) (q (w 0x19e4026834d0d11 0x19b401f86750d06 0x9c335404d8016 0x9e00586730016) (w 0x1760008829082d 0x196000894900a9 0x1a61b483ff05cd 0x2bfc20b80530099))) (q (q (w 0x19405280690626 0x136000855f00d6 0x36433a8ad7191d 0x42f586890d06) (w 0x18f40b187e90802 0x19b4344883317d2 0x9c02680550016 0x19ea013c065007e)) (q (w 0x2c82013c0270016 0x4048404d8002 0x1ae0be85a88003 0x29b2036c20d0a2d) (w 0x8343f74075841a 0x1ee106838480f3 0x5e203ec20d038d 0x834102407f841a))))) (q (q (q (q (w 0xa610680288103 0x4f2003c007082d 0x5401340858012 0x42005c00b0cd6) (w 0x2c0614011807a 0xda41368068804f 0x21e2af806500d3 0xdb2044c0410259)) (q (w 0x22e50f82bb01e6 0x222046c275090d 0x1c3400586f90ff2 0x3c4234089802a) (w 0x2c001408f8016 0x24e22780d88123 0x19404380410625 0x2440b84095811e))) (q (q (w 0x12bc1eb84330a22 0x194189800b0086 0x16842af808f010e 0xc4a04cc0950016) (w 0x194047808700a6 0x1a0c0458674810f 0x264043866f0cf6 0x254047855f0016)) (q (w 0x244184087802a 0x3642198aa88013 0x1c7c02a8831160a 0x2400580870e5e) (w 0xa0c31a40098016 0x20944b08600812b 0x122c1e083d11826 0xd0406c80070866)))) (q (q (q (w 0x21c032800b0006 0x159401680550012 0x1c01340998112 0x15404380650682) (w 0x19d2003c565005a 0x21c04c800700ce 0xc0498094800f 0xb400387cb0d06)) (q (w 0x21c00580550aca 0x18aa003c009011e 0x2240058093009e 0xc043879f011e) (w 0x224c01681850cf6 0x24044800b000e 0x1c3fc8008800f 0x18d41418682800f))) (q (q (w 0x1f2c004808f0126 0x2443414027810e 0x1c2b2802d004e 0x1e00a800900aa) (w 0x82004c0190001 0x1dd200ac1fb064a 0x3e029800b001e 0x3c18989e500d1)) (q (w 0x8e402980070dee 0xfc436c86db005e 0x17400386f10016 0x131c00f808c801f) (w 0x7e27884670a3a 0x865198aed02ed 0x2c36d80030cd5 0xa2001c00f000e)))))) (q (q (q (q (q (w 0x31c010400b8996 0x1c1f88002801f 0x1e01280308007 0x112012c02105cd) (w 0xa013c00302ea 0x7a4001402985ba 0x13e16b80028063 0xa02ac2b10005)) (q (w 0x994001406585b2 0x21e170800280d3 0xa044c5e30005 0x25f4001408d93c2) (w 0x2461b38002811f 0xa03dc07b0005 0xe5c001409583d6 0x26e2cb80028133))) (q (q (w 0xa04ec24f0005 0x114001409f9306 0x1fe03f8002808b 0xa050c1510005) (w 0x6c00140a38552 0x6e02b875c8007 0x10cc0b489b50c9d 0xf401a8063013e)) (q (w 0xb9c03480210006 0xc4c4f283690512 0x863dd805d0046 0x1dc010805d01f9) (w 0x1b9a010c041194e 0x12c556402393da 0x3a2020c02d1566 0x2dd2025c29312ce)))) (q (q (q (w 0x15e0c7807f04fa 0x17614980951731 0xeba031c1650145 0x2a4c03c4015802a) (w 0x560108511002a 0x1bc403cc7f90041 0x1b9447d864480ff 0x7f40478461024a)) (q (w 0x15c1498a290132 0x2c03f86db00ca 0x1b842ae8153005a 0x2e37782610042) (w 0x279400580150489 0x1242af866b04c2 0xa3402e400b93ca 0x1b3c0df807c802b))) (q (q (w 0x1b9202bc51114f6 0x1b8437b86f10046 0x2e00580508047 0x279400580d90489) (w 0xc02005c55f03da 0xa413c4051859e 0x1c11580508053 0x2e0d7800a800f)) (q (w 0x2c1c3801101b9 0x94c19d807480a3 0x17600580210a16 0x7d203ac7f90e9d) (w 0x1242ec874f00f2 0xac08d405180a2 0xc1203ec71f0c42 0x1e9c35687cb000e))))) (q (q (q (q (w 0x1fe43cc87650c6a 0x25fc028802100fa 0x17640058183005a 0x843fc8cb2800f) (w 0x1c03b8007129a 0x1c9c0158a3c800f 0x8438c8aa7000e 0x1e400140078e3e)) (q (w 0x82a028c00b0057 0x29e437086e7134a 0x84028802d0aca 0xbc003c0070bb2) (w 0x1de0298006805b 0xc03b87f91299 0xb9a03cc00b0042 0xb41898369001e))) (q (q (w 0x3e03c800b00ee 0x1dc007807510ad 0x1caa007c5d90042 0x36400184330ff2) (w 0x3c00580070042 0x2534003c00f0082 0x3c01580dc801f 0x1e2ec80070016)) (q (w 0x142c02280110f75 0x3e003800b004e 0x46005803d03a9 0x20b459580831599) (w 0x4401f88591092 0x2c03280210006 0x3e0078007008a 0x6cc2ac801d0cd5)))) (q (q (q (w 0x329c2338c7e8023 0x3c6078abf18ca 0x2ae400580030092 0x374024887f0092) (w 0x8b4264401d8092 0x2f3c165851f0baa 0x31fc00d83c713e6 0x12c02a401b89e2)) (q (w 0x73432a8091009e 0x23dc26e896b091a 0x6c5d08781028e 0x3c001803b09e2) (w 0x20c00584ab0ace 0x1c00e803f0042 0x1c4244402b82ce 0x58c32789170882))) (q (q (w 0x11c5c685fd002a 0x159c00580210eb2 0x1c3ad876b0eba 0x1d9400e800f0ec6) (w 0x74007802b157a 0x18ac4f68628802b 0x189431d86350057 0x19a00ac00f002a)) (q (w 0x1a0c33d8675001e 0xb400a8022805b 0x84021806d001e 0x156400d4015803a) (w 0x18ea00dc8590ad2 0x12ac001801b0056 0x84003803f0016 0x5400e800f100e))))))) (q (q (q (q (q (w 0x3c0118015105a 0x543dd80151092 0x200ac053001f 0xb9c1cf801902be) (w 0x27403281d506da 0x114013850d0626 0x3c3dd800b000e 0x28432d4001802a)) (q (w 0x6622d8993020a 0x641f080db0099 0x1e1c5c6846705f2 0x329c2b1809d0cfe) (w 0xe406e8abf1966 0xbc18980010042 0x54003800f0016 0x119c0398488800f))) (q (q (w 0x13c4374800b0033 0x1bbc37886e50dce 0x159c01780070dee 0x543dd8001001e) (w 0x13f41b6400180c2 0xa3c09081370136 0x372003c0010016 0x2c10f8007089e)) (q (w 0x137a003c0490002 0x2c00180210ff2 0x1bb44d28004801f 0x329c00786db14f2) (w 0x104010800b0006 0x1601780070092 0x1ac04b8031153d 0x48c04e82b300ba)))) (q (q (q (w 0x1e285800b04a6 0x1c41689ed0ad1 0x216442b8b2b0102 0x140058021100e) (w 0x102002c0050f76 0x184002400f80a2 0xff401b8166800b 0xf5c265809705a2)) (q (w 0x21c1b6839f0216 0xa2414b81b5006a 0x5600580010052 0x10400080931679) (w 0x1c7c38e872f08ce 0x1400a800e8037 0x3e00280150036 0x94227800900dd))) (q (q (w 0x2c1b482e700d2 0x6400140098002 0x158c27887a10016 0xb146538c65157e) (w 0xc4c004800b0006 0xc4c00480410ace 0x1b82007c005001e 0x1bc4005808b00a6)) (q (w 0x24c37040158042 0x1bdc278893b0082 0x1b6c00086f1002a 0x5601080050dde) (w 0x24118801f0ded 0x1ba42b3800b0de2 0xc4c37680210dca 0x1b6c37386ef002a))))) (q (q (q (q (w 0x2154002c005001e 0x3c3fc8856801f 0x160308021000a 0x2618980090f75) (w 0x12bc1cf810b07ad 0xd4043802506da 0x1ec28881b500de 0xa240218029052e)) (q (w 0x12400580010042 0x1c0088002801f 0x2c0008063001e 0x222003c005008a) (w 0x114005840d011a 0x1c0368001000a 0x1400580270042 0xbc0298008800f))) (q (q (w 0xa540024007800e 0x27b459540098002 0xc42c8569105a 0x24003800b100e) (w 0xe029800500be 0xc0028a6f0001 0x2001c31b0003 0x4c0004005801a)) (q (w 0x2600b8000800f 0x402c803300b5 0x1cdc20081488017 0x41e38565010a) (w 0x16fc399873d0dbe 0x1400380090002 0x42b186de800b 0x2004c743000f)))) (q (w 0x15c3a1400d846e 0xc0028737000e 0x22001c00d0002 0xc00087370016) (w 0x1a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h55 h59 h79 h91 h92 h95 h109 h112 h120 h123 h125 h128 h143
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577929 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1114 82),(R u98 Z2152 98),(R Z3908 u109 109)⟩,⟨Z318,(R u92 (R u82 Z1328 82) 92),(R u127 Z2425 127),(R Z3976 u79 79)⟩,⟨(R u92 Z611 92),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2799,(R Z4055 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1900 u109 109),Z3220,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1180 u95 95),Z2207,Z3925⟩,⟨Z381,(R u92 (R Z1445 u91 91) 92),(R u34 (R u18 Z2561 18) 34),Z3996⟩,⟨(R Z695 u142 142),(R u98 Z1731 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4071⟩,⟨Z949,(R u98 Z1949 98),Z3489,Z4141⟩⟩,⟨⟨Z185,Z1211,Z2241,Z3942⟩,⟨(R u65 Z447 65),Z1503,(R Z2646 u123 123),Z4021⟩,⟨Z780,Z1789,Z2995,Z4091⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2011,Z3644,Z4159⟩⟩,⟨⟨Z244,Z1268,Z2329,Z3958⟩,⟨Z542,Z1535,Z2733,(R Z4038 u91 91)⟩,⟨Z815,(R u98 Z1837 98),(R u63 (R u59 Z3035 59) 63),Z4108⟩,⟨Z1059,Z2064,Z3854,Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1121 82),(R u98 Z2161 98),Z3913⟩,⟨Z332,(R (R (R Z1362 u28 28) u31 31) u155 155),(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z3980 u79 79)⟩,⟨Z622,(R u92 Z1649 92),(R Z2805 u120 120),Z4059⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R (R Z3225 u125 125) u128 128),(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z125 65),Z1186,(R Z2217 u123 123),(R Z3930 u109 109)⟩,⟨Z401,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u98 (R u82 Z2587 82) 98),Z4006⟩,⟨Z707,(R u98 Z1737 98),Z2947,(R Z4075 u120 120)⟩,⟨(R Z964 u91 91),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3500,(R Z4146 u120 120)⟩⟩,⟨⟨Z194,Z1222,Z2253,Z3946⟩,⟨Z455,Z1510,Z2671,(R Z4025 u112 112)⟩,⟨Z784,Z1794,Z3004,(R Z4096 u120 120)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2020,Z3697,(R Z4163 u120 120)⟩⟩,⟨⟨Z282,(R Z1283 u91 91),Z2333,(R Z3963 u79 79)⟩,⟨(R (R Z563 u79 79) u91 91),Z1540,(R Z2750 u125 125),(R Z4042 u91 91)⟩,⟨(R (R Z826 u79 79) u112 112),Z1850,(R u59 Z3074 59),Z4112⟩,⟨Z1069,Z2094,Z3896,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u59 Z2173 59),Z3917⟩,⟨Z345,(R u92 Z1437 92),Z2512,Z3985⟩,⟨Z634,(R u34 (R u1 Z1668 1) 34),(R u127 Z2849 127),Z4063⟩,⟨(R u82 Z912 82),(R u98 Z1932 98),(R u127 Z3260 127),(R Z4132 u109 109)⟩⟩,⟨⟨(R u65 Z129 65),Z1191,(R Z2222 u123 123),Z3934⟩,⟨Z405,(R (R Z1495 u95 95) u125 125),Z2623,Z4011⟩,⟨Z719,(R u98 (R Z1745 u66 66) 98),(R (R Z2960 u123 123) u125 125),Z4079⟩,⟨Z970,Z1999,Z3613,Z4151⟩⟩,⟨⟨(R u65 Z226 65),(R Z1234 u120 120),Z2265,Z3950⟩,⟨Z497,Z1516,Z2693,(R Z4030 u120 120)⟩,⟨Z790,(R u34 Z1801 34),Z3017,Z4100⟩,⟨Z1038,Z2031,Z3774,Z4167⟩⟩,⟨⟨(R Z296 u66 66),Z1288,Z2343,(R Z3967 u79 79)⟩,⟨Z593,Z1546,Z2755,(R (R Z4046 u91 91) u120 120)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,(R u92 Z3117 92),Z4116⟩,⟨Z1076,(R Z2115 u109 109),Z3900,Z1076⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1167,Z2200,Z3921⟩,⟨(R Z352 u79 79),(R u92 (R Z1441 u91 91) 92),Z2539,Z3992⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 (R u65 Z1694 65) 98),Z2875,Z4067⟩,⟨Z922,(R u98 Z1942 98),Z3327,(R (R Z4137 u112 112) u120 120)⟩⟩,⟨⟨Z172,Z1199,Z2230,Z3938⟩,⟨(R u65 Z437 65),(R (R Z1499 u95 95) u125 125),(R Z2641 u123 123),Z4016⟩,⟨Z723,Z1778,Z2966,(R Z4083 u109 109)⟩,⟨(R u82 Z997 82),Z2007,Z3637,Z4155⟩⟩,⟨⟨(R u65 Z233 65),Z1248,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3954⟩,⟨Z513,Z1530,(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4034 u91 91)⟩,⟨Z795,(R u98 Z1827 98),(R u63 (R u59 Z3025 59) 63),(R Z4104 u109 109)⟩,⟨Z1052,(R (R Z2058 u112 112) u120 120),Z3813,Z1052⟩⟩,⟨⟨Z310,(R u82 Z1319 82),(R (R Z2376 u109 109) u112 112),(R (R Z3971 u79 79) u109 109)⟩,⟨(R u92 Z605 92),Z1550,Z2778,Z4050⟩,⟨(R u82 (R u65 Z862 65) 82),Z1881,(R (R (R Z3198 u61 61) u64 64) u190 190),(R Z4120 u120 120)⟩,⟨(R u82 Z1107 82),(R u34 Z2131 34),Z3904,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1115 82),(R u98 Z2154 98),(R Z3909 u112 112)⟩,⟨Z320,(R u92 (R u82 Z1329 82) 92),(R (R (R Z2430 u79 79) u109 109) u112 112),(R (R Z3977 u79 79) u120 120)⟩,⟨Z613,(R (R (R Z1630 u31 31) u64 64) u160 160),(R Z2800 u120 120),(R Z4056 u112 112)⟩,⟨(R u82 Z901 82),(R Z1903 u109 109),Z3221,(R Z4125 u109 109)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1181 u95 95),Z2209,Z3927⟩,⟨Z391,Z1447,(R u98 (R u82 Z2577 82) 98),(R Z3997 u109 109)⟩,⟨Z700,(R u98 Z1732 98),Z2912,Z4072⟩,⟨Z950,(R u98 Z1950 98),Z3491,Z4142⟩⟩,⟨⟨(R Z190 u66 66),Z1213,Z2242,Z3943⟩,⟨(R u65 Z449 65),Z1504,Z2647,Z4022⟩,⟨Z781,Z1790,Z2997,Z4092⟩,⟨(R u82 Z1008 82),Z2013,Z3651,Z4160⟩⟩,⟨⟨(R Z272 u2 2),Z1271,Z2330,Z3959⟩,⟨Z547,Z1536,Z2736,(R Z4039 u91 91)⟩,⟨Z817,(R u98 Z1838 98),(R u63 (R u59 Z3036 59) 63),Z4109⟩,⟨Z1063,Z2083,Z3866,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1126,(R u98 Z2163 98),(R Z3914 u120 120)⟩,⟨Z333,(R u92 Z1432 92),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3982⟩,⟨Z628,(R (R Z1656 u95 95) u128 128),(R u127 Z2843 127),Z4060⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),(R (R Z3226 u125 125) u128 128),(R (R Z4129 u109 109) u120 120)⟩⟩,⟨⟨(R u65 Z126 65),Z1187,(R Z2219 u123 123),(R Z3931 u112 112)⟩,⟨Z402,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2594,Z4008⟩,⟨Z713,(R u98 Z1739 98),Z2948,Z4076⟩,⟨(R Z965 u91 91),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3524,Z4147⟩⟩,⟨⟨(R u1 Z212 1),Z1225,Z2257,Z3947⟩,⟨Z462,Z1512,Z2681,Z4027⟩,⟨Z785,Z1795,Z3013,Z4097⟩,⟨(R u82 Z1012 82),Z2021,Z3726,(R Z4164 u120 120)⟩⟩,⟨⟨Z287,(R Z1285 u91 91),Z2337,(R (R Z3964 u79 79) u91 91)⟩,⟨(R (R Z564 u79 79) u91 91),Z1541,(R Z2751 u125 125),(R Z4043 u91 91)⟩,⟨(R (R Z827 u79 79) u112 112),Z1852,Z3111,Z4113⟩,⟨Z1070,Z2100,(R Z3897 u79 79),Z1070⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u59 Z2178 59),Z3918⟩,⟨(R Z348 u79 79),(R u92 Z1438 92),Z2525,Z3986⟩,⟨Z650,(R u34 (R u1 Z1669 1) 34),(R u127 Z2850 127),Z4064⟩,⟨(R u82 Z914 82),(R u98 Z1936 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z130 65),Z1192,Z2223,Z3935⟩,⟨Z406,(R (R Z1496 u95 95) u125 125),Z2624,Z4012⟩,⟨Z720,Z1746,(R (R Z2961 u123 123) u125 125),Z4080⟩,⟨(R u18 Z971 18),Z2002,Z3632,Z4152⟩⟩,⟨⟨(R u65 Z227 65),Z1235,Z2269,(R Z3951 u109 109)⟩,⟨Z498,Z1527,(R Z2696 u120 120),Z4031⟩,⟨Z792,(R u34 Z1810 34),(R u63 (R u59 Z3019 59) 63),Z4101⟩,⟨Z1044,Z2034,Z3794,Z1044⟩⟩,⟨⟨Z300,(R u18 Z1293 18),Z2345,(R Z3968 u79 79)⟩,⟨(R u92 Z594 92),Z1547,Z2762,(R Z4047 u91 91)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1868,(R (R Z3118 u123 123) u128 128),Z4117⟩,⟨(R u18 Z1081 18),(R Z2116 u109 109),(R Z3901 u91 91),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨Z88,(R Z1176 u95 95),Z2201,Z3922⟩,⟨Z353,(R u92 (R Z1442 u91 91) 92),(R u34 (R u18 Z2551 18) 34),Z3993⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 (R u65 Z1695 65) 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4068⟩,⟨Z934,(R u98 Z1943 98),Z3328,(R Z4138 u112 112)⟩⟩,⟨⟨Z174,Z1200,Z2235,Z3939⟩,⟨(R u65 Z440 65),Z1500,(R Z2642 u123 123),(R Z4017 u91 91)⟩,⟨Z777,Z1780,Z2989,(R Z4084 u109 109)⟩,⟨(R u92 (R u82 Z998 82) 92),Z2008,Z3639,Z4156⟩⟩,⟨⟨(R u65 Z237 65),Z1254,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3955⟩,⟨Z518,Z1532,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4035 u91 91)⟩,⟨Z796,(R u98 Z1828 98),(R u63 (R u59 Z3029 59) 63),(R Z4105 u112 112)⟩,⟨Z1053,(R (R Z2061 u112 112) u120 120),Z3816,Z1053⟩⟩,⟨⟨Z314,(R u82 Z1322 82),(R (R Z2377 u109 109) u112 112),(R (R Z3972 u79 79) u112 112)⟩,⟨Z606,Z1552,Z2787,Z4052⟩,⟨(R u82 (R u65 Z864 65) 82),Z1882,(R (R (R Z3199 u61 61) u64 64) u190 190),Z4121⟩,⟨(R u82 Z1108 82),(R u98 Z2145 98),Z3905,(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1119 82),(R u98 Z2157 98),Z3910⟩,⟨Z329,(R u82 Z1332 82),(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z3978 u79 79)⟩,⟨Z618,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R Z2801 u120 120),Z4057⟩,⟨(R u82 Z902 82),(R Z1904 u109 109),Z3223,(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z116 65),Z1182,Z2211,Z3928⟩,⟨Z398,(R (R (R Z1469 u31 31) u61 61) u157 157),(R u98 (R u82 Z2583 82) 98),(R Z3998 u109 109)⟩,⟨Z701,(R u98 Z1735 98),(R u59 Z2928 59),Z4073⟩,⟨Z953,Z1955,Z3495,Z4144⟩⟩,⟨⟨(R Z191 u66 66),Z1214,Z2247,(R Z3944 u91 91)⟩,⟨(R u65 Z450 65),Z1507,Z2652,Z4023⟩,⟨Z782,Z1791,Z2998,Z4094⟩,⟨(R u82 Z1009 82),Z2016,Z3665,Z4161⟩⟩,⟨⟨Z275,Z1280,Z2331,Z3960⟩,⟨(R (R Z559 u79 79) u91 91),Z1538,(R Z2747 u125 125),(R (R Z4040 u91 91) u109 109)⟩,⟨Z820,(R u98 Z1839 98),(R u63 (R u59 Z3037 59) 63),(R Z4110 u120 120)⟩,⟨Z1064,Z2088,Z3868,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1129,Z2166,Z3915⟩,⟨Z336,(R u92 Z1433 92),Z2488,(R Z3983 u91 91)⟩,⟨Z630,(R u34 (R u1 Z1663 1) 34),(R u127 Z2846 127),(R Z4061 u120 120)⟩,⟨(R u82 Z909 82),(R u34 Z1918 34),(R (R Z3227 u125 125) u128 128),(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z127 65),Z1189,(R Z2220 u123 123),Z3932⟩,⟨Z403,Z1478,(R u59 Z2603 59),(R Z4009 u120 120)⟩,⟨Z716,(R u98 Z1740 98),Z2958,Z4077⟩,⟨(R Z967 u91 91),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3525,Z4148⟩⟩,⟨⟨(R u1 Z213 1),(R Z1230 u120 120),Z2258,Z3948⟩,⟨Z486,Z1513,Z2682,Z4028⟩,⟨Z786,Z1799,Z3015,Z4098⟩,⟨Z1023,Z2025,Z3729,Z4165⟩⟩,⟨⟨Z288,Z1286,Z2339,(R Z3965 u79 79)⟩,⟨Z565,Z1542,(R Z2752 u125 125),(R Z4044 u91 91)⟩,⟨(R (R Z828 u79 79) u112 112),Z1854,(R u92 Z3112 92),(R Z4114 u109 109)⟩,⟨Z1072,Z2106,Z3898,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2197,(R Z3919 u79 79)⟩,⟨(R Z350 u79 79),(R u92 Z1439 92),Z2537,Z3987⟩,⟨Z652,(R u98 (R u65 Z1689 65) 98),(R u127 Z2852 127),Z4065⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1937 98),Z3317,(R Z4135 u112 112)⟩⟩,⟨⟨Z139,Z1197,Z2224,(R Z3936 u120 120)⟩,⟨(R u1 Z426 1),(R (R Z1497 u95 95) u125 125),Z2632,Z4014⟩,⟨Z721,Z1770,(R (R Z2964 u123 123) u125 125),Z4081⟩,⟨(R u18 Z974 18),Z2005,Z3633,Z4153⟩⟩,⟨⟨(R u65 Z231 65),Z1236,(R Z2271 u112 112),(R Z3952 u112 112)⟩,⟨(R Z509 u66 66),Z1528,(R Z2699 u120 120),Z4032⟩,⟨Z793,(R u34 Z1813 34),(R u63 (R u59 Z3023 59) 63),Z4102⟩,⟨Z1046,Z2041,Z3799,Z1046⟩⟩,⟨⟨Z308,(R u18 Z1306 18),Z2374,(R Z3969 u79 79)⟩,⟨(R u92 Z597 92),Z1548,Z2767,(R Z4048 u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1875,Z3177,Z4118⟩,⟨(R u18 Z1087 18),(R u34 Z2119 34),Z3902,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1177 u95 95),Z2203,(R Z3923 u91 91)⟩,⟨(R Z375 u136 136),(R u92 (R Z1443 u91 91) 92),(R u34 (R u18 Z2557 18) 34),Z3994⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 (R Z1729 u2 2) 34),(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4069 u109 109)⟩,⟨Z935,(R u98 Z1944 98),Z3380,(R Z4139 u112 112)⟩⟩,⟨⟨Z177,Z1202,Z2236,(R Z3940 u79 79)⟩,⟨(R u65 Z443 65),Z1501,(R Z2644 u123 123),Z4019⟩,⟨Z778,Z1781,Z2992,(R Z4086 u112 112)⟩,⟨(R u82 Z999 82),Z2009,Z3641,Z4157⟩⟩,⟨⟨(R u65 Z238 65),Z1259,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3956⟩,⟨Z519,Z1533,(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4036 u91 91)⟩,⟨Z797,(R u98 Z1829 98),(R u63 (R u59 Z3030 59) 63),Z4106⟩,⟨Z1057,(R (R Z2062 u112 112) u120 120),Z3823,Z1057⟩⟩,⟨⟨Z315,(R u82 Z1323 82),(R (R Z2378 u109 109) u112 112),(R Z3974 u79 79)⟩,⟨(R u92 Z608 92),Z1606,Z2788,Z4053⟩,⟨(R u82 (R u65 Z866 65) 82),Z1888,(R (R (R Z3200 u61 61) u64 64) u190 190),Z4122⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),Z3906,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1120 82),(R u98 Z2160 98),Z3912⟩,⟨Z330,(R u59 Z1356 59),(R (R (R Z2458 u47 47) u64 64) u176 176),(R Z3979 u79 79)⟩,⟨Z621,(R u92 Z1643 92),(R Z2802 u120 120),Z4058⟩,⟨(R u82 Z903 82),Z1905,(R (R Z3224 u125 125) u128 128),(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z117 65),Z1184,Z2214,Z3929⟩,⟨Z400,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u98 (R u82 Z2586 82) 98),(R Z4000 u112 112)⟩,⟨Z704,(R u98 Z1736 98),Z2946,Z4074⟩,⟨Z962,Z1958,Z3496,(R Z4145 u120 120)⟩⟩,⟨⟨(R Z193 u66 66),Z1216,Z2252,Z3945⟩,⟨(R u65 Z452 65),Z1509,Z2653,(R Z4024 u109 109)⟩,⟨Z783,Z1792,Z3003,(R Z4095 u120 120)⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2019,Z3690,(R Z4162 u120 120)⟩⟩,⟨⟨Z276,(R Z1282 u91 91),Z2332,(R Z3962 u79 79)⟩,⟨(R (R Z561 u79 79) u91 91),Z1539,(R Z2748 u125 125),(R (R Z4041 u91 91) u112 112)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1841 98),Z3071,Z4111⟩,⟨Z1065,Z2093,Z3895,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1130,Z2170,Z3916⟩,⟨Z342,(R u92 Z1436 92),Z2499,(R Z3984 u91 91)⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),(R u127 Z2847 127),Z4062⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),(R Z3229 u128 128),(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z128 65),Z1190,(R Z2221 u123 123),Z3933⟩,⟨Z404,Z1490,Z2621,(R Z4010 u120 120)⟩,⟨Z718,(R u98 Z1742 98),(R (R Z2959 u123 123) u125 125),Z4078⟩,⟨(R Z969 u91 91),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3553,Z4150⟩⟩,⟨⟨(R u65 Z225 65),(R Z1231 u120 120),Z2259,Z3949⟩,⟨Z489,Z1515,Z2683,Z4029⟩,⟨Z787,(R u34 Z1800 34),Z3016,Z4099⟩,⟨Z1032,Z2028,Z3756,Z4166⟩⟩,⟨⟨Z293,(R Z1287 u91 91),Z2341,(R Z3966 u79 79)⟩,⟨Z592,Z1545,Z2753,(R Z4045 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1855,(R u92 Z3113 92),(R Z4115 u112 112)⟩,⟨Z1074,(R Z2112 u109 109),Z3899,Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2198,Z3920⟩,⟨(R Z351 u79 79),(R u92 Z1440 92),Z2538,Z3988⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 (R u65 Z1692 65) 98),(R Z2855 u120 120),Z4066⟩,⟨Z917,(R u98 Z1938 98),Z3318,(R Z4136 u112 112)⟩⟩,⟨⟨Z146,Z1198,Z2228,Z3937⟩,⟨(R Z429 u137 137),(R Z1498 u125 125),Z2636,Z4015⟩,⟨Z722,Z1777,Z2965,Z4082⟩,⟨(R u18 Z983 18),Z2006,Z3635,(R Z4154 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z1247,(R Z2275 u112 112),Z3953⟩,⟨(R Z510 u66 66),Z1529,Z2710,Z4033⟩,⟨Z794,(R u98 Z1826 98),(R u63 (R u59 Z3024 59) 63),Z4103⟩,⟨Z1051,Z2044,Z3800,Z1051⟩⟩,⟨⟨Z309,(R u92 (R u82 Z1316 82) 92),Z2375,(R Z3970 u79 79)⟩,⟨(R u92 Z599 92),Z1549,Z2776,(R Z4049 u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1877,Z3197,Z4119⟩,⟨(R u82 Z1103 82),(R u34 Z2128 34),Z3903,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1179 u95 95),Z2205,Z3924⟩,⟨(R Z378 u136 136),(R u92 (R Z1444 u91 91) 92),(R u34 (R u18 Z2560 18) 34),Z3995⟩,⟨Z671,(R u98 Z1730 98),(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4070 u112 112)⟩,⟨Z941,(R u98 Z1948 98),Z3488,(R Z4140 u112 112)⟩⟩,⟨⟨Z184,Z1210,Z2240,Z3941⟩,⟨(R u65 Z446 65),Z1502,(R Z2645 u123 123),Z4020⟩,⟨Z779,Z1782,Z2994,Z4090⟩,⟨(R u82 Z1000 82),Z2010,Z3642,(R Z4158 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z1267,(R (R (R Z2302 u47 47) u61 61) u173 173),(R Z3957 u120 120)⟩,⟨Z531,Z1534,(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4037 u91 91)⟩,⟨Z814,(R u98 Z1836 98),(R u63 (R u59 Z3031 59) 63),Z4107⟩,⟨Z1058,(R (R Z2063 u112 112) u120 120),Z3848,Z1058⟩⟩,⟨⟨Z317,(R u92 (R u82 Z1325 82) 92),(R (R Z2379 u109 109) u112 112),(R Z3975 u79 79)⟩,⟨(R u92 Z610 92),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2789,Z4054⟩,⟨(R u18 Z890 18),Z1894,(R (R (R Z3201 u61 61) u64 64) u190 190),Z4123⟩,⟨(R u82 Z1113 82),(R u98 Z2151 98),Z3907,(R u82 Z1113 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
