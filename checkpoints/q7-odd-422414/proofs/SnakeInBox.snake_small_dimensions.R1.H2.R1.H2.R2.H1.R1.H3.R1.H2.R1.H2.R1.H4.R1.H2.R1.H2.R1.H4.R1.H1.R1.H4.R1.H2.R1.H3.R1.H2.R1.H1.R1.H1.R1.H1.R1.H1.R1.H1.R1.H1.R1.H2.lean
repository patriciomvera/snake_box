import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2546102 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3342709) (lf 141838208024582) (lf 141838208024582)) (lf 1433647) (lf 129206509461643) (lf 139104127639725)) (node (node (lf 96216999387271) (lf 131953073193006) (lf 96216999387271) (lf 96216999387271)) (lf 133603213631667) (lf 63227623530515) (lf 139104933028053)) (node (node (lf 10404224881745549475850) (lf 138555109113976) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 33539064422427) (lf 136903762043081) (lf 3482023)) (node (lf 100616656707719) (lf 869298094524989600) (lf 16242229475) (lf 3162443))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (lf 35737416622125) (lf 15906480331) (lf 1892527)) (node (node (lf 7674638256168252833928) (lf 128655343566906) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443154611) (lf 1089988771796639890) (lf 136905641238745)) (node (lf 51131384569883) (lf 35738222026805) (lf 990912328639266970) (lf 3309861)) (node (lf 11879653543) (lf 56630151012359) (lf 1908841) (lf 3359067))) (node (node (node (lf 5033287691) (lf 133050571571216) (lf 5033287691) (lf 5033287691)) (lf 97318524493969) (lf 12322848423038629232654) (lf 1085497268139327664)) (node (node (lf 14161240211) (lf 128656685744206) (lf 14161240211) (lf 14161240211)) (lf 101167352135846) (lf 14832803989) (lf 14020102025498287898684)) (node (lf 1318945) (lf 95509714830349899516968988) (lf 139103053766861) (lf 3309875)) (node (lf 58827026554891) (lf 5973286983) (lf 136904835670185) (lf 3359079))) (node (node (node (lf 112709673787531) (lf 1490998) (lf 112709673787531) (lf 112709673787531)) (lf 32439284441139) (lf 7583965257) (lf 2007157)) (node (node (lf 117657878806662) (lf 136354072559706) (lf 117657878806662) (lf 117657878806662)) (lf 4362543145) (lf 118761685827734) (lf 8658067521)) (node (lf 1482921) (lf 139100905906333) (lf 6376071249) (lf 3375425)) (node (lf 3288703019) (lf 1663051) (lf 15772442827) (lf 3285391)))) (node (node (node (node (lf 9799024774) (lf 3449251) (lf 9799024774) (lf 9799024774)) (lf 25841409253391) (lf 1053962173263995018) (lf 1135039063399416012)) (node (node (lf 927837190414786698) (lf 113261912113206) (lf 927837190414786698) (lf 927837190414786698)) (lf 1089971177462849682) (lf 12470404365078758055954) (lf 1117027414004367540)) (node (lf 120407060603019) (lf 1414162721943142426) (lf 51133398212635) (lf 3211535)) (node (lf 127005875298439) (lf 106115221553312) (lf 1612345848116297798) (lf 3359055))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 14027432077) (lf 62129722695761)) (node (node (lf 5570224147) (lf 113262583201856) (lf 5570224147) (lf 5570224147)) (lf 9002857885867424759956) (lf 6241820755) (lf 136905574121688)) (node (lf 103914654638235) (lf 33539064504349) (lf 6241869901) (lf 3326247)) (node (lf 12416589993) (lf 118211393167559) (lf 66527500755017) (lf 3244381))) (node (node (node (lf 11476770955) (lf 102265050841116) (lf 11476770955) (lf 11476770955)) (lf 132504104607917) (lf 14027448463) (lf 1666395641519816786)) (node (node (lf 3557007381) (lf 138552290541646) (lf 3557007381) (lf 3557007381)) (lf 1515577) (lf 47834326425623) (lf 139104127525053)) (node (lf 2214830097) (lf 139101174472891) (lf 139103053652125) (lf 3424567)) (node (lf 102816082665643) (lf 7047159881) (lf 59930565173323) (lf 3506535))) (node (node (node (lf 112711552868493) (lf 1753174) (lf 112711552868493) (lf 112711552868493)) (lf 32439284424723) (lf 114912858316945) (lf 68727329415253)) (node (node (lf 5973155863) (lf 133056342933606) (lf 5973155863) (lf 5973155863)) (lf 106115288719541) (lf 5973401673) (lf 1056881)) (node (lf 30239724216359) (lf 1581121) (lf 12986931216839938277408) (lf 3506497)) (node (lf 7315365933) (lf 50033081278475) (lf 1941613) (lf 3457393)))) (node (node (node (node (lf 4764852231) (lf 3375485) (lf 4764852231) (lf 4764852231)) (lf 1360112928808026126) (lf 7315497035) (lf 1974507)) (node (node (lf 82209907429036952849072140) (lf 131953610063926) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4094074931) (lf 133605092925651) (lf 66528306077785)) (node (lf 837755303000948874) (lf 102816351084699) (lf 12765570287405265141786) (lf 3522841)) (node (lf 1384489) (lf 1679561) (lf 15638257891) (lf 3162451))) (node (node (node (lf 92918464454791) (lf 102264245534736) (lf 92918464454791) (lf 92918464454791)) (lf 62125695688721) (lf 8707854109071898132620) (lf 13577380161132188991568)) (node (node (lf 82814444134824463330082835) (lf 128655746220096) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1396146674501828646) (lf 7852499029) (lf 2072701)) (node (lf 121508719763613) (lf 68723570860061) (lf 8389369941) (lf 3359023)) (node (lf 15637881001) (lf 118211393151111) (lf 13282196222757367775272) (lf 3440993))) (node (node (node (lf 13624270987) (lf 119857237147676) (lf 13624270987) (lf 13624270987)) (lf 132503030800529) (lf 1712209) (lf 134706483716307)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (lf 4362543159) (lf 12617996332616565440534) (lf 139104060407996)) (node (lf 532513) (lf 139100906021037) (lf 1135028616763637916) (lf 3359035)) (node (lf 102816082649227) (lf 13490512009) (lf 1630362445917470762) (lf 3359083))) (node (node (node (lf 25839664226311) (lf 1966192) (lf 25839664226311) (lf 25839664226311)) (lf 11289668611578937106450) (lf 132505178579089) (lf 13724918087124272185396)) (node (node (lf 10330573028833030750216) (lf 133056611369066) (lf 10330573028833030750216) (lf 10330573028833030750216)) (lf 136901614297257) (lf 8120901717) (lf 3187075)) (node (lf 56628540203047) (lf 35737953509409) (lf 12987084339227268874272) (lf 3195205)) (node (lf 15906218155) (lf 12175328519691929477130) (lf 68726792478797) (lf 3359091)))) (node (node (node (node (lf 9597689991) (lf 3506557) (lf 9597689991) (lf 9597689991)) (lf 11745452199) (lf 5436448781) (lf 1925351)) (node (node (lf 7674566190327676371080) (lf 113262180548666) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852236853) (lf 133605092909203) (lf 13872528070710125199448)) (node (lf 981886983751221386) (lf 103366643761306) (lf 120410684874907) (lf 3178789)) (node (lf 7046832169) (lf 1630279) (lf 15504007367) (lf 3424599))) (node (node (node (lf 109962438246537) (lf 119856431841296) (lf 109962438246537) (lf 109962438246537)) (lf 62126769446929) (lf 43435743043599) (lf 16175177937)) (node (node (lf 10403111059) (lf 138551351017536) (lf 10403111059) (lf 10403111059)) (lf 101717107957927) (lf 14832836821) (lf 68726792364093)) (node (lf 8117414157133615939732) (lf 68723839311917) (lf 8389369885) (lf 3506479)) (node (lf 58827026571307) (lf 1035941177416278150) (lf 136904835915945) (lf 3539297))) (node (node (node (lf 7453250302387237781643) (lf 133051376877596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8855234388183685070992) (lf 5436465169) (lf 134156727894226)) (node (node (lf 47832446984199) (lf 126458467762266) (lf 47832446984199) (lf 47832446984199)) (lf 8120639543) (lf 118211661586583) (lf 25636634718)) (node (lf 12886220956) (lf 106115557073053) (lf 778319) (lf 3522875)) (node (lf 1053937981860438154) (lf 15638143177) (lf 15906726091) (lf 3506539))) (node (node (node (lf 43433863536647) (lf 100067235512366) (lf 43433863536647) (lf 43433863536647)) (lf 100617462112403) (lf 1728595) (lf 136905641320661)) (node (node (lf 32437539397643) (lf 136355548954736) (lf 32437539397643) (lf 32437539397643)) (lf 1116994424628740264) (lf 729161) (lf 3293443)) (node (lf 10847144907794660253702) (lf 11806492703664302850080) (lf 194621209362531) (lf 3342661)) (node (lf 12684992653) (lf 120410282221707) (lf 13429788191944845393964) (lf 3506547))))) (node (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (lf 26941189349415) (lf 129207314768011) (lf 139104396091597)) (node (node (lf 113809185431687) (lf 136351119769646) (lf 113809185431687) (lf 113809185431687)) (lf 133602945163411) (lf 63228026216531) (lf 139104933028021)) (node (lf 102814874558611) (lf 1414163272303001642) (lf 119311374647496) (lf 3514795)) (node (lf 127005875314855) (lf 106115490054320) (lf 16242262243) (lf 3195211))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (lf 26941189365777) (lf 13758980237) (lf 1695919)) (node (node (lf 1204243) (lf 131953878499386) (lf 1204243) (lf 1204243)) (lf 12685090997) (lf 1089990970819895442) (lf 136905641238713)) (node (lf 51131384602653) (lf 35738222026797) (lf 120410617757850) (lf 3326245)) (node (lf 12416524455) (lf 56630687883271) (lf 66528037642343) (lf 3391835))) (node (node (node (lf 2885902347) (lf 136349106503696) (lf 2885902347) (lf 2885902347)) (lf 106114751783057) (lf 114912858300615) (lf 1990771)) (node (node (lf 14161436819) (lf 131955220676686) (lf 14161436819) (lf 14161436819)) (lf 101167352135830) (lf 16443416725) (lf 139104664527069)) (node (lf 4362346525) (lf 106115557187765) (lf 121510733389981) (lf 3326259)) (node (lf 58827831861259) (lf 7047028807) (lf 1080992019110232232) (lf 3408231))) (node (node (node (lf 95118293049483) (lf 1523770) (lf 95118293049483) (lf 95118293049483)) (lf 63225610018867) (lf 5436416017) (lf 68727597867123)) (node (node (lf 117659959222418) (lf 138553095848026) (lf 117659959222418) (lf 117659959222418)) (lf 66524816023593) (lf 118211594469526) (lf 8658034801)) (node (lf 1482925) (lf 7084401006900703232156) (lf 6241853521) (lf 3408193)) (node (lf 4094009387) (lf 50033081294923) (lf 15772442795) (lf 3375473)))) (node (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (lf 1360113478899417126) (lf 1679437) (lf 1135039063399415980)) (node (node (lf 927837190414786694) (lf 119858981978166) (lf 927837190414786694) (lf 927837190414786694)) (lf 1089973376486105234) (lf 12470512451469814947858) (lf 1135041812513849524)) (node (lf 120409073885339) (lf 103916399648939) (lf 12765570287955625001034) (lf 3490065)) (node (lf 819750800968704134) (lf 696393) (lf 1612345848116297766) (lf 3408207))) (node (node (node (lf 13356032135) (lf 1179664) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 15906611405) (lf 62129722695729)) (node (node (lf 3422773267) (lf 117660629778496) (lf 3422773267) (lf 3422773267)) (lf 1499191) (lf 7852433491) (lf 136905574121656)) (node (lf 121506840682651) (lf 68723570860085) (lf 8389369947) (lf 3162411)) (node (lf 11879653513) (lf 113812943986823) (lf 66527500754985) (lf 3318163))) (node (node (node (lf 13624254603) (lf 105563585773596) (lf 13624254603) (lf 13624254603)) (lf 132503030833297) (lf 13893198023) (lf 1666395641519816754)) (node (node (lf 5704491029) (lf 119861129461846) (lf 5704491029) (lf 5704491029)) (lf 35737953558581) (lf 12617996333166656897094) (lf 139104597410012)) (node (lf 4362346525) (lf 103916399665309) (lf 1135028616763703500) (lf 3473719)) (node (lf 96218878664843) (lf 14027399367) (lf 59930565173291) (lf 3211625))) (node (node (node (lf 918828892453707914) (lf 1785946) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225878470707) (lf 132505178595529) (lf 68727329415221)) (node (node (lf 5973155861) (lf 136354877866086) (lf 5973155861) (lf 5973155861)) (lf 136901614297269) (lf 8120901719) (lf 8657969217)) (node (lf 56628003282983) (lf 35738222010417) (lf 12987084340327049003040) (lf 3522881)) (node (lf 11879686315) (lf 58829174300683) (lf 68727060930667) (lf 3482023)))) (node (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (lf 97318524510375) (lf 5167996941) (lf 1974503)) (node (node (lf 82209907429036952849072136) (lf 136351656640566) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7852171315) (lf 133605361361107) (lf 66528306077753)) (node (lf 981870491076804746) (lf 846779546229620890) (lf 121510733439179) (lf 3244315)) (node (lf 3288670247) (lf 1745097) (lf 128108608643271) (lf 3293523))) (node (node (node (lf 110510650499207) (lf 105562780467216) (lf 110510650499207) (lf 110510650499207)) (lf 62126769446957) (lf 1695823) (lf 13577380161132188991536)) (node (node (lf 10403094675) (lf 131954281152576) (lf 10403094675) (lf 10403094675)) (lf 1396146674501828630) (lf 14564368595) (lf 68727329366109)) (node (lf 121508719730829) (lf 35738221977629) (lf 6241820701) (lf 3408175)) (node (lf 15637749897) (lf 127008023044231) (lf 13282196226605859799080) (lf 3473761))) (node (node (node (lf 11476885643) (lf 126454307012636) (lf 11476885643) (lf 11476885643)) (lf 132504104607889) (lf 5436465229) (lf 134706483716275)) (node (node (lf 3691175955) (lf 133055269191766) (lf 3691175955) (lf 3691175955)) (lf 66524816023607) (lf 119311441748167) (lf 1139544861982818492)) (node (lf 4362346513) (lf 139100906021021) (lf 1135028616360984732) (lf 3391803)) (node (lf 129205167055019) (lf 14564335817) (lf 1630362445917274154) (lf 3391851))) (node (node (node (lf 43431850270727) (lf 1982578) (lf 43431850270727) (lf 43431850270727)) (lf 11289920813158069854226) (lf 132505178546321) (lf 13724936101522781667380)) (node (node (lf 1269787) (lf 136355146301546) (lf 1269787) (lf 1269787)) (lf 136902151184565) (lf 729173) (lf 3195139)) (node (lf 56628003266567) (lf 11806492703664571351088) (lf 1859683) (lf 3227973)) (node (lf 12685025453) (lf 120410416455883) (lf 68726792478765) (lf 3391859)))) (node (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (lf 11745452175) (lf 7315628109) (lf 1925327)) (node (node (lf 7674638247921714299016) (lf 117660227125306) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12416622771) (lf 133605361344659) (lf 13872528070710125199416)) (node (lf 1286173) (lf 846779546229620890) (lf 120960977617098) (lf 3195173)) (node (lf 3825541129) (lf 56630151028807) (lf 15504007335) (lf 3473751))) (node (node (node (lf 1138699) (lf 126453501706256) (lf 1138699) (lf 1138699)) (lf 106114751783085) (lf 12322848423588720623686) (lf 16175177905)) (node (node (lf 12013723795) (lf 117661569302606) (lf 12013723795) (lf 12013723795)) (lf 101717107957911) (lf 16443449557) (lf 14020102025498824900700)) (node (lf 8117414157133615939724) (lf 68723839311901) (lf 105181121517887267174711324) (lf 3522863)) (node (lf 58827831877675) (lf 1035945575462789254) (lf 136905372803273) (lf 3162467))) (node (node (node (lf 1155085) (lf 136349911810076) (lf 1155085) (lf 1155085)) (lf 8855301943827497320592) (lf 62127843434513) (lf 134156727894194)) (node (node (lf 118209782145171) (lf 128657491050586) (lf 118209782145171) (lf 118209782145171)) (lf 4362543157) (lf 118761685926086) (lf 8658067577)) (node (lf 368681) (lf 139101174472877) (lf 6376087639) (lf 3277117)) (node (lf 1053944578930204810) (lf 14564270217) (lf 15906726059) (lf 3178861))) (node (node (node (lf 9961593089371192508422) (lf 105564793733166) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 133602945179827) (lf 63227757764691) (lf 136905641320629)) (node (node (lf 50031738724379) (lf 138554572243056) (lf 50031738724379) (lf 50031738724379)) (lf 1116998273120764072) (lf 991321) (lf 3326211)) (node (lf 10847144912192706764806) (lf 106115557171377) (lf 194621209395299) (lf 3162439)) (node (lf 15906349229) (lf 129206375243915) (lf 13429788193594314162220) (lf 3539315))))) (node (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (lf 26941189349391) (lf 1053962173398221003) (lf 139104396091565)) (node (node (lf 113811198697611) (lf 102266795671606) (lf 113811198697611) (lf 113811198697611)) (lf 133603213598867) (lf 63227757748243) (lf 139104664330421)) (node (lf 120407060603027) (lf 1414163272303001626) (lf 136354006204616) (lf 3547567)) (node (lf 100617059360903) (lf 106115490054304) (lf 1892455) (lf 3244363))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (lf 62125695688749) (lf 14832771277) (lf 1080992568866095278)) (node (node (lf 1812127763) (lf 136351925076026) (lf 1812127763) (lf 1812127763)) (lf 16443187381) (lf 1744981) (lf 136905641107641)) (node (lf 85837127663781805736280084) (lf 35738222026781) (lf 1810525) (lf 3162407)) (node (lf 11342766217) (lf 12027664488512367419398) (lf 62129454243913) (lf 3490139))) (node (node (node (lf 5033385995) (lf 138548129792016) (lf 5033385995) (lf 5033385995)) (lf 132504104607919) (lf 14027448523) (lf 64329148424243)) (node (node (lf 1946329107) (lf 133054732320846) (lf 1946329107) (lf 1946329107)) (lf 101167352037526) (lf 1761367) (lf 139104664527037)) (node (lf 270365) (lf 106115557187757) (lf 139103053766813) (lf 3359031)) (node (lf 10994520702001000833034) (lf 5973352521) (lf 1117020816129196200) (lf 3424615))) (node (node (node (lf 95118293082253) (lf 1572928) (lf 95118293082253) (lf 95118293082253)) (lf 63225878454323) (lf 7583965201) (lf 66528306159701)) (node (node (lf 117659959222406) (lf 128658296356966) (lf 117659959222406) (lf 117659959222406)) (lf 8120705081) (lf 1777753) (lf 1056889)) (node (lf 12081004712) (lf 9298010295745849426076) (lf 6241787937) (lf 3440961)) (node (lf 4094042157) (lf 58829174317131) (lf 15772246187) (lf 3408241)))) (node (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (lf 1360113478899417102) (lf 5436448843) (lf 1080994218401956012)) (node (node (lf 1187857) (lf 126456051843126) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 12470512453668838203410) (lf 1135043461982617780)) (node (lf 120409073868947) (lf 103916399648923) (lf 12765570287955625000986) (lf 3522833)) (node (lf 1035927981531660455) (lf 696397) (lf 1612345848116068390) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 95667175669776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622097) (lf 14832738445) (lf 62129722499121)) (node (node (lf 5570256915) (lf 119859653066816) (lf 5570256915) (lf 5570256915)) (lf 31339772796967) (lf 6241853525) (lf 136905573990584)) (node (lf 103914386186381) (lf 33539064438813) (lf 6241869853) (lf 3244331)) (node (lf 15637815465) (lf 127008023060679) (lf 66528037642313) (lf 3375457))) (node (node (node (lf 10403045515) (lf 113260167282716) (lf 10403045515) (lf 10403045515)) (lf 106114751733905) (lf 13893165199) (lf 1666395641519685682)) (node (node (lf 116558702747794) (lf 126458199326806) (lf 116558702747794) (lf 116558702747794)) (lf 66524279136309) (lf 12617996333166656897046) (lf 139104597409980)) (node (lf 4362346513) (lf 139100906021045) (lf 995415378645057692) (lf 3506487)) (node (lf 102815948431499) (lf 14564270279) (lf 58830516477995) (lf 3309929))) (node (node (node (lf 1171471) (lf 1884262) (lf 1171471) (lf 1171471)) (lf 63225610002451) (lf 114912858284177) (lf 68727597867093)) (node (node (lf 5973155849) (lf 138553901154406) (lf 5973155849) (lf 5973155849)) (lf 106115288719529) (lf 729175) (lf 1056833)) (node (lf 56628540153895) (lf 35738222010401) (lf 12987084340327048937504) (lf 3547567)) (node (lf 12684992683) (lf 58829979607051) (lf 62129722712141) (lf 3506545)))) (node (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (lf 11879702699) (lf 6241787981) (lf 1974479)) (node (node (lf 82209907429036952849055752) (lf 138550679928886) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4094107701) (lf 133605361377491) (lf 66528305946681)) (node (lf 981886983818403986) (lf 103366643826858) (lf 121510733439131) (lf 3391773)) (node (lf 3825541159) (lf 1745101) (lf 15638257863) (lf 3342675))) (node (node (node (lf 110512261177481) (lf 113259361976336) (lf 110512261177481) (lf 110512261177481)) (lf 35737416572945) (lf 44535523139655) (lf 13577380161132188794928)) (node (node (lf 12013707411) (lf 133053792796736) (lf 12013707411) (lf 12013707411)) (lf 1396146674501730326) (lf 14832804051) (lf 68727329366077)) (node (lf 6936696433977169445004) (lf 68723839311925) (lf 8389369933) (lf 3440943)) (node (lf 1400875) (lf 1035945575865450695) (lf 136905372803303) (lf 3490145))) (node (node (node (lf 13624369291) (lf 128653330300956) (lf 13624369291) (lf 13624369291)) (lf 7084346957107568115856) (lf 5436465225) (lf 134706483585203)) (node (node (lf 5838921751) (lf 136353804124246) (lf 5838921751) (lf 5838921751)) (lf 3825655849) (lf 119311441748119) (lf 1139544861982818492)) (node (lf 106113677893777) (lf 106115557138589) (lf 778331) (lf 3473723)) (node (lf 129205167022219) (lf 15638077641) (lf 1630361895557480490) (lf 3441003))) (node (node (node (lf 43433863553039) (lf 2031736) (lf 43433863553039) (lf 43433863553039)) (lf 11289920815357093109778) (lf 1080978823360118984) (lf 13724936103172250435636)) (node (node (lf 32437539397651) (lf 138554169589866) (lf 32437539397651) (lf 32437539397651)) (lf 136902151184553) (lf 8120901717) (lf 3227907)) (node (lf 56628540137479) (lf 11806492703664571351072) (lf 63229100089443) (lf 3260741)) (node (lf 11879686285) (lf 113813212455051) (lf 68727060930637) (lf 3424627)))) (node (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (lf 792729753094504590) (lf 14027432139) (lf 1925295)) (node (node (lf 7674638256168252850316) (lf 119859250413626) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685058227) (lf 1089990970954121427) (lf 13872528070710125068344)) (node (lf 33537319477275) (lf 102816283967642) (lf 120960977617050) (lf 3227941)) (node (lf 7046897705) (lf 56630687899719) (lf 127008828350631) (lf 3490135))) (node (node (node (lf 1812062219) (lf 128652524994576) (lf 1812062219) (lf 1812062219)) (lf 97318524526737) (lf 12322848423588720623630) (lf 16174948529)) (node (node (lf 14161207443) (lf 119860592590926) (lf 14161207443) (lf 14161207443)) (lf 101717107859607) (lf 14564368533) (lf 14020102025498824900668)) (node (lf 8117414155484147122316) (lf 68723570810909) (lf 139103053766869) (lf 3162419)) (node (lf 32438747488267) (lf 1646665) (lf 136905372803241) (lf 3309923))) (node (node (node (lf 86321394720907) (lf 138548935098396) (lf 86321394720907) (lf 86321394720907)) (lf 8855301943827497287824) (lf 7583965261) (lf 134156727763122)) (node (node (lf 118209782145159) (lf 131956025983066) (lf 118209782145159) (lf 118209782145159)) (lf 66524816023605) (lf 118761685926038) (lf 8658067569)) (node (lf 160532187676712) (lf 139101174472861) (lf 6376087631) (lf 3309885)) (node (lf 1053944579064422538) (lf 15638012041) (lf 130307900334251) (lf 3244397))) (node (node (node (lf 96216999387275) (lf 113261375242286) (lf 96216999387275) (lf 96216999387275)) (lf 133603213615283) (lf 47834460741651) (lf 139104664576213)) (node (node (lf 50031738707987) (lf 136355683172466) (lf 50031738707987) (lf 50031738707987)) (lf 1531963) (lf 8120901705) (lf 3350935)) (node (lf 100617059377319) (lf 106115557105825) (lf 133606435250403) (lf 3211591)) (node (lf 15906218125) (lf 129207314800843) (lf 139104396091627) (lf 3277173))))) (node (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (lf 26941189316623) (lf 1053955576194228362) (lf 139104127393965)) (node (node (lf 783705509597364358) (lf 105565330604086) (lf 783705509597364358) (lf 783705509597364358)) (lf 837769598330101906) (lf 63228026183699) (lf 1135043461982863540)) (node (lf 102814874558603) (lf 1414163272302936090) (lf 1794139) (lf 3383707)) (node (lf 127005875364007) (lf 106115489988768) (lf 57731273482311) (lf 3342667))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (lf 35737416622121) (lf 15906513101) (lf 1974385)) (node (node (lf 3422740499) (lf 138550948364346) (lf 3422740499) (lf 3422740499)) (lf 16443220149) (lf 5973385299) (lf 136904835801273)) (node (lf 85837127663781805736280076) (lf 68723839311931) (lf 6241869909) (lf 3211559)) (node (lf 15637749927) (lf 12027736550504451858438) (lf 62129454243881) (lf 3539291))) (node (node (node (lf 10403029131) (lf 1277980) (lf 10403029131) (lf 10403029131)) (lf 106114751766673) (lf 14027448519) (lf 63228563054643)) (node (node (lf 46731190509587) (lf 136353267253326) (lf 46731190509587) (lf 46731190509587)) (lf 100617260679318) (lf 48934106488855) (lf 139104664395965)) (node (lf 35736342732817) (lf 106115557187741) (lf 139103053717661) (lf 3408183)) (node (lf 10994736881380184383498) (lf 7047094345) (lf 1925227) (lf 3457383))) (node (node (node (lf 112710479126669) (lf 1687630) (lf 112710479126669) (lf 112710479126669)) (lf 63225475784723) (lf 132505178595533) (lf 66528306159669)) (node (node (lf 3825475607) (lf 131956831289446) (lf 3825475607) (lf 3825475607)) (lf 8120639529) (lf 5973401685) (lf 8658034753)) (node (lf 1368103) (lf 9298023808193998979228) (lf 12987084340327049003088) (lf 3473729)) (node (lf 7315267629) (lf 58829979639883) (lf 1062978719843958954) (lf 3441009)))) (node (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (lf 1360113478899384334) (lf 6241755211) (lf 1135039063399170220)) (node (node (lf 44533509398543) (lf 128655075131446) (lf 44533509398543) (lf 44533509398543)) (lf 3825639475) (lf 120410953392339) (lf 2039929)) (node (lf 120409073868939) (lf 103916399583387) (lf 12765570287955624935450) (lf 3490067)) (node (lf 1035923583082487942) (lf 178126521466952) (lf 1612345298024710182) (lf 3490127))) (node (node (node (lf 1140924423) (lf 100065222246416) (lf 1140924423) (lf 1140924423)) (lf 62126769446959) (lf 15906480269) (lf 62129454063665)) (node (node (lf 5570453523) (lf 126456722931776) (lf 5570453523) (lf 5570453523)) (lf 31339772796951) (lf 7852466261) (lf 136904768684216)) (node (lf 121508719730843) (lf 68723570860077) (lf 68725718605853) (lf 3309867)) (node (lf 12416524425) (lf 127008023109831) (lf 66528037642281) (lf 3408225))) (node (node (node (lf 11476787339) (lf 117658213859356) (lf 11476787339) (lf 11476787339)) (lf 132504104607913) (lf 936862535504150670) (lf 1666395090623021106)) (node (node (lf 116560313360530) (lf 128657222615126) (lf 116560313360530) (lf 116560313360530)) (lf 35737953558569) (lf 12617996333166656798742) (lf 139104597278908)) (node (lf 270353) (lf 103916399599773) (lf 1135028616763703452) (lf 3522871)) (node (lf 129205167038635) (lf 15638012103) (lf 1630362445917470794) (lf 3342697))) (node (node (node (lf 25839664226315) (lf 1917034) (lf 25839664226315) (lf 25839664226315)) (lf 63225878437907) (lf 132505178595473) (lf 68727597867061)) (node (node (lf 10330573028833030750228) (lf 131957099724906) (lf 10330573028833030750228) (lf 10330573028833030750228)) (lf 136902151184567) (lf 8120901719) (lf 3162371)) (node (lf 30239724199943) (lf 35738221944865) (lf 12987084340326780502048) (lf 3178821)) (node (lf 11611234445) (lf 12175256455500821782538) (lf 62129722712109) (lf 3539313)))) (node (node (node (node (lf 4765048839) (lf 3473789) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 7315529805) (lf 1974447)) (node (node (lf 6493974569610265067656) (lf 105565599039546) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852204085) (lf 120410953375891) (lf 66527500640313)) (node (lf 981886983818403978) (lf 103366643826842) (lf 121510733373595) (lf 3522845)) (node (lf 3825606697) (lf 14228750536) (lf 15638257831) (lf 3359063))) (node (node (node (lf 109962438189190) (lf 117657408552976) (lf 109962438189190) (lf 109962438189190)) (lf 62126769446953) (lf 44535523106831) (lf 13577380161131920359472)) (node (node (lf 14161191059) (lf 136352327729216) (lf 14161191059) (lf 14161191059)) (lf 1396146124410372118) (lf 16443416787) (lf 68727329235005)) (node (lf 8117288054694580748428) (lf 35738221912093) (lf 6241755165) (lf 3457327)) (node (lf 32438747504683) (lf 963883583378350214) (lf 136904835915977) (lf 3514795))) (node (node (node (lf 13624500363) (lf 131951865233436) (lf 13624500363) (lf 13624500363)) (lf 8855301943827497320616) (lf 7583965263) (lf 133605898215603)) (node (node (lf 47832446984211) (lf 138552827412566) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136297) (lf 119311441649815) (lf 1056863)) (node (lf 10805805200) (lf 139101174472885) (lf 778327) (lf 3506491)) (node (lf 1053944579064430763) (lf 14027399305) (lf 15906726115) (lf 3457387))) (node (node (node (lf 43433863536651) (lf 2064508) (lf 43433863536651) (lf 43433863536651)) (lf 102816619602099) (lf 1080978823360086160) (lf 139104933028083)) (node (node (lf 50029725442067) (lf 133057014022256) (lf 50029725442067) (lf 50029725442067)) (lf 864792845495992488) (lf 8120901705) (lf 3285391)) (node (lf 10846928735012546469894) (lf 11806492703664571285536) (lf 194620672491619) (lf 3293509)) (node (lf 15906250925) (lf 129207314784459) (lf 68727060930605) (lf 3473779)))) (node (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 14832738507) (lf 1892559)) (node (node (lf 7674638256168252850312) (lf 126456320278586) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170901) (lf 981902380739747986) (lf 13872528070709319761976)) (node (lf 51129505521691) (lf 1548349) (lf 120960977551514) (lf 3260709)) (node (lf 7046766601) (lf 56630687948871) (lf 1044962122311188646) (lf 3539287))) (node (node (node (lf 2885804043) (lf 131951059927056) (lf 2885804043) (lf 2885804043)) (lf 106114751783081) (lf 12322848423588720590862) (lf 132507057856689)) (node (node (lf 12013756563) (lf 126457662455886) (lf 12013756563) (lf 12013756563)) (lf 100617327796375) (lf 16443482325) (lf 14020102025498824769596)) (node (lf 8117414157133615890572) (lf 95509714816837451367415836) (lf 121510733455517) (lf 3277107)) (node (lf 58827831894059) (lf 5436416071) (lf 132506789159081) (lf 3342691))) (node (node (node (lf 95117487743115) (lf 1425454) (lf 95117487743115) (lf 95117487743115)) (lf 1466419) (lf 62127843418129) (lf 133605831098546)) (node (node (lf 100065692762246) (lf 133055537627226) (lf 100065692762246) (lf 100065692762246)) (lf 8120639541) (lf 972895731106496662) (lf 1056893)) (node (lf 1417385) (lf 139100905971869) (lf 6376054863) (lf 3350935)) (node (lf 1417261) (lf 8560262142083443769480) (lf 130307900137643) (lf 3342701))) (node (node (node (lf 113809185431691) (lf 126455514972206) (lf 113809185431691) (lf 113809185431691)) (lf 102816619585683) (lf 63228026200147) (lf 139104664576181)) (node (node (lf 50031738707979) (lf 138554706460786) (lf 50031738707979) (lf 50031738707979)) (lf 33539064487979) (lf 136903762043093) (lf 3449251)) (node (lf 96218610196615) (lf 106115288670369) (lf 15705358563) (lf 3342663)) (node (lf 8707709976289488486540) (lf 120410416439435) (lf 139104127639757) (lf 3309941))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ea481c49509b5 0x20ca43dc2310472 0x20b643d882d045e 0x115c43dc5590875) (w 0x241e1e98396920b 0x1d82484c81d0f81 0x13ec47c490b903a 0x243e0278086921b)) (q (w 0x23aa3b5c7050ed5 0x3cc18b491189f6 0x245640488069227 0x20243f349178eca) (w 0xf4c2824919900e 0x247640e87309237 0x15bc40388090f61 0x1a6248fc69d100f))) (q (q (w 0x206c36c49218b46 0x207440249238e0e 0x249e40e881a924b 0x15bc494c6d90f5a) (w 0x162448488049257 0x1d42496c5a31242 0x119441d4751903a 0x1194415492f91ce)) (q (w 0x1c043e3493190e2 0x201249ac58f1267 0x24de36c8927924e 0x242c39849399242) (w 0x249649287448e63 0x241a49dc2c90585 0x20743f1493d883a 0x1b6431b881b127f)))) (q (q (q (w 0x11a423683969283 0x1dcc40187dc9287 0x1c2a2fcc38f0bf2 0x5c4105470b8f6e) (w 0x251e48e87e2928b 0xde24a4c2810629 0x14b442b494b845e 0x209436c494d91ba)) (q (w 0x11940a7856e929f 0x254e2aa886a92a3 0x218c4aac1bf0419 0x1a5c31b495790be) (w 0x1f8c1bc856f12b3 0x224adc7610f5a 0x203439e495d850a 0x57413987190e7b))) (q (q (w 0x257e16982b084e7 0x1a324b0c32706e5 0xcac35e4963854a 0x18ca4b2c6db0cde) (w 0xda4b3c22b0b5e 0xf4c2704969803a 0x24fc3e0496b8796 0xe5a4b6c6310f83)) (q (w 0x119e1e583b908ce 0xa1a489c31f1225 0x7c4366496f8536 0x19dc32e497183da) (w 0x204c40a87ae92e7 0x21941ae887692eb 0x25e63db87b492ef 0x1fac3c6497b8ed2))))) (q (q (q (q (w 0x25f612783888f1b 0x1e3a4bfc6ed10c9 0x260639c878f8f6e 0x1d8a4c1c6ff0e91) (w 0x224c2c813102a 0x1e824c3c103020e 0x262e3d68989903a 0x1d4a3abc7030ead)) (q (w 0x1d5c3d2498d902a 0xe3c37e87788eaf 0x208436c498f8e46 0x15041f9851e9043) (w 0x264e4bd83769323 0xad24cac7010e6d 0x1c08a49978592 0x157c4344115822e))) (q (q (w 0x20743a2411790ce 0x266e49282b49333 0x1d8248bc9170d39 0x267e15a899d9332) (w 0x1d324d0c25f0609 0x20243cc47038e06 0x1e5e40e87968f33 0x1b6439b87eb1045)) (q (w 0x1cea4d1c20f0e6f 0x8ec1c3473b8e0a 0xe5a4d3c35b134b 0x1e5c3d649a98a82) (w 0x26b640a88129357 0x1cfa4d7c23b02c9 0x1bde38f82750dee 0x1c8a39fc76f071d)))) (q (q (q (w 0x1ab237ec15d0dfa 0x8fc4d747238cee 0xe0c0f58314935f 0xd2418b49b1868a) (w 0x26d64ba85709367 0x1e224dbc6770cb5 0x26ee3d689b9903a 0x22da3d1c8150f45)) (q (w 0x21d24dec6e10db6 0x1aa24dfc8650dce 0x1bac45b49c18cee 0x1b9443a49c38dc6) (w 0xd6c1248386938b 0x272614e82c0938f 0x1624e5c9af042e 0x27244d749cd822a))) (q (q (w 0xffc28d49c9830e 0xc9c192885c939f 0xddc485881a93a3 0xc94429481b8db2) (w 0x168c2c6490b913e 0x27563e0863693a7 0x21ba4ebc55710d1 0x276e43989d98aea)) (q (w 0x23e2412c7b71049 0xc524eec6e90dca 0x1fa24efc34304ee 0x20743e849e18e02) (w 0x1a7a4f1c8050fa3 0xc1a48cc6311232 0xbe24f2c331037e 0xde24f3c15f02c6)))))) (q (q (q (q (q (w 0x20243fa49e9845a 0x27b6085815693d7 0x27be024804f012d 0x101a3f8c81d0fe1) (w 0x207628e8523083e 0x63212ac1a904a9 0xec401649f18346 0x1afc4c2837493e7)) (q (w 0x222c0b888d893eb 0x27e63f887e293ef 0x1d1e3f988150e8d 0x24624fdc8050d3d) (w 0x246636b85eb0b46 0x27f614d82a3062d 0x7624ffc1eb02c9 0x280618b831d03da))) (q (q (w 0x1c64501c80d0ddd 0x704502c15d0002 0x199434e4a078372 0x282e27d869c9413) (w 0x1fca506c66310e9 0x6fc10847f3902a 0x23cc16988b0941f 0x283650688769423)) (q (w 0x284e106873106ed 0x1bbe37886ef0001 0x1a7a378c9ad0fc9 0x154a492c2b5124a) (w 0xf5c01c4a15896a 0x220a1ebc18d13e6 0xc2250bc8a5037e 0x1c143ac4a1984d6)))) (q (q (q (w 0x1d6633186be8e0b 0x163a505c2d91415 0x1d444084a1b82e2 0x287e29c86ba943b) (w 0x18da4fdc5a313f5 0x1b5c510c4650462 0x28962d1869e9447 0x1d9a3c4c93f0f11)) (q (w 0x156443347678e02 0xff64a983fd127f 0x1fa2513c6610d95 0xc7c36747678ece) (w 0x119431b4a298cc2 0x28b62fe86ca9457 0x26a2517c2d310c9 0x28c628d89a98a7a))) (q (q (w 0x28ce08684970a45 0xaca51ac4bb0d11 0x17a4513499d933a 0x145418c4a378c92) (w 0x28ee33086ce9473 0x1fac3eb4a3d8a4a 0x1a223aac7550faf 0x28fe36886cb054e)) (q (w 0x1b2a520c26b0609 0x20543e94a438bd2 0xc1c3aa85d08fa7 0x291625b84a08eab) (w 0x1f52523c5e90da1 0x19242ea87f51012 0x292638283028feb 0x832525c9e11445))))) (q (q (q (q (w 0x5c41584947928e 0x293e25f86d0949b 0x1dbc3c8c80d0f21 0x1e06406878094a3) (w 0x1b3a529c6631191 0x87c31a4a558692 0x2204116883e94af 0x2966100822f1103)) (q (w 0x2892440c82d1101 0x17ac3604a258dae 0x297616c88b694b7 0x137452fc3cd0771) (w 0x12542914a6189c6 0x29962f5863494c7 0x212a3e2c8090f89 0xac27148098662))) (q (q (w 0x12e41cb4a67804e 0x10944b584dd14d3 0x8c015844e94d7 0x29be20f851c94db) (w 0x82c2c585cb0c65 0x12ec1ed83968b97 0x29ce1d884e294e3 0xbea53ac25f058d)) (q (w 0x18642c04a7782be 0x12d41cb4a798bce 0x1abc152868a94f7 0x57c12d4a7d8d52) (w 0x97c18e425b84ba 0x22bc2ba88b084bb 0x28de51b85ce94ff 0xb24540c5a10d5d)))) (q (q (q (w 0x1cd43e385ca9507 0x1c1c37f87010fc6 0xad43a287490e96 0x5c436b82d90b46) (w 0x1bfe14d82f68b97 0x1aa435681b10b85 0x1cd60d686ae8e03 0x174a2e5c2310b95)) (q (w 0x265410647458fae 0xb0c0d1818e8e93 0xe223e3c2c70e97 0xa8c1c34a85843e) (w 0x20443604a878712 0x280c3b747078e0e 0xe12501c38f0002 0x2a264b78287053a))) (q (q (w 0x2a2e310861d0afd 0x2a3613082691409 0x168c0b889d50b15 0x1b1c153868c93ab) (w 0x2a46545865a951f 0xbe24eac6d713a9 0x2a4e1c383850352 0x196a54ac1bf0ea9)) (q (w 0xa0418e4a978ae6 0x2a6e1a283189533 0x190254ec98f02b9 0xc7c3684a9f843e) (w 0x2a8e25d86ca9543 0x21f2552c6770d95 0x220430a8835045a 0x2aa62e086a8954f))))))) (q (q (q (q (q (q (w 0x22e201ac035072d 0xeda555c6df0dda 0x264c2b543b7879a 0x153c1ca8550955b) (w 0x1546232856e8a9f 0xb1a3f6c7b70fd9 0x125426e4aaf8502 0x2ace25f86589563)) (q (w 0x1aa255ac4930a3a 0x1ab255bc5c10a02 0x57255cc6a90362 0x10b404d46f78dee) (w 0x3740044abb884a 0x29bc2914abd81b6 0x2afe140865e94df 0x249e36c89270d39))) (q (q (w 0x24a42b54ac18cc6 0x2b163d1881e9587 0x14ac563c6d90a16 0x280a564c5550dbe) (w 0x101a1f1c3e307d2 0x2b2e28e851b00aa 0x2b36370833b06e9 0x2b3e15086550d11)) (q (w 0x245e373891706e9 0x1c1e28587070f41 0x15ba3d0c5eb0b9d 0x1b62568c4cf1356) (w 0x1fae3f588239046 0x2b4e15082a70629 0x168c27d88070d3d 0x27400c8036900f)))) (q (q (q (w 0x1fb43da40198142 0x2b56140865a8fdb 0x2b5e2d284610c61 0x263e0ae84af131d) (w 0x1c0e15987030f39 0x59256cc31f0631 0x115c3184adb85ea 0x2b7e2968ac295bb)) (q (w 0x15ba570c1d51531 0x14945614ae388aa 0x2b9e0d0818e95cb 0x1b62574c35d0709) (w 0x2bb640a8aeb903e 0x20943ce4aef9026 0x14e456148258db2 0x2bce1dc84de95e3))) (q (q (w 0x207a57ac52b1585 0x1aea409c813102a 0x1de41c7481f95de 0x25b64b685888ef3) (w 0x1b023cec7b70f39 0x2572409c6d91026 0x1c144134af783aa 0x1d3a57cc6d90612)) (q (w 0xacc413874f8eda 0x35416c8afb8db2 0x136c01484dc95fb 0x2c060a88ac295ff) (w 0x159a581c9290acd 0x1fa2582c6310fda 0x1fae31887e98fd6 0x1ed43db88190d81))))) (q (q (q (q (w 0x24143c486308f6b 0x93c1c1478988ae 0x2bfc1dc84da9033 0xb12584c4e5160f) (w 0x1aba585c02b0052 0x115c31a4b0d85e2 0x2c46013818e961f 0x2c42589c2c10586)) (q (w 0x2c4616082c302c2 0x1a7a58ac7c50b11 0x20343b74937926e 0x16223b7c38f0f76) (w 0x1e642664b178b46 0xbb41604b198f62 0x2c7605e82c29637 0x2c7e33d827b0cb5))) (q (q (w 0x2c0a3b9c773071d 0x1bc435d4b0388ae 0x2bb43a94b218c62 0xc5a576c3070ea7) (w 0xc2c1434b23854e 0x2c9e2da86a8964b 0x137a594c6a50585 0x69c2e14b2b8732)) (q (w 0x133c4d58566965b 0x1dde3bb838e965f 0x1962598c3f70a35 0xa843464b338ae6) (w 0x2c1a59ac6590cbe 0x79c2fc4b378a0a 0x2ce6494856c8bf3 0x1e92528ca51071d)))) (q (q (q (w 0x43c29147a58f6e 0x1d4e3a983049677 0x2b1636c8ac50a19 0xe0a59ec347062d) (w 0xe7c21d4b3f8362 0x2d0e1cf89049683 0x136a5a2c0bb0011 0x59c2c54b47875e)) (q (w 0x2d2e16883789693 0x2d3616180270581 0x25a25a7c2ef0d59 0xda44404969834a) (w 0x2a3e25f8a8e9103 0x282a490c6e31241 0xda45534a0b8dca 0x25463748950954f))) (q (q (w 0x24b24b3c6e312cd 0x1ba42a8492d8dc6 0x27261bd89c88aa3 0x2b423c4c6e90f11) (w 0x1bb45564ad18aae 0x2bd62aa8af4955b 0x2c12597c557165d 0x1b944034b058dd2)) (q (w 0x256e373895a900f 0x237cc6f90001 0x1bcc00046fb8df6 0x637a80008de7) (w 0x572058c70f0161 0x1c6c0ae46f58e32 0x1c6638e815c8e1f 0x57238dc71f02b9)))))) (q (q (q (q (q (w 0x1dc41c7415d8e42 0xe3e3ba838e8e3b 0x1c5236cc8270db1 0x1edc0584715902a) (w 0x1c363b6870c8163 0x1c5a388c76d0e21 0x20343dd47178eda 0x1c86406877a8e3f)) (q (w 0x1caa392c80d0e49 0x203c3c1472b901a 0x1bce40786f28edb 0x1c72387c80f0e1d) (w 0x200c000471d901e 0x1c6640187188003 0x1c6a3b8c8030ee5 0x1f841c7471b8fc2))) (q (q (w 0x1dce3d58792871f 0x1dda37cc7ab0df1 0x1d7c39447758f56 0x1d0e3af87428e53) (w 0x2b3a37dc75f0df5 0x1b844b0475f896e 0xdee1bd89ca8eef 0x33a3bdc6df15e9)) (q (w 0xf9c5a04783853e 0x1eae15d896e8f27 0x196424f80c30cb5 0x1eee19283748f6f) (w 0x2a723f0c3e7158d 0x762401c5a90b56 0x2f43e3480d80a6 0x14c089480f800a)))) (q (q (q (w 0x3045004815862e 0x248c3b04827800e 0x1afc489850c92c3 0x248c57588110f46) (w 0x1fa63f486349227 0x1d024e5c24f02c9 0xfe428f47418df2 0x2b3e12489ca958f)) (q (w 0x2aca57ac74f0565 0x12dc32f4ab3896a 0x166426d4b418cb6 0x1b3c0fd860c96a3) (w 0x2d5619c86fc96a7 0x2cca5abc359070d 0x25841bc4b3388f2 0x2d6e05e849e96b3))) (q (q (w 0x1efa5aec5730cbd 0x1bc435e4b5f8df6 0x2d8e23c865c96c3 0x11e45ae4b6584be) (w 0x97c54b4b5d84be 0x2d9e1a486d0952f 0x21a3f4c5eb0fd1 0x11e428e4b69809a)) (q (w 0xa045004b6b81e6 0x2dbe57786be96db 0x1c1e2f583e70e0d 0xdd25b8c2f315b5) (w 0x172435d4b7392c2 0x17264d6850b0c92 0x13325bac4b70d9d 0x19843244b7781aa))))) (q (q (q (q (w 0x2dee3ba87cc96f3 0x132c2e787d70f35 0x120c1f3839f0aea 0x24844f187a096fb) (w 0x224f1c6630aea 0xd540b24b7f8172 0x17dc2fa8a9c9703 0x2e0e18f83848bef)) (q (w 0x1b2a5c2c5eb0c61 0x2e1e3408b5396a6 0x206a5c4c6810d95 0x30c4074b8b864e) (w 0x2e3615386d0901f 0x2e3e079825f062d 0x138a5c8c21f070d 0x942714b938732))) (q (q (w 0x2e5e0a58aac972b 0xe9a245ca510915 0x15241cb4b998022 0xe542824b9b8a8e) (w 0x2e7e37e87de973b 0x592551c4b91545 0x28fa128c2510496 0x5441ba4ba19546)) (q (w 0x18dc0cb869a9747 0x17ac35d4ba58b5e 0x2ea623c84da974f 0x138426d80bd0945) (w 0x2eb623c850c9757 0xe1a5d7c40b0ee9 0x2e6421d4bb184a6 0xa5c3394b99887a)))) (q (q (q (w 0x124432c4bb38d3e 0x2ecc34c44918cfa 0x2ed633f865a9767 0x2ede20a840f0875) (w 0x1bea5dcc6111595 0x10fc21d8041001a 0x133c054848c9777 0x2eec3ca4bbd8996)) (q (w 0x132c26780a9091a 0x2efe21084068f2b 0x5925e0c155070d 0x1ea429d4bc3849a) (w 0x2bc244453b8ee2 0xe22244c64b0c92 0x2f160aa87a984a6 0x10fc21d804107e1))) (q (q (w 0x2f261e68504978f 0x36c32e84e30976 0x18dc20d85f89797 0x13825e6c5a30c62) (w 0x103c2e74bcf8732 0x1bf43e74bd18836 0x2f56084855297a7 0x15aa5ebc3ad09b5)) (q (w 0x15aa4bac6bf12ea 0x198c5d34bd992f6 0x43c201851e97b7 0xc741a881d897bb) (w 0x2f861a4831897bf 0x2c4258ccb190ad5 0xc5a588c68d12c6 0xc945cb4be38216)))))))) (q (q (q (q (q (q (q (w 0x2f961d984e0972f 0xc645f3c29d0511 0xe445ce4be9863a 0x2fae12f82b2973b) (w 0x7545f6c1070631 0x147c06084a097df 0x197407989a097e3 0xb8c3bb49a18a3a)) (q (w 0x17a43204bf3846e 0x2fde1cf84ca97eb 0x209a5fcc4790995 0x73c18c48278186) (w 0x17d43184bfb868a 0x2ff623c864c8beb 0x147a5ffc603147d 0x1c0608407880e))) (q (q (w 0xb02600cacb0942 0x28a41ba4c038502 0x14fc1cb4c05924e 0x115c59c453f8a86) (w 0x2f1c3c0873e980f 0x302e17783829813 0x14e419887b50ad9 0x303630186ca8f6b)) (q (w 0x147c23c83e1146d 0xa6c1454a378a3a 0x1ab2607c2c7058a 0xe5a608c2c909ca) (w 0x2f92609c50109fe 0x139c2b34c1581ba 0x10944834c178a62 0x16ec53e49078972)))) (q (q (q (w 0x1a2c3564c198726 0x2fc65f8851a9837 0xdda60ec32706e9 0xaf40c54c1f864e) (w 0x13842cf80270346 0xaf61ae86d08317 0xbac3554c218bd2 0x62c3574c238d06)) (q (w 0xd44368418b875a 0xd343674c258c02 0x2fc1444c278d06 0x29f2614c3150632) (w 0x1b02615c39307aa 0x1bec3c34c2d8c5a 0x20844f58648985f 0x30ce13f82c69863))) (q (q (w 0x1b4261ac2a70d15 0xbc40b24c3786c2 0x30ee2dc8b0c9873 0x1a2a61ec68302c9) (w 0x179a61fc5c302c2 0x168453e4c4187c2 0x20942418bf69887 0x2ca6594865a904b)) (q (w 0x2fde14081cf0629 0x2a92622c49b0cbd 0x92c3204c479352 0x312e0fd86ce9893) (w 0x313621584210a35 0x15e2627c5411549 0x3134609476f8ede 0x10941cb4c4d892a))))) (q (q (q (q (w 0x314e067813c98a3 0x2e1262ac281062d 0x2fe432c4b8588ae 0x19ec13e865c97f3) (w 0x304c6268c4e98af 0x11f461783f0989b 0x132c020800d071a 0x1e5c482843f0f2a)) (q (w 0x159c59787ad1372 0xd4c2a6438d88ae 0xfc633b8aa50d9a 0xe0a23ec6050d99) (w 0xa045894795868a 0x2cbe00180de920b 0x2fc2617c1ad0b85 0x64c54e4c4f87e6))) (q (q (w 0xe4c340870098b3 0x317630086cc98b7 0xe5a5bbc4ed16ed 0xe546274b87970e) (w 0x26a45c48396989f 0x317e3f686349713 0x192a630c53f0a3d 0x1b4a631c66b04c6)) (q (w 0x110c28d46d38ebe 0x319e38e877c98cb 0x31a61ad835702c9 0x1bf2635c3930a99) (w 0x162a636c233046e 0xaca0b6c5ab02da 0xa3c13945ab8c8a 0x168410f863284e7)))) (q (q (q (w 0xe12637c6ab0706 0xbbc1c24c7182aa 0x1dd43ff867098e7 0x31de14c84af18eb) (w 0x31e624c80db09b9 0x31de3608c770d75 0x193a53dc41f14f5 0x1dd43ff4c7b84be)) (q (w 0x18c43f6856e8fff 0x31fe1e3858898fb 0x128a0e1c1c30ba9 0x10843684c818966) (w 0x2ffe1ca8bfe9907 0x1832642c4511255 0x18bc1bc4c87872a 0x24543b0856f0d3e))) (q (q (w 0x253c410892312f2 0x322e3f686369913 0x1332646c4650aa2 0x248c4fd4c8f8906) (w 0x1d5e3ab830693f7 0xb02648c0d50569 0x1d0c3bc4c9384be 0x1a0c356474384e2)) (q (w 0x325e25d86aa992b 0x326636589070d51 0x1b3a64dc6c30d51 0x1d3c15a4c9d8cfe) (w 0x32863028b70993f 0x1aba651c0c30941 0x55c1c34ca585ea 0x32a60fb86cc994f)))))) (q (q (q (q (q (w 0x1a2a655c21f0705 0x32be3558cad8976 0x317e2328c5f0aa1 0x17da658c1b50ba1) (w 0x1432659c66f0cda 0x2f40044cb581f6 0xec42704cb7804e 0x32ee0e883189973)) (q (w 0x1c5c1ba80eb0249 0x3ae19287b90ed6 0x2ab238bc4fb1125 0x224a65ec33b0a72) (w 0x14c0044cbf85ca 0x330e27d877a9983 0x17da662c3310d81 0x2b0a663c5ad0b5e))) (q (q (w 0xcd41ba4cc989f6 0xa5c35f4ccb85ba 0x1bd2666c33506ea 0x2e5a667c221044e) (w 0xb6c1ba4b978a5a 0x89c0ae4cd18642 0xa7418e4cd38442 0x42c18c4cd58632)) (q (w 0x12ec259865899af 0x336e0e9831899b3 0x127a66ec57d19b1 0xa743674cdf8966) (w 0x2d6e2598b5a99c3 0x338e2b5898b0a15 0x10f2672c27d0629 0x1ffc5d949bb9376)))) (q (q (q (w 0x2ece1238b568fff 0x2e02673c285062d 0xf7400c4ce986b2 0x196a00cc0a10366) (w 0x1e82675c27d0cf6 0xd0c0b24b339666 0xc6405f831499db 0x33c6311885e99df)) (q (w 0x278c679c61510e1 0x33ca67ac87510ee 0x173c3ea8915144a 0x15d467a8ba10bd2) (w 0x145c1f084e50c86 0x21d416c83fd10de 0x254c49f83f31826 0x34457a4ba193ae))) (q (q (w 0x245058a731016 0x196412f80bf0cc2 0x15fc5d088730cbe 0x14641ff83fd0b0a) (w 0xfcc609887505b2 0x202e4eb8953127e 0x202c57ac61f10d9 0x187c49f480b927e)) (q (w 0x29d653a88609743 0x217c0df8a190612 0x24fc30d886f0c46 0xe60d780389433) (w 0xc54432831f06ed 0x5840d582890712 0x82c0da815707ae 0xe4162886102e2))))) (q (q (q (q (w 0x218c08588470292 0x1436b89f31432 0x254c539849510e6 0x112430f886d13ae) (w 0x217c415823101e6 0x24fc30a88710c46 0xe6382873b0ed6 0xc7c1a4837710c9)) (q (w 0xa2435583150d16 0x6344ea816110ea 0x21c436b886113e2 0x276c311885f0c2a) (w 0x24fc30f886d0c36 0x21dc4f08a64831b 0xc3432786d10fee 0x21921ebc6d704be))) (q (q (w 0xa8c1bb8165068a 0xf5c18a82c3063e 0x211c0a4818d0302 0x6d40df88630216) (w 0xe40b38b2d0416 0x1436b876b0e76 0x21bc439848f08f2 0x29cc24a861b13b6)) (q (w 0x114430f886d12a6 0x275c1d884e1120e 0x188c42f882b0462 0xe649f861510e2) (w 0x29943248a2710ed 0xe40c6c7ef0ff6 0x109c28f882b0462 0x1b5c228890708d2)))) (q (q (q (w 0x21cc23c83b109c2 0x188c42f861510e2 0x125430d89db10de 0x21b44eb895314e6) (w 0xe61c8893f0c3e 0x211a0c6c6d70319 0x24408583d78292 0x63439d870d12ae)) (q (w 0x16e232843100b6 0x83c327817114e9 0x1fbc3f1873b0fe2 0x26a402d89908123) (w 0x299431a88770bd2 0x20ac23282310122 0x113c536806d0106 0xec436b83910072))) (q (q (w 0x1854438887308f2 0x276c437862310be 0x254c53984950c36 0x24fc30f886d13ae) (w 0x8c40488a228073 0x29b403680831056 0x21d448d85a3089e 0x217c4ed80391826)) (q (w 0x188c30d887110da 0xec427086150c3e 0x1254439848f08f2 0x275c4a9893f14e6) (w 0x1c1418f83068073 0x319202dc18d0da2 0x136a0c6c4e314d6 0x123c28d84b9088e))))))) (q (q (q (q (q (q (w 0x275c49f8953072e 0x2406e8860888f 0x241c28e80b91016 0x111c1ff844309b6) (w 0xe5c247893f031a 0x11a4236895313ae 0x15844b6418d927e 0x1b5c2ba8a0d125a)) (q (w 0x2dfa221c8750b46 0x21ba223c52300fe 0x146c4a944498c36 0x1fde1988a948ac3) (w 0xec45398021089d 0x197c4ed87f68ff7 0x254c08680bf10c6 0x296a48dc5c701e6))) (q (q (w 0x218c19889e5143a 0x15fc48d8009021e 0x254c36b85c70bd6 0x112448dc0f310da) (w 0x149429f88470a46 0x21dc311885f0ac2 0x21c430f89531462 0x275c49f818d0ff6)) (q (w 0x138c223844e8ac3 0x275c3fd85610752 0x111e0c68953127e 0x1f5436789eb16f1) (w 0x1d542e88877063e 0x211c2f481bf0fee 0x43c084843110c6 0x158623c80f30a2a)))) (q (q (q (w 0x29f43ea85a11629 0x21dc2f584430ba2 0x158402c8991036a 0x217c43789db00c2) (w 0x134c311861b072e 0x1fc22783990752 0x63449f861f10da 0x1254439848f10e2)) (q (w 0x1864eb8953088e 0x110e1d88083089d 0x254c24b8615088d 0x182223c9d7127e) (w 0x110c22380090c2a 0x1860c6893f13ae 0x1472223c615127d 0x59c10747559352))) (q (q (w 0x5c44cd8a248fef 0x187c311886d10be 0x111c43882d9127e 0x21d427180d109ca) (w 0xfcc4eb84db1826 0x24b64a9893f00c2 0x21824cdcabd13ad 0xffc271899b125a)) (q (w 0x24fc1d4895300c2 0x1fcc51b492d93ae 0x304c43a49d58fa6 0x27962d085a307be) (w 0x27cc4f8c99b10c1 0x27942c5816702e2 0x217c4ed89d50f86 0xcc30f862310da))))) (q (q (q (q (w 0x144c00488730106 0x24b424b8519092a 0xfcc0c689d70752 0x21bc49f895307fe) (w 0x111c438806107fa 0x138c40589f08f87 0x254c1ff89d709b6 0x24ec512492d927e)) (q (w 0x168c2c48909100a 0x16142bf849113b6 0x275c24784dd09ca 0xebc436493b92a6) (w 0x202c43a88611276 0x2e405f84dd09fe 0x24b41cc83b10012 0xe5c4d4848f0a3a))) (q (q (w 0xfcc1fe89d70f86 0x24fc4a9806107fe 0x24fa3e1c44710e2 0x21ca4f8c0610896) (w 0x21d44f189f38cbe 0x138c2728c130176 0x2cd250cc49709b6 0x278c4398495156a)) (q (w 0x278e43b887509f6 0x5c43ea87c50b15 0xe5c43089e50f42 0x123c4cd801b13b6) (w 0x304c26d84e11206 0x24311885f13c6 0x275c2c2857f1432 0xffc1f983e1031a)))) (q (q (q (w 0xff4437893f12a6 0x21dc223887100c2 0x24b20c6c9f10f86 0x2e84436818d0a32) (w 0x1864a9806113e2 0xb6467984651231 0x20ac49f899b10c2 0x1394437887700c2)) (q (w 0x136c609887509c6 0x12e45ea418d93ae 0x6341ff851b0a46 0x275c26d8953127e) (w 0x113c3fd8b68831b 0x188c28d8523120e 0x275c0c683f309b6 0x6360308953127e))) (q (q (w 0xff623289b514b5 0x149429f891b108d 0x146c291887110be 0x16144a986150c46) (w 0xea41d8886f10ee 0x112c4eb893f031a 0x192a0c6c93f031a 0x30fc380444b84d6)) (q (w 0x27e431847c394fa 0x21d450685a30c92 0x304c61547d58dae 0x14e41fe47fb872e) (w 0x42443188470662 0xe4004814f021e 0x147c3e184e509aa 0x1fec1c883f3084a)))))) (q (q (q (q (q (w 0x184415893f0dae 0x1254247849710ee 0xff643889d712a6 0x1fbc048873b0fed) (w 0x217c26a823114ca 0x113c311806d0f86 0x24fc36b839107e6 0x123c24a84790b0a)) (q (w 0x1bf2048c95313ae 0x188c42f816b0372 0x5c33583a50efe 0x1fc42c585d10c92) (w 0x18c43f189090fa2 0x10cc2ab86d712da 0x1844158465127e 0x304c1de8c430bd6))) (q (q (w 0x16141fe8091072e 0x20ac23287d5091e 0x21bc43b85eb00c2 0x21cc4ed844710e2) (w 0x11e44eb8953092a 0x134c3e14091831a 0x17ac3ea80910752 0x276c223887108ca)) (q (w 0x11e424a848f10e6 0x24fc4eb886f031a 0x1614030882b12a6 0x24649f861b10ee) (w 0xa220c6c61b127d 0x67c4c743fd8542 0x288c2f685ef0526 0x192432780930ae2)))) (q (q (q (w 0x1c2c4bc87e30ba2 0x1ce448e87d30fe6 0x119436b89570e66 0x1ce643181bf0462) (w 0x31c07a826f0161 0xfbc3c280010ee2 0x198432487f50ff2 0x168c2f688751932)) (q (w 0x119436b8a230c6a 0x1e12058c1bf0462 0xfbc14980c78e32 0x193c0b585ed0bde) (w 0x82c2e885d50c92 0x1f8c39d87d10fe2 0x3444b547198fde 0x113c38c83d50162))) (q (q (w 0x6fc39c806d00e2 0xef4118843310c6 0xaec14440718292 0x13843638683062e) (w 0x21d460986a90d5e 0x193a058c5a10b46 0x1c643f881b504ba 0x21cc0588a230fc6)) (q (w 0x1c6431a40b18462 0x1c40df825d8bd2 0x151442380b110c6 0x149428a89a90a82) (w 0x11e428384330dae 0x119424a8873092e 0x17a431a40718462 0x6fc12e805a8163))))) (q (q (q (q (w 0x147c079810f10c6 0x10cc36b803b00e2 0x125443984790a0e 0xad2038c23108ca) (w 0x198416486490e8e 0x162a12ec6a90d5e 0x9742d08a230f82 0x21840b885cb10ea)) (q (w 0xe406e80d109aa 0x21c442f80710012 0x20ac49f86150c46 0x125c23c886f00c2) (w 0x254c24a89db10e6 0xe6048818d13ae 0x109c438823100b5 0x11e42b0845108ce))) (q (q (w 0x218c0df804701e6 0x184415851f021e 0x12544ed887310de 0xec40048585031a) (w 0xe5c04889a9092e 0x123c49f80390752 0x24fc678895313ae 0x16e311893e8073)) (q (w 0x6fc432834910c5 0x198418f87f506ee 0x18d42f486cb0da2 0x33cc36b84650462) (w 0x217c4ea87630fca 0x1464289814f00b6 0x21cc4ed803907c2 0x24fc4eb8479092a)))) (q (q (q (w 0x21bc4a980611056 0x137201cc091031a 0x24b440583b116fe 0x275c4e7851b0a3a) (w 0x21d202dc953127e 0x2e1c1cb80bf1276 0xec41d4899b0012 0xfcc49688610732)) (q (w 0x273c28d851d00b6 0x6344a9893f13ae 0x16e43880390122 0x15c44f28a4b0f65) (w 0x524272890707b6 0x15141d4884709b6 0x16c29289a90a82 0x1b5c223887108ca))) (q (q (w 0x20ac4a9893f13ae 0x33c401c809100c2 0xe649f8af5127e 0x16e26d8cb709c1) (w 0x832030c4b90a39 0x6fc4a340718e76 0x1841cb409194ca 0x138c26e83cd14de)) (q (w 0x63614e836680c3 0xde2223c2bf0639 0x12d46284467933e 0xa1a2b0c5230a3e) (w 0x172e32f86590542 0x197a36bc5f30d79 0xa8432f4719892a 0x197a39cc4950cb2))))))))) (q (q (q (q (q (q (q (q (w 0x1d1e24a8739050e 0x119a3bfc1d117d1 0x12cc270446785a2 0xa223c2c3b114e6) (w 0x1f0618c831d0686 0xb0a3eac5c30d55 0x63c0b081a30516 0x5ac50247e5981e)) (q (w 0x1fb42b8417382e6 0x10ac2a6457194ca 0x18ca3f8c6cf0d9a 0x1ab42d0866116c2) (w 0x1cac37a47f58d5e 0x1fe663383a48fef 0x82a3fdc7f30c99 0x9ac158480b8e76))) (q (q (w 0x246e1178b4a9233 0x1e52398c7310415 0xf3c270492d8492 0x1b1c61a493b87b2) (w 0x7c40fe8058927f 0x13740128a5e928f 0x10ac2f3495389c6 0x2f3a1fbc3f70a3e)) (q (w 0x1d7c366496b89ca 0x25b618c83170bb6 0x147a4c7cbdf062d 0x266e59d84a1096a) (w 0x82c18181671925 0x12824cfc73b0e0a 0x124c3aa49b5896a 0x2dd43aa49d5872e)))) (q (q (q (w 0xc0a4ebc3930a7a 0x236a4f1c2610656 0x17ac35e49e58aea 0x27e61e683ba93e3) (w 0x31607b80c50249 0x2b5207bc5750c95 0x2c942f34a198cee 0x1b2c366841f053a)) (q (w 0xc2c2f34a1d8bfe 0x144e36586cd0a26 0x147a511c6c91471 0x176c51186cf061a) (w 0x1aac4b785130bb2 0xe5c60983d90f6e 0x196c32c80c3143a 0x1b32289ccd90cee))) (q (q (w 0xa6c0b2860106a2 0x144c3568ab912de 0x19dc32d86590186 0x287603a882a8a27) (w 0x19c0ac4a2390ce 0x1b4511809b013e 0x115c0a2892a944b 0x18da513c84b1556)) (q (w 0x83448e87e308ae 0x139451386ed045e 0x1dec45e4a3990ce 0x8bc4324a4b9192) (w 0x15ac3dc873b041a 0x10c40a085251556 0x33c51c8067026a 0x10fa52fc03909ca))))) (q (q (q (q (w 0x30c52f4a6b873e 0x28940b085a10cb6 0xe5c2e181b3035a 0x297e32c8cd907b2) (w 0x18dc23284571069 0x116c31b4a6f9556 0x24743f18a6e94eb 0x168452f882d041a)) (q (w 0x6cc0d6885f144a 0x33641ec83970b86 0x1cde39b821094bf 0x239c47d81710dc2) (w 0xe452f88911166 0x33641cb885f144a 0xf642e181ad0366 0xe0c2f2861b0bb6))) (q (q (w 0x6d40e983110616 0xa1c0d686a70a26 0x30c1ec85c302c2 0x31f2512c65b0cb2) (w 0x237252fc6e908ae 0x297c53ec8fb0ef6 0xe241b34a959496 0x5c44d14137826e)) (q (w 0x4dc0a08a949347 0x10be2f4842b085e 0x1ba422b89bb0add 0x1b45258a7d1377) (w 0x4dc0048141005a 0xf8420f842307f6 0xe4067842f0bce 0xc643db84d509a6)))) (q (q (q (w 0x1684272851307ee 0x6cc0af8b2d0d4e 0x170c0b08287035a 0xe5c30d865b0186) (w 0x4de32c8cd907b2 0x17a42f383e11375 0x1b45258a7d152a 0x5621fbc03909ca)) (q (w 0xfdc016800917de 0x144c3db84d509a6 0x584143830d19b2 0xfde32d86590186) (w 0x10be47d8af110ad 0x119a4ddc6eb1235 0x354375822f02e2 0x2184434886510da))) (q (q (w 0xfdc24a885f10e2 0xfde30d861d0cb2 0x119e1ec8cd90a05 0x108c1fd813f0225) (w 0x2a542f485e7083e 0x119c24a80cf0c36 0x1684272851307ee 0xc341c181b3165a)) (q (w 0x30c0b08287026e 0x1a9c2e181ad0cb6 0x33641ec8397144a 0x14ac286413f8cb2) (w 0x83c0b888d911da 0x1fbc3f1873b1312 0x44c03380a087ef 0x19e0a0804d0112)))))) (q (q (q (q (q (w 0x21c443083f714dd 0x22a21fbca231102 0x2fbc1fb88b3144e 0x19c04f802d0012) (w 0x144c3db84d509a6 0x3cc66c84e508f2 0x30c0b08287061a 0x50442f865b0cb2)) (q (w 0x19c24a850280cf 0x6cc59685a1027e 0x4dc18683830c36 0x196c0618161050e) (w 0x187435385c3035a 0x33641ec8397144a 0x2dda033c0390cb2 0x223409bc0d50e06))) (q (q (w 0x4dc45d413f919a 0x293442f41379112 0x305c29a8c0887ef 0x22543748457071a) (w 0x1e343d683f71122 0x1e7c3cd87970e9e 0x21a4272839f0996 0x187430d813f026e)) (q (w 0x141c24a8503077a 0x97c28986430b8e 0xe41648cd908f2 0x196c32c80670d56) (w 0x21ac2958876871b 0x1ba422b85670847 0x23ec36f882088cf 0x1ba441046a788ce)))) (q (q (q (w 0x260c4bc86a71186 0x1a9e27283f70e9a 0x1c0e14d8bfb15b5 0x221c117815106f1) (w 0x262428680f30e06 0x119c3dc87ad0ed6 0x21e444a852b0dd2 0xb24444888b1122)) (q (w 0x54448d479b92de 0x14340798703115e 0x1ee43d6876b1312 0x23b429586e908ce) (w 0x22fc46c887f11ce 0x186c30e879b0d4e 0xb244b78039071a 0x97c28980670d56))) (q (q (w 0x196c32c80c308f2 0x14e42b5406789ca 0x12541e98502871b 0x18640338cd90cb2) (w 0x1e6c353886c88cf 0xe4272825f0592 0x22cc16886a68f37 0x1b451c889111ce)) (q (w 0x2cb40d6802d0706 0xc43cd86ab0b42 0x73c0b280cf027a 0x33ac57b830b0622) (w 0x30c23c825f0a26 0x134c26a861d0cb6 0x109423b80390cb2 0x10742f381b50852))))) (q (q (q (q (w 0x119c3db8475084e 0x19c1e9861b19b2 0x5843ea40318c32 0x217a233c28712de) (w 0xf4c30e84670062 0x1964061861900ce 0x1e22018c6110cb6 0x21c44368867073e)) (q (w 0x1bac47d406790d2 0x11d636e863088cf 0x218443b86dd15f5 0x344164803910e2) (w 0x1c0449d851304be 0x196c35686110c32 0xc6223bc0310d52 0x7f40fc85e70a32))) (q (q (w 0x115c21e46a7839e 0x146438182f68f13 0x1c0e061896f0536 0x21943cdc14b108d) (w 0x21e63748adc8fab 0x26e421f839f10d1 0x21c422b88790fc6 0x45c164813f026e)) (q (w 0x1b404d8a22822f 0x17a40fb885f022e 0x1edc35387030bce 0xe4c1ee83d508ee) (w 0x187430d86190e02 0x16840b281cf0c22 0x2ae4354896f0536 0x11e412f80310d5a)))) (q (q (q (w 0xc632d86590186 0xc9c08bca490db1 0x4fe37c872e826f 0x14945b34477838a) (w 0x7b40ed46a78bd2 0x145425a84a283b7 0x1b3425f86888e07 0x5923dbc6d10e5f)) (q (w 0x2d044b1487f8392 0xe7c455491b8cb6 0xa8c18a4a25915e 0x18043978c24944f) (w 0xd44614472f86a2 0x292e25a849e9473 0x1832527ca4f0d11 0x1b340ec842b0c2e))) (q (q (w 0x1b2a537c9710d9e 0x1d7c28a8a7d9896 0x289e14d8a26952b 0x2ad60d481a30439) (w 0x230a343ca4f0d0d 0x2172527c45908ca 0x238255ec52b0a5a 0x11944034adb89f6)) (q (w 0x26e421e4add829e 0x1bf43df857895eb 0x10ee1f3843a8f7f 0xb1a57bc49914c1) (w 0x73418c4b15830a 0x214429c88e2964b 0x200c4764851957a 0x23c255ec6630cce))))))) (q (q (q (q (q (q (w 0x198c4204b4b8cc6 0x184c2bf4841908a 0x19dc3664b618c22 0x2dd62ba888c96d3) (w 0x18325d0c3430709 0x1b340e98bcf8856 0xa945138bd58d9e 0x305e1a6831497bf)) (q (w 0xe225b1c66116c5 0x13bc4344c2b85ea 0x30fe2f5886e986b 0x2f3e3668bcf0d9d) (w 0x2f7c1c24c43854a 0x2bfc06f4bdf8686 0x1f40044c4b89ba 0x872632c08118a3))) (q (q (w 0x9040bf8c678102 0x9060f8816482ff 0x2e6c21289a90a99 0xf645964c7d897e) (w 0x32de35586ad1927 0x12ec1c98b2d0d5d 0x147a596ccb70d16 0x248a67ac4030212)) (q (w 0x33e63b08cf78072 0x33f63768cfb86f2 0x18ca67fc4570ad9 0xd4c66b4d018b46) (w 0x34161a483829a07 0x28b2683c7210de9 0x1b425c6c5fd171a 0x21a263ec6cd18fa)))) (q (q (q (w 0x2da426d88730906 0x208c28589c508f2 0x10f43c5878d0f46 0x217c4378a2307ce) (w 0xf4c22886170c22 0x219c01c84730796 0x1814368852508d6 0x1bb465388648f17)) (q (w 0x211c0a480391672 0x1bb459c4ca79056 0x524653824910ca 0x1e2c4358545108e) (w 0x114430286d10a4a 0x1e2e239882b0072 0x288c11681bf1425 0x1844376885f10de))) (q (q (w 0x211c43281490c2e 0xd441b0835b10c6 0x20ac235878b063e 0x1844437414988e6) (w 0xc7c3768a13037e 0x211c0a3835110c6 0x20ac1168a2306c2 0x52463e835b10ca)) (q (w 0x185c42f41478c0a 0x2b0a0a3c14708d7 0x14b407d856d01d6 0x51e30a814681d7) (w 0x3ae376814b01d5 0x2ee2088c0550221 0x21ac29e86cb096e 0x11c401c839701d6))))) (q (q (q (q (w 0x211c432814708de 0xd441b0835b10c6 0x1814228814918fa 0x190430985c481d7) (w 0x1a0c1a686cc828f 0x7942068c588293 0xdd42b6858b0b9e 0x1eb449987d706f2)) (q (w 0x248c41184f90ed6 0x52c3768ac30db2 0x276c16482f310ca 0xe41468ceb0d5a) (w 0x15fc35485a110de 0x129425c8b2710da 0x46c29285070a9a 0x289c40689fc8f17))) (q (q (w 0x211a5dcc6170d56 0x26a45cd886b0f16 0x10ac3418bb90b76 0x5242fe85e9184e) (w 0x2c063768b008f17 0x6a43204bb98072 0x329e2288b3898b3 0x219432086ed02a2)) (q (w 0x1abc36182f50352 0xe429285bd1572 0x5c43a78c909a13 0x217c43687b910d2) (w 0x185c309856b1826 0x190437681510c06 0xbc40d4886510c2 0x14942de82c905ea)))) (q (q (q (w 0x324648384e50072 0x54c22c86ed1255 0x93c433882b10ca 0x1b0c320861504a2) (w 0x13944838c910d56 0x324601c85bd1a12 0x3412684c4ed1771 0x18545654d0b85ea)) (q (w 0x15ac23c852d10d6 0x1da43cb897916ee 0x1bb40a883750ec2 0x2194430884710d2) (w 0xbc418f83531826 0x1b3c30182c905ea 0x16f43658a2d0d56 0x1902686c03909ca))) (q (q (w 0x52c1bb821f190a 0x1b4418f8353108e 0x21aa642c6ed0072 0x21b44338c0116fa) (w 0x21cc27286130c2a 0x180c609886910de 0x32442f485fd16fb 0x300467c8c849803)) (q (w 0x1a04376803909ca 0x16f46488d0d0cee 0x32161278d049803 0x34343528c0110ca) (w 0x136c4344c019922 0x19241cc839f08f2 0x1fcc4ed81710b1e 0x217c433886d1266)))))) (q (q (q (q (q (w 0x1854309882315d6 0xe437688730c2e 0xbd4178886510c2 0x2ae435786610cee) (w 0x16f46008d0d8c22 0x34323c5c78b02ca 0x1a0c3544c018b7a 0xf14276848a9a1b)) (q (w 0x15ac13584190196 0x31409381250ada 0x1c544bc8305196a 0x1d8c3b487511312) (w 0xc9407d83750ec2 0x26a45cd886b108e 0x1bb40a886cf0a4a 0xbac43288610072))) (q (q (w 0x1a0c16482a305e6 0x1a0c68686ad0b76 0x1e2c4318c0102ca 0x1bb40a58ac2818b) (w 0xb841ce8a9c8197 0x17441ba85890376 0x10543e987611266 0x2bac49188231586)) (q (w 0x21940a186ed1256 0xd7c1ab89db108e 0x12943678cd9063e 0x180c609839710d2) (w 0x168427286cb0bd2 0x15fc2dd8039051a 0x21b43508a2d10de 0x32c43241258b6a)))) (q (q (q (w 0xe5c30186cd06ae 0x14945cd84b9108e 0x1a840b28039024a 0x1e2c43185bd0b76) (w 0x1aaa065c0c509ca 0x13945dc41258546 0x1aac17988650a4a 0x32440b241278d06)) (q (w 0x49e06580c5024e 0x2194376815116e5 0xe435582c905ea 0x2df21cec6cf063e) (w 0xe430886410bd2 0x9ac16088608833 0x1ccc4c6830304be 0x1b44511831f041a))) (q (q (w 0x87c31d82510342 0x185442f81bf0832 0x218c308886f0c2e 0x19dc43986a50d02) (w 0x55c615439d873a 0x24ac376886512ee 0xe5c238882b029e 0x18f463e8aa30072)) (q (w 0xe7422883d30c72 0x13943c586b102ca 0x31609380cb018a 0x31434181250d9d) (w 0x21aa062c0cb024e 0x276c43640cb87ce 0x49e1f3850e824b 0x14721cec473072d))))) (q (q (q (q (w 0x141dc44198216 0x1faa252c4a31756 0x1b3a31cc6dd0bd6 0x304c66f435f86be) (w 0x1c560df85d08c7b 0x83a399c145108d 0x1abc43a478b9302 0x28b617787948fd7)) (q (w 0x2a8e36f86e51201 0x2df65cd83610da9 0x170a600c2ef0581 0x2d62648c6150c3e) (w 0x34360a886ed05a2 0x24d62ba89351045 0xe12687c4ef10e9 0xbbc357437b86f6))) (q (q (w 0x344e17683889a23 0x30c1454d15847e 0x170a68bc2a10caa 0x235268cc3d50c2e) (w 0xb0268dc4ed09f6 0x1f8c3184d1d8542 0x348610b83829a3f 0x348e26d83cf160d)) (q (w 0x349611d835b0705 0xb1416080bb0515 0x34a610b82c09a4f 0x34ae26d83cf0d5d) (w 0x34b627286af1a35 0xc5c18c81d11689 0x54e0a9882a968b 0x1f8c2928a470c69)))) (q (q (q (w 0x34be22b89231606 0x2d6a698c2471785 0x12fc49f4b5b89aa 0x1c0e0608702927f) (w 0x307a699c15310c9 0x1b745324c1f8dc2 0x1d6636d875894cb 0x323a69ac6dd14b5)) (q (w 0x37458a4c8f8ab6 0x1e4e2ae8792962b 0x297a665c6db1995 0x1ba467f4a5f8ab2) (w 0x1cbe0b1872e99ff 0x34aa5d1c6ed1745 0x1ba45c24d2b8a02 0x20962ae8824970b))) (q (q (w 0x32f25efc16317bd 0x1b8c49c4cbd8296 0x2b0636d8ac09273 0x2c0a590c6dd1641) (w 0x1b8c5d24b038dd2 0x27d637089f4974b 0x333262fc6e918bd 0x1b742b84ccd8dc2)) (q (w 0x2af63328abc8ae3 0x34ba3fac6dd0fe9 0xc0454d2f8ab2 0x1407240898112) (w 0x1ba456b408b81c6 0x3962ab8b7681c7 0x33fa3c4c5590f11 0x1b8c5ed4ad78ab2)))))))) (q (q (q (q (q (q (q (w 0x2e5e2aa8b9696ef 0x2c0a3bfc0070efd 0x15743f04b038ab2 0x1ed636f87b48fc3) (w 0x4da5c5c6e11715 0x1b7404841378dc2 0x2f363718bcc8123 0x206a5edc6e91a5d)) (q (w 0x7c43064cff864a 0x116403a843e9a5f 0x1e5269bc557073e 0x145c2044d3993ce) (w 0x1a3432d4d3b80aa 0x845ca4d3d9682 0x303e0c28c0e972b 0x14720edc1db0439))) (q (q (w 0x15d42c54d3f8a4a 0x350e4f383829a83 0x351617483570705 0x351e46484591089) (w 0x5926a4c2e90705 0x35361768d4b85d2 0x63a6a7c39f0b19 0x23b26a8c28b000a)) (q (w 0xb126a9c8c9073e 0x26b469a4d558042 0x61c65b4d578f5e 0x5144254187858a) (w 0x356e17681649ab3 0x357647685a31201 0x27564ea89a9158d 0x24a0bbc72702ed)))) (q (q (q (w 0x2f4c2d8472780e6 0x357e2cd865a958f 0x21d26b0cce90709 0x358e2d085a30d56) (w 0x23f2694c27b1a51 0x23ca6b2c8e90b46 0x1b3a6b3c8e50b46 0xba44d74d6986c6)) (q (w 0x235a6b6c8af1ad7 0x17526b7c8d30cc6 0x2e406f4d7187ce 0xf761ee80369ae7) (w 0xc526bac12b02ad 0x92451642b98572 0x35e605c83169aef 0x277c6bdc80d062d))) (q (q (w 0x246a6bec34302c6 0x1814368491b8502 0x36060aa88469aff 0x1a1e302868708f9) (w 0x360e48281a11805 0x59215cc2b90439 0x8ec3ca4d8584ee 0x362625b868a9b0f)) (q (w 0x362e47d866311ed 0xd0c4ef82130705 0x1d6e38d875a8427 0x363617a823f0705) (w 0x33bc18c80550225 0x36462ba8b169b1f 0x1a6a6c9c4bf0f85 0x125432c4d958b46))))) (q (q (q (q (w 0x366624a8afe9b2f 0x147a6cdcd5715ad 0x19846cb4d9d8216 0x34d43788a649b3f) (w 0xc641a78d848de3 0x9dc1894da1863a 0x9346c243138696 0x2e418e4da3848e)) (q (w 0x369e2728d109b4b 0xa0460180270585 0x6046c282c29b53 0x1fb45324027804e) (w 0x36b6152865a9b57 0x1b3a621c1631885 0x29a26d7c75f0e06 0x29a626e84e3079a))) (q (q (w 0xd140e789490e5d 0x36c628a849e8e5f 0x2f3c3db8c870d11 0x363e28b8d8e990f) (w 0x36ce34084b90d59 0x3552092c1250c95 0xf4c3574d558046 0xeac2274db587aa)) (q (w 0xa0413b868a8757 0xc4e08383129b6f 0x36e664381f70f6d 0x5da6ddc2311055) (w 0xf8429141778e1e 0x34fe23c8d3e9b7b 0xb0c16281831b09 0x370618583829b7f)))) (q (q (q (w 0x1d6636d8aef0eb1 0x2bbe2868b630d7d 0x2d8e4ed85a30b15 0x16f4657ccaf1a21) (w 0x37161a387329b87 0x329a6e3c39f10cd 0x19bc0ae4ca78072 0x12bc55c877510ea)) (q (w 0x1b0435f85f30cc2 0x20441e2845309ca 0x21bc4918b391586 0x371430a861110ce) (w 0xd0c0b28191063e 0x14e436f8039068a 0xd1c423834910ee 0x219c69a84489b93))) (q (q (w 0x2ce449184571022 0xe418f8dc50dbe 0x211c1a488770a72 0x37266e48871068e) (w 0x1aba6e5c61910dd 0x16e46e6c6ab195a 0x3544924dcf85ea 0xaca492c2d909de)) (q (w 0xbac61c4dd184d6 0x374e1a683169873 0x1102591cb2315a9 0x298a6eac94f0f1e) (w 0x1ab26ebc05300ae 0x7246774dd985ee 0x22fc0b888889bb7 0x9e613c82c09bbb)))))) (q (q (q (q (q (w 0xe0c366863f0d55 0xe0c1248819187a 0x1aaa40ccc690c7f 0xd740ab4c3d8cee) (w 0x2064127863f1856 0x2dee5bd85b29bbf 0xe5a6f0c57511b1 0x1a043208db508e2)) (q (w 0x16f4127863f0d8a 0x16f46ef86ab1032 0x2066650863f9032 0x18fa650c3490629) (w 0xd243664ddf96e2 0x3796351847c9bc7 0x1b3435180eb0c81 0x377c124863f06b6))) (q (q (w 0x1b9459c48199032 0x379e372892a9bbf 0x159a6f4c0fb108d 0xe126f5c4fb0dca) (w 0x260421e4ded86ae 0xf842e94981841a 0x202c36c4def8bd2 0x224c0b888ea9017)) (q (w 0x18624a80609be3 0xf3e1e783d91205 0xf2e1e583d31205 0xe026f9c6dd1045) (w 0x198454b4df58592 0x1f1434d895f0b16 0x2ed254bc9151306 0x8bc1bb4df784fa)))) (q (q (q (w 0x37ee13482b69bf3 0x2392652c5b91949 0x10fc21e839f07ce 0x296441688b29bfb) (w 0x23d43bb88b0905b 0x37fe0d4825694b3 0x380637586e711f1 0x95a701c5eb0e29)) (q (w 0x6ae04e80990356 0xe1a12bc2d316b1 0x7344a44b598486 0xa0432e4e05868a) (w 0x382605d84dc9c0f 0x382e54585e303b1 0x29da706c247070d 0x116c3f44a7782c6))) (q (q (w 0x1d5c2874e0f8dba 0x7f40fb809c8eaf 0x38462988774813b 0x2d525d1c2e51745) (w 0x1dac5d14b55866a 0x11742fa4e138db2 0x385663688008beb 0x2ce270bc03f038d)) (q (w 0x14c43bc4c2d985a 0x38543384e198a6a 0x385c1074e15852e 0x13dc5714e178416) (w 0x384629a8e1095c7 0x1efa70dc7bd0af1 0x5ea70ec6630cde 0x5ee105820d001e))))) (q (q (q (q (w 0x386a3b7c4610edd 0x4c0bc4e1b9c22 0x5e619786fc8027 0x59270fcd1b124d) (w 0x40c0044e2182fa 0x3896056848a9c47 0x5ee37a872502f5 0x389e1a8834d02c9)) (q (w 0x2c761418b1d0cbd 0x15b2714c7d70ba1 0x16d43554e2b8a56 0x17ac7148df29c5b) (w 0x38c6401858a9c5f 0x127a338c8010ce1 0x2ce2719c65f1682 0x1e8c5774e3588b2))) (q (q (w 0x38440ae4aef935a 0x19ec17986ac9c6f 0x1b742328e2a9c73 0x119429c8b389c57) (w 0x2f0271dc6dd0072 0x2eb432e4e3d8486 0x38fe2968cb4975b 0x1bd2720c4ab0ce9)) (q (w 0x19845fe47258e4a 0x387e01c8e1e97fb 0x1b3a721c4650c69 0x9ac3a94e458cee) (w 0xcb619686f49c8f 0x2ce2724c6e31b29 0x8bc5c54e4b8a5a 0x163c1e185b29c9b)))) (q (q (q (w 0x643204e4f8b16 0x394e27b85669ca3 0xe1272ac2d90569 0x6fc08b4e5785e6) (w 0x192c720864e822f 0x1c7c40085771c83 0x144a2bbc6f50dfa 0x26a4367457d8afa)) (q (w 0x396e0db820a9cb3 0x1b3a72ec0c3050d 0xf1c2d84e5f8cfa 0x7940f486350c66) (w 0x18642c1859e8b63 0x398e7088cd29cc3 0xc0a1cec4710739 0x2ac1394e65837e))) (q (q (w 0x38ba055c3070606 0xa8459642738aea 0xa8c3664e67996e 0x15d43274e69854a) (w 0x39b6491895a9cd7 0x1c8c61e83d9185d 0x39141ec8b9a985f 0x1ab2737c723187a)) (q (w 0x308c34185c307b2 0x1a0c14e8bce9847 0x9ec5da4e7182c6 0x1a7c25786729ce7) (w 0x2e7c2fd4e758d36 0x39de20885fa973f 0x390273cc22f1035 0x5cc37e826f1002))))))) (q (q (q (q (q (q (w 0x9be3418bce82e7 0x175273dc5a31281 0x39f62ba8aeb0fa6 0x39fe37e87cf1c9d) (w 0x1f8c2728a810c6d 0x2f6e22b892317b6 0x3a0614e82a30581 0x349a741c17d1a4d)) (q (w 0x17645f84e858d06 0x38340b24e878d02 0x198c42e4e0d99d2 0x1d0413a485d90b2) (w 0x1d060e88bec84eb 0xc5c18e81ed06cd 0x3a2637c8cd297db 0x8d6167823506f1))) (q (q (w 0x286a19fc75b067d 0x115c41f475b873e 0x2a6a527ca4f106a 0x23e2745c79503d6) (w 0x15b42b5846509d6 0x4c409583169d1b 0x3a4625f8db69d1f 0x15bc29584591179)) (q (w 0xf642814e938ad6 0x3a5635686ab0972 0x2dba74bc5c1072d 0xb4465f4b6f8a56) (w 0x29761688a5c997f 0x3a6633b8ab902c9 0x3a6e0b8839f1269 0x284a6bdcd7b0629)))) (q (q (q (w 0x35fa74ec22d00ea 0xb4c4174d7f86a2 0xddc1ba822d1086 0x15c2ef8bbe9d3f) (w 0x2c3e1178b0e8bbf 0x2efe58787ed15ad 0x322e22b8c8b15ad 0x3a86422852b1071)) (q (w 0x3a8e42b833b11f5 0x252a752c04d0225 0x334a753cad712f6 0x14cc3bc4ea98eea) (w 0xccc37e45338a6e 0x5c43c58a6a9d57 0x22f407d884c8f17 0x3abe0c18d269d5b))) (q (q (w 0x2dca758c3bf1779 0x2dce43a886105a6 0x22759c5b50d5d 0x36145894eb59b52) (w 0xc00281129d6f 0xdd44a58ea28227 0x5946c28dd29d47 0x43c08680089ba7)) (q (w 0x2c961a78b249d73 0x46275dcb551c31 0x7fa08cc003000a 0x69c6934ebd863e) (w 0x285e50b88f29d7f 0x257a760c3ef0ba5 0x2da2761c33f0522 0x95a762c60106c2))))) (q (q (q (q (w 0x39e2763c6e7045e 0x36dc3564e798dd6 0x438981009d93 0xf9c42a4001815a) (w 0x4060b8886c815b 0x353a389c4551ca5 0x13ac34f4d4f82e2 0xc5a729c6ed05a6)) (q (w 0x17ac4614ecb84fa 0xb4c4634ecd9182 0x15143684ecf9112 0x3b4e0a5884c9da3) (w 0x3b56376814b19fd 0x3b5e47a852b11b5 0x196432d80c312dd 0x3f407f86f89db3))) (q (q (w 0x3b6e036844e81ff 0x148276ec67b0d55 0x11ec501452188f2 0x3b7e32986aa88f7) (w 0x3502770c52d1095 0x272c6434ee382e2 0xd6c34349cb8692 0x3b9e27589269dcb)) (q (w 0x3ba60b18357179d 0x196a6ddcdbb10e1 0x1b7c47d4eeb854e 0x6fc4774eed8dd2) (w 0x6fc5244eef9146 0xf5c4154a498f72 0x3bc6532887687af 0x218c43b809110e1)))) (q (q (q (w 0x3bd612483829de7 0x352a77bc1511165 0xe1c1c28247049a 0x20ac232892a9a97) (w 0x94c0ab4ef982aa 0x239a77dc3850706 0x13ec4634efd873e 0x2b9657286d09dff)) (q (w 0x219c43884571bcd 0x3c0e22b892a9e03 0x3bfc22c84fb1085 0x3252782c56b0ada) (w 0x13ec4804f0785d6 0x3c2e4288ac29e13 0x2322786c53910b5 0x351a787c84d0a72))) (q (q (w 0x351e2b7856b0a56 0x3c4647d853910ad 0x3c22789c4090755 0x235a78acf050a56) (w 0x3c344804f1789da 0x351e78a8d469e1b 0x21d278ac10b10d5 0x5546154f199986)) (q (w 0x5541c44f1b849a 0x6b46018cae9e3b 0x3c7e17681610342 0x15b477f84571219) (w 0x3c86494890d8ad6 0x25f2791c14f1055 0x514426497d85da 0x3c9e0a288569e4b)))))) (q (q (q (q (q (w 0x22fa794ce811a4d 0x231c41a88c315ba 0x232476686c09e57 0x23546b786be9d9b) (w 0x13040674f2d91ae 0x293a09ac1350276 0x21c209dc2470492 0x20ac42381550f52)) (q (w 0x14e4433845908ae 0xd645e047a98ade 0x211c0b2882b0276 0x1ea4174886708b2) (w 0x4ee49485390ade 0x1ea60aa82470701 0x267c03786b91d81 0x186c43781bf12ae))) (q (q (w 0x218c21985070402 0x1b6457587d30e76 0x87c231873f0f02 0x33a45e283831056) (w 0x4ec29a8531108e 0x31c4415406f8a72 0x211c674887108ca 0x1be495853900de)) (q (w 0x1acc33789671c6d 0x24ac77389e108c2 0x77c30a88711be6 0xba4177816510ea) (w 0x1be09d806f0592 0x20ac6b082e91c19 0x1bc0a08733029e 0x1a6209dcac300df)))) (q (q (q (w 0x208448a881f0c52 0x34d44b3817888c7 0x1de430d886f0bd6 0x1184231866d0cde) (w 0x26b43d6856708ba 0x2bac491886713c2 0x2ec44388b031be6 0x20ac4318c7310ea)) (q (w 0x504399814f19d2 0x1be43b806f0276 0x324209dc1551761 0x5e661e872307b2) (w 0x1c8c66c85c10a05 0x31a47224463987a 0x1ffa35cc6771d2a 0x118420a89150962))) (q (q (w 0x2b0c41085a31272 0x58c77247819bce 0x24145b0891a8fff 0xd145fb49058c26) (w 0x31c60108aae9783 0x3bea6b0cda31625 0x35f45c683850256 0x361418b816505d2)) (q (w 0x2e361a488190ffe 0x197c0c0849b01c1 0x38361768b1b0586 0x106418b89d71945) (w 0x197a4ebc10b0a8a 0x3b7a651cc010b36 0x16544814e378b22 0x135c2cf45959a22))))) (q (q (q (q (w 0x365c2ca86a1057e 0x165624a8ca31c6e 0x2c1a481ccd91669 0x12ee4b183930976) (w 0x249c56186b7022d 0x226c46a8d1b119e 0x12ec6cb496391ae 0x34f412f8963092a)) (q (w 0xb2430986110afe 0x55a25dc2ef05d2 0xe141c18963849a 0x328e0af816106ca) (w 0x3a844718adb1d25 0x1ea26a3cf051a8e 0x3c7465147a986b2 0x2e041c24ca3849a))) (q (q (w 0x2ece0aa8bb29c6f 0x23da749c4571e21 0x3572760c8fb1582 0x249c34f885d0a72) (w 0x214a76fc821122a 0x23d242ec85d1242 0x3b02772c8a7037e 0x3b7e2b58f0d1dbe)) (q (w 0x23cc50b827311f1 0x9ce48088fd11d6 0x3ada757c1611d5d 0x35f275bc2ef1aee) (w 0x3b0447c4d7d84ee 0xe4c1ec8c1a9dcf 0x2c4c13b8caf0b86 0x21044904c1b85de)))) (q (q (q (w 0x2106421892f107e 0x370e17681611b85 0x216429c8d570ad5 0x2bd242cc8ff11e2) (w 0x1382478c7ad08b2 0xd6c77a43af875e 0x4ac28a811295eb 0x2e341768c849aaf)) (q (w 0x19642ca8b5a971b 0x165c2c886b9058a 0x19dc61e87230b72 0x166424885048b2b) (w 0xf3626e84e3079a 0x196235ccca9179d 0x321633b872316b6 0x138a62ec35b18b9))) (q (q (w 0x32da5e4c4dd1792 0x165c7424ca98cee 0x165e2728d110d5a 0x63c58980050515) (w 0x1ab43418d27034e 0xbb475a4e859a22 0x39cc55f8165101e 0x14c3128bc10bc6)) (q (w 0xd244a48281062e 0xe1c6ab8008901f 0x9346b04bc196ce 0x30940958bfa9aaf) (w 0x2c4c6d18d8502ae 0x302c6398d11035a 0x211a5fdc34905de 0x14e46b0c82b178a)))))))))) (q (q (q (q (q (w 0x24ac5618eb588b2 0x3bd6433887705de 0x1bc41582ed1945 0x15ac2b7842308b2) (w 0x12ec6b0406f9252 0x2b0c43584590a72 0x1bc43b877b1256 0xb2475a406f90ce)) (q (w 0x21cc560892b1586 0x21dc77a887500de 0x3c0c438406f90ce 0x33a2037c86700de) (w 0x12ee5e28bb105da 0x24a66398f1b19d1 0x2c0c71785ad1c35 0x33a25e2c4570c72))) (q (q (w 0x2f126b0c3851946 0x161430c886f037e 0x21d425d887110ee 0x347a5e2c6431252) (w 0x24e458189230d66 0x21b268fc4570b46 0x24a443a8d1f178a 0x21dc43184bb10e2)) (q (w 0x331c52b8380978b 0x2014757869919d2 0xb2416f85310fc6 0x28345608b031246) (w 0x347c4368bc510e6 0x21c422b892910ea 0x1ccc0a7882b0976 0x219c43b806f0282)))) (q (q (q (w 0x2c4c68b8b0680df 0xe062de85bb0b6a 0x1ab41c08c0710e1 0x13ec43a82ef1a22) (w 0x1bc27284ed10d2 0x24a225dc8670402 0x36ec4a0492982aa 0x12ec29c88471252)) (q (w 0x21c422b85a110ee 0xbbc68886ad0702 0x13b443484fb10ea 0x219c100806f09ca) (w 0x53c494882a8703 0x21d41c084bb8e66 0x1854037c06f09f6 0x295e30f806e8703))) (q (q (w 0x21c46dd8c5f1055 0xcc4524856a978b 0x2c4c423825f0a72 0x17ac5e28ca31252) (w 0xbbc43188770402 0x112452b838110e2 0x11944a0444980de 0x34442d08dbb1056)) (q (w 0x1124272861510e2 0x34aa4a0c06f0976 0x328c58985c31a2e 0x21a430a861f1282) (w 0x13942768d110d5a 0x80417784bb0892 0xcbc70e406f80de 0x380c4b38d350d76))))) (q (w 0x1ebc3e889e1135a 0x17ac2b587ad0f66 0x379c3b78e2e8893 0x6fc22485350a62) (w 0x21dc321861910de 0x11262c2887110ea 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3062420740409147867142),(9,10847144907794660253719),(12,8597119583838905966732),(19,6899911046515666509959),(24,9187577560622870315190),(26,954875282531164297),(28,95),(45,972895730300936330),(48,1094495120403939478),(51,72544035643035234079670346),(55,623997042553383651811766550575),(56,1950085030084952078),(68,113261375783055),(69,14362787991),(72,309519165923712734181814820878),(78,8744693534779314937998),(85,6368958884011645846577117779017768),(86,8633778838071021232156),(88,13577871061738244931632),(98,139104932995244),(99,181972664418344),(101,119853948723275),(113,1657386792527913033),(114,188022327492663),(117,139104395862189),(123,13651113095330943262770),(127,1824007880823758854),(128,126447528566823),(136,914332989407846546),(137,119857237680263),(138,119859250954395),(139,38689574254271261716135983),(140,119859250946183),(146,111834567592453638510764082),(147,104576031423286146071388186),(154,56826155070416369027793036),(155,4612109392530448465962),(157,1085473625686122641),(159,164378196393990),(163,74962293209714411527602344),(164,1139547610761617589),(169,9664208929),(174,222104838832168),(182,13208413748962376736809),(185,33798608172834084745915700856586253414964740284426),(187,16322417233370934451429382),(188,9335174031208804188328),(189,6125540256393235927987932551790632),(191,788223404620783751),(195,75264635363083714307678358),(197,616564265785070719723181252782),(198,9298023808193931870364),(213,4868293345967603203088656224075916),(225,13355924648406880313355),(237,579413066993516285054074077322),(265,58337570707452373950128295),(282,96718788228417418722279441),(288,130304208887976),(296,132503232192657),(298,7084382987553988771984),(299,38690090763108074094198816),(301,1080969475564880016),(302,5050894460773731803735194545209366),(311,76473745650166568704188588),(313,41875712504042078808148148795432960094),(314,34456525915544701164929030),(316,828762948898177171),(348,465521978879489530049099808910),(350,1139540462862344349),(393,6899906541816393212043),(406,14314948153214964662301),(415,37478951172067865624117276),(431,1139544860908757149),(445,7121271975400516739232),(448,623994624701744422553417138223),(454,106390195055571873393016861),(455,220457719136328),(462,132505379938449),(469,7674777890850203615367),(471,1040450275608486038),(475,977398780709625990),(485,1094495120404390089),(486,76473708770187572711932054),(487,1094502817254269129),(491,10470162465),(494,128104380047494),(497,27506161805062804009533446),(504,626472924476854018960980017339),(507,11437765008663691845682),(510,1103514961828012178),(515,70730278001249820706291850),(524,990912328639144093),(529,16913219677),(535,623994321104969209628284616736),(541,100949253964441708053258310),(545,7933036814230610911367),(547,6899906535768877908119),(548,343045836853395118289543390475676618711072),(549,13651113095330338922551),(561,76473745663672971284644009),(563,1135039056150757441),(565,1974318),(570,13577366650333306880080),(571,17531121683048928624328710),(573,284752506234715910802440798214),(574,1139544862318100653),(580,916177787583101432530488442964),(581,34457559077345613054541842),(584,1139544311555875029),(594,4908912642396202648349303235002568),(605,136902151168033),(649,9335174031210683580598),(656,990912328102002771),(665,224306613780509),(669,37480131907821365445066780),(671,121510733349021),(679,138553297944732),(680,12987016786332369551377),(688,986403230916870298),(696,309519165923766793322409361440),(699,61479310120983581885907971940762877992),(702,9335174031210683621558),(714,76473745663675718654427319),(715,5132066197011972088379668235214937),(725,93696068076206599713513494),(728,7464818089662154145019176805572648),(740,4650209049288385189583074884517069763633700946),(741,8966135548799832473746),(751,130305953980587),(762,13577380167729594302541),(763,37783101318056363772248104),(764,37480722275689318188646449),(796,4612194984016132948048),(798,9187460452737296728210),(799,1139547611097211064),(824,15053083660431359901748),(835,76473708765689468830515373),(851,1139516821147066461),(860,9335151511563211866289),(873,76473708738656327737770163),(875,114852675792886373519163437),(876,28992077918),(887,213856219643910),(888,37783101309053563100954672),(889,216055242899462),(890,213308745809960),(891,34456525915544702910005266),(892,222652312666118),(893,224851335921670),(894,224853617901608),(895,864792845495984296),(896,9187577558973267247304),(897,133055739748507),(898,3547451),(899,21270183513565901537836806884918157372),(901,3514641),(902,3547409),(903,216057524879400),(904,3547417),(905,106390195037557475152355401),(906,13355929156955920621615),(907,136351656386614),(908,1094498968963571890),(909,220455571390504),(910,216059672625224),(911,3187043),(912,3187015),(913,1139547611231617208),(914,162181455118376),(915,673463562802440916150167601159),(916,3350823),(917,3186987),(919,76473708734137883092770989),(920,1445681871819456550),(921,1277985),(922,1121515066820534441),(923,4722789847075960176654),(924,1094498968963571893),(925,3547439),(926,3186995),(927,213310893555784),(928,846779546028187787),(929,207996898847108949220239237138),(930,1914089222441615402),(931,73450582456316567458594962),(932,1914056233065988110),(933,69519986937908557633470598),(935,3547447),(936,3383611),(937,4722789854223926706202),(938,1139531116342476954),(939,232760536037143348928926007322),(940,4612231017210527318076),(941,108202661326189092844003375),(943,136355885244595),(947,3023169),(949,3547457),(950,3219787),(952,218258695880776),(953,3318099),(954,222656742391880),(955,11806479192865622130736),(956,224306009833544),(957,68725584363552),(959,8929066404873044705419),(960,2596455474971368998528150510698528),(961,116560246251666),(962,968391031765778567),(964,1504264403250921486),(965,2089320948200596116642836349575182),(966,3481935),(967,3514703),(968,3187027),(969,100949254004974105169363023),(970,869297544769175725),(971,3383639),(972,3449175),(973,10469515297),(974,3514711),(976,13356005721448725102666),(977,3416411),(978,3514715),(980,869295894763380881),(981,837771247530205330),(986,37782916783059432370339869),(987,9335169527061367193780),(989,96718788228419618752167965),(991,4206317070397085155368),(992,73147133372170714242826386),(993,623997044361407791259610415304),(994,3449191),(995,8486326530506415587462),(1000,3383659),(1001,3416427),(1002,12886179873),(1003,3481963),(1008,4722848418613416312911),(1010,599232499111764944048062873734),(1012,38690238422652149052342320),(1013,127557845844088),(1014,3023201),(1016,9335151499467107565724),(1017,3416435),(1018,616559428347343398083389521968),(1019,164380478373928),(1020,25995004526041467670028294),(1021,1878064824006098994),(1023,9335169527061702779053),(1025,36573880323514957748928556),(1027,36574175471425634928361504),(1028,7084252354570109820987),(1029,4722789847626051567654),(1030,1053937981860438171),(1031,5132051341127000919071551087108270),(1033,4722929492203003412540),(1034,65893393987040003142942866),(1036,139104932995265),(1037,4722789856972772868128),(1038,8634062630277010899082),(1039,4722929496601989464156),(1040,28186771550),(1041,28455207006),(1042,38689869442725882091987023),(1043,1053958323832209555),(1046,8855301942176215605295),(1056,62478827583202574600534130421159043088),(1064,138553096110173),(1068,343044839749648588112817456579601379065888),(1070,7626810005901326202649757012918300),(1084,1657386792527921231),(1085,1504246261309063238),(1087,842272098110234792),(1088,1080959577744744497),(1144,13023824697839591759886),(1153,9298276039463033053394),(1154,623996742166850855707648311464),(1155,14832836817),(1156,3383655),(1157,8486340029205837258813),(1158,871584749913088787816691499040),(1159,783720353071489158),(1160,136354877718617),(1161,3793251341227086400811801053454418),(1162,3449209),(1163,36574286084320138514333728),(1164,11437499272096421175334),(1165,76171477315281164759933111),(1166,3383599),(1167,316949224343168704756180254752),(1168,13872496542763753201752),(1169,27717009502),(1170,4722911475605000609830),(1171,4722911482202540408888),(1172,1121502422369542289),(1173,576512435256164384),(1174,1085473625619234989),(1175,1080990364070625361),(1176,16107307089),(1177,3481959),(1178,38689869460746878073749542),(1179,4722911475605470642232),(1180,4464634545523806421080),(1181,128107534688406),(1182,119311240405195),(1183,134706416558269),(1185,116562259992721),(1186,11142297321521979711530),(1187,8744666513181148037259),(1188,1094478076094898346),(1189,96718788444595699400957984),(1190,1080983767806247005),(1191,28723642462),(1192,1585329197550338065),(1193,8486470663288824971407),(1194,11142315338119512449038),(1195,11142671185715952746510),(1196,911162559004888571988586995760),(1197,1020099166546584232057572294688),(1198,1094477525801844870),(1199,11437526296992653131814),(1200,21542994014),(1201,869292046204280988),(1202,14020088512500382261301),(1203,13577348635934796931113),(1204,13423141001),(1205,118207567044679),(1206,76473708734147778764562586),(1207,837771247731761298),(1208,139104596893867),(1209,1139547611231568050),(1210,316950433268988321584915120160),(1211,103914385932352),(1212,3514721),(1213,2892097),(1214,1085473625350676640),(1215,1572993),(1216,232756908816962640674497576974),(1217,3449143),(1218,3121473),(1219,102814874558598),(1220,3383643),(1221,2892123),(1222,3416379),(1223,76473192009122789901680778),(1224,1139531116141191322),(1225,13023977812529401692192),(1226,3481903),(1227,1396217593001721878),(1228,3383607),(1229,599229175598864247485581377675),(1230,1445686270402904086),(1231,1072111691360620170398830813226),(1232,777500098112323837167787278395),(1233,38689426680315922522431502),(1234,869298093920985248),(1235,1139516820342284448),(1236,139103053766856),(1237,2892119),(1238,3416445),(1239,106114953126063),(1240,869297544769192109),(1241,1139516821147631770),(1242,1089992620221554834),(1243,1139547611231699122),(1244,3383631),(1245,11806425149669825175584),(1246,136352327803005),(1247,16644571265),(1248,1139547611231748312),(1249,136352327802993),(1250,2031745),(1251,1139543209829310624),(1252,8523265060698026549423),(1253,5132063721132004198084110181605548),(1254,539802914745270831757384581259),(1255,990912328639307915),(1256,1134992872366907451),(1257,13208413754460270542886),(1258,9335146996416430424203),(1259,76473487301162949479456925),(1260,128650578813027),(1261,133056611278947),(1262,16644964481),(1263,869297544702107818),(1264,3481969),(1265,11585118260682304167978),(1266,8634058074443668545626),(1267,136351858475181),(1268,96718788228417968880746513),(1269,3449203),(1270,986391133537132688),(1271,6494024117452704669832),(1272,114852675792886373922201660),(1273,124258908258418),(1274,37783211921949166198521888),(1275,8486484158686758821927),(1276,1035947225669755014),(1277,38690090848697360352739384),(1278,102816753819802),(1279,98967926169768),(1280,8633918497494601515146),(1281,3099395317538511470598),(1282,1918659564040838266886),(1283,32340684347767820887670790),(1284,113643749955256794804297784),(1285,206716307144759),(1286,138555109056627),(1287,11142315338119445266446),(1288,9150639008432972570679),(1289,316932297315451575566866841614),(1290,1135028616293875868),(1291,9150639005139001606187),(1292,9335174031210079281335),(1293,13208332681418425950255),(1294,79170139185167),(1295,14020102025498824900637),(1296,13577380161131920089105),(1297,113259361722383),(1298,8486466149785069477952),(1299,102816753819818),(1300,139102985822269),(1301,13577380161131920097297),(1302,9187347846252058771629),(1303,105561236906039),(1304,1139531116342493384),(1305,986406529451647123),(1306,1117027414004408500),(1307,7505387898412236316570225952514146),(1308,76473487157030168680571050),(1309,139102986403957),(1310,139100838338653),(1311,9335169527061367455956),(1312,11585073225236054728730),(1313,139104597278829),(1314,1103514963975757970),(1315,139102986403949),(1317,995415378779332754),(1318,11437445227251558137903),(1319,131955220938833),(1320,186372858675272),(1321,9298086821201158496334),(1322,1139544860908855483),(1324,792357796103220073476047437872),(1325,114852675792884724251983932),(1326,136352327213111),(1327,4169450606598625550368),(1328,8486470663288824971398),(1329,1094495120404332698),(1330,13577366650333239574576),(1331,118211594215559),(1332,995413729243398294),(1333,100949106390486919353589774),(1334,936862535503896711),(1335,9335151508261589835914),(1336,134704738697353),(1337,968389382498336903),(1338,111225898279992691517685777),(1339,136352328261805),(1340,1090000867967975594),(1341,121510196502728),(1342,139104597278893),(1343,8634112159971199967296),(1344,136903694680169),(1345,136903694032953),(1346,106115221422129),(1347,106115020226720),(1348,7121280982050149761170),(1349,1859759),(1350,17833685210871661313736710),(1351,136355885326525),(1352,134156727500975),(1353,9150454358654328406176),(1354,76473708662090184122540187),(1355,69955552220664109067963232467118645286),(1356,1094477526070542490),(1357,869297544030929050),(1358,3099395317540793450536),(1359,1085497268139327537),(1360,139104060407869),(1361,16913465473),(1362,1139547611231781084),(1363,783705505234690097),(1364,1121530462131003561),(1365,16913006721),(1366,28413151358205853526523936),(1367,1094477526070509718),(1368,1094495120471548054),(1369,133605831188693),(1370,833262149740863630),(1371,1121530462063894697),(1372,136905573990569),(1373,8154384215269987958920),(1374,623991297499098549949783703596),(1375,1094498968359362743),(1376,4612231017210527285304),(1377,576512435524665376),(1378,4722789871818260496410),(1379,36271648864101102147436584),(1380,68725584314442),(1381,8634067138824709456076),(1382,11806479192865420607517),(1383,132504104632497),(1384,38688873246482259215908886),(1385,134702725243050),(1386,1099011914909311159),(1387,1585329197416046624),(1388,102815746965565),(1389,136354072313945),(1390,4464621029226761879569),(1391,4722789871268302946333),(1392,8966176068551893532811),(1393,106390195037557474279890976),(1394,76473265800575191207313440),(1395,1035925232752582790),(1396,1139516820946157725),(1397,27918336094),(1398,4722789854223926640666),(1399,69290938346567771454956415572857290778),(1400,4722929484506018873373),(1401,569517707998579937309006938246),(1402,1139543209829400749),(1403,73450730012249808406995078),(1404,4722789853673566847002),(1405,4722789852024635015190),(1406,4722911470107442470962),(1407,118761685926023),(1408,51683221241921),(1409,62128581705807),(1410,34156139369259239916372048),(1411,8486475169637500305608),(1412,8486470663288825380953),(1413,109413756493959),(1414,1121523865061089449),(1415,111225898279994890541080623),(1416,623996742240588306150480822446),(1417,8486331036855090659496),(1418,968374537145409671),(1419,13208413754460270772294),(1420,316941063208415568323806494742),(1421,869295345343209638),(1422,1094498966614499475),(1423,1121529913046130869),(1424,37783212016548400826384464),(1425,73450582312183786861117594),(1426,842268248611438731),(1427,1121530463808970968),(1428,75264598406563314047271062),(1429,972895731106103367),(1430,623997044361407791257462669479),(1431,100065692762251),(1432,1058466873409683661),(1433,896342341883292443312474710090),(1434,9298276039463033012434),(1435,74961887286771397437276360),(1436,576512435524599840),(1437,986403780672577675),(1438,869297544366366874),(1439,1049444828667314345),(1440,133605831123122),(1441,12322934004626561294410),(1442,6936818041062713122950),(1443,1040450275608510671),(1444,1612380482799722594),(1445,8929278042715825545322),(1446,101167352135815),(1447,1121530462130938039),(1448,1040456322989613266),(1449,9335151511563212128460),(1450,1842040971433844776),(1451,869291496716894365),(1452,869298093920878737),(1453,119861331779735),(1454,133597307232307),(1455,195164521971718),(1456,1974499),(1457,108207790133549827401506854),(1458,134156726722611),(1459,1139540462862344379),(1460,1139547611231781052),(1461,120960976576539),(1462,73450877460088965743984778),(1463,4722929496601049915452),(1464,136902151184556),(1465,74960116007462272821067808),(1466,8486321992267675230262),(1467,114852565094406983399596124),(1468,1666466560019808338),(1469,36271907132035531643879464),(1470,9335151509361906786461),(1471,85222285721734),(1472,869298643475431581),(1473,106115221422141),(1474,13577366650333239771215),(1475,76473745650166570851860680),(1476,9335174027361318961352),(1477,4612109392530448449568),(1478,76473487400230596342374574),(1479,103366642786331),(1480,106115489857585),(1481,118211594076231),(1482,118211594018951),(1483,3357703773920434716701),(1484,6775131975356348764950071230414920),(1485,139103053611165),(1486,16644776141),(1487,37480832969660159670714408),(1488,869297544769216672),(1489,175929981149244),(1490,113652604392412726822567977),(1491,114852675792886373922201692),(1492,118761685827667),(1493,8929206035155875692742),(1494,856728260626398954849586339866),(1495,222664862629960),(1496,1085473625686147217),(1497,106114483200145),(1498,1139544311555596466),(1499,12322848430735546228806),(1500,6174736449),(1501,1012735900909727103666564030482),(1502,6937420966373282454330931436748870),(1503,316946806196372558170414243872),(1504,42041622537833460460847873310315397258),(1505,869293696008683665),(1506,72540862325611421541720096),(1507,6775141880085588885621298107613254),(1508,1117010919316668566),(1509,614091709735945522443162370195),(1510,61147003124512628533347499552801423432),(1511,9335151511563211866284),(1512,1630361895557636173),(1513,198465338834984),(1514,626471413208682846405227020459),(1515,1040450275608510665),(1516,11843386207757056802848),(1517,5132066180689739236865131684683824),(1518,1058466873409495179),(1519,76473413397078220452782240),(1520,1139516821147566234),(1521,986391685037965469),(1522,1040450275608019079),(1523,1089975025887764626),(1524,8929066404872709161106),(1525,1396214294534086678),(1526,76169411027718040785748122),(1527,1058449279075721355),(1528,8929215044004330766538),(1529,96718677800186443045756969),(1530,1085495067505197165),(1531,8966176069101918019757),(1532,846824740312332085432238661702),(1533,5132066194896315114152559681921198),(1534,1666466566462398514),(1535,9335169527061703000269),(1536,1121502422369714342),(1537,1094477526137757862),(1538,53174251825758666165099982740552876064),(1539,4722875441310759247904),(1540,55497418992198156086805039802011418694),(1541,1121502422705299632),(1542,1139544862318362829),(1543,73146875099735434166681735),(1544,136905572950073),(1545,136903762043084),(1546,1040450275608289415),(1547,1139513522210095274),(1548,9298280542513911234761),(1549,41875732786451682312077987517155360936),(1550,96718788498638895130804256),(1551,11806479192865622065184),(1552,1139531664957087853),(1553,626472924366146514227314466984),(1554,1139539913106481325),(1555,1139547609687875765),(1556,8929070911221921120426),(1557,1121502421899878560),(1558,7707632599820793068957096267358240),(1559,76473745663680668939780273),(1560,4722888963654916227154),(1561,842273746773524627),(1562,14362288217),(1563,1139540462862180509),(1564,136901614297260),(1565,1121523315305275561),(1566,1139547611231748280),(1567,128651249983597),(1568,1062978719843696715),(1569,9335133493863080468661),(1570,1094498968963268755),(1571,9335174031210750632136),(1572,8892393620597372199057),(1573,972895731106365586),(1574,9335174031209609765079),(1575,8929215044004330725581),(1576,788210208870621318),(1577,544757697290793402271590924428),(1578,1094478076094898330),(1579,1121529911972421813),(1580,8892393620597372297385),(1581,9335174029561080512725),(1582,1139544861915488429),(1583,34156139324219942154534929),(1584,986399382491603098),(1585,13651153627726985224245),(1586,96217066512527),(1587,6494042137350181625991),(1588,139101174472872),(1589,995415378108162204),(1590,1842034374364004401),(1591,7464543302034975121872213387386988),(1592,8965959893569615552647),(1593,1121502422705299616),(1594,36272091640008665385730100),(1595,63140926257734053179022696360545189960),(1596,1094493471136735379),(1597,1666430276136091730),(1598,1139540462124204220),(1599,13208332681419164295238),(1600,1089990971155439762),(1601,1139531665762771132),(1602,76473745663672971553079447),(1603,626472622208523650349258932396),(1604,316949224232488240312916312096),(1605,38689795660253736032665632),(1606,316946806048807617726653923345),(1607,12618090910408166268950),(1608,128106997809320),(1609,1080992019110371495),(1610,1139547609419415733),(1611,1121523865128444088),(1612,9335174031760506552529),(1613,9335174027911947329752),(1614,1139544311153000629),(1615,1950089428668301334),(1616,1139516821147631786),(1618,1121523315305357481),(1619,114907555790880),(1620,76473745663680668939780263),(1621,106115490054193),(1622,1135041812513890484),(1623,623997044361371742119478616244),(1624,1630397080600928354),(1625,37783396502006285545832488),(1626,104575551798932480008347677),(1627,9187577558973266985127),(1628,972895730904776839),(1629,846779546028163211),(1630,4612109405175234822173),(1631,136351656190009),(1632,94018647244934),(1633,68727597654048),(1634,114852675792881974466011165),(1636,576527279065890848),(1637,11806479223652350337056),(1638,114859759342597481028821024),(1639,1747432393037717551),(1640,11806492703664504217632),(1641,1819489987075645487),(1642,102816485294234),(1643,986391685037899933),(1644,133605831155925),(1645,1058449279075868826),(1646,1094503917571219669),(1647,981904030141407378),(1648,1139544860908757171),(1649,316941063208429079672444764192),(1650,1094478076094881962),(1651,1094478076094660755),(1652,106115557032093),(1653,1121529913046163637),(1654,869298644482097320),(1655,103366643761299),(1656,1695790),(1657,1695856),(1658,1058466873409249419),(1659,3383424),(1660,2629760),(1661,576496490189815840),(1662,35737886392352),(1663,38689094508320405579890717),(1664,111225898316026438285582384),(1665,1139531114798727325),(1666,1139516821147680944),(1667,179773641162792),(1668,6174728257),(1669,9335174003719671251113),(1670,51681409032240),(1671,16643727447),(1672,1121523865061171383),(1673,869295345208991904),(1674,869295345141883040),(1675,134704335896755),(1676,1049465171041706152),(1677,16644751449),(1678,1103483076057931942),(1679,316950433453541336762647511119),(1680,869298094524981415),(1681,8597218685024632193230),(1682,1139516820946280621),(1683,8929061902373466046630),(1684,8965946382771740352687),(1685,1121514518809747640),(1686,127557711626329),(1687,1080994218401956011),(1688,106114953126033),(1689,12886081569),(1690,14020088508102268911676),(1691,12322888959833657434129),(1692,9150454358104572559533),(1693,1053963822531436699),(1694,9298276039463032750258),(1695,120406858768467),(1696,13208386729564038815782),(1697,9150454358654328373421),(1698,1139516820879220912),(1699,7140032177226632345231824473800736),(1700,869298094457921712),(1701,869298094457749649),(1702,106115288719532),(1703,108202698242195238399959087),(1704,599232499111751435999570624679),(1705,9298194954321929101383),(1706,101167351849095),(1707,569510755641982378827278827665),(1708,105563585773601),(1709,869296445190471852),(1710,9298276032309361516649),(1711,1099011915244781735),(1712,76169447916704786392785041),(1713,1098979471732318311),(1714,9150675058121249792105),(1715,9150639029324163661929),(1716,626471412470831097305934168220),(1717,869296445190447279),(1718,69520060747404500412448832),(1719,9298249001915302977622),(1720,13355924648408021327914),(1721,100065961238662),(1722,121506840666256),(1723,9187564022332975931565),(1724,846779546229465235),(1725,8633923006042299809964),(1726,8633945524040772264110),(1727,1139543211641364653),(1728,106113677795356),(1729,73450729886136926427553966),(1730,842273747646120104),(1731,869297544769167533),(1732,1135041812513841332),(1733,9298249016208954138736),(1734,1121502422705234089),(1735,66800641758581733673107611),(1736,108203325485551235583762502),(1737,5111783788315420822729688700616904),(1738,113643749955257346237980728),(1739,1099011914909573335),(1740,1094495120471548039),(1741,37783101309053563033845792),(1742,990912328102273181),(1743,1094498968963571829),(1744,6899906535768945041562),(1745,7121285486199533084817),(1746,842270998262898835),(1747,1121523863517585497),(1748,1094477526137757831),(1749,13023964328121953026096),(1750,1094498966681591986),(1751,76473708765672976156090523),(1752,8154424767462272884882),(1753,1139547609755197624),(1754,136903225057464),(1755,9298262511619103187123),(1756,626472622208523650349258932401),(1757,131951059410991),(1758,120410617364555),(1759,8523238036351483216022),(1760,7121285486749288890539),(1761,76171514204273959291510953),(1762,106115557187617),(1763,113256610586695),(1764,12953559227),(1765,1892458),(1766,9298280542513306992820),(1767,76171514204268461733347497),(1768,11437499272096421175318),(1769,9334894775044209442970),(1770,4722789864670293966862),(1771,1094495120404078731),(1772,75264635255001721230229672),(1773,846779546028318867),(1774,8486430115490425069607),(1775,544987238133006368),(1776,8486484121854260568154),(1777,1139544861982597307),(1778,76473745654669618575777965),(1779,544987237864570912),(1780,85768014356507),(1781,1585333595596882000),(1782,1139516820946329760),(1783,1630433370859986986),(1784,9150620988537844391975),(1785,233104854622302),(1786,869298093987987513),(1787,1139544311555645621),(1788,96718788444595699669393440),(1789,11437247068317056942099),(1790,6774904233074746505169469876854798),(1791,8855301948225745174700),(1792,136355549028417),(1793,109412398870107956040917039),(1794,8965986917367544127627),(1795,1099011913835569335),(1796,972895731106341011),(1797,124806113878154),(1798,601707171482140820869540626601),(1799,37783101309054662545375249),(1800,222659493994568),(1801,576527279065669692),(1802,297140974715081595626671513649),(1803,747805852612901954708832616486),(1804,224308761436232),(1807,9150548901257060188216),(1808,824257699600760999),(1809,842259452384067718),(1810,34457559077345613054541851),(1811,139100906021032),(1812,1914089222441812010),(1813,106390084321064235808587793),(1814,1121530463808970936),(1816,7261402250730260869058943500255270),(1817,8966135553199758000274),(1818,4722789871817454780433),(1819,7121271969352598683805),(1820,1121529912375124149),(1821,563012077976002577),(1822,869298093920854161),(1823,12765570287405265018909),(1824,921139219441970303187357696050),(1825,13577380161132188532753),(1826,1139547611231649980),(1827,38689869402176441069002778),(1828,13872496542763753201720),(1829,4722789871267766075421),(1830,37783101250491923128770592),(1831,891425031574052344718489354278),(1832,72846488431829688939323532),(1833,13872496536164938293303),(1834,1396182408629633046),(1835,1121502422705283232),(1836,1139544860841803964),(1837,11142099159290017587238),(1838,950361788171845811),(1839,1139544311153205436),(1840,1089998668676251814),(1841,37782363281649782474809391),(1842,11585037196439035723823),(1843,623997044361407791257462661287),(1844,139104060121269),(1845,13651108587333000773682),(1846,316949224232488235914869735456),(1847,9335174031207529119901),(1848,9335174029561348661427),(1849,1139544311555612853),(1850,7627107077052457967525339045756980),(1851,13429788193594314154028),(1852,4169387534761486311456),(1853,38690090848697360352673840),(1854,38689869460746878073782314),(1855,7261399777570449922909246547361830),(1856,103916131229862),(1857,73146875104243433854066857),(1858,42041886285921773965133092213197562030),(1859,5132066197919072479645585781776598),(1860,19646963250823611354791942),(1861,869297544769151130),(1862,7140022271285145504595350892314641),(1863,995398333932773533),(1864,9298262516566905512115),(1865,9298239962828331688015),(1866,1121530462466654392),(1867,1121524414548639913),(1868,9335174031209408135340),(1869,2596433187819015579085188584890415),(1870,316936528740341710701602275345),(1871,6490985146439458115534816635379744),(1872,1135026962529230864),(1873,6490995067489639504846907622416416),(1874,981870491076804751),(1875,316946805606018193319367401504),(1876,25390246441301327309316143),(1877,15089729419808250069021),(1878,8043708243427744768027),(1879,8929264565456276480169),(1880,56831352556529929865878990329846833225),(1881,1121528813870317752),(1883,616566985831122729758635704488),(1884,120409073868934),(1885,4612104892779514535976),(1886,8707655931444491026493),(1887,73148609107194111763841193),(1888,623994928666900496128685047864),(1889,421970740470230873575832562115997887414300),(1890,9335174031210683146397),(1891,36574175430877293685628960),(1892,623997043402050974995499638963),(1893,1094478076094881946),(1894,7707939643711617773674649356976188),(1895,9150512902143969075257),(1896,1139540462795194525),(1897,927827290380312609),(1898,423374103060545565),(1899,1135035763588415581),(1900,9003105606937009922230),(1901,936862535504150543),(1902,1121529913448792245),(1903,3925274200778222785618671109422053512672903200),(1904,864776896603971648),(1905,108203104088588605979025455),(1906,9298212957725321977899),(1907,623996742129952822722942402616),(1908,9335151511563211907253),(1909,1094498966950027442),(1910,16913399937),(1911,8855491099955487432747),(1912,13577938607485915627568),(1913,623994322211679260863409545230),(1915,131954281152545),(1916,477893520221250436961162428448),(1918,8855473044873370263623),(1919,136353266999374),(1920,8855364963430585532448),(1921,4722875441310490812448),(1923,1139547609419407541),(1924,138555109113945),(1925,76170370118769692293922848),(1926,1135043456009175133),(1927,1135020366264770638),(1928,1135039057962598493),(1929,4746623651983399795855580090941575),(1930,102814874558554),(1931,138552827412569),(1932,136347831197728),(1933,1121502421430018193),(1934,869295894964707473),(1935,76171513983567890065268905),(1936,74962256181074287708045344),(1937,1179681),(1938,113260167282721),(1939,131951865233441),(1940,8929075414271926919334),(1941,614090803521155588701226123320),(1942,7707939646129764596837884078243900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546102,get4 s2546102 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546102 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17dc35e832f02b9 0x118429888111c22 0x2b0c49182e705be 0x21dc5068ac11bce) (w 0x57216fc87509f6 0xb9c6808e11044a 0x19bc35984610fc6 0x379c5618923126e)) (q (w 0x112443685a31272 0x13ec43b82df10e6 0x353216fc87110ea 0x592224cd611766) (w 0x2506589876f84f6 0x1ccc0a784491055 0x1bc1c082df0282 0xbbc2ca406f90c6))) (q (q (w 0xe06781886685bf 0xbbc31f88710976 0xb7c2cb861f00de 0xc1216fc2ef00de) (w 0x1c1443584499bd2 0x15bc2f487b9188e 0x1656431845714be 0x15fc6428c4d08c5)) (q (w 0x97c2ca88670c36 0x30042e1831f06ba 0x13941ec8c0b058a 0x1c8c6178ca91ac6) (w 0x21c425d8677187a 0x165643682ef0c7e 0x17a43168aa1133d 0x21bc4ed81bf0e2a)))) (q (q (q (w 0x14943e988670c36 0x2b0c36c8aeb08ae 0x165474284e51256 0x12ec43882df10da) (w 0x218c10082ef0c7e 0x13ec6f342df80de 0x219c22b82df10ea 0x12ee30988710c3e)) (q (w 0x16560a08ae90e65 0x20aa2cbc06f0976 0x1ccc31fc14f1766 0xbb40b284bb133f) (w 0x219a25dc59705d2 0x292622b85978c3e 0x97c43587191c19 0xd7457681171bd2))) (q (q (w 0x93c0df8383063e 0x18445b0894110de 0x2506431820115ea 0x190c27d86b10f01) (w 0x21b4037894110e2 0x165416f88750976 0x1814572494180de 0x1e044384a5786b6)) (q (w 0x190c27d86b114ae 0xbb40b2899f02ca 0x21d4037894105d2 0x250625d886d05be) (w 0x2bd40b283570da1 0x93c75f864094af 0x1c542f48a5702c2 0x218c308886f13b6))))) (q (q (q (q (w 0x290c680424f90da 0xb9c3ba815d044a 0x24dc33086650cce 0x21c42d1893908c2) (w 0x11442928415049e 0x13ec0378de71586 0x2bac3e989230fc6 0x12ec436894110e6)) (q (w 0x1bc2ca82df10ea 0xd6c23e8870849f 0x249c0b285a30cc2 0xb2417482ed126e) (w 0x13ec25d886d049e 0x1be03782df10ea 0xc5416180b91981 0xa046d48dc9062e))) (q (q (w 0x198418f8c6e8173 0x27844d686bb1a6a 0x14e42b587b30f5e 0x93e2f58929108e) (w 0x93c43a8a491bcd 0x184c43885eb178a 0x93e30c886f10ee 0x10646be848f0d15)) (q (w 0x287c2928423108e 0xb7e33088770d76 0x205c4f08b850b2d 0x16d443885eb05be) (w 0x21d468886ad0b42 0x139427684fb10d2 0x80430c886f049e 0x93e03780b910ee)))) (q (q (q (w 0x50439983470709 0x93e037824f05bf 0x20ac567846510e1 0xe0c18b815504ee) (w 0x211c6e4810b070a 0x2b0c2b7886b0a72 0xb9e4a789790ef6 0x302a25dcdc31d6d)) (q (w 0x12ec60d81ad1b92 0x139427d88751a22 0x12ec16f82e68977 0x1bc10080b9049e) (w 0x187c780424f90ee 0x8045608873120a 0xbbc43a82ed0592 0x21d427d806f10ee))) (q (q (w 0x5944cf824f05de 0xb7e12782ed05d2 0x21cc5fb857f1235 0xd1427d82df1582) (w 0xbbc176816510ea 0x21dc12782c905d2 0x2f6c6dc424f80de 0x186430f8d7d10ce)) (q (w 0x21c41a48d05043e 0x1bc12780b9171a 0x7dc5e142df8402 0x11945b38c271056) (w 0x3414561892b0a4a 0x21c41a483850282 0x20aa173c0b9171a 0x21d42d18c8d1aae)))))) (q (q (q (q (q (w 0x504682821f05ce 0x2e344388349070a 0x804037824f0172 0x34aa173c2df10da) (w 0x19846188c9108f2 0x1ab44ed8625035a 0x21a443a8bfb1a22 0xb9c27284ed09f6)) (q (w 0x21cc5c682df10da 0x1bc1008d050172 0x50448f40b9849e 0x29bc0f58661070e) (w 0x21d41a48e051292 0x187c43384570e5e 0x24aa16fc61310e2 0xb7c6dc83870282))) (q (q (w 0x184c433887108ae 0xb7e39783490c3e 0x7ac0f880c11781 0x38144a48abf062e) (w 0x21c2173c3490502 0x15fc1738b8d13f6 0x13ec39782df10da 0xbbc176887502ca)) (q (w 0x93c05c82c905d2 0xeda037c20100de 0x96205cc02909ae 0x2cb4693424f83ee) (w 0xb7e2d18a2084b3 0xb9e5898d511a4d 0x20f441f85eb1a01 0x45c41e43b7908a)))) (q (q (q (w 0x362c07b44bb9062 0x2d2a2cac8f711de 0x198c4f845b58bd6 0x239c47688e911ca) (w 0x1aee2ba8a368d17 0x3c42397c5eb103d 0x2b0c495884108ca 0x235a40bc923100a)) (q (w 0x20dc468884f1c76 0x205e347881709d6 0x299241bc1d50011 0x390c47c48e9925e) (w 0xffc00449059086 0x250627688d09253 0x226a4cfcd3511b9 0x13b4427489b89da))) (q (q (w 0x1824213809c909f 0x1d4463409d8c16 0x107c69d460b9086 0xf760d983dc93e3) (w 0x2c92416c2011059 0x157c5354a21820e 0x290e1518c42946f 0x38fa21dc55d0875)) (q (w 0x20643ff4a498aaa 0x295e05d8d788fff 0x2c8a535c1611b9d 0x1bac4a54aa184ee) (w 0x17d636e85f49297 0x287a571c55915c5 0x1b8c6804a1f8dbe 0x2ba62aa8e2a95cb))))) (q (q (q (q (w 0x370a389c6e50e25 0x1b8c16f4b239032 0x1a1e0b1868685bf 0x37f248fc6e5123d) (w 0x56c2d8455b8ab6 0x16c636f8b6e82b7 0x3a32592c6ed1d4d 0x157c74d45578aae)) (q (w 0x2d2e1778cae8abf 0xc624ebc35313ad 0x15746ea4b6f9b1e 0x2b8e3728ae2971b) (w 0x49a2acc5590e25 0x1ba464541278aba 0x1c4e3758b0e8abb 0x95a109c2e90425))) (q (q (w 0x1b743f442578dce 0x15562aa85b08fd3 0x19022d8c6eb177d 0x239a587c42b084a) (w 0x21022cac8f90b2a 0xe54203484188ca 0x101e40e84a1096a 0x18cc23285eb1079)) (q (w 0x175c2bf4bbf8c6e 0x2f0e0f581d89783 0x37b25e2c24d1a25 0x1fcc2e44bdb85d2) (w 0xbb468245c98f46 0x310e2d0864097f7 0x21b2623c10b1679 0x272c5fd4c6f9b8e)))) (q (q (q (w 0x1edc5f0824103e2 0xa0c08849cb8692 0x2fee32f851d0a36 0x3572645c2e91741) (w 0x335a646c9371582 0x2ecc5c04ca3868e 0xd0c78f81649953 0x6b45a54caf83e6)) (q (w 0x25943df4b4b82c2 0x1efe2f58e0312ce 0xe1a048c45b0121 0x2f6c1a4894913fe) (w 0x214c07d88d892cf 0x331e11f885e9983 0xc2c10e8d5501c1 0x349c16082c504fe))) (q (q (w 0xe0c0b0885f02fa 0x331e176806f198e 0x36aa66bc27f0011 0x23cc421855708ca) (w 0x155e46a890111f2 0x24ac402884110e1 0x90c0a08d1b1246 0x3406037885f0706)) (q (w 0x24ac76088051081 0x346c16481411246 0x248c3d68ede9a27 0xb240a08d1302aa) (w 0x2040ab4d139a36 0xc64087810b0012 0x34ae0e48ddb0572 0x201478681551081))))))) (q (q (q (q (q (q (w 0x23e44918ac31256 0x5046808d1b1a26 0x2106037885f0c42 0x323649b8c8d1ac9) (w 0x1bc680c61d10bd 0x24e450688589a27 0x20443458d1b085e 0xc7c67481411246)) (q (w 0x24047868812885f 0x23e447985eb19d2 0x10be18f842f1202 0x201442e8af110ed) (w 0x50468d88711246 0x186c463481399d2 0x1eb447c8f0d15ae 0x204c67488599246))) (q (q (w 0x217c3108141085e 0x10be4208cc700de 0x10bc409c06f08d5 0x205e1eb8816885f) (w 0x3c3442d81450aad 0xf5c42c4145902e 0x90c10f8145102e 0x27241748384828b)) (q (w 0x51411d823f02ca 0x23cc7868a5a828b 0x3b9c4088c8d1202 0x346c18f861d1246) (w 0xe1c1c482c90c42 0x35ac71b4145828a 0x155e11d823f028a 0xe1c1c483591ab5)))) (q (q (q (w 0x217c0a28557150e 0x217a0a2c42f00de 0x188442f442f80de 0x205e6468ee68aaf) (w 0x512420ca8702c9 0x300a0a2c06f08d6 0x217a109cd3d0426 0x217c6948859935e)) (q (w 0x214a42ec06f028a 0x24ac578892f02aa 0x3c340aa8842925f 0x21224e4cac30aa2) (w 0x211a52dc8a715e2 0x1e0477c814115e2 0x23b2543cd1b0282 0x2722497c141125e))) (q (q (w 0x346c438892f150e 0x248c3d681410c86 0x13ac46b49c9828a 0x217c31089c8950f) (w 0x21741c449c980de 0x2bc4429485d9392 0x346c42e82c913f6 0x21747868ac290bb)) (q (w 0x8ec5c0485d9a36 0x2e061c48385047e 0x38440b281df02b9 0x19bc2d785ad1586) (w 0xba41768e1f0d3e 0x248c4028b810592 0x188c46345ad9a36 0x323649584570cdf))))) (q (q (q (q (w 0x1bc42f885d0b5a 0x23b22d6cd1b1392 0x190c2d689010f02 0x5164388d1b028a) (w 0x35b42d6cb5702c9 0xb2417482ed13f6 0x217668d83691702 0x210c6a58bc51951)) (q (w 0x217c399885d12a2 0x346c49187ad00de 0x210242ec1451392 0x20fc1218bc51766) (w 0x51442e814f1e4e 0x5164e4806f10be 0x512420c3591349 0x204c037885f0c42))) (q (q (w 0x21765a482c0828b 0x1a6a4a8c5a310d9 0x1f8c4a886330b6a 0x1fe22dac923100a) (w 0x117c58b858b002e 0x13f427a863714ea 0x23b46ae88450aea 0x1f8c2da88ff11ea)) (q (w 0x117e41087c51246 0x24c34d80ed0d31 0x1fbc3f3870d122a 0x3882049c45b14ea) (w 0x361c16182c504ee 0x24e2d1809281db 0x59c4388b6310d9 0x26bc13b84f58582)))) (q (q (q (w 0x87227ec8210f8a 0x5f400481d100fa 0x3b40b280dd01b6 0xd0c1c48d8702ae) (w 0x21d427e8383068e 0x205a076c42f028a 0x3b427ec2c909f6 0xa0410940ed90ea)) (q (w 0x18742bf80ed1236 0x244449740ed885e 0x84c2d18bbe8427 0x165443b89230fc6) (w 0x87c12f8aeb0fe6 0x1f1421784f50486 0xdee217837b1042 0x248c2f587e31209))) (q (q (w 0xdec48088f911e6 0xdee217821f0486 0xafc0618b930b19 0xa74693828b02ce) (w 0x1f142d184f50517 0x59c718429d9042 0x99461882c10952 0x17c42f9857504be)) (q (w 0x165445187590d7a 0xa7447b8d8b11de 0x20443f987c50d16 0xc7c4918aeb1042) (w 0x1f14145885c853b 0x23b46ae85751042 0xa2e47f88fb11ea 0x162c2d385a51539)))))) (q (q (q (q (q (w 0x2f440dd8f2902ce 0x1b042e8866b0cd2 0x204449987d70d7a 0x248c6f985eb0aea) (w 0x23e447588a511e6 0xc7c145829d11fa 0xdec0a280ed0706 0x91c22f88708517)) (q (w 0x514262881702ca 0x87c17682e90592 0x35ac139429d8516 0xa7614580ed053a) (w 0x2a721bdc4fd0515 0x1af45e884b10cd6 0x122222fc331198a 0x1cfc0ae87910cd6))) (q (q (w 0x13cc59c8bd11c22 0x5042a88ae908ca 0xd645d983871086 0x169c2d2845f10b6) (w 0x1eb40ef85750bd6 0x37cc3eb89231022 0x19ba1accaeb0fe6 0xd6431c8589086a)) (q (w 0x15d449987d70b9e 0x9cc0b28df30bd6 0x23e447588a511e6 0xa741bd88fd1202) (w 0x131414582e905da 0x34d2139c0ed028a 0x3a82145c31f10a2 0x18e4145815508ca)))) (q (q (q (w 0x365c18f8d350b46 0xe0c18f86bd0cc2 0x17ac572821f0712 0x204443b886f028a) (w 0x9cc2bf89230fc6 0x367c46c428b90da 0xcc4662852f0d7a 0xd663118a4e853b)) (q (w 0x10ba145c28b10e1 0xdee14582e9135e 0xa2c16484fb13f5 0x214c10985ac88bf) (w 0x17ac4918811053a 0x117c476889f11ca 0x9cc076857f028a 0xdec14582ed05d2))) (q (q (w 0x3b6689887510e2 0x26241828b651969 0x58474141458ea2 0x24611880908427) (w 0x146a139c2ed1d5d 0x1884217428b892a 0xe5a076c0ed053b 0x204c076437b97ae)) (q (w 0x117e176821281db 0xd246dc821513bd 0x21d449c886c842b 0x1ae43308d1b10e2) (w 0x2382244c0ed0692 0x247c4dc88d50ab6 0x1b3c2b786610f5a 0x55c0958f2b149e))))) (q (q (q (q (w 0x346c00480811a56 0x1b46ed82c90282 0x90415c8623009a 0xbb43db81651396) (w 0xd242448d051a92 0x254a244c42f01da 0x328415c82bb1b5e 0xbb43db89cb0482)) (q (w 0x188c10a8d051a92 0x36e210ac61d0692 0x85424483871916 0x3b4217861d0692) (w 0x72458d8164842b 0x25242bf8bb50432 0x185c10a861d0502 0x8560768349085e))) (q (q (w 0x219a15cc95710dd 0x21d4436882b0126 0x31740b2409390e2 0x288c6dd80928913) (w 0xd6449540938cc2 0x85c68e8bce86b3 0x19841be86b88953 0xe0c41089151242)) (q (w 0x21b4438821318d2 0x10bc0768875186a 0x27ec4364213842a 0x21d461a887110ea) (w 0x10bc30e82130592 0xe7c3308bf88427 0x21d443688671272 0x21c4434894f0f3a)))) (q (q (q (w 0x84c30e86230afe 0x592109cd1b085e 0x10bc4d3837d9a2a 0x84e076821317b6) (w 0xdf64d38bdb06f9 0x359433386651539 0xb2449b89270b5e 0x11840b281df1a4a)) (q (w 0x13d6561892b082a 0x351227ec1411919 0xba40b183570952 0x85422f84fd09ea) (w 0xba6076842f0282 0x249c50486671005 0x77c69282c9126e 0x351412183588953))) (q (q (w 0x201420a84a902ca 0x23dc4918ac31256 0x117c17488f911ce 0x3b4217861d042a) (w 0x188c1c042e98282 0x2fea1acc42f0282 0x293c0aa894d092a 0xd64561892b0a4a)) (q (w 0x8540a082e90c46 0x10bc109861d0afe 0x13ec076842f06fa 0x262c09340ed90ea) (w 0x84e07d852d15ae 0x259a076c81301d9 0xe1c1c28db905da 0x3b210acbdb0692)))))))) (q (q (q (q (q (q (q (w 0x28ac1db40ed853a 0x23a4472429d8b46 0x2f2a14ec29d11da 0xba624c8c790506) (w 0x2192176c457146d 0x1740ac435982a2 0x63a1bec09f0136 0x54444b41a5834a)) (q (w 0x15fc5508d3c8703 0x2aba1dbc28115c2 0x2e8a217c2810e96 0x22cc47d88a3064e) (w 0x9fc06d87c68953 0x2d54669881a89eb 0x13f65618e191c22 0x147a2adc10918c1))) (q (q (w 0x15c56a8e330d8e 0x2b8418b831d0afe 0xc641a88dd28b5b 0x5f455a8c028b6b) (w 0xd341a8804d02ca 0xa040e88949063a 0x16b614085ac8be3 0x16d62da81cd1ba5)) (q (w 0xe5a2d6c0070b59 0x284a334c3a91322 0xc7418b81b5063e 0x1a2e66b83168cdf) (w 0x2c62386c73106ed 0x148c28f84790a4a 0x115c1178e6c8e63 0x2b9c0d2809a8e97)))) (q (q (q (w 0x206c0f48ae4834b 0x12c43bc8c6d0dfa 0x27ec49c82e305ba 0x118443689230fc6) (w 0x13ec6f38ac308ba 0x22b23f3c0ed10ca 0x151428e47ef9dc2 0x204e1a9868a8ff3)) (q (w 0x1f9c40bc0ed06b1 0x24dc19188028fcf 0x1d841728ba319a2 0x1f9c438485d9246) (w 0x14ac61647e790ea 0x248c4088b8b064e 0x23f61418c4491d3 0x124261c4c30279))) (q (q (w 0x25844f446898d12 0x1b3c0b08688920b 0x211c1a985b50632 0x3324292852d0846) (w 0xc7c709468990d6 0x21943448281062e 0x13ac56f468981da 0x1d0a497c8ab1096)) (q (w 0x207c3258487082e 0x2a1c6b783350b92 0x20844f58aeb1e5a 0x172646989231022) (w 0x13dc46688cf0aea 0x2b0c59c84eb09e2 0x13ac469494d90a2 0x263c428894d1586))))) (q (q (q (q (w 0xaac497800904fe 0x13d4004492f85fa 0x255e66188b892a7 0x193c1df86670e85) (w 0x120c26580a31862 0x23fc47680090aea 0x149c2948ed711ae 0x1e745618de70ef6)) (q (w 0x28e41089eb129e 0x14ac2ba85c91671 0x2a1c46688d3119e 0x28c27584f109ee) (w 0x28e07682ab12ae 0x28a2e4c4831cd5 0x254c17e892f1026 0x1f9c308868901da))) (q (q (w 0x22d456088b88147 0xde40f283748e87 0x1d8429488ff157a 0x2b0c3bd8937124e) (w 0x28a3a1c7431246 0x762051c7e70c2e 0xc740f686170c22 0x1f9c0518281062e)) (q (w 0x16a427e40a38d12 0x2b04665869905c6 0x1d8441089150cc6 0x28c43546899246) (w 0x7a42848aec8147 0x15d438a85d5173e 0x22e447682dd05c6 0x3b9447f87431dae)))) (q (q (q (w 0x1dec57587d3114e 0x218a284cac30a52 0x14a4293886510ba 0x1d0e43680ed1586) (w 0x1f9a051c0a309f6 0x28c43548138c22 0x13f43b98eb08147 0x14c4665822719a6)) (q (w 0x13ac4958ac31716 0x253c3ce89230ec2 0x2a741df858c89fb 0x89c05582031006) (w 0x332c29883750442 0x248c3b083271716 0x1b6438288210f8a 0x1056561892b082a))) (q (q (w 0x1dce49187611809 0x1054471885d85ca 0x22b41558ac30a4a 0x2b6c46c864301da) (w 0x22c220ac89d10be 0x32ec34548cd8c22 0x1f4c35d88b08d17 0x2bac308852513d6)) (q (w 0x22bc45a8ac31042 0x2b0c292885c8d77 0x125c00446bb8d76 0x22c4265840310d2) (w 0x11e461885750b0e 0x1a64292851d0a3e 0x248c40286631586 0x22e427d894f0f3a)))))) (q (q (q (q (q (w 0x21da24bc8af116a 0xb945d189270d6e 0x125c49187611586 0x398a24bc0ed0146) (w 0x227c4768c1f1996 0x125e27d84968b0f 0x28a35bc2a119c1 0x3b43f384970d76)) (q (w 0xedc004449789f6 0xe7c2c38a24876f 0x13f444c458790d2 0x161c4948d531152) (w 0x1d843ce84cb077e 0x248c4a78ac31256 0x217c43484eb0a0e 0x161e51288a889fb))) (q (q (w 0xedc27e86170fcd 0x147c23c849b092a 0x125c32180ed0a3a 0x149466443b78146) (w 0x16b21dbc3b709fb 0x2a64308898f1bae 0x8b425d45ad8502 0x288c367820f063e)) (q (w 0x59c0d2825f0ebe 0x147442f82c50586 0x1dcc16486d90e76 0x14402583ff0b0e) (w 0x133406884cb0a3e 0x12544a7879d10d2 0x147423c80ed0b5a 0x24ac30884510012)))) (q (q (q (w 0x126c24a886909d6 0x28c24b83b70a3a 0x1f9c30b84fd0fce 0x16fc01a83de8097) (w 0x41c4288cc8806b 0x240818f0a8147 0x232c4a688d2834b 0x69427589871156)) (q (w 0x12c07682ab12a6 0x28e02580a305fa 0x236446f868911c5 0x217c27d8509115a) (w 0x1f9c31380ed0146 0x22051c7e70c2e 0x14e442541a5821e 0x2bc442a43b79172))) (q (q (w 0x274457681bf1dca 0x11ac52d8ac3076e 0x125e079810907bf 0x125c004810507bd) (w 0x28c27d8eb901e6 0x204c02587e701da 0xf7e30b87c68147 0x1494076885d10c9)) (q (w 0x28e27d80a31586 0xd432082551b05 0xd621883970b7e 0xd422884fb1255) (w 0xf7c0b28b5b09b2 0x34f42f883510d8a 0x14c4a48ad3151e 0x127c0048055008e))))) (q (q (q (q (w 0x2afc56a8b410182 0x12c3f380ed0502 0x105201ac57f0146 0x13ec05180350e86) (w 0x197a01ac7e70c2e 0x12a12ac0bf0182 0x220d2c035034a 0x35a220ac4eb092e)) (q (w 0x3441ef875f152a 0x42428d8479099a 0x1e64292800900aa 0x39cc27588211586) (w 0x1f9c0258035082a 0x21a42bf80a301da 0x13f428d41a5834a 0x69424a800900aa))) (q (q (w 0x28c2bf803504aa 0x219a01ac8130096 0x108c025c86f024e 0x205c01a40a390d6) (w 0x6962ba8d70806b 0x121423d43df9152 0x10c653e8d68882b 0x138223dc91b1b51)) (q (w 0x128c53944978056 0xc7225dc0050f0a 0x126432f44fd83a2 0xd8c5e745098506) (w 0x1c087899a8b5b 0x17c61fc851a8b7f 0x1a261ca842117e1 0xfe61fc810f0a3d)))) (q (q (q (w 0x16fa2f8c5f11595 0x35443446bb87fe 0x204e2f78a9c8e87 0x24240bcd930e01) (w 0x5c44af409180ea 0xe542498aca90bb 0x50c0a688289197 0x233e75683069053)) (q (w 0x26404f81f500d5 0x2ae437f865a91a7 0x17ac3fa46ff8d5a 0x235e52e88868feb) (w 0x237e37186db11f5 0x23d4464812711c5 0x101620f840491ff 0x23fc286899f11b5))) (q (q (w 0x23fe01c89ad0f46 0x138248dc03916e5 0x23e2012c0250042 0x21ba494c6db0dba) (w 0x24be43588670fc2 0x53c561494d88f2 0x254e01c88351dfe 0x25e44abc039129d)) (q (w 0xd561aa8e5692c3 0x1d5a4c5c0391715 0x263e01c83e71bd2 0x174c09383011a69) (w 0x248c3eb87a51022 0x17ac36e8df3129e 0x2b0a180c3e70072 0x1d44c0499b8072))))))) (q (q (q (q (q (q (w 0x21bc0df898e9303 0xe441c9854a931f 0x17545ae850a933f 0x1d441f381bf1cca) (w 0x269601c87d11312 0x116403a88f10ad9 0xf9c3ab48f18072 0x269e01c8dea8eaf)) (q (w 0x1cde01c81710e6d 0x114c22a8ccd18e9 0x2ce43b589ad095e 0x1b6457585550ef6) (w 0x2ec479144af8072 0x25364a68b068aab 0x1b7c4cf85250c26 0x272e0a085549393))) (q (q (w 0x5924e4c6111391 0x2ec57949df86aa 0x5547284a09800a 0x10b4215842504a6) (w 0x28962de8b0c9427 0x2d3c3568a0912dd 0x25be25a84bf0cba 0x3b324e4c9c910ed)) (q (w 0x22c2504c8a9064e 0x21ba515c8b30602 0x1c1a51bc8710602 0x17ac77b47078072) (w 0x26e41cc843a94b7 0x34d423c881109b6 0x21c2383c4570e0e 0x28dc43343018602)))) (q (q (q (w 0x29d64e48a378a4a 0x2c0c39786910c71 0x238446d803908ae 0x29d445e8a8791ba) (w 0x29d64e489290a4a 0x219254ac9c910e1 0xbf42544aa1864e 0x2ad62ac8cb28953)) (q (w 0x219a0bac17513a5 0x115c4d34ab5956a 0x12a455a8bf31152 0x1b643b586c10d7e) (w 0x253c4bc8aeb135a 0x1ad45d244a98072 0x156443c84f10bee 0x22bc2d184571606))) (q (q (w 0xc9c19588a91166 0x25e43f188050952 0x24a401c894f1246 0x12a63d78ad68657) (w 0x149430c832b10e9 0xa1a195ca751392 0xe840ba42878932 0x347c2ac84f107c6)) (q (w 0x21c4436886710c2 0x11e4286850b01fa 0xcac29280ed160e 0x25e457587a3133e) (w 0x186441087c5129e 0xe44e4892914ea 0xcae1d083e282eb 0x5d6435817510e9))))) (q (q (q (q (w 0x190c4778a5b095d 0xe457589ad0d82 0xf8c0a888e887c7 0x282401c8a2b064e) (w 0x27242928aeb135a 0x186401c81750d1e 0x198455086be87c7 0x2bac4d6899f0e02)) (q (w 0x5d44e4852507c6 0x3bbc3ab43e38072 0x12be01c82fd11de 0x22ca2fbc08900b1) (w 0xf8c3abc6dd0dc2 0x10b400c43e39392 0x164c32c48e9884a 0x30fc4384a098d52))) (q (q (w 0x272430c8a369457 0x196c1798286946f 0x296e5a786ad0cb2 0x10e42c6862b0415) (w 0x5c439b873b0f8a 0x1b64410881f1592 0x21b4438806f10c2 0x187442f88670072)) (q (w 0x194449785e7036a 0x1c043308b0708f2 0xbd439a8c2a94eb 0x10ac20f8a748e6b) (w 0x28dc4cf896f072e 0xf8c4e482fd0a4a 0x1b7454a417582ea 0x282426d417582ea)))) (q (q (q (w 0x21dc0ba886a87c7 0x237e46f890082eb 0x2b0a4b7c0391671 0x149455589c986b2) (w 0x28de01c817509ca 0xc06581830111dd 0x14945098f231585 0x149443383010072)) (q (w 0x12e42a5854f09ca 0x28dc0ba886b0dbe 0x28de58188708603 0x149427288670c22) (w 0x1e820bac30102ea 0x28dc433430187ce 0x5d60ba887694eb 0x22ca0fcc1f90d99))) (q (q (w 0x21324e1c9c31c02 0x197a524c8bd1492 0x2a5626e85cb0176 0x2b0c550c4fb10e9) (w 0x2bac3d1804a956b 0x31aa55ec0391bd2 0x115c4384ac98722 0x2bce59c8adf90ce)) (q (w 0x149401c89bf1569 0x21e42fc8636956b 0x115c58185a309e2 0x216c42b88530ab2) (w 0x1f8c3d28cb51492 0xe4491894f0f5a 0x2c3611783728bf3 0x2255ac3591569)))))) (q (q (q (q (q (w 0x305431088e90bee 0x25c4216815905ee 0x1fc4151836303e6 0xf8c24c84b50a9a) (w 0x1aa439184051572 0x5d455a81150cee 0x263c433411585fa 0xc7c30b885f10d6)) (q (w 0x15fc38084910fe2 0x2b2433b8525022a 0x1eaa08ac175156a 0x15fc691865b0932) (w 0x4545cd85b71276 0x19dc354872305fa 0x1c0208ac175156a 0x186433b8ac90c22))) (q (q (w 0x1ba437688b285ef 0x21c45928d0086c7 0xd64164886710ca 0x45417b8b9b0b76) (w 0x19dc35487230a4a 0x137a08ac175156a 0xe457942f79412 0x17de55e886a87c7)) (q (w 0xc223d5c9c501d9 0x1e9c382886f037e 0xc2601c8de90a1a 0x196412f847910d6) (w 0x217c309857f0cb6 0x17da3d3c5250c2e 0x17de3d389dd0a4a 0x15fc54882870cb1)))) (q (q (q (w 0xdec2bf42878c42 0xe4c1c8865906f7 0x23a64e2892e8f4f 0x2e6c3d384790a4a) (w 0x19022fbc5f702ea 0x2a523d3c147167e 0x166626d8b070b32 0x1664474c47911d1)) (q (w 0x166656482fd0a4a 0xe42cc87ab0229 0x23a41bd8a948b33 0x152433e82fd0a4a) (w 0xdee2fb81750b32 0xdea124c2490c81 0xdee01c81150f56 0x102c43589dd0bf1))) (q (q (w 0x2c1c23c84b50a9a 0x14943088ac90c32 0x5d41bd85c70d62 0x21c458b886c8b33) (w 0xe441087c510ea 0x136c54a83990ae6 0x186430889dd05fa 0xcac2c645f786f6)) (q (w 0x2c0c2d1817109e2 0x21c4436886101fa 0x1f14285850d10ea 0x219c4a788210f4a) (w 0x11e4435803913ba 0xe5c1de86190bee 0x16642a485470c22 0xdec30e885f0a4a))))) (q (q (q (q (w 0x18444ee432b82ea 0x4541bd832b01da 0x2d64791432b8072 0x12d426d437b8282) (w 0x10ac2db8593072e 0x31a462e8b690afe 0x2ae452d82f302ca 0xcac33b87230d52)) (q (w 0x4560ba82fd022a 0x1412195ced31151 0x164e08a84b91592 0x27222cccbb91151) (w 0xe44df84e50a4a 0x52c42b45f7822a 0x2b0c1958b031166 0x8bc5cb45f98072))) (q (q (w 0x1eae458885511de 0x3bdc5818b011151 0x263e01c84e51586 0x9224e4ccbf06f1) (w 0x272c56142498c0a 0xe41ae84e50a4a 0x5d42c98115138a 0x13942928a750bee)) (q (w 0xc2442f4593822a 0x196412f84790c2e 0x1494309857f136e 0xc262c981750cee) (w 0x1eb438289a5119d 0x3bda2fbc1bf0f72 0x15ac2b3832b08ae 0x1eaa467c03906c6)))) (q (q (q (w 0x2d9428647ab8bee 0x1ee43828de90892 0x112601c87ad1312 0x32d428580ad1491) (w 0x18842bf865908f2 0x1eb44c487ab10be 0xc7c2728309119e 0x164c33b84b90fe2)) (q (w 0xe42928175022a 0x3c942fb856a815b 0x512184c0391182 0x1eb42fb885501f6) (w 0x115c79341458072 0xe4184856b0ace 0x215c07d84ae8613 0x51418486e91186))) (q (q (w 0x15fc6428186828b 0x3ba4143862105de 0x51442f86771032 0xbf429280ad1032) (w 0x12e43f8831f09ca 0x4542c981750cee 0x14040ba8b9b10d6 0x233a056c1150b26)) (q (w 0x19dc27286110892 0x2b7c2b44145863e 0x51440c87330892 0xe418f867709ca) (w 0x19dc25c87f110d6 0x164c2928175015a 0x164c2808b9b022a 0x22e2056c175022a))))))))) (q (q (q (q (q (q (q (q (w 0x4564de89010dce 0x51656a82811621 0x1f843e986611665 0x5d61f38aeb0e5e) (w 0x10ba0c3c0ad10c5 0x5d2143caaf092e 0x24a446f41758072 0x21c40ba88668613)) (q (w 0x2602224c87710de 0x22cc41983e708b6 0x116e01c882d1162 0x20ba24bc9851bf1) (w 0x23c2257c83b02e2 0x9f443f456987ce 0x17de7048c4a8b27 0x22ccceff0b31))) (q (q (w 0x142c093803d00e6 0x1eb44dc8989087a 0xe41f384590ada 0xc5a000c86f1056) (w 0x3892039c3190b26 0x21d449780a309e2 0x22c42b488328147 0x2574500450b9152)) (q (w 0x2bac3d180a28ad3 0x25bc22984551586 0x11e459540a38072 0x62406e8aae8b27) (w 0x31540298e228f57 0x13944a6482f9292 0x149455580391586 0x21fe1ac8613133e)))) (q (q (q (w 0x592467cb5b1651 0x246fcd7b04fa 0x253643389299e46 0x25344c0c6df10ed) (w 0x152c509811b0a4a 0x2b4309857f1566 0x38d24a6c87f0a9e 0x1b7c5098839029e)) (q (w 0x184c2bf8ab30a96 0x21fc4a688bd11c6 0x20e601c854f0a4a 0x190c2cc83590145) (w 0x28e29284c5022a 0x299208ac45711dd 0x25e43f18ad706de 0x1f6622b87d90fa2))) (q (q (w 0x1bc2000cd330001 0xc0411784570fb2 0x229c44b88a310be 0x26ea378c8991142) (w 0x230c444815117b2 0x23ba3ecc0391152 0x22c4447887f9376 0x1eb43b587d11ae2)) (q (w 0x6d40a0856b0f72 0x240838319026a 0xe427285731556 0x25340818ce6929b) (w 0x10fc1f381148207 0x1f6208ac0390882 0x1494417885f0206 0x10b42728c571556))))) (q (q (q (q (w 0x26400041039826 0x10fe08d85250256 0xc04438494d9556 0x1eb43e8887710de) (w 0x253409a81410ad6 0x138c00d885f0fb2 0x141d987ab172a 0x304c483842d0206)) (q (w 0x2aac62b8b5109ca 0x28c31085730de2 0x149405688390a9e 0x261c18b41038072) (w 0x219c21f8316929b 0x2aac5f280250036 0x1eb41ac856a930b 0x2aac079850d1312))) (q (q (w 0x261427283170072 0x152c212842d129a 0x40c23c84b50cae 0x153c31085730de2) (w 0x40e29280ad1072 0x19be511866f0a15 0xa0461c81830581 0xd64416866e8307)) (q (w 0x6bc500831d13de 0x2ae435786531bfe 0x1bc442f85b91556 0x19be29280ad0ae6) (w 0x19846b8897511e9 0x1f4418e865d036a 0x253601c856b0f5a 0x138c03683990229)))) (q (q (q (w 0x257418580df00b2 0x26e418f894d050a 0x45601c856b0f5a 0xf9c4588df911dd) (w 0x1dac08a847919c6 0x15cc1ac856b0f72 0x23ea08ac039063e 0x1f624a6c8b91bf2)) (q (w 0x101433784e5022a 0x4c4099812f1556 0xd2c0b2818310be 0x15cc3788103069e) (w 0x149405688390a9e 0x208ac6210146 0x2bfc5ca89070356 0xc4338a010cae))) (q (q (w 0x4cc1a78131022a 0x15cc3788103025e 0x20e408d80ad0a4a 0x6310854f1556) (w 0x217c2f583810b61 0x228445388971146 0x125c69a41039132 0x4ce3d5882e822b)) (q (w 0x312c202c6550dfd 0x261c6738317092f 0x19be117855c8caf 0x195e29286570205) (w 0x6c21f8405062d 0x195c57f8be5004a 0x219c21684251556 0x40c09985250206)))))) (q (q (q (q (q (w 0x264c28541338a4a 0x2112202c0390ada 0x6ac41f883d0e0e 0x10fe0da804f1d3a) (w 0x125e00384970639 0x6ac22d8d33087d 0x15a424b81b5009e 0xd3c18f885f1556)) (q (w 0x6ac61d81648357 0x167a0d5c34f19d6 0xecc0b2805b0b72 0xd3c09881ab0006) (w 0x10944338133025e 0x14940818ceb085a 0x4c6510816480b7 0x217c099ca370fb1))) (q (q (w 0x2aac41784e50357 0xecc3d581aa8767 0x6ae2728aab0a4a 0x21c46fc8d351161) (w 0x1ebc3b589ad129a 0x217c1ac856b0f72 0xece01c84e51556 0x10fe14088cf157d)) (q (w 0x16c0d5831f0765 0x4559854b0206 0x2b429280a30c42 0x643588390a9e) (w 0x228445381751145 0x2a4a02dc3091132 0xd1c1c2898713fa 0x55449489528147)))) (q (q (q (w 0xc2408d882f0146 0x2b441c805b068e 0x28e2a780010a4a 0xe140d489e711bd) (w 0x279c7454103870e 0x40c095831903b2 0xd1c05180030f56 0x2b4292862100b6)) (q (w 0x16e00088390a9e 0x16c45e8a8711c5 0x16e41c85250612 0x46c29281551251) (w 0x3bb469889288147 0x28c1c3838505e6 0x46c29288671dda 0x21ac43180a3868e))) (q (q (w 0x153c056800100b6 0x149449740019072 0x2acc59a84790612 0x641c80010afe) (w 0x2264450852502e9 0x16e45388a30dba 0x22e2081c5f70cbd 0x220bac75708ce)) (q (w 0x195438041ab83a2 0x5d42244309960e 0xe1a0bac5251072 0x28c0ba43b38256) (w 0x20e42a780ad00b6 0x1874000c86b0002 0x28e1698a9680b7 0x5d625a84b9160d))))) (q (q (q (q (w 0x4064c181010561 0x2c02224c0391042 0xe465f84490e2e 0x221c46b8a4c8893) (w 0x20844c18449115e 0x184400044498072 0xd2c2f18d3c88b7 0x9d2233c317063a)) (q (w 0x143c00580af07d2 0xc5c07989870a1a 0x97c321831f066a 0x8bc77b42758072) (w 0x32fc13a837306ea 0x1e8c3b0887710ca 0x2bac49185990892 0x149442f80391546))) (q (q (w 0x16c0c3854f015a 0x9d622d80010c32 0x2eb21f4c1411219 0x2a4c1c280f3054a) (w 0xd1c2928e8f062e 0xfa454944498072 0x1e8c4bc844904fa 0xd1c2928aeb129e)) (q (w 0x153c22d82750072 0x252213acaa3030e 0x51423385e3025e 0x18644cf854f02ea) (w 0x381a0a2c2810002 0x9d21f4c4b5097e 0x16e0c3805b028a 0x1844451838115ad)))) (q (q (q (w 0x248c3d688990a4a 0xe45558001015a 0x19844898876828b 0x2c1c380830908f2) (w 0x224213ac0391556 0x4ca1c0c8e702e2 0x2aac292827509ca 0x1944380413390be)) (q (w 0x18440994275960e 0x18640a2861d00b6 0x4d2099c001133e 0x143435f80f3063e) (w 0x11e424c86610cf6 0x26b40a08b070e02 0x2bac59c84e50f46 0x184445184571606))) (q (q (w 0x149444c88a70dbe 0x152c216854f015a 0x16c4cf861902ea 0x5920a2c0390002) (w 0xc5c0e7812b0e6a 0x1c04184867b062a 0x29d2184c3470c22 0x514308830909ca)) (q (w 0x16c2a785250266 0x4ce0008619133e 0x12fc62b8ab91bb1 0x20dc2f34145896a) (w 0xa1c13a8c7901ba 0x25240978a9884eb 0x153c13a843f0bc6 0x187420f842b133e))))))) (q (q (q (q (q (q (w 0x4cc1f4854b0c22 0x61c000805b0c32 0xe4410400190d6 0x1d3c0688bea80b7) (w 0x11e436c8a690cbe 0x4be01c85250fc2 0xf8a099c03904ad 0x184c13ac9bf0faa)) (q (w 0x310c05142878a4a 0xcac12b8821043e 0x231c44488bf1bba 0xc2601c89bf1152) (w 0x1f8456184791611 0x13c450143e38072 0x15ac03c8077014e 0x83c4af82b50b52))) (q (q (w 0x24744cc80a312f2 0xde43b087650ed2 0x10fe01c82d302e2 0x1f5443583e310dd) (w 0x26fc30b885f0612 0x10ac21285251592 0xa1c2bf84910a9a 0x13c454e42878002)) (q (w 0x149414382748613 0x252c051876484eb 0x22fc2d188891bba 0x28e4638ecf1186) (w 0x15ac2ac83330611 0xe43b287b106ea 0x7c0128aba850f 0x17e200fc4e10772)))) (q (q (q (w 0x34400f802589ca 0x8841438983056a 0x10fc10f882d044e 0x215c47382d302e2) (w 0x28c205852511f2 0xb4c592401f937e 0x7c52e8b24850f 0x26fc0518ac90a4a)) (q (w 0x22442d1866e803f 0x7c4498309911a 0x153442f86110146 0x186429281750c3a) (w 0x1e6c56489bf04ea 0x263c5d4401f90ca 0x2c9446e88ef0fc2 0x301c47c427585a6))) (q (q (w 0x14942cc861304ea 0x7c5cd83ad137e 0xe4310885f0002 0x184c3a5889084eb) (w 0x217c13a88891126 0x9d601c89bf0c42 0x1d843a78ec306e9 0x248c36c82270442)) (q (w 0x231c7678ddd04ae 0x4bc43542578072 0x26fc2a482d310de 0x1902097c57f0002) (w 0x196469186c304a2 0x11e422884e51086 0x1f8459c8ac311e2 0x4bc47088f307ce))))) (q (q (q (q (w 0x149430b885f04ae 0x26fc08d86b1015a 0x9d42bf8df7003e 0x7e01c81870002) (w 0xe44df85251e41 0x1c5c561401f803e 0xe44df8525003e 0x14941438870803f)) (q (w 0x186405188750612 0x7c308861d10be 0x21941ac89bf0a4a 0x7440898008803f) (w 0x126432a8ca1062e 0x5d43f88b370692 0x61c00f83490c42 0x1ae469c40a38002))) (q (q (w 0x3c82056c349179e 0x1e9a097c03913ba 0x1534212842b159e 0x15fc0ba86251bee) (w 0x4ba12bc0010692 0x2b433f8a930282 0x28c12b86130692 0x40c3801f0a4a)) (q (w 0xd2440a8ca08147 0x28e56480a284af 0x175c65086531bc5 0xe456242758bc6) (w 0x126432a8256850f 0x2b243f88b370613 0x28c30c82750922 0x400f81870692)))) (q (q (q (w 0xf64533859e8147 0x19541e685f701be 0x4ac67383170ca6 0xd24056867f1526) (w 0xf365cd8613075a 0x40e2bf88e90205 0x40c27289c51335 0x15fc6fb8a930282)) (q (w 0x61c05183cd0692 0x40e2928001003e 0x5544b680930cb1 0x37dc54981410256) (w 0x184413a885f13ba 0x28c08186190c3a 0x40c3801f0692 0x24e065886e803f))) (q (q (w 0x30ba051c0390ad9 0xd8c49740cb8352 0x18842bf865908f2 0x7c33b85250c2e) (w 0x12e40a241038002 0x9d61b187d8828b 0x293c55684051159 0xe4416836307ae)) (q (w 0x16f462c8c3c86c7 0x2841b143cd82ca 0x30f42728dff035e 0x217c33b85b91572) (w 0xf34713862502b2 0xd341a88425085a 0x1fc42a6831f0d92 0x19dc0c38525028a)))))) (q (q (q (q (q (w 0x40e0818001003e 0xf5c556855d1165 0xe42728275105a 0x219200cc5a10032) (w 0x6bc050882d155a 0x18440658019187a 0x2ae427287d502b2 0xd44212842d02ca)) (q (w 0x1fc42a6831f069a 0x187442f8ac902ea 0x186433b81870a4a 0xe4000801f0206) (w 0xbdc08980de8033 0x2b243f88701096a 0xbcc1208be119de 0x10ac60987231572))) (q (q (w 0x6440c83491bc6 0x400f8677030e 0x16dc2bf86fe8033 0x37e33b8c130d52) (w 0x18042ee8a2702c9 0x39bc55b80df0a26 0xd4c5cd86770a92 0x1ae41d98be081bf)) (q (w 0x37c17984890482 0x39bc55b86a90b76 0xd4c1f88b9b1826 0x19dc00c85490a8e) (w 0x660008187003e 0x7e0ec8a771b51 0x31544a480530012 0x2d842848ad5151e)))) (q (q (q (w 0x14c4a440df8c2e 0x101456d410398aa 0x284527882d06c6 0x6bc3ea89bf02b2) (w 0x357c0b28c030352 0xc7c363834d06a2 0x1eac004885f0206 0xa0400085250c42)) (q (w 0xfa42a6842d084a 0x28600c818701be 0x2c5454781030011 0x2842bf862515aa) (w 0x640c380df0502 0x7a050c01905d2 0x20bc4a48103162a 0x61c14080a106a6))) (q (q (w 0x1f9a00fc0190002 0x2fda050c0391386 0x186405040df86a2 0x7e00c801f0c22) (w 0x15fc2ce850509bd 0xc2406d85091866 0xa043f88ac904ae 0x259a050c34907d2)) (q (w 0x284747821512fa 0x61c1408001003e 0x186440740a18032 0xa0465081d30c22) (w 0x400f81870142 0x60c0b2401f8032 0x24081834d06a2 0x19dc70384990f56))))) (q (q (q (q (w 0x1c8c5ad82c28143 0x2842bf80df1872 0x19dc50c82811c0e 0x400c801f030e) (w 0x6601c84ca8003 0x15aa00fc0390add 0xe428740a18072 0x51601c856681bf)) (q (w 0x13420bac039099d 0xe426641838072 0x85601c8510830f 0x10f212bc03912b5) (w 0xe422042758072 0xbde01c8aac85d3 0x2b02184c0390aa1 0xe440343638072))) (q (q (w 0xf3601c8afa8767 0x2c121f1c03915f9 0xe449343e98072 0x101601c86d887e3) (w 0x208a21ec03915d5 0xe45e3443f8072 0x112601c8b988883 0x2be222dc0391775)) (q (w 0xe45de44678072 0x125e01c8bb68913 0x3022265c0390f69 0xe462f44cd8072) (w 0x134601c892a899f 0x32f209bc039026d 0xe431c45058072 0x142e01c89348a13)))) (q (q (q (w 0x247a286c0391861 0xe456e450f8072 0x152e01c8d0c8a23 0x24e22a8c03919fd) (w 0xe440f45598072 0x15a601c87588acf 0x383a2b5c0390ea5 0xe46f3456d8072)) (q (w 0x166601c8dde8adf 0x1fa208bc039022d 0xe4726459d8072 0x178e01c881a8b53) (w 0x392a2fcc03915dd 0xe473e46018072 0x194601c880a8c73 0x1e2a32bc0391345))) (q (q (w 0xe4576467b8072 0x1b6601c8ed48d93 0x39e2378c0391d8d 0xe472347078072) (w 0x1cd601c87808e2f 0x27ea037c03900dd 0xe4773474b8072 0x1cbe01c872e8ea7)) (q (w 0xe323abc0391a3d 0xe46a3438d8072 0x1d9601c89368eb3 0x3b23c0c03915e1) (w 0xe401a40ed8072 0x1e2e01c8904806b 0x3c0a3cdc0390fcd 0xe464447a78072)))))))) (q (q (q (q (q (q (w 0x1ec601c8e7a8f57 0x1dca398c0390e61 0xc4c09840398072 0xc4e3ce81748263) (w 0x3a623a1c74310c1 0xcc473247738546 0x22e4458884b112e 0x5941a18a568f6b)) (q (w 0xb0c600802701c2 0xbbc6bb8b231b0a 0xd241798c288fb3 0x2dc468247e79a0a) (w 0x201e0b38e4e8fd3 0x1f9e3f381c90fd1 0x1de23f4c1c903fd 0x1ab2279c4f309f2))) (q (q (w 0x562405c2eb1a3a 0x18d2407c09b00ca 0x1eb43f180a30836 0x37465c481588ba) (w 0xd3c03287e89037 0x43c223821c80cb 0x149469a444783a2 0x207e49d85c28fd3)) (q (w 0x382410c10b1b41 0x82a411c003000e 0x203c04f482f832a 0x203e0ce8ac6813f) (w 0xdca0bdc82f02f5 0x1be40ae82cb0642 0x5a40b781b7037a 0x1dac39d820f041a)))) (q (q (q (w 0x13ac4b08144905f 0x26b421e41458dca 0x4f425e8782906f 0x1c18c83170092) (w 0xf6c01b4783820e 0x20e60df846687b7 0x28201cc6e70071 0x8bc17b46e789f6)) (q (w 0x2dbc53c42f78a5a 0x211613f8da4907f 0x233e13f8311080d 0x237e08680bd1039) (w 0x335a3f4c31f0fd1 0x238e16282c3030a 0x23a6227861b13e1 0x23c66428c4d0e45))) (q (q (w 0x30a2143c483050d 0x31443a49059962 0x244e5138c28921b 0x235a48fc3510631) (w 0x348c35448d7997e 0x1272493cb271247 0x190224ec681094a 0x181461b44a59936)) (q (w 0x24ae4aa886e9253 0x148a49ac1630189 0x33e41ba493787fe 0x5360a6878a9273) (w 0x50c23e831f1271 0x16ec1648b7d109a 0x59430286a90d5a 0x20d249dca251e0e))))) (q (q (q (q (w 0x5ac328494d829a 0x17542088b9f044e 0x10f43e981bf0e2a 0x254e30b887c929f) (w 0x192c132894f929e 0x27ac30888c10aea 0x77c31386b100b6 0x97c3518b1284cb)) (q (w 0x92c1ce864b094a 0x53402d883513d6 0x1b4430888c10aea 0xd4430b887d0c0a) (w 0x19dc46282651132 0x22fc49d86610d02 0x5365128f0702ca 0x1b4429284f31771))) (q (q (w 0xb6c17086fd0c0a 0x2894783816503be 0x16ec34083970816 0x24ec0a682c90d5e) (w 0x18544bf86131152 0xd444a7889884cb 0x1844460857504ca 0x189c358814d05b6)) (q (w 0x19dc46281df117e 0x5944bf88a91276 0x184c30a8a251e0e 0x192c4f5805a829b) (w 0x132426f88ba84cb 0x16241e6839901a2 0x1aa435685a10592 0x198423c805b0f8a)))) (q (q (q (w 0x22fc135864b0c9e 0x534444805b13d6 0x12964bf86150c26 0x137e2f486c51209) (w 0x16f420e8a9f0bc5 0x59428d8acb0656 0x1b4418f835106a6 0x171c21e87d309be)) (q (w 0x11e434184a51132 0x5344bf86610a1a 0x107630a88c51152 0x21f41cc8ddd0a15) (w 0x231445f86171756 0x107445e84831176 0x25fc330850d0d02 0x18540a688c50c26))) (q (q (w 0x440208e88883b 0x1cdc2ea820b0a16 0x30a443e81b51bba 0x98c20e86c70c2e) (w 0x1984341864b04da 0x1f4c02d89eb117e 0x25fc21f8995087a 0x184c0a688a91112)) (q (w 0x185446284a51132 0x162c6ee8952883b 0x22fc20e86a90b42 0x184c0a6805b0f8a) (w 0x1bfa20ec97f0c2a 0x10720a6c14d0cee 0x15fc0a688c50aea 0x184c30a88bf0b8e)))))) (q (q (q (q (q (w 0x53430888c0829b 0x33ec432414d8c2a 0x18dc67b87e2883b 0x137e76788a8894b) (w 0x10fc67d89e112b1 0x17e629785f88dff 0x1af241ac79d0305 0x25fc4ab46bd906e)) (q (w 0x24161178cfa90fb 0x38f23fdc7fb0879 0x1e3421f493b868e 0x1d163a2843e929f) (w 0x21ba4a9c52b0141 0x218c438886b0426 0x3b72109c84710ce 0xbcc1c1495585e6))) (q (q (w 0x256e3eb843e92b3 0x1af62f586dd0d79 0x2b5a4b0c2d119f5 0x30c14449678a56) (w 0x25d623280a292db 0x244a4bec6eb1209 0x26160f581f716d2 0x1bda4c4c0a70ded)) (q (w 0x115c00f46f78522 0x37e29680de931f 0x11944ba86a70c69 0x264e6c681648d4f) (w 0x1ff45e781df0e35 0x1ac43258e410cc2 0x9be0b1826e933f 0x268e1a68ad30d99)))) (q (q (q (w 0xfc24d2c2ad1c9d 0x32b475949bd85b2 0x17f440649bf9c5a 0x17f67348a2713fa) (w 0x2064406c9e715e9 0x1d161f387449387 0xc5c32f82551b61 0x27be1ce86409397)) (q (w 0x12d428a80c1093d 0x12d6295896e893f 0x18445b08eeb1af5 0x1b024f8c27d02c6) (w 0x10341f74837906e 0x139c274877893f7 0x1e4e4a787929413 0xe1c1c281a913fd))) (q (q (w 0x28864c6843c9427 0x13b400f89ab191d 0x1b7c29c896e9357 0x37e07d80de946f) (w 0x29261cf831312ad 0x159a41bc327106d 0x44428e45678cc6 0x87c67d41118a36)) (q (w 0x290e5218c868a37 0x1f142728a810b11 0xe7c2ba805b1492 0x296e4bf843c949b) (w 0x225a4adc95b0ba9 0x1072533c8a505a6 0xcec43b441d92fe 0x2a06135846694eb))))) (q (q (q (q (w 0x29ba543c22f0415 0x36ec1064a8f8bb6 0x32bc1c44a958e76 0x170a54bc2ef18e6) (w 0x129c2464a9f87b2 0x1c4a0c1c1750306 0x209c40e448d8ece 0xa223b3c007021a)) (q (w 0xc5c5e181d9145a 0x12346fc48278632 0x2a8e1a98ed0891b 0xeca555c0bf1d49) (w 0x285429143b388ae 0x346404d4a158a3e 0x297c4334aad87ba 0x846288d331456))) (q (q (w 0x31440ab4ab589ca 0x168455a8d15068e 0x842de88710c3a 0x69e6e681a7058a) (w 0x6b455acdc90705 0x38255bcd110576 0x2f846c48c1b168e 0x368c0438089009a)) (q (w 0x1e546c3892d03d6 0xa045a78ab702ca 0xaec010827704fe 0x21c0268a9a8113) (w 0x1e546c381eb1b46 0xaec010827702ca 0x21c0268be08f2b 0x21e6858da3121e)))) (q (q (w 0xaec0438b4b1569 0x21e14080210f2a 0x341443b8623034d 0x1e54043823f1b1a) (w 0x9dc13f82810112 0x69c43b40878576 0x9fc02686230d16 0xa0413b82bb0042)) (q (w 0x219c1f380668113 0x348c515886b10de 0x16842e08d8918c2 0x37343568877031a) (w 0x8415d82770d16 0x185c043804d00a2 0x57c140861d010a 0xcf))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094496220117393614),(9,10847144907794660253719),(12,1540279456911474758),(15,1585337443484827680),(18,72543555991652827252392028),(19,6899911046515666509959),(24,9187577560622870315190),(26,9150620989088540393593),(28,76472675203001665288863776),(37,12766200854575686836250),(45,3440768),(48,1094495120403939478),(50,71333523232276441975726225),(51,2810232854471998112878719783960914518921568395),(55,106115154051119),(56,1950085030084952078),(57,8965964399368870363290),(67,75262753556496865658331279),(68,343046002479420705559691919475865803677835),(69,14362787991),(72,37783101309046414865981457),(73,128657490829387),(78,76171182140358783877128334),(79,62871226962413673457500296),(80,1585337443753328672),(81,1585337443753263136),(85,6368958884011645846577117779017768),(86,626472622282310626644432740534),(88,13577871061738244931632),(92,119310837670039),(98,139104932995244),(99,181972664418344),(101,76473745663680668939722921),(111,1558295503815794717),(113,1657386792527913033),(114,188022327492663),(117,139104395862189),(118,136352395354240),(123,13651113095330943262770),(127,1824007880823758854),(128,15533194368767754649647),(129,1094478076094898315),(136,8117553796211801292946),(137,119857237680263),(138,2596457948433337581045924848066592),(139,4722848401019082522671),(140,119859250946183),(146,111834567592453638510764082),(147,12765628834750780792858),(151,1117024662808395808),(152,6899906535768945041547),(153,544971292731113504),(154,56826155070416369027793036),(155,562985691509047338),(157,1085473625686122641),(159,164378196393990),(162,66526628208720),(163,74962293209714411527602344),(164,1139547610761617589),(166,9335174030109896605774),(169,9664208929),(173,911232676960712175905661231149),(174,222104838832168),(182,13208413748962376736809),(185,33798608172834084745915700856586253414964740284426),(186,1540279456911376406),(187,16322417233370934451429382),(188,9335174031208804188328),(189,6125540257300004097690147737665578),(191,788223404620783751),(193,846853145309220564801958363154),(195,1540279456911474710),(197,616564265785070719723181252782),(210,109412029908202684592807978),(213,842269349062525062),(225,13355924648406880313355),(237,579413066993516285054074077322),(252,1139544861982433421),(265,72544183235002227500482592),(266,1558295504352788506),(282,96718788228417418722279441),(288,130304208887976),(292,9335137996364538454189),(295,8855504605810728960144),(296,132503232192657),(298,133605830647955),(299,124523824041323385426673696),(300,5111783787408652625982233968566452),(301,1080969475564880016),(302,5050894460773731803735194545209366),(306,576524531696156722),(311,9335174029561348718773),(313,8929264569304701395113),(314,1504246261309063182),(316,828762948898177171),(323,4722884447410435317786),(325,1094495670428688586),(334,61149599567608199878102809868120236080),(348,11142887365099632590862),(350,1139540462862344349),(367,13577348635934461386769),(371,599232499111769452597506064552),(372,1504245711217672206),(374,12322934004626561294350),(379,279801955187811898878090018845),(384,109412398870107956041179215),(388,1585329197147226129),(393,1932092624492609558),(405,927847086824210465),(406,14314948153214964662301),(415,37478951172067865624117276),(426,1121502422235349149),(428,1572897),(431,1139544860908757149),(433,563016481593032760),(445,106115489980449),(446,62871226962398280093360264),(448,8855473083357954695207),(454,12987084357369210339357),(455,220457719136328),(462,132505379938449),(469,7674777890850203615367),(471,1040450275608486038),(473,4464621029225755246624),(475,1135012669683376192),(485,1094495120404390089),(486,576491542320398358),(487,1094502817254269129),(491,10470162465),(493,119308287025286),(494,15637487750),(495,7342742365850772844723108072390698),(497,576527278595825714),(500,4169450606598894059600),(504,576527280542253112),(507,11437765008663691845682),(508,990912328303599755),(510,1103514961828012178),(514,3539072),(515,599233709255209296722970951818),(522,34759827421229969580310534),(524,990912328639144093),(526,105556874756128),(529,16913219677),(535,73450729886136376067539078),(536,76473561092630749182853276),(541,12322906976431257542726),(542,3408000),(543,3473536),(544,827043686533867342118183862342),(545,7933036814230610911367),(547,542274261241364605049249054859),(548,827042477460455760500823244872),(549,13651113095330338922551),(557,123624987840968476690931730),(559,8929093428670369226921),(561,76473745663672971284644009),(563,576493191252230170),(565,1974318),(570,13577366650333306880080),(571,17531121683048928624328710),(573,76171477315281164759916679),(574,1139544862318100653),(580,846853145309220565352855535686),(581,34457559077345613054541842),(582,316946806196314003678341488672),(584,1139544311555875029),(587,1504253408134668358),(590,42041886293353041494925658299154677960),(591,121510397894811),(594,576522881690370096),(596,1873559573567758368),(599,8486322008206566809616),(602,576529477887721504),(605,8929206034605582499975),(609,74054823978158554413744268),(613,4612172451171568713757),(614,6774587278111916776881606179225670),(615,4169450597799847788561),(616,70374650413088),(623,9150512907648506642489),(633,27381145676),(634,69521167570066619963170950),(638,842270998598467723),(642,562998336295403549),(644,563012083009781840),(645,4722884455657577693222),(646,576524531696156754),(647,4464634531778367258656),(648,544997684231471121),(649,9335174031210683580598),(653,797207507151290400),(656,990912328102002771),(665,224306613780509),(669,37480131907821365445066780),(671,121510733349021),(677,4362526768),(679,138553297944732),(680,4722659249284238802973),(682,1085473625686147105),(683,1892398),(684,544999334170386520),(685,986399382491603083),(686,4169432585602442068000),(687,316947410622438421332469669935),(688,986403230916870298),(691,4722929499351238410332),(692,563016481593065532),(693,576493741612089370),(694,4612194984014454849553),(695,66526359715872),(696,309519165923766793322409361440),(699,61479310120983581885907971940762877992),(702,9335174031210683621558),(707,8486466157489234174016),(713,972895727079022663),(714,7505115550093248009750285254524978),(715,1892430),(716,66526628151328),(718,563012083009585200),(724,4612194960923368480800),(725,93696068076206599713513494),(726,5132053817007227000730447018033308),(728,34156139315207796238442528),(730,9334894775043940892811),(735,8929210537655118815371),(740,111829881547431942942285874),(741,8966135548799832473746),(751,130305953980587),(753,576496490458251296),(760,8634067138824709456011),(762,1657393389933232205),(763,972895731106365619),(764,8458366497383761163933457907425306),(766,76473450263543670596026540),(768,576510785451458589),(773,9150512881256066572303),(796,4722884455657577725994),(798,9187460452737296728210),(799,106114483200033),(808,576487143736950822),(811,4722830383871055749134),(820,76472638732920062094139546),(823,34155991741255206562029600),(824,15053083660431359901748),(829,255041945181199821217651351566),(835,9335169527061702738093),(836,8929291605748087439565),(837,6936818045462168944774),(851,61151627840742612990421985607289143313),(859,139102986346675),(860,9335151511563211866289),(861,8929210537655454359691),(862,563013732679901244),(868,576493741612023834),(873,76473708738656327737770163),(875,114852675792886373519163437),(876,35738087718941),(883,1585337445699518496),(887,213856219643910),(888,4464621008333423632416),(889,216055242899462),(890,213308745809960),(891,34456636623030742931537938),(892,222652312666118),(893,224851335921670),(894,224853617901608),(895,316949224232465717916732882976),(896,9187577558973267247304),(897,133055739748507),(898,3547451),(899,508942496047685664),(901,3514641),(902,316932297315451575566866890784),(903,216057524879400),(904,3547417),(905,13577312604387052888111),(906,13355929156955920621615),(907,4722884429816101527578),(908,1094498968963571890),(909,220455571390504),(910,216059672625224),(911,3187043),(912,3187015),(913,1139547611231617208),(914,162181455118376),(915,673463562802440916150167601159),(916,3350823),(917,3186987),(919,4722929496602325114972),(920,542278793643060783018334748694),(921,1277985),(922,316950131222090942203143323680),(923,4722830383870988599310),(924,1094498968963571893),(925,3547439),(926,3186995),(927,213310893555784),(928,846779546028187787),(929,14362787863),(930,4722852930459380867114),(931,73450582456316567458594962),(932,1914056233065988110),(933,4722911480553876947000),(935,3547447),(936,3383611),(937,76171477310785256679997496),(938,1139531116342476954),(939,38690238458684245210234959),(940,871585959134110393705056698400),(941,108202661326189092844003375),(943,136355885244595),(946,576527279736946744),(947,8634062628076712738963),(949,3547457),(950,3219787),(951,1094475326778867880),(952,218258695880776),(953,76473745663667472048791724),(954,222656742391880),(955,11806479192865622130736),(956,224306009833544),(957,68725584363552),(959,8929066404873044705419),(960,576529477686001693),(961,8117544776917985763467),(962,968391031765778567),(964,1504264403250921486),(965,4722659247634904252433),(966,3481935),(967,3514703),(968,3187027),(969,38689574294820702671994959),(971,3383639),(972,3449175),(973,1117024664419754112),(974,3514711),(976,13356005721448725102666),(977,3416411),(978,3514715),(979,576522880616620064),(980,869295894763380881),(981,38690090848689112069111840),(984,4722911480553876881456),(986,6369300608055669179713394143805487),(987,9335169527061367193780),(989,96718788228419618752167965),(991,4237642543515028428393852329292736487647207468),(992,73147133372170714242826386),(993,623997044361407791259610415304),(994,3449191),(995,8486326530506415587462),(1000,3383659),(1001,3416427),(1002,12886179873),(1003,3481963),(1004,75264561580627512442446007),(1008,4722848418613416312911),(1010,599232499111764944048062873734),(1011,626472924439766858985140256943),(1012,14020520895449146466411),(1013,127557845844088),(1014,3023201),(1015,981890282352779328),(1016,9335151499467107565724),(1017,3416435),(1018,616559428347343398083322413104),(1019,164380478373928),(1020,1139531116342124698),(1021,576524531696025650),(1023,1139543762806513837),(1025,36573880323514957748928556),(1027,891425033308082321392344514600),(1028,7084252354570109820987),(1029,1121515066753458342),(1030,9335169526508725649581),(1031,36271648864101102483046444),(1033,279807396055062016701030105128),(1034,15200693639616548700192),(1035,623997044361407791259945992392),(1036,139104932995265),(1037,972895730905047175),(1038,8634062630277010899082),(1039,8855486620552029077654),(1040,8080516178031825715357),(1041,14362534027),(1042,38689869442725882091987023),(1043,338961451346688952250744900070121839673482),(1044,85771571175457),(1046,1080969473349263407),(1047,8782600290678451883182326737420302),(1050,1932092074401251350),(1051,4722929492202868973627),(1052,4722848400468722704410),(1055,599234314308446429700265689244),(1056,869290946961080477),(1058,842273747041968275),(1063,117658213883932),(1064,138553096110173),(1068,106114953125934),(1070,93696215596106098189680687),(1084,1657386792527921231),(1085,1504246261309063238),(1086,3506368),(1087,792354169325373897480312578080),(1088,1080959577744744497),(1101,117660227149882),(1125,8966171583096624423118),(1126,132504036917312),(1127,40213893498623381985466142412925919370),(1129,515044717463179285298995609736),(1131,136352328237113),(1135,70730241049204429214081162),(1137,6899911046515867697290),(1140,8154397743114857177230),(1144,76473745663672971351752855),(1150,1094498968963309715),(1151,69291121041790809157195973726378098714),(1153,9298276039463033053394),(1154,4722875425365424463904),(1155,14832836817),(1156,3383655),(1157,8486340029205837258813),(1158,139104395559032),(1160,136354877718617),(1161,8929070911222122463402),(1162,3449209),(1163,36574286084320138514333728),(1164,11437499272096421175334),(1165,9150404786065225777184),(1166,3383599),(1167,1139513521673158810),(1168,13872496542763753201752),(1169,75264635318065312367788238),(1170,4722911475605000609830),(1171,75264635367604908268863694),(1172,1139543211641249949),(1173,11142887295272188502030),(1174,1085473625619234989),(1175,8634058124473125273682),(1176,16107307089),(1177,3481959),(1178,139104932995253),(1179,986403781007851659),(1180,576496490458316832),(1181,869297544165040273),(1182,119311240405195),(1183,134706416558269),(1184,131955757547609),(1185,116562259992721),(1186,11142297321521979711530),(1187,8744666513181148037259),(1188,1094478076094898346),(1189,11806425149669892284448),(1190,62264992948950268467675183),(1191,2744448),(1192,126451958292585),(1193,12987084357369412124704),(1194,1121529913448865973),(1195,3506304),(1196,1121502422705283248),(1197,576519582752784426),(1198,1094477525801844870),(1199,11437526296992653131814),(1200,576496490122706976),(1201,869292046204280988),(1202,14020088512500382261301),(1203,12987070839973460172832),(1204,13423141001),(1205,118207567044679),(1206,1089987120515678387),(1207,70374918848544),(1208,139104596893867),(1209,1139547611231568050),(1210,12987084350772409008145),(1211,103914385932352),(1212,3514721),(1213,2892097),(1214,508942495779250208),(1215,1572993),(1216,2064513),(1217,3449143),(1218,626472922447491476327232839853),(1219,102814874558598),(1220,34456525915544702910005271),(1221,562985691509030944),(1222,3416379),(1223,12987084350772140957728),(1224,1139531116141191322),(1225,9187347846801613250732),(1226,3481903),(1227,1396217593001721878),(1228,3383607),(1229,70374918914080),(1230,1445686270402904086),(1231,503659944746713341529002720046389628649512),(1232,777500098112323837167787278395),(1233,1139540460647653546),(1234,59822521210098784730594229708680224808),(1235,193522167414864),(1236,139103053766856),(1237,38689869388680487002963990),(1238,3416445),(1239,106114953126063),(1240,869297544769192109),(1241,1139516821147631770),(1242,1089992620221554834),(1243,1139547611231699122),(1244,3383631),(1245,11806425149669825175584),(1246,576527280542253111),(1247,76171514204273961841655988),(1248,1139547611231748312),(1249,1139543209829384365),(1250,2031745),(1251,1139543209829310624),(1252,96723215973956399202172960),(1253,601707171555927807610074914994),(1254,539802914745270831757384581259),(1255,990912328639307915),(1256,1134992872366907451),(1257,13208413754460270542886),(1258,9335146996416430424203),(1259,9335142492817742848157),(1260,128650578813027),(1261,133056611278947),(1262,16644964481),(1263,9187347838004714799261),(1264,3481969),(1265,11585118260682304167978),(1266,8634058074443668545626),(1267,136351858475181),(1268,96718788228417968880746513),(1269,3449203),(1270,986391133537132688),(1271,8892393620597640659089),(1272,1094507213153018030),(1273,124258908258418),(1274,37783211921949166198521888),(1275,8486484158686758821927),(1276,1035947225669755014),(1277,12175256457150223441930),(1278,102816753819802),(1279,98967926169768),(1280,8633918497494601515146),(1281,3099395317538511470598),(1282,1918659564040838266886),(1283,32340684347767820887670790),(1284,224306345467980),(1285,206716307144759),(1286,138555109056627),(1287,11142315338119445266446),(1288,9150639008432972570679),(1289,869298094256513184),(1290,9298145413631751454874),(1291,9150639005139001606187),(1292,9335174031210079281335),(1293,13208332681418425950255),(1294,79170139185167),(1295,1711436585663037469),(1296,2580608),(1297,113259361722383),(1298,1121528812863414441),(1299,102816753819818),(1300,139102985822269),(1301,131957099831405),(1302,9187347846252058771629),(1303,105561236906039),(1304,1139531116342493384),(1305,986406529451647123),(1306,1117027414004408500),(1307,68724845707293),(1308,76473487157030168680571050),(1309,139102986403957),(1310,139100838338653),(1311,9335169527061367455956),(1312,11585073225236054728730),(1313,626472622208523650349258973356),(1314,1103514963975757970),(1315,139102986403949),(1316,4722830402015615115286),(1317,995415378779332754),(1318,5050775591933592416250906051993622),(1319,131955220938833),(1320,186372858675272),(1321,9298086821201158496334),(1322,1139544860908855483),(1323,103366643605651),(1324,792357796103220073476047437872),(1325,3408064),(1326,136352327213111),(1327,4169450606598625550368),(1328,8486470663288824971398),(1329,1094495120404332698),(1330,13577366650333239574576),(1331,9150449853946866901047),(1332,995413729243398294),(1333,9298280542513239957673),(1334,936862535503896711),(1335,9335151508261589835914),(1336,134704738697353),(1337,968389382498336903),(1338,138542827675677),(1339,136352328261805),(1340,1090000867967975594),(1341,121510196502728),(1342,139104597278893),(1343,8634112159971199967296),(1344,4722884429266077171738),(1345,136903694032953),(1346,106115221422129),(1347,11142342363015744405542),(1348,7121280982050149761170),(1349,1859759),(1350,17833685210871661313736710),(1351,9335151509910857277578),(1352,134156727500975),(1353,9150454358654328406176),(1354,15975961310911032279054),(1355,9298280515572252205216),(1356,1094477526070542490),(1357,869297544030929050),(1358,3099395317540793450536),(1359,1080992019110371496),(1360,2031705),(1361,1139540462795186333),(1362,1139547611231781084),(1363,783705505234690097),(1364,1121530462131003561),(1365,981883135527706767),(1366,4726370943268103663860106698784902),(1367,1094477526070509718),(1368,1094495120471548054),(1369,133605831188693),(1370,106115422945456),(1372,136905573990569),(1373,8154384215269987958920),(1375,1094498968359362743),(1379,36271648864101102147436584),(1380,121510666248348),(1381,8634067138824709456076),(1382,11806479192865420607517),(1383,132504104632497),(1384,38688873246482259215908886),(1387,1585329197416046624),(1388,102815746965565),(1391,16107814993),(1392,8966176068551893532811),(1393,1585333594590093344),(1394,13577348635934797389872),(1395,1035925232752582790),(1396,12987070839973459787793),(1402,1139543209829400749),(1403,73450730012249808406995078),(1407,118761685926023),(1409,62128581705807),(1411,8486475169637500305608),(1413,109413756493959),(1414,96718788444595699669467183),(1415,1085495068377850032),(1417,8486331036855090659496),(1418,968374537145409671),(1419,13208413754460270772294),(1422,1094498966614499475),(1423,1121529913046130869),(1424,37783212016548400826384464),(1430,623997044361407791257462669479),(1431,100065692762251),(1432,1058466873409683661),(1437,986403780672577675),(1438,869297544366366874),(1440,133605831123122),(1441,12322934004626561294410),(1442,6936818041062713122950),(1443,1040450275608510671),(1446,101167352135815),(1449,9335151511563212128460),(1450,1842040971433844776),(1452,869298093920878737),(1453,119861331779735),(1455,195164521971718),(1456,1974499),(1459,1139540462862344379),(1460,1139547611231781052),(1461,120960976576539),(1462,73450877460088965743984778),(1464,136902151184556),(1466,8486321992267675230262),(1467,114852565094406983399596124),(1468,1666466560019808338),(1469,36271907132035531643879464),(1471,85222285721734),(1473,106115221422141),(1474,13577366650333239771215),(1475,76473745650166570851860680),(1476,9335174027361318961352),(1478,4722776353871411855374),(1479,103366642786331),(1480,106115489857585),(1482,118211594018951),(1485,139103053611165),(1486,16644776141),(1487,37480832969660159670714408),(1488,869297544769216672),(1489,175929981149244),(1491,114852675792886373922201692),(1493,8929206035155875692742),(1495,222664862629960),(1496,1085473625686147217),(1497,106114483200145),(1500,6174736449),(1504,15906685155),(1505,1053939631262097546),(1506,869295344739156113),(1508,1117010919316668566),(1510,61147003124512628533347499552801423432),(1511,9335151511563211866284),(1512,1630361895557636173),(1513,198465338834984),(1514,626471413208682846405227020459),(1518,1058466873409495179),(1519,76473413397078220452782240),(1520,1139516821147566234),(1521,986391685037965469),(1523,1089975025887764626),(1524,8929066404872709161106),(1526,76169411027718040785748122),(1527,1058449279075721355),(1530,1085495067505197165),(1531,8966176069101918019757),(1534,1666466566462398514),(1535,9335169527061703000269),(1536,1121502422369714342),(1537,1094477526137757862),(1541,1121502422705299632),(1542,1139544862318362829),(1543,73146875099735434166681735),(1544,136905572950073),(1545,136903762043084),(1547,1139513522210095274),(1548,9298280542513911234761),(1550,96718788498638895130804256),(1552,1139531664957087853),(1553,626472924366146514227314466984),(1554,1139539913106481325),(1555,1139547609687875765),(1556,8929070911221921120426),(1557,1121502421899878560),(1565,1121523315305275561),(1566,1139547611231748280),(1568,1062978719843696715),(1569,1085497266528452713),(1571,986394433817034909),(1572,8892393620597372199057),(1573,972895731106365586),(1574,9335174031209609765079),(1575,8929215044004330725581),(1577,544757697290793402271590924428),(1578,1094478076094898330),(1579,1121529911972421813),(1581,9335174029561080512725),(1582,1139544861915488429),(1585,13651153627726985224245),(1586,96217066512527),(1587,6494042137350181625991),(1588,139101174472872),(1590,1842034374364004401),(1591,126457662332999),(1592,8965959893569615552647),(1593,1121502422705299616),(1595,63140926257734053179022696360545189960),(1597,1666430276136091730),(1598,1139540462124204220),(1599,13208332681419164295238),(1600,1089990971155439762),(1601,1139531665762771132),(1603,626472622208523650349258932396),(1607,12618090910408166268950),(1608,128106997809320),(1609,1080992019110371495),(1610,1139547609419415733),(1611,1121523865128444088),(1612,9335174031760506552529),(1614,1139544311153000629),(1615,1950089428668301334),(1616,1139516821147631786),(1617,986394433816969373),(1618,1121523315305357481),(1619,114907555790880),(1621,106115490054193),(1625,37783396502006285545832488),(1627,9187577558973266985127),(1632,8486484144393913065499),(1634,114852675792881974466011165),(1637,11806479223652350337056),(1639,1747432393037717551),(1640,11806492703664504217632),(1641,1819489987075645487),(1642,102816485294234),(1643,842273747645841542),(1644,133605831155925),(1645,1058449279075868826),(1646,1094503917571219669),(1647,981904030141407378),(1650,1094478076094881962),(1651,1094478076094660755),(1652,106115557032093),(1653,1121529913046163637),(1654,869298644482097320),(1655,103366643761299),(1656,1695790),(1657,1695856),(1658,1058466873409249419),(1659,3383424),(1661,576496490189815840),(1662,35737886392352),(1664,1925166),(1665,1139531114798727325),(1666,1139516821147680944),(1667,179773641162792),(1668,6174728257),(1669,9335174003719671251113),(1671,16643727447),(1672,1121523865061171383),(1675,134704335896755),(1677,16644751449),(1680,869298094524981415),(1681,8597218685024632193230),(1682,1139516820946280621),(1683,8929061902373466046630),(1686,127557711626329),(1687,1080994218401956011),(1688,106114953126033),(1689,12886081569),(1690,14020088508102268911676),(1691,12322888959833657434129),(1694,9298276039463032750258),(1695,120406858768467),(1696,13208386729564038815782),(1697,9150454358654328373421),(1698,1139516820879220912),(1703,108202698242195238399959087),(1706,101167351849095),(1708,105563585773601),(1711,1099011915244781735),(1715,9150639029324163661929),(1720,13355924648408021327914),(1721,100065961238662),(1722,121506840666256),(1725,8633923006042299809964),(1727,1139543211641364653),(1728,106113677795356),(1730,842273747646120104),(1732,1135041812513841332),(1733,9298249016208954138736),(1734,1121502422705234089),(1736,108203325485551235583762502),(1738,113643749955257346237980728),(1739,1099011914909573335),(1740,1094495120471548039),(1741,37783101309053563033845792),(1742,990912328102273181),(1744,6899906535768945041562),(1745,7121285486199533084817),(1747,1121523863517585497),(1748,1094477526137757831),(1750,1094498966681591986),(1753,1139547609755197624),(1754,136903225057464),(1755,9298262511619103187123),(1757,131951059410991),(1758,120410617364555),(1759,8523238036351483216022),(1760,7121285486749288890539),(1762,106115557187617),(1764,12953559227),(1765,1892458),(1766,9298280542513306992820),(1768,11437499272096421175318),(1773,846779546028318867),(1774,8486430115490425069607),(1776,8486484121854260568154),(1777,1139544861982597307),(1778,76473745654669618575777965),(1780,85768014356507),(1783,1630433370859986986),(1784,9150620988537844391975),(1786,869298093987987513),(1788,96718788444595699669393440),(1789,11437247068317056942099),(1793,109412398870107956040917039),(1797,124806113878154),(1800,222659493994568),(1802,297140974715081595626671513649),(1803,747805852612901954708832616486),(1804,224308761436232),(1811,139100906021032),(1812,1914089222441812010),(1817,8966135553199758000274),(1820,1121529912375124149),(1824,921139219441970303187357696050),(1826,1139547611231649980),(1828,13872496542763753201720),(1831,891425031574052344718489354278),(1833,13872496536164938293303),(1834,1396182408629633046),(1835,1121502422705283232),(1836,1139544860841803964),(1837,11142099159290017587238),(1838,950361788171845811),(1839,1139544311153205436),(1840,1089998668676251814),(1842,11585037196439035723823),(1843,623997044361407791257462661287),(1844,139104060121269),(1847,9335174031207529119901),(1848,9335174029561348661427),(1850,7627107077052457967525339045756980),(1851,13429788193594314154028),(1855,7261399777570449922909246547361830),(1856,103916131229862),(1859,5132066197919072479645585781776598),(1864,9298262516566905512115),(1865,9298239962828331688015),(1866,1121530462466654392),(1867,1121524414548639913),(1868,9335174031209408135340),(1871,6490985146439458115534816635379744),(1873,6490995067489639504846907622416416),(1876,25390246441301327309316143),(1877,15089729419808250069021),(1884,120409073868934),(1885,4612104892779514535976),(1886,8707655931444491026493),(1890,9335174031210683146397),(1892,623997043402050974995499638963),(1893,1094478076094881946),(1896,1139540462795194525),(1899,1135035763588415581),(1900,9003105606937009922230),(1901,936862535504150543),(1905,108203104088588605979025455),(1906,9298212957725321977899),(1908,9335151511563211907253),(1910,16913399937),(1911,8855491099955487432747),(1912,13577938607485915627568),(1913,623994322211679260863409545230),(1915,131954281152545),(1918,8855473044873370263623),(1924,138555109113945),(1926,1135043456009175133),(1927,1135020366264770638),(1929,4746623651983399795855580090941575),(1930,102814874558554),(1931,138552827412569),(1932,136347831197728),(1933,1121502421430018193),(1934,869295894964707473),(1937,1179681),(1939,131951865233441),(1940,8929075414271926919334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546102 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a0c6c5e310c9 0x3b22033c6210112 0x37342e1839307b2 0xaec044c2770502) (w 0x19e03386210c2e 0x16720d3c57504c9 0x1ba4438426588ae 0x1e5642f806f0b87)) (q (w 0x1b4404c812b02b1 0x27fc0fb81f50632 0x341204cc351013e 0x26613b80991b46) (w 0x27e5118a950809 0x49652d87f30249 0x2934437490f90e6 0x25fc439886910da))) (q (q (w 0x22fc2e488ba949b 0x22f645e88c51182 0x209c6398da313d9 0x9fc14083491a0a) (w 0x368c1c4482784ee 0x23160a08f2306b2 0x21da4f6ce911d29 0x21bc4338871170a)) (q (w 0x128425986ac952b 0x13b43c044b39b12 0x3bb44348877108e 0x9dc2598419118a) (w 0x3744f6828104fe 0x219a259c2bb19ae 0x18443ec89ed949a 0x12cc55bc6150c26)))) (q (q (q (w 0x335c06e80d10502 0x176436544b38576 0x176628e851f148a 0x128418c85e50a45) (w 0x17646d98e950d8e 0x1b0c28b8a788bb3 0x3a1c36745179d2a 0xc3418885170da2)) (q (w 0x1a2436845178bb2 0x101c4d4830d170e 0x160c2cf861f0b6e 0x33ec170899e880f) (w 0x8bc4f5831f0666 0x211c4ed805b0e0e 0x21cc436887110ca 0x145c413897f080e))) (q (q (w 0x231425989d7156e 0x9fc140825f0d1e 0x37415d82bf01a2 0x101e66b82010052) (w 0x1e644cd8d3f030d 0x8bc53244b380b6 0x188c467821c8a2f 0x9dc140861d135e)) (q (w 0xaec6aa82bf10be 0x17662038cd701ba 0xa04311862113d9 0x217c30e80dd01a2) (w 0xaec66b84070bb2 0x22b44d588aa880f 0x168431b822f116a 0x25fc00f8d2d1282))))) (q (q (q (q (w 0x1ab4330890e8bb3 0xe441ca85030d13 0x1764228844f0812 0x278452688bd0c2a) (w 0x25e402d89eb087e 0x1762365c97f12ae 0x1b2c308861b15be 0x10fc4ab89e112f2)) (q (w 0x26ac43445d992fe 0x187c56f886b10e6 0x23144bf85d90c26 0x355406e8029080e) (w 0xa0406882bb19ae 0x142476b45d984be 0x87418586d11e2e 0x18c431b85e9043e))) (q (q (w 0x1e9c2928d2d0b42 0x25e445e845715ae 0x16c4ab89e113d6 0x188c3108871087e) (w 0x176442f861d0c2e 0xafc12f897f118a 0x335c06e82bb1aaa 0x872203c281080e)) (q (w 0x1e522ecc9af1b82 0x176406e82810fb2 0xafc66b8d55080e 0x2c82203c2770576) (w 0x21dc423852f1456 0x18ca297c86b10e2 0x1b2e43888771456 0x1f6604d81ef03b1)))) (q (q (q (w 0x304c1cd8baf02b9 0x19ac23c816b09b6 0x27b443383b90956 0x192c32785890b16) (w 0x24cc30889db0c2a 0x217c52d843f0fe6 0x77c496861712fe 0x16ec2de886d02ca)) (q (w 0x37344df88770b42 0xc068827704be 0xa0443982bb080e 0x198453c81248737) (w 0x16d430986cd00aa 0x57c3028351039a 0x21cc1cd8819018a 0x496203828104be))) (q (q (w 0x21521cdcc1301c1 0x130c6db43b981ee 0x22042f144c39d22 0x22ae2d08d2c904f) (w 0x26a436384d51551 0x19c28f8b3b0b6a 0x43c001868b00a2 0x24fc1fc4051880e)) (q (w 0x6b435786ab0736 0x14422381f302ca 0x9fc140810f0d16 0xaec203800304ee) (w 0x111e4bf87a680a3 0x139422385e31151 0x7cc0b281ad0d5e 0x25fc0928871063e)))))) (q (q (q (q (q (w 0x87c13b82bb0bb2 0xafc20381d1043a 0x13943d38866888f 0x1b1e4bf81ad0d5e) (w 0x1c0c5648025160d 0x2240fb86d10a4a 0x2d143a086c702ca 0x188410e897f088e)) (q (w 0xc15f82770bb2 0x101c0e888710576 0x96092828100a2 0x211c43584570c01) (w 0x25fc345835310ce 0x94026808700ce 0x49443884070006 0x38415d88c500a2))) (q (q (w 0x9613f84070006 0x217a028c4b70945 0x6b40444025804a 0x37340338621043a) (w 0xafc15d82770502 0x19e20381d1024a 0x314a043c2bb1189 0x111e35785c11736)) (q (w 0xe6c2ecc5490f05 0x1245e78681088e 0x41c2da831902be 0x29e2024c00317de) (w 0x1a84730862503aa 0x150420f842b0fe2 0x39843124447872a 0x1b3c36886a10bfe)))) (q (q (q (w 0xc1cd80b9088e 0x6b4682890e8173 0x181c0b284479876 0x198413b828104be) (w 0x1b1e15d86af0d5a 0x7dc2db8a2d121d 0x97c363860d072e 0x1abc35686810cc2)) (q (w 0x80413b80490172 0xafc2038125004a 0x1b1e15d828104fe 0x30942ff8e9702c9) (w 0x1a0435786d10d8e 0x9dc02480b90d5a 0x101c09280250402 0xaec140827f057e))) (q (q (w 0x1c0e0ea883e8d8f 0x1ab433084470d5d 0x15762ae8870888f 0x9dc0b283dd0131) (w 0x1ba04cc2bb04b6 0x157446180990dd2 0x111c0b281ff043e 0x43c023854d084a)) (q (w 0xc12f8319009a 0x1abc2d08681010e 0x1ab436187030a4a 0x12436382bf0172) (w 0xaec09280250402 0xa04203827f04ee 0x2aec4bf809e8133 0x17040d98d05072e))))) (q (q (q (q (w 0x13c18885b5035a 0x1a043638099036a 0x12405c86ad0d5e 0xafc13b827f0502) (w 0x9410082bb080e 0x135459d4049824a 0x1ab4272899a8133 0x7340ff409f9dda)) (q (w 0x1494748809e8173 0x12409282bb010e 0x1ab425e80ce813f 0x9dc13f84c3027a) (w 0x8042dc862483ff 0xaec6e68125004a 0x96e140804904ee 0x20b215fcadf0a5d))) (q (q (w 0xe0c05c8159013a 0x2144433855d043e 0xc64026810f008e 0x11e6e681cd0b42) (w 0x11c083806303fd 0xa0404f825b02ca 0xaec092840704ee 0x11e0248087004a)) (q (w 0x219c2728a5f10e1 0x170430783950f86 0x17a430c808902be 0x75418c805514f2) (w 0x1246e685a1008e 0xaec20382770502 0x22e2023c087024a 0x16fa024c8fb045e)))) (q (q (q (w 0x16d4098854f0132 0x10ac53c86250b72 0x1ab4355839b083e 0x3622031c003127e) (w 0xe6c61d86ad0b6a 0xfe45ee851d0c4a 0x14435640998006 0x198415f40519902)) (q (w 0x18c04c86af0b42 0x804023830d0616 0x9dc2038125004a 0xaec356828104fe) (w 0x6b455a8366813b 0x27430c808902be 0x1abc13b8125008e 0xfec53c409d8576))) (q (q (w 0x30ec2e08625072e 0x2742da86810d8a 0x80409284070502 0x11c186830b004a) (w 0x27615d86af0d5a 0x219204fc70710e1 0x2e643888670cde 0x18c04c88510faa)) (q (w 0x804023830d0616 0x9fc2038125004a 0xaec1408dcd0b42 0x7560238dc904ee) (w 0x219442382f710d5 0x7541a487d510e2 0x26418f809d09ca 0x11c186830b00c6))))))) (q (q (q (q (q (q (w 0x101c09280250402 0xa0413f82770576 0x231421180b8813b 0xd1c1a98dcd0b42) (w 0x18c13b8099013a 0x804023830b061a 0xaec2038125004a 0x25ba012c28104fe)) (q (w 0x20b40c640478846 0x4d43ea406380fe 0x6b430f80888133 0xa046e68dc90706) (w 0x9dc15d8025024a 0x27fc0988156813b 0x2e61a483851a0a 0x34441cd85d902ad))) (q (q (w 0x341400180b9035a 0x34146d18349070a 0x101c13b827f013a 0x97c344409d8576) (w 0xaec04e861f0c36 0xeea05cc0250502 0x109c63e413189ae 0xe441fa8131089e)) (q (w 0xc30f80b90736 0x2e613f8407004a 0x4c402c8429089d 0xc1cd839107ea) (w 0xc3430d861f0d12 0x27412f80b90616 0x9fc15d8407004a 0xc7c03140b98502)))) (q (q (q (w 0x13c042831910be 0x49420380b9009a 0x2744bf8087004a 0x33dc3f186ca809b) (w 0x101c03f8063905a 0xaec6e685a112fe 0xa0404e885f04ee 0x13403380250c36)) (q (w 0x11a41be4087824a 0x18c34480030736 0x97c04481ad0366 0x16844bf840704fe) (w 0x217c13b82bb1b9a 0x9430d8281013a 0x21c092804d00ce 0x3732012c0250c3e))) (q (q (w 0x20aa026c2f10b7a 0x36fc7334063845a 0x594178804d058a 0x13601282770502) (w 0x217a033c4ed1335 0x295c004408780de 0x27627d856e8113 0x27844f5829d0b29)) (q (w 0x349a05cc43f00b6 0x21c2092c1a10196 0x203a098c76b1296 0x27f40b24135878e) (w 0x3540ba418d8346 0xd2454b41a189da 0x188c43341d598e6 0x3ca40f9876e83ff))))) (q (q (q (q (w 0xbbc5e28c730712 0x7fc043425b9802 0x5e4173429d8b86 0x1a0c77441798c3e) (w 0x25546498c00857f 0xa72173c27b1c72 0xb1214ec8670c2a 0xbbc60082f7804a)) (q (w 0x272c28a800086fb 0xd4430286d118aa 0xe561408b41157e 0x27fc320839d1299) (w 0x217c4bf894903e2 0xb245a0829d1152 0xe5469e865b0d46 0x57c58989f116c2))) (q (q (w 0x185430986170502 0xd3c78789f48737 0x23240a8839b063e 0x57c58982c9072a) (w 0x185445486170c26 0x2d8432d8661053a 0x12cc45d43958502 0x2d6c26a8d2d1d72)) (q (w 0xb0c2de8a2501a2 0x2e8c16488c71b52 0x25fc67b876106ea 0x5943088d7b063e) (w 0x2afc30b89f1072a 0x22a40a8828116c2 0x2aba1cac615053a 0x31c2015c02b0052)))) (q (q (q (w 0x7b452b40238046 0x7b40c6439b908a 0x17e443b418d9532 0x7b63b1886b108e) (w 0x25fc0f6837510c9 0xe6c7058abe83db 0xe6e0038845017a 0xb0c163818d18a9)) (q (w 0x166c217418d8502 0xb1c0c682551516 0xe6e14080050736 0xf1e2bf861b10cd) (w 0xf7614082c70b36 0x10721fac4ed0a09 0x113c4a1882d0faa 0x14642f3862507f3))) (q (q (w 0x11ec35284e11c66 0xc3c1a8834f03f6 0x2d040c682c90736 0x8c015885f157e) (w 0x196c15281650312 0xa0416382c30346 0x42c28c83f887f7 0x2afc5a082c91c66)) (q (w 0xfe6011802b0502 0xfe440d86a505f5 0x5941fd8bf70c4a 0x68c0c6839b0312) (w 0xb0c32d82a5058e 0x10ba0c4c85f0502 0xe5414e81890b2e 0x21a20c4c1ff07ba)))))) (q (q (q (q (q (w 0x21dc432884707ea 0x14642278943105a 0xac01180dd0226 0x15fc55f82811682) (w 0x2408781ec8057 0x2c4c16487d50056 0x188c30d861f10be 0x57c18f839b10ce)) (q (w 0xa041a78bed01e6 0x7b614e816306a2 0x3a045488d5f031d 0x1e6a0c7c161054e) (w 0x41c1b383c71432 0xe540f6829d12fe 0x240c48281031e 0xbc43cd41078736))) (q (q (w 0x219438681671806 0x113c4a1882d1e46 0x5944bf80e109b2 0x217c3128abf1682) (w 0x15c57081d10afe 0x2a640da8009009e 0xc7c1cd829d020e 0x63c1ca818903da)) (q (w 0x2352027c5970502 0x4c448b879f030e 0x1f541788d1b10ca 0x11e4330810b02ca) (w 0x2db455f865b1c66 0x219c30d861f0afe 0xe6c140829d10be 0x7fc6d482c90006)))) (q (q (q (w 0x13c6d480dd0546 0x3441ca831f03da 0x272c368404f8312 0x382c69e85db1682) (w 0x5840af82f11af6 0x3864a481030502 0x29dc17d8e0b1b59 0x15fc0858e32820f)) (q (w 0xe6c140861f0056 0x7c45b4886701ba 0x41c175816517ee 0x3740ff885f01c2) (w 0x40c4a480891b52 0xe540c4804f18aa 0x2192015c29d0502 0x4c4202404f8262))) (q (q (w 0x3862e4886e8113 0x21cc0708f150fa9 0x27ac098886910da 0x40e4bf840500b6) (w 0x193c1f084790a45 0x17242ba863911ba 0x27ac11788ef11ce 0x97c4bf805b19f6)) (q (w 0x6d430f861b0c2a 0x41c48288f6820f 0x2342083c61512fe 0x18544bf8107120a) (w 0x41c0a08098820f 0x58c081831903de 0x187c30d861504be 0x9fc14e82c910ca))))) (q (q (q (q (w 0x69c45a40998056 0x40e4bf88b1115e 0x28e2083c541189d 0x34bc306818982c6) (w 0x69e1f9844e831f 0x7b61c986811cb1 0xb020f7c4eb0141 0x27bc41e41ff85ee)) (q (w 0x9fe117822d11de 0xa8e1c9848f0ea9 0xb1e0c082f103fd 0x2f8a17bc22f1ddd) (w 0x19dc32c42fb86a6 0x53640c814c872b 0xe321cdc61713e1 0x1427a438d8dbe))) (q (q (w 0xf762a08bfe878f 0x37e21fac6e11839 0x1ba44ba43f98dd6 0x101e36f895287f7) (w 0xd220fc6e9131d 0x273c2f840358dca 0x10a63748814884f 0x96a217c00711bd)) (q (w 0x1b7408a41d583aa 0x96e376848c822b 0x2612223c1630bf9 0x63c304447b83e6) (w 0x123636e872e831f 0x1ec2259c6df0f01 0x180c36844bd8dc6 0x135e37487568987)))) (q (q (q (w 0x9fa27ac6ed0f55 0x1a8424e427f843e 0x2e637280b8893b 0xdde1b4897f06ed) (w 0x1d2a01ac68f0069 0x1b6c2b345058dc6 0x153e37088368a5f 0x1e9a2aec2eb1845)) (q (w 0x19dc24e45678dd2 0x2e634780b8893b 0x166e0b885a31249 0xc5c52a849f0cb9) (w 0x43c27e45b58692 0x1b3c2158b6889fb 0x16e42db8e27072e 0x28bc43045bd8cee))) (q (q (w 0x17664f389b08b7f 0x3b22f3c32f0dad 0x3272076c8750dca 0xbbc09245f186ae) (w 0x217a092c16101da 0x30f413945f982fa 0x9ce07682ef0b72 0x23c41624125824a)) (q (w 0x15fc231845e8b73 0x16e407682ef04e6 0x9cc2bf845f02fa 0xbbc692861d02ca) (w 0x18842ae427381da 0x302a2dcc0ed02c2 0x17f60768a2d19da 0x351468282730f29)))))))) (q (q (q (q (q (q (q (w 0x592139c0ed05de 0x3b41778d250b72 0x170c0438273024a 0x7fc10b8794824b) (w 0x494076827305de 0x7560ea8f22824b 0x1aaa139c61d0f29 0x117c150880b153e)) (q (w 0x188409282ef04b2 0x3b41be8c010f2a 0x26bc0ed8c0a88bf 0xdf41778d5504e6) (w 0x1e54310845f05ce 0xb1405d800901da 0x76e07682ef1802 0x9ce07682ef1639))) (q (q (w 0x22173c5eb0995 0x15fc0ed818504e6 0x3482139c7950c42 0x9cc5968cb7054e) (w 0x4940ed87950c42 0x1e5430e80ed05de 0x9ce68b8cb683b7 0x134478b8a37109d)) (q (w 0x13442d08da686fb 0x11a22fc0ed0a12 0x21ba265c1250b86 0x117c292884719ea) (w 0x21dc265896f146e 0x76c09285c310e2 0xa7614e8433149e 0x1e540be82430bf9)))) (q (q (q (w 0xa7407682ef03fe 0x140c14589cc88bf 0x26c1e98907127a 0x17c5568d1107b6) (w 0x9640b286790432 0x49465b817d054e 0x76c03e845f0006 0x90c1c481551816)) (q (w 0x17e14e80ed05de 0x3a0410e81cb06c9 0x302c1c4815500be 0x3b4177824300fa) (w 0x117c14e81db024a 0x2b9a02fc5c3010e 0xe240ea8003042e 0x3b4177805f0282))) (q (q (w 0x18843ca405f83b6 0x206443b405f80be 0x1ba03ec0ed00be 0x17c235807d0dbe) (w 0x1be637801880bf 0x21d203ec4ed003d 0x2182043c9c50dce 0x3c6443b40ed80be)) (q (w 0x3cc025412590d6 0x72e163816482fb 0x75624c82850cbd 0x21d20edca0b10c1) (w 0x299c442409d813a 0x22cc16988f8842f 0x365443a42599122 0x37a4364428590da))))) (q (q (q (q (w 0x20ac16c8510853b 0x21b4430887510e2 0xd962b388f885df 0x2a921e9c76b1d45) (w 0x20aa0fdce4503f6 0x219411cc8710472 0x21d427d856687b7 0x1266433887108bf)) (q (w 0x229a1d9c2d90765 0xcee4e888490676 0x148a1afc67f06bd 0x156a265c51f136a) (w 0xe642c6451187fe 0x5c4036862f089e 0x156e2288737128a 0xc4e3a683990625))) (q (q (w 0x230a0a7c14f09a1 0x35444645b99dfa 0x22cc22b88a88bfb 0x13745bf851c8c07) (w 0xa2c24a8aff0806 0x21ec20784cc8807 0x30405f89728c13 0x7c22a8e188c1b)) (q (w 0xb9443a460f8142 0x2e6c26183968cbf 0x5041c383588987 0x19e66e283588cdf) (w 0x21a43a184ef1491 0x19be33c866e8d13 0x19be337824306b1 0xe1a33cc2390bc5)))) (q (q (q (w 0x1a2443a46a3959e 0x2da443946c393ba 0x1b1e1f382748d8b 0x11d2365c39f1b21) (w 0x19dc55c44758bd6 0x1b260df86c88daf 0x1b6e02f835d1525 0x19e64bf867910c9)) (q (w 0x237447785c911cd 0x18d22e4c8d111ee 0xb9402746dd845e 0x25fc202886510ea) (w 0xa1c5c787fa809f 0xd9446342878906 0x1b86531800086cb 0x3062371c00515ed))) (q (q (w 0xbcc5d046e58c86 0x333c72d86f48dcf 0x1cda374c2cb059e 0x37ea0dec1bd00ee) (w 0x16ac0c346eb81ae 0x173a2d5c7971332 0x162a206c40d082e 0x1c8a20bc19d032a)) (q (w 0x397a376ce450ee6 0xab43bb47038a8e 0x33dc08b86510ec2 0x1ab2386c327037e) (w 0x2ee46ac472f9db2 0x1d040a887ee8e83 0x22842ba889e8e83 0x1d365ba888e8e97)))))) (q (q (q (q (q (w 0x25123abc4eb09a1 0x1e3c1744763837e 0x1dce24a8b948edf 0x280a376c1fb0dd9) (w 0x11fc6b880430742 0xba420683bf090e 0x1b1c3f08575024e 0x10fc3eb878d07ce)) (q (w 0x3b2a174c9570f4a 0xd0c67243bf8686 0x5940658d0a88ff 0x19dc74a478188fe) (w 0x53e22c814e8f07 0xd623cac05f10c9 0x31c1f7479780be 0x214a063c41103d2))) (q (q (w 0x17442ba817b066e 0x19440208195018e 0x1f5c202873b041a 0x252063c295087e) (w 0x27ec1f7883b0826 0x281c3c384170336 0x97c32784850df6 0x6d42e681c1062a)) (q (w 0x1fcc21f8933018e 0xc7c67d8295087a 0x25641488730bc6 0x281c18a848518f5) (w 0x15d431c8417036a 0x10f43f9843f1266 0x33ec14a886d018f 0x21a443985e3063e)))) (q (q (q (w 0x42c4348829012a 0x31c43940958a0e 0x7640ef886902f6 0xa5418f8319036a) (w 0x217c1558cfb0bc6 0x17c4bf84050e76 0x25426583e11a66 0x1c2c005897f0556)) (q (w 0x188c42f861f10fa 0x10cc015805f0f2a 0x1e54311885f00c6 0x2d4a005c61b10de) (w 0x1342031c46f08d2 0x291420c87d51a36 0x25fc015845100c6 0x26a45c3843300be))) (q (q (w 0x11b430d846f08d2 0x25fc6ce837c80c7 0x1e5c228844500be 0x14fc3ea896e812b) (w 0x11b403180950a4a 0x18e02f897f08a2 0x101442f82c907a5 0x6c3118615058a)) (q (w 0x17c4bf803312d2 0x31e5e187d8812b 0x7fa0bdca6d0589 0x31c04c803312d2) (w 0x28040268da1069e 0x10cc163862310be 0x6c16240998106 0xc64063803312d2))))) (q (q (q (q (w 0x252c38382c9063e 0x217c500825f0b2a 0x10143b580830c46 0x25fc30f843d0fe6) (w 0x2b64383403380be 0xca063c85f018e 0x10cc01587950132 0x18c30d810b0c2a)) (q (w 0x234a019c7970016 0xa40bd409982b2 0x6c04c4029889e 0x6e001805f058a) (w 0x17c00d801d0131 0x20c01483f30006 0xb24219802b13ae 0xc002800b00c6))) (q (q (w 0xcc04a80988037 0xa41f9801b0f2e 0x1e54031805f0592 0xc002800b0106) (w 0x1dac7518cf08017 0x1e5c0198615080a 0x1e54005805f12fe 0x217a00dc0050006)) (q (w 0x2c3ea86230262 0x17c4bf84050f2a 0x340c6978aa28017 0x6c083861b0016) (w 0x2e30a84330056 0xc1c883d51e25 0xa602f8d328037 0x33ea019ca0d0509)))) (q (q (q (w 0x17c4bf882d0052 0xa667882c90f2a 0x21a443680e110d5 0x17c4bf843d0fe6) (w 0xac439800b0c3e 0x97c5a640638866 0x185430d802900c6 0xb9428288708053)) (q (w 0x21a4436887509de 0x18e30f86150f2a 0x31c20488e91905 0x17243cb8943089e) (w 0x32dc3f983510d02 0x186c30a843d1cce 0xc3ca805f12fe 0x2c58580290106))) (q (q (w 0x7fc013801d1b52 0x18c1638b1304be 0x17c4bf80888017 0xb2430a8795003b) (w 0x187c3cb885f0016 0x262c43b400b8c46 0x18e77284668053 0x2260798863064e)) (q (w 0x228c450822f0fe9 0x229a04aca21060a 0x3cc044809500c6 0x14742928d0880c7) (w 0xa8400d817900c6 0x1abc3568c911a2e 0x21a43ca805f12fe 0x185430d885f0016))))))) (q (q (q (q (q (q (w 0x188c589825f1aaa 0x15ac451401b8c3e 0x147407980890e0e 0xeac35584091a2e) (w 0x97c0018db507b2 0x140c6488c9680c7 0x14941c880628113 0x1aac15081791336)) (q (w 0x6c272808907b2 0x17c4bf8d551626 0x188c42f800b0f2a 0x1e5c30a861f0c36) (w 0x1241fa88a28037 0x101467d876b045e 0x7442f404992fe 0x188c3ca801b0592))) (q (q (w 0xa200dc7970c2a 0x4dc47d401d845e 0x1dd2014c01d1dde 0x14c419c815d01c6) (w 0x10a416d8bb90bd6 0x228444d822f0e0e 0xa4451889f114e 0x118c0248cf70fc6)) (q (w 0xbc41608d2704be 0x6c0b081910302 0x187c30a87970afe 0x1e5402f897f0c36) (w 0x6e311885f0016 0x303a014c79d030d 0x18544984049800a 0x139402f897f09a2)))) (q (q (q (w 0xe5a031c01b1036 0x14042688451034e 0xec43c284bb09ca 0x17c4bf881b01ba) (w 0x20e00d80630106 0xde41ba821f1d79 0x227420388a68113 0x46409e831f1cca)) (q (w 0x25e405088511dae 0x2243b087690ea2 0x29ec210825f03f6 0x250c03484430cb6) (w 0x15fc0ee81651826 0x1a9424a80cf0c36 0x1e1401584e50a02 0x6c40d80dd14e6))) (q (q (w 0xb2417582f10106 0x25fc00280030866 0x18c100861f00be 0xb1413982c280c7) (w 0x185430f80dd14e6 0x1504368401b8036 0x399c609860706a2 0x206c06e84bb004e)) (q (w 0xb1c6d481ff1626 0x6c30a861f0016 0x188c42f820100c6 0x63200dc7970f2a) (w 0x2afc71980c1017a 0x18b42a740638502 0x15ba034c98b12de 0x2bfa041c22f0dfe))))) (q (q (q (q (w 0x25ec20f40959206 0x142443840999296 0xbc39340c190ee 0x31e36f84b4805f) (w 0x4ea067ce571425 0x15146ce40e1868e 0x18146f28640820f 0x89c1708cfa8233)) (q (w 0xe7c27581748263 0xf240ce88128277 0x10fc4f084a50dba 0x10a41fd8309095a) (w 0x1eb43c5822d08ca 0x1a5c5bd413d99ee 0x13d20acc19d0792 0x115c51b417989f6))) (q (q (w 0x606292803882f7 0x2a720c6c14b0c01 0x7941e284f10532 0x24541ba87650d36) (w 0x65667b876100b6 0x66e1b4897f12c1 0xe617284ef0071 0x212a0d3c6b50c95)) (q (w 0x1fa418c41dd81f6 0x17441f081b50a3e 0x193a106c5eb0f42 0x1bbc3b882670902) (w 0x17ec5cf87db0fba 0x440f381990c56 0x84432883c30082 0x24cc202873b1a82)))) (q (q (q (w 0x104421e87f3087e 0x2b2133c57512b6 0x12544d040ad80be 0x198c35e427390e6) (w 0xb064a7843a850b 0x1cfa161c5750601 0x21ca170c5270a52 0x80c18142e58a26)) (q (w 0x21ca180c26b1232 0x2dac3fd43098e32 0x1a9a1d5c26b1502 0x219a1e9c7e30f5a) (w 0x19dc02f886d0d86 0x188c30e8349179e 0xe521eac6210c2e 0x29521ecce45093e))) (q (q (w 0x279a1f7c49f0caa 0xf540e48a9b07b2 0xd241c1805f1516 0x11fc33f8bd487ab) (w 0x91411f823b02ca 0x336a1eac34907aa 0xd2452a8bcf1aea 0x8fc0b28bdf0486)) (q (w 0x15bc43a43d9848a 0x20ac1e9887087f7 0xf6434189dd19ee 0x90c0b28bdf0282) (w 0x8fe10f8245047e 0x244c0e986171485 0x17c11f83830fce 0x62211fc3d50692)))))) (q (q (q (q (q (w 0x17c1ea823f0392 0x21a42e18066847f 0x149450981410ffe 0x6240b181f116ce) (w 0x350a033c34900be 0x17c4b881eb0cee 0x11ec54943d58692 0xd2402f8385070e)) (q (w 0x93c6a143d982c6 0xd2402f8b671c8a 0x2bd41238d7502be 0x2a6c1ec823f1a0a) (w 0x26a127c06707aa 0x44c5558037194e 0x7f4292837f1592 0x170c095815716d2))) (q (q (w 0x58c17c88191c8a 0x5041278a9b02be 0x19c1ea831507b2 0x2b1a089c05f0692) (w 0x21e442380c9033e 0x278443880ef01e2 0x219c3dc87b30e22 0xef435484e50142)) (q (w 0x14f44d4861f0b7a 0x149434781df0226 0x1d0c2c28b690bd2 0x31742bf85c30256) (w 0x39141f783950cee 0x57c0b182f91032 0x50412782c91536 0x19c1ea831507b2)))) (q (q (q (w 0x1e02033c05f0692 0x2f3c2be85130bba 0xd2402f867716d2 0x266a064c81900ce) (w 0x206435784e50b86 0x342c0d681a90a4a 0x284c0a0806702ca 0xd24064805f1852)) (q (w 0x3a52078c68301df 0x3be07880ef0536 0x2ce26080b30199 0x342a066c2f30551) (w 0x2cc066816512c6 0xc5c18a80cf0256 0x19c1a480f101de 0x21c427684ce8167))) (q (q (w 0x5045b385e91056 0xd246138c291426 0x324434881900be 0x594685824d043e) (w 0x2ce03380b3184e 0x21d44ee859b10d9 0x21a442f886110e2 0x32602f80b3047e)) (q (w 0x33633f827d0b69 0x322067c05f0e85 0x2432077c8670c2a 0x1e7c3a782b505b2) (w 0x21b40b8839f02ea 0x32442f806701de 0x8fc43480b31a36 0x2f3a064c0ed019e))))) (q (q (q (q (w 0x33e6bd8c870542 0x194c15983130b3d 0x35ec5e78a4304be 0x6c430986190592) (w 0xd2412683830346 0x7c2d587ac81df 0xb6430d8adf0a1e 0xd244ee80cf10ea)) (q (w 0x3bc0b280cd10e6 0x3b40a08d1b0e86 0x21a411f80b30192 0xe0a00fc06700be) (w 0x59400f8253088e 0x21a468d874301de 0x2cc033823f0692 0x7e07680c900be))) (q (q (w 0x15ba033c6130191 0x7c0a088751262 0x7e03380b31a36 0x289c4fe8053151d) (w 0x17c54982a51cd2 0xd2400f83850166 0x14e02f8a92803f 0x2032033c2f915e9)) (q (w 0x35ea059c81900be 0x1ffc6bd40c98692 0x33e32187b6819b 0x3b64358de90095) (w 0x11e42b9864713e5 0x3c633f8ee881df 0x21ca089c29b0705 0x20644c0417592e6)))) (q (q (q (w 0x67e4e285c312fe 0x217a0d1c81904dd 0x304c64a41ad9326 0x7f632d88728363) (w 0x101211fc72f10e5 0x9be3a7824f833e 0xe843b88c7f0581 0x256c0e284770e5a)) (q (w 0x67c02d87c507ce 0xaa637188728537 0x22e445882851165 0x219411c841c85f3) (w 0xc4e3378f228473 0x18fc1bfcf1b13bd 0x5041eac7331e46 0xfbe0cf8b0c87b3))) (q (q (w 0x255a203c19f0949 0x359c4774409833e 0x10666988a228827 0x1d625780751bb9) (w 0x15aa123c2471445 0x218c430826b1706 0x67c02f82f30dce 0x1b3456f80b08843)) (q (w 0x67c43883570d06 0x246416a815c8163 0xcc41818209036e 0x3d437c80b110ee) (w 0x1dc03c88470842 0x260c382835510ce 0x9ac02d84050fc6 0xa34373886319ee))))))))) (q (q (q (q (q (q (q (q (w 0xb560cf805f10c2 0x1f8c0bd80b110ed 0x219c438814119ee 0x2c60cf8155108e) (w 0x52400f85ff0361 0xb520a4c2f3057e 0x21cc10f82530162 0x28f44cd40b19446)) (q (w 0x6c60cf84fb137a 0x21ca15fc49510e5 0x9f4439427b84f6 0xb5632c887284fb) (w 0x21ca198c65d10e5 0x190c2c1435592ba 0xde60cf8378880b 0xa221b9c19f06e5))) (q (q (w 0x190c25142898c86 0x2860cf80a08843 0x21ca221c67710e5 0x67c34e44458cfa) (w 0x118e0cf869e888f 0x1a6a234c19f0d31 0x124c439446d833e 0x11ee32184a088df)) (q (w 0x21ca23fc49b10e5 0x67c31a44818caa 0x124e0cf8630890b 0x18ca24ac19f0d81) (w 0x67c051449b833e 0x12860cf86be8147 0x21ca140c28110e5 0x67c1ba42838506)))) (q (q (q (w 0x128e0cf863686eb 0x1602252ca6310e5 0x190c51a44af8c86 0x12ee0cf8ad0896b) (w 0x21ca260c19f1335 0x67c1e644cf957e 0x140e5528872879b 0x28fa1f1c19f07c5)) (q (w 0x190c5d5450f8c86 0x124624888728a27 0xfc2293c19f19ed 0x67c02d43f1833e) (w 0x10f60cf843c80b7 0x119a21fc19f087d 0x2acc4394467833e 0x14f60cf8c768a53))) (q (q (w 0x20922a7cc4d10e5 0x3364439456b833e 0x15f666e88728adf 0x21ca2c0c19f19a1) (w 0x190c3f245838e8e 0x167e39c88728b37 0x21ca2d5ca1910e5 0x67c26840318062)) (q (w 0x16d6675887289a3 0x1dfa2dec6430f81 0x67c28545c38c86 0x172667388728a17) (w 0x21ca286c19f0a19 0x67c2a845cd936e 0x17766cc88728aa3 0x21ca2fdcd9710e5))))) (q (q (q (q (w 0x67c4b7460793aa 0x18ce32186868c63 0x21ca31ac6431b15 0x252443946379b52) (w 0x194e3218c868c8f 0x21ca32ac64314d5 0x172c439465998ae 0xf2e1e588728b97)) (q (w 0x2e32030c06110e5 0xf3c439465b833e 0x45e0cf8116879f 0x21ca2f1c19f0bc5) (w 0x1c8c439465d9c8a 0x19f673788728cef 0x39d233fcb1f10e5 0x190c7334683833e))) (q (q (w 0x18060cf86008d0f 0x18e20adc19f02b5 0x67c3284639833e 0x1a5e0cf891a8ca3) (w 0x195a34cc19f13d1 0x67c11a4657833e 0x157e0cf855e846b 0x1c5a34dc6431851)) (q (w 0x67c39a469d833e 0x1a9e32187528d3f 0x1d62354c6430ffd 0x190c2ca46bf833e) (w 0x1b060cf87648b2b 0x1e2a361c19f1989 0x67c3cd46dd833e 0x1b8e47e88728dbf)))) (q (q (q (w 0xf72373c19f0e61 0x190c35d43dd8c86 0x95612a88728d77 0x1cda000c00110e5) (w 0x67c4e446fb833e 0x1c4646588728dff 0x21ca145c28b10e5 0x3b14439407380e6)) (q (w 0x1c663218be68e2f 0x205a391c19f125d 0x32c43947278c86 0x1cb654c88728197) (w 0x20ba397c6431225 0xe544394731833e 0x1cd64e08872872b 0x1eea1fec64307f9))) (q (q (w 0x67c74f4737833e 0x1cfe0cf8a488e73 0x1d123a3c19f12b5 0xe6c4394745833e) (w 0x1d4e0cf87928737 0x63a0f7c19f03dd 0x67c03e418f8c86 0xae015887280fb)) (q (w 0x40a028c64300a1 0x67c1be41038c86 0x1d663218be886fb 0x243a3b2c6431901) (w 0x67c3fd47718c86 0x8e01188728eff 0x6222f3c19f0bcd 0x190c05c41898c86)))))) (q (q (q (q (q (w 0x132e32184ca8173 0x21ca0fdc1fb10e5 0x3a64439460d8c1a 0x100e20188728f03) (w 0x21ca2adc19f0ab5 0x17c443946e18dc2 0xd7e1af88728be3 0x24e23c2c19f104d)) (q (w 0x67c3444787833e 0x1e2e0cf88388d13 0x26f23c9c19f174d 0x1b5c439479b833e) (w 0x183e0cf860e8daf 0x21ca023c19f008d 0x67c14341d583aa 0xa760cf829c850f))) (q (q (w 0x146a0dec19f0379 0x1c0c439451b833e 0x4c60cf81308e07 0x21ca3c1c78310e5) (w 0x67c36443bf877e 0xba60cf82e88d93 0x20a034c19f00d1 0x190c0244083833e)) (q (w 0xce0cf80328093 0x21ca376c6ed10e5 0x67c09e479f9562 0x2260cf8088827b) (w 0x21ca3d3c64312d9 0x67c3864095812a 0x53e0cf814e8e1b 0x21ca031c06310e5)))) (q (q (q (w 0x67c0c647738ee6 0x6560cf8194831b 0x99a3abc19f0ead 0x67c1604267833e) (w 0xeae0cf83aa8583 0x290a0cfc19f07a5 0x190c06643d38c86 0x3c60788872819b)) (q (w 0x22b2058c6430161 0xc621efc8af07be 0x20422e4c5c90356 0xafc40e46438a4e) (w 0x1ec6331846c8f57 0x18c23dbc2d10f0d 0x38a23dcc8a908b2 0x23043ddc43f0aea))) (q (q (w 0x37842e847c1917e 0x1f0e21f87d70e8a 0x1f66450850b113d 0x1f6e43889310909) (w 0x21b443789d90e29 0x1f862d18d408fbb 0x4d624281350935 0x22122aec1610ab9)) (q (w 0x1f96450889f1dc6 0x40a3f3c5250981 0x221a3f4c88704d6 0x1ff472047f59dc6) (w 0x22bc3fa88b08ff7 0x1ffe135878a8feb 0x1302405c31f0bc5 0x160463648138296))))) (q (q (q (q (w 0x20563cc805a8b03 0x97c1984817991e 0x209e1938786904b 0x28241bb82351d55) (w 0x13ac42d88b71086 0xf5c29384c10ec2 0x21d427584c09053 0x1514292824b07ae)) (q (w 0x1164116867a905b 0x182e46388430c16 0x353c3e4879d0341 0x182c23986410b42) (w 0x19c463839f116e 0x57c0b1888311d6 0x185c30a82ab10d2 0x2032033c6050c26))) (q (q (w 0x310c2c6460b8556 0x16c0a287c508a2 0x217c0b88525073e 0x130233dc6050c2e) (w 0x22ba195c4eb0656 0xcac33d88531026 0x184c033860b09d6 0x1494434882d0c2a)) (q (w 0x1bfa033c9a90a8a 0xf5c43282d1133a 0x190412f821f0496 0xf2c18480d10492) (w 0x19c15f8a69079e 0x181415589a916c2 0x1472033c5410a8a 0x62124c5cb04aa)))) (q (q (q (w 0x21a41f882d30b0e 0x21a4275805b0f32 0x1ba403c86ee8033 0x6f4375814306ea) (w 0x37c445b88a5141e 0x216c47988c711d6 0x1d3c39d876b0556 0x217c4348019049e)) (q (w 0x92423c82bf0c2e 0x24a430a861116c2 0x29f4330835b063e 0x19c36882ab1afe) (w 0x1a5c43240198c0a 0x62124c31f00cf 0x326432040198c26 0x15040f98b890b76))) (q (q (w 0x640fd84430d8a 0xb2404440198c0a 0x27fc0fa86af1066 0x114422c86410496) (w 0x16ec0af81630c62 0x534044c24f0ed6 0x1aa430285251352 0x139405041f58032)) (q (w 0x149c3d6852503ea 0x7d62398c488143 0x16ec0fa83d70141 0x2862a286051352) (w 0x193407984790ea9 0x217c3f2826b0d3a 0xaac2d085bb0c2e 0x16c4f587c50cc2))))))) (q (q (q (q (q (q (w 0xc7c53e86130c22 0x2846bf86050da2 0x45c13f432b8032 0xaac13587e906ee) (w 0x20c411685e28797 0xf5c42f83cb112e 0xcac320839d0c2e 0x1a04308824f0ed6)) (q (w 0xc7c30981f30cc2 0x1b444948d7f14fa 0x6435486050142 0x85c0a587868143) (w 0x23920a5c8971092 0x45c50b88b110ba 0x1c140a5826b0606 0x184442f824f0e9e))) (q (q (w 0xc7c35482ab0c2e 0x284319836106a2 0x216a00cc6130032 0x18ca050c8b70286) (w 0xd44067414386c2 0x346c3a0414b82c6 0xf2e27583f08657 0x15345648471028d)) (q (w 0x19841e58868879f 0xf2e30286cd10ea 0xf2c1b0835b0655 0x13ec3a0432b8032) (w 0x641ad83610142 0x1b4430a80008143 0xcac05086050c66 0x271c52e40a18032)))) (q (q (q (w 0x1f52050c0a10282 0x7d2195c0a11032 0x2e6c494435b8b76 0x34cc1e5c60506b6) (w 0x28605088190656 0x53440c86050111 0x24a429280a11736 0x53627284c08113)) (q (w 0x28449485250112 0xcae241877e8113 0x6c20a1c0890285 0x21a2239c0a106c2) (w 0x231c00085a11a9e 0xcfa0fac61503ea 0x8b411a82cb0ec6 0x7d439c88430d32))) (q (q (w 0x16c3b5873b0f8a 0x23cc47584c3049e 0x185c42f8473116e 0x640ef82ab0d62) (w 0x1c0c044811b0142 0xd8430281430da2 0x24cc21f40898c26 0x2cc30880888287)) (q (w 0x2ce15589c28113 0x1ff43e789a51c81 0xb2c167871b0dfa 0x35c410282e883eb) (w 0x185430b889910be 0x1e1c18f86d10a4a 0x228444e81f519fa 0x18140ef86b10c4e))))) (q (q (q (q (w 0x16c4f587c50142 0x8d600c843f0fae 0x5c41b0c2271cfd 0x189c67e861710be) (w 0x7d402d87c503be 0x1b34330864b04c6 0x1ac4313823506a2 0x1f14050860503be)) (q (w 0x230211ac05b13d6 0x127469144738c2a 0x9fc2dd849d8d42 0xa1c0da88690ca2) (w 0x5c423984330312 0x1494330868110be 0xd4436886cd0c2e 0x8d42ba874b11b6))) (q (q (w 0x184434786050556 0x6d434d42358032 0x22a213fc8b11ae2 0xd442ba827f0c2a) (w 0x8d445688971162 0x1f5c0b182ab0c22 0x8d600c80b3087e 0x85c18f8787112d)) (q (w 0x52e30286330296 0xa1c320849d10d1 0x20ec30a835b073a 0x149446c851b0dba) (w 0x1b3434086610da2 0x217c16883510c0a 0x8d444f88af0c2e 0x2cc05082ab0296)))) (q (q (q (w 0xc9434e414b8032 0x8d66608853115e 0x3ec30889e503e9 0xc9439b8a4105a6) (w 0x2840ef86b10c4e 0x1f1412787050ed6 0x52c11a805b13d6 0x9fe00c80890166)) (q (w 0x184436686610fd1 0x22b407d869d063e 0x2cc30282ab04fe 0x215213fc14b0032) (w 0x18441dc42878aea 0xee630286cd0cc2 0x1844169828703e9 0x212c1dc831f0f0e))) (q (q (w 0x1f144f5823504fe 0x189c0a5826b00b6 0x22405081df0d62 0x22b20a5c0190166) (w 0x3ec47041dd83ba 0x52e309814a81f7 0x8fa07dc0fb10b5 0x7d65b084c109ca)) (q (w 0x8d60fd85250886 0x8d407d82d30f0d 0x28400c82ab03ba 0xbf40a580b30112) (w 0x2334508878681f7 0x185c42f86110d92 0x3ee07d80b30142 0x149422182fd03e9)))))) (q (q (q (q (q (w 0x28415580fb03f6 0x92c1e740fb8296 0xd4436888330a52 0x57c44b87ef0f72) (w 0x7765b086150c0a 0x1534587821f0bc5 0x7d656485290b8a 0x7d46bf82170f0d)) (q (w 0xaac3098b6103ba 0x224050801902be 0x3ee07d814b0166 0x8d20eec82910d1) (w 0xaac07d86c506a2 0x2860a580a10c0a 0x77c30a800103b9 0x92c10f840b0a4a))) (q (q (w 0x153421281470166 0x2b240af86cd097e 0x1b1404486d10032 0x52c30280a1063e) (w 0xacc00982b08033 0x1ccc1ae85548027 0x592044c3590282 0x1ae40d482a50c7e)) (q (w 0xd740a08387070a 0x186c00040a18112 0x3ee27585048167 0x3ec43a871716e1) (w 0xe1416480b310d2 0x21b41ae85450282 0x217a059c8710c32 0xada0a3c35d06f6)))) (q (q (q (w 0x1d3c0b8891901ce 0x165a073c26b049e 0xeb428984e51606 0xe5c29280e710da) (w 0x120c07240e790e2 0x21ac43180e710d2 0x39a2072c4090f3a 0xe143978a130bb6)) (q (w 0x284059814701ca 0x17c43080890282 0xd742a485450a8e 0x2ce1b783008143) (w 0x39639980a106b1 0xc2412a80bb00c1 0x198441240e78b06 0x52e35284b4828f))) (q (q (w 0x4e414f80b50511 0xb4c1ba40b5862e 0x7d641a840883bb 0x85e19d88091171) (w 0x1eea11ac6431a69 0x149436a423f8bd6 0x12606e804884ab 0x343a13fc52515ad)) (q (w 0x61a143c0090036 0x208c143829f902a 0x21a405e847901a2 0x21d4275829e850f) (w 0x187c380429f90d2 0x21d432f81788567 0xd6443288710566 0x13541c984b700be))))) (q (q (q (q (w 0x33c20bcc615050e 0xace4328871045e 0x21dc33b82bb0b99 0x15fc311885f0b52) (w 0x17c432861f0dbe 0x1cb4431861510e2 0x100402b80550842 0x5e402f835907fe)) (q (w 0x2f426a881b0012 0xb6c09e4055850e 0x20ac30d886f083a 0xacc438835910ca) (w 0x188c42f805f0c2a 0x1fc4a1844e827b 0x5e402a813d0567 0x135440d84d90012))) (q (q (w 0x225a02ac0bd050e 0xdda09ec8a312fa 0xcec44b41799102 0x11940604217842e) (w 0xa1e437882b10e2 0x1f6a15dc0550115 0x84004433b9b76 0x168412e4021817a)) (q (w 0x101c2ba817104bb 0xbbc4388dbb10da 0x250c42f886f10c2 0x84227862308a2) (w 0x15423c80d10c3e 0x185430d82bf09aa 0x8615d84d9091e 0x15d40b8825d10e9)))) (q (q (q (w 0x36ec43682df080e 0x21bc41588711262 0x187c29387e310c2 0x84159862310be) (w 0x15423c80d10c2a 0xafc24784d909aa 0x218a010c61b0576 0x175413581b50eb2)) (q (w 0x27644f587d30c9e 0x21bc436805b087a 0xf8428c861f10c2 0x2f423c82bf0042) (w 0x8630d82bb00aa 0x1984211848d10ed 0x21d402886ad0cee 0x5c415a82c905b2))) (q (q (w 0x2f4068862310be 0x93c3a7886f09aa 0x8402a886110da 0x1854438861b0576) (w 0x265c1c440218c3e 0x29943f68ae880a3 0x1d403840bd88ca 0xcb2038c651049e)) (q (w 0x3d408b86ef0652 0x5bc3ff826b01f2 0x35472a407582d2 0x1cfc455850881eb) (w 0x19611e806481f3 0x1e1c2f184b11c29 0x5d212ec6bd046a 0x1e7412f818708f2)))))))) (q (q (q (q (q (q (w 0x5d606a8409079a 0x1bb20c3cb5506e9 0x21d415dc4e50a4a 0x9bc15842df8c62) (w 0x319412f821d02ce 0x2dc40e48ddb062a 0x218412183830592 0x11a177cdc900be)) (q (w 0x1a6c085812b03f6 0x2dc40ab81c91536 0x17c1c1838705e6 0x4ae1778dc90626) (w 0x15b40b2814910ed 0x21bc095821f0476 0x363430b861d10e2 0xbbc41584591b92))) (q (q (w 0x4ae431862310ce 0x21dc2ce861d10dd 0x149c0cf42ef90e2 0x24c441582ef1e46) (w 0x87c122824310e2 0x18844a8419f90c6 0x1f8c30b8871152a 0x7fa177c61d0a4e)) (q (w 0x9e0b182eb004e 0xeba179c4d313f1 0x304a189cb470042 0xca622186ed181a) (w 0x3042013c0270395 0x1dfc1e688170cc2 0xca600083288397 0x25c3ca81530f0d)))) (q (q (q (w 0x59416481a9035e 0xd3c4c380230c6e 0xc7c094812d0696 0x8f463340978c8e) (w 0x16242c9864e8253 0x54e22980a2825b 0x76a0d4c2d910e9 0x2014072805f141a)) (q (w 0x2ee429384c110ca 0x6be29288751542 0x2f220edc4fb0981 0x209a11ec4dd0972) (w 0x89c5cf432d85a2 0x1bba0f3c1e7045e 0xcaa03bc07900ee 0x118a03cc2910532))) (q (q (w 0x1d5c43a42998b46 0xb841e082c08657 0x361460b42c18ac6 0x65c05542e182ca) (w 0x1dac382837706ea 0x65e12c86a68157 0x23ba1a5c56911f1 0xdc4059434f8aea)) (q (w 0x3d60b880f48167 0x1cb21b7cc9f049d 0xce44014097812e 0xfc40a383cc875b) (w 0x52e152814a828f 0x2a22045c05f0115 0xd5c0d142a580be 0xd5e02f85bc8347))))) (q (q (q (q (w 0x3321d7c05f0bb1 0x85c38340cd8692 0x345c13d84310f6a 0x187c30d87c704be) (w 0xc438843d131a 0x145402a84330056 0x217c02f81090faa 0x15421dcc6150c46)) (q (w 0x20ac4318847045a 0x8b642f87d510ca 0x188c04d81eb03ad 0xacc02e83d100b2) (w 0xffc03f89430c36 0x1b7c65b82c480bb 0x1f1c68b8cfd0592 0xc30f8623154e))) (q (q (w 0x1e541ac861500aa 0x148c237805d00be 0x176219802b07fe 0xac02f80850459) (w 0x7e402c40858866 0x9ec2d68971128e 0x187c31187c71a2e 0xac02f80030c36)) (q (w 0xffc29180550866 0x1fc04240558c2a 0xe4402e855300aa 0xffc28f852308de) (w 0x1d8448e82b880ab 0x1b403f888102f2 0x113c30f83ba80bb 0x188c10b861b00ba)))) (q (q (q (w 0x15430385610a22 0x1294219802b0006 0xffc3ca83590c2a 0xe5436f405580be) (w 0x185430f857f0aa6 0x4441c883930c36 0x1541dc80070212 0x228202ec4330056)) (q (w 0x225c45188a7022a 0x22e41fc88fa810b 0x1d443b088110942 0x198412f8085060a) (w 0x185442f82d513e6 0x3cc30d86230afe 0x1c08885250faa 0xffc02e8a31042e))) (q (q (w 0x10cc015805f0772 0x15630f80550212 0x188c42f8615013d 0x17c432805f042e) (w 0x167202ec05f0faa 0x842cd408588a2 0xffc00380030a46 0x44630f809f80aa)) (q (w 0x188c30f8109013d 0x1e14432405d80ba 0x13436f409f9a66 0x27c18f8319039a) (w 0x1c9c36f404d80be 0x13415983a905e6 0x187c01080030f8e 0x147c59d848f0c2a)))))) (q (q (q (q (q (w 0x17435d810f07fe 0x1b7a026c62300aa 0x187c30a84e11826 0x264415180210cd2) (w 0xffc35d810f1676 0x444026c04d00aa 0x211c11786d880ab 0x1854438886510c6)) (q (w 0x17c42f80550212 0x18c2026c623009a 0x149430a80559262 0x3bc202ec3ff0a3e) (w 0x21c44378dbb1262 0x176791805c813f 0x11e43a181f510d1 0x4461ff851e8213))) (q (q (w 0x57c0f580371575 0x2854216805903ae 0xc088853f1352 0x186c311805d07fe) (w 0x23b42ad8630806f 0x15a44794059912a 0x93c39d8059046a 0x23ea02cc05b0f8a)) (q (w 0x244202cc0590696 0x13043a686310ab6 0xc5c12f864f0b2a 0x1d640da8059063e) (w 0x93c39d8525000e 0x1ccc02d89eb0f8a 0x26a422782f30e4e 0x147c28885610c3e)))) (q (q (q (w 0xc49b8479006e 0x185442f804d07fe 0x132a001c6230c36 0xc1c982b30752) (w 0xe02e83ff000e 0x12941cc804d0211 0xc291846f0566 0x3c8a001c3ff00ba)) (q (w 0x138201bc00300fe 0x147c292844d029a 0x841ff80370006 0x1b9a001c3ff0a46) (w 0x21a401b874309da 0xe1ff8003009a 0xde4238a3710ed 0x1e441d1800d0305))) (q (q (w 0x8ac43486f5151a 0xa4413481e50f3a 0x102437d865101ce 0x5c43ff84670d92) (w 0x21b44318871037e 0x15fc283886110de 0x13401d861b0c2a 0x43c079862310be)) (q (w 0x39a001c61f0006 0x25ac4e9403b83aa 0x50c6a0404d8a0a 0x116c24b8a0880b3) (w 0xa202ec0d7098e 0x1e6c1e684090c8a 0x1bd2014c2d901aa 0x178c67e833905c6))))) (q (q (q (q (w 0x1fe29387611996 0xc12084c3eb0385 0x207a088c3030086 0x231a08ac7350dae) (w 0x2fd424a414385b2 0xdb4181414d88a2 0x93c4c187051ba2 0x1eea0bcc26b00b6)) (q (w 0x168c43c418384ce 0xe7c3b784088387 0x75e5058874839b 0xb2427285a10fd5) (w 0x33f42b3840704ae 0xf2440741eb8a4e 0xddc1bc841f052a 0x291a0fcc7610f5a))) (q (q (w 0x1f8c423848512ee 0x18c429385250a5a 0x85e358887115be 0x18c20c0c18103b5) (w 0x1e3c2298275081e 0x7a40fc41db8812 0x1b3a0f4c4a3090a 0x6bc3308a0d12ee)) (q (w 0x2a8416c879b06c6 0x54402f886110ea 0x5461ac873307b2 0x25dc0728a3b0f35) (w 0x1ccc1b4836310ee 0x6be02f886105b2 0x504050835f0db5 0x21d455081af0e66)))) (q (q (q (w 0x21b42be871083f3 0x3441fb8bc9047a 0xcc40a3825f0bee 0x93c3a78861057e) (w 0x269c5d88ade828f 0x1eb433081470846 0xdec0fc85270f36 0x6bc16c8f230282)) (q (w 0x17c43088751542 0x108c177814683f3 0x219c3cd8b030cc2 0x218443a82d91542) (w 0x185c0a3422d90e2 0x5344d3414780be 0x19842d081470846 0x1b0411687ad1022))) (q (w 0x33a412685270f36 0x7e418f835d12ee 0x21d455082d9035e 0x21841b48f230e66) (w 0x1414679414780be 0xb64550861f10da 0x17c430814710ea 0x28f))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995415378846400626),(1,14698537099),(5,963884132261617799),(9,767611684168065468537604784168),(12,139104395567159),(13,136903090692231),(14,9297667955645594591264),(15,139102583791803),(16,14161666199),(17,842273745229897842),(18,1121499123834839191),(19,1121499123834781831),(20,544998782736719927),(21,102816619053134),(23,82209907568657338397237255),(24,9187577556224219463794),(25,113648325319807451179917368),(26,126456119214201),(27,138548934737952),(28,9335043359741347110944),(29,8338914727844826472562),(35,138553095487520),(36,7932937721842857205875),(37,12766200854575686836250),(38,886430053425704782943010357286),(39,1117024661868503072),(40,93698872256067711965380630),(41,1116998823077904544),(42,131951059763232),(44,517972787999858726),(45,420),(46,826972057051852366034575482903),(47,1581239),(48,986406526230118514),(49,8338910223695779127410),(50,8707705472140105195665),(51,1116998272918454304),(52,4612194975767178207264),(55,12618608887587232473170),(56,69520835506133846121111594),(57,6936818041063652671602),(58,34760565182894980355907613),(59,1751943688910684175),(60,517963990765641781),(62,193519885615136),(63,14315236417676849315872),(65,4464621016580431929376),(66,941321049181347888),(67,193530690240544),(68,16980516897),(69,14362878103),(72,37783101309046414865981457),(73,128657490829387),(74,76171477238713925323776114),(75,842273747042017394),(76,34155401386890355515187232),(78,16643653664),(79,13577938677313427341359),(80,1139532214712901665),(81,193520221159456),(85,8782565628357388804040473824280608),(86,76473708774696121416556731),(88,616556406365087991601199177743),(89,6369444173129997105282663248683041),(90,544750443698991235197847158899),(92,5111761502069724527681246530519088),(94,37783101309053011197427729),(96,1135039054674198608),(98,139104932995244),(99,68725584298016),(100,76473192036149335736828076),(101,76473745650164368942637170),(102,626470506292979724547169566835),(103,9335169523759611019379),(111,1558295503815794717),(112,1085473625619013777),(113,1657386792527913033),(114,16980353057),(115,8338914727845095194738),(117,139104395862189),(118,104580717454789898616406075),(119,97863179329587),(120,9335133493863415980146),(122,11437526317885521584175),(123,13651113095330943262770),(124,35560581160132737431351177525290721302),(125,544997684231725112),(127,1824007880823758854),(128,15533194368767754649647),(129,70730646814484620961644594),(131,1139531115805499549),(132,13355924648407215857675),(136,1414163272303001611),(137,869298094323687600),(138,626472924366146531821647741042),(139,481918149437308975),(140,626472924402940925382088851629),(146,138555109883936),(147,12765628834750780792858),(148,6457139642003507781767),(149,136902151102522),(150,61484056442545548688442607980019204146),(151,1117024662808395808),(152,35737282355232),(153,544971292731113504),(154,7464223873909382567510261274902572),(155,562985691509047338),(157,12618117938602933084182),(158,72542633564303475236790304),(159,164378196393990),(161,1117005962520502327),(162,66526628208720),(163,136353871831073),(164,9335174029558597247157),(165,134704738541683),(167,5906227217),(168,942113),(169,1585317651671523360),(172,4132543599405718667321),(173,111234457600773039487164461),(174,222104838832168),(182,13208413748962376736809),(185,33798608172834084745915700856586253414964740284426),(186,76473745082632744527659063),(187,16322417233370934451429382),(188,34759015656392788417978390),(189,563012081130143773),(190,12766200854579914702939),(191,788223404620783751),(192,9334597485234819104800),(193,307043890308155370335036063782),(195,123624471534788698534379552),(196,9334894774494520754291),(197,616564265785070719723181252782),(198,50033148305437),(199,72544293987523164351414387),(202,2454429078053575525455006456414240),(203,623996742055949712130306867288),(205,35737819283488),(207,106114751782970),(208,188022327394359),(209,1139547610627449013),(210,109412029908202684592807978),(211,111830250518345513156714546),(212,16643465271),(213,842269349062525062),(214,9187347846801613226030),(216,1139514067938369568),(222,3800385095994014294027),(225,13577348635934797389903),(229,616528899539132577154924429334),(230,463918595677175822),(234,1017931725836279922),(235,206724829970487),(237,43435876941838),(238,11806461178467179749408),(243,37480722140570882396266543),(244,560846487607681651635434110033070532198432),(245,4169324492063620071456),(246,1139547609620979900),(247,1585333595462623264),(250,47834259308566),(253,1139547609687761010),(254,134155586650226),(255,1121499123901980838),(262,7708211984171665776226566818062434),(265,72544183235002227500482592),(266,1558295504352788506),(267,76473413455572231197687840),(284,1080969473349320736),(287,4612203994514123972650),(288,130304208887976),(291,7600927850414807048207),(292,1116998273389215776),(295,432),(296,132503232192657),(298,1139544861982556253),(300,9150666030035837517881),(301,34156139256653304165687328),(302,309521281802300121991927529504),(306,563012083009577008),(307,2515303550009019421672902249234470),(311,311),(313,777500097263769103972054827067),(314,1504246261309063182),(316,828762948898177171),(318,102816485367922),(319,1585388572453232672),(320,102816619585650),(321,100617327632498),(322,4612231017211802509372),(323,1135039063197352040),(324,819754100241612915),(325,990912328974811250),(332,13872496541113814548536),(333,1193230080741448620356065272052773300587347978),(334,702611573675876394),(335,136353803812886),(337,1139531116678127770),(338,869296994677686418),(340,8486470661086043594866),(349,1139547602573566041),(350,1139540462862344349),(351,120410953375858),(352,14315155337492139024463),(353,896306371617738378730550288463),(355,1121499123834757255),(367,9334592995930453704736),(368,9334894775044209459368),(370,9335174026812032729202),(371,37783101309046964621672477),(372,34760565381073707878440974),(374,12322934004626561294350),(379,72544183090809514660061227),(380,623994323982949520452337795132),(381,1139531114798792861),(384,6369444173129812637842476311650351),(388,1017933926738837618),(393,127008090284239),(404,76473745654661374050680946),(405,136345280970784),(406,562985691509088288),(413,1657456613932236847),(415,37478951172067865624117276),(423,8855491060922825105507),(426,842271545871089778),(427,7121285479051029528691),(428,1572897),(429,9187564045973415370897),(432,487304290122605574295806762269036482232358),(433,563016481593032760),(434,9150666037728257966112),(439,30790016876566),(441,1441187618913452080),(442,1441187618913452064),(444,1441187618644951072),(446,1135024764311175200),(447,9187347838004177903761),(448,8855473083357954695207),(454,1585335794216992797),(455,220457719136328),(458,1139547610090717298),(461,132503701987442),(462,132505379938449),(469,66499000275189672045895722),(470,2535600813684069037527286506037300),(471,1116998823010779309),(473,4464621029225755238432),(475,1135012669683376192),(479,869297544567668850),(483,8486470650642897944723),(485,9335174030107010637969),(486,30790016974870),(489,626472622134709627167687671923),(490,136902150979617),(491,10470162465),(492,16711688225),(493,131954281414705),(494,9335169526510470668403),(495,7342801794834034060705374474338346),(497,66526292402226),(500,4169450606598894059600),(503,11806425149670160793647),(504,66528238829624),(506,11806479192865622130720),(508,11806425149670160719904),(509,136345348079648),(510,1103481976277581939),(513,8670960626972531286130),(514,15705333875),(515,62129386946608),(516,428),(518,1630361895557537869),(521,9150666053128802877545),(522,34759827421229969580310534),(523,1612345298024603689),(524,7600927852064342925327),(527,1585329197147611168),(529,16913219677),(531,1053963273782313099),(532,1855545174051389472),(535,8634062628076712550547),(541,12322906976431257542726),(542,416),(543,424),(544,827043686533867342118183862342),(545,139104933027954),(546,139104664330354),(547,1693419988130136120),(548,827042477460455760500823244872),(549,13651113095330338922551),(559,136347025793056),(564,1693419988130267224),(565,1974318),(566,1693419988130267192),(570,13577366650333239771216),(571,17531121683048928624328710),(573,963886882650996851),(574,1139544862318100653),(575,120410684416114),(576,134704335839346),(578,1657386792527724592),(580,846853145309220565352855535686),(581,34457559077345613054541842),(582,563013732679901276),(584,1139534964968824946),(585,1657386792527921232),(586,1711436585126035516),(587,1504253408134668358),(588,136355549659168),(589,1657386792527921200),(591,121510397894811),(596,1873559573567758368),(599,15436898419),(601,68725382578205),(605,3247018814125625311254),(606,544997684231667760),(608,6174736416),(614,6774587278111916776881606179225670),(615,1017928977057505394),(616,5906235424),(619,4612231016111619637327),(623,9150512907648506642489),(633,27381145676),(634,4464621020978478514208),(638,986391134678147211),(641,1139547610761887858),(642,544997684231733304),(645,517972787932479526),(646,63779392733266),(647,9335169523761758765171),(651,111225787599529898595065903),(656,990912328102002771),(659,413),(660,124259646742642),(663,563016481593196636),(665,224306613780509),(669,37480131907821365445066780),(670,7707625170669437038695704552898632),(677,4362526768),(679,9335174018015335997554),(683,1892398),(684,544999334170386520),(686,9335174029561080242357),(687,34760565381070958293868591),(691,62128313196576),(693,4243215057748501389391),(695,124259378307186),(696,309519165923766793322409361440),(699,61479310120983581885907971940762877992),(704,123624471480745503207333920),(714,7505115550093174195750185911320626),(715,1892430),(716,66526628151328),(719,1017933926738862194),(724,4612194960923368480800),(725,9335174021861613166706),(728,34156139315207796238442528),(730,1121520564580032626),(732,8855473096552094556231),(735,105565331071033),(737,6899902034917157068915),(740,6936818041062712983666),(741,8338874179505261527154),(742,1139547610090455154),(750,986407080079450226),(751,130305953980587),(753,35738154827808),(755,14020088509751536082989),(760,1139531664957284466),(762,1657393389933232205),(763,972895731106365619),(764,100616656707630),(765,1099002568590942322),(766,1035927976699158551),(768,50033148035101),(769,1080977173152145472),(772,6774587279018832520536411041497158),(774,1139547605325471858),(775,15054128499941211496480),(792,6174670880),(793,9335169526508390031475),(794,9298239943588489093232),(796,517972787932512298),(798,9187460452737296728210),(803,846779546565165170),(808,26391433527334),(809,626472622134709627167352127603),(810,9298280536463375671411),(811,463901001410535438),(812,1121511768487010418),(813,409871001766641678),(814,1139547609687883890),(815,16643530809),(823,102816082436129),(824,15053083660431359901748),(828,1080969473349353504),(830,9335174000970690699378),(831,1121520564311597170),(833,931043344219167655751412285492),(835,623997044287575753677247668339),(836,963870383936430159),(837,6936818045462168944774),(845,6936818044912748806259),(846,517946946456313882),(847,37481165033591828967522336),(849,1085473625686311072),(852,1139543209829310579),(859,139102986346675),(863,106394770402113085169074208),(864,66527433523256),(865,14020088505352482938909),(866,1139547610761625714),(867,12322906976431257542670),(868,481918149437284378),(869,886401642377635721902182555727),(873,76473708738656327737770163),(879,136355549855927),(880,8154429267762761384050),(881,1017933924591100018),(882,9298280541962477576307),(883,66196141802109452939427862),(884,960732746783178471124440047654),(885,11437373171306787553299),(886,1139547609688113266),(887,213856219643910),(888,4464621008333423632416),(889,216055242899462),(890,213308745809960),(891,34456636623030742931537938),(892,222652312666118),(893,463901001343385614),(894,224853617901608),(896,9187577558973267247304),(898,3547451),(899,508942496047685664),(901,3514641),(902,37782879758955350617096239),(903,216057524879400),(905,13577312604387052888111),(906,13355929156955920621615),(908,851280397144834163),(909,220455571390504),(910,216059672625224),(911,3187043),(912,3187015),(913,1053962173397303378),(914,162181455118376),(916,3350823),(917,3186987),(918,842273747041992818),(920,1072075721242671580855396352014),(921,1277985),(922,1139547610493419634),(925,3547439),(926,3186995),(929,14362787863),(930,486447589735653418),(931,58830449360938),(932,1914056233065988110),(933,8634112156672665083962),(935,3547447),(937,3948067152569081397327),(939,66526292607008),(941,108202661326189092844003375),(943,136355885244595),(945,91277847448039477437923375),(946,981904029939548275),(947,8634062628076712738963),(949,3547457),(950,3219787),(952,8634112159971267207218),(953,986406525491798130),(954,222656742391880),(955,11806479192865622130736),(956,224306009833544),(957,68725584363552),(959,63779392602162),(960,9335174016363585175666),(961,9335174019114646044786),(963,35738154893344),(964,1504264403250921486),(965,481917599077490714),(966,3481935),(967,3514703),(969,14020088509751939129436),(971,1499169),(972,3449175),(974,3514711),(975,986407080079573106),(976,13356005721448725102666),(977,3416411),(978,3514715),(979,950359589014364275),(980,869295894763380881),(981,70730241089747271422132338),(984,13872514559911175979064),(987,35738154885152),(989,517973337956999210),(991,4237642543515028428393852329292736487647207468),(992,70730646877534465519370282),(993,69521277926230652866912298),(994,3449191),(1000,3383659),(1001,3416427),(1002,12886179873),(1003,3481963),(1004,70730646787462470421659686),(1005,1657456613932236848),(1006,109416420787241579843117103),(1008,108203325485551235583762470),(1010,7261682063565781206096727329161263),(1011,14831779872),(1016,9335151499467107565724),(1017,3416435),(1018,7261682063566002567025611843829807),(1019,164380478373928),(1020,1139531116342124698),(1021,990463861641951598581708652594),(1023,4243233054552609906714),(1025,36573880323514957748928556),(1027,891425033308082321392344514600),(1029,103908211294240),(1034,343),(1036,139104932995265),(1038,8634062630277010899082),(1040,8080516178031825715357),(1056,869290946961080477),(1064,138553096110173),(1068,106114953125934),(1084,1657386792527921231),(1086,3506368),(1087,792354169325373897480312578080),(1131,136352328237113),(1137,6899911046515867697290),(1151,69291121041790809157195973726378098714),(1155,14832836817),(1156,3383655),(1157,8486340029205837258813),(1158,139104395559032),(1164,11437499272096421175334),(1167,1139513521673158810),(1168,13872496542763753201752),(1169,75264635318065312367788238),(1171,75264635367604908268863694),(1173,11142887295272188502030),(1176,16107307089),(1177,3481959),(1178,139104932995253),(1181,869297544165040273),(1186,11142297321521979711530),(1189,11806425149669892284448),(1196,1121502422705283248),(1199,11437526296992653131814),(1202,14020088512500382261301),(1203,12987070839973460172832),(1211,103914385932352),(1212,3514721),(1214,508942495779250208),(1217,3449143),(1220,34456525915544702910005271),(1221,562985691509030944),(1224,1139531116141191322),(1226,3481903),(1228,3383607),(1233,1139540460647653546),(1236,139103053766856),(1238,3416445),(1240,869297544769192109),(1241,1139516821147631770),(1244,3383631),(1245,11806425149669825175584),(1260,128650578813027),(1264,3481969),(1265,11585118260682304167978),(1267,136351858475181),(1269,3449203),(1273,124258908258418),(1275,8486484158686758821927),(1278,102816753819802),(1280,8633918497494601515146),(1282,1918659564040838266886),(1283,32340684347767820887670790),(1285,206716307144759),(1286,138555109056627),(1287,11142315338119445266446),(1288,9150639008432972570679),(1289,869298094256513184),(1293,13208332681418425950255),(1294,79170139185167),(1295,1711436585663037469),(1297,113259361722383),(1300,139102985822269),(1301,131957099831405),(1305,986406529451647123),(1307,68724845707293),(1317,995415378779332754),(1319,131955220938833),(1320,186372858675272),(1321,9298086821201158496334),(1322,1139544860908855483),(1324,792357796103220073476047437872),(1325,3408064),(1328,8486470663288824971398),(1330,13577366650333239574576),(1335,9335151508261589835914),(1336,134704738697353),(1338,138542827675677),(1342,139104597278893),(1343,8634112159971199967296),(1345,136903694032953),(1346,106115221422129),(1347,11142342363015744405542),(1349,1859759),(1354,13577938677313427849320),(1358,3099395317540793450536),(1360,2031705),(1379,36271648864101102147436584),(1381,8634067138824709456076),(1382,11806479192865420607517),(1383,132504104632497),(1387,1585329197416046624),(1391,16107814993),(1393,1585333594590093344),(1394,13577348635934797389872),(1396,12987070839973459787793),(1407,118761685926023),(1409,62128581705807),(1411,8486475169637500305608),(1417,8486331036855090659496),(1418,968374537145409671),(1419,13208413754460270772294),(1431,100065692762251),(1432,1058466873409683661),(1438,869297544366366874),(1441,12322934004626561294410),(1450,1842040971433844776),(1452,869298093920878737),(1455,195164521971718),(1459,1139540462862344379),(1464,136902151184556),(1467,114852565094406983399596124),(1468,1666466560019808338),(1480,106115489857585),(1486,16644776141),(1487,37480832969660159670714408),(1497,106114483200145),(1500,6174736449),(1504,15906685155),(1505,1053939631262097546),(1508,1117010919316668566),(1510,61147003124512628533347499552801423432),(1511,9335151511563211866284),(1512,1630361895557636173),(1513,198465338834984),(1520,1139516821147566234),(1534,1666466566462398514),(1545,136903762043084),(1552,1139531664957087853),(1554,1139539913106481325),(1555,1139547609687875765),(1557,1121502421899878560),(1568,1062978719843696715),(1571,986394433817034909),(1573,972895731106365586),(1581,9335174029561080512725),(1585,13651153627726985224245),(1588,139101174472872),(1590,1842034374364004401),(1591,126457662332999),(1616,1139516821147631786),(1617,986394433816969373),(1618,1121523315305357481),(1621,106115490054193),(1625,37783396502006285545832488),(1627,9187577558973266985127),(1637,11806479223652350337056),(1639,1747432393037717551),(1641,1819489987075645487),(1642,102816485294234),(1643,842273747645841542),(1647,981904030141407378),(1655,103366643761299),(1656,1695790),(1662,35737886392352),(1664,1925166),(1665,1139531114798727325),(1666,1139516821147680944),(1667,179773641162792),(1669,9335174003719671251113),(1677,16644751449),(1681,8597218685024632193230),(1688,106114953126033),(1689,12886081569),(1690,14020088508102268911676),(1691,12322888959833657434129),(1696,13208386729564038815782),(1721,100065961238662),(1725,8633923006042299809964),(1727,1139543211641364653),(1728,106113677795356),(1730,842273747646120104),(1734,1121502422705234089),(1741,37783101309053563033845792),(1742,990912328102273181),(1757,131951059410991),(1758,120410617364555),(1764,12953559227),(1765,1892458),(1768,11437499272096421175318),(1777,1139544861982597307),(1783,1630433370859986986),(1786,869298093987987513),(1793,109412398870107956040917039),(1800,222659493994568),(1803,747805852612901954708832616486),(1804,224308761436232),(1824,921139219441970303187357696050),(1828,13872496542763753201720),(1831,891425031574052344718489354278),(1833,13872496536164938293303),(1838,950361788171845811),(1842,11585037196439035723823),(1848,9335174029561348661427),(1851,13429788193594314154028),(1855,7261399777570449922909246547361830),(1865,9298239962828331688015),(1876,25390246441301327309316143),(1885,4612104892779514535976),(1896,1139540462795194525),(1901,936862535504150543),(1905,108203104088588605979025455),(1908,9335151511563211907253),(1913,623994322211679260863409545230),(1915,131954281152545),(1924,138555109113945),(1926,1135043456009175133),(1927,1135020366264770638),(1934,869295894964707473),(1937,1179681),(1939,131951865233441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546102 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51a0a6cbb306fd 0x1ea20a3c14107aa 0xad20d7c05f13ce 0x1360b8804d01a2) (w 0x21ba0a3c14706b1 0x217a0fcc8630d92 0xb441b7421d843a 0x8d62ff8502845b)) (q (w 0x149c3b089bb10e1 0x15940f28494847b 0x1dd4249849b02ba 0x95e33685f51966) (w 0x11840a286b30925 0xb5c166846904ae 0x1b044d687e3100a 0x95e275843d0a4e))) (q (q (w 0x1ba40db82ad0605 0xdb439880770dea 0x1cec1b882cf0596 0x3c008850a80ef) (w 0x10c0228746801f 0x10e0e4885e8023 0x1bb439a85b71351 0xadc12f80ee808b)) (q (w 0x21aa077c1710eb6 0x21a443688670ad6 0x115452884888393 0x1e643c684970a62) (w 0x16c21f84c109a2 0x9ee21c87a084d3 0x21d446b84f510e1 0x159c47342b390ca)))) (q (q (q (w 0x118426842b9917e 0x1fe667807e858b 0x95a16ac32704b9 0x108c03442578b46) (w 0x115c3a9406990ee 0xb8e56f803685af 0x2aa177c7250025 0x2d7c2bd40ab8442)) (q (w 0x84417b820e85e7 0x93c055898a85ef 0x13ac18988688157 0x14d4051430589ca) (w 0x13cc307431388a6 0xc4c16d86fd0663 0xc8411b82ee85b7 0xccc63642ef8646))) (q (q (w 0xbbc0ee434b8a66 0x17442b981fc85df 0x6ec2f385f30cc2 0x12602480348377) (w 0xeaa0fec7c30f81 0x14cc0a9435f8cc2 0xccc0ae86fd0eea 0x13c427b8bcc82a7)) (q (w 0x13c45e6436f8fc6 0x115c2b38ad715c6 0x126024885e86e3 0xbba1bbcd070749) (w 0x9ac09982d30de2 0x149c3b088e7111a 0x1d1a177c05b1306 0x390417f85d11cee))))) (q (q (q (q (w 0xc8c37e87df1002 0xbfe02d89eb0642 0xbfc0cc819300b1 0x1662ba878719fa) (w 0x64e20685ed0925 0x1a0a01ac0dd0069 0x2206ec6fd1002 0x1494201437b884e)) (q (w 0xdfe20f8ad709ca 0x178a040c08110bd 0xdbc2cc43918672 0xde21b7c5270ace) (w 0x11d42204393846e 0x1db438e83c10792 0xe4e1678392874b 0x1bb206dc0db0551))) (q (q (w 0x62a11ac2351826 0x153c022418b8a02 0x123c27f8b068553 0x14942ee837a8753) (w 0x159c56b837f09ca 0x153c493437b857e 0x248a1dcc2bf0886 0xeee15f84430a9e)) (q (w 0x178a09bc13711d9 0x7a629387e303d2 0x2c1c380847916f1 0xf4627788c6879f) (w 0x5041c482431e45 0xe2616483cc8487 0x147a15ec5450579 0xf362a282bd1bde)))) (q (q (q (w 0x5c410f8df50569 0x117429e43d58ec6 0xfde292812e87d7 0x21a2162c4f70589) (w 0x60a12bc14704ae 0xe8c50343ff847e 0x169c136826307fe 0x5c43f282b70fb2)) (q (w 0x260c4508885113e 0xa621ffc05b0f8a 0x22fc463814307a2 0x1bcc38441439186) (w 0x29403dc00d00f6 0x1bec10f8051007a 0x217c0df81710ec6 0x10cc04688630c46))) (q (q (w 0x1cec028c86d10de 0x187c30d824f0e9e 0xf540738742811b 0x1cec02f886d0afe) (w 0x296431824f0e9e 0xa6643b86131455 0x187c4368b910ec5 0x1cec43186c9063e)) (q (w 0x234678886f049e 0x23c318408d8c36 0x1d40908a0f0416 0x6fc73283cd108e) (w 0x93c382873b19e2 0x3cc415843d0fa6 0x282a03ac86304d6 0x69a105c875141a)))))) (q (q (q (q (q (w 0x69e43687dd0aea 0x82e29388050415 0xcee30982990675 0x21dc6788e65034e) (w 0x93c382826b00ea 0x16c4f585270fc6 0x21bc431843d0fa6 0x643ab890c80eb)) (q (w 0x39c6dd808f10d2 0x21b42bf87630df6 0x218c0df882b00be 0x93c39d8cf10c3e) (w 0x3862200c61b07a3 0x1bf431884d109d2 0x88c114808f10d2 0x15fc3b186fb01ce))) (q (q (w 0x278c39d805f10da 0x93c3828863037e 0x21dc678861f0447 0x21bc41580750802) (w 0x27203ac08d0c36 0x91411d893116e2 0x217c18f8387070a 0x88a04ec7ff0d3a)) (q (w 0xf4443b8cf10676 0x186c4378075013a 0x149c3f188631056 0x14946104075811a) (w 0x18043188485108e 0x1f8c49888711b76 0x3a448c409d8a4e 0x88e1338a1a81d3)))) (q (q (q (w 0x21b43ee857502e2 0x10f43e9805b0f8a 0x184c4384229837e 0x21ac30a809c8477) (w 0x1d8c04786fa848b 0x184c436408f837e 0x108c0638055011e 0x21bc678824510ee)) (q (w 0x218c435882b0c36 0x1d4046824f0e76 0xe5406182a480ab 0x2ba443b40758b9a) (w 0x236435882b10e2 0x15602f805510c1 0xada047c21f0179 0x187442f817101d2))) (q (q (w 0x93c3a7886304d6 0x219c43688710ace 0x2b5c1cf8608817b 0x30e27484e708ae) (w 0x2f2074c4eb0acd 0x31bc0d040bd80aa 0x2f2133c869048b 0xcaa05ec6190c22)) (q (w 0x2b7c02342a595be 0x199c2f786fc8657 0x192c25688790ef2 0x168c162816d17a2) (w 0x9ac4ec856715ae 0x219c436887110ea 0x1f8c204897910c6 0x16c4f587c50a4e))))) (q (q (q (q (w 0x3da19dc43d0fa6 0x3de45f88c714a6 0x2f402a833b10dd 0x13a4007841487a3) (w 0x11e4491886905da 0x2f44325864f0cc2 0x2b5c4ec84e50212 0x21b4438826b0ace)) (q (w 0x25e43c7886310ce 0x1f4c02d89eb0812 0x21bc1e88109887a 0x1c52176c0bd00aa) (w 0x42419d42238446 0xb0439084488677 0x10243c7886b0126 0x100602a849887a3))) (q (q (w 0x2dc41e682471de5 0xe1c1c28847043e 0x1ffc18f812101e6 0x188442f8e65037e) (w 0x1f4c127870510de 0x2b7c431826b087a 0x10244bc887115ae 0xf0421d412190ce)) (q (w 0x2b5c090886b07a2 0x219c4388adf0ace 0x10244bc878f10de 0x13b42b341218b0a) (w 0x219c4388121048f 0xbb405e80550802 0x1ac4114846a8243 0x82e43788630416)))) (q (q (q (w 0x185c42f81a71cc9 0x2064431887704d6 0x1c144f587d30416 0x21bc127805b087a) (w 0x2f609080bd0c26 0x9ac08b81a70451 0x10f43e9805b13d6 0x21aa0d3c6130243)) (q (w 0x25e4295886906fe 0x1024318836f0eae 0x82e2e38dcb10da 0x372c43683b310cd) (w 0x21a2176c8710b8e 0x31c061c37f0186 0x149437688770656 0x18c43c7897909ca))) (q (q (w 0xbb443a84090ace 0x154433887115be 0x2f42e38dcb10da 0x32c61542ed8c22) (w 0x1d45e086c518d2 0x36407781f48197 0x1d6c0de86eb05e6 0x1d3c2e38171073e)) (q (w 0x3be02d87c5049e 0xb24272817510d1 0x164435580450552 0x117c03a84430196) (w 0x2f402a886710e2 0xe1c10f821680eb 0xda4435821306ba 0x1d6176805500ea))))))) (q (q (q (q (q (q (w 0x38444b285e702b9 0x2b5c2f585af0d22 0x21dc54a856715c6 0x218c433887110ea) (w 0x20443f1840912f2 0x5d643780cb8a4e 0x6f6176807500aa 0x2dc43a180f910d1)) (q (w 0x2a2c420886d01ce 0x20ac048885f0c42 0x21dc1738847029a 0x218c433887115be) (w 0x2f402a81bd00be 0x246176807510de 0xc7c415808f070d 0x84c43b8d9b029a))) (q (q (w 0x219c438886b0846 0x154048817510de 0x21b203ac07505da 0x17c43388750d12) (w 0x17c073808f9032 0x1a8a048c6130afe 0x442385f106ba 0x21ac049808f01be)) (q (w 0x1e94309886310ce 0x99a047c0910812 0x17c309857f01ce 0x21d2048c4090f3a) (w 0x20ac245814d03de 0xf1422c84a701fa 0x1dec07687230096 0x2444358423018e)))) (q (q (q (w 0x10243d289790626 0x23c431886710ee 0x2f402a82ed00ea 0x159c10582de8097) (w 0x15656f887110ce 0x31c3c789790185 0x21dc02384090ace 0x219c4388adf00aa)) (q (w 0x15630c886d0b8e 0x1d62b382bb0c61 0x278c54e408f88be 0x12b41e4822b044a) (w 0x30413287050a6a 0x6fc12785670c62 0x23c048c87710e2 0x219c56f887110c6))) (q (q (w 0x15e43a3408f90de 0x384421a839f0f7a 0x1d5c27581ef04d2 0x2f6204897915c6) (w 0x12e02f804b10c1 0x8a2060c77b04d1 0x218c4378cf10c3e 0x1b0a061c61b0d62)) (q (w 0x36ec67840df8a72 0x37c42381550fb6 0x204406188771456 0x12c43185270fc6) (w 0x17ac06f40c38c36 0x14ec6dd842881f3 0x3f6438811b02aa 0x1dfc6e882970ce9))))) (q (q (q (q (w 0x136c270847901a2 0xe3c26687fd0732 0x9ac07e88470a6e 0x10243c784e50a4e) (w 0x18c4256824f0e9e 0x27207ec8710ace 0x217c07e86011b02 0x13e427d88690c3a)) (q (w 0x218c56f86b109da 0x171c43388710ace 0xbc32b83a6813b 0x133442f8dbb143a) (w 0x13b427c861d0efa 0x14d40aa83a51056 0x27443b8037018e 0x1e3c385804b0b8e))) (q (q (w 0x12b429387e30812 0x21c42b38adf0c62 0xd7a017c0c310ce 0x59442f8a7d037e) (w 0x68c65283d10c42 0x161455084ed09f2 0x159c27288630676 0x18c4292886710e2)) (q (w 0xbc43780c315be 0x1ca41648012813b 0x42427986af0b0a 0x99429a85a10332) (w 0x21dc54a80cb0122 0x1f8c017886f013a 0x149c31884e50e9e 0x2b7c1358567049e)))) (q (q (q (w 0x30c431886710e2 0x45c51483aa8027 0x9ac310885f037e 0x4c30d8054805f) (w 0x134451b8f0880ab 0x1ac4550869e8123 0x21b443a88710026 0xa1c07c8d80813b)) (q (w 0x168c408809d10ee 0x21c443a886d0a4e 0x154437804b10c6 0x23e30f808e813b) (w 0x274310885f00aa 0x39741ca409d8026 0x23c42f40c38b9a 0x3c4061857f0c42))) (q (q (w 0x4c04e805500be 0x2760738868811f 0x24c404680cb80fa 0x21dc07c884702aa) (w 0x23602f886310e2 0x102429389791022 0x380c2ab40e78afe 0x20443e9808d0ae6)) (q (w 0x1024293843d12f2 0x23643b887110c6 0x39a07cc38b0ce1 0x4c025808f011a) (w 0x1844009c05510de 0x23630a801280ab 0x193c23c8dbd0e8d 0x9ca047c05b13d6)))))) (q (q (q (q (q (w 0x217c18f886b034e 0x211c30b81b10a5a 0x1494330882b02aa 0x21c3448a0b029e) (w 0x6440c890d1542 0x21bc009804b00be 0x25e4433886d10c6 0x201412787050812)) (q (w 0x39e02a808d0a4e 0x11a07ec12108d5 0x3b2065c05f0196 0x12cc29c84ed013a) (w 0x11644158155108e 0x39c43b80fd0196 0x219c20487a512f2 0x4c025805f10c6))) (q (q (w 0x154046857f10de 0x4b2009c0130c26 0x27641358dd101a2 0x27ac3e2824f0e9e) (w 0x13bc014404b80b6 0x1562dc8a1a8053 0x21b44ec8a0d0895 0x23602d89eb10c6)) (q (w 0xf8a04ec5e91881 0x74c42f40cb84d6 0x3f60c2885e81cf 0x217a096c20103b1) (w 0x86c42f414f83a2 0x616100862482eb 0x217a0d1c21910bd 0x170c42f41a79516)))) (q (q (q (w 0x5fe0bf885e837b 0x217a0e8cb1510bd 0x80458941d39b1a 0x7be10083c683b3) (w 0x217a0fac68b10bd 0x2d6442f407380e6 0x84e1008a008417 0x217a10bc8e310bd)) (q (w 0x8046bd42199276 0x89610087668437 0x217a114c2011785 0x19bc42f426589fa) (w 0x33610080cc84cf 0x217a064c2010191 0x172442f41ab8356 0x196032885e84d3))) (q (q (w 0x217a095c12b10bd 0x4a442f419f833e 0x62e100818a8253 0x21a2100c24310bd) (w 0xaf43994243828e 0x1a2443342738bd2 0x1e6430d8244850f 0xa5e009824300b6)) (q (w 0xb241008a850ec5 0x21b40a0887101f6 0x90c127873b10de 0x21d443182970026) (w 0x51c02f82870c2a 0x806009887510da 0x144183831f0149 0x93c382874f0e76))))) (q (q (q (q (w 0x21bc4318121037e 0x17c07880c280a3 0x10403d83d4814b 0x17ac69a85d3063e) (w 0x14405288770846 0x283c3758dbb0462 0x5c40df87630242 0x21b40a0843319e2)) (q (w 0x149c408857f10de 0x1f4c127874f0e76 0x90c4318297087a 0x91443882010026) (w 0x4c121805b0f32 0x16c3cc82450c2a 0x2322028c0130486 0x1ee46188c704ae))) (q (q (w 0x1ec3cc839f0341 0x72a03dc24300b6 0x155c02840f18906 0x68630c80508243) (w 0xa6121802910e9 0xabc2e58479053d 0x198438a83f10ae6 0x41436785e90f16)) (q (w 0xf3405082bd01e6 0x51c02f836912ee 0x10f43e9886f037e 0xa4121887509d6) (w 0x4c09088630342 0x47408b41058d62 0x47c0fc411d8f16 0x22456f411f8246)))) (q (q (q (w 0x211c30f811f028a 0x21d40288243020a 0x41600981210342 0xcbc0dd825f022d) (w 0x47c3df823a823f 0x21bc2c2810510ee 0x1f4c29388110fc6 0x6840148875087a)) (q (w 0x144009812110c6 0x47e3a28596820b 0x25dc05086d10bd2 0x48e35881bf06d2) (w 0x211c296861f01d9 0x6ee435843d0f46 0x8ec3df832f1a69 0x6ec09188770846))) (q (q (w 0x21d4014810510d6 0x21bc43180510b0a 0x1f4c29388110fc6 0x4c0d08121087a) (w 0xbe072802e8053 0x2942b982730e29 0x218c0288819005e 0x4c21e87d310de)) (q (w 0x184c0a6809e805f 0x21dc14c80df108e 0x1f8c4318141005e 0x68409085271022) (w 0xbe02880290026 0x90c13580d501e1 0xc7c14e409f90d6 0x17a428186c50142)))))))) (q (q (q (q (q (q (q (w 0x27c05285730e2a 0x218c43781bf1032 0x684090843d0fa6 0xbc43580290026) (w 0x4c14c811e8027 0x21bc0df802f10d6 0x48402888630342 0x1412009c05f10c2)) (q (w 0xaac46b88711542 0x1844009887510da 0xbe30888708053 0x8dc119832101b9) (w 0x149c0998787100a 0x344271405185a6 0x1bac03b409f8732 0xad404f8a1a80ef))) (q (q (w 0x27e0b889991212 0x1abc3568bfd1a45 0x8d41dd80008143 0xb2433e87f0814b) (w 0x110c383897d063e 0xb243c1865c81ab 0x376383897d063e 0x17416480a110d1)) (q (w 0x2b5c15882b709ca 0x180c13581710ace 0x225c45788b31152 0x1d3c29387ad0026) (w 0x27ac204878f049e 0x1d844dd405d80b6 0x1bba050c05d0a4e 0xb4448c40df81b2)))) (q (q (q (w 0x17405088a30702 0x176127874f0556 0x225c45780ef1151 0x15447340a18026) (w 0x29443480a101ba 0x186c02e82e50ae6 0x340402d87c50556 0x29c09f40558052)) (q (w 0xfc00681e3038e 0x251448c82b1056a 0x15da02ec1710cae 0xc8c48c832102d2) (w 0xfbc02e889f04d6 0x6dc2bb40a1845e 0x4c43240a78606 0x8bc02e83ee81bb))) (q (q (w 0x1c4c04e8b4280bb 0x37c37a409d9132 0x9ac37581b7056e 0x17416782cb013a) (w 0x195c4a2803f036a 0x8bc25785c702e2 0xb3c16580a6813b 0x227c13580a106da)) (q (w 0xa434785c7013a 0x246204ec2430d62 0x228c1c088c300ee 0x1d8415580dd013a) (w 0x1d3c39d85270fc6 0x10243c7824f0e0a 0x90c680805b13d6 0x219a03bc61b00aa))))) (q (q (q (q (w 0x90c02d87c50eb6 0xaac172857310da 0x15430d80770052 0x3437740299a02) (w 0x5c432b86eb056e 0xc0c0db85770dea 0xdb416782cb0222 0x9ac121822f0142)) (q (w 0x7600e8870801b 0x1bba02ac23d01b9 0xadc37580d90222 0xcb443b40778dd2) (w 0x4c4318865013b 0x4c1ac40298052 0xa630880290143 0x304c37283a9072d))) (q (q (w 0x21d427582b2814f 0xa630c802881bf 0x22dc45980e91151 0x1c14180877681cb) (w 0x3a6193876b0e9e 0x3be06c816f056d 0x21a427285a30095 0x235c06f82b310e2)) (q (w 0x4c43a886d10c6 0x21ba025c0290556 0x33c402580290212 0x2392025c01306b2) (w 0x23bc47988c106e2 0x3c629387e30f5a 0x193c1f085250a41 0x22c453f87a115ae)))) (q (q (q (w 0x1eb445c88b31152 0x1f4c02d89eb0a4e 0xd3c4734105887a 0x27604e80dc8213) (w 0x1494316880b0da9 0x4401f812704ea 0x12ac24386610536 0x1e943c7864f0c96)) (q (w 0x69402d89eb0812 0x173c2f685ef0bd2 0x4621e87d307ce 0x22a445682c31161) (w 0x44645788b91166 0x281c38d826d0ff5 0x2a1c0f1800f023f 0x169c1fc82cb05ee))) (q (q (w 0x228c09e81710b46 0x1d2c3f288a1112e 0x1d841558013113e 0x1f14127873b0a4e) (w 0x12c014805b13d6 0x1d8c31587148243 0x22cc4588a7f0fea 0x21fa091c2ab115e)) (q (w 0x48c093c5270ec2 0x10f43e9804b0242 0x93c39d805b0f8a 0x246209ec0130052) (w 0x45c0b8876306d6 0x3b444fb413f84d6 0x5740b785e901fe 0x25f41c98a87026a)))))) (q (q (q (q (q (w 0x239c177890b045e 0xc7c1908323027e 0x4f40df87ff022e 0x4c090826b0246) (w 0x149c3f187610556 0x1f14127874f0e76 0xa421e87d300b6 0x225a090c6b10096)) (q (w 0x93c39d80130246 0x10f43e9805b0f8a 0x1432091c04b0052 0x1324503864f0526) (w 0x169c06c80d7150e 0x228c1ff81711436 0x227c3a587e51142 0x1f14127873b0556))) (q (q (w 0x12c014805b13d6 0xb4c02e40d98246 0x1d8447788e5001a 0x1c143a7873b0a4e) (w 0xa402d89eb049e 0x36435881230096 0x5e2006c1210486 0x340df813f0bfa)) (q (w 0xaac090824301b2 0x12c127874f0e76 0x113c44c400d8246 0xf8421c845100da) (w 0x1e8428b82f70732 0x228c45381711436 0x1f8c44f874b1142 0x1f14127873b0a4e)))) (q (q (q (w 0xa421e87d300b6 0x17600681230096 0x48c0258029024d 0x6fc09f813681b3) (w 0x1dc121412184d6 0x364074832702e2 0x9ac09088f511ca 0x12c091800d00ba)) (q (w 0x93c39d874f0e0a 0x12e2ab800d8052 0x11ec3fc405580aa 0x56c1a0405d83da) (w 0x3fc03c875d0f9a 0x17405b813880ef 0x1dc45685450ff2 0xc7c07986b1116e))) (q (q (w 0x47407780cb1096 0x22c413587ff022e 0x161400988971166 0x1d3c29387e3001a) (w 0x504014804b049e 0x3602a8243028e 0xc8c06b81691409 0xf40bc8a870642)) (q (w 0x24ac0df87ff022e 0x9ac077873b10de 0x90c014824f0e9e 0x344318871045e) (w 0x2962006c0550096 0x149c3b0801305a2 0x218c06e800d0052 0xf43868876807b))))) (q (q (q (q (w 0x12c43180dd001a 0x15406e88630166 0x12c127874f0e0a 0x173473880c2801b) (w 0xf600680290556 0x9fc281404b834e 0x96c3b485e912f2 0x17a42d8405587f2)) (q (w 0xc7c32e86c50a4a 0x1f8c09a405580aa 0x1c1c29382cb0672 0x176378822f12fa) (w 0x21b443a85a300a1 0x218c358801310ca 0x200a028c871001a 0x235c07d40778962))) (q (q (w 0x1e6121886d10ea 0x3bdc02880130556 0x21c2028c0510026 0x117c433407980f2) (w 0xacc43a83050167 0x2de15580510026 0x21c2061c55700a1 0x18a40a240b7816e)) (q (w 0x15e433987150962 0x1bd438d871f0ffa 0x16bc1f883210646 0x235c72984eb07de) (w 0x90c155886510ea 0x1f4c29388050ec2 0x1ac443180c3087a 0x3402885850026)))) (q (q (q (w 0x3bdc01480b710de 0x12c028c013016e 0xf430f857e8097 0x219a05bc02900a2) (w 0x156432887100aa 0xf9c27280451159 0x11645988a91606 0x79c1b982ad0ca1)) (q (w 0x399413080b7008a 0x140c3628525063e 0x1f4c38a85e90822 0x10f43a387610e0a) (w 0x21bc0df8527049e 0xf42b9857f0096 0xa400986b100a2 0xcb443b8863001a))) (q (q (w 0x3605080dd10c6 0x21dc43882d510dd 0x21d45508180807b 0x4c15588d7008b) (w 0x12e006808901ba 0x16ca028c46b0019 0x8844a2408997a6 0xee419440b78372)) (q (w 0x6fc0b882228187 0x1f1445888af14fe 0x32e02d843d0fa6 0x12c00680190189) (w 0x36600c890c8097 0x236014804b0119 0xdd467e833506c1 0x16c3e285270ec2))))))) (q (q (q (q (q (q (w 0xb2c1678e7e81df 0x229c0b880b701de 0x228444b874b113e 0x1cec00686270026) (w 0x12c02d87c5049e 0x1ad438a40ef8052 0x40c53f80cb022e 0x9ac21e87d31162)) (q (w 0x23d416880e88197 0x14407780cb0242 0x1cec3a7808d0d1e 0xa40258013049e) (w 0x89c4c4408d8142 0x33f415882b5066a 0x1d3c293876106ea 0x5c405b82d1049e))) (q (q (w 0x225c44f88a700a2 0x1cec04680131142 0xa6014804b049e 0x284014804b0139) (w 0x218a006c00d0c26 0x4c438886500d2 0x12e00688608053 0x1e5c6788013009d)) (q (w 0x211a027c6150096 0x1f7419285e91da2 0x1c1c3e9831f10c6 0x33c430d801314b6) (w 0x218a028c0dd10e2 0x33c406e8051003a 0x1fcc1f68172803b 0x1d1c14a832302d6)))) (q (q (q (w 0x33f42f1865114b6 0x21ac437822f037e 0x218c438886d13b2 0x1a3c00986b101ba) (w 0x74678861b009e 0x14400e802880a3 0xa62b78c5a803b 0xa0c004800301a9)) (q (w 0x16a443b85cd0052 0x74431886510e2 0x12c00d80130afe 0x187c678861b009e) (w 0x337c52586ec8037 0x1854050801a803b 0xa619380aa8037 0x7aa027c5f31539))) (q (q (w 0x219c22b8051845e 0x6c68080dd10e2 0x2362db818a80d3 0xa942ab804910d1) (w 0x1de2024c01b10ea 0x2f441e783bd0b02 0x21bc438886d13b2 0x12b427285270ec2)) (q (w 0x7ac3e987f30aae 0x4c52d85670c62 0x21c400d886708ae 0x12c06e88630092) (w 0x91c434404980d2 0x21c443380490097 0x21c422b80510036 0x12600d80dd10ce))))) (q (q (q (q (w 0x146438801b0165 0x21c422b80750079 0x219443380510d1e 0x6c034801310c6) (w 0x2a0c203403d8092 0xf2024c22f12fa 0x1da01ec01306b2 0x1b04110832108a6)) (q (w 0x1e1c1fd84c107e2 0x2a84235887519fa 0x219c431803d10da 0x4c432865f0036) (w 0xf2028c03d0c26 0x184c01e406988d6 0x4c1ac805080ef 0x45c1478b9e80a3))) (q (q (w 0x105c2ea82ff07ca 0x27643ee81bf00b2 0x31430881df10de 0x1a3c01e86270d62) (w 0x21b4433886510c6 0x24cc0098a5b0fa6 0xb6a02cc01b087e 0x2764c583f50442)) (q (w 0x27443b80590185 0x149c09889790ec2 0x4c432886310fa 0x144034801b10ce) (w 0x89c16d409d807a 0x21dc4c583f50442 0x1d84432886300b2 0x1a400985270f5a)))) (q (q (q (w 0x16600d886700a2 0xd6c30889a901d9 0x7ec30283cb0a4a 0x14401e801b018a) (w 0x5642c6405190c6 0xfd4189820309ce 0x21dc4c580290182 0x34dc415805900a2)) (q (w 0xf4313800d00d2 0x21b4433886510c6 0x1eb43b0886918de 0x4c52d87a30a4e) (w 0x27421f89330f1a 0xc4c198400d8036 0xd6403b800c8037 0xb740f3400d8026))) (q (q (w 0x213425988c88027 0xf617e800c8053 0x10c1e9819f1a09 0x146006803d0692) (w 0x33bc02cc3fd179d 0xd2402881891942 0x1adc3294069801a 0x341a982fb0a8a)) (q (w 0x10441998b9e80ef 0x1eec0ee83370e8e 0x215c477810902da 0x1d8444888e711f2) (w 0x27621f89330a4e 0x26443af818f0da9 0xd4c17d85450ff2 0x1e1a050c00d0216)))))) (q (q (q (q (q (w 0x149418f8ad709be 0x17a412f850f062e 0x1eb42ba87bb011e 0x2b5a055c00d0a4e) (w 0x77457180b38696 0x23ac42988bf0266 0x1d8415180ab111a 0x143a055c5270f5a)) (q (w 0x6d43dd85e907ee 0x2f3c329868510da 0x1dc04e80ab061e 0x1de00686b1036a) (w 0x1dc04ec0df10d1 0x1de35880f110ca 0x15143fc85df0da5 0x42c1a9810705f6))) (q (q (w 0x2cc09940ab801a 0x1a467880768167 0x1de00680431a02 0x1dc3ea80a10155) (w 0x5da03bcd0100d2 0x1e1c0ee823705ba 0x268c34d831f0bc6 0x149c3b085e90bde)) (q (w 0x137c0ca40a1801a 0x124c5728879046e 0x2c5c0c980170142 0x149c3f185a30fc2) (w 0x15d421f87d71266 0x22fc05981dc802f 0xb1400b888d10a6 0x149c3d6876110ea)))) (q (q (q (w 0x54a00bc00d1a06 0x2b8c0c0833709e2 0x96408481dd02da 0x230c47388f910ae) (w 0x1eb43b080171122 0x219421f89330a4e 0x340c3ea86b101e2 0x1a403b8cf1001a)) (q (w 0xf846ce40179a02 0x17ac29785d30a4a 0x23c2ba88eb11da 0x42c623825f0b2a) (w 0x16c4f5843f0fae 0x8fc4804077801a 0x28443d8408f91d6 0x223c47988f50826))) (q (q (w 0x21da050c527100a 0x5ec45f40b3847e 0x21c405980c191da 0x23e04788f88197) (w 0x32c06ac26707ad 0x6d44378077108e 0x3aea03bc00d19e2 0xa1444688af0726)) (q (w 0xb1443b823f16ee 0x37629388110ec2 0x37408486350a19 0x211c085881d08f2) (w 0x34050808f0196 0x21b4365887081bb 0x23c06e824310ce 0x53c67880770142))))) (q (q (q (q (w 0x3421f8933036a 0x376651800c80ef 0x149c3f185a31529 0x35400640c18182) (w 0x287c278804e81ab 0x2b8c1c6816d04c6 0x4242ca86350626 0x224446188e711f6)) (q (w 0x149c40887ad0182 0x16c4f5843f1266 0x23e47868ad6809f 0x211c06a804f118e) (w 0x1eb44378cf101ba 0x340400b80770a4e 0xbe40ee88948183 0x29d443240df850a))) (q (q (w 0xc7c18c810b108e 0x1dc293876101be 0x21b203bc00d0142 0x1dc12188670d96) (w 0x21d4050843f1266 0x5c0608cf110e2 0xd240d640179a02 0x207203bc00d0292)) (q (w 0x335418e81bd0f4e 0x4ac00b40c1801a 0x2cc43640e9807a 0x9dc00640ed90e2) (w 0x3ee13e800c81df 0x3207fc3430019 0x73c0064103869a 0x39e073800c822f)))) (q (q (q (w 0x3208ec3550019 0x434006410f821e 0x42e085800c821b 0x32090c3110019) (w 0xd1c0064123861a 0x4d618a800c824f 0x3209bc3190019 0xc5c00641398636)) (q (w 0x4fe1a9800c827b 0x9c20a2c31d0019 0xf40e2414d807a 0x566140800c82a7) (w 0x32021c0430019 0xd24006414f829e 0x5a61a2800c82b7 0x320b5c30b0019))) (q (q (w 0xc3c006416f86a2 0x5de4d8800c82e7 0x320bcc9fd0019 0x3094006417b899e) (w 0x62e613800c8303 0x320c7c5ab0019 0x2d9c006419399de 0x67e2da800c832b)) (q (w 0x320d0c3570019 0xf423b41a797c2 0x6de682800c835b 0x320ddcd0b0019) (w 0x361400641bd9a06 0x716323800c837f 0x320e3c03d1c2d 0x196400641cb9bc6))))))))) (q (q (q (q (q (q (q (q (w 0x77e6e4800c839f 0xcfa0f3cca10019 0x7bc00641ed807a 0x7d60fa800c83df) (w 0x32056c0ad0019 0x84c006407380e6 0x7ee6ce800c83f3 0x32100c72d0019)) (q (w 0x1a6c0064213842e 0x88e52a800c842f 0x32118c42f0019 0x268c00642339042) (w 0x86610c800c846b 0x3211bcb3d0019 0x894006421b8436 0x8ee1cd800c844b))) (q (q (w 0x32015c02b0019 0xebc006424584ca 0x96e163800c848f 0x320ffc1ff0019) (w 0x8c0064025804a 0x6260c4800c8047 0x32130c2670019 0x38400641d583aa)) (q (w 0x9961df800c81c3 0x32133c9b30019 0x18c006426b9afe 0x2e005800c80c7) (w 0x3200fc01f0019 0x83400640cd819a 0x9c666a800c841b 0x320a4c1490019)))) (q (q (q (w 0x6ac00640c98192 0x2d605a800c8357 0x32134c2690019 0xf4095406580ca) (w 0x9ce66b800c8257 0x32013c0270019 0x28cc0064097812e 0x41e083800c84eb)) (q (w 0x3213bc91f0019 0xf437b400d85c2 0x4601e801084fb 0x147a01ecd0110dd) (w 0x17a41f086d102e6 0x15d43dd85250e8e 0x1eb4433886d15ae 0xf467881b50a4e))) (q (q (w 0x6d401e80ed10e2 0xf84083887681db 0x1f544368639047e 0x6d4076887110de) (w 0x180a076c0e91a02 0x7840f184850bc6 0x41e29387e30bde 0x59418f817f0cf1)) (q (w 0x2b5c292818b042e 0x43443888670012 0x1f5467880c1021e 0x149c3d681bd0312) (w 0x62e01f81ac82ff 0x3040d6c10b05c5 0x3a4076817f19e2 0x832060cd01002e))))) (q (q (q (q (w 0x21b443b810b0aea 0x304438886f0faa 0x5c07480ed02fe 0x149c21f88110fae) (w 0x4843d540179a02 0x7c04e40c18612 0x5c0a78cf10182 0x21ba074cd010afe)) (q (w 0x219c43a8877017a 0x30443481b50a0e 0x33c4074857f029e 0x2f3a05ecd01002e) (w 0x3a622185cd02d6 0x6cc1da808b0059 0x2427286af0b82 0x27cc23c847f00de))) (q (q (w 0x74c0ba81a302d6 0x67c0b2886905ea 0x304204879d0086 0x3aea016c57f029e) (w 0x219412e8ad70b4a 0x21b443b886f152a 0x1f8c3d6887110ce 0x644347802d0a4e)) (q (w 0x10c074819f02ca 0x340467880bd0afe 0x254004402d802e 0x6da045c2bf0076) (w 0x392416484df10b2 0xdec04ac8bf118e 0x198429387ad100a 0xec2fd859f0776)))) (q (q (q (w 0x9da05ec57f10e2 0x13943768781093e 0xe543ce847900de 0x7c04e8409033e) (w 0x34042bf80bd10d2 0x2760168cf1002e 0x1eb4402841f0129 0x1a342948426812b)) (q (w 0x167c2fd82bf0116 0x1eac59780608117 0x13942b38028817b 0x42c087811d0bba) (w 0x21c401d8309017a 0x33c400b8d010afe 0x77c0724029813a 0x21d409b831f03ba))) (q (q (w 0x21840d685270ec2 0x974432403b90d2 0x4ac438887710de 0x6b43478137063e) (w 0x33c404e80290076 0x5e00b8d01005a 0x207423c84ed00dd 0x82c1eb4029829e)) (q (w 0x50401481730216 0x46c06a40298486 0x340440a8028805b 0x34ca014c01719e2) (w 0xa600b802904c2 0x21dc42d825710a5 0x7c06e802d1e4e 0x21840148359028e)))))) (q (q (q (q (q (w 0x4ac1ac4029802e 0x5e00b8029005b 0x5bc00640298dbe 0xee0408238801b) (w 0x1be17885f903fd 0xbac13c82a7196d 0x6ac08681f502ca 0xa40378043004e)) (q (w 0x293c1be4081802e 0x3f40e8800d0252 0x4340378009004e 0x8cc09a8145048a) (w 0xa40408cf100de 0x1a1c0ff400d802e 0xc7c08287870592 0x33c402f813704ee))) (q (q (w 0x27603781bf04be 0x7dc1bc86d1076d 0x18c410e8525043e 0x4a41648a4f0076) (w 0x48c139821301fa 0x149c3b0809d021e 0x33c41198d0100be 0x340df80250102)) (q (w 0x3600b802900de 0x7cc07e80230439 0x19fc12283670012 0x5640c786e3038a) (w 0x1bc0408233001a 0x17c680857f0052 0x5c02f8359002e 0x694435400d88d6)))) (q (q (q (w 0x5e437886710da 0x340421f87d7036a 0x19a011c00d19e2 0x4dc18f813f0faa) (w 0x8e68080690046 0x9606f81dd1121 0x11b4278840d0759 0x42447d80c704c6)) (q (w 0x18d412c8595032e 0x201447388dd1122 0x27ac21f87d70a4e 0x1dac050802500b6) (w 0x6944764029849e 0x13c420d85eb0a76 0x159c56b82c50f86 0x149c3d6859501ee))) (q (q (w 0x16c4f5843f0fae 0x55435f403b811e 0x211c10c86be8103 0x27629387ad0196) (w 0x51c12184eb0391 0x21bc047809d017b 0xe4c0f6409d9a02 0xa442f585ef112a)) (q (w 0x32c01280290076 0x1f5c088824f0ed6 0x2840fe808f087e 0x33c404e80790053) (w 0x340118d01036a 0x97c10f80b88077 0x20409c83870416 0x1eb40278847024e))))) (q (q (q (q (w 0x2f443a8d010a4e 0x33c443a8d0110de 0x9418f8136809f 0x44443a824f0ed6) (w 0x3404050843f0fae 0xec678804f00f2 0x2bfa011c00d0046 0x1984240809509ca)) (q (w 0x2f3c0a388710a4e 0x99c132801f04d2 0x9602180e702b6 0x13942758aff10d1) (w 0x29bc3308481012a 0x9a4039813d02c2 0x94073814f0492 0x33c401188710a4e))) (q (q (w 0xb5c77b403b90ea 0x21bc433886d10d6 0x34012803b0486 0x8e0738cf10046) (w 0x4fc0d387d50491 0xcac011c023026e 0x50a012ccf1001a 0x51c43687430276)) (q (w 0x219a01dc8610486 0x21dc438886d09ae 0x21d4012824309d6 0xcaa011ccf10046) (w 0x39c678800d00a2 0x222c0d28888804b 0x198412a404f911a 0x18ac316846d0b32)))) (q (q (q (w 0x1462f48527100a 0x239c46e81a51185 0x4cc169805080e7 0x231c0d288e080a3) (w 0x13c039805111d6 0x1ac407881fd07be 0x39c0b980250052 0x10fc3eb8023036a)) (q (w 0xcaa011ccf1001a 0x346788d0100d2 0x64c02c8134804b 0x8c0c482490053) (w 0x3419580251a02 0x70c436402399e2 0x149c3f1887110ce 0x7c00081950bd2))) (q (q (w 0x21d46788023001a 0x1442d184928047 0x2194430886d15be 0x21c429387e30492) (w 0xcac678802310ea 0x21d2011ccf1001a 0x1e7429388050076 0x8e67880230812)) (q (w 0x960d3804300ed 0x1b1c01f810702a5 0x1e3c3eb81a50e56 0x102421f80750582) (w 0x21bc43584d10c62 0x21c4433886d15be 0x8c6788d01004a 0x17bc0c54025801a))))))) (q (q (q (q (q (q (w 0x1d1c008800f015e 0x27643c482150b9e 0x4ac437886510d6 0x21c4433809310da) (w 0x10fc3c787a50fae 0x3cc6788d010812 0x74000865c8023 0x17341ca860d0246)) (q (w 0x34042bf80250022 0x46011800d19e2 0x340088cf10655 0x462358023005a) (w 0xd4270876509c5 0x4423586de803b 0x10c01381aa8047 0x211c2f48064804b))) (q (q (w 0x5940c685cf07b6 0x2764432809303d6 0x1f5c436886715be 0x17c21f803d10d6) (w 0x1bc2ae88711a02 0x8c678800d0656 0x8c016846b0022 0x214447f84a8804f)) (q (w 0x71404b80f3063e 0x36c23c80250402 0x15fc2e6806302f6 0x10cc0ac800d1a02) (w 0x9c23588710056 0x17c1ac80110046 0x2cc437400d8022 0xe0a008c87110da)))) (q (q (q (w 0xa22011c0ff02f2 0x4da012c7190226 0x28343b84027836a 0x362ab800c805b) (w 0x6da01acdbb00e1 0x186c1148a6f0296 0x1400384dd14c2 0x56c14487a70176)) (q (w 0x160068267003e 0x3c3a01dc1551425 0xf609780911d26 0x6d401a81270075) (w 0x211c399803c8077 0x1430d8289046e 0x346c3a186e6807b 0x1ccc092827510d2))) (q (q (w 0x186c2f2803d0076 0x6d40088005001a 0x77c1c1403b800a 0xbd430d8035049a) (w 0x6d4006811702ca 0x6d400280110076 0xd60ef8216800b 0x9341c14005800a)) (q (w 0x40402d403b85ea 0x33c0f88652807b 0x8bc4a2886c807f 0x10fc4ca886110e2) (w 0x4e2021c00d10ca 0x14432404f84be 0x1663fb81c680a3 0x9c4a2406383c6))))) (q (q (q (q (w 0x8bc18f886d10c2 0x10fc4ca80510e0e 0x219a013c871001a 0xb2c15840519db6) (w 0xd64013406584c6 0x1c0964005800a 0x99c35482890c22 0x18440024007834e)) (q (w 0x178c0098374804f 0x17a420880cf063e 0x1d8435887bb0e8e 0x6d402740138a4e) (w 0x5c400982b1063e 0x21bc2df806713b2 0x2194436886110ea 0x1c013805b1306))) (q (q (w 0x2182003c00d000a 0x14003868f01b2 0x98c16682b0800f 0x17cc0208a04809f) (w 0x1bec3dd8747001e 0x19e30a88668083 0x9b40208a070742 0x5b450d864b009e)) (q (w 0x21bc43b89d902e2 0x24cc4368a0d10ea 0x16c4f58983087e 0x9c4308041801a) (w 0x222034c007000a 0x195c37d81990372 0x11c4053804680df 0x21a42e785e90c82)))) (q (q (q (w 0x31bc1288439086e 0x1bc30a8a2310ce 0x286c2d083c318c6 0x21bc43b89d91dc6) (w 0x24cc3eb89eb10da 0x34013843f00b6 0x1a434780070c4e 0x5a409e4007800a)) (q (w 0x1e0038860804f 0x131c50383630305 0x5b42df82b501ae 0x260c21f8933009e) (w 0x5c428583a300b6 0x21bc2af8066809f 0x90c430886d0c22 0x16002800d000e))) (q (q (w 0x6d44368cab1289 0x1407f827102f2 0x1e006843f132a 0x252c1678063150d) (w 0x5c4031c22f0e0e 0x1c436887110ca 0x149c3b08005051a 0x171c006843f132a)) (q (w 0xa84774400790c2 0x9c2033c1630192 0x87c4a28069836a 0x193a038c0ff12b2) (w 0x281c13682b70152 0x8bc5438657001e 0x169c43a807110ca 0x27640b88ee30fc2)))))) (q (q (q (q (q (w 0xa34436887110de 0x260c21f8933132a 0x1c430805b13d6 0x1942003c005001a) (w 0x1d2421f407182e2 0x1d6308800680e7 0x94c03bc0ff12b1 0x1e40cd886480f3)) (q (w 0x1432b86151446 0x1d4020800d10da 0x88473f4079800e 0x1dc4ec8865044e) (w 0x1043478079043e 0x1c3138005051a 0x5c403a843f1266 0x235a020c00d10da))) (q (q (w 0x4e412f82b1126a 0x260c03881b5034e 0x1e6081817100b6 0x60c1368015140d) (w 0x235c285895f056a 0x2194113886f121a 0x1e410f8023126a 0x21b40b880410d62)) (q (w 0x1c002828d02c6 0x3403a805b1306 0x26ec432400790c2 0x3fc0bc83848047) (w 0x1c203ac1410083 0x2184006886d00d2 0x13c1b04069800a 0x27644328171016e)))) (q (q (q (w 0x24cc03a886d10de 0x1a4308843f132a 0x90c002828d001a 0x13e313800710c2) (w 0x9c40da80410085 0x13c0038141000a 0x195c30d80b0800b 0x1e07f8959043e)) (q (w 0xce43a82d90065 0x21b44308871000e 0x343088527100a 0x36ec01d8032800f) (w 0x5cc08b807102ca 0x2014438886d036a 0x1c43080350a4e 0x1e002800d0c22))) (q (q (w 0x8bc1c9833900b1 0x21c40b8806507f2 0x171c436887710ca 0x26542938761000e) (w 0x184402d8983087e 0x79a003c861001a 0x84410f81b5004a 0x6d40c94033841e)) (q (w 0x56c0b886fb0066 0xec0c081648067 0x2b5c43a85250292 0x219c30888710362) (w 0x2654019861b1446 0x21b4204843f12f2 0x1e003815b001a 0x260c0328063005d))))) (q (q (q (q (w 0x10fc02d8761132a 0x1c43285c70a4e 0x2184006886d02e2 0x192c1368a06800f) (w 0x1bec037866302da 0xf0c02d89eb18c6 0x24cc77181710a16 0x3844051402f887e)) (q (w 0x10244bc86570c5e 0x5740b8850b0786 0x276463180110372 0x169c02d89eb10ee) (w 0x24cc4378ee310e2 0x344368007087e 0x814042844e8067 0x1e841f0803300da))) (q (q (w 0x1f5c30a88710022 0xe6443b89d9087e 0x5c4003886f0a16 0x211a008c00d10da) (w 0x287421b80e1146e 0x142c1d08627005e 0xca01ac00d02e2 0x219c01a887104f6)) (q (w 0x276421f87d70022 0x1c437850b10ee 0x46006886d02e2 0xbc2df80150569) (w 0x27ac631898300de 0x5c428583c300b6 0xbe21f89331dc6 0x10e42ea82050335)))) (q (q (q (w 0x189c017861510ce 0x10fc43b89d90fae 0x21b40b8886f0a16 0x1144028402f90ca) (w 0x145c32b83e10872 0xbc438822f0f42 0x142c1cc801110ca 0x21bc4ec887702e2)) (q (w 0x1f5c29387e310da 0x460068007087e 0xa24012863b0469 0xbe06680bf0242) (w 0x47a019c1830a15 0x8140998cfd033a 0x1f1477189eb001e 0x19401981b900b6))) (q (q (w 0xd6127874f02e2 0xad413680150df1 0x334c03782d312be 0x19401a820f045e) (w 0x704127874f0e76 0x1f1477183c30066 0x560b8850b00b6 0xbc0ad81890051)) (q (w 0xcc0da801510ca 0x21b443789d902e2 0x3400280110d62 0x32002c861000e) (w 0x652003c7611376 0x6ec43582411352 0x115c046821f0d8e 0x85c0da803f00e6)))))))) (q (q (q (q (q (w 0x219400f815b00ce 0x149c2028005000e 0x3443784090f1e 0x1e002859710e2) (w 0x1c008c6130009 0x149c3b08022800f 0x65200ac00d10e2 0x2b5c0dd85250482)) (q (w 0x19c10b8419007e 0x1eb4433801502b6 0x21c4003800d0a4e 0x2184002861f0022) (w 0x12003c0050c32 0x9c0b240118c32 0x1cc10f8077004a 0x5611281a1036a))) (q (q (w 0x52011c0930f11 0x10243c78023035a 0x1954006886710e2 0x7ea00ac005000e) (w 0x2b7c3c4803707c2 0x21c4204878f0046 0x2834246852510ce 0x28ac02e8865002a)) (q (w 0x34002858510e2 0x1c43b801110de 0x2d200ac0050c26 0x149409381550216) (w 0x2b7c56b832b006e 0x174432887110ce 0x142c288711456 0x21dc008840912f2)))) (q (q (q (w 0x3400a8a23000e 0x1430f80050c26 0x2ac0de400590c2 0x465aa8330800f) (w 0x12f4272804910e9 0x186443688670ace 0x17c4328871045e 0x5656f800d000a)) (q (w 0x219c56f808303d1 0x1402f8865045e 0x6142c2800d10e2 0x184c00ac00d002a) (w 0xb6c0088786804b 0x4620489790626 0x88411382db030d 0x6e3b087ad0036))) (q (q (w 0x1c3c0ff87cb100d 0xce419a82c9082e 0x1f1434785e319fa 0x1994754402780b6) (w 0x184400a40298cce 0x8141038032805f 0x76412581188067 0x1dc422c825f1056)) (q (w 0x11f429286610c62 0x57c075826b02de 0xd6308805f018a 0x207429180570289) (w 0x2b3416481d8806f 0x42c004884704b6 0x21941128037021e 0x108c174403780be))))) (q (q (q (q (w 0x97c23c803710d6 0x1dac43787710a1a 0x276401a8877049e 0x1844433802510da) (w 0x1402f800d002a 0xb2435a87868077 0x59c10181ff0f76 0x19ac38787cb1c9e)) (q (w 0x88402d87c50d1e 0x5a01fc027044e 0x97c23c8205006e 0xfc3b8850d0076) (w 0x1f4c01a8877004e 0x2764127843d0ed6 0x54313861110de 0x219c002805f10ca))) (q (q (w 0x5e012886d001a 0x11e45658525010d 0x10244bc89d90a1a 0x76c014402790da) (w 0x21d402f886515c6 0x9c433840912f2 0x5c017801507ba 0xa60068005004a)) (q (w 0xc7c34a87e70d9d 0x198401485e319fa 0x17c43283dd004e 0x5c43a8025000a) (w 0x72013c015005e 0x7341cc886903de 0x9c43580930cb6 0xbc00b8875000a)))) (q (q (q (w 0x94436800d10ce 0x1a4c1048d40803b 0x97c07787710026 0x33f418f86330436) (w 0x21dc00e80330bc6 0x1402f8865002a 0x2764437801710ea 0x34017805b0f8a)) (q (w 0x1fa009c02510da 0x1434057814d0e7a 0x1ac43318ccb005a 0x93c4ec876b0026) (w 0x21b400b8875005e 0xaac0068865004a 0x186c009c00500be 0x5e30f8012802b))) (q (w 0x34001827303f1 0x740868008803b 0x3c1bb40098006 0x2a1c10785a50372) (w 0x3e117858b0b1e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,995415378846400626),(1,14698537099),(2,12214755360),(3,1139547059865108637),(4,1053962723220971654),(5,117661637206151),(6,46),(7,267914991242056476413516578947238983395862233492029478),(8,4612041838535031193632),(9,13825368096),(10,15771525152),(11,15503089696),(12,139104395567159),(13,124523971462145340361531424),(15,16980295873),(16,14161666199),(17,12323479003405136551950),(21,12281856078),(24,9187577556224219463794),(28,9335043359741347110944),(30,1035858704312188975),(34,1139547049529114656),(35,138553095487520),(37,117655328120864),(38,7261870225915882372859095769604143),(41,1116998823077904544),(42,626472924366038432229672476704),(45,420),(47,1581239),(48,986406526230118514),(61,76171477301759365123334177),(62,193519885615136),(69,623996741834741925980799418482),(73,128657490829387),(76,34155401386890355515187232),(79,1022603459960624828984276213807),(82,76473745627646373356224626),(86,9335169528161147633857),(97,9335174030109829611634),(100,9335106449724656681007),(112,132504104444049),(113,1657386792527913033),(122,11437526317885521584175),(124,15053083660431359811636),(125,12148170866),(133,14698127515),(135,14698111115),(138,626472924366146531821647741042),(142,98415552807026),(146,138555109883936),(147,12953559197),(152,35737282355232),(158,12617924762),(163,1761313),(168,942113),(173,16980123837),(187,106115221569709),(190,12766200854579914702939),(194,1080992568866095151),(202,139104060408001),(212,16643465271),(215,1116998822071083153),(219,139101174431920),(229,139104597409985),(231,136903292002418),(234,124259243548786),(235,206724829970487),(239,1581245),(243,139101174382762),(255,136901547188390),(269,1053945678844493871),(273,139104597278913),(274,1053962723153567791),(278,35737819201558),(280,1053962723153600659),(285,16174719090),(286,1080899648388194336),(289,704545),(291,136352395313325),(295,432),(296,132503232192657),(309,139104395952301),(311,311),(318,4206132396423546994706),(325,990912328974811250),(332,138554170466413),(340,9335174024612539981938),(348,8855473096551423475744),(351,120410953375858),(388,1017933926738837618),(405,1135039062124118048),(428,1572897),(434,9150666037728257966112),(447,871580820129452313877412438048),(452,101708516966422),(456,562985690770808864),(458,1139547610090717298),(462,132505379938449),(473,4464621029225755238432),(492,16711688225),(500,4169450606598894059600),(501,63140865398124028405534711678618968136),(513,8670960626972531286130),(516,428),(523,1612345298024603689),(527,1585329197147611168),(529,16913219677),(542,416),(546,139104664330354),(547,1693419988130136120),(576,134704335839346),(584,1139534964968824946),(588,136355549659168),(605,3247018814125625311254),(608,6174736416),(659,413),(677,4362526768),(684,544999334170386520),(696,309519165923766793322409361440),(750,986407080079450226),(763,972895731106365619),(765,1099002568590942322),(798,9187460452737296728210),(814,1139547609687883890),(815,16643530809),(836,963870383936430159),(866,1139547610761625714),(879,136355549855927),(880,8154429267762761384050),(894,224853617901608),(899,508942496047685664),(921,1277985),(925,3547439),(929,14362787863),(935,3547447),(953,986406525491798130),(969,14020088509751939129436),(975,986407080079573106),(977,3416411),(981,70730241089747271422132338),(987,35738154885152),(994,3449191),(1000,3383659),(1036,139104932995265),(1155,14832836817),(1158,139104395559032),(1168,13872496542763753201752),(1203,12987070839973460172832),(1212,3514721),(1214,508942495779250208),(1217,3449143),(1238,3416445),(1244,3383631),(1260,128650578813027),(1264,3481969),(1269,3449203),(1301,131957099831405),(1330,13577366650333239574576),(1336,134704738697353),(1360,2031705),(1379,36271648864101102147436584),(1383,132504104632497),(1391,16107814993),(1431,100065692762251),(1432,1058466873409683661),(1486,16644776141),(1500,6174736449),(1508,1117010919316668566),(1545,136903762043084),(1573,972895731106365586),(1591,126457662332999),(1627,9187577558973266985127),(1688,106114953126033),(1721,100065961238662),(1741,37783101309053563033845792),(1934,869295894964707473),(1937,1179681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546102 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x3c0b381ff0cbd 0xb2402f8865098a 0x32dc0ff400f882e 0x120c32486610dbe) (w 0x21a4005800910d6 0x1c1c1648295001e 0x2194219887112fa 0x93c39d89d900be)) (q (w 0x21b402d89eb0f8a 0x3400a886f002e 0x4c30a80050026 0x13b425d400582a2) (w 0x2e55080988013 0x2cba007c0050551 0x4e03087ab0462 0x184c02a800b10e1))) (q (q (w 0x219c1ac8005001a 0x2e432886105a2 0x21dc293801b0a95 0xf4110827c802b) (w 0x34c09887b70a96 0x2c4368171045a 0xd640068005002a 0x219443082d110ce)) (q (w 0x3406180548017 0x197c0224015800a 0x561ac8865002a 0x149413580391219) (w 0x13b403e8bb915be 0x21944bc801510d2 0x4200ac3590812 0x5443b801b0722)))) (q (q (q (w 0x3429388650262 0xd6400580050056 0x174c1028a648017 0x219411e88608023) (w 0x1400584330056 0x241c1454015801a 0xec43b983f3089e 0xc24625811d1826)) (q (w 0x10cc01582bf03aa 0x52001c003000a 0x3d2005c00b0c2a 0x5e436801584de) (w 0x17ea005c3590015 0x6e00f81cb0bae 0x2f2406881a90569 0x6c436844502e2))) (q (q (w 0x1d3c00682bf10c2 0x186400f80a5049e 0x6e005800500be 0x139415c892106c9) (w 0x19840f384810bee 0x40ca82230bb6 0x29429388050036 0x17c308861910e2)) (q (w 0x6e0058005003e 0x1432e800f0001 0x149c40281d6801f 0x3c056866110c2) (w 0x7c0ad805f0c26 0x26a007c01b0016 0x2e74538806b0ee6 0x64128811d073a))))) (q (q (q (q (w 0xc2408781571896 0x1c15f88610bf6 0x12440ea805f0026 0x56c40c8053003e) (w 0x1e002800b0476 0x139401e84471125 0x97c24085f70592 0x18ec33080c9036e)) (q (w 0x654111826b100a 0x206400380010a4e 0x3400781850afe 0x2c002801f00be) (w 0x17840ea40018036 0x100c6258d730dc2 0x2c02f879f0bba 0x55a003c005057e))) (q (q (w 0x3e1c283831a62 0x1a9404f85730061 0xdfc3d6800f0592 0x73c02f886703be) (w 0x1864308887110da 0x304c5988543001a 0x1415f800b000e 0x218430880010656)) (q (w 0x21d2003c00b00be 0x1864433886d0766 0x2184003861110e2 0x22003c00b00be) (w 0x21a43088c6f15be 0x2c02f80070e86 0x3e43c940078c32 0x8ac4d68ac70dfa)))) (q (q (q (w 0x15c43d781e5067a 0x14e420f83e91b36 0x42c625884709ca 0x17c1128013057e) (w 0x14347800d0016 0x1c000887710de 0x8a004c86708ae 0x26e43e889e10022)) (q (w 0x24c4b387ad0f66 0x21bc006800910d6 0x115c003800110ee 0x21c4433804b10ce) (w 0x161400380010532 0x108c0be40098c26 0x1d0c184813d10d6 0xb2401e82b504be))) (q (q (w 0x15fc00281df0706 0x1e8c02d898302e2 0x17c430886d087a 0x8ec567800d0016) (w 0x2c0028009030a 0x2600680070002 0x3e00486130931 0x21d4344808b0249)) (q (w 0x3c2bf886710da 0x1400080070012 0x187c000c00b00be 0x8431e8114800f) (w 0x1b1400183950856 0x75430a815b0cba 0x2c00f861b0afe 0x91c0644009800a)))))) (q (q (q (q (w 0xf2007c00b001a 0x3c12f800d0352 0x430d80070012 0x22342ac88928023) (w 0x120462584e50022 0x240568661001e 0x1854438857f03aa 0x17c002801f0c36)) (q (w 0x2600380010016 0x97c16481770435 0x3e00682b7056a 0x108c02383eb0981) (w 0x38c00787430006 0x21c40ef81711456 0x20444c1886d10ee 0x34293805b0fc6))) (q (q (w 0x1854347800900be 0x4002861b0afe 0x17c43080070016 0x13443840038016) (w 0x260c3e288690c2a 0x21d402d801505b2 0xc000800d10da 0x2c02f8861000e)) (q (w 0x186403d886c8003 0x38400f805f10c2 0x1ccc79183d9028e 0x3c72001c00b0002) (w 0x3ec0b2824d0712 0x34001821b04be 0x51c3a18861000a 0xf640d7812700be)))) (q (w 0x2c00087331e46 0x3430f80168007 0x21d402f88610486 0xc000800b07b2) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h31 h55 h59 h61 h76 h79 h95 h97 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2546102 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3849,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1129,Z1894,Z2788⟩,⟨⟨Z332,Z4030,Z332,Z332⟩,Z1274,Z2074,Z3003⟩,⟨⟨(R Z639 u15 15),Z4167,(R Z639 u15 15),(R Z639 u15 15)⟩,Z1455,Z2257,Z3335⟩,⟨Z951,(R Z1653 u95 95),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3661⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1184,(R u98 Z1937 98),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z405,Z4060,Z405,Z405⟩,(R u82 Z1323 82),(R Z2114 u97 97),Z3111⟩,⟨Z681,Z1501,(R Z2327 u125 125),Z3495⟩,⟨(R u82 Z997 82),Z1765,Z2647,Z3733⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3915,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1214,(R Z1984 u55 55),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z450 65),Z4109,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1389 u95 95) u123 123),(R u98 Z2161 98),(R Z3201 u61 61)⟩,⟨Z777,Z1526,Z2363,Z3560⟩,⟨Z1039,(R u34 Z1801 34),Z2693,Z3784⟩⟩,⟨⟨⟨Z277,(R (R Z3964 u15 15) u79 79),Z277,Z277⟩,Z1236,(R u48 Z2028 48),Z2965⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4131,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,(R u12 Z1411 12),(R (R Z2221 u111 111) u123 123),(R u63 Z3268 63)⟩,⟨(R u82 Z907 82),Z1546,(R u48 Z2440 48),Z3614⟩,⟨(R u18 Z1077 18),Z1852,(R u119 Z2738 119),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3861,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1141,(R Z1903 u97 97),(R Z2800 u114 114)⟩,⟨⟨(R Z350 u79 79),Z4038,(R Z350 u79 79),(R Z350 u79 79)⟩,(R Z1285 u81 81),(R Z2086 u33 33),(R Z3015 u114 114)⟩,⟨Z653,(R (R Z1473 u31 31) u61 61),Z2285,Z3384⟩,⟨Z963,(R (R Z1657 u95 95) u128 128),(R (R Z2615 u55 55) u59 59),Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3896,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,(R u98 Z1944 98),Z2871⟩,⟨⟨(R u1 Z421 1),Z4067,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1337,(R u34 Z2122 34),(R (R Z3118 u123 123) u128 128)⟩,⟨Z700,Z1506,(R u48 Z2331 48),Z3506⟩,⟨(R u82 Z1007 82),Z1777,Z2655,Z3745⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3945,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1223,(R u119 Z1994 119),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u12 Z471 12),Z4113,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1394,Z2185,Z3223⟩,⟨(R u48 Z792 48),Z1530,Z2375,Z3575⟩,⟨Z1051,(R u34 Z1813 34),Z2706,Z3791⟩⟩,⟨⟨⟨Z289,(R (R Z3970 u15 15) u79 79),Z289,Z289⟩,Z1247,Z2041,Z2971⟩,⟨⟨(R u12 Z575 12),Z4155,(R u12 Z575 12),(R u12 Z575 12)⟩,Z1421,(R u48 Z2228 48),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z922,Z1606,(R u48 Z2457 48),Z3618⟩,⟨(R u18 Z1094 18),Z1867,Z2753,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3873,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z1911 34),(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z377,Z4046,Z377,Z377⟩,(R u18 Z1293 18),Z2093,Z3085⟩,⟨(R Z665 u79 79),Z1490,(R Z2302 u61 61),Z3439⟩,⟨Z970,(R u98 Z1735 98),(R u119 Z2621 119),Z3697⟩⟩,⟨⟨⟨Z173,Z3902,Z173,Z173⟩,Z1192,Z1955,(R Z2880 u55 55)⟩,⟨⟨Z429,Z4074,Z429,Z429⟩,(R (R Z1363 u31 31) u59 59),(R u34 Z2134 34),Z3177⟩,⟨Z713,Z1510,(R u48 Z2341 48),Z3536⟩,⟨(R u82 Z1011 82),Z1790,(R Z2671 u50 50),Z3760⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3951,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1227,Z2011,Z2946⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,(R u12 Z1400 12),(R Z2196 u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u48 (R u12 Z796 12) 48),Z1535,(R Z2379 u112 112),Z3589⟩,⟨Z1063,(R u98 Z1829 98),(R (R Z2722 u55 55) u61 61),Z3801⟩⟩,⟨⟨⟨Z306,(R (R Z3977 u15 15) u79 79),Z306,Z306⟩,(R Z1256 u17 17),Z2053,(R Z2989 u50 50)⟩,⟨⟨(R u12 Z590 12),Z4159,(R u12 Z590 12),(R u12 Z590 12)⟩,Z1429,(R u48 Z2235 48),Z3318⟩,⟨Z935,Z1623,(R u48 Z2461 48),Z3633⟩,⟨(R u82 Z1109 82),(R Z1877 u33 33),Z2761,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3878,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u119 Z1168 119),(R u34 Z1918 34),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z401,Z4053,Z401,Z401⟩,(R u18 Z1306 18),Z2106,(R Z3092 u59 59)⟩,⟨(R Z670 u79 79),(R (R Z1497 u95 95) u125 125),Z2320,Z3488⟩,⟨(R u18 Z983 18),Z1746,(R u119 Z2632 119),Z3719⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z3908,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1202,Z1971,(R u119 Z2888 119)⟩,⟨⟨(R u65 Z443 65),Z4078,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1369,(R u98 Z2154 98),Z3197⟩,⟨Z720,Z1515,(R u48 Z2345 48),Z3542⟩,⟨Z1027,(R Z1795 u97 97),Z2682,Z3764⟩⟩,⟨⟨⟨Z244,Z3958,Z244,Z244⟩,Z1231,(R u48 Z2020 48),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z532,Z4127,Z532,Z532⟩,(R u12 Z1404 12),Z2211,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),Z1540,(R u63 (R u48 Z2390 48) 63),Z3596⟩,⟨(R Z1072 u81 81),(R u98 Z1839 98),(R u119 Z2729 119),Z3808⟩⟩,⟨⟨⟨Z319,Z4017,Z319,Z319⟩,Z1264,Z2064,Z2994⟩,⟨⟨Z626,Z4163,Z626,Z626⟩,(R Z1444 u76 76),(R u48 (R u12 Z2241 12) 48),Z3325⟩,⟨(R Z940 u17 17),(R Z1631 u31 31),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3641⟩,⟨(R u82 Z1119 82),Z1887,(R Z2778 u50 50),Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1130,Z1898,Z2793⟩,⟨⟨Z333,Z4032,Z333,Z333⟩,Z1277,Z2076,Z3004⟩,⟨Z650,(R (R Z1469 u31 31) u61 61),(R (R Z2271 u76 76) u112 112),Z3337⟩,⟨Z952,(R (R Z1654 u95 95) u128 128),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3663⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1185,(R u98 Z1938 98),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z406,Z4061,Z406,Z406⟩,(R u82 Z1325 82),(R Z2115 u97 97),Z3112⟩,⟨Z687,Z1502,(R (R Z2328 u111 111) u125 125),Z3496⟩,⟨(R u82 Z998 82),Z1766,Z2652,Z3735⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3916,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1216,Z1985,Z2912⟩,⟨⟨(R u65 Z452 65),Z4110,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1390 u95 95) u123 123),(R u98 Z2163 98),Z3220⟩,⟨(R u12 Z789 12),Z1527,Z2364,Z3561⟩,⟨Z1043,(R u34 Z1802 34),(R Z2696 u114 114),Z3786⟩⟩,⟨⟨⟨Z281,(R (R Z3965 u15 15) u79 79),Z281,Z281⟩,Z1239,(R u48 Z2029 48),Z2966⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4132,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,Z1412,(R (R Z2222 u111 111) u123 123),(R u63 Z3269 63)⟩,⟨(R u82 Z910 82),Z1547,(R u48 Z2446 48),Z3615⟩,⟨(R u18 Z1081 18),Z1854,(R u119 Z2739 119),Z3826⟩⟩⟩,⟨⟨⟨⟨Z88,Z3864,Z88,Z88⟩,(R (R Z1151 u31 31) u55 55),Z1905,(R Z2801 u114 114)⟩,⟨⟨(R Z351 u79 79),Z4040,(R Z351 u79 79),(R Z351 u79 79)⟩,(R Z1286 u81 81),(R Z2088 u33 33),(R Z3016 u114 114)⟩,⟨Z654,Z1478,(R Z2297 u61 61),Z3397⟩,⟨(R Z964 u81 81),(R u34 Z1720 34),(R (R Z2616 u55 55) u59 59),Z3682⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3897 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,(R u98 Z1948 98),Z2872⟩,⟨⟨(R u1 Z423 1),Z4068,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1341,(R u34 Z2125 34),(R (R Z3119 u123 123) u128 128)⟩,⟨Z701,Z1507,(R u48 Z2332 48),Z3517⟩,⟨(R u82 Z1008 82),Z1779,Z2656,Z3756⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3946,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1224,(R u119 Z1996 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u12 Z472 12),Z4114,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1395,(R Z2191 u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u48 Z793 48),Z1532,(R Z2376 u112 112),Z3577⟩,⟨Z1052,(R u98 Z1826 98),Z2707,Z3794⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z3971 u15 15) u79 79),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1248,Z2043,Z2972⟩,⟨⟨(R u12 Z581 12),Z4156,(R u12 Z581 12),(R u12 Z581 12)⟩,Z1424,(R u48 Z2229 48),(R u63 Z3273 63)⟩,⟨Z924,Z1617,(R u48 Z2458 48),Z3619⟩,⟨(R u82 Z1103 82),Z1868,Z2755,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1156,(R u34 Z1912 34),(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z378,Z4048,Z378,Z378⟩,(R u18 Z1297 18),Z2096,Z3086⟩,⟨(R Z666 u79 79),(R Z1494 u95 95),Z2307,Z3445⟩,⟨(R u18 Z971 18),(R u98 Z1736 98),Z2623,Z3704⟩⟩,⟨⟨⟨Z174,Z3903,Z174,Z174⟩,Z1197,Z1958,(R Z2881 u55 55)⟩,⟨⟨(R u65 Z437 65),Z4075,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1364 u31 31) u59 59),(R u98 Z2145 98),Z3194⟩,⟨Z717,Z1512,(R u48 Z2342 48),Z3538⟩,⟨(R u82 Z1012 82),Z1792,(R Z2673 u50 50),Z3761⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3955,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1228,(R u48 Z2013 48),Z2947⟩,⟨⟨(R u12 Z515 12),Z4121,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1401,Z2198,(R Z3228 u125 125)⟩,⟨(R u48 Z797 48),Z1536,(R Z2381 u112 112),Z3591⟩,⟨Z1064,(R u98 Z1836 98),(R (R Z2724 u55 55) u61 61),Z3803⟩⟩,⟨⟨⟨Z307,(R (R Z3978 u15 15) u79 79),Z307,Z307⟩,(R Z1259 u17 17),Z2056,(R Z2990 u50 50)⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,Z1433,(R u48 (R u12 Z2236 12) 48),Z3319⟩,⟨Z936,(R Z1628 u31 31),Z2488,Z3635⟩,⟨(R u82 Z1113 82),Z1880,Z2762,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u119 Z1171 119),(R u34 Z1922 34),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z402,Z4054,Z402,Z402⟩,(R u82 Z1316 82),Z2109,(R Z3093 u59 59)⟩,⟨Z671,(R Z1498 u125 125),(R (R Z2323 u111 111) u125 125),Z3489⟩,⟨(R u18 Z984 18),Z1752,(R u119 Z2633 119),Z3721⟩⟩,⟨⟨⟨Z194,Z3912,Z194,Z194⟩,Z1210,(R Z1979 u55 55),(R u119 Z2889 119)⟩,⟨⟨(R u65 Z446 65),Z4103,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1370,(R u98 Z2157 98),(R Z3198 u61 61)⟩,⟨Z721,Z1516,Z2354,Z3543⟩,⟨Z1032,(R Z1796 u97 97),Z2690,Z3765⟩⟩,⟨⟨⟨Z247,Z3959,Z247,Z247⟩,Z1232,Z2021,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z554,Z4128,Z554,Z554⟩,(R u12 Z1406 12),(R (R Z2217 u111 111) u123 123),(R u63 Z3265 63)⟩,⟨(R u18 Z890 18),Z1541,(R u63 Z2394 63),Z3602⟩,⟨(R Z1074 u81 81),(R u98 Z1840 98),(R u119 Z2730 119),Z3810⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4019,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1265,Z2067,Z2995⟩,⟨⟨Z628,Z4164,Z628,Z628⟩,(R Z1446 u76 76),(R u48 (R u12 Z2242 12) 48),Z3327⟩,⟨(R Z941 u17 17),Z1643,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3642⟩,⟨(R u82 Z1120 82),Z1888,(R Z2779 u50 50),Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1132,(R Z1899 u97 97),Z2794⟩,⟨⟨Z342,Z4034,Z342,Z342⟩,Z1280,Z2080,Z3010⟩,⟨Z651,(R (R Z1470 u31 31) u61 61),(R (R Z2275 u76 76) u112 112),Z3339⟩,⟨Z960,(R (R Z1655 u95 95) u128 128),Z2594,Z3665⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1186,(R u98 Z1942 98),(R u119 Z2855 119)⟩,⟨⟨(R u1 Z417 1),Z4063,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1329 82),Z2117,Z3113⟩,⟨Z694,Z1503,Z2329,Z3498⟩,⟨(R u82 Z999 82),(R Z1768 u33 33),Z2653,Z3739⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3917,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1217,(R u119 Z1987 119),Z2922⟩,⟨⟨(R u12 Z460 12),Z4111,(R u12 Z460 12),(R u12 Z460 12)⟩,(R (R Z1392 u95 95) u123 123),Z2170,Z3221⟩,⟨(R u48 (R u12 Z790 12) 48),Z1528,Z2365,Z3572⟩,⟨(R Z1044 u17 17),(R u34 Z1810 34),(R Z2697 u114 114),Z3787⟩⟩,⟨⟨⟨Z287,(R (R Z3966 u15 15) u79 79),Z287,Z287⟩,Z1242,(R u48 Z2031 48),Z2968⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4153,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,(R u12 Z1413 12),Z2223,(R u63 (R u48 Z3270 48) 63)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1551,(R u48 Z2450 48),Z3616⟩,⟨(R u18 Z1087 18),Z1855,(R u119 Z2742 119),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z1906 34),(R Z2802 u114 114)⟩,⟨⟨Z353,Z4044,Z353,Z353⟩,Z1288,(R Z2089 u33 33),(R Z3017 u114 114)⟩,⟨Z663,Z1479,(R Z2299 u61 61),Z3399⟩,⟨(R Z965 u81 81),(R u34 Z1723 34),(R (R Z2619 u55 55) u59 59),Z3684⟩⟩,⟨⟨⟨Z139,Z3900,Z139,Z139⟩,Z1190,(R u98 Z1949 98),Z2875⟩,⟨⟨(R u1 Z424 1),Z4069,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1343,(R u34 Z2128 34),(R (R Z3120 u123 123) u128 128)⟩,⟨Z705,Z1508,(R u48 Z2333 48),Z3521⟩,⟨(R u82 Z1009 82),Z1780,Z2664,Z3758⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3949,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1225,(R u119 Z2003 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4118,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,Z1398,(R Z2193 u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u12 Z794 12),Z1533,(R Z2377 u112 112),Z3578⟩,⟨Z1057,(R u98 Z1827 98),Z2719,Z3799⟩⟩,⟨⟨⟨Z300,(R (R Z3975 u15 15) u79 79),Z300,Z300⟩,Z1251,Z2044,Z2977⟩,⟨⟨(R u12 Z585 12),Z4157,(R u12 Z585 12),(R u12 Z585 12)⟩,Z1425,(R u48 (R u12 Z2230 12) 48),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z926,Z1618,(R u48 Z2459 48),Z3620⟩,⟨(R u82 Z1107 82),Z1872,Z2756,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u119 Z1159 119),(R u34 Z1916 34),(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z379,Z4049,Z379,Z379⟩,(R u18 Z1299 18),Z2102,Z3087⟩,⟨(R Z667 u79 79),(R (R Z1495 u95 95) u125 125),Z2309,Z3452⟩,⟨(R u18 Z972 18),(R u98 Z1739 98),(R u119 Z2626 119),Z3706⟩⟩,⟨⟨⟨Z186,Z3906,Z186,Z186⟩,Z1199,Z1959,(R Z2883 u55 55)⟩,⟨⟨(R u65 Z440 65),Z4076,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1366 u31 31) u59 59),(R u98 Z2148 98),Z3195⟩,⟨Z718,Z1513,(R u48 Z2343 48),Z3539⟩,⟨Z1023,(R Z1793 u97 97),Z2678,Z3762⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3956,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1229,(R u48 Z2016 48),Z2948⟩,⟨⟨(R u12 Z522 12),Z4122,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u12 Z1402 12),Z2200,(R Z3229 u128 128)⟩,⟨Z817,Z1538,(R u63 (R u48 Z2385 48) 63),Z3594⟩,⟨Z1069,(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),Z3805⟩⟩,⟨⟨⟨Z310,(R (R Z3979 u15 15) u79 79),Z310,Z310⟩,(R Z1260 u17 17),(R Z2058 u112 112),(R Z2991 u50 50)⟩,⟨⟨Z624,Z4161,Z624,Z624⟩,Z1438,(R u12 Z2239 12),Z3321⟩,⟨Z937,(R Z1629 u31 31),Z2499,Z3637⟩,⟨(R u82 Z1114 82),Z1882,Z2767,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1176 u95 95),(R u98 Z1932 98),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z403,Z4055,Z403,Z403⟩,(R u82 Z1319 82),(R Z2111 u97 97),(R Z3094 u59 59)⟩,⟨Z674,(R (R Z1499 u95 95) u125 125),(R (R Z2325 u111 111) u125 125),Z3491⟩,⟨(R u18 Z985 18),Z1754,Z2636,Z3722⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3913,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1211,(R Z1982 u55 55),(R u119 Z2895 119)⟩,⟨⟨(R u65 Z447 65),Z4104,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1375,(R u98 Z2158 98),(R Z3199 u61 61)⟩,⟨Z722,Z1519,Z2361,Z3553⟩,⟨Z1037,Z1799,Z2691,Z3773⟩⟩,⟨⟨⟨Z275,Z3960,Z275,Z275⟩,Z1233,(R u48 Z2025 48),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z558,Z4129,Z558,Z558⟩,Z1407,(R (R Z2219 u111 111) u123 123),(R u63 Z3266 63)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1542,(R u63 Z2396 63),Z3603⟩,⟨(R Z1075 u81 81),(R u98 Z1841 98),Z2733,Z3813⟩⟩,⟨⟨⟨Z329,Z4022,Z329,Z329⟩,Z1268,Z2068,Z2997⟩,⟨⟨Z637,Z4165,Z637,Z637⟩,Z1447,(R u12 Z2243 12),Z3328⟩,⟨Z948,Z1646,Z2525,Z3644⟩,⟨(R u82 Z1121 82),Z1892,Z2781,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1135,(R Z1901 u97 97),Z2799⟩,⟨⟨(R Z347 u79 79),Z4035,(R Z347 u79 79),(R Z347 u79 79)⟩,(R Z1282 u81 81),Z2083,(R Z3013 u114 114)⟩,⟨Z652,(R (R Z1471 u31 31) u61 61),Z2276,Z3341⟩,⟨Z961,(R (R Z1656 u95 95) u128 128),Z2597,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1187,(R u98 Z1943 98),Z2859⟩,⟨⟨(R u1 Z420 1),Z4064,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1332 82),(R u34 Z2119 34),Z3117⟩,⟨Z695,Z1504,(R u48 Z2330 48),Z3500⟩,⟨(R u82 Z1000 82),(R Z1770 u33 33),Z2654,Z3741⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z3940 u15 15) u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1222,(R u119 Z1990 119),Z2932⟩,⟨⟨Z466,Z4112,Z466,Z466⟩,(R (R Z1393 u95 95) u123 123),Z2179,Z3222⟩,⟨Z791,Z1529,Z2374,Z3574⟩,⟨(R Z1048 u17 17),(R u34 Z1811 34),Z2700,Z3789⟩⟩,⟨⟨⟨Z288,(R (R Z3969 u15 15) u79 79),Z288,Z288⟩,Z1245,Z2040,Z2969⟩,⟨⟨(R u12 Z571 12),Z4154,(R u12 Z571 12),(R u12 Z571 12)⟩,(R u12 Z1414 12),(R u48 Z2224 48),(R u63 Z3271 63)⟩,⟨Z917,Z1552,(R u48 Z2456 48),Z3617⟩,⟨(R u18 Z1089 18),Z1866,(R Z2751 u125 125),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z1910 34),(R Z2805 u114 114)⟩,⟨⟨Z363,Z4045,Z363,Z363⟩,(R u18 Z1290 18),Z2091,Z3071⟩,⟨Z664,Z1481,(R Z2300 u61 61),Z3408⟩,⟨(R Z966 u81 81),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2620 u55 55) u59 59),Z3686⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3901,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1191,(R u98 Z1950 98),Z2878⟩,⟨⟨(R u1 Z426 1),Z4073,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1344,(R u34 Z2131 34),(R (R Z3122 u123 123) u128 128)⟩,⟨Z707,Z1509,Z2339,Z3524⟩,⟨(R u82 Z1010 82),Z1789,Z2665,Z3759⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3950,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1226,(R Z2006 u111 111),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4119,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1399,(R Z2195 u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u48 (R u12 Z795 12) 48),Z1534,(R Z2378 u112 112),Z3579⟩,⟨Z1058,(R u98 Z1828 98),(R (R Z2721 u55 55) u61 61),Z3800⟩⟩,⟨⟨⟨Z303,(R (R Z3976 u15 15) u79 79),Z303,Z303⟩,Z1254,Z2047,Z2978⟩,⟨⟨(R u12 Z588 12),Z4158,(R u12 Z588 12),(R u12 Z588 12)⟩,Z1427,(R u12 Z2233 12),Z3317⟩,⟨Z934,Z1620,(R u48 Z2460 48),Z3632⟩,⟨(R u82 Z1108 82),(R Z1874 u33 33),Z2757,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3877,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u119 Z1162 119),(R u34 Z1917 34),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z400,Z4050,Z400,Z400⟩,(R u18 Z1303 18),Z2103,Z3091⟩,⟨(R Z668 u79 79),(R (R Z1496 u95 95) u125 125),Z2311,Z3458⟩,⟨(R u18 Z981 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u119 Z2627 119),Z3716⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3907,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1200,Z1965,(R Z2884 u55 55)⟩,⟨⟨(R u65 Z441 65),Z4077,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1367 u31 31) u59 59),(R u98 Z2151 98),Z3196⟩,⟨Z719,Z1514,(R u48 Z2344 48),Z3540⟩,⟨Z1025,(R Z1794 u97 97),Z2681,Z3763⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3957,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1230,(R u48 Z2019 48),Z2958⟩,⟨⟨Z528,Z4123,Z528,Z528⟩,Z1403,Z2205,(R u63 Z3235 63)⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),Z1539,(R u63 (R u48 Z2388 48) 63),Z3595⟩,⟨(R Z1071 u81 81),(R u98 Z1838 98),(R u119 Z2727 119),Z3806⟩⟩,⟨⟨⟨Z316,(R (R Z3980 u15 15) u79 79),Z316,Z316⟩,Z1262,(R Z2062 u112 112),Z2992⟩,⟨⟨Z625,Z4162,Z625,Z625⟩,(R Z1441 u76 76),(R u48 Z2240 48),Z3324⟩,⟨(R Z938 u17 17),(R Z1630 u31 31),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3639⟩,⟨(R u82 Z1115 82),Z1886,Z2768,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,(R u98 Z1936 98),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z404,Z4059,Z404,Z404⟩,(R u82 Z1322 82),(R Z2112 u97 97),(R Z3096 u59 59)⟩,⟨Z675,Z1500,(R (R Z2326 u111 111) u125 125),Z3493⟩,⟨(R u18 Z986 18),Z1763,(R Z2644 u123 123),Z3724⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3914,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1213,(R Z1983 u55 55),Z2898⟩,⟨⟨(R u65 Z449 65),Z4108,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1381,(R u98 Z2160 98),(R Z3200 u61 61)⟩,⟨Z723,Z1525,Z2362,Z3559⟩,⟨Z1038,(R u34 Z1800 34),Z2692,Z3774⟩⟩,⟨⟨⟨Z276,(R (R Z3963 u15 15) u79 79),Z276,Z276⟩,Z1235,Z2027,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4130,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,(R u12 Z1410 12),(R Z2220 u123 123),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u82 Z906 82),Z1545,(R u63 Z2399 63),Z3613⟩,⟨Z1076,Z1850,Z2736,Z3817⟩⟩,⟨⟨⟨Z330,Z4028,Z330,Z330⟩,Z1273,Z2070,Z2998⟩,⟨⟨Z638,Z4166,Z638,Z638⟩,Z1452,Z2252,Z3333⟩,⟨Z949,Z1649,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3651⟩,⟨Z1126,Z1893,Z2787,Z3848⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
