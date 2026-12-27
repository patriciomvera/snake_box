import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2568397 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1396149973036711974) (lf 893029) (lf 9664503824)) (node (lf 13892706439) (lf 14564270279) (lf 1925295) (lf 11677769774)) (node (lf 12550627475) (lf 7583965201) (lf 3293443) (lf 16241279077)) (node (lf 58827026554891) (lf 8120901657) (lf 3440987) (lf 58827026554891))) (node (node (lf 9597689991) (lf 32439015923739) (lf 1044962122311188646) (lf 126454038577176)) (node (lf 12013723795) (lf 99740291179273090748661770) (lf 1666395641519816754) (lf 131953610063926)) (node (lf 10403111055) (lf 133605092925651) (lf 3162407) (lf 10403111055)) (node (lf 15906218125) (lf 12765570287955624935450) (lf 3359079) (lf 15906218125))) (node (node (lf 5033385995) (lf 581699) (lf 1925227) (lf 128653330300956)) (node (lf 10268893331) (lf 14027432139) (lf 13724918087123332661300) (lf 15435874371)) (node (lf 1368227) (lf 14564368595) (lf 3522875) (lf 1368227)) (node (lf 1417361) (lf 12839352759550854397980) (lf 3539313) (lf 1417361))) (node (node (lf 25839664226315) (lf 56630151012359) (lf 59930564993069) (lf 1876131)) (node (lf 48930482233367) (lf 14027448523) (lf 136905574121688) (lf 128657222615126)) (node (lf 56628003266567) (lf 118211661586583) (lf 3440975) (lf 56628003266567)) (node (lf 102816619585683) (lf 12987084340327049003088) (lf 3408255) (lf 102816619585683)))) (node (node (node (lf 1204363) (lf 12282388631) (lf 1941733) (lf 131951059927056)) (node (lf 10035389081661512728584) (lf 15638077641) (lf 1080992568866095278) (lf 131953073193006)) (node (lf 14698373275) (lf 1728595) (lf 3482023) (lf 128658296356966)) (node (lf 102816082649227) (lf 136903762043081) (lf 3244381) (lf 102816082649227))) (node (node (lf 11208351879) (lf 11584834533905444192282) (lf 62129454243881) (lf 136349643374616)) (node (lf 14161436819) (lf 129207314800843) (lf 134706483585203) (lf 113262180548666)) (node (lf 1261710) (lf 133605092909203) (lf 3408175) (lf 1261710)) (node (lf 1360121175480811534) (lf 121510733373595) (lf 3309929) (lf 1360121175480811534))) (node (node (lf 10403029131) (lf 696397) (lf 1630362445917470762) (lf 11677319203)) (node (lf 14429659287) (lf 14832771277) (lf 16443662549) (lf 119860592590926)) (node (lf 10773348927599370633250) (lf 14832836821) (lf 3195205) (lf 10773348927599370633250)) (node (lf 131953073684624) (lf 14832803997) (lf 3277173) (lf 131953073684624))) (node (node (lf 43433863536651) (lf 118211393167559) (lf 15906726093) (lf 15704809578)) (node (lf 972861642219094152) (lf 13893165199) (lf 1933532) (lf 14630559834)) (node (lf 127005875364007) (lf 118761685827734) (lf 3162451) (lf 127005875364007)) (node (lf 6863008549520194945170) (lf 12987084340326780502048) (lf 3539327) (lf 6863008549520194945170)))) (node (node (node (lf 1105927) (lf 2039991) (lf 1612345848116297798) (lf 10939990040)) (node (lf 3422724115) (lf 50033081294923) (lf 1657395039200706640) (lf 12214362166)) (node (lf 1286173) (lf 63228026200147) (lf 3326221) (lf 131957099724906)) (node (lf 4094009387) (lf 136903761928345) (lf 3440993) (lf 4094009387))) (node (node (lf 13356032135) (lf 12550815898) (lf 66528037642281) (lf 102265050841116)) (node (lf 954862087519248530) (lf 981897982156300426) (lf 134156727763122) (lf 15369453626)) (node (lf 2214830105) (lf 1089990970819895442) (lf 3522863) (lf 2214830105)) (node (lf 11745419407) (lf 120960977551514) (lf 3244397) (lf 11745419407))) (node (node (lf 11476885643) (lf 1876169) (lf 15906726059) (lf 12482723875)) (node (lf 14429642899) (lf 1695823) (lf 9150688575524852891828) (lf 128656685744206)) (node (lf 1876149) (lf 1761367) (lf 3342661) (lf 1876149)) (node (lf 63225878454323) (lf 778327) (lf 3375481) (lf 63225878454323))) (node (node (lf 113809185431691) (lf 127008023044231) (lf 15906480301) (lf 16241680498)) (node (lf 50031738724379) (lf 5436465225) (lf 778303) (lf 131956025983066)) (node (lf 7046766631) (lf 5973401673) (lf 3424597) (lf 7046766631)) (node (lf 1482805) (lf 106994141352965631956762658) (lf 10939924496) (lf 1482805)))) (node (node (node (lf 4764852231) (lf 136351657132184) (lf 15638257891) (lf 113259898847256)) (node (lf 5570453523) (lf 50033081278475) (lf 1990771) (lf 12214640694)) (node (lf 990878240020267148) (lf 63228026183699) (lf 3178789) (lf 136355548954736)) (node (lf 1417387) (lf 51133398278219) (lf 3539297) (lf 1417387))) (node (node (lf 109961364447366) (lf 33539064438813) (lf 136904835915977) (lf 119857237147676)) (node (lf 30238247673863) (lf 5436448843) (lf 66528306159701) (lf 133053390143546)) (node (lf 319523) (lf 7852433491) (lf 3506487) (lf 319523)) (node (lf 11745419407) (lf 6241869901) (lf 3441009) (lf 11745419407))) (node (node (lf 86321394720907) (lf 1630279) (lf 1062978719843958954) (lf 14362001443)) (node (lf 14429905047) (lf 12322848423588720623686) (lf 1693423836756607064) (lf 119861129461846)) (node (lf 56628003282983) (lf 12617996333166656798742) (lf 3162443) (lf 56628003282983)) (node (lf 63225878437907) (lf 6376054863) (lf 3219847) (lf 63225878437907))) (node (node (lf 13892722831) (lf 5973286983) (lf 1974479) (lf 11677491246)) (node (lf 10537361547) (lf 62127843434513) (lf 1056881) (lf 15704342629)) (node (lf 58827026571307) (lf 8120901717) (lf 3490135) (lf 58827026571307)) (node (lf 16443154611) (lf 1089997568963535010) (lf 9664225296) (lf 16443154611))))) (node (node (node (node (lf 1138823) (lf 1396149973036711958) (lf 958565) (lf 15369109520)) (node (lf 13892968591) (lf 15638012103) (lf 1892559) (lf 15369355310)) (node (lf 14698111123) (lf 114912858316945) (lf 3326211) (lf 16242221170)) (node (lf 58827831861259) (lf 103972048106303450790821912) (lf 3473755) (lf 58827831861259))) (node (node (lf 10134560903) (lf 11584834534455804051498) (lf 1908841) (lf 128653061865496)) (node (lf 14161207443) (lf 99740291233316286277107722) (lf 1666395641519685682) (lf 133053121708086)) (node (lf 10335993998) (lf 133605361361107) (lf 3211559) (lf 10335993998)) (node (lf 1433647) (lf 12765570287405265141786) (lf 3424615) (lf 1433647))) (node (node (lf 5033517067) (lf 614467) (lf 59930565173323) (lf 131951865233436)) (node (lf 118207768879251) (lf 14832738507) (lf 16712114419) (lf 16107044931)) (node (lf 1400995) (lf 14832804051) (lf 3350935) (lf 1400995)) (node (lf 1974445) (lf 14832853205) (lf 3391859) (lf 1974445))) (node (node (lf 25839664226311) (lf 56630687883271) (lf 13429720636300764741676) (lf 15435874339)) (node (lf 10330573015638421454868) (lf 14027448519) (lf 16376496348) (lf 131955757547606)) (node (lf 56628540137479) (lf 118761685926086) (lf 3457359) (lf 56628540137479)) (node (lf 133603213631667) (lf 12986931216839938277408) (lf 3441023) (lf 133603213631667)))) (node (node (node (lf 1335435) (lf 100617260679318) (lf 2007269) (lf 133050571571216)) (node (lf 9731956877) (lf 15638143177) (lf 1974385) (lf 133052584837166)) (node (lf 120409073868947) (lf 50033618231379) (lf 3547567) (lf 131956831289446)) (node (lf 129205167055019) (lf 119311441666201) (lf 3342685) (lf 129205167055019))) (node (node (lf 13355835527) (lf 102816351084699) (lf 66527500755017) (lf 10940022812)) (node (lf 46731190509587) (lf 120410416439435) (lf 133605898215603) (lf 117660227125306)) (node (lf 1228942) (lf 133605361344659) (lf 3440943) (lf 1228942)) (node (lf 1360121175480778766) (lf 120410684874907) (lf 3359083) (lf 1360121175480778766))) (node (node (lf 10403045515) (lf 11953940565911115726914) (lf 1630362445917274154) (lf 11678277678)) (node (lf 118207768879239) (lf 15906513101) (lf 16443662517) (lf 13825253454)) (node (lf 1417379) (lf 16443449557) (lf 3227973) (lf 1417379)) (node (lf 1466419) (lf 14832738461) (lf 3309941) (lf 1466419))) (node (node (lf 43433863536647) (lf 127008023060679) (lf 15906726061) (lf 16107044899)) (node (lf 1269787) (lf 936862535504150670) (lf 16376496348) (lf 15369715802)) (node (lf 127005875298439) (lf 118211594469526) (lf 3277139) (lf 127005875298439)) (node (lf 8929061901273753084066) (lf 1859683) (lf 83572547584016) (lf 8929061901273753084066)))) (node (node (node (lf 2617319431) (lf 1482905) (lf 1612345848116297766) (lf 95667712540696)) (node (lf 1812127763) (lf 58829174317131) (lf 1657395039200673872) (lf 113261912113206)) (node (lf 121506572230805) (lf 63228026216531) (lf 3211535) (lf 133056611369066)) (node (lf 7315234859) (lf 1117012018962530504) (lf 3473761) (lf 7315234859))) (node (node (lf 22541666230281) (lf 12550750362) (lf 108807456308923179341512744) (lf 10469531676)) (node (lf 1237015) (lf 1053955576194228362) (lf 1099011914909499570) (lf 126456320278586)) (node (lf 2214830097) (lf 1089990970954113170) (lf 3408183) (lf 2214830097)) (node (lf 1433767) (lf 120410617757850) (lf 3309933) (lf 1433767))) (node (node (lf 13624369291) (lf 1745101) (lf 130307900334251) (lf 12483584058)) (node (lf 118209782145171) (lf 44535523139655) (lf 2039929) (lf 131955220676686)) (node (lf 125356406571170) (lf 48934106488855) (lf 3211591) (lf 125356406571170)) (node (lf 32439284424723) (lf 778319) (lf 3424633) (lf 32439284424723))) (node (node (lf 9731956871) (lf 1035941177416278150) (lf 8855504637150434525356) (lf 16644333688)) (node (lf 50031738707987) (lf 44535523123217) (lf 210015311609918) (lf 133055537627226)) (node (lf 1400875) (lf 8120901719) (lf 3359063) (lf 1400875)) (node (lf 7852171315) (lf 106994141370980030466244642) (lf 95667175669776) (lf 7852171315)))) (node (node (node (lf 2617434119) (lf 1531963) (lf 128108608643271) (lf 117657945423896)) (node (lf 10134659219) (lf 58829174300683) (lf 64329148555347) (lf 15369420854)) (node (lf 120956816408724) (lf 102157552558725185994768402) (lf 3195173) (lf 136355683172466)) (node (lf 15906218155) (lf 50033349713947) (lf 3162467) (lf 15906218155))) (node (node (lf 1138699) (lf 4228341815) (lf 136905372803273) (lf 10469810204)) (node (lf 47832447000599) (lf 6241755211) (lf 66528306159669) (lf 136351925076026)) (node (lf 352291) (lf 6241853525) (lf 3522871) (lf 352291)) (node (lf 1433773) (lf 6241869853) (lf 3457393) (lf 1433773))) (node (node (lf 95118293082253) (lf 47834058006599) (lf 1941613) (lf 14362632278)) (node (lf 118209782145159) (lf 12322848423588720623630) (lf 1693423836756508760) (lf 14362124374)) (node (lf 56628540153895) (lf 12617996332616565440534) (lf 3342667) (lf 56628540153895)) (node (lf 102816619602099) (lf 6241853521) (lf 3416479) (lf 102816619602099))) (node (node (lf 11745222795) (lf 7047028807) (lf 1974447) (lf 113261375242286)) (node (lf 12550643867) (lf 7583965261) (lf 3162371) (lf 15705350250)) (node (lf 58827831877675) (lf 5973385241) (lf 3211609) (lf 58827831877675)) (node (lf 1482901) (lf 1089999767986790562) (lf 113259361976336) (lf 1482901))))) (node (node (node (node (lf 1204359) (lf 1396149973036613654) (lf 1876195) (lf 126453501706256)) (node (lf 7600842263877932630150) (lf 13490512009) (lf 1892527) (lf 126455514972206)) (node (lf 12550627467) (lf 114912858284177) (lf 3350935) (lf 16643981413)) (node (lf 102816082665643) (lf 136903762043093) (lf 3490139) (lf 102816082665643))) (node (node (lf 13355786375) (lf 11584834534455804051482) (lf 66528037642343) (lf 131951596797976)) (node (lf 12013756563) (lf 120410416455883) (lf 1666395090623021106) (lf 136351656640566)) (node (lf 10335993998) (lf 133605361377491) (lf 3326247) (lf 10335993998)) (node (lf 1360121175480811558) (lf 121510733439179) (lf 3457383) (lf 1360121175480811558))) (node (node (lf 80396297311661228071944203) (lf 680003) (lf 59930564976683) (lf 133051376877596)) (node (lf 10268893319) (lf 15906480331) (lf 136905641320661) (lf 16241279043)) (node (lf 1466531) (lf 16443416787) (lf 3547567) (lf 1466531)) (node (lf 16174653585) (lf 14832853197) (lf 3424627) (lf 16174653585))) (node (node (lf 43431850270727) (lf 98530627489893313900199942) (lf 13429734148748914294828) (lf 15436374118)) (node (lf 10330573015638421454856) (lf 14027448463) (lf 1999084) (lf 133055269191766)) (node (lf 88859811120682653817520134) (lf 972895731106496662) (lf 3490127) (lf 88859811120682653817520134)) (node (lf 133602945163411) (lf 12987084340327049003040) (lf 3473791) (lf 133602945163411)))) (node (node (node (lf 1335443) (lf 1499317) (lf 1892455) (lf 136349106503696)) (node (lf 936828446616682632) (lf 15638012041) (lf 62129722695761) (lf 136351119769646)) (node (lf 120409073868939) (lf 63227757764691) (lf 3383707) (lf 133056342933606)) (node (lf 8633859947400709554314) (lf 136903762043033) (lf 3318163) (lf 8633859947400709554314))) (node (node (lf 11208417415) (lf 102816283967642) (lf 66527500754985) (lf 95667980976156)) (node (lf 86321931657363) (lf 129206509461643) (lf 134156727894226) (lf 119859250413626)) (node (lf 10335993998) (lf 981902380739747986) (lf 3457327) (lf 10335993998)) (node (lf 11142112669538808283150) (lf 120960977617098) (lf 3391851) (lf 11142112669538808283150))) (node (node (lf 11476787339) (lf 1679561) (lf 1630361895557480490) (lf 12214255651)) (node (lf 118209782161559) (lf 15906611405) (lf 16712114389) (lf 15369617486)) (node (lf 1482915) (lf 16443482325) (lf 3260741) (lf 1482915)) (node (lf 32439284441139) (lf 995415378645057692) (lf 3342709) (lf 32439284441139))) (node (node (lf 9961593089371192508422) (lf 127008023109831) (lf 16175177933) (lf 16107462768)) (node (lf 32437539397651) (lf 1712209) (lf 1056863) (lf 126458467762266)) (node (lf 819750800901554310) (lf 1777753) (lf 3293523) (lf 819750800901554310)) (node (lf 8929043885775664726162) (lf 63229100089443) (lf 85771570872336) (lf 8929043885775664726162)))) (node (node (node (lf 1543626759) (lf 2039989) (lf 1612345848116068390) (lf 100065759117336)) (node (lf 5570224147) (lf 58829979623499) (lf 1974509) (lf 117659958689846)) (node (lf 121506572230797) (lf 50033618214931) (lf 3522833) (lf 136355146301546)) (node (lf 4094009357) (lf 1117012018828214424) (lf 3490145) (lf 4094009357))) (node (node (lf 40133852274697) (lf 102816283967642) (lf 108807751456828358694338600) (lf 113260167282716)) (node (lf 30238247673875) (lf 1053962173263995018) (lf 133605831098546) (lf 128655343566906)) (node (lf 2214797329) (lf 5973385299) (lf 3424567) (lf 2214797329)) (node (lf 1433743) (lf 1810525) (lf 3285391) (lf 1433743))) (node (node (lf 13624500363) (lf 1876181) (lf 15772442827) (lf 13825064995)) (node (lf 12282159239) (lf 44535523139599) (lf 66528306077785) (lf 133054732320846)) (node (lf 1368103) (lf 12617996333166656897094) (lf 3342663) (lf 1368103)) (node (lf 63225878470707) (lf 6376087639) (lf 3449251) (lf 63225878470707))) (node (node (lf 113809185431687) (lf 1035945575462789254) (lf 1974507) (lf 100067235512366)) (node (lf 50031738707979) (lf 7583965263) (lf 8658034801) (lf 136354072559706)) (node (lf 32438747504683) (lf 5973401625) (lf 3408215) (lf 32438747504683)) (node (lf 7852236853) (lf 133606435250403) (lf 100065222246416) (lf 7852236853)))) (node (node (node (lf 4764917767) (lf 33539064487979) (lf 15504007367) (lf 119856968712216)) (node (lf 10403094675) (lf 58829979607051) (lf 64329148424243) (lf 126456051843126)) (node (lf 120956816408716) (lf 102158438020455122562727954) (lf 3309861) (lf 120956816408716)) (node (lf 1417357) (lf 12765570287955625001034) (lf 3309923) (lf 1417357))) (node (node (lf 1812062219) (lf 4228341807) (lf 1080992019110461640) (lf 15369207836)) (node (lf 47832446984211) (lf 6241787981) (lf 66528305913909) (lf 13825065027)) (node (lf 417827) (lf 7852499029) (lf 3391803) (lf 417827)) (node (lf 1433745) (lf 6241820701) (lf 3482023) (lf 1433745))) (node (node (lf 112711552966797) (lf 56630687948871) (lf 62129722712141) (lf 14631067738)) (node (lf 7896026202252887867526) (lf 12322848423588720590862) (lf 16712114393) (lf 15369683030)) (node (lf 30239724199943) (lf 119311441748119) (lf 3359055) (lf 30239724199943)) (node (lf 133602945179827) (lf 6241853473) (lf 3359103) (lf 133602945179827))) (node (node (lf 13892706443) (lf 4899528713) (lf 1925351) (lf 117659421818926)) (node (lf 14698127515) (lf 7583965257) (lf 3187075) (lf 16107044965)) (node (lf 32438747488267) (lf 8120901705) (lf 3359067) (lf 32438747488267)) (node (lf 2007221) (lf 827491) (lf 117657408552976) (lf 2007221))))) (node (node (node (node (lf 1335431) (lf 11437260579116744491030) (lf 1908965) (lf 128652524994576)) (node (lf 1187857) (lf 14564335817) (lf 1695919) (lf 128654538260526)) (node (lf 14698111115) (lf 1080978823360118984) (lf 3449251) (lf 16644874360)) (node (lf 129205167038635) (lf 119311441764505) (lf 3539291) (lf 129205167038635))) (node (node (lf 10134610055) (lf 11584834534455803985946) (lf 62129454243913) (lf 133051108442136)) (node (lf 14161240211) (lf 129207314784459) (lf 134706483716275) (lf 12482797626)) (node (lf 1261718) (lf 120410953375891) (lf 3359023) (lf 1261718)) (node (lf 1360112928808026126) (lf 121510733439131) (lf 3178857) (lf 1360112928808026126))) (node (node (lf 9597722763) (lf 811075) (lf 1630362445917470794) (lf 136349911810076)) (node (lf 12282175639) (lf 13758980237) (lf 136905641320629) (lf 117661569302606)) (node (lf 1859747) (lf 14295916693) (lf 3178821) (lf 1859747)) (node (lf 1974417) (lf 14832853149) (lf 3506547) (lf 1974417))) (node (node (lf 43433863553039) (lf 98531217821732469624815622) (lf 16175177963) (lf 15704342563)) (node (lf 10268893333) (lf 13893197967) (lf 1999068) (lf 136353804124246)) (node (lf 100617059360903) (lf 118761685926038) (lf 3539279) (lf 100617059360903)) (node (lf 133603213598867) (lf 12987084340327048937504) (lf 3506559) (lf 133603213598867)))) (node (node (node (lf 89070240874630) (lf 1499289) (lf 57731273252903) (lf 85772107743256)) (node (lf 1204243) (lf 1663051) (lf 13577380161132188991568) (lf 102266795671606)) (node (lf 8043618171440365453450) (lf 47834460741651) (lf 3490059) (lf 136354877866086)) (node (lf 1417261) (lf 136903762026649) (lf 3375457) (lf 1417261))) (node (node (lf 13355901063) (lf 12550815914) (lf 66528037642313) (lf 100066027552796)) (node (lf 954862087250813074) (lf 129207314768011) (lf 134156727894194) (lf 12483076154)) (node (lf 18143888220177) (lf 1089988771796639890) (lf 3506479) (lf 18143888220177)) (node (lf 1433771) (lf 120960977617050) (lf 3457387) (lf 1433771))) (node (node (lf 13624270987) (lf 1745097) (lf 15906726115) (lf 12215148598)) (node (lf 12282159251) (lf 14832738445) (lf 16712114357) (lf 126457662455886)) (node (lf 1482925) (lf 14832803989) (lf 3293509) (lf 1482925)) (node (lf 63225610018867) (lf 778331) (lf 3252619) (lf 63225610018867))) (node (node (lf 9731956875) (lf 118211393151111) (lf 16175177901) (lf 16241279011)) (node (lf 32437539397643) (lf 5436465229) (lf 1056831) (lf 128657491050586)) (node (lf 1035923583015338118) (lf 5973401685) (lf 3342675) (lf 1035923583015338118)) (node (lf 8929061900174174208146) (lf 106993846205060452603936802) (lf 9663963152) (lf 8929061900174174208146)))) (node (node (node (lf 2617368583) (lf 2039961) (lf 1612345298024710182) (lf 102264782405656)) (node (lf 3422773267) (lf 58829979639883) (lf 16175177937) (lf 119858981978166)) (node (lf 86321998758028) (lf 63227757748243) (lf 3522841) (lf 133057014022256)) (node (lf 7315365933) (lf 1794139) (lf 3514795) (lf 7315365933))) (node (node (lf 110511187435657) (lf 33539064504349) (lf 136905372803303) (lf 117658213859356)) (node (lf 47830433718291) (lf 1679437) (lf 2007157) (lf 131953878499386)) (node (lf 1335331) (lf 6241820755) (lf 3473719) (lf 1335331)) (node (lf 11745452175) (lf 6241869909) (lf 3375473) (lf 11745452175))) (node (node (lf 9887797121271134814221) (lf 125358554317000) (lf 15772442795) (lf 13825761358)) (node (lf 14429642887) (lf 44535523106831) (lf 13872528070710125199448) (lf 136353267253326)) (node (lf 30239724216359) (lf 12617996333166656897046) (lf 3375433) (lf 30239724216359)) (node (lf 63225610002451) (lf 6376087631) (lf 3187075) (lf 63225610002451))) (node (node (lf 11745239183) (lf 1646665) (lf 1974503) (lf 102266258800686)) (node (lf 10537361555) (lf 5436465169) (lf 1056889) (lf 15436914790)) (node (lf 25841543503883) (lf 66526426882073) (lf 3424599) (lf 25841543503883)) (node (lf 1482931) (lf 1053968771944571042) (lf 102264245534736) (lf 1482931)))) (node (node (node (lf 4765048839) (lf 33539064487963) (lf 15503777959) (lf 15369175064)) (node (lf 10403111059) (lf 99739700883462732043010058) (lf 1666395641519816786) (lf 128655075131446)) (node (lf 120956816359564) (lf 120410953392339) (lf 3326245) (lf 120956816359564)) (node (lf 1941677) (lf 12765570287955625000986) (lf 3342691) (lf 1941677))) (node (node (lf 5033287691) (lf 4228309039) (lf 1117024664621449416) (lf 126454307012636)) (node (lf 47832446984199) (lf 7315628109) (lf 13724904574675183108148) (lf 14362001475)) (node (lf 811043) (lf 102762974726248130400632852) (lf 3473723) (lf 811043)) (node (lf 1974447) (lf 6241755165) (lf 3506545) (lf 1974447))) (node (node (lf 1171471) (lf 47834057990151) (lf 62129722712109) (lf 1335397)) (node (lf 1253401) (lf 12322848423038629232654) (lf 16712016089) (lf 126458199326806)) (node (lf 56628540203047) (lf 119311441649815) (lf 3408207) (lf 56628540203047)) (node (lf 133603213615283) (lf 6241787937) (lf 3383707) (lf 133603213615283))) (node (node (lf 11745222791) (lf 99135754527527676485877768) (lf 1925327) (lf 119858445107246)) (node (lf 120407060603019) (lf 5436416017) (lf 3195139) (lf 16108003440)) (node (lf 58827831894059) (lf 5973286937) (lf 3391835) (lf 58827831894059)) (node (lf 1499191) (lf 860261) (lf 119856431841296) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6238ec32506c5 0x1c8617a871f87a6 0x1682143c28704ad 0x175429547238bbe) (w 0x1892393c5a30e4b 0x174a394c7190702 0x17542dc472b8baa 0xe2c12b472d8ba6)) (q (w 0x1cc62ef85268e5f 0x1cce2e985d50b21 0x109426b473587d2 0x14342ee84f28e6f) (w 0x1cee2ef858e8e73 0x163c39ec5df0bb9 0x1d061f4873f89e6 0x1cdc20887230ba1))) (q (q (w 0x163428e4723884a 0x1d0e12581490a9e 0x105c3a2c5090b49 0x1cf639e85d08e8f) (w 0xeb23a4c73709e6 0x177c2db474b864a 0x95a3a7c5dd0e9b 0x16c2181c303060a)) (q (w 0x92c231854b0b9e 0x16c60af81a488c7 0x8ba398c7310b6d 0xeec321475183c6) (w 0x179c27947538de2 0x13cc28585e88eab 0x1d6608082308eaf 0x1d6e180813507d1)))) (q (q (q (w 0x1d761e783d10db1 0x3a3afc17f0351 0x16823b0c14503ce 0x7dc0f4474d8e9a) (w 0x1d960cd84e48ec7 0x54a3b3c4c30961 0x32409547698426 0x1db606481268ed7)) (q (w 0x32434a476f8cfa 0x4a23b8c127018e 0x196c00747738106 0x193c03d800e8eeb) (w 0x165c2ca47778cea 0x158e2de85628ef3 0x14bc2b2c5970ac9 0x1dee28385348a5f))) (q (q (w 0x163c2bec5df0af9 0x1dfe2ed853c8efb 0x3a32ec65d001d 0x3dc07c87818ca6) (w 0x178e2f184f28f07 0x13a23abc7570a75 0xe1c3974785833e 0x197403e86c8870f)) (q (w 0x1e1e284852c8e5f 0x196c363807d001d 0x3a3c4c3d307a2 0x102c27146618cc2) (w 0x17542bb478b8812 0x15ce2ef85728aef 0x17923c6c64f001d 0x13cc296878f8b7a))))) (q (q (q (q (w 0x14c23c8c1ab0a5b 0xf1412b45318a16 0x1a541b986a48f27 0x1e5e2b9858e8f2b) (w 0x1da411f81bb0ced 0x194e32986b10d1e 0x196e36e865b02a5 0x8ba3ccc5470495)) (q (w 0x13923cdc143028a 0x1e7e204879d8816 0x147a3b4c79b0ed2 0x4a2282c1490a0a) (w 0x304093451f80f6 0x1aaa3d0c1010f37 0x51410547a387a2 0x40432e47a58282))) (q (q (w 0x4b23d3c109020a 0x4b23d4c10500f6 0x1dfc29947ab8106 0x1ebe26184ae8f5b) (w 0x15723d8c103024d 0x1ece2c7855d8bbe 0x15d42bfc5db0afd 0x13823dac39f0aeb)) (q (w 0x13dc35247b78986 0x1c9639285348f73 0x17542b047bb8356 0x1ef621284148ac3) (w 0x3a3dfc64b001d 0x44c05847a58f4a 0x3a058c09d069e 0x13dc38746578cae)))) (q (q (q (w 0x101420584ac8f83 0x5be0a0816e8f87 0x1c622f3c5970bcd 0x8ba3e2c4f909ee) (w 0x14242dd47c783b6 0x19f41b9868c8a13 0x16ae2ef85aa8b77 0x862396c72d09b5)) (q (w 0x17542e247c9829e 0xecc16182b28b8b 0x20400747cb875e 0x1a5c0af86ec8f9b) (w 0x1f462e884da8f9f 0x1f4e06b80d1001d 0x8023eac1f70461 0x7540bf81ad0e4a))) (q (q (w 0x175c27d47d789e2 0x52400085190fb3 0x5e60bc81810fb7 0x170a0c0c38109b1) (w 0x5fc0d647dd8bb6 0x13f427d80008fbf 0x13f63d6820689f7 0x14f43d6c5db0a51)) (q (w 0x1aec0bf868c8a7b 0x1f8e1e986d48fc3 0xeba3f2c3d30d25 0xf4c36447e78212) (w 0x75411447e9879e 0x57c0d647eb89e2 0x142e28585408fdb 0x105a2a0c0b30259)))))) (q (q (q (q (q (w 0x10141fc47ef82be 0x20409543f9828e 0x1fce1e886c68fe3 0x12823fac3010925) (w 0x12dc27147f7896e 0x1fee25b84e68ff3 0x138a396c72d0925 0xf0c3c947fd88ce)) (q (w 0x1fca3c9c3ad0787 0x13c43f647f387a6 0x1ffe05181268fdb 0x170a400c34b09a1) (w 0x116c3fc45c38f5a 0xe9c11947f9893e 0x20161da87fa9007 0xf0a403c10b075d))) (q (q (w 0x202e1d6880984d2 0x8922d7c5bd0b5d 0x5fc22545bd83aa 0x176e2ed85ac901b) (w 0xf4c32b45338a66 0x204625b84e4901f 0x125c239481388b6 0x205622d84e8892f)) (q (w 0x16b240bc50b0445 0x1f43e645ad8f5a 0x8d2327c64f0fca 0xf3c39747ad8212) (w 0x1cbe3f482d10102 0x1bb23e6c15f0401 0xd3427447e5879e 0x206e1e986ce9033)))) (q (q (q (w 0x15622b4c5d70ad1 0x20c3df45598bae 0x15cc2db481d8102 0x208619283b2903f) (w 0xdaa411c5d50b45 0x95a016c02d0062 0x40c09648258692 0x20a6137836a904f)) (q (w 0x20ae10287250349 0x13823fcc7f9088d 0x5bc105482d887a 0x3a418c0a5105f) (w 0x53c0e446118c22 0x16e62dc84929067 0x1bc41ac0390119 0x43ec8546906f))) (q (q (w 0x12041fb45478496 0x74c3ed47d9890a 0x117c0ae8839839a 0x1244102820302e2) (w 0x141c2db85350926 0x6a4293852b0a1a 0x13b627884ed02fe 0x82a283c06f0251)) (q (w 0x14f43f5450d83c6 0x14d61a083ac8a4f 0x1b421fbc40507ed 0xf4c33d453d87a6) (w 0x20f618083e89077 0x16fa41fc07d0255 0xc941b345bf8b2e 0x210e1a684ac9083))))) (q (q (q (q (w 0xd9a422c323075e 0xeba423c36b0502 0x1362424c3b30586 0xf9239ec4f30e7a) (w 0x15fc2f0484b8e7e 0x213e279839d109b 0x214614882990a8d 0xebc1d680530565)) (q (w 0x7e425484d08567 0x2156084823090a7 0x9601282850071 0x215e18a830b0a8d) (w 0x136a42cc1f9045d 0x1cd621283810e6a 0xf9242dc26d06d5 0x156a42ec39f0efa))) (q (q (w 0x415085030a86 0x16562df859490bf 0x80a2dfc0fd0251 0x1bc09147578eae) (w 0xfa43d982d890c3 0x219611a867690c7 0x18b2433c2f5091d 0xfa2434c13101f2)) (q (w 0x179c2bc486b85e2 0x178427945e789e6 0x21b61da84e68bc3 0x16922a8c5510495) (w 0x109420884f30f1e 0x1cec1f045a58d12 0x1d3420845dd8bba 0x15e62cb85788e77)))) (q (q (q (w 0x8a43a6c50b0bd1 0x151429d478f89e6 0xd8c01783668a77 0x132422784ac90df) (w 0x4ac01080e890e3 0x14ec1034021818a 0x21bc139836290e7 0x21de234825690eb)) (q (w 0xf9a438c68310e2 0xd1441648798efa 0x1a0c23482570682 0x207c1aa487b90e2) (w 0x13e417a825d091e 0x21f623f867a903f 0xc8433e85bb103e 0x1a34212846904ae))) (q (q (w 0x116c341868910f6 0xf3c34288710612 0xc8c43b481f88ce 0x1a0c438881f0cfe) (w 0x207e08486768647 0x1f423a7c74f09e5 0x1094208487189f2 0x152e2a5824a90ef)) (q (w 0x12b2191c47d0645 0x130c272487b8986 0x138a440c32310ff 0x192c3e948838986) (w 0x1f4e11d881e8c97 0xf82153c2a70f25 0x92a3c9c3590f2e 0x17542dc454f8a9e))))))) (q (q (q (q (q (q (w 0x12b425b84d70ba6 0x1a1421284f507d6 0x138a2dcc68905ea 0x163c1f085d3876a) (w 0x1c8c2d084b70bbe 0x1a1421284f50822 0x1c8e34482f5079e 0x1c8c12c80c906d5)) (q (w 0x21d41b683950b72 0x1a34191847f0cf6 0x16e439147979102 0x16ec23f867b04ba) (w 0x19fc34686850646 0x1e5c34182a70cfa 0x1a0c12b82a70cfe 0x30c30942a79102))) (q (q (w 0x16e61b6838106ce 0xa9a2eec5dd09e5 0x165c2c242a788ea 0x43608683b28b0b) (w 0x13923a6c74d09e5 0x1e5e15384c50646 0x1a1240fc7490d11 0x207c34245a58b4a)) (q (w 0x220626482a6903f 0xa9c191834909c5 0x8ec33b42a79102 0x1a342dd8722910b) (w 0x97423a84ad07d6 0x1a1423f867b0cfa 0x221e17a83e08e47 0x19fc1d683b50b76)))) (q (q (q (w 0x16842ef858f0e46 0x19f4212825d0822 0x115433d88750d12 0x1a14191847f08ea) (w 0x12b41f587970d1a 0x20ea153c2a71102 0x892153c2a708fe 0x15842d142258e9a)) (q (w 0x158639f83e688ab 0x1e5c34684f7054d 0x13cc426839e854f 0x168e07d82308b43) (w 0x1c822efc25d05b1 0x11f4153472384ba 0x1d36025812a854f 0x84433a4797824e))) (q (q (w 0x213612c82dc9077 0x7ba1fbc14707ed 0x5040b641ef828a 0x5b620584d08283) (w 0x7b21fdc14707f5 0x50c0c641ed828a 0x7ae0a281ea831b 0x11ca0f4c14503d1)) (q (w 0x101c21e44738812 0x10fe203843e887b 0x2072268c1450ec5 0x102c400476380fa) (w 0x1f660a387d89003 0x1f4a40ec40b10a5 0x13d439b47d3847e 0x10ce1ff84328e6f))))) (q (q (q (q (w 0x99a25fc403097d 0x90c15142678482 0xa8612182a08547 0x10d214fc243053d) (w 0x100c260443587fe 0x119620084648983 0xc6a18ec2450639 0x4e40b2431b848a)) (q (w 0x996120826482cb 0xfba1f8c13f07e1 0x4fc1f943ef827e 0x60627b818087e7) (w 0x1d6a24bc409092d 0x83c329475b89f2 0x20f627c883c8ca7 0x5e2429c24310bd))) (q (q (w 0x90c428413b8276 0x21461e9886282f3 0x1e4a42bc24510ad 0xf3c42e479387a2) (w 0x1cd627b873490bb 0x2280c5010001 0x13fc00045038a06 0x11628780448003)) (q (w 0x52227fc5190291 0x14740a4450f8a36 0x14662a4824a8293 0x9fa125c54d0495) (w 0x15c419f427f8aae 0x146e2f484f2867f 0xcfa279c5e509e5 0x165c022433f8baa)))) (q (q (q (w 0x14562a28514808b 0x166a28bc5450a2d 0x175c290451d8bae 0x62ec80008a43) (w 0x1462287c5d90a1d 0x173c2a545198bb2 0x92e2da824a8a8b 0x14022a4c58d0ad9)) (q (w 0x16342a745018b1a 0x14462a185108a97 0x140a292c5430a49 0x53400745038a86) (w 0x51e0a3800e829b 0x3a09bc137001d 0x51400741438286 0x52e0a5800e828b))) (q (q (w 0x3a2a1c65f001d 0x19c4007454d8cca 0x155e336800e8a9f 0x3a2b6c62b001d) (w 0x19a400745718ce6 0x3e2f8800e8b1b 0x54a003c00702a5 0x340a9400b8016)) (q (w 0x54e12383f0801b 0xfca1f7c24707dd 0xff40a943f1848e 0xfbe1fe83ee82a7) (w 0xfea1f8c3fd07e1 0x10143ec43f3880a 0x165e1a2881c87f7 0x177a24bc2cb092d)))))) (q (q (q (q (q (w 0x15fc2af459b852e 0x173e11d883a8b6b 0x175600580070289 0x175e215842d0e85) (w 0x8c22ecc0510319 0xd0c42145df814e 0x12bc1a284b48bcb 0x97c12d85468bd3)) (q (w 0x4a402381188be3 0x28c196411981f2 0x197e054832c8c57 0x19960a985030b3d) (w 0x1efa334c5030add 0x19b6005800d000e 0x19c634182130386 0xdaa339c005021d))) (q (q (w 0x15d41ab474384e2 0x8543364575873e 0x158c16f47d98d06 0x173e2e78676903b) (w 0xd5a41dc34509cd 0x12dc24f48438176 0x218e039812a90bf 0xebc04f80530f7d)) (q (w 0x22061b3886f075a 0x222608381030f7d 0xd9a445c28f0759 0x274057488d8612) (w 0xdaa04ec11f023a 0x11f4343488f8056 0x1de443683e09123 0x224e34482f50eaa)))) (q (q (q (w 0x13a244ac30906c5 0x11d43434897876a 0x226e23684e89133 0x139a336c6830cd9) (w 0x11dc1fb489d8992 0x213e14b884e913f 0xd541ce82d307c1 0x1d542bb857f0ef2)) (q (w 0x99a450c5e30bc2 0xb6c39082678032 0x11dc34248a385ea 0x229e17a85dc914b) (w 0x1552454c3131141 0xc6401e80190a06 0xe8439082db1146 0xd9a451c2f5073a))) (q (q (w 0x22b618488ab8192 0xf2c12b48af893e 0x22b442748b18792 0x22d621284929167) (w 0xa5c44848b785ea 0xb642a982669123 0xdf41ed851905b6 0x22e612c889484cf)) (q (w 0x124245dc721073a 0xcc245ec4e908b6 0x22fe1b483630146 0xe7a460c4750d11) (w 0x17ca461c0eb0612 0x231e09a88c5838e 0x964464c0c906d1 0x22dc34248cb8b4a))))) (q (q (q (q (w 0x1424343847d119b 0x184c1b684f31166 0x1a342dd86890702 0x2346109866c919f) (w 0xe0430988b31131 0x1a342dd88cf06da 0x2312459c8a71133 0x1d543bc83e105ee)) (q (w 0x226645986891132 0x13ec1d0803d05bd 0xd6420b801b02f2 0x152c3cc859d07e2) (w 0x15943bc83e105de 0x1d542bb88230afe 0xc2c18a85e30bc2 0x6e342825d1142))) (q (q (w 0x1094342889104cd 0x13cc2b28509091e 0x1a041ed83730eaa 0x116c1db83b90cf2) (w 0x3ac0648124807b 0xb6c02f88ad0746 0x17843aa857f0aca 0x1a242338687052e)) (q (w 0x184c1ed836d007a 0x16ec1da84e90702 0x136a01ec8990d1a 0xc842564891884a) (w 0x1fec39e48b38992 0x2264467c68d076a 0xe64390403d807a 0x132c257489986aa)))) (q (q (q (w 0xaca0eec1dd11a7 0x19fc168846708da 0x15dc1aa8309076a 0xb6246ac25d0bc6) (w 0x140a46bc2bd0576 0xb7416c803f002a 0xf446a84e8802b 0x23562dd867d076a)) (q (w 0x236646386710c25 0xd541ac83170029 0x16242c5854504b6 0x3f4092458b8782) (w 0xc7400a856e91b7 0xc761aa8359012a 0xc722b7c8d51149 0x236a452c2f104b6))) (q (q (w 0x234246ac0b300be 0x4c40a48613031e 0x19e4340858b0a96 0x126c1ab458b8c92) (w 0x18b416d844711aa 0x162c1df82bf0576 0x136c25d8431085e 0x1cac2bb867f0e7a)) (q (w 0x15942f085db0bc6 0xbd43aa877907d2 0x15142c483c08b17 0x7c43c2866c8783) (w 0x1a042a585cb097e 0x12b20f8c3b50cf2 0x23541f583570612 0xaec31682db088e)))))))) (q (q (q (q (q (q (q (w 0x12dc0f883bf057e 0x162c34588a50e7a 0x19e4342847d0d0e 0x176c2f185770c92) (w 0xbd43aa85650bc2 0x19f42dd856f0d12 0x7c601e867f0d1a 0x16941aa849b0639)) (q (w 0x7c4206825d0e6e 0xf434686490cf2 0x15dc17a85bb0cfa 0x1d542b285e30e56) (w 0x1cf20f8c56f0d12 0x1a342dd81f1067a 0x127c04c831a83e3 0x3fc3df44bf8942))) (q (q (w 0x3fe1d683b1064e 0xb7416c803f0545 0x4c446886128547 0x15be07e862c8a8b) (w 0xbd417b88c50d11 0x36e06d87428b13 0x3241b482711111 0x1a04133828f0762)) (q (w 0xdb41a883b50cf2 0x15941c0861306f2 0x1242133c6850eaa 0x1a24133858b857e) (w 0x14241ed868508ee 0x7c434688cf09e6 0x2302133c03d0cfe 0xda23a1c68d116a)))) (q (q (q (w 0x32420888a584b2 0xacc184849f09aa 0xdb434684e908da 0x111a462c68707da) (w 0x19fa468c2bf0576 0x178c2e28823118a 0x23142498688918b 0x1e642b484bf09aa)) (q (w 0x1d0c34383ed11a2 0x17142ed850904ce 0x1a042f185e109e6 0xd441da82d10cf2) (w 0xde41be803d03e2 0x233c1c0861307b6 0xc9444042678d1a 0xf6c133868a87b7))) (q (q (w 0xed40f888cf06da 0x212a0f8c03d0cfe 0x7c4453868911b2 0x1d0e23784e484cf) (w 0x19a2440c26b06c5 0x127c25084bf0132 0x105c01d84d502c6 0x9643df86750822)) (q (w 0xd9c1b1886f019a 0xdb432486790b72 0xe04309837906e6 0xa4c23084468133) (w 0x140c27d855109fe 0x1efc0eb815b0076 0xda406680cb0cea 0x1044209825904c2))))) (q (q (q (q (w 0x127c25284d50976 0x1a0404c8309064e 0xdf41b686490cf2 0xe04309867f06f2) (w 0x176c23b868507da 0x178c2f088230b8a 0x16ec34584750d0e 0x26601e868d04ce)) (q (w 0xdb404c83251155 0x184c01e867f0b76 0x26634682670702 0x222a130c26b0785) (w 0x96413587210786 0x1514316446186c6 0xa3c27480ff08e2 0x9ac39083c304ae))) (q (q (w 0x2324341825904e2 0xdb43418461063e 0x184c01e867f0b76 0xf9c2b282670702) (w 0x1a2417a87550ef2 0x233434681f10132 0x1a2427985090d1a 0xabc1d8403d8132)) (q (w 0x3fe13883688133 0x12ba0f8c2f51181 0xcba133c4cb03be 0xd5218fc3b1014e) (w 0xc241aa446184ba 0x16e605485de89ab 0x177e11881990bb1 0x17ca334c0d701fd)))) (q (q (q (w 0x192c309806f026a 0x19f4093876f0252 0xf43c287d88edf 0x230610b86129117) (w 0x7c41f388c58262 0xf1c31687550ef2 0x19fc01e888b076a 0x233602f81289117)) (q (w 0x12dc159846d09c5 0x233e25284a10612 0xec4184828f0ff1 0x35409547f9875e) (w 0x19dc03981d50cea 0x233c3fc81091112 0x178c2f085c50bb6 0x17cc23b868507da))) (q (q (w 0xb4417a82f70d12 0x233416d48cf8d0e 0x7ba46ac3b1051e 0x5ac0f7c20b03ee) (w 0x22f434448d981aa 0x236e279850908ee 0x105c1b4825d0cf9 0x35410581550062)) (q (w 0xc60e581d50cea 0xc446ec7fb0941 0x424444836d0cee 0x176c3bc87f907d2) (w 0x17843aa88230b8a 0x236c34283ed0bc6 0x19fc343868b119e 0x18b43c285448063)))))) (q (q (q (q (q (w 0xbd446a854581fa 0x13cc2b184770d12 0x176c2a287f89113 0xfb42f185e10b8a) (w 0x1a2c01888890d0a 0xc644586870cfe 0x1de41da858907cd 0xf1c31688c50eaa)) (q (w 0xc633f803d0062 0x4b41b4805f1099 0xe241c282568a8b 0xe441c782568b13) (w 0xd2416482868ff3 0xc7e18f83ac850f 0x10d2426c4cf0cd9 0x11ac27444358b52))) (q (q (w 0x222626784e68b53 0x7b2445c46909d1 0x23161178233014a 0x127a467c47d07f1) (w 0x82a46ac5e30b8a 0x213427341e183c2 0x236e01e83b50b52 0xa442a881f10029)) (q (w 0xd6c1b8836f0126 0x974454839f073a 0x192433c86810626 0x1d542c285790aca) (w 0x1f62454c68b0062 0x213401e48df88d6 0x10f414188be909b 0xa3c0cc8458887b)))) (q (q (q (w 0x213445f82590e42 0x237c3aa8565099a 0xe5c1fc84750d12 0xc446d88a90cfa) (w 0x213601e847d0d0a 0x1384416824f0879 0x22a433e8475109a 0x1a0c23e868511b6)) (q (w 0x10f60188397007a 0x229c18982791145 0x123c22d8897109e 0x10dc34482f50e42) (w 0xf43248679081a 0x1ce42db8423052e 0x1a1c3aa85850aca 0x10de3458031087a))) (q (q (w 0x2136223845b112d 0x19f44268895109d 0xfb4208825904ba 0x208c2ed84370d0a) (w 0xa5c34585e30bc2 0x108c018843d0d0e 0x1a2417a8490886f 0x225644b845b08ee)) (q (w 0x225434283ed1099 0x1ce42f085b70bb6 0x10f434382970d16 0x11dc34448958062) (w 0xc4c33e88bb1147 0x1d5442785650b0a 0x10f434382970d16 0x2192454c8950062))))) (q (q (q (q (w 0x12dc25081cb0442 0x1134075817309c2 0x16142e285db0742 0xfb43aa85e30bc2) (w 0x10dc44a88a90d0a 0x1a1c14b868b007a 0x224a110c031087a 0x8841b6847709ba)) (q (w 0x231c3444437807a 0x118221ec3e5114e 0x225c1f044618626 0x1ce42c7846903e2) (w 0x118433e86830b12 0x10dc34287550af2 0xf4345803106da 0x163c21e48658442))) (q (q (w 0x19f41c686130e72 0x1a143aa857908c2 0x1a2c018836d086e 0xfb4426803d0442) (w 0x176c4328687052e 0xc421b86850bc2 0x3ac09340318d16 0x10de2f384608443)) (q (w 0x1a0c19183c31105 0x174c23684888647 0x174e22d84e4887b 0x219616682c50759) (w 0x162443283c51105 0x9dc00d4865864a 0x1a0422082a708fa 0xc424c86490cf2)))) (q (q (q (w 0x6e1b688a10612 0xfdc12e84d50959 0x4c442542a78d0a 0x220c1da83cb0c5a) (w 0x16241c684690c26 0xc401e836d0d06 0x15942bc889889ab 0x9741b687550036)) (q (w 0x135433e847d0d0a 0xed43fe86889127 0xf4261801b1126 0x6e26a867d0062) (w 0xc742ad82490545 0x2dc2ae8573002a 0x2de1f087930b1e 0x2dc1da88df1105))) (q (q (w 0x184c23e868504ba 0x19fc191839103e2 0x110426a867d0036 0xdb424c86490cf2) (w 0x228a00dc031007a 0x130c436836d114e 0x213a05bc031007a 0xfdc2568309087a)) (q (w 0xb443418589016e 0x1a1c018803d0986 0x2dc15341f18036 0x1d542bc81f10cfa) (w 0xc401e84c306da 0x42411941f18036 0xa8e2f383548493 0xfdc12e84ad0612))))))) (q (q (q (q (q (q (w 0x219433e80b70d0a 0x130c00d81f10cfe 0xf4018868306da 0x16dc2e9848e8037) (w 0x108c17a8739016f 0xc400d84c309c2 0x1d0c3ec401b807a 0xc4261801b0d12)) (q (w 0x197c257401b807a 0x147427f4031895a 0x7c603c8128807b 0xa9e098856f0edd) (w 0x21a403c864b0255 0xc7609a876f0be6 0x18b42f980fd03e1 0x21f2191c131026a))) (q (q (w 0xd4418e443d8036 0x19ec26ac84b063b 0x1354309455b8036 0xdb400d867b071a) (w 0x886059822089ab 0x15e42c28357073e 0x174e189856f8eaa 0xdb434584d50cfa)) (q (w 0x184c153884a89ab 0x179e1b68351071a 0x95c32fc2a5063d 0xe3e1c8838f0786) (w 0x6c33d83231095 0x179c1c7861306da 0x19ec34184d50cfe 0x1334416438f8036)))) (q (q (q (w 0x156c4604391849e 0x140c0b1867489ab 0x1234223829d0422 0x13541c1831d07ce) (w 0xc642a885190af6 0xadc25b849f0622 0x105c12b882d084e 0x22fc12c82690822)) (q (w 0x1a1434483ed0722 0x11fc24184790d0e 0x163c41185c50bb6 0x1a0c39c85e30bc2) (w 0x19ec32486790d02 0x1a2c1cb84d30036 0x1efa0b1c38f06a2 0xa8203ac07500e2))) (q (q (w 0x1042150c7990ab2 0x138427d842304c6 0x127c25284b7012e 0x7cc260409787da) (w 0x1e62188c49f094a 0x1a1c3428295012e 0xe7c020847f0906 0x161441185c5073a)) (q (w 0x1d542f1837106de 0x192433c86810ba6 0x1a2c189801b0cf6 0xa5623584e4812f) (w 0xe3c0b180970cf9 0x58e1ba8842812f 0x19ea1c1c2530cbd 0x140a1cbc01b0906))))) (q (q (q (q (w 0x129433a803b03ae 0xc24066864b0aaa 0x7c1b1836904ca 0x1044209825904f2) (w 0x33633e86490cf2 0x108c27084b7115d 0xf841538613019a 0x192a066c67d07ce)) (q (w 0xc9c03a82eb0556 0x104412c836306d2 0x208c33e801b0cf6 0x202c1b142798bc6) (w 0x12dc147849f0612 0x108c24684e1088e 0x1a2418085f304f2 0x176c06682ed08f2))) (q (q (w 0x17842c788230b8a 0x1a1c1f687390bc6 0x19ec341867d08fe 0x336345867f0036) (w 0x9e642583751181 0x19ec13c83231181 0x19fc34280cd0036 0x25e1c78097072e)) (q (w 0xf92066c5950921 0x154c13242798e66 0x12e42098519003e 0x207c21282fd05f6) (w 0x19e434086890b4a 0x178c41186850036 0x6c33d83e108f2 0x1a1439c858f07da)))) (q (q (q (w 0x232a153c3510d1a 0xdb4345868507da 0xa9c23c83810c26 0x1a2c346801b0cf6) (w 0x17444488688854f 0x11e4191c6850e72 0x6c33d82a70b76 0x154a153c6870d1a)) (q (w 0xe5c153438f8a32 0x1f4204bc097087a 0x123621282a78e72 0x104a26ac24f0799) (w 0x2320adc42d02b6 0xca427280750342 0x20b425687d9051a 0x17cc1c683f709c2))) (q (q (w 0xbb418086130906 0x1cfc1f283e1063a 0x1a2400d867b0d06 0x25c346843d0986) (w 0xc7616188248343 0x10b626183a509cd 0x10b417582590545 0x2a403a856f0cfe)) (q (w 0xfdc25684af0612 0xbb418085f3072e 0x68433e873f07c2 0x19ec34684c3087a) (w 0x68634480970036 0xe82151c1c10ed1 0xc8a2aac7550b0a 0x12b20d0c1a1072e)))))) (q (q (q (q (q (w 0x19fa191c321098a 0xbac147842d073a 0x161418085f300ea 0x19ec39c8755016e) (w 0xc2426186890036 0xa2425684af0152 0xe5c41683f70506 0x130c2708423087a)) (q (w 0xdb404b86830d1a 0x7c13240b78342 0xe7422185a50826 0x14642a988ab0612) (w 0x19e4340848f08ba 0x16dc3448685084a 0x208c3aa85850e72 0x4b2144c01b0bc6))) (q (q (w 0x3ac14782eb06c2 0xca41cf839d00ea 0xc042f988ab0612 0x1a1c1b9828905da) (w 0x1a241be8379087a 0xe0430987550b0a 0x19ec1b684d30b76 0xf6a03ac3970036)) (q (w 0xa26341871d1012 0x16ec14480750cfd 0x6841b680b709a6 0x1d604b801b0cf6) (w 0xe4a04bc32906cd 0x1d205bc24d04a6 0x6e00d867b08f2 0x138203ac2b910a5)))) (q (q (q (w 0x16541f441a18872 0xd041984289891e 0x29c04f885a872f 0x10b6129847287b7) (w 0x20f421ec5950925 0xc4c1ab44438602 0x13161c388c8891f 0x19b22a9c31306a9)) (q (w 0xed43c284e703fa 0x33c093401b8036 0xc9413483628ab7 0x15be0e187d884d3) (w 0x15ee271828709c1 0x13e4346856f0d11 0x132c273456f89ee 0x169626584e48b2b))) (q (q (w 0x6a2e9c50b044d 0x67c272401b8ade 0x179e0fe84e48adf 0x33618080cd1079) (w 0xe7a325c0790255 0x3dc3c6465f81e2 0xe0406486148d07 0x1a0a343c6a50f2a)) (q (w 0x2c3c6468381f2 0x502399c69b001a 0x21720a0c0290362 0x1c39941b18776) (w 0xd2c1a084ac8e67 0x154c18987b48e7f 0x1dbe23a86a08aa7 0x1e4e1d880a70759))))) (q (q (q (q (w 0x18aa05bc26d016d 0x15cc3e8462b8682 0x1ff60ef822e8fa3 0x202608281010f19) (w 0x1cca3d9c7b305b5 0x79c11847338d36 0x96012808c9017 0x207e0ef84c7095d)) (q (w 0x210e11980a5045d 0xeba429c2130e65 0x7e40f6485d8786 0x284013814490d3) (w 0x22461a483ae90fb 0x95a449c5310351 0xa0442e48919122 0x209a42ec36b06ce))) (q (q (w 0xe5c1b4482781a2 0x22660508144912b 0x12d425681f903d1 0x35c083880e9143) (w 0x1fa4413812b0252 0x3443d848a98fe6 0x1ec03f880f0f63 0x22be3f987e91152)) (q (w 0xd9c45dc28104e5 0x121c45748c186d6 0x231e19284b4915f 0xc9425681f90969) (w 0x23240f484b49193 0x40c40748cb864a 0x224246dc7e9020e 0x34432e48919092)))) (q (q (q (w 0x120c3f448df81ae 0x1cbc040883091c3 0x22bc06c812b024e 0x20c6470875d0fd2) (w 0x49c05382e906d5 0x1fa403e872f11be 0x5fc0d2472f8eba 0x13c423f86ef11c7)) (q (w 0x13c410285370f0e 0x4ac059867f02be 0x4a406b87a70d5a 0x20c434b872f0256) (w 0x1fa445788e10fca 0x35c095472f8eba 0x1cbe1e7872e8ebb 0x9bc414834106d1))) (q (q (w 0x1f96278882a84df 0x149e27885270351 0x22bc3c284750391 0x75427e87ea8fd3) (w 0x57c3eb878089fb 0x153c2c6854d0462 0x1d8c23f8483028a 0x49c013805f00fa)) (q (w 0x1fb439282068faf 0x13b2392c4f102be 0x206c23b86d30602 0x1af4365817f0e4a) (w 0xf4c457867b0caa 0x57c3dd820689db 0x13b429e847d1036 0x17ec11986a903aa))))))))) (q (q (q (q (q (q (q (q (w 0x1f8c01d806f009a 0x193c3eb867b0cae 0x28c3c4882101b2 0xf4c45784f10766) (w 0x9c059872f00be 0x344407403b824e 0xec173804f0d8e 0xf4c1e88127004e)) (q (w 0x14f40bf85268077 0x7bc3f1864f0fd2 0xac1b583a7064a 0x236c35480730052) (w 0xf4445786c70cf6 0x424075805f07a6 0xec090872f0206 0x5fc293854e89db))) (q (q (w 0x1e942c688cb0c9e 0x11fc3c08789028e 0x48427687630102 0x3ac08481070206) (w 0xee02f872f0076 0x1842276c0d1024d 0x4aa293c61b01a2 0x5fc3f2453d8076)) (q (w 0x1b7c084815f0f46 0x11fc24181290dc2 0x19f43f9803b0e5e 0x193e05983d1115e) (w 0x1a52392c1070251 0x1c943ba80d50c9e 0x14f401d83d10e5e 0x5fc27e854e8c9f)))) (q (q (q (w 0x4240af87811196 0x4a42c6854d01d6 0x1e340a3847f0906 0x2cc27887250f7e) (w 0x47227ec0d701b2 0x9ac12b4789878e 0x193c27e88a88f47 0xec39788af0a7a)) (q (w 0x13f4081812889fb 0x7ba01dc72f0076 0x5643ed44fd82de 0xb341e6453d82c2) (w 0x128a327c4e709ca 0xe3c132472f83aa 0x1f7425142658482 0x1eee29881a4871f))) (q (q (w 0xda23ebc1d50401 0x13623f1c28b0506 0xac45d47e59022 0x7ba3f4c36b06ce) (w 0x229227ec4fd0052 0x13411947eb86da 0xd9c13588908fdb 0xb1427447f386d6)) (q (w 0x40c051812c858b 0x3f41e383b0901f 0x206e17383b29023 0x20ae001800901b9) (w 0x9d2418c1730465 0xfb425048918502 0x11a623484e4914b 0x1394228880309cd))))) (q (q (q (q (w 0x11a42c4803109a2 0x130c25784ad0152 0x102443f40318e7e 0xa542ea40318062) (w 0xc427081f7080e 0x130c25784ad0152 0x11a612e82dc8063 0xa2239fc2f90925)) (q (w 0x6a144c4f905ea 0x13e443347cd8f9a 0x205e40b851a9007 0x13bc1dd88790741) (w 0x1c2a7486789e2 0x1a43cc7030016 0x1c3c048a98376 0x1e02457c6b10016))) (q (q (w 0x1fc09548bb8476 0x1e32470c0c511b7 0x8ec34b48bb9176 0x40c3cd48e58d5a) (w 0x221611f888491cf 0x13c41d085b505b5 0x23a600688ae8b6b 0x8f442981bb0ce9)) (q (w 0x1da2475c20f0476 0x23b647586530376 0x13641b688ab0b75 0x12dc2cb85910e56) (w 0xc0409984e507ce 0x3ec316822f112e 0x1a3427884ef0466 0x7042f986710d12)))) (q (q (q (w 0x165e3368199033e 0x1a54249825d0e75 0x12ac34e836b084a 0x1a7c22c847d07d6) (w 0xac277828f052e 0x8fc03385b50256 0x225c3f8869305f2 0x1a5c062822f03da)) (q (w 0x8cc07581091012 0x70435085f51086 0x1a940cc819f0386 0x23b42cb823f10a6) (w 0x84c10788eb0ca6 0xd0c1984597842e 0xd340b645bb874e 0x19c6274865389ca))) (q (q (w 0x1cee14b82f710cd 0x1362433c07f0285 0x130c0f6427984f2 0x194c2d448eb89ca) (w 0x7b4117465388d6 0x23be1a1832c91db 0x66c40cc81902d9 0x29410547658eca)) (q (w 0x108423e83f291e3 0x23ce0fb822e87e7 0x23d617b83010da5 0x17dc318873b0d59) (w 0x41c47bc6b50d52 0x23da47cc0eb020a 0x23de07581010206 0x15b43c0873b0f4d)))))) (q (q (q (q (q (w 0x23dc007858d0cae 0x1fa247bc0eb11f2 0x121c13948f981b6 0xa04052820b02d2) (w 0x1e94053836b06ce 0x107c417416981b2 0xdac052820b02d2 0x5a606c87a5014e)) (q (w 0x107e31681310c25 0x23ee30b81310c61 0x6c247ec3fb095d 0x23020d8c38109de) (w 0x6c430948ff890e 0x6c6346867f0c5a 0x5a606c874d02d1 0x1cd23a6c4851181))) (q (q (w 0x1cac3f249018602 0x49a3f2c59108b6 0x10fa0b4c0d902d2 0x12ac21087e308ee) (w 0x5ac06d82710416 0x36e00280d911b2 0x1a243f1c1351201 0x1a3430985f30d0a)) (q (w 0x1a263f186b68d0b 0x67c0e184590911 0x94415880070332 0xc941908395049a) (w 0xac47c83690956 0x7bc3f8812b00fe 0x1400185970416 0x3640b4820d01b6)))) (q (q (q (w 0x36c014812a81b7 0x36e108816901b2 0x5a603f807b1175 0x946457823b0e65) (w 0x1f8e06d82150376 0x4b4053848511fd 0x18c2457c0d1000a 0x8ec35848f98776)) (q (w 0x49a47fc00d0e66 0x20c24287e9014e 0x1f8e3f180d1115e 0x22142e7823d0d1d) (w 0xe823f1c0db0fc6 0x16dc2be85ab109a 0xfb421282f90926 0x1a7434986a3052e))) (q (q (w 0x121424388fd0d3e 0x7f435085f50902 0x239410c81bf037a 0x3ac26888bb020e) (w 0x4ac09480d101ae 0x1a942cb84f109de 0x36c11e86750fc6 0x29c3a6484d8476)) (q (w 0x1ddc04180d1024e 0x8f433a884d00fe 0xb623a6c23b01b6 0xa5c16d42d9852e) (w 0x213607b84ec8eef 0x1aca457c3291181 0x13c4242847b0d12 0x1f8c35d85970c2e))))) (q (q (q (q (w 0x36c3a6868f110a 0x1a240de85f68d13 0x36c3a6868f110a 0x4140de800e8d13) (w 0x4ac09480d101ae 0x404276474d8d12 0x1dc03d800e89db 0x1a24276874d00fe)) (q (w 0x6de0db82328e9b 0x1e922c1c81d0b05 0x1cec31e47e381b2 0x207610a80068e77) (w 0x219e0c484ed10cd 0x219c09580d70285 0x219e344818909da 0x35c0828899045d))) (q (q (w 0x1a24433812b0252 0x4bc24088f69177 0x21c10d80fb0ada 0x20c2cb86110e9a) (w 0x13b445d807b00fe 0x1a2443382330d12 0x1bc03987a48e9b 0x8fc3ec486781b2)) (q (w 0x1f6610a82110e66 0x12ac01884210911 0xd0426f8331045e 0x504015836b06d2) (w 0x13b406b87f10256 0x8fc3df44df8492 0x8cc08284df1012 0x8440e184ed0332)))) (q (q (q (w 0x137e344874d0fb2 0x19fe33f823f0d2d 0x1f663df823f0f19 0x7f445dc49509c9) (w 0x14343e482190392 0xdac1b483410662 0x1cc01580290212 0x13b406b812b024e)) (q (w 0x1f663f187d891cb 0x1fb608287ed0251 0x165c3f688e50fb1 0x1a2427684df0e9a) (w 0x6c620f81b089bf 0x8d23ecc475113d 0x13c42ba489f83da 0x1a2c11f86a28aeb))) (q (q (w 0x239618483130966 0x23de34a823f0cf9 0x2396472845309c9 0x6c60d8867f11ee) (w 0xddc43688e50ae9 0x6c411f86150d4a 0x20ac05988f7031a 0x42433f80fb01d6)) (q (w 0x7f410a87d5045e 0x137c2cb814f03ee 0x4a443e822c8363 0x4a443e8230845b) (w 0x2396261856e90fb 0x24062cb82190cda 0x7b411781990cd9 0x20ac43e809f1202))))))) (q (q (q (q (q (q (w 0x24062cb81b109be 0x8b4117809f11d5 0x8643998199033e 0x20ac0d88901047e) (w 0x1a720d8c4df0b2e 0xd442b422d87da 0x14542bf8089073e 0xa6414885670abe)) (q (w 0x225c17c85b505ba 0x13c40e1819f0d42 0x157e09786990c9a 0x10ac16e855d04fd) (w 0xd627882f3006a 0x9fe27885830741 0xa4442b87b506a9 0xddc01a827f0532))) (q (q (w 0x20740fe86a510da 0x13c412e855f000e 0x193434d85970c2a 0x1f2201ac0110d32) (w 0x165c23b81c911ca 0x8540cc88ec84ff 0x14842d342f3903a 0x136c0b8843302ca)) (q (w 0x1604298872b034e 0x122c1cf825b0b0e 0x72443681730aa6 0x1f240fe88f306ee) (w 0xc4c17982190d4a 0xd434e827f0d46 0x137c47b84f109de 0x1a6c33a85970c2a)))) (q (q (q (w 0x2024008810101d6 0x42434b80fb0c5e 0x17c03986930bea 0x20240d8812b0fe2) (w 0x5c60d88126806b 0x6c43f84035806a 0xe8413e81790cf6 0x15cc2be80e506b2)) (q (w 0xc2c2cc858f0a2e 0x107c2ba83e5062a 0x1a0427884ef06ea 0x165c30980bb0c92) (w 0x3ec07584df11ee 0x1efc00887d30cfe 0x40401a823f020a 0x3ec33f862d0776))) (q (q (w 0x5c401a823f0fa6 0x5c63f6887c806b 0x215a0bcc0670be9 0x11ca0d8c2990522) (w 0x13940c5827d859a 0x7f4479827f89ce 0x6fc0dd88a90523 0xd4470861f05e7)) (q (w 0x10ae0828128862b 0x1d64219c899024d 0xd403d86110202 0x8c2290c3150b2e) (w 0x154e08081230142 0xc542cb842b0c21 0xc5629085530a42 0x3ec215c1b70251))))) (q (q (q (q (w 0x1d3406e4521806a 0x37c01a807f024e 0x1c822afc129062a 0x23cc45445638ac6) (w 0x163437d82f28acf 0x157c08280350902 0x1b34097873a85e7 0x159c31e86030dd6)) (q (w 0xd424381af037a 0x4240758521062a 0x372097c2f30abe 0xd40da812b09be) (w 0x376097831501be 0x1ffc3e5412f8aa6 0x6dc01a42f38012 0xd609780dd0202))) (q (q (w 0x376272827d09cd 0xbd41f3412f83fa 0x9f625383f8836f 0x129218ac03701d1) (w 0xa5c1d043f98b8a 0x154e0bf84488a43 0x13ca297c52f0355 0x15522afc3ed0e8e)) (q (w 0x185a2aac23d01e2 0x1a522b3c6bb06ee 0x8ec10d83750d12 0x18a22b9c23b0c2a) (w 0x1b9a2bac37306ea 0xe0430d458181b6 0x15d42c080db0b07 0x36e2b9821b0422)))) (q (q (q (w 0x15ce06788f10ab5 0x1b9a2c0c3090969 0xd9a2bac5750b06 0xa0c43a4583814e) (w 0xdd4311458786c6 0x16d61ba86268b4f 0x1a32316c3f70969 0x165c06d45cf8b9e)) (q (w 0x2c006858c81b7 0x192610a86fb103a 0x16dc33dc3b51179 0x19fe17a8739114e) (w 0x1a0635082f50d25 0x1e22344c1c10e65 0x3143c6468d81fa 0x67c24b47218182))) (q (q (w 0xd761ae862a892f 0x214a2ddc0a70b75 0x31c390462b841e 0x175600685d48e43) (w 0x218a247c3d5091d 0x23fc128473b818a 0x166e1eb859a84a3 0xa22230c3d708c1)) (q (w 0x13e40db428987a6 0x194e0a78652836f 0x23621c8c2550721 0x90c1504747800a) (w 0x10de1eb84368543 0xbca148c14f0521 0x13d43a442f38206 0x1d3600188368e93)))))) (q (q (q (q (q (w 0x3323acc4f9114d 0x4e429e40cd89f2 0x175e1ff85d68a7b 0x19fa342c03b0d09) (w 0xf440b1467f87a6 0x6de1e981b682c7 0x1d621e2c3c51115 0xf5c427475987a6)) (q (w 0x1efe27a88b48f6b 0xb7233fc4f90cfd 0xf4412e82f700ce 0x14c1d482b487a3) (w 0x1f4e35888e88753 0x179a3ffc027111d 0x185409a80cd08b6 0x17d435082510b2e))) (q (q (w 0x13c40de81bf0376 0x86c11e867501b6 0x97c16e423b8476 0x1502032c4f100ca) (w 0x121433a425f80be 0x20ae24386929013 0x19ca41bc3ed0825 0x18d2001c12d0006)) (q (w 0x1052339c5ed05ee 0x167c1f8484f84ba 0x215e106866c90a7 0x156a139c27306d1) (w 0x1fc2ab455b81ee 0xd62436c12b0f2e 0x13bc12e84250fa2 0x3e409447d189e2)))) (q (q (q (w 0x222e24385fa90fb 0x1242447c0c7024d 0xf842c985090fca 0x173c27780db09e2) (w 0x215a2e7c23d0436 0xc042f987e58382 0x8f442b823a8be7 0x229c0cf8896914f)) (q (w 0x8f411d85f30b9e 0x215a2e7c23d1146 0x17ce11e823b0386 0x8ec2cb82110d09) (w 0x8ec3f285cf047a 0x222a11ec23d0be6 0x8f418082f5037a 0x2c006854c8b9f))) (q (q (w 0x1cb22f9c1bb1152 0x36e2e780db09de 0x173e37b820d0be5 0x1c005800d0ae1) (w 0x83410885f38e0e 0x23c409646858376 0x6ce06781b50366 0x1a1611e86850475)) (q (w 0x36c21284850b9d 0x36e11e86850476 0x3542ab820d0015 0x6ec11d86ff0366) (w 0x21b411e847b01b6 0x8f411d847b0366 0xa3401c40db81b6 0x6ce2ec82308073))))) (q (q (q (q (w 0x13a211dc14f0f8e 0xc4c24f423d88ce 0x11bc40c8742851b 0x2c0068146893f) (w 0x17522e7c405000e 0xc94256468583b6 0x1cb6192886e8e0f 0x1162086c2af0219)) (q (w 0x53c0974743919e 0xdac1408824825f 0x1d4432947c786ce 0x10b40b647e5830e) (w 0x19c20b6c0dd0ce2 0x80a0b6c16d033e 0x154410442d83aa 0xd430b481980a2))) (q (q (w 0x35c293482581b6 0x34308452786a2 0x187c003861f0016 0x2c003858c90af) (w 0x50a37dc6fb001a 0x195a436c00d000e 0x1b34006800b000e 0x1b3c0af86928d9b)) (q (w 0xa5c3d983e29117 0x36c33b43e380ce 0x170c0d247b38036 0xeec1f145c38942) (w 0x18c435685f70d52 0x1a3a1f1c03b0d6a 0x802451c0db047e 0x14ce0af85530a66)))) (q (q (q (w 0x11bc336c47b0cd9 0xfb429948a7842a 0x1f4a299c1d5047e 0x11dc2a68533045e) (w 0x1ebc2a78143114e 0x175400680070df6 0x11bc39985cf0016 0x854204845b08ce)) (q (w 0x1e1c471446f8422 0x57c0ea82010a6e 0x11d43244533847e 0x21e411787d30a66) (w 0x5140a1854d0f5e 0x8542e782110e66 0x14cc3ce80068a67 0x2a299c46f042a))) (q (q (w 0x85423785330f3a 0x14cc3ce800c8a67 0x19b423b821508de 0x1b52237c1c3042a) (w 0x5fc34f453380ce 0x13dc2b045378d1e 0x13dc1c0884a8cdb 0x19723cec03b0c2e)) (q (w 0x3a453c56d0776 0x1c454c56d0266 0x17aa45ac00b001a 0x1f5a45ec1330262) (w 0x1ddc34947d781b6 0x2c00747778d3e 0x34003854c919f 0x21e237bc6f70016)))))))) (q (q (q (q (q (q (q (w 0x1eec28d4879801a 0x1a940af870e8f77 0x1aa417b83e291b3 0xf8e31885f70266) (w 0x1c7242ec32510b9 0x161a141c2830516 0x106c05081450556 0x1794396871d0962)) (q (w 0xa0c12b831d069a 0xebc424885d1042 0x36c1124283864a 0xa2e0c38750844b) (w 0x81a18ec027024d 0xec3aa434d83a6 0x1cbe189872e91cb 0x23a6205840709c1))) (q (q (w 0xb6c12e82970e11 0x57c38448eb85ba 0x6ac3af869f11db 0x36c01a86a891e3) (w 0x4a407c877491ff 0x240e01d87389203 0x3ec0b8c171024d 0x21ae1be886a920b)) (q (w 0x1e6a483c0fb03e1 0x57c209490981ee 0x1dc094490b884a 0xafe15f8462921b) (w 0x141a231c5af0891 0x174c28d450781f2 0x243e16984108ba7 0x48e06080f70245)))) (q (q (q (w 0x244625a85e90659 0x244e10981bb0cb5 0x1d5a48ac19d022d 0x197a10fc0db043e) (w 0xce426049178776 0x130601d85e08673 0x1e3a48cc03b0a35 0x36c2de491b81ea)) (q (w 0x89601d82248b7b 0x13fa48ec4c309cd 0x7f427342398472 0x186c09a866c923f) (w 0x17f418080db1226 0x196c01d891f076a 0x6fc37181bd0376 0x196a336c6ab0dce))) (q (q (w 0x19b40dd8913842a 0x24860ab82008cdb 0x5f40ae81571071 0x5fc40b492382ea) (w 0x17c0d5481781b6 0x140c429815a924b 0x1b8a0adc1d31072 0xce4252485388ea)) (q (w 0x14742e683ef0942 0xc219cc4ff0a0a 0x5f448d403187ea 0x12e404a831b0a02) (w 0x17843ee84a1094a 0x205218dc54901b6 0x10436c844b078e 0x36c0d2404181ea))))) (q (q (q (q (w 0x109442944b982be 0x56c102801d082a 0x1b8425c817d02ea 0x36c32c86db0d7e) (w 0x3ac2a0401d82be 0x36c471415b80be 0x57c06d8200882b 0x12e40ea801c8973)) (q (w 0x14c429d8823082a 0x36c0af851b0bc6 0x12e623e86e0803b 0x36c28d8531082a) (w 0x105627b801d0dbe 0x54c371845f0aa5 0x140441c859d08ee 0x1afc31b80ef0a93))) (q (q (w 0x126436f86590db6 0x1042a445cd83a6 0x11f411386e10b9a 0x1b6c35f81d31246) (w 0x1b7c24c80db0cb2 0x12e2020c15702ba 0x10540208549902e 0x176c3bf801d0dbe)) (q (w 0x10627b80db0bc2 0x5241f784bb0941 0x24c3ab44158b3a 0x1f5c0ae84150a02) (w 0x88c490817d02ea 0x1b940ea85bd102e 0x1dfc3ee853b0082 0x1afc00e85e10a36)))) (q (q (q (w 0x1aac06d86590db6 0xec336867d0d2a 0xfda00ec6e709ee 0x72c43f87af08d6) (w 0x103410a82010cb6 0x1a5428d853b02be 0x56c0d5404181b6 0x1b940ea85bd040e)) (q (w 0x1dfc298853b0082 0x36c0af85e10a36 0x11bc37184f90d2a 0x154c22d887e8083) (w 0x2a4268409387d6 0x14fc2d78093095a 0x130c06d81cb0446 0x1aac01886e102fe))) (q (q (w 0x178229fc66d0cfa 0x14fc3d780930bb6 0x13e406d80310dc2 0x10436f846f0dc6) (w 0x1aac336867d0076 0x7542a4453f803a 0x10436f853f0dca 0x19f401d86950d56)) (q (w 0x11bc37184f90cda 0x8740d2401d803a 0x8040af80db0083 0x13dc28d85310a76) (w 0x57c01d80db0dce 0x152623589128a7f 0x12b40a780a903d1 0xfdc2cec4730f5e)))))) (q (q (q (q (q (w 0x21fc48e82cd0a92 0x1aac29f846f0986 0x19f434a840d003a 0x14ec3eb453f8cda) (w 0x1b9c27b85498a36 0x13e42a445bd81b6 0x1b942de846f0dc6 0x1aac06d815f0a7e)) (q (w 0xec336867d0d2a 0x146c29880408a7f 0x7406d86e709ee 0x1aac336867d0076) (w 0x146c29d86950402 0x36c01d86e709ee 0xfc33240418d56 0x65c3af844b0aa6))) (q (q (w 0xfc3af454981b6 0x13fc28e8153089a 0x11f437085491072 0x1afc0e681d3043a) (w 0x1b7c06d86590db6 0x87624c815702ba 0x36c101815b0ebd 0x1b7c3c7847d0dc2)) (q (w 0x36c28d853b0a62 0x13fc0bf84b889ff 0x17842ed86df043a 0x87606d851b0a62) (w 0x14c40adc15b0351 0x36c0ea878f0a36 0x7543c7821f09ee 0x12e637284f701b6)))) (q (q (q (w 0x128c2cf84bb0a09 0x105418d809507de 0x1d5c06d85e10fba 0x5f40ba84150a02) (w 0x1b940ea84b902fe 0x1040ae8157043a 0x1b9c27b85e10fba 0x36c32c86db0d7e)) (q (w 0x19b433e86950d56 0x10629f801d0076 0xc43d780930dc1 0x1a540e581d50dca) (w 0xb34049859c843b 0x130c43f891d0dc2 0x19b433e86ab0062 0x14fc36f804108de))) (q (q (w 0x146c29d82008063 0x56a049c4f901b6 0x1a543c7821f01b6 0x176c10e851b0a62) (w 0x56e36f80db0bc2 0x167c28180950859 0x7d425084a307de 0x5fc0be81750672)) (q (w 0x24c0ae815702b6 0x14ec10e80310dca 0x178428d85db0fba 0x36c32c86db0d7e) (w 0x7401d86950d56 0x19f429f84d30dbe 0x11bc37184f90cda 0x5fc111401d8082))))) (q (q (q (q (w 0x1060e2865a8063 0x372049c3ed0949 0x1d3c2494095899e 0xa5c406415b884a) (w 0x8340e0865a82eb 0x9141ad4201803a 0x964175421d8482 0xc6e12e87ee843f)) (q (w 0x23d42fd82f50c11 0xfbe17b86c88673 0x95a20ac00b10d9 0x1e42251c8b11136) (w 0x7142ea44b982be 0x57c12e855e838b 0x6ce0d9822e89ff 0x6da282c70310f1))) (q (q (w 0x154221ec2f5087a 0x11a228dc3bf077a 0x135a297c15f0a5e 0x231226bc40307fe) (w 0xae41d0453f830e 0xee42f085610afe 0x16761dd86448a93 0x16f6003800d119d)) (q (w 0x6b22e6c7e10e29 0xf44387452d8a5a 0x19b60af884e8ccb 0x15b23a7c25d082d) (w 0x1e460058007001a 0x155a3f0c0f910c1 0x20360058007001a 0x3ce07980f50a01)))) (q (q (q (w 0x1052280c30d0a8d 0x57c41b45478332 0x214e3cf85d4909f 0x1c44430c46f0e29) (w 0x21e61b9873c90db 0x17ca44dc4250cd9 0x12dc43c48cf8386 0x23d60a780dc91c7)) (q (w 0x1c42489c5d51221 0x1eca48dc6b702fe 0x154a451c0351146 0x132c06e455387da) (w 0x3ec3ea4921829e 0x342e78912924f 0x2c003865c9227 0x1bfc4064929801a))) (q (q (w 0x24ae12e870a901b 0x24b630c83810dad 0x24a2497c2f50e81 0xe0435d49298dd6) (w 0x18341c085ea9263 0xf941f3892d05ee 0x24ce20a822e8bd7 0x17f249ac79f0d0a)) (q (w 0x16f249bc61b026a 0x4d42f645bd8c06 0x1e4245ec8bd0c1e 0x185a49cc8570262) (w 0x71c40649319262 0xbd4394493b8382 0x24b61f283e7125a 0x17fa49ec3750c41))))))) (q (q (q (q (q (q (w 0x24fe0d586c900ce 0x250630c81310c69 0x250e31281310c85 0x24e442b81310c79) (w 0x183433286e69273 0x4741a780ae8ccb 0x70c19c434f822e 0x17543d749458382)) (q (w 0x127e0a7849e928f 0x182a4a4c2530729 0x1e924a5c6d505ee 0x8ea0b5c1ef02d6) (w 0x1c41741ef83b6 0x7740e1823b8baa 0xe52417c4770fb2 0xdac140841d1166))) (q (q (w 0x15bc06e494d86ce 0xdac14083948adf 0x24bc406494f86ce 0x23e435649518d9a) (w 0x115c0ee841492a7 0x1d443cf84890516 0x25560cf81c88517 0x1e423fac4250fe9)) (q (w 0xdd4371463d8c7a 0x169c37047918c4a 0x185c1ba86aa8b4f 0x2566037872492af) (w 0x4aa4adc0d510c5 0x25024aec86701b2 0x250642589430eb2 0xc9408387c310b9)))) (q (q (q (w 0x12ae255842092bf 0x12c04283db0f49 0x140b7857292c3 0x109406d82a682df) (w 0x15c43c085570ae7 0x13f409549638a9a 0x182a27ec0d902de 0xb0c1d445338a66)) (q (w 0x149e06485268753 0x89a141c4070505 0x36c114422781b6 0x88e06d82228453) (w 0x11a2203c0db0ebd 0xf5c16c446987b2 0xf3e1e7891685b3 0x21aa3afc46f093d))) (q (q (w 0x13d43fa43d387a6 0xafe20082be8feb 0x12e2435c13d1245 0x36c3c744b9847e) (w 0x23c606d88f08f1f 0x23aa48bc4f90885 0x4f441c43d587aa 0x174e06d85d29073)) (q (w 0x228a1ecc3d909fd 0x36c21644f189e2 0xf4e27b83d2885b 0xc21ebc3d70a41) (w 0x13e421e403181b6 0xf6611f83d8887b 0x1b5a27fc23f0a5d 0xbdc16d45218cca))))) (q (q (q (q (w 0x1ffc01588948a5f 0x634429822e8ccb 0x22560f78671033e 0x24ca0cdc19b0829) (w 0x8343f288a38baa 0x1e7c3f68211112a 0x20cc0b647e58346 0x1adc06685f6912b)) (q (w 0x17dc2128916819b 0x23ae35b86b30d76 0x1acc35d87f50bed 0x164c06d85090d6e) (w 0x1f4a2c9c3e51096 0x245e23f895101b6 0x2c0038301001d 0x1e143c5880d001a))) (q (q (w 0x17dc09a86169247 0x21e425b80dc9267 0x7043e985f301b6 0x68c10688950402) (w 0x120c4b148958fca 0x19fc4ad85070d9a 0x245c49c855b0392 0x20343e9857501b6)) (q (w 0x2254329820d041e 0x15322adc7e50346 0x2c003845b0aa6 0x11dc3c584e3001a) (w 0x212c25b85db076a 0x1bec06d88790bc2 0x1f4c2f9865b0a0a 0x11d41078575041a)))) (q (q (q (w 0x154a271c7e50ab6 0x13940e3860508b6 0x12dc2ed813508ee 0x36c43c85e109c6) (w 0x196c28286fb10ae 0x83c0e187d30be6 0x1f942ad8475041a 0x19c29744e38422)) (q (w 0xfda2a9c5f70d52 0x6640c6455b889e 0x1f963a887ed031b 0x164c3a083b51245) (w 0x1f9447580db1066 0xcfa2c9c1a309c6 0x146c055830f097a 0x18c428c80010a1e))) (q (q (w 0x59440885230a4a 0xa5c14d81a70d5a 0x117c2228067051e 0x110c217843108ba) (w 0x334354855300ca 0x17dc35d86b50d6e 0x1aac35386510d5e 0x1664298859101b6)) (q (w 0xce41f4858f0aba 0x103424183390e82 0x138c3f281ff0b26 0x83c2ba40658346) (w 0x72c2c083568157 0x36c3aa878f0af2 0x3ac3e986fb02fe 0x1e409581290166)))))) (q (q (q (q (w 0x68c1fb848903ba 0x83c49940cd8402 0x258c10487f082cb 0x5bc1a780f91222) (w 0x17720d3c3f70912 0xed40d384830672 0x7240ce87850d1a 0x59406d820f117a)) (q (w 0x1f9410680ab00ca 0x22ea032c1a309c6 0x17cc06d8879096e 0x1940e1865b0fa6) (w 0x68c27187e5041a 0x175447184ae80cb 0x1b343ac83b50f16 0x173c40680cd0906))) (q (q (w 0x17cc1b987d301b6 0x1940e081c70402 0x83427181a30fca 0x1cac26c852080cb) (w 0xf842c785910aba 0x16a414a83b5096e 0x11f423f83390392 0x68c03284750156)) (q (w 0x1e2c005854c819b 0x1d6443883b5084a 0x5bc36680db0e72 0x7042f9880d0fa6) (w 0xa2c05580cd12b6 0x19423e847f08ea 0x84410684e30346 0x1bd43fa86f080cb)))) (q (q (q (w 0x2302055c6ed0bfe 0x8ea001c7e90006 0x20bc24f40cd8f3e 0x1e7c0f78477019a) (w 0x219c0e440cd88ea 0x83433884ed033e 0x253c12a800c82cb 0x258405381c1041e)) (q (w 0x59427e874702d6 0x49c095804b041a 0x2554272416581b2 0x1ffc014820b0952) (w 0x4ac02588670f4a 0x5ba014c0d9024e 0x5940148329129a 0x13f2014c20f01b2))) (q (w 0x1e7c417416588ee 0x36401480cd02ca 0x68c03282110053 0x3362b386aa80cb) (w 0x123c0b2c25d0dd9 0x1a14117416b86b2 0x19c40b6846b0336 0x16f8f3e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(1,569518312461489744622654816406),(3,125356406571143),(5,125356406571147),(6,125356406571155),(7,657604719695413264),(10,67963555842068352477073370509482319890),(13,95663820357678),(14,117660227911766),(16,118757524668551),(18,7674741834561635860620),(20,136353871749294),(22,118211594215559),(24,11585037196439035723823),(26,12550848575),(28,128103306305670),(29,95),(30,13097638680886774136866),(32,1085485170021245014),(34,129660024460957366941220875),(50,100613904646191),(58,262467771954377678683050688518),(73,13651108587333000773682),(74,1121528264315543724),(75,1094493471136465043),(76,1058466873409224843),(78,8117522254519789093004),(85,111230326070596813047595098),(88,121508115734677),(91,9150625511384765014215),(102,9150548933144977547322),(109,516155),(110,134156526633132),(121,122407096840672632358789126),(127,1040450275608019079),(134,1058466323049701515),(140,120956816359563),(145,86321931640974),(151,16108044469),(155,80273610948643),(157,2170465435547780508135207559380998),(160,12215181455),(161,94018043199622),(162,98416089710726),(163,124804368777350),(164,14905419600110310195234),(165,95117554827398),(166,99515601338502),(169,194621209362531),(173,38690090848697360352673854),(177,1540278906819895321),(178,8486484108109022879815),(180,6863008546769201127487),(181,6937153602757642903437406078885910),(182,1117025764602888372),(183,9150675063623707451572),(184,1532058),(186,109411771653779054783848495),(188,6715263404610951700495),(192,206716307144729),(198,128654538793098),(208,1121530463137759433),(216,2028466291749516073564784185065478),(217,1053945129088696492),(219,1585329197416046624),(226,1085492866602918033),(240,842273746773524627),(244,837769598330101906),(245,1089973376620331187),(246,1089971177462849682),(247,1053945129424298158),(248,13892796561),(256,117660227608662),(270,1540282755446235158),(271,936862535503691847),(272,221207),(273,1414163272303001642),(274,576493741612089370),(275,1414163272302936090),(276,1414162721943142426),(278,8486321992267675230262),(284,960671695881713977011655163933),(286,16175161564),(292,14698373290),(293,14794739153262386675778),(296,837769598330044479),(303,10334953487),(304,8523422704279586791623),(306,247614002861602096447494873094),(307,133605830910133),(308,8966104026902922125513),(311,968391031765778567),(313,69521204589668203077222534),(316,38690090862203211298308128),(318,134705611301043),(319,9003092074696912765099),(321,1094502817254269082),(323,125359158403281),(324,4169450606598625550368),(325,73451099014685279491907758),(326,13651113095330339184727),(328,131953946173615),(330,16376488109),(335,12175256455500821782538),(336,262473514573395310948597170186),(337,12550611089),(339,4722911475605470642238),(345,8634067138824709456076),(351,32947139713123221101887532),(354,14765629643),(364,12322906976431257542726),(377,128657558978707),(385,1026937277300465809),(392,112443752355270242096283730),(394,7969898747490334834833),(397,108202661326189092844003375),(398,10335936647),(399,8929215044004330766538),(401,1121529913046393045),(412,131955220938833),(422,93694038682141518159069203),(423,6641535016349532831884),(430,119861331779735),(449,8929215044004330725581),(451,1026940026482163865),(455,1878064824006098994),(456,1121528264047395029),(459,1089990971155439762),(468,128657693171867),(480,247616118703174372530829410332),(481,125359158419656),(482,15772377293),(487,1558295504352665629),(488,12322888959833657434129),(489,1585333594590093344),(490,827014676888993628745944915982),(491,12765628834750780792858),(492,316947410622438421332469669935),(493,1040449725315375251),(497,4746623651378161906593047882711087),(503,981897974504890385),(504,194621209395299),(505,1089998668676251814),(507,15705358563),(508,1896078671618916402),(509,1859759),(515,1360145915297783822),(522,125356406571179),(527,783712107270357025),(533,12550791322),(534,1396179110363324438),(537,98416626581638),(538,14905509701243808317480),(539,316947410474810426097557692478),(542,508963938672173088),(543,136355549880520),(554,2941263),(560,103367400792108542938767439),(561,1914089222441812010),(562,1639371844329504812),(564,12322888959833724805134),(567,2040049),(569,1080994218401956012),(582,38690090848697360352739390),(583,12618090910408166268950),(587,15906717905),(591,136355684163757),(593,1085492868750573725),(597,73450803871286449283686566),(604,4722830405312002252814),(607,916177787583101432530488442964),(608,27918336062),(610,1026938926232289433),(616,102266796662930),(618,995415378108162204),(619,1693423836756484184),(623,1761343),(630,14429937811),(632,12215238719),(633,233105055793214),(637,14351864145614343323654),(639,255044061059643080644877475854),(640,156546505898354161178027518096747805097990),(641,15089733908562725388294),(642,133052987965554),(643,10537279627),(644,3481969),(645,3547451),(646,1094477526070509718),(648,3350797),(650,3547409),(651,3547417),(654,3187043),(655,11745312907),(659,118207634554904),(662,38689094494803009225408526),(663,12322848423038628798478),(664,3547439),(665,8929151952371149299727),(666,990912329109119178),(667,8633913996085943459883),(669,3547447),(670,2089335797133173826439968242941962),(671,8929282580404407533741),(672,10335928343),(673,80273610948709),(674,827009236169686802115452338255),(675,15302295723),(676,38689094625423892435697690),(677,14942313105852063088706),(678,1035908187906162790),(679,1089951383434608754),(680,15052993570294320398402),(682,316941063208429071974319644701),(683,1080944184179867760),(684,3187019),(685,15906685155),(686,3383631),(687,316947410622438425180156444710),(688,4722789871817522135072),(689,1914091969341636678),(690,3514703),(692,3187027),(694,702641815480746012),(695,16376529130),(696,1116972981198831736),(697,38690090848697360352739387),(698,136353804386393),(699,3449175),(700,3514711),(701,9187577556774378307793),(702,3383643),(703,3416411),(705,972895727415115923),(706,3514715),(707,8597218685024632193230),(708,1121521666105204940),(709,13577380161131182161997),(710,1053922586415644778),(714,16309256373),(715,1253439),(717,100949254004974105169363023),(718,1089956879381799003),(720,38689094629935189986885658),(721,12550815901),(722,16309387445),(723,1053959970750283865),(724,15772385453),(725,3383659),(726,2973999),(727,3481963),(728,11142297325370740170794),(730,1089954680358510679),(732,14161502355),(733,133055739748507),(734,98967590404112),(735,14698127502),(737,287236849347363233480283865126),(738,3449203),(742,9150639005139001606187),(743,15235186860),(745,4722789854223926640666),(746,125356406628524),(747,2454431560583041301546289728946210),(748,1053937981860438171),(749,3416427),(751,1053945129088696491),(752,228707009282110),(753,230906032537662),(754,133605831188693),(755,1933493),(756,133605831123122),(757,7140022261010161706786314013868064),(760,16617114724944771795730637837180223498),(761,136351522848888),(776,684627416971264024),(789,11543978038),(790,1094503367748239538),(798,98967590502428),(804,136904902541418),(805,13892763793),(807,134155050057884),(809,136355684114605),(811,927821796849270862),(813,117659825176662),(814,981864992377716826),(815,104575551798932480008347677),(816,125903880405126),(818,73148055835457595490033799),(820,127008090284167),(822,108202698242195238399959087),(825,927827294809628700),(829,1657395039200583760),(831,62128313196606),(832,1080977172481056822),(833,819741454247182390),(835,1116992773280178230),(836,100067638911030),(870,113261778665550),(891,126455918198886),(893,128654941454442),(899,1099011914909573335),(910,1094495120471548102),(911,1504246261309063238),(912,84122774093878),(913,12322934004626561294410),(914,14698004619),(915,2941231),(916,1117024659184681049),(917,3449209),(918,1094495120471548039),(919,111829918476942290041921591),(920,3023151),(921,100067639132214),(922,36574175471425634928164889),(923,13872496542763753201752),(924,227057741840446),(925,10268844167),(926,4722911482202540408894),(927,13577380161131920351249),(928,4722789869618498879520),(929,1090000867967975594),(930,3481959),(932,36574286196931022201487422),(933,1094495670428688586),(934,7674746338161263214731),(935,13208332681419566997542),(936,133603213631658),(937,1080983767806247005),(938,235304079048766),(939,4722789855323169898518),(940,508957341333971006),(941,12987016786332369494033),(942,14429569159),(943,16242319533),(944,1094477525801844870),(945,113809252540462),(946,1117025760575856811),(947,136905506832562),(948,12550766745),(949,14429659278),(950,14429667481),(951,129204830994486),(952,84672663699510),(953,13892968602),(954,963850593868234838),(955,6774904225824438227951665614864398),(956,3514721),(957,3449143),(958,2892123),(959,3416379),(960,837749804301860922),(961,837755852756664378),(962,1802413),(963,3481903),(964,120407060594828),(966,819735405792378934),(967,4722789853673566847002),(968,1080981568514555993),(969,120960977551507),(970,1117010367546597430),(971,1228939),(972,14315123807345938333762),(973,10336018579),(974,56220658967264800935460896),(975,229),(976,12550611091),(977,8523422700980582056135),(979,102814740168794),(980,102816082477195),(981,113811198787734),(982,120409074057386),(983,136905506963634),(984,14698602643),(985,102266259095598),(986,38689574245281106435366974),(987,136905507012824),(988,136351656714294),(989,4722789855322632962086),(990,13208413754460270542886),(991,1657391190909968464),(992,136354877939814),(993,16309330130),(994,16644964481),(995,8412710711340798935190),(996,136351657074840),(997,8634062630277010899082),(998,93698170950993854790557746),(999,8486484158686758821927),(1000,299615645461891783585207672854),(1001,102266662387770),(1002,12550840474),(1003,1396179110363324454),(1004,1974499),(1005,2028404384168011861222355525255174),(1006,3416435),(1007,91277847263391892178780174),(1008,86321730297995),(1009,968374534997622918),(1011,120960977617083),(1012,8486470663288824971407),(1013,118207567044679),(1014,1532043),(1015,13208332681418425950255),(1016,13892763783),(1017,69823878784448976383066262),(1018,1657391190909968401),(1019,1666466560019808306),(1020,1121521666105114777),(1021,1802357),(1022,133603213615274),(1023,118211594018951),(1024,1117027414004408500),(1025,1657386792527921231),(1026,958557),(1027,990912328639144083),(1028,127005807263790),(1029,133603213394067),(1030,131953476337776),(1031,120410684416142),(1032,14698496157),(1033,958573),(1034,1802349),(1035,38689574254271261716135983),(1036,1094495120404078731),(1037,986403781007851663),(1038,136904499888263),(1039,1121529913046163637),(1040,1094495120404332698),(1041,3449191),(1042,100065759191064),(1043,120410952851598),(1044,968389382498336903),(1045,100067302817846),(1046,75264635363109006095352008),(1047,8966203112689646289046),(1048,12550619179),(1049,131953543463056),(1050,62871522002217068389302406),(1051,13208386729564038815782),(1052,2028404386284037923462673126735878),(1053,14765695187),(1054,12987016786332369551377),(1055,13892763787),(1056,1094495120471548054),(1057,12550750355),(1058,1094498968963555482),(1059,118211594494102),(1060,120410617782426),(1061,4722789871818059005984),(1062,14429692051),(1063,108203104088588605979025455),(1064,38688873214956512337248288),(1065,12081062060),(1066,14698373298),(1067,98967590469656),(1068,134702725243050),(1069,1040449725517127830),(1070,8966144560948835467414),(1071,1666466560019808338),(1072,132506855604330),(1073,10067517575),(1074,9187573048775831920855),(1076,1103514961828012178),(1077,247607957310063223079140941863),(1078,128650914431082),(1079,118761685926023),(1080,1855549574514278488),(1081,15975159621249294188566),(1082,8486475169637500305608),(1083,13208413754460270772294),(1085,136905506963666),(1086,10537255051),(1087,16712098028),(1088,1040450275608510665),(1089,136905507045596),(1090,102266258841655),(1091,106390195001528678133465167),(1092,16711909557),(1093,8486430115490425069607),(1094,118761685434451),(1095,12282183833),(1096,1035947225669755014),(1097,1950092726666346510),(1099,1933405),(1100,98416425255046),(1101,886401642303803698614343491631),(1102,16309256405),(1103,73146911988722732079726738),(1104,8966135548799832473746),(1105,125356876398764),(1106,13651113095330943262770),(1107,8043483057952845250653),(1108,5756041755717075517473),(1109,118761685926041),(1110,118761685459027),(1111,73450730012249808406995078),(1112,125359158263965),(1113,133605831139541),(1114,8412526040112952377377),(1115,13577380165530571038799),(1116,118761684885575),(1117,1999089),(1118,85772108693537),(1119,8929206035155875692742),(1120,8486470663288824971398),(1121,12766097243746845032539),(1122,1089973926376145066),(1123,1094498968963571890),(1124,1094498968963571893),(1125,73450582456316567458594962),(1126,1261583),(1127,136355616555128),(1128,1630361895557636173),(1129,133605830860978),(1130,38689906390261073732845630),(1131,12322848430735546228806),(1132,9150620988537844391975),(1133,11745280135),(1134,1666452816124461106),(1135,981902926401323098),(1136,11745304711),(1138,28723642430),(1139,14698094739),(1140,16711983320),(1142,8634112112688173015079),(1143,995415378779332754),(1144,91282533493058972573622286),(1145,12550840490),(1146,134156526633141),(1147,963870387493060671),(1148,837755298839748666),(1149,837755302798901281),(1150,134156727500975),(1151,113261912113215),(1152,7895913608963064643670),(1153,27717009470),(1154,1532061),(1155,113812004118673),(1156,10537345171),(1157,108203325476538538166509615),(1158,11745312913),(1159,108202698242201285848326219),(1160,8966135553199758000274),(1161,8966144560399012757676),(1162,95118293155988),(1164,28992077886),(1165,8855491099955487432747),(1166,16712098012),(1167,1802421),(1168,133606770819253),(1170,1360165706708410406),(1171,12550840477),(1172,119858848432218),(1173,8855473044873370263623),(1174,7140022271288023457899419649409056),(1175,38689795615215540735819808),(1176,1116994972370542650),(1177,837753103238774817),(1178,102816619593900),(1179,963853892805378081),(1180,810742501396906017),(1181,12080783472),(1182,1035911484024758359),(1183,747781677786245809525953519654),(1184,4868288383326301830101979789721662),(1185,1080949682677350433),(1186,13825843281),(1187,9187573048776301379756),(1188,1117012018358452376),(1189,1089984369185931345),(1191,9150553451042148909206),(1193,981886983817895994),(1194,131957301559440),(1195,963872585039945786),(1196,14698029195),(1198,118209782104209),(1199,1094495120403906699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568397,get4 s2568397 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568397 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d20cdc21d0d7d 0x69e10687510332 0x9920eec3730d55 0x1eca00fc413003e) (w 0x1e5c087421d80ca 0x10741b5423b824e 0xc3e440825684ab 0x5ba19fc36d1119)) (q (w 0x10360d3816f841a 0x127c49a847503dd 0x24d20f7c40d034e 0x1d441fb88d3030a) (w 0x11ec0b7848103c6 0x7be10e816f83de 0x173c20485d5095d 0x17ca204c29509ca))) (q (q (w 0x1b8a206c65b06e6 0x1aea20ec71906e6 0xeec37a41dd83ba 0x17cc2b9880c885f) (w 0x8340dd87d30dee 0xf5a0b7c1ef02de 0x3c41dd81b70efa 0xe0410788568887)) (q (w 0x5bc10681bb0be6 0x11ec0f7416f83de 0x69c0b6416f82de 0x5bc23e821d041a) (w 0x5bc23b816f090a 0x5be17a846882db 0x4aa0d3c2ed043d 0x3ec2b641ef80ee)))) (q (q (q (w 0x155a10ec1050202 0x1d4a10fc1050202 0xeba222c10301ee 0x141c2b8445d878e) (w 0x93c1a0827288d3 0xc4c04942738662 0x9ce13988c08127 0x12d21f7c3ef0bfd)) (q (w 0x140224fc0a5014e 0xcc441444bd862e 0x1992137c00504de 0xc9c40344e3800a) (w 0x1406059842c89fb 0x218a287c10902e1 0x3240f7451981ae 0xdde1bb86188a37))) (q (q (w 0x1fc204bc0d1012d 0x41c04c4521818a 0x148e3d1871c8133 0xae015802706d1) (w 0x1ed2292c0d71131 0x57c29645538612 0x1f0c187452d8076 0x159e015812a861f)) (q (w 0x16322b9c32903d1 0x23a4416458180de 0x138420d84ac8b27 0x12bc10a85728b33) (w 0xd8a2eac211095a 0x15fc1eb45998b32 0x1946033800e8bbb 0x3243f488c3024d))))) (q (q (q (q (w 0x1bc2332c03b0ed6 0x1bda338c6c905ea 0x1902342c2150382 0xec06d87b50cbe) (w 0xec06d85e10afe 0x1d543bc892c8d1b 0x1b241e786348d57 0x228405084b48d7f)) (q (w 0x93426a474786ce 0x190c45b863e89ab 0x161432f86bf0c8e 0x36c39c87550b6e) (w 0x15cc256465f8076 0x15ce24283f711fa 0x15ba187c30f07ed 0x17c3b547519176))) (q (q (w 0x604296861d0efb 0x1bbc376869702fe 0x161435f868d0dea 0x36c39c87550ba2) (w 0x13dc36b41818076 0x1afe27b85f28d1b 0xc241da81810386 0x12dc23b87d90e8e)) (q (w 0x11ec3d987510996 0x20ba0c0c03b0436 0x102c06cc47b01b2 0x8620c0c1810ea2) (w 0x1f140b6823b0192 0x6043a884cb0436 0x1d1a0c0c03b012e 0x44c074430f861e)))) (q (q (q (w 0x3242628127050a 0x3a645883cb0432 0x1bd2142c4f70b99 0x132c07445cd89ee) (w 0x6063a8840b0302 0x6040b680d90f89 0x36601d87510816 0x24fa0c0c7c50cbd)) (q (w 0x237a32fc0ab0e62 0x1cc611d80c90e9a 0x1a5c376815f0cbe 0xf3416482cf0302) (w 0x21d418483290686 0xed423a84d508fa 0x36424087b301b6 0x10220c0c03b0436))) (q (q (w 0x20ca0a8c1510816 0x25c07481470a0e 0x11d410d886f0e8e 0x364240818102a2) (w 0x179c22788d28593 0xca40a880e909a2 0x86c06c81810592 0x5b423a87c48303)) (q (w 0x36601d80d90302 0x106c12b834306c5 0x21fc1fb82cd0872 0x175410a85cf052a) (w 0x36426188e909c2 0x179c10c40d98436 0x15fc3324181892a 0x36c1da82c98bc2)))))) (q (q (q (q (q (w 0xd2426a8477072a 0x233a205c03b01b2 0x102c27b864f0996 0x127a205c0d90692) (w 0x8ec093832904aa 0xb2410d823b8192 0x102c01d87c501b6 0xd241da84d5072a)) (q (w 0xa40c0425581b2 0xf2c1c3802988f6 0xb2606c82550f3e 0x5b4205c9210431) (w 0x1e7c1c382c90f8a 0xec06c82550796 0x7dc22784ae8593 0x106e10c84cb0bce))) (q (q (w 0xe1c01d87c502da 0x9541e5847502a2 0xa0a8c0d90592 0x11dc39880c90652) (w 0x1d6409986f10bfe 0xdb406d83b51096 0x86c37a84f7050e 0x13541ca86390d92)) (q (w 0x1bac1a483cd059e 0xe01d80d902a2 0xe1c3ac80290de1 0x36c1da80030796) (w 0x36437586c906da 0x8442b9400382a2 0xa6261846f11ea 0xc26183490c9d)))) (q (q (q (w 0x1e7c458415181b2 0x364001838902a2 0x18140af85f48007 0x5463ce86ba81b3) (w 0x22b2065c0cb01fd 0x54442587b506da 0x54601d86a90d6a 0xb7414b82f50e21)) (q (w 0x50a12ac03b05be 0xd2443a42c98312 0x57c35042cf8686 0x154c25642df8e16) (w 0x185a256c6b507ee 0x22140a881310476 0x13dc34786ad090a 0x23020a8c6310d76))) (q (q (w 0x22841ca80050186 0x24c444340c390ea 0x163c23d876b0d6e 0x1ed42be888502d2) (w 0x30c1848329073a 0xed40a883f7059e 0x1aa435686b5052e 0xc35d84f70d1e)) (q (w 0x1ada061c03b09aa 0xdb41c387590302 0x1ac43da8309061e 0x137c35d84f70d6a) (w 0xed406183cb0792 0x30e00186a90d5a 0x54627084190ba9 0xdb41f181c10fa5))))) (q (q (q (q (w 0x1ecc44284ad02a2 0x1aa435683b50052 0x1adc27c84c311ea 0xa601d800308de) (w 0x137c2c481a10959 0x13e401483cb1162 0x30c261846f0d6e 0x1aa435686b1076a)) (q (w 0x1daa014c0030d1e 0x170430b8531124a 0xbd421e84930262 0x57c35b84250d6e) (w 0x12043d9888508ea 0x1aec27b86a9076a 0xc23e86b30c62 0xc34780290076))) (q (q (w 0x84c1c580e88187 0x1ac401488b10836 0x1022061c0c30006 0xa406184c3042a) (w 0x30e01d85e28053 0x1aaa074c36d1155 0x1daa0a8c7c50076 0xfec1338219036a)) (q (w 0x11dc20541698052 0x1ffc255822e8303 0x52c0cc843f04e2 0x1e843f681410ed2) (w 0xa423b81810ed6 0x99c0e188a28283 0x6063cf83f70912 0x135401481690282)))) (q (q (q (w 0x8bc25384e48283 0x16820b4c457089e 0x1da410c41a18076 0xb341618459030e) (w 0x5a413388b3079a 0xa448280290282 0x5062e789468053 0x193c2c983430b31)) (q (w 0x1e7c166858909aa 0xa4261846f09ca 0x854204856e82d3 0x22c42c484e10876) (w 0x130c0b483cb0f3e 0x13dc0b640298052 0xc014803b0d76 0x11dc23d81808007))) (q (q (w 0xa4001816d0f8a 0x11f414541698076 0x78c117818b08ea 0x844014800302d2) (w 0xec13c40038052 0x5a601d83548053 0xf920c0c03b07d1 0xec3ad41878076)) (q (w 0x78e01d83a08317 0xf9a11dc03b073d 0xec1f042678076 0xa2e01d835884f3) (w 0xd5a166c03b06b5 0xec1d142cf8076 0xb6e01d82da861f 0x212a16ec03b05b9))))))) (q (q (q (q (q (q (w 0xec41e43558076 0xd6601d873486af 0x1cf21adc03b0ead 0xec27943958076) (w 0x5601d8014873b 0x235a1cfc03b0f1d 0xec2a243a18076 0x6e01d801a8747)) (q (w 0x1f321f0c03b0e81 0xec2aa43e38076 0xf9e01d855e87cb 0x15821f4c03b11a9) (w 0xec3a444098076 0x106601d87768817 0x205a20dc03b0f65 0xec3dd443b8076))) (q (q (w 0x10fe01d84b8887b 0x1522227c03b09fd 0xec2e944578076 0x12b601d85ea8957) (w 0x123225cc03b1259 0xec032448d8076 0x5ae01d816a80cb 0xa9a279c03b0a5d)) (q (w 0xec4a042a78076 0x66e01d819a89ff 0x24ba0b6c03b02d9 0xec0ad452f8076) (w 0x56e2c288e48077 0x151627c846f0e2d 0x1b822a4c5790515 0x138a1eac29707aa)))) (q (q (q (w 0xdfc2a844e3804e 0x96416e437b86f6 0x35c068854e8aa7 0x99a2aac87d0256) (w 0xbec2c785b70b16 0xbbc1dc82668abf 0x15ce07d81268ac3 0x1cec09380f70a9d)) (q (w 0x1bc2a7458b8fc2 0x1de413c459980e6 0x168627b837311ca 0x17062d082170e35) (w 0x1b942e083b50239 0x189c06380c909e2 0x1f402381351296 0x21f407c860b00f6))) (q (q (w 0x3042a7407b8a0e 0x247c10c40c7818a 0x1c0c1da81c1103a 0x47631381350c16) (w 0x1c6c24684830e19 0x1c5c38181c1103a 0x13e43ac86d5038e 0x1b942da81c70e2e)) (q (w 0x3ec35c80db0aaa 0x153c06a811d0252 0x189c09a860b0b32 0x45a08ec07b018e) (w 0x26c04f81290116 0x189c09a860b023a 0x141203dc07b018e 0x182c0e080c78426))))) (q (q (q (q (w 0x4c40998627023b 0x49c03dc07b0c8a 0x1c4c22d87428aab 0x101c248828f02e6) (w 0x14c42db84f30352 0x239448c89030aca 0x1c6c0e184f70e2e 0x1b544a58217018e)) (q (w 0x1fc04080db0d16 0x162c2a786b90c16 0x12c02f80f701f6 0x4cc08e458b8256) (w 0x1ec2aa858b0c8a 0x3dc2cc812a823b 0x4c43058645024e 0x1ec08e8627026a))) (q (q (w 0x45608a808c80f7 0x47606d80350d71 0x1b52165c2cb0e85 0x5fc1cf455585ea) (w 0xd962a983648b17 0x151627b85450e35 0xea6175847f0751 0xc3a2a9c3130341)) (q (w 0xb0c158430f8626 0x170647988c48563 0xfda2e9c1d50d6d 0x7542e145d588fe) (w 0x89a2e1c4ef02be 0x13820c9c1970326 0x15444f42278b0e 0x10fc34740558012)))) (q (q (q (w 0x8ea270c8f10d66 0xc4c16645878626 0x178e284839c8bc3 0xb6a166c5790599) (w 0xe3c26043d587aa 0x17ae15483b2871f 0x186c09889270c6d 0x70432d82010426)) (q (w 0x18dc09189008403 0x80449b85fd0266 0x223c119801c8247 0x48c3ba804b009a) (w 0x17f409986371212 0x72026c201126e 0x31409380fb041e 0x4cc49b8637009a))) (q (q (w 0xe72026c2010bfa 0x122c06e41238b5e 0x207c1fa84c7029e 0xc042044201803a) (w 0xed40e085fd09f2 0x80432d804d123a 0x23da100c48511ee 0x1774363420f890a)) (q (w 0x1b643ba85210982 0x131e0758249020a 0x1e141198843076a 0x7f432d82190a8e) (w 0x13d400e86dd0ade 0x83c37082010dce 0x99a100c47d0916 0x1d942e0420f8602)))))) (q (q (q (q (q (w 0x1b8415884588bbb 0x131c06287f104fa 0xed43ba822f09ca 0x13d41008199033e) (w 0x1e143d087ed02e2 0x1da437385dd0a1e 0x7447b82170426 0x23d422984ae8403)) (q (w 0x7dc2f388f303fa 0x9f600e848b0432 0x124401f82d500e9 0x14c428483190352) (w 0x16141ce81a103c6 0x1b6400888e51232 0x4241da84410eea 0x23d407581050202))) (q (q (w 0x7f43ea845b09ce 0x17040b985470bce 0x1b9c27a827d0dca 0x23dc24586dd0cb2) (w 0x4633e801d0402 0x6640cf887f0b81 0x4410a865b00eb 0xbd40c04011803a)) (q (w 0x9f61dd81e28403 0xb56180867b041d 0x122c0dd82910cb5 0x2292008c011003a) (w 0x53c04a4291896e 0xc6642c84e4812b 0x1b8a229c56511c9 0x10222cc01108f6)))) (q (q (q (w 0x19c0b985fd0632 0x1b1c24a843f034a 0x11dc36f815f08f2 0x14c434a867d003a) (w 0x23dc00886e31232 0x119c2ec401d88b2 0x1062f388f30faa 0x1b8c23784f70dcd)) (q (w 0x2462008c01d0022 0xd4347401d8a76 0x1c84093445981b6 0xa7e15c829e88cf) (w 0xae61b783710aa1 0x9f21b7c4530b35 0x1524472427d81e2 0x1fc3ae44c784ba))) (q (q (w 0x166e3e2816c8a93 0x2462091c1230899 0xe7a2ecc15f10e6 0x5fc21e439f83aa) (w 0x1f2a2fec6b90e26 0x42e004810b0b72 0x3ec11987d50a8d 0x186e07d82328bff)) (q (w 0x1b1a1acc2f506b1 0x1b5436886cf0126 0x9742f046378d92 0xb0616082ca8bc3) (w 0xc1a165c3450661 0x13dc01442c18582 0xa8619a82a08053 0xb72183c46f0d19))))) (q (q (q (q (w 0x2ec145433585f2 0x27c095463986ea 0x23fa32cc0830ee6 0x19da32dc48703fe) (w 0x7fc11f865b006a 0x8440b6465b81b6 0x197e32d867509de 0x197c22c84ef00c9)) (q (w 0x196c41540658cb6 0x121c032465b80ca 0x6e40f086568cbf 0x225c11d41b980fe) (w 0x171c3668585033e 0x72c0ed83130c6e 0x59c286820b0daa 0x42408086c90cae))) (q (q (w 0x12140dc812d01d6 0x1aa426f86c70902 0x197c32d806501b6 0x197c35480650f52) (w 0x82411a416781b6 0x36c3548189020a 0x59c06a80cf0cae 0x19632f80650cb6)) (q (w 0x15ba06ac35f1121 0x13dc30641678986 0x70c10686be8313 0x34c1b541b988de) (w 0x2312069c26d0652 0xdcc0c341db829e 0x8261b9818083c3 0x1cec105c9590b19)))) (q (q (q (w 0x8fc2d8420d91ce 0x83e27c820e8477 0x157a100c4f90401 0x1f44032426d89f2) (w 0x156029805486bf 0x102286c0a906cd 0x13d401d4041829e 0x91612284bc8077)) (q (w 0x123206ac02f01a9 0x8fc296448d89ea 0x13d6050850c897b 0x1772286c4f90a5d) (w 0x84c003452d829e 0x14be07e8126800f 0xdac0818271028d 0x157e192895f10ba))) (q (q (w 0x16c622585ad0359 0x5b62cd81b902d9 0xf5416e81650db1 0x6e63cf88a282cb) (w 0x18221eac047069d 0x8440b6459b80ce 0x5a612e816882db 0x84616e84550f79)) (q (w 0xb3a22ac13507c1 0x17762bc85c78aea 0x4232dc92b0da5 0x2ec310465f82da) (w 0x19960b482cf0d3a 0x12d233ac2f50d6d 0xebc44c809f028e 0xc9443782af06ce)))))))) (q (q (q (q (q (q (q (w 0x2943b346778e96 0x113c385467b814e 0x1cb432f467d8da6 0x18b2346c36d06e6) (w 0x34e0f2832901a6 0x17d4302844f0bf5 0x18b6033844e83cb 0xb6a0adc15b07ad)) (q (w 0xfb443b4695852e 0x1fec39746ab84ba 0x5b410c46b18fba 0x1c44049870a8d73) (w 0x24e37187170de2 0xa00fc01f0821 0x1445746c79042 0x19cc1dd83ee8db3))) (q (q (w 0x151a1f7c35507c2 0x77e118823303be 0x19ce0be80690979 0x127a1a6c0bd0699) (w 0xf2444e43f587ea 0x1ad41f686b28dbb 0x8b6116869e8dcf 0x8ea375c37307c1)) (q (w 0xc943ff470382fe 0x89443584aa8e5f 0x1cc0628124844b 0x115617b84548e63) (w 0xc7607e831d0b7d 0x1b6a2f1c5e30925 0xff43748701051a 0x824387428d8806)))) (q (q (q (w 0x15e416742098dbe 0x1b6e27b886c8807 0x15c2374c9590ad9 0x232a39ac0d701a2) (w 0x21742af81030212 0xc9411988a08e73 0x149c09a800e8e7b 0x1c7a3a0c0d101ae)) (q (w 0x47a3a3c58f0aba 0x41c0a3405d80ba 0x1ce442480d701a2 0x1e0208fc405064a) (w 0x1fe094851f00fe 0x14fa202c88508b1 0x14fe0b680c70426 0x4a406b81050a9d))) (q (q (w 0x5b408e47398256 0x1d260988644823b 0x1d360b681f703d9 0x246429888310351) (w 0x284096805f0a8a 0x1a2c08e874d0202 0x1c360af870c825b 0x14fc096818d045d)) (q (w 0x14fe0968231020a 0x4c0a4817709f5 0x152c3cc81a90122 0x10c407180e5040a) (w 0xcf417e82fb03e6 0xa9c29885170a76 0xd541f0835b072a 0x19bc38d83811232))))) (q (q (q (q (w 0x1a8c08e87010d8a 0x1a2c29f862702da 0x1e427687388027 0x16d436a860b0dca) (w 0x1de41aa81b7041e 0x1ce2048c11d11ca 0x1672071c4ed0b32 0xc243f386f30b46)) (q (w 0x1a8c07186e502c6 0x30c2bb862702da 0x39604883b5023a 0x124c2a580330869) (w 0xcec1368089087e 0xce0c5830106fe 0x24401980e50c15 0x240c28a87790a12))) (q (q (w 0x1b1448c88e5073a 0x5b4351811d0e02 0x4c019c4d30c4e 0x1a2c29f8717025a) (w 0x153c3f883ee8027 0x13b408480fb020a 0xe0408e80e3024e 0x2ec37280330e36)) (q (w 0x5b435180130166 0x1c5c29f8627025a 0x1d22009c5450d16 0x4b400980338b46) (w 0x1bca009c53f0c4e 0x4a2044c3bb10aa 0x244044864501f6 0x17c31385450066)))) (q (q (q (w 0x4c38b853f025a 0x2260fd81168027 0x189a048c4790025 0x8f438940338066) (w 0x252c1338695076a 0xcc0e386d50a66 0x24447285650ef2 0x4b4345811d0de6)) (q (w 0x8c2009c0130a7e 0x15140098109025a 0x6ac435835a8027 0xce48c85310352) (w 0x2461da8785018d 0x1c6c3c282150a09 0xed404886270702 0x151403d840907c2))) (q (q (w 0x71c38b407b823a 0xb4403d82f51296 0x24423f86d48123 0x120c38685fc818f) (w 0x5b4351811d0a8a 0x1b54009868b018e 0xbc42a840138122 0xdec1aa83e1076e)) (q (w 0x24647287790ac2 0x31e12e83730515 0x1c5a071c3990e3d 0x4c23d84870aaa) (w 0xf54094401380f6 0x39622982d880f7 0x9e208ec5cb0621 0x213430840e381c6)))))) (q (q (q (q (q (w 0x9e2096c5070a32 0x188a0bbc3b905de 0x231c009418b88fa 0x18a4237862483e7) (w 0x1e220fdc4f709f2 0x3f4308823d808e 0xa9e18e87b10b7e 0x256428c87b10c21)) (q (w 0x178a153c2a7117a 0xbb40e3862509f2 0x20942118039011a 0x11d4160403982da) (w 0x188c0fd80e48583 0x9ac01282ed0582 0x5b441283f304b2 0xf5c0c540258c32))) (q (q (w 0x55410385390b0a 0x20942418619004a 0x185400981d50776 0x13e42ec402582da) (w 0x11d424086250c26 0x13020c5c16d0c2a 0x188c1eb857f03f6 0x18540ea83bb0316)) (q (w 0x162c311426b82da 0x189430984f90316 0x9ac30c8479090e 0x3ac41280250c42) (w 0x75409580b300a2 0x4c01c81050c2e 0x4a4024816d0c2a 0x18a2012c51900de)))) (q (q (q (w 0x1d9c31286131216 0x13441f587d907f6 0x68441183091142 0x188441286150186) (w 0x4a408280eb02da 0x56c31140398c22 0xe4241847d0c32 0x7ec0b68825004a)) (q (w 0x4a4075861d0776 0x9628c861100de 0xf9414b84750c45 0x15941b683648073) (w 0x189417a88e509fe 0x29c30986190072 0x49c02f807700f2 0x13b406886170256))) (q (q (w 0x209430783bb004a 0xa9c30e81fb02da 0x16dc2c782d4804b 0x1ff4265827e8073) (w 0x1260df81bb0372 0x1460df848101b9 0x6e402881af10b1 0x1440c281da80a3)) (q (w 0x1a82024c16d0092 0x6640ed405189f2 0x1d410c415b82da 0x1d820c2c14f02da) (w 0x135426483930042 0x2c4084822f09ca 0x77c2a38217033e 0x1e7c2ff87850fda))))) (q (q (q (q (w 0x860c2815b029e 0x2c601082150371 0x179c479845101b9 0x5b410c804103fa) (w 0x10605880210092 0x2c631280bb0d41 0x8601087690081 0xa1423784f91235)) (q (w 0x13e436d415b8836 0x56e0d1815a830b 0x1a8430480670cf9 0x23cc0dc418b85a2) (w 0x59c46241af8386 0x56c0d787c5012a 0x6220adc17302da 0x97c1034189838e))) (q (q (w 0x8ec393884e835f 0x11bc0fb86be837f 0x240c641db8386 0x15bc04a88c510d2) (w 0x7aa0c6c16702da 0x1f140b3818d012a 0x6360ed81a302da 0x4a0edc4f70d75)) (q (w 0x11e418341df896a 0x7de265801283d7 0x11220fdc75f0365 0x57c1f681ad0b5a) (w 0x84c2ba423b89de 0x132c259830902d2 0x231c00881c30d7e 0x14ac14b85770b9a)))) (q (q (q (w 0x8ec0d685b10026 0x13bc1fb87c102be 0x6140f5818d02b6 0x11dc237816d0f72) (w 0x6260338188835b 0x12dc0d985c303b5 0x11dc3e083ed09ca 0x1ee40c2818d0346)) (q (w 0x1694009815b02da 0x6b422d81c30d7e 0x62623781eb0312 0x6b607682370fb5) (w 0x1ada0edc5df045d 0x1dec10141eb89f2 0x5b40c480510a56 0x8840ad84ef0352))) (q (q (w 0x4c0f581d50452 0x5b43e2805102ce 0x6a4294877f0312 0x6340ed815b09de) (w 0x59c00941eb8346 0x88e41c82228477 0x203212fc1890f89 0x9fe0e0826b89f2)) (q (w 0x12dc2e181db0d6d 0x116c12c82eb0af6 0x11342248417051e 0x14ac21185db1046) (w 0xfb40d281bf0a52 0xb7c38587af0026 0x19c369848307ee 0x9fc27c86ff0c12))))))) (q (q (q (q (q (q (w 0x97c0c28051012a 0x5b427781eb00be 0x6240c6815b0346 0x56e10a826a80a3) (w 0x220a0c2c7670025 0x11ac0ad41898006 0x56a0c6c46f00a2 0x2bc48a41a588de)) (q (w 0x2402983cd042e 0x13343a182b10586 0x53c14a819909d2 0x11fc0c68189034a) (w 0x209c0a5418980a2 0xe94157886f010a 0xe240ad81990e86 0x21fc26783c304fe))) (q (q (w 0x1e7c0c684e509d2 0x11bc0d1818908fe 0x62c369418980a2 0x11bc0e0833909f2) (w 0x11fc0b681890022 0x56c028847d00a2 0x11d4028415b88de 0x1f12028c15b0f8a)) (q (w 0x13bc028801b08f6 0x626237809482b7 0x6a04ac09504d5 0x25427780510376) (w 0x6c240815b08de 0x147a028c4ef00a2 0x1a240bc4095820e 0x18b20adc16d0d26)))) (q (q (q (w 0x14448c417985f2 0x63636c80128317 0x2720ccc1350c21 0x15041ad409d833a) (w 0x36c1cf81d501d6 0x3140a541a580a2 0x1dac43e812b1226 0x59c3cf86b91212)) (q (w 0x4bc0ad81a50026 0x17da097c05f0b7e 0x1f4c35481c100ce 0x6960d181db02cf) (w 0x4a4010849f1141 0x6943b584a70952 0x69602f816d0432 0x92446280030b51))) (q (q (w 0x840b685470372 0x1d40d2856e837f 0x151c2e081b90386 0x5b43cf8167037e) (w 0x59e328865680eb 0x222a0d2c21b00e9 0x1b4a06cc0d900ce 0x53c0d241b98b36)) (q (w 0x4bc0d685ec837f 0x55c41c82230b16 0x24640bf850b087a 0x17e430381bf0bee) (w 0x1a403585ef0c02 0x7040e1818f00ce 0x1440a7815b047e 0x4bc0d6863480d3))))) (q (q (q (q (w 0x55c41c82230b16 0x5fc48c843d0a16 0x1b2c35e823f0d52 0x18403186d10caa) (w 0x1a40d280510bf6 0x56c0e081c3031e 0x3641024061829e 0x18e11f816d08fa)) (q (w 0x53c0ad823f0039 0x2cc095401d80a2 0x56c02f801d00c6 0x760e08061029e) (w 0xe041ca880506a9 0xc94009406180a2 0x1a6257801280c7 0x4a035c4b10025))) (q (q (w 0x12640f6412f8ec2 0x63e24c833082b7 0x61a0c0c0510301 0x130c009418780a2) (w 0x6b602884d8834b 0x4a0dfc05109b5 0x126419741db8642 0x7b624c833283d7)) (q (w 0x4a10cc32b0025 0x12a400942238652 0x9ae028849084bf 0x9e2133c05104cd) (w 0x79c009427980a2 0x9fe410801283cf 0xd52142c4991001 0x2114009429580a2)))) (q (q (q (w 0xb0602888508563 0x22fa16ac05106b5 0x22cc00943078932 0xc9602889028643) (w 0x30a194c0510729 0x14426040c380a2 0xcbe02888e48657 0x4a198c0510739)) (q (w 0x17a400943338bca 0xc8e191801286ab 0x4a1adc71d0025 0x126418f436590ca) (w 0xdee0288436863f 0x4a134c2690025 0x2324009437f9196 0xe5602883e08727))) (q (q (w 0xf921ccc4990b75 0x1441f3439d80a2 0xf564058012879b 0x1cfa1f0c05107d1) (w 0x1ebc00943e580a2 0xfa6396801287cf 0x10221f7c7070025 0x21fc009440980a2)) (q (w 0x10d645080128863 0x4a21bc8190025 0x217400942838506 0x114624c87428893) (w 0x4a21dc0510875 0x24440094453923a 0x10f6028843c8923 0x10fa249c05109ad)))))) (q (q (q (q (q (w 0x14422b443f80a2 0x129e02884aa88af 0x12b21ecc05107b1 0x14425c44a980a2) (w 0x12b624c86528957 0x138a257c05109fd 0x126413744b18932 0x9ce24c827284df)) (q (w 0x4a24fc49f0025 0x14425e40038006 0x12d63a580128967 0x68225cc5230025) (w 0x25c00941a180a2 0x12f60288552812f 0x4a1f9c49907e5 0x14427044c19226))) (q (q (w 0x132643d80128987 0x152265c7b70025 0x1441cf40558932 0x133624c852c873f) (w 0x48a263c051098d 0x12641c1412380a2 0xdbe028836e8707 0x18da0f0c05103c1)) (q (w 0x12641cb44cf8932 0x13562af8012872f 0xb2a1c7c051071d 0x126404942cb8932) (w 0x135e33d80128127 0x4a0a0c1410025 0x1b1c00944d98cee 0x13862ca801289b7)))) (q (q (q (w 0x4a271c0510b15 0x34c00944e58d1a 0x13be028867281a7 0x89227bc6dd0025) (w 0xfd4009422580a2 0x826028820887eb 0x242146c4990519 0x2104009409180a2)) (q (w 0xce028803289f3 0x4a22ac05108a9 0x1cf4009411f823e 0x1416397801289ff) (w 0x392284c0510dd5 0x14407140e580a2 0x5de028817681c7 0x4a01cc0510071))) (q (q (w 0x12640fd40518b4a 0x4e490801283f7 0x8ba217c42f0c8d 0x40408282c9028a) (w 0x1f2a164c5490856 0x1f8c3c6442b80c6 0xcc41f684628933 0x1ad41e686b288c7)) (q (w 0xc40fa838e8a2b 0xc60c5850b03a2 0x1a3a0fac425106d 0xe3e35a86b3109e) (w 0x1aa228bc3b50529 0xb5228fc6b70a1a 0x754271452383aa 0x1ac25b83288a53))))) (q (q (q (q (w 0x14b609882948a57 0x4cc35081c70be9 0xdb422c82950eb2 0x14ce1da862f0d26) (w 0x4841d4848301a9 0x21dc24d840a81ab 0x11e434b86a10342 0x1a6c12c82810786)) (q (w 0x208c352836d076a 0x197a205c69d0186 0x40c34b84bd06d6 0x20fc1d480810f1a) (w 0xe6407583b508b2 0x35634d828701aa 0xa0420580b704ad 0x1a6c075853301aa))) (q (q (w 0x12f205bc4590692 0x1dc430a40d581e2 0xed405b82950262 0x18bc22c835106da) (w 0xe342968614816f 0x11641b683b5016e 0xdb428b40b78c5e 0x185415185f481e3)) (q (w 0x18bc07881310266 0xa06010868e81e3 0x56c27484710365 0x162444484fd078a) (w 0xeec14a43498d36 0x3c41b683490d2e 0x185409884590592 0x1a4a164c62f071a)))) (q (q (q (w 0xe3628683498906 0xe361c684770d41 0xb2427381fd0509 0x2522078c45901e2) (w 0x175c48741fd849a 0x60c0bd84bb053e 0x8b423184bf088e 0x1714411864d0d3a)) (q (w 0x15ac19885af0186 0x1a643cc85590496 0x1a820bdc4410d22 0x5ea0c1c6930a1a) (w 0xdb41ca8351071a 0x11fc0c1417b84ee 0xdb40bd869f08ea 0x95c1a584e682f7))) (q (q (w 0x13a422d81fd02f6 0xed41dd83bf077a 0xdb434d86a5052a 0x37c078868f08b2) (w 0xc42078c62f0262 0xf14116817b8612 0xa942e48483075a 0x143417e86930496)) (q (w 0xef423786970d42 0xe542e283b50776 0x1a4434c80c3052a 0x18bc098845906da) (w 0x3c42c482b709a6 0x70431540f18d36 0xa7e09985f5050b 0x2dc27484710c55))))))))) (q (q (q (q (q (q (q (q (w 0x1a6c0788615070e 0x70423984e8816f 0x1a4c2fa838308fe 0x1164245850d06ae) (w 0x18bc1dd8697076a 0x6a078c0b706da 0x111c29b822d090a 0x116c34f828f0896)) (q (w 0xadc29a831e856f 0x116401083310b5e 0x1a8423a84e9016e 0xeec34b83b501e2) (w 0xc942c740f18c5e 0x1e32078c45901e2 0x17d439d88e712b2 0xade09881330c2a))) (q (q (w 0x18bc1dd869701e2 0xdb415b829481e3 0xade07884590c5e 0xadc34b80d50501) (w 0x4422c862f01e2 0x15dc06140b7816e 0x1fec19440d5891e 0x1d641a440f186da)) (q (w 0x1a941c0848d0d3a 0x71c34486a1042a 0xed422c81350bea 0xa7e14f82818c2a) (w 0x3241c580ff0d05 0xec00887710d3a 0x70c35083010b42 0x116410b862b0d4a)))) (q (q (q (w 0x1a6c4588281076a 0x1e3201dc29f0c5e 0x2b63f08315015a 0x22c405685070e41) (w 0x44c18a40ad8d36 0x22c40568731018a 0x1cc08a40ad8d36 0x16439040ff8e62)) (q (w 0x119a02cc125011a 0x3fc341805900de 0x22c401b80ad050e 0x18bc01d85f50d36) (w 0x1a2201bc281053e 0x18aa01dc037123e 0xdc09a86150f0a 0x9e201bc03b0bea))) (q (q (w 0x72c035403b8b1e 0x2b64a9840880b3 0xcc207fc2ed0811 0x19c21f41138e8a) (w 0x4960898412822b 0xa062048509085d 0xa1e06d80490d65 0xa005c2130015)) (q (w 0x88416a429f88fe 0x5b4412861d097a 0x5b401b861703aa 0x1ab2110c61f0bfe) (w 0xade16a80d503aa 0x36c27881bd1265 0xdd415b42c982da 0x8401b80bb0592))))) (q (q (q (q (w 0xf1c026822102da 0x2cc3e34221876a 0x17fc3c081d505aa 0xf2c28385190cc2) (w 0xf1c1e4884d031e 0x1d043e342b789be 0xf24426818f0796 0x5b401b82b7078e)) (q (w 0x4d430142c98442 0x22403d43118c3e 0xb2407c887d008e 0x88442682b70622) (w 0xda023c16d006e 0x36c0ea816d05aa 0x8405d80898c62 0x71c2574221809a))) (q (q (w 0x1dc20f803301c2 0x192c09580db00be 0x18ec27680d10c62 0x22215bc1310c66) (w 0x4a409581050166 0x146415b856d00de 0x884098816d006e 0x5b401b83b50262)) (q (w 0x192c257406f808e 0xb5410a80b30aea 0x5b441281c710ae 0x94010861703aa) (w 0xdc1da81c100de 0x11c45e804702da 0x16f4099863c808f 0x55c0ae813a80df)))) (q (q (q (w 0x73c0eb86af0d6a 0x10b4102819b0352 0x2cc064805f05aa 0x14ec29881270252) (w 0x22619785790316 0x66e31881330bed 0x138c32081330c0d 0x224075819b03aa)) (q (w 0x6ec25684cd0836 0x85c109859700de 0x1be023816d006e 0x109439b88130511) (w 0x11f423f869d0d26 0x164439584750d42 0x1a9401b83b5030e 0x127c05084488113))) (q (q (w 0x1a92050c37f03e6 0xdc1b685890052 0xfdc34d83ef096e 0x18c1d783b51092) (w 0x1a840e285f48053 0x71634d82f505ee 0xdc0e2874704cd 0xd6c13482590d26)) (q (w 0x95c1da828f0052 0xac41d7827f1092 0xfdc0f9839300c6 0x1f9c05040298d36) (w 0xa20e2c0630d36 0xfa425c878d021a 0x79c03188490b12 0x88634d80a103e6)))))) (q (q (q (q (q (w 0x9a634d81090141 0xdb421080890051 0xa0c1f4802d005e 0xccc110869b0892) (w 0x10dc27f402980c6 0x7cc0f380290f1a 0x714134869b0142 0xb0417a876e8053)) (q (w 0x964138869307ee 0x18c01b836b1052 0xdb425a828f0052 0x1e32016c0d707d2) (w 0xebc029802d0206 0x162016c063096a 0xf0c0164059896e 0x10dc11941c58d36))) (q (q (w 0xdb404481090856 0x79e01681c50712 0xfdc226817f1011 0xa41f580890d3e) (w 0x1a4c100858f0b56 0x7141c4803706da 0x1a840f3868f005a 0x35c08384988113)) (q (w 0x22414784db013e 0x18c0e2824d0f8e 0xa43ec869b005a 0x71606881468113) (w 0xa404484830ba9 0x27c083878c8113 0x79e04484f907d2 0x9fc15781c50051)))) (q (q (q (w 0x2241f484f903ce 0x71413083f6838b 0xd6c01680290d36 0xc341e040298112) (w 0x1a6434e866508c2 0xbc435084770d22 0x2dc088836d05ea 0x162400887f9057a)) (q (w 0x15dc1a4802d8d36 0xdb414a83950186 0x11fc3494089806e 0xe540618577005a) (w 0x71601b836d052a 0x79e186833d07c1 0xf042a583130239 0xbf40e2822d03ce))) (q (q (w 0x2dc08886910d32 0xdc1ca8295057a 0x134c06185c506da 0x22434d85890022) (w 0x22423c86a08113 0xe5414a802d0d26 0x30c2bb836d006e 0xa541da80f0805b)) (q (w 0xdb422c802d0d4a 0xa140fe402d806e 0x13742734089805a 0x3c601680b70796) (w 0xe5418080890be9 0x128c35080f108b2 0x2dc34d803706da 0xb60168253049a))))) (q (q (q (q (w 0x12a2044c0370305 0x1ac431740b7876a 0x12f41da88f90776 0x255c28f40f18656) (w 0x40c0838780823b 0x12cc0b6878c8307 0x1d8c03e802700be 0x71424186f6838b)) (q (w 0x1f4c23f858d02fe 0x50c0a5814d046a 0x9c03e87631132 0xc0c17541c58146) (w 0xd0c273407180e2 0x15dc2e341e7868a 0x7f616880650186 0xcba038c79f00e1))) (q (q (w 0xd0c08d4221859a 0x30c0ea83f88467 0x16342a6878107da 0x9862298574846b) (w 0x23ba134c3450b25 0xe440f5427f874a 0x94c152832c8507 0xcbc2c985dc84a7)) (q (w 0xd041a284790906 0x2cc1688065049e 0xa160b680110612 0x4418480b303f9) (w 0xa140f5845302da 0x8d20fec0a304fe 0x120c292878d0462 0x19403182ab0756)))) (q (q (q (w 0x5b4051830905a2 0xb0c162427f81ae 0x83a13fc27f056a 0x17d434b862f0776) (w 0x14c09442858d42 0x7f413f828980fa 0x53426041fd88fe 0xaa415681ed0296)) (q (w 0x7f406480c50146 0xa2415a41ed8f3e 0x28c0fe80c904a6 0x101c3c0427f83da) (w 0x6c09487ad00be 0x50c1688065090e 0x16340c585310756 0x9fc15581ed1132))) (q (q (w 0x1940fe80a3018a 0x3fc17541ed85a2 0x7b4168806506c2 0x69c20440ff876a) (w 0x4416880650442 0x5b418480b301fe 0x7140f683b1076a 0x1a40d2840c81ff)) (q (w 0x1634294839503e6 0x1e340c1814b029a 0x6c07580a31132 0x41c24382d100ca) (w 0xfdc17582ed0212 0x4840f6848308fe 0xb3a0d3c16d01fe 0x194197857904c2))))))) (q (q (q (q (q (q (w 0x15d4141830905a2 0xcbc2bc82cf06da 0x69c06b80c50022 0xb4403284790906) (w 0x5b405183090166 0x4207fc0ff074e 0x69e12c83610442 0x2cc168806501fe)) (q (w 0x9d207fc16d0612 0x3fc196824f0906 0x7f601783610146 0x57c061877b0409) (w 0x28c059878d0a9a 0x194243801b02da 0x9aa130c48305a2 0xc942db82ed102a))) (q (q (w 0x10241da82d100ca 0x9fe168806505da 0x9fc39480c90839 0x10241ca83b508a6) (w 0xbac17682d100ca 0x7b40fe807d08f2 0x23bc41d832c83db 0x7b413080d703fb)) (q (w 0x139a0f6c0ff0146 0x7b40c783430596 0x8ca07fc0a301fe 0x1d0445a81eb068e) (w 0x52c07f80790242 0x7ae3cf80a3029a 0x1c920f6c3ab0251 0x20d43a0423380fa)))) (q (q (q (w 0xb1c12980c901ae 0x4a402982b5049a 0x11fc07f80a305ce 0x9d4127832c80a7) (w 0x9360518361005e 0x7ac44c87410921 0x11fc24183f701fe 0x1f4051802700f2)) (q (w 0x120c029824d05d6 0x71609081c480a7 0x1940e281a705d5 0x5b418480b305a2) (w 0x69c17381ec834f 0xc0c454405380a6 0x19444c823506aa 0xfdc01b830905a2))) (q (q (w 0x4242df82330906 0x14c172812908fe 0x1e7c051816d01fe 0xc141348302834f) (w 0x15d445e81c58f3e 0xc2400882cf06da 0x15e40d380c501ae 0xb4403285bf065e)) (q (w 0x11e4241816d0166 0x19607f805305ca 0x87408781e700e1 0x35c45e80250262) (w 0xb8c17080a30192 0x3fc02982e50252 0x71435c407180ca 0x1c407c8741029a))))) (q (q (q (q (w 0xd740fe80c901ae 0x14c172812900ca 0x28c07f848308f2 0x16340af83cc80a7) (w 0x21f2032c78d0a9a 0x63c001407180fa 0x62c06c889280fb 0x1e7c12b40d9887a)) (q (w 0x43e3cf83c281ff 0x1622006c79f0019 0x1e7c1b2414d8f3e 0x7163cf84c4834f) (w 0x20720f3c79f0fe5 0x1e7c3e341eb8f3e 0x7f63cf844883db 0x1302126c79f0829))) (q (q (w 0x1e7c2a3424f8f3e 0x95e3cf84d484a7 0x502003c79f000d 0x1e7c00541418f3e) (w 0x2863cf80a08017 0x10ec27d82370471 0x14a40ea80ef01da 0x812076c15702ba)) (q (w 0x2fc14540ef8176 0x6840f181b105a6 0x16142bc83df05e2 0x44c20b415d865e) (w 0x11ec33c823f02be 0x91c12084770d82 0x91c12087ee8363 0xcc2089c23f0226)))) (q (q (q (w 0x120c35e81e38ac6 0x90c12081130d82 0x44e0d886c3047e 0x78e121824103c5) (w 0x121c089c1130cf1 0x8dc0f186bc846f 0x1a9c0d886c301b6 0x6c402481128363)) (q (w 0x44c0b686908227 0x213428c84688227 0x78e426895c8363 0x19c211bc3810529) (w 0x8e614a83950776 0x8fe0b6847b09e1 0xd7a01ac16d0069 0x8fc35b86bb019a))) (q (q (w 0x1a3c26f80110176 0xa1c06d85970c2e 0x5b401a8405090a 0x4410a82508023) (w 0x5b401a84050376 0xd621281be8023 0x4e409f874f0cc5 0x4e649e86de81b7)) (q (w 0xcba092c0110249 0x440c541bf8022 0x9060088324847f 0xdd40c042438b1e) (w 0x91e00883948303 0x7f2128c1130be1 0x1aa130c10301a2 0x2400281a50866)))))) (q (q (q (q (q (w 0x782134c1030432 0x40c1d783b50486 0x98438c86e30432 0x11744a1426184d2) (w 0x98410c810311ce 0x98620e82948433 0x2302134c01105a9 0x40c3d541e783ce)) (q (w 0x17c40740a38146 0x12cc241870a84eb 0x5b4350847f1236 0x16e4051801b04ea) (w 0x40c22e80a38022 0x3b40d787de84eb 0x1a840ea82750c86 0x30c3c3877b02da))) (q (q (w 0x1bf4335801b0662 0x28c2f587110432 0x44c00886b70206 0x5b435040ed890e) (w 0xfb44188122835f 0xecc14784830e16 0x28c2f5871101da 0x28e00882190206)) (q (w 0x14004889903cd 0x40c05180210152 0x1152051c1030462 0x2032076c6250f22) (w 0x2cc16a41e78426 0x1a840ea8103024e 0x86405186b702da 0xb7c10240a38022)))) (q (q (q (w 0x1a84061877b04eb 0x90c133427f8022 0xa0e222879a8487 0x190c099864b0c11) (w 0x5fc17f82a0850f 0x102422b82950086 0x6c1ce84b30342 0x1dac304805f0106)) (q (w 0x1c2c16886fd0c96 0x4414a40438022 0x3ac02186f08107 0x28c002821f0d6e) (w 0x3dc14382830c86 0x1b8c3cd83db0182 0x982021c16d0d42 0xd4425e801109ae))) (q (q (w 0x30437882870086 0x1e6c07b80a301d6 0x1072021c0110506 0x4425e4261842e) (w 0xc940ae803a850f 0x19ac1a882610472 0x190c07586f10dfa 0x95201dc0110da6)) (q (w 0xfd419782590aca 0x29c378818d06d6 0x63600886d30146 0x1c44228819f03cd) (w 0x5cc13e83d7051e 0x44197839f0b0a 0x17c01d86e3031a 0x3ac06086f10256))))) (q (q (q (q (w 0x28c002821f0d6e 0x1a843cd80f70c86 0x10c369828302da 0x1d4c4a18186800b) (w 0x120c16f87d68077 0x1a840c5853b0036 0x10e0b684870022 0xf8a069c47f01a5)) (q (w 0x1c2c0e580a50f56 0x34c0c5853b0d42 0x44021822310b6 0xca40d2871881a7) (w 0xdb4069806b096e 0x440218223012e 0x2ec0ff82748087 0x121c00d40978022))) (q (q (w 0x1b8c0028625012e 0x44021818b0a76 0x6a2021c483035e 0x1bf4101820510d6) (w 0x62c29d85310d42 0x6c02f81130022 0x27c06786590252 0x10e00880430166)) (q (w 0x119204bc7910075 0x5d42d984a7032e 0x1c4448d854b01ea 0x11f4185825b04a2) (w 0x9fc0b1863902ee 0x189437e866b0f22 0xc942c786d30436 0xcc42d7832f0af2)))) (q (q (q (w 0x44c0ff86e30162 0x23c486801b0022 0x28c37880f70086 0x23e0088005109a) (w 0x23c304801101d9 0x10c3698005109a 0xcfc1e7408f835e 0x190c37880970076)) (q (w 0x443c88238812f 0x163c2c28096813f 0x3440088325065e 0x23c3218943013e) (w 0x10e00280a30086 0xec1b684f50461 0x14192858f109a 0x10c35b81010146))) (q (q (w 0x1adc00280410022 0x57c07740058086 0x440d5403b8022 0x10e00881a88083) (w 0x81a047c0110409 0x44c09d40978022 0x2c60088328813f 0x30a067c0110eb1)) (q (w 0x4419540c38022 0x3b6089850281a7 0x1e6207ac1130495 0x44c2a8413b8226) (w 0x5d608984fa82e7 0x52000c1130001 0x441bd40158226 0x6e008801a82ef)))))))) (q (q (q (q (q (q (q (w 0xf320c3c1130a79 0x441f0418b8022 0x65e008867e831b 0x10f20cfc113057d) (w 0x44c07941a98022 0x6ae008848c81e7 0x6820d7c0110a19 0x442d041a18022)) (q (w 0x80e00884c683ff 0x48a102c1130571 0x441b741238022 0x5460088150840f) (w 0x89210fc0110699 0x4404842258226 0x4401940918226 0x4422a40338226))) (q (q (w 0x39600880e48227 0x182118c0110a11 0x4403240618022 0x92e008828080cb) (w 0x47206cc01101b1 0x4411a411d8022 0x3c600880f0846b 0x148a110c0110441)) (q (w 0x4406a42518022 0x956008851e81ab 0x14aa12dc01108c5 0x4428a42618022) (w 0xc6008803084eb 0x2b2044c0110111 0x4407740ad8022 0x576008815c81df)))) (q (q (q (w 0x8e211bc011046d 0x16413440118022 0x5b426840598162 0x1f603e88ee8473) (w 0x1f2204ec14f0139 0x2403d427d82da 0x1ee0ec84e28013 0x766350820f0be9)) (q (w 0x4ea13fc063075d 0xe84102417582ea 0x81605e8353002a 0x9a40df849d0805) (w 0x1882140c0bb0162 0x502141c605026a 0x11bc218823b08d6 0x6640074141842a))) (q (q (w 0xa2605980968333 0x90a145c5d30d41 0x159417782db0576 0x67c1354295837e) (w 0x195c0678556833f 0x9e419c85070a32 0x13c0a340cf909a 0xc7448283b30142)) (q (w 0x18c0b680fd0b7e 0x1ec4374426b8f62 0x138435c42a18a32 0xa84154c003054b) (w 0x1f2150c131117a 0x7dc48f806b04d6 0x241435c823909ee 0x1ae2035c2a1109a))))) (q (q (q (q (w 0x7de023807d923e 0x57c047406b80d6 0x120c11f863f0a76 0x192c05984870036) (w 0x5b401b8131117a 0x94402c426b80d6 0x1e0405980530702 0x241c28c864b0362)) (q (w 0x1fc202cc071109a 0x1640d8c00f0e82 0xdc09a884d00e2 0x1ae035826b02da) (w 0x34411c82510309 0x86c32580b300a6 0x213403881b0830b 0x1e0c31841b1917a))) (q (q (w 0x14640c28129043a 0x5b401b81b100f2 0x6c60358131026a 0x86e0e082151271) (w 0x704126861b0fa5 0x86e035821b042a 0x854094808b069d 0x71c067408b909a)) (q (w 0xc240ef825101c2 0x163c0b680370342 0x65c40640cf8482 0x197406783dd08de) (w 0x173c04580eb01fa 0x70428388530d9a 0x14640d88215109a 0x18f2045c06b0436)))) (q (q (q (w 0x4c403582150382 0x21f43a0408b8116 0x4841b340cf8256 0x2741a781db070a) (w 0x213410a85bd033a 0x12c004409d8006 0x48625880e18332 0x33c4268215013a)) (q (w 0x1ac04588bd0362 0x8f40cc406b826a 0x33c03580fd063a 0x1ae04588bd109a) (w 0x482012c0251179 0x213415381f7042a 0x1ac012812d019e 0x213401580e08117))) (q (q (w 0x9410a812d019e 0x2040cc409d80d6 0x7ac0cc40e180e2 0x534057811900ba) (w 0xc10a809d070a 0x33c07082a70116 0x1ac012812d109a 0x22c070800300fa)) (q (w 0x94426812d019e 0x9e2012c06b054e 0x88c1b5405d8ef2 0x1dac29082e9001e) (w 0x1414001400f8192 0xf2c2b6406b810a 0xdac0e282230266 0x12c29082e9001e)))))) (q (q (q (q (q (w 0x94064876d0ed6 0x4241fd80a0801f 0x5b4007800300d6 0x943b6876b0096) (w 0x1ae21f854c801f 0x11fc24183f7093e 0x6d400d8007010a 0x5b401b800f0f0a)) (q (w 0x1db43b5804b00be 0x120c035400f804a 0x12c02f85210036 0x212045c76d0ed6) (w 0x12c006808b000e 0x2163c2876d0ed6 0xe6403783cb03d9 0x1db40b68037010a))) (q (q (w 0x3c01282130192 0x3e012876b036a 0x138c2c6847d00d5 0xf740d6406b83aa) (w 0x17cc12081a10ba2 0xf9c4948309096e 0x1ac0f981df00d2 0x340a3878103d2)) (q (w 0x146415181c10036 0xdc109800f03de 0x12c02f80c902da 0x943b680eb0ed6) (w 0xda41cb836a801b 0x9625b80b0801f 0x63a035c84701fd 0x14943d6406f814e)))) (q (q (q (w 0x13b40a1861a8117 0x276283857301ae 0x1e34293818500b1 0x284154405983c6) (w 0x51c3c0878d04a2 0x2bc1288140815f 0x78c3c680c90166 0x1464426878100b2)) (q (w 0x65402b40598a0e 0x5f414c8045094e 0x2e405a851101da 0x1160df82950122) (w 0x8940c88379033d 0x10c0d782f5036e 0x16dc49d8041080e 0xf4c11f85310482))) (q (q (w 0x84c2b881bf0ef2 0xcc022812d042e 0x1e340438111001a 0x141c09b854303c6) (w 0x197400d8519109a 0x3f402f80770cae 0x49c095864b01d6 0x2134283878100b2)) (q (w 0xb72019c09d0a32 0xc7410540438fd6 0x9e0138580808b 0x84c02bc1c10df5) (w 0x49c04d811680b3 0x9c094407781ee 0x14437d4027824e 0x14604681c1092e))))) (q (q (q (q (w 0x1cc02880230255 0x35401380f90b1a 0x2ec03b80450dde 0x169c026816d0d3e) (w 0x8e02c8623001a 0x1c540e5828104c1 0x1a7c05d864904d2 0xc24011805b02da)) (q (w 0x169c0df857902c6 0x1a7c02680590c46 0x13aa011c00d02da 0x9e41da81bb12aa) (w 0x70c25b87110602 0x1c5437d8373035a 0x1de42e882170426 0x4d40df82410c46))) (q (q (w 0x3402680230c0e 0x188c0e0800a8047 0x190409986070262 0x57402e400b8046) (w 0x49c36880eb037e 0x2c2c680c10c96 0x13437c86670e76 0xeec006816d0d3e)) (q (w 0x4c4311820d0dde 0x8c32081330c0e 0xdcc10b87148017 0x190409886230016) (w 0x2e006804d0046 0x8e37783bb0486 0x1c4410981c30df5 0x181c00582470602)))) (q (q (q (w 0x14c095402780b2 0x12c053858c808b 0x1dac455876d0056 0x85c38a83730dc2) (w 0xd9a013c02706da 0x1c42015c32701a2 0x2c025c1af08de 0x6bc23d871080a3)) (q (w 0x16424386d080b3 0x6ec37d40598016 0x188c1c087150312 0x181a02cc059004e) (w 0x2c0c480570072 0xe612084790e22 0x9c00585a70095 0x1b42025c0390da2))) (q (q (w 0x152028c03900a2 0xed41d8827f0312 0x19a4388858d036e 0x424120858f08ee) (w 0x5b4085805106da 0x12c00580390da2 0x144430848880a3 0x14602c803909a6)) (q (w 0x28402ac15f0fad 0x5b434f83f70e12 0x14ec02886b50096 0x15e02c801b047e) (w 0x41c1d1850104fd 0xed401586690b1a 0x80417a81b706da 0x14ec02b846f0e22))))))) (q (q (q (q (q (w 0x6fc11f858f0aca 0x5b434f800b0482 0x1ad402580390da2 0x3e4004402b80a2) (w 0x19044a280228013 0xe4013802b0012 0x70430340518c92 0xac01182f70df6)) (q (w 0x8e10a80390da2 0xbdc08980d70085 0x2134303858d00ce 0x14401186410066) (w 0x12c0df8565042a 0x9c31180390da2 0x182011c0590036 0x188c01187150016))) (q (q (w 0x640c5400b804e 0xed41214019802e 0x132c21c810e8047 0x15dc061402788a6) (w 0x1b3c0d7870a8057 0x1f7414580928067 0xbf4123403981a6 0x5421381728087)) (q (w 0x104418b830d0526 0x5a40b5872305ea 0x15e42b280db04ba 0xfb40618823037e) (w 0x12e3ca8088802b 0x882028c1dd04a9 0x6ac3524057848a 0xbd410340598d3a)))) (q (q (q (w 0x1bd438c870f0e2a 0x974071405b8dae 0x1c6438782f502d2 0x1b5a02ec6d70dea) (w 0x167a039c1b703c2 0x1c1203bc3f101da 0x22e416c408d8926 0x24e240801a8123)) (q (w 0x1ce0f080730e31 0x26e1ff84011005 0x1efa04ec4850035 0xbd43df40af8b6e) (w 0xdb41da84d88163 0x1c2a05ac201036e 0x2e61b980c70402 0x1efa057c241015d))) (q (q (w 0x39436640c1857a 0x1aa2067c6fb1252 0x69c01340e18cea 0x6940d38226804f) (w 0xc2442f40e380c6 0x1b5a072c8750b26 0xa0430b40ed86ee 0x108c12c83f281f3)) (q (w 0x1041f2833502aa 0x90a07fc6b70bee 0x162060c2fb0182 0x1da085c6a10f2a) (w 0xdf40214077827e 0x43e1da81d88087 0x44646c80b91115 0x73c0d48263013d))))) (w 0x25c13a842903ae 0x1acc357815f071e 0x208c3bd86b50d1e 0x978186)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769933346462318598),(1,995415378846400626),(2,16107331696),(3,11543978119),(4,98966583836811),(5,1917034),(6,1761313),(7,8043748798918967836787),(8,8855419053354955046941),(9,131957100290162),(10,38219726728870292548245607501775167567),(12,517972787932028935),(13,1425454),(14,113261307879439),(15,59485062437019639940397353020015870024),(16,1753275),(17,14831714336),(18,16442663000),(19,1121523315506864242),(20,986406528108871734),(21,343),(22,119309226369078),(24,4243233067197262110767),(25,8855473096551423475744),(26,1693419987928932440),(27,12214255649),(28,4868357730336064831845895062315120),(29,11437445244293988343833),(30,13097638680886774136866),(32,166029410222094),(33,66528037380128),(34,14161666190),(35,121506236358689),(36,1532079),(37,9150666042132076609590),(38,14362001441),(40,74962256217145971854229536),(41,14161666199),(42,11437499296285878313007),(43,19109680895793069922909884284691103750),(44,9150620988537374965814),(45,614090803668837668371406192727),(46,479174403896440060133177216280121915932759),(48,8120434713),(49,120410953375858),(50,4746653354684074017435684610555951),(52,134155586650226),(53,968390482211733654),(55,981901281160552563),(56,13892821131),(57,106394622792125093753053216),(58,927840483177521167),(59,4206335084793312657414),(61,4243233054552072863763),(62,16644800664),(63,837765748294303802),(65,6174736416),(66,66498852989499900423176247),(68,1080977172481114166),(69,8080642281020415205514),(70,206724829847640),(71,170427993604118),(72,827009236169475100496634708047),(73,1925166),(74,14698274955),(75,38884584291486334148847883814657450006),(76,129207382007947),(77,202317723639887),(78,1892398),(80,8338914727845095194738),(81,131956093378672),(85,111230326070596813047595098),(86,8043618171435331567648),(87,66528037625936),(88,1657391190909968463),(90,871580820129452313877412438048),(91,106394622706556704860012576),(92,7140255004016294413472509299261462),(96,13577348635934461632544),(97,420),(99,12618117938602933084182),(101,1040450275608043655),(102,9150548933144977547322),(103,70730204155712434913017926),(105,416),(106,517963990832963606),(108,8486430115494854254634),(109,1612415116274950179),(110,134156526633132),(112,1080977172749492282),(113,9187514497032605253746),(114,61481845719324408449308839558192717922),(116,118211594100825),(118,9150512885652033036366),(119,1396163716931960857),(120,56221765929547856796639258),(121,14942272559708702466054),(122,1805998431794724936),(124,460559638259936846350322712631),(127,4103791783955066222999728347301309105442250766),(133,9150666050928706502710),(134,1058466323049701515),(135,106394327558638330830045216),(136,3925396702430273733880257239360606188058443798),(137,48383813427217),(138,463914196019830801),(142,72543445311185086191190048),(143,69823841890960828628648050),(145,58830449360938),(146,57181517660198),(151,842271545871089778),(156,1035945572240769113),(157,1747451636638908488),(161,94018043199622),(162,98416089710726),(164,14905419600110310195234),(165,95117554827398),(168,9150666037730405482528),(169,194621209362531),(173,819754100241612915),(178,827014676889565655717609332750),(179,62265066808017147323080719),(180,12618036865563303231567),(182,183),(183,12322934004626561294350),(184,1532058),(186,247613398103517339262421909510),(187,4243215057748501389391),(188,34155954825249060334985233),(189,112443752765100558107033684),(192,1585314902959194137),(193,986390583378493498),(195,255045873156951779398740230154),(196,16712024245),(198,63779392733266),(201,1414190210337841178),(203,7584022607),(205,837755302262030369),(208,50583642456090),(210,16712114290),(212,3154460710),(213,66528037625944),(215,62128313196576),(217,1053945129088696492),(219,1585329197416046624),(220,8855364976076176875535),(223,428),(238,1117010367815032890),(240,1585333595462623264),(242,4665464295147507620797133235552270),(243,131952939311216),(244,837769598330101906),(245,16711516295),(248,13892796561),(250,108203325485551235583762470),(253,8892384588657092575347),(254,986406526230118514),(255,66526628208720),(257,463919145969901590),(258,55497297295264351977437296352259489815),(259,3948067152569081397327),(260,106394622747093496196890656),(263,1585329197415661585),(264,299615645461855750389538013198),(268,1080984316958097520),(271,11437373171306787553299),(275,75264635318065312367788238),(276,1414162721943142426),(278,8634112154473641828406),(280,66526292607008),(281,14698537099),(282,4746653355892999837050313785360439),(283,66526627758105),(284,12483715218),(285,136905305702514),(287,432),(288,413),(289,6174670880),(291,5906235424),(292,14698373290),(293,9150566931046450462752),(295,981902378591944818),(296,63225878470678),(297,1474731),(298,8855364999164310536224),(299,8523418199580178825330),(301,517973337956999210),(303,134704335839346),(304,945853786403782744),(306,247614002861602096447494873094),(307,193520221159456),(308,3691397142),(310,226506979254304),(311,8043748803866770071667),(313,569518312461471699435135221875),(318,16644415640),(321,1035911486843437089),(322,871582331249684748320582844448),(323,517964540790104090),(324,1396198901304148006),(326,1666451723256750181),(328,13651694059682874056754),(335,1058467423098429554),(338,136354207039602),(340,9150566963490030026866),(345,8634067138824709456076),(367,8855473083357954695207),(377,128657558978707),(387,8043753311868605218931),(391,12765664862997775466522),(396,129754922918058),(397,108202661326189092844003375),(398,14698127495),(400,124259244089458),(401,1121520566459342962),(412,131955220938833),(427,1585329197147226129),(428,4464621029225755050009),(455,7261682063565781206096727329161263),(456,1121528264047395029),(464,1504253408134668358),(488,12322888959833657434129),(489,1585333594590093344),(490,102814673166450),(491,12765628834750780792858),(492,34760565381070958293868591),(499,136904365719666),(503,1099002568590942322),(504,194621209395299),(507,15705358563),(515,1360145915297783822),(518,1117010367413059673),(524,827014676003959742973000204302),(533,70730241089747271422132338),(534,1396179110363324438),(536,16712040562),(538,8338874179505261527154),(539,986406527370879090),(543,56628540203022),(545,34156102417216048789192733),(551,31133049948876931300974606),(553,16711909490),(567,2040049),(591,124255217016946),(597,106394622792125097779626016),(598,136355213844595),(600,981902925864427635),(607,916177787583101432530488442964),(609,91282533493061179851268110),(612,136904365981810),(615,7505070978810781986970028349177906),(624,14765432946),(625,481917599077490714),(626,986362543550120025),(631,3800385095994014294027),(633,1504245711217238030),(640,1396198905330753591),(642,986406525491798130),(645,3547451),(647,1794235),(652,14429593735),(653,118209245290641),(654,3187043),(656,13892788359),(659,118207634554904),(660,4243233054552609906714),(663,14698127510),(664,3547439),(667,8633913996085943459883),(669,3547447),(676,14429839495),(678,1035908187906162790),(683,1080944184179867760),(685,15906685155),(686,3383631),(690,3514703),(691,118761685434503),(692,3187027),(695,16376529130),(696,1116972981198831736),(698,136353804386393),(699,3449175),(700,3514711),(702,3383643),(703,3416411),(705,972895727415115923),(706,3514715),(707,12765664863547799822362),(710,1053922586415644778),(734,98967590404112),(735,14698127502),(738,3449203),(743,15235186860),(749,3416427),(752,103367400792108542871592982),(761,136351522848888),(776,684627416971264024),(789,11543978038),(796,1540278906014588953),(805,13892763793),(807,134155050057884),(811,927821796849270862),(813,8855473096552094556231),(815,1753174),(818,846820506821127387566534443087),(820,127008090284167),(822,108202698242195238399959087),(824,1080983771161509969),(832,1080977172481056822),(833,819741454247182390),(834,136904633884774),(835,1116992773280178230),(842,12322906976431257542670),(853,886401642377635721902182555727),(860,16644472984),(870,113261778665550),(883,8634112156672665083962),(891,126455918198886),(893,128654941454442),(897,11142315362309506523183),(913,12322934004626561294410),(921,100067639132214),(922,1117010915222438008),(925,10268844167),(942,14429569159),(948,12550766745),(950,14429667481),(956,3514721),(957,3449143),(958,14429659151),(960,837749804301860922),(961,837755852756664378),(962,1802413),(966,819735405792378934),(969,120960977551507),(971,1228939),(979,102814740168794),(984,14698602643),(990,13208413754460270542886),(999,8486484158686758821927),(1001,102266662387770),(1003,1396179110363324454),(1014,1532043),(1015,13208332681418425950255),(1016,13892763783),(1018,1657391190909968401),(1019,1666466560019808306),(1030,131953476337776),(1032,14698496157),(1037,986403781007851663),(1041,3449191),(1080,1855549574514278488),(1092,16711909557),(1093,8486430115490425069607),(1101,886401642303803698614343491631),(1107,8043483057952845250653),(1108,5756041755717075517473),(1118,85772108693537),(1120,8486470663288824971398),(1126,1261583),(1128,1630361895557636173),(1133,11745280135),(1134,1666452816124461106),(1136,11745304711),(1139,14698094739),(1142,8634112112688173015079),(1146,134156526633141),(1149,837755302798901281),(1154,1532061),(1156,10537345171),(1167,1802421),(1172,119858848432218),(1176,1116994972370542650),(1191,9150553451042148909206),(1193,981886983817895994),(1195,963872585039945786),(1196,14698029195)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568397 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x27e12085b70181 0x1b3c36b80ed0069 0x178435440358da6 0xac060c6b30d5a) (w 0x57c07786168057 0x1adc0d586ba81db 0x428940ef8d66 0x3ac0f8400180da)) (q (w 0x45e243801a80db 0x23c0af84830d65 0x2cc08b823f0a76 0x64c01e408f8c96) (w 0x48c22583fd02a6 0x5c0008157007e 0x74c38184070352 0x5fc271813d039a))) (q (q (w 0xb4408b808f0a52 0x176c11f850b0a62 0x2c036808701a6 0x14c40d400188fe) (w 0x1ada00bc1270252 0x255c1ab803d88f2 0x60c29087f101ae 0x3ac294803f8bee)) (q (w 0x40df8779002e 0x11fc243801b0016 0x1c3c272826080db 0x1c0c02f80450a9a) (w 0x6fc3bc803f080e 0x121c00d823f0a62 0x120c08182390466 0x8e424183f707ce)))) (q (q (q (w 0x403680170206 0x49a00bc47f0016 0xfe29480eb0a02 0xf2022c583024d) (w 0xf635986bb03ea 0x4ac13280b3012d 0x9b402f8019076e 0x11bc35b8041041e)) (q (w 0x1fbc207827b007a 0x5b4373838f0d66 0x6fc3bc824105a2 0x1abc06188230a62) (w 0x6c01f85f70d5a 0x2c241823f0a76 0x5c000847f090e 0x127c02984348003))) (q (q (w 0x130a00bc1290256 0x121c00d801700be 0x8fc298816d07ee 0x8e2000c00108fe) (w 0xf61f384c90152 0x6a2000c4830001 0x7c4087405382fe 0x1b60b681030f26)) (q (w 0xbac32f82ed0301 0x20401780d70c2a 0x1b43c685210fe2 0x42a017c23302da) (w 0x48c1168029007a 0x6fc3bc802f051e 0x6c29b800b07ee 0x120c0b6847f090e))))) (q (q (q (q (w 0x8a2017c00108f2 0x142c0e880310736 0x3cc03d4031847e 0xa740188149030e) (w 0x8b412d844d08be 0x34c2ed864d0d32 0xc634e816102b2 0x1a1c3fa864b0be9)) (q (w 0x1a8401e80590d4a 0x14c018816d0d3a 0xfdc243801b0a6e 0x9042db847f0016) (w 0x5b435086970d1e 0x401784790906 0x1e1444487d28003 0x2bc0db86bb076a))) (q (q (w 0x1aa435986b701c2 0xce2017c1bf0ef2 0xc60a882430a36 0x16639a88db0ae1) (w 0x28c2ab88e10c49 0x153406b856680db 0x1ee0d7836d0f62 0x1ec10482170271)) (q (w 0xbd40db83b50132 0x222c16f815f035e 0xbc3eb84810036 0x6fc11f87790a76) (w 0x1e02017c00102da 0x8a02ac54d00aa 0x8e4ac80990672 0x1d72017c475005d)))) (q (q (q (w 0x29c460407b8962 0x1ec02a80d1024e 0x95203dc23f0a76 0x14ec21680819262) (w 0x22240044087847e 0x1adc0db83b512a6 0x32404382510d52 0x6c03d87970166)) (q (w 0xbc0df87790902 0x3c433840098002 0x1c02a407b8496 0x1ec07b891f0d72) (w 0x8fc29d816d01d6 0x6fc3bc8073076a 0x30408887d6800f 0x12b400381270166))) (q (q (w 0x6fc3bc857902da 0x1f5a003c23f0a76 0x14ec0b686ad0f9e 0x7ac02a407b847e) (w 0x3c41da80f70f0a 0x16140b680eb0b0e 0x1ec11f853b037e 0x2cc12880c080ab)) (q (w 0x1c02a812700f7 0x6fc2bc84810036 0x1ec3cb40078cbe 0x197c0df8579000e) (w 0x11d4000802f0012 0x49c46d8182800f 0x1e23e80068013 0x3240af80090035)))))) (q (q (q (q (q (w 0x1adc35d808103ea 0x3a4308402f8d66 0x195c1848359035e 0x152411a854d0aae) (w 0xfc00d809500b2 0x208c11f853b005e 0x4003800b0186 0x2cc0da812a805f)) (q (w 0xbc028848904a2 0xbe000800705e6 0x384040877d0d29 0x7a02ac6ad0d52) (w 0x10941dc83b70086 0x1b2436986d707da 0x30c41186cf0d96 0x15c41ac8526803f))) (q (q (w 0x11202cc2730a9a 0x6bc1b6805901a2 0x142ab40458a92 0x942022c549008a) (w 0x1ee3cb80598166 0x6c018801f008a 0x15941a88055007e 0x2c11f853b037e)) (q (w 0x133c00a8032803f 0xa3402d81d506e6 0x7c32f803900a2 0x1714005816d005e) (w 0x5600380010186 0x152418480591181 0xfc1f6801b094a 0x14ec35486cf03aa)))) (q (q (q (w 0x7e06185c5047e 0xbe269817b044d 0x12dc0c68091097d 0x3d42b485c9005e) (w 0x234407282770276 0x3840db836d0676 0x1abc35b86e704aa 0x17140df87790aca)) (q (w 0xd4406985db0186 0xfb43fb8226805f 0x25411a854d0612 0x33a018c5490f62) (w 0x6ec183804584b2 0xdb401883910312 0x30c2e281af05ea 0x1403d85568063))) (q (q (w 0xfc00d85490062 0x14ec00f802f03aa 0x1c0058015047e 0x6ec06e40058002) (w 0x6c25084b7002b 0x1b3c0ea803f07da 0x171411f853b0d52 0x6402b401f8186)) (q (w 0xdc410283a10536 0x974391816f036e 0x1acc35b825501c2 0x6fc3bc85650d5e) (w 0x66061882301b6 0x26c0db820504a1 0x1de42b281af05ea 0xbe12085b7037e))))) (q (q (q (q (w 0xe431c809500d9 0xfc00d802f0cb6 0x197c00f80db0032 0x15e4005816d000a) (w 0x208c11f853b037e 0x1600380010186 0xdb43b680cb0305 0x954040805100aa)) (q (w 0xbe01f809c8033 0x1400c823f0a76 0x1c00581bf0aca 0x3fc00d40198002) (w 0x4a403f895900be 0xc63d881830f02 0x2b434a87831199 0x159433480310d5a))) (q (q (w 0x16dc11f8531037e 0x472018c6a90482 0x3841b68031042e 0x2a018c00b04aa) (w 0xc411f853b005e 0x1400380010032 0x6623d801a800b 0xed40e382130109)) (q (w 0xbe12382431262 0x1fbc01782d70985 0x14c40b6847b0036 0x1aa40618823047e) (w 0x1ab2017c6e70d66 0x5dc00d80b30012 0x197c0ee83d9018e 0x1aa435986bb005e)))) (q (q (q (w 0x260df85790016 0x2c004803f0031 0x11dc237823f0a76 0x1600280070002) (w 0x6ac1bc809f0275 0x104c1f8851d0086 0x1094240801b02be 0x1b3c36586d30dae)) (q (w 0x208c22080050002 0x14143ae40078186 0x8c05a82190aae 0x1f2004c1bf0ef2) (w 0x2c437b402383ce 0xc27087850046 0x9042db80010012 0xcdc27781748013))) (q (q (w 0x38417780bd017e 0x36c019808d02d2 0xdcc11880730172 0x208c12085d10af2) (w 0x6fc3bc83d30186 0xbc004865e805f 0x1400084810036 0x1e142f94009800e)) (q (w 0x1c640db83b509c2 0x1de400280070012 0x84c3664007837e 0xbe10986f68013) (w 0xc601e855b0861 0x11d423e8005000e 0xacc1da84aa800f 0xfdc12b811f0192))))))) (q (q (q (q (q (q (w 0x1b32019c0a100c6 0x1cc1da87850026 0x155a01ec1bf0ef2 0xce417a873b12b2) (w 0x10c20682468087 0x1de403983b50f0a 0x197c01e86b9037e 0x5b40df87790066)) (q (w 0x411d82f30026 0x1b32019c005000e 0x1141b4403d8f0a 0x6bc1b686b90192) (w 0x1e14011803d05ea 0x93a011c0130006 0x197c03983b50f0a 0x4c0df87790046))) (q (q (w 0x1c11d80010066 0x13843664033800a 0x197c36b81e1076a 0x5b405081bf0ef2) (w 0x11bc23b81c307ee 0x10e0af8052807b 0x11ec3e986f70036 0x10d2022c1c30426)) (q (w 0x1142ba86650612 0xbcc0df8579007a 0x2c0b680a10cbe 0xf623b83f708de) (w 0x5b4354888b00a5 0x11423782a880a3 0xed4152405588ee 0x11402a85750106)))) (q (q (q (w 0x11dc237800b007a 0x1400080070066 0x1e1448f8732800b 0x43408243076a) (w 0x1e23a816d000a 0x1a0435080af0d49 0xf60c487328067 0xed43c2869d0066)) (q (w 0xce0b686810486 0x1a1c33487970f19 0xf40b680890096 0xb417987850066) (w 0x5b43408243076a 0xc3c06b865e805b 0x4a409580eb0d06 0xa5c20c862f00be))) (q (q (w 0x161401686970886 0x1a4c34781bf0aca 0x5b434086a10016 0x17d41c08112805b) (w 0x1a9431581c70c2a 0x1a4c016846f0386 0x5b40008005000e 0x197c0148022805b)) (q (w 0x1a0411d86a50462 0x2dc03e402382da 0x6fc3bc862b038e 0xb4011846f0386) (w 0x60008005000e 0x18fc033815f0081 0xba002c6350bda 0x23b43eb40078376))))) (q (q (q (q (w 0x8e11f853b007e 0x1acc35d8425071d 0x208c0b680230d6e 0xbe410340238186) (w 0x1bec40685bd1252 0x260dd80070012 0x2372016c0cd01dd 0x226c354403383aa)) (q (w 0xf635b86b30d76 0x98c03b817d01b1 0x208c21287bd024a 0x14ec0af821f0186) (w 0x6e421f404b847e 0x1b5c0bc860c80ab 0x1da025c0550096 0x13bc18d8203017e))) (q (q (w 0xec212862480ab 0x1534355857080af 0x238403686570b1a 0x208c011801b012a) (w 0x16647380df0186 0x17da039c1bd0035 0x1f5c03bc6a9022a 0x7c368407b82be)) (q (w 0x11405d8616803f 0x1fe35486b50406 0x233201dc03b0c45 0x14c01d408181d6) (w 0x8fc29d815f01da 0x33407c86ba8077 0x68c24440538cbe 0x21e0d181c8810b)))) (q (q (q (w 0x6ca044c1bb0035 0x68c0fd408d8346 0x126024801a811f 0x6a036c06d0035) (w 0x25400d4015802a 0x1e003801a8123 0x132004c0090035 0x52c043401b801a)) (q (w 0x136290890900e2 0x181402681330c7d 0x1c14140718506 0x2561e3807c800f) (w 0x226c2ab4099917a 0x84c39d86cd0ae2 0x26e0e0895911ce 0x26c2ba80550069))) (q (q (w 0x208c01e87d7043e 0x8fc06185d10a76 0x400d800d0482 0x1f5c025405582be) (w 0x5b411f80770a76 0xc7431a404b82be 0x1de2fd86570266 0x59c2ab82110ae1)) (q (w 0x4ac02f844e8137 0x1dc12e809b018a 0x1de473815f0036 0x113c0f281330c69) (w 0x41c408812900be 0x6c0b68077055e 0x402a83390132 0x156049847f0882)))))) (q (q (q (q (q (w 0x2564473873b0a99 0x4c404a863e80ef 0x39c08d40958c42 0x18fc07e852f078e) (w 0x25403b86050266 0x203202ac00100aa 0x84c20685f30356 0x26e0e08001001a)) (q (w 0x17401a80570cd9 0x14ec2bb88230aca 0x30c0df858f0ba2 0xd62ba8241047e) (w 0x3401a809b0095 0x65a01ac0010036 0x1c3c38586cf06e6 0x6c0498055006a))) (q (q (w 0x11d423f84410002 0x1f5c10a87d2806b 0x57c11f853b0062 0x7040498685006a) (w 0x854366404b806a 0x8fc29d807a80ab 0x15c10b828280af 0x11fc02580930062)) (q (w 0x60a018c0350002 0x4a40958617018a 0x5bc12e805f0c72 0xca01ac6b70d52) (w 0x254016804707da 0x30c2e2800d00b2 0xd4359402d8036 0x21c4212802e8067)))) (q (q (q (w 0x37c03685f3081a 0xb400980730132 0x3404480190482 0x24401881170016) (w 0xa4437b402d8002 0x8ec044801503aa 0x30c2e280190312 0x642bb85650066)) (q (w 0x6c01680c3037e 0xc400081170016 0xe4355801e802b 0x7e061882302da) (w 0x7c009800900f9 0xce40ff83b5000e 0x6c006805b00e6 0x6400a81170016))) (q (q (w 0xaa003c0310002 0x17c09580b304a2 0x15401c82f502ca 0x22400c80070476) (w 0x540df8565001a 0x5b400081170036 0x5b400b40078062 0x8a00ac0790013)) (q (w 0x561fb801508f2 0x2c02180770129 0x5e0008031000e 0xf40ee807f0d65) (w 0x540618823002e 0x1c000801b001a 0x13445440158062 0x8cc04c88e70a42))))) (q (q (q (q (w 0x5e00a80070002 0x5c022803b0129 0x2c00380010036 0x5fc06c40178062) (w 0x159404c80450066 0x5c06181bf0aee 0x1c000801b02da 0x5600a80310016)) (q (w 0x15941e880430bed 0xfdc0044017837e 0x114029400980f2 0x8fc29d803f0046) (w 0x10c026819a8033 0x7e038801b0076 0x7c022803b0505 0x2c00380190012))) (q (q (w 0x4006801b0062 0x4c02186f68013 0x640618823007a 0x6c0038009001a) (w 0x704018800b0002 0x19c2794019838e 0x5c3768605052e 0x159400480510032)) (q (w 0x400d8015037e 0x26018800b000e 0x2cc095805f0081 0x1acc35b815f012e) (w 0x5b4237823b007e 0x2411f853b0a62 0x6c018800b000e 0x2623e80078002)))) (q (q (q (w 0x1e0200ac09d000d 0x13c3c040178e76 0x6640885bf063a 0x640cd8959002d) (w 0x1fc4354401791ce 0xc3c4a982970f06 0x2cc09380eb050e 0x6e00d86ad01aa)) (q (w 0xfc0ee8053002e 0x8fc069853b0afe 0x54004800b001a 0x5c47d401f8002) (w 0x9403440178032 0x342f9840d0b9e 0x7404340198382 0x14c400b8019080e))) (q (q (w 0x2c17981e9047e 0x5b42418001002a 0x2400384770026 0x1d434a4019803e) (w 0x8e35486ad01c2 0x34127801d080d 0x6fc29885650046 0x11dc0098019047e)) (q (w 0x54004800b0906 0x4e003801f0002 0x5a00cc483000d 0x2c11d803f05e6) (w 0x8fc29d800708ee 0x400a80090026 0x85c4ab40178032 0x3411d803f0036)))))))) (q (q (q (q (q (w 0x14ec00384770016 0x4c069857f047e 0x5c00080150012 0x1c01b8000800f) (w 0x38c001400182da 0x4bc000400788a6 0x2e08480008013 0x2009c1050001)) (q (w 0x3ec00040158456 0x660808000802f 0x200dc7690001 0x924000401d8f4e) (w 0x8e3f68000803f 0x2012c1710001 0x8bc000402b821a 0xbe4828000805b))) (q (q (w 0x2018c50f0001 0x23400040338632 0x860108000806b 0x201bc08f0001) (w 0x124000403987aa 0x604580008077 0x1ba006c00d0041 0xf5a01ec3670722)) (q (w 0x7e447a403f8776 0xca020c14f006a 0x29400a815b092a 0x9c40074015806e) (w 0xce06b826e801f 0x35c00c800b001d 0x1a5c01f869e801f 0xb201bc6930c5e)))) (q (q (q (w 0x6400981450286 0xdb4008403f804a 0xa1400280d7007a 0x14c428c81bf0ef2) (w 0x5c01d816d047e 0xfc007800b08ea 0xeec1214011804a 0x4412085b70156)) (q (w 0x11d419c8285000a 0x14c40df8779002e 0x3c005803b047e 0xfc28c816d004a) (w 0x5b400a8084800b 0x9401d800f000a 0x11fc002c021007e 0xc241b68362801f))) (q (q (w 0x1940d0808304b2 0x4c075801d114e 0x120c0058019002e 0x94005800f0066) (w 0x84002816d0076 0x3e0138005801a 0x2008c47d000d 0x7f401580d70286)) (q (w 0x600580630072 0x2c00f84370855 0x9a4059806a8017 0xd423681cb04be) (w 0x70c19084e909ce 0xa009c0050076 0x3e0028453001e 0x5631080610e1d))))) (q (q (q (q (w 0x5e01d827d0069 0x14000829f0549 0x1423f80108003 0x4601080010042) (w 0x3e0108483001d 0xc8c0d283ef0c9d 0xfdc00cc005005e 0x3e0108011001e)) (q (w 0x7601d80410d71 0x14005401f88ee 0x2c00180128017 0x3c00f83f7003a) (w 0xa22005c0050022 0x72c12f894f02be 0x5c2b78321002a 0xfdc01d80c30ef6))) (q (q (w 0x11e4008800f003e 0x2e01080050016 0x15f420c8081006d 0x1a04133858f0aba) (w 0xeec23b847d0906 0xbc31780290d2e 0x1a007c16d000a 0x6000800508fe)) (q (w 0xfdc00c82370d49 0x1a5c1dd800f0002 0xbc31786150052 0x84005816d000a) (w 0x1e1400d4001801a 0x1401880030002 0x2401640038042 0x10429082530046)))) (q (w 0xec001847f08f2 0x1000a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h55 h59 h61 h79 h80 h94 h95 h96 h97 h111 h112 h123 h125 h126 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s2568397 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1363 u28 28) u59 59),(R u34 (R u18 Z2560 18) 34),Z3910⟩,⟨(R u79 Z344 79),(R u98 Z1827 98),(R u127 (R u119 Z2847 119) 127),Z4026⟩,⟨(R u79 Z656 79),(R u48 Z2031 48),Z3325,Z4147⟩,⟨Z1039,(R u48 Z2242 48),Z3737,Z1039⟩⟩,⟨⟨(R u65 Z115 65),Z1464,(R Z2644 u123 123),Z3934⟩,⟨(R u65 Z446 65),Z1875,(R (R Z2934 u59 59) u61 61),Z4046⟩,⟨(R u79 Z761 79),Z2093,Z3498,(R u79 Z761 79)⟩,⟨(R u82 Z1121 82),(R Z2300 u61 61),Z3784,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u34 (R u1 Z1663 1) 34),Z2700,Z3956⟩,⟨(R u79 Z539 79),(R u98 Z1932 98),(R Z2991 u62 62),Z4091⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2145 98),Z3596,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R Z2354 u62 62),Z3832,(R u96 (R u88 Z1222 88) 96)⟩⟩,⟨⟨Z303,Z1765,Z2763,Z4004⟩,⟨Z572,(R u119 Z1987 119),(R (R Z3118 u123 123) u128 128),Z4119⟩,⟨Z936,Z2211,Z3683,Z936⟩,⟨Z1273,(R u48 Z2456 48),Z3882,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u92 Z1370 92),(R u98 (R u82 Z2586 82) 98),Z3914⟩,⟨(R Z378 u24 24),(R u98 Z1837 98),(R u119 Z2855 119),Z4030⟩,⟨(R u79 Z660 79),Z2064,Z3335,Z4153⟩,⟨Z1063,Z2257,Z3745,Z1063⟩⟩,⟨⟨(R u65 Z126 65),(R Z1473 u61 61),Z2654,Z3938⟩,⟨(R u65 Z452 65),Z1892,Z2948,Z4053⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2106,Z3538,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1153 u24 24) u55 55),Z2311,Z3799,(R (R Z1153 u24 24) u55 55)⟩⟩,⟨⟨(R u65 Z225 65),(R u34 Z1723 34),(R (R Z2722 u55 55) u61 61),Z3981⟩,⟨(R u79 Z545 79),(R u98 Z1942 98),(R u126 Z2997 126),Z4104⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2154 98),Z3633,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R u126 Z2374 126),Z3847,(R u88 (R Z1231 u84 84) 88)⟩⟩,⟨⟨Z316,Z1777,(R u126 Z2787 126),Z4008⟩,⟨(R Z613 u80 80),(R u119 Z2003 119),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4125⟩,⟨Z961,(R (R Z2221 u111 111) u123 123),Z3697,Z961⟩,⟨Z1282,(R u48 Z2460 48),Z3886,Z1282⟩⟩⟩,⟨⟨⟨Z88,(R u96 (R u92 Z1427 92) 96),(R (R Z2615 u55 55) u59 59),Z3921⟩,⟨(R u1 Z414 1),Z1854,(R (R Z2883 u24 24) u55 55),Z4036⟩,⟨Z671,Z2070,Z3380,Z4158⟩,⟨(R u18 Z1081 18),Z2269,Z3760,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2665,Z3945⟩,⟨(R Z510 u66 66),(R Z1900 u97 97),(R (R Z2961 u123 123) u125 125),Z4058⟩,⟨(R u48 Z790 48),(R Z2115 u97 97),Z3543,(R u48 Z790 48)⟩,⟨(R u88 Z1161 88),(R (R Z2326 u111 111) u125 125),Z3813,(R u88 Z1161 88)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1737 98),(R u119 Z2730 119),Z3985⟩,⟨(R u79 Z551 79),Z1958,Z3015,Z4109⟩,⟨(R u82 Z914 82),Z2170,Z3641,(R u82 Z914 82)⟩,⟨Z1242,(R u63 (R u48 Z2388 48) 63),Z3858,Z1242⟩⟩,⟨⟨Z330,Z1792,(R u126 Z2799 126),Z4012⟩,⟨Z628,(R u48 Z2016 48),(R u63 Z3246 63),Z4129⟩,⟨(R u18 Z974 18),(R u48 Z2228 48),Z3710,(R u18 Z974 18)⟩,⟨Z1288,Z2512,Z3899,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u92 (R Z1444 u84 84) 92),(R u119 Z2621 119),Z3928⟩,⟨(R u1 Z426 1),Z1867,Z2912,Z4042⟩,⟨(R Z719 u80 80),Z2083,Z3488,Z4163⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2281,Z3764,(R u88 (R u82 Z1103 82) 88)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1508,Z2681,Z3951⟩,⟨Z520,(R u34 Z1906 34),Z2968,Z4062⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2125 34),Z3578,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u119 Z1174 119),(R u48 Z2331 48),Z3828,(R u119 Z1174 119)⟩⟩,⟨⟨Z275,Z1746,(R Z2751 u125 125),Z3995⟩,⟨(R u79 Z557 79),(R Z1979 u55 55),(R (R Z3094 u28 28) u59 59),Z4114⟩,⟨Z924,(R Z2195 u59 59),Z3661,Z924⟩,⟨Z1254,(R u63 Z2399 63),Z3868,Z1254⟩⟩,⟨⟨(R u79 Z335 79),(R u34 Z1801 34),(R u127 (R u119 Z2840 119) 127),Z4020⟩,⟨(R u79 Z646 79),Z2021,(R u63 (R u48 Z3272 48) 63),Z4143⟩,⟨Z1027,(R u48 Z2235 48),Z3722,Z1027⟩,⟨(R u82 Z1323 82),(R Z2538 u97 97),Z3904,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1364 u28 28) u59 59),(R u34 (R u18 Z2561 18) 34),Z3911⟩,⟨(R u79 Z346 79),(R u98 Z1828 98),(R u127 (R u119 Z2849 119) 127),Z4027⟩,⟨(R u79 Z657 79),Z2041,Z3327,Z4148⟩,⟨Z1043,Z2247,Z3738,Z1043⟩⟩,⟨⟨(R u65 Z116 65),(R Z1469 u61 61),Z2647,Z3935⟩,⟨(R u65 Z447 65),Z1877,(R (R Z2935 u59 59) u61 61),Z4047⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2096,Z3500,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1129,(R Z2302 u61 61),Z3787,Z1129⟩⟩,⟨⟨(R u1 Z213 1),(R u34 (R u1 Z1666 1) 34),Z2706,Z3957⟩,⟨Z542,(R u98 Z1936 98),(R u126 Z2992 126),Z4095⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2148 98),Z3613,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R u126 Z2361 126),Z3835,(R u96 (R u88 Z1223 88) 96)⟩⟩,⟨⟨Z306,Z1766,(R Z2778 u62 62),Z4005⟩,⟨(R Z588 u28 28),(R u119 Z1990 119),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4120⟩,⟨Z937,(R (R Z2217 u111 111) u123 123),Z3684,Z937⟩,⟨Z1274,(R u48 Z2457 48),Z3883,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3915⟩,⟨(R u88 Z382 88),(R u98 Z1839 98),Z2859,Z4031⟩,⟨Z663,Z2065,Z3339,Z4154⟩,⟨Z1064,Z2258,Z3749,Z1064⟩⟩,⟨⟨(R u65 Z127 65),Z1490,Z2655,Z3942⟩,⟨Z466,Z1893,Z2958,Z4054⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2109,Z3539,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1154 u24 24) u55 55),Z2320,Z3801,(R (R Z1154 u24 24) u55 55)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2724 u55 55) u61 61),Z3982⟩,⟨Z547,(R u98 Z1943 98),(R u126 Z2998 126),Z4106⟩,⟨(R u82 Z902 82),(R u98 Z2157 98),Z3635,(R u82 Z902 82)⟩,⟨Z1235,(R u126 Z2375 126),Z3848,Z1235⟩⟩,⟨⟨Z319,Z1780,(R u126 Z2788 126),Z4009⟩,⟨Z618,(R Z2006 u111 111),(R u126 (R (R Z3228 u94 94) u125 125) 126),Z4126⟩,⟨Z963,(R (R Z2222 u111 111) u123 123),Z3703,Z963⟩,⟨Z1283,Z2488,Z3895,Z1283⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u96 (R u92 Z1432 92) 96),(R (R Z2616 u55 55) u59 59),Z3922⟩,⟨(R u1 Z417 1),Z1855,(R (R Z2884 u24 24) u55 55),Z4038⟩,⟨Z704,Z2076,Z3384,Z4159⟩,⟨(R u18 Z1083 18),(R Z2270 u112 112),Z3761,(R u18 Z1083 18)⟩⟩,⟨⟨Z158,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2670,Z3947⟩,⟨Z512,(R Z1901 u97 97),(R Z2963 u125 125),Z4059⟩,⟨(R u48 Z792 48),(R Z2116 u97 97),Z3574,(R u48 Z792 48)⟩,⟨(R u119 (R u88 Z1162 88) 119),(R (R Z2328 u111 111) u125 125),Z3816,(R u119 (R u88 Z1162 88) 119)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1739 98),Z2733,Z3986⟩,⟨Z554,Z1959,Z3071,Z4110⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),Z2179,Z3644,(R (R u82 (R Z916 u66 66) 82) u84 84)⟩,⟨Z1247,(R u63 (R u48 Z2390 48) 63),Z3860,Z1247⟩⟩,⟨⟨(R u79 Z331 79),(R Z1795 u97 97),Z2802,Z4014⟩,⟨Z637,Z2018,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4130⟩,⟨Z1023,(R u48 Z2229 48),Z3716,Z1023⟩,⟨(R u18 Z1297 18),Z2513,Z3900,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1447,Z2623,Z3929⟩,⟨(R u65 Z434 65),Z1868,Z2920,Z4043⟩,⟨(R (R Z720 u80 80) u94 94),Z2086,Z3489,Z4165⟩,⟨(R u82 Z1109 82),Z2294,Z3765,(R u82 Z1109 82)⟩⟩,⟨⟨Z194,(R u63 Z1566 63),Z2690,Z3953⟩,⟨Z522,(R u34 Z1910 34),Z2969,Z4063⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2128 34),Z3579,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R u48 Z2333 48),Z3829,(R u96 (R u88 Z1210 88) 96)⟩⟩,⟨⟨Z287,Z1751,Z2753,Z3996⟩,⟨Z558,(R Z1982 u55 55),(R (R Z3096 u28 28) u59 59),Z4116⟩,⟨Z926,(R Z2196 u59 59),Z3670,Z926⟩,⟨Z1262,(R u48 Z2446 48),Z3875,Z1262⟩⟩,⟨⟨(R u79 Z340 79),(R u34 Z1802 34),(R u127 (R u119 Z2841 119) 127),Z4022⟩,⟨(R u79 Z647 79),(R u48 Z2025 48),Z3317,Z4144⟩,⟨Z1032,(R u48 Z2236 48),Z3726,Z1032⟩,⟨(R u92 (R u82 Z1328 82) 92),(R Z2539 u97 97),Z3906,(R u92 (R u82 Z1328 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1366 u28 28) u59 59),(R u98 (R u82 Z2577 82) 98),Z3912⟩,⟨Z349,(R u98 Z1829 98),(R u127 (R u119 Z2850 119) 127),Z4028⟩,⟨(R u79 Z658 79),Z2044,Z3328,Z4149⟩,⟨Z1051,Z2252,Z3739,Z1051⟩⟩,⟨⟨(R u65 Z118 65),(R Z1470 u61 61),Z2652,Z3936⟩,⟨(R u65 Z449 65),Z1880,(R (R Z2938 u59 59) u61 61),Z4048⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2102,Z3506,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R (R Z1151 u24 24) u55 55),Z2307,Z3789,(R (R Z1151 u24 24) u55 55)⟩⟩,⟨⟨Z218,(R u34 (R u1 Z1668 1) 34),Z2710,Z3958⟩,⟨(R u79 Z543 79),(R u98 Z1937 98),Z2994,Z4097⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2151 98),Z3620,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u88 Z1224 88),(R u126 Z2363 126),Z3837,(R u88 Z1224 88)⟩⟩,⟨⟨Z307,Z1768,(R Z2779 u62 62),Z4006⟩,⟨(R Z590 u28 28),(R u119 Z1994 119),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4121⟩,⟨Z941,(R Z2218 u111 111),Z3686,Z941⟩,⟨Z1277,(R u48 Z2458 48),Z3884,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 (R u92 Z1421 92) 96),Z2594,Z3916⟩,⟨(R Z401 u80 80),(R u98 Z1841 98),Z2871,Z4032⟩,⟨Z664,Z2067,Z3341,Z4155⟩,⟨Z1072,Z2259,Z3756,Z1072⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1494 u94 94) u95 95),Z2656,Z3943⟩,⟨Z486,Z1894,(R (R Z2959 u123 123) u125 125),Z4055⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z2112 u97 97),Z3540,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R Z1155 u55 55),(R (R Z2323 u111 111) u125 125),Z3803,(R Z1155 u55 55)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1735 98),(R (R Z2726 u55 55) u61 61),Z3983⟩,⟨Z548,(R u98 Z1948 98),(R u126 Z3003 126),Z4107⟩,⟨(R u82 Z903 82),(R u98 Z2160 98),Z3637,(R u82 Z903 82)⟩,⟨Z1236,(R Z2377 u112 112),Z3849,Z1236⟩⟩,⟨⟨(R Z322 u15 15),Z1789,(R u126 Z2793 126),Z4010⟩,⟨Z624,Z2011,(R u63 Z3235 63),Z4127⟩,⟨(R Z964 u84 84),Z2223,Z3704,(R Z964 u84 84)⟩,⟨Z1285,Z2499,Z3896,Z1285⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 (R u92 Z1433 92) 96),(R (R Z2619 u55 55) u59 59),Z3923⟩,⟨(R u1 Z421 1),Z1860,(R u119 (R u88 Z2889 88) 119),Z4039⟩,⟨Z706,Z2077,Z3399,Z4160⟩,⟨(R u18 Z1093 18),(R Z2275 u112 112),Z3762,(R u18 Z1093 18)⟩⟩,⟨⟨Z159,(R (R Z1499 u95 95) u125 125),Z2671,Z3949⟩,⟨Z515,(R Z1903 u97 97),(R (R Z2964 u123 123) u125 125),Z4060⟩,⟨(R u48 Z795 48),(R u34 Z2119 34),Z3575,(R u48 Z795 48)⟩,⟨(R u119 (R u88 Z1165 88) 119),Z2329,Z3823,(R u119 (R u88 Z1165 88) 119)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1742 98),(R u119 Z2738 119),Z3993⟩,⟨(R u79 Z555 79),Z1962,Z3085,Z4111⟩,⟨Z917,(R Z2191 u59 59),Z3651,Z917⟩,⟨Z1248,(R u63 Z2394 63),Z3861,Z1248⟩⟩,⟨⟨Z333,(R Z1796 u97 97),(R u127 (R u119 Z2834 119) 127),Z4017⟩,⟨Z638,(R u48 Z2019 48),(R u63 Z3269 63),Z4131⟩,⟨Z1025,(R u48 Z2230 48),Z3718,Z1025⟩,⟨(R u18 Z1306 18),Z2525,Z3901,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1452,(R u119 Z2632 119),Z3930⟩,⟨(R u65 Z437 65),Z1872,Z2922,Z4044⟩,⟨(R (R Z721 u80 80) u94 94),Z2089,Z3495,(R (R Z721 u80 80) u94 94)⟩,⟨(R u88 (R u82 Z1114 82) 88),(R Z2297 u61 61),Z3773,(R u88 (R u82 Z1114 82) 88)⟩⟩,⟨⟨(R u1 Z205 1),(R u63 Z1568 63),(R Z2696 u84 84),Z3954⟩,⟨Z528,(R u34 Z1916 34),Z2981,Z4079⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2134 34),Z3591,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R u48 Z2342 48),Z3830,(R u96 (R u88 Z1216 88) 96)⟩⟩,⟨⟨Z293,Z1763,Z2756,Z3998⟩,⟨Z562,(R Z1983 u55 55),(R u92 Z3113 92),Z4117⟩,⟨Z934,Z2200,Z3680,Z934⟩,⟨Z1265,(R u48 Z2448 48),Z3880,Z1265⟩⟩,⟨⟨(R u79 Z341 79),(R u34 Z1803 34),(R u127 (R u119 Z2843 119) 127),Z4023⟩,⟨(R u79 Z648 79),(R u48 Z2028 48),Z3318,Z4145⟩,⟨Z1037,(R u48 Z2240 48),Z3733,Z1037⟩,⟨(R u92 (R u82 Z1329 82) 92),(R u34 (R u18 Z2551 18) 34),Z3907,(R u92 (R u82 Z1329 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1367 u59 59),(R u98 (R u82 Z2583 82) 98),Z3913⟩,⟨Z353,(R u98 Z1836 98),(R u127 (R u119 Z2852 119) 127),Z4029⟩,⟨(R u79 Z659 79),(R Z2058 u112 112),Z3333,Z4150⟩,⟨Z1058,Z2253,Z3741,Z1058⟩⟩,⟨⟨(R u65 Z125 65),(R Z1471 u61 61),Z2653,Z3937⟩,⟨(R u65 Z450 65),Z1886,Z2947,Z4051⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2103,Z3536,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1152 u24 24) u55 55),Z2309,Z3793,(R (R Z1152 u24 24) u55 55)⟩⟩,⟨⟨(R u65 Z221 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2721 u55 55) u61 61),Z3959⟩,⟨(R u79 Z544 79),(R u98 Z1938 98),Z2995,Z4103⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2152 98),Z3632,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R u126 Z2365 126),Z3840,(R u96 (R u88 Z1228 88) 96)⟩⟩,⟨⟨Z310,Z1770,(R u126 Z2781 126),Z4007⟩,⟨(R u92 Z594 92),(R u119 Z2000 119),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4122⟩,⟨Z960,(R (R Z2219 u111 111) u123 123),Z3688,Z960⟩,⟨Z1280,(R u48 Z2459 48),Z3885,Z1280⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u96 (R u92 Z1426 92) 96),Z2604,Z3918⟩,⟨Z406,Z1852,(R Z2880 u55 55),Z4034⟩,⟨Z669,Z2068,Z3368,Z4156⟩,⟨Z1076,Z2265,Z3758,Z1076⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2664,Z3944⟩,⟨(R Z509 u66 66),Z1898,(R (R Z2960 u123 123) u125 125),Z4057⟩,⟨Z788,(R Z2114 u97 97),Z3542,Z788⟩,⟨(R u119 (R u88 Z1159 88) 119),(R (R Z2325 u111 111) u125 125),Z3806,(R u119 (R u88 Z1159 88) 119)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1736 98),(R u119 Z2727 119),Z3984⟩,⟨(R u79 Z550 79),(R u98 Z1949 98),(R u126 Z3004 126),Z4108⟩,⟨(R u82 Z910 82),(R u98 Z2161 98),Z3639,(R u82 Z910 82)⟩,⟨Z1239,(R u63 (R u48 Z2385 48) 63),Z3854,Z1239⟩⟩,⟨⟨(R u79 Z328 79),Z1790,(R u126 Z2794 126),Z4011⟩,⟨Z626,(R u48 Z2013 48),(R u63 Z3236 63),Z4128⟩,⟨(R Z966 u84 84),(R u48 Z2224 48),Z3706,(R Z966 u84 84)⟩,⟨Z1286,Z2511,Z3898,Z1286⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 (R u92 Z1439 92) 96),(R (R Z2620 u55 55) u59 59),Z3924⟩,⟨(R u1 Z423 1),Z1866,(R u88 Z2901 88),Z4040⟩,⟨(R (R Z718 u80 80) u94 94),Z2080,Z3439,Z4162⟩,⟨(R u18 Z1094 18),Z2276,Z3763,(R u18 Z1094 18)⟩⟩,⟨⟨Z185,Z1506,Z2678,Z3950⟩,⟨Z516,Z1905,Z2965,Z4061⟩,⟨Z830,(R u34 Z2122 34),Z3577,Z830⟩,⟨(R u119 Z1171 119),(R u48 Z2330 48),Z3826,(R u119 Z1171 119)⟩⟩,⟨⟨(R Z273 u2 2),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u119 Z2739 119),Z3994⟩,⟨(R u79 Z556 79),Z1965,(R Z3092 u59 59),Z4112⟩,⟨Z922,(R Z2193 u59 59),Z3652,Z922⟩,⟨Z1251,(R u63 Z2396 63),Z3866,Z1251⟩⟩,⟨⟨(R u79 Z334 79),Z1799,(R u127 (R u119 Z2837 119) 127),Z4018⟩,⟨(R u79 Z645 79),(R u48 Z2020 48),(R u63 (R u48 Z3270 48) 63),Z4142⟩,⟨Z1026,Z2233,Z3719,Z1026⟩,⟨(R u92 (R u82 Z1316 82) 92),(R Z2537 u97 97),Z3902,(R u92 (R u82 Z1316 82) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1453,(R u119 Z2639 119),Z3933⟩,⟨(R u65 Z443 65),Z1874,(R (R Z2933 u59 59) u61 61),Z4045⟩,⟨(R (R Z723 u80 80) u94 94),Z2091,Z3496,(R (R Z723 u80 80) u94 94)⟩,⟨(R u88 (R u82 Z1115 82) 88),(R Z2299 u61 61),Z3774,(R u88 (R u82 Z1115 82) 88)⟩⟩,⟨⟨(R u1 Z207 1),(R u63 Z1571 63),(R Z2699 u84 84),Z3955⟩,⟨Z532,(R u34 Z1922 34),(R Z2990 u62 62),Z4081⟩,⟨(R u18 (R u1 Z840 1) 18),Z2140,Z3594,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R u48 Z2344 48),Z3831,(R u96 (R u88 Z1217 88) 96)⟩⟩,⟨⟨Z300,Z1764,Z2757,Z4003⟩,⟨Z565,(R Z1984 u55 55),(R u92 Z3117 92),Z4118⟩,⟨Z935,Z2205,Z3682,Z935⟩,⟨Z1268,(R u48 Z2450 48),Z3881,Z1268⟩⟩,⟨⟨(R u79 Z343 79),Z1824,(R u127 (R u119 Z2846 119) 127),Z4024⟩,⟨Z653,(R u48 Z2029 48),Z3319,Z4146⟩,⟨Z1038,(R u48 Z2241 48),Z3735,Z1038⟩,⟨Z1341,(R u34 (R u18 Z2557 18) 34),Z3908,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
