import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1779136 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131956428636256) (lf 155655) (lf 155655)) (lf 1450033) (lf 1540278906820018198) (lf 3408159)) (node (lf 26940249612303) (lf 66524816023607) (lf 12986944727638820388896) (lf 3359079)) (node (lf 10537361555) (lf 56630151028807) (lf 130307900334251) (lf 15369175064)) (node (lf 1482921) (lf 122609439695047) (lf 139104933028053) (lf 14631157850))) (node (node (node (lf 9597689991) (lf 133056611369066) (lf 9597689991) (lf 9597689991)) (lf 132503030833297) (lf 123709622395033) (lf 3277107)) (node (lf 10403111059) (lf 106115288703129) (lf 1089999767986790562) (lf 3375473)) (node (lf 2214846479) (lf 99135754527527676485877768) (lf 132507057873069) (lf 15369207836)) (node (lf 127005875364007) (lf 62128917192781) (lf 1693419988130267224) (lf 12214640694))) (node (node (lf 5033287691) (lf 16308920467) (lf 990912328639266970) (lf 3457353)) (node (lf 47830433718279) (lf 2072769) (lf 135805190037671) (lf 3449251)) (node (lf 18143888220177) (lf 99739700883462732043010058) (lf 132506990739664) (lf 15033171998)) (node (lf 15637749897) (lf 8265082710607389065360) (lf 208915598835804) (lf 128655746220096))) (node (node (lf 43431850270727) (lf 101717107957911) (lf 123709890977949) (lf 3359067)) (node (lf 84628054144109948558278664) (lf 12953526433) (lf 132506789404841) (lf 11678122000)) (node (lf 123708011454617) (lf 5167996941) (lf 1108019665060905138) (lf 13825761358)) (node (lf 11068532859376786292748) (lf 1744981) (lf 3482023) (lf 15704342614)))) (node (node (node (node (lf 1335431) (lf 15436914790) (lf 1335431) (lf 1335431)) (lf 11215908654132547092496) (lf 53332287348809) (lf 3178789)) (node (lf 82208726765350394861289480) (lf 66524279119897) (lf 123709622460577) (lf 3506535)) (node (lf 14698111115) (lf 56630151012359) (lf 129207784521898) (lf 133051108442136)) (node (lf 1876149) (lf 999913480378728590) (lf 9298262528114529304756) (lf 15436464230))) (node (node (node (lf 11208417415) (lf 136355548954736) (lf 11208417415) (lf 11208417415)) (lf 132504104607889) (lf 1117012018828214424) (lf 3440961)) (node (lf 14161436819) (lf 136902151184553) (lf 958565) (lf 3482023)) (node (lf 10551681742394114621454) (lf 13490512009) (lf 139104396091597) (lf 133051376877596)) (node (lf 8486285992611741450374) (lf 62128917192721) (lf 136905775456473) (lf 131953610063926))) (node (node (lf 11476787339) (lf 7852204085) (lf 53332555817037) (lf 3408207)) (node (lf 100615582834835) (lf 2072749) (lf 1108013067185733798) (lf 3187075)) (node (lf 53328528777233) (lf 129206509478091) (lf 132506722107568) (lf 15704342558)) (node (lf 11745468587) (lf 50033618231379) (lf 16980484317) (lf 138551351017536))) (node (node (lf 9961593097067773902854) (lf 135802102669463) (lf 123709890928797) (lf 3490139)) (node (lf 7969822190145161576596) (lf 614467) (lf 132506789159081) (lf 15369109520)) (node (lf 319523) (lf 14832771277) (lf 68727597867123) (lf 15436374118)) (node (lf 15906218155) (lf 7852433429) (lf 3424519) (lf 16912449622)))) (node (node (node (node (lf 89070240874630) (lf 16644874360) (lf 89070240874630) (lf 89070240874630)) (lf 106114751783081) (lf 66526426882073) (lf 3326245)) (node (lf 7674638256168252833928) (lf 101717107974297) (lf 1013431976446263456) (lf 3359083)) (node (lf 51129237069845) (lf 127007486173319) (lf 62129722712109) (lf 10940022812)) (node (lf 10846928731713944436742) (lf 53331750412365) (lf 16712130743) (lf 16644423800))) (node (node (node (lf 1122313) (lf 138555109113976) (lf 1122313) (lf 1122313)) (lf 11289650596080848748562) (lf 1558296054712647754) (lf 3178821)) (node (lf 29139004497941) (lf 1466539) (lf 2007269) (lf 3424627)) (node (lf 35736342749213) (lf 14564270217) (lf 9298240007367613317292) (lf 1335326)) (node (lf 11879653543) (lf 132505178595529) (lf 1121531563521933496) (lf 12885450816))) (node (node (lf 13624500363) (lf 16443154611) (lf 68725718605853) (lf 3539279)) (node (lf 100065759912082) (lf 16980123805) (lf 62129454243913) (lf 3416479)) (node (lf 53330676293657) (lf 129206509461643) (lf 1666395641519685682) (lf 16912449566)) (node (lf 15772016811) (lf 63227757748243) (lf 3162371) (lf 15369617486))) (node (node (lf 113811198713999) (lf 135801968320663) (lf 15101321423) (lf 3408225)) (node (lf 1269787) (lf 11953940565911115726914) (lf 9150666052578913616040) (lf 10939990040)) (node (lf 1368227) (lf 1695823) (lf 68727597867093) (lf 16644333688)) (node (lf 97318524510375) (lf 14832836821) (lf 3490073) (lf 128657491050586)))) (node (node (node (node (lf 2617434119) (lf 133056342933606) (lf 2617434119) (lf 2617434119)) (lf 132504104607919) (lf 66526426767385) (lf 3326251)) (node (lf 5570224147) (lf 136902151184567) (lf 106994141370980030466244642) (lf 3506539)) (node (lf 14832345237) (lf 5436416071) (lf 68727060930605) (lf 113260167282716)) (node (lf 100616656707719) (lf 44535523123217) (lf 1117028513516142774) (lf 113261912113206))) (node (node (lf 900812294115631238) (lf 16308936883) (lf 122610245001371) (lf 3162439)) (node (lf 954862087519248530) (lf 11946770586) (lf 1612345848116297766) (lf 3252619)) (node (lf 53328528793625) (lf 58829979623499) (lf 1657386792527724592) (lf 548894)) (node (lf 12416589993) (lf 132506252353737) (lf 2072701) (lf 123158187999296))) (node (node (lf 1171471) (lf 2007221) (lf 68725718491165) (lf 3424599)) (node (lf 31338296188951) (lf 450591) (lf 66528037642281) (lf 3539325)) (node (lf 123705863938193) (lf 1053962173263995018) (lf 135805995344051) (lf 12215148598)) (node (lf 1417261) (lf 133604958691475) (lf 3293443) (lf 138552290541646))) (node (node (lf 1187857) (lf 1107986675685179542) (lf 1585320401323098192) (lf 3514795)) (node (lf 50029725442059) (lf 1876173) (lf 1630362445917470762) (lf 113259898847256)) (node (lf 10773348927599370633250) (lf 1504245711217672206) (lf 136905641320661) (lf 12886327360)) (node (lf 96768768688294) (lf 16443416725) (lf 3391773) (lf 138553095848026))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133055940280416) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62125695672337) (lf 1777753) (lf 3440927)) (node (lf 26939175837705) (lf 31339772715033) (lf 123710025179297) (lf 3408231)) (node (lf 10537361547) (lf 56630687899719) (lf 129758144512202) (lf 126454038577176)) (node (lf 1876137) (lf 122609439662223) (lf 136905641074869) (lf 15033811040))) (node (node (node (lf 10134610055) (lf 136355146301546) (lf 10134610055) (lf 10134610055)) (lf 106114751733905) (lf 136904298930329) (lf 3309875)) (node (lf 12013723795) (lf 136902151184565) (lf 827491) (lf 3408241)) (node (lf 2080595991) (lf 14027399367) (lf 139104127639757) (lf 126454307012636)) (node (lf 127005338427527) (lf 62127843418129) (lf 1693419988130267192) (lf 15369420854))) (node (node (lf 5033385995) (lf 8929043885775664726162) (lf 999919527894007962) (lf 3162443)) (node (lf 47832447000599) (lf 1482909) (lf 1108013067185963206) (lf 3473785)) (node (lf 35736342732825) (lf 99740291179273090748661770) (lf 132506990739632) (lf 827422)) (node (lf 8560118009301034123400) (lf 8855378520966094717072) (lf 208915598770268) (lf 131954281152576))) (node (node (lf 43432789811215) (lf 135802102669491) (lf 139103053766869) (lf 3391835)) (node (lf 84628054252200188107210772) (lf 12953460897) (lf 136904835915977) (lf 100065222246416)) (node (lf 123708011454609) (lf 14027432139) (lf 1099011914909499570) (lf 1335382)) (node (lf 11879686315) (lf 5704933397) (lf 3547567) (lf 16107044950)))) (node (node (node (node (lf 1204363) (lf 15705350250) (lf 1204363) (lf 1204363)) (lf 106114751783085) (lf 66526963769431) (lf 3195173)) (node (lf 114909770817679) (lf 66524816023577) (lf 1013431976714764496) (lf 3211625)) (node (lf 981870491076804746) (lf 56630687883271) (lf 1941613) (lf 136349643374616)) (node (lf 1026919682631073954) (lf 999913480378695822) (lf 9298276040562678857908) (lf 15704899690))) (node (node (node (lf 13355901063) (lf 138554572243056) (lf 13355901063) (lf 13355901063)) (lf 8855234388183685070992) (lf 1794139) (lf 3473729)) (node (lf 7748434236364146507923) (lf 136902151184537) (lf 1876195) (lf 3506545)) (node (lf 1318945) (lf 14564335817) (lf 139104396091565) (lf 136349911810076)) (node (lf 1384489) (lf 123709085573325) (lf 136905641238745) (lf 133053121708086))) (node (node (lf 13624270987) (lf 7852171285) (lf 68725987057755) (lf 3440975)) (node (lf 100615582834823) (lf 2072733) (lf 1108012517094375590) (lf 3219847)) (node (lf 53330676293661) (lf 129207314784459) (lf 1990771) (lf 16107044894)) (node (lf 15772000427) (lf 63227757764691) (lf 139104597410012) (lf 16912449603))) (node (node (lf 96216999387275) (lf 100617327796375) (lf 123709890863261) (lf 3539291)) (node (lf 7969822186296669536392) (lf 680003) (lf 9150666052579048063176) (lf 136349106503696)) (node (lf 352291) (lf 15906513101) (lf 66528306159701) (lf 15704809578)) (node (lf 1450157) (lf 14564368595) (lf 3211535) (lf 123159932829786)))) (node (node (node (node (lf 1105927) (lf 16913309820) (lf 1105927) (lf 1105927)) (lf 97318524493969) (lf 66526426865689) (lf 3162407)) (node (lf 1204243) (lf 136901614297269) (lf 1013430876934635680) (lf 3391851)) (node (lf 10478164982626875818004) (lf 113263121064070) (lf 68726792478797) (lf 11678220316)) (node (lf 100617059377319) (lf 62127843434573) (lf 16577880295) (lf 16912859260))) (node (node (lf 13745036271623) (lf 12282405043) (lf 1558296054712647706) (lf 3195205)) (node (lf 46731190542357) (lf 1466523) (lf 1892455) (lf 3473779)) (node (lf 53328528793629) (lf 1663051) (lf 62129722695729) (lf 1425438)) (node (lf 12416524455) (lf 132506252353743) (lf 1121531563521802424) (lf 113262583201856))) (node (node (lf 15944059559947) (lf 1515701) (lf 68725987057749) (lf 3342675)) (node (lf 100065759912070) (lf 1135012671294636188) (lf 62129454243881) (lf 3441021)) (node (lf 53330676293649) (lf 129207314768011) (lf 1666395090623021106) (lf 1425443)) (node (lf 129204361715851) (lf 102158438020455122562727954) (lf 3187075) (lf 128656685744206))) (node (node (lf 113811198697611) (lf 828762948696850582) (lf 14967070927) (lf 3440993)) (node (lf 17044376608779) (lf 1679561) (lf 1925227) (lf 11678187544)) (node (lf 1400995) (lf 1504246261309063238) (lf 68727597867061) (lf 16912449571)) (node (lf 97318524510351) (lf 16443449557) (lf 3522841) (lf 131956025983066)))) (node (node (node (node (lf 4764917767) (lf 136354877866086) (lf 4764917767) (lf 4764917767)) (lf 132503030849681) (lf 136904298930389) (lf 3391789)) (node (lf 10134659219) (lf 101717107875993) (lf 133606435250403) (lf 3539307)) (node (lf 8117288054694580748428) (lf 5973286983) (lf 110016382146554406048989228) (lf 10469687324)) (node (lf 127005875314855) (lf 62128917192783) (lf 2039929) (lf 12214517814))) (node (node (lf 1138699) (lf 12282388627) (lf 999920078253867210) (lf 3211591)) (node (lf 1237015) (lf 1581237) (lf 1612345848116068390) (lf 3375481)) (node (lf 35736342749201) (lf 58829979639883) (lf 1657386792259289136) (lf 13825064990)) (node (lf 11879653513) (lf 123709085524113) (lf 68727329366109) (lf 12885729344))) (node (node (lf 17043571204107) (lf 1499191) (lf 123709890978005) (lf 3473751)) (node (lf 48929945329673) (lf 1581121) (lf 62129453998121) (lf 3383707)) (node (lf 123708011454621) (lf 1679437) (lf 135805995212979) (lf 12885426211)) (node (lf 3288703019) (lf 133605361344659) (lf 3326211) (lf 15033172054))) (node (node (lf 26939175854093) (lf 1107986125593821334) (lf 1585320401323098144) (lf 3539297)) (node (lf 50029859659795) (lf 125358554317000) (lf 1630362445917274154) (lf 10201251864)) (node (lf 1384611) (lf 122609573945547) (lf 136905641320629) (lf 1425475)) (node (lf 96768768688270) (lf 1540279456911474758) (lf 3490077) (lf 15369764960))))) (node (node (node (node (node (lf 1138823) (lf 136354475212896) (lf 1138823) (lf 1138823)) (lf 62125695639569) (lf 53332287348821) (lf 3473695)) (node (lf 44531361882121) (lf 66524279136297) (lf 123710025113761) (lf 3424615)) (node (lf 14698127515) (lf 56630687948871) (lf 129758144512170) (lf 128653061865496)) (node (lf 1482925) (lf 999913480378728646) (lf 9298276040563618513076) (lf 1425509))) (node (node (node (lf 11208351879) (lf 138554169589866) (lf 11208351879) (lf 11208351879)) (lf 132504104607913) (lf 1117015867454554312) (lf 3350935)) (node (lf 14161207443) (lf 136901614280857) (lf 860261) (lf 3441009)) (node (lf 2080595983) (lf 14564270279) (lf 139104127639725) (lf 128653330300956)) (node (lf 127005875298439) (lf 62128917192777) (lf 1693419988130136120) (lf 126456051843126))) (node (node (lf 5033517067) (lf 1482805) (lf 1810525) (lf 3342667)) (node (lf 47830836371475) (lf 2072757) (lf 1108013067185963174) (lf 3506553)) (node (lf 53328528777241) (lf 99740291233316286277107722) (lf 1085497268139327664) (lf 1875998)) (node (lf 1400875) (lf 8855446076609772716176) (lf 16980549869) (lf 133053792796736))) (node (node (lf 43432789794827) (lf 101717107859607) (lf 139103053766861) (lf 3440987)) (node (lf 84628054252200188107210760) (lf 106115221553312) (lf 136904835915945) (lf 105562780467216)) (node (lf 1008894837687255184) (lf 14832738507) (lf 1108019114164240562) (lf 14631067738)) (node (lf 1417387) (lf 6241853525) (lf 3383707) (lf 16241279062)))) (node (node (node (node (lf 1335435) (lf 16108003440) (lf 1335435) (lf 1335435)) (lf 97318524526737) (lf 53332287348761) (lf 3227941)) (node (lf 114910844559497) (lf 66524279021593) (lf 1013431976714764448) (lf 3309929)) (node (lf 1286173) (lf 98530627489893313900199942) (lf 68727060930667) (lf 138548666662936)) (node (lf 1368103) (lf 999912930287337614) (lf 16712130803) (lf 16107552880))) (node (node (node (lf 13356032135) (lf 136355683172466) (lf 13356032135) (lf 13356032135)) (lf 8855301943827363070096) (lf 51133398278219) (lf 3522881)) (node (lf 1220629) (lf 136901614182553) (lf 1908965) (lf 3359091)) (node (lf 18144022470681) (lf 15638077641) (lf 132507057627309) (lf 138548935098396)) (node (lf 3825606697) (lf 132505178595533) (lf 136904835801273) (lf 136351656640566))) (node (node (lf 11476885643) (lf 1482931) (lf 53332555816989) (lf 3457359)) (node (lf 819738705199775878) (lf 12953493661) (lf 1908841) (lf 3375485)) (node (lf 35736342700049) (lf 129206375243915) (lf 1666395641519816786) (lf 16241279006)) (node (lf 129204227498123) (lf 63228026216531) (lf 2023647) (lf 119860592590926))) (node (node (lf 113809185431691) (lf 135801968418983) (lf 9298154428528259072156) (lf 3318163)) (node (lf 7969822190145161576584) (lf 811075) (lf 8855486620552901755048) (lf 85772107743256)) (node (lf 417827) (lf 15906611405) (lf 68727329415253) (lf 16107462768)) (node (lf 15906250925) (lf 14832804051) (lf 3490065) (lf 15369715802)))) (node (node (node (node (lf 1543626759) (lf 128658296356966) (lf 1543626759) (lf 1543626759)) (lf 132503030849705) (lf 66526963769417) (lf 3309863)) (node (lf 3422724115) (lf 106115288719529) (lf 1859683) (lf 3441003)) (node (lf 10478164982626875817996) (lf 126457260597382) (lf 68726792478765) (lf 100066027552796)) (node (lf 96218610196615) (lf 53331750412361) (lf 16577880247) (lf 105565330604086))) (node (node (lf 22541666230281) (lf 100617462112403) (lf 1558296054712582170) (lf 3293509)) (node (lf 86321931657363) (lf 1400987) (lf 57731273482311) (lf 3506547)) (node (lf 18144022437905) (lf 50033081294923) (lf 1657386792527921232) (lf 12214255646)) (node (lf 11342766217) (lf 132505178595473) (lf 1121531562716496056) (lf 12885606464))) (node (node (lf 24740957921293) (lf 16443187381) (lf 68725987057693) (lf 3359063)) (node (lf 100065692762246) (lf 532535) (lf 66527500755017) (lf 3473789)) (node (lf 106113677893785) (lf 981897982156300426) (lf 134706483716275) (lf 1425571)) (node (lf 15771984011) (lf 133605361361107) (lf 3195139) (lf 133054732320846))) (node (node (lf 113811198697607) (lf 1107986675685277862) (lf 123160269373646) (lf 3473761)) (node (lf 50029859676187) (lf 1745097) (lf 59930565173323) (lf 100065759117336)) (node (lf 1466531) (lf 1504246261309063182) (lf 112434528969722038816768052) (lf 16912769148)) (node (lf 96218744414351) (lf 16443482325) (lf 3244315) (lf 133055537627226)))) (node (node (node (node (lf 4765048839) (lf 138553901154406) (lf 4765048839) (lf 4765048839)) (lf 106114751766673) (lf 123709622493337) (lf 3522861)) (node (lf 12013707411) (lf 136901614297257) (lf 1053968771944571042) (lf 3309933)) (node (lf 2214846491) (lf 7047028807) (lf 139104396091627) (lf 119857237147676)) (node (lf 127004935774343) (lf 53331750412305) (lf 66528306077785) (lf 119858981978166))) (node (node (lf 5033271307) (lf 16308953267) (lf 999920078253867162) (lf 3342663)) (node (lf 17044108140551) (lf 1581229) (lf 1612345298024710182) (lf 3408249)) (node (lf 53328528793617) (lf 50033081278475) (lf 132507057856721) (lf 704542)) (node (lf 15637815465) (lf 132505178546321) (lf 1711436585663037532) (lf 15369502784))) (node (node (lf 43431850270731) (lf 3825655847) (lf 123709890977997) (lf 3490135)) (node (lf 48932092846101) (lf 1441187618644951072) (lf 108807751456828358694338600) (lf 9663922192)) (node (lf 106113677861009) (lf 5436448843) (lf 1108019665061036242) (lf 12886237248)) (node (lf 3020251149) (lf 119860996235410) (lf 3350935) (lf 1876054))) (node (node (lf 44531361898509) (lf 1515577) (lf 1585320401323032608) (lf 3162467)) (node (lf 50029859659787) (lf 1630279) (lf 1630361895557480490) (lf 119856968712216)) (node (lf 1417379) (lf 114912858300559) (lf 139104664576213) (lf 13825851470)) (node (lf 96768768655502) (lf 1540279456911474710) (lf 3522845) (lf 126458870415456))))) (node (node (node (node (node (lf 1204359) (lf 138553498501216) (lf 1204359) (lf 1204359)) (lf 62126769446929) (lf 48934106603545) (lf 3522847)) (node (lf 44533509398541) (lf 66524279136281) (lf 123709890896033) (lf 3457383)) (node (lf 14698111123) (lf 47834057990151) (lf 129758144315562) (lf 131951596797976)) (node (lf 1876141) (lf 936862535504150670) (lf 9150688575524852891828) (lf 1876142))) (node (node (node (lf 13355835527) (lf 133057014022256) (lf 13355835527) (lf 13355835527)) (lf 132503030800529) (lf 1008925627771322520) (lf 3375425)) (node (lf 14161240211) (lf 106115288604825) (lf 893029) (lf 3457393)) (node (lf 2080563215) (lf 15638012103) (lf 130307900154029) (lf 131951865233436)) (node (lf 6715398561535624495238) (lf 62127843385361) (lf 1693419987324829752) (lf 128655075131446))) (node (node (lf 10403045515) (lf 7852171315) (lf 53332555817045) (lf 3359055)) (node (lf 47830836371463) (lf 1417373) (lf 1044962122311188646) (lf 3539321)) (node (lf 35736342732817) (lf 120410416455883) (lf 132506990543024) (lf 15435874334)) (node (lf 1342096881098178570) (lf 1728595) (lf 16980549853) (lf 136352327729216))) (node (node (lf 43432789794823) (lf 135802102669479) (lf 139103322218709) (lf 3473755)) (node (lf 119307817394327) (lf 581699) (lf 136905372803241) (lf 123154966773776)) (node (lf 1008911880453062800) (lf 15906480331) (lf 2007157) (lf 15033720928)) (node (lf 11611234445) (lf 7852499029) (lf 3408135) (lf 16643981398)))) (node (node (node (node (lf 1335443) (lf 16242221170) (lf 1335443) (lf 1335443)) (lf 132503030849709) (lf 66526426882121) (lf 3309861)) (node (lf 7674638256168252850316) (lf 106115288719541) (lf 1013431976714698912) (lf 3342697)) (node (lf 15944730714125) (lf 98531217785703672605851654) (lf 62129722712141) (lf 10469228572)) (node (lf 30239321546759) (lf 1712209) (lf 16712130791) (lf 16241770610))) (node (node (node (lf 7305658333200028598407) (lf 138554706460786) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466419) (lf 50033349713947) (lf 3547567)) (node (lf 15944596496403) (lf 9150449853405299277976) (lf 1941733) (lf 3391859)) (node (lf 18144022470673) (lf 15638143177) (lf 9298226494919463764140) (lf 286750)) (node (lf 7046832169) (lf 123709085573321) (lf 1121531563521933528) (lf 138550679928886))) (node (node (lf 13624369291) (lf 12148170901) (lf 68725718605901) (lf 3490127)) (node (lf 83573018345606) (lf 12953428125) (lf 66528037642343) (lf 3391869)) (node (lf 53328528744465) (lf 129207314800843) (lf 1666395641519816754) (lf 16643981342)) (node (lf 11745452171) (lf 50033618214931) (lf 2015454) (lf 123159127523406))) (node (node (lf 96216999387271) (lf 135801968418967) (lf 15101321435) (lf 3375457)) (node (lf 7969822190145161560200) (lf 630857) (lf 9150634525732254580904) (lf 10200793112)) (node (lf 811043) (lf 15906480269) (lf 68727329415221) (lf 16241680498)) (node (lf 1941677) (lf 16443416787) (lf 3375385) (lf 126458467762266)))) (node (node (node (node (lf 4764852231) (lf 131956831289446) (lf 4764852231) (lf 4764852231)) (lf 106114751783057) (lf 66526963769369) (lf 3309867)) (node (lf 1812127763) (lf 106115288719513) (lf 63229100089443) (lf 3457387)) (node (lf 10478164982626875768844) (lf 1646665) (lf 68727060930637) (lf 105563585773596)) (node (lf 127005338443943) (lf 62127843434569) (lf 16577781943) (lf 12214362166))) (node (node (lf 40133852274697) (lf 133602945179827) (lf 1558295504352788506) (lf 3342661)) (node (lf 117108257235091) (lf 12013887643) (lf 1612345848116297798) (lf 3309941)) (node (lf 35736342749209) (lf 58829174317131) (lf 1657386792527921200) (lf 12885426206)) (node (lf 15637749927) (lf 132506252353741) (lf 1121530463204868280) (lf 119859653066816))) (node (node (lf 42333143965709) (lf 1482901) (lf 68725718556701) (lf 3408215)) (node (lf 1253401) (lf 532511) (lf 66528037642313) (lf 3506557)) (node (lf 106113677893777) (lf 1053955576194228362) (lf 134706483585203) (lf 12214255651)) (node (lf 8633859947400709554314) (lf 120410819158163) (lf 3260675) (lf 136353267253326))) (node (node (lf 927820697673220230) (lf 1107986675685277846) (lf 1843297) (lf 3490145)) (node (lf 50029725442067) (lf 1745101) (lf 1630362445917470794) (lf 105563317338136)) (node (lf 1859747) (lf 1504246261309030414) (lf 139104933028083) (lf 12215238710)) (node (lf 792729753094504590) (lf 14832803989) (lf 3277083) (lf 136354072559706)))) (node (node (node (node (lf 79187223900077411688054791) (lf 131957099724906) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 132504104607917) (lf 136904298930377) (lf 3211569)) (node (lf 14161191059) (lf 136901614297241) (lf 1089997568963535010) (lf 3285391)) (node (lf 2214846487) (lf 7047159881) (lf 132507057873101) (lf 123155772080156)) (node (lf 100617059360903) (lf 62127843434513) (lf 66528306077753) (lf 123157516910646))) (node (node (lf 1812062219) (lf 133602945163411) (lf 999920078253801626) (lf 3375433)) (node (lf 47830836387863) (lf 1581213) (lf 128108608643239) (lf 3424633)) (node (lf 53330676293663) (lf 58829979607051) (lf 132507057660081) (lf 14630469662)) (node (lf 15637881001) (lf 132506252353681) (lf 208915598835820) (lf 126456722931776))) (node (node (lf 17043571204103) (lf 101717107957927) (lf 139103322218715) (lf 3539287)) (node (lf 84626873552489231146975240) (lf 12953526449) (lf 136905372803303) (lf 10939924496)) (node (lf 123705863905425) (lf 6241755211) (lf 1108019665061036210) (lf 13825064995)) (node (lf 7315267629) (lf 133055135768722) (lf 3449251) (lf 15435874390))) (node (node (lf 26939175854089) (lf 31339772813337) (lf 1585320401054597152) (lf 3309923)) (node (lf 10404368998033136959498) (lf 47834058006599) (lf 130307900334283) (lf 123155503644696)) (node (lf 1417385) (lf 122609573945487) (lf 134706483601589) (lf 1425494)) (node (lf 96218677297294) (lf 1540279456911376406) (lf 3359007) (lf 128657893703776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbea419c39b06e5 0xc8c1c448358656 0x1b6c3404837871a 0x200420b87069073) (w 0x178c31648019052 0x1a1436086028c5b 0x20f636086be9077 0x1afc41fc6c10d49)) (q (w 0x210e24d84c29083 0x19ca422c2d50eed 0x212635f88478d82 0x81c29d484b88fe) (w 0x213e26785a0909b 0x19ba428c6db0d75 0x20e435d48538db6 0x133c42784b710ab))) (q (q (w 0x18d4336860e90af 0x1a1a42cc2f102f2 0xd3c21d485b8bc2 0x217e0db84f090bb) (w 0x1a8241ac3631069 0x178c30348618db6 0x17b633c85ec8bc7 0x9da303c1d103fd)) (q (w 0x67c13c4863847a 0xbf41c548658196 0x21a60e8873290cf 0x1cda435c18d04f5) (w 0x1b9a436c79505b2 0x4209dc13f0276 0x162a373c1750482 0x2184340486f84aa)))) (q (q (q (w 0x210429b48718a6a 0x21ce28684cf0b4e 0x21d60fd804b0a0d 0x1edc3dc845f0f91) (w 0x123c1f5883490ef 0x11bc21f843d091a 0x21ee0d084c490f3 0x62a43ec2bf0f91)) (q (w 0xb2c43e487f8542 0x1b3c368867090fb 0x220e3b180109103 0x19da442c5e50d99) (w 0x1aa432648878cf2 0xaac21185b69113 0x222e25684b11022 0x193a446c22505c9))) (q (q (w 0x22142ff488f8cf2 0x40408180108bff 0x224e36d86609123 0x17fc09448958cde) (w 0x1d963b280108bff 0x4244bc8930d99 0x1d7400848998eea 0x1d9e3b380108ebb)) (q (w 0x226e22e83af05f5 0x7e243fc2a710fd 0xeac17d489d8342 0x227e3de87b30757) (w 0x180c450c6c10cb1 0x1952451c3ff0c07 0x229e35d88a58db6 0x42454c5a507fe))))) (q (q (q (q (w 0x228432548ab8eb2 0x22be1bb83ff115b 0x1eb2232c46505f5 0x22c63cf879b0816) (w 0x1b3a459c8a50cdd 0x6dc0c548b58da2 0xaec108818a916f 0x1e8c3ac87771173)) (q (w 0x22e43bf475983d6 0x22e60f587dd0ec6 0x1dd43c9820b0315 0x228c09448bb9026) (w 0x22ec10887929147 0x1f743b1818a9177 0x1f7631882f08ec7 0x1dd640987750315))) (q (q (w 0x1ddc45ec2d90e65 0x5e42ee8610917f 0x73c03981fe8bbb 0x23062ca85ce8c23) (w 0x1cd2461c65507fd 0x15ec45b42d585aa 0x5c42d985b50962 0x23160e881f8916f)) (q (w 0xffa463c1d10a0d 0x220424048c99142 0x232e44286468903 0x173a466c49b0a09) (w 0x1b6c32348cf88e2 0xddc469c66f11a3 0x235e368866291ab 0x236e21988d98cae)))) (q (q (q (w 0xffc25d885b0cb5 0x9640de818a91bb 0x237e0f585b30b6a 0x237c0b8817504e9) (w 0x166c21185911116 0x222e14b816105ca 0x95c1fb81190171 0x1b0432541198136)) (q (w 0x1cf4457873a87ef 0x23860d084c891bf 0x1fba471c1a103fd 0x42472c819079a) (w 0xf343e248e78c22 0x1ccc16b877891d3 0x23b626784ba91d7 0x1eca477c7550021))) (q (q (w 0x42457c7b5115e 0x125c3a447618ec2 0x93c05c48f18e9a 0x1cc0e781fa849f) (w 0x23d60b881a891e7 0x13ba47bc1b70a91 0x23e62a38543065a 0x23ee0c9821103f9)) (q (w 0x23f625684b10b61 0x23fe064823b04ed 0x2406195832f0a91 0x1e422f0c5e10d4d) (w 0x1faa353c77f0816 0x201e38f880708a2 0x240e0f281ef0a0d 0x2416257836b0a61)))))) (q (q (q (q (q (w 0x1aec483c6db0d21 0x1ac636086b09213 0xe2c1c6836306b1 0x1a4643086909217) (w 0xd5a486c6db0d59 0x243e21e844306ca 0x1a82488c9070d99 0x22143564913921a)) (q (w 0x221635d85a68d5b 0x1afc2e085df0da5 0x2456257852e8bbf 0x174248bc8b50d79) (w 0xc30489198d92 0x15ac2d2491b82f2 0x247e2b4874e923b 0x1a0a490c6d10d5d))) (q (q (w 0x1f7a357c6af0da2 0x1d42491c7e70b1e 0x16343f2491f923e 0x174400149258fce) (w 0xc8c18a45d18ba6 0x249e45a86a28ba7 0xe22494c02b0715 0x1de22e9c38d0ba6)) (q (w 0x13f2140c7770502 0x7fc39949119222 0x24b61d882fa9257 0x140a497c5690b81) (w 0x12542814931869e 0x12ac24f4933896e 0x11542de493582ee 0x1340278508926f)))) (q (q (q (w 0x12402585089273 0x218643086469277 0x24f62c7858d093d 0x127e2ca8597093d) (w 0x10f2231c46308c9 0x1aa434b4465820e 0x7940f581fa927f 0x250e0d881fa9283)) (q (w 0x2492349c6d10d25 0x12da491c923092e 0x1b243214925899a 0x226e22d889a8c87) (w 0x70a4a2c3b30915 0x1f0a194c329064e 0x14342e149478a92 0x252e28685389293))) (q (q (w 0x227a4a6c6c10d09 0xbea44fc7b3075e 0x117421d494f88ba 0x15a42d787c692a3) (w 0x214432349538ace 0x151c0de84ee90a3 0xcc417d49558a82 0x9e43ca433187e6)) (q (w 0xbea3cac27d050e 0x5fc1574957883e 0x256e42a84b892b3 0x70a4aec6d10cad) (w 0x16cc3e3495f899a 0x16cc0df84ec92c3 0x6f42da49638b5e 0x1b5449f84fa92cb))))) (q (q (q (q (w 0xeae1d783aa92cf 0xe121d7c1ef1209 0x6cc47a49058766 0x424b4c27b04ee) (w 0x94c17246f18de2 0x179436685c292d7 0xc48c86308bcb 0xdc019891985e2)) (q (w 0x38c07280b3015e 0x9642c5496d8282 0x5ec008496f8b8e 0x25c61dc82fa82f7) (w 0x12324b9c23d04f5 0xbdc214849106d2 0x8f415c497585e6 0x123c195848c92ef))) (q (q (w 0xca619483148657 0xc4a24ec4ab0939 0xea423f4979864a 0x25f633c86aa92f7) (w 0x25fe11e859504f5 0x94c0e581b30315 0x165415c827704f6 0xfd42ae4981847a)) (q (w 0x26161a783849307 0x261e2d781bf0b65 0x262622183650879 0x18024c5c23d0ac9) (w 0xa34072498d8da2 0xcf448c4035806a 0x13c1ab498f866a 0x62a4c8c43d0876)))) (q (q (q (w 0x261c2e5825303de 0xdb429749938b66 0x17962f286608a5f 0x13da330c2250a85) (w 0x11c448249958a1a 0x265e26f8548920b 0x26661ff88b308fd 0x2462331c98d0cc5)) (q (w 0xfec062898d8792 0xf3c4c6499b87fe 0x12dc2698190931b 0x48c219499d897a) (w 0x267434386a90cce 0x17641f2866d0c2a 0x26344cd8003131e 0xcd419e8305018e))) (q (q (w 0x108420e82fa866b 0x255e20d895687cb 0x10d24b8c3b712e1 0x14ba4cdc33b01ea) (w 0x26762a4854103da 0x1a5e34b86a90ccd 0x133c20b884b0b4d 0x250e4a181fe9097)) (q (w 0x267e219889508f5 0xd0c2ed86250c89 0x25f433b49a18006 0x269611e855e9347) (w 0x6c42a485c50a61 0x162a4d3c1a702fe 0x62c2da85258a4a 0x9444d3819b04be))))))) (q (q (q (q (q (q (w 0xf74262855d0aca 0x25e417a83270646 0x126c28285cd0626 0x26a629084f0934f) (w 0x26ae2bf85790316 0x97c0c585b31351 0x15742af83eb046e 0x6dc2e682fb1356)) (q (w 0x944292818a846f 0x138c1ee855d0aca 0x6dc0d3823705ea 0x1e1c3aa84c30996) (w 0xd344d3849b0b9a 0x1424282835106a6 0x2c24d87870eaa 0x11fc4698372846f))) (q (q (w 0xe7c2a4878c869b 0x14840c544e3871e 0x1964423847a8a4b 0x133c4be8534908f) (w 0xed423f878d0cee 0x1e240368387071e 0xeba036c4710f06 0x7544bb42d185a2)) (q (w 0x25f627084c491a7 0x15f40c585310336 0x8dc2ae81cd0afe 0xbdc3c387550936) (w 0x105c23d41cd8b9a 0x26a646988be934f 0x26b633f8499096d 0x15e44d7c23d0ac1)))) (q (q (q (w 0x159c4d749b18b9a 0x1e4c36b844b0b7a 0xf1433b851d0cf2 0xbdc285806d08fe) (w 0x1e0c23987810b9a 0xb42036c38f08e2 0x1b843bc8713076a 0x1b409e813f0266)) (q (w 0x1e0c4d887910d4e 0x11c23883870e66 0x11dc084847480db 0xe1e0b080ce85a3) (w 0x89414a82e504ee 0x240c16985310316 0x8f42b0857f0afa 0x1e0c2e682f71122))) (q (q (w 0x2c3c3875505a2 0x73418a89a900da 0x13c4d4406d917e 0x140415c406d80da) (w 0x7362e686e70aca 0xb462e686e70ac9 0x8fc0e680a112d1 0xb4424d88bd0eee)) (q (w 0x1d5403680110b9a 0x1e4c165871280db 0x230a0e6c44b089a 0xb643bb423f8db6) (w 0xf16399823d05a3 0x15e445f85cd135d 0x230e15f88ea9123 0x8f428082b90216))))) (q (q (q (q (w 0x25a600380051316 0x26a60cc829b04f1 0x1ccc16885cd12d1 0x240c0c5496988e6) (w 0x25cc2b081990afe 0x18dc1784973847a 0x4ac07486f28c6f 0x11ec1ff827d01b2)) (q (w 0x1af433886570b4a 0x112c2de86cf0da2 0xfcc2be83f90f26 0x25741ff40d98ace) (w 0x3642de80bb0d9e 0x159c2be87930896 0x257636685be81b3 0xffc3c986550db6))) (q (q (w 0x158405d85670afa 0x1e1c3aa823d12e6 0x32c4b949af8a16 0x1d544d784110de6) (w 0xc1439982d10f0e 0x1e444b4877d0efe 0x1e2403685cd1122 0x1ccc4c582d09123)) (q (w 0x1c4a4b9c5cd12d3 0x26c622a89af857e 0x13fe44884ff12e5 0x62c298819d12f9) (w 0x224601684c4833b 0x6740bf89ab0986 0x126c2ae857f0afa 0x173403684ff05ee)))) (q (q (q (w 0x1b62e787870eaa 0x6764c3852512c5 0x133c25b88550b4d 0x149643884b689ff) (w 0x1b442ac595117d 0x21c642a85ce80db 0x25ce267839b0a49 0x1b9a4c3c6790cb9)) (q (w 0x114438949ab83aa 0x26d60b088ea9367 0x14d24dbc87f05c9 0x1e34267884f1082) (w 0x4cc39949b98f12 0x26f607a87329377 0xe124dfc38f0709 0x196a4e0c389004e))) (q (q (w 0x11e24e1c3ff0d52 0x271e29a89c59346 0x170a422c8450ef1 0x272633b86790dae) (w 0x4ac100808f0dc1 0xc52040c0590102 0x16d2047c3851382 0x100c23d49cb853a)) (q (w 0x1c4c13a8133116e 0x62c2c582bf052a 0xb6447587770576 0x19c43c387550e66) (w 0x159c2de86cf0da2 0x142c22583c50ac2 0xbec29187930a4e 0x23d24e6c78700da)))))) (q (q (q (q (q (w 0x9d413b89cf8052 0x100c4e1868693a3 0x63445b80bb097a 0x62c14e827504ee) (w 0x6044e749c38af6 0x21bc2c5827504ee 0x125416c87771386 0xc141e285610aca)) (q (w 0x11c43be87330efe 0x1d544e687830b9e 0xbec3c485230a4e 0x14224e6c78700da) (w 0x14924e9c565056e 0x270c16849d5899a 0x25cc3c883c50ac2 0x1ccc18289d3092a))) (q (q (w 0x11cc3bf87830efa 0x1e0421d844108de 0xd9c2858755139a 0x1e243c6852706da) (w 0x1e1c03682fb0a3e 0xb44d542d190aa 0x162c27284c3098a 0x159428482510316)) (q (w 0xb4424d85930aba 0xbec1b385230a4e 0x1b63c3875500da 0x258a168c89508f9) (w 0x2041bb49ab87de 0x1a84325847f0a72 0x196436d86c10cde 0x2061cd83fb0caa)))) (q (q (q (w 0x19fc2da849913a9 0x18d40c5866d055a 0x258c37982f10af6 0xab6204840d080a) (w 0x10161b6836b0915 0x102617d89571355 0xbc433e86c90c61 0xe5c2b884990c63)) (q (w 0x1a2429a884f096e 0x1b6c33c86a10d76 0x133c1fd86550cba 0x26043bb4397860a) (w 0x1ccc3c3875505b2 0x4cc08d87128cfb 0x29c33e411b8256 0x11cc33ec3dd014a))) (q (q (w 0x19fe17b85cf00da 0x20420182ad0d4d 0x19fc3be839b060a 0xd6c1b5852706de) (w 0x1e143aa87530ef6 0x142c279854b0f0e 0x1e343c4806d078e 0x7bc29842ad8efe)) (q (w 0x19fe3c385b906b7 0x1e4c4c0c2c111d5 0xab6156867f1357 0x19f233fc4cf096d) (w 0x1e0c237806d05ee 0x14d24e6c5cf055a 0xfec1c98659107e 0xe5e2678305072e))))) (q (q (q (q (w 0x138c249815f0dc1 0x57e238877d071e 0x1424323833306e5 0x149435084950db6) (w 0x1044379815f0a6a 0x14c40f681e9072e 0x1e143a9877b0b72 0xc1428584f30f0e)) (q (w 0x133c3bf84710efa 0x6e413c415f8f1a 0x13ac0af89aa872f 0x10241f583ed0f22) (w 0x152c3c389cd05f6 0xab43c1806d078e 0x6720afc7890b9e 0xfac3aa85b304a6))) (q (q (w 0x57c28f82fb07de 0x26da156c06d0f0e 0x1de437086f30452 0x4ac09f813d0272) (w 0xff2114c7870eaa 0x48c271c6731142 0x13ae114899f08f6 0x112c15686a70e66)) (q (w 0xf543c08521078e 0xbec3bf851d0f26 0x1b43c3815f0a3e 0x67415188ea855b) (w 0xa5413a419d8b66 0x12f415d818d0316 0x23ac11e855f092a 0x1ddc32e86790d12)))) (q (q (q (w 0x1e1c3aa82d907f6 0x14fc17245258e66 0x21fc0b084930cb3 0x149420886f311d6) (w 0x1df4182819d0f22 0x1d54156878308e2 0xfac29085cf078e 0xbec3bf83ed07de)) (q (w 0x1b43c3815f0a3e 0x6cc2da415f8f12 0x62a0cec4e5098a 0xfbc2bd82fb0a4e) (w 0x126c0ce85b3055b 0x19760cd84c48a4b 0xbec1f583ed1325 0x1b822bbc5230aee))) (q (q (w 0x11ec1d4812b0122 0x1b3c368867108f2 0x10fa048c44b0b7a 0xd9c1b68509056e) (w 0x20fe24d83d505f6 0x13140da81b10121 0xbec272836b06de 0x142c2b383ef055a)) (q (w 0x15dc3c9815f0936 0x2463aa878700da 0x2a41ee82f706b5 0x57c24d80910abe) (w 0x1b42bb842b0f1a 0x2112048c7550f0e 0x1034379829f0556 0x24420185250efe)))))))) (q (q (q (q (q (q (q (w 0x1d543c3806d02be 0x130c27282ac8123 0x1c05483130abe 0x1411b41b58936) (w 0x14c40f4850906aa 0x11c40da83dd05ee 0x126c21580910f06 0x1e1c036857702be)) (q (w 0x157a048c5cf0eaa 0x1394156818b049a 0x142c04082fd0986 0x1b40af849b078e) (w 0x62a0dac7550f0e 0x67429286f3054a 0xdbc0da8403081a 0x1e0c3be836b0a4e))) (q (q (w 0x11bc239877f05f6 0x173c048878107aa 0x126c03687870eaa 0x16f2048c78d02be) (w 0xc4a0cec535124e 0x1314016801106a2 0x7a427885090986 0xb418941b582fe)) (q (w 0x1334016c4c3098a 0x130c42f84ca846f 0x157c2b385be854b 0xf7429180a90f26) (w 0x1b4285878705f6 0xaae215815f0936 0xf640da89810a61 0x1b6c36682ab05ee)))) (q (q (q (w 0x1dfc35383fb0caa 0xbf403683c70eaa 0x57c24d8091054a 0x270411b41b58f0e) (w 0x1342b380110b42 0xf6c41f843f0abe 0xd9c284836b06da 0x8de24d83d505f6)) (q (w 0x8dc23980810ef9 0xdbc32a86db0d76 0x1a9c17d83fb06d6 0x6d43c083d50efe) (w 0x1b41e3850b0eaa 0xa9417e87910f1a 0x1e1c0af849b0122 0x157c15885088103))) (q (q (w 0xf7417b83ef06aa 0x11c41898005000e 0xa94036842b0b9e 0x1e1c0af849b0122) (w 0x22420dac0810f06 0x1340c0801109e2 0x157c284843f0b16 0x20fc1b3852306da)) (q (w 0xf541ed846f05f6 0x2043c181b50f02 0x1e1c3aa8091054a 0x2060af849b00da) (w 0x62a048c4df0b5d 0x126c01684e10472 0x112c35384ea836b 0x173c23887330f06))))) (q (q (q (q (w 0x1dfc2af8091036a 0xf541f583ef0f02 0x148428f879305f6 0x1e1c3aa80810a3a) (w 0x57c24d806d078e 0xd2c4a8406d90aa 0x158415e89c28103 0x23ac4c5823d092a)) (q (w 0x134433689ac8123 0x54001898d0bb2 0xfec1ff833d079e 0x191c32a883306ee) (w 0x19bc33c86db0d12 0xe6c18284790cee 0x6d60db84ec82bf 0x56437042378b6a))) (q (q (w 0x4447f842682b3 0x9dc13a8029116e 0x8f40e581d50532 0x141c16c877711d6) (w 0x1d5423883490e66 0x72e036878705f6 0xe3c1cf81590925 0xb64048877682b3)) (q (w 0x72c3be83050e66 0x1e243bf87870eaa 0x22cc23c40918b9e 0x18d417841cb87fe) (w 0x12dc33683010473 0x15740bc84950c1e 0x159c2b88573035a 0x1aac42785a70a76)))) (q (q (q (w 0x19dc33c86c50d12 0x133c4e384790a32 0x21242d042ab8736 0x60401481a8855b) (w 0x21bc2c5827504ee 0xb643bb823d0ac2 0x1e1c3aa85b90e66 0x263a048c0911356)) (q (w 0x135400c83cf0792 0x12dc25e837307f6 0x1b6c34486470caa 0x72c33b866f0cf2) (w 0x11fa00cc30508f2 0x19e433441a991aa 0xcf608484428397 0x15e41a4c3c50ac1))) (q (q (w 0x145c0af435b8122 0x2144427436f8896 0x145c4e343c99066 0x140c0288354879f) (w 0x1af42d044eb8a0a 0x1b3c2a286d1099a 0x7640c585c1044e 0x18d4336869d0a36)) (q (w 0xe441ce82f10dc2 0x1e3400c838f072a 0x1df4275836f092a 0x1e143aa87530ef6) (w 0x112c21584f30f0e 0x112c36985c08033 0x1e2433f878c83b3 0xaac1cd83ce86df)))))) (q (q (q (q (q (w 0x16ec42b42ab899e 0xaae18282ab12e6 0x1a021c8c3f70d09 0x8a425b847f10a6) (w 0x23e42a1817f099a 0xf0a1cac7890f0e 0x124c17280ef011a 0x1ddc3798161052e)) (q (w 0x215c47582d90822 0x1df418287330f1a 0x87c0c543cf8f12 0x23ac26686610a86) (w 0x193c33c8689096e 0xe3c370806306ee 0x12541e78955077e 0x1df42758733060a))) (q (q (w 0x1e1c3aa846f08e2 0x140a1e7c7890f22 0xaac1e484950666 0x6406c42ab860a) (w 0x159c1f082f70a96 0xc142be87930afe 0x79c11440198efa 0xccc21c834d0236)) (q (w 0x36639985050a06 0xe5411382210315 0x1e0439980d9092a 0x25541c783c10032) (w 0x1df418282ab0f1a 0x1e143aa87530ef6 0x1e0c35387890f0e 0xfd42be8793079e)))) (q (q (q (w 0x159c2bf83f307f2 0x1e442e7877f0692 0xd6c036809105ee 0x1afc36081d88033) (w 0x3663c4878d109e 0x19840d882750501 0x13342a181e30316 0x1b142d285a104fa)) (q (w 0x140c33b85550cf2 0xe3c1bd84790a0e 0x1e0422580d912aa 0x1e0c353801908e6) (w 0xfe41fa8793079e 0x159c2bf83f30afa 0x1e1c3aa877f0692 0xd6c3c885cf05ee))) (q (q (w 0x6642a806d0122 0x173424783f10921 0x3661b1848e8123 0x20ca08dc30506e5) (w 0x11bc2e741d9860a 0x886238894483cf 0x642c9849b12d1 0x89e2c985ce8033)) (q (w 0x12e2114c16311d5 0xa644754281831a 0xfea155c8bd0eee 0x1b821a6c5a7114e) (w 0xa413a435b82c6 0x2ec435437b84ee 0x31419a8436872b 0xfec200840f0246))))) (q (q (q (q (w 0x1a1c354865b0cce 0x1e34204879106de 0x1e1c3c287530ef6 0xb643c48305078e) (w 0xae40278354866b 0xe5425e436f8a0e 0x19e432d86890802 0xe56326864f0d52)) (q (w 0xddc1e0c0630dc1 0x16ca1e4c38f077e 0xf244aa83cf8532 0xb643bb8335072a) (w 0x1df439988eb060a 0x157c24a85cf08e2 0x1e241e3806d078a 0xbec1f783eb0f02))) (q (q (w 0xcd63bf80190f0e 0x127204ec09d049d 0x5c40d3424f82ee 0xe562588586834f) (w 0x12821fbc4b10b11 0x5d4121440982ee 0x75e0b981d68487 0x21ba207c4b10b09)) (q (w 0x12c42c544398962 0x127625684ec8923 0x14c2250c4ad09e1 0x12b427744ed895e) (w 0x13c62cb88e089df 0x24f2198c4b10661 0x5dc24f451b82ee 0x14762ca898a893f)))) (q (q (q (w 0x23aa291c3f512dd 0xba41a2452585b6 0xd0e1748342868b 0x13721a0c2e90681) (w 0x12a42ba44dd894a 0x5b60b682308a4f 0xf4a0b4c1690321 0x5ac0e3419185d6)) (q (w 0x8c6173830e838f 0x1262186c2e70619 0x32c4d4416f82de 0xf4e239885c861f) (w 0x1e5224cc58d116d 0xba44d045318516 0x157639888e68a8b 0x26322bac2e9131d))) (q (q (w 0x1764001457785d6 0x15f62ed80028af3 0xa2bfc5d50005 0x17a400f40038bae) (w 0x7e2f3801e8b0b 0x5e22c3c60902f1 0x18340bc45898c16 0x5e630781788b17)) (q (w 0x7822ddc61b03c1 0x18cc17841e18c3a 0x1756320832085e3 0x17e2190c63f0641) (w 0x1b442dd45d78da2 0x161636085848b77 0x17c22eac6a90ba9 0x19e42fd45d98cf2))))))) (q (q (q (q (q (q (w 0x179e31785f28bb7 0x7822f4c62f0bf9 0x1b2431c41e18c5e 0x17ce36486128be3) (w 0x16222bfc6cb0afd 0x1b2c17845898d96 0x162e35c858a85e3 0x15e2001c69f0005)) (q (w 0x19b411c45798cda 0x17e631286188473 0x422bec6250af9 0x5dc008417182e2) (w 0x5ce0b9801082ef 0x420bac1750021 0x1cc4008417d82fa 0x17f63b480108bf7))) (q (q (w 0x42304c76f0021 0x1c44008460b8eda 0x183e3b880108c1b 0x42309c76b0021) (w 0x240c540118dbe 0x36006818a8013 0x5ba007c00f0315 0x10220b7c4a305da)) (q (w 0x12c4291418b8956 0xbec1ea833485db 0xcd642a87870032 0x102617b81e70cf9) (w 0xcd2251c2fd0709 0xcd642a80190812 0x7940074409844e 0x6dc0d3827704aa)))) (q (q (q (w 0x2a4189855f0996 0xbdc1ee8007014a 0x11c4237802d06aa 0x164c28180510812) (w 0x6419a849b119a 0x46a0d3c78700da 0x235c324411b8676 0xecc08d877c866b)) (q (w 0x13bc2a44409871e 0x148e48a81ed02fe 0x240ba461992aa 0x7940eb461b801a) (w 0x75e00580a70572 0xff230ec5790c45 0x18962d28623914e 0xde2317c2c10f25))) (q (q (w 0xfb44c14633915a 0x157c1f785648c6b 0x1c4a31fc3c50c73 0x1df4222846b1336) (w 0x11bc3c0873308e2 0x15940eb83dc88d7 0x93c31f81d7878a 0x69c438846f0b9a)) (q (w 0xe1402583588c7f 0x89c31f46418716 0x15240f689148c8f 0x225c21a464d8a82) (w 0x195617e82a48c9f 0x10d421b844f0aed 0x266c34b8994889f 0x11a431a8713092a))))) (q (q (q (q (w 0x113a2bbc33b088a 0xc1c17f8065024a 0x124a227c37306ea 0x113c1c7839f06b6) (w 0x265434c888f0396 0xf144758639092a 0x15dc19d87530f0a 0x18fc2c9878d0e66)) (q (w 0x1df43bf878705f6 0x191c237878108e2 0xd221adc1a70f16 0x10d22bbc3ed07ea) (w 0xae407882bf1366 0x235c34984fd038a 0xefc1e083748c6b 0x18c09443c1871e))) (q (q (w 0x1b8405d866981ea 0x56c0b1827b0e26 0x193424984bf0256 0x18d430086490782) (w 0xb6431c8777092a 0x1ccc2c983c511d6 0x19b62dc878b0676 0x19b233bc4511335)) (q (w 0x18fc2c9835b0aee 0x11c43be878705f6 0x69c323846f0f02 0xfcc1a4435b9356) (w 0x1e1c17d835b07d6 0x1c4a1a4c63f0b26 0x11ac227867702b2 0x265432486990396)))) (q (q (q (w 0x75c47584950c6a 0xbdc3a98785078a 0xcec399877f0856 0x164c3c584710efa) (w 0x69c32383490c7e 0x158405283dc82b3 0x137c25f82ed04f6 0x19a2176c593133a)) (q (w 0x1bcc38986e1017e 0x4ac4da815b02c6 0x18d430082ed0926 0x23ac16c84950eee) (w 0x164c3c383c503ae 0x1dfc2dc842b0c7e 0x69c3c5833b0e66 0x1df40ac878d076e))) (q (q (w 0xd2417b864708e2 0xbb6248856082b3 0x1a640e58677135d 0x23ac24a833b132a) (w 0x11c40eb877d0e66 0xbdc31f85930c8e 0x1e343c5842b0692 0x249c2df41a7834e)) (q (w 0xbb21adc53903af 0xa5c47f82bb07ba 0x24067444f8852 0x87c13b857b001e) (w 0x108c14c85b1044a 0x1ddc22784df132e 0x1ccc1e288eb05b2 0x113e31f85930f0e)))))) (q (q (q (q (q (w 0x34007800911dd 0x12fe1e3856088d7 0x5640d383b7089d 0x10ac1a482f70b72) (w 0x7ac0de846a82b3 0x5660ac89aa834f 0x191a1a4c69309ed 0x5660ac878108de)) (q (w 0x113e07883c70879 0x15de004800d11dd 0x1bca2bdc8b50b81 0xc241bb4635852e) (w 0x22d4341430980c2 0x191e44b84328c7f 0x19a621988d907f9 0x19b61e68411017e))) (q (q (w 0xdca33cc9bd0865 0x143419d85bd1196 0x1b3444986788cfb 0x125428584ea8cf3) (w 0x1ac4366854d0b7a 0x1a0621986651126 0x1702312c0c30c49 0x1dfc1e685690cf2)) (q (w 0x119c3c984450f22 0x116c3c084690e26 0x5643c7878705f6 0xcec1a4864888cf) (w 0x1e2c24b850d0236 0xd263c0877d09d6 0x16ca234c591117d 0xbec1fa83f10556)))) (q (q (q (w 0x119c23484670f0e 0x62c32a867c8557 0x1e442b487870f16 0x16f2233c78d0f1e) (w 0x22d4218854d09ea 0x1956444837889eb 0x18b636c862d05b9 0x12c00283150715)) (q (w 0x21841b9467986b2 0x230c389467d8a6a 0x1a0439980f50d0b 0xf3421585cf08e2) (w 0x1a1e0ac878f0ad2 0x1a1234bc15b11d5 0x1e443c9868708a2 0x1a1e07a866c8d0b))) (q (q (w 0x1a12301c6030251 0x13b2342c77f1302 0x140c284869d83d2 0x1e2422884668d3f) (w 0xebc46183490e26 0x10ac3c789810f26 0x1df41c7818b0f1a 0x123424984710efe)) (q (w 0xd2634281590556 0x3d433684511355 0x1c4c4da86f30e66 0x235c21b43af8d2e) (w 0x1c4c32b80f508cf 0xcec05f815b07fa 0x1ccc47583cd0822 0x173c238877f0efa))))) (q (q (q (q (w 0x5643c789b50de6 0x1a143c587910692 0x19b601687888693 0xff21d7c3af0efd) (w 0xebc3c746858186 0x173424683af82b2 0xd263c882ab0692 0x1a5e2b4850d1371)) (q (w 0x213c24a84cd0cd9 0x248435d854d0b42 0xff42b48657114a 0x1ccc4c080bf0f26) (w 0x1dfc0ac878f08e2 0x1aa601281708cdb 0x100c3c6866d0b9d 0x1dfc1e6841d0de6))) (q (q (w 0x5643c7878705f6 0x1892336c3490f22 0x2fc3994625850e 0x213c35d88a507fa) (w 0x18943bb85970f12 0xf344d5878d0ad2 0x1bcc20187910cda 0xbec1a4877f083a)) (q (w 0xd260ac878f0f0e 0x11442efc5df0b49 0x8942bb466d8ad2 0xaf415d88ff05ca) (w 0x15de2e68787052e 0x3ec18382ff0ae9 0x222409483c90782 0xff432f865b0bc6)))) (q (q (q (w 0x1bcc20880bf026a 0x23ac16c87770aee 0x18c3bf87530f0a 0x3ee39983bf0dc2) (w 0x3ea1e0c2390d19 0x124c3be877f079a 0xbec1f08221091a 0x1e3c3c882ab0f0e)) (q (w 0x273a07dc34902b2 0x9dc13a802d044a 0x125413e84cd05ca 0x15342d285a1045e) (w 0x229449086bb0aa2 0xff43bb85690cae 0x260405f82d90f26 0x100c2e784710e66))) (q (q (w 0x5643c7877f079a 0x9f432c84ea8aeb 0x1aec20485a50f16 0xfec32d88a51112) (w 0x165c24f8789060a 0x10ac3c386250eee 0x26aa204c3b30efa 0x15d404884090ad2)) (q (w 0xf3420e86f30806 0x1e3c3c382fb0efe 0x1e4407d88eb02b2 0x114434340918692) (w 0xd2605f83fc81f7 0x1cca204c5970b9d 0x24fc32d43c98792 0xc1424b83fb09ee))))))))) (q (q (q (q (q (q (q (q (w 0x2422bac3cd0676 0x1232048c791075e 0x1a5c3c643af88de 0x1e2c28589308aef) (w 0x165c24f85771372 0x11bc3c385690b9e 0x1bcc208838f117e 0xf0c3bf89ab136a)) (q (w 0x1e3c1d782290916 0x189623782ab02b2 0xc14427885106e5 0x196420487888cb3) (w 0x1ddc21d83330efa 0x165c2bb4659917a 0x19641e9878b0b9e 0x22f43bb878d0ad2))) (q (q (w 0x1e3c24789ab071e 0xfac3bf840302b2 0x11bc3c382fb0c4a 0xe7c32c45778556) (w 0x24244ca46598efa 0x1a1e2b48497109e 0x1e242cb83110549 0xf4c3c5818b0d0e)) (q (w 0x1e3c3c385690cb2 0x10ec199878d0f22 0x23bc31788bd0eee 0x15dc11481070dc2) (w 0x10f4292804f0ef2 0x100c1f5877f0876 0x1e1c17d81590c4a 0x1e0423787910556)))) (q (q (q (w 0x2fc46442a58122 0xccc1b987330c96 0x22241e443118876 0xc441e383fb0cb6) (w 0x1bcc3bf8411060a 0x122c3be89b5071e 0x10243c48221075e 0xc42110c8bf08de)) (q (w 0xe3c1d9877d060a 0x22fc2048789091e 0x18c451431188de 0x16443343af860a) (w 0x178c450812907fe 0x125c27b869b0d2a 0xf4c4aa878b0a16 0x1ccc05f83af0efa))) (q (q (w 0x4ac11484890dc2 0x1bcc19980f10622 0x10743bf843b087a 0x1e24110840307d6) (w 0xbec15288bf0812 0x1e3c3c882ab0f0e 0x2443c0846f02b2 0x8861c7848e8123)) (q (w 0xa9628c851710b1 0xc4617281eb0455 0x69a1d7c51510b1 0x16d42d982e50b06) (w 0x23ac16c87770532 0x14d20d3c7330f0e 0x17340d343c98a1a 0x24420d82ab091a))))) (q (q (q (q (w 0x1a020d3c78705f6 0x16cc22880f50ace 0x23ac0ad82990e26 0x1e0445f85910e66) (w 0xf4e1e6877e8557 0x106c0ac878f0556 0x2440d3878705f6 0x16041e742ab8f02)) (q (w 0x233c155879311d6 0x16443c382fb0836 0x4a2155c091117e 0x1c4c07a86770cc6) (w 0x23ac05f806302b6 0x4ac3be877f0e66 0x8a437089b50de6 0x24445f8591119e))) (q (q (w 0xaac3c58781034e 0x22fc2c881e71356 0xd3c34f40918122 0x79e18284b6834f) (w 0x8a607a84510865 0x1992155c2590729 0xaac2e543958d62 0x10763c3846a8557)) (q (w 0xf1c28183330861 0x109228cc0190936 0x6b42d1452585ee 0x16f20d6c4d90a76) (w 0xbcc27545778a1a 0x151c19685428b03 0x126c2c085188b07 0x126c28145198856)))) (q (q (q (w 0x10400a857c8b03 0x644329837706e6 0x561fd83ff0132 0x1e1c17d83d50031) (w 0xdcc02083448133 0x1774347404186ee 0x1704440847a8323 0xf562b48576868b)) (q (w 0xc9e26583270989 0xf7a271c4e308f5 0x2042bbc43f014e 0x11bc17b845d0696) (w 0x172e18283fa8103 0x3ba312c5931085 0x14d208cc0ed0232 0x13aa1c9c3930a2e))) (q (q (w 0x15dc21d4653926a 0xaae29482aa8aef 0x29c32cc357087d 0x198e4c883df0016) (w 0x19962ca823d04e9 0x3b4077809b0171 0x1a0622a847c8137 0x140c284836d0d39)) (q (w 0x190e32187dc8d1b 0x14e21e0c3c109b9 0x272423e468f90c2 0xf4406284008d2f) (w 0x130c192802c87a3 0xc9622a8696805b 0x18560b485790c29 0x194033857d0c89)))))) (q (q (q (q (q (w 0xc141e883770082 0x19611d827a8083 0xfda033c2930b65 0x13944e543d184b2) (w 0xbdc04846978b1e 0x24d4281469d85ea 0x11ec44a84348d3f 0x172e1e685ca8d57)) (q (w 0x1a62016c49b0059 0xda417d46b9910e 0x196c42d893286d3 0x16043c4830507f6) (w 0x1b404c83c70696 0xf2204cc7810032 0x18c40b7434b8736 0xf2611e89d082df))) (q (q (w 0xfec21883330945 0x15da251c8a51126 0x69e0d3868d05ee 0x8c2318c1bd0939) (w 0x15f42a2863d05de 0x10cc00d8043012e 0xbbe1fe83fb0862 0x151627384df11e9)) (q (w 0x11f231ec40d0d09 0x69a342c3a90292 0x6c11841a7869e 0xbba00dc3fd07f6) (w 0x12cc34f4231879a 0x212423d42ef8666 0xbc6178863a8d1b 0x1682142c2850549)))) (q (q (q (w 0xf34251463b922e 0x8c417784308947 0x224c45284f3079a 0x8e435b85268463) (w 0x149e2ce853485df 0x24b200cc3eb0031 0x89420e43ad875a 0x14961798524844b)) (q (w 0x148a00cc0190849 0x23c212c95506ce 0x198627086608a47 0x9da34fc2410571) (w 0x1ade11e85610872 0x19ba310c62102d9 0x11fa118c47b0462 0x193235fc5351346))) (q (q (w 0xbf41a384b7099a 0xd1e239838b0712 0x135c156c2ad08fd 0x17c400d43a5874a) (w 0x261c35a401b8fba 0xaae17b82aa8be3 0x14ea326c4730b9d 0x1b061d4897b1346)) (q (w 0xfea364c3cd07f9 0x133c29d46cb879a 0x255c22e85768d9f 0x87e10f82248da3) (w 0x1072112c8a10691 0x6f40f583498576 0x1fc10446db85ca 0xc0430f83770baa))))) (q (q (q (q (w 0x15b42b782a50b12 0x77c3a9877b0f0a 0x77e2f085350a76 0x82622a89c908f5) (w 0x14ea2b6c5a90b9d 0xaf41a445d5938a 0x13940ef87888c3f 0x234416d861f0356)) (q (w 0x1c4c22a85c10cde 0x19d433888b5057e 0xe6c36d812b08fe 0x57c3bf41df899a) (w 0x77c3c785190f12 0x224c3a9877b0f0a 0xd2c3c583930cde 0x1c4c22a85350a16))) (q (q (w 0x11fc33a85e1057e 0x13343be839b0256 0x57e20185ad0db6 0x1e3c27280410f11) (w 0x1dfc39980990c3e 0xd2c1c9878b02be 0x19d446888a50bc2 0x1df41cd847f0cde)) (q (w 0xcbc26687530ef6 0x100c2d686db0256 0x2661e2878e8083 0x6dc1148275079a) (w 0x224c15f861f0e26 0x7343bb847b0cde 0x1dfc399878105b2 0x1b6c095804108e6)))) (q (q (q (w 0x1e342d685a90ada 0x10620187830f26 0x15a43c580190f1d 0x22d42e185c10a1a) (w 0x1c4c22a847b0ce2 0x6fc172812b057e 0x1e343c884a1037a 0xcbc20187830f26)) (q (w 0xfcc1fb40418082 0x1dda0e6c5b102bf 0x1ccc1e282d904ea 0xd2e20e81b103bf) (w 0x1ddc1c9c5910b9d 0xd1228cc73305b2 0x16a6389856d88aa 0xd122d6c12b057e))) (q (q (w 0xd2a0a4c4550292 0x22fa36dc2e503d6 0x1b6c1fb46df8532 0x100c3c982bb0b5a) (w 0x17342d883f30ace 0x1043c185190dbe 0x1b8411183488a33 0xafc38981490db7)) (q (w 0x7ac3c787118ad2 0x1c460f587108e63 0x115437083a90ba9 0xafc20e87130446) (w 0x164c3c484cf0576 0x7ac10087110f1e 0x1c464dd847a8bab 0x17542e74755910e))))))) (q (q (q (q (q (q (w 0x169a3b4c40305ca 0x1ddc2678317050a 0x164c2ca87890032 0x170c286878b0b9e) (w 0x19c433988b5107a 0x15c422a878f08f6 0x16b438985690ae6 0x1e143b4812b057e)) (q (w 0x100c3c187530ef6 0x114c2e040198f22 0x16940d68289054a 0x19cc2f088b5107a) (w 0xea44bd86750ce2 0x55c0aa86e10de6 0xe943a9877b0f0a 0x15a42d4812b0ad2))) (q (q (w 0xe042c041578256 0xb62e68625005a 0x7ac2e682bb0695 0x1e0c20187910e62) (w 0x63424a84b8835b 0xa161e281df0abe 0x1e2c0168789099e 0x22d42e1850b0a1a)) (q (w 0x11ec33786711072 0x159c2b484550f1e 0x4ac15f85ad0e26 0x642e681ad05ca) (w 0x1e4420187830f1a 0x133c11387888033 0x169c3aa86c4805b 0x1154016827d0806)))) (q (q (q (w 0x6b62b485de805b 0x11540d6802d0f1d 0x9f420182bf0e26 0xf1425f801a805b) (w 0x14e41cd83a10efe 0x159c2b98571054a 0x169426784d909ae 0x22942f0883d0b4e)) (q (w 0x1e1433786750ce6 0x6e2e687530ef6 0xd2e2e185330b4d 0x1e3c45a883d0036) (w 0x1c440d686710ce6 0x9f415f871308aa 0x14643c88019005a 0x1e0c3c9878d0082))) (q (q (w 0x6f425040198806 0x15c4152402d865e 0x22d449740418ae6 0x15a40ab85bc8703) (w 0x136414685a682af 0x4e431a87768743 0x77c3c743a585b2 0x16dc3c885d50ad2)) (q (w 0xaec20e81bd0362 0xf162b382e503d6 0x7ac2db81bd0691 0xf142e0445385ca) (w 0x1b6a1e2c671116a 0x7ac1e284790752 0x114c3c843c585ca 0x14ec2e0859d0ace))))) (q (q (q (q (w 0x19d433885e1116a 0x4cc37083a908fa 0xafc20e87130446 0x7ac10087330576) (w 0x1e344d883c505ca 0x8c40d38780878b 0x140c19981d90efa 0x146c3c787890efe)) (q (w 0x16cc2e6858d0b1e 0x1e343a9877b0f0e 0x76623d866f11a2 0x135c0cd82850f11) (w 0x6ac2ca804103be 0x1ccc16c861f0eee 0x159c3a9877b0f0a 0x7643c881570f1e))) (q (q (w 0x159c285850d0f16 0x20e445a85ad0b86 0x1e3423d866f0ce2 0x1e0c00c83c50256) (w 0x10343bf41578f26 0xea4370815d0de6 0x11a42d941d988fa 0x7620efc5c10ace)) (q (w 0x4ac0ef86d7110e 0x170402085c283b3 0x11f40d58671116a 0x57437083a90c3e) (w 0x1e4420a84170de6 0x1dec3c2815703b2 0xf14095878d0ea6 0x663c987830032)))) (q (q (q (w 0x620abc5910b69 0x663c187931362 0x1e243c7801b044d 0x169c2d284cf0ad2) (w 0xd2a00dc673107a 0x19cc00d88b5107a 0xe94399401b8ce2 0x1b7c3c8801b08f6)) (q (w 0x6e3c689b104fa 0x1bcc0ecc297117d 0x6c36f8791082e 0x663c987830032) (w 0x6e01480a502e1 0xdda0efc5610f55 0x105c3d6423191a2 0x135c26c82a4850b))) (q (q (w 0x159c2b481de8697 0xe96206879a83bf 0x1e8c007800d1155 0x10562b4854c878b) (w 0xf12229c44d133d 0x11cc4c243c58012 0x11e603781fc88d3 0x7ea26cc21b03f5)) (q (w 0xf3446d4503841e 0xfc44a745198d96 0x14ce2b487aa8a37 0x160612785630b31) (w 0x22122cec6230b4d 0x150c3d445a9914a 0xc1431985ca8b5b 0x14141b383548bab)))))) (q (q (q (q (q (w 0x86c48043558a12 0x234408d80148c47 0x1e8c1e24015914a 0xf162e684a28237) (w 0x213a251c07103f9 0x65c0fc4625907a 0xaf415d811a8c6b 0x1d41ba87988ceb)) (q (w 0x12044a446db80b2 0x1a4429d44818752 0x23e2348c4cf09fa 0x153a36fc17f041e) (w 0xfc421e47118d5e 0x93416943f185f6 0x9ac15c473183d6 0x1da605181748eab))) (q (q (w 0x110c21f83ed06d1 0x1dae101817886d3 0x9e21f8c98907e1 0x5c40ff476d8342) (w 0xaec121476f82e6 0xc8c1b442438572 0x13f2191c38d0712 0x23f44084771927e)) (q (w 0xb9c178830c8f2b 0xc36349868285e3 0xf42349c4bd09fa 0x7bc27647dd8b8e) (w 0x9401384ca9067 0x210e1fb85b0907f 0xcf41ef83ed087d 0x4460888948867b)))) (q (q (q (w 0x16fa422c9170b7d 0x15448d48498a1a 0x2bc089485180a6 0xd9c284485381ee) (w 0xe7c29d48558a0a 0x1afe1cd86be90b3 0x1ee439b813d0dc9 0x217e16c874a90bb)) (q (w 0xdd2290c5210a09 0x20cc28248678736 0xb4421a483390aa 0x15e430b42d1889a) (w 0xa6421c4579838e 0x165431c855f04ea 0x185e3d7882f047a 0x203c00680090c11))) (q (q (w 0x844105800890d7 0x844105861a90df 0x21fe3a2800e90e3 0x34004817303f1) (w 0x2216006800902e2 0x242fd48918e8a 0x225643f8745001a 0x1ea2451c11b05b2)) (q (w 0x229e1c7839f0a8e 0xcd621a833506e9 0x21fc08d82d91121 0x267a43fc11b05b2) (w 0x11c35448918816 0x21fa354c1fb03f2 0xa9c1508297057a 0x22b615e841c90ff))))) (q (q (q (q (w 0xcd20ecc87f03b1 0x3c2fd43358676 0xb643a2886f001a 0xa8414b820b0236) (w 0xa5c45f81d9054e 0x76600788848237 0x21b4150c2d705a9 0x1144316894885ab)) (q (w 0x7ac44a462d828e 0xe8c286816e90db 0x14dc18c891f0ae2 0x12ec25c85a30a76) (w 0x18ac41c883d0bc2 0x51c16e86270c52 0x1ce42dc82c70e1e 0x1d1c267818d0e86))) (q (q (w 0x22540e481f90342 0x25220b7c2070e9e 0x1ada18cc33b0c9e 0x14141b7893505ee) (w 0x1cfc22883190e92 0xae40788107014e 0x17ec16381ef0e1e 0x1b74038806b0e76)) (q (w 0x6840cf81fb02de 0x1d4444a81c903f2 0x1d2c0f788f882df 0x97c13382c902de) (w 0x21b40fc81a104ca 0x22540e4874504fa 0xdbe42285a282df 0xa44475816f0e6d)))) (q (q (q (w 0x46c16a829b053e 0x18a6007875c82df 0x1ef40e481cf0012 0x2400686288c57) (w 0x83c35446298f7a 0x21b616486288d6f 0xa4414d816f05ae 0xdba43fc11b05aa)) (q (w 0x1f0a442c50d099e 0x1ef42b488850dbe 0x22de16b87bf0f8e 0x10e62af86390871) (w 0x13cc12788b70f8a 0x22de16b87c904fa 0x11442b3864f0b81 0x29c3db85610c9f))) (q (q (w 0x1aa41998935020e 0x22dc3e088c70a0a 0x97c13382b901e2 0x7e416b87c90342) (w 0x7ac16381ef0e2e 0xb5c315862910fe 0xa4414f829b02de 0x46e08d88eb05aa)) (q (w 0x150c2a4836b1229 0xa7e34685a482df 0x132a346c40b0f69 0xc143da487f8b2e) (w 0x6cc0fc48b78f7e 0xf3444848bd8372 0x14ae29586de9123 0x230e0dc81b303ed)))))))) (q (q (q (q (q (q (q (w 0x2326225844d0e59 0x1522465c19f03fd 0xe740d448cd92e2 0x23661d4884a91ab) (w 0xd2c2d6414f829e 0x8e43b5434b8a16 0xe8426b894b0b5b 0xb461cd82d08743)) (q (w 0x19f226bc6b909f9 0x1954333467d8a1a 0x1ae61ce847e8cab 0x232438e84550ff1) (w 0x1e44336878e8ed7 0x19a2464c7130f26 0x1b22334c451079a 0x23441904847908e))) (q (q (w 0xe6401b84d506ee 0xe6632a84348643 0x46c26ac75905c9 0xb9416a47598dea) (w 0xaec44a48db8236 0x1bbc46d82110416 0x1d6246dc2d5117e 0x1d6616a88db05b2)) (q (w 0x22ae45582d90bf5 0x12fa1aac1d106a9 0x131c2cc44bf8ace 0xbd423645998316) (w 0x1dac40348db85e6 0x1d0416c879e8ed7 0x1ea642f87a8900f 0xf1c1ed82290f39)))) (q (q (q (w 0x74445e485f85b2 0x15842c982e5049e 0x159c373885f0ac6 0x22d449785c10f56) (w 0x11ec33786711126 0x2c00388bf082e 0x4b415e82bb1146 0xb043d784550eb2)) (q (w 0xb5415f82d90e2a 0x239e15482e491c3 0x160405583f90921 0xfe6003859301a6) (w 0xbf405f84111151 0x15a42c084c70f36 0xfe4207818b0f56 0xb643d687af01ae))) (q (q (w 0x4a408880e287f3 0x1ea42f185e7116a 0xff42a1865f0cae 0x25d405f8411122a) (w 0x1641fc83c70f36 0x7f43d382b50562 0x22fc2e688c5117a 0x4b416087af01ae)) (q (w 0x9f43ac82bf0e2a 0x1e7c17281bf0366 0xb6447387ad11c2 0xb5415e82bb1146) (w 0x217c29985a48223 0x195c45288d70d76 0xfe616c83c707fa 0x11443ce846f08c9))))) (q (q (q (q (w 0x9043d5440f888a 0x103c2ef81ad03be 0xb6405f841107f2 0xb9413e81110f36) (w 0x1c543d688e10f3e 0xafc3ac82d90f5e 0xaec45188e70582 0x1cf2088c2d5057a)) (q (w 0x20f42d282418822 0x1ea428685bf0da6 0x22f40e8874902de 0xa1c3a8874d123e) (w 0xfe60df87350e9e 0x241c262849509f1 0x16fc3a386cd0b26 0x124a207c50d110a))) (q (q (w 0x25e423a83bb11b6 0xe0c1ed80770626 0x164c2e784c90ac2 0x1672189c00b000e) (w 0xf1c39e80c30822 0x93c3a38563099e 0x1ea420785670626 0x7140e8874902de)) (q (w 0x1d4415f88bd03fa 0x6cc39a874f050e 0x4441fc86e7037e 0xb0415d88a311ce) (w 0x22fc3ac82d5057a 0xb54172800b000e 0x84415d88a28223 0xb5408883138416)))) (q (q (q (w 0x10443cd4111917e 0xf6e15d82d48777 0x20f42e1834b0b4d 0x15cc3388673116a) (w 0x115414f847b0ae2 0x1e843ab8797082e 0x7e40e8816e8697 0x14d419b83a0898f)) (q (w 0x178441e86db0743 0x1b3436a86d311a2 0x14343d087570f2e 0x1b8c03a8799073e) (w 0x14ce2b9857100de 0x111422888790f39 0x14cc2ef45938f46 0x1e9c2c983bb1292))) (q (q (w 0x7440e782b502e6 0x4443ac88bd03fa 0x1eb415f871504fa 0x6fc26387a911ce) (w 0xb5415e86750366 0xd2c3cf88bf0b72 0x239c0df812d0f5a 0x9f415f86750e2a)) (q (w 0x135416c82d50eb2 0x1eba1a5c2d905aa 0xb6416a834b0582 0x82c10888a28697) (w 0xb5445f83db0696 0xb5418988be8697 0x20fc0d181fc8627 0x22540ca84788777)))))) (q (q (q (q (q (w 0xf6e0e481cf02e6 0x7e4037806b02e1 0x18d21edc3db03f6 0x12043a3874910d2) (w 0x50420b845511b2 0x20f41d0837488f3 0x1b5436988d10bc2 0xe861cf850d0d9a)) (q (w 0x111422888790e7d 0x149c1d044818e8a 0x15c42b9873b073e 0x7f4207805900ea) (w 0x14343a187390e5e 0x12044a486d50bc2 0x73c0b982b50e92 0x1d4413e81c503a2))) (q (q (w 0x11e43a081f90e9e 0x6fc0d9875104fa 0xf6c36e440f8e9e 0xfe426387a9081e) (w 0x1c3c47381b3037e 0xafc16082bb112a 0xd2c18982e5057a 0x22fc3ac82d50222)) (q (w 0x65403781f68223 0xa40fe43f98426 0xdac198440f8046 0x16d42a185b10386) (w 0x173414e84e70326 0x7e40f488948663 0x1da20f4c53f0662 0x9e413a8331881e)))) (q (q (q (w 0x83c44a436b8b9a 0x193c39f4479842a 0x1c3c3a881070ac2 0xb2407886a9014e) (w 0x8f415c81eb058e 0x6d2240c745093e 0x6d62d885b3065e 0xfdc1f982f5046d)) (q (w 0x10641524237836a 0x1cf226ac28d0512 0x96423c45278816 0x11f2299c2db11d6) (w 0x133c29b453f8736 0x15562aa89348b27 0x1cca2cec3cd0e79 0x164416a464f88f2))) (q (q (w 0x7a42a446738582 0x8540c985cf0a86 0x19cc27382a111d6 0xb0439b41e985b6) (w 0x103439e41e983d2 0xb140f488948543 0xb6e14e815683d3 0x10d2339c5630e99)) (q (w 0x22d432b46db8676 0x1e8e082843c8eb3 0x1d3a42fc34f0711 0x21a6201840b0b6a) (w 0x1e0a43cc29904e9 0x46c07446a78d4e 0x236e208877e91b3 0x1ddc37985910f22))))) (q (q (q (q (w 0x1eb420886f48eef 0x1cf4208874e91c3 0x23d619684a091df 0x1bfa484c29902ad) (w 0x201237fc40b0822 0x1bfe37f870b081a 0x1bee3ed84170df5 0xd6a385c4110f8d)) (q (w 0xbdc1e149178a1a 0xd8c33143c385ea 0x1f9a331c4870aee 0x16fa37dc6ff0df6) (w 0x18fc25c46ad8d5a 0x246e12785648c7f 0x2252024c04903f1 0x1a343e349278326))) (q (q (w 0x149c3a7492d8b22 0xea434049318b22 0x5740aa86dd0e1e 0x74c43a46818256) (w 0x12602481fc83a7 0xa8e15482a31129 0xf3436485f10aa5 0x6f40db81fc90eb)) (q (w 0xbcc1ac88369267 0x20de2c6856486b3 0x1d2249ec4e702dd 0xc144cc494585b2) (w 0x100c2da86fa929f 0x93c0cb81d892a3 0x10f43b541978956 0xbfc1e04955888a)))) (q (q (q (w 0x1d0217fc4a505ce 0x4ee09d86dd02a6 0x1f720a9c4ab093d 0x12bc29743c187ea) (w 0x14be09d885c893f 0xf3a30dc00f0c35 0x61c29543cf8b22 0xf262ca83c88a57)) (q (w 0x15e2177c4a905dd 0x23f40da416b82d6 0x12a60bf893c836b 0xa9217fc30505fd) (w 0x129c02042a5894e 0xc8e23983228083 0x1b42190c3010641 0x121433144a78836))) (q (q (w 0x34400380d28af3 0x34e0c386de81a3 0x18b20d3c473034d 0x1064190462d840e) (w 0x106623784a68643 0x91c0b680430c39 0x10cc21880970182 0xf3436485530a9a)) (q (w 0xaec24840c1892e 0x156449a416d8582 0x12442af44318982 0xf3422944a78c72) (w 0x18418383768983 0xc1e222843c80c3 0x12b40f781d90839 0x7622acc5490a8e))))))) (q (q (q (q (q (w 0xf3a30ec295051e 0xbcc48a466392ae 0xbe425784ea8da3 0xa54147841c85f3) (w 0x12b4257854289d7 0xee61dc80908dbf 0x34a3eec08b0a8d 0x21760f781e5113a)) (q (w 0x22760d0819311f1 0x13ba48ac4850b9d 0x165448a44ef8da2 0x24f624185ce8da3) (w 0x25224b4c8d50dc9 0x25ce338896f916a 0x260e2c881a10369 0x1aa24c2c19b0369))) (q (q (w 0xc9c250404d809a 0xe6c0d44327898a 0x12862d483fe8353 0x253a2d4c305099e) (w 0x58c36e498b8736 0x26361cd839f0e82 0x522110c4450441 0xe8c2d6498f8ad2)) (q (w 0x15c402085350a6e 0x133c35086bb109e 0x264e239873e8b5b 0x45a0c8c19109b9) (w 0x1134355499790a2 0x1d403985fa8d57 0x24a603a8928933b 0x1d1a3b6c5970ed9)))) (q (q (q (w 0x267e17e830509e2 0x133426785b10e9d 0x141442a84ec9343 0x1dbe007876e89db) (w 0x82c108886f001a 0x3400785fc90ab 0x21be108820b10de 0x24006800f0c1d)) (q (w 0xa3c14c89a39022 0x1f6a105c1b90416 0x26a640187eb0d92 0x1fa24d5c33b086d) (w 0x9ca4d6c7e50ad2 0x7640c981f90562 0x1b7c17082bd0576 0xecc29149b18432))) (q (q (w 0x1b7c0b1807708e2 0x23c2291c0070432 0x241c04f84f90ac6 0x5b420186cd01d6) (w 0x142c17b82090b86 0xac40e285470c32 0x1d240e084e909ce 0x1d1c0fc81d1049e)) (q (w 0xaf40ec84c709c2 0x1d4422a86df0576 0xafc38782190582 0x2ac1f580ea813f) (w 0x59404f83ad016e 0xad415f812b00e2 0x148c40381c10562 0x131c27384e909c2))))) (q (q (q (q (w 0x1b7c15d82bd03b2 0x7f402481f903a2 0x27e4d882190582 0x151c20b850b0411) (w 0x1dc0ae808b0dde 0x1c2918807013e 0x1c3c3a889b10256 0x74402481fd057e)) (q (w 0x1d3c27084e903f2 0x76416084c709ce 0x86436f82bb057a 0x15c42b983ae813f) (w 0x17042e18301066e 0x234445a837706ea 0xe7423e866f0ce2 0x15ec32440b788aa))) (q (q (w 0xcec2ee83750ae6 0xf8439f863708a2 0x121c4b88357087e 0x151c1c783b7090a) (w 0x1b7c28585130a2a 0x1d243a1872f0e72 0x10441a640eb8e76 0x158c1e3873d060a)) (q (w 0xdbc2b3891f0e9a 0x1bbc143832101d6 0x1cec05b880702c2 0x27c1ed899d0dba) (w 0x1d24127874f0e8e 0x16426684e709c2 0x131c15a81d10562 0x1ce40fc81fd0092)))) (w 0x1cd409587430e5e 0x1c3c16087511362 0xaf40ec81ab057e 0x27e10c86df0576))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,4605259070036403376382635194481843891018940450),(12,1135039062526664878),(13,116009685147786),(15,125730867955240634914242567),(22,1117024664621359281),(26,693282995252667918627511648273),(32,2535600817311215543840439949131810),(36,96768768655499),(38,792729752087707787),(48,12322816898391328563207),(50,1107986124788383891),(51,9187586568370605449397),(54,1094505017351143598),(64,1090000317541212365),(71,8486502187386772472008),(72,123708749971630),(76,12013912178),(77,534854176828936409132123234440),(78,116560246309013),(79,596745436395539738689233141790),(91,93547158588540182792232046036974950408366890363789326),(96,276898478962457506218146157910980581873304172648218649),(104,12215058583),(105,9150670557827942441133),(108,8302034753246612512928),(125,309521584070549423607439925273),(136,1491104),(140,8154433759264942268552),(141,1515673),(157,123154966519841),(164,4612208489316382646289),(167,36574175471427282584936465),(169,16577749175),(171,1121523865061097655),(172,133605763907758),(175,1135041812513890484),(180,1324087979945549830),(181,2435168399753973153798),(182,136355885252801),(183,9298244509318241452204),(184,91819019944070),(185,94018043199622),(186,98416089710726),(187,124804368777350),(188,14905419600110310195234),(189,92918531571846),(190,95117554827398),(197,16242262243),(200,2434149150677748454006948261855266),(203,70730536080009972552138919),(206,37783212016548400826384464),(211,76171255940846431783051471),(212,34155733468823776454246414),(214,4612231017210393067576),(218,75264709168105197135134887),(227,163830185680906),(229,3514715),(230,623997044508990752148120076468),(233,1062978716488294539),(235,202868284883052),(236,8412526042313250930856),(239,609129974649353415573587796022),(240,15975366782983527022604),(243,13208337187768711700559),(244,1139547611097038878),(260,4612172460519363706909),(261,7121276479000144109688),(271,1085473625149415598),(272,1013431972687224913),(274,15532554874664910053401),(275,16309346526),(276,12765709898993713274909),(280,1860030631871299598),(283,41875732796355807458372374231394975911),(284,14942313105852063088706),(287,1860035030454681622),(288,66526426415129),(289,8929093426470473384082),(295,15705358563),(320,1612380482799722594),(322,9150404769024406110233),(335,36574286124867380446691360),(336,53332286881817),(337,1121502422503882782),(338,2535581007851665260734022372622370),(341,9335169527061703000269),(342,36574286156395326617550880),(360,279803768687284843354467311642),(362,1573046),(365,1121523865061089449),(374,623996742277540341094867697842),(375,297140974714950986839901093940),(376,247614002861602096447494873094),(380,1058471821681836238),(383,297137346941367964621597106216),(387,999919527893614685),(388,12322888955985366491143),(390,2974055),(391,1107986124989735047),(392,72542670448848202592682128),(393,1491121),(396,37783101309053563839307802),(400,36573806428446221117038606),(401,8412701699742960402574),(402,4612172460518826835997),(403,74962477695182193261084838),(404,69520577260741613749321862),(405,1013431976714641568),(408,806241102067851402),(410,32342160285472444838526990),(414,73148203427453171515146379),(416,12175256455500821782538),(417,12175328513094859710474),(418,4612208489316651565088),(419,59488064575352934710003715779228131426),(420,106114550431912),(421,12215123999),(426,8670987648019868278922),(428,70730351783723065471516810),(429,4612208498113818263600),(436,68916963058805820916039834),(437,67404403669590202182320266),(445,1107986675685277831),(448,1878069772211347548),(451,8301904116418201403526),(456,2941263),(457,16711925943),(458,3039579),(459,9076622340315030012054),(460,27808651514382943346966542),(464,2335616751438270068001026381498245090850223945584962838542),(466,819708464468508697),(469,1026944424327389391),(470,1085492868750647503),(476,1085491219281838254),(477,9076838540035648512135),(480,16443654365),(481,1080981022584717456),(482,8377246771559326952917788577693783),(484,8966153548904489402536),(487,1121530462130938039),(488,138554908754132),(489,95665229881427),(490,114852565094406983399596124),(493,6641620596286922301470),(498,1026944424662892697),(504,68916963058810219499421850),(507,1135041812513849524),(508,788223404620783751),(514,1067476821644869837),(516,15503966391),(519,96768768532615),(522,13651153631026661310546),(524,75264561522086766345658570),(526,98967724851368),(530,5111781311226121239412233716981960),(536,135804921208999),(540,76171477328801312108126386),(551,999920078252826651),(553,29319808829438021958082586),(561,1139536064883155144),(562,999920078253867155),(563,1878051077896093722),(564,1058466322915647686),(565,1026919682765324456),(572,1085466478122491934),(576,601707472385254499838289592350),(584,1135043461982617780),(588,9187573042176412975271),(590,1080992019110232232),(591,1135037413930541228),(592,36573843362474464784089110),(593,932341891634348177),(595,76171477328801312108085426),(596,9298280541963685331113),(607,1108019110942253139),(608,284755528844466903997535723546),(611,76171219011297048329027750),(618,170161290326087664951897333753144326504473),(619,1589829498911146026),(620,1085463728873414798),(622,13282196222757367775272),(625,29319845722928921511723030),(629,869296445190422700),(630,9298240006267967209642),(631,623996741945458426917663637672),(632,1044962120432017583),(634,69293514628534381390676508779802746962),(639,36574175471427834488602680),(641,1085463729074946190),(652,34760011924706101771681818),(653,8412728729038447386824),(654,133605831098551),(656,1085496717980573866),(657,23021416408437425055150316423297654671083801010314),(658,136354476007629),(659,66526963769374),(661,9335169526511208620205),(663,123158188392481),(664,74356022203704008348475417),(665,1103514411735719966),(671,12987016787981905813536),(674,9187564044322335940742),(682,134705611301043),(684,1085481871486615720),(686,7637740267719808303134),(694,4612208489316382670877),(698,284758853980834210783664201807),(699,8929224051753676865738),(700,599233709476592746907848786081),(702,15089733908562725388294),(703,14499438098204019736582),(704,614092919657974896442501152946),(705,132506990485680),(706,127242025229758921382625287),(707,14315123789751604543522),(708,14499591230488700059682),(709,14647165183078376472610),(713,13577348635934797389872),(716,614092919584187921246369267878),(718,63228026183710),(724,299615645461891783585207615510),(726,37635061122561101332201712460818194206604780650513),(733,15385070972624821370892),(741,103367400792108542938767439),(744,14351864145614343323654),(745,8486502186836680622214),(746,284757342233196325944452268046),(747,3416349),(748,3514649),(749,3514653),(750,15089887040847405711394),(751,4612231017760148881464),(752,3481969),(753,3547423),(754,190773656911964),(755,3547417),(756,3547421),(758,3514641),(760,3039575),(761,3186983),(764,3350827),(765,80273610948638),(766,1035908187906162790),(767,14056563116398929428494),(769,12654610566797003505678),(771,129204361674894),(772,1089951383434608754),(773,1080944184179867760),(774,702641815480746012),(775,1116972981198831736),(776,113811198886027),(777,1053922586415644778),(778,163424407160150178755680223238),(779,76170665433328950593863734),(781,1026919683100868776),(782,68915892994512863035252908),(783,12953436328),(784,1801469541252227090),(785,1085486820698218641),(786,15532703509397612847192),(788,864790096045736000),(789,7084360468456138932288),(790,309519165923762277076787503121),(791,12953436284),(792,1080992019110232241),(793,1544778107864006670),(794,1040428282691272873),(795,15052993570294320398402),(796,1108019114164265138),(797,1715937986267119704),(798,12618009843415447429145),(799,1715928639545819174),(800,70730351783723615630491846),(801,12212194982943049449538),(803,1715922041670615066),(806,16510574799),(807,132503232192542),(809,73148720008360226878767308),(810,1562792506373488654),(812,579423041886100374585972310154),(814,9076843046387410460841),(816,1085497268072095913),(817,75264635309063060177035447),(818,133603012305062),(820,309519769796362775326603034646),(822,37783396492986990253768733),(825,9003029036946714148894),(826,106115087269942),(827,104576695564619044209549341),(828,4746653366775988860020702597177544),(830,309519165923820832119824400454),(831,13208413754460270772294),(832,871568124268244830591187165214),(834,12987016787981905403921),(835,309521584070648513799190675530),(838,864757655418904640),(839,1508768004824498224),(840,2454451368833296762607008112574506),(841,32342566145363964701524006),(843,1121523315305275561),(846,15101239470),(847,133602072543379),(851,136354475655257),(852,792729753094414482),(853,29319808829433623911571482),(854,203967796510828),(855,3039591),(856,3449203),(859,8892118868581959295122),(860,12986944725439192760337),(863,34156139369260888915304480),(864,34155991763778151360233489),(868,12618090910408166268950),(869,12618090910408166268998),(871,13577348635934461657136),(872,1094498418536407201),(877,12765628834750780792858),(879,16175112368),(883,133602676392070),(888,684627416971264024),(893,136354475475033),(895,1117015863091470423),(901,9150449800622499168281),(904,1616856045618741298),(920,1135012671227568284),(938,824252201505603735),(940,3121495),(942,864771402066083904),(944,927821796849270862),(945,98967590600790),(946,981864992377716826),(947,1008886590141939808),(948,98416425255046),(949,1135030266030686301),(950,1040432681274695830),(951,564555066033151200969620537478),(952,1914088672081821738),(954,1135006073687965820),(955,1112484775673405494),(970,135255299653752),(977,999920078253867165),(980,16107618416),(1006,8892393589807892275343),(1024,9150666047626010296409),(1027,15033876576),(1049,1135039063265132714),(1050,1026940026280878283),(1051,1121529913046352050),(1052,3383655),(1053,2941215),(1054,3449209),(1055,1108012517093924999),(1056,3088753),(1057,623997044508990752147784532148),(1058,207266331394156),(1059,284755528881373903497283764246),(1060,1711436585663078507),(1061,299615645461932312132019552281),(1062,13577312602188096741393),(1063,13872496542763753201752),(1064,16616688715103144019930474951534026758),(1065,85837127803393394184757267),(1066,8412584591307564245134),(1067,36574286196931022469922886),(1068,13577312602188029493265),(1069,3481959),(1070,9150670528687260426413),(1071,8670969634171249090702),(1072,3023183),(1073,1108019111345447062),(1074,9076626847213594812551),(1075,12322934001327489499150),(1076,74357498024265559199899678),(1077,8929034874177625145458),(1078,1139516270921973824),(1079,69521647212432485109850214),(1080,68915892971992665942253714),(1081,309521583996834513706558095408),(1082,34760233285634986286137366),(1083,8154325639884241059904),(1084,9187586540330844307622),(1085,9076843046387410460847),(1086,10537107520),(1087,1040455772025577638),(1088,3121505),(1089,80273610948694),(1090,37783396497502685784498232),(1091,3514721),(1092,3481935),(1093,1121520015226888345),(1094,1085473625417785504),(1095,3514703),(1096,299616249703458678613349761050),(1097,3383643),(1098,98967590600734),(1099,3121499),(1100,1134987379708313724),(1101,8412728729038447321295),(1102,614091105974070521880817033383),(1103,8301989711202151415872),(1104,3449175),(1105,100067639132328),(1106,3383639),(1107,71333338764784021524627473),(1108,36574286084332233813327894),(1109,100065357152390),(1110,106114953101480),(1111,510089327871905458889097920526),(1112,1117015865104736310),(1113,2892119),(1114,3416445),(1115,1035933472713662528),(1116,12953460822),(1117,1135013221050491004),(1118,101716571013289),(1119,1491118),(1120,16309272759),(1121,833262149740863630),(1122,129204428857510),(1123,129758144315567),(1124,623996742129655609336590434360),(1125,824254950485901447),(1126,8892375604000980631728),(1127,16510623951),(1128,3383631),(1129,1094503914349478027),(1130,29319698108434585984573454),(1131,3416411),(1132,972865490711134356),(1133,95665632518169),(1134,31435871735624143372337174),(1135,62262926697436830488510478),(1136,9150404799260976144438),(1137,1040432130981970062),(1138,8929260079443331440723),(1139,1121502421899878560),(1140,8929088872837496332352),(1141,1573038),(1142,13208413754460270542886),(1143,136345414778905),(1144,1089999759597133854),(1145,113811266068619),(1146,1117024664621293736),(1147,1085481871218122919),(1148,74962293209726508034556072),(1149,869295345141883022),(1150,136905708314808),(1151,1107986675685073043),(1152,132505715417264),(1153,15772237997),(1154,1085491219147604166),(1155,3383659),(1156,1121523865061171383),(1157,70730351783723065270190218),(1158,3383667),(1159,70730351788228314701971594),(1160,1715930288477519914),(1161,3039601),(1162,135255031423137),(1163,4612208498113751154736),(1164,2028448957264014187361744988487686),(1165,9076892587632847634610),(1166,13872496542212319518776),(1167,1135043453391888414),(1168,3416435),(1169,1112455085839638614),(1170,1612416766616289350),(1171,6752319075129434103838),(1172,8191291231260732743815),(1173,93469629595678),(1174,9113556364152797864000),(1175,1711436585998639196),(1176,1112489719784742942),(1177,128104850071694),(1178,16242229475),(1179,14020088509751603503133),(1180,129207784136843),(1181,129207784038539),(1182,135255031488673),(1183,3481963),(1184,11745468558),(1185,96218677321870),(1186,15704342583),(1187,8560226104488653357120),(1188,1711436585461702748),(1189,13577366650333239574576),(1190,3449191),(1191,255044967790932805512935505942),(1192,9076843042536300937305),(1193,609136624995802943440812924992),(1194,76170591776981236353024093),(1195,1121521666642092236),(1196,9150449853405299318936),(1197,1697914241036337190),(1198,226507784880236),(1199,6789194545579405934697),(1200,74357940890290749482926144),(1201,616568497505117774933978185928),(1202,9187586552975295127721),(1203,1715930838837313578),(1204,3894579199952133019351631326871566),(1205,106115020226720),(1206,3122240455364105195389349438561857214248787978),(1207,1878069771674411100),(1208,1085492869623087313),(1209,1589839395522699356),(1210,9150598492535645274264),(1211,133602945089690),(1212,119310837670022),(1213,12987016787981636993041),(1214,9076883578784056680614),(1215,133602945056918),(1216,2072750),(1217,75264635363083714307678375),(1218,616568497505117749642190463143),(1219,3514711),(1220,999919527894032538),(1221,279805582297415733729370046486),(1222,7121168354119737008158),(1223,37783396492990288788430865),(1224,70730351792736862400528588),(1225,122609438769182),(1226,13356005721448725102666),(1227,25942769225118331541927407547180849387806027554822),(1228,29319698144468883111936022),(1229,104576031414278396255133725),(1230,932341339932188702),(1231,70124449834157238676676638),(1232,74357940746132125396033566),(1233,1116991675178483832),(1234,1108019665061036215),(1235,12987052816778924392473),(1236,103372086810108639601950742),(1237,12765628834200420999194),(1238,1135040155125456982),(1239,12953436188),(1240,8892199938873145696406),(1242,123706736386201),(1247,999912930287337553),(1252,194072191795292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1779136,get4 s1779136 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1779136 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ec02384310571 0x12141d985cf00ee 0x8640e881fb0116 0x3ac192880681d7) (w 0x15240b7850b071e 0x27c0db81950a86 0xafc0ec87510e1e 0x1b7c15e82c10576)) (q (w 0xb844d8812b0432 0xb9415e861c813f 0x3ae10c86df0222 0x27a0e0c0a10215) (w 0xb84075432581a2 0xc9619280ea866f 0x150c23e850b1391 0x6dc22a834d873a))) (q (q (w 0x12436e88070e76 0x22ac1ed816111e6 0xb043a8812b019a 0x1c3c15e82bb112a) (w 0x3ac04f840f057e 0x247c33940cd8432 0x93c205856d0ace 0x5bc25484e10e9e)) (q (w 0x5840e888070e7a 0x28c05283250572 0x27c09580cd0142 0x2254160875101d6) (w 0x1c3c10c82bd0576 0x247c2b640cd857e 0x165437d87410e9a 0x13a413a80c90a46)))) (q (q (q (w 0xac42fd84e709c2 0x7e402484c703a2 0x103c06688fb0326 0xafc3a888950e1e) (w 0xcdc15e82c10576 0x864075812b013e 0x1b3445289a8813f 0x1fe2066c5c30412)) (q (w 0x1fa441287d90aea 0x1c72075c617103a 0x1c6c39487250aea 0x3ac06687230e32) (w 0x22c48785470a16 0x59437d895500e2 0x13a446081530a46 0xdac13a84a909c2))) (q (q (w 0x23ec0c981d1098e 0xaec15f800f0572 0x1b7c17082bd0582 0x2c04f82d90432) (w 0x28405d80c90256 0x148a066c0a50146 0x139c49984e103a2 0xb0433a82b909d2)) (q (w 0x58406840eb8016 0x16040ef40d1819a 0x1eb445882ad0ace 0x5bc25484cd09c2) (w 0x19d43d782b903a2 0x8641c782bd0582 0x4ac05280a30142 0xb6406680d10f3e))))) (q (q (q (q (w 0x22c410441df813e 0xb0433a87af09ce 0xa1410443258f3e 0xb0433a87af09ce) (w 0x151c2858324850b 0x1c5406881df0a92 0x4ac10c809f05b2 0x2172066c2bf019a)) (q (w 0xb941a5861d0532 0x5ea068c2190dbe 0xaec0ec81930092 0x86420786df057a) (w 0x35404f80d1019a 0x34410c840f019a 0x6dc1a640cd813e 0x35647980490f32))) (q (q (w 0x1eac12783d90ac5 0x24bc0e882b1075a 0x24cc3d681f900ee 0x151c33084e7036e) (w 0x170c2b3850b0a86 0x35445586df0b82 0x1ebc0aa871508aa 0x5843cf86750582)) (q (w 0x344095815d0dc6 0x35610c809f05b2 0xe3c2a484e71161 0x1b5c443847b08fa) (w 0x55438a845501aa 0x1e7c33a82c10f5e 0xb64068812b02c2 0x1e9206ac219013e)))) (q (q (q (w 0x1e9c3cc87ad016e 0x16403a84e709c2 0x7e40fe84c703a2 0x1ebc0d580d5032a) (w 0x1b8c3cf87150cea 0x5840aa82bd0582 0x344095821902ba 0xb643d087570f2e)) (q (w 0x11bc21f40b7813e 0x224c4cd879d01ab 0x127c2e184250d9a 0x1ebc3d3850b0a7a) (w 0x3d419a41df85b2 0x12141ab83690f3a 0x77c2a388a7076e 0xb643cc87a70dbe))) (q (q (w 0xd5c1b1842483bf 0x11443ce846f087e 0x13a427081df088a 0x1ebc254871502ca) (w 0xb0415f82b50386 0x2dc06886df05c2 0x1640fc81d102fe 0xb64371821903fa)) (q (w 0x1d4010806f013e 0x1410c819503fa 0x70e470879a8043 0x27c16c80210ce9) (w 0xed41d981648043 0xc961e380aa83bf 0xad415880eb100d 0x15242a3850b050a)))))) (q (q (q (q (q (w 0x86415f871503be 0x2dc37a80d10256 0x73c455809f05b2 0x24cc33a40eb8042) (w 0x84068816300ee 0x24ca19ac09f05b2 0xa1433a850b0fba 0x86419a879f02ca)) (q (w 0x2dc37a80d10256 0xa1604f82d90e2a 0x86414282c102dd 0xafc07581cf0392) (w 0xa160db816e81d7 0xb641608675057a 0x86407581f9013e 0x15240db867481d7))) (q (q (w 0x34416c808b066b 0x7440fd81f9013e 0x1522045c21901d6 0x19d421881b7122a) (w 0xb64023893b0572 0x59410c81fb03f2 0x3ac0e882bf0116 0xcde05b809f01a2)) (q (w 0xcdc03b81df0669 0x7e40fd82bf0116 0x2dc01080eb03a2 0x27c06882d90432) (w 0xaf415d81d88043 0x27e0fc81930117 0x8405bc2190dbe 0x22c0c9827281a3)))) (q (q (q (w 0x3440e4861d0562 0x8406682190dbe 0x16c41f983d08043 0x186c16084e71212) (w 0xa6447e824d047a 0x8445f82bd0b22 0x240448a8426819b 0x16c41f980e70a92)) (q (w 0xa6417285911212 0x9d40148545043e 0x164414c80cd04ee 0x33615d8021117e) (w 0x1e0c3bf80f51121 0x1e3c3c887810e26 0x5941de806c81a3 0x11d41d8806c81cf))) (q (q (w 0xf240db85430a92 0x126c17182e104ea 0x8f42ca88c1094e 0x8415d80cd117e) (w 0xaec010821e80db 0x247c293856c81d7 0x1d3c38787410e9a 0x1dac06881df8ea2)) (q (w 0xafc09580cd00da 0x194a036c2c10042 0x151c33083b3076e 0x87e274809081a3) (w 0x147c10f83b90a91 0x1b7c15e846b01a2 0x8403682bb01d6 0x199424288f681a3))))) (q (q (q (q (w 0xaf423580d11182 0x8445f806d05c2 0x1b607586df0576 0xb9415e829508d5) (w 0x8445f86df00da 0x13aa036c0eb0576 0x87e17280d1857a 0xcd60758021117e)) (q (w 0x22b219bc23d0871 0x8a21a5c2bb0042 0x1704366889307a6 0x93a114c4510ad2) (w 0x165433284a70336 0x8a43c78099069b 0x1e443c087930e26 0x8f41a64229852a))) (q (q (w 0xda60bf8284869b 0x9d4117859d0aa1 0x1704366890d117e 0x1cfc228874d123e) (w 0x15321b7c7510e1e 0x1d1c39e88f1079a 0x24341b4836f0b2e 0x1d3448f85c10d9a)) (q (w 0x1d443878451069a 0xb0415f82290e7e 0x22fc036834b052a 0x3ac15d80cd0042) (w 0xecc1db899080db 0x11bc2a683c70a8e 0x1a741ef843c8453 0x111422a878308de)))) (q (q (q (w 0x153c48686cd0b82 0x9d4117823b0566 0x26d4353434b8f1e 0x117411443698eee) (w 0x2444868429080a 0x1e0c35d89b50d3a 0x13a41b4856d0b42 0xd2c2e6816f099a)) (q (w 0x1e3c3c48569092e 0x1e443c587930e26 0x4ac06688bf04b6 0xafc15e82c100da) (w 0x8a6010833501d6 0x22fc114859712f9 0xb04142818b0042 0x2332114c0eb057a))) (q (q (w 0x20434e809109d2 0x1a9c2b640818306 0x1e3c2b480810f06 0x33411487910e26) (w 0xcd415f806d0256 0x8407582c10f26 0x23fc084817a8103 0x1b4428080e70572)) (q (w 0x6640db85430a92 0x1654332834d094e 0x33445f8081047a 0xafc160806d0576) (w 0x1074010833501d6 0x8615d8021057a 0x1b620b8455053d 0x8619a82e10041))))))) (q (q (q (q (q (q (w 0x1232040c0d1117d 0x6b4222832b0852 0x6c4332878f11b6 0xb940f582bb083a) (w 0x166c34e8793117e 0x3cc09440cd81ae 0x1dfc05f896d00b6 0x1e143a985df08b2)) (q (w 0x1b1c2f385e30ef6 0x236c39986e10b4a 0x3340ad81630e26 0xbb202dc0810f26) (w 0x1e3c04c83c70576 0x1aec45286c907fa 0x1e0420880bf0b4a 0x16c2e6846f0efe))) (q (q (w 0x16e2cd869d0e66 0x1e0423780d90aed 0xf940d688c9088a 0x199404d878f0806) (w 0xafc20e81b10376 0x26d417281eb0576 0x166c34e87870236 0x16c09689ae8103)) (q (w 0x1e4c45f80810de6 0x1994421405b8e66 0x16440c081b1037a 0x1a7415e83490103) (w 0x3d433440998532 0x2ec1ef89890f02 0x9e43bf823b0566 0x6dc201848304ea)))) (q (q (q (w 0x1e3c2d88663079e 0x164434e878707ee 0xafc38982bb0532 0x56420f8498819b) (w 0xaec20e80cd0cca 0xa6404c82bd05ca 0x12e441d81288133 0x234c267806301e2)) (q (w 0x6c05d87890efa 0x6340cd8495119e 0x129c1a6856104ee 0x22fc11e85950cca) (w 0x16fa06cc7910e66 0x39e28684970c7e 0x1e0435d84510789 0xda43bf81a7109e))) (q (q (w 0x1e1c3c683ab119e 0x1e3c3c8825b0d3a 0xc1411f85ac81d7 0xc843bf8411017e) (w 0x1e34075877d00c6 0x1e443bd87850ea6 0x104c17840eb8356 0xd741cf83a70822)) (q (w 0x13dc29a884f003a 0x241c2f0883d096e 0x1b3436a86d31072 0x143424b80e70b7e) (w 0x24d426780eb0f16 0x1e4c3c688bf0f12 0x1e3c3c887850e66 0x1dfc07d8780803b))))) (q (q (q (q (w 0x165c2e780eb88de 0xa2406c878f003a 0x1c4c20e86e10de6 0x5b4095816302c2) (w 0xaf417282bf0576 0x16c13e869d0f1a 0x1e4c39980990f22 0x33a00ec021117e)) (q (w 0x9e411d84c90056 0x10740d881bd04ea 0x22fc2cb81eb0576 0x5b6430837682b3) (w 0x25e20acc0d702b1 0x3bc2e784c908e2 0x6c40dd81bd061e 0xaec15f841d0172))) (q (q (w 0x1bcc4da88ff03d6 0x1a7445f859702b2 0xe3c238848e8173 0x216429d84450efa) (w 0x1b0c45a85e10b82 0x26c201884f0d7a 0x133c34e89b5057e 0x1704110853a8137)) (q (w 0x1af436188b50bc2 0x1c4c07588db109e 0x133c10082e3057e 0x9f400e80b90f12) (w 0x1ccc04c879100b6 0x843c688bf0f26 0x14ec1d382a481d7 0x13542df41598a6e)))) (q (q (q (w 0x1a9445a883d109e 0x133c22b81590d46 0x104c26a41598512 0x22d441e85bd109e) (w 0x1bca0d6c6a30d4a 0x6040dd809b01d6 0x1e3c3c687890402 0x16c13e801d0172)) (q (w 0x22fc39980990f22 0x1e2a04dc7930042 0x6b429b850d0a0a 0x1c4c379828d02b2) (w 0x78c0f6815b02c2 0x24d404d822b0622 0x8043bd87850ea6 0x7405c8789099e))) (q (q (w 0x2643c8805b04fa 0x1e3445f87930e66 0x199203cc0790042 0xf5204dc3c90362) (w 0xd22075c54d085a 0x1b840acc223043a 0x7405c809b00f2 0x2643c8805b04fa)) (q (w 0x763998793117e 0x16e0b18159043d 0x19943c885690f1d 0xb7c18881b10102) (w 0x261406c4079843e 0x1e3445f85950cca 0x3342b487908103 0xaec20e80810f1e)))))) (q (q (q (q (q (w 0x4ac3708567057a 0x7434e805b00f2 0x8445f87930e66 0x7402d807905c2) (w 0x8445f87930d3a 0x16e16f808a803b 0xa642ca83370956 0x12ac30e4079852a)) (q (w 0x203c2b488128103 0x15a4435408b9022 0x34007860f1132 0xaf404cc08b0012) (w 0xa3c14c829500f2 0x82c30e409b803a 0x265205cc2991022 0x241c48688b501d6))) (q (q (w 0x125c2d186bb0d7a 0x1fb4404880b099e 0x336406880f1026 0x141206cc2df0c39) (w 0x12bc06680eb83a2 0x9f401080b901b2 0x1e449a82bd0136 0x3c0bb40cd803a)) (q (w 0x5662558009001a 0x36615e80d90039 0x1f440d388851015 0x1d8c20880bf0b52) (w 0x26c13e80cd1012 0xa3c14a8159112a 0x8440682bd0172 0x7403c811b0e02)))) (q (q (q (w 0xc9a03cc0d91026 0x1e404dc5970342 0x56414c801d0042 0x761478295057a) (w 0xfda03cc2330c35 0x11443fb40b987de 0x17a436c40cd8e56 0x36602a8949022a)) (q (w 0x60c10882b1013d 0x5de4a287a6813f 0x133c2a789130a6d 0xb6438a41ad892e) (w 0xb643ce420b8e1e 0x15a43d6421d8e7e 0x247c3a6421f8f56 0x16e410f82d90443))) (q (q (w 0x1e6416c873a843f 0xe7c16c86e28453 0x843d48111131a 0x2fc094422b85aa) (w 0x1b8c37a879b00c6 0x9642d9423f85b2 0x44449e85b2850b 0x1d1c47881e6851b)) (q (w 0xb643d241e78e7a 0x10442d4429f8e8e 0x1d3c39e82870186 0x843d486ef0e6a) (w 0x11c411442b385aa 0x2fc1ff85cf060a 0xb6437a879b0386 0x229408882d502c2))))) (q (q (q (q (w 0x1ea426785350d42 0xb643d682d50042 0x1eb416c874e85bf 0xe9437a42ed899e) (w 0x11f41d486e302ba 0x133c17742f188f6 0x92c1f482e7063a 0x44c25e84b90b82)) (q (w 0x224c2f4885b0d9a 0x3c421a866b0cce 0x24d4455854b0d3e 0x654228818d053e) (w 0x228c10581f90c6a 0xaf415d82bf05c6 0x4ac1a8834f043a 0x231c19985170222))) (q (q (w 0x142c0e88505092a 0x843d4850d02ee 0x872125c8bf05aa 0x3c4083880705a2) (w 0x1dc455869f02c6 0x74c31a8195126a 0x228c10581fb03f2 0xaf415d82bf05c6)) (q (w 0x843d481110256 0xccc0e8850505aa 0x92c11488bf118e 0x1ea4285850d02ee) (w 0x201a125c2d50042 0x219c115c22b02c6 0x843d4811106ea 0xe6c11542d185aa)))) (q (q (q (w 0xb5401087a90222 0x6d416f82b28457 0x11c15c84310aaa 0x92c0b1816100ee) (w 0x44417082290456 0xa7c0fd81f9004a 0x13b415d88a30c6a 0xb5401088bf057a)) (q (w 0x220429f42df8b72 0xb7c40384550b86 0x44409582bf0416 0xb54010824b0f52) (w 0x44416a82e30452 0x1294268864285bf 0xf4174834307c6 0x10d421984b906c2))) (q (q (w 0x224c41c81150226 0x170c36c86cd0bd2 0x3c4083821d08a2 0x18d414f89350d3e) (w 0x228c10588ab092a 0xafc03a818d09da 0x7ec0fc82bd0576 0xb7c1b8831311e6)) (q (w 0x4ac45f85b909e6 0xb5401087a90222 0xbb40ce42df8496 0xbdc18a8641071e) (w 0x17342b3849105ea 0x159441b856308a2 0x1a7c08380a7043a 0x843d485b90dce)))))))) (q (q (q (q (q (q (q (w 0x7ec03a88ab0496 0xb7c0fc819711e6 0x18d414f82bf0416 0xb5415e82bb1146) (w 0xb643d540a7917e 0x65e0bb88f1092e 0x13440cec5f90c6d 0x77425c81c7094a)) (q (w 0xf417483e309f2 0x44c21a843306c2 0x224c41c8907022a 0x252436c86cd0bd2) (w 0x3c4083821d08a2 0x843d481110256 0x71a01ec24b05aa 0x10cc0ee83e3033a))) (q (q (w 0x11417481150226 0x10bc2a9874c808b 0x11619c804501ea 0x1120cec4730885) (w 0x243425c84a509a2 0x1b342f488931072 0x87422889490db2 0x4440958333033a)) (q (w 0x11616a80210f52 0x201c10e847108c9 0x71e222845508a2 0x241c27c80451329) (w 0x2a40e389490d9a 0x65c01e82b9045e 0x92c01087a9014e 0x7e40c682df02ee)))) (q (q (q (w 0x23cc0fd80751156 0x18d414f82bf0416 0xb5415e82bb1146 0xb5408882e3117e) (w 0x5c0ed816a807b 0xb441b984fb0a72 0x3dc46889070bc2 0xc6436686d501f2)) (q (w 0x843d484511292 0xcec115824b05aa 0xb7c0bb803d0452 0x11615f82d4802f) (w 0x44c05780b110a1 0x10c16840a7822a 0xc2fb403f807e 0x100c07040f781fe))) (q (q (w 0x45c2c680830b6a 0x24c04b80af0486 0x29c078803f01ee 0xa7c26783090e9e) (w 0xaf415d88a30c6a 0x58436e86ef05c2 0x6bc266880702c6 0x14e429a853f0402)) (q (w 0x17a446885e1110e 0x1b3436a86d70bce 0x4ac45f89490db2 0xb5401087a90222) (w 0x8ac16f81770496 0x1d0c397803d0452 0x1ce4022820b002e 0x1cf4182867c807f))))) (q (q (q (q (w 0xa7c2ad85571342 0xccc05486350486 0xb8415d82e31146 0xae415e80d5087a) (w 0x843d48111117e 0x8ac16f817705aa 0x5c10e803d0452 0xfc22a8807088a)) (q (w 0x25e39c80450416 0x1a8441c82df03cd 0xf4114822b0a6a 0x92c16a80210f52) (w 0x1cf418280148153 0x14d435080a90a96 0x92c16a80210f52 0xf4114822b02ee))) (q (q (w 0x82c01f84570e5e 0xb7c2598739008a 0x2bc03f80e0802b 0x179c2f0857d0a72) (w 0x237c32f865b00ba 0x1cf406182ff07fe 0x133c26884d30c6e 0x843d4812b002a)) (q (w 0xf4114822b0496 0x116439a87430e5e 0x1bbc0b186dd08ae 0xfc22a880702c2) (w 0xb5439c80450416 0xb42cc40158222 0x1aa40ff858f004e 0x1d1c11381a30b9e)))) (q (q (q (w 0x22fc2458403002a 0x115440382df0042 0x4c01f844505aa 0x25c08381091156) (w 0x1141058017043a 0x23d42cc40138e72 0x7fc2c78211004e 0x89c0d185cf0d52)) (q (w 0xcb417085b4802b 0x1002013c74505f6 0x159c1e385bf0eb2 0xbcc1b189630876) (w 0xc142bc858d004e 0x30c00a829f0566 0xb7c12588bf0e7a 0x1bbc39a87450452))) (q (q (w 0x424455844502c2 0x5c10e8097020e 0x58c00983c30912 0x82c01f8455100e) (w 0xf40888739008a 0x201c23782d50042 0x5c10e803f08aa 0x4e39c80450416)) (q (w 0x228411f844f0801 0xddc328864b0bc6 0x1e6c05f86e300c6 0x38a00ac2d90dea) (w 0x1b6414480b10bce 0x1eb40e185bf0742 0x89c2e7858f043e 0x2fc00a83050f4a)))))) (q (q (q (q (q (w 0x843d4812b0f36 0x8ac16f81770496 0x87423787a10eae 0x18c0b086f5002e) (w 0xb5408881630dc6 0x115c222803d0452 0xb643cb80450416 0xc143cd40158026)) (q (w 0x80433a8635053e 0x23442f083770a72 0x544a486cd0daa 0x22fc0b186e300c6) (w 0xb5401087a90222 0x8ac16f81770496 0x4c16c803d0452 0x11544b9853e8027))) (q (q (w 0x1141058013100e 0xb7c0bb803d0452 0x843d481110256 0x221c178401385aa) (w 0x44409589490dae 0x5dc16a80210f52 0x5645f801303a2 0x5422a82bf0415)) (q (w 0x2f42be401585aa 0x2bc05981290c6e 0x454089807d00a6 0x252436c85e30bd2) (w 0x4a00bc3a3074e 0x89434a4027856a 0xccc1e384fb0f36 0x87420180d5087a)))) (q (q (q (w 0x92c22284510916 0x4c0e88177038a 0x56c1058735117e 0x11c41c781610dea) (w 0x58c371839f0452 0xb5401087a90222 0xb60138015100e 0xbf41e384010f35)) (q (w 0x13ec1998385033a 0x48c4528907043a 0x252400b86cd01ea 0x8a42388027005a) (w 0x1ea4095838f073e 0x5dc0e2824b0042 0x1cd445f801303a2 0x82c3d087570f2e))) (q (q (w 0x1bd40b186e302b6 0xb5400a880702c2 0x163c26140178222 0xbf425a81c30f4a) (w 0x133424a840107fa 0x1ec09440278f36 0x11bc221402d822a 0xf1c01680f5043a)) (q (w 0x4ac3cd80bf004e 0x1b8c0ad820b0e6a 0xb540b086f502c6 0x14e429a83330222) (w 0x241c2f084f909f6 0x1b542f185e9114a 0x1ea44a486d90d9a 0x5dc0e2824b0042))))) (q (q (q (q (w 0x201c45f801303a2 0x9e00b82d5002a 0x16342ee856f0f55 0x100c0e186370b5e) (w 0x2fc20083fd0636 0x80c26685670f36 0x14e429a85bf040a 0x241c45086a10d9a)) (q (w 0xccc1e384fb0d2a 0x874237843f087a 0x111422c845108ae 0x92c01087a9004e) (w 0x4c0e88177038a 0x1d5c3cb8735117e 0x1b8c0ad820b0f42 0x201c0b086f502c6))) (q (q (w 0x5c08882d5002a 0x1cf200ac013056a 0x9e37780178186 0xb5422a880702c2) (w 0xb600a82d90222 0xb41058155004d 0x843d481111292 0x4c0e8817705aa)) (q (w 0x9e00a82d9117e 0x18dc20989230b9d 0xb5401087a9074e 0xb63a1873902ee) (w 0x5e00a82d9002d 0x4440b08681100d 0xb6416a80210f52 0x5c377403d802a)))) (q (q (q (w 0x9c36b8887007a 0x1cf200bc01505b2 0xb644c3801707fa 0x3744cb4027802a) (w 0x78201fc27f0506 0x1762c388510406 0x45c04280830a71 0x1fe2ed85d901be)) (q (w 0x36c044820500b9 0xfc03f810f0162 0x444095842f004e 0x176c2f680170e86) (w 0x1b7436a85e10db2 0x13ec19d80690ba2 0x1ea44a486cd120e 0x92c0e282d50042))) (q (q (w 0x22fc00981d102ee 0x1cbc39c857f0bd6 0x14da013c01505b2 0x2cc102863709b6) (w 0xce40138113014e 0x176c3a181110256 0x241c27d86d50bc2 0x843d489490d9a)) (q (w 0x5dc12581c505aa 0x1b7445f801303a2 0xb6439c872f0afa 0x8ac4a54027802a) (w 0x29c02b82050682 0x191401380f7022a 0x1ce4088812b0afa 0x17842ed87430e5e))))))) (q (q (q (q (q (q (w 0x1b3448384fb0daa 0xb5401087a91292 0x7440bb824b038a 0xb6436e88bf0026) (w 0x12d41bb4027802a 0x14e429a807b09ba 0xbec1a083170456 0x116c22e868b0c8a)) (q (w 0x11bc21f85890bba 0x15c13f82870506 0x1fc10e80f100aa 0x2bc4298113022e) (w 0x1cbc3a2812b004e 0x223c2ed80170e86 0xccc27c86d50bc2 0x2524366890709f6))) (q (q (w 0x71416a80210f52 0x4c0e881770496 0x5416c86dd117e 0x44408680d702ca) (w 0x10c0298114804f 0x7c12e896c807f 0x14d411c831d063e 0x814043807b02f2)) (q (w 0xcc36a85e1116a 0x63c00f404380ae 0x11c41c285dd05fa 0xe9c03e82290c6e) (w 0x10c4a5838f131a 0x36402b80b30162 0x1cbc39c81150226 0x22d42ec80170e86)))) (q (q (q (w 0x59419986d50bc2 0x9c019810d01ae 0x1b3448384fb007e 0xb5401087a91292) (w 0x7440bb824b038a 0x4ac2ed88bf0026 0x5416c86dd0222 0xb42038636803f)) (q (w 0xb5401087a9074e 0x1612016c7430e72 0x1ec18f8191096a 0x11c401685390a6a) (w 0x17d407f833b0452 0x974141858b0bba 0x1fc070827f050e 0x1ea4087805500ae))) (q (q (w 0x1cbc0bb82d50042 0xfc2ec82d90e86 0x4088812b0bb6 0xffc39e402d8066) (w 0xe9c29a831f063a 0x17d407f83390472 0x814101858b02f2 0x1ce416a80210f52)) (q (w 0x10e4c387430e5e 0x16411484710711 0x252c044838f131a 0x45c05980b10086) (w 0x4019801f005a 0x1b740b2803f004e 0x5416c81110256 0x176c2f680d7002e))))) (q (q (q (q (w 0x13e436a85e10da6 0x1b3448384fb0666 0xb5401087a91292 0x7440bb824b038a) (w 0x608688bf0026 0x58c40382a108f5 0x7e16a81110256 0x56c40383a908f9)) (q (w 0x7c36e80010416 0x843d481110256 0x600a82d905aa 0xdf41f789330b6d) (w 0x3541b183570756 0xaec15a88a3087a 0x7240e881cf0546 0xb643a288bf0026))) (q (q (w 0xb54237848b002a 0xb6420188ef003f 0x89c10f4027802a 0x21cc35e87470b4a) (w 0x8e40bc82030b76 0x39402980b1006e 0xa1c01a896d01c6 0x1ea4088812b0b36)) (q (w 0x71412582d50042 0x22fc00981d102ee 0xb643a1872f0e72 0xfc2016c017002a) (w 0x1cf41fe83c7056a 0xb43a7801f083e 0x58c23786dd004e 0x114422b8807043a)))) (q (q (q (w 0x4222845508b2 0x4c08885d9130e 0x5416c874505aa 0x6022820b002e) (w 0x7c146858d0831 0x22fc0e482d50546 0x4c00a82d90e8a 0x89c267829e802f)) (q (w 0x1d3c10f82870b4e 0x8742378027002e 0x11542288567100e 0x25242df8333088a) (w 0x1b1434c86d709f6 0x1ea4022820b0002 0x71412582d50042 0x22fc00981d102ee))) (q (q (w 0x1d3a000c01505b2 0x11bc0138017005a 0x82c36e8451043a 0xb64088815b02c6) (w 0xccc33d85e7002a 0x19bc48384fb06be 0xf9c2b38445038a 0x22d44a4824b0b7e)) (q (w 0x7440bb80010ce2 0x843d488bf0026 0x18f439e401785aa 0x82c0828441078e) (w 0x201c2258455043a 0x25241998445002e 0x229448388b509f6 0x1ea4000866f0ce2)))))) (q (q (q (q (q (w 0x71412582d50042 0x22fc00981d102ee 0x25ba000c01505b2 0x201c105867108aa) (w 0x1bbc0b08155007a 0x5dc00a82d90002 0x843d4801303a2 0x616a88bf0222)) (q (w 0xaf415d82231129 0x2252009c73705ca 0x8cc0c983db041a 0x1b7200ac27704f2) (w 0x524095814b0026 0x16542b040138ada 0xf1c1e6874d002f 0x16542c88220803f))) (q (q (w 0x133446381e6804f 0x150c0d0873b0096 0x11e40fc88f303f6 0x23ac0e7823d0466) (w 0x1cfa016c0010042 0x138c15c801f0212 0xb413b873d0176 0x142c2b380271072)) (q (w 0x11ec104856d0cde 0x52c08d80010b72 0x8447581cf0e6e 0x1cec29988f2803f) (w 0x1b3441c84bb060a 0x13342d985670b82 0x102c43487470e9e 0x9d439e818d0342)))) (q (q (q (w 0x8447587370236 0xb600089310806 0x3a401c82f50139 0x9ac0c9816701da) (w 0x8cc23c81f907b6 0x73c00f8403005a 0x46c00080050016 0x844758741021a)) (q (w 0x23fc43285fa803f 0xd64718934805b 0xe615c82c700f1 0x8f4332802904ed) (w 0x66403c8276807b 0x67c2fd403f8052 0x8c02585fa8087 0x120449a876d11c6))) (q (q (w 0x7bc46385050666 0xa4c13a404583a2 0x14e3a2889500f2 0x72402ac1eb03f1) (w 0x17615e889480af 0x11c2fd40698576 0x15e02b873280f7 0x1f627c890712b9)) (q (w 0x1fe3a4850d11e2 0x6fc0bd823b04e9 0x20e2cb84c5107e 0x1fe3a8802700fd) (w 0x13c420882fd1151 0x225414e81bf0e9e 0x15941298567049e 0x17ec052873d0ac2))))) (q (q (q (q (w 0x8f44bf80bb081e 0x73c0e481d105aa 0x46c377827d11d6 0x1cf420884a0810b) (w 0x14c032874f0176 0x20c26685fb05fa 0x9f4262883f0996 0x2252041c11b0dde)) (q (w 0x21e47581c904a6 0x142c26785430e95 0x24fc35d84f90b4e 0x2263a7865b114a) (w 0x267c39f864d0e75 0x104404483ff0d92 0x71403280bb0e7a 0x46c377827d0e92))) (q (q (w 0x20c3a388f10e9a 0x7240e781fd0316 0x21447581d105aa 0x25e04381bf0e9e) (w 0xf1c3a0846f121d 0x172c1fd88d50e7e 0x73c0e882d5133e 0x247a04ec73b11d6)) (q (w 0x1d3c13e85a5058a 0x93c12a855e8153 0x2140c981a1112a 0x7240e882d5047a) (w 0xa74029408591d6 0x53415b809c80a7 0x22420786dd04f6 0x6fc2fd899d07b6)))) (q (q (q (w 0x21c04b84110302 0x1d1c47880530e9e 0x1cdc0fe80590106 0x73c0e481c505aa) (w 0x46c377827d0e92 0x23ac0e8854b0316 0x22743a540538e7a 0x12e427c84cf0a16)) (q (w 0x2a435d8839120e 0xa4c478874f0822 0x64c0d088950e8e 0xb543a28053031a) (w 0x7443a481c9038a 0x152c08d86ef11d6 0xe3c42640538e7a 0x178425183850dba))) (q (q (w 0x79c17e86c30e76 0x1d2c26784ff0b4e 0x13e4199850b0a86 0x173441c890709fa) (w 0x1d1c46288f10e92 0x1d0409d847e8107 0x267c39d84a3120a 0x15241c7873d05fa)) (q (w 0x674083899c812f 0xddc1e3873f0e76 0x1d3404b83fb0d96 0x7f402c873d0b2a) (w 0xd5a04bc549071e 0x1a64447809706fa 0x1524294850b09f2 0x9c267874b0a86))))))))) (q (q (q (q (q (q (q (q (w 0x19bc35d85a50b4e 0x1d2447880890106 0x23ac462804903fa 0xa540df81b90e6e) (w 0x165c3a3826704fa 0x1bbc39e84110b2a 0x2252041c74f0236 0x20c043828f03ca)) (q (w 0xb840884083838a 0x22f4475408785aa 0xaf41574089852a 0x20c1298089112a) (w 0x20e08d80870b22 0x17204bc2410ddd 0x114418c405d851e 0x17ec083873e813b))) (q (q (w 0xae40788047013a 0xae2054c2c70e1e 0x1b74316873f020e 0x2a439d899d00e2) (w 0x1c3c47581c90e6e 0x120449a40a9858e 0x7bc48185050666 0x7240f581f90342)) (q (w 0x41c1df8474815f 0x11c1bf85fb00ee 0x1d2c2ac82b90b9e 0x97c05787490152) (w 0x7ac4a081f9004a 0x9f412988950392 0x17602e88eb0106 0x1d32054c4110d91)))) (q (q (q (w 0x2252029c08500a6 0x1d4412980858592 0x14c0fc405d80ba 0x23ac0dc81b30106) (w 0x14e043805d052a 0xb5400082c10ea1 0x94011827880bb 0x20e2f88550804b)) (q (w 0x267401189790991 0x28c47184e50d2e 0x26040c9827504f2 0x164416282c9112a) (w 0x7e2043c05300ba 0x64c0ab80af837a 0xb1416488951302 0x2ba058c05300ba))) (q (q (w 0xb2444a89810326 0x1cf2059c05d058a 0x1acc4448377133e 0x1b74478839f0a9e) (w 0x164025806b118e 0x33a05ec74d00ba 0x25ec3a080c38846 0x153c0a386b5110e)) (q (w 0x181c10988f10dba 0x1cdc2fd80bd03ee 0x1d2c165870f0582 0x28c332874d03d2) (w 0x64c13a822f04f2 0xb1416488951302 0x2c420180870e8e 0x2cc2d885c50ace))))) (q (q (q (q (w 0x21e02e859100a6 0x14c02e802503fd 0x1574043873a8163 0x9e413a80a30162) (w 0xb244c088950326 0x1742c88053058a 0x9d411981cc810f 0x1742c880530cca)) (q (w 0x8cc1fb40a3810e 0x11c4a040b1847a 0x2c444a80b38572 0x96402e808707e6) (w 0x64c2fd85910b62 0x14c02e80a30e66 0x61401f82748147 0x16c41f9815f0162))) (q (q (w 0x14c3a280a3007a 0xfe043805d0b22 0x6d4051c02111d5 0x2f62c8819f034a) (w 0x238c0fb864f0c61 0x2f413a82330e66 0x1742c88053004a 0x2f601f832f0b56)) (q (w 0x127206ac47903f1 0x225206bc32f015e 0x35402b80d709ca 0x164413a8233007e) (w 0x15e399805d00a6 0x106c4b8852d0a8d 0x4ec35c40d792ae 0x1a2444380d70e82)))) (q (q (q (w 0x23cc478873b0972 0x1e436e8479008a 0x9dc00a823d0466 0x1742c880530e8a) (w 0x5601087370806 0x35e44a86b70571 0x1c3c22a801f019d 0x1d443a080d70586)) (q (w 0x1d1c00a826b010e 0x16ac02989830342 0x17ec0c681b70e66 0x17401f84cd017a) (w 0x1d1c00a80c300ae 0x6dc39989830342 0x2f42fd8057031a 0x14c01f84cd0b56))) (q (q (w 0x9ac06a401580ba 0x17444a86b70572 0x542c88284803f 0x12e201fc05d00a6) (w 0x8f43a688f10e22 0x1140c68277045e 0xfc44a80d5003e 0x16442d98567099a)) (q (w 0x540ab84df0e8e 0x232a00fc05d00a6 0x1644029803f804a 0x7ac024405780ba) (w 0xbd424e81a1017b 0x17ec04380b30162 0x16d402e801f00ae 0x17402980150b22)))))) (q (q (q (q (q (w 0x14c00a85910b66 0x14c2d9401f80ba 0x225412c805d0b22 0x7e200fc015003e) (w 0x14c2c8801512ca 0x1ccc00f805d0326 0x7e05082b8802b 0x5402bc23b04ee)) (q (w 0x5602e80530b22 0x21e2288647125d 0x2163a882c50109 0x64c3a683cd010e) (w 0x1c3c39f85950e7a 0x404083827704e6 0x14c15c80f10142 0x17411d80150e9e))) (q (q (w 0x21e1e680868163 0x1654061c73d0e9a 0x28408382770e7e 0x26043a882b901e2) (w 0x2c447582bf0e1e 0x1d3c02e80530476 0x10c47540b1802a 0x10e02e82bf0206)) (q (w 0x67c0cc806911d5 0x21c39f81090bf6 0x3c400a874f0ea2 0x17439e85950e9a) (w 0x2c415c80430e1e 0xb14164892680d3 0x1a602e80691302 0x9cc495802300f5)))) (q (q (q (w 0x2c402e805300d2 0x142c2f240698572 0x93c1e388c70866 0x964061855f0ac2) (w 0x1d3c22880b3112a 0x10c38780f1002a 0x17ec084873f009e 0xae405882770052)) (q (w 0x9d439981a10326 0x214029805d00d2 0x1a413a87330326 0x1b72014c05d00a6) (w 0x80410381f700d6 0x1a649d86068087 0x2164350883903cd 0x1a40ff806b0dba))) (q (q (w 0x142ae873b0086 0x64c16087370162 0x1d1c267893500ba 0x250a03dc0150e9e) (w 0x2c403d85fb004a 0x1a3a03dc05d00a6 0xe7c46383770a16 0x1b74025818b05fa)) (q (w 0x1cec2fd887b09e2 0x8c10081bd0426 0x238c31a8059133a 0x2c4029827900f6) (w 0x5b203dc05d0326 0x1b7442c8305073e 0x80410984cf0e76 0x1d1c39e8059133a))))) (q (q (q (q (w 0x1ec2cb81ff03f2 0x1e40c980d50e96 0x543a787450592 0x174119823d0162) (w 0x21c40fc407b8052 0x8cc058874505a6 0x141c3a4408580ba 0xe7c1ad850b0a1a)) (q (w 0x10c025806b0dba 0x10e058899d0e76 0x81c1cf89170e91 0xfe40a986dd1066) (w 0x1cdc02185fb004a 0x14c0bf8085057e 0x1d3403d891f0ea2 0x3543a58015047a))) (q (q (w 0x1cec02e80290466 0x1e2021c0b1133a 0xa43a2804300aa 0x14340d6404380ba) (w 0x181c3a382010e92 0x1d2c02188e303ee 0x8cc117874f01aa 0x1d3403d891f0ea2)) (q (w 0x5402e8029047a 0x133c069874a8087 0x153c359885b0972 0x1d1c02281ef11e2) (w 0x6340c981a100f2 0x1d1403d891f0086 0x2c400a874f00a6 0xa411e874d045e)))) (q (q (q (w 0x39a00ac73300ba 0x1d02014c569099e 0x110c39f40138026 0xe3439d40438666) (w 0xffc27e83050666 0x540e288a5120e 0x247c165870e808b 0x1aec16e85a50286)) (q (w 0xa2c20880450c4e 0x1d3c10086ef11e2 0x8c01580cb0e8e 0x165c2c880bb081e) (w 0x9d4139873d0b9a 0x1cdc02e8053033e 0x1d3447581d10e92 0x11203dc0150562))) (q (q (w 0xb7427f862705fa 0x1c3c32781430e96 0x7443a482cb058a 0x8042e6801511d6) (w 0x1d3c20887370516 0x1cfa022c05d0b22 0x1aec23288a50152 0x9c2ef85a5088a)) (q (w 0x104402280278ea2 0x3240fe86ef0516 0x1cdc05d8271014a 0x73c03d85fb0e9a) (w 0x5447581d111e2 0x1742c8874f0b9a 0x216277816e808b 0xb1403f874b113a))))))) (q (q (q (q (q (q (w 0x1d140c981f1112a 0x540e881c9038a 0x1fe02e85910966 0x1d3c20885cd004d) (w 0x13f2013c05d0b22 0x229448380a90086 0x257a021c015038a 0x1aec07285a70062)) (q (w 0x22540a180430bde 0x9c16582c50e1e 0x1bbc0f9828b0822 0x2ec05280c9008a) (w 0x16443a7807f04e6 0x1cdc02e80530b9a 0xac43a687490392 0x73c03d85fb056a))) (q (q (w 0x5447581d111e2 0x264a021c5cf0063 0xc144c3873b0d92 0x100c25c88dd0d12) (w 0x14c2d885b3099a 0x19b4237873e808b 0x1d3c0ef828b0822 0x1c3c0a18043008a)) (q (w 0xb1412c82c30ea2 0x6340c980bb112a 0xb413a82770dde 0x1cdc02e80530062) (w 0xac43a681cf0392 0x5447581d111e2 0xc60d08274805b 0x1cf401687470b2e)))) (q (q (q (w 0x23ac02e80530562 0x6c48d402d802a 0x165433282770342 0x73c0e8802d047a) (w 0x5402e805311d6 0x133c4ad884e805b 0xb4010874b012e 0x100c24180128087)) (q (w 0x199401682e50932 0x1d3c2e7805d00a6 0x6c40cd87470086 0x159c3878751112a) (w 0xafc16082bb092a 0x3242b2856103ca 0x9dc0c6801b0bf6 0x14c2ca8665007a))) (q (q (w 0x4e016801500ba 0xaec44a81930e65 0xb400a805d03ca 0xc0c1e582a48087) (w 0x22d41ff83fd0b7e 0xa2435d86bd114a 0x1bbc04b8027109e 0x1cbc39c80a50192)) (q (w 0x2ec01680210e96 0x1cf43a785970e8e 0x1742c8891f0ea2 0x1cfc1e38306804f) (w 0x22d405483fd125e 0x213c35d86bd114a 0x17ec06586ef012e 0x247c44a81ab004e))))) (q (q (q (q (w 0xad416082bb0ea2 0x1d34010874b002a 0x9cc05d85cd0026 0x165c3a3802d057a) (w 0x9d439e85910e9e 0x4e02e80530086 0x52013c2bd00f1 0x1e2009c0130562)) (q (w 0x165c13b82790336 0x4c0e78732805b 0x12fc2e04013802a 0xecc2a440158866) (w 0x1160e689088087 0xb9424681bb0231 0x584172405382c2 0x1ab42a7407b854e))) (q (q (w 0x25e12c89a480ff 0x1bc2058c911125d 0x24380800d001e 0x17341dd40c38e02) (w 0x34004861281a7 0x5ca06ac80b001e 0x1d8206bc00f0012 0x1f44007800d0012)) (q (w 0x36e11a827481b3 0x3763e7833b0fd5 0x154a06fc6df03b1 0x243b340e1872a) (w 0x42073c00d001e 0x1fec07340e9801a 0x3c00485fc81cf 0x21aa076c809001a)))) (q (q (q (w 0x173401840f7801e 0x3e616b80128063 0x740c9809f04e9 0xaec15e82c101b2) (w 0x3e43d982290b9a 0x8f400b409f8efa 0x3661828376802f 0x217a07fc18512b1)) (q (w 0x6540fe410d88e6 0x2ce0e780b2821f 0xaba088c44b08f9 0x45645e811384a6) (w 0xf7208bc4230b65 0x5208cc5650c72 0x44200ac8b511ae 0x160c23141118752))) (q (q (w 0x51e2f985868277 0x141a0a4c39b1095 0xcc20a6c1e303da 0x6843b682750092) (w 0x6d4128823682ab 0x5ae024836a82cf 0x6fc32e416d8326 0x94c13a416f8b2e)) (q (w 0xc0425b4177849a 0x536025814c82f3 0x5ee39485690e59 0x21920c7c19f02d5) (w 0x40c01c41918b9a 0x65e07c87c6832b 0x24006817104f5 0x6662e68079001e)))))) (q (q (q (q (q (w 0x68e15c81e505a5 0x69617382eb0801 0x7fa0d6c0731285 0xb643d741af80ea) (w 0x3202ec00100ba 0x21540ec41b384b2 0x8340fd41b591f6 0x64c0fe41b78392)) (q (w 0xe5c0fe41c38426 0xdea0e3c5cd0326 0x3406b41d98b9a 0x3c006810a81af) (w 0xa6c14881988217 0x3da0edc5cd04ee 0x13a42a440f7901e 0x340b8827483bb))) (q (q (w 0x3d43f941df8012 0x42c15c41e18e4e 0x1e40ed410b81ae 0x78e162800c83b7) (w 0x3a2085c61b0215 0x77a074c009001e 0x18320efc5cd0c36 0x7960068009001e)) (q (w 0x34004800f0c15 0x1124223863683cf 0x7b6080875c83d3 0x10da101c1330e2d) (w 0x16f207ec0fd067e 0x40c3ae4205912e 0x77e00781de840f 0xb04105c0210031)))) (q (q (q (w 0x42a10fc8eb043b 0x5c2110c15905f2 0x9dc13a81d90192 0x4e437b42258b9a) (w 0x5443774139827e 0x243b24151827e 0x79a113c00f001a 0x105c3eb41e7901a)) (q (w 0x1fb411342298df2 0x3a637480e8844f 0x8ae41884550e55 0x6c40de86650089) (w 0x2002022c2950302 0x11ec23e82290736 0xa54446422988ee 0x1f9c4d685c0846b))) (q (q (w 0x1e5430d42378fd2 0x8fe1c784688473 0x206440a85691091 0x1baa120c817103a) (w 0x6f4262424382ba 0x7920cdc5970336 0x3043e641e58e42 0x1f4c3ea86f90ebe)) (q (w 0xffc0d288e5060a 0x11c404f40c189c6 0x6962c88878813f 0x6ca125c80910dd) (w 0xa9c02941b38962 0x93636f88f880a7 0x59a036c14500d9 0x4341a3414591fa))))) (q (q (q (q (w 0x29e0a080a6821b 0x269201ec5950079 0x165c43d41418b2a 0x25e2ca809682cf) (w 0x1120aac59702a9 0x263c44c40458b22 0x182430680110c1e 0x946025833c8023)) (q (w 0x2640f2850d126d 0x97606a81e70eea 0xf7c1f682f70cb1 0x5d415c427f921e) (w 0x1fac06e85d48507 0x248427a40dd8f9e 0xb3c4d1428591ae 0xaec4d14287859a))) (q (q (w 0x20d42bb4289857a 0x692145c51b091e 0x24006800f02e2 0x166c15d80450472) (w 0x7ac14c859111fa 0xa361cf80d8808b 0xa463f084110e09 0xda42c98841109d)) (q (w 0x1e2c3c485690a1a 0x22ec3c7878d0f22 0xa6e0c082010422 0x243445a80c1046d) (w 0x19bc33888a51126 0x3743fe40c18452 0x3043ed88030ffe 0x1c4052890f12aa)))) (q (q (q (w 0x4ac0b286fb019e 0x42060c0bb00b2 0x1d9c441860f0816 0x103c06080c902ba) (w 0xac415f82b504e6 0x64c47d804903f2 0x173c2cb829b0032 0x213a008c29504b6)) (q (w 0x1ddc2b4850d108a 0x1e443c587930f12 0x180a060c78f0f1a 0x1fe436480dd81ea) (w 0x17fc2e1415d8ad2 0x1fd4286845101ea 0x5760bd815d105e 0x1b2427c850d0ff1))) (q (q (w 0x21244174165892e 0x229448388b502ca 0x5742d086bb0d7a 0x21c3f9415d899e) (w 0x209c41581e10e4e 0x5ee07a808682cb 0x207440c87230fde 0x1c940bd87f083c3)) (q (w 0x1bf2114c821104a 0x1bb4384870d02f6 0x784114815d0822 0x125c03e415d82ca) (w 0x1f8c3f087df0a1a 0x1f64d687e90fca 0x18520aec15d0025 0xffc25c80f30616)))))))) (w 0x178c450894d0252 0x1cb427e869b0d2a 0x1a1c24b87730f96 0xf3899e)))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491069),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,343045836833112709596128436143338468745377),(9,30),(10,1032516350667832778242279563290),(11,134156727763127),(12,1135039062526664878),(13,116009685147786),(14,1135030814109016247),(15,97867944616083),(16,1974465),(18,1107986675684991111),(19,1026926830194942120),(20,37783396492999086157127718),(22,8523422683936205406358),(24,8523400165938068603055),(26,8929246549407895470222),(28,8412539549813128274074),(30,133603012305031),(31,9076626847213594951815),(32,2535600817311215543840439949131810),(33,1085495068646301872),(34,1135044008248533169),(36,96768768655499),(38,792729752087707787),(41,8302034751046783672473),(42,96218878656678),(43,1107986675685212307),(45,1026926830329127080),(46,2064566),(48,12322816898391328563207),(50,1107986124788383891),(51,9187586568370605449397),(52,1058470168991416459),(54,37783396497493886268317721),(60,1026921332368310440),(61,1013416030842986649),(62,623994928667409467759575875626),(63,4612208499213330038834),(64,68613661539609205741576364),(65,1544798451580682290),(66,5111781311226231937892171847663784),(67,37783396492986990186438682),(68,101717107884201),(69,1135043461781430389),(71,8486502187386772472008),(72,123708749971630),(75,133605830877365),(76,76171477310752275358351477),(77,74962256293718160435437736),(78,37783101309053013277777946),(79,15101321294),(81,1974446),(83,386577386038278509654456906192164514570246),(84,103367622207080622914215958),(87,1049434931854647462),(88,309521584070621487252885815338),(89,97868280340619),(91,1085473625350725802),(92,1135041812513841332),(94,96218878623883),(96,41875712516422083885290726331291729974),(97,810742502202212376),(102,9150566931049000927325),(104,106115288719534),(105,8523413698176957669511),(106,1053941280395296874),(107,1026919682631098536),(108,12322888959833724805134),(109,9076626847213997572243),(110,103668746483508099321872398),(111,8892141388229699272872),(112,1562812299193499698),(115,1008905284121591904),(116,810742502202146832),(117,129758144512175),(118,1035926881885814886),(121,849302500769920192937173977531668327383399743050773115076307738312718),(123,1089970077414260850),(124,65),(125,309521584070549423607439925273),(126,12765628834200420605963),(127,1116998273120706712),(133,8412697181297912905884),(134,7261726632732959085979889155498082),(135,792729753027199111),(136,106390084321065885076029457),(137,1116998273120665752),(138,9150449853404963750040),(139,9187586568371209437337),(140,9076892583233995554962),(141,1515673),(156,864774697848676383),(157,76473450484243694521901232),(160,134156727894199),(162,5111783788617652277633343510962343),(163,10884029392041627942946),(164,299615645461932311582263738393),(166,1058443230822129803),(167,36574175471427282584936465),(168,83569393803297),(169,16577749175),(170,1040432681274704047),(171,1121523865061097655),(172,124806650757288),(174,188590895143655014363789668368731758283896110358642702),(175,1135041812513890484),(179,1044962122311065775),(180,1324087979945549830),(181,8228076619823022727334),(182,8228076619823022727337),(183,1040455771153162409),(184,91819019944070),(185,94018043199622),(186,98416089710726),(187,135252212621478),(188,13208337187768711635017),(189,37783396492986990186455069),(190,95117554827398),(197,16242262243),(199,8228076619823022727303),(200,8228076619822955438215),(202,8412539549813128274059),(203,16644571256),(204,68916999790148436817674390),(205,1040455771018895529),(206,986403781008244890),(209,9298023803246062305434),(210,1121502422369714342),(211,76171255940846431783051471),(212,34155733468823776454246414),(214,932341341543014539),(215,932341341542989959),(217,134701718503563),(218,68915892985504014445936782),(219,96218878451854),(224,981870491076845706),(225,824254950418817166),(227,8228072111824878878862),(229,3514715),(230,623997044508990752148120076468),(233,1062978716488294539),(235,202868284883052),(236,1004403884255756423),(237,68916999790144038502604950),(238,1085481872895901865),(239,68916999794653686249390248),(241,1139536061594402955),(242,810742502202245148),(243,1080962878159519856),(244,123314123386407214983479362),(246,7084256874667378262080),(257,7084252339176946802719),(258,1562817797959811164),(259,7084256874667915132992),(260,4612172460519363706909),(261,138553499066542),(270,15033966766),(271,1835182),(272,71032435610616092207415452),(274,8228076619823156764810),(275,981883686357368922),(277,9298275991627162722397),(280,1860030631871299598),(282,1085473625350676640),(284,74355727118865170120900728),(287,1058466322848464977),(288,940910601112829854805629280358),(289,9150454343808974782480),(293,8486371567602402451558),(294,9150670557827942449320),(295,15705358563),(296,73148203427426782699184267),(302,517271073432330506543137326257404762095713),(319,599233709365912279163365113994),(320,1612380482799722594),(321,765696608847347846),(322,1032479775976032704315389599826),(323,1116998821735538808),(324,136352395231352),(325,4908907692751887070099836564471968),(326,100949475365900790123339790),(328,1053925883809448025),(333,2810231496167667394054566953913457795684114486),(341,9335169527061703000269),(342,36574286156395326617550880),(362,1573046),(365,1121523865061089449),(390,2974055),(401,8412701699742960402574),(402,6567734527056520831059),(404,69520577260741613749321862),(405,1013431976714641568),(414,73148203427453171515146379),(418,4612208489316651565088),(420,106114550431912),(426,8670987648019868278922),(428,70730351783723065471516810),(448,1878069772211347548),(451,8301904116418201403526),(456,2941263),(457,16711925943),(458,3039579),(460,27808651514382943346966542),(470,1085492868750647503),(480,16443654365),(490,114852565094406983399596124),(516,15503966391),(519,96768768532615),(522,13651153631026661310546),(526,98967724851368),(553,29319808829438021958082586),(562,999920078253867155),(563,1878051077896093722),(595,76171477328801312108085426),(608,284755528844466903997535723546),(619,1589829498911146026),(620,1085463728873414798),(629,869296445190422700),(630,9298240006267967209642),(632,1044962120432017583),(641,1085463729074946190),(652,34760011924706101771681818),(654,133605831098551),(656,1085496717980573866),(658,136354476007629),(661,9335169526511208620205),(663,123158188392481),(664,74356022203704008348475417),(694,4612208489316382670877),(702,15089733908562725388294),(713,13577348635934797389872),(724,299615645461891783585207615510),(745,8486502186836680622214),(747,3416349),(750,15089887040847405711394),(752,3481969),(755,3547417),(765,80273610948638),(771,129204361674894),(773,1080944184179867760),(776,113811198886027),(781,1026919683100868776),(783,12953436328),(784,1801469541252227090),(785,1085486820698218641),(786,15532703509397612847192),(788,864790096045736000),(789,7084360468456138932288),(791,12953436284),(793,1544778107864006670),(795,15052993570294320398402),(797,1715937986267119704),(810,1562792506373488654),(818,133603012305062),(827,104576695564619044209549341),(828,4746653366775988860020702597177544),(831,13208413754460270772294),(834,12987016787981905403921),(835,309521584070648513799190675530),(838,864757655418904640),(840,2454451368833296762607008112574506),(841,32342566145363964701524006),(846,15101239470),(853,29319808829433623911571482),(855,3039591),(856,3449203),(863,34156139369260888915304480),(864,34155991763778151360233489),(868,12618090910408166268950),(869,12618090910408166268998),(871,13577348635934461657136),(877,12765628834750780792858),(895,1117015863091470423),(901,9150449800622499168281),(920,1135012671227568284),(938,824252201505603735),(942,864771402066083904),(945,98967590600790),(948,98416425255046),(949,1135030266030686301),(950,1040432681274695830),(951,564555066033151200969620537478),(952,1914088672081821738),(954,1135006073687965820),(970,135255299653752),(977,999920078253867165),(1049,1135039063265132714),(1052,3383655),(1054,3449209),(1059,284755528881373903497283764246),(1061,299615645461932312132019552281),(1063,13872496542763753201752),(1066,8412584591307564245134),(1067,36574286196931022469922886),(1068,13577312602188029493265),(1069,3481959),(1073,1108019111345447062),(1078,1139516270921973824),(1080,68915892971992665942253714),(1082,34760233285634986286137366),(1083,8154325639884241059904),(1086,10537107520),(1087,1040455772025577638),(1091,3514721),(1092,3481935),(1093,1121520015226888345),(1101,8412728729038447321295),(1103,8301989711202151415872),(1104,3449175),(1106,3383639),(1111,510089327871905458889097920526),(1113,2892119),(1114,3416445),(1115,1035933472713662528),(1116,12953460822),(1117,1135013221050491004),(1118,101716571013289),(1120,16309272759),(1121,833262149740863630),(1122,129204428857510),(1123,129758144315567),(1125,824254950485901447),(1128,3383631),(1129,1094503914349478027),(1130,29319698108434585984573454),(1131,3416411),(1132,972865490711134356),(1134,31435871735624143372337174),(1137,1040432130981970062),(1139,1121502421899878560),(1140,8929088872837496332352),(1141,1573038),(1142,13208413754460270542886),(1149,869295345141883022),(1150,136905708314808),(1151,1107986675685073043),(1153,15772237997),(1155,3383659),(1157,70730351783723065270190218),(1158,3383667),(1159,70730351788228314701971594),(1160,1715930288477519914),(1164,2028448957264014187361744988487686),(1166,13872496542212319518776),(1168,3416435),(1170,1612416766616289350),(1172,8191291231260732743815),(1174,9113556364152797864000),(1175,1711436585998639196),(1177,128104850071694),(1178,16242229475),(1180,129207784136843),(1181,129207784038539),(1183,3481963),(1184,11745468558),(1185,96218677321870),(1187,8560226104488653357120),(1188,1711436585461702748),(1190,3449191),(1191,255044967790932805512935505942),(1192,9076843042536300937305),(1193,609136624995802943440812924992),(1200,74357940890290749482926144),(1202,9187586552975295127721),(1203,1715930838837313578),(1204,3894579199952133019351631326871566),(1205,106115020226720),(1210,9150598492535645274264),(1211,133602945089690),(1213,12987016787981636993041),(1215,133602945056918),(1217,75264635363083714307678375),(1219,3514711),(1221,279805582297415733729370046486),(1226,13356005721448725102666),(1228,29319698144468883111936022),(1233,1116991675178483832),(1235,12987052816778924392473),(1237,12765628834200420999194),(1242,123706736386201),(1247,999912930287337553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1779136 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2074120850d12cd 0x125c05840f381e6 0x2c607988171056 0x133c2b4863b125d) (w 0x2c440a881f104a 0x125c48889488163 0xa4438387030e1a 0x2c603e80b10822)) (q (w 0x208428689671291 0x4a079c82f104e 0x111419980f30162 0x1f40ae8465033a) (w 0x10f4066407d8126 0x241c3668949088a 0x206c286849709f2 0x20b441888291046))) (q (q (w 0x33c03b80a500fa 0xad413980bb081e 0x7e402c81c50562 0x3040c988fb0092) (w 0x4403d815b02c6 0x96c2e785970536 0x4614a81ab0256 0x1e0417e823f0ef9)) (q (w 0x2a41ff88590a76 0x1aec36188a50bc2 0x104426780bf109e 0x102437987890e66) (w 0x1dfc3708569136a 0x1e3c3c680190f22 0x80410888bb0446 0x231203ec0110302)))) (q (q (q (w 0x30600c80b18326 0x1e4c389817b0f01 0xe7c11840cd8f1e 0x1df435d830500c6) (w 0x133c20881a70b42 0x1bcc39980cd0ad2 0x1e4c3bf86e10f12 0x2c43c7878d0f22)) (q (w 0x30403d815b02c6 0x102403e8011126a 0x1f611d81748023 0x1dd4061806d03c9) (w 0xc31040c18132 0x1dd4205856c8007 0x39c0f287630132 0x4ac15f82bb057a))) (q (q (w 0x1a1412186fe81e7 0x170c36b88870412 0x2014095822b0e56 0x208c28682871062) (w 0x3cc3f388311052 0xaf40e884ec81e7 0x102449a80f302b7 0x3b2079c0110032)) (q (w 0x16fc369883d109e 0x79c061850d0822 0x3543b180990eea 0xa24076c2bb057a) (w 0xaf40ad841c82bb 0x59649a815d0576 0x5840b281550c3d 0x4417082e301e6))))) (q (q (q (q (w 0x21412640118042 0x8440ad815c810b 0x268a0aec93501e7 0x9f414a80e70182) (w 0x5744b582e5057a 0x1b4c20586248183 0x9744d180990496 0x56c45c81e701ce)) (q (w 0xb9415e82110576 0x6449a80c1052e 0x3060088409057e 0x213c22283810d79) (w 0x2442b484110656 0x1e4c3bf87890de6 0x25d43c7878d0f22 0x24d407980110182))) (q (q (w 0xa2c06640918812 0x187c02984210e66 0x3043c387910d3a 0x75c2c940538022) (w 0x92c0ad80d50a1a 0x8440f38201126a 0x26420481eb0576 0x22ec02982110512)) (q (w 0x2440f582bb1172 0x56c0764053857e 0x13ac04089a30812 0xb9415e8297052a) (w 0x14e008805312d6 0xd2410c896b01bd 0x4402982bd046a 0x125c03f40119182)))) (q (q (q (w 0xb0400840538ad2 0x1fe06e80a88023 0x35a040c13d12f5 0x64c02440918392) (w 0x33642387c48183 0x35e09c81510e6d 0x129a06ec01111d5 0x1654469824f012e)) (q (w 0x26fc3d940df847a 0xccc17e86bf055a 0x1a1c24b850d10ae 0x1f143e084cf0ad2) (w 0x1f0a076c7bf0f92 0x74441940f381f2 0x24d400982d701da 0x3b600880f311d6))) (q (q (w 0x69c22283d50f81 0x1edc1e387b30f46 0xffc36483fd116e 0x1f143e489350f6a) (w 0x1aec35e88a5116a 0x1c5c26785690b42 0x47c3df87c90f8a 0x3b400982d70266)) (q (w 0x24b2076c01101e6 0x4407685cf01f2 0x171c21f40ed9182 0x93c02881410232) (w 0x18da028c8d30572 0x15ac2ee883902f2 0x143c288866f0492 0x1afc23f884b055a)))))) (q (q (q (q (q (w 0x1f043d984970736 0x1e403481ab035a 0x1ec415c82c904d6 0x133c3ad87bb0f7a) (w 0xa040ff4119839e 0x269c24b866f1072 0x1edc284844d0f82 0x424023804f0e2e)) (q (w 0x133c0e781190206 0x7f403886e48233 0x9d413e81b9029e 0x262c31587b30326) (w 0x28416287b50572 0x2ec08c875d0ed2 0x14c40a487b28233 0x78a09cc193035a))) (q (q (w 0x73c09c813d8592 0x64c08941398f7a 0x1d7411d806504ee 0x35c37b81190272) (w 0x113442341138022 0xccc26b89a68233 0x1edc21e8443088a 0x7443e084970232)) (q (w 0xb2c15c8717038a 0x9bc06780a1014a 0x1ed406b86f70176 0x1ecc0d6813c8273) (w 0x4c05f898b0293 0x1ed43df87bd039e 0xe6c03887b282a3 0x53c42581fd0dca)))) (q (q (q (w 0x64c139827d0372 0xae4162862a82b7 0x1edc260871682bb 0x57407881070202) (w 0x1d7411d815b02c3 0x44c3da813902a2 0x443df86f701ae 0x262c0e781488227)) (q (w 0x2ec06487b50eba 0x4f209cc7bf0f7a 0x1b920a4c7bd0326 0x7fc100806b0d82) (w 0x5260e781490092 0x9cc3da819302c1 0x4e40a4875d0476 0x1efc26781130236))) (q (q (w 0x4cc00941138022 0xb2c38b868d0226 0x230449a80110f8a 0x3cc07680dd01f2) (w 0x8f402840ed8022 0x40410340518b2a 0x44e39b81330e2e 0x1cda028c00b00a1)) (q (w 0x8ec15c41398406 0x4fc387414983a2 0x17ea09cc1390296 0x52e3ae813f827e) (w 0x1f043db89ab0f65 0x44c080813e82a3 0x440cb41138272 0x14406f40ed81da))))) (q (q (q (q (w 0x102c07a84c080a3 0xb5c3e287b50e2e 0x4fe028801101bf 0x11ec2be830303d1) (w 0x1b2406380c50d96 0x1efc3e287b50816 0x261c3d887bb0eb6 0x1ad420a40c5910e)) (q (w 0x3141e684970f92 0x1f143da87c10596 0xec00882d70f7e 0x8540fd403b80a2) (w 0xb0c257800d11d6 0x754282893b0a42 0x3b4008813f0076 0xee02889350026))) (q (q (w 0x4401d82d70f6d 0x1ac26c403b8026 0x11ec142867080a3 0x1f2434683cd0ad2) (w 0x112c3e287b50f82 0x31600880f90f92 0x4416580df0025 0x74414140c5818a)) (q (w 0x37406280c78292 0x1eda01dc8c10076 0xee01d801101f2 0x7e2060c2150181) (w 0x4fe10a80c58326 0x4fc35981c50ee1 0xf1c31483330a9a 0x1e8c16382c3087e)))) (q (q (q (w 0x15b41a28717088a 0x1f143e0849711d6 0x56e00887bf01da 0x52406383530679) (w 0xec0ad877902c3 0x56e00887c50ad2 0x1f240ad892d0b9d 0x4ea0adc0f90022)) (q (w 0xeb40ee413b8b92 0xaac1eb835705f6 0x1d7409d843d087e 0x1ef431482150182) (w 0x14ac162816101f2 0x3b4008815b01ba 0x22dc3d9403b8076 0xee460803a8183))) (q (q (w 0x3e400980df0f6d 0x1d7209dc10301bf 0x4240adc5fb05ae 0x4ec0ad4161820e) (w 0x37a09dc03b0022 0xec09d81010022 0x230401d801102c2 0x4e408181128077)) (q (w 0x14bc0e7805081bf 0xbea081c4770022 0x1ef4311852507d6 0x2ac06480f911b2) (w 0x11dc297812b0476 0x35c0a580b50192 0xec06e81030272 0x4406f801101da))))))) (q (q (q (q (q (q (w 0x6e4048403b8076 0xcf2048c1fd03fe 0x1b92055c00b0212 0x4b439b40b58436) (w 0x1bb206ec7170dee 0x81436d40df826e 0x259447340ed8a1a 0x4c406f41038552)) (q (w 0x1c7c098874081bf 0x1c3a089c1390f72 0x37406f86ef0286 0x37e163800c81bb) (w 0x4b61b68365118d 0x4c61f683f5002d 0x9da09bc3391231 0x4e60cc807904a6))) (q (q (w 0x4e40c988bd04f1 0x6cc033800c8273 0xb6c0de804880cf 0x7fa033c0670326) (w 0x8ec13581750046 0x50e01188ca8277 0x151c04783670cf1 0x2c40c5408f8766)) (q (w 0x3fc03c81b902de 0x52e0d0876d04f6 0x73c084875503ed 0x586222894882b7) (w 0x132082c1050071 0x4ec13c404d8016 0x5960e8819304ea 0x48c093865502a1)))) (q (q (q (w 0x4940a8416f86e2 0x195c44488d706f2 0xdc40b784010cb6 0x13cc19d873702df) (w 0x25a20bcc42b060a 0x5c3e2417b8182 0x94c0484197878e 0x4da0ccc8eb0f7a)) (q (w 0x247401b8033012a 0x39407184fd01fa 0x179c49f88d70d76 0x197c32d8657114a) (w 0x2fc1e686c910ea 0x7bc09c4033826a 0xcec3e081d1118e 0x1aaa01bc7bd0666))) (q (q (w 0x1d4048409581ea 0x9ec13c81730466 0x3960e785cd00ca 0x3940c982c30c51) (w 0x23ac3de82c70272 0x6da09bc5cd05aa 0x70415c41a780d6 0x7060e482c70166)) (q (w 0x9643b580170199 0x35c16282c3081a 0x1ed400d82250dee 0x70431482650176) (w 0x64c3dc87b704d6 0x114a00bc2d511d6 0x2582066c119032e 0x3c406684030816))))) (q (q (q (q (w 0x65415c87170226 0x70400b81cf0366 0x1ef405d826504d6 0x1ee43db87b50b9a) (w 0x5e16a88eb0326 0x73c03989410271 0x173416a88eb0f7a 0x18a4481824e832f)) (q (w 0xccc1e382550a3a 0x25422980cd0f8a 0x1bdc05f840d0232 0x5c411d82770236) (w 0x1c5c08980f5032e 0x6840c98017026e 0xb544758737033e 0x1edc23a87b50b9a))) (q (q (w 0x1cc0ba40178f72 0x3941198091035e 0x173413d827900ca 0xff44598080812b) (w 0xf3420687c30dca 0x18ac37b82150426 0x4ec0c8816b0f8a 0x9843b4823d0466)) (q (w 0x1ed416a88eb0e6e 0x8c0cc40818176 0x1ef447582d5012a 0x1efc0a787c2819b) (w 0x13c43e386e50a92 0x6e41c1807106fe 0x3c04881bf053a 0x1bdc066875d02ee)))) (q (q (q (w 0x9d40e0827d0236 0x2543db85cd0102 0x18443de88eb05aa 0x1ee44758475002e) (w 0x9d40bb8090802f 0x23ac2e682d50f7a 0x30403188d48103 0x35c26586e512a2)) (q (w 0xac0c581c31266 0x8f4119861b0322 0x1ef404082610ed2 0x1ee42e682d50e6e) (w 0x181c00b84730f66 0x23ac0ff81cf0392 0x9ec0e380788103 0x1ef40ff81c90102))) (q (q (w 0x2062e682d511d6 0x62c069806f02f5 0x7440e781f302e6 0x4e204ac0590f66) (w 0x35c206809500aa 0x9e4032811b0dee 0xb5447587bd12fe 0x1ed423987b90b9a)) (q (w 0x68a032c081002e 0x41409d80a10592 0x5fc0e480bd02fa 0xb5447587bd030a) (w 0x7e11d801e812b 0x33617e84f1116d 0x100c20580670f8d 0xe740de80cd1332)))))) (q (q (q (q (q (w 0x5dc372852f0c36 0x1d7408d806b04ea 0x1ef40fc801f019e 0x1ee42e682d511d6) (w 0x2ec23987b30f6a 0x1940408023012a 0xe3c4a34067802e 0x3344cc81a901a7)) (q (w 0x94c206800f037e 0x5ac06486f701ae 0x19c0e781f302e6 0x19405d8023012a) (w 0x23ac3de808100b2 0x1ecc3da87b905aa 0x253a007c01708e6 0x1d72032c98b01a6))) (q (q (w 0x76c033c6e5034e 0x1bdc46a811b11fe 0x1ef405d80bf024e 0x1ed43dc85cd0e6e) (w 0x3040c9819f0f66 0xb54475800f0342 0x192040c01708e6 0x13343e1839d016a)) (q (w 0x20446e898b129e 0x6343d987b50f72 0x3c0d080c10f7e 0x5c23982d511d6) (w 0x12c05c844080cb 0x2504164823d0782 0x73c08481b30572 0x23fc2d9875d04b2)))) (q (q (q (w 0x102c37b87c70236 0x1ee42e68403081a 0x64c0cf80170f6a 0x20616a88eb001e) (w 0x44c161862b0209 0x3c0c9808100ca 0xb5447587bd002e 0xb0c47f80dc801f)) (q (w 0x5cc31585cd04a6 0x5e16a88eb039e 0x146400ac0150f89 0x1f241ff84510cae) (w 0xb0c16280c10e2e 0x23ac11982530062 0x1ed423885cd05aa 0x474007846f0f6e))) (q (q (w 0x19a032c737023e 0x374097811b11fe 0xb5447587370e2e 0x7b401c40678b9a) (w 0x1943148067032a 0x19616a87bd002e 0x46c37281350ded 0x50c0ff827900de)) (q (w 0xb540cf85cd0e6e 0x5dc315406791d6 0x23ac032819f00ce 0xffa032c5cd05aa) (w 0xcec06680678c66 0x2c40b587c1037e 0x11bc3db87b5013e 0x1cdc08f8121001e))))) (q (q (q (q (w 0xb5447580650326 0x196c444837680df 0x1b941ff839f0103 0x85410980cd0f86) (w 0x23ac032806f037a 0x3c3da809f05aa 0x19639b811f0242 0x3341e680830801)) (q (w 0x8bc0de87c512a6 0x9d40b586650f92 0x1bdc38b811b0596 0x27c2e68135025e) (w 0x3c23787b70f6a 0x64c0328403023e 0x1be39b88eb05aa 0xa74041c70b0ded))) (q (q (w 0x1b94109816b0236 0xb54475819300de 0x18a2037c0650f6a 0x1f1c1498095858e) (w 0x46c37b80dd0822 0x1bc03287b505aa 0x1ac02b875c816b 0x2d40c7801703f6)) (q (w 0x1bc2e682d511d6 0x4b4098846c80d7 0x1f0404384930f8a 0x1f2404e87c7011a) (w 0x33c38b811701de 0xb0c12c8257058a 0x76413b8017003e 0x1edc3da809f0b9a)))) (q (q (q (w 0x474095800f08de 0x1e403284030e6e 0x83431487bd05aa 0x1ac10d87c300de) (w 0xa4c041408d91d6 0x834314808d0236 0x1ed416a88eb00d6 0x652032c06f00ca)) (q (w 0x23fc0c8875d002e 0x4bc37b87170236 0x1bc03286e5026a 0xb5447587370f7a) (w 0x119c32440178b9a 0xdc3e28379079a 0x684135823d0182 0xb5447580bd0166))) (q (q (w 0x1ed4238809f0b9a 0x196007846f0f6e 0x180422880870029 0xb1409487c70f92) (w 0x76c0d980bb022e 0x3d403280790c52 0x1d740e781950e2e 0x1cdc3de88ff0322)) (q (w 0x1ed42e682d511d6 0x5c007846f0f6e 0x1f0419d8398802f 0x1f240e880f508a2) (w 0xb0c162801f0e2e 0x9dc0ec80c1019e 0x23ac39b82330062 0x11c404f85cd05aa)))))))) (q (q (q (q (q (q (q (w 0x1ae007846f0f6e 0x1c5a02bc5cd00ad 0x1ef406f806501ea 0x3c23787b70e6e) (w 0xfc3ae40658c52 0x1ac315805700ca 0x173416a88eb002e 0x21c00a8682802f)) (q (w 0x1f0c3e3845111da 0x14438b81170f92 0xb0c12c82c5039e 0x1edc3da8171019e) (w 0x6340ec827708de 0x3043df85cd04ea 0x11c447582d50062 0x25c4744015801e))) (q (q (w 0x7443e0824f02f2 0x9dc3df8015003e 0x6dc03c86290062 0x16403181250dca) (w 0x23ac39b87bd002e 0x1ed404f85cd05aa 0x56007846f0f6e 0x5e05e825f0165)) (q (w 0x18ac3ae819f00a9 0x541298629002e 0xe6200bc8eb05aa 0x1c5c3e480c108a2) (w 0xdc07881a100b2 0x9ec4a082c70592 0x5c11d801f0572 0x5412986290c56)))) (q (q (q (w 0x27c2e682d511d6 0x3c23787b708e2 0x104419d8066802b 0x1f1c02c80bf0f82) (w 0x24437b81d1019a 0x46c04481bf053a 0x1ed404f87370f7a 0x604007846f0f6e)) (q (w 0xb5447580150326 0x18c0408400802f 0x1f0c37283cd073e 0x84c05d87c5019a) (w 0x9e433281bd042a 0x540c9801702d6 0x11bc04f87b50f6e 0x23ac39b85cd001e))) (q (q (w 0xe7c372400f85aa 0x2c409f82130f86 0xddc19d87c103a2 0x5616a88eb06f2) (w 0x5440a9806906a9 0x100405d812304f2 0x192432588d71142 0xf342158737002a)) (q (w 0x23ac0c986650f8a 0x55200ac37105aa 0x5e45b80cd037a 0x181c3e0833b02dd) (w 0x1cdc00b801500b2 0x1f143da83cd0856 0xb5447581930cca 0x14441238146802b))))) (q (q (q (q (w 0x13e42a9854d02d2 0x216c49f8921097a 0x125c200865b0cae 0xdc17e890a806f) (w 0x66c02f87c30f7e 0x7140e786e5042a 0x70c0fe87c10316 0x16409386071286)) (q (w 0x1cdc16c875b0f76 0x23ac0c981ab001e 0x153201bc7c505aa 0x248443e84f90082) (w 0x196c32b8717127e 0x1bdc054813500fe 0x9cc2c880c90f8e 0x1d43ae823b04ea))) (q (q (w 0x1d6c0e281cf1216 0x6ac00787370f62 0xf3400a87b3006e 0x19943da842b0f8a) (w 0x1f0416a88eb0326 0x8ec00f8272806f 0x64c0d781ad0eba 0x10a01fc2d511d6)) (q (w 0x1ee43e1808f09d2 0x2ec3e3803b006e 0x9cc24b83030b22 0x55411d87bf04ea) (w 0x1d40f986e50eba 0x3c3e0890b00e2 0xb540c986650f8a 0xfc0e7842b0f6a)))) (q (q (q (w 0xbf447580150f66 0x12dc2cf854c806f 0x1044019885b1242 0x100437b865b0cae) (w 0x164405d80c90f8e 0x1efc13a8273092e 0x1b943ae81550476 0x1eec038807503e6)) (q (w 0xf3439b87b10eb6 0x71416a86650f8a 0x23ac0e887c1039e 0x154c357867e8083) (w 0x9cc2c8822f0f8e 0x1f0c015849704f2 0x59c10a83150f7e 0x24cc0fe83591216))) (q (q (w 0x1f040c580370082 0x1ecc01f81cf03a2 0x3c21583cd002a 0x23ac0c986650f8a) (w 0x19fa00ac7b505aa 0xccc3e184fd061a 0x1d40878323042a 0x8ec15b81750f8e)) (q (w 0x1db413985910f7e 0xb540c987bd04f2 0xde47581cf038a 0x104443b86870f85) (w 0xca43e3803b042a 0x165c2c883330f7e 0x9d437b819d087a 0x1da408380c9014a)))))) (q (q (q (q (q (w 0x1f14007802b0eba 0xb5447581930cca 0x10600a87b70f6a 0x1db401b84970f7d) (w 0x19943e282fd0082 0x543db82d50326 0x173a01bc8eb039e 0x1a443e14041801e)) (q (w 0x80410a838f0666 0x1d42078929071a 0x68a028c8eb001e 0x1ee421e845f08c2) (w 0x1d7401d8107014a 0x604007826f00a2 0x1efc47581cf038a 0x14616a85910f8e))) (q (q (w 0x1d408781bb005d 0x144139823b02ea 0x21fc3df84970082 0x543db87c5006e) (w 0x64c332818b0f82 0xbe47581cf05aa 0xde11d82b704fd 0x1044031839f115d)) (q (w 0x85437b86e50f86 0x8c20780cb0386 0x1ed416a88eb0e6e 0x243a028c0bb0f66) (w 0x1d7202fc107014a 0x16443e3805f00a2 0x5c01b827504e6 0x3c0e7802f0f66)))) (q (q (q (w 0xb5447581930cca 0xb52017c0150f6e 0x7fa028c8eb0286 0x1443ae810904a2) (w 0x64c332800f003e 0xb5401780150f6e 0xe44146405191d6 0x84c02c867f0dca)) (q (w 0x7e40ff87c7092e 0x9e43b685910f7e 0x1f0c3d9801700a2 0x1f04017813f007e) (w 0x23ac0c986650f8a 0x59200bc7b505aa 0x231c282835302a6 0x234435085390a16))) (q (q (w 0x334372839f06ee 0x6f410987c30f66 0x4fc01f80590402 0x5c0e886070162) (w 0x23ac0c980150f6e 0x1cc40fc401585aa 0xae409e803904d6 0x23ac0e782d50f7a)) (q (w 0xbe162886c802f 0x4f4128873102b5 0x2c08481050572 0x238c3df403f839e) (w 0xf3400b8179008e 0x1ef43da803f0f6e 0x73c00a800f05aa 0x25200bc7c511d6))))) (q (q (q (q (w 0x5340ff403f8586 0x73c135807903f2 0x11c01a893880a3 0x5c3e080510572) (w 0x73c00a82d50f7a 0x21c3db401791d6 0xae43e380f10212 0x1ed42c887170f92)) (q (w 0xd613b803f005e 0x10da01fc3cd0f69 0xcec01f8553072a 0x1edc28487c1092e) (w 0x1efc0788109009e 0xd4117876d126a 0x23ac0e787c5002e 0x19da027c2d5002a))) (q (q (w 0x125c39b803f01c2 0xb54475876d0f7e 0x14600780aa807f 0x12c4ca85030f85) (w 0x1acc49f80510666 0x74c3e084970f92 0xd4398807903de 0x1ef409e81cf0072)) (q (w 0x23ac3b687bf002a 0x7da028c7c505aa 0x1f1c12885031306 0x1442a785670ad2) (w 0x1f0424b803f0f6e 0x1c5c39881ef03a6 0x13c09e80390f92 0x1db43df800b001e)))) (q (q (q (w 0x5c01a8079045e 0xb5447581cf0f8a 0xb5446080150f7a 0x5241274017801e) (w 0x68400d80a10a3a 0x6e01e86650eba 0x1f0401ec3cd02f1 0xfe49a83550f6a)) (q (w 0xb5447581a10f7e 0x1f14215801706e2 0xf443f87be809f 0xac30387c10316) (w 0x1f1416a88eb0046 0xf406387c080a3 0x28413a85970f7e 0x1ed4028875d0ed2))) (q (q (w 0x23ac00d87c5009e 0x13a028c01705aa 0xb5413982770b2a 0xf43da404f80a2) (w 0x8f401f87c4807b 0x1443b687bf009e 0xdc416a88eb0856 0x18ac02a403f802e)) (q (w 0x1ef4139823300f2 0x13e16a88eb002a 0x1f1c04280290f85 0x1f240e481f10f82) (w 0x57415c81490b22 0x1d7411d810704ee 0x1f14027818d033e 0xfc3db8017002a))))))) (q (q (q (q (q (q (w 0xb54475876d0f7e 0x13c2ca8862809f 0x52402f404f85aa 0xdc0a14051820e) (w 0x1d740cf80230c0e 0xb54007837100a2 0x18c06c403791d6 0x86c2a086e5071e)) (q (w 0x13e43e184cd0a16 0x216c49f867f096e 0x10441ff865b1112 0x3043e381c5092e) (w 0x16440a1840f0f7e 0x1f0401b82750b2e 0x8c06586070dee 0x1ed4028875d033e))) (q (q (w 0x13c05d801b0f8a 0xdc400b803f0f6e 0x3c16a88eb0e6e 0xecc23f87b8802f) (w 0xe3c372822d026a 0xed436787c2806f 0x104444386a1006e 0x13f43e38699120e)) (q (w 0x1efc13a84970b22 0x1bdc10080790666 0x7241c6887f071e 0x24a4065840f038a) (w 0x67c0d780750056 0x5400787370f7a 0x1ed43e280170f66 0xb5400d818b0f82)))) (q (q (q (w 0xecc086402b91d6 0x1a543e187b7129a 0x1c5c27e868701f6 0x125c19984110f72) (w 0x174c3e3803b0586 0x36c2cb85910f7e 0xb5439b81f103e6 0x1ed400b87b3001e)) (q (w 0x23ac31581c50f92 0x166c0424037802a 0xfc1c987c6807f 0x5540e48015001e) (w 0x119201fc2d511d6 0xc2c001404f82c2 0xf3407e84010aa6 0x72c366804f0f6e))) (q (q (w 0x1a6448388a10d62 0x1f0c28684f90d2a 0x5543df8497007e 0x7143158245006e) (w 0xb6416a87b10eb6 0x1ed43e2800f0e6e 0x1f243ae80930f82 0x7c475801502ba)) (q (w 0x28406480a50dee 0x2ec015875d0ed2 0xe16a88eb0036 0x74400f81430eb9) (w 0xe16a88eb0006 0x1cc0ff82710081 0xb544758003039e 0x173a001c0170f66))))) (q (q (q (q (w 0x23043e2803504da 0xb540018015001e 0x73c3d9807303fe 0x5c200dc01711d6) (w 0x9e413b819f0476 0x5d413681ae8057 0x21c38b40358476 0x3c408381010f6e)) (q (w 0xae40cf81710f92 0x5401a8273005e 0x1f1c3da80170f66 0xac2ca87c50b22) (w 0xb5447580030036 0x227c1eb8464805f 0xbf4485838b1136 0x174c3dc83330d26))) (q (q (w 0x67c0fa81710076 0x1e424b8273031a 0x7140e881c90f82 0x16543e387c5005e) (w 0x1efc00d802b0b22 0x5c3d980030eda 0xb5447587bd002a 0x2b41924003801e)) (q (w 0x179c45280e307fa 0x133c2d386c70d76 0x18a40df80430f86 0x4d43db810704a6) (w 0x1eec03886e50066 0x3fc13e87b10eb6 0x1f1c2088737017e 0x71408d86f70b22)))) (q (q (q (w 0x99c3da819903e6 0x7443e084970006 0x1f142cb87bf11d6 0x152200ac2d50b2a) (w 0x196c1c7885b124a 0x16a41ff88af0f86 0x5400bc7b30182 0x7440f987c1092e)) (q (w 0x1f143df827d11d6 0x104439b80bf0b2a 0x46c37b85910f8e 0x165c3da819900b2) (w 0x5600182d504ce 0x1c00a803b0f71 0x4543e38597001e 0xc08d82d50b22))) (q (q (w 0x1d400b400791d6 0x1f0424b80070eba 0x16408a81d103e6 0x1f1405f81990822) (w 0x99c3df87b50f8e 0x1cdc2cb85910b2a 0x1bdc13e82d511d6 0x3c2e780030236)) (q (w 0xc1318040800f 0xb4a003c00705aa 0x10fc129845f08c2 0x5401e87b6802b) (w 0x52c3df803b0f72 0x1400782d50f7a 0x1cc3d9804b008e 0x3fc3e3800711d6)))))) (q (q (q (q (q (w 0x3e3e280030236 0x24ea00ac2630571 0x3c0a587c1126a 0x11c00a811b0f7a) (w 0xc4758007039e 0x1cc4024400f85aa 0x4f415c803904be 0x73c4bb800f053a)) (q (w 0x1ef416a800311d6 0x2504007c007008e 0x94c006401591d6 0x3c46187bd002a) (w 0x23ac00381cf0006 0x1c1348040800f 0x1dba001c2d50006 0xa003c00d0012))) (q (q (w 0x58c172400381f2 0x3642a81fc8013 0xa004c2230011 0x22ec0b6400f857a) (w 0xaf415f82bb0216 0xb0402e801d1026 0x1e3a00ac62f08de 0x6c43c88665010e)) (q (w 0x1c4c30f85b9008a 0x1840534017857e 0x180430285d71112 0x1ec37980bf0252) (w 0xe7c031812f002e 0x2407a84510dc2 0xafc30f87130356 0x1e343c2877b0ea6)))) (q (q (q (w 0x4c23787810efe 0x16e400e8021013e 0x1da00bc0150002 0x63c47d81930092) (w 0x7423882110012 0x5c00a80010b72 0x3b40a0808a8013 0x35425888fd01ea)) (q (w 0x42c0ac81e508a2 0xaec0f382270442 0x7415e8009057e 0x8400a85b90002) (w 0x11c42e68013013e 0xaec001400188de 0x3c0c981e70013 0x8cc4388002801f))) (q (q (w 0x3c406827303f2 0x79a005c1cf0016 0x94c0fc88bd03d6 0x2c0e7800f0027) (w 0xa5415e81e68017 0xa007c00304a6 0x17342c880158022 0x2e005800f0056)) (q (w 0x3e0f382950005 0x3e007828f0005 0x99400781c90025 0x11c305400f8016) (w 0x4e00581ff0286 0x20344a08009000d 0x64c0cf860b008e 0x2c00f82b90026))))) (q (q (q (q (w 0x7e443880f2800f 0x2034003823304d6 0x6d2003c00b003e 0x72440680030576) (w 0x5ac00a4009800e 0x3c00481f503e6 0x7340ab4007800e 0x8f405780098b22)) (q (w 0x164447e861b0326 0x3e08b80ce8017 0x2c00c8023070d 0x8408182c10562) (w 0x1644119823b02fe 0xaf430d401384c2 0x164447e82330026 0x23f4013401384c2))) (q (q (w 0x6200ac2610b22 0x8cc160815f001e 0x4c01082610b22 0x3e11e823b0046) (w 0x3c16082b10015 0x984119801502fe 0x7e4107861a8017 0xa007c233027e)) (q (w 0x941358233001a 0x9842c888fd00fa 0x3400088ea801b 0x5616080188027) (w 0xe4c009800d043d 0x21c415881f6801b 0x28c0e7800e8027 0x34130859111fa)))) (q (q (q (w 0x8ec067400f84d6 0x52002c00d000a 0x8ec005888b0026 0x23f4007826b0466) (w 0xc00282610b22 0xa742738008800b 0x9e401681448013 0x164430d829d0012)) (q (w 0x160028233047a 0x2615880b7043d 0x202406a850d00a5 0x56411c809b09da) (w 0x173430d877501ee 0x844062400b845e 0x8cc11e80070016 0xaf415880090032))) (q (q (w 0x3ac40540078582 0x1aec486854f092e 0x105c40484eb0b4a 0x30c25684af098a) (w 0x56407389a30132 0xa5c14a861b01ee 0x1734003827d04be 0xaf4119823d045e)) (q (w 0x1e5400240078582 0xb04003859b0532 0x77a002c5cd057a 0x82c003c2bb0326) (w 0x17342cd8795057a 0xb0414c8005034a 0xaf4003821c8013 0x1e00285cd04ea))))))))) (q (q (q (w 0x21406a80291019 0x28402b814903e2 0x50407b8813031a 0x60c0c484b10956) (w 0x3a2005c8091022 0x1fb4099880d0222 0x4243a28219042e 0x5c40e782b9009a)) (q (w 0x24bc36b88870016 0x9d415f872108aa 0x3dc0ec85cd04ee 0xaf40c484ab0282) (w 0x12c416088130306 0x1fec40887870062 0x160048005000e 0x204c03682bf0e41))) (q (q (w 0x1c040a082c10132 0x12c40c388110ff6 0xa5c13e80090956 0x1e0028295051e) (w 0x1c068829500b5 0x16440084005800a 0x42003c5cf0b9a 0x40084009800a)) (q (w 0x42e740098012 0x1a000c0090b22 0xa000c001000a 0xc000805d0582) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h23 h31 h55 h59 h61 h79 h93 h94 h95 h97 h107 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1779136 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4137,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1182,(R (R Z2196 u47 47) u59 59),Z3462⟩,⟨Z361,Z1401,(R Z2461 u64 64),Z3784⟩,⟨(R u93 Z650 93),Z1752,Z2733,Z3933⟩,⟨(R u82 Z907 82),Z1995,Z3003,(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4159,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1224,Z2267,Z3559⟩,⟨(R u65 Z443 65),Z1432,(R Z2539 u97 97),Z3826⟩,⟨(R u31 Z732 31),Z1824,Z2783,Z3954⟩,⟨Z961,Z2025,(R (R Z3092 u59 59) u64 64),Z4042⟩⟩,⟨⟨(R u1 Z207 1),(R u93 Z1280 93),(R Z2327 u125 125),Z3656⟩,⟨Z521,(R u94 (R u93 Z1530 93) 94),Z2635,Z3861⟩,⟨Z788,Z1874,(R (R Z2906 u119 119) u128 128),(R Z3972 u79 79)⟩,⟨(R u82 Z1012 82),Z2059,(R (R (R Z3200 u30 30) u61 61) u64 64),Z4074⟩⟩,⟨⟨Z307,Z1370,Z2359,Z3733⟩,⟨Z587,(R u94 Z1644 94),Z2680,(R Z3900 u23 23)⟩,⟨Z822,(R u34 Z1912 34),(R Z2961 u125 125),Z3994⟩,⟨(R Z1100 u30 30),Z2117,Z3335,(R Z4119 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4142,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1203 u23 23),Z2228,Z3488⟩,⟨Z374,Z1410,Z2479,Z3791⟩,⟨(R u93 Z664 93),Z1765,(R (R Z2752 u119 119) u125 125),Z3937⟩,⟨(R u82 Z914 82),(R Z2008 u119 119),Z3016,(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4163,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1228,(R Z2273 u107 107),Z3616⟩,⟨(R u65 Z452 65),Z1438,(R u34 (R u18 Z2561 18) 34),Z3830⟩,⟨(R Z746 u47 47),(R u98 Z1829 98),Z2793,Z3958⟩,⟨Z966,Z2031,Z3105,Z4046⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1303 18),Z2331,Z3682⟩,⟨Z541,(R u94 (R u93 Z1535 93) 94),(R Z2645 u119 119),Z3866⟩,⟨Z792,Z1881,(R (R Z2910 u119 119) u128 128),(R Z3976 u79 79)⟩,⟨(R u93 Z1051 93),Z2065,(R u94 Z3223 94),Z4078⟩⟩,⟨⟨(R Z326 u23 23),Z1377,Z2368,Z3739⟩,⟨Z614,(R u34 (R u1 Z1666 1) 34),Z2692,Z3911⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),Z2966,Z4006⟩,⟨(R u82 Z1109 82),(R u34 Z2137 34),Z3343,(R Z4123 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4150,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1213,Z2233,Z3496⟩,⟨Z405,Z1423,(R Z2486 u128 128),Z3801⟩,⟨Z678,Z1791,Z2757,Z3942⟩,⟨(R Z938 u23 23),Z2013,(R u127 Z3051 127),(R Z4032 u23 23)⟩⟩,⟨⟨⟨Z141,Z4167,Z141,Z141⟩,(R Z1256 u29 29),(R (R Z2297 u47 47) u61 61),Z3632⟩,⟨Z471,(R u94 (R u93 Z1478 93) 94),(R u98 (R u82 Z2587 82) 98),Z3837⟩,⟨Z780,(R u98 Z1840 98),Z2805,(R Z3962 u79 79)⟩,⟨(R u82 Z997 82),Z2043,(R Z3119 u128 128),Z4065⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1323 82),Z2339,Z3688⟩,⟨(R (R Z561 u79 79) u107 107),(R u94 Z1542 94),Z2653,Z3875⟩,⟨Z796,Z1894,(R (R Z2935 u59 59) u61 61),(R Z3980 u79 79)⟩,⟨(R u93 Z1064 93),Z2080,Z3317,Z4107⟩⟩,⟨⟨Z336,Z1387,(R u127 Z2416 127),Z3759⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),Z2699,Z3921⟩,⟨(R u82 (R u65 Z859 65) 82),Z1958,Z2977,Z4014⟩,⟨Z1156,(R u98 Z2154 98),Z3437,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4155,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1217,Z2243,Z3525⟩,⟨(R u1 Z421 1),Z1427,Z2513,Z3808⟩,⟨(R u94 Z716 94),(R u34 Z1800 34),Z2768,Z3949⟩,⟨Z951,Z2018,(R Z3068 u107 107),Z4038⟩⟩,⟨⟨(R Z190 u66 66),(R u93 Z1268 93),Z2317,Z3642⟩,⟨(R Z510 u66 66),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3854⟩,⟨Z784,Z1860,(R (R Z2883 u55 55) u64 64),(R Z3967 u79 79)⟩,⟨(R u82 Z1007 82),Z2054,Z3177,Z4070⟩⟩,⟨⟨Z300,(R u94 (R u82 Z1332 82) 94),Z2349,Z3719⟩,⟨Z571,(R u63 (R u31 Z1572 31) 63),Z2665,Z3879⟩,⟨Z818,(R Z1903 u97 97),Z2953,Z3984⟩,⟨Z1076,Z2100,Z3325,Z4113⟩⟩,⟨⟨Z353,(R Z1392 u95 95),(R (R Z2456 u47 47) u64 64),Z3763⟩,⟨Z627,(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3928⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1984 u47 47) u55 55),Z2994,(R Z4019 u23 23)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2163 98),Z3452,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4138,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1198,Z2223,Z3463⟩,⟨Z365,Z1402,Z2468,Z3786⟩,⟨(R u93 Z652 93),Z1754,(R (R Z2747 u119 119) u125 125),Z3934⟩,⟨(R u82 Z909 82),Z2002,Z3007,(R Z4025 u23 23)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4160,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1225,Z2268,Z3560⟩,⟨(R u65 Z446 65),Z1433,(R u34 (R u18 Z2551 18) 34),Z3827⟩,⟨(R u31 Z736 31),(R u98 Z1826 98),Z2787,Z3955⟩,⟨Z962,Z2027,(R (R Z3093 u59 59) u64 64),Z4043⟩⟩,⟨⟨(R u1 Z212 1),Z1285,(R Z2328 u125 125),Z3661⟩,⟨Z522,(R u94 (R u93 Z1532 93) 94),(R Z2641 u119 119),Z3862⟩,⟨Z789,Z1875,(R (R Z2907 u119 119) u128 128),(R Z3973 u79 79)⟩,⟨Z1021,Z2060,(R (R (R Z3201 u30 30) u61 61) u64 64),Z4075⟩⟩,⟨⟨Z309,Z1371,Z2361,Z3735⟩,⟨Z588,(R u94 Z1646 94),Z2681,Z3901⟩,⟨Z823,(R u98 Z1932 98),(R Z2963 u125 125),(R Z3996 u107 107)⟩,⟨(R u82 Z1103 82),(R u34 Z2126 34),Z3339,(R Z4120 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4144,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1210,Z2229,Z3489⟩,⟨Z388,Z1413,(R Z2482 u128 128),Z3794⟩,⟨(R Z666 u79 79),Z1766,Z2753,Z3938⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2009 u119 119),Z3017,(R Z4029 u23 23)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4164,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1231,Z2276,Z3617⟩,⟨Z455,Z1439,(R u98 (R u82 Z2577 82) 98),Z3831⟩,⟨Z777,(R u98 Z1836 98),Z2794,Z3959⟩,⟨Z970,Z2039,Z3111,Z4047⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1308 18),Z2332,Z3683⟩,⟨Z546,(R u94 (R u93 Z1536 93) 94),(R Z2646 u119 119),Z3868⟩,⟨Z793,Z1886,Z2912,(R Z3977 u79 79)⟩,⟨(R u93 Z1058 93),Z2067,(R (R Z3224 u125 125) u128 128),Z4101⟩⟩,⟨⟨Z329,Z1381,Z2370,Z3741⟩,⟨Z615,(R u34 (R u1 Z1668 1) 34),Z2694,Z3916⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),Z2968,Z4008⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u98 Z2145 98),Z3384,Z4124⟩⟩⟩,⟨⟨⟨⟨Z88,Z4152,Z88,Z88⟩,Z1214,Z2239,Z3498⟩,⟨Z406,Z1424,(R Z2487 u128 128),Z3803⟩,⟨(R Z694 u30 30),(R (R Z1794 u97 97) u107 107),Z2761,(R Z3943 u23 23)⟩,⟨Z948,Z2014,(R u127 Z3055 127),(R Z4033 u23 23)⟩⟩,⟨⟨Z146,(R u93 Z1262 93),(R (R Z2299 u47 47) u61 61),Z3633⟩,⟨Z472,(R u94 (R u93 Z1479 93) 94),Z2594,Z3839⟩,⟨Z781,Z1852,Z2872,(R (R Z3963 u23 23) u79 79)⟩,⟨(R u82 Z998 82),Z2045,(R Z3120 u128 128),Z4067⟩⟩,⟨⟨Z249,(R u94 (R u82 Z1325 82) 94),Z2341,Z3706⟩,⟨(R (R Z563 u79 79) u107 107),(R u94 Z1552 94),Z2654,Z3876⟩,⟨Z797,Z1898,(R (R Z2938 u59 59) u61 61),(R Z3981 u23 23)⟩,⟨Z1065,Z2089,Z3318,Z4109⟩⟩,⟨⟨Z342,(R Z1388 u95 95),(R u127 Z2422 127),Z3760⟩,⟨Z620,(R u98 Z1735 98),Z2700,(R Z3922 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1979 u47 47) u55 55),Z2978,Z4015⟩,⟨Z1158,(R u98 Z2157 98),Z3439,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4156,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1218,Z2261,Z3528⟩,⟨(R u65 Z434 65),Z1428,Z2525,Z3809⟩,⟨Z719,(R u34 Z1801 34),Z2776,(R Z3950 u107 107)⟩,⟨Z952,Z2019,Z3071,(R Z4039 u107 107)⟩⟩,⟨⟨Z194,(R u93 Z1273 93),(R Z2323 u125 125),Z3644⟩,⟨Z512,(R u94 (R u93 Z1527 93) 94),(R (R Z2619 u55 55) u59 59),Z3858⟩,⟨Z785,Z1866,(R (R Z2884 u55 55) u64 64),(R Z3969 u79 79)⟩,⟨(R u82 Z1008 82),Z2055,Z3194,Z4071⟩⟩,⟨⟨Z302,Z1341,Z2356,Z3721⟩,⟨Z580,Z1606,Z2666,Z3881⟩,⟨Z819,Z1905,Z2954,Z3987⟩,⟨(R u18 Z1077 18),Z2109,Z3327,(R Z4115 u107 107)⟩⟩,⟨⟨Z356,(R Z1393 u95 95),(R (R Z2458 u47 47) u64 64),Z3764⟩,⟨Z631,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2724 u55 55) u61 61),(R Z3929 u107 107)⟩,⟨(R u82 Z901 82),Z1986,Z2995,(R Z4020 u23 23)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3456,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4139,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1201,Z2224,Z3464⟩,⟨Z366,Z1403,Z2470,Z3787⟩,⟨(R u93 Z654 93),Z1763,(R (R Z2748 u119 119) u125 125),Z3935⟩,⟨(R u82 Z910 82),(R Z2005 u119 119),Z3013,(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4161,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1226,(R Z2270 u107 107),Z3613⟩,⟨(R u65 Z447 65),Z1436,(R u34 (R u18 Z2557 18) 34),Z3828⟩,⟨(R u31 Z738 31),(R u98 Z1827 98),Z2788,Z3956⟩,⟨Z963,Z2028,(R (R Z3094 u59 59) u64 64),Z4044⟩⟩,⟨⟨(R u1 Z213 1),Z1288,Z2329,Z3670⟩,⟨Z525,(R u94 (R u93 Z1533 93) 94),(R Z2642 u119 119),Z3863⟩,⟨Z790,Z1877,(R Z2908 u119 119),(R Z3974 u79 79)⟩,⟨Z1023,Z2063,(R u94 Z3221 94),Z4076⟩⟩,⟨⟨Z315,Z1375,Z2363,Z3737⟩,⟨Z590,(R (R Z1657 u95 95) u128 128),Z2682,Z3903⟩,⟨(R Z825 u79 79),(R u98 Z1936 98),(R Z2964 u125 125),Z3998⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u34 Z2128 34),Z3341,(R Z4121 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4146,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1211,Z2230,Z3491⟩,⟨Z398,Z1414,(R Z2484 u128 128),Z3799⟩,⟨Z671,Z1768,Z2755,Z3939⟩,⟨Z917,(R Z2010 u119 119),(R u127 Z3045 127),(R Z4030 u23 23)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4165,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1234,Z2281,Z3619⟩,⟨Z459,Z1440,(R u98 (R u82 Z2583 82) 98),Z3833⟩,⟨Z778,(R u98 Z1837 98),Z2795,Z3960⟩,⟨(R u18 Z981 18),Z2040,Z3117,Z4048⟩⟩,⟨⟨(R u65 Z237 65),(R u94 (R u82 Z1319 82) 94),Z2333,Z3684⟩,⟨(R Z559 u79 79),(R u94 Z1538 94),Z2647,Z3873⟩,⟨Z794,Z1888,(R (R Z2933 u59 59) u61 61),(R Z3978 u79 79)⟩,⟨Z1059,Z2076,(R u127 Z3258 127),Z4104⟩⟩,⟨⟨Z330,Z1382,Z2380,Z3756⟩,⟨Z616,(R u34 (R u1 Z1669 1) 34),Z2696,Z3918⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),Z2971,Z4010⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),Z3397,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4153,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1215,Z2240,Z3505⟩,⟨(R u1 Z414 1),Z1425,Z2488,Z3805⟩,⟨(R Z695 u30 30),(R (R Z1796 u97 97) u107 107),Z2762,Z3944⟩,⟨Z949,Z2016,(R u127 Z3057 127),Z4035⟩⟩,⟨⟨Z158,Z1264,(R (R Z2300 u47 47) u61 61),Z3639⟩,⟨Z486,(R u94 (R u93 Z1481 93) 94),Z2597,Z3840⟩,⟨Z782,Z1854,(R (R Z2880 u55 55) u64 64),(R Z3964 u79 79)⟩,⟨(R u82 Z999 82),Z2047,(R Z3122 u128 128),(R Z4068 u107 107)⟩⟩,⟨⟨Z261,(R u82 Z1329 82),Z2345,Z3716⟩,⟨(R (R Z564 u79 79) u107 107),(R u63 (R u31 Z1560 31) 63),Z2655,Z3877⟩,⟨Z815,(R Z1900 u97 97),Z2947,(R Z3982 u23 23)⟩,⟨(R u93 Z1069 93),Z2096,Z3319,Z4111⟩⟩,⟨⟨Z345,(R Z1389 u95 95),(R (R Z2430 u79 79) u107 107),Z3761⟩,⟨Z622,(R u98 Z1736 98),Z2706,Z3923⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1982 u47 47) u55 55),Z2989,Z4016⟩,⟨Z1167,(R u98 Z2160 98),Z3445,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4157,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1222,Z2262,Z3534⟩,⟨(R u65 Z440 65),Z1429,(R Z2537 u97 97),Z3816⟩,⟨(R u31 Z727 31),(R u34 Z1802 34),Z2781,Z3951⟩,⟨Z953,Z2020,Z3085,Z4040⟩⟩,⟨⟨(R u1 Z201 1),(R u93 Z1274 93),(R Z2325 u125 125),Z3651⟩,⟨Z517,(R u94 (R u93 Z1528 93) 94),(R (R Z2620 u55 55) u59 59),Z3859⟩,⟨Z786,Z1867,Z2897,(R (R Z3970 u79 79) u107 107)⟩,⟨(R u82 Z1009 82),Z2056,(R (R Z3198 u61 61) u64 64),Z4072⟩⟩,⟨⟨Z304,(R u31 Z1346 31),Z2357,Z3722⟩,⟨Z581,(R (R Z1632 u30 30) u64 64),Z2671,(R Z3897 u79 79)⟩,⟨Z820,(R u34 Z1906 34),(R Z2959 u125 125),Z3988⟩,⟨(R u18 Z1082 18),(R (R Z2112 u97 97) u107 107),Z3328,(R Z4117 u107 107)⟩⟩,⟨⟨Z357,Z1394,(R (R Z2459 u47 47) u64 64),Z3765⟩,⟨Z633,Z1746,(R (R Z2726 u55 55) u61 61),Z3930⟩,⟨(R u82 Z902 82),Z1988,Z2997,(R Z4022 u23 23)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3458,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1202,Z2227,Z3467⟩,⟨Z369,Z1404,Z2476,Z3789⟩,⟨(R u93 Z663 93),Z1764,(R (R Z2750 u119 119) u125 125),Z3936⟩,⟨(R u82 Z912 82),(R Z2007 u119 119),Z3015,(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4162,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1227,(R Z2271 u107 107),Z3614⟩,⟨(R u65 Z450 65),Z1437,(R u34 (R u18 Z2560 18) 34),Z3829⟩,⟨(R u31 Z741 31),(R u98 Z1828 98),Z2789,Z3957⟩,⟨Z964,Z2030,(R (R Z3096 u59 59) u64 64),Z4045⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1297 18),Z2330,Z3680⟩,⟨Z530,(R u94 (R u93 Z1534 93) 94),(R Z2643 u119 119),Z3864⟩,⟨Z791,Z1880,(R (R Z2909 u119 119) u128 128),(R Z3975 u79 79)⟩,⟨(R (R Z1044 u23 23) u29 29),Z2064,(R u94 Z3222 94),Z4077⟩⟩,⟨⟨Z318,Z1376,Z2367,Z3738⟩,⟨Z598,(R u34 (R u1 Z1663 1) 34),Z2691,Z3909⟩,⟨(R Z827 u79 79),(R u98 Z1937 98),Z2965,Z4000⟩,⟨(R u82 Z1108 82),(R u34 Z2134 34),Z3342,(R Z4122 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1212,Z2231,Z3495⟩,⟨Z403,Z1421,(R Z2485 u128 128),Z3800⟩,⟨Z676,Z1769,Z2756,(R Z3940 u79 79)⟩,⟨Z925,Z2011,(R u127 Z3049 127),(R Z4031 u23 23)⟩⟩,⟨⟨⟨Z139,Z4166,Z139,Z139⟩,Z1235,Z2294,Z3620⟩,⟨Z460,Z1446,(R u98 (R u82 Z2586 82) 98),Z3835⟩,⟨Z779,(R u98 Z1839 98),Z2804,(R Z3961 u79 79)⟩,⟨(R u18 Z983 18),Z2042,(R Z3118 u128 128),Z4049⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1322 82),Z2337,Z3686⟩,⟨(R (R Z560 u79 79) u107 107),(R u94 Z1540 94),Z2652,Z3874⟩,⟨Z795,Z1892,(R (R Z2934 u59 59) u61 61),(R Z3979 u79 79)⟩,⟨(R u93 Z1063 93),Z2077,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z4105⟩⟩,⟨⟨Z332,Z1383,(R u127 Z2411 127),Z3758⟩,⟨Z617,(R u34 Z1719 34),Z2697,(R Z3919 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1950 98),Z2972,Z4012⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u98 Z2151 98),Z3432,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4154,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1216,Z2242,Z3524⟩,⟨(R u1 Z417 1),Z1426,Z2499,Z3806⟩,⟨(R Z697 u30 30),Z1799,Z2767,Z3946⟩,⟨Z950,Z2017,(R u127 Z3062 127),Z4036⟩⟩,⟨⟨Z159,Z1265,(R (R Z2302 u47 47) u61 61),Z3641⟩,⟨Z489,(R u93 Z1490 93),(R (R Z2615 u55 55) u59 59),Z3848⟩,⟨Z783,Z1855,(R (R Z2881 u55 55) u64 64),(R Z3966 u79 79)⟩,⟨(R u82 Z1000 82),Z2051,(R Z3123 u128 128),Z4069⟩⟩,⟨⟨Z262,(R u94 (R u82 Z1331 82) 94),Z2348,Z3718⟩,⟨Z565,(R u63 (R u31 Z1563 31) 63),Z2664,Z3878⟩,⟨Z817,(R Z1901 u97 97),Z2948,Z3983⟩,⟨Z1072,Z2097,Z3323,Z4112⟩⟩,⟨⟨(R Z348 u79 79),(R Z1390 u95 95),Z2435,Z3762⟩,⟨Z625,(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3925⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1983 u47 47) u55 55),Z2992,(R Z4017 u23 23)⟩,⟨(R Z1176 u95 95),(R u98 Z2161 98),Z3446,Z4131⟩⟩⟩,⟨⟨⟨⟨Z113,Z4158,Z113,Z113⟩,Z1223,Z2266,Z3546⟩,⟨(R u65 Z441 65),Z1430,(R Z2538 u97 97),Z3823⟩,⟨(R u31 Z730 31),(R u34 Z1813 34),Z2782,Z3952⟩,⟨Z960,Z2021,Z3086,Z4041⟩⟩,⟨⟨(R u1 Z205 1),Z1277,(R Z2326 u125 125),Z3652⟩,⟨Z519,(R u94 (R u93 Z1529 93) 94),Z2624,Z3860⟩,⟨Z787,Z1872,Z2901,(R Z3971 u79 79)⟩,⟨(R u82 Z1011 82),Z2057,(R (R (R Z3199 u30 30) u61 61) u64 64),Z4073⟩⟩,⟨⟨Z305,Z1369,Z2358,Z3724⟩,⟨Z586,(R u94 Z1643 94),Z2678,Z3899⟩,⟨Z821,(R u34 Z1910 34),(R Z2960 u125 125),Z3993⟩,⟨(R u18 Z1089 18),(R (R Z2114 u97 97) u107 107),Z3333,(R Z4118 u107 107)⟩⟩,⟨⟨Z359,Z1397,(R (R Z2460 u47 47) u64 64),Z3773⟩,⟨(R Z644 u29 29),Z1751,Z2732,Z3931⟩,⟨(R u82 Z906 82),Z1993,Z3001,(R (R Z4023 u23 23) u107 107)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3460,Z4136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
