import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128658296356966) (lf 155655) (lf 155655)) (lf 106114751783057) (lf 1117015867454554312) (lf 3309867)) (node (lf 26939175837705) (lf 1458330) (lf 106994141370980030466244642) (lf 3285391)) (node (lf 51131384569877) (lf 15638012041) (lf 139104396091597) (lf 10469228572)) (node (lf 6715398561535624495238) (lf 8855446076609772716176) (lf 1693419988130267224) (lf 12214362166))) (node (node (lf 10134610055) (lf 133602945163411) (lf 68725987057755) (lf 3211591)) (node (lf 12013723795) (lf 106115288670369) (lf 1612345848116297766) (lf 3375481)) (node (lf 18144022470681) (lf 1053955576194228362) (lf 1695919) (lf 12885426206)) (node (lf 8560118009301034123400) (lf 5973385299) (lf 1711436585663037532) (lf 119859653066816))) (node (node (lf 5033517067) (lf 101717107957911) (lf 139103053766813) (lf 3473751)) (node (lf 47832447049751) (lf 125358554317000) (lf 62129453998121) (lf 3383707)) (node (lf 106113677893777) (lf 15906611405) (lf 1666395641519685682) (lf 12214255651)) (node (lf 90673421238059478307651596) (lf 48934106587207) (lf 3449251) (lf 123159127523406))) (node (node (lf 1171471) (lf 66524816023593) (lf 1585320401323098144) (lf 3162467)) (node (lf 17044376608787) (lf 963883583378350214) (lf 15906726091) (lf 10469212184)) (node (lf 1417385) (lf 62127843434513) (lf 68727597867061) (lf 100067235512366)) (node (lf 11745419407) (lf 53332287332377) (lf 3490077) (lf 133055537627226)))) (node (node (node (node (lf 1335431) (lf 138553901154406) (lf 1335431) (lf 1335431)) (lf 132503030833297) (lf 1558296054712647706) (lf 3162419)) (node (lf 82209907356971112272592904) (lf 68723570810909) (lf 1089999767986790562) (lf 3457393)) (node (lf 85837127663781805736230924) (lf 58829979623499) (lf 9298240007368016167116) (lf 105563585773596)) (node (lf 3288670247) (lf 63227623530515) (lf 136905641238745) (lf 123157516910646))) (node (node (lf 13355901063) (lf 4094107701) (lf 53332555767837) (lf 3457357)) (node (lf 14161436819) (lf 12953452704) (lf 15638257831) (lf 3473785)) (node (lf 35736342749209) (lf 5167996941) (lf 62129454063665) (lf 14630469662)) (node (lf 11611234443) (lf 7852499029) (lf 139104664527069) (lf 126456722931776))) (node (node (lf 10403045515) (lf 101167352135846) (lf 123709890863261) (lf 3391835)) (node (lf 117657878806662) (lf 56630687948871) (lf 136904835915945) (lf 95667175669776)) (node (lf 319523) (lf 1504246261309063238) (lf 134706483585203) (lf 13825761358)) (node (lf 15906250925) (lf 1540278906820018198) (lf 3408135) (lf 133054732320846))) (node (node (lf 43432789811215) (lf 136901614297269) (lf 123709890961617) (lf 3424615)) (node (lf 50029725442059) (lf 7047028807) (lf 15772442795) (lf 12214255640)) (node (lf 1876149) (lf 62127843385361) (lf 136905641320629) (lf 117659421818926)) (node (lf 62126769446959) (lf 66526426767385) (lf 3440927) (lf 126458870415456)))) (node (node (node (node (lf 89070240874630) (lf 138554169589866) (lf 89070240874630) (lf 89070240874630)) (lf 8855234388183685070992) (lf 121510733373595) (lf 3309885)) (node (lf 88520417992845) (lf 532527) (lf 958565) (lf 3359091)) (node (lf 990879889489084556) (lf 99739700883462732043010058) (lf 1974503) (lf 15369207836)) (node (lf 7046897705) (lf 133605092925651) (lf 136905574121688) (lf 128655075131446))) (node (node (lf 22541666230281) (lf 16443154611) (lf 68725718491165) (lf 3457359)) (node (lf 116560313360530) (lf 680003) (lf 1908841) (lf 3219847)) (node (lf 18143888220177) (lf 100344827939109294114947084) (lf 1657386792259289136) (lf 15435874334)) (node (lf 15771984011) (lf 16443416787) (lf 16980476124) (lf 136352327729216))) (node (node (lf 13624500363) (lf 1515577) (lf 9298167940976811344076) (lf 3318163)) (node (lf 48932092846101) (lf 118211393167559) (lf 8855486620552901755048) (lf 119856431841296)) (node (lf 1368227) (lf 14027448523) (lf 134156727763122) (lf 15436374118)) (node (lf 3288719403) (lf 118761685926038) (lf 3490065) (lf 131955757547606))) (node (node (lf 96216999387275) (lf 136902151184565) (lf 123709823844560) (lf 3309929)) (node (lf 14698127515) (lf 7047028745) (lf 68727060930667) (lf 14630469656)) (node (lf 88859811084653856798556166) (lf 132506252353743) (lf 139104933028021) (lf 15369355310)) (node (lf 62126769446929) (lf 136904298930391) (lf 3195173) (lf 136354475212896)))) (node (node (node (node (lf 4765048839) (lf 136355683172466) (lf 4765048839) (lf 4765048839)) (lf 133602945179827) (lf 120960977551514) (lf 3178821)) (node (lf 5570224147) (lf 385055) (lf 2007269) (lf 3506547)) (node (lf 2080595983) (lf 129207314800843) (lf 1925327) (lf 286750)) (node (lf 12416589993) (lf 133605361344659) (lf 1121530463204868280) (lf 138550679928886))) (node (node (lf 1138699) (lf 3825655847) (lf 139103053766869) (lf 3391829)) (node (lf 30238650343447) (lf 1745097) (lf 66527500755017) (lf 3441021)) (node (lf 53330676293661) (lf 13758980237) (lf 1990771) (lf 16643981342)) (node (lf 4094009387) (lf 14564368533) (lf 3260675) (lf 16643981379))) (node (node (lf 95118293082253) (lf 31339772715033) (lf 9298154428528259072156) (lf 3473761)) (node (lf 84628054252200188107210772) (lf 127007083520135) (lf 1630362445917470794) (lf 131951059927056)) (node (lf 10773348927599370633250) (lf 1712209) (lf 66528306159701) (lf 16241680498)) (node (lf 11879702699) (lf 1777753) (lf 3490073) (lf 123159932829786))) (node (node (lf 927820697673220230) (lf 1116998273120764072) (lf 1859683) (lf 3441003)) (node (lf 1286173) (lf 15638012103) (lf 110016824868412175078228012) (lf 16107044888)) (node (lf 127005875314855) (lf 132506252353737) (lf 9298262528114529304756) (lf 133052584837166)) (node (lf 132503030849709) (lf 1008925627905638600) (lf 3326245) (lf 16108003440))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131956831289446) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 132504104607919) (lf 1794139) (lf 3326251)) (node (lf 44531361882121) (lf 1392794) (lf 133606435250403) (lf 3375473)) (node (lf 51131384569869) (lf 8560262142083443769480) (lf 139104396091565) (lf 10940022812)) (node (lf 8486285992611741450374) (lf 1728595) (lf 1693419988130267192) (lf 113261912113206))) (node (node (lf 11208351879) (lf 16308920467) (lf 53332555816989) (lf 3375433)) (node (lf 14161207443) (lf 106115221553312) (lf 1612345848116068390) (lf 3408249)) (node (lf 18144022470673) (lf 1053962173263995018) (lf 1080992568866095278) (lf 548894)) (node (lf 1400875) (lf 7852433491) (lf 1711436585663037500) (lf 123158187999296))) (node (node (lf 10403029131) (lf 101717107859607) (lf 139103322218709) (lf 3490135)) (node (lf 118209782145171) (lf 1630279) (lf 108807751456828358694338600) (lf 9663873040)) (node (lf 123708011454621) (lf 8707854109071898132620) (lf 1666395090623021106) (lf 12215148598)) (node (lf 11879686315) (lf 1540279456911474758) (lf 3482023) (lf 15369617486))) (node (node (lf 43431850270731) (lf 66524816023577) (lf 1585320401323032608) (lf 3342691)) (node (lf 17044376608779) (lf 1035941177416278150) (lf 15906726059) (lf 245784)) (node (lf 1482921) (lf 62128917192781) (lf 112434528969722038816768052) (lf 105564793733166)) (node (lf 792729753094504590) (lf 66526426865689) (lf 3522845) (lf 136354072559706)))) (node (node (node (node (lf 1204363) (lf 131957099724906) (lf 1204363) (lf 1204363)) (lf 106114751733905) (lf 1558296054712582170) (lf 3522871)) (node (lf 82209907429036952849072140) (lf 68723570745373) (lf 827491) (lf 3482023)) (node (lf 88521223397517) (lf 58829040082955) (lf 9298240007368016167084) (lf 113260167282716)) (node (lf 3825541159) (lf 63228026216531) (lf 136905641238713) (lf 12214640694))) (node (node (lf 13356032135) (lf 7852236853) (lf 68725987057741) (lf 3359055)) (node (lf 15944596496403) (lf 106115221553312) (lf 15504007367) (lf 3506553)) (node (lf 53328528793625) (lf 6241787981) (lf 1657386792527921232) (lf 15033171998)) (node (lf 15772000427) (lf 102762974726248130400632852) (lf 139104597410012) (lf 128655746220096))) (node (node (lf 13624270987) (lf 101167352135830) (lf 139103322218653) (lf 3440987)) (node (lf 48929945346069) (lf 47834057990151) (lf 136905372803273) (lf 100065222246416)) (node (lf 352291) (lf 1504246261309063182) (lf 133605898215603) (lf 14630469667)) (node (lf 15906218125) (lf 119311441748119) (lf 3211535) (lf 136353267253326))) (node (node (lf 43433863553039) (lf 106115288719529) (lf 123709890961569) (lf 3457383)) (node (lf 10404368998033136959498) (lf 4899528713) (lf 15772246187) (lf 12885426200)) (node (lf 1026919682631073954) (lf 62128917192721) (lf 139104664576213) (lf 119858445107246)) (node (lf 62125695688721) (lf 123709622509781) (lf 3473695) (lf 128657893703776)))) (node (node (node (node (lf 1105927) (lf 133057014022256) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 120410684874907) (lf 3350935)) (node (lf 114910844559501) (lf 532511) (lf 1876195) (lf 3391859)) (node (lf 990878240020267148) (lf 99740291233316286277107722) (lf 1974479) (lf 131951865233436)) (node (lf 11879653543) (lf 133605361361107) (lf 136905574121656) (lf 131953610063926))) (node (node (lf 40133852274697) (lf 16443187381) (lf 123709890978005) (lf 3490127)) (node (lf 1237015) (lf 811075) (lf 66528037642343) (lf 3375485)) (node (lf 35736342732825) (lf 14027432139) (lf 16175177937) (lf 15704342558)) (node (lf 8633859947400709554314) (lf 14295916693) (lf 3162371) (lf 138551351017536))) (node (node (lf 15944059559947) (lf 31339772813337) (lf 8265136760400524181660) (lf 3375457)) (node (lf 48932092846089) (lf 113812943986823) (lf 9150634525732254580904) (lf 123154966773776)) (node (lf 1400995) (lf 14027448519) (lf 133605831098546) (lf 15704809578)) (node (lf 3288719399) (lf 972895731106496662) (lf 3522833) (lf 133055269191766))) (node (node (lf 96216999387271) (lf 136902151184553) (lf 123709823844512) (lf 3342697)) (node (lf 14698111123) (lf 99135754527527676485877768) (lf 62129722712109) (lf 15033171992)) (node (lf 100617059377319) (lf 123709085573265) (lf 139104664330421) (lf 126455514972206)) (node (lf 91880723694654925561987088) (lf 136903762043081) (lf 3227941) (lf 138553498501216)))) (node (node (node (node (lf 79187223900077411688054791) (lf 138554706460786) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 16308936883) (lf 990912328639266970) (lf 3195205)) (node (lf 5570256915) (lf 1581121) (lf 1892455) (lf 3539315)) (node (lf 2080563215) (lf 120410416439435) (lf 1925295) (lf 1335326)) (node (lf 15637815465) (lf 981902380739747986) (lf 2072701) (lf 12885450816))) (node (node (lf 1812045835) (lf 3825655831) (lf 121510733455517) (lf 3359063)) (node (lf 47830836387863) (lf 1745101) (lf 66527500754985) (lf 3473789)) (node (lf 35736342700049) (lf 14832771277) (lf 64329148555347) (lf 16912449566)) (node (lf 4094042157) (lf 16443482325) (lf 3293443) (lf 16912449603))) (node (node (lf 774704907479523466) (lf 66524279136281) (lf 9298167940976408625308) (lf 3490145)) (node (lf 84628054252200188107210760) (lf 127008023109831) (lf 1630362445917470762) (lf 133050571571216)) (node (lf 1384611) (lf 44535523123217) (lf 66528306159669) (lf 16644333688)) (node (lf 11879702695) (lf 66526963769431) (lf 3522841) (lf 14630559834))) (node (node (lf 1187857) (lf 12013887643) (lf 63229100089443) (lf 3457387)) (node (lf 15944730714125) (lf 14564335817) (lf 132507057873069) (lf 16241279000)) (node (lf 100617059360903) (lf 123709085524113) (lf 9298276040562678857908) (lf 136351119769646)) (node (lf 106114751783081) (lf 1117015867454570708) (lf 3162407) (lf 16242221170))))) (node (node (node (node (node (lf 1138823) (lf 133056342933606) (lf 1138823) (lf 1138823)) (lf 106114751766673) (lf 50033349713947) (lf 3522861)) (node (lf 44533509398541) (lf 11946770586) (lf 1053968771944571042) (lf 3408241)) (node (lf 85837127663781805736280084) (lf 1663051) (lf 132507057627309) (lf 95667980976156)) (node (lf 8486322021408760414342) (lf 63227757764691) (lf 1693419988130136120) (lf 117659958689846))) (node (node (lf 13355835527) (lf 8929043885775664726162) (lf 68725718605853) (lf 3162443)) (node (lf 12013756563) (lf 12953518256) (lf 1612345298024710182) (lf 3424633)) (node (lf 35736342749213) (lf 1679437) (lf 1974385) (lf 13825064990)) (node (lf 10994466657705893576714) (lf 6241853525) (lf 1711436585662906428) (lf 12885729344))) (node (node (lf 11476770955) (lf 100617327796375) (lf 123709890928797) (lf 3539287)) (node (lf 118209782145159) (lf 47834058006599) (lf 136905372803303) (lf 9663922192)) (node (lf 123708011454609) (lf 1695823) (lf 134706483716307) (lf 12885426211)) (node (lf 15906218155) (lf 1540279456911474710) (lf 3547567) (lf 126457662455886))) (node (node (lf 43431850270727) (lf 66524279021593) (lf 1585320401054597152) (lf 3359079)) (node (lf 50029859676187) (lf 1035945575462789254) (lf 130307900334251) (lf 1335320)) (node (lf 1482925) (lf 62127843418129) (lf 139104933028083) (lf 11677491246)) (node (lf 1450033) (lf 53332287234073) (lf 3359007) (lf 138553095848026)))) (node (node (node (node (lf 1335435) (lf 133056611369066) (lf 1335435) (lf 1335435)) (lf 132504104607913) (lf 1558295504352788506) (lf 3244349)) (node (lf 82209907429036952849072136) (lf 11658630518499183001628) (lf 860261) (lf 3506545)) (node (lf 121506840682651) (lf 58829979639883) (lf 8855504637150434525356) (lf 119857237147676)) (node (lf 3825606697) (lf 102158438020455122562727954) (lf 136905641107641) (lf 15369420854))) (node (node (lf 7305658333200028598407) (lf 12416622771) (lf 68725987057693) (lf 3408207)) (node (lf 29139004497941) (lf 581699) (lf 15504007335) (lf 3539321)) (node (lf 53328528793617) (lf 5436448781) (lf 1657386792527921200) (lf 827422)) (node (lf 11745452171) (lf 14564368595) (lf 16980541676) (lf 131954281152576))) (node (node (lf 11476885643) (lf 101167352037526) (lf 139103053717661) (lf 3473755)) (node (lf 48929945346057) (lf 56630151012359) (lf 136905372803241) (lf 105562780467216)) (node (lf 417827) (lf 1504246261309030414) (lf 134156727894226) (lf 15033720928)) (node (lf 1062946280693907596) (lf 119311441649815) (lf 3375377) (lf 138552290541646))) (node (node (lf 43433863667727) (lf 136902151184567) (lf 123709890896033) (lf 3506535)) (node (lf 10537361555) (lf 5973352521) (lf 1062978719843958954) (lf 13825064984)) (node (lf 1368103) (lf 123709085573325) (lf 139104664576181) (lf 123156980039726)) (node (lf 62125695672337) (lf 136903762043093) (lf 3522847) (lf 131956428636256)))) (node (node (node (node (lf 1543626759) (lf 136355548954736) (lf 1543626759) (lf 1543626759)) (lf 11289650596080848748562) (lf 120960977617098) (lf 3522881)) (node (lf 7674638247921714299016) (lf 450607) (lf 1908965) (lf 3424627)) (node (lf 990879889489035404) (lf 120410416455883) (lf 1974447) (lf 136349911810076)) (node (lf 12416524455) (lf 133605361377491) (lf 136905573990584) (lf 133053121708086))) (node (node (lf 92368641532038) (lf 1499191) (lf 123709890977997) (lf 3539279)) (node (lf 17044108140563) (lf 11953940565911115726914) (lf 62129454243913) (lf 3391869)) (node (lf 53328528777241) (lf 14832738507) (lf 16175145169) (lf 16107044894)) (node (lf 1417261) (lf 14832836821) (lf 3187075) (lf 14630469699))) (node (node (lf 24740957921293) (lf 35737953558553) (lf 9298167940976811344028) (lf 3408225)) (node (lf 84626873552489231146975240) (lf 127008023060679) (lf 9150666052578913616040) (lf 15369109520)) (node (lf 1466531) (lf 13893198023) (lf 2007157) (lf 16107462768)) (node (lf 3154436111) (lf 118761685827734) (lf 3424537) (lf 136353804124246))) (node (node (lf 113811198713999) (lf 864792845495992488) (lf 123709823778976) (lf 3359083)) (node (lf 14698111115) (lf 14027399367) (lf 68727060930637) (lf 1875992)) (node (lf 96218610196615) (lf 132506252353741) (lf 9298276040563618513076) (lf 128654538260526)) (node (lf 106114751783085) (lf 136904298930389) (lf 3260709) (lf 15436914790)))) (node (node (node (node (lf 10134560903) (lf 138555109113976) (lf 10134560903) (lf 10134560903)) (lf 12282388627) (lf 120410617757850) (lf 3293509)) (node (lf 12013707411) (lf 4362543153) (lf 57731273482311) (lf 3309941)) (node (lf 10551681742394114621454) (lf 129207314768011) (lf 1892559) (lf 11677319198)) (node (lf 12416524425) (lf 1089988771796639890) (lf 68727329235005) (lf 113262583201856))) (node (node (lf 5033287691) (lf 11437233557518980268054) (lf 139103053766861) (lf 3408215)) (node (lf 30238247673863) (lf 1876173) (lf 66528037642313) (lf 3506557)) (node (lf 53328528744465) (lf 15906513101) (lf 1666395641519816786) (lf 11677319203)) (node (lf 7315267629) (lf 9003002018649834406036) (lf 3326211) (lf 117661569302606))) (node (node (lf 918820095555379338) (lf 66524816023605) (lf 1843297) (lf 3514795)) (node (lf 84628054252200188107194376) (lf 118211393151111) (lf 1630362445917274154) (lf 136349106503696)) (node (lf 1417379) (lf 62128917192783) (lf 68727329415221) (lf 16912449571)) (node (lf 11745452199) (lf 53332287348761) (lf 3244315) (lf 128657491050586))) (node (node (lf 26939175854093) (lf 11946770586) (lf 106993846205060452603936802) (lf 3539307)) (node (lf 51131384569883) (lf 15638077641) (lf 139104127639757) (lf 16643981336)) (node (lf 127005875364007) (lf 132506252353681) (lf 2039929) (lf 138550143057966)) (node (lf 97318524493969) (lf 1117012018962530504) (lf 3211559) (lf 16644874360))))) (node (node (node (node (node (lf 1204359) (lf 136354877866086) (lf 1204359) (lf 1204359)) (lf 132504104607917) (lf 1558296054712647754) (lf 3211569)) (node (lf 82208726765350394861289480) (lf 68723839311901) (lf 1089997568963535010) (lf 3441009)) (node (lf 85837127663781805736280076) (lf 58829174317131) (lf 139104127393965) (lf 100066027552796)) (node (lf 1384489) (lf 63228026200147) (lf 1693419987324829752) (lf 119858981978166))) (node (node (lf 11208417415) (lf 1482805) (lf 68725987057749) (lf 3342667)) (node (lf 14161240211) (lf 12953518240) (lf 128108608643271) (lf 3449251)) (node (lf 18144022437905) (lf 6241755211) (lf 62129722695729) (lf 14362001438)) (node (lf 11745468587) (lf 7852466261) (lf 1711436585126035516) (lf 15369502784))) (node (node (lf 13624254603) (lf 828762948696850582) (lf 139103322218701) (lf 3359067)) (node (lf 100065692762246) (lf 56630151028807) (lf 136904835915977) (lf 10939924496)) (node (lf 123156108116112) (lf 44535523139655) (lf 134706483716275) (lf 12886237248)) (node (lf 11879686285) (lf 1540279456911376406) (lf 3383707) (lf 131955220676686))) (node (node (lf 25840603766799) (lf 106115288719541) (lf 12986944727638820388896) (lf 3408231)) (node (lf 50029725442067) (lf 1646665) (lf 15772442827) (lf 11677319192)) (node (lf 1876141) (lf 62128917192777) (lf 136905641320661) (lf 113261375242286)) (node (lf 62125695688745) (lf 66526963769369) (lf 3408159) (lf 15369764960)))) (node (node (node (node (lf 1335443) (lf 136355146301546) (lf 1335443) (lf 1335443)) (lf 132503030800529) (lf 121510733439131) (lf 3277117)) (node (lf 82209907429036952849055752) (lf 532535) (lf 893029) (lf 3539313)) (node (lf 121506572230797) (lf 58829174300683) (lf 1974507) (lf 123155772080156)) (node (lf 7046832169) (lf 120410953392339) (lf 136904835801273) (lf 126456051843126))) (node (node (lf 13745036271623) (lf 12148170901) (lf 68725718556701) (lf 3440975)) (node (lf 46731190542357) (lf 614467) (lf 1044962122311188646) (lf 3187075)) (node (lf 53330676293663) (lf 7315496973) (lf 1657386792527724592) (lf 1875998)) (node (lf 15772016811) (lf 14832804051) (lf 16980541660) (lf 133053792796736))) (node (node (lf 13624369291) (lf 100617260679318) (lf 139103053652125) (lf 3490139)) (node (lf 48929945329673) (lf 98531217821732469624815622) (lf 136904835670185) (lf 113259361976336)) (node (lf 811043) (lf 1504245711217672206) (lf 134156727894194) (lf 1876131)) (node (lf 1433647) (lf 118761685926086) (lf 3457297) (lf 123159664394326))) (node (node (lf 81605370723245044522893318) (lf 136901614297257) (lf 123709622460577) (lf 3211625)) (node (lf 10537361547) (lf 7047159881) (lf 1941613) (lf 14362001432)) (node (lf 88858040197222780681601030) (lf 123709085573321) (lf 139104933028053) (lf 11677769774)) (node (lf 62125695639569) (lf 123709622509769) (lf 3178789) (lf 133055940280416)))) (node (node (node (node (lf 4764852231) (lf 138554572243056) (lf 4764852231) (lf 4764852231)) (lf 12282405043) (lf 120960977617050) (lf 3547567)) (node (lf 1812127763) (lf 450591) (lf 1941733) (lf 3473779)) (node (lf 2080595991) (lf 129207314784459) (lf 1925351) (lf 138548935098396)) (node (lf 15637749927) (lf 133605092909203) (lf 136904768684216) (lf 136351656640566))) (node (node (lf 109962438246537) (lf 3825655859) (lf 139103322218715) (lf 3342675)) (node (lf 17044108140551) (lf 1679561) (lf 62129454243881) (lf 3416479)) (node (lf 53328528777233) (lf 15906480331) (lf 1085497268139327664) (lf 16241279006)) (node (lf 3288703019) (lf 16443449557) (lf 3195139) (lf 16241279043))) (node (node (lf 42333143965709) (lf 66524816023607) (lf 9298167940976811278492) (lf 3440993)) (node (lf 84628054144109948558278664) (lf 118210990497927) (lf 1925227) (lf 126453501706256)) (node (lf 1859747) (lf 936862535504150670) (lf 68727597867123) (lf 16241279011)) (node (lf 97318524510375) (lf 118211594469526) (lf 3473689) (lf 138552827412566))) (node (node (lf 113811198697607) (lf 1116994424628740264) (lf 123709555343520) (lf 3391851)) (node (lf 981870491076804746) (lf 14564270279) (lf 68727060930605) (lf 15435874328)) (node (lf 100616656707719) (lf 123709085556881) (lf 9150688575524852891828) (lf 131953073193006)) (node (lf 97318524526737) (lf 136904298930377) (lf 3309861) (lf 15705350250)))) (node (node (node (lf 13355786375) (lf 16308953267) (lf 1810525) (lf 3342661)) (node (lf 10403111059) (lf 11806208974138999439392) (lf 1612345848116297798) (lf 3252619)) (node (lf 1318945) (lf 981897982156300426) (lf 1892527) (lf 12214255646)) (node (lf 15637881001) (lf 1089990970819895442) (lf 68726792364093) (lf 117660629778496))) (node (node (lf 5033385995) (lf 101717107957927) (lf 121510733389981) (lf 3424599)) (node (lf 47832447000599) (lf 1876181) (lf 66528037642281) (lf 3539325)) (node (lf 53330676293657) (lf 14027432077) (lf 1666395641519816754) (lf 11678277678)) (node (lf 4094009357) (lf 1761367) (lf 3350935) (lf 119860592590926))) (node (node (lf 918828891648401546) (lf 66524279119897) (lf 1585320401323098192) (lf 3539297)) (node (lf 1269787) (lf 127008023044231) (lf 1630361895557480490) (lf 138548129792016)) (node (lf 1482915) (lf 53331750412305) (lf 68727597867093) (lf 16912769148)) (node (lf 11745452175) (lf 66526426882073) (lf 3277083) (lf 131956025983066))) (node (node (lf 26939175854089) (lf 1458346) (lf 106994141352965631956762658) (lf 3178861)) (node (lf 51131384602653) (lf 15638143177) (lf 139104127639725) (lf 16912449560)) (node (lf 127005875298439) (lf 8855378520966094717072) (lf 66528306077785) (lf 105565330604086)) (node (lf 132503030849705) (lf 1117015867454570696) (lf 3162411) (lf 16913309820))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207e0f581f10ec5 0x207c36481e90d99 0x208617d82c083d3 0x19920f4c1e90a61) (w 0x12cc3f848238d82 0xf9c37c48258fd2 0x185237cc8150fda 0x1a9c35246158b8a)) (q (w 0x1a943538686904f 0x1d82415c5311053 0x195a416c291051e 0x20c6352882f8d4e) (w 0x20d62c2883388ca 0x1a8241bc4b30b01 0x1a942c248398d82 0x208c35045c18b82))) (q (q (w 0x12cc41b849f1077 0x20fe2e1866a907b 0x1052420c3e70ddd 0xccc41043198632) (w 0x210e36086829043 0x17422e2c5c50bd9 0x17b634685d18cba 0x9fa422c3df0de5)) (q (w 0x4f42324847843e 0xa5c390484986d6 0x12cc0f4484b8efe 0x554111801083d3) (w 0x18263578608909b 0x14b2427c2330af5 0xf520f3c1e7097e 0x14b217ac2f505f6)))) (q (q (q (w 0x12cc428c5871052 0x7142d6485389e2 0x1ad435b865490ab 0x21662e386b290af) (w 0x18c242dc65d0cb5 0x197431946318d16 0x191e36086468c67 0x191c359485d8ca6)) (q (w 0x21863af801090bf 0x423a3c7470021 0x16fc30f474d8e9a 0xb02431c5f9056a) (w 0xaa2432c4470886 0xf3a433c5b10392 0x14843b14869872a 0xdb4160486b8f3a))) (q (q (w 0x1d3e3a7801090db 0x17a4437c6a70c7d 0x18ea439c3c710e3 0x21de35088758d82) (w 0x210c2f24879878e 0x21ee43883c88bcb 0x18ba3a1c7430021 0xd341e3887d90de)) (q (w 0x220621e82c090ff 0x1e243c283db0f2d 0x221643a86529107 0x5aa35ac6b70d69) (w 0x7d40b54887832e 0x22263ff875f0efa 0x1df2439c8730239 0xad2444c88903f6))))) (q (q (q (q (w 0x12642d6488b8c32 0x1d7c0b5488d892e 0xa5c38e475f8ffe 0x1c7a448c761111f) (w 0x2244449c299052a 0x5642df85f8912b 0xa3e147871e8b7f 0x9fa2fcc5650b29)) (q (w 0x221a44bc2a50386 0x16542cb84990ad2 0x13413f488782a2 0xa543b148998502) (w 0x227643783c69137 0x18aa44fc2030549 0x1b0431548a190b2 0x1922452c6531147))) (q (q (w 0x229e31e86498d6e 0x18c42f548a98812 0xd32456c34d1157 0x21fc39248af90fa) (w 0xa4438e48b18e4e 0xa643b148b38e42 0x128a459c8b30526 0x1cfc00848b58966)) (q (w 0x1e7c43f879c916f 0x1d263a480109173 0x22ee39b847b0e65 0x22f624984990a99) (w 0x9fa45fc1510305 0x12642c948c1842e 0x170c34448c3892a 0x1da41ed877a8b87)))) (q (q (q (w 0x1fcc21287d88d13 0x1b0433a470f8e1e 0x161a463c6a1118b 0x59413b48c99052) (w 0xe0c20e48cb82c2 0x1a9c34a48cd860a 0x23460788146919f 0x1a4233ac8430ce9)) (q (w 0xcd419048d38d82 0x1a0a46ac417083a 0x216434848d791a6 0x2366350858690b3) (w 0x19d6297867509b9 0x1a8a46dc22d0501 0x1abc2d948dd8d6a 0x56400185ef11bf))) (q (q (w 0x238e2ab873891c3 0x1a82472c6b70d25 0x23a629f88e791a6 0x23ae2e386910a7d) (w 0x1a4e34986b70ccd 0x1362471c8e30e75 0x16cc00148ed860a 0x170435c45b38b6a)) (q (w 0x170635a86848b6b 0x95612a82570df9 0x95e0ab8493090d 0x119e23388310b0d) (w 0x2202243c8430c55 0xedc2bb48438872 0x23be20782829103 0x19ea478c5550b5d)))))) (q (q (q (q (q (w 0x1adc33b48f38d16 0x23d61d8839c8cef 0x36a47bc26b0549 0x1a9c33c48f980fe) (w 0xeec2d846958d2a 0xdac259846691f7 0x1896357862488cf 0x23f615a83110c32)) (q (w 0x14ba47fc37108e1 0x13c42d3490183ca 0x241612d87b09207 0xf44483c2f705c5) (w 0xe5420e490987ae 0x2436278852e9217 0x11c2334c6a70cd1 0xf5a487c3eb0866))) (q (q (w 0xb02488c0270056 0xbd41e88913876a 0x20e431549158676 0x20e619a84168c57) (w 0x245e1f583ef0581 0xb0248cc2dd07ad 0x58413c491b87ee 0x16144738540923b)) (q (w 0x171c348853c923f 0x13b428b82568b8f 0x165c11985788d23 0x15542c849218b22) (w 0x8b413a49238962 0x16540cf84d084eb 0x66c2cb49258b22 0xdbe1b7886c924f)))) (q (q (q (w 0x21b61258195117d 0x1b940084929849e 0x24ae34385308dcb 0xad400188df0c31) (w 0x2ac019802f0c33 0x4c406c80db015e 0x147c28d84848263 0x56e0ad801091bf)) (q (w 0x93a496c3790581 0xcec239492f843e 0x14342d5493188ee 0x11ca499c2c1076e) (w 0x56249ac4751042 0x15842af886390c6 0xb041db85aa926f 0x121249cc3750a66))) (q (q (w 0xbdc17044858926 0x115415d84569277 0x115e1b5846488ab 0xa0249ec65d0d19) (w 0xeec2a6493f843e 0x250e21b85ae9283 0x251626783f30b21 0x251e2c8819f0b29)) (q (w 0x10724a4c5af0ef9 0x87c2a948399072 0x5141bb84749297 0xc413280da929b) (w 0x10540278320929f 0x15242bb4951882e 0x13c426c49538462 0xf1c442846492ab))))) (q (q (q (q (w 0x246e1fa891a92af 0x102a496c3751259 0x19324acc30d01ca 0x9fa33dc67b0d16) (w 0x20cc2c3495b8462 0x2576259883387ce 0x11824afc4210815 0x1a624b0c40910ba)) (q (w 0x258e327853d0cba 0x153a49ec93d0cb5 0xd9c2954965843e 0x22941a44967896a) (w 0x20bc230496988ca 0xd74295463f8c7e 0x25ae10f8550905f 0x22fa4b6c04d108d))) (q (q (w 0x10844a4496f8326 0x87c14b876092e3 0x25ac44849738e3a 0x25c620f897092eb) (w 0xad24bbc3e70dcd 0xf7c373461f8c3e 0x25ee1ac847092f3 0x12cc24f883b0b0d)) (q (w 0x190a41dc7730eee 0x20a429546438cba 0x1ddc259883712fb 0x185c305497f8ee6) (w 0xf3c01483d08c17 0x1ddc1ae897e9303 0xf1c34586409307 0x14ac49e845e930b)))) (q (q (q (w 0x1a94353864a930f 0x197435e85a69313 0xb8c1e7498b8cb6 0x9bc2cb498d9302) (w 0x26461f88924931f 0x22fa4c9c3f108e1 0x9241258995804e 0x266610f8760932f)) (q (w 0x12941ec89850cd5 0x92c0b688870166 0x15a40b5826f0492 0x92c0b18994894b) (w 0xec449248878492 0xd0419e8470930b 0x138c4238890932b 0xb0448d89849337))) (q (q (w 0x1dc44ad857a930b 0x267e4b9854e933b 0x22ca4cec2bb133a 0x268e1bf89a1828a) (w 0x14644d2c47108e6 0xa5c49f8760934f 0x12cc24f49a98e3a 0x26b643783c49357)) (q (w 0x9ac12449af8cae 0x14ac2e085a09363 0x26d61d885909367 0x31a4dbc9730aa5) (w 0x26e613f83d7043e 0x26e24ddc5650b59 0x14644db84e905c6 0x26f6062892e9373))))))) (q (q (q (q (q (q (w 0x26e64dc89111122 0xb8c1eb80c31121 0x26e628c89b9000e 0x92a4dfc5191319) (w 0x225c25249c18b1a 0x87c13684790aa2 0x1342252c8b31296 0x1cfc2524197832e)) (q (w 0xb243b887690ee6 0x26e43b485190ece 0x1b22252c8910ee6 0x10041e849b986d6) (w 0x187630e82b49387 0x17dc24f8651058e 0x6342a6815908f2 0x14c42aa855f0ac2))) (q (q (w 0x19b434688370b0e 0x13dc32d865d0d56 0xd74259898708be 0x154c118857a8cb7) (w 0x23042bd49c58a9a 0x1d8410f84e90aa2 0x1dc44e2871d052e 0x24aa4e3c4a50b36)) (q (w 0x1a9427c86a7037a 0x1abc2c089830cfe 0x12042a686610aaa 0x1dbc39e876508f2) (w 0x1dcc25984d70a72 0x16aa0dec77706ba 0x1b04329845f083e 0x127c41e86650aaa)))) (q (q (q (w 0x1ddc1ae87730966 0x1464200898c89f3 0x21942d84665894a 0x1dc44cd86650cff) (w 0x13e2332c9c70efa 0x14643b382c9037a 0xc943b9899b0d12 0x6f63be87690ef6)) (q (w 0x19940de867f0ed9 0xb044cd89c70efa 0x16020dec4a50ee2 0xfc44c644f99062) (w 0xd2c45284628ccb 0x143c0de467f80d2 0x193e32e864e837b 0x160241ec0f50839))) (q (q (w 0x12cc1ef80bb10f2 0x1ddc373871d0592 0x1da428c850f0ece 0x1dcc252877b137e) (w 0x21e60de83b70aaa 0x108432d84f5130d 0x10541ae84b30ed6 0x1d9428784e70eee)) (q (w 0x14643b3876f0e7a 0x12943bd83eb0eda 0x1df41ec854d0ee6 0x21e40de83b50b56) (w 0x96c4cc41bd9336 0x1d9c164883b0dce 0x15443b985190a1e 0x1da41ec854d08f2))))) (q (q (q (q (w 0x21e4252877b037a 0xf1c11d8998837b 0x19ac34586411076 0x1dcc3bb84b3093e) (w 0x1dcc3b482c912f2 0x153423c85510ef6 0x263428c87670a1e 0x6f443c84a50a32)) (q (w 0x1dcc4d58776837b 0x1296034834c8477 0x16aa0cfc19f0549 0xb241a444e790ca) (w 0x6f424189b68cb7 0xb6e16d83ce837b 0x6f4274854b04fd 0x1d8413688b28907))) (q (q (w 0xec44cf454b911e 0x20ee24181bd0cd7 0x92c12781950305 0x1c05180a91122) (w 0x6f439f883b0736 0x20ee43b83c28307 0xa1243cc59b1339 0x1a9c325840d01be)) (q (w 0x15542a488370d4a 0xf6443c877d09ce 0xccc4c984710ef6 0x266c2768305066a) (w 0x143c3bb87730706 0xe44160876b0906 0x139e3b881bd0306 0x6c443cc0f71351)))) (q (q (q (w 0xb042738449072e 0x1dc40de81830722 0x22cc0a18878914b 0x24ae23988798362) (w 0x14c40f481e50551 0x12cc23a835906ee 0x21e43b987770ef6 0x20dc35286a70d0e)) (q (w 0x143c3bb83f10ef6 0x24ac1ec87730aaa 0x139c45289730a9e 0x60c1c883970582) (w 0x60e24181bd0ee2 0x2ec03488af0791 0xddc36486e70e3a 0x139e21a847106b2))) (q (q (w 0x1a9612580270491 0x1a8441b877b0b1a 0xf641e1863b0d82 0xb24447876109ce) (w 0x4413d854f0aaa 0x10d42768419009a 0xe643b482c1062e 0x1cfc0c183950726)) (q (w 0x6f41c1899b0ee2 0x1ddc28c87670ee6 0x1b220c1c4830a1e 0xdf41a681bd80d2) (w 0x9b42ca439386b2 0x12160ab84848907 0x15da0c0c1510301 0x12642bc44e78932)))))) (q (q (q (q (q (w 0x12260ab84888aef 0x6ca112c1550449 0x5440c241b382a6 0x15d624c8574830b) (w 0x15ea2bcc499109d 0x125c286457b8932 0x134624a84d08a1b 0x142226ac49509a9)) (q (w 0x125c2854509892e 0x134e24a84d28a17 0x237a31dc4991101 0x12644a946c182ae) (w 0x213e14d88b28e7f 0xb3a14ac295111d 0xabc18942cf855a 0xabe15783108627))) (q (q (w 0x158a188c48d0985 0x53410a44c38922 0x5be0a4816e829b 0x69210ac2b10719) (w 0x5240b841a58296 0x5c60a7847e8293 0x1202158c14f08f9 0x11a449c414f829e)) (q (w 0x11f62dd8002871b 0xa23fc5bd0005 0x16e400144818b6e 0x6e2e4801a8007) (w 0x5622b1c5ef02b1 0x17cc0ac45b78be2 0x16ee2fa81588b73 0x7020acc5f702b1)))) (q (q (q (w 0x186c15a41c18c0a 0xbce31182f2856b 0xeaa198c6290661 0x17521d5c6b70c72) (w 0x1a2c2e745bd8d4e 0xcc634583308b93 0x17822e7c65d0bb1 0x185c2e945d58cba)) (q (w 0x176630b85da8ba7 0x7022edc6170bc5 0x1abc33041c18c2e 0x178e35785fa8bc3) (w 0x12022f7c6af0bfd 0x1ac42db44818d62 0xad635882b48b6f 0xa2dcc69f0b71))) (q (q (w 0x1a042dd40038d02 0x11f6328847c8b77 0x180a2f8c6510c39 0x184c23f45f38c26) (w 0x5460a8801088ff 0x420afc15f0021 0x54c008415782ae 0x5560aa801082a7)) (q (w 0x420aec15d0021 0x1d4400845f58e36 0x17ee3ac80108bef 0x422ffc7550021) (w 0x1d6c00846038e06 0x184e3a980108c0b 0x5aa008c6c70021 0x340b540098012))))) (q (q (q (q (w 0x3e007816a801b 0xac20b5c2b302e1 0xacc0a741718566 0x5ae245816a829f) (w 0x53a0b8c48b02e1 0x124c244414f8916 0xace24986c08563 0xe32244c3b10e7d)) (q (w 0x8bc058438d86f2 0x185e41d88368917 0x60a30dc569001d 0x25e44bf41838a2e) (w 0xd643ba877709e2 0x188e186865a8c3b 0x12144db46298ece 0x19ac328c1830c73))) (q (q (w 0x1dc41608183090a 0x1976324862c8cb7 0x18a61ac83710c51 0x1c12330c26d0ec1) (w 0x153a335c4250286 0x12144cf46818152 0x240aa468b8306 0x1a041cd469f801a)) (q (w 0xbb443146818a9a 0xdd41b6852285db 0x12e425d886286db 0x1a9e02681b28977) (w 0x15ec140827f02ca 0x28c49446af90ca 0x13407b46b1800e 0x1ac435bc27f0502)))) (q (q (q (w 0x152444884710892 0x196c345865106da 0x1dc435746c18306 0x1407b82808d8f) (w 0x65413c88bf0286 0xf2c125824f0466 0x11d444886b107fa 0x29c14046c78d8e)) (q (w 0xfc438dc39b0e07 0x60c1b686c10d8e 0x19442a4865b0576 0x9c06446518d16) (w 0xff42c682490496 0x153c1b684711122 0xaec0c1848512e6 0xe641ca865b086a))) (q (q (w 0x21dc1e2436d8ca2 0xdb431c46518b0a 0x21f41a7436d8306 0x196e1d789408c73) (w 0x1a2e2a783b10aa5 0x1b064b9871b0aa5 0x1d9a363c51d0ecd 0xeec4ba471b85b6)) (q (w 0x219c499473f875e 0x15441db89a48ea3 0x1cfc1a2851112e6 0x1d4e1b687710582) (w 0x14bc2d0866b103d 0x1b1a335c6830d66 0x268a3a9c36d0ea6 0x11cc238836d0a22)))))))) (q (q (q (q (q (q (q (w 0xb0439f8753075a 0x1cfe1b6851d0ee2 0x218a3a9c85f0815 0x25523aac4bf097a) (w 0x1d6623c89590cf6 0xd2a3adc1a304fd 0x6f61ac837d037a 0x100c38e87590d81)) (q (w 0xd2a1bec775061a 0x1b24318836100d2 0x22cc4ac81450c9a 0x107c22487050e3a) (w 0x2562360c30d1262 0x1c1431684250c92 0x22cc03481430696 0xd641bb86c90e3a))) (q (q (w 0x1ddc18686c108e2 0x24c428e85110ece 0x1cfc1b681830eea 0x1d66051839a8d83) (w 0x23cc2a7847912a9 0x25641f8864d0d5e 0x1dc438e897306fa 0x107c0c18775061a)) (q (w 0x1cfc15d84490e0a 0x14743b387770d82 0x1d6c26e437d86da 0x1a41a5862d0cee) (w 0x22cc4a686c906c2 0xc34278871d12e6 0x1dd428e876706fa 0x60c3bb873f06da)))) (q (q (q (w 0x1abe2e085a286fb 0x14441b646c18a5e 0x207e00488b68eb7 0xdf241dc00d001e) (w 0x141c353437d8eb6 0x111c2d8828104fe 0x21de0c1875b92e6 0x1df243cc0df0819)) (q (w 0xdf639f837d10ee 0x1b9c2f483df1359 0x5fc49780b3023a 0x22dc382812300d2) (w 0x37c07a80f10e3a 0x253436488910ef6 0xe0c20c851d0ece 0x10541ca87690732))) (q (q (w 0x5fc45b4123886a 0x9b410f80f50492 0x105420c83990246 0x21de21a88910666) (w 0x18b423c867709b1 0xc141ca834b138a 0xaec3b8812307fa 0x1c74034847106c2)) (q (w 0x2534364851d0ece 0x21dc3ad877d09e2 0x1d8c28887770eea 0xdb40c18435109e) (w 0x153c30d80c88247 0x924256817f02f2 0x9b44c988970496 0x224443b89730246))))) (q (q (q (q (w 0xdb43b8884f0ec6 0xe0c1e24123886a 0x30c06288b68307 0x186e0c9824886db) (w 0x1d6e06f8383082d 0x1cfc1be81230ed5 0xdf616f83d68247 0x13c429e88590b41)) (q (w 0x18ba39fc55708f6 0x21de29e8859919e 0x21f603282cd0699 0x1da428786290ee9) (w 0x22061b88773131a 0xf7c2048989106d 0x1ad4333488f8716 0x11ec278823b0b42))) (q (q (w 0xf3c16185190eea 0x3944478769131a 0xed420f871d0dce 0x1dac2228705075e) (w 0x48c3bc85570866 0x1dc416084430efa 0x168211dc7770ee6 0x229c1e2488f89de)) (q (w 0xf7c05d88a58812 0x144c4c648a78716 0x1b9c07288a70ed2 0x48c3bc83af0e3a) (w 0x10cc3b584450e0a 0xed43bd823b083e 0x1d8a11dc7710582 0x217c20348af909e)))) (q (q (q (w 0x1d9c278830d0b42 0x217e28b851d0eea 0xc342d088a10691 0x145c3ba48a189e2) (w 0xf3c3b382c31142 0x217c1c5876905b6 0xd643be841f05b7 0x1df42ab823b0eee)) (q (w 0xebc219876b0ef6 0x1dc416083b50886 0x1da2450c1230ef2 0x1b241c583610e36) (w 0x22bc0a2885f05b6 0x107c3be855708ee 0x1ddc09187790ef6 0x1dac1d783b51142))) (q (q (w 0x1dc416084430866 0x2fc32842db8476 0x8ec28882da8887 0xb6e13688908477) (w 0x19b2328c54b0b29 0xb2424f84070c9e 0xa5c330471b861a 0xeec1da86508cc3)) (q (w 0x8ee11d87710582 0xa7a328c631069d 0x24c15448918c2a 0x50c45940938222) (w 0x664102881e8223 0xaa407780ed04ce 0xa5c0498761054e 0x24e38e87711166)))))) (q (q (q (q (q (w 0x269a40fc0e5114d 0x66441d48a18476 0xa9c15485af0466 0x219e3b888b310ce) (w 0xf14438c8710239 0x237e1d885ae915f 0x218a494c23b1349 0x8ec239492b897e)) (q (w 0x24e612882a49267 0x1a84298858703ca 0xf1432088750b86 0x1b9c1ef871d0176) (w 0x98c46449418716 0x12cc4a0876303d2 0x268c1b9851d0ee6 0x1ddc091877907be))) (q (q (w 0x1cfa0f4c3590dce 0x50c3828949084a 0xe0c1d8884f0ec6 0x14741a98773079e) (w 0x11c40f487691252 0x1dc416081230ef2 0x1dec49987770476 0x14aa0f4c8a10eea)) (q (w 0x1df42e185ab09de 0x185c1e185570c82 0x217a1b9c4b30592 0x1c1230bc557084a) (w 0x1d443be86170126 0xdfc1b987730a2e 0xedc1ec87770ece 0xd641c587710582)))) (q (q (q (w 0x155c278897e8127 0x14743ba87510efa 0x11d41ac80930a32 0x1ddc11d81230ef2) (w 0xb041f5876907b2 0x7a43bd88b30ee2 0xdce12d84428127 0x2522221c8670ef9)) (q (w 0x1c7407288a7084a 0x1b9c04981110e0a 0x7a41f583b70ed2 0x1dec11d87710582) (w 0x19c2049c1230ef2 0x239429e41e98be2 0x11ec2ab88768c2f 0x1dd43b9877d0c52))) (q (q (w 0x11d42878511071a 0x1de43b4838b0ee2 0xb041f5823b0246 0x24c3bd89330ee2) (w 0x1c74212881e871b 0x1b9c45981430e0a 0x1a407288ae8c53 0x1c1438e86c90176)) (q (w 0x22cc08f8143028a 0x23fc3b386e707be 0x6f438e46718716 0x155c29e86970c62) (w 0xe0c1d885ab0efa 0x1dcc4c6830d08f6 0x143c28885330eea 0x23fc3b381230ef2))))) (q (q (q (q (w 0xe4c38e41bd88e2 0x19c40de87688727 0x1de411d87710582 0x23cc32041bd8246) (w 0xb2423d83c309b2 0x2522338c38b061a 0x48c3bc823b0c52 0x6f41f58769076e)) (q (w 0x24c1c687710582 0xd541e740938ef6 0x10520dec38f082a 0x147430e435586a2) (w 0x1df21c6c5570a32 0xec41c6861d9286 0xdfc0de876906aa 0x1de423989a108e2))) (q (q (w 0x8ec3b882c10246 0x20dc3158348837b 0x145c3b943558592 0x1d9c4a88355071b) (w 0xd441aac415060a 0xd6420a87770aae 0x48c3bc84750886 0xeb41f5876907b2)) (q (w 0x8ec3b882c1037a 0x1d9c1b083548887 0x20dc463895486ab 0x1dca314c55708f6) (w 0x1dd4314862b8a3a 0x1de42ab83550632 0x105418287770ef6 0x110c4d086c90c3a)))) (q (q (q (w 0xfac1d683b70ed2 0xb0409181bd07b2 0x1dac3bd823b0ee2 0xe3c4c641bd8126) (w 0x18bc05d889c8633 0x105418283490e3a 0x1904318839286ab 0xb241aa83830786)) (q (w 0x1b9c18c876907be 0x23fc238876706b2 0xd5218cc5110ee6 0xd641b887670592) (w 0xd56288877308ea 0xdc6164806910e5 0x2ec1b885130ecd 0x47c4d086c90e3a))) (q (q (w 0x105c37380df06aa 0xf641f583ad0ed2 0x6f428887730632 0x1dec11d87710582) (w 0x22da049c0930ed6 0x13d443141bd813e 0x9b4153431989ee 0x22cc14b876106ab)) (q (w 0x81c15443938e3a 0xe4e1c980928887 0x1876238850f06fd 0x1dc416083f50476) (w 0x146404983931342 0x18b41c586168e7f 0xec433288810ed2 0x1dcc2c8847b0aaa))))))) (q (q (q (q (q (q (w 0x11c41bf85110a6a 0xb041fa81230ef2 0x171a30bc9a10ee2 0x15543b4866b0716) (w 0x261449283cf08f6 0x14741a984f10ee6 0x23fc238877706b2 0x8ec09187790c2e)) (q (w 0x24c3b882c107ea 0x1dac1c989a10d92 0x16ba1a9c73f0eea 0xd4c3be85c78ade) (w 0x24c3b882c10476 0x254429a89b486a7 0xfd4238861d06fe 0xd444c284148a6b))) (q (q (w 0x11c429a88ff0a3a 0xfd411d89a106a6 0xe4c3b882c10126 0x8ee164849e8127) (w 0x192a1a9c0a90d61 0x258c2034393919e 0x185e01283d68a6b 0xb0230ec7711075)) (q (w 0x1002226c44d089e 0x6342c1466b8576 0x1682358c4bf0a62 0x28c1cf473f89e2) (w 0x1dea3a8c3d5079e 0xe442a6476392ee 0x15b42a743918ad6 0xf400a847e8ad7)))) (q (q (q (w 0x85431b834d0692 0x561e183c70132 0xc4a04cc1410551 0xf61a68349007a) (w 0xdf210ac2b70801 0xbdc2004313818a 0x30c2a883d7076e 0x18de2df867286fb)) (q (w 0x1182339c2d5079d 0x155c39f481f90ae 0x20ee4d784608e7f 0x213e2bd8579110d) (w 0xf5242bc0f10501 0xadc33542df85be 0x217e07782828cd7 0x29c1ce48678362))) (q (q (w 0xb241e148738832 0x1c0e054870290ef 0xa0a440c2c9078d 0xc8420c48878356) (w 0xe7400580a7113b 0x87c12448a192a2 0x231e455834a915f 0x10ee21f843b0581)) (q (w 0xf601e86251115 0xc4221fc2d707a9 0x9b415241e983d2 0x222e1ec85948c4b) (w 0x23261f983ed0581 0x248216fc0c505bd 0x15dc2ca48ff8776 0x21ce43984149253))))) (q (q (q (q (w 0x9c0ca82430301 0x164a0c0c3d5095e 0x16c2499c57104d2 0x15c42d7494189fe) (w 0xa0c05282249293 0x92c3b0495384fe 0xae417e892092c7 0x158c2f781a492eb)) (q (w 0x25e612b84ec92ef 0x25fe061821d049d 0x248e2d089230a55 0x24a4c1c4c9131d) (w 0x15da4c2c2b90576 0x2626268898782c6 0x187201dc03b0c31 0x9341258179042e))) (q (q (w 0x263e0d881ab06da 0x2666230885d0815 0x153a43bc38b10ed 0x191c203499b9382) (w 0x87c0d5827e880f 0xe661cc8552933b 0x267e1a083370829 0x16b24d1c33b0581)) (q (w 0x104427649a58a06 0x26a623c84ec934f 0x13424d7c21f132d 0x15542c949b58336) (w 0x26fe18a8872936f 0x16b24e0c5b70c0d 0x171c16049c789fe 0xdac09b84628b8f)))) (q (q (q (w 0x272649e852e826f 0xb4615c82d10ea1 0x1882418c83108c1 0xae422942b5856a) (w 0x17c434e84c28c43 0x1a7619a89128987 0xe9e11583a70985 0x130e1cb80c307a1)) (q (w 0xe9e2d383a70b41 0x18724e5c24107a9 0x15542a849cd841a 0x14ac49e8464939f) (w 0x274e1d6839e93a3 0xd9c25e84f908c9 0x2756321869889f3 0x14c24ebc2bb0a19))) (q (q (w 0xe2c1e2493d927a 0x276e1c583c293b3 0x26fa4eec84d0501 0x10d443949df886a) (w 0x278e48d83f113c3 0x16ba4f2c5710b29 0x81c4e649e78ada 0x27a6054839c939b)) (q (w 0x16b24f5c2730b2d 0x163c15349ed8392 0x27c60f282a493df 0x119432c85c30a62) (w 0x12c41ec877706ba 0x11824f9c11f0b1e 0xa924c5c42d1316 0x147426889f58336)))))) (q (q (q (q (q (w 0x27dc4f9876693ef 0x163c17f876d13de 0x27be4b987788b1f 0xbfc26a819b033d) (w 0xc144bc419f8b1e 0x70c1a584d58a2e 0x1b24108871d00d2 0x2bc1d5458f8282)) (q (w 0x15541138319070e 0xfb437385930aee 0x1d943b788770ed2 0x1de41ec877d0e7a) (w 0xa541e58962870f 0x164c2bb84150462 0x1dc446483ed062e 0xf0c1c2803c852b))) (q (q (w 0x1dac14a87690592 0x1dcc25b84b5070e 0xf643b2876f0a2e 0x1df4278877509ea) (w 0xd743be842d0ef2 0xa561db8576807b 0x163c0b183878b26 0x228c32a803d0e0a)) (q (w 0x13bc298865310ea 0x170c29784f10eea 0xa9c08f84650cb2 0xd7415281e507b2) (w 0x225a01ec7770efa 0x9243b043ab92e6 0xf0e38e8973052e 0x15a41d5861d0326)))) (q (q (q (w 0x1d9c01e85930757 0x5941c3403d854a 0xa9c15281410422 0x13c44db85a087db) (w 0x195435a85190eea 0xfb4382842d08c2 0x47c1ec877d0eee 0x14643ba458f854e)) (q (w 0x19642e1852f09e2 0x82c364836b08ae 0xf643be87770b1e 0xa9c08f82a503ca) (w 0xdac4e484568b1f 0x82c102861c92c7 0x1dd427889630d92 0x163c2c985690a32))) (q (q (w 0x7941ec877d0eee 0x163e153811f054a 0x6c43b0836d0495 0x8c41fc871d052e) (w 0x13b40e185930c3a 0x145c15b833504ae 0xed415283ed08b6 0x164c1d583b5130e)) (q (w 0x14bc27784f10eea 0xd7423286590b86 0x47c2c78767007a 0x1ddc15282a703ca) (w 0x67c1ec876d0efa 0x67e2bb8592807b 0x119201ec2db0079 0x1dcc1ae84b3127a))))) (q (q (q (q (w 0xf6428c85170ece 0xa2c43143ab823e 0xd9c25f855f07db 0x14b42d085a706c6) (w 0x19542e186b50a5e 0x10b411384610cb2 0x50410287050c3a 0x1dbc4b186c90416)) (q (w 0x47c0f2873d0eca 0x13c41d5877486c7 0xa9415381e506c6 0xd9e3bd83d90eda) (w 0xb1c331814f093d 0x161c0c683190b7e 0x145c29387670ee6 0x1d943b783ab0a32))) (q (q (w 0x1dd427b83d90e7a 0xa342d2414f89e2 0x16ec18c860f084e 0x209c2c286b104be) (w 0x195432b85c30d6a 0x1b9c1b584570cb2 0x1dbc07c81410d92 0x13dc14d873d0eca)) (q (w 0xeae08f855709f2 0x14fc1c482370299 0x198c30481710a7a 0x53618c85bf0ac6) (w 0x20dc2c28289097e 0x1ad441385a50b02 0x194c32a865711a6 0xeac382842d08c2)))) (q (q (q (w 0x1d943b7855709f2 0x13dc278811f0e7a 0x8de0c9821082e3 0x1b221b3c3670eed) (w 0x99c424861d040a 0x66414b87610dce 0xaa41ec83898e3a 0x161c259838c8757)) (q (w 0xf641d58657104e 0xd74363438d84a2 0x13c432c85c30a5e 0xe241d5c8530ee6) (w 0x9441ec838d0eea 0x136a1c6c2a903ca 0x9fc3ba816b0346 0x158c4b985170bc2))) (q (q (w 0x157c0da8779029e 0x187425f85570ac2 0x99c13585870b0a 0x1dcc41188c5104e) (w 0x257432986570ec2 0x1c741b58457052e 0x1cf43b781410d92 0x1b9c08f825107b2)) (q (w 0xc2c0d2414f871a 0x5ac4aa830b89b6 0x16fc2f085ef0c3e 0x169c3ba828b0ac6) (w 0x157c3b983190a2e 0x12fc25e85570ac2 0x209c2c385850966 0x195432b88c50d6a))))))))) (q (q (q (q (q (q (q (q (w 0x1c1421684610ca6 0x1dbc1c6811f029e 0x9441ec873d0eca 0x169c2938586829f) (w 0xa3421585a6871b 0x16fc18c860f0c3e 0x15842af81b50b76 0x161430e84bf097a)) (q (w 0x209c133826b0b0e 0x195432b87610d6a 0x1b2438e8457052e 0x1d943b780f90282) (w 0x47c128829b0e7a 0x13e603d8146884f 0xf43bd814f06cd 0xf63b6877d0eee))) (q (q (w 0x53202fc33900bd 0xa2c14484bf097a 0x16842c28581106e 0x234c2ab85a50e7e) (w 0x209c32a86b50ca6 0x5c42d0414d8cae 0x9942c3414f8aae 0xc2c3ba4367897e)) (q (w 0x7cc02b83310a2e 0xcc628c87668617 0x13c41ae858f8eea 0x12c42d2c52d0a62) (w 0x118432c85c30b2e 0x6f22d3c1e5023e 0xa0412580270362 0x25cc1e1877504fe)))) (q (q (q (w 0x53c1b1877909e2 0xa5c3b085a70ef6 0x118432a86b50e3a 0xa9c3bb82a5023e) (w 0x53e3be876d007a 0x6f632c85c30b49 0x924062851d117d 0xf7410b87690496)) (q (w 0x1b2410286e70c3a 0x118c1ae836b0ece 0x165c258819b037a 0x47c38e82970ec2) (w 0x53c152876303ca 0x1db401e82a70eee 0x5c41b1414f8efa 0x66c2cb877b07ce))) (q (q (w 0x25cc0e187790422 0xa9407882810506 0x1dac38281410dce 0xa9c0a78421085a) (w 0xf43b6877d0eee 0x145c1d58774807b 0x209c2c384b30ee6 0x209c1c6414f8cae)) (q (w 0x195432b814f0d6a 0x1dec0a7838882e3 0x1ddc15481e50a96 0xb6c3b141bd84a2) (w 0x5ac18541bd837a 0x198c30f86070bde 0x16fc2db85630ee6 0x12cc25e85290abe))))) (q (q (q (q (w 0x161c2c2818f0a4e 0x209c0dd814d0512 0x195c0a78705118a 0x5c421386530cb2) (w 0x1cf43b2876f08c2 0x94414d877d0eee 0x6f416d877b023e 0x53e3be876d007a)) (q (w 0x5ae38e86610ef5 0x53c2168705084e 0x1db401e81bd0eee 0xf9c0b5414f8efa) (w 0x1db401e86e7029e 0x9c0518150807b 0x5ae0d68282829f 0x5c63cb83df0dd1))) (q (q (w 0x54a0dec2630f2d 0x11141604263809a 0x343a142db8892 0xa0a185c78d001e) (w 0x108c4b0436381e2 0xc2e004830a8713 0xe361db83ad0a99 0xa0a1d5c0bb0dd1)) (q (w 0xe2c45443c3835e 0x2784160442793b6 0x14a61d687588a4f 0x21da2a5c87511b1) (w 0x9fa2d2c2c90c72 0x19ec20545a78436 0xae41ff45bb89be 0x188c00a43fb87f6)))) (q (q (q (w 0xc2a00ac8751146 0x21341cc430b8f1a 0x15a42a743998e86 0x29413f43ff8436) (w 0xd8436540a58506 0x67401b45e18f26 0x24640108356806f 0x210c20b45ef85ba)) (q (w 0x182647f85908c0f 0x183e49089891249 0x14f231cc3b5082d 0xb02330c83711ce) (w 0xf4417b88390c72 0x274c1ea463987ae 0x19ee05081548cc7 0x107420c83af1345))) (q (q (w 0x1b1e41385828d63 0x154a3acc3950aa5 0x1d8e1ca854d0462 0xf5c2d782d71085) (w 0x150c29f83830aaa 0x7b40ac48a988f6 0x239e0be824c91b3 0x114a47fc2d50581)) (q (w 0x24662d785ad0682 0x12c42aa86af0a59 0x1ff2357c5970b2a 0x25d430749739186) (w 0x25d610382a48c1f 0x25e617f82f907a9 0x233626f88cd0a85 0xf5c1e88025120d)))))) (q (q (q (q (q (w 0xe741d78418920f 0x7242864987907a 0x237646e85a29313 0xae421c88df0c0d) (w 0x16d62da873e8c0f 0x237e029805511c1 0x238607380ab0209 0x16b24d1c56512c9)) (q (w 0x23bc2d749b789fa 0x232434085ad09c6 0xe342b2854d136e 0x1a0424b85ac8d03) (w 0x271c34f46818aca 0x251c2c8822d092a 0x153405486810b2a 0x1b12340c5650a9e))) (q (q (w 0x1b3a036c06b00da 0x19e036872500ce 0x14c2036c2c90699 0x226c3bf48ef86c2) (w 0xd744e8482d905a 0x26de0d584ec9137 0x1bc6378812b0e51 0x108437f812b0e75)) (q (w 0xd7422f84650de2 0x11dc08684588de3 0xd741a549c988e2 0x274e1ee86e293a3) (w 0x208c1a681d50945 0x27ba0eac2c91146 0x11f430044a38532 0x242fd447d834a)))) (q (q (q (w 0xa022fdc7fb001a 0x252c10f838310f2 0x7ec0fa80088c03 0x7ec0fa869e90f3) (w 0x102c32e834a93b7 0x27861ed89608cbb 0x1e624f7c52112a1 0x27ce20f84250b62)) (q (w 0xa3e4258293051d 0x212e20783af073d 0x1cbc004800d0be9 0x2434243834a93ef) (w 0x27ee1b0830d13f3 0x27de397800f13ed 0x27f62d683bb09cd 0x1d4c48149ff8b62))) (q (q (w 0x23a42c14753861a 0x1cdc45d88e31403 0x280e39c8213043e 0x9fa46ec8dd0b05) (w 0x281639c84b31406 0x24503c00f0e8d 0x28263d381a7035a 0x1e9c004800d140d)) (q (w 0x13c425988dc940f 0x153c34585789417 0x283e2108752941b 0x284629f83930815) (w 0x218a418c8310b09 0xb243cf4a138512 0x27f44a04a158f52 0xe2c4f0494189fe))))) (q (q (q (q (w 0x23ee47d84e693c3 0x6cc1a085150a19 0x215642a85af0b5a 0x9fa4fec1a70505) (w 0x6540f14a17845a 0x23ec2ba4a198332 0xd7c1b587c691f7 0x108421187169437)) (q (w 0xc4e18989068e2f 0x153a50ec1eb12c5 0x25e42694a1f8566 0x4f41b5895c9443) (w 0xb41f980369447 0x147c484403787aa 0x24342f888d8944b 0xd2a1b3c367097a))) (q (q (w 0x234c46648d9861a 0x1a542a148cd918a 0x105c182838309be 0x194c231841f0832) (w 0x193234ac47b119a 0x5ec12746518ca2 0x9c41398008919b 0x28a61128280944f)) (q (w 0xadc15d839f1385 0x28ae0d482829387 0x121246dc8db1451 0x9fc506817f09d2) (w 0x1f92514c21f125e 0x1c5e38b870d085a 0x28b636f85570db5 0x247e1c183d9123d)))) (q (q (q (w 0x28be32588cf0a81 0x143c518c5110909 0x11cc49884589467 0xd84035887e946b) (w 0x18fc4ec406b8592 0x21fe23d878e8c7f 0x12e41a688a305e5 0x14c2179c35b0066)) (q (w 0x228c346834d05d2 0xcc04685cd0ba2 0x1474242435b86c2 0x285a25cc5190aa6) (w 0xd0428645cd83b2 0x16bc2d681af146f 0x28ee1198a171473 0x28f63a182970be9))) (q (q (w 0xc2e4fb82970615 0x19d618683610ce9 0x28fe15b82b908b1 0x1e22387c7170e1d) (w 0x1cd238bc72b052e 0x20c2520c793052e 0x1cdc1f3813511c6 0xa3a521c7390e02)) (q (w 0x9cc1554a458552 0x16b451b85ae948f 0xa3a524c233146f 0x173444a4a4b854e) (w 0xf6420f85b48b9b 0x16d62ab847708ea 0xa3c15485cd1495 0x7d40fd830a8b9b))))))) (q (q (q (q (q (q (w 0xa3c44a85cd148a 0x291651d82a68b9b 0x292e1f3813d12c5 0x29361e88981018d) (w 0x293e03980710be9 0x7f40ba807303c5 0xddc1bd82c082eb 0x7fc0fc89f686ef)) (q (w 0x165417f819683f3 0x65c2cb41ff8b26 0x7fc2bb83b70572 0x8a419582ec86f7) (w 0x168429581bb031a 0xc620c6c52d0b46 0xbb6132825f07d2 0x118a4e9c9d30e4d))) (q (q (w 0x12cc2964a5186ba 0x151e2a3825694a7 0x134e29b851109a5 0x1b8a52ac5710b59) (w 0x9cc1524a57827e 0x296e1e7872694b3 0x85c116889f1129 0x29761868728913f)) (q (w 0x18f252fc8bb0e61 0x3c420b4a618d6a 0x171e43285c694c7 0xa1c532c0f10e01) (w 0xdce1ef8372850f 0x2252533c41f0b61 0x131c1604a69843e 0x29b628f889494d7)))) (q (q (q (w 0x246c1fa821f137d 0x1c7c39c824b1326 0x2cc128825904ca 0x1a3c2ec80d701ba) (w 0x16fc01881ef0a5a 0x1cbc080828b0512 0x47c23883d90e32 0x187c21287290dc6)) (q (w 0x50c380842f06d2 0x1c94396832b0e46 0x11d40a286c506c2 0x1c72195c41f06b2) (w 0x170c29681eb0a42 0x1c9419585a30d76 0x11d40a286c506c2 0x372195c41f06b2))) (q (q (w 0x16fc128861f0066 0x26fe0f281ef054a 0xcc537c03110c5 0xa2c14489bf011e) (w 0x10c421781010206 0x51438086e30d8a 0x1c8c38c811f0286 0x6441954a718e5a)) (q (w 0x174c2ec808f01ba 0x40407f859f0b3a 0x14b2195c0310206 0x147439841918322) (w 0x1c9429684b714e7 0x175c2e4808f06c2 0xcac347819101ba 0x3fc2cf87350062))))) (q (q (q (q (w 0x14ba0c8c1030202 0xcc04785d10d1a 0x6442df861f06d2 0x40c14582890dc6) (w 0x1c6421880ff085e 0xf6439a872d0e46 0x9b4124408f8b3e 0x144c28e84d081ff)) (q (w 0xcae344876c8323 0x21122e4c26d0b2d 0xf743f843db87b6 0x1f3a1edc3db0dfa) (w 0xaec1bf45d79082 0x2484238837f8572 0x175c3ea46098c12 0xbe416045d787b6))) (q (q (w 0x243c2078435079e 0x76c152468988e2 0xf3c17c898c9083 0x243e4ed82a4908b) (w 0x27da53ac1f50549 0x27da53bc20d040e 0x1b8a53cc27304e2 0xa5c3994a7b817e)) (q (w 0x255e164895694fb 0xa0414181ad0cf5 0xab416281e88cf7 0xddc10841e9891a) (w 0xeac3c242ad925a 0xeae1e5852886ef 0x17a294c0a71095 0x12540cb4047808e)))) (q (q (q (w 0x65e007869e80bf 0x250234fc0c51199 0x22f44e2484b82ca 0x11f60a5847c919b) (w 0x291215fc2bf0c0d 0x230c0ff460782ca 0xc4e010831283ff 0x7a24a0c51b13dd)) (q (w 0x123c18c41e98592 0x123e24684ba8633 0x278a179c2c705e5 0xfcc16844bb87ea) (w 0x27162908a2485a3 0x263a179c3e905e5 0x714286498f835e 0x1e3c440878293c7))) (q (q (w 0xa92440c51f0a42 0x104419149ef9196 0x15ec2a74323809e 0x8430b457b8d16) (w 0xe261c583888c2f 0x19603282cb0699 0xb2e10082030bc1 0x1b243b6835f0ecd)) (q (w 0xa922f0c5150a26 0x246c241468b84ce 0x9ac133861c944b 0x29fe17183d4948b) (w 0x2a0632a86b51205 0xf1a541c17d03fd 0x152e16484b30a96 0x1b12542c35d12ad)))))) (q (q (q (q (q (w 0xd741b0872b028a 0x2a2601080c8950f 0x2a2e40484b31039 0xc420b7c5fd02dd) (w 0x237c08445fd8c6e 0x266621189988c6f 0x1ce2546c5970f61 0x4f43714a8f8966)) (q (w 0x12cc2c987389523 0x21641a64a938962 0x2014259881890b3 0x3400785f6952b) (w 0x99c0fd81f510f2 0x181254bc7f50f52 0x1ff4004800d001e 0x7d4133826d1533))) (q (q (w 0x24343d94a9b8332 0x2a7e2788962953b 0x1f5a550c30d0819 0x137a3e9c7d30aae) (w 0x20c23ebc8c5061a 0xec41e84aa387ce 0x47418688c6954b 0x2a9e04f8280918f)) (q (w 0x4340a34aa98142 0x20ce1af88329557 0x1892556c23f04fd 0x8343124aaf840e) (w 0x9b4461889f032e 0x2abe28a8895155e 0x187653b82990c39 0x18941068511117d)))) (q (q (q (w 0x2abc1258249004e 0x2abe28a889504da 0x263c558c2990be9 0x225413388c10362) (w 0x23043538280931f 0x2ac445b46a782ca 0x3244c786a69563 0x9240138163117e)) (q (w 0x2254133824b154e 0x16c244fc515113e 0x2734152498f886e 0xf9c2ab883104a2) (w 0x1dac3b6877d12e2 0x15d43bc86e70ef6 0x108412888308aeb 0x1cac15288e307ce))) (q (q (w 0x1cec37187390e52 0x15d414c8a770e6e 0x15d644f8aaf0a2a 0x18724b8c20d11ed) (w 0x227c28a8207041a 0xdb61b6824c840f 0x27da30ec2070549 0x9ac4e6ca450532)) (q (w 0x145444a82ab0886 0x2252155c207113e 0x273644f8515139a 0x29de2ab84a304fd) (w 0x191c2d686010ae9 0x119441a86530aaa 0x145444a83590a66 0x28cc1558251023e))))) (q (q (q (q (w 0x114c2d885748a67 0x1b2432381410c02 0xae42c388330d42 0x14dc26984b1056e) (w 0x28cc128811f112a 0x1db437383e70a66 0x1dd42898767061a 0x1dac10382ab0a1e)) (q (w 0x2abc28a82990ef6 0x9fc10f857488a7 0x225422981c50a06 0x145415589cd023e) (w 0x245c453876888a7 0x1df44e484a3084a 0x140c282828304fe 0x59c4c2892d038a))) (q (q (w 0x141614c876b01ca 0x16b432585550d8d 0x11c420f845912b2 0x134c25882b705fe) (w 0x1c1449685050a6e 0x1d9c2298143130a 0x1dd43b586e70a26 0x2abc28a82990ef6)) (q (w 0xaac128850f040e 0x3da229c9cd02ce 0xa0413f87030352 0x28cc10f894b08b3) (w 0x2832282c5ad11f6 0x68c2dd4533843e 0x16ee140827f01be 0x28841e8846f0a6d)))) (q (q (q (w 0xe2c39385bb0482 0x1cdc47185350706 0x1cc418685331176 0x28cc28985110e4a) (w 0x141439d84250e66 0x14163808729112a 0xc3429ac5130e49 0x168435986470816)) (q (w 0x37c10f873711c6 0x1cec212828304fe 0x141427781c50a06 0x227c44a81430e02) (w 0x14544e682ab040e 0x1ca4557850f0e66 0x11642a8450588a6 0x37c4b04459843e))) (q (q (w 0x87c2a882810706 0x20c42aa89a50aea 0xaac08f8515112a 0x1cec28185b08aeb) (w 0x1ca42ba841f0842 0x2abc39c872b07ce 0x273422985050dc6 0x114e10382a504a2)) (q (w 0x14162bd81790909 0x114a2bac21f115e 0x81c28a889511ee 0x1cc414c877288a7) (w 0x1cec14c877c8b77 0x192e1ef86e28c03 0x14cc4a5840f0b61 0xa0413f81c51466)))))))) (q (q (q (q (q (q (q (w 0x50438046c7843e 0x20c41af842d0d8a 0x94430088e3106a 0x1cdc371873907ce) (w 0x187413589cd0d8e 0x2abc155811f08a6 0x2692419c515112a 0x14d247dc50311f6)) (q (w 0x227c36388fb1066 0x225413589cd08a6 0x14d630e8aaf0a2a 0xc1c1f18289091d) (w 0x1acc26c85850b46 0x1a5c46988f30d42 0x1cdc45d88e30a7e 0x9fc109821f1406))) (q (q (w 0x1c8c0da84ef038a 0x123e39987390e32 0x17425883750a6d 0x9fc0e680f51406) (w 0x180424781450506 0x143c2dd85130e4a 0x50c38082070a22 0x273437185350e56)) (q (w 0x187412882ab04d6 0x145444a8aaf08a6 0xdd419086b08d8f 0x9ec258853706f2) (w 0xb2442c43799406 0xe3c1c187270a7a 0x11b4496837512a2 0x8ea1bac72506b2)))) (q (q (q (w 0x1a2435087271046 0x134c25882ff0b06 0xde414083750a6e 0x22ec47186c70352) (w 0x180424785330e6e 0x1b8c39c816704a2 0x143c24281430e02 0x1c9428885bb155e)) (q (w 0x9ac4e6851300ce 0x225410384530c3a 0x14d439581450a2a 0x263a1bac2ab0532) (w 0x14d439583750a06 0x9ac4e684530532 0xdd628a88950c3a 0xb241c188450ed1))) (q (q (w 0x208c469849f0a7a 0x11ec2ab85830d42 0x10dc30085330ef2 0x1dd425882ff08e2) (w 0x16ec3b3853709a6 0x144c496850f090a 0x114c10389850a22 0x9ac4e6816704a2)) (q (w 0xdd43bd88950c3a 0x20c20b3caaf0a2a 0x6ac5184207939e 0xde610f827f141a) (w 0x10b438281410bc1 0x1de42ab88351062 0x94408f860106f2 0x225413589cd0556))))) (q (q (q (q (w 0x1dec0b3876d07ce 0x14541ba86e7155e 0x155441843798c3a 0xde42d889a5083e) (w 0x47c0b3876d07ce 0x9ac4e682ab04a2 0x1b9c557877b112a 0x59e30e851506ea)) (q (w 0xde61f3842d1061 0x136405a804108f9 0x1714479811d09b6 0x1a429f869b0d2e) (w 0x144c2dd876708f6 0x1db40a286c90a22 0x1c142ab801306f2 0x3d410984a31562))) (q (q (w 0x1dd430080df01e2 0x140c141827f014a 0x59c27781c509f6 0x1c743b2877b0dce) (w 0x9ac4e681b506ea 0x47c229861d04a2 0x145444a8aaf0556 0x265448f899e82cf)) (q (w 0xd844be85828557 0x14642dd87670966 0x1ddc15585090a2e 0xf642c2437589de) (w 0x1da435c83d1104e 0xe7c21288a70b42 0x84c12083750ed6 0xa0c13f80a501be)))) (q (q (q (w 0x261438e860102ce 0x51436481430e0a 0x29140e284ef0a72 0x1a432e4375912a) (w 0x1d9c3ba8361061a 0x1dd2229c51d0a2e 0x102c39f8305136e 0x1a8435186470d6a)) (q (w 0x95c2dd84b30b06 0x14e421280e508a6 0xc5c276448f8e3a 0x3d428b805d04ae) (w 0x95e0d58887039a 0xb0c3b383610949 0x1da43b981810a3a 0xf641ef84b10966))) (q (q (w 0x228c41385850b06 0x24aa18bc6b30d72 0x12962c2858307d2 0x22404580cd137d) (w 0x2261b08069023a 0x37429682f114dd 0xdbc23883d9137e 0x17642e180890ece)) (q (w 0x1ab435485c50ba6 0x40408180fd094a 0x107c21784310512 0x13c418b85a10b46) (w 0x1dac12b87750562 0x1ddc29c8375091e 0x1dc438e860102ce 0x26143b2876f0e7a)))))) (q (q (q (q (q (w 0xa8444a8a45036a 0x51436481430e0a 0xf7c4d68678819b 0x13c4059876909b6) (w 0x1dd445b8a29072a 0x6ac0d4847908b2 0x28341c180a70346 0x128c2a8828104fe)) (q (w 0x50c06680dd8ef2 0x1c7430081670eee 0x29142be89850af2 0xd6448640cd912a) (w 0x104449a42578b6a 0x1dc412b877509da 0x112448b42f1930a 0x1c143b4811507a2))) (q (q (w 0xbc43b5848f0716 0x150429f838308f2 0x84c12084a30162 0x1ddc141827f014a) (w 0x26143b8871d02ce 0x71c0e181e504ce 0xaa410286c90392 0x1a844698895148a)) (q (w 0x9fa08ac6a90b86 0x24c404982f50482 0xf641ef876908ee 0xaa40e181150b0a) (w 0x22543008a45019a 0x168408085a28127 0xe1417580ad0632 0xf1c1e280db01b2)))) (q (q (q (w 0x13d429740cd8176 0xe4059813106ca 0x3343b4836d049a 0x61c0c988af0ef2) (w 0x1ddc15281e50422 0x1b243b2876f0e7a 0x1a8443a86ad0bb2 0x1aa42e186a30d6a)) (q (w 0xa243aa40cd8b0a 0x168c296842f0862 0x12cc47741158b42 0x146428b87670b76) (w 0x4542788775038f 0x3340da82a503ca 0x1a8c35486b50b86 0x59c3bb88950b0a))) (q (q (w 0x1d943b7873d0e3a 0x18ac3b340cd8d92 0x243429683610966 0x71e0e3877509e2) (w 0xbc16780570569 0x1a4046834d0116 0x1dcc28e876706c2 0x228c41385830966)) (q (w 0x1a3c34186870ba6 0x1d943b7871d038e 0xf7c1f483e313e2 0x51438286c9019a) (w 0x59c3bb82a70286 0x2912049c0930c02 0x33615382a9040a 0x24c08f81270d92))))) (q (q (q (q (w 0x24e38e88950dce 0x23bc0e3c5e50239 0x2ec28e876700d2 0xadc1f884d10ed2) (w 0x164c51284830962 0xa0c10f80df0aee 0x26143b88777112e 0x47c0b081650dce)) (q (w 0x1b2415ac26d054e 0xb3e0f281c3040a 0x64c0cd88af033d 0x514153419f82c6) (w 0xb3c0cf821105e3 0xb3e312826d130a 0xb3c3bd89390125 0xbd60b388950e3a))) (q (q (w 0xc5e48684870699 0x12bc1b080690586 0x14743ba82b10ece 0x64c0cd88af0a2e) (w 0xdb644a81e50e3a 0xd8403481c71219 0x14743ba8767038f 0x1ddc12680b30a2e)) (q (w 0xdd606f88950e3a 0x3d43b5842508a5 0x37c1ba817f1562 0x59c3bb8283014a) (w 0x1c1408f88950e3a 0xa9c0a286c90286 0x1b241b682110386 0x59c3bb82a7028a)))) (q (q (q (w 0xda418c436d83ca 0x168a18cc52d0a62 0x20dc17683e907da 0x1a1434386b5104e) (w 0x12cc21784310632 0xf8c176425f84be 0x1ad441385a1106e 0x163a176c6850d0e)) (q (w 0xbb429688ef09e2 0x1c14373826504be 0x1dbc39e82a70286 0x16ec25981e50eca) (w 0x24c12882f506da 0x180438e82cf0ef6 0x97e0b38777112a 0x9964d78193115d))) (q (q (w 0x94412f82f10d91 0x2254167877b0126 0xa9a049c71d02ce 0x514066425f948a) (w 0x1dec0e18a76819b 0xaa4153826d148a 0x8440e182b4859f 0x1b242ab877b033e)) (q (w 0x33416782a103ca 0x1340a740cd930a 0x1544125827f0502 0x3343bc84a3115e) (w 0xa9416785550542 0x2254300871d0126 0x155c06e40cd82ce 0x3341368a450ef6))))))) (q (q (q (q (q (w 0x155416781430dce 0x1ddc300871d0126 0x14ca049c167112a 0x1ffa066c26d0566) (w 0x3763fe87fb0aae 0x181443085570bf5 0x374004800d001e 0x2d4187847c833f)) (q (w 0x23cc08e834b09b6 0x1a6c34b85c50c62 0xb24456811c856b 0xe0c48387d50176) (w 0x11ec1b082b50a86 0x1f2c06f821309e2 0x8413f8807101e 0x146c290828300c2))) (q (q (w 0x4c0bd81e30a3e 0x1ee40d381f5036a 0x142402e81cc856b 0xb3e55681e280bb) (w 0xad437e42ed8092 0x155c15ac8150dba 0xbc6136816711c6 0x2d4183830f0c31)) (q (w 0x1714451811d0696 0xd84295868f0d06 0x1bec2af82f309e2 0x201436d880d0f92) (w 0x1edc3ab8819152a 0x4c17888130e6e 0x147c28d852100f2 0xb3c030849102ce)))) (q (q (q (w 0x9ac0cf81f5034e 0x51408f826704da 0x27f417680df0552 0x3340cf81f5034e) (w 0x24c133826d04d6 0x23bc2f6808c85e3 0x17c40ac81ef0062 0x202402e82f3064a)) (q (w 0xd8428f851b1516 0x15642ad85210f9a 0x1eec40d86ff0dbe 0xbc440b881d0eba) (w 0x27f417682cf00c2 0xaa408f8143028a 0x67c0da81f5034e 0x9b413381670922))) (q (q (w 0xc604980cd04d6 0x20442c1847b11d1 0x207440d8a8b1012 0x247c20a42f1902e) (w 0x73419f833908e2 0x1ce2155c4350556 0x47c0b382ab056a 0x84c0fa82a9028a)) (q (w 0x25f2155c1a704fe 0x1f242c184f106c2 0x206454a86db101a 0x84c17882ab1026) (w 0x147c28d827f00ba 0x59c03c800701ee 0xc4066826d04a2 0x69c4fe82ed059e))))) (q (q (q (w 0x7d415481450286 0x1e604985210126 0x3c155c15304fd 0xad60048197001a) (w 0x24006800f02ad 0xd1c29542f18926 0x23142e1849f12aa 0x160c35086a91046)) (q (w 0x1fd4278847b0966 0x1fe43fe87fb0ffe 0x148415a87f70f86 0xc403c851f0a36) (w 0x99c136826b019a 0xc6049816704a2 0x54203cc217032d 0x3360068093801e))) (w 0xbce40b85571025 0xbd638a84250fc5 0xc660728361118d 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,4605259070036403376382635194481843891018940450),(13,125730867955240634914242567),(24,9298172429181061095470),(27,5050852365374812762992500056113287),(29,16617053857906804222867419894030376966),(30,9298240000218438680622),(35,111611974123661),(46,41875550224947326493763114630095437962),(47,1080992019110232231),(50,12322816898391328563207),(51,113259361722383),(53,279805581965369832402776670225),(54,12322888959833724805134),(60,1026921332368310440),(68,64688468220033086921952812913360197748496857362988306997861809061165808099340),(71,326708461183243142313704913591571707043857),(73,68915413320611904489603206),(76,106114684526737),(82,1392787),(102,8412526040113757872262),(110,1135043461781430389),(127,1121502422369714342),(136,123706736386205),(138,34714767393886764328940357050597903606720961462301),(145,1094498417932353582),(152,3122240455364105195389349438561857214248787978),(155,12987016787981905403921),(164,10847144907794660253702),(166,480499473734255572127530993747382554083357),(167,116009685147786),(168,91819019944070),(169,94018043199622),(170,98416089710726),(171,124804368777350),(172,14905419600110310195234),(173,92918531571846),(174,95117554827398),(175,99515601338502),(179,1974465),(181,11745312907),(183,14462490573459618586630),(184,1116992769119412278),(186,788223404620783751),(192,574474002033400409435051335854),(193,1540347076943732758),(194,1035927981128999046),(198,34714767393885933500583382057903757640672481845282),(200,128106997809320),(203,1026919683100868776),(207,76171477310752275358351477),(210,1342097980676988938),(217,1053937981860438154),(222,9150404751430072582169),(224,130870204740245898366631948),(227,20771479611367569615920222419256786961),(234,124825428261896389619474479),(243,13577348635934796931113),(244,297137346941367964621597106216),(252,1085466478122491934),(255,9187577558973266985127),(259,4929145522305519294551222976446496),(266,1117015867454554317),(274,1089971177462849682),(283,8855234388183685062800),(285,13208337187768711700559),(298,136343804387383),(299,61149051744445547747235199958311698480),(303,7121267466852751376430),(305,94018647244934),(306,8966153548904489427118),(314,864792845495984296),(323,8080372030950865346590),(327,1573046),(330,1135041812513890484),(341,97866333896838),(342,564568667813847565138505597096),(343,12175256455500821782538),(344,16242262243),(345,1859759),(346,125356406571176),(351,139102919499930),(357,58337386208482034704834614),(359,6826119562773111586958),(360,9187568539678377894089),(365,1026944424931295389),(367,1040450275608289415),(374,55919571458237330120466571),(376,124806650757288),(377,9298249016208954138736),(378,9150566931049000927325),(389,100067639132328),(392,13282196222757367775272),(393,7933045820878834753671),(395,309519165923712745178407501838),(396,18777515883618492049109484290443452430),(401,1053963822531436699),(405,9150593984535890436142),(408,129204293845038),(425,1035943925054292115),(426,136902151168160),(429,279798327856874156190974746638),(433,14698234013),(435,154695908942040670056164735454049429049322831961492369447328096273),(439,1026944424327389391),(440,2089306092920087586909012038434833),(441,4464634531228745654297),(443,963870379439546391),(444,309521584107469916310260129817),(445,5111783787408652626005323712725159),(446,5030639288272559713689123910205587),(447,1080981022584717456),(451,76171514204269013099806900),(452,284755528844466903997535723546),(454,133605831155925),(456,1139544311555875029),(457,3039579),(460,73450582456298422295117878),(467,517249969341432039186687935647780430217282),(469,119861331779735),(481,15772016794),(493,136354474958935),(509,136354476007638),(511,136905506963637),(515,1860037229746470986),(531,34760011924706101771681818),(541,1026942225773822109),(543,972895730502123655),(545,132504104575136),(550,1139536064882999453),(554,1135030266232520860),(555,12987016787981636993041),(563,2454451367624149555046293497446417),(574,19948973322278186973741062),(575,15089733908562725388294),(576,14499438098204019736582),(577,1121530462130938039),(578,15705358563),(580,136355885244595),(581,116560246251666),(594,34346637830270525305691522727291511717613986398233),(604,133604757332146),(605,75264561522086766345658570),(609,1094493471136735379),(616,1080992019110232232),(618,1090000867967713355),(627,1117027414004367540),(636,123156108115985),(642,5111781311830583937523975525310631),(644,1135039063399416012),(645,1135039063399415980),(646,1080994218401956012),(659,599231896087863326063799648456),(660,133055739748507),(665,9298276039463032791223),(675,134705611301043),(677,299615645461891783585207615510),(689,14315123789751604543522),(693,1139544311555596466),(698,623996742166819328860989325481),(699,1135041812513849524),(700,1135043461982617785),(701,9298276039463032750258),(722,284757342233196325944452268046),(723,16308936874),(729,14351864145614343323654),(730,4564057192239613579184868365787192),(731,14499591230488700059682),(732,14647165183078376472610),(734,3449113),(735,15089887040847405711394),(736,3121521),(737,3481969),(738,3547423),(739,9335174022963675103432),(740,1121523865061171383),(742,1491104),(743,3514649),(744,3514641),(745,3547409),(746,3514653),(747,136354475982937),(748,3547417),(749,3547421),(753,3186983),(759,7933045821979957477511),(760,14942313105852063088706),(761,3350827),(762,80273610948638),(763,1035908187906162790),(764,1139547611231617208),(766,2434149150677748454006948261855266),(767,1080944184179867760),(768,16912859260),(769,702641815480746012),(770,1116972981198831736),(771,9335133471322622255264),(772,41875732786451682386022610691887317136),(773,3547447),(775,5111783787408652626005325860470993),(777,1053922586415644778),(778,3547457),(779,118211594018951),(780,2028448957264014187361744988487686),(781,828762948696940713),(783,15052993570294320398402),(784,8265136760399987286172),(785,100949254004974105169363023),(786,136902151168176),(788,309521584070648513799190675530),(792,3481935),(793,3514703),(795,212523165492169373320940722182550256189169956884193286),(796,8412701704141543784598),(797,1117027414004408500),(799,284755528881373903497283764246),(801,3514711),(803,3383643),(804,3416411),(805,66526426882078),(807,3514715),(808,1562792506373488654),(813,133605831188693),(814,27808651518889292021841934),(816,299616552599090951114170499154),(817,73148055835491134084399250),(818,75264118786712700272099528),(820,3449191),(821,136354476007629),(824,284758853980834210783664201807),(825,1040450275608510665),(826,279807093823638639888784769041),(827,3416427),(829,96217603432582),(831,240188175867049786649616834577),(832,1139547611231772898),(836,576948975380726482215328415899),(837,106115154485424),(840,1090000867967975594),(841,3039591),(842,36390740160449585979765333040937910304),(846,1026942225639629000),(847,968374537145409671),(850,101167352135815),(851,1053942930266800302),(855,616559428347343398083389521968),(858,3416445),(859,119858714083474),(864,37783212016548399215509552),(882,80273610948632),(888,106394770266947364672176207),(892,1117024664016519257),(897,1728659),(903,1135030266030686301),(907,15033876576),(909,2170475350252355925755882562535503),(927,114852565094406983399596124),(929,819735405792378934),(931,864771402066083904),(932,927821796849270862),(934,1008886590141939808),(935,125903880405126),(936,8929206035155875692742),(937,309519165923766794971609792538),(940,1094498968963571890),(941,120960976576539),(943,1135006073687965820),(945,1094498968963571893),(1001,9298249001915302977622),(1003,15237492543926395592746),(1039,1715924790516842528),(1040,1026940026280878283),(1041,3383655),(1042,9150621011627119288416),(1043,3449209),(1044,3088753),(1045,1697919188905623600),(1046,12886393006),(1047,13577312604388730871887),(1048,36574286124867380446691360),(1050,36574286124865180886564896),(1051,13872496542763753201752),(1052,120410617782426),(1053,29319845722928921511723030),(1054,120410617757835),(1055,3481959),(1056,106115221545127),(1057,1139536064883155144),(1058,8597218685024632193230),(1059,16308953258),(1060,12987016787981636935697),(1061,1139547061408850093),(1062,133602676392070),(1063,623996742240588306150480822446),(1064,36574175493949131160223792),(1065,309521583996834513706558095408),(1066,1139544861848199306),(1067,14698299549),(1069,3514721),(1070,2892123),(1071,11409793163),(1073,2028448957264014187371642338213922),(1074,1139536065151606984),(1075,15771869323),(1076,1094495120471548102),(1077,105558351282222),(1078,69519986937908557633470598),(1079,3449175),(1080,12654610566797003505678),(1081,8929215044004330766538),(1082,3383639),(1083,103367400792108542938767439),(1084,8412584591307564245127),(1085,1292580927314640918),(1086,12322888955985366491143),(1087,8486321992267675230262),(1088,103369872980071943854538774),(1089,9150593984536427307062),(1090,2892119),(1091,15772000410),(1092,9298028306845622304814),(1093,136905573728345),(1094,2072805),(1095,1711498158918238300),(1096,15975173134797358104608),(1097,1490991),(1098,1491118),(1099,106115221569709),(1100,1458315),(1101,34156139369260888915304480),(1102,70730278001249820706291850),(1104,599233709292125307270466224332),(1105,3383631),(1106,27808651554922487624187926),(1108,503659944503287296245360290675287229521970),(1109,2744607),(1111,133603012305062),(1112,529900599740840194487313678350),(1113,1573038),(1114,13208413754460270542886),(1116,4340945744509329376183600873127950),(1117,1089999759597133854),(1118,16309330130),(1119,1035923583082487942),(1120,12282405034),(1121,16711983288),(1122,3383659),(1123,2170443156859309796560849382588430),(1124,1121521666105204940),(1125,136351858475181),(1126,9298276039463033012434),(1127,3449203),(1128,1008926723860029584),(1129,3383667),(1130,8634062630277010899082),(1131,3039601),(1132,12322906976431257542670),(1133,1089972826864304274),(1134,37783396497499936803749944),(1135,16616688715103144019930474951534026758),(1136,703177750965524787600633831443),(1137,1135043453391888414),(1138,3416435),(1139,1040432681274695830),(1141,1860050425496748082),(1142,1630414672786972770),(1143,13577312602188029493265),(1144,16980344949),(1145,3481963),(1146,1103514963975757970),(1147,106115154444457),(1148,5679292583396151345286578035630095),(1149,9335169527061702672557),(1150,2028463814962558657141726528421898),(1151,8523422700980582056135),(1152,1657421977235587152),(1153,14020088508102268911676),(1154,9150449786876590481433),(1155,8486470663288824971407),(1156,8486470663288824971398),(1157,1094495120404332698),(1158,13577366650333239574576),(1159,68915892990007614341767314),(1160,118211594215559),(1161,1026942225639637192),(1162,8412710711340798976150),(1163,1026944424662982860),(1164,9335151502766045298844),(1165,1121521666642092236),(1166,1116998273120764077),(1168,76171514204269013838266580),(1169,7708226848520150628444872972664912),(1170,75264635363109006095352008),(1171,1121515066820534441),(1172,76171514204260216671240372),(1174,1085492869623087313),(1175,133602945056918),(1177,1139547610493149365),(1179,20771641895409547508742027653908070434),(1181,977398780709625990),(1182,1589832797848731696),(1183,16308953242),(1184,990912328639283375),(1185,139104597319899),(1186,1121530462063894697),(1187,136905573990569),(1188,139104932823221),(1189,133605831098551),(1190,1013430876196315281),(1191,693282995252667918627511648273),(1192,8634067138824709456076),(1193,133053122248874),(1194,13356005721448725102666),(1195,255044967790932805512935505942),(1196,104576031414278396255133725),(1197,16443154602),(1198,299615645461932312132019552281),(1199,12765709902292852490266),(1200,29319845736440270149648410),(1201,34156139337730741036646417),(1202,134156727894199),(1203,13577312604388663763017),(1204,29319698112943136233275424),(1205,134156727763127),(1206,133602944966795),(1207,1035925232752582790),(1208,132504104657065),(1209,15369437304),(1210,132504104665261),(1211,247603725590029681966163705866),(1212,128107534688406),(1213,123709823844433),(1215,118209782268051),(1216,118761685926023),(1217,1121523315305275561),(1218,123709353738286),(1219,73148092724470731120984203),(1220,1080994218401956017),(1221,37782916796574629366071325),(1222,8486475169637500305608),(1223,139104060448987),(1224,616567892894588977933727752392),(1225,1121520017039089872),(1226,130307229155533),(1227,8486331036855090659496),(1228,29319808829433623911571482),(1229,75264598406563314047271062),(1230,133606434857133),(1231,130306826453197),(1232,123706736386193),(1233,1139547611231699127),(1235,71335294344912791315759259),(1236,1062978718233084003),(1237,13208413754460270772294),(1240,869295345343209638),(1241,37783212016548400826384464),(1242,1080992019110232241),(1244,6420115518126182506542),(1245,139104933011692),(1246,1094492919233298567),(1247,14061891058389487473187994570358876825008928151507081999056913),(1248,11252964273515818975266),(1249,614091407762758549366939762834),(1250,968389380350853254),(1251,139104597401773),(1252,623989789920938291659305222299),(1253,7969961822626478743731),(1256,12322934001327489499150),(1257,117654254460958),(1258,3039575),(1259,1080994218402029740),(1260,12618090910408166268950),(1261,68915892971992665942253714),(1262,133600998670470),(1263,73148314107924214735036621),(1264,299616249703458678613349761050),(1265,1080994218401956011),(1266,1139547609419415733),(1267,139104530170037),(1268,1089988771796639923),(1269,1121523865061171369),(1270,139104596926637),(1271,1116998822675218605),(1272,12953518129),(1273,8707682909056487833629),(1274,128106058154153),(1275,98967590600734),(1276,309519165923712745178675937294),(1277,309519165923762284772831928334),(1279,1139547061408858292),(1280,36574286205938771480215602),(1281,5111781309108619257439356522528798),(1282,5111781309108619216911907678519326),(1283,864790096045736000),(1284,7084360468456138932288),(1285,309521584107542001946609549368),(1286,9298276039463032791218),(1287,309519165923789312969746645018),(1288,287236849347498364010905354266),(1289,170157800514327138535910292742315400511517),(1290,8486466149785069477952),(1291,12416622762),(1292,833262149740863630),(1293,1080977166776803345),(1294,34156139337730740969537553),(1295,134156727500975),(1297,36574175471427282584936465),(1299,9187505475537685807239),(1301,11611095179),(1302,9298248963432396005392),(1303,1562812850090164274),(1305,1974499),(1306,76170628652458287555674268),(1307,1139544862251368620),(1308,9335151511559252312235),(1309,9335133466924575744172),(1310,100065357152390),(1311,1135028616763613340),(1312,16107618416),(1313,5111781311525474403186864887676953),(1314,7121276478999942758446),(1315,1121502421899878560),(1316,9335133493862879109292),(1317,36574175493945280184918033),(1318,972895731106365586),(1319,788210208870621214),(1320,12987016787981905813536),(1321,13577348635934797389872),(1322,139104932954293),(1323,53330676293662),(1324,136902151110825),(1325,972892981521203230),(1326,981843547941068830),(1327,1089999768119959582),(1328,3121495),(1329,120960977617053),(1330,120406925361180),(1331,16980475997),(1332,16308920494),(1333,9187528014429429596364),(1334,1892534),(1336,3122474592397949506021988158693501251346735134),(1337,13892370462),(1338,106115221545133),(1340,1121502422503882782),(1341,47832447041559),(1342,15704342583),(1343,69521204589668203077222534),(1344,13023964328121953124412),(1345,75264635363083714307678375),(1346,279805582297415733729370046486),(1347,7121168354119737008158),(1348,117657878806671),(1349,9298276032309361516649),(1350,8560262133286209257536),(1351,1116954837042126878),(1352,53328528785425),(1353,9002839832431151603742),(1354,9150675058121249792105),(1355,69520060747404500412448832),(1356,1116991675178483832),(1357,7121276479000144109688),(1358,911200038324734293855363924016),(1359,309519165923789311318398599185),(1360,12765628834200420999194),(1361,36574286124867378299011097),(1362,1103500670391722134),(1364,1237139),(1365,1008927823371657360),(1368,95667310641286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240c08385db0d7d 0xa9219fc28b00aa 0x1e421a3c8c103ae 0x235c296436d94fa) (w 0xdd623d84b30a7e 0xa320dcc1b912ed 0x4541c2c5b90c1a 0x12fc46986b30b46)) (q (w 0xf8e34b85c30a5a 0xfb638082970e0d 0x108411888570e51 0x7ec23185950616) (w 0x29e434682a510b6 0x258c39c852f07b2 0x1b8c3628a4b06d6 0x59c520811f112a))) (q (q (w 0xa3c0a187170282 0x14843c144538b9a 0x174c045806908b3 0x1b2c1b5852f0d1e) (w 0x50c38b8453052e 0xa2c0df83ed0282 0x22540da81bb09ee 0x59c52085cd023e)) (q (w 0x89c11241bb851e 0xa040548395051a 0x17c40788a630c22 0x108421587850f0e) (w 0xf741f283e1083e 0x173408f884908c6 0x6fe1b5878b0f02 0x1cfc173855d0bf9)))) (q (q (q (w 0x107c21d86950a82 0x107420c87950706 0x14ac18281ef1216 0x1e4427884dd121a) (w 0xa040d181af0426 0x173408f80f10506 0xdac3c6878b0e82 0x7bc1158384844f)) (q (w 0x8ae278890d0b42 0x8ac146c51b0f21 0x225411387870842 0x23141b5878b0e82) (w 0x19642e1865311a6 0x1ba40df86550d6a 0x50c38b81410d96 0x29040dd83ed0b9a))) (q (q (w 0xe16147829b02ce 0xf74215c0bb1101 0x194c43a83850f0a 0x1c7c36586e9037e) (w 0x59c520829b112a 0x50c38b81410376 0x6fe2e6828f07da 0x8ac1c2c51b0e65)) (q (w 0x196432a85c30d6a 0x47c14d889508c6 0xdac39687190376 0x5040df82970d8a) (w 0x17341f681430e2e 0x8ae14781671482 0x2c415d83b31281 0x11c089822f013a))))) (q (q (q (q (w 0xa040d38419008f 0x108439480f10506 0x6fc14b822b083e 0xfb40a081430e2e) (w 0x2762e68895051e 0x6fe39482970f0d 0x1ba4115c08908b1 0x1e043a0878b0d96)) (q (w 0xdcc39c43b3852e 0xc2c39382a504e6 0x1cdc10d839513b6 0xecc39786e30e3e) (w 0x174c2ec88cf0a82 0x137433e86790b8a 0x84c18283830152 0x106420b81a3034e))) (q (q (w 0x47c44a82830502 0xa3c0a281671482 0xf6453840a98b9a 0xadc2e985d9124a) (w 0x29e41e4805d0c8a 0x1c9439c83610592 0xa9429080bf06e6 0x147c4ed87270e62)) (q (w 0x166c10d83950a92 0x3e40b38a41112a 0x1b8c39780f301ea 0x1c7c14781450d8a) (w 0xdb4054827b0706 0x1c5c21281bf0b9a 0x3f42ce859f085a 0x10c421781010206)))) (q (q (q (w 0x6ec04e8289083e 0xece258859886e7 0xf8c296808f0e72 0x1a5c15285c303ca) (w 0x8942a08a170462 0x84c13d83730e6e 0x3cc0b38a410536 0x16742cf836d0152)) (q (w 0x10bc080810301fa 0x6ec144841f0862 0x1c643918425037e 0x1c5c0a286c50e5a) (w 0xa3c2e6809d085a 0xfa42f843738706 0x4540f789bf02b2 0x1aa42ec86b50b86))) (q (q (w 0x1ce425286ad0d46 0x290408f8251144e 0x10c414481bb02ce 0x167c2ce8101085e) (w 0x1cb438c87230e5e 0x1c5c0a286c50dc6 0xa3c2e6809d085a 0x10ee0ec82a487d3)) (q (w 0xdcc13f81a707d2 0x3cc51e828f112a 0x1c5c1b680a901ea 0x3f42ce859f085a) (w 0x10c421781010206 0x6fc0dd8289083e 0x25ea1b9c09d084a 0x1a0c0f2852f011e)))))) (q (q (q (q (q (w 0x13741f488c5054a 0x290444a81a3034e 0x1b142cf841f02ce 0x2742168717028a) (w 0xc82243c28f0b9a 0x11c41de833306de 0x276c0478231045e 0x8be397841f03ca)) (q (w 0xfa419b83390399 0x9fc11782a51282 0xdcc20a8305090e 0x5140b388950d8a) (w 0x3d40798a3d051e 0x1c5c2e6836d0152 0x3f42ce859f085a 0x10c421781010206))) (q (q (w 0x6fc0dd8289083e 0x289a117c09d084a 0xcdc19c8579039a 0x104c190854d0576) (w 0xb2443d811c8643 0xe0c1ca87850176 0x8940348321082a 0xacc50b878f0f06)) (q (w 0x47c152851f0a42 0x1e3407980f50b9a 0xeca190c27f052e 0x170c3cb852d0976) (w 0xe0c2a0869707c6 0x1e2c3a08781082a 0x1e3a1b9c7950f1a 0x25543c1847b0a3a)))) (q (q (q (w 0x174c2ec88f30112 0x1e0434d86970b8a 0x22614b878b0e82 0x11ec1d9c51f0f1d) (w 0xdcc18280890a7e 0x276c10d82310f2a 0x84c19081e50542 0x47c14d859b04fe)) (q (w 0x51436580f306da 0xa5c3c685cd0dd2 0x174c2ec822a8113 0x1e5c25286ad0b8a) (w 0x7641528251144e 0x1ba43c68089034e 0x1e043a0878b0d96 0x3cc51e822f052e))) (q (q (w 0x47c44a80a901ea 0xa240dd81671482 0x4042178431083e 0x167c2ce80fd0206) (w 0x10940df828f028a 0x10b438b85cd06da 0x22644a851b013a 0x2a63ca85570f2d)) (q (w 0x2a414b88e30e6d 0x3f628d88948153 0x1c92080c2cb0f05 0x22540808297150e) (w 0xa3c0b38a410b9a 0x40e29088948203 0xa92054c59b0151 0x3da115c27303f6))))) (q (q (q (q (w 0x8be0528283009e 0xb2e3c182970e49 0x248a190c1710f09 0x190431e85c30d6a) (w 0x29e40d3805c86e7 0x404152405d8542 0x2904258858b0a56 0x2932080c28f02ce)) (q (w 0x69c13f80a50a92 0x40430485690616 0x13c42d086bb0b86 0x166c1f8851b06da) (w 0x51404481671482 0xa3c44a822b0b9a 0x1b2a080c4990aaa 0x17345438361052e))) (q (q (w 0xef614781671482 0x1e1403480bb0239 0xf8e14b86cb0dd2 0xf1c18383a10be1) (w 0xb2425a83490792 0x52428d836d091a 0x19405f85e3047a 0x1c7c39381590ac6)) (q (w 0x1c8c38c86e30d8a 0x14bc246818f07c6 0x228c43a85c31366 0x1acc35d85c50c16) (w 0x47c44985a10d7e 0xa240dd81671482 0x5141de8089013a 0x7d415282510b9a)))) (q (q (q (w 0x84c147828301be 0x225418581a704fe 0x13c428d836c80cb 0xfdc53684d08293) (w 0x8ac0b385950b26 0x8ea11ec28f112a 0x8ee39387311176 0x1ad42d085550479)) (q (w 0xa940f2852f0d0a 0x59c52081490112 0x17340a283bd112a 0xe9c09843e9851e) (w 0xd341878307058a 0x1ad42de86310696 0x17a42f580690176 0x1b2c37487850bce))) (q (q (w 0xa5c1f187810e82 0x14bc47c834c858b 0x17642e1863107b2 0xf24322864106e6) (w 0x1cc42a682c90706 0x1c9c05f851f0566 0xb1437186c50e3e 0x29406f82250a72)) (q (w 0xa0c248855504fe 0x9c41858065034e 0x27408f83e904a2 0x59c52081490112) (w 0x146c1b6822b0afa 0x17340a283bd112a 0x1a244e44065851e 0xae417e81a70506))))))) (q (q (q (q (q (q (w 0x1254268830b056e 0x16542c8851f04e2 0xb2c03283f10202 0x225411581670b36) (w 0x69c4a94065851e 0x192080c8950616 0x1e3a032c8950a42 0x160a162c731052e)) (q (w 0xf7c2a543738966 0x1c9c12d80bf074f 0x2904371871f0e72 0x10aa1f4c28f02ce) (w 0x1ba444a87850642 0xe540df4413852e 0xdb4165854d12b2 0x104c28d85210566))) (q (q (w 0x14ac34188750c8e 0x59c52088950966 0x104e14b8797051e 0x6fc341830d080d) (w 0xfa425983950a56 0x153420983830e72 0x146c15982c506da 0xef40b38a410a3e)) (q (w 0x51444a85210596 0x1554054828f0b9a 0x29040a48089013a 0xa3c44a806502ce) (w 0x1e5c14b8738880f 0x26cc28f82c50966 0x148416583bd080e 0x22540a2814900ca)))) (q (q (q (w 0xa3c0b38a410b9a 0x3e40a340658112 0x101e03285cd013a 0x14bc0c789c103e5) (w 0xa320f9c35d105e 0x101c03d81f309e2 0x225414b87410f16 0xa240dd829b1126)) (q (w 0x294432c85c3013a 0x290404485cd023e 0x19438b828f02ce 0x7cc2788384851b) (w 0x6ec14d8893112a 0x19642e1809d0512 0x2242e6811f14a2 0x1c5c14781671482))) (q (q (w 0xa34396871900ca 0x27407c85cd09f2 0x1484165406580ca 0x19644a80650113) (w 0x59c52081491129 0x51438b409d851e 0xd2c4e88149877a 0xa3c0b38a410b9a)) (q (w 0x17341ae81488377 0x52614781671482 0x22ec23d82970f29 0x1abc3cb41f386da) (w 0x1ba44b183e707b2 0x114c38b82970d96 0x59c520811f0286 0x8040f2809d00ca))))) (q (q (q (q (w 0x173444a81f50542 0x22ec162428d851e 0x5c0db847c870b 0x6ec1a484dd0a5e) (w 0x39c45188c50b86 0x1d4c35986bb01d2 0x290444984251206 0x274032828f02ce)) (q (w 0x40c165830d0292 0x6fa00bc0fd06da 0x1c5c06f80f1141e 0x29042e681430506) (w 0xdb4032828f02ce 0x39e08182cb01fa 0x2ac056801311bd 0x3d40838105147a))) (q (q (w 0x47c052828301be 0x2b446f40e98b9a 0x6de08381050156 0xe07580030bbd) (w 0x51436280e90dc5 0x14ac528818f0e2e 0x176c2e1885b0a5e 0x240c35f86bb0d7a)) (q (w 0x59c52085cd023e 0xdb404e8065051e 0x40c165814901fa 0x5c0df872d0e32) (w 0x63e39180e707da 0x3f411d89930151 0x63c2168717083e 0x1a0c41180e707da)))) (q (q (q (w 0x14ac34286b50b46 0x290408182cb0292 0x274032828f02ce 0xef61ca854c8693) (w 0xef439382c90029 0x168c2aa83490a72 0x14ac34186850d6a 0x19414781671482)) (q (w 0xb2c0a4836d013a 0x5c0df87190206 0x39c1f6818f085e 0x3f424d84850e46) (w 0x2ac03f80d6802b 0x17642e1847f0a5e 0x22c4322864100c6 0x1c9c05f81e9078e))) (q (q (w 0x12dc39c861f1326 0x47c00a84b3096a 0x52404e81671482 0x1cb438c81030596) (w 0x10bc218841f0e3e 0x1c5c37181450d8a 0x39c1f6818f085a 0x562e6828f0e46)) (q (w 0x54031c51f0e61 0x1c5c44a847107b2 0x4c0c7841f085a 0xa0c07980f5147a) (w 0x39c1f68017037e 0x1742cb40138e46 0x5639782c105fa 0xe0c2d18a610791)))))) (q (q (q (q (q (w 0xccc49284150aaa 0xfa41648015056e 0x1c9c05f851f058a 0x27403288950b36) (w 0x1c7c39782cb01fa 0xa0c07a841f0dc6 0xdfc2378017037e 0x10b438b81450026)) (q (w 0x1c8c07383ed031e 0xa3c0b381030b9a 0x1761ca8980802b 0x1ce4259825b11b9) (w 0xa3c0b38a410152 0x1fe38f809d00ca 0x166c28f82c50c1e 0x1cbc1478167112a))) (q (q (w 0x11bc1bf801500ba 0x3cc07a8a3d0026 0x6fc08181670506 0x1c5c3718145002e) (w 0x39c1f6818f085a 0x4e2e6828f0e46 0x21bc1f1875b0791 0xd3431a862f0b8a)) (q (w 0x1e1405d86cb00d2 0xeca00ac2970dd2 0x22543c280150592 0x5c0df8149023e) (w 0xb2c14785cd028a 0x39c1f6841f0206 0x5600982970f02 0x35e07180e108fd)))) (q (q (q (w 0x127418781a509b5 0x14bc29581bb03da 0x17ac33b85c30c62 0x59c52088930bce) (w 0x1e5a071c149051e 0xfc418787950c52 0xf5423f839507b2 0x47405980b507ae)) (q (w 0x187c2f980d701c6 0x47c16182c7059a 0xdb404e81671482 0x1ba43c5874101fa) (w 0x17340a286cb00d2 0x10bc21881030596 0x6fc00a851f058a 0xa3c07383ed002e))) (q (q (w 0x225400982970f02 0x1e5c1f88608816b 0x155425884b3077a 0x1ad434185a30a56) (w 0x2d41a6862d1146 0x1940b38a410b36 0x1a43c68149013a 0xb2c2e681450d96)) (q (w 0x147c24282c50206 0xfb400b81bf002a 0xa5c3c0828f01ce 0x5607e88950026) (w 0x170c29781ef01d1 0x240c35f86bb0bb6 0x51436586e9002a 0xa3c0b38a410b9a))))) (q (q (q (q (w 0x3f41b6809d00ca 0x1d0408182cb0292 0xfb400b81bf0f16 0x4c14b878101ce) (w 0x10b45408a508027 0x39c1f680130e2e 0x3f41b681030596 0x59c52085cd023e)) (q (w 0x222009c065051e 0x1af442d801594a2 0x29042e6811f1206 0xdb4032828f02ce) (w 0x5e44a8013035e 0x231426e83050831 0x8b418540b58d66 0xf9c3cb89470b2a))) (q (q (w 0x2ec0c140d787b2 0x89c18287850836 0x231446985c309ba 0x194c32c81ed10ea) (w 0x155406b846512c6 0xa041b580b50b46 0x50407886cb0dd2 0x10b421083ed037e)) (q (w 0x173408f8017083e 0x19414781671482 0xdb40d381a3013a 0x1c7c44a8013035e) (w 0x15842bf8366802f 0x7941528a270f2e 0x1d043c0852f0a56 0xb2a05ac78d0f16)))) (q (q (q (w 0x1b2c1b080d78206 0x59c52085cd028a 0x38e00b8717051e 0x1e141e4849d0765) (w 0x41c03e811c81cf 0x39420e81be81d3 0x2ec073838301d2 0x1c7c08f88950f0a)) (q (w 0x514365814307da 0x39e2e6828f0dd2 0x14840df830d0595 0x147c16281f31216) (w 0xc141b6889501ce 0x136c26e852f0a56 0x176c43a88c50b86 0x1afc35986bb0b8a))) (q (q (w 0x1940b38a411206 0x6bc1b681a3013a 0x5c38b88950026 0x2482073c0e3051e) (w 0xe541c780a907e2 0x168c20b878d0b36 0x14ac25880650d66 0xc1426e88c50d06)) (q (w 0x10940df841f0832 0x1c5c0a183ed01ce 0xdb40d185cd002e 0x27444a8013035e) (w 0xa3c0b38a4101c6 0xf642c883208153 0x2a43c280bb078a 0x14ac2d184b10aaa)))))))) (q (q (q (q (q (q (q (w 0x231443786830d66 0xc141c184dd0cf2 0x10940df8419082e 0x59c52080e7083e) (w 0xdb40d1809d00ca 0x1c7c44a8013035e 0x1c5c374814307da 0x38c2e6828f002e)) (q (w 0xdc451383208153 0x147c0ec82c5054a 0x3cc51e85210596 0x22540d381ad023e) (w 0x37c0a286cb0f1a 0x2ec1df80130152 0xa3c00b87170dd2 0x14ba073c71f0b9a))) (q (q (w 0x17142ed85c301d2 0x3a648186bf0d76 0x2ec07381bf13e6 0x2740328a41023e) (w 0x6bc0d3850b06da 0x1c7c2cd8167112a 0x514365814307da 0xa3c00b87170dd2)) (q (w 0x2a406f80e30b9a 0x2d42d140e78026 0x231441386830d66 0x28f40f984db0cf2) (w 0x10bc0df80f30eb2 0x59c5208431084a 0x6b40d1809d00ca 0x50c1f6836d034e)))) (q (q (q (w 0x173437481450d96 0x1214162827b01c6 0x1c5c07387850a3e 0x6bc054828f002e) (w 0x14ba05ac8950026 0x176c2e181b703de 0x3a435f86bb016e 0x2a406f80b51206)) (q (w 0xfb436586e901c6 0x5c38b8143028a 0x1c7c3c087410f16 0x59c52085cd023e) (w 0xdb404e8065051e 0x5e44a8013035e 0xfb437180bd036d 0xa3c23187170286))) (q (q (w 0x1c6439185cd023e 0xe12054c2970e5a 0x2fc393851f0eb2 0x6fc20c86e304f6) (w 0x225400981af084a 0x107c23c8017052e 0x2de0788418816b 0x50c38b8421037e)) (q (w 0x2a420f80b507da 0x1374297830503de 0x23142e1885b09b6 0x1acc35d86bd0bb6) (w 0x59c52085cd0d7e 0x68c04e8065051e 0x225400981af06da 0x11c14040a9802e))))) (q (q (q (q (w 0x10840df80f10832 0x173414781430e2e 0x107c44a8013034e 0x2d653c823c808f) (w 0xb1424283bd00fe 0x1b8c05f87270a3e 0x10b42128717037e 0x168c2aa804707da)) (q (w 0xa3c0b38a411206 0xdb40d3809d00ca 0xa5c44a8013035e 0x2a1c0444047802e) (w 0x1ec02380a9017f 0xa3c0b38a410b9a 0x1ee00b8297112a 0x32c35f85db0209))) (q (q (w 0x1b8c216898b1206 0x5140a0871707da 0x173408f807b0d8a 0x19414781671482) (w 0x4c0d7836d013a 0x1ee00b8297112a 0x424231832d0075 0x1afc35e85db10b6)) (q (w 0x240c1f283e10196 0x1b8c216898b017a 0x5140a0871707da 0x59c52085cd023e) (w 0xdb404e8065051e 0x1c8c44a8013035e 0x5c14b872d0e32 0x35a01dc07b012e)))) (q (q (q (w 0x2f400180a9861a 0xa5c04b87190e46 0x231426e803f002e 0x68c01d80470d66) (w 0x4c0d7836d013a 0xa5c371807b112a 0x7b4357403b802e 0x96439c856307e2)) (q (w 0x1c9c128825304b6 0x59c52083c50262 0x1c64391809d00ca 0x190c2e7803b0e5a) (w 0x51c00b82970d8a 0x11e14785cd01f2 0x94c12c80d10c6d 0x237c0f681c080f7))) (q (q (w 0x20429740978ac6 0x173c06a81090106 0x7bc04b40818baa 0x3ec05680cf010e) (w 0x1014023807b0102 0xec39685cd023e 0x170c35f85d50ba2 0xc242d986c50d76)) (q (w 0x231426e830d00de 0x290403289030d66 0x2740d1828f02ce 0x225400981af06da) (w 0x1c6439184810b96 0x11e00b82971126 0x7bc30f84c10a59 0x11c08281b7015e)))))) (q (q (q (q (q (w 0x1cb42e6811f0612 0x137435d85c30baa 0x19448186b3118a 0x68c14781671482) (w 0x4c0d7836d013a 0x1c6423f86c5112a 0x11e00b82970e46 0x7bc15781491219)) (q (w 0xc08381b700ae 0x47c23f8627008e 0x1cb438c87230b9a 0x137435d85c30baa) (w 0x19448186b3118a 0x68c14781671482 0x4c0d7836d013a 0x5c14b86c5112a))) (q (q (w 0xc4424e834c8007 0x524297852b00fa 0x189c16082af05ce 0x16fc21984350cde) (w 0x96c12c84190b6e 0x37c02a805704a6 0x4140848081037e 0x47c00180ab11c2)) (q (w 0xec39687190e5e 0x1aec2e186330baa 0x231426e830509b6 0x290403289030d66) (w 0x2740d1828f02ce 0x225400981af06da 0x51c00b82970d8a 0x41a001c5cd01f2)))) (q (q (q (w 0x4c201fc03f00a6 0xba4177801b0472 0x1f40ac852b0be2 0x170c35a81ef010a) (w 0x6e02b802f0d76 0x6c023c0bf1219 0x41419f80af015a 0x1cb438c8723020e)) (q (w 0x1aec2e185cf0076 0x231426e803f0006 0x59c52089030d66 0xdb404e81a3051e) (w 0x175444a8013035e 0x1b142e6811f00ca 0x3aa00dc017052e 0x9642dc85dd0152))) (q (q (w 0x3ec02a808104a6 0xdb414781671482 0xfc14b872d0e32 0x42e6811f0baa) (w 0x14ac25a8a7280a7 0xc2416585f106d2 0x5642ee80eb061a 0x29040f781ed0b72)) (q (w 0x1c64391828f02ce 0x2bc05680470e5a 0x400d80530212 0x47c362803f0006) (w 0xec00b82970b9a 0x137435d85c30baa 0x19448186b3118a 0x68c14781671482))))) (q (q (q (q (w 0x4c0d7836d013a 0x5438b4001912a 0x173408f8895028a 0xe14781671482) (w 0x50c38b836b08c5 0xc362800107da 0x59c52085cd023e 0x600b8297051e)) (q (w 0xf9c39c8a790549 0xa34362871708ae 0x173408f81410286 0x69c14781671482) (w 0x5c14b88950026 0xa940f286ae8007 0x1940b38a4114f2 0x225400981a7013a))) (q (q (w 0x561478017052e 0x282c03f85550779 0x1c9c28f82c5090a 0x5439c83df04b6) (w 0x1940b38a4107b2 0x225400981af06da 0x6e1478017052e 0x5640f6885300c5)) (q (w 0x36c05680330be2 0x47c12d894f01b2 0xa3c0b38a410b9a 0x225400981af06da) (w 0xa5c39687190e46 0xa92019c03b002e 0x23140a486831202 0xc1418a84dd0596)))) (q (q (q (w 0x54237891b0686 0x6c019873914f2 0x6fc0a286c500b6 0x10c4212842f0e2e) (w 0x173c000841f085a 0x68c04e8a410b9a 0x69c285836d035a 0x59c44a8013035e)) (q (w 0xa5c397859b051e 0x600183ed002e 0x22540d380b5051d 0x560098017052e) (w 0x161c28f84b30589 0x6c00a873904b6 0x10942aa8717037e 0x1af448185a3085a))) (q (q (w 0xc1f680010d56 0x19414781671482 0x4c0d7836d013a 0x600b8297112a) (w 0x6c00a80330e71 0xfb43628425037e 0xa5c2e68143028a 0xc9c32f85d9002e)) (q (w 0x68c32988c509ba 0x2742d183a90aaa 0x432a86b51206 0x225400981af06da) (w 0xa3c0b38a4100ca 0x6fc05b83ec8007 0xc38b8421085a 0x13744818305083e))))))) (q (q (q (q (q (q (w 0x194c32a88c50d6a 0xa3c0b38a410002 0xdb40d1809d00ca 0x1b8c44a8013035e) (w 0x1a9a000c017052e 0x82c10289f700f2 0xa9a001c72f0402 0x4e09c8721023e)) (q (w 0x243200ac31d1079 0x85c13e40178b82 0x1ca426a895e8037 0x13bc14180df01e2) (w 0x170c486852f0e66 0x118c32986590c8e 0x1c740f5836b027a 0xce45981670e6a))) (q (q (w 0xee102820b00f1 0x1b140a0803f8546 0x87c459872f0066 0xec15240478002) (w 0xa9a029c0010e5e 0x1cac0238053028e 0x732023c8b30dc6 0xec02c86b5111e)) (q (w 0xf9c2c286c50d46 0x1ce447180790066 0x944136826b1486 0x166c10f8737008e) (w 0x1b8c395872f0002 0x9f2019c27f1166 0x27c142404781da 0x81a02bc24b00a7)))) (q (q (q (w 0x9b439c8a4307ce 0x42cd824b04a2 0x29c04f8701026a 0x1b8c395828101da) (w 0x1664598001043a 0x16e1f3881f0e7d 0x1cfc23c85330e6d 0x195446286b509b6)) (q (w 0x1ce4000859b0ca6 0x70c154406589e2 0x4133826b13ee 0x22cc08f82a7023e) (w 0x1ee0c982a480df 0x924353889713ee 0x172203ec8b30002 0x1b140cd8a1d07b2))) (q (q (w 0x70c001873900f2 0x87c39b82a500b6 0x1ccc278872f0002 0x1c7403e81670e6a) (w 0x1b8c019806f1166 0x9c12540038e56 0x92a02dc21f115e 0x1f6013817700f2)) (q (w 0x1cc44ab85190e49 0xf74362851706d6 0x31415287270416 0x92412680790166) (w 0x6c40d585f500fa 0x1bc39780010006 0x1cd4371803300b2 0xe39588b302ce))))) (q (q (q (q (w 0x6ac23080650e65 0x9ac39c89f707ce 0x1bc001826704da 0x59c39a80330346) (w 0x1b8c39580011166 0x17d441e87288007 0x3141e58305061a 0x208c462823b09b2)) (q (w 0x9a4124403389ae 0x16639789f700f2 0x1ca434782871121 0x1961b089fb121a) (w 0x322037c9fb0e51 0x12a40ff407f87e2 0x149a040c59302ce 0xf14394853b11da))) (q (q (w 0xfc41fa872713b2 0x1a0c3958875118a 0x1cbc278852d12c6 0x20e1ec80b30e6e) (w 0x47c04185170e65 0x20c2d6873a8107 0x15542ca82ff09a2 0x1c02041c4b10e6a)) (q (w 0x7940fa8111011e 0x21e28f88b2810b 0x1ad42d085a3010a 0x14b44b186850e56) (w 0x134428b873309e2 0xbfc1ec84b10a4a 0x21608f819b03ca 0x23e0b381f91165)))) (q (q (q (w 0xec15380850d89 0x1cd4268851f1166 0x7242d6873b011e 0x85c397819b00b2) (w 0x1b12042c59505fe 0x2140e4803b0106 0x92412682a703ca 0x22cc13682a5115e)) (q (w 0x8ea041c1610e5e 0x146c41185951396 0x1b14477827f0d06 0x69c0f281f7108e) (w 0x21628f85210e4a 0xd341b08a4f0d89 0x8ec164866d0c66 0x87412089790e4e))) (q (q (w 0x25e03087310962 0x8404f80490be9 0x25c04ec24f050a 0x146c159859512ca) (w 0xbfc17c808503c6 0x148428f872509a2 0x1cd42588083034e 0xa1c52e408382c2)) (q (w 0x15542d6873b12aa 0x2314469829f0a7e 0x21634786830c2a 0x118c39484370e55) (w 0x1c9c318885b0c46 0x14fc1e886970d32 0x107c29485550b1a 0x243439d85b10b5a)))))) (q (q (q (q (q (w 0x904371813b010a 0x5840b2825104f2 0x11ec109828f0e42 0x171a042c3610e6e) (w 0x117c39583f7088e 0x14fc1ec869910b6 0x1ce420f85550b2e 0x12c425985b10b5a)) (q (w 0x1cbc48685310e76 0x25e399847b0e6a 0x16b447180830b25 0x1a0c469853f0aaa) (w 0x11ec1b08085012e 0x1ccc39887250426 0x147c290827f0506 0x1cd40e481e50a36))) (q (q (w 0x7dc3628165011e 0x7d414788470e6e 0x22cc0ed80a9834e 0xb2418987268157) (w 0x184024834d0bea 0x2a3c25040ad868a 0x78c167816d03fe 0x150c2aa8383015a)) (q (w 0x29445d82130a7e 0x149428d827f0506 0x2ac42387370936 0xd84451882311a6) (w 0x2ae45981a7051e 0x17d413780850011 0x2941098049012e 0x77c0f0809d0506)))) (q (q (q (w 0x14bc27785250e5e 0x268c39b84b11266 0x146c399890d0e76 0x1ce445982b3051e) (w 0x1c840f885310966 0xe840c6408586c2 0x1acc2c085830a7a 0x231441388cf0d06)) (q (w 0x22ec25984db0cf2 0x13c439687190e46 0x16204bc7370e66 0x594524405984de) (w 0xaa40f28256813b 0x1084380872b0286 0x1ad42e1873f084a 0x59c39a86a30d52))) (q (q (w 0x154c2568522815b 0x27c38184b9049e 0x2a8c395843701ee 0x47c10f893f021a) (w 0xaa42d889ff0aaa 0x70c0d481c510aa 0x59c3718251034e 0x2be136873904ce)) (q (w 0x2d624485290b5d 0xf441eb82f71225 0x2f623583fa816f 0x7ac2e184b111dd) (w 0x1c7432683030e4a 0xb0c01a886506ae 0x1402482ed0812 0x1ca407b838b084e))))) (q (q (q (q (w 0x5144a1846d0d8a 0x1cdc05281670e6a 0x1c9c1ef810d01be 0x2dc05e87390dc6) (w 0x9042838283016a 0xaa42d7872f04fe 0x27dc42389ff0392 0x12ba01ac26d04ce)) (q (w 0x12cc39882c105b2 0x10e42c385f50962 0x195c394882701ea 0xd4395846113c2) (w 0xc8c05b872707be 0x1b8c128872f0b5e 0x29439c81670e6a 0x8fc06f82b10e6e))) (q (q (w 0xaa408f85070482 0x9fc05a89ff0392 0x27dc05788470506 0xdd201ac26d04ce) (w 0x1484398871d03d6 0x11c4362837f0a3a 0x18ec551872b028a 0xd42aa84e70b52)) (q (w 0x13bc0e482a9023e 0x9fc39b89ff0426 0x94439980af108e 0x1ce40b387350dc6) (w 0xd613389f704da 0x2be0d588471095 0x1ca4398851d12a1 0x150429f838b1176)))) (q (q (q (w 0xf7c2c286a111a6 0x90405a83d10e4e 0x9fc39b863b0426 0x7142aa88470506) (w 0x107c2d885af0a0e 0x1b8c12880af006a 0x99c4fb826d0e72 0x1cac1f38834806b)) (q (w 0xaa44ca811f150e 0x1b8c12881c90a12 0x1372057c1670e6a 0x105408a830503a2) (w 0x150407883830e02 0x234c35a85c30e52 0x1a8c35480ad118a 0x1cb438c87230d42))) (q (q (w 0x2b60b3873509e2 0x17d415080430399 0x1ce405782df08e6 0x9b4423873711c6) (w 0xf9c393872b07b2 0x1c94056858507be 0x1cc428f851d0e3a 0x1b8c1288733140a)) (q (w 0x6d439c81670e6a 0x84c05282830e76 0x211c39b88e304fe 0x74c477404384da) (w 0xb0c4a688b50d8a 0x12cc39783d7122e 0x11d2056c1670e6a 0x1c9c0ea8359150e))))))))) (q (q (q (q (q (q (q (w 0x59c39a84b3015a 0x299437840ad9046 0xf64056872b085a 0x107c39d81670e6a) (w 0xd74238872a815f 0xf4439381d506b2 0x216c2a08383015e 0x1aa435588d30b86)) (q (w 0x1c9425985830d42 0x145c28c871d0e62 0x94420f80430a36 0xa0c39c81670e6a) (w 0x238c13f82410426 0x2be13688470e6e 0x11c4393835903a9 0x15041c180ad07a2))) (q (q (w 0x1a8435488d30b86 0x1cc439284b30b06 0x145c28c871d0006 0x1cd412880430a36) (w 0x84c39d873902ce 0x1cdc471827f0482 0x10e057826d108e 0x13bc39989a70e51)) (q (w 0x168439f838b08f2 0x234c35a85410a7e 0xf7c2c286a10d46 0x1cca056c6e304a2) (w 0x234c2da853f1352 0x161420086a108d6 0xed417b8341066a 0xf5c48a80b707b2)))) (q (q (q (w 0x14a4056872707a2 0x90447180af0086 0xa0c13f87370426 0x1cd4128872f108e) (w 0x1cec136873902ce 0x1c941b0890c8087 0x1cc435d851d0b86 0x14cc39b88bb0e7e)) (q (w 0x1ccc39d873908f2 0xda41b28936815b 0x1acc0f3890d0b42 0x2b426d88c50d06) (w 0xc0a286c503d6 0x1ce439687190e46 0x1ccc278871d04da 0x2b60b387350e76))) (q (q (w 0x12cc25081d30a59 0x1c04216872a815f 0x1c9205ec1411342 0x1cc454380bf8a3a) (w 0x19a434180af121a 0x13c426d8679118a 0x1292057c1670e6a 0x1b043438289104e)) (q (w 0x14743928a87121a 0x1cdc45d88e30e62 0x10c405784790a66 0x1cac0a18701085e) (w 0x2f436281eb1496 0xaa439984f1015a 0x69c0e181ab0e3a 0xd439d80430346))))) (q (q (q (q (w 0x1cd439c89f7036a 0x1c8c0b3826d04ce 0x1b8c128872d0e32 0x1cdc4718096806b) (w 0x1e402c8a0d0e72 0x1cbc0d181a703ba 0x1cd4159851b0b36 0x22cc28f87310a2a)) (q (w 0x7c40324043806a 0x17d403986c50276 0x2a40f182ed00c2 0x9fc14180a5047e) (w 0x1cd439086e304a2 0x1c9428d87330a2a 0x285c4fb88b30a42 0x2762021c0350086))) (q (q (w 0x774127405987be 0x1a0a032c8b304fe 0x1cc36280850156 0x1cd416782ed0bea) (w 0xa0c39885150152 0x14840d3851f0e4a 0x1cbc10e823f00f2 0x2152042c0351166)) (q (w 0x6b40d789f70466 0x1cec042827f034e 0xd601a88b30086 0x17d434f83a70e4d) (w 0xa04127809f0166 0x1ce40ca86e304a2 0x1cc428a873504de 0x22cc29087250a3e)))) (q (q (q (w 0x2802021c03504d6 0x1cdc45d88550aaa 0x10c109821f1406 0x12cc28d8251035a) (w 0x9bc39c851f0e62 0x9ac45985150e6a 0xd044784043806a 0x22ec109850d1402)) (q (w 0x211c13f89ff0e6e 0x58c1288043140a 0x1cc4259851b02c2 0x1cd413787390a3e) (w 0xd413588b30a2a 0x22541f48088806b 0x29e40318043806a 0xd41478895034e))) (q (q (w 0x196c207839a80c7 0x159415985af0a9a 0x10c162408584ee 0x89404282730a3e) (w 0x285c141827f014a 0x1cec147889500c6 0x3da021c0350002 0xe5438b85af0896)) (q (w 0x52430b895d0a92 0x12416282cb147a 0x78c112851f0a42 0x285c141827f014a) (w 0x225428a8a4104a2 0xa3c2e682a1023e 0x1c5c2358a4c80c7 0x21608f841f1546)))))) (q (q (q (q (q (w 0x209c2c283d91301 0x6fc18684dd0cf2 0xcdc48585ef0596 0x16c4277850d067a) (w 0x94446d8a3d010a 0x155439980430dc6 0x1734000873b146e 0x21601a88950a2a)) (q (w 0x28dc4ff89d709cd 0x122411180848113 0x6b40d1873904f6 0x1cec46581af146e) (w 0xd444a85150002 0xf9c1b58834810b 0x50c3628717015b 0x290437182510282))) (q (q (w 0x47c14788950a2a 0x1d62057c0350b9a 0x2f644a80f70566 0x1c04f80a71389) (w 0x6b40428281017a 0x6bc51b8555015e 0x232c371804300c6 0x225428a80010e76)) (q (w 0x222042c0350e72 0x6bc51b80850466 0x1b8c39c88cb00c6 0x439d88950a2a) (w 0x3da031c043006a 0x16bc1de8049021a 0x159415980a503c6 0x29e408081a70506)))) (q (q (q (w 0x2254031827304e2 0x1cec14785cd0542 0x18e02180350002 0x614086800501ed) (w 0x147c05285af077a 0x69c14185650566 0x22541388a790202 0x439d828f0b9a)) (q (w 0x18c0ca8043006a 0x232c51d82768087 0x1cec03181950086 0xd444a80010a2a) (w 0x2254147843b006b 0x18e208822e8087 0x256c042c51b146d 0x29d418585150086))) (q (q (w 0x439d82a503f6 0x10e44a828f006a 0x2be2b783b50b29 0x118416183c114b5) (w 0x193c42d849f0812 0x14fc34b8699107e 0x4da05ec7371176 0x814362836b127a)) (q (w 0x1e439a862503ca 0x147c4c184c51166 0xd42cb84b10e5e 0x2f439840cb8086) (w 0x211c2cb84b10196 0xd400982130086 0x147452f853e817b 0xc34329872511a6))))) (q (q (q (q (w 0x2f41ec899908c2 0x16b42aa86910e66 0x18c39483410026 0x113442182c10e02) (w 0x9fc10987370e5e 0x211c294841f01be 0xd402180af0506 0x194c45d88ea817b)) (q (w 0x4c03184610d22 0x1cdc141803501f2 0x9fc1098043108e 0x4fc4b040cb883e) (w 0x1ca4153838b0e42 0x32c3808441021a 0x1c9c37185550b52 0xf6417f83f30b26))) (q (q (w 0x10c4238737006a 0x2f420f828301be 0x22cc0bd80a8819f 0x43c2fa82a7039a) (w 0x10c01a80ef021a 0x32c1e789d28153 0x16a403c80a90e02 0x165426782f90aaa)) (q (w 0x1cbc39880cf0b2e 0x9fc4238529014a 0x2f401a80430506 0x2f601d81468153) (w 0x22cc1538625021a 0x1cbc22e80a90a3e 0xa0c13f8043006a 0x22ec1868a108153)))) (q (q (q (w 0xd5c34887250e66 0xbe42aa85a90e62 0x165c2ca82fd098e 0x8bc07b83f70092) (w 0x10dc432844b0e52 0x1cbc20f80a90e56 0x10c4238737006a 0xa0c06f827f0426)) (q (w 0xbf423840a9814a 0x32c4ca82c08197 0x165c2d7856f0b62 0x14844178724819f) (w 0xa9434b88b30b86 0x1cd445d819b0a7e 0x141c28084fd00f2 0x1cdc02180350e5e))) (q (q (w 0x34625884ef0426 0x1a5c39285c3105d 0x22ec459853f0a42 0x1e40e484ff0c4a) (w 0xb0426584cf0e6a 0x12c4067872b01a2 0x1cdc01a872f0b2e 0x9fc1098043108e)) (q (w 0x13bc2d7856f0aaa 0x33e39880a90b62 0x1892068c9411165 0x1ca406882a7017a) (w 0xfcc39388f50712 0x29413f872f056e 0x37c02188470e6e 0xf6405485af0506))))))) (q (q (q (q (q (q (w 0x1c0401a801308ba 0x108c21488fc817b 0x1194230804106ba 0x216c4b384d909b6) (w 0x1a5c34c85c311e6 0x1cd439988bb0a7e 0xb04192850109fa 0x1c8c3978013017a)) (q (w 0x84c39b80350e5a 0x16bc2b7855504fe 0x1cc405485b109de 0xf643808043108e) (w 0xb941ab4013819e 0x19c400280490e4a 0x12ec399872901ee 0xcdc27e833d0e4e))) (q (q (w 0x1cac48d83f107ee 0x1cbc06783d90026 0x10c42387370506 0x2a42d884ef014a) (w 0xb241e440138e62 0xd5c321838b0e4a 0x31401486990e4e 0x93429f80b30042)) (q (w 0x13f419e807d1176 0xd439783370a0e 0x93203ec7370086 0x165a011c0230042) (w 0xd5a05ec2fd05f6 0x2ac36240cf85a6 0x72c3418625012a 0x1e4395882f0392)))) (q (q (q (w 0x133c18080cb0e6a 0x13bc2cb84b10996 0x1f416080bd0046 0x1ca414180ef0bea) (w 0x1554398801306c6 0x211c13f82130b62 0x16bc2b780a50e5e 0x2ae01a80430152)) (q (w 0xe2c43b89d50a81 0x2ac1ec88c90e4e 0x17d403e87370e5e 0x1ca4052828301de) (w 0x1554398801306c6 0x84c05485b10b5e 0x2ae021884704fe 0xc141c58a2f0819))) (q (q (w 0x1c9416880cf0e4e 0xb0401180bd0156 0x3bc39485f500fa 0x1cbc398801306c6) (w 0x10c4238737006a 0xa0c06f827f0426 0x15bc2aa85b1014a 0x1b12009c0a90b5e)) (q (w 0x1cd408f803b143a 0x1c740b382a70c4a 0x246c395851f1166 0xb04263859707b2) (w 0x1f602180350e5e 0x12bc01483cd05c1 0x13244c18179049a 0x141c27e80790562))))) (q (q (q (q (w 0x4c28e807d056e 0x16bc2d8856f09de 0x1cbc423827f0152 0x1c02009c043006a) (w 0x1cac001842d10be 0x87c10b85768007 0x4c423829480fb 0xd42c9895b0086)) (q (w 0x7fc0b388b28153 0x27da055c17b02fe 0x22cc0b3808313ea 0x16240558249042e) (w 0x26d2065c043006a 0x32c28f81e3011e 0x8c0558249042e 0xbfc2c48043006a))) (q (q (w 0xcc341408f8152 0x1b1427883610a56 0x146c03887331176 0x1cc4268819b03c6) (w 0xd445782ff0962 0x27da019c7350086 0x145404180330992 0x4c39d85210e4a)) (q (w 0x23c2fa80a90b12 0xd41248217049a 0x1fc00140338086 0x10c01a824d0066) (w 0x23c2fa80130e76 0xd404088b28007 0xce05480030b12 0x2a0a00dc0ef0035)))) (q (q (q (w 0xcc2c480350a2a 0xe00180430152 0x256c15c88470aed 0x147c2cb859509a2) (w 0x14540098043006a 0x20fc11d40338006 0xec429f88450d2e 0x12c42aa85771176)) (q (w 0x165c2ca87310e4a 0x84c28f85210a36 0x5cc45782490e6e 0x10c01a803302c6) (w 0x1892019c0030026 0xcc45985c90336 0x1cca040c0030086 0x1c94033895100de))) (q (q (w 0xec426881910a2e 0x1b1415c82bb0776 0x225c10281e500fa 0x20446089f7054a) (w 0x59c24185c90e6a 0xc01988b30e3a 0x4c39d8043006a 0xc10e80568007)) (q (w 0x15a001c043006a 0x4e021821d006a 0xdd2019c0230be9 0x1454459405789e2) (w 0x2304021406f82ce 0x20e03787348103 0x23e00187390966 0x13c439f83a50319)))))) (q (q (q (q (w 0x2240e489fe8153 0x2a439d82a50157 0x170c35086b3106e 0x14fc500869711a6) (w 0x1c6439187331176 0xc39c80350e5a 0x20402188470e6e 0x1bc39a827f0426)) (q (w 0x2a1c1a640a9811e 0xf3c39280670586 0xa9c32587270a32 0x1cbc01d89db0e3a) (w 0xc39c8043006a 0xa941ec87350026 0x209c2a088370706 0x1a0c34388a311a6))) (q (q (w 0x1cdc0018739006a 0x84c0408043108e 0x2a4037873504fe 0xd415240818e42) (w 0x14641b087248197 0x79401d85310d8a 0x1c8405480810196 0x1cd413f80430e5e)) (q (w 0x22ca040c08f00de 0x16dc0b740a98a36 0x12844d584f30032 0x974130883f06ea) (w 0x14fc5008697053a 0xa4405487331176 0x9fc10980810536 0x1c64047806f0e6a)))) (w 0xc39c82350e5a 0x6602188470e6e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491069),(1,16711499806),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,11409711134),(10,129207314825355),(11,14056981996249687916592),(12,93466273832990),(13,824258249020907659),(17,101167351849095),(24,9298172429181061095470),(25,6789226058130870321182),(26,1515550),(27,5050852365374812762992500056113287),(29,8412584592956965920913),(30,9298240000218438680622),(31,68915892990009263609086097),(33,1490974),(35,97867944665235),(41,97867944616083),(43,2535600817009057893946719939739696),(44,103367622207080622914215958),(45,133603012305031),(46,1094495120471548039),(47,1080992019110232231),(49,995407129488883867),(50,105565398646934),(51,113259361722383),(53,279805581965369832402776670225),(54,12322888959833724805134),(55,241),(60,1026921332368310440),(61,106115221495975),(62,1135041810500346035),(63,9187491977930661314694),(65,917534),(66,1139544862250885292),(67,1892544),(68,76473708765688922161709228),(73,68915413320611904489603206),(75,4908922517805486298066573116915742),(76,106114684526737),(78,1139542662825058485),(82,1392787),(84,1925312),(85,76473708765688922161709233),(86,299616552525231891382341410833),(87,1139547609755197624),(90,9335169527059689398427),(91,8412710711340798935190),(94,136903225057464),(95,15502786590),(101,12953452574),(102,8412526040113757872262),(107,1491022),(110,1135043461781430389),(126,1925302),(127,1121502422369714342),(128,133053122248872),(145,1094498417932353582),(164,12214476879),(166,480499473734255572127530993747382554083357),(167,116009685147786),(168,91819019944070),(169,94018043199622),(170,98416089710726),(171,124804368777350),(173,92918531571846),(174,95117554827398),(175,99515601338502),(179,1974465),(181,11745312907),(184,1116992769119412278),(186,788223404620783751),(192,574474002033400409435051335854),(203,1026919683100868776),(207,76171477310752275358351477),(217,1053937981860438154),(220,247606445894493750965576155146),(222,9150404751430072582169),(223,14631223386),(227,20771479611367569615920222419256786961),(255,9187577558973266985127),(266,1117015867454554317),(274,1089971177462849682),(277,136902151102633),(283,8855234388183685062800),(298,136343804387383),(303,7121267466852751376430),(305,94018647244934),(306,8966153548904489427118),(314,864792845495984296),(327,1573046),(330,1135041812513890484),(341,97866333896838),(342,564568667813847565138505597096),(344,16242262243),(345,1859759),(346,125356406571176),(351,139102919499930),(354,15436529766),(357,13825917006),(359,6826119562773111586958),(360,9187568539678377894089),(365,1026944424931295389),(376,124806650757288),(377,9298249016208954138736),(378,9150566931049000927325),(389,100067639132328),(395,309519165923712745178407501838),(396,18777515883618492049109484290443452430),(401,1053963822531436699),(405,9150593984535890436142),(408,129204293845038),(419,7121271975400785174695),(425,1035943925054292115),(426,136902151168160),(429,279798327856874156190974746638),(433,14698234013),(438,15704965226),(439,1026944424327389391),(440,2089306092920087586909012038434833),(441,13872496542763753201720),(442,2454458798891753094050231674617904),(443,963870379439546391),(444,309521584107469916310260129817),(445,5111783787408652626005323712725159),(446,5030639288272559713689123910205587),(451,76171514204269013099806900),(452,284755528844466903997535723546),(454,133605831155925),(456,1139544311555875029),(457,3039579),(460,73450582456298422295117878),(469,119861331779735),(473,100067303014454),(478,1099011914909573335),(481,15772016794),(493,136354474958935),(502,12215091228),(511,136905506963637),(543,972895730502123655),(545,132504104575136),(550,1139536064882999453),(554,1135030266232520860),(555,12987016787981636993041),(556,100067302817846),(563,2454451367624149555046293497446417),(578,15705358563),(581,116560246251666),(605,75264561522086766345658570),(609,1094493471136735379),(616,1080992019110232232),(627,1117027414004367540),(642,5111781311830583937523975525310631),(644,1135039063399416012),(646,1080994218401956012),(665,9298276039463032791223),(675,134705611301043),(677,299615645461891783585207615510),(693,1139544311555596466),(698,623996742166819328860989325481),(701,9298276039463032750258),(722,284757342233196325944452268046),(723,16308936874),(735,15089887040847405711394),(737,3481969),(738,3547423),(740,1121523865061171383),(742,1491104),(745,3547409),(747,136354475982937),(762,80273610948638),(763,1035908187906162790),(764,1139547611231617208),(767,1080944184179867760),(768,16912859260),(769,702641815480746012),(770,1116972981198831736),(771,9335133471322622255264),(777,1053922586415644778),(779,118211594018951),(780,2028448957264014187361744988487686),(781,828762948696940713),(783,15052993570294320398402),(784,8265136760399987286172),(786,136902151168176),(792,3481935),(796,8412701704141543784598),(797,1117027414004408500),(799,284755528881373903497283764246),(801,3514711),(803,3383643),(804,3416411),(808,1562792506373488654),(813,133605831188693),(814,27808651518889292021841934),(816,299616552599090951114170499154),(817,73148055835491134084399250),(818,75264118786712700272099528),(820,3449191),(821,136354476007629),(824,284758853980834210783664201807),(825,1040450275608510665),(826,279807093823638639888784769041),(827,3416427),(829,96217603432582),(831,240188175867049786649616834577),(832,1139547611231772898),(837,106115154485424),(840,1090000867967975594),(841,3039591),(846,1026942225639629000),(847,968374537145409671),(850,101167352135815),(851,1053942930266800302),(858,3416445),(859,119858714083474),(864,37783212016548399215509552),(882,80273610948632),(892,1117024664016519257),(903,1135030266030686301),(907,15033876576),(909,2170475350252355925755882562535503),(927,114852565094406983399596124),(929,819735405792378934),(931,864771402066083904),(932,927821796849270862),(934,1008886590141939808),(935,125903880405126),(936,8929206035155875692742),(940,1094498968963571890),(943,1135006073687965820),(945,1094498968963571893),(1001,9298249001915302977622),(1003,15237492543926395592746),(1040,1026940026280878283),(1041,3383655),(1042,9150621011627119288416),(1043,3449209),(1044,3088753),(1045,1697919188905623600),(1046,12886393006),(1048,36574286124867380446691360),(1050,36574286124865180886564896),(1051,13872496542763753201752),(1052,120410617782426),(1053,29319845722928921511723030),(1056,106115221545127),(1057,1139536064883155144),(1058,8597218685024632193230),(1059,16308953258),(1060,12987016787981636935697),(1061,1139547061408850093),(1062,133602676392070),(1063,623996742240588306150480822446),(1064,36574175493949131160223792),(1065,309521583996834513706558095408),(1066,1139544861848199306),(1067,14698299549),(1070,2892123),(1071,11409793163),(1073,2028448957264014187371642338213922),(1074,1139536065151606984),(1075,15771869323),(1076,1094495120471548102),(1077,105558351282222),(1078,69519986937908557633470598),(1080,12654610566797003505678),(1081,8929215044004330766538),(1084,8412584591307564245127),(1086,12322888955985366491143),(1087,8486321992267675230262),(1089,9150593984536427307062),(1090,2892119),(1091,15772000410),(1092,9298028306845622304814),(1093,136905573728345),(1094,2072805),(1098,1491118),(1099,106115221569709),(1100,1458315),(1101,34156139369260888915304480),(1102,70730278001249820706291850),(1104,599233709292125307270466224332),(1105,3383631),(1106,27808651554922487624187926),(1108,503659944503287296245360290675287229521970),(1109,2744607),(1111,133603012305062),(1113,1573038),(1116,4340945744509329376183600873127950),(1117,1089999759597133854),(1118,16309330130),(1119,1035923583082487942),(1120,12282405034),(1121,16711983288),(1122,3383659),(1123,2170443156859309796560849382588430),(1124,1121521666105204940),(1125,136351858475181),(1126,9298276039463033012434),(1128,1008926723860029584),(1129,3383667),(1130,8634062630277010899082),(1132,12322906976431257542670),(1135,16616688715103144019930474951534026758),(1137,1135043453391888414),(1138,3416435),(1139,1040432681274695830),(1143,13577312602188029493265),(1146,1103514963975757970),(1147,106115154444457),(1149,9335169527061702672557),(1151,8523422700980582056135),(1154,9150449786876590481433),(1155,8486470663288824971407),(1156,8486470663288824971398),(1157,1094495120404332698),(1159,68915892990007614341767314),(1160,118211594215559),(1163,1026944424662982860),(1164,9335151502766045298844),(1165,1121521666642092236),(1166,1116998273120764077),(1170,75264635363109006095352008),(1171,1121515066820534441),(1172,76171514204260216671240372),(1174,1085492869623087313),(1175,133602945056918),(1181,977398780709625990),(1183,16308953242),(1184,990912328639283375),(1185,139104597319899),(1186,1121530462063894697),(1187,136905573990569),(1188,139104932823221),(1189,133605831098551),(1192,8634067138824709456076),(1193,133053122248874),(1196,104576031414278396255133725),(1197,16443154602),(1198,299615645461932312132019552281),(1201,34156139337730741036646417),(1202,134156727894199),(1204,29319698112943136233275424),(1205,134156727763127),(1206,133602944966795),(1207,1035925232752582790),(1208,132504104657065),(1209,15369437304),(1210,132504104665261),(1211,247603725590029681966163705866),(1212,128107534688406),(1215,118209782268051),(1217,1121523315305275561),(1218,123709353738286),(1219,73148092724470731120984203),(1220,1080994218401956017),(1222,8486475169637500305608),(1223,139104060448987),(1224,616567892894588977933727752392),(1226,130307229155533),(1227,8486331036855090659496),(1229,75264598406563314047271062),(1230,133606434857133),(1231,130306826453197),(1232,123706736386193),(1233,1139547611231699127),(1237,13208413754460270772294),(1240,869295345343209638),(1244,6420115518126182506542),(1245,139104933011692),(1246,1094492919233298567),(1249,614091407762758549366939762834),(1251,139104597401773),(1260,12618090910408166268950),(1261,68915892971992665942253714),(1262,133600998670470),(1263,73148314107924214735036621),(1265,1080994218401956011),(1266,1139547609419415733),(1267,139104530170037),(1268,1089988771796639923),(1269,1121523865061171369),(1270,139104596926637),(1271,1116998822675218605),(1272,12953518129),(1276,309519165923712745178675937294),(1277,309519165923762284772831928334),(1279,1139547061408858292),(1280,36574286205938771480215602),(1283,864790096045736000),(1284,7084360468456138932288),(1289,170157800514327138535910292742315400511517),(1290,8486466149785069477952),(1291,12416622762),(1292,833262149740863630),(1293,1080977166776803345),(1295,134156727500975),(1297,36574175471427282584936465),(1301,11611095179),(1302,9298248963432396005392),(1305,1974499),(1306,76170628652458287555674268),(1307,1139544862251368620),(1308,9335151511559252312235),(1311,1135028616763613340),(1312,16107618416),(1314,7121276478999942758446),(1315,1121502421899878560),(1317,36574175493945280184918033),(1318,972895731106365586),(1321,13577348635934797389872),(1322,139104932954293),(1323,53330676293662),(1324,136902151110825),(1329,120960977617053),(1331,16980475997),(1332,16308920494),(1333,9187528014429429596364),(1338,106115221545133),(1341,47832447041559),(1343,69521204589668203077222534),(1346,279805582297415733729370046486),(1347,7121168354119737008158),(1348,117657878806671),(1349,9298276032309361516649),(1350,8560262133286209257536),(1352,53328528785425),(1353,9002839832431151603742),(1354,9150675058121249792105),(1355,69520060747404500412448832),(1356,1116991675178483832),(1357,7121276479000144109688),(1358,911200038324734293855363924016),(1359,309519165923789311318398599185),(1360,12765628834200420999194),(1361,36574286124867378299011097),(1362,1103500670391722134),(1364,1237139),(1365,1008927823371657360),(1368,95667310641286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c01a80490065 0x794543882a8067 0xa9415387250b02 0x1b8c258851d07be) (w 0x3140148727095e 0x1ce401a817f049a 0x10c00c87310006 0x23e06588b28103)) (q (w 0x191c205830d017d 0x1cec212873f0d66 0x1c04394808f0156 0x2042fa80ef01ea) (w 0x85c06f851f1166 0xc39c827f0506 0x6439887370026 0x10c42382b10e66))) (q (q (w 0x1bc39a85170a4a 0x218a00cc0190e62 0xd2c02a832905d6 0x228c045808d069a) (w 0x14b434786830ba6 0x1c940338a93150e 0x61c28b85190e62 0x13bc08680790e02)) (q (w 0x1c74362884b023e 0x2ac15385ad0b5e 0xa940f289db0076 0x1cb438c87230e5e) (w 0x156c2aa8013006a 0x85c14187390ab2 0x1cdc00c88e304fe 0x14940218003108e)))) (q (q (q (w 0x1ca41c5871a80ab 0x17d448480f50e4e 0x78c20f817b048a 0x2ac2d780b50e4a) (w 0x155400985210066 0x1ce42598525042e 0x9fc05488bb0e66 0x154459851f0e62)) (q (w 0x1cdc00c88e30506 0x20c0018043108e 0x9c04f85f48007 0x13413d82490496) (w 0x4e0018043006a 0xec11b40198502 0x22cc0b382a50386 0xf7c035402783ba))) (q (q (w 0x1c9406286e30e4e 0x145c28c85f50e62 0x9c12680b30362 0x276c38e81670e6a) (w 0xec362821d042e 0x640018035054a 0xc5a019c0430e5e 0x1c9403382c3150e)) (q (w 0x25c398851d095e 0x1cdc0d1873b11c6 0x79439a82a7004e 0x276c108819b0e3a) (w 0x59c0e1821d042e 0xd4152872f0076 0xcc15887330006 0x10c00c821f0e72))))) (q (q (q (q (w 0x87c39c80330112 0x70c0b38043042e 0xc00c8035054a 0x51c22781128067) (w 0x11406483f11192 0x1ac3924055800a 0x145c28c87270e62 0x1542fa81b3018a)) (q (w 0xf641db82950162 0x66c01985970b26 0xec108871d0d8a 0xa9c39a81c313b6) (w 0x87c0098167054a 0x934059821d042e 0x1cbc0018019004e 0x1ca2019c0350086))) (q (q (w 0xe0c1c58305083a 0x190c33b83c909be 0x12c424f866d0cce 0x22ec39381a10592) (w 0x1cc439280c5003a 0x148433d80790e66 0x69c0d781d90a3e 0x93405980331166)) (q (w 0x6410f8737004e 0x10c01a872f0026 0x92a001c0030346 0x5e403c40138186) (w 0x172200cc24b049a 0x9bc1784027870e 0x138c0d9403384d2 0x242a01ac1c50a3e)))) (q (q (q (w 0x1b92028c04d00a2 0x2437a800d001e 0x2430940558dea 0x19e3fb800f001a) (w 0x54a035c1a70149 0x15ea040c00f0012 0x20e136826b05e2 0x1f62047c5650b25)) (q (w 0x1bba04bc7c1061a 0x1d32058c0c10172 0x2e6006800f0012 0x1e0a058c0b106ed) (w 0x1b4a05fc79111b2 0x2e2060c1270256 0xe5431c40b98fce 0xbe417f88688197))) (q (q (w 0x55418d8844819f 0x21a42a884a70142 0x1a741dd865b00ba 0x32c48580cf0582) (w 0x3461ca84171072 0x27aa06ac1290e55 0x35437940d98992 0x36e149800281ab)) (q (w 0x1642071c2990005 0x2002073c499092a 0xd341a582c9061a 0x3ae0d4884681d3) (w 0x2472050c0a107a1 0x6bc1b140f982ca 0x40e058872681f7 0x262082c2bb13bd)))))) (q (q (q (q (q (w 0x15942d740998402 0x11dc224891a820f 0x8c41bd410988ea 0xbfc226410f83fe) (w 0x23e2fc808f020e 0x28da088c2190ad5 0x138443941158ae2 0x69c03c41318ade)) (q (w 0x4e60d6885e826f 0x286c367835d0db1 0x10c14b87988277 0x70c14140438002) (w 0x434140413f854a 0xed417f83f882b3 0x1ba20b6c5950b26 0x1baa0b7c255037a))) (q (q (w 0x29ea0bbc255120a 0x2020c1c3bf0162 0x83c0cb4081801a 0x54412441858412) (w 0x205c21087de82a3 0x1b7c21086d0831b 0x1400380f6831f 0x65611881968323)) (q (w 0x54a0a8c15502a1 0x68613f88990d4a 0x180a0d2c07d0b29 0x6a60068009001e) (w 0x34004800f0bfd 0x204421087dc801f 0x6de0e180808357 0x2234044820d032d)))) (q (q (q (w 0x58c0b282108377 0x7060b3803c837b 0x72e097812b0dd5 0x3a097c12f14ad) (w 0xf9c3e5400f8ff2 0x20413f41d18dda 0x1be20e9c88d00f2 0x118423181d106ba)) (q (w 0x4b454841d188ba 0x1b1409586c283ab 0xe243e441d583aa 0x77e3de870b0f7e) (w 0x1d2c3ef814d0fc1 0x1ed43f1870d0fca 0x1f1c51187c4829b 0x78637687cb0d9e))) (q (q (w 0x24fa0f3c973032d 0x16c12580c9013e 0xec4cb41e9843e 0xa0415f89e883d7) (w 0x7b6078844114c6 0x9341eb802b1211 0x7c61e684ae83df 0x7ce13381970105)) (q (w 0x7e60b185051361 0x1212041c2670105 0x9b42998207895a 0x82610f824b125e) (w 0x83606180c502ad 0x1422107c2170d4d 0xbfc49442199386 0x85c01384d10572))))) (q (q (q (q (w 0x1fd2113c26d132e 0x2a6403c819f106e 0x642116c217001e 0x24a117c10d081e) (w 0x28da049c00d0012 0x1ec4cb423793da 0xec44a8407b8492 0x16bc2d884e70a0e)) (q (w 0x18ec55284e68473 0x9ac02d81528477 0x4444a5808106a6 0x2234291899d09d2) (w 0x211c10f8281009a 0xaa411781528223 0x2dc2d7422f8b62 0x82c0f540b78476))) (q (q (w 0x9340c9807883d7 0x8f644682a50496 0x70c0e280a7045d 0x3ac423894b0502) (w 0x724108422f843e 0x9560de862484a7 0x15ea12bc02b117d 0x87c457820f095a)) (q (w 0x1c440d442598a2e 0x25d403c89968353 0x5740f9425b911a 0x2a8a0f9c74f04d6) (w 0x97602a8a99033e 0x342130c3350645 0x8d40c140d1892a 0x8d60778a2a8307)))) (q (q (q (w 0x23ea018c0e30061 0x52c4bb428782ca 0x52e0a581b88513 0x2b209ac13506f1) (w 0x9b401340ad827a 0x18e0318282804f 0x43a09ec1630ae9 0x1f6c0a6410f9186)) (q (w 0x6e61338346829b 0x2272025c04b130d 0x23541ce83af0576 0x185c0128662851b) (w 0x181452585fe8523 0x202008c6e50022 0xe243894293838a 0xa5640987df0fa2))) (q (q (w 0x6ca0dec1bd0d15 0x99c153429d8386 0x1f6404b85a4853f 0x20c0f440978f82) (w 0x23da0f4c21f133a 0xa0414981c50376 0x6ee4ff888d0506 0x11c420a835112a1)) (q (w 0x250c31d88f5132a 0x6ec4ff843701e6 0x81c12742a3841e 0x10dc07b809f045e) (w 0x1340d981c50b62 0x81e10f88470502 0x10dc08289890b61 0x5e00b873e820b))))))) (q (q (q (q (q (q (w 0x11a127c5c314a5 0x66c0134047843a 0x1e413f402782c6 0x27fc05584ff0526) (w 0xd8403642af911a 0xafe12c826480db 0x211c15481c303a5 0x12bc3b942c7853e)) (q (w 0x84c06483750052 0x13c4124824d043a 0x1ddc3bd87750aae 0x22240c9819b0ef2) (w 0x9ac0b181e503f6 0x9ac07182a50562 0x294c4148836859b 0x1fac04b87e885a7))) (q (q (w 0x21c204bc7cf0fde 0x23bc19842d981ca 0x12cc41b86a90b86 0x145c373877307be) (w 0x1dec3b486c90aae 0x222410587790eee 0x58c07181e503f6 0x58e13582a5059a)) (q (w 0x552105c25d0171 0x944105425d843a 0xb7e0ec827e859b 0x118432b8827045a) (w 0x15c3fa422d8bae 0x3743ff87fb0ff2 0xb7c02bc21300f2 0x3760f2822d0356)))) (q (q (q (w 0x1fa4278855705a5 0x1fcc3f787ed0fd6 0x3760f285d701ba 0x20544078a9f0db9) (w 0x175c06e87f1103a 0x47c0f281f50402 0x1f4c45180e881bb 0xa541ae8653029a)) (q (w 0x25c0ef84611062 0x57410e827d01be 0x18403a807100e6 0x94408f81a7059e) (w 0x18fa0a6c5d70e1e 0x1ce437e87e30176 0x53440c87f10faa 0x47c3878147059a))) (q (q (w 0x155c402414d8bae 0x28b417984671012 0x2b402a41ab9062 0x2a52056c19f001e) (w 0x209c2c38a8b0aae 0x115c1b58657106a 0x6360d5818f031a 0x155c1c5847b0cc1)) (q (w 0x1fb43f587e90fb2 0x6343f987cf0fde 0x2ec210883a831b 0x1ce437e87e30716) (w 0x20643f887d5103a 0x175c0a68141031a 0x37434582a504a2 0x38c01e8163023e))))) (q (q (q (q (w 0x1e402b87f681bb 0x51c078828100af 0x58c10081f503ca 0x38c01e82a501ba) (w 0x13c41ed8962829b 0x207440a880f0dba 0x8040a687f10faa 0xf408f82a503ca)) (q (w 0x1b54040414d81c6 0x3c414181a7015a 0x63e1288147031b 0x1d7c02a81350351) (w 0x1cc0ae4135833e 0x69c03582cf00e2 0x5041338251026a 0x1c61508267031e))) (q (q (w 0x280410981a704fd 0x1fa42ab882508f6 0x1fcc3f787ed0fd6 0x99c12880710172) (w 0x574039814680e3 0xb3c14180f501e2 0x2a640aec1a700d6 0x53413382a100e2)) (q (w 0x38c01e816301ba 0x146c071803d0a3e 0x93a038c0e3007a 0x20dc15286a903ca) (w 0x155c01884f107be 0x1df43b487730dce 0x1de43bb877b0eea 0x3dc04f824681bb)))) (q (q (q (w 0x9fc14081d7035a 0x79402b82de829b 0x37401882a514ea 0x63e038816301c6) (w 0xa9453a807905bd 0x3740c780310ffa 0x376038816301c6 0x37c28c83710ecd)) (q (w 0x1b9c10880bb110e 0xf7c3b486c90ee6 0xa9428d87690dce 0x146c3bd80310006) (w 0x58c08f80e301ba 0x71a06ec071028a 0x1474141876701be 0x1df436482110386))) (q (q (w 0xa9405d81e50eea 0x1b9c38e87770062 0x37428b851f0ed2 0x47c0718071028a) (w 0x19a038c16702c6 0x222428d800f10a6 0x7940fa8a970bae 0x94413381991536)) (q (w 0xa6c28f82a70552 0x376071803d00e2 0x1c406e8031054d 0x110c28a825e81bb) (w 0x1c6071807101ba 0xc409e8259132d 0x37601e821f03d2 0x14cc2bd81b9115d)))))) (q (q (q (q (q (w 0x38c10f80dd0566 0x7e44cb40dd80e2 0x121410f85330a2a 0x144403880dd0a1e) (w 0x8a40a5407181ba 0x168c2c1818b0082 0x209c25084d909b6 0x1a1c41188c50d6a)) (q (w 0x155c29686830d0a 0x1dd425984f108f6 0x1dec3be87730ef2 0x79407187770ede) (w 0xf401882a481bb 0x160206ec0dd01c6 0x209c046858301a6 0x23bc34786870ba6))) (q (q (w 0x1a44f880d386c2 0x12cc08f81450d92 0xf438e82a70aae 0xc43be87790eee) (w 0x1dec37387730ece 0x37428c80e3007a 0x1214107857a81bb 0xafc152413d843e)) (q (w 0x87c09e899d0106 0x15c54c40dd81ba 0x7940ec88c104fe 0x3741528a7503f6) (w 0x21f407088de80af 0x174c451811d0116 0x1a3c341855b0b8a 0x1a41b0853101a6)))) (q (q (q (w 0x4f607288c681c3 0x15405c83e710a5 0x2a6c4448067001e 0xa6c0f281f5152e) (w 0x9ac1338251039e 0x5040c686d0801f 0x82c09a80ad0842 0x73202ac11f0172)) (q (w 0x42c07882410432 0x51c023828304fe 0x1d42023c1a70552 0xaec171840102ba) (w 0x1cc0e68509056e 0xb3c02380750122 0x9441548055034e 0xc4007826b04ce))) (q (q (w 0xb3c03a87cc80ab 0x25740d3804706ba 0x205c40486ff0ebe 0xaa402a811f0fe6) (w 0x3c135826704a2 0x21744ac40558062 0x1f8c38a87cb03a2 0xb3c0a0807505ea)) (q (w 0xaa40d3804702ba 0x1bf44078a990256 0x3c02a87f1103a 0x15c133826b0062) (w 0x3e06e80710006 0x22bc0ee88c10af5 0x12140078533043e 0xa22007c0dd0a36))))) (q (q (q (q (w 0x1fa2020c1890082 0x50c37b86d71496 0xa2c50940478282 0x5c360842f0862) (w 0xd842ab84f106b6 0xa940f280d3097e 0x1b9c38e86c900d2 0x1d943b381450aae)) (q (w 0x1c143bc876f0e7a 0x47c0718775007a 0x180400785170a3a 0x38c018803c802f) (w 0x1dda00bc0170063 0x3c28f801701c6 0xbc407581f2802f 0x96406280c30af6))) (q (q (w 0x147c10481f9041e 0x105202ac517043e 0x15400b4057872a 0xc41538071001e) (w 0xf200bc00f0a3e 0x19e0a1805581c6 0x5c0338031054d 0xc633982c0802f)) (q (w 0x5e007851f002d 0x147c00b80e30ef5 0x136a007c167001e 0x231425084d90082) (w 0x21442ad86a11046 0x84c1ef8a010b0e 0xa4c128827f0dce 0x5840da82a509de)))) (q (q (q (w 0x2244ff80ab08f6 0x1dbc446820f0eea 0x1dec3bb84b30ef2 0xcac542876c802f) (w 0x61c07040418ed2 0x1c1437386c90422 0xc0208143028a 0x14643b3823d0166)) (q (w 0x1d9439e876f023e 0x1dec3bb84b30ef2 0x212c52282a503ca 0x3c0718769002e) (w 0x2da00bc0e30ee6 0xa4c13f8241016a 0x2ac0b082a50a0e 0x83c0dd808913fe))) (q (q (w 0x443a64041911a 0x382008c14710ce 0x1c7438286c90966 0x1dcc3bc86e70ece) (w 0x1dec3b7873d0eca 0x50c0c380e30eee 0x27fc27780110422 0x31406181eb037a)) (q (w 0x794150823d0166 0x1464425811f111a 0x4600780170082 0xa94345826b03a5) (w 0x5c020884b0022 0x9ac1574011801e 0x44154829f054e 0x8bc0d94011801e)))))))) (q (q (q (q (q (q (q (w 0x13428c8485002f 0x87c42381110502 0x96a008c00f0022 0x25c414381d304ce) (w 0xa04026801680cf 0x143c10f8847090a 0x46007801100ce 0x5e05581d91181)) (q (w 0x202c3e386710fbd 0x19d43e540678fa2 0xb4c40787e30dba 0x1c4033881280e3) (w 0x201c023880280cf 0x16c4277852100ce 0x175c0a381ed021a 0x8dc2aa820103ca))) (q (q (w 0x2ac14088c10346 0x440fd81f500f2 0x16c2023c00f111a 0x10dc4508067933e) (w 0x11c0a1814d020a 0x15cc123809f11ea 0x8dc03c82810372 0xa840fa81fb0156)) (q (w 0x11e0078011111a 0x1d343a484b31135 0x1c62ff85f70c0a 0x228c3ea80e90fc5) (w 0x11942aa8653106a 0x4340f0813b0b5e 0x1cc0ae8147012e 0x94408f85d700e2)))) (q (q (q (w 0x1c6024806100d6 0x50c07b84370471 0xb3c024852100e2 0x6ec277829300d6) (w 0x1a2c13589ff03a6 0x3c4468047054a 0x2d448340478022 0xa4c13f82cf0482)) (q (w 0x1a2c13589ff0376 0x22342908017054a 0xa7c05540178a36 0x146c00b80470552) (w 0x74a00bc00f0022 0x15ac0ee81a71362 0x146c10f8847090a 0x3c0088515002e))) (q (q (w 0x5e30d89968023 0xbc424b81970a9d 0x162023c9c70b5a 0xc1c4b4405985b2) (w 0x12bc2df861f0586 0x12fc25e855b0ab2 0x226c41a823f0962 0x1de4128827f06ba)) (q (w 0x1dd4195876d0ece 0x1dbc39e87650eee 0xa940da81c50ef6 0x2ac04480e309de) (w 0x83c158804113fe 0x44007851d0a2e 0x1dec418876c80d7 0xf5a038c0e30bae))))) (q (q (q (q (w 0x8bc255820d0a8a 0x155420f825100e2 0x6cc42a85b1112e 0x211c140804d006a) (w 0x4428b806b043e 0xb1a01ac11f001e 0xaa415380ab04d6 0x145c01a806b853e)) (q (w 0x16201ac00f0022 0x1b243b580bb00d2 0x1de438286e70e3a 0x1da4151877b0ece) (w 0x81c28e804101c6 0x47c00780110a2e 0x1ac01a81450286 0x147c00780110a2e))) (q (q (w 0x4600885110022 0x202009c21d0025 0x8841be4035834e 0x1c82020c3970986) (w 0x256a02cc1cb025e 0x14cc2bd88af03ba 0x1ae10f82b3143e 0x1c610f886d125d)) (q (w 0xa0c140821d02a5 0x6bc10e828480eb 0x56c0af82788103 0x2a843ce409182a2) (w 0x29fa04bc7ab0f42 0x24241cf82b9075a 0x1d60b580748157 0xf52056c53300b5)))) (q (q (q (w 0x1c148402b8056 0x3fc51f805e800f 0x264202fc1430b92 0xe5c2a940b58ace) (w 0xcf42d840b78442 0x60c08140b9922e 0x34e47f88688187 0x16544a382750a9d)) (q (w 0x3860d8815281bb 0xf52074c1770efd 0x1caa012c0250042 0x3060ea86f30182) (w 0x1c2437581210e41 0x40e09486e081d7 0x41615b82b908a1 0x1642018c8bd0061))) (q (q (w 0x111422480e714d6 0x44607389248217 0x4862c884a70a99 0x28fc17e81430211) (w 0x4a607389910b22 0x4ae1398927148d 0xebc1dd8121079d 0x165c28f8180825f)) (q (w 0x40e0928102826b 0x16602c80d50f45 0x10fa06ac2b70c41 0x4841e94125818a) (w 0x4ee1f788648243 0x52e4b2821f109d 0x40c37181330e01 0x1ac0a540eb81d6)))))) (q (q (q (q (q (w 0x1ae0438485051e 0xfac1e784ab1319 0x28fc03583af0cb6 0xac038406b88aa) (w 0x2a4035402b925e 0x1ac007804280d7 0x4442a486b6801f 0x21c332839707e2)) (q (w 0x1bc22a800f147e 0x39c09780b480d7 0x38c091407187e2 0x17c02140b58a3e) (w 0x2d408886650a92 0x1bc0388a3500d6 0x115400783f1147e 0x86c0d38196801f))) (q (q (w 0x17e08681590506 0x2932035c35f0cfd 0x4e44ee40718142 0x2d60bf89bc8143) (w 0x24fc02680ed02a5 0xeac4cd4103908e 0x50c49684768247 0x17c154412f87e2)) (q (w 0x131c16a813480bf 0xc4073854505b6 0x111422483f10216 0x213407682aa8063) (w 0x32050c1390142 0x48c4a5400d846a 0x40c44a40ed843e 0x2252085c00f0a3e)))) (q (q (q (w 0x42e085851f016a 0x10a035c12d00d5 0x2b624280a1015a 0x3c056814b0085) (w 0x2b608584850cb6 0x40a038c0710aa5 0xb6c1478123824a 0x3c05683f101ce)) (q (w 0x148c43c80a0825b 0x39c09681430552 0x3c03783ff07e2 0x4b60858485015a) (w 0x22cc10f869f0205 0xaa2081c00f051e 0x21e402f4133821a 0x40c02a80a10456))) (q (q (w 0xffc0968451057a 0x121432d806f001e 0x146c02fc0ad0216 0x2252056c82d0143) (w 0xeec4b541038142 0x20c0d0410b875e 0x25ac1cb88b3133a 0x40c10f810b109e)) (q (w 0x20e02f80a10a2e 0x70c276854704fd 0x4a4156831f0392 0x4ac43382a90212) (w 0x2840568143025e 0xc4224844500be 0x20c1f880e7001e 0xfc407382db0246))))) (q (q (q (q (w 0x442007c083001e 0x13b2018c98d0a8a 0xc426180c501c2 0x13a4423402b8056) (w 0xd04082802b01da 0x1144287851b066a 0x3c28b80430216 0x54a007c05f0106)) (q (w 0x9fc14081ad0322 0x27ba015c3970a92 0x1c2018ca37046e 0x4ec015c0310056) (w 0xc61598515111a 0xc406a84010055 0xa3c28a82b30722 0xae07e8895001e))) (q (q (w 0x1b2c018c30d00d5 0xa0c14b81af0f22 0x225416580030e2e 0x112c0868141037e) (w 0x107c14785cd0056 0x31c4bc402b801e 0x31a02fc8650322 0x4441d781210322)) (q (w 0x29402f80d51232 0x251c13882930506 0xd0446485f90b22 0xa3c0b385ad111a) (w 0x17e007802b0aca 0x1644263848501b9 0x1ae2b2888d1192 0x13fc2728a1705e1)))) (q (q (q (w 0x23c4a2806b0d02 0x22342268565089e 0x8dc099828280d7 0x1ac13880470526) (w 0x23c4a285910996 0x26ec446844d1192 0xac2b2805f089e 0x494131402b801e)) (q (w 0x219409d893f108e 0x11e05b89650932 0x3c02382b31165 0x3e402d40478056) (w 0x211c02680910366 0x145451980b7127e 0x17e4b6893e809b 0x21c291869f0122))) (q (q (w 0x104015804d043e 0x106054802b008e 0x10602080110055 0x268c05a805f02ad) (w 0x11e2b2896b072e 0xcc2fc83ab0495 0x25ac0238485133a 0x1042b289a3043e)) (q (w 0x32007c00f0056 0x30c38f400d8036 0x9c44a9401b8162 0x223401a402b854a) (w 0xa9452c802b04e2 0x260c49d84ae8057 0x9bc09b40338992 0x5ec34f824d03c6))))))) (q (q (q (q (q (q (w 0x2c0644035818a 0xee42454041800a 0xa0c14080450226 0x1a42022c0ef0016) (w 0x194404b404780c6 0x1361a281170236 0x19241a78119012d 0xf24320863d0c62)) (q (w 0x1c84026c345009a 0xb2420184d7061a 0x1ea403687ac80bf 0x21aa031c51f0a2a) (w 0x94407187ad0a96 0x145439086eb0176 0x1ea414782690f62 0x49c1b8406b9166))) (q (q (w 0x7dc14186cd01be 0x9bc5038a0903c6 0x21ac3d6854b0f62 0x22cc071806b0a2a) (w 0x2ec3d48251051e 0x1b2035c7210dd6 0x49c034811d1156 0x7dc14186cd01be)) (q (w 0x145443581e30f5a 0x9a41378a071412 0x2ec03583df0f62 0xa3c45980e30e42) (w 0x150a035c7a90dd6 0x194c23d806d91a6 0x14e10e805280e3 0xd8a041c51f1429)))) (q (q (q (w 0x146c3d540879412 0x1eac186804c811f 0x100c39080830a36 0x22bc3d7879f0716) (w 0x13614788b302e6 0x26aa048c5211165 0x13443540978d26 0x9ec146404d81c6)) (q (w 0x28c46a40a1843a 0x28412440ad81e6 0x5cc45781ad0122 0x1343d0828f1166) (w 0xf641ef8a8c8163 0x1a41b0819b1172 0x8436681e30dd6 0x1e7c0b9872102ea))) (q (q (w 0x1e7404185150f5a 0x2cc459828f0122 0xf644d58a8c816b 0xd8431788b90cd2) (w 0x1b3423d806900c6 0x147c0cd81fd0f52 0x1d1c07a804b03c6 0x1c840598053016a)) (q (w 0x1e7c0b988af0f5e 0x1eb43d5804d0f42 0x2443ce80830a2a 0x934459828f0162) (w 0x146c14788b302e6 0xe8c30c404b9166 0x14bc197802f0136 0x22c04685430a7e))))) (q (q (q (q (w 0x174c4728683023a 0x18d431688a30b8a 0x3d403a402f824e 0xc34041c7a1009b) (w 0x49c1ad802f0696 0x7f4366806906c2 0x1e6c3a287a503ca 0x14843ce80390e42)) (q (w 0x11ec14785150f5a 0xbe459851f0f52 0xbc0f1804900e9 0x1bac0d680a90f56) (w 0x84c05980c50e8e 0x12c0098249049a 0x22cc0b988af0f5e 0x1d4147402f851e))) (q (q (w 0x12e4598039800a 0x1eb436680690631 0x1e40f1851503ee 0x1c24075827f048a) (w 0x1e9c025804901de 0x22cc0d6828f0e42 0xa3c041804b8166 0x23c4598005005e)) (q (w 0x7bc3cf40839166 0x1032045c3830716 0xc3404585430726 0x1e8428d87ab08f6) (w 0x1ea41a280df01ea 0x20c125821311ce 0x1d414788b30f5e 0x1d614788b3000a)))) (q (q (q (w 0x3d4041c04b0f41 0x6b4147821f050a 0x87c125808f1166 0xbc14788b300ea) (w 0x252c040848480eb 0x1d1c0be814f013e 0x17a02dc05b115e 0x1e7c3d5808b8716)) (q (w 0x1d1c3d480130a36 0xa3c459817b02fa 0x1d1a046c7af00ea 0x1ea2009c013018a) (w 0x146c3d5808b0a3e 0x4c3cf87af1166 0x1d414788b300b6 0x22c125828e8117))) (q (q (w 0x87c046824c8123 0x22e147808b0122 0x92a046c24d051d 0x2340bd8747043a) (w 0x23614788b300ea 0x20607980810159 0x18c048c8ab0239 0xa0c36680df00d2)) (q (w 0xd8c0f180eb03ee 0x1c843d380790142 0x8428d879f0166 0xd14040874702f6) (w 0x5ec12488b3051e 0x16c00980810e8e 0x1d404587a1011a 0xbc14788b3068a)))))) (q (q (q (q (q (w 0x2292009c0e310d6 0x19414740219116 0x16e28a87ac805f 0x94445983df0a96) (w 0x4c39086eb0176 0x18c06f809080cb 0x1ec41378a090506 0x1cc3ce86cd00ca)) (q (w 0x1ea4035806100ee 0x8fc10b88b30a3e 0xa3c017821d02aa 0x3ac39086eb0176) (w 0x17c04740618026 0xd8a02fc79d0716 0x17c3d080fb0142 0x22cc3d4806b00ee))) (q (q (w 0x8740aa8013047e 0xefc147821f0f5e 0x22cc017851f00c2 0x161c259805a80c3) (w 0x16e00982511166 0x16c23d806d0d41 0x16e28d87b10f56 0xf641c1808704de)) (q (w 0x84c01280070c2e 0x55428f87a90f5e 0xbc10f8217043a 0x1e7c459828f0026) (w 0xb0c04b400780c2 0xe0c01687b10a86 0x21c46a819d04de 0x1eb4290821301e2)))) (q (q (q (w 0x146c3d5847b0a2a 0x55428f87a9000e 0x4c10b823f043a 0xbc10f87af1166) (w 0x155c3d9402d851e 0x12cc50c8a0110aa 0x9443d8823b04f2 0x1eb4030879f0426)) (q (w 0x146c3d5847b0a2a 0x4c10b851f0f52 0xbc10f87af1166 0x299c3d94063851e) (w 0x1a41b089fb0cba 0x7dc14186cd01be 0x2450481e50392 0xc34031826f006a))) (q (q (w 0x1eac3d6802d0f42 0x1c28d851510d6 0x22cc07187210f4e 0x8740aa8013042e) (w 0x1843cf828f005e 0x1a0c4548a9c800f 0xd3431688a311ca 0x64403483610586)) (q (w 0x7dc14186cd006e 0x1eb40048a0903ca 0x21ac3d5826f006a 0x1c8428d80630a2a) (w 0x1ea43d7821301c6 0x8fc10e81550a3e 0x4c017821f042e 0x1e7c3d388b3051e))))) (q (q (q (q (w 0x2122003c00700c2 0x1e8c3d587ad00e2 0x22cc1f8851b0a2a 0xe0c02d83d90dd6) (w 0x1cc30b83d90d9a 0x1843cf8007004a 0x5543d7851f0f52 0xbc109821f043a)) (q (w 0xe2003c28f1166 0x2600388b30092 0x1c002804d051d 0x1ac3cf40259166) (w 0x4c10f823f0156 0x2428f800b000a 0x22cc2908007051e 0x1c0d6827f004a))) (q (q (w 0x1243a340079166 0x1c1208053050a 0x1aa004c013051e 0x1c12183bf1512) (w 0x22cc28f8013051e 0x12c0048a188017 0x1d643a387a1035a 0x28c005879f018a)) (q (w 0xa3c00382411296 0x38c43582b30026 0x96459851b0f56 0x2407a8a190105) (w 0x3143a381ad050a 0x1c120824312fe 0x38c4358013051e 0x26459851b0f56)))) (q (q (q (w 0x17c00580810f41 0x1ebc004879f0082 0x148428f87a9004a 0x1e459828f000e) (w 0xca004c3fd1329 0x1464130400b82f2 0x96236801386ae 0x254a016c335063d)) (q (w 0x5bc074402f942e 0x1e06d80068067 0xd63c282970e4d 0xdba01bc35d08c9) (w 0xe623885af0ade 0xe6a020c1650229 0x1261d7840f014e 0xf74232888513b1))) (q (q (w 0x219423583028097 0x274044404d88da 0x16e1c3859680a7 0x89202fc2970005) (w 0xa0c140829d0c4a 0x5e40f8800a80c3 0x1400c80d90336 0x9b414e81c3036e)) (q (w 0x16bc4ad89528017 0xae417f81a480c7 0x85c10f805b09a2 0xd5401d88d080cb) (w 0x87410f82a500c2 0xfc02c406b842e 0x94a01fc11f0182 0x26e402540598336))))))))) (q (q (q (q (q (q (q (w 0xa943b587770076 0x23d427085aa8097 0x1072036c4170832 0x2bc1ce828309d6) (w 0x1044348406d80da 0x16ba038c16d0b52 0x9ec03885b10262 0x87410f806b00da)) (q (w 0x148405081e280d7 0x87410f851b13b6 0x1ac01e406d842e 0x9140b388c300da) (w 0x97406282410046 0x1da201ec00701c6 0x1db437387790096 0x230c01f890f01c6))) (q (q (w 0x87c01e800702ce 0x9040598217043a 0x13201ec25d018a 0x138c0db85b10336) (w 0x8201fc28300c2 0xfc300807d084a 0x1dac07b838b01ca 0xc014801d0166)) (q (w 0x1da410f8779130a 0xd540a18705018a 0xf4461890f01c6 0x87410b824104ba) (w 0xd8403489f8803b 0x12ec3b38775060a 0x1942ca851d0a2e 0x87c300802700fa)))) (q (q (q (w 0x7943bb89850006 0x38c461803b0d92 0x724270850c8043 0x10dc2d88415066e) (w 0xe740b3801d0042 0x230c48780e3130a 0x87c10b8241007a 0xa9410e825d018a)) (q (w 0x32200ec0070482 0x243c00340219192 0x9044618217043a 0xd8409e8704807b) (w 0xa0c36480ef00d2 0xd54005803b023e 0x740598217054a 0x1bc3bb82411186))) (q (q (w 0xac4459871d0ece 0xa0a01fc775043e 0xfc005876b01ea 0x230c10b821f0562) (w 0xf4459801d054a 0x165a005c5170482 0x13c1f8869100b2 0x6c44338283028e)) (q (w 0xec0058523054a 0xf445982a506aa 0x1410e821f0192 0x904461806f003a) (w 0xf622780448017 0x2a01fc1b1008d 0x1474032400b81c6 0x87c02d82a50336))))) (q (q (q (q (w 0x85c120800b00de 0x6dc0068146808b 0x3615382a51186 0x1724010803d028d) (w 0x230c002800d0336 0xb42006c2a7054a 0xe40648865086e 0xa9401d800d00fe)) (q (w 0x85c10e821f008a 0x230c005801d000a 0x16a002c0070482 0x43a005c26f099a) (w 0x9bc005824d0032 0x1410b821f032e 0x90c55481a08017 0x3fc008400d848a))) (q (q (w 0x140084019800e 0x3400c401d800e 0x11643b0400d803a 0xc14c8297001a) (w 0x29d40b98078801b 0x4200cc24d0496 0x14843e1801904da 0x7600380d7001a)) (q (w 0x86003801101ad 0x4c19d80bd0701 0x25bc12b85b10046 0x4fc0c9803b0392) (w 0x704152823d0a3a 0x9b4125824d0ee2 0x16c401180248027 0xa0c113896f04ae)))) (q (q (q (w 0xa940b083550a3a 0xa9412981b704da 0x2a011c26d02c2 0x4c4d08023047a) (w 0x9341258a69042e 0x1dc4010826d06aa 0x59c14c801d0ece 0xc00380d7001a)) (q (w 0x360a183548017 0x5a009c2050c49 0x85c133820f0a2e 0x9c03240178d16) (w 0x9b4312807b04ca 0x5ec0dc80cc803b 0x64002824902e6 0x6613688c314ea))) (q (q (w 0x3fc002c0050499 0x5944a9402184da 0x964f1850d0047 0xa4a002c0050491) (w 0x1bc5204027892e 0xee0a4800a8073 0x2a01ec5650a99 0x219c01f40458a96)) (q (w 0x11e23480b8807f 0xad2025c4370321 0x24c124404d911a 0x9b42be897303ce) (w 0xd54008404f8022 0x1f444b804e80b3 0x164c2e483b704aa 0x9b4002817d02f2)))))) (q (q (q (q (q (w 0x1640a284a90022 0x166008826d000a 0x16400880190039 0x7631280108033) (w 0xa0c4b7804b0b61 0x13c0db8a750392 0x140ff81930ae2 0x9b42be8973003a)) (q (w 0x360088019001a 0x16c423584a90b2d 0x64c0be814504a6 0x44136800506aa) (w 0x9b4152800d0032 0xc43b5400d8022 0x1db436487750e3a 0x4c00580f501c6))) (q (q (w 0x7242d88517083e 0x5c0db8283009e 0x15f44b9800d03b6 0x7413680050326) (w 0x2940bf8ab10022 0x25cc0ed8017036e 0x9b400281930afa 0xb2009c01d0022)) (q (w 0x148c348803f0822 0x211c0e485b10026 0x5c0db804f0506 0x74002819303b6) (w 0x15f44b9800b068a 0x3402a801104da 0x360108010800b 0x9b400688410009)))) (q (q (q (w 0x1c002c1670022 0x142d78042801b 0x340214011800e 0x5e00288948027) (w 0x2a00cc9950a19 0x21fc3c8401d868a 0xb61ca86168043 0x1e52018c59b0025)) (q (w 0xfe003800500be 0xfa025c1af12b5 0xadc004404f8eb2 0x1143c940098a1a) (w 0xb1414b81710f2e 0x1e0a01ac01b006a 0xd2022c6cb00d2 0x15941288003000a))) (q (q (w 0x145428d82a5146e 0x12401e40358a3e 0x69c14188cb020e 0xa9400282b3006a) (w 0x169c2b68a38806b 0x80c0fd81f5009a 0x258c3654035806a 0x15610180848093)) (q (w 0xe402f80490e2d 0x12402f88828093 0x1455585b109de 0x181c08f820103ca) (w 0x80c11882810ae2 0x1260fd804d00aa 0xfb40df80450279 0x17c1b680030076))))) (q (q (q (q (w 0x2400d898f0016 0x80400280490286 0x12c1018607023e 0x13402a85710ae6) (w 0x14a004c01d03f6 0xac01781af00de 0xd400482a5000a 0x240d380228013)) (q (w 0x2600b8005006a 0x279200dc4990329 0x143cb401d9192 0x72011c05f000e) (w 0x10452a800909fa 0xfa00ec27102d2 0x88c01f402b872a 0x10629c863a806b))) (q (q (w 0xfa024c8cd007d 0x21a401f404b8cb6 0x1561c6803e809b 0xfa02cc763007d) (w 0x17401f405b8732 0x1861de803e80bb 0x222032c5390201 0x14401f40698a72)) (q (w 0x1ae068803e80a3 0xfa036c0cb007d 0x41c01f4071819e 0x1d629c895280e7) (w 0xfa007c00f007d 0x34c01f405780ae 0xbe29c802e80ef 0x18a01ec03d007d)))) (q (q (q (w 0x14e401240638a72 0x1e64f3803e804b 0x14a016c02d007d 0xc43cc403f8a72) (w 0xed410a845a8063 0xfa029c5cd08d6 0x804152851b1196 0x1bc44a8007028e)) (q (w 0x14e02985cd08d6 0xc28d89590f21 0x1e1c20f800b112a 0x191c3c688c9087a) (w 0x11ac3c484610ca6 0x173408f83d9083e 0x2600480068007 0x192001c7070006))) (q (q (w 0x2254032c0070456 0xe01880031292 0xeca004c0090085 0x8cc15281e505a6) (w 0x16c42aa804109de 0x10c01c80070022 0xc3cb8053112a 0x9c03a400387b2)) (q (w 0x9e2d889490456 0x11c23a8143000d 0x1e643c680090896 0x1732000c0030002) (w 0x141624041823e 0x155427785ac8087 0x1e0c25988371136 0x1e4c28b85190f1e))))))) (q (q (q (q (q (w 0x118432b88270a1e 0x11e3cb8041083e 0xa0c4ed80510539 0x20c41288033054a) (w 0x232448b87970f12 0x155402c804107b2 0x1e34027803500c2 0x105c20f8839090a)) (q (w 0x61404a40338056 0xd741af87930d96 0xcc52640538f1a 0x121402780350056) (w 0x12421a80668067 0x15401583f1122e 0x19ac4a0889480cf 0x1e340268067007a))) (q (q (w 0xca026c0130056 0x17403b8743002a 0xd401588391192 0xe200ac78d009e) (w 0x209c257878f106e 0x195c03882d70f2e 0x4c2308843007a 0x24441ec80670f12)) (q (w 0x10407a805b00ba 0x1842aa878d0056 0x11c019403d883e 0x244401483d9095e) (w 0x1e34036806b00ba 0x5402484370f12 0xa0a00ac02b0096 0xd400a874300a2)))) (q (q (q (w 0x25a200ac03d009e 0x1e0c3c4833900a6 0x15403388210582 0xb5c16e801f07b2) (w 0xb0c02d802d00ba 0x105c026830501ea 0x13c02c801500ae 0x56015878d0082)) (q (w 0x1c7c15982990ec1 0x4340314015802a 0x11405f83c3035e 0x1c7c44a80070132) (w 0x228c00583450b9a 0x1e4c1ae80370ca6 0xc02083d900de 0xc400580010f12))) (q (q (w 0x3ec012401f8f0e 0x4c44a84410b62 0x7e00f800300de 0x1c22780270cd5) (w 0x7c00080030026 0x3401c4001912a 0x6c42b81468007 0xa9451b820103f6)) (q (w 0x1bc28d85cd14ea 0x117400b8013000a 0xfc1198064801b 0x1401781a7146e) (w 0x263a00dc01300de 0x29d400687890032 0x17c000851b0036 0x5c03780050026))))) (q (q (q (w 0x1bc00e80648003 0x1444a80050026 0x68c3eb8682801b 0x28dc0f2895b0a62) (w 0x8453a82a500d2 0x146c259801b06da 0x4c037800b0086 0x6fc01d805f0006)) (q (w 0x5c0118001000a 0x600b851f001a 0x140b0827714e9 0x9444138372801b) (w 0x7ec29582a50d0e 0x34011830b0966 0x1cc03c855509de 0x3c02180110b62))) (q (w 0x2401d80150a3e 0xd14009800300be 0x225400080050016 0x7000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  intro h31 h55 h59 h61 h76 h79 h93 h94 h95 h97 h119 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4153,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1216,(R Z2275 u76 76),Z3524⟩,⟨Z365,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2513,Z3823⟩,⟨Z690,(R u98 Z1841 98),Z2793,(R Z3940 u79 79)⟩,⟨Z964,Z2063,(R (R Z3092 u59 59) u64 64),Z4036⟩⟩,⟨⟨(R u65 Z125 65),Z1277,Z2332,Z3644⟩,⟨(R u65 Z446 65),Z1649,(R (R Z2616 u55 55) u59 59),Z3858⟩,⟨Z778,(R Z1901 u97 97),(R u127 (R u119 Z2852 119) 127),(R Z3966 u79 79)⟩,⟨Z1021,(R u34 Z2119 34),(R (R Z3198 u61 61) u64 64),Z4069⟩⟩,⟨⟨(R u1 Z213 1),Z1370,Z2365,Z3721⟩,⟨Z531,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2666,Z3881⟩,⟨Z817,(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),Z3983⟩,⟨Z1100,Z2172,Z3333,Z4105⟩⟩,⟨⟨Z300,Z1412,(R (R Z2458 u47 47) u64 64),Z3765⟩,⟨Z619,(R Z1794 u97 97),(R u119 Z2729 119),(R Z3918 u76 76)⟩,⟨(R u82 Z906 82),Z2021,Z2978,Z4017⟩,⟨(R u119 Z1174 119),Z2236,Z3456,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4157,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1224,(R (R Z2299 u47 47) u61 61),Z3553⟩,⟨Z375,Z1519,(R Z2539 u97 97),Z3829⟩,⟨Z697,Z1860,Z2800,Z3946⟩,⟨(R u18 Z971 18),Z2074,Z3111,Z4041⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1299 18),Z2342,Z3675⟩,⟨(R u65 Z452 65),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u119 Z2627 119),Z3862⟩,⟨Z783,(R u34 Z1912 34),Z2878,(R Z3971 u79 79)⟩,⟨(R u93 Z1057 93),(R u34 Z2134 34),Z3220,Z4073⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1389 u95 95) u123 123),Z2370,Z3735⟩,⟨(R (R Z560 u76 76) u79 79),Z1763,Z2682,Z3900⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1979 u47 47) u55 55),Z2948,Z3994⟩,⟨(R u82 Z1115 82),(R (R Z2196 u47 47) u59 59),Z3342,Z4111⟩⟩,⟨⟨Z309,Z1424,Z2472,Z3787⟩,⟨Z627,(R u34 Z1802 34),(R u119 Z2739 119),(R Z3923 u76 76)⟩,⟨(R u82 Z914 82),Z2030,Z2995,Z4023⟩,⟨Z1191,Z2243,Z3463,Z4135⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4161,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1231,Z2311,Z3603⟩,⟨Z381,(R u63 (R u31 Z1562 31) 63),(R u34 (R u18 Z2561 18) 34),Z3833⟩,⟨(R Z721 u94 94),Z1874,(R u127 (R u119 Z2837 119) 127),Z3954⟩,⟨(R u18 Z985 18),Z2093,(R (R Z3118 u123 123) u128 128),Z4045⟩⟩,⟨⟨Z158,(R u82 Z1323 82),Z2349,Z3684⟩,⟨(R (R Z509 u66 66) u76 76),(R u34 (R u1 Z1668 1) 34),Z2647,Z3868⟩,⟨Z788,Z1929,(R (R Z2884 u55 55) u64 64),(R Z3975 u79 79)⟩,⟨(R u93 Z1069 93),(R u98 Z2151 98),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4077⟩⟩,⟨⟨(R u65 Z239 65),Z1394,Z2376,Z3756⟩,⟨Z581,Z1777,Z2696,Z3908⟩,⟨(R u82 (R u65 Z859 65) 82),(R u119 Z1987 119),(R (R Z2961 u123 123) u125 125),Z4006⟩,⟨(R u31 Z1131 31),(R (R Z2219 u111 111) u123 123),Z3397,Z4120⟩⟩,⟨⟨Z329,Z1433,(R (R Z2482 u111 111) u128 128),Z3799⟩,⟨(R u93 Z654 93),(R u34 Z1815 34),Z2755,(R Z3930 u76 76)⟩,⟨Z940,Z2045,Z3004,Z4027⟩,⟨Z1202,Z2255,Z3489,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4165,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1265,(R (R Z2326 u111 111) u125 125),Z3632⟩,⟨(R u1 Z421 1),(R u63 (R u31 Z1573 31) 63),(R u98 (R u82 Z2587 82) 98),Z3840⟩,⟨(R u31 Z738 31),Z1892,(R u127 (R u119 Z2846 119) 127),(R Z3961 u79 79)⟩,⟨(R u82 Z1007 82),Z2109,(R Z3123 u128 128),Z4049⟩⟩,⟨⟨Z194,(R u31 Z1346 31),Z2361,Z3708⟩,⟨Z518,(R u98 Z1736 98),Z2655,Z3876⟩,⟨Z793,(R u98 Z1938 98),Z2912,(R Z3979 u79 79)⟩,⟨(R u18 Z1081 18),(R u98 Z2158 98),Z3323,Z4099⟩⟩,⟨⟨Z287,Z1402,Z2380,Z3761⟩,⟨Z588,Z1782,(R (R Z2721 u55 55) u61 61),Z3914⟩,⟨(R u18 (R Z900 u2 2) 18),Z2011,Z2968,Z4012⟩,⟨(R u119 Z1159 119),Z2223,Z3437,Z4124⟩⟩,⟨⟨(R Z348 u79 79),(R Z1446 u76 76),Z2488,Z3805⟩,⟨Z671,(R u98 Z1828 98),Z2778,(R Z3936 u76 76)⟩,⟨Z952,Z2054,Z3016,Z4031⟩,⟨Z1212,(R Z2271 u76 76),Z3496,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4154,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1217,Z2276,Z3525⟩,⟨Z366,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2525,Z3826⟩,⟨Z691,Z1850,Z2794,Z3942⟩,⟨Z966,Z2064,(R (R Z3093 u59 59) u64 64),Z4038⟩⟩,⟨⟨(R u65 Z126 65),(R u93 Z1280 93),Z2333,Z3652⟩,⟨(R u65 Z447 65),(R (R Z1653 u94 94) u95 95),(R (R Z2619 u55 55) u59 59),Z3859⟩,⟨Z779,(R Z1903 u97 97),(R u119 Z2855 119),(R Z3967 u79 79)⟩,⟨Z1023,(R u34 Z2125 34),(R (R Z3199 u61 61) u64 64),Z4070⟩⟩,⟨⟨(R u65 Z225 65),Z1375,Z2367,Z3722⟩,⟨Z554,Z1746,Z2671,(R Z3895 u76 76)⟩,⟨Z819,Z1955,(R (R Z2938 u59 59) u61 61),Z3984⟩,⟨(R u82 Z1103 82),(R (R Z2191 u47 47) u59 59),Z3335,Z4107⟩⟩,⟨⟨Z304,Z1413,(R (R Z2459 u47 47) u64 64),Z3774⟩,⟨Z620,(R Z1795 u97 97),(R u119 Z2730 119),(R (R Z3919 u76 76) u79 79)⟩,⟨(R u82 Z907 82),Z2025,Z2989,Z4019⟩,⟨(R Z1176 u95 95),Z2239,Z3458,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4158,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1225,(R (R Z2300 u47 47) u61 61),Z3579⟩,⟨Z377,Z1520,(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨Z699,Z1862,Z2801,Z3949⟩,⟨(R u18 Z972 18),Z2076,Z3112,Z4042⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1306 18),Z2343,Z3680⟩,⟨Z460,(R (R Z1657 u95 95) u128 128),(R u119 Z2632 119),Z3863⟩,⟨Z784,(R u34 Z1916 34),(R (R Z2880 u55 55) u64 64),(R Z3972 u79 79)⟩,⟨(R u93 Z1058 93),Z2140,(R (R Z3224 u125 125) u128 128),Z4074⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1390 u95 95) u123 123),Z2371,Z3737⟩,⟨Z569,Z1764,Z2690,Z3901⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1982 u47 47) u55 55),Z2958,Z3997⟩,⟨(R u82 Z1121 82),Z2200,Z3384,Z4112⟩⟩,⟨⟨Z310,Z1425,Z2474,Z3789⟩,⟨(R Z644 u29 29),(R u34 Z1803 34),(R u119 Z2742 119),(R Z3925 u76 76)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2031,Z2997,Z4024⟩,⟨Z1192,Z2250,Z3464,Z4136⟩⟩⟩,⟨⟨⟨⟨Z88,Z4162,Z88,Z88⟩,Z1235,Z2320,Z3613⟩,⟨Z395,(R u63 (R u31 Z1563 31) 63),(R u98 (R u82 Z2577 82) 98),Z3835⟩,⟨(R Z722 u94 94),Z1877,(R u127 (R u119 Z2840 119) 127),Z3957⟩,⟨(R u82 Z997 82),Z2096,(R (R Z3119 u123 123) u128 128),Z4046⟩⟩,⟨⟨Z159,(R u82 Z1329 82),Z2356,Z3686⟩,⟨Z512,(R u34 (R u1 Z1669 1) 34),Z2652,Z3873⟩,⟨Z789,(R u98 Z1932 98),(R u119 Z2888 119),(R Z3976 u79 79)⟩,⟨Z1072,(R u98 Z2152 98),Z3317,Z4078⟩⟩,⟨⟨Z249,Z1397,Z2377,Z3758⟩,⟨Z585,Z1779,Z2697,Z3909⟩,⟨(R u82 (R u65 Z862 65) 82),(R u119 Z1990 119),(R (R Z2964 u123 123) u125 125),Z4008⟩,⟨(R u31 Z1134 31),(R Z2220 u123 123),Z3399,Z4121⟩⟩,⟨⟨Z332,Z1438,(R (R Z2484 u111 111) u128 128),Z3800⟩,⟨(R u93 Z663 93),Z1824,Z2757,(R Z3931 u76 76)⟩,⟨Z948,Z2046,Z3010,Z4028⟩,⟨Z1203,Z2257,Z3491,Z4140⟩⟩⟩,⟨⟨⟨⟨Z113,Z4166,Z113,Z113⟩,(R u93 Z1268 93),(R Z2327 u125 125),Z3633⟩,⟨(R u1 Z424 1),Z1606,Z2594,Z3841⟩,⟨(R u31 Z741 31),Z1893,(R u127 (R u119 Z2847 119) 127),(R Z3962 u79 79)⟩,⟨(R u82 Z1009 82),(R Z2112 u97 97),Z3177,Z4065⟩⟩,⟨⟨(R u1 Z199 1),(R u31 Z1347 31),Z2362,Z3716⟩,⟨Z519,(R u98 Z1739 98),Z2656,Z3877⟩,⟨Z794,(R u98 Z1942 98),Z2920,(R Z3980 u79 79)⟩,⟨(R u18 Z1087 18),(R u98 Z2160 98),Z3325,Z4101⟩⟩,⟨⟨(R Z294 u66 66),Z1404,Z2381,Z3762⟩,⟨Z590,Z1789,(R (R Z2722 u55 55) u61 61),Z3915⟩,⟨(R u82 Z901 82),Z2018,Z2969,Z4014⟩,⟨(R u119 Z1162 119),Z2229,Z3439,Z4125⟩⟩,⟨⟨Z353,(R u93 Z1490 93),Z2499,Z3806⟩,⟨Z676,(R u98 Z1836 98),Z2783,(R Z3937 u76 76)⟩,⟨Z960,Z2055,Z3017,Z4032⟩,⟨Z1213,(R Z2272 u76 76),Z3498,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4155,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1222,Z2294,Z3534⟩,⟨Z369,(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z2537 u97 97),Z3827⟩,⟨Z694,Z1852,Z2795,Z3943⟩,⟨Z967,Z2067,(R (R Z3094 u59 59) u64 64),Z4039⟩⟩,⟨⟨(R u65 Z127 65),Z1285,Z2339,Z3661⟩,⟨(R u65 Z449 65),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2620 u55 55) u59 59),Z3860⟩,⟨Z780,Z1905,Z2859,(R Z3969 u79 79)⟩,⟨(R Z1044 u29 29),(R u34 Z2128 34),(R (R Z3200 u61 61) u64 64),Z4071⟩⟩,⟨⟨(R u65 Z226 65),Z1381,Z2368,Z3724⟩,⟨Z558,Z1751,Z2678,(R Z3897 u79 79)⟩,⟨Z823,Z1958,Z2946,Z3987⟩,⟨(R u82 Z1109 82),(R (R Z2193 u47 47) u59 59),Z3339,Z4108⟩⟩,⟨⟨Z307,Z1414,(R (R Z2460 u47 47) u64 64),Z3784⟩,⟨Z622,(R Z1796 u97 97),Z2733,(R Z3921 u76 76)⟩,⟨(R u82 Z910 82),Z2027,Z2992,Z4020⟩,⟨Z1182,Z2241,Z3460,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4159,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1226,(R (R Z2302 u47 47) u61 61),Z3601⟩,⟨Z378,(R Z1521 u29 29),(R u34 (R u18 Z2557 18) 34),Z3831⟩,⟨Z701,Z1866,Z2802,Z3951⟩,⟨(R u18 Z981 18),Z2089,Z3113,Z4043⟩⟩,⟨⟨Z139,(R u82 Z1316 82),Z2345,Z3682⟩,⟨Z471,(R u34 (R u1 Z1663 1) 34),(R u119 Z2633 119),Z3864⟩,⟨Z786,(R u34 Z1918 34),(R (R Z2881 u55 55) u64 64),(R Z3973 u79 79)⟩,⟨(R u93 Z1063 93),(R u98 Z2145 98),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4075⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1392 u95 95) u123 123),Z2374,Z3738⟩,⟨Z574,Z1765,Z2691,Z3903⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1983 u47 47) u55 55),(R (R Z2959 u123 123) u125 125),Z4000⟩,⟨(R Z1126 u94 94),Z2205,Z3392,Z4113⟩⟩,⟨⟨Z320,Z1427,Z2476,Z3791⟩,⟨(R u93 Z650 93),(R u34 Z1810 34),(R Z2751 u125 125),(R Z3928 u76 76)⟩,⟨Z917,Z2039,Z2998,Z4025⟩,⟨Z1198,Z2252,Z3467,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4163,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1256 u29 29),(R (R Z2323 u111 111) u125 125),Z3619⟩,⟨Z402,(R u63 (R u31 Z1571 31) 63),(R u98 (R u82 Z2583 82) 98),Z3837⟩,⟨(R Z723 u94 94),Z1880,(R u127 (R u119 Z2841 119) 127),Z3959⟩,⟨(R u82 Z998 82),Z2102,(R (R Z3120 u123 123) u128 128),Z4047⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1341,Z2357,Z3688⟩,⟨Z513,(R u34 (R Z1729 u2 2) 34),Z2653,Z3874⟩,⟨Z790,(R u98 Z1936 98),(R u119 Z2891 119),(R Z3977 u79 79)⟩,⟨Z1076,(R u98 Z2154 98),Z3318,Z4083⟩⟩,⟨⟨Z261,Z1400,Z2378,Z3759⟩,⟨Z586,Z1780,Z2699,Z3911⟩,⟨(R u82 (R u65 Z864 65) 82),(R u119 Z1996 119),Z2965,Z4010⟩,⟨(R u31 Z1146 31),(R (R Z2221 u111 111) u123 123),Z3434,Z4122⟩⟩,⟨⟨Z336,(R Z1441 u76 76),(R (R Z2485 u111 111) u128 128),Z3801⟩,⟨(R u93 Z664 93),(R u98 Z1826 98),Z2767,(R Z3933 u76 76)⟩,⟨Z949,Z2051,Z3013,Z4029⟩,⟨Z1210,Z2261,Z3493,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4167,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u93 Z1273 93),(R (R Z2328 u111 111) u125 125),Z3639⟩,⟨(R u65 Z440 65),(R u31 Z1611 31),Z2597,Z3848⟩,⟨(R Z746 u47 47),Z1898,(R u127 (R u119 Z2849 119) 127),(R Z3963 u79 79)⟩,⟨(R u82 Z1010 82),(R Z2114 u97 97),Z3196,Z4067⟩⟩,⟨⟨(R u1 Z207 1),(R Z1365 u59 59),Z2363,Z3718⟩,⟨Z520,(R u98 Z1740 98),Z2664,Z3878⟩,⟨Z795,(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61),Z3981⟩,⟨(R u18 Z1089 18),Z2166,Z3327,Z4103⟩⟩,⟨⟨(R Z295 u66 66),Z1407,Z2435,Z3763⟩,⟨Z591,Z1790,(R (R Z2724 u55 55) u61 61),Z3916⟩,⟨(R u82 Z902 82),Z2019,Z2972,Z4015⟩,⟨(R u119 Z1168 119),Z2230,Z3445,Z4128⟩⟩,⟨⟨Z356,(R (R (R u93 Z1494 93) u94 94) u95 95),Z2511,Z3809⟩,⟨Z681,(R u98 Z1837 98),Z2787,(R Z3938 u76 76)⟩,⟨Z961,Z2057,Z3071,Z4033⟩,⟨Z1214,(R Z2273 u76 76),Z3500,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1223,(R (R Z2297 u47 47) u61 61),Z3546⟩,⟨Z374,Z1516,(R Z2538 u97 97),Z3828⟩,⟨Z695,Z1855,Z2799,Z3944⟩,⟨Z970,Z2070,(R (R Z3096 u59 59) u64 64),Z4040⟩⟩,⟨⟨(R u65 Z128 65),Z1288,Z2341,Z3670⟩,⟨(R u65 Z450 65),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2623,Z3861⟩,⟨Z782,(R u34 Z1910 34),Z2872,(R Z3970 u79 79)⟩,⟨(R u93 Z1051 93),(R u34 Z2131 34),(R (R Z3201 u61 61) u64 64),Z4072⟩⟩,⟨⟨(R u65 Z227 65),(R Z1388 u95 95),Z2369,Z3733⟩,⟨(R (R Z559 u76 76) u79 79),Z1752,Z2681,Z3899⟩,⟨(R (R Z825 u76 76) u79 79),Z1959,Z2947,Z3988⟩,⟨(R u82 Z1114 82),(R (R Z2195 u47 47) u59 59),Z3341,Z4110⟩⟩,⟨⟨Z308,Z1421,(R Z2461 u64 64),Z3786⟩,⟨Z625,Z1799,(R u119 Z2738 119),(R Z3922 u76 76)⟩,⟨(R u82 Z912 82),Z2028,Z2994,Z4022⟩,⟨Z1189,Z2242,Z3462,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4160,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1227,Z2309,Z3602⟩,⟨Z379,(R u63 (R u31 Z1560 31) 63),(R u34 (R u18 Z2560 18) 34),Z3832⟩,⟨Z706,Z1868,(R u127 (R u119 Z2834 119) 127),Z3952⟩,⟨(R u18 Z983 18),Z2091,Z3117,Z4044⟩⟩,⟨⟨Z146,(R u82 Z1322 82),Z2348,Z3683⟩,⟨Z472,(R u34 (R u1 Z1666 1) 34),(R Z2644 u123 123),Z3866⟩,⟨Z787,(R u34 Z1924 34),(R (R Z2883 u55 55) u64 64),(R Z3974 u79 79)⟩,⟨(R u93 Z1064 93),(R u98 Z2148 98),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4076⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1393 u95 95) u123 123),Z2375,Z3739⟩,⟨Z580,Z1770,Z2693,Z3906⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1984 u47 47) u55 55),(R (R Z2960 u123 123) u125 125),Z4004⟩,⟨Z1129,(R (R Z2217 u111 111) u123 123),Z3395,Z4115⟩⟩,⟨⟨Z326,Z1429,Z2479,Z3794⟩,⟨(R u93 Z652 93),(R u34 Z1813 34),Z2753,(R Z3929 u76 76)⟩,⟨Z938,Z2042,Z3003,Z4026⟩,⟨Z1201,Z2254,Z3488,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4164,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u93 Z1262 93),(R (R Z2325 u111 111) u125 125),Z3620⟩,⟨(R u1 Z417 1),(R u63 (R u31 Z1572 31) 63),(R u98 (R u82 Z2586 82) 98),Z3839⟩,⟨(R u31 Z736 31),Z1886,(R u127 (R u119 Z2843 119) 127),Z3960⟩,⟨(R u82 Z1000 82),Z2106,(R (R Z3122 u123 123) u128 128),Z4048⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R u31 Z1342 31),Z2358,Z3706⟩,⟨Z517,(R u98 Z1735 98),Z2654,Z3875⟩,⟨Z792,(R u98 Z1937 98),(R Z2911 u128 128),(R Z3978 u79 79)⟩,⟨(R u18 Z1077 18),(R u98 Z2157 98),Z3319,Z4097⟩⟩,⟨⟨Z262,Z1401,Z2379,Z3760⟩,⟨Z587,Z1781,Z2700,Z3912⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2006 u111 111),Z2966,Z4011⟩,⟨Z1156,(R (R Z2222 u111 111) u123 123),Z3436,Z4123⟩⟩,⟨⟨Z345,(R Z1444 u76 76),(R (R Z2486 u111 111) u128 128),Z3803⟩,⟨(R Z666 u79 79),(R u98 Z1827 98),Z2768,(R Z3934 u76 76)⟩,⟨Z951,Z2052,Z3015,Z4030⟩,⟨Z1211,Z2266,Z3495,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u93 Z1274 93),Z2329,Z3641⟩,⟨(R u65 Z443 65),(R Z1632 u64 64),(R (R Z2615 u55 55) u59 59),Z3854⟩,⟨Z777,(R Z1900 u97 97),(R u127 (R u119 Z2850 119) 127),(R Z3964 u79 79)⟩,⟨(R u82 Z1011 82),(R Z2115 u97 97),Z3197,Z4068⟩⟩,⟨⟨(R u1 Z212 1),Z1369,Z2364,Z3719⟩,⟨Z522,(R u98 Z1742 98),Z2665,Z3879⟩,⟨Z796,(R u98 Z1944 98),(R (R Z2934 u59 59) u61 61),Z3982⟩,⟨(R u18 Z1093 18),Z2170,Z3328,Z4104⟩⟩,⟨⟨(R Z296 u66 66),Z1410,(R (R Z2456 u47 47) u64 64),Z3764⟩,⟨Z618,Z1792,(R (R Z2726 u55 55) u61 61),Z3917⟩,⟨(R u82 Z903 82),Z2020,Z2977,Z4016⟩,⟨(R u119 Z1171 119),Z2233,Z3446,Z4129⟩⟩,⟨⟨Z359,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2512,Z3810⟩,⟨Z687,(R u98 Z1839 98),Z2788,(R Z3939 u76 76)⟩,⟨Z963,Z2060,Z3085,Z4035⟩,⟨Z1215,(R Z2274 u76 76),Z3517,Z4152⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
