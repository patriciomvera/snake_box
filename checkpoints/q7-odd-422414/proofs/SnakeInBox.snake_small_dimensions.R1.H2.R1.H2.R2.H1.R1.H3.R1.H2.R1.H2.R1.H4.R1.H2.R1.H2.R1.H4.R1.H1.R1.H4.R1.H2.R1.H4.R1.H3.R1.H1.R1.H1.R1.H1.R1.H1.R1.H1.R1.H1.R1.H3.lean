import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1615831 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 134156727763122) (lf 141838208024582) (lf 141838208024582)) (node (lf 123708011454609) (lf 83572547584016) (lf 123708011454609) (lf 123708011454609)) (lf 12550815898) (lf 190221686292506)) (node (node (lf 13624270987) (lf 136905573990584) (lf 13624270987) (lf 13624270987)) (node (lf 15637881001) (lf 133051108442136) (lf 15637881001) (lf 15637881001)) (lf 1035945575865450695) (lf 15101206689)) (node (node (lf 14161436819) (lf 794689) (lf 14161436819) (lf 14161436819)) (node (lf 96218677297294) (lf 1884262) (lf 96218677297294) (lf 96218677297294)) (lf 1504246261309063182) (lf 136904835915945)) (node (node (lf 1288047087359016974) (lf 3391835) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 102266662445202) (lf 133055269191766) (lf 102266662445202) (lf 102266662445202)) (lf 16443449557) (lf 132507057627309))) (node (node (node (lf 9799024774) (lf 136905641320629) (lf 9799024774) (lf 9799024774)) (node (lf 1482925) (lf 113259361976336) (lf 1482925) (lf 1482925)) (lf 12953518240) (lf 8389369885)) (node (node (lf 5301739535) (lf 16980541676) (lf 5301739535) (lf 5301739535)) (node (lf 129205167038635) (lf 105563585773596) (lf 129205167038635) (lf 129205167038635)) (lf 1663051) (lf 133606435250403)) (node (node (lf 117657945956498) (lf 3408159) (lf 117657945956498) (lf 117657945956498)) (node (lf 106114751783081) (lf 2031736) (lf 106114751783081) (lf 106114751783081)) (lf 62127843434513) (lf 1630362445917274154)) (node (node (lf 157231907782670) (lf 3539291) (lf 157231907782670) (lf 157231907782670)) (node (lf 12416622741) (lf 136354877866086) (lf 12416622741) (lf 12416622741)) (lf 1540279456911474710) (lf 13577312604388730732592))) (node (node (node (lf 13356032135) (lf 139104933028021) (lf 13356032135) (lf 13356032135)) (node (lf 126455515512999) (lf 136349106503696) (lf 126455515512999) (lf 126455515512999)) (lf 1679561) (lf 1135028616360984732)) (node (node (lf 113811198713999) (lf 1024113) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686315) (lf 133051376877596) (lf 11879686315) (lf 11879686315)) (lf 129206375243915) (lf 1612345848116297798)) (node (node (lf 1269787) (lf 3457327) (lf 1269787) (lf 1269787)) (node (lf 106114751766673) (lf 133053390143546) (lf 106114751766673) (lf 106114751766673)) (lf 132506252353737) (lf 1941613)) (node (node (lf 4362346525) (lf 3391851) (lf 4362346525) (lf 4362346525)) (node (lf 136902151184565) (lf 133057014022256) (lf 136902151184565) (lf 136902151184565)) (lf 66526426882073) (lf 132506990739664))) (node (node (node (lf 10403029131) (lf 136905641238745) (lf 10403029131) (lf 10403029131)) (node (lf 15637749927) (lf 102264782405656) (lf 15637749927) (lf 15637749927)) (lf 1630279) (lf 15101305041)) (node (node (lf 1187857) (lf 991329) (lf 1187857) (lf 1187857)) (node (lf 1360113478899384334) (lf 1572928) (lf 1360113478899384334) (lf 1360113478899384334)) (lf 15906513101) (lf 127008761233574)) (node (node (lf 483355) (lf 3457359) (lf 483355) (lf 483355)) (node (lf 132504104607889) (lf 126456722931776) (lf 132504104607889) (lf 132504104607889)) (lf 5839151123) (lf 139104127639757)) (node (node (lf 106113677893785) (lf 3424627) (lf 106113677893785) (lf 106113677893785)) (lf 136901614182553) (lf 136904298930377) (lf 1990771)))) (node (node (node (node (lf 1138823) (lf 2007157) (lf 1138823) (lf 1138823)) (node (lf 1008894837687255184) (lf 85771570872336) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 12550750362) (lf 190221686226970)) (node (node (lf 11476885643) (lf 136904768684216) (lf 11476885643) (lf 11476885643)) (node (lf 1400875) (lf 136349643374616) (lf 1400875) (lf 1400875)) (lf 1035945575865442438) (lf 1013430876934635680)) (node (node (lf 7748434236364146507923) (lf 3162371) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 1917034) (lf 1450033) (lf 1450033)) (lf 1504246261309030414) (lf 136905372803273)) (node (node (lf 157232310468630) (lf 3440987) (lf 157232310468630) (lf 157232310468630)) (node (lf 133052988022930) (lf 138552827412566) (lf 133052988022930) (lf 133052988022930)) (lf 16443482325) (lf 139104127393965))) (node (node (node (lf 9597689991) (lf 139104664576213) (lf 9597689991) (lf 9597689991)) (node (lf 12081004712) (lf 126453501706256) (lf 12081004712) (lf 12081004712)) (lf 12953452704) (lf 139103322218709)) (node (node (lf 43433863553039) (lf 16980541660) (lf 43433863553039) (lf 43433863553039)) (node (lf 129205167055019) (lf 113260167282716) (lf 129205167055019) (lf 129205167055019)) (lf 5302231115) (lf 15705358563)) (node (node (lf 117657945956486) (lf 3440927) (lf 117657945956486) (lf 117657945956486)) (node (lf 97318524493969) (lf 2064508) (lf 97318524493969) (lf 97318524493969)) (lf 132506252353743) (lf 129758144512170)) (node (node (lf 1318945) (lf 3514795) (lf 1318945) (lf 1318945)) (node (lf 16443187381) (lf 138553901154406) (lf 16443187381) (lf 16443187381)) (lf 1540279456911376406) (lf 132507057856721))) (node (node (node (lf 7305658333200028598407) (lf 136905641074869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 126455112851590) (lf 85772107743256) (lf 126455112851590) (lf 126455112851590)) (lf 1745097) (lf 1843415)) (node (node (lf 927820697673220230) (lf 1024097) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 15906218155) (lf 136349911810076) (lf 15906218155) (lf 15906218155)) (lf 113263389532298) (lf 127558852821190)) (node (node (lf 3959660571) (lf 3522863) (lf 3959660571) (lf 3959660571)) (node (lf 132504104607917) (lf 136351925076026) (lf 132504104607917) (lf 132504104607917)) (lf 1728595) (lf 139104396091627)) (node (node (lf 2214797329) (lf 3457393) (lf 2214797329) (lf 2214797329)) (node (lf 106115288604825) (lf 136355548954736) (lf 106115288604825) (lf 106115288604825)) (lf 136904298930391) (lf 132506990739632))) (node (node (node (lf 11476770955) (lf 136905641238713) (lf 11476770955) (lf 11476770955)) (node (lf 12416589993) (lf 113259898847256) (lf 12416589993) (lf 12416589993)) (lf 47834058006599) (lf 15101304993)) (node (node (lf 10134659219) (lf 991297) (lf 10134659219) (lf 10134659219)) (node (lf 96768768688294) (lf 1687630) (lf 96768768688294) (lf 96768768688294)) (lf 15906611405) (lf 1908841)) (node (node (lf 85772310036618) (lf 3424599) (lf 85772310036618) (lf 85772310036618)) (node (lf 8855234388183685070992) (lf 117661569302606) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 133055269994707) (lf 139104127639725)) (node (node (lf 106113677893777) (lf 3449251) (lf 106113677893777) (lf 106113677893777)) (lf 864792845361676440) (lf 123709622395033) (lf 1666395641519816786)))) (node (node (node (node (lf 1204359) (lf 139104933028083) (lf 1204359) (lf 1204359)) (node (lf 1417385) (lf 1179664) (lf 1417385) (lf 1417385)) (lf 106115288670369) (lf 190221015138330)) (node (node (lf 918828891648401546) (lf 139104664527069) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 58827831894059) (lf 1277980) (lf 58827831894059) (lf 58827831894059)) (lf 15638012103) (lf 1859683)) (node (node (lf 954862087519248530) (lf 3482023) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 62125695688721) (lf 1966192) (lf 62125695688721) (lf 62125695688721)) (lf 1504245711217672206) (lf 136905372803241)) (node (node (lf 157232310468622) (lf 3473755) (lf 157232310468622) (lf 157232310468622)) (node (lf 12416622771) (lf 131956831289446) (lf 12416622771) (lf 12416622771)) (lf 1761367) (lf 1080994218401956012))) (node (node (node (lf 11208351879) (lf 139104664576181) (lf 11208351879) (lf 11208351879)) (node (lf 127005338443943) (lf 131951059927056) (lf 127005338443943) (lf 127005338443943)) (lf 106115221553312) (lf 139103322218701)) (node (node (lf 5301985295) (lf 16980476124) (lf 5301985295) (lf 5301985295)) (node (lf 1053937981860438154) (lf 126454307012636) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 7181295691) (lf 16242229475)) (node (node (lf 7969822190145161576584) (lf 3473695) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106114751783057) (lf 126456320278586) (lf 106114751783057) (lf 106114751783057)) (lf 132505178595473) (lf 129758144315562)) (node (node (lf 2214830105) (lf 3457383) (lf 2214830105) (lf 2214830105)) (node (lf 16443154581) (lf 131957099724906) (lf 16443154581) (lf 16443154581)) (lf 1540278906820018198) (lf 132507057856689))) (node (node (node (lf 110512261243017) (lf 1117027414004367540) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879653543) (lf 95667712540696) (lf 11879653543) (lf 11879653543)) (lf 1745101) (lf 1843407)) (node (node (lf 927837190414786698) (lf 1024065) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 15906250925) (lf 1425454) (lf 15906250925) (lf 15906250925)) (lf 15906480331) (lf 127558852821158)) (node (node (lf 237595) (lf 3178821) (lf 237595) (lf 237595)) (node (lf 106114751733905) (lf 113262583201856) (lf 106114751733905) (lf 106114751733905)) (lf 5839167571) (lf 132507057873101)) (node (node (lf 4362346521) (lf 3482023) (lf 4362346521) (lf 4362346521)) (node (lf 136902151184553) (lf 136355683172466) (lf 136902151184553) (lf 136902151184553)) (lf 136904298930389) (lf 132506990543024))) (node (node (node (lf 10403045515) (lf 136905574121688) (lf 10403045515) (lf 10403045515)) (node (lf 15637815465) (lf 126454038577176) (lf 15637815465) (lf 15637815465)) (lf 56630687948871) (lf 15101272273)) (node (node (lf 12013756563) (lf 925793) (lf 12013756563) (lf 12013756563)) (node (lf 96768768688270) (lf 1753174) (lf 96768768688270) (lf 96768768688270)) (lf 15906480269) (lf 136905372803303)) (node (node (lf 990879889489084564) (lf 3473751) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 133603213615283) (lf 133054732320846) (lf 133603213615283) (lf 133603213615283)) (lf 117661972979858) (lf 139104396091597)) (node (node (lf 123708011454621) (lf 3187075) (lf 123708011454621) (lf 123708011454621)) (lf 1116994424494424216) (lf 136904298930329) (lf 134156727894226)))) (node (node (node (node (lf 1204363) (lf 136905641320661) (lf 1204363) (lf 1204363)) (node (lf 1482921) (lf 105562780467216) (lf 1482921) (lf 1482921)) (lf 12953518256) (lf 1810525)) (node (node (lf 3154255887) (lf 139104597410012) (lf 3154255887) (lf 3154255887)) (node (lf 129204361732267) (lf 102265050841116) (lf 129204361732267) (lf 129204361732267)) (lf 8560262142083443769480) (lf 63229100089443)) (node (node (lf 5838675991) (lf 3547567) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783085) (lf 1982578) (lf 106114751783085) (lf 106114751783085)) (lf 1712209) (lf 132506789159081)) (node (node (lf 157232310435854) (lf 3490139) (lf 157232310435854) (lf 157232310435854)) (node (lf 16443154611) (lf 133056342933606) (lf 16443154611) (lf 16443154611)) (lf 1540279456911474758) (lf 1135037413930401964))) (node (node (node (lf 13355835527) (lf 139104933028053) (lf 13355835527) (lf 13355835527)) (node (lf 95668787273862) (lf 133050571571216) (lf 95668787273862) (lf 95668787273862)) (lf 178126521466952) (lf 139103322218653)) (node (node (lf 96216999387275) (lf 1024121) (lf 96216999387275) (lf 96216999387275)) (node (lf 1053944578930204810) (lf 131951865233436) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 5302214667) (lf 57731273252903)) (node (node (lf 7969822190145161560200) (lf 3522847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132504104607919) (lf 131953878499386) (lf 132504104607919) (lf 132504104607919)) (lf 132506252353741) (lf 129207784521898)) (node (node (lf 2214830097) (lf 3506535) (lf 2214830097) (lf 2214830097)) (node (lf 106115288703129) (lf 136355146301546) (lf 106115288703129) (lf 106115288703129)) (lf 1777753) (lf 132506789224625))) (node (node (node (lf 900812294652559497) (lf 1135041812513849524) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416524455) (lf 1245208) (lf 12416524455) (lf 12416524455)) (lf 14228750536) (lf 15101305049)) (node (node (lf 927837190414786694) (lf 991345) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1360113478899417102) (lf 1523770) (lf 1360113478899417102) (lf 1360113478899417102)) (lf 14832771277) (lf 127558852591782)) (node (node (lf 3959660571) (lf 3408207) (lf 3959660571) (lf 3959660571)) (node (lf 132504104607913) (lf 117660629778496) (lf 132504104607913) (lf 132504104607913)) (lf 7718232147) (lf 132507057873069)) (node (node (lf 4362346513) (lf 3391859) (lf 4362346513) (lf 4362346513)) (lf 136902151184537) (lf 123709622493337) (lf 132506722107568))) (node (node (node (lf 11476787339) (lf 136905574121656) (lf 11476787339) (lf 11476787339)) (node (lf 12416524425) (lf 131951596797976) (lf 12416524425) (lf 12416524425)) (lf 47834057990151) (lf 15101272225)) (node (node (lf 14161240211) (lf 925761) (lf 14161240211) (lf 14161240211)) (node (lf 96768768655502) (lf 1835104) (lf 96768768655502) (lf 96768768655502)) (lf 8707854109071898132620) (lf 136904835915977)) (node (node (lf 990879889489035404) (lf 3539287) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 133602810945683) (lf 138552290541646) (lf 133602810945683) (lf 133602810945683)) (lf 14832804051) (lf 139104396091565)) (node (node (lf 123708011454617) (lf 3416479) (lf 123708011454617) (lf 123708011454617)) (lf 12550815914) (lf 190221686292554) (lf 134156727894194)))))
set_option maxRecDepth 65536 in
private def p1615831 : Prog := (q (q (q (q (q (q (q (q (w 0x9b217bc05900c5 0x91c127426d848a 0x30605580c0849f 0xbe612882750499) (w 0x39407042fb80ca 0xbf6077808a81c3 0x22a17fc1c30439 0x9d412c430181e6)) (q (w 0x1f40c7805e84b3 0x6340c5811684eb 0x8b405a810a8607 0xbf607982fc860b) (w 0x96a128c24504a1 0x5ac125825b84f6 0x91e123825282d7 0x22a129c0c70215))) (q (q (w 0x65415d43078192 0x40401180fe8613 0xc2e06781068047 0x932186c27f04c1) (w 0xc460a1830f84b2 0x8e61648239057d 0xae2136c26d04b9 0x42a120c2bf0482)) (q (w 0xbe4033431381a6 0x916122827285f3 0x9ce042808901f9 0x3fc081803d01c5) (w 0x9e613d827881c7 0x7dc0f9813903cd 0x9ee072810083cf 0x90a18ac0b10115)))) (q (q (q (w 0x9fc13b424384fa 0x9f606b810684ef 0x8600f8021039d 0x9c2052c0a50391) (w 0x5e408b41c984fe 0xc5e07280fa84e3 0x95218cc09d0445 0x608780010486)) (q (w 0x3ac087c09b0115 0x42404d80fc8487 0x54408b42558216 0xc6e0b181fc82a3) (w 0xc7610e80a10441 0x92218fc04700c5 0x4bc000427f84fe 0x1e408440018256))) (q (q (w 0x4ae13f826080f3 0x4be0bd8177022d 0x5420bbc17504e1 0x1540c1414f829e) (w 0x39c07f4151825a 0x986029806282f7 0x9c6140806f0525 0x8720b5c16b00c5)) (q (w 0x1fc08441eb83d6 0xa060de821c84ff 0x422149c205044d 0x5540004321833e) (w 0x9ac133400182b2 0x5660de81f082ab 0x99e014831100c9 0x95a135c26d0361))))) (q (q (q (q (w 0x4ec0fa4257861a 0x34c06b808a84db 0xc6e0af831a8647 0xa02192c30f00c9) (w 0x6240a84327840e 0xca6020815c82a3 0xa40a483250281 0xcae02a831e864b)) (q (w 0xc9a196c1dd0459 0x554137432782ea 0x4b408e81b102fe 0x3c407a808a82ab) (w 0x42c121822a8363 0x80c0fd42438212 0x1cc18f426f834a 0x1540c48180865f))) (q (q (w 0x6e409281b48313 0x46008808e824b 0x134027803b0089 0x11618781408077) (w 0x460da80110365 0x7c2026c1c3022d 0x76c116404f83aa 0x6d6108822a811f)) (q (w 0x13a0dcc2110115 0x51c0fa404f829e 0x76e1028228828f 0xa4a108c1df0451) (w 0x7fa198c11703ba 0x882194c1fd0652 0x82404542138426 0x45608a81e48667)))) (q (q (q (w 0x8aa19ac15702d1 0x77c0d84337841a 0xcee08282228673 0x7c219ec0f50445) (w 0x89e0ee82270432 0x87c0b0c161042d 0x354068808a842f 0x15e02b8180867f)) (q (w 0x5da1a0c1a9039d 0x4ca027c175009e 0x4ce0e781cb026a 0x8b209ac0d10215) (w 0x26404941cf816a 0xd0e04680ba8133 0xf6081803d01fd 0x41a1a2c05500c9))) (q (q (w 0x78c116434781a6 0xd260e181f083c7 0xa221a5c14904cd 0x502013c02d004e) (w 0x2212bc18304ae 0x2ec006801d007a 0x85201ec103017a 0x58e116822902c6)) (q (w 0xa2616c811d05ad 0xd3604d80970175 0x2fa1a7c14f03ed 0x3c40454351812e) (w 0xd5604d831486a7 0x4ca09dc13b03c9 0x44c0c841338156 0x3d408641118222)))))) (q (q (q (q (q (w 0x8a409d822a8323 0xd5e059808a8277 0xd3405f801f015d 0x7e04d8097010a) (w 0x7ca057c1d30459 0x4b40c141d3837a 0xd360df81168307 0xd661648171052d)) (q (w 0x9fa0f3c1c503cd 0x14c152435b81ee 0xcae036832a80a7 0xda0f3c08503cd) (w 0x12a01ac0350006 0x79201bc049000a 0x9cc08340498166 0xb7c08e82ea8097))) (q (q (w 0x616096818484e7 0x116030812d0089 0x20a030c12d0585 0x40a041c14d0296) (w 0x77c116401d803a 0xa3c0a482dc8297 0xd760cf8220829b 0x8521afc1710669)) (q (w 0x45609d8163022a 0x88a09dc15702a9 0x3d40e0821f02c2 0x3cc03f810c82ab) (w 0xd4c07a821e821b 0x69c09d4161843e 0x8a40f6821e8277 0x34c13e81b9020e)))) (q (q (q (w 0x69e19c8163820e 0x8420dcc1b102c5 0x34c0b181f30436 0x920b1c1a70372) (w 0x6602f805d0032 0xaf2012c055054d 0xcf202ec297008e 0x334085405f8382)) (q (w 0x50a0d3c081019b 0x49408b41b9823a 0x7060de821e824b 0x620f6c17d0441) (w 0x3c4110401981d2 0x3404c40e98412 0x8460e1834e8133 0x9fa10ac2050455))) (q (q (w 0x3c408440ef81de 0x6a41058124843f 0x6a607b81ec824b 0x7b605880b50399) (w 0x7d40fb81e10099 0x4960ec8124809b 0x2920e3c1c7022d 0x8cc16540a5825a)) (q (w 0xb4033427d857e 0x8c0564339808e 0x1402d40ad81fe 0x71411140038006) (w 0x82411040f981f2 0x7fc02080e086a7 0x58c162404183fa 0xafc1208239047a))))) (q (q (q (q (w 0xb2c0a882a481c3 0x54618682bb0586 0xc92070c0e104f9 0xada0ffc12d00aa) (w 0xbec05b405380a6 0x404011805a847b 0x20e04181f480b7 0x55217dc02d0689)) (q (w 0x44c1084155810e 0x7fe03781fe8227 0xa0a108c04704c1 0x1b4130434580e6) (w 0x9c4036834484c3 0xd160a481b884e3 0xac2022c0550089 0x8aa150c2a100da))) (q (q (w 0xa2416a42b181ce 0xb2c11882c48513 0x1dc03882828463 0x4ac02c818080e3) (w 0x824140407785ee 0x60e09581828507 0x22a09bc13704d9 0x9b6069810506a6)) (q (w 0xb5607a83190321 0xbb6177823705d9 0xb96174823705c9 0xba611b81490521) (w 0xa6a03dc07b0199 0xaaa14dc2ab00da 0x60c03242ab8312 0xbbe17d82ac8307)))) (q (q (q (w 0xa12001c0030201 0x50a17dc2c50696 0x3741834143805a 0xf605580ff007a) (w 0xcf206ec22702ed 0x3c41094227838a 0x3d410b82268427 0x85e0b18087038a)) (q (w 0x7dc0b0809b062d 0x7540d581bd0382 0x8d416541c183c2 0x5e419883078572) (w 0x4fc00d81cc862f 0xdc00980090262 0x22c06f8091006a 0x36406780d3002e))) (q (q (w 0x7140ca8121062e 0x7d40ac81f10356 0x7f40a781770382 0x5f40bc81730402) (w 0xa2c03983388027 0x4a40a2811d053a 0x2dc05182bb039a 0x974123824f04b2)) (q (w 0xaf4013816904be 0x36406782b500ba 0x30c0be817302de 0xb8c11a82d6802f) (w 0xd613581668037 0xb62039c27305d6 0x1cc11a8289006a 0x6ec0fa80170036))))))) (q (q (q (q (q (q (w 0x6ac027819503aa 0x53c0d2817302de 0x584183401782ee 0x5c0ac81bd03c2) (w 0x5e4198814f02ee 0x5cc194801302a6 0x22c06b83068027 0x5dc1a781f103c2)) (q (w 0x8240bc8331029e 0x68a009c0130432 0x70c19d4017829e 0x9b40fa401b8226) (w 0x53c00d811703aa 0x13200bc227002e 0xccc194401b81a6 0x6ac141808a806b))) (q (q (w 0x53c0c9801b006a 0xd60d083128037 0x4c00b82270035 0x81417f8330802f) (w 0x88c104810e8037 0xd240e180b5043a 0x6c183404d8226 0x922009c013002e)) (q (w 0x40c028806302a2 0x22c0eb81ab0082 0x1f402e81f506ae 0xc1c10981a9020a) (w 0xc9c0d1806b042a 0x64c1038221063a 0x5e0098175032a 0x8740f781a10215)))) (q (q (q (w 0x4c0ba8207002e 0x5c0f58293060e 0xb1c0098175040e 0x3c00581268027) (w 0xc0c0bb804c8017 0x5e0c5818d029e 0x6e10e81c30605 0x22c020c07d0625)) (q (w 0x87410482270222 0x4c00b83070386 0x6640fa404d858e 0xc9c18d81ab03ae) (w 0x89c074808b01a6 0x4c1638017060e 0x22c0698137022e 0xc1c074804d044e))) (q (q (w 0x65c1638013002e 0x9640a040138026 0x5e033824d0576 0x22a026c30f00cd) (w 0xd3c0bb8213006a 0x5540e981f70272 0x7d201ac163037a 0x13e059810b0342)) (q (w 0x13c039c1b10615 0xd4049800d017a 0xc2a006c16303ce 0x2ec027808b01e2) (w 0x360b181e7001a 0x7cc05d80990179 0x3403981d7014e 0x3600981f9006a))))) (q (q (q (q (w 0xb6c16f81570555 0x36067800c806b 0x9603182f70049 0x464140826f0365) (w 0x96c19a816d02de 0x94124824b04ee 0x1fc0b281bd00ba 0x4c0ab806b00fa)) (q (w 0x4740c482ac809f 0x55c0b2803504e6 0xc3412d816d032a 0x13c01282490496) (w 0x1f4009816302ae 0x1fc0b2805d00d6 0x13e0c982bc806b 0x18415d4035806a))) (q (q (w 0x28c11e4017802e 0x65415a802701fe 0x3b40ad804300a2 0xdc03582210426) (w 0x41c061819300fe 0x4c0fc82170116 0x67c0408035068e 0xdc0118008806f)) (q (w 0xd403e8003006a 0x22c073835c8007 0x7e410b83470006 0xbe405b40038026) (w 0x51c02e80168047 0xd5c0548083004e 0x414071806b0116 0xad400180f501e2)))) (q (q (q (w 0xd40c9808100fa 0x3403f801303f2 0xa402681b88007 0xbc416e82e7029a) (w 0x19a006c28f05c2 0x26c1a740138052 0x3ac0b1820f01f6 0x5e0e2821d0446)) (q (w 0x5c0cb819d01b9 0x5c0be80f8802f 0xd611d82c8802f 0xc0a01bc1b50115) (w 0x10e11681990692 0x5dc01b82250035 0x10c0ee81df002e 0xb1415c8241006a))) (q (q (w 0x5e18382b9047e 0x4e01483110025 0x9640b480010281 0x93408f811b04b6) (w 0xa403380130496 0x4e040810a8003 0x6e0b8804702d1 0x88a01ac075063d)) (q (w 0x1f418240438642 0xf4071404d831e 0x8ac04780ab02f6 0xfe01f815c807b) (w 0x104084801904a9 0x57c01f401980fa 0xb0c0ab8184807f 0x422020c2c70576)))))) (q (q (q (q (q (w 0xb2a030c10b06aa 0xd6c00b406782c6 0x1d6084801680e7 0x2ac05e80950181) (w 0x8ac0bd80e28107 0xd0c0d681328123 0x2ac0658031005e 0x274021402f8106)) (q (w 0x6340f14031820e 0x24e04480e28087 0x79204cc1c7069d 0xa1a024c0490126) (w 0x1c603882a900de 0x842001c003002d 0xfc10040a780da 0xb1201fc1010456))) (q (q (w 0x8dc14640a985d2 0x11c00040b38522 0x8dc059829f02e2 0xacc11b82ae8003) (w 0x7a40d782e4808f 0x7341a080b903a2 0x4a4051824504a2 0xc94133823d049a)) (q (w 0x196062814900ca 0x2de167823705a5 0x22a010c0210105 0x8409940b98562) (w 0x1400380328043 0x1e0308102800b 0xea019c0a103ed 0x8dc1644015802a)))) (q (q (q (w 0x4ac195403b858a 0x4bc00a83028177 0x62c0c7808701e6 0x1bc0234015831a) (w 0x1c408480f7050a 0xb0a038c18f04e2 0xb14152828503fe 0x8a410d8074817b)) (q (w 0x6340c5834c80eb 0xbbc15a40c1839e 0x1d40358017018e 0x4ec0bf8269049e) (w 0x6ec0c78309025a 0x2d40e781870182 0xb1a03ac2c302ae 0x1d4060c0b503b6))) (q (q (w 0x6b40e5404f809e 0x2c40278303037e 0x13e0e780b503b6 0x9e40fd81a50021) (w 0x460ab805704c6 0xb14142802b0689 0x15c13282590582 0x65415d801102ae)) (q (w 0xad410e8203054a 0x73c0c78187010a 0x31c0688163009e 0x24a008c0170182) (w 0xadc05a81db0162 0x460c982bd0022 0x40a015c07f0609 0x164153827b062a))))) (q (q (q (q (w 0x13e04d805100aa 0x22c09a83130165 0x4a40f682ec80af 0x42c01382570306) (w 0xc4c15a83090152 0x15c01c808b04a6 0x3bc0c3819500e6 0xe60cd8017002a)) (q (w 0xe4028800700a5 0x5c077819b031e 0x3bc00a808a800f 0x1c200ac19b002e) (w 0x1c00a81350626 0x952003c0170336 0x46044810b0022 0xa6c01680cd0529))) (q (q (w 0x18c034801b04e2 0x9a4131824f04b6 0x17415e81870302 0x64c0c7819b000e) (w 0x55c1634015832a 0xb240c982bd002a 0x42c084804f01e2 0x1da00dc18f0336)) (q (w 0xacc15182d300da 0x80401f8153002a 0x1740c3804f0036 0x394085818f000e) (w 0x66c08480f101d6 0xb5412a40158326 0x1c00880150116 0x1e00b819b032e)))) (q (q (q (w 0x46064801f020d 0x8b401580b50095 0x2941764015800e 0x4600882b5016e) (w 0x2fc15a80a90285 0x49c08c81230016 0x440ec8125022e 0x93418481c904b2)) (q (w 0x28401281f70492 0x2040cf809f012e 0x41c02e806b0342 0x82c0ca810d0216) (w 0x54045822d03a2 0x5c19b8193040a 0x35c01d400b800e 0xcdc00a808b0016))) (q (q (w 0x2e00b8205000e 0xb94008c11d05f5 0x1c005822a8037 0x96c1af82c88017) (w 0x984163801f8496 0x2c15e8297054a 0x58c086819300ba 0xb32012c2b7002e)) (q (w 0x5b40b7811d00be 0x92c12d80b7066a 0xb44153832b02ae 0x17415e800b0532) (w 0x5c08683090326 0x441604039804a 0x1ac040819f00be 0x64c02982bd0322)))))))) (q (q (q (q (q (w 0x7c05382a48023 0x43402e82bd0022 0x17c00640118326 0xbd40c88081033e) (w 0x65415082f1046e 0x7e0c9810d00ba 0xe400f8011052d 0x5c0868309004a)) (q (w 0x4640a140118016 0x6e00d80a9036e 0xcd408c81b70019 0x6c111816f02d6) (w 0x92c12d82bd032a 0x174034824d04b2 0x9c4184802d0326 0x27415a827f00a6))) (q (q (w 0x35406b80950136 0x2c00b80110192 0x3bc015808a801b 0x460068017000e) (w 0xa5c15280bb0081 0x14c0c982bd032a 0xda00dc0110016 0x96c0b48359011e)) (q (w 0xa9419581570496 0x1c00d8297058e 0x174006800b057a 0x102005c0110326) (w 0xc340c982bd032a 0x1f4121400d8492 0x3404780170023 0x3602c800b000e)))) (q (q (q (w 0x8ac07581090571 0xc1400b401b8116 0x42c19f8284803f 0x7c00d80870572) (w 0xd4031832f00d6 0xaf4003800d00b2 0x64c02e82970326 0x1f410a8254801b)) (q (w 0x2c00b8007066e 0xc02006c2b7001a 0x3403c804d01de 0xc2005c0170016) (w 0x6d4045801701ea 0x74004400d800e 0xd0c04e81b7001e 0x20c0d68005011a))) (q (q (w 0x26055802f0042 0x3e00580070121 0x8c00080c505e5 0x17401380b30152) (w 0xad4035807f0102 0x28c00b8061057a 0x6540458009001e 0xc240c9800d0016)) (q (w 0x42404080da8003 0x3ac0558017020e 0x21c158822b01fe 0x600580070002) (w 0x11c05480290089 0x69c03580b305da 0x9d4056805d0212 0xac407780eb01da))))) (q (q (q (q (w 0x8b40248115027a 0xc2400080170456 0x64c006800b000e 0x3ac1a880fc8003) (w 0x69c18580cf000a 0x160ca80ad00b6 0x18408381a10065 0x1c05c82b101ae)) (q (w 0x1403d80188013 0x2b418582fd015a 0xcb400580910012 0x1c115800d0002) (w 0x1c00080af002e 0x1606a80128003 0x260ee80d70131 0x2f2007c0070021))) (q (q (w 0x14105822d0012 0x4115820d0116 0x260078309000e 0xb1402a806f00c9) (w 0xad40138285054a 0x3c00480af007a 0x340ca80050612 0x4115820d0116)) (q (w 0x600b80070016 0x12410a8015002d 0x8b4047814b0086 0x60058001000e) (w 0x8bc165400581c2 0x8cc03340078592 0x2600b82bf0472 0x42c001c003000d)))) (w 0xc8a005c27d002e 0x9f40058003043e 0x240008007002e 0x400282308003))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1615831 : (runProg 5 (evenMask 217) (s1615831,get4 s1615831 0) p1615831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h27 h31 h55 h61 h64 h79 h91 h94 h95 h109 h119 h123 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u59 := (R u64 (R u63 Z3233 63) 64)
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3964 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u45 := (R (R (R Z4040 u27 27) u91 91) u109 109)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s1615831 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z2961 u123 123) u125 125),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z823,Z3895,Z823,Z823⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R u45 Z2299 45) u47 47) u61 61)⟩,⟨⟨(R u65 Z233 65),(R (R Z3120 u123 123) u128 128),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z1011 82),Z3937,(R u82 Z1011 82),(R u82 Z1011 82)⟩,(R Z1793 u97 97),(R u111 Z2470 111)⟩,⟨⟨(R u65 Z452 65),(R u64 (R u63 Z3274 63) 64),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z4044 u27 27) u91 91),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,(R (R Z1982 u47 47) u55 55),Z2682⟩,⟨⟨(R (R u15 Z746 15) u47 47),Z3735,(R (R u15 Z746 15) u47 47),(R (R u15 Z746 15) u47 47)⟩,⟨(R (R Z1282 u81 81) u91 91),Z4121,(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩,(R u98 Z2157 98),Z2795⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2995,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u82 Z910 82),Z3906,(R u82 Z910 82),(R u82 Z910 82)⟩,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u45 Z2339 45)⟩,⟨⟨(R u15 Z309 15),(R (R (R Z3225 u94 94) u125 125) u128 128),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1058,Z3946,Z1058,Z1058⟩,Z1852,Z2525⟩,⟨⟨(R (R Z561 u79 79) u91 91),Z3462,(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,⟨Z1213,(R (R Z4048 u27 27) u91 91),Z1213,Z1213⟩,Z2021,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z3741,(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u82 Z1328 82),Z4156,(R u82 Z1328 82),(R u82 Z1328 82)⟩,(R (R Z2193 u47 47) u59 59),(R Z2882 u55 55)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3004,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z965 u81 81) u91 91),Z3916,(R (R Z965 u81 81) u91 91),(R (R Z965 u81 81) u91 91)⟩,(R u98 Z1735 98),(R Z2380 u109 109)⟩,⟨⟨Z336,(R u64 (R u63 Z3266 63) 64),Z336,Z336⟩,⟨(R u82 Z1103 82),Z3958,(R u82 Z1103 82),(R u82 Z1103 82)⟩,Z1888,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z618,Z3540,Z618,Z618⟩,⟨Z1222,Z4062,Z1222,Z1222⟩,Z2054,Z2753⟩,⟨⟨(R u15 Z780 15),Z3803,(R u15 Z780 15),(R u15 Z780 15)⟩,⟨Z1433,Z4162,Z1433,Z1433⟩,Z2233,(R (R Z2906 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3111,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u82 Z1000 82),Z3924,(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z1746,(R u111 Z2463 111)⟩,⟨⟨Z353,(R u64 (R u63 Z3270 63) 64),Z353,Z353⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z4035 u27 27) u91 91),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,(R u98 Z1943 98),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u45 (R u15 Z634 15) 45),Z3684,(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨Z1228,Z4073,Z1228,Z1228⟩,(R u45 Z2077 45),Z2787⟩,⟨⟨Z815,Z3837,Z815,Z815⟩,Z1440,Z2266,Z2912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2965,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z825 u79 79),Z3896,(R Z825 u79 79),(R Z825 u79 79)⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R u45 Z2300 45) u47 47) u61 61)⟩,⟨⟨(R u65 Z237 65),(R (R Z3122 u123 123) u128 128),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1023,Z3938,Z1023,Z1023⟩,(R Z1798 u97 97),(R Z2487 u128 128)⟩,⟨⟨Z455,Z3317,Z455,Z455⟩,⟨Z1182,(R (R Z4045 u27 27) u91 91),Z1182,Z1182⟩,(R (R Z1983 u47 47) u55 55),Z2690⟩,⟨⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z3737,(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R (R Z1285 u81 81) u91 91),Z4123,(R (R Z1285 u81 81) u91 91),(R (R Z1285 u81 81) u91 91)⟩,(R u98 Z2160 98),Z2799⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2997,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3912,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2367⟩,⟨⟨Z310,(R (R (R Z3226 u94 94) u125 125) u128 128),Z310,Z310⟩,⟨Z1064,Z3949,Z1064,Z1064⟩,(R u45 Z1854 45),(R (R (R Z2537 u81 81) u97 97) u114 114)⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z3463,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,⟨Z1214,(R (R Z4049 u27 27) u91 91),Z1214,Z1214⟩,Z2045,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z777,Z3763,Z777,Z777⟩,⟨(R u82 Z1329 82),Z4157,(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R (R Z2195 u47 47) u59 59),Z2897⟩⟩,⟨⟨⟨Z139,Z3007,Z139,Z139⟩,⟨(R (R Z967 u81 81) u91 91),Z3918,(R (R Z967 u81 81) u91 91),(R (R Z967 u81 81) u91 91)⟩,(R u98 Z1736 98),(R u127 (R u111 Z2414 111) 127)⟩,⟨⟨(R Z348 u79 79),(R u64 (R u63 Z3267 63) 64),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R u82 Z1109 82),Z3959,(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R (R Z1900 u97 97) u109 109),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R u15 Z621 15),Z3543,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1223,Z4063,Z1223,Z1223⟩,Z2064,Z2781⟩,⟨⟨(R u15 Z782 15),Z3829,(R u15 Z782 15),(R u15 Z782 15)⟩,⟨Z1437,Z4163,Z1437,Z1437⟩,Z2255,(R (R Z2907 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3112,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u82 Z1007 82),Z3928,(R u82 Z1007 82),(R u82 Z1007 82)⟩,Z1751,(R u111 Z2465 111)⟩,⟨⟨(R u65 Z434 65),(R u64 (R u63 Z3271 63) 64),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z4038 u27 27) u91 91),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,(R u98 Z1948 98),Z2647⟩,⟨⟨(R (R Z666 u79 79) u109 109),Z3719,(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨Z1231,Z4103,Z1231,Z1231⟩,(R (R Z2111 u97 97) u109 109),Z2788⟩,⟨⟨Z817,Z3861,Z817,Z817⟩,(R Z1441 u91 91),Z2267,(R (R Z2933 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2992,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z906 82),(R (R Z3901 u27 27) u91 91),(R u82 Z906 82),(R u82 Z906 82)⟩,Z1649,(R (R (R u45 Z2302 45) u47 47) u61 61)⟩,⟨⟨(R Z296 u66 66),Z3220,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1038,(R (R Z3944 u27 27) u91 91),Z1038,Z1038⟩,(R u98 Z1828 98),Z2488⟩,⟨⟨(R Z510 u66 66),Z3335,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1192,(R (R Z4046 u27 27) u91 91),Z1192,Z1192⟩,(R (R Z1984 u47 47) u55 55),Z2691⟩,⟨⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z3738,(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u82 Z1316 82),Z4154,(R u82 Z1316 82),(R u82 Z1316 82)⟩,Z2170,(R Z2802 u114 114)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2998,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z950,Z3914,Z950,Z950⟩,(R (R Z1657 u95 95) u128 128),Z2369⟩,⟨⟨(R u15 Z320 15),(R (R (R Z3227 u94 94) u125 125) u128 128),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1072 u81 81),Z3955,(R Z1072 u81 81),(R Z1072 u81 81)⟩,(R u45 Z1866 45),(R (R (R Z2538 u81 81) u97 97) u114 114)⟩,⟨⟨Z616,Z3464,Z616,Z616⟩,⟨Z1216,Z4059,Z1216,Z1216⟩,Z2047,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u15 Z778 15),Z3789,(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u82 Z1334 82),Z4158,(R u82 Z1334 82),(R u82 Z1334 82)⟩,(R (R Z2196 u47 47) u59 59),Z2898⟩⟩,⟨⟨⟨Z187,(R Z3015 u114 114),Z187,Z187⟩,⟨(R u82 Z997 82),Z3922,(R u82 Z997 82),(R u82 Z997 82)⟩,(R u98 Z1739 98),(R u127 (R u111 Z2416 111) 127)⟩,⟨⟨(R Z350 u79 79),(R u64 (R u63 Z3268 63) 64),(R Z350 u79 79),(R Z350 u79 79)⟩,⟨(R u82 Z1115 82),(R (R Z4017 u27 27) u91 91),(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R u98 Z1937 98),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R u45 (R u15 Z622 15) 45),Z3632,(R u45 (R u15 Z622 15) 45),(R u45 (R u15 Z622 15) 45)⟩,⟨Z1225,Z4067,Z1225,Z1225⟩,(R u45 Z2065 45),Z2782⟩,⟨⟨(R u15 Z783 15),Z3830,(R u15 Z783 15),(R u15 Z783 15)⟩,⟨Z1438,Z4165,Z1438,Z1438⟩,Z2261,(R (R Z2909 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z3118 u123 123) u128 128),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u82 Z1009 82),Z3934,(R u82 Z1009 82),(R u82 Z1009 82)⟩,Z1763,(R u111 Z2466 111)⟩,⟨⟨(R u65 Z449 65),(R u64 (R u63 Z3272 63) 64),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z4039 u27 27) u91 91),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,(R u98 Z1950 98),Z2678⟩,⟨⟨(R Z720 u94 94),Z3721,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1268,Z4111,Z1268,Z1268⟩,(R (R Z2112 u97 97) u109 109),Z2793⟩,⟨⟨Z819,Z3866,Z819,Z819⟩,(R Z1444 u91 91),Z2268,(R (R Z2959 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2994,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z907 82),Z3903,(R u82 Z907 82),(R u82 Z907 82)⟩,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2329⟩,⟨⟨(R u15 Z308 15),(R (R Z3224 u125 125) u128 128),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1053,Z3945,Z1053,Z1053⟩,Z1850,Z2499⟩,⟨⟨(R u15 Z519 15),Z3339,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1210,(R (R Z4047 u27 27) u91 91),Z1210,Z1210⟩,Z2011,Z2692⟩,⟨⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z3739,(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u82 Z1323 82),Z4155,(R u82 Z1323 82),(R u82 Z1323 82)⟩,(R (R Z2191 u47 47) u59 59),(R Z2804 u114 114)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3003,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z964 u81 81) u91 91),Z3915,(R (R Z964 u81 81) u91 91),(R (R Z964 u81 81) u91 91)⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2371⟩,⟨⟨Z329,(R u64 (R u63 Z3265 63) 64),Z329,Z329⟩,⟨(R Z1074 u81 81),Z3957,(R Z1074 u81 81),(R Z1074 u81 81)⟩,(R u45 Z1867 45),Z2604⟩,⟨⟨Z617,Z3467,Z617,Z617⟩,⟨Z1217,Z4061,Z1217,Z1217⟩,Z2051,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u15 Z779 15),Z3791,(R u15 Z779 15),(R u15 Z779 15)⟩,⟨Z1432,Z4160,Z1432,Z1432⟩,Z2223,Z2904⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z3016 u114 114),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u82 Z998 82),(R (R Z3923 u27 27) u91 91),(R u82 Z998 82),(R u82 Z998 82)⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u111 Z2462 111)⟩,⟨⟨(R Z351 u79 79),(R u64 (R u63 Z3269 63) 64),(R Z351 u79 79),(R Z351 u79 79)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z4034 u27 27) u91 91),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,(R u98 Z1942 98),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u45 Z628 45),Z3682,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1226,Z4068,Z1226,Z1226⟩,(R u45 Z2076 45),Z2783⟩,⟨⟨(R u15 Z785 15),Z3835,(R u15 Z785 15),(R u15 Z785 15)⟩,Z1439,Z2262,(R (R Z2910 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z3119 u123 123) u128 128),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 Z1010 82),Z3936,(R u82 Z1010 82),(R u82 Z1010 82)⟩,Z1764,(R u111 Z2468 111)⟩,⟨⟨(R u65 Z450 65),(R u64 (R u63 Z3273 63) 64),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z4041 u27 27) u91 91),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,Z1955,Z2681⟩,⟨⟨(R Z723 u94 94),Z3724,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1271,Z4113,Z1271,Z1271⟩,(R u98 Z2148 98),Z2794⟩,⟨⟨Z822,Z3875,Z822,Z822⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R u45 Z2297 45) u47 47) u61 61),(R (R Z2960 u123 123) u125 125)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1615831 ok1615831)
