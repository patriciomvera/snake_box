import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1314553 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126453501706256) (lf 90119) (lf 90119)) (lf 129205167038635) (lf 5704933395) (lf 1085498367919390896)) (node (node (lf 95118293049483) (lf 16912769148) (lf 95118293049483) (lf 95118293049483)) (lf 16174686353) (lf 121510733439131) (lf 139104664527069)) (node (node (lf 83573018345606) (lf 136354072559706) (lf 83573018345606) (lf 83573018345606)) (lf 139100906021045) (lf 63229100089443) (lf 3506479)) (node (lf 1253521) (lf 50033081278475) (lf 131407546245291) (lf 3424615))) (node (node (node (lf 4764803079) (lf 10201374744) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 6241820755) (lf 133605831098546)) (node (node (lf 783705509597364358) (lf 13087752250) (lf 783705509597364358) (lf 783705509597364358)) (lf 133603213598867) (lf 51133398229021) (lf 8658034785)) (node (node (lf 1946378259) (lf 16241279077) (lf 1946378259) (lf 1946378259)) (lf 680003) (lf 57731273252903) (lf 3195205)) (node (lf 1417385) (lf 7315529805) (lf 62129722712141) (lf 3408241))) (node (node (node (lf 92918464454791) (lf 123155772080156) (lf 92918464454791) (lf 92918464454791)) (lf 1360112928808026126) (lf 188022394601542) (lf 139104933028053)) (node (node (lf 3422724115) (lf 15033172035) (lf 3422724115) (lf 3422724115)) (lf 1458326) (lf 139103053766869) (lf 3457291)) (node (node (lf 120409073868947) (lf 136355548954736) (lf 120409073868947) (lf 120409073868947)) (lf 1026937276964864194) (lf 62129454243913) (lf 3539279)) (node (lf 15503532199) (lf 1504246261309063182) (lf 132507057627309) (lf 3408249))) (node (node (node (lf 10403029131) (lf 14630469667) (lf 10403029131) (lf 10403029131)) (lf 62125695688721) (lf 136904298930389) (lf 13872528070709319761976)) (node (node (lf 7748434236364146507923) (lf 15033172046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103366643826858) (lf 12987084341976316444752) (lf 3522847)) (node (lf 14832345243) (lf 99135754527527676485877768) (lf 132506789159081) (lf 3440987)) (node (lf 15637749897) (lf 62128917192721) (lf 70926084153393) (lf 3473791)))) (node (node (node (node (lf 1138823) (lf 136349106503696) (lf 1138823) (lf 1138823)) (lf 129204361715851) (lf 7718199315) (lf 64329148555347)) (node (node (lf 1171471) (lf 11677581358) (lf 1171471) (lf 1171471)) (lf 63225878454323) (lf 999920078253867210) (lf 139104597410012)) (node (node (lf 48929945329673) (lf 126458870415456) (lf 48929945329673) (lf 48929945329673)) (lf 12685058205) (lf 8634112179769926238370) (lf 3309875)) (node (lf 123155772539024) (lf 99740291233316286277107722) (lf 131407411962059) (lf 3211625))) (node (node (node (lf 79187223900077411688054791) (lf 131951596797976) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15906218155) (lf 7852433429) (lf 66528306159669)) (node (node (lf 95667109314694) (lf 12483076154) (lf 95667109314694) (lf 95667109314694)) (lf 4094074931) (lf 68725987057741) (lf 3187075)) (node (node (lf 32437539397643) (lf 16912449637) (lf 32437539397643) (lf 32437539397643)) (lf 1728707) (lf 1612345298024710182) (lf 3342661)) (node (lf 1876141) (lf 14027432139) (lf 68727060930637) (lf 3506545))) (node (node (node (lf 900812294652502150) (lf 128653330300956) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524477583) (lf 1777753) (lf 9298276040563618513076)) (node (node (lf 5570224147) (lf 15436636262) (lf 5570224147) (lf 5570224147)) (lf 66524279021593) (lf 123709890928797) (lf 3391763)) (node (node (lf 981886983818403986) (lf 138555109113976) (lf 981886983818403986) (lf 981886983818403986)) (lf 6912860231) (lf 66528037642313) (lf 3293521)) (node (lf 15503515783) (lf 53331750412365) (lf 9298240007367613317292) (lf 3506553))) (node (node (node (lf 11476787339) (lf 1876131) (lf 11476787339) (lf 11476787339)) (lf 132503030849709) (lf 136903761928345) (lf 16712106200)) (node (node (lf 46731190542357) (lf 15704342606) (lf 46731190542357) (lf 46731190542357)) (lf 1548349) (lf 1585337444088873040) (lf 3260709)) (node (lf 1812127759) (lf 13490512009) (lf 9150634525732254580904) (lf 3318163)) (node (lf 58827026571307) (lf 123709085556881) (lf 13577380161132188794928) (lf 3309953)))) (node (node (node (node (lf 1204363) (lf 10939990040) (lf 1204363) (lf 1204363)) (lf 8633859947400709554314) (lf 120410819158163) (lf 1666395090623021106)) (node (node (lf 5301739535) (lf 15369355310) (lf 5301739535) (lf 5301739535)) (lf 11289920812058490978322) (lf 990912328639266970) (lf 1139544861982818492)) (node (node (lf 10330573028832560971784) (lf 136354475212896) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 16980091037) (lf 860261) (lf 3391803)) (node (lf 811043) (lf 129207314768011) (lf 1071986469458690250) (lf 3441003))) (node (node (node (lf 11208351879) (lf 10469269532) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 14832836821) (lf 68727597867061)) (node (node (lf 44533509398537) (lf 131953878499386) (lf 44533509398537) (lf 44533509398537)) (lf 12685058227) (lf 68725718491165) (lf 3326211)) (node (node (lf 6107389979) (lf 133056342933606) (lf 6107389979) (lf 6107389979)) (lf 1679555) (lf 131407143526567) (lf 3195211)) (node (lf 56628003282983) (lf 15906513101) (lf 139104396091627) (lf 3424627))) (node (node (node (lf 5033271307) (lf 138548935098396) (lf 5033271307) (lf 5033271307)) (lf 792729753094504590) (lf 6510288969) (lf 2039929)) (node (node (lf 12013707411) (lf 16107724912) (lf 12013707411) (lf 12013707411)) (lf 1414163272303001642) (lf 139103053717661) (lf 3391773)) (node (lf 51131384569883) (lf 109964519030918) (lf 108807751488355205353373736) (lf 3359063)) (node (lf 2751782921) (lf 62127843434569) (lf 16040943847) (lf 3391869))) (node (node (node (lf 13624500363) (lf 15704809578) (lf 13624500363) (lf 13624500363)) (lf 16174686383) (lf 51133398278219) (lf 70926889492541)) (node (node (lf 1677910035) (lf 16912449614) (lf 1677910035) (lf 1677910035)) (lf 68723570860061) (lf 123710025179345) (lf 3260711)) (node (lf 19193315342) (lf 15638143177) (lf 59930564976683) (lf 3473761)) (node (lf 58827831894059) (lf 132506252353681) (lf 132507192074449) (lf 10939924496)))) (node (node (node (node (lf 1597587) (lf 13087473688) (lf 1597587) (lf 1597587)) (lf 4094009387) (lf 1089987672217763986) (lf 133605898215603)) (node (node (lf 3154239495) (lf 133052584837166) (lf 3154239495) (lf 3154239495)) (lf 133603213615283) (lf 53332555817037) (lf 8658067577)) (node (node (lf 14563877013) (lf 15704342629) (lf 14563877013) (lf 14563877013)) (lf 1548465) (lf 1908965) (lf 3522875)) (node (lf 1859747) (lf 5436448843) (lf 1062978719843958954) (lf 3244397))) (node (node (node (lf 1122313) (lf 10469531676) (lf 1122313) (lf 1122313)) (lf 11142049619144025096206) (lf 16443416725) (lf 136905641320629)) (node (node (lf 14026940559) (lf 639043) (lf 14026940559) (lf 14026940559)) (lf 1098981675319574676) (lf 123709890978005) (lf 3547567)) (node (node (lf 120407060603027) (lf 133056611369066) (lf 120407060603027) (lf 120407060603027)) (lf 1876169) (lf 1071984270166769830) (lf 3359055)) (node (lf 11745435815) (lf 8707854109071898132620) (lf 139104127639725) (lf 3277173))) (node (node (node (lf 2885902347) (lf 12483584058) (lf 2885902347) (lf 2885902347)) (lf 1071952929991475342) (lf 5973286937) (lf 70926621024313)) (node (node (lf 14161207443) (lf 16644595832) (lf 14161207443) (lf 14161207443)) (lf 103916399648939) (lf 15101321435) (lf 3408159)) (node (lf 10478164998020038606868) (lf 5973286983) (lf 136904835915977) (lf 3490135)) (node (lf 7046897705) (lf 62127843434513) (lf 1974385) (lf 3359103))) (node (node (node (lf 42333143965709) (lf 16241680498) (lf 42333143965709) (lf 42333143965709)) (lf 132503030833297) (lf 1558296054712582170) (lf 14020102025498824900668)) (node (node (lf 188435) (lf 126458467762266) (lf 188435) (lf 188435)) (lf 12685107373) (lf 15101305041) (lf 3359023)) (node (lf 15100780697) (lf 1663051) (lf 1630362445917274154) (lf 3162467)) (node (lf 90068884478223274941366282) (lf 1080987069898621072) (lf 132507057660081) (lf 9664315408))))) (node (node (node (node (node (lf 155655) (lf 128652524994576) (lf 155655) (lf 155655)) (lf 129204227498123) (lf 63228026200147) (lf 1085498367650955440)) (node (node (lf 112711552966797) (lf 102266258800686) (lf 112711552966797) (lf 112711552966797)) (lf 8855234388183685070992) (lf 121510733373595) (lf 139104664527037)) (node (node (lf 1253401) (lf 138553095848026) (lf 1253401) (lf 1253401)) (lf 103916399599773) (lf 106994141352965631956762658) (lf 3522863)) (node (lf 15100747921) (lf 58829174300683) (lf 130307900334283) (lf 3457383))) (node (node (node (lf 1543626759) (lf 15369175064) (lf 1543626759) (lf 1543626759)) (lf 7315234829) (lf 7852433491) (lf 2007157)) (node (node (lf 79174434898054) (lf 12482887738) (lf 79174434898054) (lf 79174434898054)) (lf 8929061900174174208146) (lf 68725718605853) (lf 8657969249)) (node (node (lf 1946378251) (lf 16242221170) (lf 1946378251) (lf 1946378251)) (lf 811075) (lf 1612345848116297798) (lf 3227973)) (node (lf 1482921) (lf 5436448781) (lf 62129722712109) (lf 3441009))) (node (node (node (lf 110512261177481) (lf 10469810204) (lf 110512261177481) (lf 110512261177481)) (lf 97318524510375) (lf 188022394601494) (lf 139104933028021)) (node (node (lf 5570207763) (lf 15033983072) (lf 5570207763) (lf 5570207763)) (lf 1360022) (lf 139103053766861) (lf 3244301)) (node (node (lf 120409073868939) (lf 138554572243056) (lf 120409073868939) (lf 120409073868939)) (lf 1630279) (lf 62129454243881) (lf 3178833)) (node (lf 127004935774343) (lf 1504246261309030414) (lf 139104127393965) (lf 3424633))) (node (node (node (lf 11476770955) (lf 14631067738) (lf 11476770955) (lf 11476770955)) (lf 62125695672337) (lf 136903762026649) (lf 136905641238745)) (node (node (lf 1220629) (lf 827470) (lf 1220629) (lf 1220629)) (lf 103366643826842) (lf 1585320401323098192) (lf 3178789)) (node (lf 14832345237) (lf 14027399367) (lf 136904835670185) (lf 3490139)) (node (lf 1044931881915957384) (lf 101553901350691461298487368) (lf 13577380161132188991568) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 138548129792016) (lf 1204359) (lf 1204359)) (lf 129205167022219) (lf 63228026183699) (lf 1666395641519816786)) (node (node (lf 1140973579) (lf 119858445107246) (lf 1140973579) (lf 1140973579)) (lf 63225475784723) (lf 8191345281055680184474) (lf 139104597409980)) (node (node (lf 10330573011789929414664) (lf 128657893703776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 16980091061) (lf 8929260084949279064226) (lf 3211577)) (node (lf 319523) (lf 129207314784459) (lf 131407411962027) (lf 3309929))) (node (node (node (lf 10134560903) (lf 133051108442136) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 14564368595) (lf 68727329415253)) (node (node (lf 1187857) (lf 15369453626) (lf 1187857) (lf 1187857)) (lf 3557187605) (lf 53332555702301) (lf 3195139)) (node (node (lf 50031738724379) (lf 16913309820) (lf 50031738724379) (lf 50031738724379)) (lf 1859779) (lf 131407277777123) (lf 3342663)) (node (lf 1876149) (lf 14832738507) (lf 68727060930605) (lf 3539313))) (node (node (node (lf 1138699) (lf 131951865233436) (lf 1138699) (lf 1138699)) (lf 131403519221927) (lf 6510288981) (lf 9150688575524852891828)) (node (node (lf 5570256915) (lf 15704342595) (lf 5570256915) (lf 5570256915)) (lf 1405154423310975000) (lf 139103322218701) (lf 3375385)) (node (lf 981886983818403978) (lf 5302181895) (lf 66528037642281) (lf 3162451)) (node (lf 8486285992611741450374) (lf 62127843434573) (lf 16175194347) (lf 3187075))) (node (node (node (lf 13624270987) (lf 15435874339) (lf 13624270987) (lf 13624270987)) (lf 11879702697) (lf 1008925627771322520) (lf 16712007896)) (node (node (lf 954862087250813074) (lf 16107044942) (lf 954862087250813074) (lf 954862087250813074)) (lf 33539064504349) (lf 123710025212121) (lf 3309861)) (node (lf 157231907782670) (lf 14564335817) (lf 9150666052578913616040) (lf 3375457)) (node (lf 58827831877675) (lf 132505178579089) (lf 13577380161131920359472) (lf 3342721)))) (node (node (node (node (lf 1335435) (lf 95667712540696) (lf 1335435) (lf 1335435)) (lf 8633913990596238000266) (lf 133605361344659) (lf 134706483716307)) (node (node (lf 43433863553039) (lf 126455514972206) (lf 43433863553039) (lf 43433863553039)) (lf 12550840499) (lf 999919527894007962) (lf 3129472)) (node (node (lf 10268893333) (lf 138553498501216) (lf 10268893333) (lf 10268893333)) (lf 139100905971869) (lf 893029) (lf 3440955)) (node (lf 1368227) (lf 981896882577490058) (lf 1071986469458690218) (lf 3457387))) (node (node (node (lf 11208417415) (lf 10940022812) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 16443449557) (lf 112434676543674628493180980)) (node (node (lf 10035244958226898321416) (lf 133053390143546) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12148170901) (lf 105181121531399715726983244) (lf 3350935)) (node (node (lf 50031738707987) (lf 136354877866086) (lf 50031738707987) (lf 50031738707987)) (lf 1745091) (lf 1071984270166999238) (lf 3244363)) (node (lf 56628003266567) (lf 14027432077) (lf 132507057873101) (lf 3473779))) (node (node (node (lf 1812062219) (lf 11677319203) (lf 1812062219) (lf 1812062219)) (lf 1071953480082866342) (lf 8120967257) (lf 70926621122665)) (node (node (lf 14161191059) (lf 16241279043) (lf 14161191059) (lf 14161191059)) (lf 1414163272303001626) (lf 139103053652125) (lf 3490077)) (node (lf 51129237020685) (lf 126457193447558) (lf 136905372803303) (lf 3408215)) (node (lf 7046766631) (lf 44535523123217) (lf 16040943791) (lf 3416479))) (node (node (node (lf 7453250302387237781643) (lf 16107044899) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030849681) (lf 51133398278171) (lf 70926889361469)) (node (node (lf 1677910023) (lf 123159932829786) (lf 1677910023) (lf 1677910023)) (lf 68723570810909) (lf 15101321433) (lf 3309863)) (node (lf 157231907782670) (lf 14564270217) (lf 58830516477995) (lf 3490145)) (node (lf 58827026554891) (lf 1008921229187940496) (lf 132507192074417) (lf 95667175669776)))) (node (node (node (node (lf 873787397950750854) (lf 10201186328) (lf 873787397950750854) (lf 873787397950750854)) (lf 7315234859) (lf 8929206032956583854226) (lf 134156727894226)) (node (node (lf 5301723143) (lf 136351119769646) (lf 5301723143) (lf 5301723143)) (lf 12550824083) (lf 68725987057755) (lf 8658067569)) (node (node (lf 14563877001) (lf 15705350250) (lf 14563877001) (lf 14563877001)) (lf 1540272) (lf 1941733) (lf 3350935)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 1071985919098699946) (lf 3309933))) (node (node (node (lf 13745036271623) (lf 13087506460) (lf 13745036271623) (lf 13745036271623)) (lf 1360113478899417126) (lf 5973368903) (lf 139104664576213)) (node (node (lf 7674638247921714299016) (lf 1597518) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12013854871) (lf 123709890977997) (lf 3383707)) (node (node (lf 102814874558603) (lf 136355146301546) (lf 102814874558603) (lf 102814874558603)) (lf 1745101) (lf 1071983720075411622) (lf 3440975)) (node (lf 96218610196615) (lf 44535523139655) (lf 130307900154029) (lf 3309941))) (node (node (node (lf 5033385995) (lf 1597603) (lf 5033385995) (lf 5033385995)) (lf 1450033) (lf 8120901657) (lf 13872528070710125199448)) (node (node (lf 12013756563) (lf 16912449603) (lf 12013756563) (lf 12013756563)) (lf 103916399648923) (lf 15034212570) (lf 3440927)) (node (lf 10478164998020038606860) (lf 5973352521) (lf 136904835915945) (lf 3539287)) (node (lf 11879653543) (lf 62127843418129) (lf 62129722695761) (lf 3383707))) (node (node (node (lf 9887797121270329483274) (lf 16643981347) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11879653521) (lf 1558295504352788506) (lf 14020102025498824769596)) (node (node (lf 188423) (lf 128657491050586) (lf 188423) (lf 188423)) (lf 12685107357) (lf 15101272273) (lf 3408175)) (node (lf 1286289) (lf 50033081294923) (lf 1630361895557480490) (lf 3309923)) (node (lf 102816082665643) (lf 1728595) (lf 132506789224625) (lf 119856431841296))))) (node (node (node (node (node (lf 155659) (lf 131951059927056) (lf 155659) (lf 155659)) (lf 102816082649227) (lf 7718264915) (lf 1085497268139327664)) (node (node (lf 918828891648401546) (lf 11677491246) (lf 918828891648401546) (lf 918828891648401546)) (lf 1466419) (lf 122610245066955) (lf 139104664395965)) (node (node (lf 31337759301653) (lf 15033213024) (lf 31337759301653) (lf 31337759301653)) (lf 139100906021037) (lf 106994141370980030466244642) (lf 3244337)) (node (lf 1843353) (lf 99739700883462732043010058) (lf 130307900334251) (lf 3506535))) (node (node (node (lf 2617368583) (lf 126454038577176) (lf 2617368583) (lf 2617368583)) (lf 11879686315) (lf 6241853525) (lf 68727597867123)) (node (node (lf 95667176464522) (lf 119859250413626) (lf 95667176464522) (lf 95667176464522)) (lf 1482805) (lf 68725987057749) (lf 14167680481138641338464)) (node (node (lf 3959660571) (lf 16643981413) (lf 3959660571) (lf 3959660571)) (lf 1630403) (lf 1612345848116297766) (lf 3260741)) (node (lf 1876137) (lf 7315628109) (lf 68726792478797) (lf 3457393))) (node (node (node (lf 110512261243017) (lf 15369207836) (lf 110512261243017) (lf 110512261243017)) (lf 97318524510351) (lf 188022394503190) (lf 136905641074869)) (node (node (lf 1812127763) (lf 1876163) (lf 1812127763) (lf 1812127763)) (lf 11946737814) (lf 139103053766813) (lf 3457297)) (node (node (lf 837755303000948874) (lf 136355683172466) (lf 837755303000948874) (lf 837755303000948874)) (lf 5302198343) (lf 66527500755017) (lf 3211601)) (node (lf 11745419399) (lf 1504245711217672206) (lf 8855504637150434525356) (lf 3449251))) (node (node (node (lf 13624254603) (lf 15033172003) (lf 13624254603) (lf 13624254603)) (lf 11216124826914660876304) (lf 136904298930377) (lf 136905574121688)) (node (node (lf 15944596496403) (lf 1876046) (lf 15944596496403) (lf 15944596496403)) (lf 103366643761306) (lf 1585337444088905816) (lf 3195173)) (node (lf 14832607389) (lf 14564270279) (lf 9150666052579048063176) (lf 3539291)) (node (lf 1400875) (lf 101553901350691461164236816) (lf 13577380161132188991536) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 85772107743256) (lf 1335431) (lf 1335431)) (lf 6862972516324592599178) (lf 102158438020455122562727954) (lf 1666395641519816754)) (node (node (lf 43431850270727) (lf 123156980039726) (lf 43431850270727) (lf 43431850270727)) (lf 63225878437907) (lf 999920078253867162) (lf 139104597278908)) (node (node (lf 10330573028832560988180) (lf 131956428636256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12684992669) (lf 8929278099347788546210) (lf 3326265)) (node (lf 352291) (lf 120410282221707) (lf 131407411765419) (lf 3359083))) (node (node (node (lf 11208302727) (lf 136349643374616) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 14832804051) (lf 68727329415221)) (node (node (lf 44533509398543) (lf 126456320278586) (lf 44533509398543) (lf 44533509398543)) (lf 4094107701) (lf 68725987057693) (lf 3227907)) (node (node (lf 3959644179) (lf 128658296356966) (lf 3959644179) (lf 3959644179)) (lf 11953940565911115726914) (lf 128108608643239) (lf 3424585)) (node (lf 1026919682631073954) (lf 15906480331) (lf 110016824868412175078228012) (lf 3359091))) (node (node (node (lf 1006739467) (lf 133051376877596) (lf 1006739467) (lf 1006739467)) (lf 96218744414351) (lf 8120901717) (lf 9298262528114529304756)) (node (node (lf 82814444134824463330082835) (lf 15705071722) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1405189058262892584) (lf 123709890863261) (lf 3424537)) (node (lf 981886983751221386) (lf 56630151012359) (lf 108807456308923179341512744) (lf 3277139)) (node (lf 3288670247) (lf 44535523155985) (lf 16175194343) (lf 3219847))) (node (node (node (lf 11476885643) (lf 15436374118) (lf 11476885643) (lf 11476885643)) (lf 132503030849705) (lf 1117012018828214424) (lf 136905574121688)) (node (node (lf 954862087519248530) (lf 16241279054) (lf 954862087519248530) (lf 954862087519248530)) (lf 68723570860085) (lf 123710025212113) (lf 3326245)) (node (lf 19193348118) (lf 15638077641) (lf 1925227) (lf 3408225)) (node (lf 58826892337163) (lf 132506252353737) (lf 132507192107241) (lf 83572547584016)))) (node (node (node (node (lf 1597579) (lf 102264782405656) (lf 1597579) (lf 1597579)) (lf 1417261) (lf 1089990970819895490) (lf 134706483716275)) (node (node (lf 3154239499) (lf 128654538260526) (lf 3154239499) (lf 3154239499)) (lf 12148170899) (lf 1810525) (lf 1958111)) (node (node (lf 10268893321) (lf 15435874405) (lf 10268893321) (lf 10268893321)) (lf 139100905906333) (lf 958565) (lf 3473723)) (node (lf 1400995) (lf 1053954476615417994) (lf 8781713157805590528170) (lf 3539307))) (node (node (node (lf 13355901063) (lf 95667980976156) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488486540) (lf 14564368533) (lf 139104933028083)) (node (node (lf 10035389090457605750796) (lf 136351925076026) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 16443154611) (lf 105181121517887267174711324) (lf 3482023)) (node (node (lf 85232590957988797898440714) (lf 138553901154406) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1679561) (lf 1071984270166999206) (lf 3293515)) (node (lf 10846892702916925472774) (lf 15906611405) (lf 132507057873069) (lf 3506547))) (node (node (node (lf 2885804043) (lf 11678277678) (lf 2885804043) (lf 2885804043)) (lf 1071953480082866318) (lf 6510288921) (lf 70926621122649)) (node (node (lf 10403111059) (lf 16241942642) (lf 10403111059) (lf 10403111059)) (lf 1414163272302936090) (lf 8265136760400524181660) (lf 3522845)) (node (lf 10478020865789331144716) (lf 1646665) (lf 132506789404873) (lf 3424599)) (node (lf 3825606697) (lf 62128917192783) (lf 16040911023) (lf 3441021))) (node (node (node (lf 15944059559947) (lf 16107462768) (lf 15944059559947) (lf 15944059559947)) (lf 11879686289) (lf 1558296054712647754) (lf 68727329366109)) (node (node (lf 204823) (lf 14630559834) (lf 204823) (lf 204823)) (lf 68723570745373) (lf 15101321425) (lf 3309867)) (node (lf 10537345169) (lf 15638012041) (lf 1630362445917470794) (lf 3514795)) (node (lf 58827831861259) (lf 1080978823225868432) (lf 132507057856721) (lf 102264245534736)))) (node (node (node (node (lf 1105927) (lf 119856968712216) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 1744981) (lf 134156727894194)) (node (node (lf 5301985295) (lf 138550143057966) (lf 5301985295) (lf 5301985295)) (lf 16308986035) (lf 53332555816989) (lf 8658067553)) (node (node (lf 972861642219094152) (lf 16107044965) (lf 972861642219094152) (lf 972861642219094152)) (lf 581699) (lf 2007269) (lf 3547567)) (node (lf 1384611) (lf 5167996941) (lf 1941613) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 10469621788) (lf 22541666230281) (lf 22541666230281)) (lf 1360113478899417102) (lf 5973368855) (lf 139104664576181)) (node (node (lf 1204243) (lf 14630469699) (lf 1204243) (lf 1204243)) (lf 11946737814) (lf 139103322218715) (lf 3424519)) (node (node (lf 120407060603019) (lf 138554169589866) (lf 120407060603019) (lf 120407060603019)) (lf 1876173) (lf 1908841) (lf 3457359)) (node (lf 127005338443943) (lf 44535523139599) (lf 139104396091597) (lf 3252619))) (node (node (node (lf 5033517067) (lf 639011) (lf 5033517067) (lf 5033517067)) (lf 26941189365777) (lf 66526426865689) (lf 13872528070710125199416)) (node (node (lf 14161240211) (lf 16913031292) (lf 14161240211) (lf 14161240211)) (lf 102816351084699) (lf 1843297) (lf 3473695)) (node (lf 10478164998020038557708) (lf 7047094345) (lf 136905372803273) (lf 3359067)) (node (lf 15637749927) (lf 62128917192777) (lf 70926084186161) (lf 3408255))) (node (node (node (lf 9887797121271134789642) (lf 16644333688) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 16174686377) (lf 122610379350219) (lf 14020102025498287898684)) (node (node (lf 10268893331) (lf 131956025983066) (lf 10268893331) (lf 10268893331)) (lf 16980091067) (lf 1013431976714764496) (lf 3440943)) (node (lf 15100780689) (lf 58829174317131) (lf 131407546245347) (lf 3359079)) (node (lf 96218878664843) (lf 6107603027) (lf 1085498367919587536) (lf 123154966773776))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133050571571216) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167055019) (lf 6107586579) (lf 1990771)) (node (node (lf 918828892453707914) (lf 13087653934) (lf 918828892453707914) (lf 918828892453707914)) (lf 32439150206995) (lf 122610245001371) (lf 139104127525053)) (node (node (lf 31337759301641) (lf 15369764960) (lf 31337759301641) (lf 31337759301641)) (lf 139100906021021) (lf 133606435250403) (lf 3162419)) (node (lf 1843345) (lf 99740291179273090748661770) (lf 130307900137643) (lf 3539303))) (node (node (node (lf 2617434119) (lf 128653061865496) (lf 2617434119) (lf 2617434119)) (lf 12684992683) (lf 7852499029) (lf 66528306159701)) (node (node (lf 95667176464518) (lf 123157785346106) (lf 95667176464518) (lf 95667176464518)) (lf 3825639475) (lf 53332555767837) (lf 3162371)) (node (node (lf 6107144219) (lf 16644874360) (lf 6107144219) (lf 6107144219)) (lf 1663171) (lf 1612345848116068390) (lf 3293509)) (node (lf 1482925) (lf 7315496973) (lf 68726792478765) (lf 3482023))) (node (node (node (lf 756688309946753158) (lf 126454307012636) (lf 756688309946753158) (lf 756688309946753158)) (lf 131403519221931) (lf 188021991850006) (lf 139104664330421)) (node (node (lf 3422740499) (lf 15435874371) (lf 3422740499) (lf 3422740499)) (lf 66524279119897) (lf 139103322218709) (lf 3490065)) (node (node (lf 981870491076804746) (lf 138554706460786) (lf 981870491076804746) (lf 981870491076804746)) (lf 56630151028807) (lf 66527500754985) (lf 3244369)) (node (lf 15503581351) (lf 1712209) (lf 9298226494919463764140) (lf 3473785))) (node (node (node (lf 10403045515) (lf 15033720928) (lf 10403045515) (lf 10403045515)) (lf 11879702701) (lf 136904298930329) (lf 16712106216)) (node (node (lf 29139004497941) (lf 15435874382) (lf 29139004497941) (lf 29139004497941)) (lf 102816283967642) (lf 1585337444088905808) (lf 3227941)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 8855486620552901755048) (lf 3244381)) (node (lf 32438747504683) (lf 132506252353741) (lf 13577312604388730732592) (lf 3277185)))) (node (node (node (node (lf 1597575) (lf 10200834072) (lf 1597575) (lf 1597575)) (lf 8633913991695816810658) (lf 133605361361107) (lf 1666395641519685682)) (node (node (lf 3154255887) (lf 11677769774) (lf 3154255887) (lf 3154255887)) (lf 11289668610479358230546) (lf 999920078253801626) (lf 139104060407996)) (node (node (lf 10330573028832560988168) (lf 133055940280416) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 16980091053) (lf 827491) (lf 3359035)) (node (lf 417827) (lf 129206375243915) (lf 129207851638955) (lf 3391851))) (node (node (node (lf 10134610055) (lf 138548666662936) (lf 10134610055) (lf 10134610055)) (lf 12684992653) (lf 16443416787) (lf 68727597867093)) (node (node (lf 44531361882121) (lf 128655343566906) (lf 44531361882121) (lf 44531361882121)) (lf 7852204085) (lf 68725718556701) (lf 3293443)) (node (node (lf 6107127819) (lf 131956831289446) (lf 6107127819) (lf 6107127819)) (lf 1646787) (lf 131407277777063) (lf 3162443)) (node (lf 1368103) (lf 14832771277) (lf 110016824881924623227781164) (lf 3391859))) (node (node (node (lf 2885787659) (lf 136349911810076) (lf 2885787659) (lf 2885787659)) (lf 131403384971431) (lf 5973385241) (lf 9298276040562678857908)) (node (node (lf 10134659219) (lf 16107044931) (lf 10134659219) (lf 10134659219)) (lf 1531963) (lf 139103322218653) (lf 3244315)) (node (lf 1286173) (lf 98531217785703672605851654) (lf 108807751456828358694338600) (lf 3342675)) (node (lf 3825541159) (lf 53331750412361) (lf 16175194287) (lf 3375485))) (node (node (node (lf 13624369291) (lf 15704342563) (lf 13624369291) (lf 13624369291)) (lf 11879702673) (lf 1794139) (lf 2072701)) (node (node (lf 1237015) (lf 16643981390) (lf 1237015) (lf 1237015)) (lf 33539064438813) (lf 15101321437) (lf 3211559)) (node (lf 19193348110) (lf 14027399305) (lf 59930565173323) (lf 3440993)) (node (lf 32438747488267) (lf 132505178546321) (lf 132507192107217) (lf 85771570872336)))) (node (node (node (node (lf 1335443) (lf 10201096216) (lf 1335443) (lf 1335443)) (lf 3288703019) (lf 981901281160872082) (lf 134706483585203)) (node (node (lf 5301723147) (lf 131953073193006) (lf 5301723147) (lf 5301723147)) (lf 16308936883) (lf 53332555817045) (lf 1949918)) (node (node (lf 14563877015) (lf 15436914790) (lf 14563877015) (lf 14563877015)) (lf 9298010295745849426076) (lf 1876195) (lf 3506491)) (node (lf 1466531) (lf 1679437) (lf 1071986469458493610) (lf 3178861))) (node (node (node (lf 13356032135) (lf 102265050841116) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 16443482325) (lf 136905641320661)) (node (node (lf 10035389090457605750792) (lf 138550948364346) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 16443220149) (lf 105181121531399715324264476) (lf 3514795)) (node (node (lf 102814874558611) (lf 131957099724906) (lf 102814874558611) (lf 102814874558611)) (lf 1745097) (lf 1044962122311188646) (lf 3342667)) (node (lf 10847144904496058220550) (lf 15906480269) (lf 139104127639757) (lf 3539315))) (node (node (node (lf 5033287691) (lf 12482723875) (lf 5033287691) (lf 5033287691)) (lf 1071953480082833550) (lf 8120901705) (lf 70926621024345)) (node (node (lf 12013723795) (lf 16643981379) (lf 12013723795) (lf 12013723795)) (lf 1414162721943142426) (lf 9298154428528259072156) (lf 3359007)) (node (lf 10478164980977407000588) (lf 5436416071) (lf 132506789404841) (lf 3473751)) (node (lf 7046832169) (lf 53331750412305) (lf 1080995317913796782) (lf 3506557))) (node (node (node (lf 24740957921293) (lf 16241279011) (lf 24740957921293) (lf 24740957921293)) (lf 16174686381) (lf 1558296054712647706) (lf 14020102025498824900700)) (node (node (lf 1677910023) (lf 15369715802) (lf 1677910023) (lf 1677910023)) (lf 12685107381) (lf 15101305049) (lf 3326251)) (node (lf 1286297) (lf 8560262142083443769480) (lf 1630362445917470762) (lf 3539297)) (node (lf 90067113590792198824411146) (lf 1080987069898653840) (lf 132507057856689) (lf 13087408144)))) (node (node (node (node (lf 1006706695) (lf 123155503644696) (lf 1006706695) (lf 1006706695)) (lf 7315267629) (lf 5973385299) (lf 134156727763122)) (node (node (lf 96216999387275) (lf 12482797626) (lf 96216999387275) (lf 96216999387275)) (lf 16308920467) (lf 51133398294557) (lf 8658034801)) (node (node (lf 1269787) (lf 16108003440) (lf 1269787) (lf 1269787)) (lf 614467) (lf 1892455) (lf 3178821)) (node (lf 1482915) (lf 6241787981) (lf 68727060930667) (lf 3375473))) (node (node (node (lf 40133852274697) (lf 119857237147676) (lf 40133852274697) (lf 40133852274697)) (lf 1360113478899384334) (lf 5973270551) (lf 134706483601589)) (node (node (lf 1543675923) (lf 14631329882) (lf 1543675923) (lf 1543675923)) (lf 1458342) (lf 123709890977949) (lf 3391755)) (node (node (lf 120409073885339) (lf 133057014022256) (lf 120409073885339) (lf 120409073885339)) (lf 1876181) (lf 66528037642343) (lf 3490127)) (node (lf 11342766215) (lf 1504246261309063238) (lf 139104396091565) (lf 3375481))) (node (node (node (lf 80396297311661228071944203) (lf 1335374) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 26941189333009) (lf 66526963769369) (lf 13872528070710125068344)) (node (node (lf 14161436819) (lf 14630469710) (lf 14161436819) (lf 14161436819)) (lf 846779546229620890) (lf 53332555800657) (lf 3490079)) (node (lf 12684861595) (lf 7047159881) (lf 136905372803241) (lf 3391835)) (node (lf 15637815465) (lf 62127843385361) (lf 70926084153425) (lf 3441023))) (node (node (node (lf 95117487743115) (lf 16912449571) (lf 95117487743115) (lf 95117487743115)) (lf 132503030800529) (lf 122610379350171) (lf 14020088509751603462204)) (node (node (lf 10268893319) (lf 133055537627226) (lf 10268893319) (lf 10268893319)) (lf 103916399665309) (lf 1859683) (lf 3457327)) (node (lf 1843357) (lf 58829979639883) (lf 131407546245323) (lf 3408231)) (node (lf 102815948431499) (lf 7718215763) (lf 1085498367919587504) (lf 15369109520))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x252e3fe82611119 0x148a4a6c3d5077d 0x14924a7c31d0646 0xd024a8c18b0322) (w 0x23c11e495386d6 0x255e3ed877c92ab 0x1bf236bc7db0dad 0x24424acc7810f8a)) (q (w 0x20a24adc9090a7e 0x25764a0890d08be 0x257e3c087c50db5 0x1e8a4b0c7c50f85) (w 0x25963e189638f8a 0x1be24b3c5070a65 0x1f143b746f98fb6 0x196a4b5c7c312d3))) (q (q (w 0x1b5c3b5496d8a7e 0x1a4a4b8c17112df 0x1efa4b9c6bb0fb2 0x1f6c3b549758fb6) (w 0x25e63ed87d892ef 0x13a44bdc6930ed6 0x148c4ab87be92fb 0x1c3a4abc53f12da)) (q (w 0xf84400470f8fb6 0x1ad43c1497f925e 0x1efa4c1c5291303 0x2616349897992f2) (w 0x254a4c3c1dd0ad5 0x1f6c3cf49898752 0x1b824c6c7d91317 0x1ef43cc498f8d72)))) (q (q (q (w 0x264619685ad0e46 0x962363c7750d8d 0xa741604993840e 0x3fc0e282c2932b) (w 0x266637c879e932f 0x212a4cdc29d05c1 0x1a4a4cec8fd093a 0x1ae43f2499f8fc6)) (q (w 0x1b724d0c6e10d26 0x11024d1c6ff0f4e 0x3bc16049a58686 0xc9c1958590934f) (w 0x26ae1f084e89353 0x24ba4d6c13102dd 0x7c411e49af8382 0x65c150801a9363))) (q (q (w 0x1b8c3e587069367 0x19e2383c19b0522 0xbb634c863105da 0x5ba4dac98b0ef9) (w 0x16c42fe49b79346 0x1f443e9876c9373 0x1aee35d87ce9377 0x1cf24dec7750ee5)) (q (w 0xf0c3f089bf8f4e 0x1dd439f49c18d26 0x139a4e2c7011387 0x4f400d49c792de) (w 0x1f6c3ae41398272 0x1c5a3aec76b027b 0x1f4c38849c98d6e 0x1d8a4e6c6d91397))))) (q (q (q (q (w 0x4e445249c99392 0x6a4e7c8a110b2 0x4ec431c8bf10c6 0x4de4e7813f026e) (w 0x273e44088dd0035 0x219e43388c30035 0x216645088590035 0x1bb419686b30e51)) (q (w 0x274e3ef869293a3 0x275626584c70681 0x1bfa4ebc1c704a5 0x276e11f89d98d6a) (w 0x5260a580110291 0x52e00a80190289 0x1222434c8690035 0x15d24eec3270652))) (q (q (w 0x1a224efc50f0a26 0x1d524f0c51b0a3a 0x279636d89e38f8a 0x1f6c3a849e7888a) (w 0x27ae22287bf13d3 0x27b62f586b90f55 0x1a4c37f87a70fc1 0x27be35c87028dff)) (q (w 0x9524f8c9e30e75 0x130c1a049f383fa 0x27de4f4876a93eb 0x1b7a4fcc7d30fa1) (w 0x7740d646b78d6e 0x27f613381ac93f7 0x27fe4958881113a 0x2272500c9e702d5)))) (q (q (q (w 0xcb24ffc9ff04d6 0x14743454a038e3e 0x22040d64a058a36 0x1acc37648819256) (w 0x19c12c46b38336 0x281e31a86688ddb 0xb824fec26b13f9 0x282617c831b044a)) (q (w 0x19ac28e863913f5 0x18724fdc1930cd2 0x1b41704a0b8a3a 0x1be43b54a0d85c6) (w 0x219a508c23f141f 0x94a509c88d040a 0x9c418d4a15840e 0x28662838592942f))) (q (q (w 0x1dac50dc7db0e71 0x1d7a50fc3c3143b 0x288e3a98a218fa6 0x289649a85531285) (w 0x289e44e82711285 0xf0c514c9bf0db9 0x1a7434c89109457 0x1a7c3518910945b)) (q (w 0x28c62de8600945f 0xafa519c9810ead 0x5c251ac193032e 0xafa51bc8891456) (w 0x279c0b84a398562 0x71c51c89fc9477 0x175429c49fd946a 0x71c12c4a35838e)))))) (q (q (q (q (q (w 0xc94195853a947b 0x81437682e4947f 0x221c00d46ed8d2a 0x217c00d4a4190aa) (w 0x1404485485f9176 0x291615980ec9487 0x291e420812711e5 0x292648486a11265)) (q (w 0x292e28b851d0c35 0x8fc526c9a302e1 0x29462e085fc949f 0x180a0e5c1930395) (w 0xdb42b44a5383ba 0x95a52ac6010bfe 0x211a52bc1b904d6 0x1f8a52cc8ad024a))) (q (q (w 0x297636f8a5b8eea 0x250252fc9a102e1 0x2986517890d0d42 0x298e17b829305c1) (w 0x299628c851d0ccd 0x299e07e829b0581 0x29a61b583710c05 0x226a35ac6b50f49)) (q (w 0x128c4794a6b88a6 0x165a536c8411226 0x1e32537c2270462 0x7c416a4a718fb6) (w 0x1f143d84a7385e2 0x1c4e306871314eb 0x1e3253bc13f0311 0x1eb23c6c5771316)))) (q (q (q (w 0x1efc33046bb8d76 0x262e28d85c68f5b 0x1a9a3e0c9f90f81 0x1c3718a798f96) (w 0x7a40f98a7b8336 0x29f63e987ae83d3 0x1dfe3d787d30efd 0x1a9e35486a7000d)) (q (w 0x1e82354c2250635 0x188c33c47af93f2 0x2a060e2825894ff 0x1bea541c2250425) (w 0xc6a388c7110fa6 0x68c13e8a85862e 0x7c444d4a878342 0x1ae438c4a89916a))) (q (q (w 0x2a2e27f85908d73 0x142e0cc85170a15 0x166a546c70f0f9d 0x164a547c06d00de) (w 0x1ac2cd4a918b3a 0x9842f54a9380d2 0xf842f54a9587c2 0x2a662d88688952f)) (q (w 0x12244fac4c113e9 0x2a76219864a9537 0x1ff254fc2b50d19 0x1e9c3c94aa1811e) (w 0x952551c7150f27 0x15e2552c2270456 0x2a8c16a4aa783e2 0x1e3a554c5791547))))) (q (q (q (q (w 0xbf4346478f8fa6 0x2ab621784189557 0x1e42557c59d0d1d 0x15d43c8c7b10f8a) (w 0x1ae416847b18c16 0x26664cc823c9563 0x17f2559c2fd05c9 0x10dc3474ab58b3a)) (q (w 0xc9c1948492956f 0x1d2e3e5874a9573 0x1f2c3974abb8e3e 0x2af631288f08e5f) (w 0x1e7a55fc59f0cf9 0xa141604ac193d2 0x2b162cf85e89587 0x14a2563c7c50f01))) (q (q (w 0xb5a4acc24112b2 0x12ec1a04ac98e22 0x25d64ba87389597 0x17f430081df0ad1) (w 0x2b3e2328340959b 0x1992565c4b91595 0x19aa568c53d0c46 0x82412c4ad38a7a)) (q (w 0x1c0e4f6870295ab 0x6a4f6c0db0581 0x17aa408c8191022 0x29e438f47a38f46) (w 0xec53cc32d000e 0x43c07480e5007e 0x174c2844ad7821a 0xadc3274ad98baa)))) (q (q (q (w 0x67400d4adb8d0a 0x2b761f68340833b 0xb1256fc4ff0c39 0x6bc15f4ae1853a) (w 0x2b9614e82e695c7 0x66a573c2f905c9 0xdb433549d193a2 0x2bae219868895d3)) (q (w 0xd02284c5170a11 0xd42021c1a50086 0x1dd43d44aed86ca 0x2bc621b861a95df) (w 0x1a32579c20b15c9 0x1a3444e4af5897a 0x28662e88a1895ef 0x2be624983ab0919))) (q (q (w 0x2bee06d82db0289 0x188257ec0f502d9 0xa541604aff853a 0x2c0e3e986d89603) (w 0xb4c582c9cd02dd 0x1a4c4bc865e960f 0x13924bcc6250cbf 0x28843ee4b0992f6)) (q (w 0x2c3634984751617 0x2c3e01e82c9021d 0x2c461bd838114f1 0x2bf4589c9cd05a9) (w 0x1bc1ca4b15824a 0x192a58bc48d0912 0xfd258cc2b50c2e 0xcec19b84fd02fa))))))) (q (q (q (q (q (q (w 0x171e1da85c69637 0x15d258ec27d0bfd 0x154c3014b1f8b3e 0x27dc2744b218d2a) (w 0x5b2592c4451647 0x2c0c3af4b278262 0x4c423c8b271607 0x101c1fe8a789653)) (q (w 0x148c2a181b49657 0x1f843494b2d8a52 0x2cc63c187a7165f 0x1abc3b486f3165a) (w 0xe041a480fb000e 0x1504595844701f2 0x14a429183c3004a 0x1e9c3aa87810e7a))) (q (q (w 0xd243ef87e10f8a 0x2b3a599c37b0702 0xf9c56e4acf88c2 0xdfc093847895bb) (w 0x17f411685c6966b 0xadc1704b378c06 0x25bc2744b39856a 0xf5c59ec16f1677)) (q (w 0x4940b64b3f8122 0x3d422a89e69683 0x126c23c4b4395fa 0x11dc3ae84e4968b) (w 0x1a4c52e816e968f 0x220a5a4c09d14bb 0x2bbc3b94b4b853a 0x2d3614e861c95df)))) (q (q (q (w 0x2d3e2a083dd0bc5 0x19ac5a8c5b90c9d 0x188415a81c1035a 0xd9c20b85350c36) (w 0x164c1a88aed066e 0x15aa5a9c5070d2a 0x18dc0d68b558b6a 0x19a45aa4b578c7e)) (q (w 0x18742158297035a 0x7741a08b570c36 0x2d66443841696ab 0x188415a8b510359) (w 0xcdc2ac8b590c36 0x14cc29d81dd16aa 0x1a54443889110aa 0xe441c78b530a0e))) (q (q (w 0x224442a859b0b26 0x442838695110e 0x13a450e83be871f 0xf64301889696a3) (w 0x22725a9c695078e 0x1a645aac8970b62 0x25a42724b598d3e 0x27940b849698eaa)) (q (w 0xb9c4414b5b8886 0x1a8c34e8b5496bb 0x2d8659d816c96bf 0x5b25b1c3d50bc5) (w 0x155c29a49e793ce 0x17245b3c1c116cb 0x80c31f863b035a 0x2154283838f0c36))))) (q (q (q (q (w 0xe3e34a833b1122 0x225a5b4c9a102d9 0x16c45b5c4e907aa 0x126c3ed889d0ed6) (w 0x2db63498b090fb2 0x12641e780f71655 0x139427484450882 0x1f6c3d3876b0eae)) (q (w 0x14f4291877d0f06 0x223c42988850cce 0x204c248888b0692 0x2b3c2318431111a) (w 0x186c27f86690892 0x12c19d88910c6e 0xe3c44388891126 0x2dbe23784da81ef))) (q (q (w 0x12545844b7189ba 0x2dd6445849116e7 0x6d25bbca6b16e2 0x141429185290a8e) (w 0x1abc3b4877b0de6 0x5b407d80f9000e 0x1c743e286e10f02 0x1a4c09887e50fbe)) (q (w 0x2ddc44684d91116 0x181c4478853110a 0xd24441804b0ada 0x72a5bbc89b1112) (w 0x14142914b7983b6 0x3dc5bb4b7b8ef6 0x3de1c7889315e6 0x118c4468b431025)))) (q (q (q (w 0x224431b8669159e 0xd2408f833b110e 0x6d25bbc38f1126 0x1e14294852303a6) (w 0x103422087590eea 0x1da438d86f30e9e 0x3e400386af0d62 0x279c429888501f6)) (q (w 0x47c02584db08de 0x137453588890692 0x2dfe0c2810096fb 0x1bca5c0c29d0582) (w 0x74c0da86af0ed2 0x3e42948523000e 0x1f14593878101f6 0x1a4c3ba87df0dbe))) (q (q (w 0x222c5c08883133e 0x22145be888d09b2 0x4420e860710a6 0x1b42cd84ff0096) (w 0x224c44483490d2a 0x3dc4448b77071e 0x2b3c5af888c81ef 0x2d6444d86370cd2)) (q (w 0x221c44880f7071f 0x59c41a40f78676 0x19e425182e90dbf 0x1f6c3e78b5f8cee) (w 0x22745ac86930fb2 0x18ec21c84371136 0x222c30d86230c6e 0xe44032806f0b06)))))) (q (q (q (q (q (w 0x1d62032c59d01ee 0x2c9a07bc69314b6 0x2db45ba4a5b9342 0x2dd63ee869296db) (w 0x8325bbc4ad1611 0x18842cd89b30452 0x22441c749b38d2a 0x2df619d838f910e)) (q (w 0x1dd422d87590889 0x3bc07e899f1026 0x221c00d829f01c2 0x3541604b8190aa) (w 0x22241a48b811707 0x187c31b84391136 0x141c4498b7d053e 0x221c032801b1366))) (q (q (w 0xa7c00d49b390aa 0x160c31088551703 0x19603289b3110e 0x22744d9c3071069) (w 0x2bdc5c2c49b093a 0x47c5a14af78936 0x22345b7888b0922 0x10c440988890692)) (q (w 0x18dc3348acf08c6 0x224c19d88871122 0x1f443e98b74970f 0xb0a5c5c6771713) (w 0x126c5844b8d837e 0x2bde24a8af6971f 0x2e463e887d30fb9 0xb8431f8a6f0359)))) (q (q (q (w 0x2b842c2861f037e 0xcb25c9caff053a 0x1db427247298e52 0x19dc5cac7d10fa6) (w 0x188c31d889d0936 0x126c1ea8b54972f 0x1f6c3b584e509d2 0x2e6601982be96ab)) (q (w 0x6b25cdc29d1726 0x2e7616185b5037e 0x25b4222889701de 0x1f6c3e287bf0eaa) (w 0x18fc34987d90fbe 0x2e7e44888550c46 0x2cfc40981750fe5 0x2db408f81451686))) (q (q (w 0x21545cd800b0012 0x22241a486951122 0x1f3c33c4b6d94d6 0x14fc5ce88969737) (w 0x1e04222852301de 0x13fc14b87c50eaa 0x1a4c30d861f0fbe 0x2e764488855173e)) (q (w 0x8cc33c82f10dbd 0x10dc0d6889d14de 0x188c31f863b0872 0x1b7e2ce889110aa) (w 0x6b429f85b5112d 0x187c27f82970a46 0x1f3c3c086df0c36 0x1f643ef87db0f8a))))) (q (q (q (q (w 0x2e4c441814d0d26 0x116c40980ff171a 0x244488855173a 0x2db444684d90016) (w 0x2e1c44d88890692 0x53644980650d2a 0x1b7e19d88870725 0x186c31b8b9f1135)) (q (w 0x22241a48a6b16db 0x18dc36f84d9111a 0x224c0a685830c36 0x2d920a6c0650012) (w 0x70e0d685c90386 0x2d5c29980370a69 0x18fc31d81c30342 0x70e19d85070c36))) (q (q (w 0x1940e18b7d0299 0x19644888550d2a 0x14fc0a6cb310a45 0x199236fc8970387) (w 0x11843344b318bea 0x1f644bb84e096af 0x2df62af866696cb 0x186c5c3c57d0d2d)) (q (w 0x2e7603286371727 0x26d62f189b50a45 0x1d625cfc53f07aa 0x2e4433e4ba18eea) (w 0x2e5c5c94b918d26 0x6a5d1ca6b0b3a 0x52411980b900e6 0x2c6c2e483f5053e)))) (q (q (q (w 0x160427e862115fe 0x10cc19d857d0b96 0x215434b84370c76 0x2e4c03288871122) (w 0x222c5ce8ba3111a 0x60c1fa4b1b80ca 0x1a5c5cec5cb09fa 0x1f925d1c33b086e)) (q (w 0x1a4c16b8ba58d72 0xb4c546867c974f 0x6c0a1888305e2 0x20d408f828501b6) (w 0x187c42a88870272 0x12542608437113a 0x167458d84930912 0x15fc34b413980ca))) (q (q (w 0x178a09cc13900ca 0x225c29f896d12ca 0x18545b64b1b9126 0x224c44483490272) (w 0x2db65c386208273 0x1945c980650272 0x2e1e1a488888273 0x29ac5d4c6370cd1)) (q (w 0x2e8c4094bab8892 0x112431b889b08b6 0x4e45d5888d1726 0xf1c27e413980ca) (w 0x2eae17882d29747 0x2c6e44b83d51635 0x2eb622287a70ead 0x2ebe2f18aef09c1)))))))) (q (q (q (q (q (q (q (w 0xc6a5d8c2dd0419 0x70429a4bb384fa 0x17440328696976b 0x2b3c44640658272) (w 0x224444b86690d46 0x2d5c4464139910e 0xe3c0324b578d3a 0x112433540658676)) (q (w 0x178c270838f8a7a 0x139a5dbc88907aa 0x25bc0b74bb987aa 0x2ef601a82c29777) (w 0x14f429f866b1135 0xf5427085e30892 0x1e845db4bbf9112 0x19dc3e887d30eda))) (q (q (w 0x1a6c30d86230c9e 0x2eba5dbc891113a 0x19a433384490a7a 0x14fc5358bae9783) (w 0x22241ea8bc11136 0x167414b8bb70c2a 0x16cc44988970d36 0xd042db889d0936)) (q (w 0x2ede448888700ca 0x1f4c3b687a1177d 0x187c31186770fa2 0x1a6c2ce849b176e) (w 0x22742d98893112e 0x221c03283410b6e 0x3d422247a19122 0x1a4c3ef87c50eaa)))) (q (q (q (w 0x119c1a48bb79026 0xad432784fd0892 0x2e4c44e869b1122 0x22344448893112e) (w 0x16cc1da83b10f42 0x224444383410b6e 0x26144b64b9380ca 0xb0401981ca930b)) (q (w 0x193c0d18bbf857e 0x2db65c98b6c9787 0xa744418131174d 0x2e4e142859b03ca) (w 0x19a42248467176d 0x2edc0e1889a976f 0x1a6c5c984ff0c2a 0x1e0a0e1c893112e))) (q (q (w 0x3bc2948449175a 0xafc16081af13f6 0x188427f8bc31727 0x22241a481c30c3e) (w 0x1e844468b6d0d2a 0x16dc44e85bb075a 0x1941a085b31126 0x2ec20e1c891110e)) (q (w 0x1e86310859b00da 0x14f43ef8ac70a45 0x18543338b6d8d26 0x13fc44988970d36) (w 0x2ec629e89b4975b 0x2e7c44d8bad1725 0x22241a487a109fe 0x124434a84d9111a))))) (q (q (q (q (w 0x21540e1888b0912 0x16ec1da83ad0b3a 0x16dc44e88970d36 0x1941a085b31126) (w 0x2ed20e1c891110e 0x6b432787a18ab6 0x174430d8621056a 0x16dc2dd81c30a0e)) (q (w 0x224442a80650682 0x185c5e04065910e 0x112427041c38d46 0x1f4c15f89fb0eda) (w 0x187431186770fa2 0x15f444483d50386 0x225c35180650b3a 0x16ec44e849b0d2e))) (q (q (w 0x10bc33441c38b6e 0x2e4e1a0842b0fa3 0x19444388910386 0x178c56084408387) (w 0x2b0635183d50692 0x1e943d3877109d1 0x29ac56088888f4b 0x70c560c89b0a7e)) (q (w 0x1941fd859d112e 0x1d420e1c88d1126 0x22241a4844116aa 0x2ed62e5869696ab) (w 0x2c8c22041c38386 0x14145d84b2387aa 0x1c9c3b4877b0cd6 0x2ec6228844b065a)))) (q (q (q (w 0xf541a48b230892 0x223c42988851112 0xfec2ce856d0c0e 0xe5c44b889300ca) (w 0x16cc2db889d0d3a 0x2244443840f0682 0x223403281c31116 0xd042d988971582)) (q (w 0x22340e1888b081e 0xfec2ce88871122 0x1a4a0e1c89300ca 0x1dd43f1c7e30d36) (w 0x13f422484410eb2 0x16dc1da83b1113a 0x2b3c3e84bb787f6 0x2e1c5db47d18682))) (q (q (w 0x1940e188970fa2 0x2ede4498891110e 0x10bc2168b3109f9 0x2edc2d98341159e) (w 0x70c03288871122 0x13f40c2846c976f 0xed45e0c33b08db 0x26343494bc38762)) (q (w 0x1de43e5871e931b 0xf443178505065a 0x1e142f1896d0a46 0x1f6c3ba879f0f7e) (w 0x14fc22087510eb2 0x2f0c0e143d18692 0x61c1fa471f976e 0x10ac21684fd176f)))))) (q (q (q (q (q (w 0x224438f83411787 0x2ed40e18065110e 0x1c7e31186688387 0x2c8c2248bb114d5) (w 0xe5c44483d50692 0x181c4478853110a 0x1941fd859d0ada 0x2c8e44b86a31126)) (q (w 0x10ac21786691581 0x221c4488b230682 0x224c03283fb0b3a 0x14fc2914ac1912e) (w 0x187444d84ff1647 0x110431184490cd2 0x1f3c3aa878116be 0x1f643ef87db0f8a))) (q (q (w 0x37406f80d30d26 0xed41db8417113a 0x1674443833b0b6e 0x222c44b806507f6) (w 0x2234444834909b2 0x34e44981c31582 0xf2c3aa89630bc5 0x14fc1a483d10882)) (q (w 0x2d4c0c187f287a3 0xde41df49639112 0x13fc3ed859b0e72 0x258c2f189b50f3e) (w 0x8a41e8845b1026 0x221433785c9045a 0x15b4448888f10a6 0x22241a486950b3a)))) (q (q (q (w 0x258a1e8c8970a7e 0x26d62f185e504b6 0x1ce41df831912c5 0x2c444da879f0fb6) (w 0x116c07d80f91026 0x3dc220844708ae 0x14fc1e8889d0d1a 0x10bc216889b0aca)) (q (w 0x34c1a087d1083a 0x22444478853110a 0xfec2ce8607110e 0x1364445889700ca) (w 0x2b0444688890692 0x1f42069c8930386 0x1a6c44d889d0b6e 0x2b0444680d316b2))) (q (q (w 0x1944438891112e 0x70e215866881a7 0x221c06985b31725 0x110a1e8c0651122) (w 0x29ac5aa496393c6 0x103c44583fb07a2 0x221c06985b30682 0xf4644980651122)) (q (w 0x11ea4dac0f70881 0x3e458883c502d2 0x1d5439e844701f6 0x1f4c3e287a70ebe) (w 0x2b063ee87df0fc2 0x116c5a9c1851025 0x19a444d89b516ab 0xf4444688890692))))) (q (q (q (q (w 0xd04217842b07f6 0x224444380d30b66 0x226a1e8c89300ca 0xf445ac8b5f8cd2) (w 0x16cc1a0842b085e 0x194443889101a6 0xf4606c82c081a7 0x19aa5c9c5d10d2d)) (q (w 0x16ec0d64bb18ab6 0x19a421786390682 0x8342cd4bc59762 0x105c1d685bb0022) (w 0x3644ca4bc78682 0x17442838417178e 0x2f1c2158bc4978f 0x18e414b861c978b))) (q (q (w 0x16ec3d081ad178f 0x224442a840f0682 0x17442838065110e 0x2f1406945bb81a6) (w 0x224444380650b76 0x1c8c19645bb90aa 0x178c3d786768e47 0x1ebe14b81ac8f43)) (q (w 0x14cc29a803706a1 0x14cc4c3853a978b 0x15ac0ee8bbc930f 0x261c4438bc506a2) (w 0x34c28385d10b76 0x154c33245bb9122 0x2f142ab87ae9793 0x10bc30e85d10a0e)))) (q (q (q (w 0x16ec2da85b30682 0x194443889110aa 0x1992032c0d30a0e 0x18d434440d3885e) (w 0x2f2e09882d68b77 0x1f643ed876b09cd 0x27542dd4bcd8d26 0x1a6c351889d111a)) (q (w 0x12225e7c8871122 0x222c5e8c38b0976 0x2cb4012852897a7 0x1da43bd86f30a0a) (w 0x1144225832d0e4e 0x1e0439e84e10786 0x1f6c3e287a70ed6 0x22143ec87df0fc2))) (q (q (w 0xf541a4888f10a6 0x15043b48b7a965b 0x8c0038b2b0d5e 0x11042228381080e) (w 0x1ce43a8894d0786 0x1dac3ba87db0f0a 0xf541a484e10ee6 0x2dee0ee85668a83)) (q (w 0x2cb43494bd58cd6 0x15b43038b2d9112 0x19444b8bcf072e 0x2cb25ebc49b1126) (w 0x222c1c58489092a 0xe5c2b6860717ae 0x2f3c44888870682 0x2cb64498065112e))))))) (q (q (q (q (q (q (w 0x2f5e1ec81870fe5 0x7945e54bd9912e 0x2bfc2cc82851106 0xde459984ff0c42) (w 0x214c4428bd9077e 0x1c7438c8349111e 0x1f843d3873d0fca 0x225c5e788930d26)) (q (w 0x5f43f9471980ca 0xa5c30f4bd987b2 0x1c644444bdb8c72 0x22345e98b2d111a) (w 0x22444438341165a 0x22342a088888e33 0x27d426584491116 0x18d42dd8669092a))) (q (q (w 0x221438c8b2d913a 0x15b4303888f10a6 0x221c1a083971126 0x19444b8bcf1122) (w 0x2f4e31186768e33 0x19dc5eec6230ccd 0x2f8627f852297bf 0x11145f1c0f51025)) (q (w 0x11e25f2c44908ce 0x2bfc1bc88830262 0xefa5f3c6950b22 0x13fc29185db1666) (w 0x214c442867717ce 0x1f6c3e78349111e 0x1f743e9875f0fb2 0x1cf43ef87c50f02)))) (q (q (q (w 0x2cca3afc7e10f4e 0x2f641df83791516 0x188c3af84a3106a 0x1d5439e8be50cd2) (w 0x1f7c3f087c50f4e 0x22241a48b6f0d26 0x2f3c4478853110a 0x1a544498065112e)) (q (w 0x27dc270475f8e32 0x2eb457147dd888a 0x1f7c3e287810a52 0x222427f83490d26) (w 0x1d7c445838b0b22 0x2f3c44888870682 0x1a544498065112e 0x22145e78b2d0e32))) (q (q (w 0x15b4303888f10a6 0xd041cb889300ca 0x1c6644b8891110e 0xd1c393c7270659) (w 0x13fc37585230ed2 0x18c40ea861b0336 0x19842f586230c5e 0x1f243c287a912da)) (q (w 0x13842d587730eea 0xf5429f869f175e 0x1ea627f861a8ebf 0x1e044b685230c46) (w 0x1f7c3ed87c50f7e 0x1f2629f869f0fb2 0x186c31082b50c9d 0x5361a4814c8fb3))))) (q (q (q (q (w 0x226c29f869f1112 0x1f6427f8893112e 0x2a2e44887190cde 0x16b43e2821f0f45) (w 0x196c58d87970f86 0x186c3bc86230f96 0x214c44284ff0a0a 0x1a7c2b68607111e)) (q (w 0x225c1ea88930a7e 0x138424a86888b5b 0x1df431187db0ed6 0x14fc34f852312ae) (w 0x1e5e44b83d51126 0x29ac44483490b5a 0x226c1cb889300ca 0x1f2434945ad913a))) (q (q (w 0x226c5aa889b0d3e 0x16b444688890692 0x221c1a088931516 0x16b644b87191122) (w 0x196a10fc21f1321 0x74c2a8471992d6 0x1a4a2a8c5230a52 0x2ed42d647a396ca)) (q (w 0x25ae1f38acc8f93 0x157c1128bdb0359 0x5c24c8c5fd0c02 0x2a2e38e80ef0dc2) (w 0x2441e08a1d09cd 0x2c6e31c866895c7 0x6bc596c0ef0585 0x2d9614087f29667)))) (q (q (q (w 0x19a25d6cb6f0f91 0x2f9631c8bd989e6 0x18042af8277035a 0x21545d683e70bfa) (w 0x2244443834100ca 0x2eb63e485ad0b96 0x4c409389b31105 0x101c1fe8b109367)) (q (w 0xefc2208545004e 0x1ce43a885230a52 0x1dac3ba87db0f0a 0x1a8427087dd0ee6) (w 0xc4434747518692 0x127444e88350ee7 0x13fc53587510936 0xebc4448591111a))) (q (q (w 0x2b341e383a915ba 0x214c4428bad1136 0xd044498065111e 0x16b42e58891110e) (w 0x224442a89908ea3 0x1e9c36e816e8fbb 0x2441e189918e7a 0x12443f9811f175b)) (q (w 0x1f741e383af07d6 0xe2c2cb88890692 0x2aec19647dd8b96 0x13a25f3c40d1577) (w 0xd243f98091143e 0xf1c1f584530d42 0x1364566888d1112 0x222c3ee889b0f92)))))) (q (q (q (q (q (w 0xd042d685cb0ea2 0x224c03288871122 0x1f6c39c894c8b5b 0x13842a0876b06f6) (w 0x10c42dd889d0936 0x19a41a483d50892 0x172c44488970272 0x181c4478853110a)) (q (w 0xcec44980650ada 0x1dd43b141398c6e 0x223409c86968ea3 0x1d8e56786688273) (w 0xcec44388910272 0x122209cc5ad0c6e 0x1f262c486690862 0x1a4a3eec1430925))) (q (q (w 0x1f2434b4a1f974a 0x18dc30d81391116 0x112433441398b5a 0x2e965b881388f93) (w 0x1994444853d0299 0x22445d2888d159e 0x186c27f833b110e 0x53644985ad0c6e)) (q (w 0x16ec5d2c4310cd1 0x18dc5ab4be9913a 0x2c925abc63717d2 0x1124231881301ea) (w 0xd2444b866907aa 0x14f42914be99126 0xf1c3ba85fd0f0a 0x3d42228b250eb2)))) (q (q (q (w 0x2c9622484631026 0x2fa45928b6d0cc9 0x136444688890692 0x1a545ab814d1116) (w 0x18dc30d84ff0272 0x4e62d6889300ca 0x15020a6c985112d 0x225a2a0c49b0b52)) (q (w 0x22245cb8541176a 0x223c429888514d6 0x224c09c856d0c0e 0x15062d6863b113a) (w 0x224a592c6df1125 0x172c566414d829a 0x25344ba896c96af 0x2b341e38b5092eb))) (q (q (w 0xd244ba88970b96 0x12241bc888914d6 0x19444885411116 0x188c44981391136) (w 0x196a2a0c5ad086e 0x14fc22d80f513d6 0x222444b88130692 0x2eda4f5c5cb173a)) (q (w 0x1a5a5b6c4fd0676 0xcec2a0888d13d6 0x188c44981391136 0x15062d684370866) (w 0x1b7a4f5c5a9175d 0x13fc44d88930692 0x4e444485cb0c36 0xe4a2a0c6970a82))))) (q (q (q (q (w 0x1b7e2c9859100e2 0x225a50fca1f05a5 0x27aa5cbc8931646 0x1d7e29f875f07aa) (w 0x1d7c5cf867512ad 0x131c344475f8692 0x2274446863b13d7 0xf0a5cec6990d42)) (q (w 0xf1c3f9873d0122 0x1f8456683f10f4e 0x2e744488693164a 0x227239ec6951136) (w 0x221444b875f0f2e 0x13fc5ce888f10a6 0x1e5e44983490c36 0x125424d86891139))) (q (q (w 0x13a44bb877c8fc3 0x224c2ff853d0a46 0x9fc13c87ae8efb 0x2b341e383f30efa) (w 0x1cf44468a6b0f2e 0x224442a88890692 0x226c5ce88930676 0x186c27f861f0d2a)) (q (w 0x4e444d8b9d0a82 0x255a39ec0650b5a 0x22241a4889716aa 0x9dc0d647979126) (w 0x148c29e8b1d0bfe 0xf0c39f87750f0a 0xfc41e387f30122 0xd2427f8797159a)))) (q (q (q (w 0x215426c88890dbe 0x224c44d88871122 0xde42c8473f8d2a 0xd243af897509fe) (w 0x16441bc8b508ebf 0x9e40d647978d2a 0x1e5c27f877d04fe 0x225c56683c707e6)) (q (w 0x221444483490ebe 0x2244447885510a6 0x223453586951126 0x18fc31d889d0e7e) (w 0x2e742a0873d0c46 0x1942d6833b1136 0xba418d41398272 0x1a4c58584768a83))) (q (q (w 0x18fe4ea86888b5b 0x253239ec349077d 0x89c106473f8692 0x136434b475f85b2) (w 0x1c444383930efb 0x1aa40d647978676 0x1f645e286a98ab6 0x1e5c1a083ab0d1e)) (q (w 0x186c15a88871122 0x17442c880710ebe 0x4e450c85070c42 0x196a3d7c85500ca) (w 0x221c5e28a6b0a7a 0x1f6c3df89579136 0xde4444894d0e72 0x22444c38343112e))))))))) (q (q (q (q (q (q (q (q (w 0x18041e384e88e73 0x6b43e282250ede 0x29ac4ab85570f86 0xad44438891178a) (w 0x223431b873910aa 0x2864310861b0c46 0x174403285070b22 0x1aa239cc7af0272)) (q (w 0x1aa615a889110aa 0x14cc29a80371701 0x186c34787d90d52 0x286431080710ebe) (w 0x1ce41a083ab10aa 0x141c2c88891110e 0xde09c85d100ca 0x1a6c44b85530bf9))) (q (q (w 0xea4347889d0fb2 0x22443cb83410756 0x1884038875f110e 0x18d444e46a990aa) (w 0x2234350869d1136 0x186c2c880370d52 0x4e428385d11432 0xcec5e1403780ca)) (q (w 0x4e62e580370d2a 0x1e9c3ab8b550881 0xfec1a48b970f06 0xdc27f88891126) (w 0x14f433346a98b96 0x1d643ba87850a46 0x19a422483490882 0x13fc30986a91136)))) (q (q (q (w 0x2224449803707f6 0x36406f82c08d53 0x221c09c84170e73 0x2440b74139806e) (w 0x5fc41a81270eb3 0x1fcc3f2871d0dc2 0x1b8627e83e90d26 0x220a3afc2fd0d1d)) (q (w 0x79414282dd174e 0x2e64160476f823e 0x1e1616a88828f07 0x1b400d876f0f05) (w 0xe2c25d8599091e 0x4e420784130682 0x194443889110aa 0x4e63548695006e))) (q (q (w 0x1aa65e7869f1135 0x1942e588970272 0x19430c86de8273 0x1dbe01b88870272) (w 0x1e04220835f0a45 0x2b043ef87c50eaa 0x13fc44483490d26 0x1074217876f0c3a)) (q (w 0x223c42988850682 0xdc1fd88871122 0x142a3aac88b1126 0x344522450b8656) (w 0x14260cc850881a3 0x105a151c1970545 0x147432544178652 0x193628e864c8c97))))) (q (q (q (q (w 0xd4a286c1990a19 0xc941a84353864a 0x106e194841a86a3 0x83a106c1950419) (w 0x654109420f832a 0x8460ca82108427 0x10521c9c3270725 0xca420c44158652)) (q (w 0x192628e86488833 0x1712327c51d0c9d 0xc9c1ca45c58a36 0x1dbe1938988872b) (w 0x159a2b2c5190ac9 0x14642b545678a32 0x172628d85c88ad7 0x2ab22b4c5190ad1))) (q (q (w 0x147454e47818652 0x1ebe0ca8a828f2f 0x2bb23e1c19915b1 0x147458c47db864a) (w 0x215621b8ada8fbf 0x25b20fcc18d03f1 0x14442a6496d8d3e 0x18ce28a86328a9b)) (q (w 0xe1a1c4c31f0711 0xc7c1c24387863e 0x153e288854e870b 0xa3a148c18f0521) (w 0x62c0da428f831e 0x16be28985ae836b 0x7da206c3210819 0x62c0db41f7831a)))) (q (q (q (w 0xd3e18e834e836f 0x1412281c1910a05 0x3fc5c641918322 0x25d635189aa8a0b) (w 0x7a2383c18f0e0d 0xc7c58841e9831a 0x261e1908b2a92ef 0x1a4c4c6a3175d)) (q (w 0x1ac400346af8d5e 0x1aae35580068d63 0xa2003c6ad000d 0x1b0402f40298d7a) (w 0x17e35f805e8d5b 0x66a066c6c90199 0x1b940cd46bd8dc6 0x1b06373819a8d7f))) (q (q (w 0x66a364c6e90335 0x1c84196419b8dd6 0xcb6392832c8dc7 0x1a4a1b0c72d06c1) (w 0x1f9c35246938fca 0x1b9e3f486a48dcb 0x1b42352c7eb0d49 0x1f4c02f46d18fa6)) (q (w 0x3363e980cc80bf 0xa2366c7c50d99 0x1f141b040298f8a 0x1b163d386c486c3) (w 0x1b4a356c7a70d59 0x1c7436a46d38eea 0x1ba63e587788dab 0x1aaa375c7cd0e61)))))) (q (q (q (q (q (w 0x1f3435f46ab8f9a 0x1b8e3e686e28d7f 0x1b02003c7bd000d 0x1ef439146c18f7a) (w 0x1bc63ce86f08e3b 0xcb2364c79d0d91 0x1da439a432d8f3a 0x1c8e3b487488e43)) (q (w 0x1c9a357c7690d5d 0x1c6c37b47258ed2 0x1c3638d870c8def 0x6a358c71b0d61) (w 0x67c00d41938326 0x6660cc801a833f 0x6a0cac1950035 0x21b400d4197832e))) (q (q (w 0x1c9e43c801a8e37 0x6a396c8750035 0x21f400d47319066 0x1d26438801a8e6b) (w 0x6b200dc7f10035 0x4c0d6400d801a 0x5e00b81ac8027 0x140a0d6c85b0359)) (q (w 0xc8c0c845038646 0xc8e28785028323 0x21a20c8c50f0321 0xcac2844503918a) (w 0x143628b850c8ed3 0x1f7a3bac5170f85 0x147442a4779885e 0x66619581988f3b)))) (q (q (q (w 0x1c6a0d6c8c50359 0x2354393471b9192 0x1cb6468872c8e4f 0x1cd2398c83b0e61) (w 0x23343a4473591b2 0x6e3fb801a8e93 0x148a3d3c69d171d 0x1a645af47bd9466)) (q (w 0x2274207842b0eaa 0xdc1a0842f0c7e 0x1d56448888700ca 0x199444d896b172d) (w 0x110429184490a7a 0x13fc4e989e3158e 0xfec03288910c3a 0x224c01b87550272))) (q (q (w 0x111c0b483c48f87 0x28844f189bf08f6 0x5a65ba89d3165e 0x5a23e2c2fd05c5) (w 0x1f0c309859106f2 0x222c09c83fb00ca 0x1d5419d841701be 0x224c4448349006e)) (q (w 0x1f0e0e582c482d3 0xf9c30085fd03be 0x37c0b486a9112e 0x19420b800b01b2) (w 0x4e43aa833b006e 0x2e4c09cc1390efa 0xcec39c841682d3 0x1c40b484d90726))))) (q (q (q (q (w 0x141c50c85d10b22 0x4e603280370272 0x22240b4c37f0e79 0x222c39ecb2f137e) (w 0x1a6444983c7112a 0x10dc27e889d1136 0x186c219863b0c6e 0x1d5609c88870a12)) (q (w 0x224c09c873d1129 0x1a7c2f788968e7b 0x1f4444d47cb973a 0x13f41e3873d0f96) (w 0xd043aa842d0856 0x1cf644588871122 0x180a3aac9cb05a5 0x262c11681a10ad2))) (q (q (w 0x1f360958baa8f97 0x4e444385090c35 0x1cf639e86968fa3 0x2c5a3e9c17f1069) (w 0xd0439e840f0972 0x1cf609c88871122 0x1f7e20b80df0c39 0x65a3f2c8870a12)) (q (w 0x2bf23f3c013001a 0x5e440987e98262 0xcec09c87e48fd7 0x20d23e8c7d10e7a) (w 0x125426684770256 0x1f343f588348fcb 0x267c5ba86b71396 0x1fc61da86008fd7)))) (q (q (q (w 0x227444b85bd0c7d 0x224444386990d3e 0x132c37088888fef 0x1b8619d88910fb2) (w 0x1b82419c35b13a1 0x4e439e88870a12 0x20ee1f385d68dc3 0x53242ac3e70299)) (q (w 0xc64302414d8892 0x25cc3df865b0a7a 0x21540a685bd0d1e 0x142444887d90996) (w 0x4e439e833b110e 0x1b84224889b0c46 0x27420a6c88b0fa2 0x2d2a2a3c5450a8e))) (q (q (w 0x142431082850fd6 0x227409c888b110e 0x5363e8814d0c6a 0xb840d3806d0421) (w 0x89c10846e185c6 0x37417387eb85c6 0x20ec34b48558022 0x26342f4483b89fa)) (q (w 0xcec42a841690b7 0x185c1e8841690d3 0x1f4439e833b029a 0x4c40488b06829b) (w 0xba417e88891106 0x188434787f3050a 0x225c26585bd030e 0x226c34c869f113a))))))) (q (q (q (q (q (q (w 0x4e439e88870a12 0x221c2848afe90db 0x15c433f48718272 0x28844fc82d508f2) (w 0xbc436c88759396 0x20d40988afd0946 0x220c0c2817f1026 0x21b431a889d10e2)) (q (w 0x21b63118139112a 0x11ec438cb0302dd 0x220c098837f0122 0x1a3c3f982fd1112) (w 0x225c26585bd030e 0x226c34c869f113a 0xa44357870890f3 0x2ca406082ab01e6))) (q (q (w 0x22140c281591026 0x7d42b8812b10a6 0x1f3c3e682d50cfe 0x4ac17886d50d72) (w 0x1f9441a8765027a 0x22544458495099a 0x30644e83fb0c46 0xbc443a87530885)) (q (w 0x20d409880f50946 0x6140bf84491026 0x21a444180c109fa 0x227434d889707ce) (w 0xfec30b88790c6a 0x1f44311814d10da 0x1cf409c88950c0e 0x57c0a240c19116)))) (q (q (q (w 0x22443ec868f05b6 0x2bf20a6c62101b6 0x204c148c99f0d6e 0xea427e814d08ce) (w 0x122408f838d075a 0xcec443850915f2 0xe34247414d8976 0x13365c384408557)) (q (w 0x26d22b8c4bb1075 0x15c422488890692 0x4e4449814d07f6 0x11b20a6c73d0182) (w 0x226c34f889707ce 0x1cf406084bb0676 0x1aa444b446d829a 0x322b8c3b107ce))) (q (q (w 0x225c302827704fa 0xe341d681970d52 0x122406d86390cc6 0x221c57c861b0c42) (w 0x244444467f9122 0x1fcc07a81710fa3 0x13343ad898f030e 0x119c409867f07f6)) (q (w 0x11b42b884fd0892 0x221c2848893029a 0x1cf406084bb0272 0x5363aa86d88183) (w 0x261a236c9f10789 0x10b457844cd80a6 0x187421786208cff 0x227434c889a8e7b))))) (q (q (q (q (w 0xf123f2c63b0c6e 0x244093883b9322 0x61c0bf87f3106a 0x1364445837f10d3) (w 0x22241a48139112a 0x1a5a060c8930182 0x21d644b886d8b9a 0x2cbc3c98879963e)) (q (w 0x13fc44e888906fe 0x131c33f88951116 0x4cc0fb487d8972 0x27ac43c889c9193) (w 0x2cbc3c985750b3a 0x2db243cc37f09fe 0x25ae21980c110da 0x225458b888b10f2))) (q (q (w 0x221c448834110fa 0x262a43cc1390182 0x26ae2fe8603045a 0x225c58f8793165d) (w 0x21e444449f1912a 0x186c43e896a90f3 0x22441a080c110f2 0x2eda43cc139110e)) (q (w 0x25ae06086970b9a 0x280c37a88c90d4d 0xd1410d83a50e4a 0x11d423d80550696) (w 0xf041df85750af6 0x267c4df87930ea2 0x214c442888f165e 0x25ac27e46f586fe)))) (q (q (q (w 0xd0443e88790856 0x4e406088871122 0x1a3411885c490f3 0x1ac2464c9eb10fb) (w 0x25ae0b880fb01f2 0x29e2519c6371791 0x2cd2522c34b068a 0x28843e98a838946)) (q (w 0x1364445888916ea 0x1f4e09c889510f2 0x11ec2ba83fb0f51 0x16745ba8a210f1e) (w 0x18ec34689eb1366 0xd043e9889d13aa 0x22241bf88871122 0x225443c84d91116))) (q (q (w 0x1ad42f447a98272 0x21e606c84168fa7 0x186a4d2c3fb1349 0x1a5a4f5c017082e) (w 0xb5254ec5cd09e6 0x345204aad960a 0x187a560c013002e 0x156c4f54ad987f6)) (q (w 0xc2c34b86670a56 0x26441e0452b8c6a 0x26cc4f5c0911323 0x2441ec899095b7) (w 0x2bc60938afc95db 0x6140bf8813106a 0x2c2e4cf86b7160f 0xb4c2ba828515bd)))))) (q (q (q (q (q (w 0x2bf436c89cb0f1e 0x2b7e17482fd1106 0x2cda588c63517b1 0x116c4b14b198aa6) (w 0x5ac40989638db6 0x72457080ef01fe 0x47c0a18a410122 0x2c7e0e48a4095c3)) (q (w 0x1ca431785410cf1 0x98c0eb85490d66 0xbb42f485e304b6 0x1e7c5ba89f90b3e) (w 0x152c38342ed92e6 0x197c32d80c7054e 0x2e844b987bf0886 0xb5416981eb133e))) (q (q (w 0x18fc347862305d2 0x272c5aa82ed113a 0x221c570888316ea 0x214c442888f1122) (w 0x30409c88950c0e 0x2c2c44584bb072e 0x31e3f9811f0f52 0x31a0f5c59f10b5)) (q (w 0x225c44483fb0826 0xec41f38489091e 0x13641e383e90752 0x1ea4585888b0976) (w 0x12ec5e040c79136 0x1ea4585888b09b2 0x2bf440940c7818e 0x76c15f42ed830a)))) (q (q (q (w 0x199c1748a7e8a83 0x178c12d853d0636 0x225c1ec859f0bd2 0x1ad434b85cd1112) (w 0x5c436c86dd13f2 0x61440980f50fa2 0x225426c81870fe6 0x47c1fd848c8fa3)) (q (w 0x1fac5724ae18886 0x1f4444e47eb853a 0x5142ad80128fa3 0x57c18582fd0cce) (w 0x2b96244848f0826 0x18d41d685c30d1a 0x12ec06387d10b76 0x2244585888b09b2))) (q (q (w 0x31e3d480c10272 0x1a6444b8a331135 0x10c4263889d0d36 0x226c2308a328f53) (w 0x1f4634d8699112e 0x26ce4d98adf16a5 0x167444a888906fe 0x1ea434681390c7e)) (q (w 0xd043e8889d0fca 0x30406388871122 0x28cc3be888a9467 0x1f4444e88c90b9a) (w 0x221c1a087e50f52 0x31c06081391122 0x173458c889a8f53 0x1aa444e88970d32))))) (q (q (q (q (w 0x224444383b513aa 0x1ea42b880c10272 0x1a7c43a47d1818e 0x1a34572852a8fcb) (w 0x22741d685c30c6a 0xcec448869b0d52 0x1f4406087e51136 0x30443a80c70f52)) (q (w 0xc3c2ab8ac08a57 0x18f42de868f0bfa 0x1a7c3fb889d112e 0x15c406088910d32) (w 0x1a543e880c70f52 0x26cc34647e58a56 0x1aa444e859d0c6a 0xdfc3e880c70d36))) (q (q (w 0x14ac26c888b1112 0x1f9444d8139112a 0x1e544c78b068d53 0x2f142ce84ff0aea) (w 0x1aa444b85530bfa 0x222c1bf87e51136 0x14ac34a84d91112 0x30409c8895110e)) (q (w 0x31e06387a90ae2 0x236046834d0785 0x11e409cc40b12ed 0x288c221452b88ee) (w 0x101422d80f508ee 0x61440981270ae3 0x132441a80c71132 0x226c24a84b91116)))) (q (q (q (w 0x132644388910682 0x22441a084371749 0x11da264c4c9110e 0x204c0938afd1606) (w 0x27940b546a9830a 0x166c11485c88f2b 0x1f4612d831a8f53 0x101458380f512c5)) (q (w 0x178a3f2c1851026 0x64a3fbc6890b3a 0xa144d348758062 0x267c5d084429193) (w 0x1e2a4d9c0f512c7 0x3d45ad4a238e4a 0x29f43054a3388b6 0x2b960488a5c95bf))) (q (q (w 0x2262592c09102e1 0x2ca644d80c70fca 0x2802595c3f509f9 0xbb2500c3490122) (w 0x123408f8693131e 0x26cc40942ed89b2 0x2d5417683fb030a 0x2ca4445889b0992)) (q (w 0x2ca6436889285db 0x61440980911465 0x1df25a5c3fb166f 0x16a44e84b518b96) (w 0x1c7c30545ab8b56 0x27061a489c08e3f 0x178a5a9c98d0bc5 0x172c1fa4b558b3e)))))))) (q (q (q (q (q (q (q (w 0x19a25afc4fd0d2e 0x17c40694b6d8c82 0x13f45af83f5162e 0x2d7e26c869708c2) (w 0x5fc41a84a30d51 0x2db444e86a9880a 0x22441a082ed08c2 0x31c44c888b110e)) (q (w 0x1ac4395834e96db 0x1cae43e8688869f 0x61c5af487d8c82 0x22441a082ed0992) (w 0x1a22176cb6d110e 0x128c23b44c98c82 0xadc3474b5f824e 0x1a3c15b864a96db))) (q (q (w 0x1544c34b818d12 0x15ec4a683c10696 0x214c447837f0dea 0x270c5ba878f07aa) (w 0x4cc52246f5933e 0xa141fd82d30882 0x7d427f873d0c36 0xba42bc85750682)) (q (w 0x1a342ce85bd1106 0x126421387e115ee 0x223c4488887092a 0xdfc3118853110a) (w 0x15d410d85ae8267 0x13fc3cc87e18af6 0xf3c1e4861b0e3a 0x11d427083fb07fa)))) (q (q (q (w 0x28843c789bd0266 0x2dd44cf86b913c6 0x223c1bf869313a6 0x188c2ec889d110a) (w 0x291614086048267 0xc2c560c8911581 0x12545c2868e95ef 0x16406286b0970b)) (q (w 0x2e1e1bf857908f6 0x1382586c37f1619 0x26f422084750776 0x2dd44cf89e31442) (w 0x26c53c4b8d93a6 0x2e5e1ea87a2971f 0x153632d81d90a99 0x258428086090cbe))) (q (q (w 0x1e243cc87e113a6 0x2c3420186e30e3a 0x18265ba878f06fe 0x172c3ccc2810c01) (w 0xf5c5b286008fc3 0x2c745604b99878e 0xa041f94b9d8456 0x2e9e2028b8c973f)) (q (w 0x134626884d30681 0x2eae2c8837908e9 0xdc28385d107f6 0x2ede0e082c2975f) (w 0x18243f987e11129 0xf1c1e783c907ae 0x223c4cf89bd09c2 0x2baa3f0c5d9110a))))) (q (q (q (q (w 0x9e45604aeb8862 0x2bac5c0427f84fe 0xf3c1e486089783 0x167c33b460989c2) (w 0x20d40bb88129787 0x139c274849d08be 0x2fa65358b96979f 0xf544cf89bd179d)) (q (w 0x8c2954bcf9136 0x20d40938b6902de 0x139c1eb87f302ea 0x1f820bac853111e) (w 0x2ad23f0c89d0b62 0x189432d86770a7a 0x27e44e989610fc2 0x26f427083c716ea))) (q (q (w 0x66a3f0c5cb133e 0x19ec15681d90b4e 0x25e4392865b0cee 0x2c3430484030c4a) (w 0xf3c1e487e1112a 0x25844fc8a6b09c2 0x267c4e98b75137a 0x226c4298885111e)) (q (w 0x22520eccbcf112e 0x22142ce85b1170e 0x2e64274460990a6 0x224c39485cd0c12) (w 0x11041a4834b068a 0x26f43c784050886 0x267c5ba8ba10ea2 0x125c24c8885111e)))) (q (q (q (w 0x225c0ec849b113a 0x1b7a0ecca6b179e 0xdb42ff4609866a 0x17444b347e18c02) (w 0x141c3048bae92cf 0x182623788870ba2 0x227255ac2810c05 0x108c1a086770b7a)) (q (w 0x16744488887083a 0x2e1e28387d88847 0x1a9c23c80530789 0x1114294802712ee) (w 0x1c94501877b0322 0x270c4de84e10792 0x267c4f18ac71442 0xff420389d316ea))) (q (q (w 0x224c5ccc349171a 0xcdc1aa8b87175f 0x22442b685b100ca 0x22644298885111e) (w 0xfec5f4889703b2 0xf125e7ca6b171a 0x2fae1a584450046 0x1641e783c9130e)) (q (w 0x26f423c857909c2 0x278c510878f1386 0xdfc4e98b75133e 0x223c2ce8bcf112a) (w 0x2f3e5358b8d10a6 0x1b7c5cc85071125 0x172c01b833506aa 0x221444788870ada)))))) (q (q (q (q (q (w 0xfec44c846f10a6 0xd241914b99971a 0x1645f6c3c50af6 0x1dec5f586a700a6) (w 0xf3c1e487251406 0x270c4de847909c2 0x267c4f18a210f1e 0x22541bf89d316ea)) (q (w 0x101c1fe8bcf1732 0x214c442888f171a 0x2fa444b8a6b03b2 0x1fcc2e687989733) (w 0x22523ccc3c707ae 0x141c2c84bcf92ce 0x18ca5f7c5d117d3 0x18ce32d8661055e))) (q (q (w 0x2fc622084711299 0x224c19186f5179d 0x223c392877b1132 0x18cc29e8349110a) (w 0xd0c1a2832d0f72 0x278c4b089c317e2 0x221444789d3133e 0x1bd624b849b0932)) (q (w 0x1c941aa813312ad 0x15d427f83230ef6 0x16742d8889506fe 0x125c24c8885111e) (w 0x173444c849b113a 0x29ac37a88971126 0x258444d81d91732 0x1dcc5ba878f13a6)))) (q (q (q (w 0x227424e8835092a 0x2252099cb990936 0x125e2ce85b10af2 0x1a3c5c282e90f09) (w 0xf3c4c38055092e 0x11cc5f583bf078a 0x1e3c4e1844108e2 0x2dd44cf86b913c6)) (q (w 0x4cc1a4869313a6 0x214c44786f5112e 0x227424c84951136 0x29ac0ec8b990936) (w 0x4ce31e861c80ab 0x25c1e241d9852e 0xf2439486b10706 0x225407d84e9079e))) (q (q (w 0x214c442888f0b62 0x74400f81b488e3 0x15141b083c30a4e 0x223c378832d079e) (w 0x2f8a00fcac7110a 0x2274256883502ee 0x267c4de89c308e2 0x110422280c90842)) (q (w 0x7461a489d313c6 0xd861cf839b077d 0x11c634a85cb162d 0x17f42ff827f07e5) (w 0x2e0419b833b08e2 0x188c15b865b0a7a 0x226c443868f0d12 0xf5c5b2860484ff))))) (q (q (q (q (w 0x8c3584471878e 0x125e1e183bf00ae 0x111422080c908e2 0x2214429834914d6) (w 0x196c29e85450e52 0x181c13f889d0c4a 0xd8400f874d081a 0xfec21080c903a2)) (q (w 0x25844e18441088a 0xd244e9899f13c6 0x137444d8885111e 0x29ac24a80551116) (w 0x188c185868c803f 0x14f42ab865b1582 0x173424a82810c06 0x258444985bf0fe6))) (q (q (w 0x259a0e8c3c713a6 0x15544d58b87134a 0x9fe2e68335066e 0x110422280c90819) (w 0x22542ba83bb08e3 0x2264191827f00ca 0xf1c2ce88931122 0x18942a6897884ff)) (q (w 0x1e243bd874b04fe 0x129437187251406 0xf241eb81d1113a 0x226c442888f079e) (w 0x7c2ec8a6b00aa 0x1e3c4e9896113c6 0x125c3a7405596ea 0x110422280c9081a)))) (q (q (q (w 0x1942aa89668193 0x29ac02a84e883a3 0x225202ac99f137a 0xd0c1dd81d10aea) (w 0x1dec3a5832308e2 0x223c1e787251406 0x22642ce8893110a 0x9fe1d6839483a3)) (q (w 0x12661e783450191 0x26f427487991125 0x15400f8a6b133e 0x15655d8470803f) (w 0x221c1a0840f006d 0x1d9c25a44719122 0xf544be44b58e3a 0x7c2a6c8970a8b))) (q (q (w 0x2b0c307401f94d6 0x16cc1c585908de3 0xefc02b83888deb 0x172c4dc40578786) (w 0x17ac1d2821e8e97 0xe6c2ba421f8bc6 0x7c58443a5874a 0x1d3e1c58470803f)) (q (w 0x19ea3c2c6811489 0x18945e14799972a 0x7e535801e8f73 0x17224abc3790781) (w 0x166c0328229066a 0x26962e8850717d2 0xd9e29d83670a69 0x1f124dcc29d0c3d))))))) (q (q (q (q (w 0x12b427247c5853a 0x2aee04b8a78948b 0x141c5f483ab0dbd 0x2e1e4e3816c970b) (w 0x2e561b583710e95 0xb925ccc5b10ebd 0x10625e1c20b0276 0x2f445e7c48f01ba)) (q (w 0x136419d84bb0716 0x2fd620c848897e7 0xd2429e85331125 0xd842f184ff0686) (w 0x2c921b0c3cb074a 0x204c3f983a581ea 0x7c4468185030e 0x110200fc693131e))) (q (q (w 0xfec2204bf78692 0x2fee07a8a5e97f3 0x1fcc4098bfd8122 0x215606f885497ff) (w 0x1722600c17f09ad 0x300e2cd85910402 0xbe4602c20105c9 0xf2c2d485e2980f)) (q (w 0xfb41f382ec8797 0x15544d54c0989fa 0x2e02605c3350b9a 0xe542474b818b7a) (w 0x106400880dd181b 0x15542854c0f962e 0x16c42e5874b0dbe 0x304e14e82be9823)))) (q (w 0x17aa60aca290781 0x2ad43f94c178fa2 0x75c2a74c1987ae 0x157458e4c1b8bd2) (w 0xe2c11383411582 0x16442c986410c86 0x16c42e58a990d1e 0x60ec891110e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(15,1116988373690081326),(20,127242025229758921382625287),(27,8966176081197418266670),(33,7822338328240803946633),(42,56826809262115181792088767077741543490),(43,827043686533867342118183862342),(47,126033247002113479417102347),(50,8966185102140568354862),(70,12322888955985366491143),(96,8966153571445618622510),(99,1094498417932353582),(100,465561775529085388878419438548524751929378),(102,126033542186047456325828627),(104,116560246309013),(105,1121523865061335251),(123,2809984),(153,1139544311555596466),(155,707150362641645626),(156,19109680905699008494701080303833989126),(158,3383643),(164,119859250954395),(165,107214867234971),(166,1292566082363998234),(180,12322906983029065515087),(186,263429279248475353647284984957457466743735625947086894),(200,194621209395299),(201,873790146729820294),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(205,14905419600110310195234),(206,873791246241448070),(207,873797843311214726),(214,107214464712872),(218,1324083581899038726),(219,1324114368224616454),(225,136905573966035),(229,1035923583082487942),(232,2219309479973021544785697662586943191173429567843069427758),(236,139104530219189),(244,2170465435547780508135207559380998),(245,4722929494952654798896),(251,10994520702001000833034),(252,10994736874783114616842),(262,837765199746654346),(263,1053944579064430763),(264,1053937981860438154),(265,1053944578930204810),(271,4103511361706824287961998168311513385435463746),(319,130307833028746),(327,1378133375302656018),(328,8590147609),(337,1089973376486105234),(341,8191345281055344246923),(374,8301953677456122576942),(401,194621209362531),(406,14794739153262386675778),(423,2068998919981883390543564107759622),(424,13423403142),(425,15436669062),(432,33618574548148491430177975393356316481088771432494),(435,1071983720075436198),(450,12175256455500821782538),(451,12175328513094859710474),(452,12175328519691929477130),(455,16710967385),(457,119860459298954),(458,128656552321162),(466,157235464577041),(485,111225898334040836526432333),(488,14161428627),(518,12470512453668838203410),(522,133055538430163),(523,119860996235410),(524,133055135768722),(525,1089990970819895442),(529,63143218447342015347797437398263685166),(566,1544778107864006670),(568,73450914497703847856029742),(587,8296332496021207130562548075782162),(588,465561775529102720643579935646676314243106),(602,2515266406971510306941989988876316),(612,1139547610761887957),(614,2028466290540331967985382676619270),(616,9335079443521531822237),(641,125903880405126),(642,11342651527),(644,128658297348290),(645,16242229475),(646,133056612294850),(661,470969905499487010437540806338517494087686),(672,11946827945),(674,576522881220673615),(675,20106703344301110340738612848971055138),(678,72541969220329485929930798),(679,13282196222757367775272),(680,7302553858654636807934968194465862),(690,1117024664621465800),(691,1080992019110232232),(692,1117020816129196200),(693,1117024664621220008),(696,4464630030378501095449),(725,20771479616325677961960456857401491490),(726,576511335945879578),(727,13429788193594314162220),(733,1139547611231781084),(738,1080994218401956012),(739,9298226494919463903404),(740,1135039063399170220),(772,7018315433057865028904292325220398),(793,7627107077052457967525339046019156),(799,76473561164708137047490754),(804,1135043461982863540),(805,1117027414004367540),(806,1135041812513849524),(807,1135043461982617780),(815,576527280542253112),(831,133605831188693),(841,3539072),(850,15053124196676699816032),(851,14351864145614343323654),(852,8301818528231655694382),(853,14499438098204019736582),(854,128451098641342737766514699),(855,14942159955973048975366),(856,15089733908562725388294),(857,15089887040847405711394),(858,3481969),(859,3514655),(860,3547451),(861,3121523),(862,14315123789751604543522),(863,14499591230488700059682),(864,14647165183078376472610),(866,3481873),(867,3514641),(868,14794739135668052885538),(870,3449113),(872,3416349),(873,3514653),(874,3547421),(875,3383583),(879,71939794188743398680789186),(880,8633923006042501169326),(881,14499591248083033849922),(882,14757976291497346990176),(883,14905550244087023403104),(884,3187043),(885,3219787),(886,8228094636420488282251),(888,1666414333284737106),(890,8892402629447102718157),(891,3350827),(892,3383599),(895,2482304),(897,11179303431549678649392),(899,34458075442046894512341010),(902,3350841),(903,3383611),(904,2580783),(905,1418697662014439474),(908,13023977843319485825112),(909,1035908187906162790),(910,14647165200672710262850),(911,13651712129607257571410),(912,3318091),(913,3318097),(914,14942313105852063088706),(915,1089951383434608754),(916,15052993570294320398402),(917,9335151511563212128460),(918,1080944184179867760),(919,3187019),(920,702641815480746012),(922,1116972981198831736),(924,1728659),(926,133605831123122),(927,12322934004627232383050),(932,1053922586415644778),(933,1139543212648366288),(935,73450914497703298100215854),(936,3514715),(938,1878034033922162714),(940,157235464585233),(942,2892123),(943,139104060407995),(945,9187577552375861838018),(948,15705358563),(951,1026940026280878283),(953,139104060407965),(954,131406874820783),(956,136355885244595),(958,15973753051),(959,3039591),(960,134706416476306),(961,1458311),(962,76473598080716481358332049),(966,1661887643309064234),(967,3416427),(968,3039595),(969,3481963),(970,188567989174286),(971,1117027414004408500),(972,38690238436157450242162748),(974,136355885326525),(976,316950433269073898775002185808),(977,576514084792107088),(978,1661898637754171472),(979,68725987041368),(980,623994324130726197704858894538),(982,15200693644016407478328),(983,1053944579265749130),(984,35063092006408789468790858),(988,940873120095347694268727517276),(990,1544791853705740358),(992,3121529),(993,8486304010308852826246),(994,139104529899674),(996,16712106073),(997,41875712501565594377366083963352350920),(998,11585118278274758623261),(1000,1540145),(1001,15680308985535077679152),(1004,76171477315282266889027794),(1005,14564253830),(1006,8191340772507713495179),(1007,9003105606939157627091),(1008,1085498367919333552),(1009,28723617905),(1010,8301818526032632438830),(1011,68915929865480813025755282),(1012,157236270161945),(1013,8966171564951662182538),(1016,8892402621749313249456),(1019,911200342475132477885666623568),(1032,684627416971264024),(1049,16617155289764583561958767352223170594),(1053,355825057190330382),(1066,1053958323832209555),(1068,837749804301860922),(1069,576522881958805552),(1071,80273610948686),(1073,981864992377716826),(1075,1008886590141939808),(1076,68008497230131543767826478),(1078,16175128798),(1080,23286988814),(1082,873790146729861258),(1084,119860996235415),(1086,76473745650166570851934412),(1088,1135006073687965820),(1124,417815),(1189,8264925050529462878257),(1190,12322934001327489499206),(1191,196819561537603),(1192,196819561537571),(1193,8412692695292954902722),(1194,1360113478899417105),(1195,1504313881341321230),(1196,31133455732192963578871822),(1197,9150621011627119288416),(1198,9150666047626010296409),(1199,2941215),(1200,3449209),(1201,70374650429462),(1202,3088753),(1203,1094503917638443206),(1204,1544805047442571352),(1205,15090724718074006716426),(1206,13872496542763753201752),(1207,2892063),(1208,23689609230),(1209,3383424),(1210,1585329197751664657),(1211,2028466290842674116885172300431366),(1212,4722929499351238246456),(1213,2891904),(1214,70375254458448),(1215,8855473062466563088465),(1216,3481959),(1217,1914086473058533414),(1218,4722911482203815600216),(1219,247615513981974117185715519494),(1220,34156139369260889183813712),(1221,1135037413930401964),(1222,3022976),(1223,3547423),(1224,360331405865205774),(1225,8781708627814261244046),(1226,16308986006),(1227,11745304711),(1228,1661854653933240334),(1229,133603280773290),(1230,8855419025868775497821),(1231,3506304),(1232,2351232),(1233,2482463),(1234,623995230898868875571689275438),(1235,1458199),(1236,130857723322563),(1237,76171219038350535755956428),(1238,157236270161934),(1239,1080956830509564006),(1240,11142315338119512449038),(1241,70374650429465),(1242,70374650429510),(1243,20334198798),(1244,134156727763131),(1245,3121505),(1246,3514721),(1247,3481935),(1248,576517382521610254),(1249,3514703),(1250,2744623),(1251,1292603468309823568),(1252,2842939),(1253,3416379),(1254,2580767),(1255,1134987379708313724),(1256,2028448957264014187371642338213922),(1257,3440768),(1258,9335079445721964413122),(1259,1071983716719780010),(1260,3481903),(1261,1914056233065955342),(1262,122060556427459),(1263,199018786103370),(1264,16980418780),(1265,3449175),(1266,2810143),(1267,48383209455638),(1268,3383639),(1269,360331405865205777),(1270,10403102867),(1271,3547439),(1272,594281947437473454887581335598),(1273,8781442908839042203787),(1274,9335079443522806939842),(1275,2892119),(1276,3416445),(1277,1121529912374952103),(1278,1040456870933176495),(1279,1135006074023149614),(1280,3800425639383830544401),(1281,14315123807345938333762),(1282,16980418748),(1283,139104933011672),(1284,12550815917),(1285,133606032556210),(1286,103366643826827),(1287,2892079),(1288,1589797059895279630),(1289,67706745750898610778406958),(1290,8781708627814328426662),(1291,16174776495),(1292,1094504467595583658),(1293,3383631),(1294,2892111),(1295,576493741612089370),(1296,3416411),(1297,13318999627365622546498),(1298,9298280537558256320614),(1299,1135004421198839854),(1300,2744607),(1301,1292577078822617102),(1302,136354475286653),(1303,136354475286641),(1304,9335137999663073435824),(1305,66525956612110),(1306,127558852591791),(1307,6419827264107107762190),(1308,12685058214),(1309,48383209422862),(1310,1071983716652630158),(1311,130857387450534),(1312,783706608773414958),(1313,8634085096041432768608),(1314,12987084357369814777885),(1315,1008926173768187931),(1316,1117019166458519654),(1317,16309330130),(1318,20334166030),(1319,216198623187353614),(1320,8892402627796627202221),(1321,8892402614600339890343),(1322,614091106047893552814687125672),(1323,130853629141134),(1324,1035930179346415643),(1325,70374851567638),(1326,8590147598),(1327,8590114830),(1328,136355549806721),(1329,12550840490),(1330,2040037),(1331,12550611091),(1332,1085498366644265136),(1333,1116988371609788462),(1334,9298167939323382202461),(1335,1071985917487980717),(1336,3383659),(1337,94905289007684416478355482),(1338,3449203),(1339,8265127736155013578896),(1340,2028448957264014187361744988487686),(1341,2028404384168011861222355525255174),(1342,3416435),(1343,14020628948305098670140),(1344,1071952929991278727),(1345,12765709907790410670109),(1346,9297996781648163995804),(1347,1135039609732145308),(1348,9150422825756194070571),(1349,29059375118),(1350,3121467),(1351,1071985919098314891),(1352,1071985919098437741),(1353,1071985919098216587),(1354,111225898279992692725637137),(1355,111225898279992692725645329),(1356,1139544862318485724),(1357,626466576841461225469628711106),(1358,132506655138009),(1359,1139531664621740211),(1360,1008885487811026959),(1361,1634839654044090394),(1362,1071960626908471438),(1363,13355929156954310008879),(1364,32644945066126123295129626),(1365,139104597278907),(1366,270248416054034446),(1367,139102986403949),(1368,1950091627960090666),(1369,139100771664026),(1370,1085498367650955409),(1371,1139545411738575036),(1372,122060489121946),(1373,16617053865335653605904364093481017350),(1374,1134973634403524686),(1375,114852675792884724251983932),(1376,810743601982406702),(1377,1228851),(1378,111225898334040836727767088),(1379,3449191),(1380,1364623126042066970),(1381,8412728729038447247554),(1382,614091106047893552814687387848),(1383,9187505493132019597506),(1384,136903694131305),(1385,16711876713),(1386,8781708621216587301003),(1387,3122240455364105195389349438561857214248787978),(1388,134156727500883),(1389,5131917623650353311991756547801105),(1390,8892357587952331268290),(1391,1878064824006230098),(1392,103371348922331841928847382),(1393,38689205310393584729014289),(1394,70374045990929),(1395,102815948423322),(1396,136903694885065),(1397,139104060383445),(1398,508950193568432145),(1399,3023201),(1400,157236269916185),(1401,1094503914617913483),(1402,1139544861244612796),(1403,9334903777295661858862),(1404,999919527894032538),(1405,851278746333962378),(1406,19193348121),(1407,133605831098555),(1408,12147933331),(1409,2842911),(1410,21139505166),(1411,1288153200163774510),(1412,70375254491224),(1413,1013405582260658222),(1414,4722848418613416312911),(1415,84629271881429188815798289),(1416,1139547611231690975),(1417,1292566082363932698),(1418,270248416054059033),(1419,70730351792736862400512194),(1420,5111783787106347402141422310891728),(1421,136905506881717),(1422,1085498367919587497),(1423,8523179480207995256878),(1424,9187564043226112983216),(1425,13208413754460270772294),(1426,157235464552465),(1427,157236270161942),(1428,1085489567664750638),(1429,594279229125681134248666923152),(1430,1359895),(1431,3473536),(1432,9187577559523492823249),(1433,319511),(1434,12765628834750780792861),(1435,68008497365241182191730705),(1436,134702725243050),(1437,1292603468309790800),(1438,4722803380417380696078),(1439,4722803380417313587217),(1440,157234122432534),(1441,53331011780633),(1442,12765709902292852490266),(1443,38689205310399632647012378),(1444,70374046162970),(1445,68009862663014857425928209),(1446,134156727894203),(1447,111225898279994892151955529),(1448,132506923573467),(1449,576522881959002192),(1450,111225898334040836727963728),(1451,614091105974102072920221810888),(1452,8744815132516929183790),(1453,48384014729230),(1454,6567824610044586442798),(1455,1558314196654506013),(1456,4722803380417380696086),(1457,111225898279994892219064399),(1458,1085464828652666896),(1459,1085498367583994025),(1460,8590147606),(1461,871582329626128043014913384494),(1462,1139545411738632373),(1463,15034212443),(1464,14966071387),(1465,121504625598552),(1466,3408000),(1467,576529478290440221),(1468,1035925232752582790),(1469,8855486620552901755047),(1470,136905574195369),(1471,123705192759430),(1472,76473708765689470978261197),(1473,11946647699),(1474,601710798886883559748635672770),(1475,4722803382616403951638),(1476,3121280),(1477,576529479565672540),(1478,38689205310399632647012431),(1479,16617053865335653605904364093481017354),(1480,576529479028670524),(1481,15772475614),(1482,1139543212648243401),(1483,4722875442960026763343),(1484,1139543212648267963),(1485,15200693646216236204092),(1486,4888650045273935910974759581892654),(1487,8892339564757191819441),(1488,3514711),(1489,1013431976714764369),(1490,136905574031573),(1491,38689869415704834284912719),(1492,136905506881749),(1493,856726446979671893620418109522),(1494,360331405596770321),(1495,1410026111547768670588736678047967659454751460512659521570),(1496,136904701575337),(1497,16174776489),(1498,16175161566),(1499,15503532182),(1500,12987084350772745044047),(1501,23689641998),(1502,13356023943),(1503,126455783997608),(1504,9335169527061367455961),(1505,1058449279075721355),(1506,8781695141208057774274),(1507,136905506963637),(1508,1121530463808970968),(1509,1414180314733232170),(1510,70375254491216),(1511,73148203431966120884199626),(1512,8670983146620136865997),(1513,14020628948305098670172),(1514,75264487744119319828168871),(1515,8301818521632304128046),(1516,136905574064351),(1517,136905506832565),(1518,16712007797),(1519,114857140386843969637417052),(1520,1612413468148555846),(1521,95667712540695),(1522,1121529912979349685),(1523,2312442310028077872559061452996626),(1524,8966189606292300816586),(1525,12619077197076688879623),(1526,7343108839019231020102471215562766),(1527,1094504467595583690),(1528,6937411062550847410361965424009286),(1529,1090000317541212365),(1530,73148203431966120884125842),(1531,1540287703315791951),(1532,188030649040966),(1533,8590139406),(1534,70374045982737),(1535,6420151563967712059438),(1536,9298172444576438714572),(1537,623994324130717185556325417147),(1538,1058449279075852442),(1539,129205167038618),(1540,596755109204251894796451315758),(1541,9298244509318174605513),(1542,70730351792736861997449354),(1543,599233709365916789913710854338),(1544,5132048865549338324706838684704962),(1545,16308986022),(1546,1292577078822649870),(1547,13577650385356503973968),(1548,4888650044064124580044961762369582),(1549,61151789790512366756024142182096699464),(1550,5132066196709888356066082367586350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1314553,get4 s1314553 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1314553 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c02b872f1405 0xf5439f84510692 0x15743a5473f884a 0x139c1e383d5112e) (w 0x12544fa899f137a 0x153e511854e983f 0x75c1af84a50952 0x178c2f484e709d2)) (q (w 0x2cbc4cf86b5137a 0x30864dd867c9447 0x308e25682f109ce 0x2c62612c5bd0d11) (w 0xf1c1ea88970b9a 0x1e143324b199122 0x112444b87f30aba 0x2c241e383d507ae))) (q (q (w 0x26f400f849509ce 0x2c7a3c2c9f5133e 0x2c7e50186a7017a 0x309e20480f9088d) (w 0x2aea614c55d0681 0xf141ff83cf0792 0x2fac6138441077e 0x1cfc2734abb8692)) (q (w 0x2cbc4df856d09d2 0x30ae1ea899f137a 0x2c7a616c5530cd5 0x15641e58341083a) (w 0x221c299853b0a7a 0x214c442888f1122 0xa141468b5c963f 0xf2a5aec4090c22)))) (q (q (q (w 0x138260dc5a91836 0x280a617c4a50896 0x1abc353878b1836 0x2c7c27f858f16ba) (w 0x25c04d8343068a 0xe2c1c883c1129a 0x22144478379090e 0x174428f865110a6)) (q (w 0x16745114b1f87aa 0x1944442888f0b22 0x19d421e860a96bb 0x29d427484e716d2) (w 0x178c4cf89bd13a6 0x19d65698b2f0d6a 0x47c24883fb0e3d 0x2c7c5ae84ff0cea))) (q (q (w 0x26fc35a89bd185e 0x274c597899f14ea 0x2234616889707aa 0x174400f851f113a) (w 0x19d644c888b1726 0xd9629983651789 0x17fc2fe836b173d 0xd0238fc38b0b06)) (q (w 0x2d8258fc46908c6 0x1244409811f01ea 0x118e224842b08c6 0x199c16082b50c99) (w 0x47c5b04b5d81de 0x2f743054b618922 0xfec221875314fa 0x22642318b5d16c2))))) (q (q (q (q (w 0x2c82231c5530892 0x118c1e383d716ca 0x154c1b284ff0e3e 0x174400f888d110e) (w 0x2e4c33a84490a9a 0x2e3a231c88d1116 0x2aec1e2844b012e 0xf241e78349184e)) (q (w 0x25ac39b83888a9b 0x15341de816f00b6 0x214c442888f0792 0x12a427343bd8ada) (w 0x26c003873300ae 0x22141de83c3012e 0xd24613856d10a6 0x278c4df86b7137a))) (q (q (w 0x224c4e98b2f133e 0x223444c8463077b 0xf1c60c4463913a 0x2f7a33ac01f0aa6) (w 0x254a38fc4950b3a 0x17f24a9c431075e 0x1db44fc89530e3e 0x19d4616844909c2)) (q (w 0x227444888870aa6 0x19d62e5801f092a 0x17f238fc55d0cd5 0x15643354abb8b66) (w 0x2d7632686689643 0x19d444b83d51799 0x227423183bd092a 0x12221dec88d1132)))) (q (q (q (w 0x29bc3474463979e 0x2b4c10f46758b72 0x139c274842508a2 0x26f43378885111e) (w 0x15b4597899f0d6a 0x7c616889707aa 0x2d862248544843f 0x1a3c2ff86431739)) (q (w 0x17442d88a990aa6 0x2d865b0889696cb 0x2d9600f821f16ca 0x225c442888f1855) (w 0x2e3e00f888b183a 0x16745cecad30bc5 0x224c2858b8e973f 0x307c1de888d16ca))) (q (q (w 0x7c4488887077a 0x2e721dec88d1116 0x153a5b2c9730f3e 0xf545b241d783ae) (w 0x167c00f8c2d112e 0x7c44e8c2d112e 0x17342a983648a9f 0x14342a7801f171f)) (q (w 0x288a2a7c895110e 0x22743288885111e 0x167c1ea801f0a3e 0x227444a854f112e) (w 0x288e1a485228a9f 0x140400f866b0a7a 0x2e7644989d3158e 0x225444c888d0a9e)))))) (q (q (q (q (q (w 0x18b4144860c979f 0x223c37b86b303ee 0x18ac33b41f790a6 0x150c0fb8729094a) (w 0x15dc2f185e9042e 0x167c1c1837d169e 0x223c44b89f107aa 0x1f3c3cf8501110a)) (q (w 0x1e3c4e98a7512e6 0x15420fbc89516ea 0x1294392878b0692 0x13a458483cf0792) (w 0x2b1c4b9876b0a02 0x17645e7844913a6 0x22742a7889303ee 0x7c3288885111e))) (q (q (w 0xef444a888d1132 0x270c2a683be842f 0x148a2a1c3491742 0x30b45ce454d95a6) (w 0x10fc5a0454f803e 0xde4182894d1106 0x190432184631582 0x1684344868f096a)) (q (w 0x14f42ad85e30b3a 0x222c3378885111e 0x19ac228842507aa 0x18ae446801f112a) (w 0x18b621f80f9092d 0x2b0418288831682 0x1a3c25a87290c86 0x223c2ce85a10d12)))) (q (q (q (w 0x10943378853110a 0x17a41b081d6896b 0x1a545d884b50bc6 0x221444784510c56) (w 0x270c35b879f0ca2 0x147c5ba878f133e 0x13a42738425003e 0x85c2a7889707aa)) (q (w 0x22544b9876b1132 0x22645ce888d077a 0x13a210bc3bd112a 0x198c3fb43618892) (w 0x190c33344b58a7a 0x221c5c78b608a9f 0x1abc37945a1803e 0xe0c0e98027036a))) (q (q (w 0x148c2948c27088a 0x221444783490a86 0x6d65d0850110a6 0x224c4cf89d3158e) (w 0x226410b84490b42 0x2254443850d111a 0x167c5b241d3877a 0x7c58c8c2d112e)) (q (w 0x154210bc89d112a 0x114422587250f16 0xd242a181b506fa 0x14044298885111e) (w 0x274c2ec81b5958e 0x85c44981f7133e 0x225444c801f0ca2 0x2c643d141f7913a))))) (q (q (q (q (w 0x85e2248495003e 0x267c4e98b970369 0x7dc22482171126 0x225444c801f0ca2) (w 0xef40e98785092a 0x22344458891110e 0x16e4182868e836b 0x7de2b1866a83a7)) (q (w 0x14f42ae85e3112d 0xef62e8850a842f 0x6d444584d91725 0xcdc1bc84628a87) (w 0x2fcc1a482ed077e 0x224c4cf89c309b2 0x136427e83c70a86 0x1d622a1c1b51116))) (q (q (w 0x47c2f187ab131e 0x19ac3f9848f0a7a 0x2ba417683e90752 0x167c00f84fd078e) (w 0x225c44e8543112a 0x6d444584d91812 0x26c358873687d3 0x309c1e18057012e)) (q (w 0x225c1e58bd70692 0x2214335871f0a7a 0x25cc3cf889d10a6 0x22644cf8ba11386) (w 0x12ec1768b211126 0x7c0da888b07d2 0x167c10b40978ada 0x19ac38f889717ae)))) (q (q (q (w 0x25cc3cf889d112a 0x222c1f484bb05da 0x25e04b801f036a 0x118a04dcae905d9) (w 0xfa619d82178752 0x136404b84bd09fa 0x182a2a1c1b51116 0x26a2d0c9d314ea)) (q (w 0x25c25e84fd0a86 0x222c0da84d9003e 0x47c1fd8af8812f 0x136407a816d0886) (w 0x1adc23388130892 0x2244567899f1742 0x7c04b888b110e 0x1d440ba4097836a))) (q (q (w 0x25cc4cf876b0d6e 0x1154409844b08a2 0x226404b849b174e 0x5d6446889d0137) (w 0x1ad433b8ad10bc5 0x6d63b689f90ee2 0xb8a2a1c6450cd1 0x1932315c2ff0526)) (q (w 0xc543474645856e 0x87c44646b38b72 0x157c335421f82ea 0x1bcc5cf88968de7) (w 0x1bcc44b83d50ee6 0x1acc33486431582 0x223424a849d106a 0x25cc3cf8175003e))))))) (q (q (q (q (q (q (w 0x14f43a54773812e 0xf1c1ea8527112e 0x1ca44bb8497004e 0x114422580c506f6) (w 0x2e9c23b8475088e 0x221444784050692 0x1d445d089c310a6 0x25c4e98ac7133e)) (q (w 0x190c56044979132 0x224c3b984968f0b 0x2c2c4468175043e 0xcec1764175812e) (w 0x68c326421f866e 0x190c33442ed8ace 0x1dce56e874a892f 0x2f3a3c5c66b003d))) (q (q (w 0xc5456047a382ea 0x20d434783138626 0x2c323fbc495093a 0x178c2ce87f7080a) (w 0x154c2ad889707aa 0x14f43d1888d003e 0x5d444a89730f3e 0x288a3d1c899012e)) (q (w 0x2b1c3d188930a02 0x5d444a889913a6 0x2b020bac78b0a7a 0x2c1c04b47a3892e) (w 0x5d64cf86b702ea 0x1a3209cc4030271 0x125424e88350626 0x127435988348fef)))) (q (q (q (w 0xc4c34846b3892a 0x125424e859d106a 0x1e7c1ea8b970bc6 0x154c2ad8973112e) (w 0x112404b853d0cc6 0x7c04d889d02ea 0xd942e68b6a8627 0x143418981750892)) (q (w 0x2e4c4b9876b110e 0x1f6e01a87da929b 0x2b040e085390586 0x226404b8ba70d66) (w 0x253434a81750892 0x26c44e83130a9e 0x14341b2409b803e 0xc4c0ba88870136))) (q (q (w 0x26e446894d0d2a 0x2e84189c40517ed 0x112404d8893133e 0x26e0ba8899012e) (w 0x26ca359cadd1575 0x26c2338813080a 0x226404b81750892 0x17441b24097803e)) (q (w 0x180204dc8870a0e 0x9e43f94175878e 0x9e61e383d70c02 0x1d3e2ac874f1349) (w 0x16ea209c4130c41 0x17442ac8065170a 0x27d42dd494d910e 0x2696448888700ca))))) (q (q (q (q (w 0x7a4d9c36b1815 0x167434549f18cd2 0xf542ce89889447 0x154c4fa88970b76) (w 0x2244443853d06e2 0x12d24c4c6670892 0x154c44b83d50f4a 0xb8a25ac6670892)) (q (w 0xf2426647a5853a 0x2fac5a283c5079e 0x1d441a4837f09c2 0x22543b589c31742) (w 0xdc4b9899f1126 0x214c44783710aa6 0x2e5c44b8097003e 0x223424d8b8d07f6))) (q (q (w 0xd545d744cd8892 0x223c2b680370136 0x25c3038853110a 0x11244468b8d07f6) (w 0x14c3bd8bec9577 0xf244c3872500b2 0x13845f58b45079e 0x270c5d087510f1e)) (q (w 0x25cc4cf8b750ed6 0x133455d889506fe 0x223c24d8b8d07fa 0x25c3038853110a) (w 0x15a02cc449111a 0x172c390889707aa 0x13fc0c885910ef6 0x1d5c4df89810a46)))) (q (q (q (w 0x2fbc44983490882 0x11c41fd83970716 0x181c2b6803700ca 0xf545aa40659116) (w 0x2b465fc861a899b 0x2c1e44985090692 0x2e8426688970aa6 0x22544b9899f0f3e)) (q (w 0x14f41b8866300ca 0x1124446801f110e 0x322032c09700b2 0x2e5c4e18ba1094a) (w 0x2c2e1ea8349133e 0xfec01b846917c5 0x3dc2248441088a 0x7c04d88930692))) (q (q (w 0x75a234c065012e 0x30bc2f484a90932 0x167c2668b0b172e 0x25cc3cf876b07aa) (w 0x75e4cf8ba11386 0x12941dd84230881 0x17f42ce81d10aea 0x13fc1b083c70792)) (q (w 0x224c2e689b306ca 0x22742248607110e 0x30bc06441d1912a 0xd86584888c8193) (w 0xf241b084a500a9 0x7441a480c9079e 0x2e843c781d7112e 0x2dd43b587cf1386)))))) (q (q (q (q (q (w 0x11a444a8973133e 0x223c44e805900ca 0x181c3288853110a 0x1124446801f012e) (w 0x13fc4c0852280b3 0x37c220861d0eae 0xfec21584170692 0xdc44a680371126)) (q (w 0x19631a84490a7a 0x2aec4e18ba117e1 0xd24224888d133e 0x11bc032809b1126) (w 0x26e04b801f00b2 0x26c24a8a99112d 0x7c31a80651576 0x196237809700b2))) (q (q (w 0x222c4d283710ccd 0x16400f863500ca 0x1fdc5cb4065812e 0x22342a9855b112e) (w 0x16400f86350892 0x7c31a8667012e 0x2e84583809700b2 0x18d42248887133e)) (q (w 0x19404b8059003e 0x18d44c4888c8137 0x222c00f809700b2 0x125425a409b8136) (w 0x16431a888d0136 0x26d204dc01f012e 0x14241a4861b07f6 0x18d4032809b1126)))) (q (q (q (w 0x25c443844900b2 0x16743044059803e 0xf5426685e3112a 0x267c44b879f0ea2) (w 0x7c29e855312e6 0x196446849b012e 0x2eaa04dc05913e1 0x172c01b83fb0c26)) (q (w 0x112c1bd8724806f 0xfec220847508a2 0x15b40c8861b0ef6 0x29e2064c4ff0c0e) (w 0xf3c1e48053004a 0x2d141e283fd080e 0x126c1bf8b0d02d2 0xd244cf87511386))) (q (q (w 0xde2ae803680a7 0x167401b8bb9112d 0x225406486230cee 0xd24291852700a6) (w 0x1f3c5d08751158e 0x267c4e988930ed6 0x223c29e806512e6 0x7c04b8853110a)) (q (w 0x1e2a01bc88d0936 0x227401b805380b2 0xd245f086f4806f 0x15742e5889308e2) (w 0x224a032c53d0aa6 0x1ccc02b83490e9e 0xf2c61784510e3a 0x19444b83d5172e))))) (q (q (q (q (w 0x7c442888f0ada 0xdc445889d111a 0x25cc3cf876b012e 0x274c563899f1386) (w 0x17cc18d40578a7a 0x15bc17483bf04f2 0x19dc33d8ac10b3a 0x148c04d86230c72)) (q (w 0x154c2af88930692 0x15c44a84cd112e 0x223404b801f0a7a 0x25cc3e7879f113a) (w 0x274c563899f1386 0x1cfc585405380a6 0x133444a874f1126 0x214c442888f0bb2))) (q (q (w 0x1e7c44e888d0c0e 0x14c4cf89c312e6 0x25c01b888b003e 0x2443f940578a7a) (w 0xf0c1bc83b907d6 0x12b441a8083077e 0x2b042e0888d113a 0x26c31b83410c72)) (q (w 0x157c2a988930692 0x267c4e18053092a 0x15c44b855d012e 0x1964438891003e) (w 0x1941e784df00a9 0x225c2a988930692 0x181c442888f00ae 0x12a4252899f1742)))) (q (q (q (w 0x7c029888d113a 0x1643358097006e 0x16fc3454037803e 0x164503803680a7) (w 0x186a01bc01f012e 0x119433440558fbe 0x7c04b8037018e 0x1660be84d680af)) (q (w 0x111c23b80c50d5d 0x940c889870ef6 0xf0c29385230702 0x2e843a88ac7077e) (w 0xd244cf89d31386 0x223c3d085a90b3e 0xd543038853110a 0x1564449853d113a))) (q (q (w 0x7c04b8037018e 0x13f2012c0570c46 0x225436f869500b2 0x148c2ce859f09fe) (w 0x274c3e78ac70cee 0xf643f9834912e6 0x87c443846f004a 0x14f444e8465066a)) (q (w 0x31c2ac889306da 0x188c00f8097006e 0x120c2cc402580ae 0x220c44a8c070402) (w 0xbc42ce859f09fe 0x2b1c33d86770a46 0xd244b989d30f9e 0x136427e84bf106a)))))))) (q (q (q (q (q (q (q (w 0x18e456080251116 0x227423280570c46 0x224c1b685630a7a 0x25c01b80c70ab2) (w 0xbe418d4025803e 0x16614e8bbe80af 0xdc06384650cd5 0x96012801f012e)) (q (w 0x1194012871f112d 0x7c01b8097018e 0x5f40bc8bfe804b 0x222c2518835006e) (w 0x13f2032c025113a 0x125403284d915d2 0x25c0638465004a 0x1194503801f006e))) (q (q (w 0x7c04b8037018e 0x64437486bc803f 0xde0ef8566804b 0x832032c5b30681) (w 0x140429140838452 0x157c2a981ca812f 0x32632083408137 0xd020b4c5b90d15)) (q (w 0xdb4332417d90fa 0x27d4264834083a3 0x87e14282be83af 0x9e60b7812312d5) (w 0x19ea1b0caef0bd1 0xc3c57b43cb8c4a 0x11a619b84d48847 0x1792238c4230d19)))) (q (q (q (w 0x199c18d853d04b6 0x1266331805488eb 0x2f4a25ac3ad0f95 0x12d456644c993f2) (w 0x14262ab8b1c896b 0x1eea150c2a105cd 0x3bc4ca456f8e4a 0x182622984e88b53)) (q (w 0x1ed235ec71909d1 0x188c30746df9742 0x1cfe2a78ac08e33 0x17123a7c33b1701) (w 0x2bbc2f5478b8676 0x1eee1f089750f43 0x2d6a3e5c4050885 0xb523efc0f5080a))) (q (q (w 0x3d40b847f79392 0x2216211869090fb 0x11c200fc01f1111 0x1a32238c55f0cc6) (w 0x9f456084230c86 0x11c42fe86030b7e 0x108c1da868a88e3 0xdc42af86630682)) (q (w 0x25362188891110e 0x25342fe86810ccd 0x225c350889b08e2 0x11c634e889d0d46) (w 0x1a3c34685bd0191 0x221c2ae855f0846 0x190c33640c99122 0x180c2df827d1582))))) (q (q (q (q (w 0x9dc3c249898bfa 0x1e1621186010d16 0x1e144d2c5f70635 0x1e164c4855f0846) (w 0x225c350889b08e2 0x11c634e889d0d46 0x108a4c4c4230635 0x199a4dac68f163a)) (q (w 0x26d42de83410866 0x221c1b589530192 0x225c350889b1122 0x11c434e889d0d46) (w 0x1a2c21b83409393 0x157c0648423075e 0x2244443836d0bea 0x2b04321868a93e3))) (q (q (w 0x17fc58e82770846 0x2aee341831a8847 0x27c421185f90cda 0x1a8444d84711392) (w 0x1a7444e86a3112e 0x17cc4c44471911a 0x9f439f45f98abe 0x2aec333466d84ee)) (q (w 0x1d74271473f8cda 0x220c095849d08f2 0x1a3c18882fd106a 0x2244443844912a6) (w 0x19ac1e3869d113a 0x17e4336873f0c0a 0x11c42e5889506fe 0x1a7444d8897113a)))) (q (q (q (w 0x222c44686a10d46 0x2884295475d9112 0x2eb436c834d068e 0x20d425181270eb2) (w 0xd1e429888f02fe 0x1fcc1a6c12715d9 0x14ae0bf8187106a 0x224a429c5b70d11)) (q (w 0x2443ef488f8692 0x27261a48bac9313 0x1a2a55dc63d0d19 0x157c4424acd8c7a) (w 0x2b7432084c70bea 0x19043328891110e 0x17d6448888715ba 0x49c442c8711505))) (q (q (w 0x5fc3f988350122 0x225c2e58895030e 0x1fca574c01f0d36 0x1d4a4c4c1871312) (w 0x262444c475395be 0x119423380c71026 0xd2443449898892 0x172c449889506fe)) (q (w 0x226c34f88970b9a 0x7c3ae86971312 0x224a4c4c88b1112 0x17441ec81271392) (w 0xdfc0c388950fe6 0x13f426788350a56 0x1a5c574889d1312 0x222c444801f0eba)))))) (q (q (q (q (q (w 0x1a04336860495bf 0x2b7c44b855d0cca 0x13f4443889113aa 0x1a5c574889d1312) (w 0x222c444801f0eba 0x49c4388b3495bf 0x2254583c09115ef 0x61c2e58b0b8fe6)) (q (w 0x2b7c44d869f112e 0x13f424a84cf106a 0x222c574889d1312 0x1a5c00f875d1112) (w 0x31c1a388989313 0xfb4449841d0fe6 0x225c2e68add07e2 0x7c44888870d36))) (q (q (w 0x18d40e84347878e 0x174444741d1818e 0x1fcc0938bad112a 0x14ac0c3883506fe) (w 0x17d444b83c702fe 0x22241a3889d09f6 0x1d7434b89891116 0xdfc56d45f5803e)) (q (w 0x225426387f30d1e 0x172c56e83f10bde 0x17d444d869f112e 0x26241e38347113a) (w 0x221c444875d0d2e 0xd1e445801f1122 0x17d6336873f0c09 0x25342fa40c98192)))) (q (q (q (w 0x225c350889b0192 0x19b634e889d0d46 0x16c41a0842b162d 0xa8c160475d8b7a) (w 0x2bac2dd8216911f 0xdac4a9875d03ae 0x226c44b889d0cda 0x221c35086a30d3a)) (q (w 0x19b61a3801f1122 0x224c2e685530a65 0x3d451d83430692 0x204c28687f30122) (w 0x119c063818717e6 0x225c44d8465159e 0x2244443869b0d32 0x494576494d8892))) (q (q (w 0x20d43f988971106 0x5fc0c380c905fa 0x118c1bc83ad0d1e 0x11945678461018e) (w 0x227425e8891110e 0x7c1a38889129a 0x2f02064c66d111a 0x224444380c70eba)) (q (w 0x2d2c58b475d897a 0x1fcc3ae8335172a 0x226c34f8897030e 0x227425e88870192) (w 0x2224336888d129a 0x85a064c347003e 0x225a10bcacf08c2 0x85c44d875d0d3e))))) (q (q (q (q (w 0x12f4064836b018e 0x19b4446894d113a 0x7c44888871112 0x17e42fa40c9868e) (w 0x225c44e82178f0a 0x1a84351869d1136 0x225c38f889a8beb 0x22741a0869b0d32)) (q (w 0x13f425e84b90976 0x224444385f5111a 0x17d60648347003e 0x222407a8349146d) (w 0x204c0488b290bf3 0x225c1f887f3030a 0x227434e869b111a 0x17d41e38889003e))) (q (q (w 0x3244f8866a8cdb 0x1a8c44b85f50cda 0xfd23aec88d003e 0x12f40c3836d07d2) (w 0x19b42fa866b03a2 0x7463ae80c9068e 0xfb43208b3103ad 0x1d740e88add07ce)) (q (w 0xd1c44888870cda 0x255a064c5f50192 0x1b7424481d1937e 0xf1c59b887d07f6) (w 0x12f404881851026 0x22241a38699113a 0x1a7c44b83f10fe6 0x226c350888d0bea)))) (q (q (q (w 0x11c2064c01f0192 0x32434a801f09e6 0xfa639f8422868f 0x19d4449855b0f45) (w 0xf6404888950bf2 0x204c3f9837906fe 0x1a540c281870a56 0x222434d889d068e)) (q (w 0x1a8c44684d91116 0xd1c33580c9003e 0x11c6116868a8847 0x1a8c44684ef0845) (w 0x2262211c0c9003e 0x154c2ae80c10d52 0x13644458423112e 0x32400f869d111a))) (q (q (w 0x3061a3889d0cd6 0x30410b89f107d1 0x32434a8423112e 0x155444940c1868e) (w 0x116c09380c71402 0x1fcc41a889901ea 0x61c0bf87e51026 0x222434f8897030a)) (q (w 0x1a8444684d91116 0x32400f80c11136 0x11c0168538842f 0x9f406383771126) (w 0x180c44c83430692 0x6140c387e510d2 0x2d6444a837f09ea 0x22741a38695136a))))))) (q (q (q (q (q (q (w 0x222434f88970d32 0x1a8444684d91116 0x32400f80c11136 0x2c2c41a4047842e) (w 0x13b4267874b156a 0x222c10b8047092a 0x227444b84d91112 0x1a8434c869f111a)) (q (w 0x32434a80c11136 0x3084272401f803e 0x306219864c808f 0xd844ba40c98cce) (w 0xadc333421787c2 0xfa62568798868f 0x1392211c1910a45 0x167c02344cf937a))) (q (q (w 0x14ae0958476808f 0x1ad42aac53d0bd5 0x17e630a85988beb 0x19b601980d90325) (w 0x166a354c2090b2d 0x152c2d5473f8a0e 0xe842d7475d8a92 0x1e161f58a308743)) (q (w 0x186a3ccc13f05c9 0x105a3d1c4330856 0x1ebc12c47e58856 0x37424447af84ae) (w 0x3d451d4835891e 0x11843598ace90d3 0x21e621588788d67 0xc4e1a4846d0625)))) (q (q (q (w 0x166c2c983ad0725 0x21f650e83c088db 0x1ea22b7c56f0c65 0x1872319cbe90a0e) (w 0xb8214cc2990c72 0x18023d4c2e501b6 0x49c0b748878456 0x29cc5468abe929b)) (q (w 0x27d4246495385e2 0x26d60d7823e9313 0x19a24f6c0d513d9 0x182a176c66b05da) (w 0x27bc4da477f8efe 0x1c0e381823e93e3 0x266656281f11331 0x123250ec3a907e5))) (q (q (w 0x65a518c3410862 0x2be45184a3781ae 0x2a362e782549463 0x96255ac1c70585) (w 0xb5212cc1950326 0x1c441684adb8e22 0x166c04185908e23 0x72c0d1888e8107)) (q (w 0xed426a488f8586 0x254a56fc68d0d16 0x9843fa4ae9895a 0x2c2e532892695d7) (w 0x8ea586ca7d0c1d 0xad43454b1993de 0x2ca613b80569643 0x1ea598c093047d))))) (q (q (q (q (w 0x20a03dc0070d86 0x1a1432240838b96 0x2d1611885c8966f 0x199a388c7110481) (w 0x10b42474b4b8c6a 0x87a3eec7dd0832 0x8ec1688b4f835e 0x19e25aac9ef0d72)) (q (w 0x103c4c447c18f82 0x1d141f149898682 0x170c3474b598dc6 0x7a617981e896b7) (w 0x19e2032ca6900c9 0x1bbc0db4b618b3e 0x1dc53d46ab8d56 0x14043064a7b80ea))) (q (q (w 0x164c1d6859a96cb 0x27404787f896d7 0x2e161a483c29703 0x297a5c6c3d90bd5) (w 0x21f42744b95813a 0x20f243ec6a307aa 0x212a5cec8a3024a 0xf025cfc8b1024a)) (q (w 0xd241e24ba787aa 0x2d8a5d5c8eb125e 0x2d141724b638d46 0x1a4a5a2cb6b0b26) (w 0x174c56a4ab19562 0x4c006872695ab 0x99c0064baf9246 0x99c3f34bcf84d6)))) (q (q (q (w 0x89c1094bd384d6 0x4c006885897af 0x64c1294bdf9156 0x6b4009800d032a) (w 0x94c033887497c3 0x5c5ef487584aa 0x2f8600b8be097bf 0x106e240842d0835)) (q (w 0x2f8e34584370c95 0xec44c54be98d1e 0x139a1d8c5ff0c06 0xd425f6c4ad07ae) (w 0x141c29a4bf186ce 0x16e45f181d297e7 0x2adc3254be3860a 0x2fde2dc8592956f))) (q (q (w 0x23aa324cab70c91 0x214255bc3d707c2 0x180a5fcc49b093a 0xf453d4bff95ba) (w 0x30662ea86969813 0xe5260dc5b10bfd 0x14e257cc49315f2 0x7fc1724c1d8ba2)) (q (w 0x20fc2568902983f 0xf5c4044bf997f2 0x2af44764c2191de 0x309e3128938957b) (w 0x30ae4058625100d 0x30be2e585cd0ed1 0x1f2a618c6350d15 0xdec4c3496992d2)))))) (q (q (q (q (q (w 0xed42e2437b8702 0x30d613581ac9867 0x2b624c9c5d31325 0xcdc26b4ad98c46) (w 0x2fe453644d7866a 0x1a2c619868c94db 0x30de26c84169867 0x30e6017803304ad)) (q (w 0xb0c15f8a370d2a 0x27544fa84d49877 0x30f621b84d1075e 0x199c334837116f5) (w 0x10cc19b8bd4987f 0x20ca5eacc3f0c9a 0x8740ea82ad073e 0x179433c86770bc6))) (q (q (w 0xcd41fc42ad8d36 0x1b417143f787ee 0xfe615a82b71672 0x1a54114822d04a5) (w 0x95c03482128bc7 0x20ce29f85e48cef 0x1e62620c6150a15 0xbf418d4799860e)) (q (w 0xcbc56e8c0a9887 0x2db454c4c0b866e 0xebc26a4b6d8b62 0x1a2c61e868e89ab) (w 0x154c2e685fe987b 0x311e0378144988b 0x310a624cadd09f9 0x16c43454c4b84fa)))) (q (q (q (w 0x313e1bf8478989b 0x275a628c3ef0681 0x1dfc29149d783ca 0x1a6c2cf8b528eff) (w 0x314e0f8857696a7 0x27424e2c9c5047d 0x252262ac03f007a 0x28b651689130d42)) (q (w 0x1274578896f09c5 0x64c15f4c5788aa 0x14044c18b2e98b3 0x29ae535888c9307) (w 0x316e45a845b1029 0x1a5a295c4050a55 0x116c40f4c5d8b9e 0x11544884c5f88a6))) (q (q (w 0xa8a630cc5f105a 0x37e15a861701be 0xdb42b385fb1519 0xcdc19d83f48bf7) (w 0x2a3622a881a87eb 0x28f2631c2b5057d 0x92c34b4a3d8baa 0x319e35d867898cb)) (q (w 0x31a634b824b0635 0xc6a635c1c50201 0x94a636c267061e 0x35c151406980d2) (w 0xafa637c2c3057e 0x174c34b4c6598ca 0x1a6034825698e3 0x2e02639c3b70109))))) (q (q (q (q (w 0x10cc0324c7587e2 0x19633583b10cce 0x10143e586df0c21 0x11243358c608dbf) (w 0x1464235866498ef 0xcfe19c851d067e 0xb8c1728205146d 0x12542468a6c98f3)) (q (w 0x1bde37b873698f7 0x1e7c24a8aaf0bd1 0x1cde1ea8973172e 0x38c14286230571) (w 0x27e40ac82d30cf6 0x38e17886d11396 0x2abe39480950d61 0x1dd2286c32b0a19))) (q (q (w 0xca433647758656 0x2cde21b8b368cdb 0x171a20dc0dd0835 0x14645bd45c78a36) (w 0x1bd62e586f496f7 0x2b12284c5cd0a11 0x5c3f34ac58d36 0xf2e34c83ca8fcf)) (q (w 0x306a55fc69b157d 0x1a8c5dc4c1b8b96 0x2f8e0d38be29773 0x1f6258bc9dd162d) (w 0x1a8c26647d99496 0x1ace2e586b2899b 0x2ba24a9c69b12a5 0x299461f4ae98d46)))) (q (q (q (w 0x261634f8984987f 0x2e5a4bcc69912f1 0x144c2d54b978d46 0x30461978c108b57) (w 0x1d7210bc6a3042d 0x1a741f4475d8a22 0x151e288854687d3 0x303a35ec6a10d79)) (q (w 0x2ae45184c0f93ba 0x6d634d81b49463 0x2960528009014d 0x16442c980710725) (w 0x2f4626c8bd0814f 0x1ee23f3c1ad0fcd 0x174431947b98d3e 0x308e34e8c228c67))) (q (q (w 0x2662608c3351821 0x1a8c39b49998d36 0xf5c04983c28e6f 0xbdc3274c7d8692) (w 0x22ac5ef4c7f85fa 0x1cf4327861c9157 0x220e5a488828c9f 0x2d26004800b0289)) (q (w 0x12325ebcbd704a1 0x14042924bdf892a 0x133e25684ce9903 0x202a641c30b0635) (w 0x20f2642c8f107ae 0x84a643c7ef07ae 0x322612980690452 0x262a645c1010581))))))))) (q (q (q (q (q (q (q (q (w 0xd242934c8d866a 0x32461bf8312991f 0x145c19e851b014d 0xa8c00581ca9927) (w 0x146428d85fe992b 0x23c41a48934992f 0x326e01782c29933 0x15a264ec4f50d2d)) (q (w 0x71c61f4569991a 0x327e08b8100991b 0x21d2650cc8d0585 0xd9c2b5487580da) (w 0x28dc15f43678a6a 0x1a41618535805e 0x15ae2ea8a3f04ae 0x2522651c02f0201))) (q (q (w 0x2382652c9350a7e 0xaaa653c7fd07b2 0xaae00a898913ea 0xcdc19d842d1655) (w 0x1644038820c9313 0x14342994b2b8b26 0x32ae2a986669953 0xb02656c295057d)) (q (w 0xf2a657c667056a 0xa5c15f4cb185e2 0x319614b8c649967 0x2dae2c98b6b0b91) (w 0x32d6498853f1289 0x4c12cc01704b1 0x99c13581ad179e 0x4c00b871a996f)))) (q (q (q (w 0x32e61358267179e 0x3400980170e69 0x2fc429d4cbb924e 0x32f62cf821697e3) (w 0x32fe48787cb11e5 0xafa660c37f0af5 0xd244514cc38372 0x5ac1bf8c14998b)) (q (w 0x331e1ba8048982b 0x21a664c4d9091d 0xbdc5f043b7876e 0x10cc3224ccb85f2) (w 0x157c18d866b0cce 0xa743f3827d1886 0x19165948a650526 0x1b82666c0d505c5))) (q (q (w 0x3543e146e185ee 0x12f43af47c38016 0x2e0c0a34ccf8b62 0x180431d84d499a3) (w 0x334e2e58c9c89ab 0x181266ac4f514a5 0x7043b44cd789f6 0x10143054cd98c9e)) (q (w 0x16fc324805299b7 0x337e0c3828299bb 0x338609384a30ae1 0x304a2d5c3df0b55) (w 0x24aa671c05903b6 0x339649389230c4a 0x1cd44e78625175d 0x33940068013002e))))) (q (q (q (q (w 0x4c00b819899cf 0x1f9a0ccc517001a 0x5c0c94ce98526 0x33b60d6801319d7) (w 0x1932677c26700ad 0xf644764cf1885e 0x1aec3074cf3900e 0x250c312893e8d77)) (q (w 0x213c251890099eb 0x94c0dc8cca99ef 0x90c18d4cf98636 0x33f617b8a6319f7) (w 0x9ac18d82d919f1 0x9ac18d4cf9834a 0xb94037814699ff 0xcc46014d018f52))) (q (q (w 0x1ac2681c32b064e 0x56a682c1230242 0x1ca2683c05b00ea 0x8b402b4d09889e) (w 0x173c13982549a17 0x343635a8ac484e7 0xb9c172830319d1 0xbfc14982de9a1f)) (q (w 0xbfe1498bd285bf 0xef62cb83bd0b31 0x344613a827b19d1 0xb04689c0d505cd) (w 0x2e0c1714d158536 0x304c01982c09707 0x33a41604d17853a 0x346e01981bf1a33)))) (q (q (q (w 0xafa577caef1589 0xdc43344d1d99d2 0x106c3464d1f8ace 0x266c5f1441b8ef2) (w 0xb825f1c2f90402 0x116c3e54d2185d2 0x349624084169a47 0x30cc5f4878b0c95)) (q (w 0x34062418d009a4f 0x310a5d2c6411749 0x170c6748d2983be 0x34b62cd85c49a57) (w 0x19aa018c0311935 0xd421b6c36d06d6 0x119c0804c9b806a 0xa74149864c9a5f))) (q (q (w 0x34ce11580689a63 0x2a4e4c985d31525 0x34d6693822d17d1 0x15a41d84d379886) (w 0x34e60e382be8ad3 0xc6a5efc3fb17bd 0x7046744d3b85b2 0x2b1269ec2c10586)) (q (w 0x7045f84d3f8f3e 0x350e0d78c129a83 0x76c3358c9f0585 0xb8c18d8ce903be) (w 0x351e00881009a8b 0x2e2634c8b890795 0x2b6623b8ad90cf5 0x267c4b987510f9e)))))) (q (q (q (q (q (w 0x13944dd83ca9a93 0x352e3118bd89377 0x157c6a6c0c90cd5 0x156c0648bb09a9f) (w 0x319e633860c8193 0x2042180c30105c5 0x344118013002e 0x343a448119046)) (q (w 0x246e48d80170026 0x26b26a8c1b90585 0x6526a9c0911342 0x217a6aac017001a) (w 0x239400b8013001a 0x173c0dd82529aaf 0x23c55641bb84fa 0x1fe418888a3173a))) (q (q (w 0x7c40df81e30082 0x84c0dd88891146 0xba417e8c1b11d2 0x355c42f855f04fa) (w 0x622020c30f0616 0x20fa0ddc2c301fe 0x5bc4d68d59824a 0x1a2c2fb86669ab7)) (q (w 0x1e443064d5d8636 0x31623c8c50118a6 0x4c0068277035a 0x147432187e7002e) (w 0xc6c13b8bb31aba 0x357e0068c589abb 0x6b46b0c0170026 0x5c6af4d638fce)))) (q (q (q (w 0x2c2c6afc0130fce 0xc3c6b2c1ad0ca2 0x21226b3cd5d0616 0xb4416981f1024a) (w 0x35a66ad86d91396 0xdfc45983131159 0x35a445788a51146 0x2e0420a80e1050a)) (q (w 0x11ac08b81190292 0x20d400f834107d6 0x1dbc34a85cf06da 0x2c74284860515ba) (w 0x1a0c31a86410892 0x64333866b0d0a 0x69418882fd05d2 0x9f46ae855f1836))) (q (q (w 0x324445240e19ace 0xc4e45788b3115a 0x200c4968c7d1215 0x27644df824103e2) (w 0x1041898d5b0dba 0x2d2c070814900e6 0xc3c1078a1d0a12 0x2e0422480a51836)) (q (w 0xecc17e85cf003e 0x6bc302836d07e6 0x2c74335811b03c6 0xc440c486670d06) (w 0x359c2af827d1aba 0x1e0434a8a9a8083 0x28741f983310082 0x1a0c58e860506da))))) (q (q (q (q (w 0x2d2c07081a50cce 0x35746b3827d0abe 0x1ce0f88aa88083 0x4ac47f850111f1) (w 0x1ae453882d50af6 0x138a052c7770ed6 0x23ca052c0a5093a 0xd0208dc8e106fe)) (q (w 0x1904302836d07d6 0x9f40d28d5d0d06 0x199c0a4cd670abe 0x157c0208c1b119a) (w 0x3562107cd6704fa 0x2df46b343b38262 0x11240f880a4882b 0x219c335801f06fe))) (q (q (w 0x217c43188590e62 0x1a542e783c7162e 0x3c19480150662 0x52458e85090c0a) (w 0x83c20a86850d06 0xc4417e82e90082 0x38413e8d5d1836 0x1066b3855f1696)) (q (w 0x199c335868319ad 0x359c13e855f0082 0xbf417040419aba 0x38617e868a814b) (w 0x4c00b800d10cd 0x83e350897c8293 0x205220ac127106d 0x268c4d644e381ea)))) (q (q (q (w 0x4c00d476f847a 0x526483814894e3 0x1c6a507ca0f0479 0x245c0098017001a) (w 0x2aa600b8bae9537 0x1dba5bec45b0fbd 0x2c64349476f811e 0x2ee404e89709633)) (q (w 0x324634d8b2e975f 0x335e1a4809d0789 0x64a5fbc20117ed 0xcc15b83f9199a) (w 0x356615a82bf0582 0x23846aec09d149d 0x223415b831b04b6 0xb0407782bf035e))) (q (q (w 0x188c3e44d67856a 0x287a6b5c67b09ca 0x14643324d6d824a 0xdfc49646658a3a) (w 0x35be1e183c10692 0xcac19483330fb1 0xbe40ff899a8fb3 0x1dd42c582109ae3)) (q (w 0x1a6c1ec81ea9ae7 0x1fde3fb84789aeb 0x5ba2f1c1c70bc5 0x1dba6bbc131011e) (w 0x12943944d7983e2 0xe442cd44a58952 0x35ee20783408953 0x18826bec0ef02d9))))))) (q (q (q (q (q (q (w 0x139a1e8c29f07a2 0x119c3344d7f8936 0x360e0778a5e9b03 0x105e310873d082d) (w 0x2b664fc8a2115b1 0xb540b9c9cd02e5 0x1a6c1f08d7e9b0b 0x361e2568bcc9aff)) (q (w 0x2fc011835b14f1 0x19ec1d1804d0852 0x5bc0b684e509ce 0x26f43e7815b02b2) (w 0x1c5c38786d30d6e 0xbc409284ad05a6 0x126c5c340238d3a 0x285a026c69d0262))) (q (q (w 0x155c60d40bf8562 0x1a3c3f084d08747 0x1f844fa44298b7e 0x1c3e26c848c8da7) (w 0x179260dc6350d19 0x1acc3354d898b3e 0x2ac60f88ab09b17 0x1a326c6c25b047d)) (q (w 0x2543574d8f93ea 0x172c3004d918132 0x143429b4d938b62 0x268c11e4d95983a) (w 0x89411685969b2f 0x180c2e08c289b33 0xfac6284c298c02 0x31460f882d087d7)))) (q (q (q (w 0xafc0348c39146d 0x2f5261cc1c7156a 0x30ea6cdcc3f056a 0x1bd40eb4c3b80d2) (w 0x3676311898483af 0x281c5a58371006d 0x306c1b884d0806f 0x347a60dca071696)) (q (w 0x17aa68fc54f0c86 0x1e7c2248ad395a6 0x1cde1ea89730e6e 0x26c26cfc09d1359) (w 0x15841a04da1811e 0x104e14f84129b47 0x31ba553c37f154d 0x6bc6374da58372))) (q (q (w 0x2ccc0b84da7847e 0x118a6d4c2411667 0x26c26d5c6410afe 0x17fa56dc1f115b6) (w 0x1c361406580ca 0x13c111807a8d87 0x19f407880f3074e 0x27e45a0815b05aa)) (q (w 0x1db44c786d50d72 0x13e09282f10eee 0x1ee2a98271177d 0x88e426862510a1) (w 0x59a016c02d0239 0x25c427443a798e6 0x3c0e28c3a8dab 0x114c1eb88ee92e3))))) (q (q (q (q (w 0x4d2639c4e509ce 0x952003c0070d9e 0x3bc04482c105ba 0x4d608f816d02de) (w 0x9560b889a30481 0x6bc07786cf83ca 0x268e15f82c105ce 0x8c46d6c22905c9)) (q (w 0x101435d83ca9b5f 0xa1414e890f0c4a 0xf2c56c890e8d77 0x50c4fc8a6d11e6) (w 0x3fc0b688670db2 0x47c48982c101de 0x27e46b54db194ce 0x35ae36b876b0db2))) (q (q (w 0x12426d9c55f0c05 0x9a46744db58832 0x4d455a81b91b36 0x23c077801f0586) (w 0x47c532816f02da 0x157c0324135853a 0x9a658f866880cb 0x3116118822b1889)) (q (w 0x1d843348a750e31 0x10145a384770892 0x36de38c8668968f 0x20225a3c127168d) (w 0x31ce63984e508a6 0x36e64278c870c11 0x12b44a48c850c11 0x192304cc731b72)))) (q (q (q (w 0xf54402406584fa 0x33a255bcab70ff2 0x19ac639cb290abe 0xf8422488fd1b73) (w 0x1fec4bd84e709ca 0x2d1c49f4dbb94ca 0x2d1c4034dbd9096 0x36e46de4dbf8fde)) (q (w 0x29942728d7f0892 0x370614e82850d3a 0x19ec1f082e9182d 0x14f463986231b7a) (w 0x1a74532866b0cd2 0x1dc435a829d050a 0x305e6e0876d13f2 0x36f602b822515cd))) (q (q (w 0xb0c33381dd19d2 0x4d460b81170182 0x36fc6e08777131e 0xa1414e82931b76) (w 0x1a74532818102ee 0xfe61fc8012982f 0x64c17182f70359 0x19a40ee83f9028e)) (q (w 0x282408b80ff0cd6 0x299c0bb82c1057e 0x2f743074dbb94ca 0x1d844a18a7518e6) (w 0x49c5a384770d46 0x251c4288903080a 0x36ec142829d182e 0x2d1e532817714da)))))) (q (q (q (q (q (w 0x139455b84491b71 0x7741614bdd89ce 0x188c3348667022e 0x14146a282e90cf6) (w 0x29945338dbd19d2 0x2e045e7801e982f 0x50c0b7831b0036 0x305c08f82db026a)) (q (w 0x1ddc3b6898f13f2 0x2994533818117ba 0x18b200dc69d0526 0x12944cf8a5f1386) (w 0x210c41c869d08a2 0x2444be84ad1062 0x12b43f78c87107a 0x6040bb869d0036))) (q (q (w 0x270c21f83c28037 0x18b64cf897d14be 0x1a8c4a18c731a99 0x23c464280910c5a) (w 0xa74149801b1016 0x7a00dca650302 0x1a745ca81ad19fa 0xfe44e7885f0326)) (q (w 0x3fc335866903ba 0xafc50480ef022e 0x299c5a3801b0582 0x32dc5f0401b94ca) (w 0x23c00f8cef14ae 0x25ec3044b478112 0x5dc00d8a2d17bb 0xf845e6401b8302)))) (q (q (q (w 0x299467c8ce8982f 0x114c4a04c7399de 0x139c27283e119f3 0x33a4032890c9b73) (w 0x4d411f8dbd04c2 0xb0c4ec86b7035e 0x2e540778b2f133e 0x241c5a388c311c2)) (q (w 0x4d6639888d0526 0x2434594806519d1 0x230c48381350d36 0x2c3436c41359226) (w 0x2b92586c94d080a 0x242a639cdbd023e 0xb644c186791522 0x142c18d834905d2))) (q (q (w 0x33a469e81db1212 0x3bc16181af18e6 0x25cc3e788e114be 0x4d451689110c4a) (w 0x244c1498907168e 0xfe209ac29d121e 0xfe6335866903ba 0x2d1c17389a31425)) (q (w 0xbdc17489071b62 0xb0407f8867141a 0xfe4516891114ce 0x282408b80ff10ce) (w 0x299c09a82c1057e 0x60400d89070ffa 0x156c29c401b82ee 0xfe621b8d30826b))))) (q (q (q (q (w 0x243221bcb370cd1 0xdc423545398d36 0x19a433384311307 0x23a443e89368863) (w 0x284e04e81709347 0x4c6aa4a9181ea 0x10f423b4b47835a 0x4c0a34c738ea2)) (q (w 0x27943e54d55802e 0xe6404c8aae9b63 0x11e44a6840b083e 0x28841ad898f08ee) (w 0x2dd45e686931612 0x2022205c127093a 0x16c449d4aaf811e 0x31cc5b44dbb9282))) (q (q (w 0x110a639cb09133e 0x2c245b48ba108e6 0x28341084dbf933e 0x248c5544dc185c2) (w 0x6645a385929553 0xc146024dc38d2a 0x36b61828dac980b 0x124403885870421)) (q (w 0xb8c34787791b5a 0x1314183813f0d1a 0x9e43944dad8f32 0x2c244c783c9094e) (w 0x35ea6e2c69312fa 0x155c3b4861b0652 0x161c13f4dc78ac2 0xe442cb407180e2)))) (q (q (q (w 0x82c693427f8d2a 0x1e845dc458785ca 0x126c3fd47a187aa 0x10e40684dc99016) (w 0x2a2e545877681a3 0x372e425812711f9 0xb9a022c0450239 0x1a3a6aacb471aaa)) (q (w 0x1ca2369c6950da6 0x72a253c4ab094e 0x27c4161402d805a 0x27c64c7894c8957) (w 0x12aa639c13118e5 0x12ae52f869301de 0x25ac6e2844b0e51 0x48c1e783c90d6e))) (q (q (w 0x215c441862d133e 0x7c04e88a9113e 0xa144d38b408793 0x215e1428a1e8897) (w 0x23a2441c1c118dd 0x196a44fc8eb1b26 0x19aa28ac5150a22 0xafc3c181170136)) (q (w 0x1f8450e48a98582 0x1a542d885971b26 0x37160e08c1292d7 0xc9619583250a65) (w 0x137e22484df15a5 0x2efa569c305183d 0x2c0a34dcd99d2 0x8042c94dcf8012)))))))) (q (q (q (q (q (q (q (w 0xc026d7c6951b5e 0x35526e8c01319d2 0x50442f4d558fce 0xc0c60f485f8286) (w 0x3400b8a708607 0x307e15a87e694e3 0x374e3f08a1d0c01 0x212c30083c70c59)) (q (w 0x7746374dd58d2a 0x37663358dd7940e 0x24ea62cc19718b1 0xc7c41d4a899512) (w 0x1a543c2431d863a 0x28343c181948f0b 0x1d1c1f24ddb85c2 0x2d3c12043e58e3a))) (q (q (w 0x27bc0f88ab11bbb 0x37741684ddf8d26 0x1a542838d409bbb 0x378669886689a83) (w 0x11b26f1c1af17e1 0x2c845f4446d8d2a 0x11e409c84769bcb 0x5400c871a9bcf)) (q (w 0x23a42cf88ea8e37 0x15563cf85549bd3 0x4c00680170e61 0x37b61a488469bd7) (w 0xf3e22883cf12f9 0x4c00680170e59 0x218445e89d09bdf 0x233c4e84df191ea)))) (q (q (q (w 0x9a24e8c873123a 0x9a653286830b6e 0x1a542c982271655 0x5419380829be7) (w 0xeac34740838656 0x29c34a8df30b22 0x1a545fb4df58d2a 0x37e62b183409bef)) (q (w 0x29e26fdc6390ccd 0x11f43474a7987fe 0x37f634a85911be6 0x2cd25e5c1f11795) (w 0x37f46fa4dff893a 0x38061128b469beb 0x2adc0b7862d1739 0x263c0bb81811702))) (q (q (w 0x9f43f34e038d26 0x381617e8a051a4e 0x5ba703c30f19b9 0x27c43b24e09824a) (w 0x24ea6ffcdff1c17 0x383649e89370082 0x105a1a6c37f0699 0x3822707c7e7002e)) (q (w 0x22bc4748849013a 0xc3c18581989c23 0x12744e3894c9c27 0xc3c1858cba893b) (w 0x69c1858c329c2b 0x9dc3f38dc09c2f 0x263c0b74e1984fa 0x38763f384169c37))))) (q (q (q (q (w 0x387e15882b70c39 0x250a710c12514e5 0x23a2711c6a30d3a 0x24da712c8a31362) (w 0x22da713c8b103e2 0x24c4cc49ad935a 0x38a647087fd194e 0x21242298125167d)) (q (w 0x22bc474893b1006 0x20da715c93b0d42 0x377c1e4c8a30792 0x4540f14e2d803e) (w 0x2ede0e08bb70aae 0xd2409283d71759 0x22d4477884f1012 0x38ac71686a11492))) (q (q (w 0x5dc0c08b810082 0xc2c6b18bb705d2 0x1a5464b831b061e 0x12ac00f4a49803e) (w 0x38be09289b6976f 0x1a8445a884f1362 0x38ac524825b176e 0x6045c081770082)) (q (w 0x137c5dc4a49803e 0x1b5c59f86b50ed6 0x1a8c13081250dba 0x200c4248e111c56) (w 0x2cfe45788e9126e 0x2e0452482e91c5a 0x38c60bb801f0302 0x22c47138b9f1559)))) (q (q (q (w 0x2e041748e310d46 0x7c0bb81811492 0x68c0d382829c63 0xc6c12d8bb69c67) (w 0x6045c08e311c6b 0x26dc4d84e37803e 0x38dc35188b1173e 0x2cfc718831b04b6)) (q (w 0x5dc0c08b811492 0x12b46b54a49803e 0x24f44248e111c56 0x2cfc1748e2c967f) (w 0xc6c17481771492 0x38ae00f81811702 0x4941428b0505a1 0x22dc42888a903e2))) (q (q (w 0x1a8434e8a2d1c1a 0x5dc1748b811c56 0x1764524801f0636 0xbc459f4b058302) (w 0x2cfe457893d1092 0x2ede00f8b81176d 0x26c409282851591 0x22dc42888a903e2)) (q (w 0x1a8434e8a2d1c1a 0x96c0bb8b81176e 0x7c2ec8181160a 0x2744514ac99492) (w 0x272c0f88ddc960b 0x2ede36e89d90db2 0x22c2388c1f10e21 0x6bc3888aeb95d6)))))) (q (q (q (q (q (w 0x360c16082c3050a 0x34fc4584ddd9702 0x8fc38886f9116e 0xb041618285035e) (w 0x2adc7118ddd1b06 0x2e344584d3f9702 0x34fc1748e349bbb 0x5dc7118b3f1702)) (q (w 0x7c5248ac90302 0x38641498dc09493 0xbf46218a0504ee 0x2cfe34a801a9593) (w 0x34fe5248ac99592 0x28dc0a18ad31a89 0xbf46ed8a0501fe 0xa7469a4ad394ce))) (q (q (w 0xbf45338ddb15a6 0x1a8c39b4ad39886 0x22ec57f872d1a6a 0x2b4c1958329002a) (w 0x96c53380ff09b6 0x5ba6a2c2fd1886 0x36f435b8e19823e 0x76c11f8ce90e02)) (q (w 0x351416082c3035e 0x96c0c08e331702 0x7c17e8c43140a 0x1fe269fcd3f1492) (w 0x2cfa6a2c8eb04c2 0x26c2524ca491a7e 0x2edc4ec82e90fa2 0x4943ac4bb78dba)))) (q (q (q (w 0x2edc69fc1771082 0x38ae0c087fd0126 0x7c7158ac9114d 0x38ac4534ac99216) (w 0x292400f88e11216 0x1a54621801a9c57 0x8b423f875e9c5b 0xb0c0ed81491b7a)) (q (w 0xd34479801b15a6 0x38b40c087fd1c66 0x243471581771082 0x230c470890b1592) (w 0x37ca23fc6951492 0x146c5a34a498a36 0x1a540cc8df316d6 0x12761ea849c9593))) (q (q (w 0x1d3c03686130921 0x27d41f9820d1532 0xc6c3f0858f044e 0x20c34a896b1b26) (w 0x16c46fa85170082 0x16d46e98a6e8b1f 0x9845c646138d2a 0x2b4e29e85e692d7)) (q (w 0x2ee26e9c96f0c11 0x384c6fa4e2b895a 0x184c6b14e2d8b62 0x1f9a309c695192e) (w 0x184c11581991492 0x374c0b846138562 0x22a45168a5e9493 0x3bc716801f1702))))) (q (q (q (q (w 0x11fc0c086130582 0x37f428d8d628c27 0x2da2454c30b1c26 0xc3c4544dd3973a) (w 0x45c3348a489153 0xadc15882c101de 0x7c0c08b8102ee 0x3f40c94a499c46)) (q (w 0x37f616082bf0f06 0x384e16181bb146d 0x9843fa81250fdd 0xb4c4514e2d973e) (w 0x1b643a089cb0782 0x38c65c0816f1c36 0x2e7471689c50781 0xa1470981af1c62))) (q (q (w 0x9fc1bc83271bfa 0x2b24118822714de 0xba434a8ab71492 0x6045c081770c26) (w 0x11fc26d88a9003e 0x252c34d84aa938b 0x22a44e2890d1226 0x6045c0861309b6)) (q (w 0x20f2309c01f08fe 0x8e24e2c8f10046 0x79407781af149a 0xad42cb82c1057e) (w 0x1a3c345819908fa 0x7c34a85b11bea 0x8e618d827704b6 0x292607781af149d)))) (q (q (q (w 0xc6c12d82c1057e 0x184c00f81811702 0x19ac5168692949b 0x8f40f2827f0bee) (w 0x1b744c789d904b6 0x45c0c08b8102e2 0x6041618e1301de 0x2c7c28586f48bef)) (q (w 0xad414b8cab0cd2 0x182237aca650fce 0x238c4e24609937a 0x1c0411f49c59172) (w 0x35b2564cb810c12 0x229c489884105e2 0x6bc37a8a2d1592 0x8e452682850bee))) (q (q (w 0x96c0bb808304ee 0x184c0c08b810636 0x8e626d801f08fe 0xf0430484df11d5) (w 0x2adc71184e709d2 0x26f44e181811702 0x229c69f87fc89bf 0x1adc3cf84df11c2)) (q (w 0x6bc11f87010df2 0x11f46fe8e130d1e 0x366413f8379064e 0x8e41418225045a) (w 0x60412d8b8109b6 0x7c30981770636 0x2efa11cc47f0d2a 0x146c5e2859305b2))))))) (q (q (q (q (w 0x6640d683390a32 0x1a5417b82f91ac6 0x217c6ae8a4084ff 0xb8c50680ef035e) (w 0x11f616082bf0f06 0x1a546748a050035 0x301c2438d9889bf 0x96c26d847d09be)) (q (w 0x8e4533827f0636 0x270211cc47f0d2a 0x244c4848ca70d36 0x187a13fc8e1121a) (w 0x142c34185b71af6 0x1a542cd85970656 0xc9c1c8819c890f 0x137c367848689bf))) (q (q (w 0x7740e0835306ee 0x3f408b8115035e 0x69416082bf01de 0x2d8c48e43538a0a) (w 0xe24399871d0a26 0x121e18e83c10736 0x2adc5c08e2d1a8a 0x23ac5cf84868bef)) (q (w 0x13a421285f70bd6 0x1ad44df876b09ce 0x12c0b886dd0dae 0x15941978355146e) (w 0x37640f18a610a7a 0x3bc08b81151a82 0x68c2b682c318de 0x45655b8b810a0a)))) (q (q (w 0x17dc39985110e39 0xf0c1cd83590712 0x2adc5c0831d0782 0x139c27484251c5a) (w 0x165c195826914c2 0xf041bc805d0b36 0x276412081e51a8a 0x2eec36e87410f56)) (w 0x1a54716816f1c36 0x9a655b8b810ada 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1825580289944514897476308764278790),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,1135037963014987929),(15,1425454),(17,309515236545801054768156917789),(18,282282369181081190045405478946),(20,127242025229758921382625287),(22,569517706485757750636843286676),(24,1171591),(27,9335174031211019157681),(32,16980582641),(33,7822338328240803946633),(34,7969898756286629200020),(35,316950433158366406686861361212),(38,4612122917624391098390),(39,58654781771951497856126905780153819152),(41,1139544862318100653),(42,1099011914909565140),(43,12550799533),(44,1094501165839007912),(47,126033247002113479417102347),(50,623997044324505294811948220585),(52,1071953480082833547),(56,15906463915),(57,32644945066126123295170586),(61,9187564044322604458152),(65,1085496715900305582),(70,12322888955985366491143),(75,13208386729564038815814),(77,9187564044322335940742),(82,139100771729578),(83,8781713157805590659276),(95,132503299317935),(96,1135041812513890484),(99,1094498417932353582),(100,9298280542513239851177),(102,126033542186047456325828627),(104,134702188167317),(105,1121523865061335251),(111,134704335896755),(112,139104597409979),(113,8458230324886134136814740573495322),(123,2809984),(138,12706325284010213632670823027040778532782786667769660573433903),(141,1008926170479853643),(153,1139544311555596466),(154,9187550532425552830630),(155,707150362641645626),(156,2332724719933924086383570313297926),(158,3383643),(164,1008905284121591904),(165,107214867234971),(166,1292566082363998234),(180,1139544861915447469),(185,173174826385422),(186,1085498367919128657),(190,5132066196407620016681475903127746),(200,194621209395299),(201,873790146729820294),(202,873792345753075846),(203,873796743799586950),(204,124806650757288),(205,14905419600110310195234),(206,873791246241448070),(207,873797843311214726),(214,107214464712872),(218,874060931337305936670510252112),(219,1324114368224616454),(221,1008897586466259079),(225,136905573966035),(229,1035923583082487942),(232,1914141447432036366),(233,1139539913106481325),(235,42041886283447707976425676387663806658),(236,139104530219189),(244,170158963913317241869693041469126936248326),(245,4722929494952654798896),(251,136903694819497),(252,10994736874783114616842),(262,837765199746654346),(263,66526963761232),(264,1053937981860438154),(265,1053944578930204810),(267,4169450602750334599185),(271,1359923),(273,9298248970029465772060),(284,1008928923755806873),(298,211692274780913678),(300,39549157744366023161490262293113553030),(308,1551065098145778031332386178968827916667502002658949324838),(313,1085463728873414798),(316,15090724718074006839310),(319,76171182108828087853252622),(327,1378133375302656018),(328,8590147609),(332,1121529913046163637),(336,1094477525197996179),(337,1089973376486105234),(341,626471110534659224960098320523),(342,34714767393885933500583382057903757640672481845282),(367,842272647530389658),(374,623997044361407791259610415304),(383,68915929897006010752950418),(384,1139513522210095258),(385,842268248611438731),(393,4908922549543368046539117016072206),(398,43435205804046),(401,194621209362531),(402,130857454854339),(406,14794739153262386675778),(415,136904567423128),(419,136904768463029),(422,4169446095851568209937),(423,2068998919981883390543564107759622),(424,13423403142),(425,344404805919885529151347444108219986075662),(432,13023977838920902246448),(434,8781695141208057913538),(435,74962256325246109491724454),(438,16711819465),(445,247615513981987629636415406086),(450,12175256455500821782538),(451,12175328513094859710474),(452,12175328519691929477130),(455,16710967385),(457,119860459298954),(458,128656552321162),(464,13429788193594314203180),(465,9335137998015349260457),(466,157235464577041),(467,4807475826508591366795195292188810),(472,76171219038350535755694252),(473,119857236893723),(475,1067447680156934282),(478,1090000867967975594),(484,6862972507525613363258),(485,14020088512500852293692),(487,70375254384713),(488,16309305491),(498,2271877492634163252125911457742864),(500,4612208489316382900253),(501,8892357580805304238225),(506,131955691233424),(507,131956429430928),(508,1135041811104358579),(517,2596433185703174020308357112676381),(518,12470512453668838203410),(521,133605831172243),(522,837755298705260571),(523,1094498968896159890),(524,133055135768722),(525,76473708765672976156090523),(529,108211921663782136115421254),(532,5132046388762307026720897019256989),(536,1121530462668038296),(539,1121529362955043005),(549,157234122612765),(561,8929224051753676865738),(564,8265136760399987286172),(566,8670987650769452613770),(568,1139544858761240749),(570,111230362982076263191945324),(574,66195625441943660637863984),(575,1053965473073709209),(587,139104932790453),(588,75264598438093461590319316),(590,38689795628727988885102606),(594,123315045737123898500644930),(595,123314123386407213708361757),(596,8781708649257690808459),(597,70371965788174),(602,41875712501565594266667604023073923272),(612,15385688009759605489756),(614,111225787599529900205940815),(615,15827882944721085726749),(616,9335079443521531822237),(618,344406467860582930799628387324907956338844),(619,1135028616763613340),(623,8670956114573656211590),(625,102264782405655),(641,125903880405126),(642,11342651527),(644,132506990731433),(645,16242229475),(646,16242262243),(650,1693423836756484184),(661,12765664863547799592989),(666,873789597309591690),(668,1080987064529297504),(672,11946827945),(673,136903694917813),(674,576522881220673615),(675,2454431560583041301546289728946210),(678,13208990271837423026246),(679,139104932921525),(680,7302553858654636807934968194465862),(682,15201166525826175991856),(691,1080992019110232232),(692,41875712501565594377366083961204605096),(693,127005405601958),(695,4192714342501109059612010883309064809450373186),(696,4464630030378501095449),(707,42041866003515191594967011814043500683),(711,42041724009311971071416465464545886352),(720,576524531696156754),(724,16308985879),(725,20771479616320842147974504603294384145),(726,576511335945879578),(727,13429788193594314162220),(733,1139547611231781084),(738,1080994218401956012),(739,1135037413930541228),(740,1135039063399170220),(753,1067480120246526125),(762,15680781871742624333872),(764,74055672631994578025996458),(765,70428415436174596618125454),(789,102816485187738),(790,576514083986726926),(793,76171292834334579537576138),(799,76473561164708137047490754),(802,136905372426419),(804,9150688575525389566132),(805,1117027414004367540),(806,1135041812513849524),(807,9298276039463032750258),(815,576527280542253112),(818,16711983320),(822,116009685147786),(826,9335124487215729164461),(827,589330187723269991831885406374),(831,133605831188693),(841,3539072),(850,15053124196676699816032),(851,14351864145614343323654),(852,8781713157803979694219),(853,252559716766156402435941285894),(854,128451098641342737766514699),(855,14942159955973048975366),(856,15089733908562725388294),(857,616566986015765833424005963970),(858,3481969),(859,3514655),(860,3547451),(861,4543722794896709565948417161257020),(862,4464634540575601393744),(863,14499591230488700059682),(864,14647165183078376472610),(865,9924645567924050935814),(866,3481873),(867,3514641),(868,14794739135668052885538),(870,3449113),(872,3416349),(873,5132046388157844247535015263961264),(874,4722803380417380663310),(875,3383583),(879,4243192539750364233750),(880,1053945129290055854),(881,14499591248083033849922),(882,14757976291497346990176),(883,14905550244087023403104),(884,3187043),(885,3219787),(886,8228094636420488282251),(888,1666414333284737106),(889,136905372663977),(891,2711851),(892,3383599),(895,2482304),(897,316946806048744545341571121166),(899,34458075442046894512341010),(902,3350841),(903,1013430877135978650),(904,32340979549720044529565710),(905,1418697662014439474),(908,1666466560019677234),(909,126456924520550),(910,14647165200672710262850),(911,136905372664009),(912,3318091),(913,3318097),(914,14942313105852063088706),(915,1089951383434608754),(916,15052993570294320398402),(917,9335151511563212128460),(918,1080944184179867760),(919,3187019),(920,702641815480746012),(922,1116972981198831736),(923,626472922447225724361094324272),(924,1728659),(926,133605831123122),(927,8966189605742276329642),(932,1053922586415644778),(933,1139543212648366288),(935,9335169527061703000269),(936,3514715),(937,1544798451580813394),(938,1878034033922162714),(940,157235464585233),(942,2535600816102142132265419658395682),(943,139104060407995),(945,9187577552375861838018),(948,15705358563),(951,3357573160184586780689),(953,626470506330048875623198916802),(954,16040878255),(956,136355885244595),(958,15973753051),(959,35063091988392191936053318),(960,134706416476306),(961,1458311),(962,9335137991416534663313),(965,1080994218402029740),(966,1661887643309064234),(967,3416427),(968,287236849716500806075570077743),(969,3481963),(970,188567989174286),(971,1117027414004408500),(972,1139531114798727325),(974,136355885326525),(976,38689795660256485684404272),(977,133605831155925),(978,133603280773274),(979,68725987041368),(980,103366643761299),(982,15200693644016407478328),(983,71939720181062681064751242),(984,35063092006408789468790858),(988,114852565094406983399596124),(989,38689795660256485415714833),(990,1544791853705740358),(992,13909421561056567590972),(993,8486304010308852867219),(994,139104529899674),(996,16712106073),(997,1540294300586934294),(998,11585118278274758623261),(1000,1540145),(1001,15680308985535077679152),(1004,138555110088899),(1005,14564253847),(1006,599230082477696399194557923467),(1007,517963990832455694),(1008,1085498367919333552),(1009,28723617905),(1010,119861331779730),(1011,1026919683100868776),(1012,157236270161945),(1013,8966171564951662182538),(1016,8892402621749313249456),(1019,27808651491857247890653210),(1032,810742502202212376),(1049,111225898316026438285582384),(1050,999920078253801619),(1053,355825057190330382),(1065,1139544861915709645),(1066,1053958323832209555),(1067,806214706070511642),(1068,837749804301860922),(1069,576522881958805552),(1071,986391133134307406),(1073,981864992377716826),(1075,1008886590141939808),(1076,48383209447438),(1078,16175128798),(1080,23286988814),(1082,71938244396500787288752267),(1084,119861331779735),(1086,4169401058206027431950),(1088,1135006073687965820),(1089,1089998115900391593),(1090,37782879876059934299996174),(1091,8892402629995650326701),(1095,73148498426724169733521542),(1103,9334989346784066486350),(1108,626468692498539027672157503656),(1109,837768498281513018),(1124,417815),(1165,1053941280395296874),(1189,8264925050529462878257),(1190,157236269916174),(1191,196819561537603),(1192,196819561537571),(1193,309519165923766777377276010522),(1194,1360113478899417105),(1195,1504313881341321230),(1196,31133455732192963578871822),(1197,9150621011627119288416),(1198,9150666047626010296409),(1199,2941215),(1200,3449209),(1201,70374650429462),(1202,3088753),(1203,1094503917638443206),(1204,38689869415704834284912662),(1205,111225898279992691517677585),(1206,13872496542763753201752),(1207,2892063),(1208,1071979318673268871),(1209,3383424),(1210,1585329197751664657),(1211,2028466290842674116885172300431366),(1212,563016481593032760),(1213,2891904),(1214,70375254458448),(1215,8855473062466563088465),(1216,3481959),(1217,1049461873043996824),(1218,544999334170386520),(1219,247615513981974117185715519494),(1220,72543851211628798608564368),(1221,1135037413930401964),(1222,3022976),(1223,3547423),(1224,360331405865205774),(1225,1058448728514674830),(1226,16308986006),(1227,11745304711),(1228,309519165923712734181814820878),(1229,133603280773290),(1230,8855419025868775497821),(1231,3506304),(1232,2351232),(1233,72544182730539139273932814),(1234,132507057856700),(1235,1458199),(1236,130857723322563),(1237,76171219038350535755956428),(1238,10552672619530864517134),(1239,1080956830509564006),(1240,11142315338119512449038),(1241,9298244509318174679241),(1242,1360178899908419598),(1243,20334198798),(1244,134156727763131),(1245,316950433453550340663233151036),(1246,3514721),(1247,3481935),(1248,576517382521610254),(1249,3514703),(1250,76168082456764684154847266),(1251,1292603468309823568),(1252,463914747386085393),(1253,3416379),(1254,2580767),(1255,1134987379708313724),(1256,594245071879327059109264850984),(1257,3440768),(1258,9335079445721964413122),(1259,1071983716719779883),(1260,3481903),(1261,1914056233065955342),(1262,122060556427459),(1263,199018786103370),(1264,16980418780),(1265,3449175),(1266,2810143),(1267,48383209455638),(1268,3383639),(1269,360331405865205777),(1270,1269907),(1271,3547439),(1272,238050374557710),(1273,8781442908839042203787),(1274,9335079443522806939842),(1275,2892119),(1276,3416445),(1277,1121529912374952103),(1278,1040456870933176495),(1279,1135006074023149614),(1280,3800425639383830544401),(1281,14315123807345938333762),(1282,16980418748),(1283,139104933011672),(1284,12550815917),(1285,133606032556210),(1286,103366643826827),(1287,1589797059895312398),(1288,1589797059895279630),(1289,157235464757270),(1290,8781708627814328426662),(1291,16174776495),(1292,1094504467595583658),(1293,3383631),(1294,1008921229120831632),(1295,576493741612089370),(1296,3416411),(1297,139104597016685),(1298,9298280537558256320614),(1299,1135004421198839854),(1300,2744607),(1301,1292577078822617102),(1302,138555109933185),(1303,136354475286641),(1304,68916963058810219499421850),(1305,66525956612110),(1306,127558852591791),(1307,873796744135131270),(1308,12685058214),(1309,48383209422862),(1310,127005338452110),(1311,130857387450534),(1312,783706608773414958),(1313,8634085096041432768608),(1314,12987084357369814777885),(1315,1008926173768187931),(1316,752184154120380430),(1317,16309330130),(1319,216198623187353614),(1320,8892402627796627202221),(1321,8892402614600339890343),(1322,614091106047893552814687125672),(1323,130853629141134),(1324,1035930179346415643),(1325,70374851567638),(1326,8590147598),(1327,8590114830),(1328,136355549806721),(1329,12550840490),(1330,2040037),(1331,12550611091),(1332,1085498366644265136),(1333,1117015864567865390),(1334,1135030266030686301),(1335,1071985917487980717),(1336,8412526040113757683728),(1337,94905289007684416478355482),(1338,3449203),(1339,8265127736155013578896),(1340,19109680885889549608608827686720192518),(1341,16616688715103144019930474951534026758),(1342,3416435),(1343,14020628948305098670140),(1344,1071952929991278727),(1345,12765709907790410670109),(1346,9297996781648163995804),(1347,1135039609732145308),(1348,9150639005139001606187),(1349,23690665998),(1350,83569393999950),(1351,1071985919098314891),(1352,157235464757273),(1353,8670987630975357599883),(1354,111225898279992692725637137),(1355,111225898279992692725645329),(1356,1139544862318485724),(1357,1035926881885814886),(1358,132506655138009),(1359,1139531664621740211),(1360,1008885487811026959),(1361,1634839654044090394),(1362,1071960626908471438),(1363,109411771653779054783848495),(1364,1089970077414260850),(1365,139104597278907),(1366,270248416054034446),(1367,1116971880478531599),(1368,4722848401019082522671),(1369,139100771664026),(1370,15503581334),(1371,131951059804241),(1372,122060489121946),(1373,1139544311153000629),(1374,1135040155125456974),(1375,14020088508102268911676),(1376,810743601982406702),(1377,1228851),(1378,13577366650333239574576),(1379,3449191),(1381,8412728729038447247554),(1382,1139544312226742453),(1383,9187505493132019597506),(1384,12618671958332241805382),(1385,13577853039093062697008),(1386,1058442130840731787),(1387,3122240455364105195389349438561857214248787978),(1388,8458366497383761163934009743867930),(1389,32340979549718945017839630),(1390,8892357587952331268290),(1391,76473561110659443088392348),(1392,103371348922331841928847382),(1393,38689205310393584729014289),(1394,70374045990929),(1395,102815948423322),(1396,309519165923789295375412863002),(1397,8855274904080005603375),(1398,508950193568432145),(1399,13023964328121953026096),(1400,157236269916185),(1401,1094503914617913483),(1402,1139544861244612796),(1403,3948017612972643033102),(1404,8634076146023963771018),(1405,851278746333962378),(1406,19193348121),(1407,133605831098555),(1408,12147933331),(1409,2842911),(1410,102258474082319),(1411,3948017612972643033105),(1412,70375254491224),(1413,1876088),(1414,4280162589088898326542),(1415,84629271881429188815798289),(1416,1139547611231690975),(1417,1292566082363932698),(1418,270248416054059033),(1419,8634076146574324023500),(1420,576487143736950822),(1421,136905506881717),(1422,1085498367919587497),(1423,9187505488733100589209),(1424,1139540460714762419),(1425,13208413754460270772294),(1426,157235464552465),(1427,157236270161942),(1428,16174768301),(1429,71939794188743396533059756),(1430,1359895),(1431,3473536),(1432,11142189231282564939793),(1433,19193454606),(1434,12765628834750780792861),(1435,134706416558269),(1436,134702725243050),(1437,1292603468309790800),(1438,4722803380417380696078),(1439,1135030266366484633),(1440,157234122432534),(1441,53331011780633),(1442,623994324130717185555184304282),(1443,1026919682631098536),(1444,102265051635847),(1445,139104933011688),(1446,134156727894203),(1447,417831),(1448,132506923573467),(1449,563012083009781840),(1450,15975150616248928559146),(1451,614091105974102072920221810888),(1452,2271877492634163252127011237855298),(1453,1139531665762648237),(1454,9298280542512233480372),(1455,1558314196654506013),(1456,114852675792886373922201660),(1458,13651113095330943262770),(1459,1085498367583994025),(1460,8590147606),(1461,76171182144862937689718954),(1462,1139543212648267957),(1463,15034212443),(1464,14966071387),(1465,121504625598552),(1466,3408000),(1467,576529478290440221),(1468,1035925232752582790),(1469,1080992019110232231),(1470,544998782937538574),(1471,123705192759430),(1472,9664061455),(1473,103366643826835),(1474,1504258905759932430),(1475,4722803382616403951638),(1476,563016481593065532),(1477,576529479565672540),(1478,111225898279992691517685777),(1479,9187564043226314383554),(1480,576529479028670524),(1481,15772475614),(1482,70374046162966),(1483,508960090381549647),(1484,1139543212648267963),(1485,15200693646216236204092),(1486,102265051004955),(1487,1080966175620202523),(1488,3514711),(1489,1013431976714764369),(1490,139104932831445),(1491,12322934001327489499150),(1492,136905506881749),(1493,12323506031599903391758),(1494,360331405596770321),(1495,4169401060405050466326),(1496,136904701575337),(1497,16174776489),(1498,16175161566),(1499,1292591920887226382),(1500,1585329197751697487),(1501,23689641998),(1502,13356023943),(1503,126455783997608),(1504,9335169527061367455961),(1505,1058449279075721355),(1506,8781695141208057774274),(1507,136905506963637),(1508,1121530463808970968),(1509,11585037213481465954351),(1510,70375254491216),(1511,1026919682966675591),(1512,1058469622188753101),(1513,68915929865480813361356946),(1514,623997044361407791260415459495),(1515,579413066993516285054074077322),(1516,136905574064351),(1517,136905506832565),(1518,9298275991628773589089),(1519,999919524135018579),(1520,71939498793112749145948328),(1521,1139547060938694829),(1522,1121529912979349685),(1523,2312442310028077872559061452996626),(1524,9335169527061367193780),(1525,12619077197076688879623),(1526,106390195055573522056454161),(1527,1094504467595583690),(1528,1071983720075149446),(1529,8966189605742343676070),(1530,73148203431966120884125842),(1531,9335124487216131694765),(1532,1135026963334570077),(1533,8590139406),(1534,70374045982737),(1535,596759038582136557562832109744),(1536,9298172444576438714572),(1537,623994324130717185556325417147),(1538,1139539910891774106),(1539,129205167038618),(1540,136123913954110099019494177768791812939782),(1541,76171219020334487710736585),(1542,70730351792736861997449354),(1543,73148646162831639393763532),(1544,76473487400253688167137481),(1545,16308986022),(1546,32342123342444148205731854),(1547,576522881220706321),(1548,15503966383),(1549,76473745663674069454127261),(1550,1058473471284658342),(1551,1103507265045233832),(1552,1116971880478941265),(1553,4612172460518827057181),(1554,1139544862318362829),(1555,8929278042715825545322),(1556,5050916750347700426100897631043757),(1557,9298248963432396005392),(1558,136905372786904),(1559,16175194339),(1560,1139547611231781052),(1561,9335151511563211866284),(1562,878300895263449260),(1563,1013432525933666450),(1564,1071983717927747759),(1565,8781654588467090677926),(1566,76473265980763713637466300),(1567,1121530463741853863),(1568,134705611301043),(1569,16980074672),(1570,1121528813870096557),(1571,914332989407846546),(1572,596756016009306079611686912194),(1573,139104395681961),(1574,1139544862318485692),(1575,12765628834750780792858),(1576,11585037196439035723823),(1577,13355929156955920621615),(1578,16617053857904990317674203731435069449),(1579,436899197002948633),(1580,106662426919046),(1581,1116994972370542650),(1582,16175055023),(1583,123155503849561),(1584,136354475475033),(1585,16443154598),(1586,1094496767389868207),(1587,316950433269082905973854011442),(1588,122058408583335),(1589,788221754212540562),(1590,16979976365),(1591,133053390684326),(1592,15772401839),(1593,576514084792131643),(1594,1085491219280551951),(1595,127558382452825),(1596,58639839069350577686372486),(1597,76170591776981236353024093),(1598,12322888965331215573009),(1599,1117027411990913211),(1600,13208386729564038815782),(1601,16980025520),(1602,1134986279256858705),(1603,702640713217220636),(1604,71939831077705953421156518),(1605,97866736615558),(1606,1121530463741403303),(1607,1612345848116142118),(1608,28455182449),(1609,130857656164570),(1610,599232499111751435999570624679),(1611,132507124932784),(1612,138553901154375),(1613,13423403159),(1614,15973753041),(1615,119307146248326),(1616,1121530463741403286),(1617,83573018345615),(1618,9298276032309361516649),(1619,1008885488952279121),(1620,8929296117045168758982),(1621,136905574195431),(1622,12148064403),(1623,136904768397462),(1624,114852565094406981989916701),(1625,16308936870),(1626,9150675058121249792105),(1627,8781677098768713244814),(1628,8486529193589360418918),(1629,1116991675178483832),(1630,37783101309056312416796689),(1631,103372086810108639601950742),(1632,13355924648408021327914),(1633,11946811561),(1634,102261494177850),(1635,1049431082355728518),(1636,1013430877135913114),(1637,71939498833651193173369000),(1638,846779546229465235),(1639,9335137998014946959547),(1640,981882585771892874),(1641,132506923573457),(1642,72846562295393017040019623),(1643,1504258905692782639),(1644,623996742166819326661630435495),(1645,1666395641519816795),(1646,76473708765689468830515373),(1647,8855450562615200546984),(1648,4612231017210325475353),(1649,1094501165839032494),(1650,1135043461781430389),(1651,76171477310752275358351477),(1652,1026923531391565992),(1653,564559297457987292910505246854),(1654,8412526040113757872262),(1655,12550791341),(1656,1135041812513841332),(1657,1089950282312196177),(1658,9298249016208954138736),(1659,9150566931049000927325),(1660,1117024656500203609),(1661,103365838463143),(1662,102816485335207),(1663,12617900201),(1664,66800641758581733673107611),(1665,9298240007917838819515),(1666,15089733908563463725062),(1667,85837127731351193309552651),(1668,123314123350369070840561689),(1669,15906332845),(1670,15680295474736128458800),(1671,8412557564211637756058),(1672,1026923531391606929),(1673,842270998262898835),(1674,12550750355),(1675,16308985991),(1676,1026923530921771158),(1677,1026923530921762951),(1678,1026923530921771174),(1679,9335174029561080225960),(1680,102816283967549),(1681,12618117945200270843926),(1682,995412080042664082),(1683,626472622208523650349258932396),(1684,139103858811049),(1685,76473302896780304889372851),(1686,594283158688024219005331275946),(1687,9187491977930661314694),(1688,1135041810500378803),(1689,8781501455634198216843),(1690,626472622208523650349258932401),(1691,626472622208523650349258989748),(1692,15503605935),(1693,102816351125675),(1694,1040456870798917782),(1695,86446460932894532718518289),(1696,8966176092743833821318),(1697,16308985895),(1698,1080943080641011759),(1699,83573018288262),(1700,601692661014597148005957599258),(1701,136904298979445),(1702,1135044011537268916),(1703,9298280542513910939817),(1704,11745435798),(1705,576510785384570897),(1706,68916815340722098231640220),(1707,98967590600782),(1708,134703195054261),(1709,1288149350664855566),(1710,355810761995763734),(1711,1026927379749372072),(1712,8412589094907258699944),(1713,125356406571176),(1714,136901278662824),(1715,1103505066156212320),(1716,579421830598381365356782805006),(1717,86749614612427828932345916),(1719,100953940049925979601756174),(1720,133603213549707),(1721,1076485117055426698),(1722,4612194984014454849553),(1723,1288079525166833681),(1724,3948013091778749390865),(1726,19194372122),(1727,12987070839973862924305),(1728,136905574064281),(1729,10134487054),(1730,2213875024314650247182),(1731,576529478290374685),(1732,111225898334040836727963696),(1733,75264524660127665212891330),(1734,1360184397399375886),(1735,76473561128674390548431036),(1736,14942159963120948363279),(1737,1139543212648169648),(1738,1089998668676251814),(1739,1292559484488859662),(1740,1071985917487882413),(1741,623997044361407791260415451303),(1742,1103448436743397464),(1743,1288079526509109295),(1744,11142315338119512449041),(1745,72846377841457033391915177),(1746,1089973376486072489),(1747,91282828442804668072321038),(1748,1360244320783122446),(1749,42041886293353041827052630464945422555),(1750,9335169514413695025309),(1751,8670987650767372263578),(1752,1292596321081557014),(1753,9187564047073396785321),(1754,73148129640482377456369810),(1755,13651712129607257440306),(1756,106394622792082213135155217),(1757,9335169524304802873450),(1758,12550774938),(1759,576514084724998166),(1760,8633923006042299809964),(1761,71335294353921087464898728),(1762,133606166454441),(1763,4949509654996515035728706335768745),(1764,9298140877039728304144),(1765,1080983767806246939),(1766,8486529197437449765032),(1767,119857237680263),(1768,76472970648190606449524875),(1769,837755301188452374),(1770,39216749288798679231456615177138700302),(1771,76473745618631475573719209),(1772,9335174016363987894441),(1773,873801694353703058),(1774,7464521001582445145525462170468369),(1775,4722848401019082498062),(1776,9298280528218313679027),(1777,1071983720074887207),(1778,9335169527061367193779),(1779,57491443542417847953778846112267059206),(1780,1080992561818869838),(1781,8412526040113757782044),(1782,1035913681504362524),(1783,8855464075063215849584),(1784,539769061058762446553242501160),(1785,71335294344913888814252206),(1787,9335110971469245931693),(1788,75264229480686291741327529),(1789,136905507012789),(1790,106664574525578),(1791,3948040130970779885582),(1792,1026919682966642856),(1793,8855274909032505942063),(1794,5132063721132004171058664059576492),(1795,9335169527061702672557),(1796,157234122432526),(1797,190771374563342),(1798,1053910490579599466),(1799,73450656274819708553101480),(1800,10552591554739719454767),(1802,1139547057851531384),(1803,1139544862251368629),(1804,19194404878),(1805,29058351118),(1806,601707776203323052467007324306),(1807,133605830926517),(1808,11585118287070851620893),(1809,138554572284001),(1810,91282533294843413626478606),(1811,8855491099955487432747),(1812,4543616315732389673539115950669871),(1813,12987070839973862826013),(1814,72542412068313880431288347),(1815,166579971268622),(1817,1080963428250927248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1314553 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5bc5ce8b8514b1 0x8fc38086b71386 0x4540d781c104d2 0x11bc5c08ab706a6) (w 0xfdc0d181a1062e 0x1b641428754822b 0x210469f812506a6 0x45447088a70ffa)) (q (w 0x6045c0858f07ee 0x136c0bb831705d2 0x68c0d0847f003e 0x31f449741158472) (w 0x16742f488eb100a 0x26fc11e81e50b2e 0x5c436e86b513b2 0x9a65c08695156e))) (q (q (w 0x242465381251391 0x229c48687fd1082 0x9a6530826911c2 0x3f46a08b4b09be) (w 0x76c1618c6f01de 0x45412d827d03be 0x11fc26d8177062e 0x60428281a10346)) (q (w 0x9a208ac01f0472 0x350426d84df0cd6 0x31bc07780fd022e 0x9f40ef81db0586) (w 0x4540bb831b04b6 0x14140d1847f003e 0x2cfa08ac2390302 0x33e4274426985fa)))) (q (q (q (w 0x1b5c35a876b0bd2 0x2adc5c081710dba 0x225c535821686a7 0xd4e53083530fe6) (w 0xd4c43381430b0d 0x6c26d8de50b3a 0xb0c07781170cd6 0x77c0ed847d1826)) (q (w 0x9a418d825b04fa 0x60408a8a6709b6 0x8e40d181a10a0a 0xc2c6b1401b8d2a) (w 0x3bc5a04115861e 0x9a60478a5e8473 0x12aa1a9c2770635 0x10c43464359811e))) (q (q (w 0x36fa212c64307ef 0x1fb223fc45501ea 0x66470e435986b2 0x344314487802e) (w 0x25f2282c0170026 0x2d2c637456587c2 0x358a2c3c1c10ab6 0x62413d8275084a)) (q (w 0x4945b4458f8636 0xb8c5068cd08bd3 0x17de18d81891a22 0x182618d82810311) (w 0x37ba309ca051ac5 0xf5459d46cf923e 0x2746ef46f59522 0x374a431c81b102a))))) (q (q (q (q (w 0x2da2526c0f50dea 0x293607a8a4d173e 0x2741ea81251679 0x2034414881b102a) (w 0x3184526ca4d1593 0x2cee26e82370036 0x180a59ec0f51ba5 0xd241e388ad0aae)) (q (w 0x278c3b5844509d2 0x2a4436d86d7176e 0x218c07a8b3d013a 0x8dc00d8c610d2a) (w 0x31ba431c27d09ba 0x364c34181dd1b8e 0xbf434a86010c06 0x2cfe13e81a50616))) (q (q (w 0xd04285863b1531 0x16c40418df313ea 0x3842041c1a50746 0x1ddc4c7808310c6) (w 0x2cfc1e383ef09d2 0x2cec13e81890f0a 0x8dc00d8c6109b6 0x20e17e82e909ba)) (q (w 0x246c1d1cbb71521 0x22a44558811013a 0xc3c18580831aae 0x136c11b801b05fa) (w 0x2e54475408389ba 0xb04666847c87df 0x11f618d825b1a22 0x9ec30981ab149a)))) (q (q (q (w 0x182418d818904ea 0x8dc00d8c610106 0x2b22041c4dd09b6 0x137411b801b167a) (w 0x21a41a4892e8c27 0x2b24309809d0dea 0x112426e82370036 0xc2c08a8dd90b0e)) (q (w 0x20c19f804105fa 0x163c26e82370036 0x8dc00d8083067e 0x117c477408389ba) (w 0x27424e41159036 0x152c0c586aa867f 0x62e13085eb047e 0x1a3a24ec8f70a09))) (q (q (w 0x2ccc11f450582c2 0x163e4f7898f0a97 0x184e12d8b810955 0xc44355c31b02f6) (w 0x135434740838106 0x1e1655b84e889ab 0x28146748b470149 0x2adc4be486385fa)) (q (w 0x29363ff8a709153 0x1cfe39f822917dd 0x3182538ca91105d 0x2e7457e4a9989ba) (w 0x2a444064b339036 0x8dc00d8a71095a 0x12b44274b3b89ba 0x2cfe4d08b3a967b)))))) (q (q (q (q (q (w 0x2d8e41e84ad11e1 0x23c0b84b3f967e 0x9dc60f807a97df 0x307e334866b14ca) (w 0x2f1c14b8507177d 0x32ce0d78cb2978f 0x33464a184ad1095 0x13945648b630dea)) (q (w 0x2a3404e84aa8deb 0x137411b801b0dea 0x1aac304825b12f6 0x137411b801b0636) (w 0x355c1eb87fe8957 0x136c09f862b1ac6 0x307c54c462b89ba 0x9dc31584e90892))) (q (q (w 0x36f409f84da8c57 0x6c0c4862b0506 0x247a315c4dd046e 0x29b45b1847d07aa) (w 0x5ec26e84e909ca 0x17da355c31b0502 0x2a64332847d88fa 0x18ac0bd86ab0892)) (q (w 0x12ac26e82370036 0x115441745f78636 0x9d414086ce8c57 0x2b2659e89488d57) (w 0x11f259ecb810b1d 0x163a23ec17b0036 0x8dc23e88e5013a 0x96c59e831b04b6)))) (q (q (q (w 0x3d45f7447d8636 0x2bf404787ec8b1f 0x137423e4b3d82de 0x20445488d5688fb) (w 0x307e07a881a97df 0x33e60b7816d013a 0x12ac2fb847d0eed 0x353463088a888fb)) (q (w 0x9f40ed81df1826 0x11f40d1831b04f6 0x12ac26e82370036 0x1244595839488fb) (w 0x10ac00880d50b92 0x136c08084310676 0x14b4655855908d6 0x2efc3c186690cce))) (q (q (w 0xac415b8a390582 0x13921cac695034e 0x1bd2255ca8d16c6 0x6c34a84e902ea) (w 0x20a20bac4dd046e 0x11542fbc80d1c56 0x12b46ea46f58c56 0x176430083c709ce)) (q (w 0x12ac04e862b0dea 0x137411b801b0d2a 0x49440a417582ea 0x33e45998a91101a) (w 0x6c0ba8777131e 0x8ac18684dd046e 0xe546b1847d0462 0x137411b801b14ca))))) (q (q (q (q (w 0x2cfc272417588fa 0x8dc00d8a99072b 0xc2459fc97b09ba 0x2edc5f74d4188fa) (w 0x146c04e8df31236 0x358c0cc88ab1aae 0xc3459f4bef846e 0x6c0ba8d4117de)) (q (w 0x5d623e84dd046e 0x12b422f89bb1245 0x14744228b0b169a 0x358c44088110332) (w 0x5d417b82fb05f2 0xba426e82370036 0x9f46d9417588fa 0x117a4ddc69508bf))) (q (q (w 0x1a542748785078e 0x29a438889a288bf 0x138c235837909be 0x136c34a84dd0922) (w 0x10cc06f829f02ca 0xa1433586671a9a 0x6bc0ee81bf03b6 0x47c07782c30582)) (q (w 0x8dc00d8cf902e2 0xbec0d182e909ba 0x1ddc4c7817b1702 0x5d40bd847d08be) (w 0x12444ab8a8c88bf 0x1fec4b588fc89bf 0x1ad44df84df11be 0x2adc26e82370036)))) (q (q (q (w 0x137c36e817089bf 0x5940af80ef01be 0x7742af82c3057e 0x1124334866b0a7a) (w 0x2e0423e82fb08be 0x13745b7817502f6 0x160c53f861a88bf 0x110c1fd8491096a)) (q (w 0x1b6436d89f913c6 0x2e0464280ef02e2 0x57c0bd82c318de 0x16740ee85570ac2) (w 0x1a5413e86010c06 0x5d40d281a305d2 0x13a41e3847d05f6 0x117c54c84e5092a))) (q (q (w 0x1e1426e82370036 0x6c22f8a9902f6 0x11f64bd84dd046e 0x24043fd83d7041d) (w 0x6c54c847d11be 0x5ec22f84dd046e 0x304c6a6445f96e2 0x11f60d181db03be)) (q (w 0xf541e389bb19a1 0x12ae25584e509d2 0x23c225acb3b16c5 0x366c16144df94e2) (w 0x6c4bd84aa8f0b 0x13740ba845f046e 0x27454582c28957 0x2a340ee855f0dea))))))) (q (q (q (q (q (q (w 0x8dc00d84ab18ee 0x5d626e817508be 0x5d454c845f0729 0xe5626e82370036) (w 0x1ddc4c784b51611 0x8dc00d8a99072a 0x5d60ba84dd08be 0x139c08a83d512b9)) (q (w 0x353208ac4dd09ca 0x28e463743958a5a 0x23c46f4867c88bf 0xb0436c8d7c8957) (w 0x5d2071c12501c6 0x2c2c3f340838106 0x2da44f18ae082eb 0x19f607a84b593a6))) (q (q (w 0x25845c585db0cb5 0x2dcc33e45db93a6 0x2e0455b86d48deb 0x25760bd8a8492af) (w 0x281c3d1856308d5 0x162c3f5496b9696 0x1ce406a82a115fe 0x1a5c16081010022)) (q (w 0x374a150c29d1a2e 0x115437a47eb972a 0x268e1a488688deb 0x237a4ddc0830de9) (w 0x11fc07a89bb172a 0x2584213856e9377 0x14fc4c283dd073e 0x83e1078b0913a6)))) (q (q (q (w 0x202c1cfc08f0fbd 0x69c70344279206 0x2db40b086088adf 0xb841718b470dc2) (w 0x2814020856f19d2 0x3542494a7185fa 0x68c441850a94ff 0xafc29886209517)) (q (w 0x5b404e8b9c95c3 0x2eec2734b3b82e2 0x122459fc11f092a 0x9844cc4b6f8926) (w 0x6225b8c08f07c2 0x68c18b831b04f6 0x8b418d4b738342 0x80c2cc823117df))) (q (q (w 0x3216297866a8407 0x2dca4d6c9ad1205 0x4c44814b7382f6 0x336415f4cf9916e) (w 0x14c43b44cd98346 0x35b60418b929a83 0x254e256812512a5 0x35326bdc08310d9)) (q (w 0x32bc6a64db38aa6 0x2e0437f823e9b7f 0xc6c12d82811b8f 0x26c00582a30562) (w 0x2ed26e9c1af046e 0x8c4274dd58106 0x235c43d89251292 0xf545b14ddf916a))))) (q (q (q (q (w 0x27126f7c4e509d2 0x8ec04e8b05031a 0x2dc44a0423b847e 0x22d44a488091276) (w 0x88c4b68846938b 0x22dc0f8893c8447 0x220e0d18882960b 0x29946e6cb291b99)) (q (w 0x1b8614986e09beb 0x381e6748d1100ad 0x1a5c370852f1a99 0x363418d4e119726) (w 0x6243bb82fb13de 0x13745c08ab709d2 0x384e2a2891e9b1b 0x6bc6c68e0711ca))) (q (q (w 0xafa6c6c2c10586 0x2efa70eca651c0e 0x2d723c2ca650f0a 0x35342b3833706e2) (w 0x25b25aecbbf0526 0x20244bf88051856 0x339c4c289169c57 0xa4c3678cbb19d2)) (q (w 0x38d60d18d4e9c63 0x674302838d1315 0x123c0df81dd0536 0x2ed408f82c30582) (w 0x2e544ee816f01de 0x2d8c53686b7013a 0x2c244cf83c7092a 0x68404184dd12fa)))) (q (q (q (w 0x38de13e831b05f6 0xbec5ca8b631611 0x3bc4ab827b0636 0x38e60d281a11a7a) (w 0x3bc1f7897b1bdd 0x2134256804687df 0xfba023c9471272 0x2f5418d82c305f6)) (q (w 0x38e40d281a308fa 0xc3c1a943ef9c6e 0x5842408dce92f7 0x1dbe3b788088903) (w 0x4c0d6800d19d5 0x1eb64b987ac99d7 0x29c254fc30b153d 0x11c46194a719896))) (q (q (w 0x281c43c861a88e3 0xc3c0b44e398c6a 0x240419f884e82d3 0x30fa19fc8ef1282) (w 0x14fc3d64e3b8c6a 0x2efc0ed831a9c7b 0x19240b44e3f857e 0x1b3a324c30f0b72)) (q (w 0x652720cd570a8a 0x2bfc19487391a2e 0xb8c03685d70b16 0x162e17e899b053a) (w 0x1ce43af84810329 0xb0c0ed8ce8832b 0xbf45028c430582 0x133e26787168903)))))) (q (q (q (q (q (w 0x267c4de85db09c1 0x176e09882d289c3 0x652721ce351be9 0x266c57f82e30452) (w 0x65617e829d1ae2 0x254c6b8c17b1019 0x209c4148b710fda 0x26ec722c815105e)) (q (w 0xbc40478ada9c8f 0x24dc5cf884b100a 0x25d2724c9431162 0x200c092808f1776) (w 0x1fba5ddc8af1092 0x167c10b87f512a6 0x23c507897492a7 0x254c45b880b03e2))) (q (q (w 0x96c0c08e491776 0x29ca507c1770636 0x5dc5cf884b099e 0x133e4a188b1126e) (w 0x1ddc160898f0471 0x12b401184e5050a 0x21bc48c81771092 0x8e6457893d1196)) (q (w 0x38b43fa8ae90fdd 0x2b6a465c95304c2 0x202c092808f04c2 0x60446588b710a2) (w 0xba4267823902ee 0x21b45c98e47141e 0x1f6c29b42398106 0xb0c15f86670c2a)))) (q (q (q (w 0x133e0e08bb10ab6 0x23c4ba82611421 0x232e11682828a6f 0x1fbc4248da1106d) (w 0x1a4c58489ef095a 0x4940478a5c92a7 0x254c45b88511016 0x3f4580495384b6)) (q (w 0x283e0478da881fb 0x284636c89cb14e5 0x7bc06280270315 0x283c0b78a5f047e) (w 0x147c04783e104c2 0x267c35b89730f3e 0xc6a013c69313de 0x62e71980c5856e))) (q (q (w 0x2b2456dcc171011 0x14bc5964ae99282 0x5dc33586970fd6 0x35ec11c84491c8a) (w 0x1fae04189bb1ada 0x2712580cb811b05 0x35b472249c588a6 0x27140c089bb1af6)) (q (w 0x1fac6b68d7b0472 0x9844c68b8c8473 0x19ac29e881b0fd7 0x2ed441485650892) (w 0x27164dd80830fda 0xa140d78e2d0475 0x263c16082c302de 0x255c3bb80ef13de))))) (q (q (q (q (w 0x2e040bb823b89d2 0x31ec2734b2d956e 0x80c36b806f0ed6 0x3bc07f8a371676) (w 0x3441978375023a 0x1f9c2b380df1882 0x2adc53284dd177e 0x19ac0bb8b1b0cd2)) (q (w 0x20c5da8b2d0892 0x37e11c89c5046e 0x4760d081df1509 0x19ac58d817701be) (w 0x27145da8b2d0892 0x2f5463740df8106 0x45c334420394ca 0x80c0d1818b0f0a))) (q (q (w 0x8dc4e28bb501be 0x35c206fc2390106 0x2dcc5df82850046 0x203c40b8815105e) (w 0x37c0c084dd1042 0x37e11c89bb046e 0x20a21bac53f1529 0x25cc3cf8375176a)) (q (w 0x20c41687ed104a 0x8e406f81771376 0x2e0455b823a8f0b 0x377a11dc7851baa) (w 0x2efc4e2c28508a6 0xafa542c239046e 0xc5c18d81db138a 0x37c54281a30342)))) (q (q (q (w 0x382206fc23b0f0a 0x22d4404884f011e 0x112c011423b88a6 0x205c4078821101a) (w 0x267c35b817b0897 0x37c4dd8815105e 0x2efc64a8c6e8f0b 0x37c0c08784938b)) (q (w 0x112c0928a1081bf 0x5ec3f6444b901a 0x1a4c35b89ef141e 0x209c0f8844b133e) (w 0x37c4dd8815105e 0x24b45b888008897 0x1e1649788ad126a 0x200c402859f1065))) (q (q (w 0x2ac44014a0f9016 0x5dc2254a118fea 0x24540118846950b 0x22b449a886b118e) (w 0x31f45ce816e8047 0xc6c1748a11011e 0x267c4e186b704ee 0x37c32881751c06)) (q (w 0xa1401182970896 0x8e45428237177e 0x283a011ca8517ba 0x25cc52f879f011e) (w 0x45c142866b1bbe 0x1e1416182bf01de 0x96c13e81df03b6 0x68c0d083170636)))))))) (q (q (q (q (q (q (q (w 0x8e406f80230f0b 0x112c0c08a850896 0x24dc67a8b648047 0x167c6134a11927e) (w 0x24b43128b60952b 0x2cb649789351262 0x45c1418dd30585 0xac433486670636)) (q (w 0x2efc4e282b5034e 0x37c11c82370f0a 0x2cee54280230896 0xac418d823b12a5) (w 0x1adc3c28bbf138a 0x37c11b8b3b133e 0x2a14011844b0472 0x8f2011c44b0302))) (q (q (w 0x27434989ef0fa2 0x2ed4413881b03e2 0x26ec04188150622 0x1e7c1ba40df8046) (w 0x205c0138973104a 0x206460d8027905a 0x37c41488151046 0xc440bb817b0fda)) (q (w 0x19aa11cc9bb0046 0x8fc22486f90aaa 0x23c63781af0a6e 0x38cc11c802707c2) (w 0xc6c0bd825b0fda 0x37c4148815046e 0x26ec011831102ee 0x9e04e881a8047)))) (q (q (q (w 0x4944cf86b702de 0x26ec40a8023101a 0x2e74643862c81bf 0x8dc1e48a5d024a) (w 0x37c01181811702 0x2d04593883e8047 0x1b84504881081bf 0x8e65c9829d099e)) (q (w 0x96c3f683e103d5 0x20a417d831b02f6 0x8c5c9882710da 0x7ae4dd882f0106) (w 0x3bc22483ef1b19 0x17dc1ea8baf036a 0x21b4414859f1036 0x2e4c41382370472))) (q (q (w 0x203425680830046 0x6d64dd882f03d6 0x1dac17d85f71035 0x2d7423e89730636) (w 0x20b40da82a11c86 0x26ec0418237105e 0x4c33641b58046 0x1a5c50486e115c2)) (q (w 0xa741608b931616 0x2c220f5cc130382 0x1dac6f7823999a2 0x2c04161423b92e6) (w 0x8dc7088e1d0793 0x11245d880830046 0x23f21f7c1770476 0x247449f884b0816))))) (q (q (q (q (w 0x2e2a205c8cf10e6 0x604574444b8b3e 0x7ac43683ef02ee 0x8dc0418023036a) (w 0x2bcc0a1833e83d7 0x19ac66c87350b96 0x299c16081dd022e 0x304c68b80590d2e)) (q (w 0x7ac0418237053a 0xcfe01181b502ee 0xf843e7867b1015 0x12342058bcd12e6) (w 0x188c3c083f918f6 0xb6c0c081170cd2 0xc6c15f82c305d2 0x2d740d1847d17aa))) (q (q (w 0x8dc5328e4314ce 0x8c0bb808309ba 0x2f340c08c2087df 0x5dc19f83ef1592) (w 0xd620dac1eb036a 0xbec18d817b04b6 0x282466c881083d7 0x20a219fc29d0dc2)) (q (w 0x2e2422582e90c12 0x12b419f882b0c4a 0x2e4c41381eb101a 0x8c04184dd046e) (w 0x26ec41781b50ca2 0xcfe204800683d7 0x2ca413e82df1021 0x8f4414811f03ca)))) (q (q (q (w 0x1adc4f7837502de 0x25cc4cf86930f3e 0x5ec12d87ed011e 0x209401182fb0636) (w 0x182408a42df9376 0x2e244b982e90ed6 0x203425682a11056 0x20c26e823705be)) (q (w 0x7ac41786510046 0x8ea08ac1b51376 0x5dc43681eb88a6 0xb7e04181b5022a) (w 0x255a1acc4ad1089 0x3bc2e5818108a6 0x16434b82c119b2 0x19440418237053a))) (q (q (w 0x8c08a82df036a 0x1ffc3b58bec87df 0x1f9c4b98d57108a 0x5dc59481811102) (w 0x21141ea8d868817 0x220436787e71aae 0x6ec4ec89b4899f 0x1bc0b78c590dba)) (q (w 0xef408f8b81064e 0x301c703825b045a 0x133c0d480570402 0x102c533817709ba) (w 0xb7c11b8bbf0526 0x6ee011811507de 0x246c3f383590f71 0x80655488810d9e)))))) (q (q (q (q (q (w 0x5bc0478a0f1001 0x96c1128ae7023e 0x8040d480571c0e 0x267c3cf87cf0d6e) (w 0xa4c20581bb12e6 0x4540bb8237177e 0x6d416f83ef0046 0x8c2298e368377)) (q (w 0x7aa0ddc1bb036a 0x6ec0da811502ee 0x6d64db823c822b 0x33420ddc8451bd5) (w 0x2c244be8e2b07c2 0x194422989730f7e 0x189422983e883d7 0x80649a8931108e))) (q (q (w 0x2d1a16fc97f1589 0x338c29881331412 0x1a5c14e8c131336 0x4ce62182fd140a) (w 0x8943af81611565 0x4cc53882831196 0x206a099c1891886 0x20c5c98d270e6e)) (q (w 0x45417e8c4304b6 0xd664dd88290046 0xfa6335844912f9 0xfa4416898d06e9) (w 0x20a41f08359104a 0x76c0ef827d1826 0x1fb409981a30342 0x26ec04184dd046e)))) (q (q (q (w 0x4ce01181151886 0x8943af8b3f1565 0xa0c4658ab71702 0x310c041823710da) (w 0x37321acc023022a 0xb0a1bac2fd140a 0x2da422480ef005a 0x2acc24a811f1612)) (q (w 0x8943af80e101a2 0xdd414188cb1412 0x5dc621823706b2 0xb601181150266) (w 0x2dbc36e87d31339 0x47c20d8b8702de 0x15fc5598ab71702 0x2fa469a859d0b02))) (q (q (w 0xafc07781170cd6 0xbf412d86970902 0x77c0d081a302ee 0x20c09981db1826) (w 0x8c621802d04fa 0x9c0da402d822a 0x29417181e5023e 0x96c01681811a22)) (q (w 0xbf450289bb1886 0xdd2011c1150046 0x9e621886d04fa 0x20a2016c0930e21) (w 0xf8442540d188aa 0x4564be8b770fde 0x4ce40585651285 0x62c3334359822a))))) (q (q (q (q (w 0x2a9c41e43759a9a 0x390a1f4c83f1092 0x78466343ef90da 0xede11983b68817) (w 0xc0a20dc5cd16cd 0x174439f43038276 0x14c613d86aa899f 0x32e229bc3391815)) (q (w 0x1a544b84555922e 0x15be020856e8bef 0x3332304c1a70c91 0x68c064462d81ae) (w 0x19262ea8c388193 0x20ca03dc55f00f5 0x1a5461d467b8d3e 0x1cde0208e348d57))) (q (q (w 0x337239fcc9714a9 0x10ac4c44785834e 0x1f0e06d87c28fa7 0x30a23ddc6a30f75) (w 0x340417248238352 0x254e5328bd49067 0x10a24abca651b35 0x10403244298352)) (q (w 0x25c634e8d6a80cb 0x37623d0c6a30f41 0x68c2c349898346 0x26760c28d3e8b0f) (w 0x19218ac3150851 0x1ac3ee4065834a 0xb8428d87e68853 0x34723eeca630b26)))) (q (q (q (w 0x25b24dac0c91c22 0x26ee47588e7157a 0x28464a08a11125d 0x303252ac3e11c55) (w 0x2be420c842d0676 0x29761148b46885b 0x299e34582b5177d 0xc2c538ce330635)) (q (w 0x2af61128210950b 0x19e2570c59f1215 0x27e4257865b0eba 0x2dd45c482c712c2) (w 0x1894178897913a6 0x18bc16485aa8ebb 0x19842f285eb0c62 0x312c0a445ab8cb6))) (q (q (w 0x18be17e87850dc2 0x152a318c86d1211 0x8dc3fe894b011e 0xd3a330c1810a97) (w 0x111404c80950812 0x2a442a481710886 0x207c4c2865b01ea 0x219448888c118c2)) (q (w 0x1a4c4c789730f7e 0x263c33089d313c6 0x1894597869313b2 0x5c204cc0231222) (w 0xa3c07787091b22 0x102414282a70582 0x1a4c4c785a10c1a 0x18c2147c9d314ea))))))) (q (q (q (q (q (q (w 0x2304167828f0a02 0xd3e011890f10ca 0x169c1ff82890a8d 0x314c2d0860d0b4a) (w 0x2cbc3c986250a02 0x229c31889d314ea 0x197c3df865b069e 0x2194460890b12e6)) (q (w 0x8c489890f0c4a 0x10f43784289976a 0x274c52f8a7501de 0x31840c087fd011e) (w 0x243448886250512 0x8c489890f0132 0x207c0bb88408133 0x20ba144c0f5024a))) (q (q (w 0x30ac312808f17f6 0x20a42c78804869f 0x151e0478bfa87ff 0x19e22a4c7ef101a) (w 0x5462cf87b902a2 0x16964018547104d 0x15242d2815109bd 0x263c1a783ff167a)) (q (w 0x5464b986930f9e 0x169e40085471049 0x263c1ff89851726 0x21a2318c693069e) (w 0x18c40a8465b9702 0x201c2a3882a82a3 0x20b20a8c1510c63 0x5442a3c8090a8e)))) (q (q (q (w 0xa141738c5a82a3 0x183c0f2811f024a 0x29d421e823d167a 0x274c52f89d9131e) (w 0x23c1308b2f0d26 0x20bc41487ed0c4a 0x54422d880d1056 0x63c14741518a8e)) (q (w 0x29d42d0860d0642 0x21b42d3428f93a6 0xa3c5da85a50a02 0x197c2a48b3d024a) (w 0x544349834f131e 0xba45c441518c62 0x1ca462d84b105c6 0x9e4142811f024a))) (q (q (w 0x1adc53a860f167a 0x297c4cf89d3087a 0x208440b8457089a 0x1fb40478625101e) (w 0x2034415882f08b6 0x6142a3815108b6 0x26604c817f030e 0x26e40a8c79d05c5)) (q (w 0x12d445383fb053a 0x47c52381250886 0x21044cf8b691742 0xa3e0bd87fc84f3) (w 0x3d452f8279011e 0x8c04c8c61103e 0xa7409288a68643 0x3bc35b82c102de))))) (q (q (q (q (w 0x23c1a7ca5f133e 0x6040bb87fd1082 0xc8604c80230642 0x26e425a829d02a1) (w 0x23c1fd87fb0fea 0x2e8435b81710886 0x26542714151933e 0x116c3f6443d81de)) (q (w 0x5c40a8808f1012 0x47c0938125087a 0x267c2a486b7167a 0xc840bf8187030a) (w 0x116c41740998132 0x1b4504821082a3 0xbf414e899b05c6 0x18bc3708d368643))) (q (q (w 0x210409288a705fa 0x5bc07a881f02ee 0x10f64cf86b714be 0x10f4226c09d11c1) (w 0x310a21ec023046e 0x2acc17182291c0a 0x2cf222bc2fd17d2 0x115c08f899f0d6e)) (q (w 0x6140c382370dc2 0x1fd222bc099087a 0x152409284e304d2 0x9a64cf86b7167a) (w 0x5fc0c3818508ae 0x2aca21ec099087a 0x8f40b781e5023e 0x17943d589ef131e)))) (q (q (q (w 0x24345f4895b0b3a 0x310c013825b1c66 0x8c11b87fd011e 0x2382013c09905fa) (w 0x207c07a8457972a 0x9c25ac1810963 0x9e011843d1726 0x1adc52f828902dd)) (q (w 0x12d43fe4289933e 0x9c4538289011e 0x19ec55740278046 0x794621825b047a) (w 0xffc59e811f1566 0x169c35b89ef0f3e 0x16744cf869312e6 0x151e12d8c42896b))) (q (q (w 0x1e5c32583f509f9 0x2fa22a4c4bd15ea 0xbf411b8a85096a 0x26421e8b93176a) (w 0x9a40138185030e 0x9c0bf8187030a 0x242c5c98908804f 0x207c07a8278887b)) (q (w 0x1ff40c0817b18c2 0xc844538289011e 0x8c04c8027046e 0x3184434881e84f3) (w 0x21040928bac8643 0x6040bb87fd194e 0x2741a488a70642 0x10f448688e10b16)))))) (q (q (q (q (q (w 0x9e42b68bb51726 0x9c34b8023046e 0x350416242798132 0x51c00c80d5032a) (w 0x844114875f097a 0xa744cd82e300da 0x1a5c11b826905fa 0x2e4c2c58268832b)) (q (w 0x61c0c28195176a 0x9c34b827902fe 0x229a013c099046e 0x23c486828907de) (w 0x276411b87fd0a96 0x8c4cf86b7165e 0x207c54888e08133 0x267c35b80990302))) (q (q (w 0x152a04cc023004e 0x2cbc4cf89d90d6e 0x9c04c8041121a 0x344417141958046) (w 0x49445382fd1886 0x2da44208a65023e 0x6040bd881f01ea 0x8c0138099032a)) (q (w 0x27ec08b82a08133 0xa7460982c11412 0x1ff40478288832b 0x9c04c8195114e) (w 0x2d0213cc023046e 0x207c42082c581ea 0x1adc13c818102f6 0x8dc0ca88a7133e)))) (q (q (q (w 0x26601180270132 0xf220cac4951745 0x390c1ba8b5d03ba 0x2640138187046e) (w 0x6140c3817f04d2 0x15c4da42798132 0x3624532823704b6 0x8dc1ba83ff0a7a)) (q (w 0x1adc2d284df10da 0x2e4c597899f0d6a 0x2640138185030e 0x61c0bf826904f2) (w 0x30b2013c099030a 0x310a13cc5530d66 0x26401381870c26 0x61c0c2817f04d2))) (q (q (w 0x5fc13440278132 0x61401382a1030e 0x186a013c2370132 0x1ad433d40998652) (w 0x1eb44bc8ca484d3 0xc86047894c8543 0xdd6405890310a2 0x201c47f83211099)) (q (w 0xc241868cba8643 0xbe417b8cba8793 0x6b40ba8d6087df 0x299432882f708fa) (w 0x77c6a6422b8456 0xd2447c43ff8346 0x11f622287cb087b 0x12d64cf86b71ab5))))) (q (q (q (q (w 0x2e1226fc59f0cf5 0xf644cc454b87b2 0x317c4ad87ac8b17 0x169e22d88268b4b) (w 0x24ca2f2c26b003d 0x27e42558b850402 0x139c3b5876d1436 0x1aec4794201956e)) (q (w 0x29b410089111226 0x4040c080a30852 0xb6c12880890062 0xb0c14d82fb05b2) (w 0x7c0dc8c6f057e 0x179418d82e90346 0x328c1284201804e 0xafc16182d901ae))) (q (q (w 0x5fc18b801f0372 0x6840d18201030a 0x80601385e50636 0x80434b85d5003d) (w 0x25944b64201804e 0x1f044b644298cf6 0x18be09387948c27 0x28a2f2c0270bc9)) (q (w 0x81c18b803102f6 0x174c12b825300d2 0x6840d1801f0372 0x174c50a46318636) (w 0x9c318465f8372 0xafa100c5e50402 0x18c617085e58486 0x20246dc83e115dd)))) (q (q (q (w 0x24444a489411276 0x242c3e787b88cc3 0x25cc489890f121a 0x96c536866103d6) (w 0x31ac16046bb84de 0x17962f287a9057e 0x1bc62cf86250851 0x243c486890b1212)) (q (w 0x38c42f247099226 0x37244ba88fc8f27 0x2c2409987a70ed6 0x318412d870912e6) (w 0x24ec65e88088267 0x4cc48889491282 0x9bc35d817718c2 0x9c00f831b04b6))) (q (q (w 0x295433e88288267 0x2c244be87bf092a 0x96c630870912e6 0x1e7c26f46bb84de) (w 0x244c486890b1212 0x1aec0bb81eb12e6 0xc6c137825b0266 0x3182099c027003e)) (q (w 0x167c564821702ee 0x250449d88090cc2 0x9bc09989111292 0x9c00f831b04b6) (w 0x71c2ea83668267 0x804286813306cf 0x1f72099c027003e 0x229a330c5d3040e))))))))) (q (q (q (q (q (q (q (q (w 0x5dc62f46bb88a6 0x1c2655b8bdd12fa 0x9c00f8c710265 0x1f1c12d82688267) (w 0x167c22d896d0636 0x227444988130c4a 0x226444b889b112a 0x167c3c6867a84d3)) (q (w 0x2094415882f0a02 0x116c414478d88b6 0x27fc26f85548f2b 0x96c3c681e514c6) (w 0x99c3c985a70f2a 0x137e4b9879f004e 0xa863d682a11969 0xc6a3c6c45b1049))) (q (q (w 0x614134820109be 0x179226fc0270266 0x249c18d8cef19d2 0x804013826909be) (w 0x1bc2134c133030a 0x22cc45888ad08b6 0x137e4578815116e 0x167c2f2c2c5105d)) (q (w 0xbc459646f18cf6 0x2a5449e4793926a 0x1e4c33d89850de2 0x167c0a846f18446) (w 0x1bc42d3878d0cf6 0x20a45cf8afc82a3 0x1f3c35b81510de3 0x25cc4cf879f0f7e)))) (q (q (q (w 0x137e3e8815189be 0x213c3c9c0f50bd1 0x1eb641688b50f3b 0x6140bf826909be) (w 0x331422241338266 0x18944b687bf13d2 0x22c445684e308b6 0x22d440a88b71166)) (q (w 0x1efc5c689ba84d3 0x26144b98c2b0f3e 0x2b9447344df8a7e 0x137e26f8a591002) (w 0x2e7c07a8a0111d5 0x137c49788051052 0x20ac658882e89bf 0x13f424a845b101a))) (q (q (w 0x1e7c3e785eb078e 0x1e54224853f12e6 0x137e13484df0f1a 0x9c3cacc71003d) (w 0x1e763ce882c8f73 0x7a099c7b90265 0x4cc5c9850d06ce 0x229a099c201004e)) (q (w 0x243440f88410eba 0x23044328913121e 0x12b422984e08f73 0x6ec67388810d9e) (w 0xbec17b82f90292 0x11e023890e89c3 0x1f0641782c5116d 0x88c4c280470c4a))))) (q (q (q (q (w 0x11c11c890c808f 0x267c35b87bf18c2 0x11e4b987cf165a 0x12bc4c282ad0cb9) (w 0x256c5c486250b3e 0x243c48688411216 0x241446088651226 0x2cb4023818103d6)) (q (w 0x25cc3cf87bf0f9e 0x7ae7208148808f 0x5dc184830d18c2 0x11e17484e1008e) (w 0x25244888ac91721 0x250449d859f0792 0x11e17480471292 0x174c17c820716d5))) (q (q (w 0x318438487b88473 0x243c3ae881e855b 0x17945bb88c110ca 0x267c3df86b70446) (w 0x13c27244e192e6 0x250c414884b095a 0x13844868873119e 0x318415680ab04d2)) (q (w 0x1ff404888e0809f 0x13c0c0870904fe 0x9fe3848148809f 0x13c0bd8309061a) (w 0x2b245dc88ee809f 0xf244b9876b1282 0x11c11c804f1222 0x9c00f8c190a16)))) (q (q (q (w 0x2a6a023c1330402 0x19e43ea896112da 0x1b3c408859f08b6 0xbe448d8ce71102) (w 0x184a027c2e905ee 0x22b42cf8c5b0c4a 0x22bc45b88b31162 0x1c2c16282ca855b)) (q (w 0x30ac15782630d7e 0x261428a822303aa 0x1adc4b987bf0542 0x2b1c29f8951133e) (w 0x10fc591426393a6 0x20344158b410a02 0x98c150c5a708b6 0x267c35b89d3158e))) (q (q (w 0x20a4162884a855f 0x1f3c35b8b2d055e 0x5441568973133e 0x22d2027c2e9009e) (w 0x20b407a83ef0bd2 0x2b02027c04f109e 0x54617b82f90472 0x24d4498875d1049)) (q (w 0x88c131886b118e 0x2cca111c9730f7e 0x1fb4406812515ca 0x1adc111823988b6) (w 0xa42111c269133e 0x88c131c829173e 0x544134879d09be 0x15aa027c50b009e)))))) (q (q (q (q (q (w 0x13c00f8151838e 0x11c0bf8185030e 0x9c10081330632 0x13e2b4873e808f) (w 0x9c099cc5d003d 0x2032023c0470403 0x88e62d845b05e2 0x23c464c809110d1)) (q (w 0x116c134c80b105e 0x193c67e8c12855b 0x1a5c14e801f0eea 0x27fc08a8148855f) (w 0x7c133826f04d6 0x99c135827e822b 0x11c00f8c6504de 0x1594404427f804e))) (q (q (w 0x318413f89111282 0x9fe013801f04de 0x22ac40887930375 0x9ac13f817f18ca) (w 0x11c157801f04ce 0x114c08a427f804e 0x7c133826b0292 0x9c023801f18ca)) (q (w 0x45613f818502ee 0x2b24427829701c5 0x24444a488b51976 0x9fc0bb8185022a) (w 0xabc00f826704d6 0x38e18c8027008e 0x2ddc4bf817b108d 0x5ec404411592fa)))) (q (q (q (w 0x9fe58489751592 0x88c5a98195157d 0xb1442341958892 0x213a111c8ad104a) (w 0xf2641688b5058a 0x20da071c0e30635 0x137e45b88a716ee 0x1adc5bb82c5103d)) (q (w 0x8ec42044e1933e 0x83c489423b89c2 0xf7e1ef8724841f 0x1fd211dc23b09bd) (w 0x1fb226fc8a712ea 0x2c244ba8dc90cfa 0x2d4a270c9730ed6 0x16ac1448565815a))) (q (q (w 0x13843fe881f1216 0x8ec0bd816509be 0x14fc4a78951041e 0x274c563879f0ed6) (w 0x31844b987bf0a2a 0x1e9c37a88fc82cb 0x83e4a18829121a 0x45649a81151211)) (q (w 0x4540b2827f1221 0x1dac3038c61041e 0x2b40b8416592e6 0x1fd42718b530b56) (w 0x16aa107c815115e 0x297c3f788490aca 0x1efc3cf80f5058a 0x8ee4cf86b712e6))))) (q (q (q (q (w 0x5bc056c0ad0cf5 0x209c092859f16a6 0x83c11d87ed101a 0x1adc4b987bf0f3e) (w 0x14fc4a8894f133e 0x2142107c9d3158e 0x6542d3423b8f82 0x8ec1e4853f041e)) (q (w 0x5fc0c382230de2 0x267c3e786b702ca 0xabc00f8c7112e6 0x5960718047004e) (w 0x2d4c1a7859f0159 0x244c3fe88411216 0x1e7c08a83590a7e 0x2b45a9411592e6))) (q (q (w 0x1ff448582890b3e 0x1e7c0c2818108a6 0x244a056c53f12e6 0x114c484419588a6) (w 0x45435d8195015a 0x2b60c281770302 0x2b4486845306b1 0x2b60c281770302)) (q (w 0x250449d8ac9157d 0x1f3c05689111292 0x5940bb818512e6 0x7c63880e305d2) (w 0x30640238027055e 0x11e1008027003e 0x2b649782611001 0x38e312850118cd)))) (q (q (q (w 0x202a08ac1271829 0xf846e44165830e 0x66c1ed83de832b 0x2e7c3ac8804841f) (w 0x68c6d2423b830e 0xc34133831a84ff 0xd3e130858a855f 0xd66178812505a5)) (q (w 0xf6e4538e291215 0x242a1efc11f15cd 0x388449c44e1976a 0x6da2b2c84d1166) (w 0x1afc38386ef0006 0x144c6294003831e 0xaa40e680030a1e 0x2f2c16a8241043a))) (q (q (w 0x7a001c1f11362 0x91c5314027804e 0x197a0c7c2fd1a6a 0xbf4304866104d6) (w 0x1a5c0c78c42836f 0x11c013850b036e 0x266c12782be831f 0x285c0c78697053a)) (q (w 0x63e02382fd004e 0x2424485895b1901 0x2efa0dbc90d121e 0x19dc12941cd8a82) (w 0x92c6318c328a1f 0x22ac185831b0d2e 0x83a289cc6d04fe 0x17ac313820f8b46))))))) (q (q (q (q (q (q (w 0x256c4c2867b0592 0x242c40f85a50ffa 0x244448288c110ca 0x1ad4454890f1212) (w 0x24322a0cc61165e 0xc6c12d85411152 0x7ac15281890622 0x11c636827f18c2)) (q (w 0xc6a2a0c18f004e 0x7ac2a0830b04de 0x11c636827f18c2 0x129a0f5c18f004e) (w 0x73c16583dd0e1a 0x1394314894f0a4a 0x25b429f8e3d12fa 0x2a6c0a485010a2a))) (q (q (w 0x2aa448d86cf1976 0x25844cf89bd0376 0x83a165c9d3158e 0x19ec2f58627039e) (w 0x1ad44ad89851c7a 0x24144888909165e 0x1ff448688651182 0x22a4487890b036e)) (q (w 0xa94185831b04b6 0x9fc4e98ac70596 0x63c013804718da 0x32ec2298148836f) (w 0x129c04586b0839f 0x36e40b780fb01f2 0x202422881251682 0x235c49288b5109e)))) (q (q (q (w 0x148a045c45310f6 0x256c2808b41087e 0x243c484890b1082 0x6dc04588a7121a) (w 0x7ac081818102ee 0x2b1c4cf89bd0d6e 0x37a045c18f13a6 0x3e628980f50d6e)) (q (w 0x2054415852b1039 0x1a4424a80f9101a 0xc6433d8af50b3a 0x1bc4111875104b6) (w 0x188c0c286b702fe 0x22ac162881081f3 0x25b2081c30b0376 0xc6c4e9896101f2))) (q (q (w 0x1bc4636827f0206 0x5fc1118b2f0d6a 0x3e64cf86b7030a 0x88c07c82a118b5) (w 0x5fc0c286f10792 0x1adc01380470116 0x63c4e98ac7133e 0x24444ba88088117)) (q (w 0x9c638808a81f3 0x2504229890c8117 0x6de3178d228207 0x26141a4862315a1) (w 0x7ae3d682231666 0xc6c6198d9d0aa9 0x5ec18880f918da 0x2e8435b876903d6))))) (q (q (q (q (w 0xa2207cc99f137a 0x22a43fe88e10122 0x26f407c818109be 0x3e63b481d9133e) (w 0x1adc0bd81810de1 0x24344be899f156e 0x1aec45a40f981f2 0x9440448a5e841f)) (q (w 0x1a4c35c82d103ca 0xa1417480ef041e 0x6e415f831b0586 0x3e463681cf04d6) (w 0x7aa07cc76903b2 0x98c4cf86b71742 0x3e40c2817f0ed2 0x63c013808b18e2))) (q (q (w 0x1adc11c41eb808e 0x7ac62d899f0f5a 0x3e40bf8185030e 0x63c023808b18e2) (w 0x5fc11d4047804e 0x3e65a088468117 0x9a023c201008d 0x3412013c0471832)) (q (w 0x1adc6bb418f81e6 0x6406a8c7883d7 0x33a431842018202 0xbfa11cc26b041f) (w 0xafc324823b8536 0x2a5c5074263838e 0xb7c49642898a7e 0x3742144c289126a)))) (q (q (q (w 0x3742150c2e5060a 0x237a150c2a103fe 0xb7e45182cb94b6 0xb9a104c2090951) (w 0x59a103c2070536 0xd2447642ff8872 0x9ce04f82728793 0x1f2c22283c91261)) (q (w 0xf760dc82528793 0x223a136c5cf04da 0x37431044398e72 0x102453c40dd81b6) (w 0xcd42db863e8813 0x32dc4f98012887f 0x129e2248ba288a3 0x118a1c6c38d0911))) (q (q (w 0x17f2254c33b075a 0x2c5a26fc5190a36 0xd64451438d871a 0x9844ed4513907a) (w 0x79469086788a2b 0x150613b8b468a57 0x2c5a1a7c093069d 0x31522aac33b081e)) (q (w 0x15a6086810f01ce 0x15ae48f88d10681 0x250a2c5c5b1014d 0x18022d1c69f0d32) (w 0x1a6401345a59912 0x1a6434d89408b57 0x17a609884768bcb 0x17a2309c0911015)))))) (q (q (q (q (q (w 0x9a312cb271606 0x215c6a44627945a 0x18be31c8bc88c53 0x1d6231fcb03189d) (w 0x1fc2327c3d7138e 0xed45ab465d875e 0x4ac31443af875e 0x2f4c129462985e2)) (q (w 0x198601188e08cbf 0x23ba2d1c5a31291 0x2b8448645ab8b56 0x19f601187948cef) (w 0x11a235dcd9f11e5 0x1a7c4754469866a 0x1a7c49b46ef91de 0x1a7c47e46f19276))) (q (q (w 0x1a8447746f59202 0x21c423b470991c2 0x242a386cb810262 0x7c0f88a890d42) (w 0x9dc302475d859e 0x24cc34f892e8f27 0x196432b8ad68f2b 0x1a7c1ec88088cb3)) (q (w 0x1e9e7058b5e8f3b 0x37d22d1c5e50b45 0x20f23d6c66b0abe 0x372c44247b996be) (w 0x1f0604887bf926e 0x5ba3e3c3d715c5 0x1a74478463f8c7e 0x37a42bb47cf91c2)))) (q (q (q (w 0x4d22bbc8f111d2 0x244a09ac5d5037a 0x15020dece230a72 0x30f45ab453984fa) (w 0x1f9a2a0ca050b62 0x1b44cd47d584d6 0x354468c47dd8f4a 0x204e0178a808fe3)) (q (w 0x1bb634a8d330dd9 0x1a7449f8041128d 0x3d44f348178d46 0x14cc6c5850c90af) (w 0x28041a189310aa6 0x24446a892310d2 0x3d44768187100e 0x24c2438c1851056))) (q (q (w 0x22162248349185a 0x154c38f83511839 0x15440148931035e 0x24e40c8801d0076) (w 0x19442ec8a8306f6 0x2444a388771242 0x3d42238ac711da 0x15b44d5435193c6)) (q (w 0x2b2c25d83890aba 0x103426c8489000a 0x1ba4397835111fe 0xcb450187890e9a) (w 0xde41fd83cd0dc6 0x22141e284470786 0x248c2248459089e 0x244469892111aa))))) (q (q (q (q (w 0x3d44768187100e 0x278c02081851056 0x49c3be88fe86a3 0x28844df835110e2) (w 0x5c436c86db0dba 0x2440c2882b01ea 0xd464768187100e 0xd461a8817f1099)) (q (w 0x18fc28585931271 0x8c411384a3024e 0x136455488ff188a 0x23b434b86f30a86) (w 0x23544918add08c2 0x251c1a8817f109a 0xd4c554440d8082 0x2b7423086f30a86))) (q (q (w 0xd4420688d51246 0xd441f888070122 0x1adc3ac435191da 0x22cc2b281250e2e) (w 0x1cdc6fa4353909a 0xd442e785cd07e3 0x5fc1a98806881b 0x172c476840d030e)) (q (w 0x251c1a885cf1132 0xcac04c43518082 0x18d42de83410133 0x1da21a9c9e10b76) (w 0x1112206c5b31956 0xa5c3f344599742 0x18042fe855f04ee 0x2b745678c2f081a)))) (q (q (q (w 0x264525861f0c36 0x150e3de8440881b 0x1acc2d9807b0c01 0x2b3c56e8c2f0ed2) (w 0x26430c8cab0a2e 0x1df402a455d881a 0xf1428945658aba 0x1d6c3ab86b9137e)) (q (w 0xd24289472f8882 0x88e4c786b90446 0x1c44496834911d1 0x3bc27182c3035e) (w 0x1cbc111875b0886 0xba411783b906f2 0x1f9c18d8b8104d2 0x17b42f9818702fe))) (q (q (w 0x199c56e8acf0abe 0x31c5a6829714ca 0x2e3c2b285cb0b9e 0xfec2ae861d050a) (w 0x119c2248099081a 0x5d2111c46506a6 0x9f40cc422f852e 0xd4c1d8863906ca)) (q (w 0x1734111866308ca 0xc9456e8acf14a2 0x88c331851d0b9a 0x170413e8d5e84d3) (w 0x2b745678bff0bfa 0x26ac278869686cb 0x196a1b2c3650662 0x1c6c45d8349030e)))))))) (q (q (q (q (q (q (w 0xec6224800f1032 0x345c4ca83d10201 0x10362e087928773 0x14743f383b9150d) (w 0x110a1dcc40d0ed2 0x5bc36d89e30b52 0x215420b848f023e 0x181418d83ad062e)) (q (w 0xfec20685cf0d2a 0x2a6c1a4865a8abb 0x157413e88111aae 0x1da431c83b90c42) (w 0x61c0bf840d1702 0x21a21dcc5cf018e 0xee4567440d813a 0x173c06383b115ba))) (q (q (w 0x119c224826906ca 0x18e428e846506a6 0x180a063c2230cc6 0xc9c2cd853909f6) (w 0x31c2e586b30656 0x88c28e86390cc6 0x18e42da87e6818f 0xcc404c80a70c42)) (q (w 0x88e2e5832b0652 0x180413b8b1b1b85 0x88c38f83410b66 0x172c66984fd09b2) (w 0x208a111c6f30cca 0x18e4707426984ee 0x18bc0cc435380aa 0x136413483530ed2)))) (q (q (q (w 0xc6a134cadd1892 0x9dc1b2c6010462 0x26431c81ad193a 0x1bcc33282690de6) (w 0x4520d6c0c70446 0x2064398826981ea 0x6140bf83c718ea 0x6446688bb117e)) (q (w 0x13f400f800f002a 0x1a542e78c4913ba 0x31c3328223035a 0x6b65148cd6818f) (w 0x31e06384611751 0x31d40d78257003d 0x26045c285270112 0x88e1a483c7137e))) (q (q (w 0x1fda063c0c706a1 0x279422343b18256 0x2754567871e8773 0x132c25e80550a2e) (w 0x15631a8099098e 0x2c6c37986651ac5 0x197460044fb86a2 0x19a431b84fb04ee)) (q (w 0x1df41a880c700aa 0x2ae46fa814a80ab 0x1bcc33284bf1596 0x22bc57b88368297) (w 0x23ea27dc8a51146 0xfec16a870d03e2 0xa1436c86211396 0x13ec6b483b31ab6))))) (q (q (q (q (w 0xc6c1748b291702 0xd4c13b817f030e 0x173c33f801f0296 0x1a542e58c2f0b9a) (w 0x1994379871f00aa 0x13dc1a880c7092a 0x14646a64055818e 0x148c4af8a90818f)) (q (w 0x206438d83490a02 0x14f400788bb119a 0x1994335871f1596 0x6142e685cb09ee) (w 0x52e2e7801f00aa 0xcec2f880d3162d 0x172c3328c4909fa 0x38fa069c4d913ba))) (q (q (w 0xc6433380c1056a 0x27121a8c0410c0a 0xd4e6fa8bbf0562 0xf9c1a885f30636) (w 0x11842318c0f075a 0x173c39b814b01a6 0x15430385cb0b9a 0x5c2069c77d09b2)) (q (w 0x2b2c27e414b9452 0xb443388c5286a3 0x26c437d89cb0f1e 0x271228cc50103e2) (w 0x19a42aecbbf056a 0x10143dc455f985a 0x13f22b2c8f111be 0xee40b84437886e)))) (q (q (q (w 0x271430383f08b67 0xfc63038737046e 0x28c00882a31915 0x285c6778aa50062) (w 0xfc400f827117c2 0x1cdc5328187030a 0x2f6462e43f18c0e 0x173c1f88a17056e)) (q (w 0x1543038c2d0abe 0xfc60bf8041150e 0x13cc436847d11bd 0x1b6c4f183f10892) (w 0x20fc40e82c501ea 0x34c0bf818500aa 0xfc654e83f08b83 0x10560b68b270829))) (q (q (w 0x32641a48b5f108d 0x278c22384050aca 0x105436c86db1442 0x34c020840507e2) (w 0x22921f8c17f00aa 0x1f32069c0d30b82 0x2d7c14287650d72 0x3d4406882f0582)) (q (w 0x10141f880ef09c6 0x1540c2817f01a6 0xbdc31640d38082 0xafc68d8101002e) (w 0x1cdc5328ce90582 0x181c06983f19652 0x1e9a069c18500aa 0x1a6c47e884b080a)))))) (q (q (q (q (w 0x2440a58b848b83 0x24fc476893119e6 0x1f0447e45ed900e 0x1a6c425880511d6) (w 0x13cc58d8d548be3 0xb822f9c17f09b2 0x1dd4123829902ea 0x194453285f30d2e)) (q (w 0xa6613582670632 0x5c052869b139d 0x5d45a386cf0026 0x17ce1358267179e) (w 0x96c1308649003d 0x196e0778b248c5f 0x2ad232ecc630cd1 0x2ec409a84651936))) (q (q (w 0x8ae17e822a8ce3 0x6bc4c7865b0585 0x2745c687030f56 0x19fe286853a8cb7) (w 0xf04252805b0d61 0x4fc687405b89ce 0x12966cb8170827f 0x318c65546b3811e)) (q (w 0x1c360048d468de7 0x21d238fc5bf110d 0x464075472f8022 0x18c0b384350566) (w 0x4ec00882e505c6 0x1261b980488e9b 0x20aa1b9c26112a9 0x11fe487801b08fe)))) (q (q (w 0x1dd635088171289 0x152a3c9c8330779 0x263c0b547a79452 0x1ee614d8d128f57) (w 0x10b23dec8130201 0x1d92216c29b05ba 0x2440938a830f56 0x1dc435a84cc8f57)) (q (w 0x199c224853d09ca 0x10142d644e58cd2 0x5ae1dc816a8b5b 0xefa1dccda30ee5) (w 0xf645d643bf878e 0xee7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,492781045625923436017268661065435272396814),(3,1825580289944514897476308764278790),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,123160269013145),(15,1425454),(17,8590729263),(18,282282369181081190045405478946),(19,16644817024),(20,127242025229758921382625287),(22,264943046905883796468719206417),(24,1171591),(27,9335174031211019157681),(32,16980582641),(33,7822338328240803946633),(34,7969898756286629200020),(35,136354878701696),(36,977373488317800582),(38,4612122917624391098390),(39,5111781311226268831380319266767016),(41,1139544862318100653),(42,136905372737650),(43,12550799533),(44,1094501165839007912),(45,2158003661704575226965985580151995192533516736402504663046),(47,126033247002113479417102347),(50,9187564047072457228457),(52,1071953480082833547),(56,15906463915),(57,32644945066126123295170586),(61,1121528814004224177),(65,122604137226287),(69,10552618597779973734479),(70,12322888955985366491143),(75,13208386729564038815814),(76,16376553667),(77,9187564044322335940742),(82,139100771729578),(83,8781713157805590659276),(86,8855473062466562695215),(95,132503299317935),(96,1135041812513890484),(98,16443154608),(99,1135044011537244340),(100,1135044011537260713),(102,126033542186047456325828627),(104,1080947480969617497),(105,16712081633),(110,133605830647955),(111,1288149350664855574),(112,139104597409979),(113,2596457950851484440261049218203698),(123,2809984),(124,10552573523844911292438),(126,12147957907),(129,1117024664016519257),(138,32342123342444148407058446),(141,1008926170479853643),(142,9298208454129453703324),(153,16175054894),(154,1121523314097250473),(155,707150362641645626),(156,2332724719933924086383570313297926),(158,3383643),(159,8412701688745696755869),(164,1008905284121591904),(165,22481649678),(166,1292566082363998234),(168,15503589551),(178,138553565610000),(180,139104597401773),(181,369333654096363534),(185,173174826385422),(186,810746350761476216),(190,5132066196407620016681475903127746),(197,1103513862249234576),(199,123615100178951894835863575),(200,194621209395299),(201,873790146729820294),(202,76170370064718250629636177),(203,873796743799586950),(204,124806650757288),(205,14905419600110310195234),(206,873791246241448070),(207,873797843311214726),(214,1292589723206369327),(218,216198623455821838),(219,36574249204322996418953230),(221,810742502202245148),(222,138554573062273),(225,136905573966035),(229,1035923583082487942),(230,126455784022190),(231,9150593965844059193433),(232,1914141447432036366),(233,1139539913106481325),(235,42041886283447707976425676387663806658),(236,139104530219189),(244,170158963913317241869693041469126936248326),(245,1932094271880814609),(251,136903694819497),(252,10994736874783114616842),(256,6936818041062578905222),(257,76171514204273412018749620),(259,1058448728514576531),(260,8781708649257690849419),(262,837765199746654346),(263,68915708536076026592460968),(264,1053937981860438154),(265,1053944578930204810),(267,4169450602750334599185),(271,1359923),(273,8620620840590283726722774491521103),(277,136901882765489),(279,1094473127285817464),(284,8412562077157718089900),(285,8412589098755616546991),(298,211692274780913678),(300,39549157744366023161490262293113553030),(305,1040456871268802735),(308,32342123342444148407083022),(310,132502896591017),(313,1085463728873414795),(316,75264524660127115457077442),(319,133053390643369),(324,500937519657846373401418218439640974368816),(327,123155839189008),(328,8590147609),(332,9187573047124416667823),(336,9335079424827686338699),(337,1089973376486105234),(341,626471110534659224960098320523),(342,76170812822621860920238105),(343,11745468573),(354,157234122432537),(357,981855092745920534),(367,981886981938724886),(374,623997044361407791259610415304),(383,74054823978158554413744268),(384,1139513522210095258),(385,102815948316811),(393,4908922549543368046539117016072206),(394,76473450493232199058694301),(398,43435205804046),(400,86447125308448151752818735),(401,194621209362531),(402,130857454854339),(406,14794739153262386675778),(415,19109478061790490260702599091396362246),(419,136904768463029),(422,4169446095851568209937),(423,37783101309046414865981457),(424,564568668182827504051729006786),(425,75264561580636308266926248),(428,1414199006430904349),(432,13023977838920902246448),(434,1085498366040080557),(435,9150666051479267565736),(438,16711819465),(441,1360149213027319825),(442,86447494243329625943932975),(445,247615513981987629636415406086),(450,12175256455500821782538),(451,12175328513094859710474),(452,12175328519691929477130),(454,8634076146574324023435),(455,16710967385),(457,119860459298954),(458,76171514204268464015048871),(463,4243161012900953530385),(464,13429788193594314203180),(465,3947959048583153655822),(466,157235464577041),(467,4807475826508591366795195292188810),(471,614091105937186065674684440776),(472,27808651491857247890653213),(473,119857236893723),(475,130302598029450),(476,5132046387855612801634709605466281),(478,1090000867967975594),(479,1504317179809054790),(484,12618662943977101787158),(485,14020088512500852293692),(487,70375254384713),(488,16309305491),(493,4746638500612454566952378854408239),(494,1071953480082866345),(495,102815948423195),(498,2271877492634163252125911457742864),(500,896339318646545811890508259356),(501,8892357580805304238225),(503,1116996623987441784),(504,1121529364296982680),(506,131955691233424),(507,9335174031759700885656),(508,1135041811104358579),(511,1135044011536818345),(516,2332724717515814161207132285911046),(517,128103306305670),(518,396360202615906329),(521,133605831172243),(522,1288131758479073302),(523,1094498968896159890),(524,133055135768722),(525,132506655146153),(529,108211921663782136115421254),(530,9335174020762168631448),(531,623987671570221458649149464601),(532,36574286196933771584536624),(534,599233709365912268719682576522),(536,1121530462668038296),(539,75264561508574317994705085),(540,73148498539320759098196102),(542,1035947767103086663),(543,76473561160204537420161218),(549,4722929496602325114972),(550,123151745146895),(552,71939498793112198920126603),(555,1008876691718004758),(556,235851150311446),(559,133053592060070),(561,8929224051753676865738),(564,1008927827197239452),(566,8670987650769452613770),(568,9335151511563211866289),(570,111230362982076263191945324),(574,103371644061172647422713878),(575,73148277232428469954953307),(576,139100771680406),(579,8966144560396730990760),(587,139104932790453),(588,75264598438093461590319316),(590,981883686357368922),(594,216198623455789070),(595,1013431976713723985),(596,8929291606847666217165),(597,940910601039015798629649203260),(600,1008889888005423151),(602,981870489264152590),(612,15385688009759605489756),(614,111225787599529900205940815),(615,1094503917571096749),(616,9335079443521531822237),(618,344406467860582930799628387323256675631260),(619,1135028616763613340),(623,132507124932816),(624,1085490670397636704),(625,102264782405655),(626,5050924144738675623789165596606543),(637,70730204065627242857185294),(641,125903880405126),(642,1139540460714565787),(644,132506990731433),(645,16242229475),(646,16242262243),(647,71939720181063231424790694),(649,11585393033590585540658),(650,15680241395252085268494),(652,21436337017990776510984055863848067086),(661,940890953706573412557417971755),(664,98967925956720),(666,873789597309591690),(667,9298244509318174744777),(668,1085492866602901675),(672,626472622171607642005485142204),(673,3837386691975181910086),(674,576522881220673615),(675,16980074545),(676,42041866003515192960183720697058984080),(677,12322934004626023915534),(678,13208990271837423026246),(679,139104932921525),(680,7302553858654636807934968194465862),(682,8966171584196203208917),(686,9039994593683824820392),(687,75264561580628611484205224),(690,12766281925970344435790),(691,1080992019110232232),(692,25577393810344079191474197003519500690074068238353),(693,1080980472493310064),(695,139104463233197),(696,4464630030378501095449),(699,109417084915129649931599914),(707,1139547610426065065),(709,76473450493254742402875596),(711,157233317093393),(720,576524531696156754),(721,138555110064257),(722,596759038655833440422230089894),(723,1053925883809448025),(724,16308985879),(725,136354341036110),(726,576523980396781594),(727,13429788193594314162220),(729,45084674539534),(733,1139547611231781084),(736,72543592659926356606214158),(738,1080994218401956012),(739,1135037413930541228),(740,1135039063399170220),(749,1414180314800414770),(753,1067480120246526125),(754,136355549028477),(756,1558296054712647739),(758,8929305122039493705750),(760,72544183234974736890994813),(761,594280134528593594633361039480),(762,15680781871742624333872),(763,122607359090823),(764,74055672631994578025996458),(765,70428415436174596618125454),(772,1139547061408850093),(777,1134986279256711183),(786,414381199000559638),(787,138555109933278),(788,73446966471072129072193565),(789,1134990677303369817),(790,103366643605651),(791,1040438174134181905),(792,846779546229678255),(793,76171292834334579537576138),(799,3948017612972643008526),(802,136905372426419),(804,127006613569711),(805,1117027414004367540),(806,1135041812513849524),(807,4722803382616336842769),(812,25577717216070220029365154163137664180975942377482),(813,316946806048744562384068534289),(814,136903694655654),(815,4827778044966555579721402195165330),(816,123153892884527),(818,16711983320),(822,116009685147786),(824,1121523315909189801),(826,9335124487215729164461),(827,8855491120847081283680),(829,13577348635934797389872),(830,129207515480161),(831,8929296117045101379750),(841,3539072),(850,15053124196676699816032),(851,14351864145614343323654),(852,8781713157803979694219),(853,1004409381344108710),(854,128451098641342737766514699),(855,14942159955973048975366),(856,15089733908562725388294),(857,216198623455789073),(858,3481969),(859,3514655),(860,3547451),(861,86446461225628508497600559),(862,4464634540575601393744),(863,14499591230488700059682),(864,14647165183078376472610),(865,9924645567924050935814),(866,3481873),(867,3514641),(868,14794739135668052885538),(870,3449113),(871,1080962878159519856),(872,3416349),(873,5132046388157844247535015263961264),(874,4722803380417380663310),(875,3383583),(879,4243192539750364233750),(880,128655411290286),(881,14499591248083033849922),(882,14757976291497346990176),(883,14905550244087023403104),(884,3187043),(885,3219787),(886,8228090126223656927371),(887,136355549028430),(888,1117024664687747178),(889,1121528813870031014),(890,1117024663614005338),(891,2711851),(892,3383599),(895,2482304),(897,316946806048744545341571121166),(899,34458075442046894512341010),(900,136354475286606),(902,10201784459),(903,1013430877135978650),(904,32340979549720044529565710),(905,1418697662014439474),(908,1666466560019677234),(909,126456924520550),(910,14647165200672710262850),(911,9335137999663073304749),(912,3318091),(913,3318097),(914,14942313105852063088706),(915,1089951383434608754),(916,15052993570294320398402),(917,9335151511563212128460),(918,1080944184179867760),(919,8781523974182225010827),(920,702641815480746012),(922,1116972981198831736),(923,136905439977641),(924,1728659),(926,133605831123122),(927,74962293218737005958398120),(932,1053922586415644778),(933,1139543212648366288),(934,8117544776917985763467),(935,9335169527061703000269),(936,3514715),(937,1544798451580813394),(938,1878034033922162714),(940,157235464585233),(942,74962034901235487602073643),(943,139104060407995),(945,9187577552375861838018),(948,15705358563),(951,614061785242683180695452770346),(953,508950193299996689),(954,133049564938337),(956,136355885244595),(958,15973753051),(959,35063091988392191936053318),(960,134706416476306),(961,1458311),(962,9335169527061702738093),(965,1080994218402029740),(966,1035911485299933273),(967,3416427),(968,287236849716500806075570077743),(969,599234314308446429700265689244),(970,1117024664419311718),(971,1117027414004408500),(972,1139531114798727325),(974,9150233649832362909775),(976,4169432588352093806640),(977,133605831155925),(978,133603280773274),(979,10588940061697326063630),(980,103366643761299),(981,37782879876059934299963409),(982,9187564042675887235246),(983,71939720181062681064751242),(984,35063092006408789468790858),(988,102815746941075),(989,4169432588351825117201),(990,8781438402489226551442),(991,39881586497183740525574657477777268750),(993,1035923583082389651),(994,139104529899674),(995,4722803382616337235985),(996,16712106073),(997,1540294300586934294),(998,11585118278274758623261),(999,138553498542158),(1000,1540145),(1001,8855450587356829737104),(1002,8412526043962652614828),(1004,138555110088899),(1005,14564253847),(1006,133603280773259),(1007,517963990832455694),(1008,1085498367919333552),(1009,28723617905),(1010,119861331779730),(1011,1026919683100868776),(1012,157236270161945),(1013,4722875446807444709393),(1016,1026923531123130518),(1032,810742502202212376),(1035,1121529356780191841),(1050,999920078253801619),(1053,355825057190330382),(1065,1139544861915709645),(1067,48383209455641),(1068,837749804301860922),(1069,576522881958805552),(1071,986391133134307406),(1073,1139513522142937256),(1075,1008886590141939808),(1076,48383209447438),(1078,16175128798),(1084,119861331779735),(1086,4169401058206027431950),(1088,1135006073687965820),(1089,133056410632361),(1095,73148498426724169733521542),(1103,9334989346784066486350),(1124,417815),(1125,8855504605810728960144),(1165,1053941280395296874),(1189,8264925050529462878257),(1190,157236269916174),(1193,76171514204273412018700455),(1195,76171514204273412018692263),(1196,31133455732192963578871822),(1198,9297996781648163995793),(1200,3449209),(1201,70374650429462),(1203,1094503917638443206),(1204,38689869415704834284912662),(1205,76473745663672971955609752),(1206,13872496542763753201752),(1207,2892063),(1208,10589552563342484930620),(1209,3383424),(1211,2028466290842674116885172300431366),(1213,16980517037),(1214,70375254458448),(1216,3481959),(1217,1049461873043996824),(1219,247615513981974117185715519494),(1220,1139547609419432105),(1221,1135037413930401964),(1222,3022976),(1223,3547423),(1224,360331405865205774),(1225,1058448728514674830),(1226,16308986006),(1227,11745304711),(1229,133603280773290),(1230,10552226713686711427089),(1231,3506304),(1232,2351232),(1233,463919145432588302),(1234,132507057856700),(1235,1458199),(1236,130857723322563),(1238,10552672637127211581454),(1239,1080956830509564006),(1240,11142315338119512449038),(1241,9298244509318174679241),(1243,20334198798),(1244,134156727763131),(1246,3514721),(1247,3481935),(1248,576517382521610254),(1249,3514703),(1250,8929260061856380600488),(1251,1292603468309823568),(1252,463914747386085393),(1253,3416379),(1254,2580767),(1255,1134987379708313724),(1256,594245071879327059109264850984),(1257,3440768),(1258,9335079445721964413122),(1259,1071983716719779883),(1260,3481903),(1262,122060556427459),(1263,199018786103370),(1264,16980418780),(1265,3449175),(1267,48383209455638),(1269,360331405865205777),(1270,1269907),(1271,3547439),(1272,238050374557710),(1274,9335079443522806939842),(1275,2892119),(1276,3416445),(1277,1121529912374952103),(1278,1040456870933176495),(1280,3800425639383830544401),(1281,14315123807345938333762),(1282,16980418748),(1283,139104933011672),(1284,12550815917),(1285,133606032556210),(1286,103366643826827),(1288,7505115550093248009750285254524978),(1289,157235464757270),(1291,16174776495),(1292,1094504467595583658),(1293,3383631),(1294,1008921229120831632),(1295,576493741612089370),(1296,3416411),(1297,139104597016685),(1298,9298280537558256320614),(1299,1135004421198839854),(1301,1292577078822617102),(1302,138555109933185),(1303,136354475286641),(1304,68916963058810219499421850),(1305,66525956612110),(1306,127558852591791),(1307,873796744135131270),(1308,12685058214),(1309,48383209422862),(1310,127005338452110),(1311,130857387450534),(1312,783706608773414958),(1313,8634085096041432768608),(1314,12987084357369814777885),(1315,1008926173768187931),(1316,752184154120380430),(1318,810742502202146832),(1319,216198623187353614),(1321,8892402614600339890343),(1323,130853629141134),(1324,1035930179346415643),(1326,1067478468093370536),(1327,8590114830),(1328,136355549806721),(1329,12550840490),(1330,2040037),(1331,76473265989759366744883368),(1332,1085498366644265136),(1333,1117015864567865390),(1334,1135030266030686301),(1335,1071985917487980717),(1336,1080967276810059920),(1337,94905289007684416478355482),(1338,3449203),(1339,8265127736155013578896),(1341,16616688715103144019930474951534026758),(1342,3416435),(1343,8191340772507713200275),(1345,12765709907790410670109),(1346,1139542659268198544),(1347,1135039609732145308),(1348,9150639005139001606187),(1349,133056142196905),(1350,83569393999950),(1351,1071985919098314891),(1352,157235464757273),(1353,8670987630975357599883),(1356,136349643186265),(1359,139102986346675),(1360,1008885487811026959),(1361,1634839654044090394),(1362,1071960626908471438),(1363,109411771653779054783848495),(1364,1089970077414260850),(1365,139104597278907),(1366,270248416054034446),(1367,1116971880478531599),(1368,4722848401019082522671),(1369,139100771664026),(1370,15503581334),(1371,131951059804241),(1373,1139544311153000629),(1374,1053939631262097546),(1376,810743601982406702),(1377,1228851),(1378,13577366650333239574576),(1379,3449191),(1381,8412728729038447247554),(1382,1139544312226742453),(1383,9187505493132019597506),(1385,13577853039093062697008),(1386,1058442130840731787),(1387,3122240455364105195389349438561857214248787978),(1388,8458366497383761163934009743867930),(1389,74958714054926967767834716),(1390,8892357587952331268290),(1391,76473561110659443088392348),(1394,70374045990929),(1395,102815948423322),(1397,8855274904080005603375),(1398,508950193568432145),(1400,157236269916185),(1401,1094503914617913483),(1402,1139544861244612796),(1405,851278746333962378),(1406,19193348121),(1407,133605831098555),(1410,9298212957725321977899),(1411,3948017612972643033105),(1412,70375254491224),(1413,1876088),(1414,4280162589088898326542),(1415,84629271881429188815798289),(1416,1139547611231690975),(1417,1292566082363932698),(1418,270248416054059033),(1419,8634076146574324023500),(1420,576487143736950822),(1421,136905506881717),(1422,1085498367919587497),(1423,9187505488733100589209),(1424,1139540460714762419),(1426,157235464552465),(1428,16174768301),(1429,71939794188743396533059756),(1431,3473536),(1432,11142189231282564939793),(1433,1288131758479573070),(1434,12765628834750780792861),(1435,134706416558269),(1436,134702725243050),(1440,157234122432534),(1441,53331011780633),(1442,623994324130717185555184304282),(1443,1026919682631098536),(1444,102265051635847),(1445,139104933011688),(1446,134156727894203),(1447,417831),(1448,132506923573467),(1449,563012083009781840),(1450,15975150616248928559146),(1452,2271877492634163252127011237855298),(1453,1139531665762648237),(1454,623997044361407791257663946920),(1455,1558314196654506013),(1457,1134992874514653262),(1460,8590147606),(1461,76171182144862937689718954),(1462,1139543212648267957),(1466,3408000),(1467,576529478290440221),(1468,1035925232752582790),(1469,1080992019110232231),(1470,544998782937538574),(1471,123705192759430),(1472,9664061455),(1473,103366643826835),(1474,1504258905759932430),(1478,111225898279992691517685777),(1481,15772475614),(1482,70374046162966),(1483,508960090381549647),(1484,1139543212648267963),(1485,15200693646216236204092),(1486,102265051004955),(1487,1080966175620202523),(1488,3514711),(1490,139104932831445),(1491,12322934001327489499150),(1493,12323506031599903391758),(1494,360331405596770321),(1496,136904701575337),(1497,16174776489),(1498,16175161566),(1499,1292591920887226382),(1502,13356023943),(1503,126455783997608),(1504,9335169527061367455961),(1505,1058449279075721355),(1506,8781695141208057774274),(1507,9187573052621572128936),(1509,11585037213481465954351),(1510,70375254491216),(1511,1026919682966675591),(1512,1058469622188753101),(1513,68915929865480813361356946),(1515,579413066993516285054074077322),(1516,136905574064351),(1517,136905506832565),(1519,999919524135018579),(1520,71939498793112749145948328),(1521,1139547060938694829),(1522,1121529912979349685),(1523,2312442310028077872559061452996626),(1524,9335169527061367193780),(1525,12619077197076688879623),(1527,15906341037),(1528,1071983720075149446),(1529,8966189605742343676070),(1530,73148203431966120884125842),(1531,9335124487216131694765),(1532,1135026963334570077),(1533,8590139406),(1534,70374045982737),(1537,623994324130717185556325417147),(1538,1139539910891774106),(1540,136123913954110099019494177768791812939782),(1543,73148646162831639393763532),(1544,76473487400253688167137481),(1545,16308986022),(1548,15503966383),(1551,10201186327),(1553,4612172460518827057181),(1554,1139544862318362829),(1557,9298248963432396005392),(1558,136905372786904),(1559,16175194339),(1560,1139547611231781052),(1561,9335151511563211866284),(1562,878300895263449260),(1563,1013432525933666450),(1567,1121530463741853863),(1568,134705611301043),(1569,16980074672),(1570,1121528813870096557),(1571,914332989407846546),(1572,596756016009306079611686912194),(1574,1139544862318485692),(1576,11585037196439035723823),(1577,13355929156955920621615),(1579,436899197002948633),(1580,106662426919046),(1581,1116994972370542650),(1582,16175055023),(1584,136354475475033),(1588,122058408583335),(1590,16979976365),(1591,133053390684326),(1592,15772401839),(1593,576514084792131643),(1594,1085491219280551951),(1595,127558382452825),(1598,12322888965331215573009),(1599,1117027411990913211),(1600,13208386729564038815782),(1601,16980025520),(1602,1121527714358689959),(1603,702640713217220636),(1606,1121530463741403303),(1607,1612345848116142118),(1608,28455182449),(1609,130857656164570),(1611,132507124932784),(1612,138553901154375),(1615,119307146248326),(1616,1121530463741403286),(1619,1008885488952279121),(1620,8929296117045168758982),(1621,136905574195431),(1622,12148064403),(1623,136904768397462),(1625,16308936743),(1627,8781677098768713244814),(1629,1116991675178483832),(1631,103372086810108639601950742),(1632,13355924648408021327914),(1633,11946811561),(1636,1013430877135913114),(1637,71939498833651193173369000),(1639,9335137998014946959547),(1642,72846562295393017040019623),(1643,1504258905692782639),(1645,1666395641519816795),(1647,8855450562615200546984),(1648,4612231017210325475353),(1649,1094501165839032494),(1650,1135043461781430389),(1651,76171477310752275358351477),(1652,1026923531391565992),(1653,1026919682631073959),(1654,8412526040113757872262),(1655,12550791341),(1656,1135041812513841332),(1658,9298249016208954138736),(1659,9150566931049000927325),(1660,1135026965348057115),(1661,103365838463143),(1662,102816485335207),(1663,12617900201),(1665,9298240007917838819515),(1666,15089733908563463725062),(1667,85837127731351193309552651),(1668,123314123350369070840561689),(1669,15906332845),(1670,15680295474736128458800),(1672,1026923531391606929),(1674,12550750355),(1675,16308985991),(1676,1026923530921771158),(1677,1026923530921762951),(1679,9335174029561080225960),(1681,12618117945200270843926),(1682,995412080042664082),(1683,626472622208523650349258932396),(1684,139103858811049),(1685,76473302896780304889372851),(1686,594283158688024219005331275946),(1687,9187491977930661314694),(1688,1135041810500378803),(1692,15503605935),(1693,102816351125675),(1694,1040456870798917782),(1697,16308985895),(1698,1080943080641011759),(1701,136904298979445),(1702,1135044011537268916),(1703,9298280542513910939817),(1705,576510785384570897),(1706,68916815340722098231640220),(1707,98967590600782),(1708,134703195054261),(1709,1288149350664855566),(1710,355810761995763734),(1713,125356406571176),(1714,136901278662824),(1715,1103505066156212320),(1719,100953940049925979601756174),(1721,1076485117055426698),(1722,4612194984014454849553),(1724,3948013091778749390865),(1726,19194372122),(1727,12987070839973862924305),(1728,136905574064281),(1729,10134487054),(1730,2213875024314650247182),(1731,576529478290374685),(1735,76473561128674390548431036),(1737,1139543212648169648),(1738,1089998668676251814),(1740,1071985917487882413),(1747,91282828442804668072321038),(1749,42041886293353041827052630464945422555),(1750,9335169514413695025309),(1751,8670987650767372263578),(1752,1292596321081557014),(1753,9298280542513911357620),(1754,73148129640482377456369810),(1755,13651712129607257440306),(1757,9335169524304802873450),(1758,12550774938),(1759,1135044011537268886),(1760,8633923006042299809964),(1761,71335294353921087464898728),(1762,133606166454441),(1763,648588718307139622),(1765,1080983767806246939),(1767,119857237680263),(1771,76473745618631475573719209),(1773,873801694353703058),(1774,7464521001582445145525462170468369),(1776,9298280528218313679027),(1777,1071983720074887207),(1778,9335169527061367193779),(1779,57491443542417847953778846112267059206),(1780,1080992561818869838),(1782,1035913681504362524),(1784,539769061058762446553242501160),(1785,71335294344913888814252206),(1787,9335110971469245931693),(1788,75264229480686291741327529),(1789,136905507012789),(1790,106664574525578),(1791,3948040130970779885582),(1792,1026919682966642856),(1796,157234122432526),(1798,1053910490579599466),(1801,8855468550070507077711),(1802,1139547057851531384),(1803,1139544862251368629),(1804,19194404878),(1805,29058351118),(1807,133605830926517),(1809,138554572284001),(1810,91282533294843413626478606),(1811,8855491099955487432747),(1814,72542412068313880431288347),(1815,166579971268622),(1817,1080963428250927248),(1820,9335174031210079535255),(1821,9335174031211019157671),(1823,126456455119022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1314553 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1404497855b1789 0x143419a837f0f62 0x6842ce85c5126e 0x24fc20288eb11a2) (w 0x1c7c2438c108f83 0x275426584ed0772 0xee626c8695098e 0x17f430081df1975)) (q (w 0x336c4a244878e3e 0x188c053863b09fe 0x136448083b90d12 0x1a542438add07ce) (w 0x24fa1dcc92711b2 0x1f2c1fd84ff0c36 0x1e3c4f1847b0aea 0x1b6436d837f1442))) (q (q (w 0x16dc07a8af1126e 0x11242338acf1052 0x247c26c88fd0cd2 0xf9e2ce88eb11a2) (w 0x16dc2e187c10d9d 0xda41b180ba890f 0x1d642998089100a 0x24bc4c7855902de)) (q (w 0x1ec423d85010eca 0x8cc49b850d06fe 0x7dc36785b9045a 0x1014243856b159e) (w 0x190c3208635127e 0x1a542ce83e70c46 0x234448f84d911fa 0x60c40241f791d6)))) (q (q (q (w 0x60e57887591052 0xdfc27f8591126d 0x29f423d860b06f2 0x1b640c142339442) (w 0x18d449f84050466 0x36c457e41838c46 0xeac1c9423381ea 0xda611f801e86c7)) (q (w 0x4e009800d04b1 0x9660488a2b1649 0xf9e3fe8d791215 0xc92243c40511f9) (w 0x303a192c5530b9a 0x132c3a744c7897a 0x14ce3a9844089db 0x26fc221837b0781))) (q (q (w 0x1b741a5834513c6 0x2440b882590db6 0x170e07a82588ad7 0x16f62de85b1162d) (w 0x1b8c4c087890aa1 0xd7c18f837d0f66 0x1ec430585110cae 0x14041a4877f0a66)) (q (w 0x275427c8c10863f 0xd242e1435f897a 0x75e2d881d68bfb 0x182e246811f16d1) (w 0x37e06f84151149 0x110a20ac1b90d55 0x287a31dc45b01ea 0x61440d46579586))))) (q (q (q (q (w 0x18a625186288e3f 0x188c283896d11cd 0xa423a9c9b915fe 0x1ec646f877f824e) (w 0x1d4c17483070955 0x1bbc47788eb0f4a 0x348c1fd847311da 0x25844fc811f0c76)) (q (w 0x274c5ba8b691742 0xb7c3d8883d133e 0x237c38f845b01ea 0xb7e37788ef09b2) (w 0xc1e09886b702d9 0xe6c1c386f703f1 0x17a423d821900ba 0x1ae43a882d705a6))) (q (q (w 0x4c430887b70f6a 0x7e41428d3883f3 0x101427f850d0ada 0x2fc20fcc23711da) (w 0x1a540fc853b177a 0x71c45184d911be 0x90c0628c8c83f3 0x1a542c8859b14ba)) (q (w 0x352c30740c58372 0x19aa10cc76114ea 0x149429e838789e6 0x140430887b31302) (w 0x11ec1bc80c511d2 0x4c416f88e50432 0x237c45181af080a 0x1a6c47840c589b2)))) (q (q (q (w 0x32dc5b484970433 0x1a5418d84f30492 0x237c451813111ca 0xc3c00b424989b2) (w 0x92447881010616 0xc1c4cf869b030a 0x31414282c101de 0xb7c47281c50372)) (q (w 0x23ac26c88df1146 0x11942b3401791ce 0xad432e80c58cce 0x92615f827f18de) (w 0xb7a062c0c50cd1 0x7e428580170492 0x1574062401791da 0x80c2798988818b))) (q (q (w 0x5c16f80c50346 0x228c26c82ca818b 0x13bc465868e83f3 0x23c4187831b030e) (w 0x3602124c8eb0d36 0xb0440d82850e32 0x7e453a80ef01ea 0x23b420282df13a6)) (q (w 0x125a0fcc4d911be 0x9244788d5709e6 0x23ac44181f90d36 0x5e062801705be) (w 0x95a062c4a315b1 0x10520fcc695196e 0x4c4148424984d6 0x136446f88a30523)))))) (q (q (q (q (q (w 0x1a6c58888f08597 0x23ac0c2881b0596 0x206a00bc01705be 0x5fc41e42cb95fa) (w 0xc1e26c88df15e2 0x11242338c1f0f95 0x10561c382de8737 0x5a233c52b0aed)) (q (w 0xb7c20a86631372 0x11cc39c87e488e7 0x27e4233447389b2 0x1a6c6f48b750f1e) (w 0x1492233c8eb11e2 0x239c4e98ac71a86 0x23c434d84670a0e 0x19a450386230c2a))) (q (q (w 0x14f416f88eb08e6 0x119e00b841509fe 0x118626c84610931 0x18dc57f8739186d) (w 0xb7c23384610cd2 0xb2a230c415002e 0xba41718179023e 0x188c3078679050a)) (q (w 0x2e842b2839b0cd2 0x288453e89f90d6e 0x1a6c6f48b75133e 0x5c16f88eb11e2) (w 0x237c23088ed080a 0xc145ad417989b2 0x27540be8d570597 0x239445d85590ab6)))) (q (q (q (w 0x119e20a801705be 0x17cc27788cb0ebd 0x1684621818703be 0x190c23388e70a02) (w 0xb7c32888e50c46 0x23b42028415002e 0x23a426c88df08c2 0x13ac555446782f2)) (q (w 0xb7c0bc84670cd2 0x214c5674179802e 0x355a233c66909d6 0x37dc23386431a52) (w 0x1932239c8e51176 0x29c24cc33b1ab2 0x5e423988bb0d2a 0x105400b84d908c2))) (q (q (w 0x22ec24c40a785be 0x5c230817908e6 0x36ba24cc2df082a 0x300c2e48393151e) (w 0x11cc34a80a70932 0x5c20a84d902f2 0x3dc1cd40a785be 0x23c434d80a70cd2)) (q (w 0x5c16f88eb08e6 0x23b426c88df082a 0xc1a053c17908c2 0xe6c40d875b131e) (w 0x237c16f86691b02 0x3de23088ed09b2 0x1a6c07b86230b41 0x23b420288eb11e2))))) (q (q (q (q (w 0x118427f84d911be 0x74c6ab40f7814e 0x3dc23389d50c86 0x29c28585590ab6) (w 0x239445d846102f2 0x5e20a801705be 0xc145f784ef0d1d 0x3de0bf8316814f)) (q (w 0x5e615b82b10c3d 0x33bc67f820f0635 0xb7e0d582f7041f 0x6143f783a51019) (w 0x2e0c6ed4307830e 0x19aa1cdcce905ee 0x1f1a1d2c2c30fb6 0x1734301441586fe))) (q (q (w 0x6c23544618aae 0x1a6c4b98b9a88e7 0x61400d44998b3e 0x13ae00b84fc8957) (w 0x3492295c9c3133d 0x376171862101ba 0x2ab21c2c3990709 0x1f2a2abc31b05d2)) (q (w 0x115622a84e913ee 0xdda2aec69d1b0d 0xdde27c89d509ee 0x11661a48459133d) (w 0x23aa1f6c3ed1595 0x13e60c388050122 0x1a9c19181f31981 0x1dec21145778dd2)))) (q (q (q (w 0xe041bd86af06ba 0x168a1aec40706fe 0x234425e8acb08ca 0x372c23c4423923e) (w 0x166e24a84bd11fa 0x16ba2d0c50708d9 0x168449b857503da 0x12c03a86ad03ca)) (q (w 0x1ba4353879b0646 0x1c941a583bb125e 0x28043c7893f1406 0x6dc1fe840710d2) (w 0x28cc22d86d90dba 0xf4c3ac83cd01ea 0x136400b88fd1b96 0x212c48e8873119e))) (q (q (w 0x23f44bb83e28097 0x13f437184bd0e8a 0x233c224835b08ba 0x168c1e3891d10e6) (w 0x20a44a085e50096 0x5fc0c38805030a 0x7b61cc890d09f2 0x129222ec3bb10ad)) (q (w 0x117447545478a8e 0x5bc36c805f03da 0x14000812300ea 0x20140c288291096) (w 0x243427c817f030e 0x372c25e848e8003 0x3d44144005823e 0xbbc6c241ed830a))))))) (q (q (q (q (q (q (w 0x310c11c889688bb 0x117445882fd0a8e 0x8e6163819b042a 0x1abc0f68ad7161e) (w 0x247c48e8873119e 0x61441489411096 0x1b2c1cc8187100a 0xde4002816f0dae)) (q (w 0x2a7c15f41ed82fe 0xc6c135824b0d9e 0x225c174849518da 0x2bc0da815502ae) (w 0x394078810b0162 0x1b5c36586d90da2 0xf4c475445d82de 0x2cc03b89d10a8f))) (q (q (w 0x16860b786dd0d8a 0xc6c45882e91b09 0x168412d85e99886 0x2c3c08582c701d2) (w 0x7b4079803b15ae 0x247443988cf08ba 0x61441489411096 0x1b2c1cc8187100a)) (q (w 0xde4002816f0dae 0x6cc293400582fe 0x168c22d80048367 0x25042f2804b0d2e) (w 0x61c40281851052 0x448684f902fe 0x2cc03c85a0800b 0xb1c07485e904b6)))) (q (q (q (w 0xec587810f0216 0x1b1436d86cd01e6 0x8e2087c16f0dba 0x7b648f891d10e6) (w 0x2b5a11cc3cd11d5 0x21cc4678b0f03da 0x5bc36d86cd123a 0x55410e80b283db)) (q (w 0x414083819b14f6 0x280a082c2c9058e 0x2c408880e90a8e 0x552083c91d119e) (w 0x16bc11080e900ee 0x24dc1e985791406 0x247446785d311d6 0x225c08381b48223))) (q (q (w 0x8e40f681050222 0x43c35786a70f36 0x166c27e844908ba 0x28843c786cd0d8a) (w 0x1b6436d86dd0da2 0x247443988cf02de 0x1a5c2d1884b078e 0x20a44a085e50096)) (q (w 0x5fc0c38805030a 0x1de4171410589f2 0x12f417e8aab091a 0x47c6e58b9f020f) (w 0x40028104821f 0x25042f2804b021e 0x61c40281851052 0x24340bf85a309f2))))) (q (q (q (q (w 0x2ce44cd87968003 0x1224623848c800b 0x4462e88baa820b 0x389c44b85d51755) (w 0x26fc34680050222 0x160f2816f0dba 0x389a0f6c2851985 0xb4c0f688970222)) (q (w 0xbf418788b10d9e 0x13f400282e90616 0x28844e583c70b36 0x5bc36e89bf0db2) (w 0x149a088c17f021e 0xafc07781af0cb2 0x24bc47583bb0582 0x233c71385d103db))) (q (q (w 0x8761cc891d10e6 0x87444b85d503d9 0xbf445882d3050a 0x247443988cf05d2) (w 0xbac01241ed8732 0xa8c16981e70c0e 0xa1448e88731162 0x15246e78100804b)) (q (w 0x6c40128ab319c6 0x35c2e98897150a 0x6bc2b982c30de2 0x168c42585270a46) (w 0x225a012c92f03ca 0x96c0d7824b047e 0x23ac1dd802483cf 0xafc16180ef0cb2)))) (q (q (q (w 0x201448e8873119e 0x43c4a088291096 0x9618d83990b46 0x5a20f3c1e70635) (w 0x5a630485b90bf2 0x1b744ec81e70049 0x2b1c000811103da 0x1b644e586db0d9a)) (q (w 0x12c34b810f02de 0x25042d184f90bca 0x5fc42581851052 0x964868187100a) (w 0x12f4244877915e9 0x389c1bf80a511fa 0x175449b889711d6 0xde40f680250ba2))) (q (q (w 0x1b644e5884b0222 0x5bc36d8ac70d9a 0x17940258697021e 0x20140c288291282) (w 0x13e40bf85a3030e 0x9600081e5121a 0x7d444b85d30de1 0x1417e88b103de)) (q (w 0x9402e859b09fa 0x5bc36c8a210002 0x17940258697021e 0x13e41e389410b46) (w 0x20a40c3880502fe 0x55a000c90d030a 0x1c94002c0e90842 0x110c434839706ae)))))) (q (q (q (q (q (w 0x13f42248acf01ea 0x233c337859b0dce 0xf1c48f88d1123a 0x432881851052) (w 0x1b440c3880500ea 0x1b6c4f186d91442 0x5fc425812302de 0x2ca012c90d09f2)) (q (w 0x27442b4803d03aa 0x55c17982f501d2 0x247443988cf02b6 0x7cc2ea88968097) (w 0x23f45e889371756 0xfec1ab804b0946 0x3d42218869072e 0x234427e8449159e))) (q (q (w 0x17c36883c7123e 0x278c36680750db2 0x1b744df86c50db6 0x17634a812302de) (w 0x17e08487d10165 0x3d402f82390095 0x23f41748acb06aa 0x125423c815b02ae)) (q (w 0x1a54012894300ba 0x614414891f11a2 0x1b3451086d10002 0x1b6436e86c50db6) (w 0x61c402807502de 0x5fc425812309f2 0x1df447e404b921a 0x172059c47900bb)))) (q (q (q (w 0x212c09180b30946 0x60c344405d82fe 0x136400b81f711fa 0x1744a1859b004a) (w 0x5bc36c8a210096 0x5fc42584f90246 0x21a2012c001121a 0x13aa025c35b06ae)) (q (w 0x23441cb83cd159e 0x1202ec3c7123e 0x113c0858443015e 0x12c02e872501d2) (w 0x250c373859b01ea 0x61c402891d119e 0x614414817f1096 0x288436880010ca2))) (q (q (w 0x1b6c4f186cd0db2 0x17648684f902de 0x13f422480f50215 0x3d4227810a8167) (w 0x3a40ab80af0213 0x61c402810f895e 0x614414817f1096 0x1b6c36686d90da2)) (q (w 0x2ca088c4f902de 0x23f42ac84d91596 0x112421d8b5f0cd6 0x3d448f88d10216) (w 0x55c33981548167 0x1a9c07280b3015e 0xf8c41d834b1756 0x233c3718a030e8a))))) (q (q (q (q (w 0x20141e3891d10e6 0x20a40bf884b030e 0x28843688025030a 0x26fc36d86cd0db2) (w 0x44427c816f0dba 0x8e4486800100ba 0x61c40284f90096 0x17648681851052)) (q (w 0x2ce0c382391009 0x1c7401d80e90211 0x4463a187470d4e 0x2bc25281e902b9) (w 0x3a4084803d0162 0x1ca449b8897095e 0x34145c985d50d4a 0xf8c1e2834b1756))) (q (q (w 0x1b4436689bf0222 0x5c436c86db0dba 0x21cc46780f50096 0x20a40c38805123a) (w 0x4840128651030a 0x434b80b31096 0x1746e584d909f2 0x1d12012c90d02fe)) (q (w 0xe641c283e30dd6 0xeec07a85b280bb 0x2b2c1fd835500ba 0x48c26c848f0926) (w 0x234408f81271b96 0x5fc42584f9123e 0xde448681851052 0x113c5f3405d804a)))) (q (q (q (w 0xeec07a885702d6 0x2474467846f070a 0x181c1aa83991052 0x135c31a87628163) (w 0xcd40bf891f11a2 0x156414c8ce28167 0xbc4458866b0636 0x250c072815905d2)) (q (w 0x212c05984bd0162 0x1b440c2882902fe 0x125427c816f0db2 0x2c623283c709fa) (w 0x14f42ac8097125d 0xe141c4866b0776 0x24fc232839908de 0x100c19686e4812f))) (q (q (w 0x23f426b84770cde 0x233c058893f012e 0xe64328817f123a 0x2b1c36c8a21004a) (w 0x13e402e816f0db6 0xf1c27e849506aa 0x25e486800108ca 0x6443198551125d)) (q (w 0x1b943c4877b0cde 0xcb43718725127e 0x5ac49b844f080a 0xeec1bf80f510ae) (w 0x25c26c801711fa 0x2474467833506aa 0x432881851052 0x2b1c012839906f2)))))))) (q (q (q (q (q (q (q (w 0x13e402e816f0db6 0x13641a84097921a 0x6442b685f10163 0x1b943c4877b0aa2) (w 0x113c19686e30e4a 0x247446788570892 0x181c486891f11a2 0x1542059c92f0ca2)) (q (w 0x1b8c1c487890a02 0x215c0b5844f080a 0xeec059893f01ea 0xf1c48e88cf07a6) (w 0x20a40c3880502fe 0xe640008651030a 0x5bc36d8ac7004a 0x25c48684f900ba))) (q (q (w 0x101c5af40b3925e 0xf8c39181110dce 0x2bc08541098096 0x2be0748005083e) (w 0x2cc074c1090709 0x201448e8873119e 0x20a40bf884b030e 0xe640008651030a)) (q (w 0x1b3436c8a21004a 0x13e402e816f0db6 0x233c07440b3921a 0x61c402891d10e6) (w 0x614414817f1096 0x941cc80010ca2 0x1b6c36686d91442 0x243427c805d02de)))) (q (q (q (w 0x17442838de281d3 0x7401d8029127e 0x11bc4c384050f7e 0x3d4425891d10e6) (w 0xa405888fc8053 0x1124227832d0dca 0x233c07a885702d6 0x243448f88d1123a)) (q (w 0x3a41dd816f0db6 0xf1c04b80b30096 0x20a40bf8187100a 0xe640008651030a) (w 0x243427c805d004a 0x12c087871c8053 0x61c402891d119e 0x614414817f1096))) (q (q (w 0x1b6436880250732 0x1740b786db0d9a 0x1b9c399890d09f2 0xee00086510e42) (w 0x2d64002844f0885 0x247446780f50096 0x941cc81851052 0x1b6c4f186d90da2)) (q (w 0x1d427c805d02de 0x5fc425803b0052 0x12e4868187100a 0x341c0ab82e900bd) (w 0x215c22484fd092a 0x1b7436286d90da2 0x23f426c807502de 0xf1c02583810776))))) (q (q (q (q (w 0x13e402e81851052 0x212c01d8029004a 0x24340c3880502fe 0x247c6778d18804b) (w 0x33ec3d440298372 0xa601482c28077 0x6e417b8a090d9d 0xbf42d1404b857e)) (q (w 0x1a542ea8047808e 0x12c14982bb0cbe 0xa43dc891f11a2 0x19c5e982508097) (w 0xb94170891f11a2 0xbc5e7825080bb 0xa4c15d805d146e 0x23443dc804b05c2))) (q (q (w 0x4a025c029123e 0x247c46882f714ae 0x11a009c04b03f6 0x93412286ab0c92) (w 0x4e02588d10026 0x2344102824d0a69 0x8ec15f40478052 0x11c468891f04ae)) (q (w 0xec39640478096 0x8140098047038a 0x34ec15f40138096 0x12c009824f048e) (w 0x2b1c224854c8027 0xd2428089d308b2 0xec15b86ce808f 0x1cb415f81b9191a)))) (q (q (q (w 0x33bc01488d1146e 0xb64128403b8026 0xa4c6748bd319fe 0x2c019802f057e) (w 0x247c4688cef0076 0x2a0c47e403b8052 0x33c4355884b071a 0x2acc5e982fb1286)) (q (w 0x140430687b50ea2 0x24bc2858a93126e 0x814008891f11a2 0xa4c142893f0076) (w 0x188c47582bf05b6 0x4d2025cc13166e 0x1c3202fcbb10fb6 0x17c0258669022e))) (q (q (w 0xa6009803b0052 0x247c0148cef19d1 0x4402e4029857e 0xa4c01d8029040a) (w 0x2ce43674029857e 0xa40dc8cef191a 0xa6009803b040a 0x171a01dc6770cf5)) (q (w 0x2982025c2310d0e 0x1cfa02eca2d0ade 0x62202fc1a10b7e 0x1a1c34084c515ea) (w 0x1d8c19d8418812f 0x2c639c87810652 0x5ca059c9cd06b1 0x159a074c359024a)))))) (q (q (q (q (q (w 0xdac05d410986e2 0x2512021c3410086 0x1a6c34c893f00aa 0x16c43e9846280ab) (w 0x3324244806d077a 0xf02085c7270722 0x43e27e83c70296 0x1194088ca331289)) (q (w 0xd0441580f5021e 0x12341fd8411030a 0xde404888d51246 0x24fa090c4bd106a) (w 0x48408f8aed176a 0x12f441a83790716 0x201c25e810b11da 0x44602081108217))) (q (q (w 0x1f4c2318379021d 0x201c07a80910222 0x23b40c281871056 0x42a087c3fb097a) (w 0x1064263800b030e 0x2e58b810f0856 0xb9455e80570421 0x364c0ef874a8217)) (q (w 0x44604781b4821f 0x85a090c4ef0d2d 0xd8427341238b3a 0x52e0478a4e826b) (w 0x55620585fb0175 0x2dfa0accd810201 0x6f452f415b805e 0x310c04480ef02b6)))) (q (q (q (w 0xa6c14e873703be 0x19c172415b8cd6 0xbe41128d110142 0x56c3f3805719de) (w 0x327c532802f0526 0x3782017c02f0536 0x35342b3833706e2 0x11ca050c293053a)) (q (w 0x104468415b9a5e 0x5ce00d810082bb 0xa4c0fc829b16fe 0xbc14d85030576) (w 0x1a8c0ae88dc8307 0x2dfc43380230d3a 0x57614d81971482 0x64616c82470635))) (q (q (w 0x6441288cef0fa9 0xaec149815d0d2e 0x60c017829b0a06 0x219c0118a4082bb) (w 0xaec14981f88307 0x646532815d0062 0x65e48489a3103d 0x7560118aa114bd)) (q (w 0x205c35184870c1d 0x29f44f18799197e 0x129436c86db03ca 0x7540208b8102e2) (w 0x11240f3c189003e 0x78c13d825b0c46 0x310a0f4c3710cce 0x14140c441ed9a22))))) (q (q (q (q (w 0x1046de8c431196 0x340f681f5860a 0xdc46a681e903db 0xaec077829d050a) (w 0x3fc0c88a650056 0x7b20f4c29302ba 0x19a43358d310ac6 0xcdc0c88a6503d2)) (q (w 0x7a6149815d01fe 0x34c42b180a70019 0x7a456786690cd6 0x3c1498335066e) (w 0xe1a0f4ca6502ba 0x29c3f38c4303be 0x300a053ca650526 0x1f9c1c9855b0a16))) (q (q (w 0x51c6988dbd0676 0xa6c1f8817f17b2 0x1364532869501fe 0xa740ae80a71a9a) (w 0x2b46ba41ed8526 0x24b449a892f1002 0x1a6c2fe882e815b 0x1fba0fbc3d90fd6)) (q (w 0x23f20fcc7fb161a 0x7dc4a1884b0f7e 0x17b431180ad03f2 0x61c5ec801f1702) (w 0x13641f8801702fe 0x14f40f6850d0a76 0xa7414280a71a9a 0x3fc15d80ef0526)))) (q (q (q (w 0x64434a815d006a 0x42c6888a76814f 0x2e52056c2fd1886 0xfc405681ed837a) (w 0x64453280ff01de 0x29c0ae84db053a 0x1f9a0fbc191003e 0x2fdc6218c7703be)) (q (w 0xfc44f181bd088a 0xd245ca8a130db6 0x3fc53280ef0526 0x24ba0fcc29d0a16) (w 0x24245ca86a307e2 0xa7407f80ef03f2 0x29c00f869503ee 0x10320fbc15d0322))) (q (q (w 0x244c315882f1932 0x64405688f083f3 0x57407f8a65014e 0x8c65f41fb83ee) (w 0x274c4f180a701de 0x290c4844211853a 0x188c3068023042f 0x29d410884490cd2)) (q (w 0x7ec053828513a6 0x31dc0ef88ca8423 0x188c0b081e70ebe 0x96c6888471028e) (w 0x6f417e8c430216 0x3bc14d828507e2 0x644532815d01fe 0x23fa0f3c29d014e))))))) (q (q (q (q (q (q (w 0x7ec0f3821108fe 0x79e0538191053a 0x110a0fdc0a709b5 0x2544f180070196) (w 0x2da45468b7713a6 0x22e442e87cf14be 0x19bc0fd846f11c2 0x7407782cf03ce)) (q (w 0x5740fb80ff014e 0x25419f8442800f 0x274c52f8b6913c6 0x20a04ac69d16ee) (w 0x23c40eb88eb0d46 0x22e442e8a8d012a 0xb3c23788e111da 0x7a400e800f01de))) (q (q (w 0x142c07f8a65014e 0x1c0ae81f7053a 0x7dc44480a709b6 0x13440a340078322) (w 0x2560e98c0513ea 0x23ca065c3f90861 0x115a0ebc90f0dbe 0x7c04a81bd0106)) (q (w 0x156c28681990aa6 0x29c003853b1b2a 0x1a54532819103d2 0x3bc149829b053a) (w 0x57401a800f0576 0x33c40e18418800f 0x2560de80228107 0x57407f829d07e2)))) (q (q (q (w 0x1e042bf8688814f 0x124a0c8c48d091e 0x1a1420c82e50b1a 0x6460c88ba50862) (w 0x10c434084830779 0x1a3c6d5868c8387 0x64416d82dd0386 0x1a5c05380ad815a)) (q (w 0x3fc14d829d14ca 0x29e0ae8237000e 0x278c5848bdf0885 0xa74056419193a6) (w 0x182a056c6970536 0x2b40658083037a 0x8dc053890707e2 0x3bc149829b053a))) (q (q (w 0x29e003815d01fe 0x264c5e9842d04a1 0x7c149829b053a 0xc400782bb14ca) (w 0x29e053800702ba 0x2b65e98d3b04a1 0x243c4798a470b59 0x6f417d802314da)) (q (w 0x32e14e8c430636 0x1b642248a7d1b6d 0x101404781710fbe 0x243c40f88f30ffa) (w 0x3441cf88048387 0x1dd4351882911fa 0x32c68881c30046 0x29c0778285003e))))) (q (q (q (q (w 0x2b407f829d07e2 0x574007803114ca 0x29e14d82930576 0x380434781df06ed) (w 0x1a5c559810b0b02 0x8b42bf85c48197 0x42e3478489075a 0x23c19087cb0ff5)) (q (w 0x274c52f898f13c6 0x17020e1c01f0d26 0x79e02a869b09f2 0x79c4a38427105d) (w 0x61c224801f0386 0xbb41fa84368387 0x70e0c382fb0386 0x158c0e18acb0919))) (q (q (w 0x353404182db0ab6 0x15c621831b02ea 0x3fc1f880ef0ca2 0x3c0188a65015a) (w 0x1c053829b0526 0x70e14e82bb02ba 0x250c4058aed11e1 0x7a634d869283cf)) (q (w 0x110c0f983450811 0x233c475893713ce 0x278c0c6893f123a 0x79c0f4816d0db6) (w 0x11240b684a5131e 0xde41d4839709fa 0x2e045658489162e 0x36f45c98559023e)))) (q (q (q (w 0x20c1ff800d0142 0xfc400e80ef1a9a 0xc4056801f01fe 0x57414d8293001e) (w 0x344412d829d0576 0x29c00381c314ca 0x12f43c0810a803b 0xa6c34b801d15ea)) (q (w 0xa7405383f1000e 0x70c115815d01fe 0xffc6de800c803b 0x5fc00e81470196) (w 0xa7405681c30456 0x3c15d82930536 0x57401a802b0062 0x1e0538a65000e))) (q (q (w 0x402006c4cb0595 0xbfc698401d963e 0x2acc04a402b87f2 0x256068890c8107) (w 0x11cc218833b02f9 0x2b400f40a78cc6 0xaec149829b005e 0xbe5328007002a)) (q (w 0x1a5c0b3801b01d5 0x2ec42b185d709a2 0x1d32056ca650cd6 0x1904056801d09a6) (w 0xb940d080631866 0x245e1813b0542 0xef2031ca65002a 0x198c6ca85d70416)))))) (q (q (q (q (q (w 0x130c1d583b515be 0x36542eb40ad8676 0x1a3434786630b6e 0xcec0ad8697015a) (w 0x2400e87db066a 0x2994695401d802a 0x342c2e240ad8cd6 0xa4c031801d015a)) (q (w 0x1914532802f046e 0xa7414d82bb000e 0x16dc6fc87e6815b 0x5434780ad03a6) (w 0x7433486410cd6 0xbc11b829300c6 0xaec003864514ca 0x1e4a00ac29d0536))) (q (q (w 0x34a433540ad8416 0x24dc31f88fc8197 0x242c31f88f281a3 0x34604e80d10f42) (w 0x2384085c6a30045 0x8d412d80d111d6 0x50c03080cb0fce 0x19ac29e82e5023e)) (q (w 0x19a434080ad092a 0x5415d8a65003a 0x1914017823700c6 0xa74003829b0526) (w 0xb7469482a0802b 0x18c00e866b002a 0xaec149829b053a 0xbc11b8a65000e)))) (q (q (q (w 0x2c2447040158c8a 0xfe4334844903da 0x6f401780ef092a 0x3aa00ec0150c8a) (w 0x59c3348119086a 0xae149829b0056 0x3534030c1df0635 0x18e14e80150526)) (q (w 0x1982065c7d101a1 0x50c53680cb037a 0x7fc29e82e5023e 0x20401540cb9a9a) (w 0x18c3f380cb0276 0x1c149829d003a 0x540178a650c8a 0x1f9c6cc831a803b))) (q (q (w 0xae532855b0ba2 0x1bc01580610141 0x353400e820b05ca 0x1c149829d002a) (w 0x1c0048b7f0c8a 0xa6c5bf40158536 0x115a003c0070012 0xb6407781bd0106)) (q (w 0x1914017801505b6 0x1e003801505fa 0x1a541058a8f1689 0xb0c6d981ca802b) (w 0xa4c6a78009000e 0x13c41f9401d853a 0xce419e866509be 0x2ca43f8402b8d2a))))) (q (q (q (q (w 0x7410282730056 0x71c4a9401d800e 0x31c3f8402b8dda 0x1c149829d0056) (w 0xbe00382c28057 0x2994030cd3d12ad 0x18e003829d005e 0x1adc1ba85f10d25)) (q (w 0x2e0411f8e1b0e02 0x344408f8143003e 0x5402b8ae704b6 0x6bc0e58d4d0a5a) (w 0x6840048293053a 0x18c18181ff0352 0x1c161801d0056 0x353c03082c2802b))) (q (q (w 0x1c149829d0fce 0x243c2d688f2803b 0x72401188668057 0x54161801f037a) (w 0xa740038b2916ba 0x5667781a10536 0x4fc5c087df11e5 0x8c0c4890f103e)) (q (w 0x15c00f8e011a22 0x31840d481a10526 0x28b414e8cef0036 0x7d45f44015802a) (w 0xa7402b822d1a22 0xbe40d481a10526 0x5600a8cef0036 0x226c44b84291125)))) (q (q (q (w 0xd463b8d9503aa 0x188c3258333146e 0x18653080ef0036 0x22644458a6b12d1) (w 0x2aac24a81d5111a 0x36b42ce8bc300c2 0x6246f28d2714c2 0x77c68880ef000e)) (q (w 0xc6c240825b03b6 0x1f9c67f8bb30036 0xa4c14e82fd140a 0x23c6c14061802a) (w 0x34440ed87fd0586 0xa4c01189070292 0xc6c0308a2d002a 0x14fc0e786bc80c7))) (q (q (w 0x29341b383e1122e 0x145c4938ce5120e 0x83c137826b0026 0xa4c14e8063003e) (w 0x18e18d8061002a 0x9c40a480231581 0xa4c18d80631766 0x18e0308a2d002a)) (q (w 0x28b4037c0230961 0x20600d801f00c2 0x9c41368c971995 0x20616c86950102) (w 0x245c48d859f01c5 0x6640ba836716d6 0x1a543f388811552 0x9ac1ee4083850a))))))))) (q (q (q (q (q (q (q (q (w 0xa7434a80130106 0x1bc00f40138526 0x204009806f8036 0x5403182e905b2) (w 0x72009c061145a 0x18400986511616 0x6e46b14013802a 0xc94681401585be)) (q (w 0x1b84105862d033e 0x358c0e58a6305ee 0x194458580150d2a 0x10c044825480c3) (w 0xcd468a808703ca 0x4043868189065e 0x38fc31b82fb08d6 0x76c6a6866b0cce))) (q (q (w 0x1840d181dd0382 0x3bc0d78783003e 0x282400a801b0582 0x4c15f86511616) (w 0x219c0858a4080c7 0x104506862d0e5a 0x1e0c00a806305fa 0xafc5858a090582)) (q (w 0x8a031c0130ca2 0x219c52087350d42 0xb040318a0d0c5a 0x952040c0130f06) (w 0x5cc68a81e5089a 0xbf4516801f0046 0x282403180150102 0x3bc15f81af0f06)))) (q (q (q (w 0x247a040c0130582 0x90c027891b0896 0x1a5406a8d15040e 0x145c5a6892b19ce) (w 0x13e0d281ab0a3a 0x23dc48f8d7f1499 0x1cbc0a1827104de 0x13c0c9820505ce)) (q (w 0x12b41e587d7137a 0x1a5417482fb108a 0x23143c182c1057e 0x6ac28b8b4d1552) (w 0x38449581a51412 0x224469c851d0a36 0x13e49386a10046 0x224402786310635))) (q (q (w 0x249c48386a10046 0x4e03180130102 0x13e34a8271192d 0x125435084531611) (w 0x26a410940638d1e 0x6e403482530d56 0x247a034c69504d6 0x278424a804f172e)) (q (w 0x73c187830b1ac6 0xc2c0348d6311ca 0x18e0098063061e 0x6e413f80990d55) (w 0x1a0c1858d6304d6 0x4d2040c51b061e 0x96c2ce86a1156e 0x20450b8c8304de))))) (q (q (q (q (w 0x2a7c24a801300c6 0x271c0b84083857e 0x31e56a8089156e 0x40c04b896911f9) (w 0x24fc0638c5901fe 0x320c13786a10106 0xa5c16180ef195a 0x20450b82b51c2e)) (q (w 0x2a7c24a801300c6 0x263433d4083857e 0x28fc38d88d1012f 0x1a8434a8083001e) (w 0x18c0408a170b3a 0x20e641825b0026 0xcac19383311a59 0x1a041d340c78d2a))) (q (q (w 0x62406a80cf0572 0x316414a80fd0582 0x1a8455b885a8197 0x285c641826f04b6) (w 0x146c2ce8cff1ac6 0x33e03180130102 0x18f4285820909b5 0x622068c6950d1a)) (q (w 0x1a0415c81630226 0x2f32068c2c101a2 0x34454f8495156e 0x23ac4c78b2481a3) (w 0xad4160869301de 0x33c40280d11c2e 0x71c12180c70196 0x285c1378083038a)))) (q (q (q (w 0x146c3508d631906 0x4c031808119fe 0x2b6c4a0406398da 0x320c50b826f14c2) (w 0x31b40318cff1976 0x385404080688107 0xb044d08d7c818f 0x29840418495153e)) (q (w 0x31c67f8cbb142e 0x20e031801318da 0x18c00988b50262 0x2a64091868e8197) (w 0x20a067c177098a 0x2404067884f024a 0x9bc4a088090196 0x32ec6418a1704b6))) (q (q (w 0x22d463680c719fe 0x2912031c01300c6 0x20b454c82c512de 0x49432788090302) (w 0x1b52041c8ef095a 0x2a641eb809101ea 0x5ec0bb8809105a 0x22d44778083109e)) (q (w 0x18c4a48a2d0026 0x9fc3ec86aa8107 0x2132063c26b0372 0x32e14282970f9a) (w 0x24f2067c0ef01bd 0xf0453782d50ae6 0x2e450e81250a4a 0x214449a853d078e)))))) (q (q (q (q (q (w 0x1f842ff8601116e 0x26840de87cf0d3a 0x94c04481af038e 0xba41138231154a) (w 0x26fc18d8c6d055e 0x1b6c36e89cb158e 0x99c00986950db2 0x22dc70488508173)) (q (w 0x2a940448e0881a3 0xf5c2ae40df8d2a 0x5c427181810fea 0x22406880df1146) (w 0x31b41578695154a 0x20340c08c8681bf 0x3ec4df876b00b6 0x2cbc4b983cf01ea))) (q (q (w 0x20f40b78171025a 0x20dc41c88311086 0x224068869d01be 0x31b41578695154a) (w 0x2e413380130636 0xf1c5c288e080b7 0x1f8c48640b98112 0x1adc4df80b90c02)) (q (w 0x24240448e090dba 0x8c455289131082 0xc6c63682af0c92 0x229c46182670d2a) (w 0x1b4a02dc01300b6 0x14a05cc30f0b7e 0xc3c18a85bf09aa 0x14e34a8a2d00ba)))) (q (q (q (w 0x19b202ec37f1321 0x5e43b484850d52 0x5b2068c6951c3e 0x85c2948787131e) (w 0x2c5440f40df9212 0x164c10481e51bfa 0x344487850b01be 0x1a5447081250692)) (q (w 0x210417488a71186 0x242451c81af0612 0xac416080ef1a72 0x16c00980690292) (w 0x24452f40d189b6 0x6f2070c8e101bf 0xb0407780e1159a 0x3bc07040e3852e))) (q (q (w 0xad451782c101d7 0x244207dc68b0c86 0x90c4ab8b6b0076 0x1ad407582c30582) (w 0x3ec48981bd1922 0x243434a89090a16 0x238201dc25b01c6 0x6f407040e3964a)) (q (w 0x2ad415a80ef0d16 0x9bc3fe803b1a72 0x5240688a170636 0xee009805b00d2) (w 0x2b5414b850d06cd 0x3460e38d390cba 0x45c4cf86691459 0x320c18482b70312))))) (q (q (q (q (w 0x28d2070c271142e 0x24241a1862f15a6 0x2434653854b0786 0x26fc470809101c2) (w 0x38c36e86b70d6a 0x52401d859d0ffa 0x3bc02d88c30492 0x28b43e4885681c3)) (q (w 0x4944708b690692 0x210440f82b71212 0x604641831b0c92 0x229c070826f02f6) (w 0x230c12481490026 0x25a070c0ef00b6 0xc6c4888a2f04b6 0xac4484890d1942))) (q (q (w 0xb0455a80bf056a 0x1674124814901c2 0xee02d88c30076 0x1ad453a82891421) (w 0x90c5b58b2f13a6 0x20c530825b04de 0x328418d850b00c6 0x2fc15a82b1052e)) (q (w 0xb0c1608ab5050a 0x25e01d805b0d2a 0x2fe29f8ab70bd5 0x2fc4028b2511d5) (w 0x2cbc4cf86b50d6e 0x200406f88e6817f 0x20c53080bf01bf 0x9bc138825b0076)))) (q (q (q (w 0x38608b8982817f 0x2f6c58d8dfb081e 0x31dc2fa8c9081f7 0x2560de862b012a) (w 0x11c35a85eb126d 0x2f342f68b2f16c6 0x2dac0bb853d156e 0x197412180950cd6)) (q (w 0x3ec285897d0892 0xec02d8695156e 0x9c40de826f04b6 0x11e04b80ef017e) (w 0x4f40bb8b5f106d 0x35fc22a876b102a 0x22943fa840507c2 0x3ee45888b3116e))) (q (q (w 0x25f45fc81770129 0x1fea04ac1bd179a 0x2541f0819518e6 0x126c3124095837a) (w 0x289c47e893f080a 0x6f412d80fb012a 0x2f6c43c8b1a812b 0xec11b8013012a)) (q (w 0x25c137827101de 0x25c07780bf008e 0x190c08b83f6808f 0x11c06f4095892e) (w 0x9bc05f8095037a 0x25c077831904e2 0x20c2298a44808f 0x12b436b89710ed6))))))) (q (q (q (q (q (q (w 0x24d442380f90d3a 0x25601d8013115a 0x20f205fcb9d02d9 0x2fc36b876b148a) (w 0x23c205fc45308b2 0x28b422980bf08b2 0x25401d80130106 0x320c18d82e90612)) (q (w 0x2fe04b80ef008e 0x2ccc4788b6312e1 0x49445b40df88b2 0x214464c882f1686) (w 0x112408b80df0d3a 0x4c04a80bf0cd2 0x320c04b80ef0076 0xc6c15b830905d2))) (q (q (w 0xed46da4047808e 0x136c2cb85c90676 0xd9c122806b0a1a 0x1974068806700c6) (w 0x16c4cb8117033e 0x32b404b81a30076 0x1a5451f864904e2 0x11c69c8297038e)) (q (w 0x30ac3dd8cf480d7 0x20c6308ab70d7a 0x1fd204ac53d0076 0x1ad416b88a31bba) (w 0x13a43bb87710d72 0x2140b38ab7023e 0x1564224846b0676 0x6f404a86690862)))) (q (q (q (w 0x14ec29e85850d16 0xd43d781e5146a 0x40438687bd0062 0x27f401d805b0026) (w 0x9c412d8cad0356 0xa5c15982b5050a 0x25c03581891a72 0x1a5451f864904de)) (q (w 0x359201ac047038e 0x384a023c03500b6 0x73c6ab8d63009e 0x4c0318a2d018e) (w 0xee01a803b00b6 0xb0c00c81770201 0x92404083170bee 0x33fc13581b900d2))) (q (q (w 0x16c01a803b008e 0x11cc33540358026 0x17240ee83350676 0x6406b8065057e) (w 0xd400d86950202 0xcd453485c88077 0x199c6a6863708d6 0xec16181dd0cd6)) (q (w 0x358c01a801b0d2a 0x1c4201dc6511616 0x242c45387fd011e 0x18540de8df30046) (w 0x7743338b1d1a9a 0xb041618285035e 0x4c01a801f0d2a 0x3ac3fe404785d2))))) (q (q (q (q (w 0x194027c1bd0046 0xec02381010032 0x5ec00d801f0d2a 0xc5c3288b0b1ac6) (w 0x6618d80350026 0x19401dc04f0585 0x5ec00c800f037e 0x7c34a831b062e)) (q (w 0x2c2c6b180350026 0x9f401d40198ca2 0x7c00c81db04f6 0x19445858d63006a) (w 0x76c01b8c6e8033 0x176a023c5870077 0x210447982c5139a 0x20a2027c8a7103e))) (q (q (w 0x1a8c47e884b18ae 0x12441e3804f0046 0x16ec1db85830176 0x29c57d80310c32) (w 0x10c404c856303c2 0x1c34080818912d6 0xa1406b86351696 0x7c15f82c318de)) (q (w 0xba44c480350036 0x104023831b0622 0x4c3288b0b1ac6 0x2a4021404f8032) (w 0x2c2c3868189010e 0xcbc18d83110ca2 0x4c4c4846b066a 0x1eda021c0350036)))) (q (q (q (w 0x7c455885dd16aa 0x242c3c882170c1a 0x229c4868909121e 0x16e0098035003e) (w 0x24dc16885010e25 0x205c458892f1c4e 0xa1402d80230d46 0xd400f80430582)) (q (w 0xc6c17485870082 0x1a0c5458df30026 0x30fc71d86230c82 0x11c18d804f037e) (w 0x358c00c80410b0e 0x19445858013006a 0x1ff40bd88408033 0x1c544ec8373162a))) (q (q (w 0x6c40f81f118a2 0x1b740e88d988087 0x329c18680e30636 0x243434a81890ffa) (w 0x3d400f88e1013a 0x11e01a801b103e 0x210418780e91225 0x11c13a817b0636)) (q (w 0x7c470809d01ea 0x229c01a801b103e 0x229c021890b0026 0x4c01a801f121a) (w 0x23841d1890a8087 0x9d43fe808f008e 0x6400f82e90636 0x6c40f8013114e)))))) (q (q (q (q (q (w 0x252c0a54047806a 0x28641ca404f8ffa 0x272c539890b1be6 0x4945a089130db2) (w 0x210418782270462 0x13c13a817b0636 0x243400988a7003e 0x6bc01a81a1177e)) (q (w 0xa1416080ef057e 0x10e00c80470086 0x11e04e86b71c11 0xa141ac88e10e2e) (w 0xc346228841177e 0x9dc4bd831b1226 0x4c00f88a70086 0x10e00c81a1006a))) (q (q (w 0xc6c62281f911e1 0x1a7400d827712f6 0xd400f80430046 0x7ac380404f8032) (w 0x13140d7823f11fa 0x20140c48c6f011e 0x8b413a8c310d1e 0x22c4187831b04b6)) (q (w 0x42c00d804f037a 0xd400f80430046 0xaa00cc0190026 0x23cc420812b0c52) (w 0x29b401188a71226 0x4c01a801f145a 0x1ff4016890a8087 0x2745fd402d914e)))) (q (q (q (w 0x7c00d84b0809f 0x18e077865680b7 0x64530802300b5 0x106a02dc035003e) (w 0x28b2032c8830a0e 0x1940a4869312f6 0x229c02d8bb71216 0x64548898f013a)) (q (w 0x6c40f8013003e 0x31840cb88e1006a 0x64470809d0036 0x14a034c035003e) (w 0x14e51682770172 0xd2454480651265 0x2a643848857162a 0x494174801b105a))) (q (q (w 0x358c5d98311109e 0x16c46c892700a6 0x8c35088b5145a 0x4c01a801f00d2) (w 0x2a243b740538032 0x8c35088b51202 0xf9c479405b803e 0x96c140805b114e)) (q (w 0x16e00f8c830082 0x22dc04e8bb71359 0x1a8434e87cf1c1a 0xd4009801f0046) (w 0x2745db87e880cb 0x207c479890b11c2 0x4c00f8065114e 0x16c2ec80350036))))) (q (q (q (q (w 0x16e02980350026 0x3bc032cb81149d 0x1a615f82c1035e 0x313412d8281056a) (w 0x14c00f830b1906 0x68c5e3406b806a 0x251c22482328103 0x240c67c80810abe)) (q (w 0x8c34e8a2d105e 0x14c0d1801b003e 0x4c01a805b00d6 0xd4c4d28b2a810b) (w 0x20465586670a16 0x2060d381a30d2a 0x207c0098291114d 0x28b447980350036))) (q (q (w 0x14c0428d670102 0x16c0358013006a 0x3bc12d8d5c80b7 0xb0418d87cf035e) (w 0xad415b8023057e 0x14c01a801f1ace 0x1be01a806e8103 0x7e4224869d032d)) (q (w 0x2045168cab0cd2 0x1bc01a801b003e 0x1d7435088a6810b 0x269c25240879512) (w 0x6242628087153e 0x104035825b0502 0x7c04e80851906 0x6c029805b0026)))) (q (q (q (w 0x1f3a02dc06f006a 0x16c035c7090082 0xc2c212405b80de 0xd400d8a61037a) (w 0x32aa042c05b00a6 0x6e467440958c72 0x25e16182c119de 0x23ac478849911d1)) (q (w 0x31b418d82e918e2 0x188c15a817504ce 0xb0c1608ca10372 0x3a2053c0270ca2) (w 0xa1415d82510112 0x188c24c40a981de 0x23a405482bf191a 0x20f4174822718e2))) (q (q (w 0x31b4157831b11e2 0x228c053802704ce 0xadc63440a991d6 0x6e46468d570173) (w 0x159a05fc0a9004e 0xad433383711832 0x29941358bd30cba 0x9c15f80d71176)) (q (w 0x237c5468190818f 0x5fc4708ab7009a 0xc5c0bd817702be 0x258a026c8a311e2) (w 0x18d4224861b07f6 0x31c43b4804d140e 0x54418d8a3908be 0x9c05480bf018e)))))))) (q (w 0x143a026c0a701de 0x2c62053cbe10372 0x252c52740a983e2 0x2cc5a040bf921a) (w 0x2c14359880a8167 0x23c2718a4e818f 0xd18fea 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9150665995396523491409),(1,492781045625923436017268661065435272396814),(2,85836869512945915763302412),(3,136901748482199),(5,5132048863433349223520760023842930),(6,1139534414541709485),(9,15034212539),(10,1026923531123130535),(11,131956496654414),(12,136904231870644),(13,123160269013145),(14,9298280534813705658540),(15,1425454),(17,8590729263),(18,1080934836585889873),(19,16644817024),(20,131953946124400),(21,73148277209885180902998042),(22,38884462597017226742409589121752621094),(23,136901748482214),(24,1171591),(26,15034212527),(27,9335174031211019157681),(29,626472924366146515326624735401),(32,16980582641),(33,9298276029017471271068),(34,7969898756286629200020),(35,1932087674811047965),(36,977373488317800582),(37,130307833176253),(38,8855437056764187508814),(39,70374046162969),(41,15034212532),(42,1089994813539852402),(43,12550799533),(44,1094501165839007912),(45,16175071455),(46,3948013103325701685262),(47,76473708761184222754242733),(48,5111783781664299366722257042989190),(49,576493741611892759),(50,648544737774845974),(52,97866198941743),(53,132506184589390),(55,15034212480),(56,15906463915),(57,32644945066126123295170586),(61,1121528814004224177),(64,138554908606687),(65,9150593989483760124001),(66,15034212481),(67,74962034901242087692312619),(69,10552618597779973734479),(70,12322888955985366491143),(74,1121529914053157045),(75,125356876357782),(76,16376553667),(77,9187564044322335940742),(80,76171514195260712320131240),(82,139100771729578),(83,589330189272841532768808984748),(84,4722848400468588486694),(86,599234314308446429700265574539),(87,47193273135528430833578664784008757265),(88,1121529363424878803),(89,562982392370012182),(92,1103503966644592807),(95,4868332954607587000011497868017678),(96,1135041812513890484),(98,8458366497383761163933457907425306),(99,623992508823116496295116005398),(100,1135044011537260713),(101,777481055169193383263822635067),(102,126033542186047456325828627),(103,1288149352678916247),(104,56220659070828899727695910),(105,16712081633),(110,73450582465322117580153010),(112,1049461873043996823),(116,4611951758295139794958),(123,9298172426982104924332),(124,10552573523844911292438),(130,67103500542408130997485714),(131,76473708689117831885185178),(132,1080992019110371496),(133,7584096303),(135,1139543212648169641),(136,216198623455821841),(138,32342123342444148407058446),(141,1008926170479853643),(142,9298208454129453703324),(144,15973753053),(153,16175054894),(155,707150362641645626),(156,2332724719933924086383570313297926),(164,1008905284121591904),(166,1292566082363998234),(168,15503589551),(170,317181384845330884921201120547695771091078),(172,9187577550721627865222),(178,138553565610000),(180,76473708734142830358143146),(181,369333654096363534),(185,8265145743406428995718),(186,810746350761476216),(188,133604757184693),(193,8264925051630652539008),(197,1103513862249234576),(199,123615100178951894835863575),(200,67103463356140921849315350),(201,873790146729820294),(203,69521499453786125249404942),(204,124806650757288),(205,14905419600110310195234),(206,873791246241448070),(214,1292589723206369327),(217,13208337187766832324615),(218,216198623455821838),(219,36574249204322996418953230),(221,810742502202245148),(222,138554573062273),(229,1035923583082487942),(230,126455784022190),(235,599230686903244293968270606358),(236,139104530219189),(256,6936818041062578905222),(257,76171514204273412018749620),(262,837765199746654346),(265,1053944578930204810),(267,8634112177563386011744),(268,138547123069006),(271,1359923),(273,8620620840590283726722774491521103),(277,136901882765489),(279,1094473127285817464),(292,122608567050409),(298,211692274780913678),(300,360331405596737553),(305,1040456871268802735),(308,32342123342444148407083022),(316,75264524660127115457077442),(319,133053390643369),(327,123155839189008),(341,626471110534659224960098320523),(342,76170812822621860920238105),(343,11745468573),(354,157234122432537),(367,12550840495),(384,1139513522210095258),(387,1288153198955716636),(393,4908922549543368046539117016072206),(398,43435205804046),(399,21436154476305854987908401283738517583),(401,194621209362531),(419,136904768463029),(422,4169446095851568209937),(423,37783101309046414865981457),(428,1414199006430904349),(430,32702370417968221407605270525776161644728746786822),(431,626470808782878218963889397954),(433,121510666264714),(434,1085498366040080557),(436,1360182748199043086),(438,16711819465),(441,1360149213027319825),(443,626467785988668796628127727752),(445,247615513981987629636415406086),(455,16710967385),(461,8412589098755750723752),(464,13429788193594314203180),(466,136904768544934),(471,614091105937186065674684440776),(472,27808651491857247890653213),(473,119857236893723),(476,503659944908989964030119160739007202492536),(478,1090000867967975594),(479,1504317179809054790),(484,12618662943977101787158),(488,16309305491),(493,4746638500612454566952378854408239),(495,102815948423195),(498,2271877492634163252125911457742864),(500,896339318646545811890508259356),(501,8892357580805304238225),(502,72846193360510446223368386),(503,1116996623987441784),(511,1135044011536818345),(521,133605831172243),(522,38689574267799654932013073),(523,1094498968896159890),(529,72543851207126848516399216),(536,1121530462668038296),(540,73148498539320759098196102),(542,1035947767103086663),(543,76473561160204537420161218),(552,71939498793112198920126603),(555,1008876691718004758),(556,576517383058481174),(559,133053592060070),(560,1085494517749383337),(563,626472924513743009007202459842),(564,1008927827197239452),(566,8670987650769452613770),(570,111230362982076263191945324),(574,103371644061172647422713878),(576,139100771680406),(587,139104932790453),(590,981883686357368922),(595,1013431976713723985),(596,8929291606847666217165),(597,14966702233),(602,981870489264152590),(611,626470808524578762636744360140),(612,15385688009759605489756),(614,111225787599529900205940815),(615,1094503917571096749),(623,132507124932816),(624,1085490670397636704),(625,102264782405655),(626,5050924144738675623789165596606543),(630,9335169527061703041229),(637,70730204065627242857185294),(644,132506990731433),(645,16242229475),(646,16242262243),(649,11585393033590585540658),(650,15680241395252085268494),(652,21436337017990776510984055863848067086),(661,2744448),(664,98967925956720),(665,4280162592939739594822),(667,9298244509318174744777),(668,1085492866602901675),(672,626472622171607642005485142204),(673,3837386691975181910086),(674,576522881220673615),(676,42041866003515192960183720697058984080),(677,12322934004626023915534),(679,139104932921525),(682,8966171584196203208917),(683,792665972829011982),(690,12766281925970344435790),(691,1080992019110232232),(693,247615514166459576169611313169),(695,139104463233197),(696,4464630030378501095449),(699,4337987688925177130253708079572916433632509958),(707,1139547610426065065),(709,76473450493254742402875596),(711,157233317093393),(721,138555110064257),(722,596759038655833440422230089894),(723,1053925883809448025),(724,16308985879),(725,136354341036110),(733,1139547611231781084),(734,76473450488743995547279570),(737,360331405596762129),(738,1080994218401956012),(749,1414180314800414770),(753,1067480120246526125),(766,463914747386077201),(772,1139547061408850093),(777,1134986279256711183),(787,138555109933278),(788,8965694149300729634845),(790,103366643605651),(791,1040438174134181905),(792,846779546229678255),(797,188024609194009),(799,3948017612972643008526),(812,25577717216070220029365154163137664180975942377482),(813,316946806048744562384068534289),(814,136903694655654),(816,123153892884527),(824,1121523315909189801),(826,9335124487215729164461),(830,129207515480161),(831,8929296117045101379750),(841,3539072),(850,15053124196676699816032),(851,14351864145614343323654),(854,128451098641342737766514699),(856,15089733908562725388294),(857,216198623455789073),(858,3481969),(859,3514655),(860,3547451),(861,86446461225628508497600559),(863,14499591230488700059682),(864,14647165183078376472610),(865,9924645567924050935814),(866,3481873),(867,3514641),(868,14794739135668052885538),(870,3449113),(871,1080962878159519856),(872,3416349),(880,128655411290286),(882,14757976291497346990176),(883,14905550244087023403104),(887,136355549028430),(888,1117024664687747178),(889,1121528813870031014),(890,1117024663614005338),(892,3383599),(895,2482304),(897,316946806048744545341571121166),(899,34458075442046894512341010),(902,10201784459),(903,1013430877135978650),(904,32340979549720044529565710),(910,14647165200672710262850),(914,14942313105852063088706),(917,9335151511563212128460),(918,1080944184179867760),(920,702641815480746012),(923,136905439977641),(924,1728659),(926,133605831123122),(932,1053922586415644778),(935,9335169527061703000269),(938,1878034033922162714),(940,157235464585233),(942,74962034901235487602073643),(943,139104060407995),(945,9187577552375861838018),(948,15705358563),(953,508950193299996689),(954,133049564938337),(956,136355885244595),(959,70374851321881),(960,134706416476306),(962,9335169527061702738093),(965,1080994218402029740),(966,1035911485299933273),(967,3416427),(970,1117024664419311718),(974,9150233649832362909775),(977,133605831155925),(979,10588940061697326063630),(980,103366643761299),(981,37782879876059934299963409),(982,9187564042675887235246),(988,102815746941075),(993,1035923583082389651),(994,139104529899674),(1005,14564253847),(1006,133603280773259),(1007,517963990832455694),(1032,810742502202212376),(1053,355825057190330382),(1067,48383209455641),(1068,837749804301860922),(1071,986391133134307406),(1073,1139513522142937256),(1075,1008886590141939808),(1076,48383209447438),(1078,16175128798),(1084,119861331779735),(1086,4169401058206027431950),(1088,1135006073687965820),(1095,73148498426724169733521542),(1103,9334989346784066486350),(1124,417815),(1125,8855504605810728960144),(1189,8264925050529462878257),(1190,157236269916174),(1193,76171514204273412018700455),(1195,76171514204273412018692263),(1196,31133455732192963578871822),(1198,9297996781648163995793),(1203,1094503917638443206),(1205,76473745663672971955609752),(1211,2028466290842674116885172300431366),(1213,16980517037),(1214,70375254458448),(1216,3481959),(1219,247615513981974117185715519494),(1221,1135037413930401964),(1223,3547423),(1226,16308986006),(1229,133603280773290),(1230,10552226713686711427089),(1231,3506304),(1232,2351232),(1233,463919145432588302),(1236,130857723322563),(1239,1080956830509564006),(1240,11142315338119512449038),(1241,9298244509318174679241),(1243,20334198798),(1247,3481935),(1248,576517382521610254),(1249,3514703),(1250,8929260061856380600488),(1252,463914747386085393),(1253,3416379),(1255,1134987379708313724),(1259,1071983716719779883),(1260,3481903),(1262,122060556427459),(1263,199018786103370),(1264,16980418780),(1265,3449175),(1269,360331405865205777),(1270,1269907),(1271,3547439),(1272,238050374557710),(1274,9335079443522806939842),(1277,1121529912374952103),(1281,14315123807345938333762),(1282,16980418748),(1283,139104933011672),(1284,12550815917),(1285,133606032556210),(1289,157235464757270),(1291,16174776495),(1292,1094504467595583658),(1293,3383631),(1296,3416411),(1297,139104597016685),(1298,9298280537558256320614),(1299,1135004421198839854),(1302,138555109933185),(1304,68916963058810219499421850),(1305,66525956612110),(1308,12685058214),(1309,48383209422862),(1310,127005338452110),(1311,130857387450534),(1316,752184154120380430),(1318,810742502202146832),(1319,216198623187353614),(1321,8892402614600339890343),(1323,130853629141134),(1324,1035930179346415643),(1326,1067478468093370536),(1327,8590114830),(1328,136355549806721),(1329,12550840490),(1330,2040037),(1331,76473265989759366744883368),(1336,1080967276810059920),(1337,94905289007684416478355482),(1341,16616688715103144019930474951534026758),(1342,3416435),(1343,8191340772507713200275),(1345,12765709907790410670109),(1346,1139542659268198544),(1347,1135039609732145308),(1348,9150639005139001606187),(1352,157235464757273),(1359,139102986346675),(1361,1634839654044090394),(1363,109411771653779054783848495),(1365,139104597278907),(1367,1116971880478531599),(1369,139100771664026),(1370,15503581334),(1371,131951059804241),(1373,1139544311153000629),(1378,13577366650333239574576),(1379,3449191),(1387,3122240455364105195389349438561857214248787978),(1388,8458366497383761163934009743867930),(1394,70374045990929),(1397,8855274904080005603375),(1398,508950193568432145),(1401,1094503914617913483),(1407,133605831098555),(1410,9298212957725321977899),(1411,3948017612972643033105),(1413,1876088),(1415,84629271881429188815798289),(1417,1292566082363932698),(1419,8634076146574324023500),(1421,136905506881717),(1424,1139540460714762419),(1426,157235464552465),(1428,16174768301),(1431,3473536),(1432,11142189231282564939793),(1433,1288131758479573070),(1434,12765628834750780792861),(1440,157234122432534),(1443,1026919682631098536),(1444,102265051635847),(1445,139104933011688),(1447,417831),(1448,132506923573467),(1449,563012083009781840),(1460,8590147606),(1462,1139543212648267957),(1466,3408000),(1468,1035925232752582790),(1469,1080992019110232231),(1470,544998782937538574),(1472,9664061455),(1474,1504258905759932430),(1478,111225898279992691517685777),(1481,15772475614),(1482,70374046162966),(1484,1139543212648267963),(1486,102265051004955),(1487,1080966175620202523),(1488,3514711),(1491,12322934001327489499150),(1494,360331405596770321),(1497,16174776489),(1498,16175161566),(1499,1292591920887226382),(1503,126455783997608),(1504,9335169527061367455961),(1505,1058449279075721355),(1509,11585037213481465954351),(1511,1026919682966675591),(1515,579413066993516285054074077322),(1516,136905574064351),(1520,71939498793112749145948328),(1521,1139547060938694829),(1522,1121529912979349685),(1525,12619077197076688879623),(1529,8966189605742343676070),(1530,73148203431966120884125842),(1533,8590139406),(1534,70374045982737),(1540,136123913954110099019494177768791812939782),(1543,73148646162831639393763532),(1548,15503966383),(1551,10201186327),(1553,4612172460518827057181),(1554,1139544862318362829),(1558,136905372786904),(1559,16175194339),(1560,1139547611231781052),(1562,878300895263449260),(1567,1121530463741853863),(1568,134705611301043),(1569,16980074672),(1570,1121528813870096557),(1572,596756016009306079611686912194),(1576,11585037196439035723823),(1577,13355929156955920621615),(1580,106662426919046),(1581,1116994972370542650),(1582,16175055023),(1584,136354475475033),(1590,16979976365),(1591,133053390684326),(1592,15772401839),(1594,1085491219280551951),(1595,127558382452825),(1598,12322888965331215573009),(1599,1117027411990913211),(1600,13208386729564038815782),(1601,16980025520),(1602,1121527714358689959),(1606,1121530463741403303),(1607,1612345848116142118),(1608,28455182449),(1609,130857656164570),(1616,1121530463741403286),(1619,1008885488952279121),(1620,8929296117045168758982),(1621,136905574195431),(1623,136904768397462),(1625,16308936743),(1629,1116991675178483832),(1632,13355924648408021327914),(1636,1013430877135913114),(1639,9335137998014946959547),(1642,72846562295393017040019623),(1643,1504258905692782639),(1647,8855450562615200546984),(1648,4612231017210325475353),(1649,1094501165839032494),(1652,1026923531391565992),(1653,1026919682631073959),(1654,8412526040113757872262),(1655,12550791341),(1659,9150566931049000927325),(1662,102816485335207),(1663,12617900201),(1668,123314123350369070840561689),(1670,15680295474736128458800),(1675,16308985991),(1677,1026923530921762951),(1679,9335174029561080225960),(1687,9187491977930661314694),(1688,1135041810500378803),(1692,15503605935),(1698,1080943080641011759),(1705,576510785384570897),(1706,68916815340722098231640220),(1707,98967590600782),(1709,1288149350664855566),(1710,355810761995763734),(1713,125356406571176),(1714,136901278662824),(1715,1103505066156212320),(1719,100953940049925979601756174),(1721,1076485117055426698),(1724,3948013091778749390865),(1729,10134487054),(1735,76473561128674390548431036),(1737,1139543212648169648),(1738,1089998668676251814),(1747,91282828442804668072321038),(1757,9335169524304802873450),(1758,12550774938),(1759,1135044011537268886),(1760,8633923006042299809964),(1761,71335294353921087464898728),(1762,133606166454441),(1763,648588718307139622),(1765,1080983767806246939),(1767,119857237680263),(1771,76473745618631475573719209),(1779,57491443542417847953778846112267059206),(1782,1035913681504362524),(1784,539769061058762446553242501160),(1789,136905507012789),(1791,3948040130970779885582),(1792,1026919682966642856),(1796,157234122432526),(1798,1053910490579599466),(1802,1139547057851531384),(1803,1139544862251368629),(1804,19194404878),(1807,133605830926517),(1809,138554572284001),(1810,91282533294843413626478606),(1811,8855491099955487432747),(1814,72542412068313880431288347),(1815,166579971268622),(1817,1080963428250927248),(1820,9335174031210079535255),(1821,9335174031211019157671),(1823,126456455119022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1314553 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37e3f7858f1019 0x2a2068caeb01a1 0x144c47840a9835e 0x6bc6378b93006e) (w 0x272c4ec88e9047e 0x6d436c86dd03e2 0x20f45ce8b811c12 0x2384451802702fe)) (q (w 0x13400f8d450046 0x53470440e3850a 0xba441e8b9d1702 0x3ae451831b02fe) (w 0xa140758e3301c5 0x13400f802311c2 0x13400f8d4500d2 0x7c01188e1030e))) (q (q (w 0x61c470404d809a 0x1a602688eb0d46 0x38e367869f1975 0x3ee18782750635) (w 0xa1400f80eb11c1 0xb0c16081b903b6 0x3ae02686a300d2 0x7c032cd4500c9)) (q (w 0x3bc03481af0372 0x5345a040fd81d6 0xc44451883d173a 0x2d2c0ef831b05d2) (w 0x3f415f8c6f050a 0x23ac0d180eb01de 0x76c07b831a81d7 0x23c207bc1a10346)))) (q (q (q (w 0x5fc451883d0166 0xb0c15f828501de 0x3ac02681bd01ee 0x3f610c88ea81d7) (w 0x3fe00f8a8906e5 0x3ae02680eb0ddd 0x2ca081c6ef0099 0xafc161828501de)) (q (w 0x23a45c989c48227 0x6d446581f11862 0xc3c5ce8b810636 0x23846ab8d4502fe) (w 0x1a400f8a851146 0x23ac351810301d6 0x190c70b4069809a 0x31c408ccc6d1aae))) (q (q (w 0x1a608180eb00d2 0x37ec15f837116f5 0x3f2075c2971636 0xd62026c04d00d2) (w 0x382436c89cb043e 0x22d4404884f011e 0x28b40bf81870d32 0x3f634c888080d3)) (q (w 0x311467641039976 0x48e1608bbf0066 0x1adc06fce0901bd 0x251a096c23f0e02) (w 0x37c271413580aa 0x494088413b82e2 0x4f64c78d5a8223 0x4f4098876508ed))))) (q (q (q (q (w 0x316c3ef413d880a 0x1e1209ec13d102a 0x2f420b413f8082 0x181c34b8707185e) (w 0xaa45d98d57027e 0xb541428c8305d2 0x2f2c12d825d04be 0x238c4748e2503e2)) (q (w 0x272c5ce87f9009a 0x382436e89d90db2 0x2e04451817f107a 0x2f646f801f030e) (w 0x2ecc34785bf1aad 0x12f416a8c8305d2 0x276471280bd04b6 0x382436c86dd1396))) (q (q (w 0x5fc41e8b9d1702 0x2ed447481f1030e 0x2f6451801f009a 0x2efa09fc69911dd) (w 0x29cc14288e904f2 0x382436c89cb0a26 0x20f45438b9d1702 0x23c42d5818702fe)) (q (w 0x22ec00f804d017a 0x8a05ec8a311ca 0x7c05e88e100d6 0x18c5b440bd809a) (w 0x13462e80bc80c7 0x1b6456c88ec809b 0x206c59986990ae2 0x61417484a311de)))) (q (q (q (w 0xadc478883d17b2 0x320c0bf831b0562 0x228c26c88df0262 0x13d402d40bd809a) (w 0x13434a8365009a 0xc5c5db889e8297 0x13d40bf8b331702 0x2ecc0c28187003e)) (q (w 0x2f40a58d570492 0x16c45188bb0bb2 0x13bc5b640bd809a 0x4fc56c414b80b6) (w 0x128c47680cb17ca 0x52c478856505e2 0x1b6447489cb1442 0x5fc41e8e091af2))) (q (q (w 0x7c3fc8d571702 0x9c413b828104fa 0x237c09880bd04b6 0x13402d84d91146) (w 0xc240bd8a70817b 0x4fe330801e8197 0x2f400b8035010a 0x2e4c0e6404d809a)) (q (w 0x320c14980130dc2 0x9c67f8118817b 0xa463888e10d46 0x4fc02682fd0026) (w 0x238435188ea8233 0xffc05041198232 0x53618d8e3f19c6 0x4fe08c81bd027d)))))) (q (q (q (q (q (w 0x7400ac015057d 0x189c532813f19de 0x46602680130232 0x33bc04b80070029) (w 0x1bbc013400794ca 0x5c0268007002b 0x5c00a40978232 0xbc15f40158232)) (q (w 0x255c2978dbe802f 0x7c60f8064805f 0x4640c38185012e 0x13400a8017035e) (w 0x23840358190802b 0xf4443c8d2f10be 0x346c34a8c2f15fe 0x10400e82c101de))) (q (q (w 0x5c4fd844914ca 0x19602680151652 0x19434b84f30025 0x54594801713f6) (w 0x285c3704065809a 0x33b403082f7176a 0x346c16080650e6e 0x10400b8b29003a)) (q (w 0x18600a804d14ca 0x184013806b0029 0xc043e1814680cb 0x28146aa80ad19d2) (w 0x333c5cc85b11766 0xfba035cb2905fa 0x16aa04bc2f701fa 0x1ac07ec8f100c2)))) (q (q (q (w 0x21b4026806502fe 0x33a46e04065802a 0x3f417e8bb3140a 0x540268b2900ca) (w 0x9c462180fc80cb 0x19600a804d00ca 0x20bc481808f16f9 0x1b82035c9491016)) (q (w 0x2ecc6ab82df0296 0x13400a82fd0ade 0xe6c6ab408f80ca 0x3f602688e51176) (w 0x12ac41e8ce11035 0x23bc4768cef02fe 0x23c426c88df00c2 0x1940268013011e))) (q (q (w 0x206c5c08a32811f 0x9240c28187003e 0x237c202808f01fa 0x136445d88ed11de) (w 0x18402680650026 0x9f466a82be80cb 0x8a4300408f8d2a 0x9dc17c84f51336)) (q (w 0x1a54009808f01fa 0x134032829d002a 0x1cf463f8e3e811f 0x21b462e8c2f0c3a) (w 0x19414e808f0d2e 0x56026801500c2 0xc142df80dd0d1d 0x18b2026c29d0e7a))))) (q (q (q (q (w 0x282a030c7b9044e 0x35cc57f40658332 0x443dc80d900c2 0x158c5df4061932a) (w 0x2c5c2178c0e811f 0x24451d40d98e9e 0x5cc24740dd8692 0x146c52e40fd9992)) (q (w 0x1960328b468233 0x2fca09fc3fb162d 0x130c3a741478ba2 0x57619e843e82b7) (w 0x41a0afc3b50951 0xbf404b410789b2 0x58e61687ac812f 0x23a0b3c335075d))) (q (q (w 0x3d40db408f8ab2 0x5ce2e785a482db 0x1522056cbc30159 0x144432c417d89b2) (w 0x6461dd835c831b 0x5720cac52d0b29 0xcf40b3415d8662 0x6662e5858a82cf)) (q (w 0x7a0cfc6a30a89 0x136426341a584e2 0xe09880028353 0x373a098c4d91831) (w 0x136462441ab897a 0x1c3c1fd8532836f 0x21042808349097a 0x47c4248a59109a)))) (q (q (q (w 0x131406c868c8387 0x4fc29941cf8622 0x22b428084bd0692 0x4fe45988af114e) (w 0x2e48784bd0015 0x2742ab81250385 0x17bc053801f03e2 0x21b400a84fd0632)) (q (w 0x70e18589e10ade 0x16740e1831f1211 0x10ac3468689083a 0x2c5c06c8c0f07f6) (w 0x56c09f81cf0bb2 0x70e00a802710da 0x1ff40d7809312b1 0x21c30283eb08be))) (q (q (w 0xd2413f8561003e 0x85c0a489f50632 0x1a1c48388c31212 0x540e184c1097a) (w 0xc2c2b7886d004e 0x1ff20e8c15b0016 0xa0400f80870222 0x210418d8a1704b6)) (q (w 0x74400581c3097a 0x21b40ad813f039e 0x209a088c015004e 0x1d6c0c2898f058a) (w 0xd2458b83fb0882 0x242c4968849097a 0x56c436813f0222 0x1e32088c015039e))))))) (q (q (q (q (q (q (w 0x176408885a7063e 0x2c0c283fb10da 0x167420e80270d42 0x2c5c0d480d90d12) (w 0x12f400a865102b6 0x88c3ab84408017 0x28cc41241118692 0x2c32986550222)) (q (w 0x17bc053801f18ea 0x1a2427e830b0632 0x6a406c842b0d1a 0x27842b7886d004e) (w 0x56c25e8b1707f6 0x2aac0c280150ca2 0x2e32884bd01b2 0xc7c32986550a85))) (q (q (w 0x85c344841d0b3a 0x176448580d9181e 0x28b40ad89090692 0xefa053c6a1121e) (w 0x6fc07e860506f2 0xafc160811f0ac2 0xc3c18c82d50292 0x1ae400a868f05d2)) (q (w 0x3663ab89bf0eb6 0x1a0c07ecbb30291 0x47c16a41118b7e 0x1d6c06c86b90556) (w 0x3bc0df8193088e 0xc3c0a482bf0582 0x185c088868f05d2 0xd241fd88c3120e)))) (q (q (q (w 0x317400a886d1212 0x3184077804481b3 0x2e8422084470892 0xb4407681490e2e) (w 0xba4188830f0682 0x18743468c25050a 0x104c62e808701b2 0x241c053840f03b2)) (q (w 0xd241fd88a71186 0x1da400a86a11212 0x21b40138a2d176a 0x1cc0958840808b) (w 0x229c17483110b3a 0x1ce555868d0d12 0xb5438b86b70d75 0x229c04388410256))) (q (q (w 0x1a3c3af82e90622 0x76408d80730222 0x3174617890b111a 0x9c00a8697176a) (w 0x1ce479805b0c4e 0x1d740958aa31981 0x524453884104fe 0xba418582fd0622)) (q (w 0x732053c90b002a 0xc6c54f80d9942e 0x85c0538bb30292 0x1d3c2b7890f0332) (w 0x9c47980730a16 0x1ce02d886d0c4e 0x16f43bc80d90635 0x29e436868f0d1a))))) (q (q (q (q (w 0xbf40ad8045162d 0x3660428a61014e 0x36420980450209 0xc4417e886d0ed2) (w 0x2ed40428a61014e 0x359a022c08514c2 0xc2c00f868d0046 0x29e0138053006a)) (q (w 0x1bc3134045808a 0x10a022c045145a 0x16c02980350196 0x1a8403940438c4e) (w 0x11402180a714c2 0x11602d8c5c8087 0x1ae41208b4f18a1 0x1d0463e406f93de))) (q (q (w 0x24cc18d82e900de 0x2ed449d886d0eba 0x226c5578027116a 0x244400a8809008a) (w 0x1674590406f80b6 0x25142808c53039a 0x32ec37d81d90f1e 0xc6413b827d047a)) (q (w 0x24cc557806f04b6 0x9c45a875d1136 0x1145da87691276 0x1be02d886d0c4e) (w 0x6c4360870504c9 0xb5c12082a905de 0x1b744e589d905aa 0x27470481b50db2)))) (q (q (q (w 0x2ac0bd884f024a 0x22d45da875d00de 0x1764492887b002a 0x16c013886d1266) (w 0x132037c0451136 0xbf43c28be30ed2 0x5842418468809b 0x2db42d885410b22)) (q (w 0x1b84180850b0b96 0x13465d8ce900b2 0x11403782fd1766 0x249c02d862710da) (w 0x20c44d406f91b2 0x2504530810b004e 0x207a037c91100de 0x7c00d8023009e))) (q (q (w 0x545308027006a 0x314c2ce8a66809f 0x243c37d85010f1e 0x21c48581d9047a) (w 0x24241678bb50ed2 0x96c18581a310da 0x320c14087fd0126 0x11400f80150c4e)) (q (w 0x16c013806f0d42 0x120c0cc4073809e 0x16c40b3850b0b22 0x1b8418080590b96) (w 0x68c03988a70526 0x11443686270086 0x1bc02d80270d42 0x13407e4073809e)))))) (q (q (q (q (q (w 0x1a84436862705fa 0x1bc027805b004e 0x25ec0a4408380e6 0x1bc01386a100e6) (w 0x1ce027805b0c4e 0x29e479811b0761 0x207c1be818d0a49 0x26741e085010252)) (q (w 0x270c077890f05aa 0x272c3668ac70d6e 0x1bf438082c10c3a 0xb412082850df6) (w 0x78c3fe81af0126 0x18141e3836f07d6 0x29c26089f50ac2 0xc4402586851082))) (q (q (w 0x1cc5d9827d05d2 0x229c3b480871216 0x11400f8083176a 0x230448388651186) (w 0x189c43686a11212 0x1254027805b004e 0xb600a806f0086 0x27470481251625)) (q (w 0x1a64156882e8087 0x9c022c185030e 0x13e01684bd09b2 0x1be13e85610c09) (w 0x23741a08537009d 0x12ec25c86991256 0x136401384bd0b46 0x12c037404f805a)))) (q (q (q (w 0x2ca4081404b87de 0xfb4370804b1766 0x12ec25c89270682 0x12f42d1804f11b2) (w 0x12e01684d9004e 0x22d454482f10085 0x13c4a4884f0096 0x12f425f8015003e)) (q (w 0x12f42d18c5d005a 0x2ed401684d9004e 0x136401384bd0b46 0x129c4344043805a) (w 0x24cc04883490bfa 0x10c00a886d0097 0x9c0c2882d0b46 0xb40c3880909b2))) (q (q (w 0x96c4d88a26809f 0x9c43685a280df 0x13c022802d09b2 0x13e01684d9004e) (w 0x1e04052863d00c9 0x1345d985bd19d2 0xbf426c89e110da 0x504021875f1556)) (q (w 0x136027802d020e 0x340528779162d 0x9c071811917c6 0x1d7c555802d09b2) (w 0x36026804f0086 0x298c31e807117e9 0x1963af8aab0c8e 0x340ce8d1702f9))))) (q (q (q (q (w 0x50c0a0804d00ca 0x13c4ee82fd020e 0x36021802d09b2 0x4b436c8e2d0ea9) (w 0xba404e813b01a2 0x6bc0dc868d003e 0xb0416182850ef2 0x5fc0828185002a)) (q (w 0xb40c3800d09b2 0x1caa026c04f0086 0x1de434483ad0afe 0xcc5a482bf1992) (w 0x41434b804d0202 0x614027804309b2 0xb40c3800d02fe 0x1232032c739009b))) (q (q (w 0x134032807193da 0x136016804309b2 0x1c2032c79d0001 0x1ce401684d90086) (w 0x213c09288b480e3 0x2012039cb9f0d3e 0x57a041c8090d3e 0x1da407185c503b2)) (q (w 0x1a7c07f8a3d18da 0x13c01684d9004e 0x20a431d8940810f 0x385434740a587f6) (w 0x614052869f010e 0x1b6c4f18105009a 0x19c3ac86dd13b2 0xde4664814500da)))) (q (q (q (w 0x1374032808313d6 0x13640138073002a 0x61c006804f0086 0x136038802d02fe) (w 0x1345c983490f29 0x1940398083175a 0x136401384dd002a 0xb40c3800d02fe)) (q (w 0x1365a8802c804f 0x41458b84130e9d 0x20b4025880880cf 0x21b40c2800b0097) (w 0x13c0c38027009a 0x5401684d90086 0x11041a488248017 0x1b6c4f1804b0c76))) (q (q (w 0x7c224809d0276 0x2c2aa8c5d036e 0x1343b4806707f6 0x61c006802710da) (w 0x278400a818502fe 0xb426c804f13ba 0x5fc183400b8086 0x23e407a80dc801b)) (q (w 0x1fba013c81d0ff6 0x32021c7ed0efe 0x1a4c572898f024e 0x20745fe87fa8097) (w 0x364a6800c809b 0x54026804b0085 0x61c0bf81850016 0x71c0b94043805a)))))))) (q (q (q (q (q (q (q (w 0x240407a87aa8097 0x20b442788091276 0x178c2da80451292 0x5fc0c2800b002a) (w 0x13d41388601030e 0x10c2d18695005a 0x10140bc8054809f 0x40c0b5831b07f6)) (q (w 0x3d409380910692 0x202449989010492 0x23644a4882d109e 0x6140058015008a) (w 0x9c4016818702fe 0x54402780430b46 0x13e02185a304e2 0x11b403586991511))) (q (q (w 0x95470f820d026a 0x6bc29680ef0e1a 0x25c1588a390582 0x180c23081030636) (w 0x168c0c381850016 0x27401684f50d2a 0x54021804f003e 0x6bc531806880ab)) (q (w 0x3d43598d5d03ca 0x5434c882d1012 0x7c0168187030a 0x3572033c043009e) (w 0x1ac07a81351966 0x9f46b18067105e 0x614005801504b6 0xb427a84df030e)))) (q (q (q (w 0x13c00f86950b46 0x6cc0c840678086 0x5ac41d8ac7080a 0x49c2fe83490db6) (w 0x24cc48080f51522 0x2494416884f1012 0x14f402288d710f6 0x2c033860300aa)) (q (w 0x168c0c3817f030a 0x27401684f50d2a 0x54021804f003e 0x2404541893a80ab) (w 0x22da033c949109e 0x24f409a8aa71336 0x19c34c890300d6 0x4ea033ca210f1e))) (q (q (w 0x19c36c816f07be 0x167411485b50462 0x27402a82770c02 0x1a5427a804f003e) (w 0x5fc0c2800b002a 0x10c2d1802d030e 0x33dc583893a809f 0x252442788091202)) (q (w 0x128424f872480ab 0x1a645da805480cf 0x2c02785a302fe 0x5401681870086) (w 0x2524436804480ab 0x10c2d1804f00aa 0xc4564045805a 0x1b643c789cb125a))))) (q (q (q (q (w 0x215a001c6dd13b2 0xd241bf88270b4e 0x2bfc00f800319ae 0x1a5c61785cf0b9a) (w 0x1b744df8127002a 0x21b41e44003929a 0xc415845b01ea 0x253436d89e307f6)) (q (w 0xdfc51988268007 0x1b64510800308f6 0xe00a8127129a 0x1a5c43485cd1bd9) (w 0x13e00a880d08b6 0x1a5c43485cd0879 0x13c001881d08b6 0x86c1d04003802a))) (q (q (w 0x1e6c191857b0aea 0xf3405787250ef6 0x30c0ab404f93d6 0x1d9c35380770966) (w 0x218438e8a031be2 0x29ea02ac8f5117a 0xb1c02a80050802 0x13c1c1837d15ae)) (q (w 0x23d445e88610d3e 0x1622d80f5161e 0x47c1d987c51149 0x1b443c786cd000a) (w 0xd241a586d90db6 0x28cc4348171068a 0x23ec47f845b01ea 0x5440e883f0ff6)))) (q (q (q (w 0x5fc0c2800b09ba 0x114337802d030e 0x277c02783e4800b 0xdfc59a81150942) (w 0x1b643c78a210da2 0x49c18e86db0d9a 0x15617e899a809f 0x7bc00f81a50095)) (q (w 0x1ab40f28055115e 0x15ac1e6898700ea 0x200c49c892d06f6 0xd2c027886f1232) (w 0x21a41fe83450692 0x5422d80f50c76 0x278c36e869f0cde 0x275a025c1270db6))) (q (q (w 0x15dc356801f034a 0x261c501882500ea 0xf4c1a4834b080e 0x20ec23d84a1093e) (w 0x1fb41bf8b3513d6 0x12c40788271042 0x1b643c78a210dba 0x137400a8127063a)) (q (w 0x1400684f50d2a 0x5fc0c380450006 0x54016800b030a 0x1d9c25b863e8007) (w 0xf344c3871d025e 0x21a42b58beb068a 0x116c07a837f07fa 0x1fbc40688491466)))))) (q (q (q (q (q (w 0xc41c88311086 0x1b6c36e89e3137e 0x61426e8015001a 0x19bc016818702fe) (w 0x24da001c005008a 0x20a4425800104d2 0x137400a80050006 0x1a7c016817f030a)) (q (w 0x116c07a856a8007 0x20c414891d10e6 0x43c6e140058d3e 0x13bc27a814b0cea) (w 0x172c2d88c93176a 0x541e08379000a 0xb40c381850016 0x4843474005808a))) (q (q (w 0x364c2e585b10632 0x137400a83c700ca 0x12e022802d030e 0x1d044c7894d060d) (w 0xb40bf8015000a 0x14e46c940058096 0x9c27a814b1432 0x116c2e585b10d2e)) (q (w 0x23dc40e88fd11fe 0x2c00a8003000a 0x1140168187030a 0x17449b40038d3e) (w 0x1bd2000cdcb0002 0x370a002c00b000a 0x142c5b68bb50a12 0x324c4d4819906be)))) (q (q (q (w 0x142e585b109da 0x114005802d0c12 0x2042002c0030c0e 0x9e24e81bb02da) (w 0xb0415f8a49003d 0x320c54f8a1704b6 0x294c22f404b8616 0x9c5d9827d05fa)) (q (w 0x13bc27a856f0096 0x5fc0c2800b0d2a 0xc3038045005a 0x35bc21e83c28097) (w 0x209c0b688fa809f 0xecc1f482d503e2 0x11245e083130b3a 0x117a02ac60709fa))) (q (q (w 0x154343860503ba 0x1e3c4df804f078e 0x4ec36c86dd1396 0x5fc0c2800b002a) (w 0x12c436802d030e 0x9fc00f82e904fa 0x181c0228bb305fa 0x23ea02ac0050006)) (q (w 0x276427d813d1362 0x17600f813b0dba 0xaf422480ef08f9 0x17424a8a9f09fa) (w 0x8fc02781af078e 0x1b744f189d9137e 0x7c370813b0db6 0xc2c6418a1704b6))))) (q (q (q (q (w 0x15bc4368055004e 0x5fc0c2800b002a 0x181c022802d030e 0xe02580050006) (w 0x1400180010de9 0x2c26e80150d3e 0x293a000c02d02fe 0x6e4077801f04c2)) (q (w 0xa1415f82c1035e 0xbf470a88b50bb6 0x61c404804505d2 0x213c4a686d91396) (w 0x2c480802d02fe 0x179a001c0011282 0x1a3c3ca85210b3a 0x7c1bb8967047e))) (q (q (w 0x96c1a1826b03be 0x5a426781cc800b 0x61c54282831c02 0x358a013c045005a) (w 0x31c413384ef1576 0x2dc01c8005004e 0x2364493831b04b6 0x1b744ec86c50d6a)) (q (w 0x1dcc26e8065129a 0x1bc40938aed06f2 0x240400a8941069a 0x213c0c388090016) (w 0x114016817f0002 0xa2c06640058006 0x19c4bb819b01e2 0x4e46f3849f02a6)))) (q (q (q (w 0x8401f803d00ee 0xc6c12d80b7016a 0x1dcc0018005128a 0x544a0806515da) (w 0x249443d88d709ba 0x61c4048185105a 0x1b1436c8a21024e 0x5fc427894d0dba)) (q (w 0x2c0008901005a 0x27ac1e980668007 0x16093837f0c7e 0x13bc0a583b90d1d) (w 0x36ec49d85cb0d2e 0xc2ec86e7000a 0x24044a686d914fa 0x235c492884f1012))) (q (q (w 0x2c26e80150002 0x19bc016818702fe 0x26840064001808a 0x13400a802d0002) (w 0x40c381850016 0x17a000c015005a 0x320c5f08257038e 0x20c2e7827114ae)) (q (w 0x2443f987ff0086 0x1140008089013a 0x60168015030e 0x23e2001c0911499) (w 0x163fd88fd0a96 0x8fc4e281af002d 0xc6c00f825b006e 0x69c000830f18da))))))) (q (q (q (q (q (q (w 0x594489400b8342 0x5c1618c6f1c72 0x148c29384ff035e 0x1e1c5c2854b0bbe) (w 0x1a8c23789f10e82 0x69c00a83490d36 0xf642fe400d8002 0x6140c3882f1016)) (q (w 0x1a6c35180151226 0x1d7c25e8ca68043 0x270c4e28b85000a 0xc6c4658701006e) (w 0x3ec1878c6d0016 0x69c0d0800d0042 0x147c3518001002a 0x7746218c6e800b))) (q (q (w 0x19ac5038a4d03be 0x1fb44348449092e 0x40c2801507b2 0x804141400b830e) (w 0xbf42408d1b03b6 0x194458580171886 0x17f4526400d8002 0x400a8d1f1022)) (q (w 0xec00040278a3e 0x1124222402d8346 0xb0c63780ef140e 0x178411f40398002) (w 0x6bc0dc8527003e 0x3401381a30072 0x1cec4f789e3158e 0x61c0058b850e82)))) (q (q (q (w 0x2e00a8349030a 0x1a5c0ed824b0505 0x9e00080171886 0x8fa01dcd1f0291) (w 0x6bc0dc801f1296 0x27bc4f180270072 0x329c5c287410e76 0x68c04280150692)) (q (w 0x4351851f0076 0x11246eb8c768073 0x9ec0c08c43032e 0x2c01d81a30072) (w 0x147c3518001002a 0x1600280210017 0x1c94166844f0219 0x1afc0cd80e50e16))) (q (q (w 0x8603b807914f6 0x37140a380c7003d 0x324338855b0382 0xf401082a51102) (w 0xd2c1a280b7016a 0x1b742e186cd0d8a 0x5c41ec862f0db6 0x20bc0c3880b01ea)) (q (w 0x24a446e8935030a 0x5448988db10fe 0x1a6c35180010ca2 0x332447c4039800a) (w 0x112427b855b0ad6 0x1c345038b4b028a 0xb0c6378175053e 0x43288015057e))))) (q (q (q (q (w 0xfe0dc801e8077 0x10e0d78ceb047e 0xde46648d6f11f1 0x57440083d90782) (w 0x3c3b184f70ab6 0x18d45038b4b028a 0x5d414f870d0202 0x10c15f82c318de)) (q (w 0x3436e89d9137e 0x2c2c00a81710312 0x2007c0010ca2 0x98401f40438b0e) (w 0x3d41bc800f0076 0x21ac41283d915da 0x10c400891514b2 0x3e0068189002a))) (q (q (w 0x10a01dcd650001 0x6140428909004e 0x3e01d86a3001e 0x9ec4848c430085) (w 0x1a8c01d800f030e 0x2e4c3c58690801f 0x604042843108d6 0x2e4a013c001030e)) (q (w 0x13fc28681d708ce 0xa1414b853b1b1e 0x34e407787db147e 0x2a146508c8d0baa) (w 0x347c2ac8449004e 0x190c2a784970616 0x1944585800f0346 0xb2007c6a30002)))) (q (q (q (w 0x3c01c40278086 0x8fa016c005029e 0x2acc0d7811f136e 0x62201cc001002e) (w 0x543fe88a7133a 0x61409d40458d46 0x8fc38086b7008a 0x30c401c8c6f035e)) (q (w 0x7c465825b044a 0x3ec1878c6d0636 0xb40d081a7029e 0x3424086402d8002) (w 0xb4c14382a70d62 0x39c07a812505d6 0x98c0d783688073 0x8401c88b7002e))) (q (q (w 0x2d401e807900ea 0x1b3436289d9016e 0x1b741a583451396 0x5c42e186d90db6) (w 0x202c07a83d90c5e 0x24d40c28187105e 0x236c43f892911ba 0x54002802d1226)) (q (w 0x1a8c00086511616 0x30c46d340058d36 0x69c636822d003e 0x175a010c25b0002) (w 0x1a5c0ae821304a2 0x2f643b180090062 0x35c31a809902b2 0x2c2c15f82c318de)))))) (q (q (q (q (q (w 0x320c01d80430ca2 0xb6000831b061e 0x54636809d003d 0xb45c0803e8073) (w 0x184a01fc027030e 0x2a7a022c913030e 0x125c68f8d3909ee 0xfc5c08003003e)) (q (w 0xe0008015030e 0xfe3b4896b04fd 0x9bc64181510076 0x22343fe8c710302) (w 0x400a809d0122 0x4021803e8097 0xc042804a807f 0x1a8c00a80450072))) (q (q (w 0x34bc05e404b8d36 0x218c3168631092e 0x76c2408ce91a36 0x11462182fd0072) (w 0x1a6c002804b002e 0x194458580150d46 0x3400140058002 0x243401c8185030e)) (q (w 0x14c40498804801b 0xa4621801f017a 0x24400a4039802a 0x320c01f803a808b) (w 0x27400f8c7104de 0x11440280fb0302 0x3426e80850072 0x384161400d802a)))) (q (q (q (w 0x1da45038b4b0f46 0xec021827f0372 0xe60008c6d18e2 0x25ac2be84310b75) (w 0x31bc31a86970bae 0x5201fc0430002 0x77433584491346 0xe40068829007e)) (q (w 0xec021892f010a 0x2adc4e440458002 0x1140c08b9f100a 0x5401d8043125e) (w 0x116002890d029e 0xc3c18d8e2f0041 0x14458800d008a 0x38346ff88fc808b))) (q (q (w 0x347c1b88b931b1e 0x190c2a784970616 0x243404280450346 0x43288b0b002a) (w 0x14006866f11a2 0xf403b86c8808b 0xec05b80b5054a 0x8618d802104b6)) (q (w 0x84187830b0075 0xf65c2892e8043 0x27644df80210086 0x20a440286dd0d8a) (w 0x61c04586e5004a 0x5402284dd030a 0x21cc48e80010ca2 0x86002800d0cde))))) (q (q (q (q (w 0x20a40b8818f02dd 0x194448686a5030a 0x1adc3378873119e 0xa400f823f0e02) (w 0x140068017035e 0x40108c4304b6 0x218c70c8dbc808b 0x1adc02284dd017a)) (q (w 0x96c0ed823f0e02 0xa462181af003e 0x40068021002e 0xbc34b400d800a) (w 0x372c160899509b2 0x5c40b7801701de 0x201404880010116 0x2c2010c015030e))) (q (q (w 0x124c6de842313f6 0x372c00b84d91992 0x1944585811f173e 0x26fc1e083790002) (w 0x2440a780210dba 0x540de8187100a 0x140068e23004a 0x1b3c5c289ae808b)) (q (w 0x96c02b831b05ee 0xa40d7801f047e 0xa60008015002e 0x1ce42b5848b11f9) (w 0x13dc2798d2f01aa 0x247400080150892 0x3bc0c3880510e6 0x2d40468c088097)))) (q (q (q (w 0xa3412d892f016e 0x62c09a831b038e 0xec15289fb056e 0x20a4439891d119e) (w 0x19a407b86c5030a 0xb0408980330096 0xa44588359050a 0x250c36c89cb13b2)) (q (w 0x1b744df83c106f2 0x2014048814f0042 0x388c0128015030e 0x4002800d037a) (w 0x96c1338368809b 0x540e3803c809f 0x65201ece23004a 0x7c5df8e270a5e))) (q (q (w 0x13c18d8231007a 0xcc025866b009a 0x3dc14281e50582 0x44c1ac82d5035e) (w 0x11401488b105e2 0x27644df83c106f2 0x8436c86dd1396 0x61c01288050122)) (q (w 0x340de89431c46 0x140a78001002a 0x214434d884a800b 0x190c6468a84801b) (w 0x2c42340258002 0x1fbc048803b0382 0x5fc4288025002a 0x2e0c3869b000a))))))))) (q (q (q (q (q (q (q (w 0x7c12d80f51ab9 0x2c1878c6d0636 0x6140bf880d10a2 0x1a6c0d78005002a) (w 0x144361807c8017 0x270c05a83c1073a 0xa607980f10d8e 0x13c00f80bf0e02)) (q (w 0x76c01d8215055e 0x207c18d809104b6 0x5dc18887fd194e 0x2194420817b004a) (w 0x1a8c00581bd1182 0x2e0d78005002a 0x7c38080291ab9 0xec10a82af009e))) (q (q (w 0xc4418d825b03b6 0x6f41eb8091004a 0x5fc4148805121a 0x233c439817702f6) (w 0x540d7800b1096 0x232c618400b800a 0x31b407d8c6f0636 0x5c0d381a1061e)) (q (w 0x45c01f40258002 0xb0c637803b140e 0xa60008017004a 0x1124420819f1095) (w 0x5401484970196 0x2c0de8085000a 0x175433f403d8002 0x125c68f82970fb6)))) (q (q (q (w 0x416182bf0346 0xf46388039007f 0x2c00b8085037a 0xd24007403d8002) (w 0x1fbc00183d904b2 0x5fc01281871096 0x3bc00b8005002a 0xf4000800b0586)) (q (w 0xc0bf800c8007 0x24d2001c005007a 0x2b92002c8470166 0x1164005c80114b2) (w 0x540bf81870006 0x2b943f6400d8892 0x185c08283b301ea 0xb0c4ab8c3f053e))) (q (q (w 0x13cc00680ef0582 0x40c2800309ee 0x3600a817f030e 0x1641280f50009) (w 0x18c35b8125060d 0xba40bf8015133e 0x37c0d68004801f 0x31042cc83791702)) (q (w 0x7c2eb808f050a 0xc6c112822d04ce 0x159c01d8697001e 0x61400180eb023a) (w 0x43358669002a 0x16006818702fe 0x26040778c8f01f1 0x2cbc16081af0d6e))))) (q (q (q (q (w 0x80c15a865d133e 0x14f433480150006 0xb0a007c0010cd6 0x260429381af019e) (w 0xd244cf8b2f0d6e 0x2c26c817f002a 0x61c001800f000a 0x19ac29e801502fe)) (q (w 0x2c92002c001001a 0x22b404884e30f4e 0x61400a80050fea 0xbc40314005830e) (w 0x22c44a18b9f0017 0xc002800d9096 0xc006400582fe 0x145400f400d82fe))) (q (q (w 0x38240d781c70dba 0x3e00a80910226 0x7c562825b02a1 0x212436e834f0d6a) (w 0xf640bf800f060e 0x4c400f400f802a 0x3d41a680c71206 0x2144417893d0c5e)) (q (w 0x61c0c2800f11ba 0x2ad2007c01502fe 0xe946ca403d9b06 0x4b429e81af028e) (w 0xf400f82610cb6 0x6140018091001e 0x140bf81870002 0x3e00a800d07b2)))) (q (q (q (w 0x2e4c36e8d0d115d 0x14f433584f30276 0x614001801f0cb6 0x22dc1ec817f030e) (w 0x400688a10c5e 0xf400a8091000a 0x14001800f0122 0x4940054005802a)) (q (w 0x143f787f51016 0x160bf81870006 0x6143f6800317f5 0x5c0e387f31702) (w 0x2e0c38001000a 0x62c6988a090075 0x704333866b0866 0x360008017038e))) (q (q (w 0x1adc3cf8b8d0041 0xc11f87010df2 0x14f400581af02fe 0x71c00f8b81001a) (w 0x61c0008005002e 0xbdc01d400b802a 0x2a006c0570636 0x5c0e0800d04b6)) (q (w 0x532005c001000a 0x2c0028001000e 0x860308696801f 0x19ac16084f31a5e) (w 0x346c00e895303ba 0xc6417c82f7001a 0x1400b800b001e 0x1600086511616)))))) (q (q (q (q (q (w 0x61c5c080031b05 0xc3c01d81b9003e 0x310c0168c830636 0x28c425a400b800a) (w 0xb04447843901b6 0x13cc5c080d10016 0x19ac0df801f08ca 0x6bc71d81dd0372)) (q (w 0xc3c0c3802d0076 0x2c2c18d8c831886 0x5fc0c280030ca2 0x2712005c001000a) (w 0x9c68f803b18da 0x1a3a007c001006e 0x8b45598b790356 0x190c01d8e0118da))) (q (q (w 0x5c17e8c3f03b6 0x1944585800b001e 0x2e000800502fe 0x13bc27b8c850d2d) (w 0x71c0c388cb0d1e 0x400b82fd03b6 0x371a016c00b000a 0x7c12d8003030e)) (q (w 0x9466f4037835e 0x140168027006e 0xfc5ec8b92804b 0x31b40e3803b0c86) (w 0x40168027004a 0xea012c00b000a 0x320c621830f0086 0x1400580250636)))) (q (q (q (w 0x1ff44a58b30800b 0x229c023899e8017 0xc00f80231082 0x310c18d80050622) (w 0x310c00c8039002a 0x9600280011906 0xd4638803f0075 0x9c0028c6d038e)) (q (w 0x11d2013c025001e 0x1aec36e86b51446 0x153c18585591b1e 0x43288b0b0c86) (w 0x243400a8025001e 0x7c01188a71186 0xb60028003004e 0x2e4c01480a91215))) (q (q (w 0x8c453802d0032 0x40078027003e 0x9412d80050006 0xc011802a801f) (w 0x125408f82fd1336 0x50c01d822d0ebe 0x92c05e8e011566 0x2c2c00280130d2e)) (q (w 0x400b81db0ca2 0x222a013c00f004a 0x22343f98895082a 0xc00a8143004e) (w 0x1d7c5c9849501f6 0x3804559803b045a 0x4c34b824b017a 0x76c3288b0b000a))))) (q (q (q (q (w 0x3c0008025002e 0x1ea400181c90306 0x1a5c12580bd1c02 0x194458580050026) (w 0x94000801703b6 0xd8a013c00f05fa 0x175c1de80ad0906 0x266c116875f004e)) (q (w 0x2f4700803b1566 0x4c0ed86970496 0x94007801705fa 0x1400086511616) (w 0x21040bd800a801f 0x229c648862913b2 0x69c0d0895300b2 0x8c489890d002a))) (q (q (w 0xc002800f003e 0x255a012c001035e 0x43288bbf045e 0x354c3fe4027801e) (w 0x84453831702f6 0x254c00c831b10ce 0x9c0d181db037e 0x8c0008015004a)) (q (w 0xc002800f003e 0x1da42c48a7e8043 0x1ce420986970582 0x6fc4a98867053e) (w 0x30fc00780810346 0x2102012c0050002 0x272c005817b06b2 0x229c6488b7513b2)))) (q (q (q (w 0x2efc14280a1004f 0x6bc01088f3004a 0x244c48680150002 0x14007801f0046) (w 0x3bc5ca40218006 0x7c00a80210586 0xd3c14740218006 0x32c00c8b931216)) (q (w 0x3bc04e80e91082 0x5c1618285114e 0x24340008015057e 0xc00f80231226) (w 0x96010800f000a 0x54142829b004d 0x7c0118913121a 0x6bc00780050006))) (q (q (w 0xb040778456804f 0x940e48867004e 0xc00f80230042 0xd46384021800a) (w 0x199a012c021000a 0x9fc15a865d0212 0xd460c800f0406 0x5c15f8021000a)) (q (w 0x2f5c18d40278002 0xc40128bcf0053 0x3ac00b86511616 0x1401a8c19004e) (w 0xa2012c0010042 0x30d2014c001002e 0x5ec398402b84ce 0xac0148c230146))))))) (q (q (q (q (q (q (w 0x1cb43a483d50b3e 0x316443389cf10b2 0x9c075802518e2 0xafc00b82c301ae) (w 0x30640078001002a 0x960108005006a 0xf54013c59f1845 0x1cb43a488590e62)) (q (w 0x33bc1e88867139e 0x54075803b055e 0x7140dc800f0002 0xd460c8769004a) (w 0x30fa014c021000a 0x306401489530172 0x940108005006a 0xd46388001001e))) (q (q (w 0x152a010c0050042 0x242404880258a56 0x14001890d0ffa 0x3d44124029802a) (w 0x211c001817714be 0x940078935004e 0x2440018029156e 0x944964027802a)) (q (w 0x540488003004e 0xa4011801f18e2 0x270449740258006 0x5455b8091004a) (w 0x25f2012c0030052 0x200c0008b53071e 0x20140018029156e 0x7c638800f1016)))) (q (q (q (w 0x9400180290046 0x105433e88ae804b 0x22dc00188a50936 0x1332013c015001e) (w 0x286c335879f0a7a 0x5443e8ba70892 0x4dc41b402b8002 0x11bc24a84ad091e)) (q (w 0x1394264876c805b 0xac1bc802d09ce 0x9c63888af0b3e 0x22c445b87f50122) (w 0x8c55b801f004a 0xc00080150052 0x960108009001e 0x6c075870d111d))) (q (q (w 0x40128053006a 0x840088009000a 0x254c2d480be8023 0x7c0c580231702) (w 0x6bc00780050006 0x40088017187e 0x6e467e803a8037 0x4400b801b19de)) (q (w 0x31447940118002 0x284c08f81430db2 0x26542eb80ef15e6 0x21044a9801d0d2e) (w 0x68c0d082e91226 0x7c0e5814d0046 0xc3288b0b002a 0x5c0108009001e))))) (q (q (q (q (w 0x40bd80050026 0x9bc006401b8022 0x400b801b0372 0xdac235401b8022) (w 0x55433580490176 0xec31b824f00fe 0x6e415b820308a2 0x143288b0b187e)) (q (w 0x27c00d8009001e 0x9bc0c0831b0042 0xc5a012c0110002 0x9451c825103fa) (w 0x9bc04f831b02f6 0x6c0088021001e 0x5ec0598840804b 0xafc161828501de))) (q (q (w 0x6844ae4027914e 0x9c0e58b790346 0x9400f80231226 0x1400180110036) (w 0x260108009001e 0x460008017004d 0xf6c00cc0191725 0x5c004825b1c66)) (q (w 0x244c008890d0002 0xc007801f0046 0x28e400c401b800a 0x6c4a583db0636) (w 0x8c48689130022 0x3c0028003003e 0x6600080170012 0x1400c80351831)))) (q (q (q (w 0x259c06040198012 0x199c33583430316 0x1c0c4e1853d0786 0xf6c00580930e02) (w 0x44a587fd194e 0x244c4868015035e 0x640e3801f0046 0x14001800f0012)) (q (w 0xa1438682c08017 0x382436c89cb06b2 0x244c00a8181013a 0x2c0bd8841114e) (w 0x71c00f80230042 0x1400780090032 0xbc16040038006 0x546ae80ef0d2e))) (q (q (w 0x71c00f8013035e 0x1f7412d8005001e 0x640e0800d0456 0xc01080010012) (w 0x262c0e686048007 0x10419a836d1366 0x2002c0010006 0x10cc2354007800e)) (q (w 0x26c08b8667000a 0x74160800702c6 0x5c5948d1b176a 0x402086511616) (w 0xa003c00300b6 0x232412a4009976a 0x2449e8b050e22 0x16c02088b7013a)))))) (q (q (q (q (w 0xba400a80070006 0x11aa005c0010636 0x45c09181a1000a 0x199c33583470866) (w 0x2c2c16080330136 0x418d80030ca2 0x229c04e8710800b 0x3e34e8022801b)) (q (w 0x14142800d1215 0xc6c1748237002a 0x1c0d7800b001e 0x16001805b0012) (w 0x26001805b1769 0x30b404a87db1951 0xb040e6807b0b9a 0x9dc13e803b0002))) (q (q (w 0x85c292400b8006 0x243c655853d1212 0xaec11782b5195e 0x1bf456380090016) (w 0x19443fe8093047e 0x96c0d78015046e 0x9dc13e803b0502 0x3600080050006)) (q (w 0x1dd429e8c811449 0x2c15d822f195e 0x8dc2ec8651127a 0x27411f86fd158e) (w 0x9dc13e803b001e 0x96c00080030082 0x2ed400a8023035e 0xc02d8005001a)))) (q (q (q (w 0x1c044e18c7c800b 0xa0403789351016 0x31bc18d86f3013a 0x22dc00a85d908be) (w 0xc020800f127a 0x9f4117400b8002 0xc000865104ee 0x1c5c35b8a12801b)) (q (w 0x3418d82e918a2 0x2449e800b001b 0xc020800f116e 0xafc1428015000e) (w 0x400282c301de 0xafc142800c8013 0x1c45382c301de 0x2e00a8009000a))) (q (q (w 0x24244d885190dfd 0x243c18d86f304b6 0xa14005845f18de 0x24c00388a7057e) (w 0x10448980110ffa 0x2400280010006 0x16c00484e1002a 0xc02d81330006)) (w 0x140698000800b 0x6 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h15 h31 h43 h55 h59 h61 h80 h91 h92 h96 h103 h107 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s1314553 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3912,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1058,(R u43 Z2068 43),(R Z2909 u128 128)⟩,⟨⟨Z281,Z4016,Z281,Z281⟩,(R u96 Z1228 96),Z2309,Z3220⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4131,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,Z1533,Z2499,Z3542⟩,⟨(R u96 (R u80 Z820 80) 96),Z1867,Z2730,Z3787⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3932,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1094 18),(R u34 Z2122 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z347 u79 79),Z4052,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1280,Z2338,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z619 15),Z4147,(R u15 Z619 15),(R u15 Z619 15)⟩,(R u34 (R u1 Z1668 1) 34),Z2604,Z3633⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),Z2756,Z3827⟩⟩,⟨⟨⟨Z173,Z3952,Z173,Z173⟩,(R (R Z1155 u31 31) u55 55),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3003⟩,⟨⟨(R u1 Z414 1),Z4085,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2361,Z3366⟩,⟨⟨Z663,Z4163,Z663,Z663⟩,(R u98 (R Z1745 u66 66) 98),Z2653,Z3688⟩,⟨(R u91 Z952 91),(R (R Z1982 u47 47) u55 55),Z2795,Z3859⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3997,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1192,Z2261,(R Z3096 u59 59)⟩,⟨⟨Z455,(R Z4105 u103 103),Z455,Z455⟩,(R (R Z1495 u95 95) u125 125),(R Z2456 u47 47),Z3467⟩,⟨(R u80 Z701 80),Z1824,Z2692,Z3737⟩,⟨(R u82 Z1012 82),Z2031,Z2877,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3916,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1065,(R u43 Z2080 43),Z2920⟩,⟨⟨Z300,(R Z4022 u103 103),Z300,Z300⟩,Z1242,(R Z2323 u125 125),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z580,Z4135,Z580,Z580⟩,(R u96 Z1538 96),Z2537,Z3560⟩,⟨(R u80 (R Z825 u79 79) 80),Z1877,Z2738,Z3794⟩⟩,⟨⟨⟨Z113,Z3936,Z113,Z113⟩,(R u82 Z1109 82),(R u34 Z2137 34),Z2969⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4057,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u18 Z1293 18),Z2343,Z3318⟩,⟨⟨Z626,Z4151,Z626,Z626⟩,(R u98 (R u65 Z1694 65) 98),(R (R Z2620 u55 55) u59 59),Z3641⟩,⟨(R u82 Z912 82),(R u98 Z1932 98),Z2767,Z3831⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3956,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1161,Z2223,Z3013⟩,⟨⟨(R u1 Z421 1),Z4092,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1414,Z2368,Z3403⟩,⟨⟨(R Z667 u79 79),Z4167,(R Z667 u79 79),(R Z667 u79 79)⟩,(R u43 Z1763 43),Z2664,Z3694⟩,⟨(R u91 Z963 91),Z2013,Z2805,Z3863⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4004,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1212,Z2269,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z472,(R Z4109 u103 103),Z472,Z472⟩,Z1500,(R (R Z2460 u16 16) u47 47),Z3493⟩,⟨(R u15 Z735 15),(R u98 Z1829 98),Z2697,Z3756⟩,⟨Z1027,Z2052,(R Z2883 u55 55),Z3891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3921,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1072,Z2097,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u15 Z309 15),Z4027,(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1259 u27 27),(R Z2327 u125 125),(R Z3229 u128 128)⟩,⟨⟨(R Z591 u16 16),Z4139,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u96 Z1542 96),(R u34 (R u18 Z2557 18) 34),Z3591⟩,⟨(R u18 (R u1 Z840 1) 18),Z1898,(R Z2747 u125 125),Z3805⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3941,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1120 82),(R u98 Z2154 98),Z2978⟩,⟨⟨Z372,Z4061,Z372,Z372⟩,(R u82 Z1319 82),Z2349,Z3327⟩,⟨⟨(R u15 Z634 15),Z4155,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u98 Z1731 98),Z2633,Z3663⟩,⟨Z924,(R u98 Z1943 98),Z2781,Z3837⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3960,(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1176 u95 95),(R u43 Z2228 43),Z3071⟩,⟨⟨(R u65 Z440 65),Z4096,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1469 u31 31) u61 61),Z2374,Z3452⟩,⟨Z681,(R (R Z1794 u103 103) u107 107),Z2673,Z3716⟩,⟨(R u18 Z973 18),Z2017,(R u127 Z2843 127),Z3874⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4008,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1217 96),Z2281,Z3192⟩,⟨⟨(R u15 Z513 15),(R Z4113 u103 103),(R u15 Z513 15),(R u15 Z513 15)⟩,Z1510,Z2466,Z3503⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z1839 98),Z2710,Z3761⟩,⟨Z1038,Z2057,Z2891,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3927,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1081 18),(R Z2114 u107 107),Z2958⟩,⟨⟨(R u15 Z317 15),Z4031,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1268,Z2331,(R u63 Z3265 63)⟩,⟨⟨(R u80 Z604 80),Z4143,(R u80 Z604 80),(R u80 Z604 80)⟩,(R u96 (R u80 Z1646 80) 96),(R u98 (R u82 Z2583 82) 98),Z3596⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),(R Z2751 u125 125),Z3813⟩⟩,⟨⟨⟨Z141,Z3947,Z141,Z141⟩,(R Z1150 u31 31),(R u98 Z2163 98),Z2995⟩,⟨⟨(R u80 Z388 80),(R Z4079 u103 103),(R u80 Z388 80),(R u80 Z388 80)⟩,(R Z1337 u92 92),Z2356,Z3339⟩,⟨⟨Z651,Z4159,Z651,Z651⟩,(R u98 Z1737 98),(R Z2645 u123 123),Z3680⟩,⟨(R u91 Z948 91),Z1955,Z2788,Z3847⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3986,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1181 u95 95),(R u43 Z2232 43),Z3089⟩,⟨⟨(R u65 Z447 65),Z4100,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1478,(R u127 Z2411 127),Z3462⟩,⟨(R Z694 u16 16),(R u34 Z1801 34),Z2681,Z3722⟩,⟨(R u18 Z985 18),Z2021,Z2859,Z3880⟩⟩,⟨⟨⟨Z262,Z4012,Z262,Z262⟩,Z1224,(R (R Z2300 u47 47) u61 61),(R Z3199 u61 61)⟩,⟨⟨(R u43 (R u15 Z525 15) 43),Z4127,(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,(R u96 Z1528 96),(R u80 Z2476 80),Z3536⟩,⟨(R u80 Z816 80),Z1852,(R (R Z2724 u55 55) u61 61),Z3765⟩,⟨Z1046,(R Z2062 u103 103),Z2901,(R Z3906 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3913,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1059,Z2070,(R Z2910 u128 128)⟩,⟨⟨Z293,Z4018,Z293,Z293⟩,Z1231,Z2311,Z3221⟩,⟨⟨Z565,Z4132,Z565,Z565⟩,Z1534,Z2512,Z3543⟩,⟨(R u80 Z821 80),Z1868,Z2732,Z3789⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3933,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1095 18),(R u34 Z2125 34),Z2965⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4053 u103 103),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1286,Z2339,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z620 15),Z4148,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3635⟩,⟨(R u82 Z907 82),(R u34 Z1918 34),Z2757,Z3828⟩⟩,⟨⟨⟨Z186,Z3953,Z186,Z186⟩,Z1156,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3004⟩,⟨⟨(R u1 Z415 1),Z4086,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2363,Z3375⟩,⟨⟨Z664,Z4164,Z664,Z664⟩,Z1746,Z2654,Z3689⟩,⟨Z953,(R (R Z1983 u47 47) u55 55),Z2799,Z3860⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3998,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1198,Z2265,Z3111⟩,⟨⟨Z459,(R Z4106 u103 103),Z459,Z459⟩,(R (R Z1496 u95 95) u125 125),(R (R Z2457 u16 16) u47 47),Z3488⟩,⟨(R u80 Z710 80),(R u98 Z1826 98),Z2693,Z3739⟩,⟨(R Z1021 u92 92),Z2032,(R Z2880 u55 55),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3917,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1069,Z2083,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u15 Z302 15),Z4024,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1245,Z2324,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z587 u16 16),Z4136,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u96 Z1539 96),Z2538,Z3582⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,Z2739,Z3799⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3937,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1113 82),(R u98 Z2145 98),Z2971⟩,⟨⟨Z353,Z4058,Z353,Z353⟩,(R u18 Z1296 18),Z2344,Z3319⟩,⟨⟨Z628,Z4152,Z628,Z628⟩,(R u98 (R u65 Z1695 65) 98),Z2621,Z3651⟩,⟨(R u82 Z914 82),(R u98 Z1936 98),Z2768,Z3832⟩⟩,⟨⟨⟨Z194,Z3957,Z194,Z194⟩,Z1162,(R u43 Z2224 43),Z3015⟩,⟨⟨(R u1 Z424 1),Z4093,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1415 u27 27) u32 32),Z2369,Z3432⟩,⟨(R Z668 u79 79),(R u43 Z1764 43),Z2665,Z3697⟩,⟨Z966,Z2014,(R u127 Z2834 127),Z3866⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4005,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1213 96),(R Z2271 u107 107),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z509 u66 66),(R Z4110 u103 103),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1506,Z2462,Z3495⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u98 Z1836 98),Z2699,Z3758⟩,⟨Z1032,Z2053,(R Z2884 u55 55),Z3892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3922,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1074,Z2109,Z2946⟩,⟨⟨Z310,Z4028,Z310,Z310⟩,(R u91 Z1262 91),(R Z2328 u125 125),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u80 Z592 80),Z4140,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1545,(R u34 (R u18 Z2560 18) 34),Z3593⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1900 u103 103),(R Z2748 u125 125),Z3806⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3942,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),(R u98 Z2157 98),Z2990⟩,⟨⟨(R Z374 u16 16),Z4062,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u82 Z1322 82),Z2350,Z3328⟩,⟨⟨Z637,Z4156,Z637,Z637⟩,(R u98 Z1732 98),(R Z2641 u123 123),Z3665⟩,⟨Z936,(R u98 Z1944 98),Z2782,Z3839⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3981,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1177 u95 95),(R u43 Z2229 43),Z3082⟩,⟨⟨(R u65 Z441 65),Z4097,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1470 u31 31) u61 61),Z2375,Z3456⟩,⟨Z689,(R (R Z1798 u103 103) u107 107),Z2678,Z3718⟩,⟨(R u18 Z974 18),Z2018,(R u127 Z2847 127),Z3875⟩⟩,⟨⟨⟨Z244,Z4009,Z244,Z244⟩,Z1218,Z2283,Z3193⟩,⟨⟨(R u15 Z517 15),Z4124,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1519,(R u80 Z2468 80),Z3505⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1840 98),Z2719,Z3762⟩,⟨Z1039,(R Z2059 u103 103),Z2892,Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3928 u103 103),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1083 18),Z2115,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u15 Z318 15),Z4032,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u91 Z1273 91),Z2332,(R u63 Z3266 63)⟩,⟨⟨(R u80 Z609 80),Z4144,(R u80 Z609 80),(R u80 Z609 80)⟩,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R u98 (R u82 Z2586 82) 98),Z3613⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),(R Z2752 u125 125),Z3816⟩⟩,⟨⟨⟨Z146,Z3948,Z146,Z146⟩,(R (R Z1151 u31 31) u55 55),(R u43 Z2172 43),Z2997⟩,⟨⟨Z402,(R Z4080 u103 103),Z402,Z402⟩,(R u91 Z1381 91),Z2357,Z3341⟩,⟨⟨Z652,Z4160,Z652,Z652⟩,(R u98 Z1739 98),(R Z2646 u123 123),Z3683⟩,⟨Z949,Z1959,Z2789,Z3848⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3992,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1182,(R u43 Z2233 43),(R Z3092 u59 59)⟩,⟨⟨(R u65 Z449 65),Z4101,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1479,(R (R (R Z2430 u79 79) u103 103) u107 107),Z3463⟩,⟨(R Z695 u16 16),(R u34 Z1810 34),Z2682,Z3724⟩,⟨(R u82 Z997 82),Z2027,Z2871,Z3881⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4013,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u96 Z1225 96),(R (R Z2302 u47 47) u61 61),(R Z3200 u61 61)⟩,⟨⟨(R u43 (R u15 Z530 15) 43),Z4128,(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,(R u96 Z1529 96),(R u80 Z2479 80),Z3538⟩,⟨(R u96 (R u80 Z817 80) 96),Z1854,(R (R Z2726 u55 55) u61 61),Z3773⟩,⟨Z1051,Z2064,Z2904,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3914,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1063,(R u43 Z2076 43),(R Z2911 u128 128)⟩,⟨⟨(R Z296 u66 66),Z4020,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1235,Z2313,Z3222⟩,⟨⟨Z568,Z4133,Z568,Z568⟩,Z1535,Z2513,Z3547⟩,⟨(R u96 (R u80 Z822 80) 96),Z1874,Z2733,Z3791⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3934,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1103 82),(R u34 Z2128 34),Z2966⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4055,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1288,Z2341,(R Z3290 u32 32)⟩,⟨⟨(R u15 Z621 15),Z4149,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u98 (R u65 Z1689 65) 98),(R (R Z2616 u55 55) u59 59),Z3637⟩,⟨(R u82 Z909 82),(R u34 Z1922 34),Z2761,Z3829⟩⟩,⟨⟨⟨Z187,Z3954,Z187,Z187⟩,Z1158,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3007⟩,⟨⟨(R u1 Z417 1),Z4090,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2365,Z3395⟩,⟨⟨(R Z665 u79 79),Z4165,(R Z665 u79 79),(R Z665 u79 79)⟩,(R u43 Z1751 43),Z2655,Z3690⟩,⟨(R u91 Z960 91),(R (R Z1984 u47 47) u55 55),Z2802,Z3861⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3999,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1208 u32 32),Z2266,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z460,(R Z4107 u103 103),Z460,Z460⟩,(R (R Z1497 u95 95) u125 125),(R (R Z2458 u16 16) u47 47),Z3489⟩,⟨(R u80 Z713 80),(R u98 Z1827 98),Z2694,Z3741⟩,⟨Z1023,Z2037,(R Z2881 u55 55),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3918,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1070,Z2089,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z307,Z4025,Z307,Z307⟩,Z1254,(R Z2325 u125 125),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z588 u16 16),Z4137,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u96 Z1540 96),Z2539,Z3587⟩,⟨(R u18 (R u1 Z836 1) 18),Z1887,Z2742,Z3801⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3938,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1115 82),(R u98 Z2148 98),Z2972⟩,⟨⟨Z363,Z4059,Z363,Z363⟩,(R u18 Z1299 18),Z2345,Z3321⟩,⟨⟨(R u15 Z630 15),Z4153,(R u15 Z630 15),(R u15 Z630 15)⟩,(R u34 (R Z1729 u2 2) 34),Z2624,Z3654⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1937 98),Z2778,Z3833⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3958,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1167,(R u43 Z2226 43),Z3016⟩,⟨⟨Z429,Z4094,Z429,Z429⟩,(R (R Z1416 u27 27) u32 32),Z2370,Z3434⟩,⟨(R Z670 u79 79),Z1765,Z2670,Z3703⟩,⟨(R u18 Z971 18),Z2015,(R u127 Z2837 127),Z3868⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4006,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1215,(R Z2273 u107 107),(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R Z510 u66 66),(R Z4111 u103 103),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1507,Z2463,Z3496⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1837 98),Z2700,Z3759⟩,⟨Z1033,Z2054,Z2886,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3924,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1076,(R Z2111 u107 107),Z2947⟩,⟨⟨(R u15 Z314 15),Z4029,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u91 Z1264 91),Z2329,(R u127 Z3260 127)⟩,⟨⟨(R u80 Z596 80),Z4141,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1546,(R u34 (R u18 Z2561 18) 34),Z3594⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1901 u103 103),Z2749,Z3809⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3943,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1126,(R u98 Z2158 98),Z2992⟩,⟨⟨(R Z377 u16 16),Z4063,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u82 Z1323 82),Z2354,Z3335⟩,⟨⟨Z643,Z4157,Z643,Z643⟩,(R u98 Z1735 98),(R Z2642 u123 123),Z3668⟩,⟨(R Z938 u27 27),(R u98 Z1948 98),Z2783,Z3840⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3982,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1179 u95 95),(R u43 Z2230 43),Z3083⟩,⟨⟨(R u65 Z443 65),Z4098,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1471 u31 31) u61 61),Z2377,Z3458⟩,⟨(R Z692 u16 16),Z1799,Z2679,Z3719⟩,⟨(R u18 Z981 18),Z2019,(R u127 Z2850 127),Z3876⟩⟩,⟨⟨⟨Z249,Z4010,Z249,Z249⟩,(R u96 Z1222 96),(R (R Z2297 u47 47) u61 61),Z3194⟩,⟨⟨(R u43 (R u15 Z519 15) 43),Z4125,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,Z1520,(R u80 Z2470 80),Z3524⟩,⟨(R u80 Z814 80),(R u98 Z1841 98),(R (R Z2721 u55 55) u61 61),Z3763⟩,⟨Z1043,(R Z2060 u103 103),Z2897,Z3902⟩⟩⟩,⟨⟨⟨⟨Z88,Z3930,Z88,Z88⟩,(R u18 Z1087 18),Z2117,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u15 Z320 15),Z4033,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u91 Z1274 91),Z2333,(R u63 Z3267 63)⟩,⟨⟨(R Z615 u92 92),Z4145,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3620⟩,⟨(R u82 Z901 82),(R u34 Z1912 34),Z2753,Z3823⟩⟩,⟨⟨⟨Z158,(R Z3949 u103 103),Z158,Z158⟩,(R (R Z1153 u31 31) u55 55),(R u43 Z2174 43),Z2998⟩,⟨⟨Z406,Z4083,Z406,Z406⟩,(R (R (R u91 Z1388 91) u92 92) u95 95),Z2358,Z3343⟩,⟨⟨Z653,Z4161,Z653,Z653⟩,(R u98 Z1740 98),Z2647,Z3684⟩,⟨Z950,Z1962,Z2793,Z3854⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3993 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1185,Z2239,(R Z3093 u59 59)⟩,⟨⟨(R u65 Z450 65),Z4102,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1490,Z2435,Z3464⟩,⟨(R Z697 u16 16),(R u34 Z1811 34),Z2690,Z3733⟩,⟨(R u82 Z1000 82),Z2028,Z2874,Z3882⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4014,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u96 Z1226 96),Z2304,(R Z3201 u61 61)⟩,⟨⟨(R u91 Z541 91),Z4129,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u96 Z1530 96),(R Z2482 u128 128),Z3539⟩,⟨(R u80 Z818 80),Z1855,Z2727,Z3784⟩,⟨Z1052,(R u43 Z2065 43),(R Z2906 u128 128),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3915,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1064,(R u43 Z2077 43),Z2912⟩,⟨⟨(R Z298 u66 66),Z4021,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1241,Z2317,Z3223⟩,⟨⟨Z573,Z4134,Z573,Z573⟩,Z1536,Z2525,Z3553⟩,⟨(R u96 (R u80 Z823 80) 96),Z1875,Z2736,Z3792⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3935,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1107 82),(R u34 Z2134 34),Z2968⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4056,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R u18 Z1290 18),Z2342,Z3317⟩,⟨⟨(R u15 Z622 15),Z4150,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u98 (R u65 Z1692 65) 98),(R (R Z2619 u55 55) u59 59),Z3639⟩,⟨(R u82 Z910 82),(R u34 Z1924 34),Z2762,Z3830⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3955,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1159,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3010⟩,⟨⟨(R u1 Z420 1),Z4091,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1410,Z2367,Z3397⟩,⟨⟨(R Z666 u79 79),Z4166,(R Z666 u79 79),(R Z666 u79 79)⟩,Z1752,Z2656,Z3691⟩,⟨(R u91 Z961 91),Z2011,Z2804,Z3862⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4000,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1210 96),Z2268,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z471,(R Z4108 u103 103),Z471,Z471⟩,(R (R Z1499 u95 95) u125 125),(R (R Z2459 u16 16) u47 47),Z3491⟩,⟨Z722,(R u98 Z1828 98),Z2696,Z3745⟩,⟨Z1025,Z2051,(R Z2882 u55 55),Z3890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3920,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1071,Z2096,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u15 Z308 15),Z4026,(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1256 u27 27),(R Z2326 u125 125),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z590 u16 16),Z4138,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u96 Z1541 96),(R u34 (R u18 Z2551 18) 34),Z3589⟩,⟨(R u18 (R u1 Z838 1) 18),Z1888,Z2745,Z3803⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3939,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1119 82),(R u98 Z2151 98),Z2977⟩,⟨⟨Z366,Z4060,Z366,Z366⟩,(R u18 Z1303 18),Z2348,Z3325⟩,⟨⟨(R u15 Z633 15),Z4154,(R u15 Z633 15),(R u15 Z633 15)⟩,(R u98 Z1730 98),Z2627,Z3661⟩,⟨Z917,(R u98 Z1942 98),Z2779,Z3835⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3959,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1168,(R u43 Z2227 43),Z3017⟩,⟨⟨(R u65 Z434 65),Z4095,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1447,Z2371,Z3445⟩,⟨Z671,Z1769,Z2671,Z3706⟩,⟨(R u18 Z972 18),Z2016,(R u127 Z2841 127),Z3873⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4007,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1216 96),Z2276,Z3177⟩,⟨⟨Z512,(R Z4112 u103 103),Z512,Z512⟩,Z1508,(R u80 Z2465 80),Z3500⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1838 98),Z2706,Z3760⟩,⟨Z1037,Z2056,Z2888,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3926,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1077 18),(R Z2112 u107 107),Z2948⟩,⟨⟨(R u15 Z315 15),Z4030,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u91 Z1265 91),Z2330,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u80 Z598 80),Z4142,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1551,(R u98 (R u82 Z2577 82) 98),Z3595⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,(R Z2750 u125 125),Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3945,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u98 Z2160 98),Z2994⟩,⟨⟨(R Z378 u16 16),Z4064,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u82 Z1332 82),Z2355,Z3337⟩,⟨⟨Z650,Z4158,Z650,Z650⟩,(R u98 Z1736 98),(R Z2644 u123 123),Z3670⟩,⟨(R Z941 u27 27),(R u98 Z1950 98),Z2787,Z3841⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3985,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1180 u95 95),(R u43 Z2231 43),Z3088⟩,⟨⟨(R u65 Z446 65),Z4099,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1473 u31 31) u61 61),Z2380,Z3460⟩,⟨(R Z693 u16 16),(R u34 Z1800 34),Z2680,Z3721⟩,⟨(R u18 Z983 18),Z2020,(R Z2855 u103 103),Z3878⟩⟩,⟨⟨⟨Z261,Z4011,Z261,Z261⟩,(R u96 Z1223 96),(R (R Z2299 u47 47) u61 61),(R Z3198 u61 61)⟩,⟨⟨(R u43 Z521 43),Z4126,(R u43 Z521 43),(R u43 Z521 43)⟩,(R u96 Z1527 96),(R u80 Z2474 80),Z3525⟩,⟨(R u96 (R u80 Z815 80) 96),Z1850,(R (R Z2722 u55 55) u61 61),Z3764⟩,⟨Z1044,(R Z2061 u103 103),Z2898,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3931,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1089 18),(R u34 Z2119 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z329,Z4051,Z329,Z329⟩,(R u91 Z1277 91),Z2336,(R u63 Z3269 63)⟩,⟨⟨Z618,Z4146,Z618,Z618⟩,(R u34 (R u1 Z1666 1) 34),Z2594,Z3632⟩,⟨(R u82 Z903 82),(R u34 Z1916 34),Z2755,Z3826⟩⟩,⟨⟨⟨Z159,Z3951,Z159,Z159⟩,(R (R Z1154 u31 31) u55 55),(R u43 Z2179 43),Z3001⟩,⟨⟨(R u1 Z408 1),Z4084,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2359,Z3363⟩,⟨⟨Z654,Z4162,Z654,Z654⟩,(R u98 Z1742 98),Z2652,Z3686⟩,⟨(R u91 Z951 91),(R (R Z1979 u47 47) u55 55),Z2794,Z3858⟩⟩,⟨⟨⟨Z218,(R Z3994 u103 103),Z218,Z218⟩,Z1188,Z2242,(R Z3094 u59 59)⟩,⟨⟨(R u65 Z452 65),(R Z4104 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1494 u95 95),Z2446,Z3465⟩,⟨(R u80 Z700 80),(R u34 Z1813 34),Z2691,Z3735⟩,⟨(R u82 Z1009 82),Z2030,Z2876,Z3883⟩⟩,⟨⟨⟨Z276,Z4015,Z276,Z276⟩,Z1227,Z2306,(R Z3202 u61 61)⟩,⟨⟨(R u91 Z546 91),Z4130,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1532,Z2488,Z3540⟩,⟨(R u96 (R u80 Z819 80) 96),Z1866,Z2729,Z3786⟩,⟨Z1057,(R u43 Z2067 43),(R Z2907 u128 128),Z3911⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
