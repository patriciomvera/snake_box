import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2576435 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4058562945784431853582) (lf 6510338079) (lf 102265050841116)) (node (lf 1187857) (lf 16711606453) (lf 8855486620552901755048) (lf 131953073193006)) (node (lf 102814874558603) (lf 1679555) (lf 134706483585203) (lf 1015875)) (node (lf 1482925) (lf 132506252353681) (lf 8658034753) (lf 1482925))) (node (node (lf 11208351879) (lf 62125695688721) (lf 123710025179297) (lf 11677319198)) (node (lf 3422773267) (lf 138001394393259) (lf 1126029664987136170) (lf 133053121708086)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 2039929) (lf 15435874390)) (node (lf 127005875298439) (lf 16443482325) (lf 3318163) (lf 127005875298439))) (node (node (lf 13624254603) (lf 100617462112403) (lf 860261) (lf 1015838)) (node (lf 117110136348821) (lf 68723839311917) (lf 7584211023) (lf 12483264570)) (node (lf 35736342749201) (lf 14832738507) (lf 8255332443) (lf 128657893703776)) (node (lf 15637749897) (lf 66526963769429) (lf 13087408144) (lf 15637749897))) (node (node (lf 918828891648401546) (lf 1548469) (lf 127558852821158) (lf 16644333688)) (node (lf 100065692762246) (lf 576496490592567344) (lf 132507057856721) (lf 704579)) (node (lf 88521156264080) (lf 4058707078566841499662) (lf 1056831) (lf 15436054630)) (node (lf 8633913990596238000266) (lf 4501428942933745811482) (lf 102264782405656) (lf 8633913990596238000266)))) (node (node (node (lf 1597575) (lf 97318524510351) (lf 6376054863) (lf 10469621788)) (node (lf 114908697059465) (lf 16711590041) (lf 61030211084363) (lf 102266795671606)) (node (lf 103914654638235) (lf 1876169) (lf 1126034063570387122) (lf 15033172046)) (node (lf 1368103) (lf 63228026200147) (lf 3162371) (lf 1368103))) (node (node (lf 13356032135) (lf 97318524493969) (lf 1013431976714764448) (lf 548894)) (node (lf 12013723795) (lf 846779546229620890) (lf 1941613) (lf 12482797626)) (node (lf 3468267126628559306774) (lf 15638143177) (lf 70376865202264) (lf 16643981398)) (node (lf 1384489) (lf 423386749323591750) (lf 3252619) (lf 1384489))) (node (node (lf 11476885643) (lf 133602810945683) (lf 1941733) (lf 12483584058)) (node (lf 1237015) (lf 103916332548268) (lf 7449960495) (lf 704576)) (node (lf 35736342732825) (lf 15906513101) (lf 8255135803) (lf 15436914790)) (node (lf 96218878664843) (lf 136903762026649) (lf 123154966773776) (lf 96218878664843))) (node (node (lf 43432789811215) (lf 16443220149) (lf 1908841) (lf 102266258800686)) (node (lf 119307280490633) (lf 576496490458251296) (lf 132506990739664) (lf 15033172035)) (node (lf 811043) (lf 53331750412365) (lf 909407) (lf 15704490090)) (node (lf 12684992683) (lf 53332555816989) (lf 10201251864) (lf 12684992683)))) (node (node (node (lf 1335443) (lf 96768768688270) (lf 1843297) (lf 15369207836)) (node (lf 6493974569610265067656) (lf 136351522816152) (lf 4501501008774590709802) (lf 12214452278)) (node (lf 103914386186381) (lf 1026937276964864194) (lf 68727597867123) (lf 16107044942)) (node (lf 96218610196615) (lf 133055068520594) (lf 3195173) (lf 96218610196615))) (node (node (lf 92919001391241) (lf 132503030800529) (lf 1859683) (lf 737310)) (node (lf 14161436819) (lf 1126002723126591642) (lf 132507057873069) (lf 12482986042)) (node (lf 1318945) (lf 58829979623499) (lf 16712016089) (lf 15435874394)) (node (lf 1384615) (lf 1777753) (lf 85771570872336) (lf 1384615))) (node (node (lf 86321394720907) (lf 133603213598867) (lf 495453140528414758) (lf 704547)) (node (lf 30238650327059) (lf 4362592303) (lf 1974385) (lf 15435874368)) (node (lf 35736342700049) (lf 15906480269) (lf 138004951548090) (lf 16242221170)) (node (lf 129204227498123) (lf 136903761928345) (lf 131951059927056) (lf 129204227498123))) (node (node (lf 25840603750407) (lf 34088551759894) (lf 132506789404873) (lf 11677581358)) (node (lf 7969714099905612644488) (lf 680003) (lf 132506722107568) (lf 15436636262)) (node (lf 1859747) (lf 62127843434513) (lf 2056415) (lf 136355683172466)) (node (lf 11879686285) (lf 123709890928797) (lf 128653061865496) (lf 11879686285)))) (node (node (node (lf 9597689991) (lf 35737416622125) (lf 4722803383716452892704) (lf 133051376877596)) (node (lf 7674638256168252850312) (lf 4501284810151336165402) (lf 138004616011947) (lf 15369420854)) (node (lf 121508719730829) (lf 109964519030918) (lf 136905641074869) (lf 737366)) (node (lf 127004935774343) (lf 14295916693) (lf 3178821) (lf 127004935774343))) (node (node (lf 900812294652502150) (lf 1466419) (lf 8634112179769926238370) (lf 15704342558)) (node (lf 99516339626131) (lf 35738222026781) (lf 1067481769849749676) (lf 128655343566906)) (node (lf 53328528793629) (lf 112163810721930) (lf 8389615723) (lf 16643981402)) (node (lf 11879653513) (lf 53332287348761) (lf 100065222246416) (lf 11879653513))) (node (node (lf 95118293082253) (lf 1482931) (lf 128108608643239) (lf 15704809578)) (node (lf 100615582834823) (lf 4228341791) (lf 4722875450107926216784) (lf 16643981376)) (node (lf 88521223381137) (lf 61028197556239) (lf 4722929499901061201980) (lf 128658296356966)) (node (lf 129205167022219) (lf 67626072694859) (lf 85772107743256) (lf 129205167022219))) (node (node (lf 79174434898054) (lf 12282290327) (lf 136905372803273) (lf 11677769774)) (node (lf 50031738724379) (lf 1728707) (lf 549502933931933746) (lf 16107724912)) (node (lf 1482915) (lf 132505178579089) (lf 8658067553) (lf 1482915)) (node (lf 15906218125) (lf 1826911) (lf 10201563160) (lf 15906218125))))) (node (node (node (node (lf 1138823) (lf 4058562945784431820814) (lf 6376087639) (lf 10469507100)) (node (lf 79724190736521) (lf 12282306713) (lf 9150634525732254580904) (lf 133052584837166)) (node (lf 85772310036618) (lf 1745091) (lf 133605898215603) (lf 1597564)) (node (lf 1876141) (lf 1008921229187940496) (lf 8657969249) (lf 1876141))) (node (node (lf 13355835527) (lf 62126769446929) (lf 123710025113761) (lf 12214255646)) (node (lf 10403094675) (lf 138001260109995) (lf 1062978719843958954) (lf 136351656640566)) (node (lf 8117414155484147122316) (lf 14564335817) (lf 576527280542384216) (lf 15704342614)) (node (lf 6715398561535624495238) (lf 14832803989) (lf 3309923) (lf 6715398561535624495238))) (node (node (lf 10403045515) (lf 133602945179827) (lf 893029) (lf 11678277678)) (node (lf 810733705035423890) (lf 68723839311901) (lf 7584210991) (lf 548928)) (node (lf 53328528793617) (lf 15906480331) (lf 8255332411) (lf 131956428636256)) (node (lf 1400875) (lf 66526963769417) (lf 9664315408) (lf 1400875))) (node (node (lf 1171471) (lf 1482901) (lf 1044962122311188646) (lf 1015843)) (node (lf 1253401) (lf 576496490592567328) (lf 132507057856689) (lf 1597526)) (node (lf 123156108116120) (lf 4058707078566841466894) (lf 1007727) (lf 131957099724906)) (node (lf 8633913991695749628042) (lf 4501428942383386017818) (lf 10201071640) (lf 8633913991695749628042)))) (node (node (node (lf 1204363) (lf 96218744414351) (lf 6376054815) (lf 10469687324)) (node (lf 114910844559503) (lf 16711491737) (lf 4501501009324950700106) (lf 12214337590)) (node (lf 121506840682651) (lf 1745101) (lf 1099011914909499570) (lf 1876046)) (node (lf 56628540203047) (lf 63228026216531) (lf 3187075) (lf 56628540203047))) (node (node (lf 7305658333200028598407) (lf 132503030849705) (lf 1013431976714698912) (lf 1597470)) (node (lf 14161207443) (lf 1126003273486450858) (lf 68727060930667) (lf 13087752250)) (node (lf 3468267126628559306766) (lf 15638012041) (lf 136905641238745) (lf 1015894)) (node (lf 3288670247) (lf 423386749323591702) (lf 3187075) (lf 3288670247))) (node (node (lf 13624369291) (lf 102816619585683) (lf 2007269) (lf 1335360)) (node (lf 30238650343447) (lf 103915929829532) (lf 7449927759) (lf 737344)) (node (lf 35736342732817) (lf 14027432077) (lf 16846315755) (lf 15705350250)) (node (lf 129204361732267) (lf 136904298930377) (lf 15369109520) (lf 129204361732267))) (node (node (lf 43433863553039) (lf 1499191) (lf 66528037642343) (lf 11677466670)) (node (lf 14563877013) (lf 1597507) (lf 132506990739632) (lf 15033983072)) (node (lf 1368227) (lf 53331750412361) (lf 909375) (lf 133057014022256)) (node (lf 11611234445) (lf 68725718605901) (lf 10201284632) (lf 11611234445)))) (node (node (node (lf 1597587) (lf 96768768655502) (lf 4722803383716721393744) (lf 126454307012636)) (node (lf 7674566190327676371080) (lf 1531963) (lf 138004616012003) (lf 12214517814)) (node (lf 121506572230797) (lf 1630279) (lf 136905641320661) (lf 16241279054)) (node (lf 127005338443943) (lf 14564368595) (lf 3162407) (lf 127005338443943))) (node (node (lf 110511187435657) (lf 797232803100295312) (lf 63229100089443) (lf 15033171998)) (node (lf 7748434236364146507923) (lf 1548349) (lf 130307900154029) (lf 123157785346106)) (node (lf 18144022470681) (lf 58829979639883) (lf 136905574121688) (lf 15704342618)) (node (lf 11342766217) (lf 66526426882133) (lf 9663922192) (lf 11342766217))) (node (node (lf 95117487743115) (lf 6863008549520194945170) (lf 495453140528185382) (lf 1335382)) (node (lf 30238650327047) (lf 4362592287) (lf 62129856946257) (lf 15704342592)) (node (lf 53328528744465) (lf 8707854109071898132620) (lf 68727732084829) (lf 16644874360)) (node (lf 102816082649227) (lf 1008925627771322520) (lf 133050571571216) (lf 102816082649227))) (node (node (lf 43433863667727) (lf 279253416822489110) (lf 132506789404841) (lf 11677646894)) (node (lf 1269787) (lf 811075) (lf 1085497268139327664) (lf 15704342595)) (node (lf 10773348927599370633250) (lf 62128917192721) (lf 2048222) (lf 16241361010)) (node (lf 15906250925) (lf 123709890863261) (lf 131951596797976) (lf 15906250925)))) (node (node (node (lf 10134560903) (lf 35737416622121) (lf 123710025212121) (lf 136349911810076)) (node (lf 7674638256168252833928) (lf 4501284809600976371738) (lf 130307900137643) (lf 126456051843126)) (node (lf 6936696433977169445004) (lf 126457193447558) (lf 1117027414004498612) (lf 15033172054)) (node (lf 100617059360903) (lf 14832836821) (lf 3227973) (lf 100617059360903))) (node (node (lf 9597722763) (lf 63225878470707) (lf 8929260084949279064226) (lf 16107044894)) (node (lf 117110136283283) (lf 68723839311931) (lf 1080994217999302828) (lf 131953878499386)) (node (lf 18144022437905) (lf 128656485138570) (lf 8389615707) (lf 1015898)) (node (lf 15637815465) (lf 66526426882121) (lf 102264245534736) (lf 15637815465))) (node (node (lf 112710479126669) (lf 12685058227) (lf 128108608413863) (lf 16107044899)) (node (lf 83573018345606) (lf 4228309039) (lf 4722875450107926216752) (lf 1015872)) (node (lf 123705863938201) (lf 61028197523471) (lf 4722929499900524331068) (lf 131956831289446)) (node (lf 6862972516324592599178) (lf 67626072629275) (lf 10200793112) (lf 6862972516324592599178))) (node (node (lf 95667176464522) (lf 100617327796375) (lf 136905372803241) (lf 15369355310)) (node (lf 50029859659787) (lf 1859779) (lf 549502933931802674) (lf 16241942642)) (node (lf 1417385) (lf 132506252353737) (lf 8658067521) (lf 1417385)) (node (lf 8707709976289488486540) (lf 6510338139) (lf 10469228572) (lf 8707709976289488486540))))) (node (node (node (node (lf 1204359) (lf 4058562945234340462606) (lf 6376087631) (lf 10469531676)) (node (lf 97316511015053) (lf 16711606441) (lf 9150666052578913616040) (lf 136351119769646)) (node (lf 102264984453258) (lf 1679561) (lf 1126034063570518226) (lf 704590)) (node (lf 1876149) (lf 1080978823225868432) (lf 8657969217) (lf 1876149))) (node (node (lf 11208417415) (lf 97318524526737) (lf 123709890961617) (lf 12482723870)) (node (lf 14161191059) (lf 138001260109979) (lf 1126029664986939562) (lf 12214829110)) (node (lf 8117414157133615890572) (lf 15638077641) (lf 70376865300584) (lf 16107044950)) (node (lf 8486285992611741450374) (lf 16443416725) (lf 3211625) (lf 8486285992611741450374))) (node (node (lf 11476787339) (lf 102816485367955) (lf 1876195) (lf 12215148598)) (node (lf 954862087250813074) (lf 103916399665309) (lf 7449960551) (lf 1597504)) (node (lf 53330676293663) (lf 13758980237) (lf 8255266907) (lf 133055940280416)) (node (lf 58827831894059) (lf 136904298930389) (lf 9664380944) (lf 58827831894059))) (node (node (lf 17043571204103) (lf 2007221) (lf 127558852591782) (lf 1335420)) (node (lf 84122774184073) (lf 4722659250934311682080) (lf 132507057660081) (lf 737347)) (node (lf 319523) (lf 4058707078016750108686) (lf 1007711) (lf 133056611369066)) (node (lf 7315365933) (lf 1810525) (lf 13087473688) (lf 7315365933)))) (node (node (node (lf 1335435) (lf 792729753094504590) (lf 6375989279) (lf 10469720092)) (node (lf 114908697043081) (lf 100067639099544) (lf 4501501009324950700074) (lf 12214362166)) (node (lf 86322065875085) (lf 1876173) (lf 1126033512673722546) (lf 15435874382)) (node (lf 88859811084653856798556166) (lf 133604958691475) (lf 3326211) (lf 88859811084653856798556166))) (node (node (lf 84122371432583) (lf 132503030849681) (lf 1013431976446263456) (lf 639006)) (node (lf 12013756563) (lf 1126003273486450842) (lf 110016382146554406048989228) (lf 12482887738)) (node (lf 3468267126628559273998) (lf 8560262142083443769480) (lf 16712114409) (lf 15033172058)) (node (lf 7046832169) (lf 423386749323493398) (lf 3219847) (lf 7046832169))) (node (node (lf 13624500363) (lf 133603213631667) (lf 1892455) (lf 1597603)) (node (lf 47830836387863) (lf 4362592315) (lf 7449927727) (lf 15033172032)) (node (lf 53328528777233) (lf 15906611405) (lf 16846315707) (lf 16107044965)) (node (lf 102815948431499) (lf 123709622395033) (lf 126453501706256) (lf 102815948431499))) (node (node (lf 25840603750411) (lf 34088551858214) (lf 108807456308923179341512744) (lf 11677491246)) (node (lf 14563942553) (lf 581699) (lf 1085497268139327664) (lf 1876163)) (node (lf 1400995) (lf 62128917192783) (lf 778303) (lf 136355548954736)) (node (lf 15906218155) (lf 68725718605853) (lf 123155503644696) (lf 15906218155)))) (node (node (node (lf 873787397950750854) (lf 96218677297294) (lf 4722803383716721393696) (lf 128653330300956)) (node (lf 7674638247921714299016) (lf 33539064487963) (lf 130307900334283) (lf 12214550582)) (node (lf 121506572181645) (lf 56630687948871) (lf 136905641320629) (lf 16643981390)) (node (lf 100616656707719) (lf 14832804051) (lf 3162419) (lf 100616656707719))) (node (node (lf 110512261177481) (lf 1080961229026328744) (lf 106993846205060452603936802) (lf 1875998)) (node (lf 86321931657363) (lf 35738222026805) (lf 132507057627309) (lf 15369453626)) (node (lf 18144022470673) (lf 99740291179273090748661770) (lf 2056315) (lf 16107044954)) (node (lf 15637749927) (lf 48934106603545) (lf 10939924496) (lf 15637749927))) (node (node (lf 95118293049483) (lf 8929043885775664726162) (lf 495452590436827174) (lf 1335386)) (node (lf 47832447049751) (lf 4228341815) (lf 62129856946225) (lf 16107044928)) (node (lf 53330676293657) (lf 61028331806795) (lf 4722929499901061333084) (lf 1015909)) (node (lf 129205167055019) (lf 51133398278171) (lf 136349106503696) (lf 129205167055019))) (node (node (lf 96216999387275) (lf 12282388647) (lf 136904835915977) (lf 11677679662)) (node (lf 32437673631771) (lf 1630403) (lf 1990771) (lf 15705071722)) (node (lf 1384611) (lf 132506252353741) (lf 8658067577) (lf 16644014200)) (node (lf 12684992653) (lf 123160135106764) (lf 133051108442136) (lf 12684992653)))) (node (node (node (lf 11208302727) (lf 35737416622097) (lf 123710025212113) (lf 10469998620)) (node (lf 1204243) (lf 103916399648923) (lf 138004481728683) (lf 128655075131446)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 1103514964915290292) (lf 827478)) (node (lf 127005875364007) (lf 16443449557) (lf 3293509) (lf 127005875364007))) (node (node (lf 10403029131) (lf 92487031319405306755432466) (lf 8929278099347788546210) (lf 16241279006)) (node (lf 99516339658901) (lf 68723570860061) (lf 7584211051) (lf 133053390143546)) (node (lf 35736342749209) (lf 7315497035) (lf 8389615675) (lf 15369764960)) (node (lf 1384585) (lf 48934106505241) (lf 9664200720) (lf 1384585))) (node (node (lf 112711552966797) (lf 12148170901) (lf 127008828350631) (lf 16107462768)) (node (lf 100065759912082) (lf 4228309023) (lf 4722875450107926020144) (lf 639043)) (node (lf 123705863938193) (lf 4058707078566841499718) (lf 1056891) (lf 133056342933606)) (node (lf 8633913991695816810658) (lf 4501428942933745877066) (lf 95667712540696) (lf 8633913991695816810658))) (node (node (lf 95667176464518) (lf 100617260679318) (lf 132506789159081) (lf 126455514972206)) (node (lf 50031738740763) (lf 11953940565911115726914) (lf 549502383035138098) (lf 16643981379)) (node (lf 1482921) (lf 123709085524113) (lf 8658034801) (lf 1482921)) (node (lf 1433647) (lf 6510338135) (lf 95667980976156) (lf 1433647))))) (node (node (node (node (lf 1335431) (lf 97318524510375) (lf 6376087583) (lf 13087506460)) (node (lf 114908697059469) (lf 16711606425) (lf 1925227) (lf 11677958190)) (node (lf 1286173) (lf 1745097) (lf 1126034063570518194) (lf 737358)) (node (lf 1026919682631073954) (lf 1728595) (lf 8657838145) (lf 1026919682631073954))) (node (node (lf 13355901063) (lf 132503030849709) (lf 1013431976714764496) (lf 524318)) (node (lf 10403111059) (lf 138001260044443) (lf 1126029114627145898) (lf 12482773050)) (node (lf 34636696870935) (lf 14027399305) (lf 70376865300568) (lf 16241279062)) (node (lf 8486322021408760414342) (lf 9003002018649834406036) (lf 3244397) (lf 8486322021408760414342))) (node (node (lf 13624270987) (lf 133603213615283) (lf 1908965) (lf 12482723875)) (node (lf 954862087519248530) (lf 103916399599773) (lf 7449960527) (lf 639040)) (node (lf 18143888220177) (lf 14832771277) (lf 8255266875) (lf 15033401440)) (node (lf 102816082665643) (lf 123709622493337) (lf 9664413712) (lf 102816082665643))) (node (node (lf 25840603766799) (lf 12685058197) (lf 127008761233574) (lf 100067235512366)) (node (lf 10268893333) (lf 576496490592469024) (lf 132506789224625) (lf 1597530)) (node (lf 417827) (lf 1712209) (lf 1007679) (lf 136355146301546)) (node (lf 11879686315) (lf 68725987057755) (lf 10201186328) (lf 11879686315)))) (node (node (node (lf 1597579) (lf 96768768688294) (lf 1835231) (lf 123155772080156)) (node (lf 114910844559501) (lf 136351657132200) (lf 4501501009324950503466) (lf 13087719478)) (node (lf 121506572230805) (lf 1876181) (lf 2007157) (lf 15704342606)) (node (lf 100617059377319) (lf 116562394103954) (lf 3178789) (lf 100617059377319))) (node (node (lf 92918464454791) (lf 132503030833297) (lf 1013430876934635680) (lf 704542)) (node (lf 14161240211) (lf 1126003273486385306) (lf 132507057873101) (lf 12482953274)) (node (lf 3468267126078467915790) (lf 1663051) (lf 16712114393) (lf 1876058)) (node (lf 11879653543) (lf 423386199232135190) (lf 83572547584016) (lf 11879653543))) (node (node (lf 7453250302387237781643) (lf 133602945163411) (lf 495453140528414790) (lf 1335374)) (node (lf 47832447000599) (lf 4362592311) (lf 7449731119) (lf 1876032)) (node (lf 53330676293661) (lf 14832738445) (lf 16846250171) (lf 16108003440)) (node (lf 129205167038635) (lf 136904298930329) (lf 128652524994576) (lf 129205167038635))) (node (node (lf 43432789794827) (lf 34088551858198) (lf 136905372803303) (lf 13087653934)) (node (lf 14563877001) (lf 614467) (lf 132506990543024) (lf 15435874371)) (node (lf 1466531) (lf 53331750412305) (lf 576527829895462974) (lf 16107143280)) (node (lf 12685025453) (lf 68725987057693) (lf 126454038577176) (lf 12685025453)))) (node (node (node (lf 2617434119) (lf 1450033) (lf 4722803383716721328160) (lf 131951865233436)) (node (lf 7674638256168252850316) (lf 4501284810151336230938) (lf 130307900334251) (lf 123157516910646)) (node (lf 121508719730837) (lf 127007083520135) (lf 134706483601589) (lf 1015886)) (node (lf 127005875314855) (lf 16443416787) (lf 3350935) (lf 127005875314855))) (node (node (lf 900812294115631238) (lf 1080961228892078224) (lf 133606435250403) (lf 15435874334)) (node (lf 117108257235091) (lf 35738222026797) (lf 1080994218402152620) (lf 126456320278586)) (node (lf 35736342749213) (lf 129206375243915) (lf 8389615731) (lf 16241279066)) (node (lf 1450153) (lf 66526963769431) (lf 95667175669776) (lf 1450153))) (node (node (lf 112711552835723) (lf 8929061900174174208146) (lf 128108608643271) (lf 15436374118)) (node (lf 100615582834835) (lf 4228341807) (lf 62129856716849) (lf 16241279040)) (node (lf 53330676293649) (lf 61028331806735) (lf 4722929499901061333052) (lf 1876092)) (node (lf 129204361715851) (lf 67626206978075) (lf 9664692240) (lf 129204361715851))) (node (node (lf 96216999387271) (lf 12282388631) (lf 136904835915945) (lf 123156980039726)) (node (lf 50029859676187) (lf 1663171) (lf 549502933931933778) (lf 16107044931)) (node (lf 1417379) (lf 123709085556881) (lf 8658067569) (lf 1417379)) (node (lf 15906349229) (lf 121510263619740) (lf 136349643374616) (lf 15906349229)))) (node (node (node (lf 10134610055) (lf 62126769446959) (lf 123710025179345) (lf 1335326)) (node (lf 5570224147) (lf 103916399583387) (lf 1126029664987136202) (lf 131953610063926)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 1117027413064843444) (lf 1876054)) (node (lf 127005338427527) (lf 14564368533) (lf 3342667) (lf 127005338427527))) (node (node (lf 11476770955) (lf 102816619602099) (lf 827491) (lf 16643981342)) (node (lf 117108525703317) (lf 68723839311925) (lf 7584211047) (lf 136351925076026)) (node (lf 53328528793625) (lf 14027432139) (lf 8255332459) (lf 126458870415456)) (node (lf 1908905) (lf 66526426882073) (lf 9664225296) (lf 1908905))) (node (node (lf 918820095555379338) (lf 16443154611) (lf 127558852821190) (lf 16241680498)) (node (lf 100065759912070) (lf 4228243487) (lf 4722875450107657584688) (lf 1597518)) (node (lf 123705863905425) (lf 4058644027621966921742) (lf 1056879) (lf 136354877866086)) (node (lf 8633859947400709554314) (lf 4501428942933745877018) (lf 100065759117336) (lf 8633859947400709554314))) (node (node (lf 95667109314694) (lf 12282405017) (lf 136904835670185) (lf 128654538260526)) (node (lf 102814874558611) (lf 1646787) (lf 134706483716275) (lf 16644595832)) (node (lf 1876137) (lf 132505178546321) (lf 8658034785) (lf 1876137)) (node (lf 61026184060943) (lf 6510338127) (lf 100066027552796) (lf 61026184060943))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dde11082230cd5 0x1ddc2db821f0b79 0x12fc260870c8eef 0x1dee19183108ef3) (w 0x1df63ad84c30cf9 0x1df425f84cd0d01 0x1dfe10e82e68efb 0x117a22ac18b08a9)) (q (w 0xb3c3334781886e 0x100420c478385a2 0x15242b74785828a 0x1e26169812c8f0f) (w 0x127a3c5c4bf0add 0x12123c6c2f705f6 0x55c20c478f836a 0x1e4e0ea82148f23))) (q (q (w 0x18923cac21f05cd 0x148a3cbc62103aa 0xb74313479988d2 0x151c358479b8d16) (w 0x13143ad479d8a8a 0x3f4095479f897a 0xfec20086308f43 0x1cb420386328f47)) (q (w 0x71410047a38f46 0x5140a085c88f4b 0x5bc12880148f4f 0x16562d585948f53) (w 0x147a3d5c2bb05c1 0x7401c47ad84ca 0x84402384a48f5f 0x1ece12c82528f63)))) (q (q (q (w 0x11823dac2bb05c5 0xb4c17247b7833a 0x1b8c32980148f73 0x1ef616682e48f77) (w 0x18923dfc37b0859 0x40400a42d585aa 0x14ec36047c181fe 0x15ec3a347c38d62)) (q (w 0x1b9c32a80148f8b 0x1ac407f81010cab 0x199438180148f8f 0x1b1432580148f93) (w 0x1aac32480148c97 0x1f2e0ce820e8c93 0x1f3620284090e31 0x1f34316840b0e09))) (q (q (w 0xb3416c86268f9b 0x1f4605380e08f9f 0x191634786450029 0x15623e9c19d04f9) (w 0x194c0c347d58a6e 0x166417e46538e3e 0x1d5c33281868b33 0x18ec260862c8ccb)) (q (w 0x1f6626086c68faf 0x10c10a47db8daa 0x2b413a80150fbb 0x1f7e0e382af0556) (w 0x141a3f0c2cf0c45 0x1f9622287e38896 0x1f9e15680490555 0x19aa3f4c1d5041d))))) (q (q (q (q (w 0x75425247eb85b6 0x10dc25047ed8a9e 0x1fc621b850c8fdf 0x1fce2bd85750db1) (w 0x1fd6392846f0e41 0x1fde31e838b0c61 0x1fe60c9847308c9 0x1fee33e846f0d01)) (q (w 0x99c1d18117018d 0x18842058672818f 0x1ae42a48732822f 0xb64334479d8f3a) (w 0xb5c31247fd8c42 0x18e216bc7fd05be 0x11923ffc63b097a 0x67410a4801833a))) (q (q (w 0x18dc265862c9007 0x18b42638638900b 0xaec15c861c900f 0x202e29b856e9013) (w 0x1b5a3fbc54d0fed 0x20362a686cb0716 0x203e2fe82c30d0d 0x204630a82c30ed1)) (q (w 0x204e33584cf0d8d 0x205631382d10c41 0x205416982df0cd5 0xbd417d8466902b) (w 0x201423787d6902f 0x74c3ee82ae9033 0x19bc00a47dd8ae2 0xeb4364481b8c86)))) (q (q (q (w 0x1c142658720903b 0x1b7c3278014903f 0x18f421986388c9f 0x111422585049043) (w 0x20960e982109047 0x120a0d2c16b0349 0x209e27784eb064a 0x20a626284bf0ec5)) (q (w 0x20ae191832909e1 0x20b63b184c90d01 0x20b426184bd0cfd 0x12c252843c905b) (w 0xedc342482f801e 0xfb439648318ce6 0x1292419c60f0e8e 0x12ea41ac1e903ee))) (q (q (w 0x9c241bc4490692 0x14442934839819e 0x20f616182e29077 0xa5a41fc3bf0a4d) (w 0x11404848418476 0x6041474843807e 0x62c398484582f6 0x8e415548478d2a)) (q (w 0x212e22484b89093 0x213612c82610559 0x18fa427c4690a49 0x1f52428c6410a22) (w 0x16240004853857a 0x12ac2ad45898b16 0x215628785568b17 0xb9242bc1e703c1)))))) (q (q (q (q (q (w 0x8e41374859842e 0x21760c4827090b7 0x10ea42fc21705cd 0x129a21dc171088a) (w 0x156a430c0490096 0x11c25348638952 0x7541084865808a 0x21a610f84dc90cf)) (q (w 0x9ba435c23b04d9 0x8ec137486d8196 0x7a40f7821090df 0x21ce0d7821090e3) (w 0x14a243ac5110e2d 0x8742e8487788d2 0xefc29448798d02 0x7f410f887890f7))) (q (q (w 0x189c20386ca90f3 0x137625584dc90fb 0x180a0d2c1b10349 0x11ac292487f857a) (w 0x220e0c082369103 0x13a427781bb0905 0x221e1e58310910b 0x1b6c444c51109ed)) (q (w 0x22360bd82909117 0x223e27484a90aa9 0x224629982650a39 0xa32449c23b09f5) (w 0x6fc240489584b2 0x10c424548978a66 0x22662a7849e8917 0x5244dc1a504f9)))) (q (q (q (w 0xdec188417582ea 0x14cc2258890913b 0x2286126827c913f 0x228e21683470851) (w 0xac2101c2210405 0x143c2ac48a5849a 0x10ac1918428914f 0x22ae1f6855a9153)) (q (w 0xc4221cc4450871 0x1b6a01ac17f006a 0xc62456c5790b0e 0xe8428248af863e) (w 0x22ce2a486749163 0x4a245ac1bf0a65 0x33409445658aca 0x93428648b78816))) (q (q (w 0xaec14b48b98a9a 0x15e42b748bb85b2 0xe2c1ef48bd87f6 0xc9418e8464917f) (w 0x20f62bd883c9183 0xe12461c58105c5 0xc1c213842902ba 0xd3425c48c58616)) (q (w 0x231e2c2856e8973 0x4a2464c46f09e1 0xc42465c0fd05b2 0x221a466c3cd078e) (w 0xdd444e4887878a 0xccc07b83e0913b 0x7cc25c48cf8a8a 0x1242468c4f109d2))))) (q (q (q (q (w 0x9a415548d38666 0x1a409548d584be 0x23662a6857291af 0x236e2d781350bb1) (w 0x26c04b80190071 0x21ce439821491bb 0x167a46fc4cf0add 0x419a858d0b2e)) (q (w 0xcd612685068003 0x12ea2c6c53b0ce9 0x68c0bd81af09e2 0xe3c230850d04ea) (w 0xc641838321063a 0x165e21b854b0942 0x144c0c384b10909 0x9d4283459f8a2e))) (q (q (w 0x6d42a583110b3e 0x238e337838e91c3 0x1414286825f0a3d 0xc1c23a88e311cb) (w 0x119c0da81a311c2 0x19bc33d864308be 0xcdc2cb84370a96 0x19ec32184a70942)) (q (w 0x2c21b854b0cde 0x76428b82528b2f 0x10dc2cb85050a1a 0x2386005854b0c86) (w 0xeb2471c0cf0759 0xefc1d648e78192 0x99412c850891d3 0xc5447448eb851e)))) (q (q (q (w 0xfe431080cb0ce6 0x199c2ee88e10cfa 0x23be034812c91db 0x23ae2a5803111d5) (w 0x23ae47581bd006d 0x17f407b81370251 0xfe407880bf0cd6 0x1a43c448f185ba)) (q (w 0x57c2db866b11e7 0xf1c47588f10262 0x188420780e101aa 0x199c290800b07f2) (w 0x19c4339867511da 0x964258818691d7 0xeb2476c8b5112e 0x33c2ee48f187f2))) (q (q (w 0x19cc18a88f10792 0x144c28488ed0762 0x199c2a5867b0c86 0x15d434348f18cfa) (w 0x23c4475868491eb 0x1a1a470c8e10ce2 0x4fc20a88eb87ce 0x23de0a2866a91e3)) (q (w 0x4a247cc5790d0d 0x1a1a47dc2dd01aa 0x23fe2b788fd8a76 0x240633a862105ba) (w 0x240e2a581d91149 0x65c482c47308c1 0x145c0c384bb120f 0x10dc2cb850503a2))))))) (q (q (q (q (q (q (w 0xc2c2a5867b0c86 0x19a416b87869213 0x24361f384149217 0x15ba487c36f0831) (w 0xfe4459891185ae 0x240c33884cb0cd2 0x22ce47089090cfa 0xaac28b88350595)) (q (w 0x152c3e0824d0a12 0x19bc32186751216 0x19c4265804907f2 0x238445989090cfa) (w 0x221c47c86768f83 0x1a14289850911da 0x24243e088b391ea 0x19bc33d864311c2))) (q (q (w 0x155a3e0c30b0a96 0x190c12982af0566 0x2384481891091c3 0x1a1434388f50a76) (w 0x143c28b85130996 0x165c282850d0cfa 0x12c24a86710cea 0x152c00587c1009a)) (q (w 0xac224ac3f90952 0x152c3d4850d092e 0x19c426589008f83 0x76a470c3f90cfa) (w 0x143425387a903da 0x190c45948f58a96 0xc2c2a5866f0cf6 0xfe43e0890a9167)))) (q (q (q (w 0x29c44d47c18cde 0x19c433a84cb0f82 0x22cc4708667049e 0x5447a84370cfa) (w 0x1f06321866f092a 0x19f4470c4cb0add 0x125419c87c091eb 0x188224ac30b0cde)) (q (w 0x1f061fc867511e2 0x1772478c0f3116d 0x221c1e486770f82 0x144c28488ed0762) (w 0x152c337867b0c86 0xfe447f47c18616 0x145c41a818691db 0x125c28481950556))) (q (q (w 0x152c45c824d1142 0x23fe29e856e91f3 0x19ec32188e711f1 0x23e448548e79216) (w 0x239c1df85dd01b2 0x239e33a867b0c86 0x239c33382dd11d9 0x19cc18a86750c42)) (q (w 0x1f0434286710996 0x1f0633e849507f2 0x1f04185866f0671 0x24123e0c4950006) (w 0x6660c384bb0332 0x117c473c02908c1 0x145c0cc817b0b3e 0xc2c2a584370a0a))))) (q (q (q (q (w 0x145c45987c08a2f 0x125633d8643092a 0x113a28bc54b0ae5 0x125428b459f88d6) (w 0x1f0616e886c892b 0x14ca436c367082d 0xf9c20948b389c2 0x23e629d856e91db)) (q (w 0x113a480c1d90f51 0x2c0ed49058862 0xb742b7490984a6 0x244e18a835c9217) (w 0x244245dc0fd1175 0x14ec4854911849a 0x242c48886669217 0x199a488c6210a76))) (q (q (w 0x245616b82dd049a 0x1df434085771221 0x145414281869223 0x142448586670f5a) (w 0x145c1fc86211222 0x15dc259854b0c86 0x12bc3be86870d02 0x19ec33784950622)) (q (w 0x2404484490b8cea 0x117c2308029032e 0x97c0c3851f08ee 0x10dc282850d094e) (w 0xc441a184b31216 0x19bc33d8643092a 0x3f41ef44958a96 0x242e18a83a89213)))) (q (q (q (w 0x15ba488c3fb07b9 0x24661fc8917902a 0x1a1c33a853b0a2e 0x246c26586709237) (w 0x15ec335491b8cfa 0x246e343891b123b 0x9f248fc32f094d 0x1182490c467004e)) (q (w 0x249623b89238362 0x145418884b3030d 0x76c2534927872e 0x24ae0cb84609253) (w 0x90c283492d88ee 0x166c17e492f8a2a 0x117c23b89268b37 0x1405883190a0e))) (q (q (w 0x165a493c4370a96 0x7b425383390006 0x249c1c7830b0976 0x125448d84370a96) (w 0x165e321867b0cde 0x117c23080290631 0x117c3c78466924f 0x24c607e82988f1f)) (q (w 0x5ec1c7830b0331 0xc64242800502fa 0x12543378643124e 0x246c21b85970f1e) (w 0x11bc29945978cf6 0x24a619c89289267 0xc18c81a308cd 0x61c12182471252)))))) (q (q (q (q (q (w 0x10dc2a5892708e6 0x12bc18883970a0e 0x19ec32185970962 0x10dc24a854b0cde) (w 0xf9c48844959236 0x19a407e829a8b2f 0x24a606581289223 0x15ba17ec59d05f9)) (q (w 0x113a2cec53b080e 0x15f4291444f862a 0xde4277493588d6 0x24e60348360926f) (w 0xf8249dc3b10829 0x1a1a49ec54901f2 0x2454310493f923a 0x2506235844e922b))) (q (q (w 0x10524a1c0bf074d 0x13419c4945828a 0x2526250849f128f 0x252e215839b0859) (w 0x251e337830b128d 0x11dc0c381cf1221 0x14ec4938621122a 0x251c33a868711ca)) (q (w 0x8e40e1866f0cf6 0x143424f850504be 0x152c48d87ef086e 0x13a2321c643092a) (w 0x15dc2b7491188de 0x246e07b83de922b 0x1a1c29d85fd080a 0xac40258338928f)))) (q (q (q (w 0x14ec47a494d894a 0x1a1c33a81170ce2 0xbec21d494f902a 0x6ce0d987ae8877) (w 0x95a21cc1710871 0x5ac0d1425782de 0xe3e17c838e8347 0x10f228ec44b0a39)) (q (w 0xbd418d443d82e2 0xc6617a83188637 0x76a12ac16f04a9 0x5b40ee41db82da) (w 0x7860b681e083bb 0xce20efc16d03bd 0xbe41c8433985ee 0x69e0b581a68723))) (q (q (w 0x94a28dc44b0a35 0x112c3d6425382de 0x147e225851e8f5b 0xcea0f1c16d03c5) (w 0x111c240433b85ee 0x121622384848903 0x12da25dc4490975 0x111c24144b78892)) (q (w 0x1ebe0b787b28907 0x22ba3d9c16d10ad 0x152c3f7485785ea 0x11b6220846c8fdf) (w 0x8f23c2c5870f09 0x110c256416782ce 0x5960b2818c847b 0x232a0b4c1690869))))) (q (q (q (q (w 0xb343d5418d880e 0x110e29d88bc886b 0x2256c3f11189 0x5c4417400185de) (w 0x20be16e826e8f57 0x1052457c53b07b9 0x103446b48bd8b0e 0x232e1fd890c918b)) (q (w 0xf7a4a8c4010251 0x5dc3ef43fb87f6 0x202e2bd880a8fbf 0x2072471c3b911c5) (w 0x1c0cc481d90fa 0x163e2c781728333 0x164a0b9c59102e5 0x16b40b945918b56))) (q (q (w 0x164e2d4859a82e7 0x5217ec5a105f9 0x5e400a416b82d6 0x5c60b8801482f3) (w 0x520b6c16d0029 0x5dc00a416f82de 0x166e30f801482ef 0x522d0c6570029)) (q (w 0x197400a45a98cbe 0x16b633080148b57 0x5230fc6590029 0x1c0c340158b6a) (w 0x360068186800f 0x61a008c011030d 0xbcc0b441878c9a 0xbec21c4169887e)))) (q (q (q (w 0x10f6222843c8873 0x61a0b8c2fb02e1 0x18ac2cd41878dda 0x168637885a08b37) (w 0x16aa2d4c6fb0b51 0x1bfc2d645ab8df2 0x16d637a861e8b5b 0x10d200ac5c10029)) (q (w 0x102c47d44358af6 0x193602487aa8c3f 0x232a32bc1431189 0x15e42ce46598af2) (w 0x66622481988b3b 0x1976343891d129d 0xbf61dd83b305f9 0xe3a1d9c1a104a5))) (q (q (w 0x14b43d643bb8162 0xc2c1c780b10a0e 0x127c02689270672 0x190c32e84370fde) (w 0x1976337854b092a 0x197e26283331225 0x5ba330c4c50add 0x18823d5c00d000e)) (q (w 0x15142b7487d880e 0x244e1a684ee91f7 0xac415681e903bd 0x1ef24a7c00b015e) (w 0x3f414b47bd8576 0x255619983e292a7 0x187a4abc0cf0755 0xe54458495981ee)))))))) (q (q (q (q (q (q (q (w 0x141c1cb850c9163 0x20be06a882e92b7 0x15ba47dc4c711f5 0x7cc425495d898e) (w 0x4724afc4e909e2 0xaf44554961807e 0x258e4ae867e9157 0x14d42a6867105ae)) (q (w 0x24ca4b2c65d0ae6 0x45c4b249678a26 0x25a61f688ce92cb 0x151433884c71231) (w 0x197433f89650cea 0x2466055838e8cbb 0x17742db80cd11dd 0x24e24b2c15b02ba))) (q (q (w 0x574215493986e2 0x25b61f9837712d7 0x25be1f682c30ab5 0x206a4b8c85f09dd) (w 0x206e0068011000e 0x22da4b9c3870a11 0x11bc4684975827a 0x11bc42c84f092ef)) (q (w 0x25ee06a812c92f3 0x259a4bec2b31185 0x24fc32e497f878a 0x24fe21984f68cbb) (w 0x246a4c0c541117d 0xf9433986210716 0x19d42a083f10bfa 0x19bc33d83110d06)))) (q (q (q (w 0x21f633a887d0cba 0xf7a4c1c43109ed 0xccc45749858a82 0x2626219844e930f) (w 0x113a4c5c0f907bd 0x15042b7498d898a 0x264611c84fa931f 0x19c42608815131d)) (q (w 0x264e32e86830d02 0xefc4cac0cd0755 0x56c2ee8621132f 0xfb416185589333) (w 0x2676288899b8a82 0x266e288899b0cd5 0x129c4cfc1ed0975 0x268e260856e9343))) (q (q (w 0x1e3c33e49a58ce2 0x26a64ca8620934f 0x249a4d5c02102d5 0x260c4d6c94909c2) (w 0x132c263867d0cfe 0x26c628784f6935f 0x26bc4c749b38862 0xe2c40a86870a22)) (q (w 0x19bc21786710ce6 0x1a0c2a0868510fa 0x26a24c9c9930cba 0x26be339838b0762) (w 0xf1c2ee865d0d06 0x19bc33d83111326 0x26d61df883a9327 0x17f403480f70255))))) (q (q (q (q (w 0x57c0ad85b70c42 0x4c41df85dd136f 0x26de09889b69373 0x26e44db89a90bb9) (w 0x26a6338838b102a 0x11b24dbc8890d0d 0x19ca0b9c1730b4a 0x1974341846d9352)) (q (w 0x242e1c5890a8b4b 0x169634285a51325 0x15ba49ac5111269 0x36407849938a7e) (w 0xc4c18a89a69353 0x269434049a78cf6 0x26e62a1856e934b 0x19d24ddc13b116d))) (q (q (w 0x266c2fe45a58b4a 0x169608b85a49337 0xd76263833306b9 0x16da256c4ad1335) (w 0x3f4256838111ae 0x15c42a786870cd2 0x205431086710262 0x19c429a881512c6)) (q (w 0x16942b884270852 0x19ec188887d0d0a 0x12b632e86830cde 0x19d2000c33d0001) (w 0xfb4429433d895a 0xf1c4d785dc895b 0x19bc33d8311067a 0xcf633a865d0d06)))) (q (q (q (w 0xcf22d2c2bb1185 0x268c340433d822e 0x235e2a089a490a7 0x26cc4d6499b8cea) (w 0xe2c2a0866f1266 0x266c47a86730cea 0x19d42a08671085e 0x21f440a865d0d06)) (q (w 0x19ec188833d078a 0x23ec33f499b8cde 0x19c433a88151336 0x26b61c584f69337) (w 0x202c4bc84cb0cf9 0x4b2407c687101e 0x259440749af819a 0x19cc31088d70cd6))) (q (q (w 0x4c419e85730846 0x1a0c33a88151336 0x249a407c6710cba 0x12c427548d788de) (w 0x4c43da866a92cb 0x10a440a854f0cd2 0xf1443e880f0ae2 0xcf4337867b0622)) (q (w 0x2054338853512c6 0xcf608b8687101e 0xf941f9891b0bf9 0x1a0c1c58541067a) (w 0xfb41ef47b58cba 0x15044db480f81ee 0xd7a43ec49f0862 0x19fc21e8333134e)))))) (q (q (q (q (q (w 0xe2c342866f10fa 0x16dc03486830ce6 0x19c434084c10c42 0xddc19f834906ea) (w 0x18843da842f06ce 0xcf445185710ce6 0x15044d1435f8cba 0x17f41f689468b6f)) (q (w 0x1a0c23686848f6b 0xd7e33a835f0cba 0x312236c54107b9 0x21f609281210146) (w 0x1a043ccc79909d1 0xd341a3898f0982 0x214a451c5110762 0x228c2a0842b06ea))) (q (q (w 0x1974341833d0ce2 0x144425787989147 0x107c4d289630f33 0x1504338833d1146) (w 0x1a1432e86830762 0xd7c33a88150d0e 0x206e33d881a9147 0x15bc1ee83550825)) (q (w 0x23de47b86209237 0x206a4a3c38b1235 0x79411e499b845e 0x117a0f2c5550faa) (w 0x97c156423d88e2 0x13e621884f8934b 0x79247bc8f7082d 0x19e41b485930b4e)))) (q (q (q (w 0x144447b84c70cda 0xf041e185b70d0e 0xf721e0c685131e 0x7942d385930712) (w 0x131c1aa836b06d2 0x19e434384130a22 0x263c2db86850cda 0x25220f2c8eb0782)) (q (w 0xc742744369860a 0x10dc472436b8642 0xc1c47a83898a96 0x794341867b092a) (w 0x258c418891b070e 0x238421b867c8783 0x152c32183051292 0x246c1c386830cde))) (q (q (w 0x20c40f283c112c6 0xf0621b849e83cb 0xb8a0f2c8eb03c9 0xc1c32143dd828a) (w 0x19d224ac67b0712 0x14d42b941e583ca 0x119c19084608b27 0x16de134851e8b4f)) (q (w 0xac4157825b04a9 0x19e608082ae8c87 0x23f433a483183b2 0x227421541e583ca) (w 0xf344ca85dc91d7 0x227421788f78762 0x79433b867b0cde 0x188442983070ce6))))) (q (q (q (q (w 0x12b42fe89991146 0x19d41c586870a22 0x1a140f286770ce6 0x261407e8620895b) (w 0x19d41c584ad07ca 0x12b633486830ce6 0x442fec2650a0d 0x13c40d784b10162)) (q (w 0x11c42d38949071e 0x19ec3378437092a 0x12562a58307060a 0x19ec337889d11ea) (w 0x19dc256865d060e 0xe3a256c96303ca 0x214a47ec3390016 0x11c444744ad895a))) (q (q (w 0x246e2a78572911f 0xd7a256c963095a 0x1ed21afc8a30842 0x79433b86851332) (w 0x19f23dac6730716 0xf944c784cb111e 0xdec47b87b5085e 0x188433a838b06be)) (q (w 0x1a143418511095a 0x79433b86730d0e 0x11c424a895e86bf 0x1974182837b11ea) (w 0x7960f2867706be 0x12ea1afc0b1129d 0x7944294495839e 0x22620f2c6870b1a)))) (q (q (q (w 0x257a24ac4a7092a 0x267a256c30508e2 0x1a1624f84a7069a 0x105a3dac86d12f1) (w 0xa40d1486d86da 0x95a447c46108be 0xe0a44cc27d04b2 0x13ac27481b71336)) (q (w 0x23de23c83109147 0x252622f831f124d 0xf261e883c90621 0x24cc1d0c3a11121) (w 0xd1c3bd43d188de 0x11e4448477b8736 0x12bc274494f860e 0x26160db881a92f3))) (q (q (w 0xaac15780ad04a9 0xc1c19288909333 0xa2c258881a9337 0x253c44885191146) (w 0x19f4340846f1266 0x228e33d84cb0982 0x1a04185846f1121 0x132c26088a30cfa)) (q (w 0x17740f2856f0cf6 0x1a1c1f389470772 0x19dc34186750a82 0x228e125827c8bbb) (w 0x267e162823f0559 0x23d22eec5dd0ce5 0xcf4185889108de 0x17742a0867b129e))))))) (q (q (q (q (q (q (w 0x177633a868303ca 0xcf6183830b0679 0x1a0c2a085dd10a5 0x13043fd45dd8cea) (w 0x5f428e47fb8996 0x15044ae49a78902 0x177433a867f0d06 0x15044a386728bbb)) (q (w 0xf9c2ee83b10d06 0x251e33b86870cea 0x15044aec7fb0add 0x26ce33a868303ca) (w 0x214c4bcc89d12f1 0x19ec443833d0a82 0x17740f289470cde 0x258c4d986750d06))) (q (q (w 0x177634186750a82 0x214e33784371291 0x19a412681cf0555 0x206c2ac82b30576) (w 0x19a62a582850cd6 0x1ed24a3c925111d 0x3244a847b58576 0x7bc0f8812492a3)) (q (w 0x26de12682ac9367 0x257629d895d03c9 0x258c2ee885311e9 0x214e33a853b12ba) (w 0x23d628a82470a11 0x19a2429c8530d0d 0x24cc4a3850f0a2a 0x19f4340867f086e)))) (q (q (q (w 0x23e426584c1098e 0x177429d83e712ba 0x1a1c429867703ca 0x12c44c246698cea) (w 0x141a33bc4e909e2 0x268a33ec5050776 0x257a2c6c6870b1a 0x11e429985150cee)) (q (w 0x19bc2c68681113a 0xf2c182833d0cf6 0x79433485dd0cba 0xcf61c583a883cb) (w 0x76a0f2c1e50ce1 0x8bc277458d83da 0xee44ab45dd8962 0x19be14389468cd3))) (q (q (w 0xab233bc53f0cc1 0x9a4156467b8152 0x1a0628887d48cff 0x144420984d30aa9) (w 0x134e0db84f08827 0xda3eac0d50319 0x944158401d803a 0x9343d6850890a7)) (q (w 0x257611c84fc92af 0xeaa4b1c51b074d 0x1ea415649858716 0x26f606689849347) (w 0x796343891d03c9 0x13a2236c38b08d9 0x117a48ec311069a 0x10c422849bf88de))))) (q (q (q (q (w 0x270e2b0883a9383 0x1a424e2c4370f1d 0x22f24e3c69d098e 0x74c15749c987ce) (w 0x27361f788bc9397 0x129a4e7c1d50561 0xf9c34a49d1886e 0x137625e84dc93a7)) (q (w 0x8422c5c5390b15 0x87c17249d590b2 0x276615f82e293af 0x86610c821b0b1d) (w 0x86e1f983f10621 0x276e157825b0561 0x1a64008800d0c89 0x25164a2868a93bb))) (q (q (w 0x1a2c2dc8155121d 0x177c34b882b045a 0x1a6434783c90796 0xc142b4855f0762) (w 0x133c33384c10d3e 0x157c1d88526921f 0x243c4efc6a30a22 0x1a743c086a10d4a)) (q (w 0xc7c265869b098e 0x274c352490f8652 0x27860a2868a93a7 0xec44a2c9450c45) (w 0x274e4e985690abe 0x1a424f1c2c5055d 0x157c486490f921e 0x1c4ee49e58ad2)))) (q (q (q (w 0x27944f0862293bb 0x23344ca85de93c3 0x1a4c311838b0f32 0x1a3c35189e10d2e) (w 0x15a42af83b10d32 0x11bc34d4799938e 0x221c34889790996 0x265634c868f078a)) (q (w 0x265434b83e71289 0x15a42af83b10f32 0x1a9434a86a1138e 0x1a6c26586908f33) (w 0xe741c98504928b 0x81c2678666932b 0x12bc27787ef0d22 0x10dc23389950622))) (q (q (w 0x1a3c3cc854b128a 0x1e664e3890f0d32 0x251634f84c10d21 0x1dc10947998f32) (w 0x15ac07e865693c3 0x15a42af88ec8caf 0x188a476c69506ce 0x1fb434486950cae)) (q (w 0xcfc1ba85b90d2e 0x1a7c3cc83790692 0x195e26786670982 0x107c34b88ed0d49) (w 0x23b62b987990762 0x124e22f849309d5 0xf14249822d0705 0x1a9435089df08de)))))) (q (q (q (q (q (w 0x1a6c3cc88ed0a96 0x199c260869f0996 0x243c32b8311099e 0x842249c68f0d32) (w 0x7541574657845a 0x1e463c8868a8f33 0x2652249c4930d21 0x89c10848ed886e)) (q (w 0x124e24989c693bf 0x1a924f2c393071d 0xcf434949e78f7a 0x124c18985690762) (w 0xcf634a854b0d42 0x1ece10987b30429 0x27a61e28979110d 0xd9c1bc87910b71))) (q (q (w 0x157c1d884af1222 0x11bc4f486970ad2 0x130434f84cb0d36 0x1a6434884c70d3a) (w 0x8b410947918d1e 0x8524f6c38313d7 0xa44f68911092e 0x1e4418c89270046)) (q (w 0x1a64347846f13d2 0x131c34e8493121e 0x130434f84cb0d36 0x1e4634884cf0cce) (w 0x1a724f6c19308c1 0xcf634884c7067a 0x7540a089e70d11 0x8b410a868b0b72)))) (q (q (q (w 0x188c0118029042e 0x15cc20f831909de 0x1a74249890f0abe 0x1a5c2678667098e) (w 0x1a44260869f13a6 0x23b441d86a08927 0x124c25783110d4a 0x1a7c3c886a3067a)) (q (w 0x132c260869d0d36 0x157c4878691098e 0xcf61d886990d1e 0xce2249c3931231) (w 0x1e4625384a10686 0xab2487c69913b9 0x3fc08f491984a2 0xb4c2c3856e93a7))) (q (q (w 0x274e05c89d293bb 0x28e09080a30249 0x26c0e0832b11b9 0x23760da81a68383) (w 0x26861e084371341 0x279e12385150a0d 0xaaa4f7c193041d 0x1824f8c2af015a)) (q (w 0x27ce08e811f03ea 0x4aa4fac33307c1 0x17ea4fbc0f7080e 0xe84299414d829a) (w 0x22444d388968743 0x26c64d88532934f 0x209a42ec85d08c9 0x9f24fcc17b044e))))) (q (q (q (q (w 0xcfc1c1495d92ba 0x27f612d82ca93f7 0x2a40b749ff83de 0x141412f82529403) (w 0x74c3214a038a1a 0x5b40b58214940b 0x119c0da81a2940f 0x11ac39c4a0988be)) (q (w 0x129c2c6849e9417 0x8ec15886ac8b1b 0x8c2334a0d8472 0x11bc2304a0f8042) (w 0x284e23c84e89423 0xd0e2508343094d 0x16ca50ac9950cf9 0x170a50bc06b00e6))) (q (q (w 0x285e50b862d00ce 0x137a08bc11703c9 0x1fac3454a1986e2 0x1cc09647838f06) (w 0x286e06a83aa8fd7 0x1b3431381430b79 0x18b407a8608943b 0x12c42504a1f8d5a)) (q (w 0xabc02583389443 0xd0c25081f7094e 0x22d412c87ab039e 0xbe428380b10f5e) (w 0x141450a8533088e 0xc18c8a088f5f 0x16143b74a158672 0x28962a687ae9447)))) (q (q (q (w 0x1d4400680070b51 0x28a631a8010944f 0x1ad400680070c91 0x3400386549457) (w 0xb5616a8622945b 0x28be2b6856707c1 0x1c0b6816b041d 0x32518c187001a)) (q (w 0x1a519c59b0c6a 0x28a4519ca330c6a 0x83c02189aa9453 0xe2c1fd49ab8422) (w 0x28ae0088a2a946b 0xabc154854d04a9 0x28de4f889aa84ab 0xaba518c0111461))) (q (q (w 0x28e60e38a37946e 0x28ee31586351462 0x1e6e3cd82d30fc1 0x1400881ef0fbd) (w 0xba60a582e88fc3 0x28ca51ec38b09f5 0x18ac3f082af038e 0x220431b47e18c6a)) (q (w 0x137251fc561141e 0x18ec3168a4186e2 0x28cc11282270b66 0x153c31c82170ac2) (w 0x1f8631287e10c82 0x4412581e70551 0x1f8631a86250fc2 0x28ce16183ed0b15))))))))) (q (q (q (q (q (q (q (q (w 0x166c0cd8a3f0429 0x144451985fb0202 0x18e421e863d0c62 0x15842a7854d0c82) (w 0x13e451f4a438c56 0x18f432085670a22 0x66c11c824d042a 0x18fc31587df0556)) (q (w 0x3fc51985fa947f 0x1904522c6390c62 0x18ec51f854f1486 0x79c0f782270fc2) (w 0x28a431f86250ac2 0x153c5228a428fc3 0x71c2b08a3b0552 0xba42fd4a3f9452))) (q (q (w 0x158451f82b3058e 0xba6111863f1452 0xccc31787f7115d 0x18e431885fb07da) (w 0x28ec154854f01fe 0x18b451481c70ada 0x15344108450947f 0x290e2b5854f08a3)) (q (w 0x255a522c5610b15 0x12844a6843b0616 0x18c41f68a450c72 0x17ec52182b1015e) (w 0x28fc15982c703ee 0xba42d980750b36 0x84431f862b08d6 0x67431b819b0312)))) (q (q (q (w 0x190451481c7041e 0x2144161855685d3 0x26ac07f863d0bf6 0x7dc51d82a90a9a) (w 0xba431d88270952 0x83c0ce82750c82 0x18ac2b385610fc2 0x189451481c70c6a)) (q (w 0x9fc40a87cf0c4e 0xba63cd8283050e 0x1c235c0110c95 0x1f8636781c703a6) (w 0x283a440c5611101 0x3423544f989f2 0x26aa235c6cf000e 0x13e43ef494d844e))) (q (q (w 0x1b5444086d1042a 0x9d436b8511129a 0xaac1578239049a 0xa1c36c86c50ace) (w 0x20543e786a70fc2 0x1e6c13f828308d6 0x13e617482d30db6 0x255e0cd80d904f9)) (q (w 0x40430183ed0aa9 0x158415289570c96 0x1b5c28886cb0ace 0x153c36984ab0a9a) (w 0x29062b08a40947f 0x85c11285bd0d8e 0x28fc1548275041e 0x20543f082870db2))))) (q (q (q (q (w 0x1e6c13f828308d6 0x13e42a786d30db6 0xba416987cf0d4e 0x28fe13a82a889f3) (w 0x1b54113894d041e 0x1a9c3f086c509f2 0xb4c23588150f9e 0x1e6c13f828305d2)) (q (w 0x203c1c586c889f3 0x180c169856d0ace 0x153407f86d70d96 0x13e412589f10552) (w 0x20543e786a70fc2 0x1b6c3cd827f0506 0x1b5227cc2e905a6 0x144436888271102))) (q (q (w 0x153410786d7033a 0x1b524a6c6d90d9e 0x1b3c288888113f2 0x220616986d10db2) (w 0x290e283895b0f59 0x121c21c88810dae 0x229a440c2d30db6 0x1b2c28488a787da)) (q (w 0x12844d5843b015e 0x9d415888810da6 0x1b142b38561033a 0x253410782d30db6) (w 0x7bc16381f70c06 0x11ac36d84f90566 0xba416986a70fc2 0x1e6c13f82870506)))) (q (q (q (w 0x212a174c7cf102a 0x13e627584f10692 0xab2440ca410da9 0xc624a6c2b103d2) (w 0x10dc2334a478b4e 0x1b4418a86c89493 0x293621b84609497 0x83a527c2610555)) (q (w 0x28d2528c1b70362 0xe541c74a538ace 0x1eca52ac509072b 0xaba52bc2150396) (w 0x293a52cc1c710e2 0xfa430e4a4f84b2 0xfa45294a5b87ce 0x297e0b5827c94bb))) (q (q (w 0x1e42530c89d09e1 0xf9c1fd4a638a9e 0x24662a6891887f7 0x296c30683ef0e75) (w 0x296e43a871287df 0x174a532c3ef0829 0x149a533c5d70a22 0x153c0ef4a698ac2)) (q (w 0x1a4c16d867294d7 0x298e0ea8a6294db 0x25ca537c1d5094d 0xc1c1fb49738a1e) (w 0xfbc4194a71860a 0x20ce53888a887df 0x2942454c85114d1 0x2bc2844a6983aa)))))) (q (q (q (q (q (w 0x18ba538c9190a9a 0x18f44288527077e 0x29d6255863894e7 0x29de10781d509f1) (w 0x29e6507819f0425 0x28a453dc19113c1 0x18ac0e381d302da 0x1dc03a816a94fb)) (q (w 0x18ac53e8211041e 0x29fe1f6863094fb 0x8a40c880770419 0x153421e84608323) (w 0xdf41884a818a9e 0x941094a8386ee 0x89c5144a85803e 0x152c21d4a878456))) (q (q (w 0x28ea544c4a50946 0x7cc0bd81810a9e 0x229c3184a8b83ee 0x2bc2fd86410a12) (w 0xacc0f782c71356 0x18ac12682ab0562 0x2a360e58a20914f 0xe0a547c4c309bd)) (q (w 0x7cc1074a918616 0x14ec3184a9383da 0x1140f04a958c82 0x5ec5288a978426) (w 0x28a254cc1b70362 0x3c254dc22f0462 0x22742564a9d8066 0x13aa54fc30705fe)))) (q (q (q (w 0x11641074aa188de 0x2a96202898e9547 0x109a4c5c5491315 0x198431c4aa7913a) (w 0x2aa62a286308cc3 0x2722555c37f0621 0x18c23d1c4110f46 0xc7c3c049c987ce)) (q (w 0x1f341d4431f8652 0x2ab64928a288653 0x17ea557c47708c1 0x22ac0fc81f70246) (w 0x190429d84a90976 0x11840dd82129157 0xc2c1dd88e49563 0x1342a586350672))) (q (q (w 0x141c74ab3886e 0x256c1b48ab58632 0x18ac24d8ab30a1a 0x23921b4c4370a96) (w 0xd0c31a830711fa 0x2ace21b854b06d2 0xce455bc0030631 0xda41a18ab31573)) (q (w 0x23921b4c4370a96 0x2ace21b854b156a 0x138c123821303b5 0xf040f689a10332) (w 0x256c1858a0f094e 0x116c55984370a96 0x18ac55b89270632 0x6661b484370c6a))))) (q (q (q (q (w 0x66418387ad0cf9 0x2ab20ccc4370a96 0x23f41e084a703da 0x144c21b854b060a) (w 0x144c55a81990a2a 0x24040ed43698332 0x11dc23080290326 0x66421b862b1452)) (q (w 0xa4127859a9567 0x14b455bc461111e 0xd0c559817b0396 0x144c31a862b0622) (w 0x152c28681990a2a 0x1f5c48a4ab3886e 0x5ec55b8a8d0c76 0x2ab429e84370a96))) (q (q (w 0x1ea4127862505aa 0x11d418b87cd0b36 0x14541b4850d1566 0x66421b854b0c56) (w 0xb5447f43698c82 0x141c4f382430c4a 0x18ec2bb854b086e 0xc2c19c42d588de)) (q (w 0x141452b858d156a 0x2892559c4370a96 0xb545148ab3049a 0xa4493881908ee) (w 0x1f342cd8317141e 0xda428285070162 0x10dc2a5862b0c82 0x11d418c42d58332)))) (q (q (q (w 0xc28289e50a66 0x152c0cc82d50016 0x9d42d34317886e 0xc5c289831106d3) (w 0x24b451481d10686 0xb5431a862b0486 0xc5e21b854b0332 0x24944a38a8b1451)) (q (w 0x12841a1831108ea 0x144c28a82531202 0x10dc2a586350c56 0x66416a800b0006) (w 0x152c18b87af062e 0x23f218bc199086e 0x256c28684a70686 0x23f621b854b062e))) (q (q (w 0x145447e81d11559 0x66416a83170a0e 0xc420ccc4370a96 0x268216ac4af08e2) (w 0x145416a8485060a 0x28a4121850712b6 0x75c0e883c11412 0x18d43158003009a)) (q (w 0x10dc23381b50a96 0x76a18bc1990f02 0x2c4123859b033e 0x60413285050a0e) (w 0xc5c0cc843708ce 0x14b428f48fd8a96 0x6643c088fd072e 0xece1d9859a872f))))))) (q (q (q (q (q (q (w 0xe5c28349018162 0x73c2a583171202 0x119c0da88fd1452 0xe5e0cc8781086e) (w 0xecc002824f1411 0xe5c28643b388ce 0x28a40e581cf0766 0x6d42a5831711fa)) (q (w 0x6643c0843708ce 0x6745458252862f 0x285c10143978302 0xb5c43280950b66) (w 0x66423381890766 0x1884261854b086e 0x16cc11084da8407 0x9345048a0f012a))) (q (q (w 0xe5c31084c30406 0xc94195851f0a0e 0x6d42348485060e 0x12a40cc878108ce) (w 0x604320863b0aee 0xd0c25d81f903e6 0x152c21b83170942 0xc4428987ae812b)) (q (w 0xd0c0cc878108ea 0x18d421b854b062e 0x12c45541f98c56 0x7e412686250766) (w 0x14141cb83990c62 0xc4428988b112b6 0x15dc0c0809508ea 0x18d4315863b0976)))) (q (q (q (w 0x12840cc84670f02 0x152c18b84a70686 0x256a04ac641086e 0x288416a8a2904b2) (w 0x6d431a862b012a 0x12840cc878108ce 0x2562a58437062e 0xb54514824912b5)) (q (w 0x6d431a862b1442 0x12840cc878108ce 0x2542a58437062e 0xc1c28989c483f3) (w 0x239423a83108407 0x18ac05885050406 0xd0c0cc87810c6a 0x25421b854b062e))) (q (q (w 0x60425d409583f2 0x256c18884750a3e 0xd0c0fc80950a0e 0x6643c083170942) (w 0x152c31a862b086e 0x189429e8640812b 0x22b43e286cc8333 0x1afc1df85e083f3)) (q (w 0x1a8c1df85de8407 0xc1c18583848443 0xcae1998768862f 0xe5e2f383b90e09) (w 0x1ec21d9c045041d 0xecc10944db83ae 0xc1446687be8767 0x1ec61c08a168c43))))) (q (q (q (q (w 0x1eba3dfc0950c79 0x6d410947af8a96 0x11ec27c47c58376 0x22b609989289157) (w 0x111421c81931461 0xabc0e98a0091fb 0xb3c3644901855a 0x18ca4a3c6931253)) (q (w 0x1e9e3d385b302ae 0xa5a512c3490949 0x1e9214bc2bd01ea 0xc2c1e947a58992) (w 0xbec21e4a8b860a 0x12e622484b8887b 0x1fea1e0c54b0781 0x152c47647fb899e))) (q (q (w 0x1e9e3d38a1c91db 0x1ef2418c54f1061 0x15dc26e47bd8af6 0x214e2a6885289bb) (w 0x1eaa4e9c2c513a5 0x15344f347ab8022 0x1a062ba868093cf 0x286a2c5c5770b15)) (q (w 0x100c4c24a1b8816 0x28760e589de930b 0x233a326c4450c99 0x101432f48cf880a) (w 0x203e203880e8cbf 0x1e824b4c40512d1 0x101448547a1880e 0x253e184894e9217)))) (q (q (q (w 0x25ea4ecc57513b1 0x10044ee497b8816 0x160e2c1886c8803 0x286216ac44905a9) (w 0x159c2b2486d8982 0x239641188e48acb 0x2602471c3fd11c5 0x15d441d49818806)) (q (w 0x12562a784949077 0x1e524d0c54b1341 0x53c4e649dd859e 0x22ae0bd88aa939b) (w 0x267250cc5750add 0x103449c499d8aea 0x265e20589969273 0xf8a556c57b0ab1))) (q (q (w 0x101c4de4ab38806 0x26f61688200880f 0x23fa55bc2cf05cd 0x102c4d748ff859a) (w 0x26be2c28a328817 0xea2519c4c71549 0xb443ca43a98812 0x104e2b48412954b)) (q (w 0x25c22b4c40d0add 0xb343da49718b02 0x1ec001807c859b 0x37400280de80f7) (w 0x1284026833880fb 0x61c3d540dd893e 0x1eae29d880e81bf 0x1e821fec3fd0cd1)))))) (q (q (q (q (q (w 0xb744bd42d985b2 0xffe1ff85828cd3 0x27e2128c25114e1 0x2c50245838306) (w 0x203e2c289dc8f6b 0x234a4eec5371431 0x101447d49f9898e 0x24e6260893891f7)) (q (w 0x11b247fc57b11fd 0x161455244038806 0x104e2af841288db 0x28aa166c5870599) (w 0x147c2834a058d6a 0x66c44c4a1992b6 0x29c6169856e9457 0x167a552c2c31559))) (q (q (w 0x239c18c459f897e 0x2372473c781086e 0x206a22dc02908b6 0x13bc22381f71462) (w 0xdbc2eb4abb89e2 0x7b40f0436f8e2e 0x212a55ec20f0766 0x4c3254abf860a)) (q (w 0xcfc19c4ac1801e 0x294e1f38a529587 0x2b16186844901b9 0x11242754ac7888a) (w 0xc543b04ac9888e 0x2afc2414acb8e2e 0x2b36057850c957f 0x93c23581c902ed)))) (q (q (q (w 0x10f2560cac10486 0x169c242449d893a 0x22c433e448588c2 0x127c02681da959f) (w 0x79c0ed4ad18942 0x2b4e3f783c1009a 0x2aca56ac3a50189 0x2b662b38ad78716)) (q (w 0x2b6e25083430975 0x16b2503c011140d 0x1d4c003800d0022 0x291e523846695bb) (w 0x1caa56fc43d0909 0x2002570c7270a22 0xd444af4ae390ee 0xccc247495f89d2))) (q (q (w 0x2b9e053810295cb 0x1a4a574c1cb041d 0x294c3e442218442 0x29ac15645a98b52) (w 0x294e00580a70552 0x13aa517c3ed145d 0xfb43404a6b892e 0x2bb643b84f095d7)) (q (w 0x290a577c54d0555 0xfb44c04af1849a 0xdc426e498181ee 0x2bd6002810295e7) (w 0x1c006801102e1 0x6742424af7888a 0x2bee11f80de95f3 0x1daa57ec01102d5))))) (q (q (q (q (w 0x40a57fc76f0a22 0x2c064f882af0096 0x28da581c7f70c5d 0x2c1e2a78b0583aa) (w 0x1252584c19f0875 0x125617d82f70602 0x2bea585c3ed0b15 0x2c3615882af058e)) (q (w 0x2c3e162823f0551 0x2bba588c0770429 0x3fc1544aef849a 0x2c561408a289627) (w 0x119454080230fbd 0x67440b81c71006 0x85c2b0886c8fbf 0x67410782250b66))) (q (q (w 0x18b43e78625038e 0x7bc31d87df08d2 0x71c0ce820f150e 0x189414282811452) (w 0x290432047df8f9e 0xaac436c54f0c72 0x18e457986409483 0x18b42d982a50942)) (q (w 0xa9443682ae854b 0x71c31685b31482 0x21b65438814854b 0x1182520c54f0941) (w 0x20fc31f4a81837e 0x21342878a29050a 0x2ac053862f0a12 0x15344508a850b36)))) (q (q (q (w 0x71c3cd8561049a 0x1f3c312881503a6 0x18ba58bc2e90bb6 0x228c31f80c911d2) (w 0x2a042cd8313162a 0x18942b68a0f08ce 0x15b617485db0f9e 0x23a6316890b0c61)) (q (w 0x17f2454c8a90c7d 0x63c0ce8a290872 0x1e6c126854d162e 0x189440a81c703aa) (w 0xa1458a45fd8f9e 0x18fc1df88e89503 0x84c2b686371502 0x176c0e981c70f36))) (q (q (w 0x75427a843d05d2 0x18bc40a87cf0c4a 0x18fc1df88a88adb 0x15b40c78a290502) (w 0x1f3c31281c70f36 0x18bc17485db102a 0x22a652888148adb 0x2912474c2b30555)) (q (w 0xb1c2fd863107da 0x29163e786250566 0x153c25088a70875 0x6740fb85670ac2) (w 0x18940e381ef041e 0xe0420748a78f9e 0xac42b9804300f2 0x11a422887cf0c4a)))))))) (q (q (q (q (q (q (q (w 0x291431d84eb1576 0x9d431b88a70c72 0x83c0108189033a 0x71c0f781f710e2) (w 0x18942b582611452 0x189c16888150f9e 0x166c07f805e88a3 0xec043834b0552)) (q (w 0x8440fd819b04ea 0x604543820f09de 0x17e3e78625038e 0x17ec07f81010b35) (w 0x66c13a82a9135e 0x20540e384510c4e 0x1894318854f0c72 0x89415248a78f9e))) (q (q (w 0x18ec453820f042e 0x2bbc2a7843d00be 0x18942288815038e 0x25bc2fd405f8f9e) (w 0xaa4021859b01fe 0x83c108819b04ea 0x158402f84a903e6 0x20540e386270ace)) (q (w 0x1f3c312863108a2 0x894152863a80bf 0x28ec10b886d03e6 0x2bbc3ef843b00be) (w 0x18940c081c70522 0x114440a82e90f9e 0x10e45788a7280bf 0x18fc17485db0ac2)))) (q (q (q (w 0x20543e7862503aa 0x20041df8876854b 0x29c2cd80270c5e 0x74c152819d04fa) (w 0x18942b082ab055a 0x205417485db0f9e 0xefc4c242a58c7e 0x67442784608fbf)) (q (w 0x2c0c27b484f8ac2 0x153c410863d0ace 0x18dc3e786250a9a 0x18f421e8851109e) (w 0x18fc152854f0a9a 0x17c57d8a290502 0x1f3c312863508a2 0x15b431e405f902a))) (q (q (w 0x17c32042a58bfa 0x6c4152820e80bf 0x1e6c02f8815036e 0xac4021887080bf) (w 0x11460cd8214854b 0xaaa2b6c101161d 0x7bc1d942a5854a 0x208643287928bfb)) (q (w 0x213e56d81f30941 0x20ea436cabf09f1 0x25cc2ac4877877e 0x1a0431f43df87be) (w 0x25be25f8636914f 0x18f44b9c0950c71 0x28ee2c58638935f 0x29165278a5115ed))))) (q (q (q (q (w 0x29ce140828515ed 0x19fe2a6867f0669 0x16d2540c5111549 0x1d2c008800d000e) (w 0x2afe03482d89577 0x5b2581c1c713e1 0x61c587c011000e 0x2c5613e82610362)) (q (w 0x193a58bcaf71431 0x1c2c008800d000e 0xa663e782989633 0x2c6e26684c90eb1) (w 0x18323fec7fd03c9 0x4ac16c8b1d81ea 0x2636219898c963f 0x223a590c7cf0f49))) (q (q (w 0x13242474b2388de 0x2102592c547038a 0x3f458e48418a86 0x33c1dc8984963b) (w 0x35406585e8964f 0x47c01e80608197 0x1f3c435403d824a 0x3e407e85fa90d7)) (q (w 0x189406686ae9653 0x3343494b2b8bc2 0x1722596c0cb0bbe 0x52597c13b027e) (w 0x1c2d04015801a 0x2cc63a4800d0022 0x101a513c011144d 0x3541384b33877e)))) (q (q (q (w 0x2cd60e78aee84e3 0xfd259bc13d05c5 0x2ce608f811b00b6 0x224a59dc0670f11) (w 0xb4c02f48938716 0x2cfe16f805e967b 0xde1938089006d 0x2d0622584470a65)) (q (w 0x1dde43c87770da9 0x21e626784c90e1d 0x23325a1c1b70469 0x1c7c30583f30dc6) (w 0x2d1e0058252968b 0x25c04981b90469 0x17bc09e86368373 0x2d2659e86c6846b))) (q (q (w 0xbec17c830311c9 0xa241458b1891cb 0x2d3612685089697 0x2d3e18a84cb06c5) (w 0x2a4a446c1811119 0x18c16c4a93833a 0x2d4e40f856e96a3 0x28da5aac5410e31)) (q (w 0x8a43294b5783ee 0x87c3394b59844a 0x91612282ac96b7 0x121200bc01702c9) (w 0xa920b2c4610f8a 0x3fc3dd42a583a6 0x2d7e21b872096bb 0x20925b0c1d70421)))))) (q (q (q (q (q (w 0x283c523482580ea 0x2d960d7888e96c7 0xaec29e87cf1261 0x85c3de49318e32) (w 0x2abe0c98aae96cf 0x1f3c1714b69886e 0x2db615d857b16d7 0x70c31789310d91)) (q (w 0x2dbe16a84ee9263 0x2dc655081ed09f1 0x1aba5b9c38109dd 0x89c32949319262) (w 0x1f3c2b74b758456 0x23fa5bcc53d16ef 0x21542834b7b8f9a 0x14f43f784370952))) (q (q (w 0x15ba42ac2bb0af6 0x215440f857307f2 0x1b243e7853d0af6 0x21563e6856e87f3) (w 0x1c621fcc3f90e45 0x14f44a9c7cf12a6 0x1c9c11d82bb16fb 0xfe431786930d92)) (q (w 0x2dfe263870487f3 0x10b421483f11505 0x2e0e4b688cd1703 0x2e165bf8b7b0d91) (w 0x2e1e2e28b830c15 0x1abc4988b8507f1 0x24c65bf872287f3 0x50409b8b870e35)))) (q (q (q (w 0x1b8c38f8131028a 0x1f3449888fe970b 0x17a247fc6c90a96 0x18ba5c2c13d170a) (w 0x23fc393823b12a6 0xaec29e869307f2 0xe3a1fcc6af0d92 0x227247fc50d12b6)) (q (w 0x2a5c4f7495392fe 0xfe411c8b7c952f 0x18bc35786c90576 0x34e069858887f3) (w 0xa5e29e87cf052d 0x23725bec58705c9 0x1f3c3c348dd8042 0x12fc5af87228f0f))) (q (q (w 0x16442c74b5f897a 0x2e1e26287208b23 0x29825c4c381085d 0x2a0c2174b8b88f2) (w 0xfe61fc872a971b 0x2e3e47583c50851 0x21021cfc39f0249 0xf1c54148418f9e)) (q (w 0x2d4a5c8c4290856 0x151c5bb4b538f9a 0x2e4e10f87bc8a8f 0xc42592c3331649) (w 0x13bc4158b95869a 0x27462a589d0972f 0x3d615e80f51081 0x221a068c0d101a5))))) (q (q (q (q (w 0x34e215842d07e6 0x18ba5ccc0730409 0x2c41294b9b828a 0x25ae1c0896a8163) (w 0x2e5a5cecb2d0c5d 0x2d9c1094b978736 0x291a5a8cb51033a 0xf743174b67886e)) (q (w 0xaec38d85870f9e 0x12921eec6af0e56 0x23da2c3c1e703e6 0x23de27784f1096a) (w 0x23dc555c3791555 0x8c41178652973f 0x2e8e02c80969743 0x26e21eec3dd0d91))) (q (q (w 0x217c10749b98f9e 0x24ae0df892a974b 0xdfe238837f09e1 0x230a5d3c1e90fdd) (w 0x1caa5d4c2bb0f9e 0x2eae36486af16da 0xc425d6c07305b1 0x11c19c447d88fa)) (q (w 0x2ec64438428975f 0x26f25c8c15f1721 0x2e1431749bd80d6 0x2ed65d586c91767) (w 0x2ede1f8889d01a5 0x8b45dcc0ef0135 0x2b4c57085229777 0x25e444284ef08d2)))) (q (q (q (w 0x1ca4371871f095e 0x148c3d287228a47 0x16c5dd867300e6 0xf3c1e388cd079a) (w 0x1f3c371871f0762 0x1c14395857b0262 0x17a409b860b0d5e 0x5042e28381027a)) (q (w 0xf745d586c90c5e 0x1e961bf8b528a47 0xfcc188827f1742 0xe04291842f07e2) (w 0x4f430585c50bd2 0x1c7c31781370282 0xf741fc87cf0dc6 0x15ec29e8bab0262))) (q (q (w 0x148e36486af0e56 0x2eec3918b250ce5 0x1c7c466805b095e 0x1c6409886af0dc6) (w 0xe0427784a91756 0x1e941884ad387ba 0x2b4c21783f107e6 0x182c2e285e90702)) (q (w 0x1c1409b8141027a 0x15ec29182170c5e 0x1b8c38f872b0a7a 0x2eac09886af0f9e) (w 0x2d62291c6c907ba 0x233402d8bb904fe 0x1e96371871f085e 0x1b2439584350d5d))))))) (q (q (q (q (q (q (w 0x83c13c80f095a7 0x21c40f48077006e 0x9fc3298059024a 0x107c54180bf0506) (w 0x85c10f86730f4a 0xfe4371871f15a6 0x182c29187250262 0x17a40a085c5026e)) (q (w 0xf745da862f027a 0x161a291c6c91756 0xa0c32947a5808e 0x2b4c10b809b00b2) (w 0xfcc188803304fe 0x17a4291841d07e2 0x50409e860b0b8a 0x1c7c5da862f026e))) (q (q (w 0xf7436483f90dc6 0x18ba1eecbab0262 0x2b4e3058523826e 0x1e7e3cf88290eb1) (w 0x20a63b284c70e25 0x2c9629c853b0e65 0x243a5d5c5370e6d 0x13e25dac2c5058e)) (q (w 0x74c33c4bb9838e 0xab25ddc5710cf3 0x297a4bec23912fa 0x61c0088007001a) (w 0x7a41654a5f95f6 0x2ef62b882ad0562 0x2efe0fb81ed055d 0xf7a5e0c4c91325)))) (q (q (q (w 0x67452343df8a76 0xbb417883ae9787 0x2f1e23d84f0978b 0x25ba5e4c21d0f71) (w 0x25be3ff863b012a 0x48a50dc3b11435 0x14ec2ac403f807e 0x12cc252455987ce)) (q (w 0x2eae29d8baa8967 0x11525e5c2c30c11 0x2544024455862a 0x7545884bcd900e) (w 0x140428187ae9623 0x7dc0f78aa08a03 0x2f3e4ac861c8a07 0x29ea5e8c0730cd1))) (q (q (w 0x2f3c39d4a7b8452 0xb2e11f82ca979f 0x2f4e3b985410e75 0x1b2a5eac1cf0965) (w 0x133c3844bd78a76 0x2f6e25e873497b3 0x1c425e7cbcf0d49 0x15ba5eec4c7097a)) (q (w 0x2eac5e94bdf8f3e 0x2f4e266870c9757 0x132c3a44be1899e 0x111c376870b124e) (w 0x1f9a376c4450612 0x11dc23247e78ae2 0x15bc46f8bd297c7 0x2f4e112821091bf))))) (q (q (q (q (w 0x16c1884be5838e 0x2fa6261873497cf 0x2fae59680cf0bb5 0x84a5f6c1cf1441) (w 0x2c3a5f7c18f036e 0x1d92587c187001a 0x13ea5f8c5410a8a 0x15ba5f9c38b0a82)) (q (w 0x8c406f4b1b9636 0x9fc52f4bf5845e 0x208c3a84bf78506 0xaac3f381de97f3) (w 0x1d4451347e78ae2 0x2bdc58784a0944f 0x15143874bfb8ae2 0xf9449d4bfd8e0e))) (q (q (w 0x87610e89bc9277 0x26f626784c30e21 0x16f23c2c3670f09 0x2efa5ffc6c700d6) (w 0x27243204bbf8ae2 0x185c161876e9393 0x185c07b87349803 0x15c416289a49807)) (q (w 0x30164fb85fe934b 0x1cc2603c2c30d01 0x158c51e4c0988de 0x302e32c86c0947b) (w 0x1ef2606c53d0e75 0x15242b782d903fe 0x1c6406a869483ff 0x304629d86a4981f)))) (q (q (q (w 0x304e2e3853b0bad 0x2fda60acbab0add 0xa2457b4c178192 0xbec17a845e9833) (w 0xf5e1eb85649837 0x10522b2c22f1745 0x14ec39543d787ae 0x14ec3ba4ba38e32)) (q (w 0x307e4ac861a983b 0x2fc4399853f0e6d 0x30860e682ae97e3 0x2d724cfc571133d) (w 0xc57a4b5d8202 0xb8c3ca8c0095eb 0x2efc0e784a09847 0x7ac08d4c258ae2))) (q (q (w 0x309e2b882c7055e 0x30862b882c71841 0x523c2c7850135 0x37a00ac0070022) (w 0x140824c2984be 0x10dc4164c2b8006 0x187c348477d8efa 0x30be02d811c985b)) (q (w 0x472618c0330135 0x15246064c33817e 0x30d629d8716981b 0x1e523e1cc0d0f85) (w 0x15ec0ff47958b02 0x4dc4ac41ff85a6 0x73c25881fa981b 0x6fc4914c3780b2)))))) (q (q (q (q (q (w 0x1e462b887909247 0x2fda61cc5711331 0x35c2cd4c3b81ae 0x6840b84c3d81b2) (w 0x12bc49b4c3f8872 0x1cec2a28768926f 0x14ec39a4b25964a 0xb145144c418ede)) (q (w 0x12ac3884c43858e 0x1dec08e4c458e1e 0x18241628b18988f 0x312e16286529893) (w 0x3400380110b55 0x313e1c584fc989b 0x7a45684c518476 0x141a568c5710942))) (q (q (w 0x314e2b885050162 0x128262ac1f30121 0x15143654c5783ee 0x23fc05782ac98b3) (w 0x2f5c36d4c5b8a1a 0x317618289c497af 0x317e36589850d91 0x180a630c4cd0add)) (q (w 0xfa43014c638272 0x319e2a186a698cb 0x2c3a634c1010c95 0x31b60dd8c6b83ce) (w 0x31be393853f0e45 0x14fe29b853f0ed1 0x31c606f801111fd 0x31ce09c81430b61)))) (q (q (q (w 0x31d63b385450e71 0x141a63bc0df11fd 0x31e62b8825b04d2 0x2c5e2b880df162d) (w 0x16ca554caa90c71 0x19020a6cc73029a 0x14f43b94c7380e6 0x14dc35e4c7b8a86)) (q (w 0x2c3a63dcc7b0d82 0x2bdc2b88791158a 0x31f629d8730958b 0x31fe56d84ff0561) (w 0x1a6a640c1350c1d 0x4fc2f14c8392b2 0x5542ed4c85828a 0xee41eb4155828a))) (q (q (w 0x31da1ebc0cd0ade 0x28b263bc01115ee 0x1d3c6264a2d8022 0x321e039840a989b) (w 0x28b24fac54513e9 0x172c00a4a2d8e5e 0x27440f683c0802b 0x10541f3836e8783)) (q (w 0xee4395436f8832 0x3340c64c898bf2 0x50c0a985da9917 0x16cc09f85ae8287) (w 0xee42f741438286 0x3236208840e82a7 0x46c09083a30189 0x323e00f88a08747))))) (q (q (q (q (w 0x324639888cb0ec1 0x324e36080fd0e75 0x1cd264ac5510ae5 0x1daa64bc6bb05b2) (w 0x32663b6876f13ba 0x340c3800715f9 0x1ab42a4870695fb 0x327623984f89937)) (q (w 0x153459a843915e1 0x328663d856e993f 0x1992651c1bb08c1 0x129a652ca270a6e) (w 0xee43574b019602 0xc9c01c4ca78bc2 0xda01cc091012e 0x15345a640378032))) (q (q (w 0x1dde0fe8776969b 0x30825f5c26b17d5 0x1f3c14d4c218202 0x2a7e1848a9e8537) (w 0x23d219ac54d0669 0x153c41048f58a9a 0x10262048b4e9043 0x2f521aec40506b9)) (q (w 0x15144fc4b4f8a9e 0x25e6186897893f3 0x22b2529c0a914a5 0xbfc31048ad85ba) (w 0x19fe11f867e8c43 0x1dfa167c2cf166d 0x8bc61b477f85a2 0x11562658454966f)))) (q (q (q (w 0x266a413cac9104d 0x1534578499b8612 0x224e2a0889295e3 0x2c5258fc7cf163d) (w 0xc1c5c54b1583d2 0x2e0e0ac8b829717 0x2f2210ec4cf0439 0x50459d4bc98282)) (q (w 0x1e5616d87949677 0x149a5eac54118a1 0x133c1004c378afe 0x32a616882e098a3) (w 0x23da655c5750a49 0x60c5cf48f78306 0x103620687ea973f 0x14123f5c5371229))) (q (q (w 0x25e248ac4370a96 0xc2431049798602 0x9c616e82708c43 0x1562437c7cf10dd) (w 0xb1c59b45598af2 0x101620289f4966f 0x2e2a191c3231335 0xb7c64342ff85fe)) (q (w 0x27d62c0877e9337 0x2ada209c5630825 0x2b245cb4ab78b02 0x2e5e1178b9e9717) (w 0x2a42206c2df0819 0x7b45874a91860e 0x321e5aa8726973f 0x1aba656c2f90a09)))))))))) (q (q (q (q (q (w 0xaf457542038406 0x32be07c861c857b 0x32c635883ed0c01 0x16c2416c91b1059) (w 0x236c2ed4cb38276 0x236c0998cb291b7 0x10a41e388ea9967 0x32de1b88408996b)) (q (w 0x2b6a5e2cbc50dc1 0x5ac5234cb983ee 0x61c003800d0022 0x17c265ecaf71977) (w 0x1fa265fc723077e 0x92c0b74cc1831e 0x1abc1db86b29987 0x1d6c26587108d5f))) (q (q (w 0x125451b4cc58ef2 0x1d72663c54f03aa 0x1d82664c765098a 0x1c8a665c769098a) (w 0x21b44134b87970e 0x1cfc2658708904f 0x3336265871690db 0x102a667c43d141d)) (q (w 0x6fc242440b80d2 0x1724640863299a3 0x145c3cf414d829a 0x1d1c1db872a9903) (w 0x1ae426286b699a7 0x184c262861499ab 0x1cc4262873299af 0x336e09d85d499b3)))) (q (q (q (w 0x104a66ec3e70e61 0x18da209c73107ce 0x131c3864cdf8cc2 0x333666687608e1b) (w 0x236c2fd81470b65 0x12fc35b41479966 0x1abc35f48db8d76 0x32ce07c84048d5f)) (q (w 0x36c00980a71201 0x71c5874ce1950a 0x1adc49a86bc99c7 0xeca672c6c10d76) (w 0x1d45b04ce7831e 0x8440f5803896c3 0x32140aa862699d3 0x1b6c49a86d6990b))) (q (q (w 0xaa249ac6d10daa 0xb4c49a4ceb858e 0xaec2ac4ced80be 0x1dbc57f87350ab3) (w 0x10e433f8a1899df 0x19fe126854d1206 0x2992481c1a51141 0x2cf43534a658202)) (q (w 0xb4c3644cf18f9e 0x33b667683b700be 0x69606b81a51145 0x2fc2451c91b17bd) (w 0x228e67688a31236 0x4e433f81010c05 0x19fa5efc6270c96 0x5142cd85fb0202))))) (q (q (q (q (w 0x22f25efcbdf029e 0x236445145538aa6 0x1d84209875c9147 0x33c463d856f097e) (w 0x339449a8cef1146 0xedc1ee44139146 0x104e4518413126b 0x33c42c98c810add)) (q (w 0x1b22209c8a30826 0x316436948a3876e 0x180c07f8c6898b3 0x5b209cc6270272) (w 0x31a615782ad0496 0x320632485490ca9 0x189a672c5490d95 0x92c1584c6398c6))) (q (q (w 0x135c1734ced83aa 0x339435344d78832 0x319663286ca99cb 0x17ea26bc4d70add) (w 0x53e631814f028a 0x18b2631c1450b35 0x18da677c6c7028a 0x1b1a679c6d1028a)) (q (w 0x255636986cb12aa 0x53c09c80ff18c5 0x318e631864a8273 0x33d60cc814519c9) (w 0x229267bc2d30c7d 0x33dc2b748a58a9a 0x1db43af84bf0db2 0x307439c4cf78826)))) (q (q (q (w 0x104e67b8413183b 0xea267bc91b0871 0x19821d4c6c71496 0x198631b891b00be) (w 0xac41578a210595 0x2972165c54f03b2 0x1b5c364860301ee 0x28d45c34a5d85a6)) (q (w 0x332466b83e901ee 0x10ec1658a5d0ade 0x10cc44542cb8cfe 0x1b5c36486d30716) (w 0xf9c66543e98da2 0x2e1c1db8433882a 0xfa633f83e914e2 0x20540f28be1122d))) (q (w 0x222c11582109117 0x28842b68449001a 0x153c0ec84a110ca 0x198420982cb07d2) (w 0x165c67f0876 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,269902967976462551764787347462),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,810742502202146832),(11,10847144907794660253719),(14,900812295659192457),(26,7822338328240803946633),(27,114910240563337),(28,435805674616520401644369838214),(30,544755279439118145865691332752),(31,66497856824778177679360139),(47,516126),(61,11678122127),(62,12215058583),(74,133606435250206),(81,8117414157133615882380),(88,950361788171845811),(99,121508719665298),(101,83566574952471),(104,117570471175457090184601610),(105,616563056637872157411526312093),(110,1126029664987136204),(111,1026919683100868776),(122,4612203964823819771933),(139,11677450286),(156,6899780417384910430241),(161,83572548182049),(163,85772108693537),(166,123155772473377),(167,10469777441),(169,8486186877131357364311),(170,83569393803297),(178,74962256293718159898493070),(179,11289920815357093109778),(180,194620672491619),(181,873790146729820294),(182,873792345753075846),(183,873796743799586950),(184,124804368777350),(185,2271889873848535090615370251567138),(186,873791246241448070),(187,873793445264703622),(188,873797843311214726),(195,107214464712872),(198,409860003831472150),(200,788223404620783751),(204,12483256350),(209,819750800968704134),(210,69520134534379144507187334),(211,1035927981128999046),(217,109962371203209),(220,594274089419844137426158207116),(224,70427603630808318149271692),(237,837765199746654346),(238,1053944579064430763),(239,1053937981860438154),(240,1053944578930204810),(241,1053944579064422538),(242,95663820357678),(252,1835137),(255,309513422935706200340051525663),(257,1116994972370542650),(268,117269494144196338226946082),(269,8412728729037172129949),(270,355820107844632593),(272,1116992773347287094),(282,1035911484024561697),(286,1085494518957547718),(290,9224218816401206624403),(296,1099011912359174291),(297,837769598330101906),(298,56826413423925238221193362),(299,1089973376486105234),(312,47832447107103),(331,562982392370028573),(332,549472143847800858),(333,549471593488007194),(338,9224214307853374431371),(350,4612231017210325721117),(357,185596643463402639327850532814522380776368143216631840),(358,41377110001486067257503549450413891616),(359,4722659249834464370713),(362,72846525446946367144100034),(363,12483674175),(364,409860003831472142),(372,1253439),(382,122408203798455938494070850),(383,9187564041576979701936),(395,131955691233424),(396,13423403142),(397,15436669062),(399,1094503917571219657),(401,136905439715529),(404,48384350765126),(405,1053910488633172043),(410,1099011914909311159),(412,13691871370),(413,15705137290),(414,119309226336310),(417,1126029114627170474),(430,481935193277063238),(431,9224425995178608017555),(436,1040455772226904243),(437,132506990485703),(439,43526052309510366943707168),(447,1085494517279621265),(452,74962366992199753001500882),(455,14228807826),(456,16242073746),(458,14832787602),(459,83569393999950),(463,66498926925102680015872140),(464,9187568547375831818456),(465,465519862336850895076083253388),(468,1035876298645979200),(473,96768768655499),(477,14228807859),(480,1094503917571096749),(484,9187505488733100589209),(488,75264561580636860640370904),(491,21269879237803836386031532947890495513),(494,1523798),(495,41543303934557652608089443189505097754),(503,15033663581),(508,12483739734),(509,4612235510914348630042),(510,436896998114123801),(511,508960090381475872),(512,549499634188820511),(513,517964540790104138),(514,481935743771074586),(515,4243161012903637934105),(516,463918595744325646),(517,26297051441422601822609425),(518,355810211233259542),(521,74962256289212358093185118),(537,4746653338362283995883454518198304),(538,68723839295536),(540,15705358563),(541,16242229475),(542,16242262243),(545,563010433071145022),(551,4058752127208774099023),(552,824254950485901447),(554,3800470679781707800623),(557,128106460790951),(565,98967590600768),(566,62126769430560),(574,72846377841457033391915177),(576,1080992019110232232),(577,1117020816129196200),(578,9150666051479267508390),(581,8375371309099063795786),(585,14564352151),(586,131957167513787),(590,138004951490731),(598,1085496168560591049),(601,9224430495480707129514),(603,131957302050988),(604,130307833176236),(605,131957301805228),(617,132506722107561),(619,2596450520792732942902645236416544),(621,9224435015571264102539),(622,563012083009585200),(636,1085496168627437740),(640,9187573052623585460403),(641,1121528813870096557),(651,16309379294),(653,136355885498548),(654,134706416484532),(655,136355885252788),(657,47283362340893),(671,15704481907),(675,576521232624369723),(681,309522188607273232666745905184),(684,4612208489316584267835),(690,72845455256526777952116878),(692,4722915982502626050079),(694,6899906541816393212043),(705,9150670557827942441133),(707,1126029113016328365),(708,14351864145614343323654),(709,563012083009683516),(710,75566534713553545852207242),(711,14315123789751604543522),(712,10884029392041627942946),(713,1818747),(714,3186995),(715,4612235510914348630090),(716,14315123807345938333762),(717,80273610948638),(718,4612181467718820020255),(719,544997684231815238),(720,1035908187906162790),(722,4612230989720588869664),(723,127008761258150),(724,4908704644288060514651163515674650),(725,1080944184179867760),(726,1116972981198831736),(730,1053922586415644778),(731,136355885252797),(750,1085496716772614289),(766,851276548451647627),(783,391843406298734618),(784,8892344075503443116185),(801,75566792792319196128297106),(802,819735405792378934),(804,837749804301860922),(805,80273610948672),(806,9224462037722206527627),(807,80273610948686),(809,98967590600790),(810,80273610948698),(811,1085463728873414798),(812,563003285842886688),(814,133604085973038),(815,3948067152569081397327),(816,69521425824453411837034526),(818,98967590600828),(820,391843406298734606),(823,9187523510829667696793),(827,4722884455657577889854),(828,9224218816400803995787),(829,9224218816399394660499),(830,1126034063570518228),(832,563016481593065532),(834,9224453029973129404618),(855,1117015865373171770),(886,1876079),(902,126451287154790),(955,131951059410991),(956,15435964527),(957,1026942225639678146),(958,1094506666081501295),(959,576496489585704977),(960,1094503917638443206),(961,12215238719),(962,3570100274883991978216511746088991),(963,576521231751929915),(964,3468280637427441385486),(965,4722915984153504366654),(966,137454793089219),(967,74962256293719262832951494),(968,1058470172212674698),(969,1058448728514674830),(970,4464621008333423632416),(971,1058439924568932382),(972,9224430486133851676826),(973,1491007),(974,15704998011),(975,131957100691567),(976,3357586677029776121870),(977,4612122917624928018464),(978,9224430480085597937803),(979,15033565217),(980,8965991420966902775942),(981,562999986703556637),(982,16645005524),(983,9187577560622870315190),(984,1085491219280551951),(985,8633913992245169733770),(986,75566792792319196463841419),(987,1044962122311065775),(988,4722659249833994616863),(989,80273610948694),(990,562985691509030944),(991,129208119345182),(992,30239925461017),(993,1523835),(994,128104850071694),(995,707150362641645626),(996,80273610948732),(997,1040432131049119914),(998,95),(999,516155),(1000,100065961238662),(1001,1040432131183337622),(1002,3357699267022003896351),(1003,16107036702),(1004,7584211008),(1005,16107036736),(1006,8228094636420488282251),(1007,4464630029828476837910),(1008,6899893027719043416128),(1009,1126033512875180210),(1010,137455262802098),(1011,70730388542092227409985708),(1012,1058448728581857446),(1013,4612203994514325225534),(1014,1062978718233223343),(1015,1094504467595583658),(1016,9224466540772346970290),(1017,16644055165),(1018,1121524407836917846),(1019,1130506316646342686),(1020,1085494517078286505),(1021,1121524411997741135),(1022,102266259095598),(1023,131957099716638),(1024,1044962120432017583),(1025,1040432130981970062),(1026,15435948062),(1027,15704383518),(1028,85766269542459),(1029,4612203992863983804478),(1030,1130506316646342720),(1031,508942495712141344),(1032,1053928081825734717),(1033,11677851712),(1034,1425471),(1035,15503745190),(1036,136904834932766),(1037,810743601982406702),(1038,48383209766934),(1039,15435948118),(1040,8670987630975357599883),(1041,137455262802130),(1042,842269899086766219),(1043,74962293200719305290121384),(1044,133056611369071),(1045,132505715417264),(1046,1080985968910385263),(1047,47832447205407),(1048,1058449279075721355),(1049,1013431975439237276),(1050,1126029113016426669),(1051,131957301846188),(1052,391847256132993049),(1053,68727597850712),(1054,562985691710226461),(1055,576527280542244889),(1056,517946946456313882),(1057,6494024117452704669832),(1058,16644489389),(1059,1035927975893524519),(1060,1126003273486385203),(1061,130307833036972),(1062,137451504312474),(1063,9224453029973129044138),(1064,136347294523422),(1065,1094477525197996179),(1066,70376932360254),(1067,14564253830),(1068,6530723898583773839392),(1069,98410451886102),(1070,8560329690570966884374),(1071,797207507151339552),(1072,1126029114626760843),(1073,8744333220418295660604),(1074,1126029114626662539),(1075,1058448728581857422),(1076,38689795687284129957158959),(1077,63225878470694),(1078,126458870489184),(1079,63225878470678),(1080,103915594293390),(1081,96218677321870),(1082,66528306159694),(1083,563016481593024537),(1084,15704383535),(1085,576527279736938521),(1086,544757697290793403921059741836),(1087,702630265642000443),(1088,594249001736804540446295851025),(1089,1080963428250878096),(1090,74962293209726508034818248),(1091,9187505493132019597506),(1092,4612235524110098907218),(1094,16644415640),(1095,8560329705972183711912),(1096,9187568547375831777492),(1097,4280162589091381600311),(1098,100067571990680),(1099,75264635363109006095352008),(1100,8929061901822569136274),(1101,8486326530506415587462),(1102,8892357587952331268290),(1103,1121529363693240532),(1104,1094477526070509718),(1105,66526963769408),(1106,1094477526070542490),(1107,9150148073741452017694),(1108,11409891391),(1109,1121528814071316649),(1110,3468235600881277681689),(1111,4612109407376003186762),(1112,1126033512673812693),(1113,9187577559523492823249),(1114,136905573990569),(1115,3210012709596625584153),(1116,1094498968359362743),(1117,37783433278374451018612767),(1118,3579091739248066830368),(1119,36876480672772091640733722),(1120,127007620407462),(1121,544971293200973856),(1122,2914864804417272758289),(1123,4501514521222471753790),(1124,1121528813870252208),(1125,4722929486155488100384),(1126,8412728726838417309849),(1127,3948017612972643049501),(1128,8892384613399460028624),(1129,36876296263881448235851818),(1130,1126034609567867050),(1131,9187564043226314244290),(1132,16309272763),(1133,1080990366889271354),(1134,1049465169229701263),(1135,8486078801735215202351),(1136,4722915978655342125118),(1137,436896997308817433),(1138,137455598461123),(1139,1094503917638443208),(1140,1126002723126591549),(1141,596756016009306079611418329248),(1142,1094503917571219669),(1143,28412671625748202878320657),(1144,5718882510104550432793),(1145,28412671639259001760432145),(1146,1121529911972421813),(1147,75264524556531677361733805),(1148,4722929493302515032126),(1149,576519582283063358),(1150,70730536080009972552138919),(1151,1126033512673460370),(1152,619028659481759488027248484486),(1153,73450729886136376067539078),(1154,1022377595532795974),(1155,1085494518957400233),(1156,36875705900513246224801823),(1157,4243215057748501389391),(1158,38690238350587407987572768),(1159,819754099772031030),(1160,1121528814205984976),(1161,1085489020191482032),(1162,1099011915513651410),(1163,783696712094826590),(1164,1094478076094660755),(1165,15772401851),(1166,596757225045801650684908077250),(1167,1126029114626883659),(1168,8523413676186859257991),(1169,15503999145),(1170,136904701657257),(1171,1044962122311205058),(1172,5771878455),(1173,127008761110697),(1174,1121523315976364201),(1175,9224493566767821938869),(1176,15704383574),(1177,1121530463808970968),(1178,102262702350425),(1179,1085496716571312273),(1180,508950193568473105),(1181,8154438232074015719456),(1182,3468402267055859392541),(1183,4501528034771005661266),(1184,36574175502955781330493519),(1185,73752592536779443454320793),(1186,131953610055734),(1187,12214517823),(1188,1044962122311344322),(1189,1013431976244936864),(1190,1126002723126616218),(1191,1121529364297220297),(1192,5571353593511147724826),(1193,616567590700032066023480500418),(1194,8633625717333159313434),(1195,824256600088977543),(1196,3357699264821437128733),(1197,1126033512673747122),(1198,55314481242008778347135058),(1199,1085496168627699853),(1200,66497229585940075653529739),(1201,614091407615175588478832771220),(1202,1085496718383251629),(1203,9187573055923462799573),(1204,4612167953620597465117),(1205,8892344075504718160017),(1206,1013431975707648145),(1207,133606769811486),(1208,72846488431799445993537568),(1209,133606165790750),(1210,3210026236888182112281),(1211,75264524655623515829674192),(1212,8892389116998885998797),(1213,3210012722241076453390),(1214,619026542606899267359222423584),(1215,9187573055923462873301),(1216,4612203982418153299997),(1217,1022384193407967314),(1218,517963990832963606),(1219,37782879889577884168896591),(1220,34760676079559146520371279),(1221,3468402267056396263453),(1222,4243233079294843084879),(1223,4722884457306241327166),(1224,806211411294183506),(1225,4722884457307113766974),(1226,1126033512673779925),(1227,544983389170819097),(1228,75566792796825545340256426),(1229,3210089279036695240729),(1230,4612231017210325770269),(1231,8228090130622240235674),(1232,8966198612941531087050),(1233,619043469044415206315850285190),(1234,9039909001651069100186),(1235,616567288431679170618536394952),(1236,65288746488181016082055303),(1237,7158129430352400441490),(1238,4501528034770401583191),(1239,127001244287006),(1240,75264192533105464797053010),(1241,8117364624684741795988),(1242,4722929499351238238233),(1243,9224466514930870706330),(1244,576523981604765755),(1245,3210012709046534217745),(1246,16107036719),(1247,1121528813870399686),(1248,1022377595532795942),(1249,563016481593032767),(1250,614091710584585833374241325254),(1251,128655075172406),(1252,6510321694),(1253,9224218816400803971211),(1254,4612122919274195460125),(1255,9224430485583491883162),(1256,1094503917571096746),(1257,8117409665079062012051),(1258,433330398336668531378723717152),(1259,38689795484596856615723040),(1260,4612230989720588820512),(1261,1126002723327918234),(1262,4612231017211601076286),(1263,1085463729074946190),(1264,792729752825897095),(1265,9224214309502306197658),(1266,14564352146),(1267,1121529913046163637),(1268,616566986015765833424005963970),(1269,1085463728604979342),(1270,1044962122311000233),(1271,1040428282691272873),(1272,1126003273486385299),(1273,544755278406032920444406988938),(1274,544971292194111505),(1275,3357586662186302021646),(1276,481939042305957930),(1277,1008921229120831632),(1278,103915862720668),(1279,103915862761628),(1280,873796744135131270),(1281,75566829861463123251609746),(1282,837768498281513018),(1283,4624869764775942602002249773301894),(1284,8523413684433464967302),(1285,1116954837042126938),(1286,75564136312516954435280947),(1287,127008760782983),(1288,1121528813870399654),(1289,1121528814205796553),(1290,69823804929912089393676462),(1291,9664061455),(1292,9224489063168194543794),(1293,977328953398583327),(1294,1085496714558021774),(1295,102265051004955),(1296,9224457533572756381866),(1297,131950053392449),(1298,9224430497679931949226),(1299,1089970077414260850),(1300,98967590600734),(1301,73146875099735434166681735),(1302,98967590600794),(1303,4612095886679636942874),(1304,8412526042313250930856),(1305,4722884455656772460606),(1307,75565021909394468820607146),(1308,75565021909394468820607149),(1309,8633639238578072944670),(1310,4280162600086766542898),(1311,6936818045461833506970),(1312,1062978719843836074),(1313,1126036262593773746),(1314,9224394456786271568042),(1315,127008760971398),(1316,1094503917571063974),(1317,126449139376192),(1318,1094503917638443174),(1319,137451504312490),(1320,11745444009),(1321,6936818040514165268627),(1322,9224471048769349501074),(1323,6862977020473640075402),(1324,9224214306203972616334),(1325,133049028091982),(1326,8928926746549714149407),(1327,68915671624575129729958038),(1328,72846340947976033335263408),(1329,1058470169796796554),(1330,463036425697013656268973998112),(1331,1089950282781990928),(1332,129205167055017),(1333,8892389116999019921579),(1334,100067235774527),(1335,9224430507025579335855),(1337,136904432869548),(1338,1053911039865626654),(1339,72846340763301508094984358),(1340,1040455770549117063),(1341,96218610016391),(1342,56523923687580200839815198),(1343,68725718106141),(1344,37783433413509929845137437),(1345,8412728724089973784721),(1346,96768768532615),(1347,1085466478122491934),(1348,1062978720112394410),(1349,123159866613912),(1350,9224457533572756398253),(1351,4722875446807511826479),(1352,123159598211216),(1353,1067480117562171565),(1354,1007646),(1355,579425760714622238660811366566),(1356,128655344132265),(1357,1085466478122246174),(1358,65289410570967669760229521),(1359,1085496168560730313),(1360,1121528814205984944),(1361,8597223194668955984042),(1362,4612235521359776063517),(1363,596756016009306079611686912194),(1364,15704481822),(1365,8892357580805304238225),(1366,4612235521359776063548),(1367,1121523315976298665),(1368,8523413671788208767118),(1369,4501415429385480650778),(1370,116562394153159),(1371,544971292731113504),(1372,112163810771143),(1373,1053941280395296874),(1374,8744810635517526139046),(1375,3357663238223441420305),(1376,601694174053664785228046057536),(1377,14027415690),(1378,8670974116327983480970),(1379,16779141349),(1380,16175112368),(1381,126452159406151),(1382,9224466535820987424915),(1383,1126034063570518237),(1384,71335294344913888814252206),(1385,85767678861345),(1386,1103480874954039442),(1387,4501523517975896342554),(1388,4243161012353009967130),(1389,9224453029973129003178),(1390,1116991675178483832),(1391,74962330121231253187657894),(1392,133049028091990),(1393,69822771817652971488878680),(1394,36876296268389995665547306),(1395,85772310077578),(1396,1058442681200779430),(1397,4612231017210325729309),(1398,8892267489016111112280),(1399,1094478076094898346),(1400,1117026313418793143),(1401,4612194984014454849553),(1402,10470252679),(1403,124806650757288),(1404,74962256293718160435437736),(1405,8412557571359201657000),(1406,1026919682631073959),(1407,1090003059340124272),(1408,75566534713545849337888924),(1409,9224218816400804126867),(1410,75566534569430661262082223),(1411,8670843516337842946223),(1412,1089995916138832007),(1413,4612194984015260254237),(1414,619038935314314707081465405594),(1415,1026919682631098536),(1416,8670811983992216232071),(1417,6936818042713054355603),(1418,68915745411550324989280394),(1419,74962366960670154341843112),(1420,98967590600782),(1421,70730646526257541935513647),(1422,85765866643483),(1423,5755807521800093687822),(1424,481917598943272974),(1425,75264524642109965081100456),(1426,1917051),(1427,4243188036150669795353),(1428,85768014356507),(1429,102264782405655),(1430,100065758928919),(1431,1008885483583037465),(1432,1035926881885814886),(1433,4464630029828476887065),(1434,8966176069101918019757),(1435,8892389092256384262289),(1436,554661217604986372478236524689),(1437,3468280645673778593809),(1438,532543),(1439,516143),(1440,16711983320),(1441,131953275027628),(1442,8302030247994227081244),(1443,837769598330101899),(1444,639039),(1445,136900741636174),(1446,1099011913835569335),(1447,1058458625931436205),(1448,4685689757393031021134186086137887),(1449,1035898291227377726),(1450,8255332438),(1451,619041655655681274726556475562),(1452,810745251450986582),(1453,783688463341330481),(1454,842259452384034902),(1455,1094499511604994134),(1456,1058442681200550027),(1457,127008760971407),(1458,70126220951324129169359015),(1459,1094503917570801798),(1460,9187573052624927580329),(1461,576496490458341408),(1462,68723839295520),(1463,596758131924678838390158278832),(1464,75264524655624065786445995),(1465,1085497267669303441),(1466,1085466478122491990),(1467,576527829895462971),(1468,576529479162904635),(1469,68726859243579),(1470,3578961118364319481888),(1471,7449960534),(1472,564568668182813981154997411985),(1473,68917073752772812697968785),(1474,999846400638591007),(1475,128658296397910),(1476,8892344074404938121361),(1477,8892326058356624605360),(1478,564568668109027014758045581457),(1479,616566985757479887895810031776),(1480,68917073752787108832157841),(1481,4612194960923368480800),(1482,8744783633163631526082),(1483,9187564032778806075537),(1484,33248374904214966652682271),(1485,53332085841953),(1486,100065759379479),(1487,1067478468093370536),(1488,1085466478122246230),(1489,1007702),(1490,52896777248792998891208736),(1491,8966180598543021482157),(1492,563016478237351968),(1493,1982587),(1494,3357663238224448061471),(1495,13691871375),(1496,616563056637872164009267445920),(1497,122051562577953),(1498,6973711533059362496566),(1499,5050916747325275241643025536123037),(1500,72846414752945833545949355),(1501,8228094636420488208523),(1502,8228090128972771459226),(1503,1067475719784079514),(1504,4722884455656973647919),(1505,1040455771018879110),(1506,6308782102),(1507,1121528812326486185),(1508,4722659249833927499793),(1509,702630266581557309),(1510,16308363294),(1511,6715317472547706241055),(1512,3210089283435748392991),(1513,788225053955334286),(1514,4243192539750297198647),(1515,1007680),(1516,123152752181295),(1517,131948845293658),(1518,16107036779),(1519,5030639290084841494316269362225185),(1520,15435948079),(1521,1121523314097201318),(1522,842269349196734606),(1523,68916594038347704447410317),(1524,131948845154351),(1525,83568722632727),(1526,9224457533572756496557),(1527,100617059377294),(1528,16242262139),(1529,522480784801194034),(1530,8892357563211104788625),(1531,8412557571358731739286),(1532,137454323122290),(1533,71335294353921087464898728),(1534,15704481870),(1535,79169132552207),(1536,1080949679992610877),(1537,1080949679992332315),(1538,450657325764430064882091810830),(1539,4612231017210392879133),(1540,1121528814003601498),(1541,6862625694617493258272),(1542,3357699270320538771485),(1543,100061598179351),(1544,100063813263414),(1545,9664684048),(1546,1089941485950582846),(1547,8412557571358731739159),(1548,1121521113329107097),(1549,15571148995),(1550,16644006008),(1551,614065412020142039976609316895),(1552,1004405532851937419),(1553,72541305137525238454935584),(1554,8670987650767372263578),(1555,67404514305009850864844948),(1556,1103507265045233832),(1557,12483518599),(1558,6715006698880959242266),(1559,66498483964537087903039633),(1560,62871559003799853940744332),(1561,66498779112442267255906444),(1562,8255135822),(1563,66528238903384),(1564,73148240181321486027882666),(1565,8412557571358731739283),(1566,824242854582894622),(1567,8634098644228005576842),(1568,16107135088),(1569,851283145185796126),(1570,1080992561818869838),(1571,4624926718783162843926515575586956),(1572,6973711527561803710492),(1573,6973711527561804357718),(1574,1080962878159519856),(1575,4501523521824455581746),(1576,2914864813214439653390),(1577,73753441132048326315131060),(1578,71635238106271946609098888),(1579,9224430507024706805930),(1580,15704481856),(1581,9224466535821658775730),(1582,614091710584585833374241366214),(1583,63227824701462),(1584,4722915978655341985839),(1585,657601420891791393),(1586,85768417288256),(1587,102262836715584),(1588,619028659481759492425294889094),(1589,1026919682966642856),(1590,1049464069583937707),(1591,133056611442774),(1592,75566829870479118196637864),(1593,68175022907407),(1594,136355146326136),(1595,9224466536920633409704),(1596,1094498969231794357),(1597,16241868923),(1598,126452226809958),(1599,5071209064983266479514344653930650),(1600,837749804301860987),(1601,569507427959613058514789064733),(1602,10201341985),(1603,16241352790),(1604,83571206004825),(1605,3357699267020460384281),(1606,1826913),(1607,8965959893569615552647),(1608,8486078790740300464160),(1609,102262903136283),(1610,133056612253882),(1611,8855274886486074581006),(1612,74962330121164174857584702),(1613,12483256398),(1614,8892384612846214152361),(1615,74962366969658112612950189),(1616,8929061871582240817214),(1617,1040455770616176806),(1618,1089970077414260859),(1619,837753100084912186),(1620,576496490458251311),(1621,68727597858920),(1622,1126034063570518211),(1623,702629717698109467),(1624,837755300987248698),(1625,3948017612972643278877),(1626,596756016009306079610210091161),(1627,4169428079254035374094),(1628,75566719230552023475134634),(1629,8523422707025748263080),(1630,1040456870329155752),(1631,1053925883809448025),(1632,8670811988390934077609),(1633,7158178974346951868550),(1634,16108011631),(1635,8855495604659660652719),(1636,1089999768120082543),(1637,128658296504431),(1638,15436054639),(1639,1089999768187428999),(1640,9150666052579115155622),(1641,123153624801369),(1642,1053968769125048378),(1644,128658296397914),(1645,9150233644879191466009),(1646,1035896640617848925),(1647,70730646526257541935513630),(1648,75564800543955937297367191),(1649,8412557569709665771688),(1650,12483256384),(1651,824255500577480843),(1652,3570137421548684402711922130141318),(1653,6899884019420209848474),(1654,75566534537902714285932691),(1655,6510198817),(1656,1523775),(1657,126450683093025),(1658,102262836568097),(1659,126459072725179)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576435,get4 s2576435 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576435 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1a1f4ccd90add 0x1b2c39882d311c2 0x1b4a165c6610596 0x195a330c6d1098a) (w 0xfbc603467f80ea 0x1052445c73b0c1a 0xedc64848a39146 0x79448b84cd0e42)) (q (w 0xf9c45148e1902a 0x5ba451cb3d0db6 0x75415884a705ee 0x15ba48bc54f19da) (w 0x2e1c2b744338866 0x228c219c433076e 0x2384165843b122e 0x318433a48a391b2))) (q (q (w 0x228c3658731167a 0x19d448b83e88ceb 0x1b2c1658b3d0876 0x1d62165c8d91146) (w 0x8ac67343e98e1a 0x1af44e186c08ceb 0x2434360470d8f9e 0x1b1a451c3b70eb3)) (q (w 0x132c38b8a5b0ab2 0x270e32c87c891c3 0x2ddc265890d0e2d 0x1d823acc2cb0eb2) (w 0xf741db8759121a 0x63c10747598596 0x12c42c1490d8456 0x1b2c2d2873a8b07)))) (q (q (q (w 0xb2c3ac86b10f9e 0x2ddc28b8cd88597 0x164c16547598d62 0x272e4e58c688597) (w 0x15ba3fecb1b0ff9 0x132c3564a358cc2 0x292c36346b78d6e 0x17c52e86ca94e3)) (q (w 0x29941654a5d967a 0x19542d487ba94cb 0x16a407f8a5c8b53 0x1f1c44545a981e6) (w 0x16a421986cb0e6e 0x10ce1498bf10822 0x202a2d4c2cb14ca 0x1b245c3872714ba))) (q (q (w 0x4041db841119a6 0xb2c21985a90596 0x16a605783908867 0xfea219c4331929) (w 0x246c21943fb8716 0x222e3868ca08867 0xfee36b83fb0db5 0xfec3d188e10ec1)) (q (w 0xf7463d80f31146 0x169435843fb9116 0x1c341fd86cb0e76 0x10cc49a82cb0866) (w 0x1314265870e87f7 0x2bc1c743e987d2 0x153445c895b0867 0x10e41fd82cb049a))))) (q (q (q (q (w 0xb5c3ce87fc898b 0x12433f836e85af 0x143c61b436f9386 0xdbc05680af0a16) (w 0x1d641ee83b705ae 0x10e41fd82cb0826 0x2b32165c4c50f3a 0x145c16542d7815a)) (q (w 0x2e6c36442cb87f6 0x33cc2668c1486df 0xede165881503ca 0x4e60a781010271) (w 0x69664281a517bd 0x6941fdccf50add 0x20540f28cf3099a 0x13e20d2c3b70596))) (q (q (w 0x210c0e480330906 0x4c433a867f16c2 0x10443d3822d190a 0xede5f88a3483cb) (w 0xba41db814519bd 0x10ec642891717e2 0xfee67883fa876f 0xfec262c4cb0d8d)) (q (w 0x69467981e5076e 0xfea2d2c4130596 0xb2c0d281e5076e 0x16940a288050826) (w 0x120c27643b78596 0x4741fa8305068e 0x2ce4164805903ee 0x9f41c6818f04fe)))) (q (q (q (w 0xedc46c824f0166 0x79463180d7016a 0x32143d3814f045a 0x69416581310822) (w 0x13142b741a58826 0x514402856e83cb 0x4e46788cf503ca 0x4e616581a519e6)) (q (w 0x338a0d2c13d0bcd 0x7961098215036e 0xb2e223844909d1 0x2e721dbc1310f79) (w 0x23a42ab43f597d6 0x11bc4a443fb8386 0xbe40098a028827 0xacc654448385f6))) (q (q (w 0x1c5c202873a898b 0x32bc39d44ed8ed2 0x2f7426087628aaf 0x19d60e28c508b4b) (w 0x13b2386cabd09dd 0x4dc2d844ed8aae 0x1f3448447598282 0x1ff603485d68f47)) (q (w 0x50c2f68b2f0c65 0x210e67787088287 0x222e3a081450da5 0x228e31881450d95) (w 0x1832445c88b0c71 0x189a470c631026e 0x23a630185e30266 0x24f22ecc13d0bb1)))))) (q (q (q (q (q (w 0x1f3420a49098f9a 0x245e3e6893a882b 0x1b4a49ac13d0d89 0x14544994405880a) (w 0x1b1c26386d29277 0x1ccc2638706927b 0x8b40ce870c9387 0x228e451872c946b)) (q (w 0x244a52ec7cd16ed 0x132c3684347868e 0x132c39849138d8e 0x161c1a34a658e0e) (w 0x1f344c343478682 0x2f742d2870e930f 0x225a2b7c56f157b 0x15ec36a48979682))) (q (q (w 0x29d431d4acd8aee 0x2c6e55f85d694eb 0x1762597c141157d 0x5042e145d9826e) (w 0x18ca5bbc6c70c5a 0x53c366860f026e 0x1c242638740829f 0x4a63e681288c1f)) (q (w 0x1e1a5cec22d06fd 0x32409447878f9a 0x1e8e2a487a297bb 0x1c425efc31d0f01) (w 0x1b6a5f5c7150afa 0x16063f987750b02 0x17642ed81490bf5 0x2f2c38b414991d2)))) (q (q (q (w 0x1da446786408bb3 0x285c3bb82008fe7 0x187409b86da8403 0x23a616889d68eef) (w 0x18724ebcb2510a9 0x189a3f9c7170fe6 0x15ec3654bcb8f56 0x203c3524c078e76)) (q (w 0x155260ac6db0ede 0x37a628c4ab0aee 0x3272630c247038e 0x19e44d14c6382f6) (w 0xabc63082ac9347 0x25de165897698c3 0x26aa4f0c19f13c1 0x31a608080ff02da))) (q (q (w 0x5b2095c7cd0255 0x2bbc4db804901fe 0x1acc0a286249923 0x3fc0b84c958d4e) (w 0x1c3c622848c993b 0x2f8a246cabd0e2e 0x5b41554be38326 0x19e44d187a901fe)) (q (w 0x32760808c9c9347 0x328608080ff0c9d 0x32654c7cd082d 0x288c36d4caf9842) (w 0x1f342b74a23959a 0x85c1598a368adf 0x1f3446f4acd85c6 0x335e03485ba91bf))))) (q (q (q (q (w 0x23ca456c7cd1159 0x85c55b48f38f9a 0x184409b863499b3 0x17ec0a585b28c23) (w 0x2b34173414b8eb2 0x1a5c0a286228eb3 0x17c42a285ea959b 0x338e23d84e899bf)) (q (w 0x1f3436387890c59 0x26dc0248aee99cf 0x10b41c0814a99db 0x296c38a4cef8262) (w 0x1c54263876694b7 0x1c5c263876899e3 0x1f341aa841699f3 0x4b21aac7cd07c2))) (q (q (w 0x1f3420c412d8f9a 0x4be3e6812e882f 0xeb21f0c7cd07c1 0x1f341d743ad8f9a) (w 0xeae3e683aa875f 0xd821f1c7cd07c5 0x1f341b143618f9a 0xd963e6836486c7)) (q (w 0x202a20cc7cd0f11 0x1f3445747898f9a 0x22be3e688bc9017 0x263a45ec7cd13b9) (w 0x1f34166498f8f9a 0x26e63e689b8859b 0x262a4e6c7cd1399 0x1f3433b498b8f9a)))) (q (q (q (w 0x264e3e689928cef 0x2c7a2a3c7cd0a8d 0x1f3447c49dd8f9a 0xf7e3e683de91f3) (w 0x2de23f5c7cd0fd5 0x1f345e04b1f8f9a 0x2cee3e68b3a96f3 0x7fa477c7cd11dd)) (q (w 0x1f341eb41ff8f9a 0x231e3e688c687af 0x32623c5c7cd0f15 0x1f3445f4bc18f9a) (w 0x2f163e68bc4917f 0x4e22a9c7cd0aa5 0x1f344aa41398f9a 0x135e3e684d692ab))) (q (q (w 0x29442b88a4f14bd 0x114600f84508f9b 0xf8a2fec5fd0fb9 0x15ec36b47dd81e6) (w 0x79408b4a5f8ee6 0x33ee10881169933 0x2252656c2fb1959 0x11bc2788a73036e)) (q (w 0x225625a84af0872 0x225467ec53109d1 0x1424282889d110e 0x208e65683cf1046) (w 0xfd659683f50c45 0x2256395857b0d91 0xea267fcacb0651 0xec444a8cff0af6))))))) (q (q (q (q (q (q (w 0x33fe06783aa8753 0x1a92680c5e30d16 0x34042bd85f919fe 0x244425a8a73112a) (w 0x111444e88870752 0xe1c65683cf0762 0x15ec34543a99046 0x15ec2fc48238d4a)) (q (w 0x15ec3684cff8bc6 0xea433e4d018ec2 0x26fc17a84128753 0xbec222889c8827) (w 0x1d5c2bd86ce937f 0x1c0c2bd86c49a07 0x142c1c383289a0b 0x7cc0db846b04b2))) (q (q (w 0xec42988a6109d2 0x340c682889d112a 0x24261f689088653 0xca2683c0cf0759) (w 0xca621c857b14e2 0x1b1c20983330915 0x1b4c19489110952 0x152c2af855d0af6)) (q (w 0x340c682889d180e 0x122e2b0885c8653 0x2acc05781230aad 0x10e4285838713ca) (w 0xa0441180cf0916 0x1994130825904c6 0x6dc274895f096a 0x1b0444a855d0a62)))) (q (q (q (w 0x1da438b83330a9a 0x34144438c070a96 0x122e1e785f91a06 0x2c822abc53109e1) (w 0xc3d9865d18e6 0x122c42b80230052 0x227438b8557042e 0xca4360854b0ed2)) (q (w 0xea42a68d031a0a 0xeb2194c52f0796 0xfd409643a987ea 0x155e19989088917) (w 0x15ec38b806b0bad 0x1454638465d97fe 0x341444e485d8cfa 0x31da484c3291682))) (q (q (w 0x7cc2998515036e 0x2d0417f8a1308f2 0x12d457b885c85ff 0xc4453084e9036e) (w 0x14542968b4105fe 0x257e1948d051212 0x284e38b857b0d8d 0x14241fa8387075d)) (q (w 0x2fec53982590512 0x11a4218844e9567 0x24cc299867d1a02 0x284c44a855f12be) (w 0x242421385710652 0x161c27743298652 0x157c482444f8962 0x15ec3134909862a))))) (q (q (q (q (w 0xa1c67f495f8c82 0x2c8606a80cd1046 0x14141c3895f075e 0x284c68083151212) (w 0x25fc2138571112a 0xf14289853308d2 0x63466b4bfb8652 0x257c59088d9025a)) (q (w 0xf1421481310ac2 0x2fec44a8a130702 0x2fee6038a5f0652 0x11a42af89050a09) (w 0xebc1c385130a66 0x2fec2b8895f1642 0x22545098d01062a 0x297c194897f078a))) (q (q (w 0xfdc48488b08653 0xd1c55943f78ae2 0xc2c2b8867d0872 0x233c3014909869a) (w 0x284c3f9857b0da6 0x145448447f392be 0xd1c671849f15ee 0xd1e2b8834d0682)) (q (w 0xfdc1a387f3180d 0x340418a8d0307ca 0x2e521a3c8951426 0xfde29984e90a26) (w 0xfdc234846f068d 0x107420d82ff0436 0x34141948a5f0ae2 0x241445843479a06)))) (q (q (q (w 0xd1c2b943f78abe 0x1a9c65986c6868f 0x1b02467c6d30c06 0x1534467857b09da) (w 0x297c10d83470a96 0x340c682832907ca 0x152c4684347980e 0x1da217fc47905fe)) (q (w 0xbfc1a344ed8af6 0xbfe681832914be 0xbfc443834d19f9 0xbfe6818d050652) (w 0x11a4680854b07ed 0xc543f985130a66 0x284c4bf88951a02 0xdec212889d0436))) (q (q (w 0xf9452f8c0705fe 0xbfe6818d050652 0x1022194c0c90259 0x840d34347942e) (w 0xdd427080dc87ef 0x83c46e8210884b 0x233e05583908fe7 0x1c9246ec0670259)) (q (w 0x71c32949059302 0x297e47787109213 0x1862559c1d51601 0x71c0fd4b019706) (w 0x2fee1f28ca8972b 0x4b23dcc2230f71 0x22b25ffc0690276 0x3cc09448ad81ee)))))) (q (q (q (q (q (w 0x31ce031812c98e3 0x10f2659c0630831 0x27841078a470396 0x330421e4cd7844a) (w 0x223457d81b71256 0x10b2660c19d04fa 0xf9c3b94b8b9716 0x1066064841899c7)) (q (w 0x18f2589c24b1625 0x7cc4644cfd828a 0x12c45504d099222 0x343655580929a17) (w 0x3432687c4c310a9 0x2152072c0e5017e 0x3f40974d0d899e 0x33f667e86d69a23))) (q (q (w 0x4ba689c1130125 0x3cc0974d1580e6 0x346626088549a2f 0x215268dcbab10a9) (w 0x3f439b4d1d897a 0x1b5c0a0863c9a3f 0x4dc5804d218ba6 0x348437d86d70c7a)) (q (w 0x2c0667e87450ea2 0x16c08e80e90135 0x34864de885499fb 0x2c042fa813d0c79) (w 0x9fc5134b018dae 0xb4616888c69a47 0x10ba463cbf110a9 0x349e0af8d25919a)))) (q (q (q (w 0x2552474c2c311d1 0x189c1d78567024e 0x1b2a093c315090e 0xcd44aac6d7080e) (w 0x1e4c21c879b04ca 0x178c3e786a7102a 0x1b3c0f2862705d2 0x34a640a87cf0d4e)) (q (w 0xefc36c828103c9 0x1f3c35386cf1a52 0xba42f1879b102a 0x1b4c288893e9a53) (w 0x2cc2a786d7070e 0x98442686d904a2 0x159c140826504c6 0x1f3c353879b0496))) (q (q (w 0x2a4c577843a8167 0x1fb43e684a703ee 0xcbc19986d303aa 0x2d3249fc5710d9e) (w 0x29c1584a93870e 0x20045254d2b8496 0x4ec2f148018626 0x94456c86d69a5b)) (q (w 0x3cc36587cf0d4e 0x2b8c6944ad98d92 0x66c13e801f004e 0xefc1998ad90c96) (w 0x7540e986d90da6 0x9841408265109a 0x1a9c2b0823f149e 0x15c43cd88150f9e))))) (q (q (q (q (w 0x178c36586c91692 0x114406d433385d2 0x2b8e13a82a495b3 0x1f722fec5710bfa) (w 0x7bc36b82af0716 0x192c0cd820f1142 0x15c42b38ad9127e 0xba436586c91692)) (q (w 0xccc23585fd0fc2 0x1f3c35388150f36 0x180c51786da95b3 0xac4163893f01e6) (w 0x2b641258b031a56 0x1a9c199846b0fc2 0x15c43cd88150f9e 0xeb2199c6cb1692))) (q (q (w 0x200436c80cd077e 0xba40df82850bc6 0xccc3648b490c4e 0x2202199c79b102a) (w 0x11aa400c217044e 0x1a9c2b6810119d6 0xe2c093456d8f9e 0xccc2b948818d92)) (q (w 0x1b2c5758602927f 0xa9c05986da945f 0x1f3c35387e1127e 0x20540ce86d1031e) (w 0x260430140b38f36 0x153458986d70d96 0x14841488a4f04c2 0x1e6c31387cf0d4e)))) (q (q (q (w 0x20343d5493f85d2 0x2b663e786a70d96 0x1432575c2c71625 0x2f2c1c586d719ee) (w 0x2b6415880af0d96 0xa042358aeb0c06 0x2cc36d893f0db2 0x6740c7816b0d92)) (q (w 0x1a9c362827d0336 0x1e6c40a86270f9e 0x49c36940b38666 0x1f3c353854f101a) (w 0x49c53186d2927f 0x1b1c3e786a70716 0x2054368843b0d96 0x1a9c3cd824d0dae))) (q (q (w 0x153c66741278f9e 0x5bc093857303ca 0x8fc13a824b0d8a 0x1e6c19980b3049a) (w 0x1b3c3e786a7102a 0x220436540b38d92 0x1a9c3678cc10da2 0x2054363879b0f9e)) (q (w 0x2192093c6d705d2 0x3304369843b0a9e 0x2cc17486cf024e 0x1f3c353879b102a) (w 0x1b4c4b486ca824f 0x27fc0fb860309b6 0x1b1415889cb161a 0x11ac36380030c4e)))))))) (q (q (q (q (q (q (q (w 0x49c14286db0502 0x1e6c40a81d3114a 0x1a9c05980430d9e 0x24fc364416f8f9e) (w 0x20041d9819d0da2 0x1b6c0b7854f0da6 0x49c140828508d6 0x1d436385bd114a)) (q (w 0x2cc0e9879b0086 0x49e40a87cf0d4e 0x180c31389690d8d 0x9d40b7c6db0ada) (w 0x49c439879b042a 0x1f3c35380b303a6 0x11aa2b6c6cb102a 0x1e4c5278275054a))) (q (q (w 0x21cc2b686d30a9e 0x1a9c05981d3024e 0x2ce3cd88150f9e 0x83c093c1ef08d5) (w 0x75452782ab1152 0x20543e786a70a9e 0x1e6c059827704f2 0x2cc13b816e854b)) (q (w 0x984093416f8f36 0x5bc32580a70552 0x1144454820f0d96 0x9e440a87cf0d4e) (w 0x1b4c3cd80b304ee 0x26d436b4127854a 0xa0436d89190db2 0x178c2b087e104c2)))) (q (q (q (w 0x1a9c3cd86c905d2 0x2cc05388150f9e 0x1a9c40683aa82df 0xefc05980c90f9e) (w 0x1b642b982e90bc6 0x192c0b78285054b 0x2cc3648333003e 0x1a9c09381d30f36)) (q (w 0xa92093c8150f9e 0x1b2409381e50502 0x20543e786a70d9e 0x1e6c05982790666) (w 0x49e18983ae8167 0x27e20b7c54f139d 0xd82152c1c30862 0x143c54942e986e2))) (q (q (w 0x15b60ce84668667 0x2aca3f0cc8d0d99 0x20062b88a631776 0x1092406c1a11241) (w 0x2a8427584ef0876 0x6dc27548738ae2 0x1cc64c488188f6 0x11ec26948a980c6)) (q (w 0xc4c22f8a4a89a7 0xe045ff85bc9233 0x158423d81b709e2 0x189c36480cd0d8e) (w 0x178a490ca2303f2 0x24862c089210516 0x24fe0f781f50135 0x1b2417f838b075d))))) (q (q (q (q (w 0x16042378a710d96 0x189c59081f91446 0x22fa4b4c5810d92 0x288c2c082ff07da) (w 0x1b2c364855d0db6 0xeba4dac60303f2 0x1b5c21e838b1232 0x25a436386cb0d92)) (q (w 0x13ac21189b29233 0xe9423584b109d2 0x14cc44883a104ca 0x13d4590891913d2) (w 0x26d4511858105fe 0x1b2431386c50d9e 0x22464b4892103f2 0x2efc15781e709d5))) (q (q (w 0x288c426846b058e 0x3cc4b489210ae2 0x3dc30180fd0d4e 0x224636586271122) (w 0x24662ae89831249 0x248623789e91265 0x187409b8b210251 0x15ec39586410ac2)) (q (w 0x19024b4c5811122 0x15ec2c0872b1642 0x25d42fc49b39122 0x5745c449b5879e) (w 0x86c09780690bae 0x25a44da894f1366 0x341432087170ac2 0x1dbc17f84f51a06)))) (q (q (q (w 0x7e439585810b0a 0xeba4b4c8910af6 0x1dbc49989b59596 0x273e39d872b0716) (w 0x309a4dac57b1369 0x24643328d090846 0x269428e83a5136a 0x13d44d989cf0a1e)) (q (w 0x16143b782ff0716 0x1874079872b0b02 0x25a407e86c101ee 0x15ec0fc86410e76) (w 0x101c2fc49199122 0xbfc48c83b1079e 0x1904395873b0b02 0x22442bd85850ede))) (q (q (w 0x101c4af489183f2 0x33fc44a83b105fe 0x7e45118581079e 0xd0419c4919980e) (w 0x257e06a895e92d3 0x2696353857b0d81 0x180a4afc95f075d 0x288c17f838b1316)) (q (w 0x18724d9c1f90b02 0xe2c4d9857b1316 0x160451182ff180e 0x246c4d2457b83f2) (w 0x224421383e50af6 0x15ee0fc88951232 0x34142bd894f0435 0x13d46818891084e)))))) (q (q (q (q (q (w 0x288c48c81f905fe 0x13b4369457b8b02 0x2344234898d09db 0xf446808a13112a) (w 0x13d46818891084e 0x288c48c81f905fe 0x34022bdc57b0b02 0x284c44a88918812)) (q (w 0x249a468c06306ce 0x262e499850f1306 0x160417f855d11a2 0x288c2bd837b1232) (w 0x301a468c1f91a0a 0x288c17f88d10716 0x234644a81f90b02 0x18c468846f1121))) (q (q (w 0xd9c50988950b02 0x281a448ca230af6 0x2874468c00d000e 0x45c32e8362931b) (w 0x208c1428281131a 0x284c2b0855f12be 0xe046818d0506ce 0x301c1c588910af6)) (q (w 0x160451182ff112a 0x11bc4c5456183f2 0xe2c2b083151a02 0x160417f855d180e) (w 0xdec50988951232 0x7e46828a230af6 0x19761ae8c068ac3 0x11a423789891a01)))) (q (q (q (w 0x22542c082ff0abe 0x13b40fc8a231426 0x197450948238ac2 0x1584276857b06ce) (w 0xc544938d0089db 0x158421e882309da 0x13d4682857b06f6 0x7e42c08a2305fe)) (q (w 0x2c3a0fcca13112a 0xbfe13088b503d2 0x13b635387d50d15 0x15863458b270bc5) (w 0x27ca2bdc8930d75 0x11bc60d45818016 0xba617485bc8cbb 0x2072411c0c911dd))) (q (q (w 0x1edc08b481d94e2 0x225611d829a9123 0x11bc48ccc1b124d 0x321409e86cc92bf) (w 0x262e32f86f09313 0x21524d2cb3d0165 0x19c09549b38a6a 0x26d60fc885480cf)) (q (w 0x3723c1c783022d 0x19c24e7c49f067e 0x27e61f48be1151a 0x21524ffc2271471) (w 0x31f43b04a0787d2 0x1c1c47c87169427 0x288e5a48beb143b 0x1a42525c1d50eb1))))) (q (q (q (q (w 0x3314538c19d04e2 0x30d43834a938312 0x249c18e845e9567 0xc640118792924f) (w 0x13da22ec45d063a 0x72c5874ad994b6 0x29c60c48a7095d7 0x10ba50ecb491439)) (q (w 0x26c01980ef0436 0x1eb45a64b1380b2 0x179c5fb86909643 0x1c2c06480cd01aa) (w 0x25664ac8690967b 0x21c463c81930019 0x1e4440080471042 0x20060ea843713a2))) (q (q (w 0x8a45888ca11619 0x339a410c1d50e16 0x18c2b8882116ee 0x4ba410c1d5041e) (w 0x18b4410860901ee 0x2572410c0630e0e 0x2d8c21888210192 0xe2c0ea8803033a)) (q (w 0x2832410c7070e0a 0x2d8c2188c4f1a2e 0x754389879300c6 0x1c1434880d50ae2) (w 0x200438988211526 0x1c143838b490e16 0x331455e85630c5a 0x208651189bd0ce2)))) (q (q (q (w 0x70c2188b630429 0x9cc14d84fd0312 0x3f45a4838b0476 0x18b438280d50e0e) (w 0x12145b18ab08537 0x18b4538870489fb 0xa6c389843709fa 0x331455e85630d22)) (q (w 0x1ab451189bd0ce2 0x10c456c429b9042 0x1c1421b87130716 0xa6c0ce84fd0e0e) (w 0x26f455e8cc50ce2 0x1c5a14dca230ac6 0x208642a84fd8aee 0x33124aec4fd0e21))) (q (q (w 0x179a506cabd086e 0x187c45b8691050e 0x2a4e0e58bd29447 0x21544de8abd0ce2) (w 0x1a4406a812f00c6 0x2ddc09e85e7050e 0x1c145a486c71446 0x1ab407e8c9b0536)) (q (w 0x2ac64ae87070c5a 0x179c363813d1445 0x1c145a48ab11696 0x18b435680fd0536) (w 0x1de442a4a238e0e 0x2acc27e8b490e22 0x3342f344fd8e22 0xec41e789850ef3))))))) (q (q (q (q (q (q (w 0x117c21889b09563 0xa1c34880d5024e 0xe2c2a0862d079e 0x26c638387050e26) (w 0x260c382812708bd 0x14ca093c7130a1e 0x179c06681271562 0x1c4c2a0838b1362)) (q (w 0xa6c31687050e0e 0x239c2b7412789fa 0x2acc27e8b490796 0x117e093895d0536) (w 0x1c5c62283fb0919 0x15c4218843709fe 0x257455984fd1446 0x49c22f85330a1e))) (q (q (w 0x29c433743fb8536 0x118414d862d0e0a 0xa32246c4fd07f6 0x13f41fd892304d6) (w 0xa6c22f85330a2a 0xd7a246c48d024e 0x22e447f80af184a 0x1234348824d0f6e)) (q (w 0x14541fd89231632 0x15c4093845f0a66 0x49e27e8a230536 0x45a1afc57710a9) (w 0xfee52781d51a42 0x1c1a22fc1370c11 0x1c4438b857711f2 0x4f4673448d9692)))) (q (q (q (w 0x1b1c2f38063019a 0x13f631682871006 0xb1c3048c0d0d8d 0x200427e86911872) (w 0x12344de8cc50ce2 0x14ec1fd8b19039e 0x1c2c2b887170aee 0x1c143838b490e22)) (q (w 0xa6c0df8a230c5a 0x20843884127824e 0x49c55e8bfd1692 0xa6e2b8894c824f) (w 0x7e41fdc9a510a9 0x13f659f89b4891b 0x14222a0c7df0d7d 0x96e2b8826904b6))) (q (q (w 0x19be2b881cb18ad 0x2c22338c53b0ad1 0x298c5ac8b11048e 0xaac4188a3716ba) (w 0xf740ea86e30f32 0x31a4429843a9043 0x2d840c8816b14c6 0x2d6432989ef041e)) (q (w 0x75441082c5058e 0x26da410c6e307ba 0x139c55148538a9a 0x11644b28652929b) (w 0x7545ba820f13de 0x1dc016809892bb 0x1eec5ae82449363 0x8b433c89b1136f))))) (q (q (q (q (w 0x27fc0df8b0e9447 0x1c7c3718a371446 0x2eca511c22d09e2 0x4c43648a230ae2) (w 0x212a511c6c915a6 0x26c107835103aa 0xb143298031036a 0x7dc36485230c16)) (q (w 0x13c427781311446 0xdbc38d4a23845a 0xdbe1ee8a230702 0x288e364813d0c5d) (w 0x349a1b7c36f0bd2 0xb449b809b0226 0x98412c8b5d0fce 0x13c40df8653109a))) (q (q (w 0x15c420783811626 0x1c7c371862f170a 0x1b241ee836f0262 0x1b245698a230bd2) (w 0x148e29186c886df 0xc402289e30ca5 0x1f9e028809b012e 0x7c092841b01e1)) (q (w 0x2132042c02d010a 0x278e02d8d270226 0xb1401680850126 0x46a042c0bd0ae2) (w 0x2f40428b5d13c6 0x15c4317813d0bd2 0x1b24098871f0dc6 0xf741b78ba1058a)))) (q (q (q (w 0x2163648bb30702 0x2141b7cb9b0e35 0x148c30540858d92 0x23e438c4085810a) (w 0x106c61788cc9447 0x1c8c2a289b494e3 0x15c44d2807f1042 0x21439284c10e32)) (q (w 0x18bc5c285230c16 0xfcc61748218d92 0x10745ac8c309547 0x46c08e82c50436) (w 0x3c2558c71f0dc6 0x86c08c80331202 0x2d640d8821295a7 0x2ac456989d30ca6))) (q (q (w 0x20841ee8c270ae2 0x49c371871f14e2 0x1eec05a8b85010a 0x1b24317813d0bd2) (w 0x274e09885230c16 0x2d4262c4c5023d 0xcc52980f095a7 0x7e4569821b0232)) (q (w 0x2d453883dd184e 0x182c09e85e90f76 0x1b8c38f81310a46 0x274c3398725043e) (w 0x214364862f170a 0x47420e81b894a7 0x309c41089d314a6 0xf7409887bb016a)))))) (q (q (q (q (q (w 0x21409385230c16 0x18bc09e85e9170a 0x2d0c3f341b98d92 0x4c408e8ab1083a) (w 0x4f42f48571010a 0x148c3058c2100a2 0x1b243178b8507ba 0x1f9c1148b429043)) (q (w 0x2fc05e8a830ca6 0x1b8c0dc8c211042 0xf7404281310e3e 0x17a42b885230c16) (w 0x1b243178b85027a 0x2a0c075842e8373 0x4f42f480bf0fcf 0x148c30586c90c5e))) (q (q (w 0x2086098871f0dc6 0x31c15781e71685 0x24c04d80771042 0x15c41ee80850262) (w 0x6e40168005170a 0x4f42f480bf1506 0x148c30586c90c5e 0x349a063c71f0dc6)) (q (w 0x2a0c063805b022a 0x182c38f86e3017e 0x18bc09e85e90a46 0x107426240c78d92) (w 0x6dc3398099043e 0x9400f865303ca 0x309c53880f1109a 0x17a40dc802d018e)))) (q (q (q (w 0x18bc5c2813d0ae2 0x1c94098871f0dc6 0x1b241ee81f9010a 0x492063c5230c16) (w 0x2a140f2808f058a 0x9400f8d15022e 0x1c7c20f80f10192 0x49c4d280f30262)) (q (w 0x17a40168b85010a 0x2d74364862f027a 0xf74291860b018e 0x1dc1638b42811f) (w 0x16c049809b024a 0x1c7c371808f1a4e 0x17a401680850262 0x2d74364862f027a))) (q (q (w 0xf74291860b018e 0x3c400f8092810b 0x2d1420e8113011f 0xb45c28131010a) (w 0x1b24317813d0bd2 0x148c30580c716ba 0x43c3f3408587ba 0x4f42f48085017e)) (q (w 0x1c7c37180c70c5e 0x148c30586c90262 0x1b22042c6c906de 0x2142e2862f0282) (w 0x31e6868704810b 0x6e6310821b1969 0x26941b7c08505c5 0x131615981f90d92))))) (q (q (q (q (w 0x163c068806f0e09 0x1c7417189d90582 0x1ca404286e10ca2 0x4a40d486930516) (w 0x214079862f0256 0x1be3cd81f90d92 0x3463928ba10135 0x1caa0d4c0630255)) (q (w 0x3154329406f80de 0xa3a291c0bd021a 0x1caa147c52f04ca 0x1c6404283b11196) (w 0x1c7c3718b830e36 0x148c078458f83f2 0x4ac09480630192 0x1c92291c0f3010a))) (q (q (w 0x163c29147e796b6 0xb4037879b0c5e 0xb9a291c3dd16ba 0x1b240fc879b010a) (w 0x2e5455587e69043 0x2f408686530136 0xb438f86e3017e 0x3c2086c21716ba)) (q (w 0x2084086858f12a2 0x18bc04286c90a46 0x1bc3cd84c501e6 0x1c6c1ee8b5d005a) (w 0x1be38f86e31706 0x6c4086c8a90259 0x13160be879b0192 0x2a0c21781150135)))) (q (q (q (w 0x131407880bf036e 0x18bc0ac83f9010a 0xc438f86e30e0a 0x148e3ca8724898b) (w 0x33f411482310ce6 0x107c1e788cd0e52 0x1b8c36484c50836 0x56434980850e3e)) (q (w 0x2f41638652898b 0x106c0ac8a710242 0x1c7c466805b1706 0x6a4049458f8dc6) (w 0x3cc5ae802d0fcf 0x107c466805b0b1e 0xfe40ac879b010a 0x1c7c3718b830c5e))) (q (q (w 0x2fc5ee80f08b1f 0x564042842f1506 0x22a6016871f0dc6 0x44c087841d011d) (w 0x3cc5ae802d1152 0x1b8c5c1862f02b2 0x974635408f8e3e 0x15c415782ad0236)) (q (w 0x9761638c4a821f 0x194a087c10f0135 0xcc087805913c6 0x15c40ac821b083a) (w 0x97438f86e31706 0x10bc05f8a82821f 0x23c12e810f023e 0xfe40ac879b0b1e))))))))) (q (q (q (q (q (q (q (q (w 0x1f9a087c6e30e3e 0x23c20f88cd00b6 0x43c01884c501e6 0x1c7c3718b830c5e) (w 0xfe40ac879b010a 0x564207806e811f 0x21c623410f811e 0x21419480f0898b)) (q (w 0x163e031862f0f36 0x1ca4291caab0a45 0xa2c0db809b0ce6 0x1b8c0ba805100ea) (w 0x1b2434980850e3e 0xc42c780b5017e 0xcb45f347e782b2 0x6fc39485230136))) (q (q (w 0x8c339828b036e 0x163c05f87e700ee 0x1a4c042871f0dc6 0x148e364803102b2) (w 0x26a2c7c47309e1 0x2aaa1bcc05b06f2 0x2bb40ac84c5017e 0x1b8c1bc83c90e52)) (q (w 0x7e401881590e3e 0x131629183b1021e 0x135c29385530e55 0x16c1e48729010a) (w 0x1c6c3cd871f0dc6 0xec436481f9011e 0x1e1426287250a46 0xc4047871b02b2)))) (q (q (q (w 0x18bc29183b10d92 0x135e10b8820898b 0x2fec08f44c5898a 0x2641b382e30566) (w 0x5643cd8085036e 0x7e4018808f0e36 0x148e262810f0d92 0x5d4188831d0055)) (q (w 0x6c4048805100b6 0xc40ac80e7036e 0x1c7c37180b5017e 0x262073c523098a) (w 0x13140738523836e 0xfe2073c03102b2 0x1e6c0428c71109a 0x2f9432985710c5e))) (q (q (w 0x131606480e707f2 0x27942848ae10a4d 0xa3c12c82890e52 0x1401680f10762) (w 0x194c05e84c5136e 0x7e42b88bbb17ca 0xfe4073825d02b2 0x1ca466c8a84851f)) (q (w 0x2ce41cd828901e2 0x2f9432980bd023e 0x23c3498085005a 0xfe4073825d0d92) (w 0x13160ac828f00de 0x1c8c3958b7f0b39 0x1c6c3cd854f0e32 0x154e1fc862f011e))))) (q (q (q (q (w 0x19e415789b71211 0xa3c03784c50aa6 0xfe4073825d02b2 0x1c941ff8704851f) (w 0x24c262caab07ff 0x13c1a083110066 0x2d41f287bb039a 0x16408d8121017e)) (q (w 0x1c6c042871f0dc6 0x1bc1fc80e704ba 0x154e0ac808f081e 0x2f408d8051136d) (w 0x23c207806f0ca6 0xfe4073825d02b2 0x213432945538aa6 0x103c037811b00b2))) (q (q (w 0xfe4073825d02b2 0xf941ff4679811e 0x194c02c812101ca 0x1c7c3718679017a) (w 0x39c12e871b010a 0x23c207806f07f2 0xf9426240e582b2 0x194c02c81210126)) (q (w 0x1c7c37180bf017a 0x245a049c159010a 0xd3c1e487290afe 0x24c08f811b01e2) (w 0x1b8c2a9802d01ca 0x97438d80850e3e 0x103c03783f901ce 0x1672037c159011e)))) (q (q (q (w 0x1c64391872b0992 0xa3c339806f0a9e 0x18bc047871b0f36 0x214194406f87f2) (w 0x1bc031862f0f36 0xec40fc84148127 0x46c1f2808301e2 0x1c6c0ac8085023e)) (q (w 0xfe4073825d011e 0x342041c09300de 0x1c14654836706da 0x952049c085005a) (w 0x7e404987bb008a 0x194c02c812107ca 0x43c04180b5017a 0x1c6c073825d00de))) (q (q (w 0x1be1fc8159011e 0x71c2a7895d0941 0x1c9408b87230962 0x130440f84cf098e) (w 0xc62041c7050302 0x10dc492408f8046 0x34629c88548127 0x7e44a380e58e56)) (q (w 0x279c5af84370e46 0x12f407240e787f2 0x2b6a087c1f90e46 0x43c21b81d50cde) (w 0xfe42a68573128e 0x7dc5d3410f89a2 0x46e21b89250ca6 0x1cac12ec53906bd)))))) (q (q (q (q (q (w 0x19cc261811b0e46 0x43e073810f14da 0x46e39185390e55 0x2152049c09305a2) (w 0x24c08b8b690236 0x2d7c55781168127 0x251c36480930986 0x29b412e409383f2)) (q (w 0x1c8c39586730986 0x1ebc296888e8237 0x46e049811b086e 0x2bcc1b981270e35) (w 0x1fbc391872b09ba 0x85c11281f30b8a 0x318458181c71356 0x24c329811b0ae6))) (q (q (w 0x1c7c37180e7021e 0x24e26883f90a9a 0x12f4394857d01c9 0x39604989470e46) (w 0x15341238c7918b5 0x2143ca86c881cf 0x19cc04987290d26 0x7dc0f98cc68127)) (q (w 0x64c65189ee821f 0x1fbc08786530237 0x145c073809303aa 0x13441fc80e5086e) (w 0x3964a388548127 0xa3e10883f7041d 0x1c8425f85771445 0x1a4c49480930e56)))) (q (q (q (w 0xb46079884c8127 0x19cc2618a6d10a9 0xd3e5d1872b0aee 0x3472049c0930e4d) (w 0x292a1afc72318de 0x214371836d8a9e 0x1b2404984f506be 0xfe41a781f9128e)) (q (w 0x97625e825c8127 0x2ada1a7c12b0c5d 0x6b40b9435f810a 0x118c18e808e82e7) (w 0x11cc0c9858f0426 0xdce5c38854835b 0x11bc37189491265 0x253c46b43c98e52))) (q (q (w 0xf2439486e30a5e 0x1b221e4c0930e4a 0x2d5c27c43f785ce 0x2adc36443ff89d6) (w 0x32ac3954415842e 0x11a449384f088c7 0x24c39286e308c6 0x10563498085082a)) (q (w 0x10520dcc15b0371 0x3921e4c3c915c2 0x15d41fc81d5170e 0xdb427c40e58e56) (w 0x39414787f302f6 0x1c941fc80850dc6 0x251c39585750126 0x85c1af40e58d92))))) (q (q (q (q (w 0x321c34986c901ca 0x153c52740e58792 0xdcc0ea8b7506bf 0x207c1b044158e4a) (w 0x129c1b3832f0e0a 0x22ac27880630a9e 0xfe414787f30422 0xdca231c0930e4a)) (q (w 0x251c20a846303aa 0x321c04983f903f2 0x39607287290792 0x1c9421d835f12b9) (w 0x39421e81d50126 0x27d42e240e587f2 0x29b4063406f80de 0x1c9c5aa80e50ce6))) (q (q (w 0x3962648854818f 0x2952063c1f9018d 0xdce128854d048e 0xdbe36481f906dd) (w 0x20f2072c53901c9 0xf26364872b010a 0xf821b7c2b306dd 0xdba20ac55b0912)) (q (w 0x394391436f8f36 0xf264a383c881cb 0x2141e4806f0c15 0x2840b3406f8d92) (w 0x8642ca81290f82 0x1c7459689d905ce 0xa4c34980850ca2 0x1cac0fc80c709ea)))) (q (q (q (w 0x1b24394894707f2 0x2fb2050c62f0bd2 0x13243908723086e 0x2820b3c54d099a) (w 0xd3a037c72900de 0x39c22c821300c6 0x194c07988270ae6 0x27fc51b8c6103aa)) (q (w 0x214371806f022e 0x1c94063854d0e3e 0x251c1b783f90126 0x286266885480df) (w 0x1eba037c1bf00dd 0xd2c0fd42199382 0xc440e784b111ee 0x1b8c28a85130ca6))) (q (q (w 0xfe406382190e3e 0x11e423d836f08d2 0x1a4c0c584cd0e4a 0x394049806f0fea) (w 0x3964a3872b03f2 0x2c14329843913cd 0x11bc072811713fe 0x1c94371806f08f6)) (q (w 0xfe4063854d0126 0x10e2037c94706de 0x1c8a072c2ab03aa 0x85c1fb40d181a2) (w 0x7e4042894700de 0x1cac0fc8a2280df 0x86634984cd05b6 0x7e40b384b101a1))))))) (q (q (q (q (q (q (w 0x1a4c16d83f90e56 0x24c39284eb018e 0x249a068c4d700de 0x34427c8167886e) (w 0x86439084f10dc6 0x1c94063806f09ae 0x2ee41ff40d18126 0x15340378a690433)) (q (w 0x24c39286e3018e 0xfe4068867309ae 0x1bc10c81d5051e 0x1c9437180c70a9a) (w 0x34433984d70126 0x13c410c816707f2 0x1bc26b80d10ce6 0x24c39280c70a9a))) (q (q (w 0x23a037c3f90dc6 0x23f43fc82131182 0x4b4318408f9462 0xb1c1628a308127) (w 0x3462658854818f 0x18ea0b3c4370f21 0x19dc3b142db8256 0x63c1308c4c869f)) (q (w 0x269409b883c86df 0x185c36a876f0c76 0x28fa1b7c36f058e 0xa045e043c9838e) (w 0x1e7c4d283c9189a 0x1be44e588530a9e 0xdbc0ce819b031e 0x3fc08085aa8793)))) (q (q (q (w 0x153c0fc834e87ef 0x1b543cf8788869f 0x1dac13a82ab0a9e 0x1dbc0ce81c715de) (w 0xd3c3b543f986de 0x1d6c0248aef0556 0x1db457f8aa4869f 0x99414086d504a2)) (q (w 0x31041f686170ede 0x31341a785ab0e6a 0x6743a783f915f6 0x185c1b7876f031e) (w 0x26940cd83c907ee 0x29440f78c4c831f 0xb9a128c261041e 0x85c2e886d50282))) (q (q (w 0x18ec10a820f00ea 0x26940fc818f03a6 0x7e44d28ba4869f 0x174431d814106df) (w 0x8fc0c781e500ee 0xd3c12585ab0e9e 0x2af44c9434f8daa 0x1dac1a781d50ec6)) (q (w 0x63c45081f9134a 0xf265078802869f 0xfe613f82831899 0x63e0c7834f04f9) (w 0x3243a78c7303c9 0x17cc31d813d134a 0xfe40c782790daa 0x153456f879e869f))))) (q (q (q (q (w 0x217c1078ce103aa 0x17cc31d813d0ad6 0x85403a823687ff 0x118e0e982378766) (w 0xfe40c7827907fd 0x1b540fc826102fa 0x23c442643ff869e 0x269409e848d0a6a)) (q (w 0x1b541ff87250c76 0xd3e1fc85f3069e 0xd3c14082851899 0xfdc0218ae6869f) (w 0x79412884510552 0x63c13b82790e9e 0x63e1a781c70302 0x1852128c8e10d95))) (q (q (w 0x186a13cc76907da 0x1aea1a7c6d9026e 0x27ba1fcc73501fa 0xefc68343ff8456) (w 0x11ee686811688f3 0x11921d6c35b0759 0xb7402f41a38346 0x1316053867a8913)) (q (w 0x2a7226bc3990245 0x6bc3c944dd82b2 0x2b0a29cc1d50422 0x9fc5164553808e) (w 0x42c68945758506 0x16140a087b88217 0x165611380de8b0b 0x167611f890d041e)))) (q (q (q (w 0x273a100c9a50401 0x18ca305c571106e 0x194664285ed1312 0x1dbc2eb89390e2d) (w 0x25b40ae8bb08cdf 0x317c36b46738436 0x19e619f8a248cef 0x28822cec1d30b39)) (q (w 0x7340fd467b8a9e 0x1b5460082e48d27 0x1c5c47486c685cb 0x1b6a38dc7110c12) (w 0x129238ec76f043e 0x26f42464337866e 0x272431947219756 0x18dc5e485cc8f0b))) (q (q (w 0xe23c4c1f90da2 0x1f82029c00300a6 0x524277838105c6 0x37c6578bf5177e) (w 0xa144d281f9050e 0xabc159807b047e 0x1162b880450086 0x114564808b0595)) (q (w 0x3294686404580f6 0x26940fc81830e16 0x1e565d5848c8117 0x1934430879f90f2) (w 0x15c40f781f3055e 0x12c450347b9839a 0xe9c29684eb08ca 0x107418c83911756)))))) (q (q (q (q (q (w 0xc1ba889d110e 0x1f864d281f9001e 0x15c027829d0d25 0x14c1c189fb096a) (w 0xc8c3dc87e102c6 0x30c06f81cd008a 0x269408b808b195e 0xa14143824b04ea)) (q (w 0x1e7a022c23f049a 0x734684843b0cf6 0x45c04580df008a 0x93411f8285134a) (w 0xb2c20f8382808b 0x13e184830d1682 0x19fc02782750b39 0x118a022c04503a6))) (q (q (w 0x17f43e6817f04ea 0x343a027c27703a6 0x3134652881b134a 0x8fc126828503f2) (w 0x178c4cd86c880af 0x52438d8c230c4e 0x7e44d28117134a 0x13c02b8c21050e)) (q (w 0x7545204045808a 0x15e2b88ace809f 0x281a045c19d15d1 0x1f0c42a40c38f3a) (w 0x736662885482c7 0x1b9c13acc1b1315 0x12ac36942778dea 0x2a3c26c871d043e)))) (q (q (q (w 0x205442a421f83f2 0x254c684430d83f2 0x57404c43838306 0x6c44268b0e88c7) (w 0xc5078a568957 0x1be226cc19d148e 0x84647459d8cba 0x34ac0f484c48bfb)) (q (w 0x6960d2862c8cff 0x7a42558af70fc5 0x6c4126854d114a 0x4ac313469384c2) (w 0x22e238dc1f905c6 0xbe60b6817105f2 0x13162a68aef098a 0x93413e869310a5))) (q (q (w 0x11f623e8a608d27 0x1574365825105c5 0x11245cf455d8ace 0x189c09a85bc8e3b) (w 0x25e209ac14b0c06 0x1534676414b8616 0x1e662a787988f3f 0x19ea3dcc54f14dd)) (q (w 0xb4c4ba467b839e 0x1f860ae8aa28f9b 0x13121c1c65d0705 0x15fc09c44c58f3e) (w 0x15fe2a689a28273 0x31823f1c54d1921 0x197449047e78a9a 0x1fe64fc8cc48feb))))) (q (q (q (q (w 0x14a087c10f009d 0xb2c442405382f6 0xe865a083a08597 0x19d216ec2dd0251) (w 0xb7c46e46758f9e 0x205660d892685bf 0x5ca40dc18711a1 0x26f410041738882)) (q (w 0x4fe09f83d68403 0x6b21ebc15919f9 0x7e417241ad8456 0x11065a089a685cb) (w 0xd52410c17b19d1 0x131c33843558abe 0x19c60c18b128abf 0x2a2427584590945))) (q (q (w 0x83c25889df008e 0x4e2413c2270396 0x19ec08741398a42 0x14862be878a821f) (w 0x23ca2beca731259 0x2d0417f485f8282 0x2086112882085ff 0x17e20acc1590ce1)) (q (w 0x151437a4671932e 0x14f442a45458dce 0x17ac20585c6910b 0x1a4097440b8e32) (w 0x37c06d827c9153 0x232e0088afd000e 0x15c45628ac70019 0x23460e1891e801b)))) (q (q (q (w 0x119a3fec7fd0c81 0x14f435948d7893a 0x12c56148dd8e8e 0x23a64d2811691c3) (w 0x1f0c478cbe109f9 0x26940fc81629213 0x245e2818908921b 0x245c452843b0cf5)) (q (w 0x7a45448ac30096 0x7dc0f784ef0a06 0x247e1dc8658922f 0xee464483e70bd5) (w 0x23a2490c4171952 0x13bc2a989df122e 0x7a428181ef1512 0x219429c491783ee))) (q (q (w 0x6b4006492794c6 0x2862494c571151a 0x72c0878167168e 0x24a42b8800d15f2) (w 0x2b0c252492d886e 0x209c11384ef1273 0x372413c4b10396 0x213c10844bb8976)) (q (w 0x31b4274494790ca 0xd0c25789cf09de 0x1e4443082549293 0x1cc3d042558ae2) (w 0x1c5c320873b0d82 0x1c1c07e86ac8f43 0x2eb435d49518c5a 0x72c0b349538e6a)))))))) (q (q (q (q (q (q (q (w 0x25b60e5828e92bb 0xd1424f4975801a 0x1e421a2c57106a2 0x4124a3c571128e) (w 0x11c19d49798086 0x140058078808f 0xcae195873a8677 0xb3a1cec39d0a3d)) (q (w 0x1ab436385e70576 0x2d824c4c1f90d22 0x88c2d94993844a 0x1fca111c6270c76) (w 0x1fce27784f1092e 0x1b1c2de8abf0d4d 0x1c5a4d1c6270d96 0x18c29c49a787ce))) (q (q (w 0x2a5a4dbc12d022e 0x23f60bd843911fa 0x202430082c30d81 0x62c60888469013) (w 0x25e409148479426 0x269c383403b8076 0x16561158594934f 0x270638a84cb0ebd)) (q (w 0x127e24f871d094d 0x272636a84bf0da1 0x272e3b784bf0ec1 0x274e34d80d50c6d) (w 0x150e35385430dad 0x1dee1cd877b1239 0x247639785490d69 0xb8a229c56308a5)))) (q (q (q (w 0x249424f49d99012 0x8ac5e349e5886e 0x145449787ae93eb 0x1d6a497c49f0a2b) (w 0x8da4fcc7110812 0x8a4514423783ae 0x97431c49fb844a 0x83a4ffc63b00be)) (q (w 0x6fc53b89ff0f2e 0xa4c0bd81fd0362 0x21524ffc9fb0c82 0x289602f8a23900e) (w 0x201442a4a3783f2 0x7f43cb89ef147f 0x2152520c29300be 0x29045124a4b80be))) (q (q (w 0xb1462189fb152a 0x19ca512c1f90292 0x28da069c0d306fa 0x2c9452546739552) (w 0x6241364a4183f2 0x8e411f8b110c46 0x27ec07f82ab0b36 0x2c1c3cc854f1062)) (q (w 0x17c0fe86730f2e 0x28942cdc2930c56 0x20d451d48318292 0x3bc2178a7f12d2) (w 0xac2077c2b3127e 0x3c461e87d10152 0x2a0c04483c7016e 0x145b9863b01de))))) (q (q (q (q (w 0x18d44128a7d17ca 0x19040fb81c70c56 0x1fdc04240b79452 0x18c431c83e5130e) (w 0x15c42a7862d1722 0x18ac31a8641016e 0x4c4418814f0bf6 0x18f41f288a6816f)) (q (w 0x2de13080b681df 0x2dca3fbcb0b0c61 0xfb42c5863b10c6 0x2aa431886390586) (w 0x7e4320862b160e 0x53c2fd80b70c4e 0x162e0be89fe816f 0xb0c31d87f70c71))) (q (q (w 0xd7a3fbc6270c82 0xa4c0fe87f70f2e 0x17ec05b89fb045a 0x7e452540b78b16) (w 0x2dc621859a86bf 0xfc423e40b78b16 0xc41c083791a4e 0x11bc3bd83d086f3)) (q (w 0x162e5e689b488fb 0x19ca2cdc63d00be 0x1f5c42a4095812a 0x18ec2bb8a9500be) (w 0x11f407745778c82 0x18ac3208577012a 0xb0c31340958c6a 0x86c2fd8641012a)))) (q (q (q (w 0x28fa04ac6350c56 0x7e404a8a9500be 0x25626585e680bf 0x3be2e684090b85) (w 0x26942bbc1f90add 0x18e42a386248ce7 0x3e41f0454783f2 0x1dee13180f081f3)) (q (w 0x1fde07b8b290c01 0x1ac2418c8bf0d79 0x26da3fbcb1d0fee 0x250439c48639336) (w 0x1cc67d48a78e62 0x4dc362494180c6 0x266e5418d26930f 0x13c2303c9870c0d))) (q (q (w 0x11cc4f6822b011e 0x5f443c83e9022e 0xe04693408f82f6 0x23e0478abc930f) (w 0x17424dbccb70c6d 0x1aec36a8735165e 0x1a2c0a085b893f7 0x1b2c0a085c693ff)) (q (w 0x342638aba944b 0x233c1d34a3b9632 0x17ca467c0bf01e2 0x261c09a499b9336) (w 0x30146074a3f8292 0x1cc037840d01aa 0x1854606869c9497 0x4dc30b497392e6)))))) (q (q (q (q (q (w 0x266c2e84a538c76 0x13fc12a499b8df2 0x176a12ac2ab13e2 0x1b1a27fc63f077e) (w 0x7ac57741a5834a 0x253425041f583ea 0x25362b884eb09de 0x1b640fc82b916d5)) (q (w 0xf7215cc61b0d7e 0x13d44a749f18c3e 0x295649e8854929f 0x26d2536c8f90db5) (w 0x7e40504a6f8166 0x7e44898a6c8143 0x5ba536c6cb0166 0x244c5374a718f52))) (q (q (w 0x244c62c8a6e94fb 0x1b441b8834694df 0x26da1a3c5bd0daa 0x50431d43718282) (w 0x188a4dbc6d50ba2 0x6e469649ff93fe 0x29fe36786c50b7a 0x16bc2e085cb0371)) (q (w 0x29fe53f813d0282 0x28f2544c38b0f45 0xc4251ec5110476 0x482547c8ed063e) (w 0x2c02880c504ce 0x2a5e07e83e284cf 0x18c254ec3e70db5 0x7e41734aa3944a)))) (q (q (q (w 0x9f40df8afa85cf 0x4a431e4aa5888e 0x2ac64468aa49553 0x1ce42fb84070c7d) (w 0x18fa3b8c7290ee2 0x1d1a55fc5f7027a 0x2b1635987431726 0x22da515c0051455)) (q (w 0x2b3e2fc86411926 0x2472569c8d91755 0x11142258bab066a 0x2bc055869295b3) (w 0x22e612688b911fe 0x2b7e2f5853b0bf1 0x2b864d281f9140d 0x66c0e38227041d))) (q (q (w 0x184630886ce95cf 0x1824576c4cf09f9 0x27f43cc4af38a76 0x5f444149fd82de) (w 0x283c0cf81649107 0x2c0e668846082cb 0x342582c8f90c19 0x3645154b098a76)) (q (w 0x2c4e26086089617 0x1faa250ccb90941 0x43c56d47eb9626 0x13542ad4adb83aa) (w 0x25fc4df44d58af2 0x2bf457b8a108af3 0x2264151827c9627 0x235c5238005004e))))) (q (q (q (q (w 0x54c39f449d893a 0x235e12188fe82a7 0x2b6a2a0c5410bc1 0x26946864adb8a9e) (w 0x10aa341c1f90d06 0x1a0c3894b1d9716 0x12d41a946839756 0x2ca6132853286a7)) (q (w 0x1e4a596c20709f1 0x293a59cc025003e 0x266259fc57103aa 0x70c4ea4b458a9e) (w 0x2d1e0a286d693ab 0x1af25a4c2831a45 0x3dc07e8619018e 0x1af25a5c6830ea2))) (q (q (w 0x79c0f782af1a3e 0x25320f3c0f30ae2 0x72c3b5875d0962 0x1c4c41484c10996) (w 0x28e435e494d8d06 0x79c39b80fd1696 0x15c434186fb02f6 0x1d744f78b4a83cf)) (q (w 0x20a4265879903aa 0x1a0c07e86bd0e26 0x29aa5a5c0f30f2a 0x29ae0d683ff08e6) (w 0x1a825a5cb4b0e6d 0x33406a85f51692 0xb143cc88289693 0x3dc07e86190d7a)))) (q (q (q (w 0x1cdc07987950d06 0x79c341822b144e 0x130438941e79696 0x79e3ca81e70ed6) (w 0x1e543ae84cb0e25 0x26945a481288ebb 0x338c1aa4a2783ce 0x79c2b18b470e6e)) (q (w 0x1c9a39bc7950e26 0x1e544a68a27944e 0xdfc10d8986929b 0x18642fa85d3126e) (w 0x1b5c09b813d0282 0x1dac39b8745129a 0x1d4438988290982 0xdfe3ae87950df6))) (q (q (w 0x1b5c0a08227144d 0xdfc341822d0ba6 0x1a840e5880286ff 0x4ac06a8b4900c6) (w 0x174e34189a51552 0x1d943a28727168e 0x1dac26084bd024e 0x1e540f3875d06fe)) (q (w 0xdfe1158a6a83cf 0x18f22fac2590fa5 0x2db435e41e783ce 0x1a0c4d286fb06da) (w 0x2dc230cc1e71602 0x67409c468388de 0x79c48d46a18336 0x2c042e987268df7))))))) (q (q (q (q (w 0x2c420f3c63d03ce 0x7bc52245d3833e 0xdd45d784a28e27 0x128e27584ef08b2) (w 0x1af431e8d1f03cd 0x7e416741e78df6 0x79c5f8848c859f 0x33220f3c1e71052)) (q (w 0x79c4d288550c32 0x2eac3b986d703f2 0x89c527846a83cf 0x18660ce820f07fe) (w 0x67410787130555 0x89419782e88c7b 0x1b3c0db8afb0b0e 0x1304107879300c6))) (q (q (w 0x186436a819d0d8e 0x192a174c1d50a9e 0x18f4053845110c2 0x153c17487d302de) (w 0x344436542e983aa 0x1a9c059862708a3 0x200c03180c905d2 0x2cc22846198fa6)) (q (w 0x1af61df867688a3 0xefc36c8a7316c5 0x19da36bc6c9033a 0x72c06486d70fe2) (w 0x192c06b85e30156 0x19de3e9861903ae 0x67433b854b0939 0x1af42f146778c32)))) (q (q (w 0x99436c89150d92 0x84c0db8b0f0502 0x192c05580d70cee 0x1b3c30c81cb03ae) (w 0x18663e980c9033a 0x11a4539887b0db1 0x119423385e30d92 0x9c00f80d914ae)) (q (w 0x7e43e986190006 0x1b2230cc2e9033a 0x114233bc62712aa 0x295c0318627019a) (w 0xa1412b846b0016 0x19dc1df86d90502 0x1b2430c86a7033a 0x45185d2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,269902967976462551764787347462),(3,1026919682631073927),(6,1058468520059568296),(8,1026919682631073939),(10,810742502202146832),(11,10847144907794660253719),(14,900812295659192457),(26,7822338328240803946633),(27,114910240563337),(28,435805674616520401644369838214),(29,544750443661985150461935739019),(30,544755279439118145865691332752),(31,66497856824778177679360139),(34,9187482954240879911051),(35,15705137295),(39,1062978719843836079),(41,53199119357152700186869899),(43,1099011914909606109),(47,123709890822174),(51,2287607951916737445905),(55,1491030),(61,11678122127),(62,12215058583),(65,842268245523873854),(66,704545),(69,8671010146774538379437),(71,1053967668472569918),(73,405358053471469582),(74,83570333638680),(80,67077122015279),(81,8117414157133615882380),(88,950361788171845811),(89,524351),(91,842269347316768798),(97,1053968769125187646),(99,68915745429563624255717533),(101,83566574952471),(104,576527829425578046),(105,616563056637872149712663191697),(110,1126029664987136204),(111,1026919683100868776),(114,75566350250608711869808815),(115,1094498969231777973),(119,8486150840086859743246),(122,4612203964823819771933),(124,4501419935183594283037),(133,66800826086393288456257672),(134,4624852433615060146392027569053718),(135,1058470169796796589),(139,11677450286),(141,1040455770481967273),(147,131956496654414),(148,279240771163602966),(149,279240771163602958),(150,279240771163570190),(151,279240221072211982),(154,10470162465),(156,8486502173637977514081),(159,316945899096174978375140761625),(161,123155504037921),(163,85772108693537),(164,10470228001),(165,1085496718383653069),(166,123155772473377),(167,15033663521),(169,8486511163792654278743),(170,83569393803297),(172,557135888979170513673707004049),(177,102263172218942),(178,9150666051479267565703),(179,8966176092743833829514),(180,194620672491619),(181,873790146729820294),(182,873792345753075846),(183,1058448728716075162),(184,124804368777350),(185,277330306866150144393750085666),(186,873791246241448070),(187,873793445264703622),(188,873797843311214726),(195,107214464712872),(198,409860003831472150),(199,1080966727188471920),(200,788223404620783751),(204,12483256350),(209,70126220825223339401609350),(210,10201186337),(211,1035927981128999046),(212,644048833722179610),(214,1085494518957334697),(217,109962371203209),(220,72846193360510994301034649),(224,70427603630808318149271692),(230,1080990362997047358),(237,837765199746654346),(238,1053944579064430763),(239,1053937981860438154),(240,1053944578930204810),(241,1053944579064422538),(242,8412557569709665730702),(243,1982578),(250,1094477526070567053),(252,129),(255,37782289463144991374442527),(256,131951059394602),(257,1116994972370542650),(268,619042866057443087132136964271),(269,8412728729037172129949),(270,355820107844632593),(271,72544182762071484564897839),(272,1116992773347287094),(273,131951059410974),(282,1035911484024561697),(283,72544219934816898037104779),(286,1085494518957547718),(290,9224218816401206624403),(296,10469720097),(297,837769598330101906),(298,41543344660341407400189647196272361642),(299,1089973376486105234),(301,1094497319091937461),(302,68727060914238),(307,4462655047742850250367179798225035),(312,47832447107103),(314,70124892249772432604921935),(315,8634121168817842946127),(316,1053928081825964123),(327,8486322025807343861928),(331,562982392370028573),(332,549472143847800858),(333,1004405533187612826),(338,1022411130838671439),(348,1116994972639232032),(350,4612231017210325721117),(357,9150670557827942711496),(358,5050916748228279694518374927654944),(359,292766964819157017),(360,137451504312347),(362,72846525446946367144100034),(363,1126033512673271955),(364,409860003831472142),(365,8854941592625858428942),(366,247715573772009494),(367,211686776753012753),(370,8855139778499266871328),(371,35738289045536),(372,8671010148974031396928),(380,73449143448125039587704966),(382,122408203798455938494070850),(383,1121530462130905259),(390,11677941870),(395,131955691233424),(396,13423403142),(397,15436669062),(399,1094503917571219657),(401,136905439715529),(404,680077630741143566),(405,128651182596171),(409,1094477526070108243),(410,1099011914909311159),(411,9224435015573210218635),(412,13691871370),(413,9866182799),(414,119309226336310),(417,1126029114627170474),(418,1058470172212961421),(419,72544035327717837275398191),(423,1116978477548183583),(425,72845898136035275971076236),(426,302090920856209824533436432410),(430,481935193277063238),(431,8188182558),(432,495439944778072078),(433,495439944778039310),(434,495439394686681102),(436,1040455772226904243),(437,132506990485703),(438,581890458266250522592830537760),(439,788223404418801696),(440,569486573435768328660149477390),(441,9003105604188365086901),(444,40047618319541880326771391138073092241),(447,1085496718316134569),(449,9187573055923462873261),(452,74962366992199753001500882),(455,14228807826),(456,16242073746),(458,14832787602),(459,83569393999950),(462,136355885293748),(463,66498926925102680015872140),(464,1121529363693281496),(465,465519862336850895076083253388),(468,819738700971434054),(469,48384350765078),(470,4095573548964786651151),(471,47834259308566),(473,96768768655499),(475,725148263845945392),(477,14228807859),(480,1094503917571096749),(484,8523413676186657964167),(488,75264561580636860640370904),(491,4462667441652123926058495919726737),(494,1523798),(495,5071204093573932203134818779103258),(496,549489738181591066),(497,549489187821797402),(500,15705358447),(503,15033663581),(506,12215058455),(507,8855279414832968810608),(508,1080966172666748955),(509,8590934126),(510,436896998114123801),(511,1085494515534741673),(512,549499634188820511),(513,517964540790104138),(514,8633490607694869430298),(515,4243161012903637934105),(516,463918595744325646),(517,45944494213016538323353631),(518,355810211233259542),(521,1121528813870399705),(522,2596457951153568316700270065582106),(523,576514084523606048),(524,680079280008585230),(530,75566756115031872128164049),(537,14228807835),(538,68723839295536),(540,15705358563),(541,16242229475),(542,16242262243),(544,75264561576132710451806408),(545,563010433071145022),(551,9224457533571548659885),(552,73148683096831839540084761),(553,553999935684001830),(554,3800470679781707800623),(557,128106460790951),(558,71032915320553545561235631),(559,702604427185627167),(561,68009751991577410062631048),(565,98967590600768),(566,62126769430560),(572,544983388365709337),(573,783696712094572606),(574,616567288468577162365918314690),(576,1080992019110232232),(577,1126033510593151158),(578,9150666051479267508390),(580,516151),(581,6715299424060645302286),(582,999534),(585,14564352151),(586,131957167513787),(590,9261355523117893902502),(591,9224430507025579278504),(592,9224453029973129142442),(593,4888645093211510583189242364878991),(597,75566276283479634769928346),(598,1085496168560591049),(601,9224430495480707129514),(603,131957302050988),(604,130307833176236),(605,9224453029973129265324),(610,8965964399369407094918),(617,136905372598441),(618,309521886228307428464094838833),(619,66498779342142890883367052),(620,8523413677836462317741),(621,9224435015571264102539),(622,65289410557456870878118033),(630,56221765636798486042378271),(636,1085496168627437740),(638,8188182575),(639,1116976276444995614),(640,9187573052623585460403),(641,1121528813870096557),(650,9224493566768426270901),(651,16309379294),(653,136355885498548),(654,134706416484532),(655,136355885252788),(656,549505682576826430),(657,7674606730970861256840),(668,1058448728514699406),(671,15704481907),(672,614074480144488859005058760726),(673,133053390217280),(674,15705071739),(675,128655343599646),(681,14027415695),(683,4612167953620597694493),(684,4612208489316584267835),(686,85770162094140),(687,38690238395621754188316703),(688,55011733120631324721995840),(690,72845455256526777952116878),(692,4722915982502626050079),(694,1040455772025577647),(695,1080992562020302910),(698,100616857919578),(699,131957099806782),(700,75264598474125007992398033),(701,594267438187757212844725821495),(702,1121523313090592937),(703,73449401725068867697614982),(704,544755278406032920444407013520),(705,9150670557278186627245),(706,508942496047554577),(707,1126029113016328365),(708,14351864145614343323654),(709,133598850564126),(710,75566534713553545852207242),(711,1085494517749383337),(712,10884029392041627942946),(713,1818747),(714,8892357563211104788655),(715,4612235510914348630090),(716,14315123807345938333762),(717,8188215326),(718,136904701403248),(719,544997684231815238),(720,1035908187906162790),(722,131957099716687),(723,127008761258150),(724,16242073755),(725,1080944184179867760),(726,1116972981198831736),(730,1053922586415644778),(731,136355885252797),(745,8671010148973494280327),(748,85767141990461),(750,1085496716772614289),(762,1040432131384664214),(766,1094477526070321287),(771,107212852961311),(773,8855495625552797769900),(775,128657893744736),(776,15369207841),(780,8671010146774672597056),(783,391843406298734618),(784,8892344075503443116185),(798,619039843484436965496116863146),(801,75566792792319196128297106),(802,819735405792378934),(804,837749804301860922),(805,80273610948672),(806,9224462037722206527627),(807,80273610948686),(808,15033630753),(809,98967590600790),(810,80273610948698),(811,1085463728873414798),(812,563003285842886688),(814,136905372786883),(815,3948067152569081397327),(816,128658296397888),(818,98967590600828),(820,391843406298734606),(823,1080943083728224287),(824,5608368711287790256159),(825,16108044410),(826,3947959048583220944910),(828,1126029113486319786),(829,1085496717980688557),(830,1126034063570518228),(831,9224214310602019102867),(832,563016481593065532),(833,9187564044875917033643),(834,9224453029973129404618),(841,1094477526070411414),(848,8191178623677325320289),(855,1117015865373171770),(859,126456320352314),(886,1876079),(902,72846414644858892733243558),(909,279256164393500686),(910,130304208887976),(912,16242311215),(940,5071082778171899526625495702028320),(952,1117025758696374360),(955,85770228736031),(956,684594977350869015),(957,7969808679346279465096),(958,1094506666081501295),(959,576496489585704977),(960,1094503917638443206),(961,12215238702),(962,15033147422),(963,70376126898235),(964,1035907085978009647),(965,576527830096863294),(966,137454793089219),(967,74962256293719262832951494),(968,1058470172212674698),(969,1058448728514674830),(970,1982574),(971,1058439924568932382),(972,1058449279075868826),(973,1491007),(974,15704998011),(975,1094478076094898315),(976,837737704572968992),(977,414381199000559647),(978,9224430480085597937803),(979,15033565217),(980,8965991420966902775942),(981,562999986703556637),(982,16645005524),(983,9187577560622870315190),(984,1085491219280551951),(985,8633913992245169733770),(986,75566792792319196463841419),(987,1044962122311065775),(988,1058470170803527855),(989,80273610948694),(990,562985691509030944),(991,129208119345182),(992,30239925461017),(993,1523835),(994,128104850071694),(995,707150362641645626),(996,80273610948732),(997,1040432131049119914),(998,391848903789723673),(999,516155),(1000,100065961238662),(1001,1040432131183337622),(1002,3357699267022003896351),(1003,16107036702),(1004,7584211008),(1005,16107036736),(1006,698125018559299658),(1007,4464630029828476837910),(1008,8301958157414907936913),(1009,73449401725068868234485894),(1010,137455262802098),(1011,73450656103665879947215002),(1012,1058448728581857446),(1013,5755947164180303822876),(1014,1062978718233223343),(1015,1094504467595583658),(1017,596758131813980357348623253679),(1018,75264635367615354703216865),(1019,102265050619931),(1020,9224407989025495703630),(1021,1121524411997741135),(1022,79173159346191),(1023,131957099716638),(1024,73450914551760239067619503),(1025,1040432130981970062),(1026,15435948062),(1027,15704383518),(1028,102265050898493),(1029,563000537063768138),(1030,1040455771018903687),(1031,508942495712141344),(1032,1053928081825734717),(1033,11677851712),(1034,127558852821201),(1035,15503745190),(1036,136904834932766),(1037,8412526041763293757582),(1038,126449743298582),(1039,15435948118),(1040,52896887902249042893193350),(1041,5571272528717855055889),(1042,842269899086766219),(1043,1126032413765787821),(1045,132505715417264),(1046,1080985968910385263),(1047,47832447205407),(1048,599219198566156068492266651674),(1049,1013431975439237276),(1050,1126029113016426669),(1051,131957301846188),(1052,391847256132993049),(1053,68727597850712),(1054,562985691710226461),(1055,576527280542244889),(1056,517946946456313882),(1057,15033024545),(1058,16644489389),(1059,1035927978108117031),(1060,1126003273486385203),(1061,130307833036972),(1062,137451504312474),(1063,9224453029973129044138),(1064,136347294523422),(1065,1094478076094898330),(1066,70376932360254),(1067,14564253830),(1068,6530723898583773839392),(1069,98410451886102),(1070,619045284241105712912612556968),(1071,355820106770726929),(1072,1126029114626760843),(1073,39049865605227816958818566049452204054),(1074,1126029114626662539),(1075,1058448728581857422),(1076,38689795687284129957158959),(1077,63225878470694),(1078,126458870489184),(1079,63225878470678),(1080,103915594293390),(1081,616567288468599684212614488240),(1082,66528306159694),(1083,563016481593024537),(1084,15704383535),(1086,544757697290793403921059741836),(1087,702630265642000443),(1088,136905372827817),(1089,131953543487632),(1090,576529479162642491),(1091,9187505493132019597506),(1092,4612235524110098907218),(1093,128657893703713),(1094,16644415640),(1095,8560329705972183711912),(1096,8560329705972249903150),(1097,4280162589091381600311),(1098,4501523500381562552346),(1099,9187577558973267247304),(1100,8929061901822569136274),(1101,8486326530506415587462),(1102,8892357587952331268290),(1103,1121529363693240532),(1104,1094477526070509718),(1105,15033122849),(1106,1094477526070542490),(1107,614087776889636068026990911567),(1108,2914864803867181367313),(1109,1121528814071316649),(1110,409857804741091353),(1111,436899747295928352),(1112,1126033512673812693),(1113,9187577559523492823249),(1114,136905573990569),(1115,3210012709596625584153),(1116,1126033512673534135),(1117,37783433278374451018612767),(1118,563016481593212990),(1119,4501523518525920698394),(1120,127007620407462),(1121,544971293200973856),(1122,2914864804417272758289),(1123,1089999761274945598),(1124,1121528813870252208),(1125,8412539555310954938520),(1126,8412728726838417309849),(1127,4949507172768911739095319722533000),(1128,1126029114626105387),(1129,36876296263881448235851818),(1130,1126034609567867050),(1131,9224466535821323182226),(1132,16309272763),(1133,1080990366889271354),(1134,123157785567328),(1135,1035898291227181103),(1136,14027415707),(1137,436896997308817433),(1138,137455598461123),(1139,1094503917638443208),(1140,1425454),(1141,596756016009306079611418329248),(1142,1094503917571219669),(1143,2914864804417272725521),(1144,15436038191),(1145,2914878315216154837009),(1146,1121529911972421813),(1147,75264524556531677361733805),(1148,576529479162880062),(1149,576519582283063358),(1150,70730536107033769406750889),(1151,1126033512673460370),(1152,619028659481759488027248484486),(1153,73450729886136376067539078),(1154,72540161380871713776197661),(1155,1085494518957400233),(1156,15436562479),(1157,4243215057748501389391),(1158,1523822),(1159,819754099772031030),(1160,1121528814205984976),(1161,15435948096),(1163,9187564045422854332589),(1164,127558852821192),(1165,15772401851),(1166,15369453691),(1167,4612122917624860639257),(1168,5608386712492160188448),(1169,15503999145),(1170,136904701657257),(1171,9224430507024572604585),(1172,72846451641951824968581295),(1173,127008761110697),(1174,614091710400100373837368385704),(1175,75567051298966948011393192),(1176,15704383574),(1177,1121530463808970968),(1178,107204598554649),(1179,1085496716571312273),(1180,9224435015573478654090),(1181,9187573055923462799541),(1182,15704383552),(1183,7674696810111240904840),(1184,6494019569317285453839),(1185,73752592536779443454320793),(1186,131953610055734),(1187,8855495625552797491370),(1188,75566756115029123348930740),(1189,1013431976244936864),(1191,1121528812863561843),(1192,12482887707),(1193,72542411870119762564743199),(1195,824256600088977543),(1196,55009482491743093269979165),(1197,1126033512673747122),(1198,73450914551757487067209866),(1199,1121528813870399688),(1200,66497229585940075653529739),(1201,614091407615175588478832771220),(1202,1085496718383251629),(1203,9187573055923462799573),(1204,14832722058),(1205,8892344075504718160017),(1206,71032878224385271357874344),(1207,133606769811486),(1208,72846488431799445993537568),(1209,4929204959447922871195322062397505),(1210,581901339926824181354634535080),(1211,9187564044875917402320),(1212,102264984453263),(1213,3210012722241076453390),(1214,619026542606899267359222423584),(1215,9187573055923462873301),(1216,4612203982418153299997),(1217,1022384193407967314),(1218,517963990832963606),(1219,596756016009297063614862270609),(1220,6863008534123407589407),(1221,69520429339965118017568847),(1222,596758131740044746872449204366),(1223,576523981604741182),(1224,806211411294183506),(1225,1058442131310518411),(1226,1126033512673779925),(1227,544983389170819097),(1228,75566792796825545340256426),(1229,4868342873544509910743296294191120),(1230,4612231017210325770269),(1231,8228090130622240235674),(1232,8966198612941531087050),(1233,102264245583904),(1234,63),(1235,6510321742),(1236,65288746488181016082055303),(1237,7158129430352400441490),(1238,4501528034770401583191),(1239,127001244287006),(1240,62870636662092568835793031),(1241,137997300121662),(1242,8188182590),(1243,131951059927073),(1244,70376462598203),(1245,3210012709046534217745),(1246,16107036719),(1247,1085492319867273425),(1248,136354877866095),(1249,15704383578),(1250,614091710584585833374241325254),(1251,128655075172406),(1252,131956831281216),(1253,131956831387759),(1254,563003285641371677),(1255,1126029664987136209),(1256,1094503917571096746),(1257,1035927976699158551),(1258,433321935339138666484707188768),(1259,128651451285566),(1260,6862891427334929760288),(1261,1126002723327918234),(1262,702593979610554382),(1263,1085463729074946190),(1264,1040428282691068039),(1265,340320254482875536083523078346412607545485),(1266,75567051298966948346937524),(1267,1121529913046163637),(1268,616566986015765833424005963970),(1269,1085463728604979342),(1270,1044962122311000233),(1271,1040428282691272873),(1272,837699769408413722),(1273,544755278406032920444406988938),(1274,1121528812326477993),(1275,3357586662186302021646),(1276,8855473044873370271758),(1277,8855274904083629727775),(1278,8670811983992618975386),(1279,100065222246433),(1280,873796744135131270),(1281,75566829861463123251609746),(1282,837768498281513018),(1283,1053968765232824382),(1284,8523413684433464967302),(1285,1116954837042126938),(1286,133606770761839),(1287,127008760782983),(1288,1121528813870399654),(1289,15436046438),(1290,69823804929912089393676462),(1291,9664061455),(1292,9224489063168194543794),(1293,977328953398583327),(1294,8590835790),(1295,102265051004955),(1296,9224457533572756381866),(1297,1053912689736663070),(1298,79170877267999),(1300,98967590600734),(1301,8929061901823173116039),(1302,98967590600794),(1303,5755947167478972940348),(1304,8412526042313250930856),(1305,4722884455656772460606),(1306,596757829619333361351267836049),(1307,15704473630),(1308,75565021909394468820607149),(1309,1004401684494221423),(1310,309521584070639497802768932919),(1311,596756016009297063614862295073),(1312,15704375326),(1313,1126036262593773746),(1314,9224394456786271568042),(1315,127008760971398),(1316,1094503917571063974),(1317,55011880532435083406344223),(1318,1094503917638443174),(1319,137451504312490),(1320,11745444009),(1321,1080949679992610849),(1322,1053912689736679486),(1323,6862977020473640075402),(1324,9224214306203972616334),(1325,136355683147854),(1326,70376932360251),(1327,72539681526791032585502737),(1328,72846340947976033335263408),(1329,1058470169796796554),(1330,15435948122),(1331,1089950282781990928),(1332,129205167055017),(1333,8892389116445841547433),(1334,1884224),(1335,15705358400),(1336,601709890642776143012215996550),(1337,136904432869548),(1338,1080992561818869790),(1339,72846340763301508094984358),(1340,1040455770549117063),(1341,96218610016391),(1342,15436038208),(1343,72846082666500015677251615),(1344,37783433413509929845137437),(1345,8412728724089973784721),(1346,96768768532615),(1347,1085466478122491934),(1348,4243165518152532975647),(1349,123159866613912),(1350,9224457533572756398253),(1351,73450914551760238665105602),(1352,123159598211216),(1353,1058442131310518414),(1354,1007646),(1355,4501415426636164587551),(1356,128655344132265),(1357,1085466478122246174),(1358,53332555817024),(1359,1085496168560730313),(1360,1121528814205984944),(1361,9664413729),(1362,8597025012095827361942),(1363,596756016009306079611686912194),(1365,8892357580805304238225),(1366,4612235521359776063548),(1367,1121523315976298665),(1368,74961997841119104256376982),(1369,1007694),(1370,116562394153159),(1371,544971292731113504),(1372,112163810771143),(1373,1053941280395296874),(1374,16108044399),(1375,1116976278525190177),(1376,601694174053664785228046057536),(1377,14027415690),(1378,72543814155945083973001248),(1379,16779141349),(1380,16175112368),(1381,126452159406151),(1382,1008906376451637281),(1383,6862873410738873417760),(1384,71335294344913888814252206),(1385,14899699835),(1386,1103480874954039442),(1387,4501523517975896342554),(1388,15369429115),(1389,1080993118353318063),(1390,1116991675178483832),(1391,10201554968),(1392,15705358458),(1393,75564763632452841478873227),(1394,36876296268389995665547306),(1395,8892172917275381571719),(1396,1058442681200779430),(1397,8670996634326321684648),(1398,8187928623),(1399,1094478076094898346),(1400,1117026313418793143),(1401,702630267453825052),(1402,10470252679),(1403,124806650757288),(1404,74962256293718160435437736),(1405,8412557571359201657000),(1406,1026919682631073959),(1407,1090003059340124272),(1409,1117024664487215270),(1410,5755960680476542746652),(1411,8670843516337842946223),(1412,4722929489454022910014),(1413,8929061901823173140615),(1414,619038935314314707081465405594),(1415,1026919682631098536),(1417,75264524642111064458494120),(1418,68915745411550324989280394),(1419,74962366960670154341843112),(1420,98967590600782),(1421,43525904708527931017920543),(1422,72846082666528056580374688),(1423,70377133686843),(1424,9150679551831715569847),(1425,75264524642109965081100456),(1426,1917051),(1427,4243188036150669795353),(1428,136904768684213),(1429,102264782405655),(1430,72846414752939236207714471),(1431,3357663241523788242961),(1432,1035926881885814886),(1433,4464630029828476887065),(1434,8966176069101918019757),(1435,8892389092256384262289),(1436,1058448728514551943),(1437,292759816382890001),(1438,6899856950537270583319),(1439,1058468520529404079),(1440,16711983320),(1441,131953275027628),(1442,73148682903179255057121450),(1446,1099011913835569335),(1447,1058458625931436205),(1448,4685689757393031021134186086137887),(1449,1035898291227377726),(1456,1058442681200550027),(1457,127008760971407),(1458,70126220951324129169359015),(1459,1094503917570801798),(1460,9187573052624927580329),(1461,576496490458341408),(1462,68723839295520),(1463,596758131924678838390158278832),(1467,9664315425),(1468,576523981403177007),(1469,68726859243579),(1470,3578961118364319481888),(1472,564568668182813981154997411985),(1473,68917073752772812697968785),(1478,564568668109027014758045581457),(1479,616566985757479887895810031776),(1480,68917073752787108832157841),(1483,9187564032778806075537),(1484,33248374904214966652682271),(1486,1085494517279613073),(1492,563016478237351968),(1493,1982587),(1494,3357663238224448061471),(1498,6973711533059362496566),(1499,5050916747325275241643025536123037),(1502,8228090128972771459226),(1505,1040455771018879110),(1506,548886),(1510,16308363294),(1511,6715317472547706241055),(1512,3210089283435748392991),(1514,4243192539750297198647),(1515,1007680),(1516,123152752181295),(1517,131948845293658),(1519,8966176093294126833865),(1520,15435948079),(1521,1121523314097250473),(1524,131948845154351),(1527,100617059377294),(1528,16242262139),(1529,522480784801194034),(1531,8412557571358731739286),(1532,137454323122290),(1536,1080949679992610877),(1537,1080949679992332315),(1540,1121528814003601498),(1541,6862625694617493258272),(1543,100061598179351),(1545,9664684048),(1546,1080963974448930848),(1547,8412557571358731739159),(1548,1121521113329107097),(1549,15571148995),(1550,16644006008),(1551,614065412020142039976609316895),(1552,1004405532851937419),(1555,67404514305009850864844948),(1556,1103507265045233832),(1557,12483518599),(1558,6715006698880959242266),(1561,66498779112442267255906444),(1563,66528238903384),(1565,8412557571358731739283),(1566,824242854582894622),(1567,8634098644228005576842),(1568,16107135088),(1569,851283145185796126),(1572,6973711527561803710492),(1574,1080962878159519856),(1575,4501523521824455581746),(1576,4612235521361185693788),(1577,73753441132048326315131060),(1582,614091710584585833374241366214),(1585,1085496168560328873),(1586,85768417288256),(1587,102262836715584),(1589,1026919682966642856),(1594,136355146326136),(1595,9224466536920633409704),(1597,16241868923),(1599,5071209064983266479514344653930650),(1600,837749804301860987),(1601,569507427959613058514789064733),(1604,83571206004825),(1605,3357699267020460384281),(1609,102262903136283),(1610,123157785034785),(1611,8855274886486074581006),(1614,1022419930287661190),(1615,74962366969658112612950189),(1616,842259452384034894),(1619,837753100084912186),(1620,576514084792041504),(1621,68727597858920),(1622,137455330025667),(1623,68916999808162835058630795),(1624,837755300987248698),(1625,644050482989621270),(1629,8523422707025748263080),(1630,1040456870329155752),(1631,1053925883809448025),(1633,7158178974346951868550),(1634,16108011631),(1637,128658296504431),(1638,15436054639),(1641,123153624801369),(1642,1053968769125048378),(1643,8929264559408224190609),(1645,9150233644879191466009),(1646,1035896640617848925),(1647,128653062004760),(1650,12483256384),(1655,72846082666532452075839521),(1656,136355146301551),(1657,126450683093025),(1658,102262836568097),(1660,15704490095),(1668,1121528813870252205),(1669,9187564045425672847533),(1670,576527827814826031),(1671,576527830096527407),(1672,3357586677029708939278),(1676,576527830096666686),(1677,133049497796670),(1682,564568668108990981562980106393),(1683,564568668108990981562980049041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576435 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c0c2188c4f0d95 0x1b3c1208595050e 0x79c30c8239033a 0x90633582e90a86) (w 0x1864120827f04ad 0xba422885e30d92 0xa0c57542418cd6 0x178c120820f04b2)) (q (w 0x18640ce86cf08a2 0x6fc56042418cd6 0x95e0ce820f14f2 0x31ac23581f30fdd) (w 0x10dc12182570376 0x18640ce86cf149a 0x2952120c66b0482 0x2fc412bc0b303f2))) (q (q (w 0x35c44642e98482 0x291a228c1e102ee 0x275a1e4c43d0792 0x2cc0fc8241127a) (w 0x150e28182c88167 0x134426180b31391 0x3e61f680f88c33 0x13ea28bc51703cd)) (q (w 0x8ec340884107aa 0x79a1eac53d0a22 0x5542f644fb9492 0x25604a85ee82ab) (w 0x19ae2dc80690d21 0x19de17d82f70f71 0xb7e31882df0b8d 0x1ae2e8806b13f1)))) (q (q (q (w 0x79a35ec54d03cd 0x2c9c39d46d791b2 0x1c4e2258c288df7 0x1bc2286c50d03cd) (w 0x10dc42747279836 0x120621b84808e6f 0x26ca3a2c9a50351 0x3543944751934a)) (q (w 0x1d460fc87508ebb 0x175436c85850ed9 0x85410780750b2a 0x18fc15782b30562) (w 0x16163a9854d13b6 0x1c540a0875d11dd 0x175435184890c7e 0xc0d381af104a))) (q (q (w 0x161636c8585114a 0x83c010886718e9 0x122415989b510b2 0x22942a682af0d46) (w 0x64456e475383f2 0xd3c0a082c70baa 0xabc4ed86d90ea6 0x16143d4863f0a9a)) (q (w 0x270437f854d0562 0x27044d28d1a8323 0xfea0c8c1f90322 0x269447c454d964a) (w 0x1d4e0fc87390b0b 0x13c561845909e5 0x33c43b6883509b6 0x7dc10787530982))))) (q (q (q (q (w 0x7de38a82af03de 0x1c542608c1d10a9 0x195a157c1f9134a 0xd3c157876d0352) (w 0x3cc31f81d5134a 0xabe68c876c8353 0x64456e81f70ee9 0x29442a781d513b6)) (q (w 0x504095419183aa 0x3cc031863f0db2 0x6a20fbc5d50322 0x7dc03b85ad01fe) (w 0x6a64d281910086 0x6a463a8cf107f5 0x2bc1d341f783f2 0x2ee05d89db11aa))) (q (q (w 0x136e0fc8b1f0db5 0x24dc16a88b1130d 0x2e74116891909de 0x244c409854b086e) (w 0x1f6436a8381127a 0x52409a861109b6 0x1b6216ac6c5029e 0x204c11688c9057a)) (q (w 0x136e1c086db1226 0x136c279c1f91109 0x4d436d89a50d96 0x215226dc603029e) (w 0x79c26d86d50fb2 0x7e436d853d134a 0x24ec58942d585aa 0x23e412844db9a12)))) (q (q (q (w 0x1b543ec853d8eee 0x23e22d6c1f9134a 0x14f232bc1f90982 0x4dc52986090982) (w 0x2a5442a453d8b5a 0x117e22f86c68b5b 0x7e44d2896f0b59 0x14f60fc89a50a7a)) (q (w 0x18ac310805f1721 0x269454a858a8c43 0x18742c282508b17 0x1d4e0fc858b026e) (w 0x25222c2c1f90b09 0x15c421b867d04ca 0x22c4188475d8616 0x2e7421b875d130e))) (q (q (w 0x132c08b86150c26 0x117c3a984cf098e 0x181c09b89a50ae2 0x5240a7853d0b16) (w 0x45a3a9c611026a 0xd34277822d15e6 0x1d4c5c88cef119a 0x181c09b861d04a2)) (q (w 0x52430889a50b16 0x4d40a7853d0702 0x8b440985848ea7 0x10b4466834d09de) (w 0x4c412883811722 0x184436287770a7a 0x189c0a78149026a 0x2004409434d8ea6)))))) (q (q (q (q (q (w 0x2154216c93d1226 0x1ddc128853b069a 0x1d4c31382d50d4e 0xb560fc89a50c22) (w 0x13b21a6c1f911f1 0x244c267842d0482 0x1b1c36486cf069a 0xfb420286db0d96)) (q (w 0x1b1c36586db01ee 0xb543018627134a 0x13b60ea89da880b 0x173a29ec1f90a99) (w 0x2314031819d13d6 0x185407b89f712e6 0x7e420a4611898e 0x182438783ed01ee))) (q (q (w 0x45c49886110bb2 0x21e467c8abd1386 0xb544d2853d07d2 0x31aa20acb25080a) (w 0x67440182130502 0x18c0398117050a 0x10545e688548c23 0x10560fc89a5164a)) (q (w 0x2cf44ea82990d59 0x4a41f0806306b2 0x2f8408b858313ee 0x14ec161834d198a) (w 0xa660fc83ed01ee 0x7e414c881f11f1 0x26942ae88548533 0x15760fc87070996)))) (q (q (q (w 0x15c4126884d1779 0x15762ae87308d9f 0xb544d282c30532 0xa662c58415080a) (w 0x18243068b090c25 0x7e44d282990ea7 0x1d4e0fc87528533 0x209c12182850019)) (q (w 0x2f8408b83df0ae2 0x15c41f6834d198a 0xb0c2ae81f90586 0x105420289a50ea6) (w 0x5bc08b42998532 0xb544d2883c8587 0x7e44d28b05080a 0x184c641873087bf))) (q (q (w 0x162c16a83df0996 0x162c16a8bcf00de 0x256430443df80de 0xb5403783df0e0e) (w 0x3dc14c43df8b16 0x162c38b87070c12 0x1b3c3fb455d87be 0x1d4e1ef858b01e6)) (q (w 0xacc43880630e35 0x26940ea8aef148a 0x22e43a9841505aa 0x1c6a3aec57107be) (w 0x240c03984c50566 0x1b3c57a875d022e 0x15742c582d5134a 0x33340b183df0ea6))))) (q (q (q (q (w 0x1d4c1ef89a50532 0x7e4686416383f2 0x1c1c0ff86ac8533 0xf7e3e182990e2e) (w 0x1f1463b82431019 0x1edc26c8b6716c6 0x22e41ef8117033a 0x2b1c20282d5134a)) (q (w 0x58c21b858b0ae2 0x138c06e44c5882a 0x14041c781650616 0x67c47f8a03149a) (w 0x10dc2b8800514f2 0x374271821082cb 0xc2c0eb88650f1e 0x92433e8179060e))) (q (q (w 0x15c4563892d04be 0x2d9c22d8193086e 0x15760e5894682f3 0x5e43d7846f0e26) (w 0x1b3e5b38193086e 0x97c494871d128d 0xc1418380dd0cfa 0x10dc2b886cf11ce)) (q (w 0x12ea367cb670326 0x2b1c4738a61060a 0x12ea3a9c4370ae2 0x10dc2b88ac718ba) (w 0x1d742128b6e8ebb 0x81c42e875308b6 0x23fc005816712ba 0x2d9c0c986cf12b6)))) (q (q (q (w 0x120c1ef811702ca 0x59621b8571158e 0x15c433d847318ed 0x49a0b3c43701ce) (w 0x2b1c40081171496 0x6bc2c7445b8ae2 0x59c63b8a4d102a 0x594073845b0cf6)) (q (w 0x131421b8571158e 0x269420a858b02c6 0x45a0b1c40505aa 0x5542f1416593ea) (w 0x24bc0bd860a880b 0x225c2898a8305f6 0xe045a0857113ca 0x12c619445b86fa))) (q (q (w 0xbdc19c80411506 0x2af429e44c586ee 0x314c21c85790b17 0x22d463b84151842) (w 0x15c42898289050e 0x89440d467b883e 0xa1c07046cf8452 0xcec01b80f1003e)) (q (w 0x10f44af8a06806f 0x2c9418b8307134a 0x25fc50340e183f2 0x269459280e10ea7) (w 0x1b1a070c1f9062e 0x7e45bb85c30efe 0x1dae2048a128ecb 0x1dce2e681410da1))))))) (q (q (q (q (q (q (w 0x1bc3b2876b10a9 0x2a8450b8be1050e 0x3441384b1022e 0xd9c4d2857101c2) (w 0x7e418b828b0512 0x10ec4e78ae081c3 0x68a3b5cbab0ae2 0xce400181a38632)) (q (w 0x1dac4af843d0b0e 0x139c27285710466 0x1e3c4ef881a8f1f 0x14cc28983a5006e) (w 0x3842738c6b050e 0xc2c14483170516 0x107c5a08423060e 0x1c9c32f85b4806f))) (q (q (w 0x1b8c36f86e7139e 0x1394004800f0026 0x15c444e89bf09ce 0x38620f8b4106ce) (w 0x4842c588e10b0d 0xa2c63b81f103de 0x15c444f828902c6 0x107c5a08423083a)) (q (w 0x162a32fc03701c2 0x15c41448c6b094a 0xd240dd841f1682 0x197c1928385067e) (w 0x1bd20ddc03701c2 0x1b7c373878d1316 0x15c444e846f09c2 0x138620f8b4106ce)))) (q (q (q (w 0x215232fc721022d 0x1e3e0fc87278ff6 0x29e40cf8ae90879 0x2d044d280070f1e) (w 0x2eac14582890376 0x107c44f84e1024e 0x1e3e01b828700de 0x15c40e483370add)) (q (w 0x7260fc8bab134a 0x1e410881cb0add 0x2eac4d28a310392 0xd243c7872703f2) (w 0x227c2708127070a 0x2d044d28bab0646 0x1bc0dd8037083e 0x7e41458289050e))) (q (q (w 0x19f421b858a8393 0xcde1c185710a5a 0x2af440a84370a79 0xe0c19b8815086e) (w 0x2d042b881c918ee 0xa2c1448037083e 0x7e4662854c8393 0x1ac1b8846c866f)) (q (w 0x45c50b834701de 0x2694093833712ea 0x504086406b80de 0x1b1424181a701aa) (w 0x18ac36f85c10d1e 0x15c4035889d0012 0x107c5a08367134a 0x1384220406b80de))))) (q (q (q (q (w 0x7240358323113e 0xa1c03782890516 0xde20f80370376 0x2eac01b83810399) (w 0x68a035c1f9134a 0xdf4044802d1526 0x4360fc8d1a81df 0x1b5434f8a5305b9)) (q (w 0x4343eb84c10fee 0x2804043811d0562 0x2a145b08a930fa2 0x1c8408b82250396) (w 0x2bdc07780f10192 0x15c42968815087a 0x49c211841d134a 0x1ac14580370702))) (q (q (w 0x3be1438289083e 0x15ba0d1c9a50cbd 0x3c404481a31526 0xe9c1c880ab0022) (w 0x10744d2830301de 0xdc1c08b410846 0xa2420f828b1756 0x157c2da401183f2)) (q (w 0x18ac3738703093e 0x24007801305ee 0x7e44d2857105f6 0x3be1c0858a8113) (w 0x7cc5b041a7806e 0x127c4e78ac3142a 0x341bb837d0ae2 0x116466b81a28377)))) (q (q (q (w 0x14cc0d3800d0376 0x2241888011074a 0xdf45a082870512 0xdc1c0812706ee) (w 0x4620f806b0516 0x266c37386570e05 0x20420e89a51506 0x1ae1c0812706ee)) (q (w 0xe34163867b0209 0x2fc1d3811d024a 0x16422d806b0a26 0xa2c63b8163098a) (w 0x38c01b80110512 0x2d04211841d0ae2 0x22d41468011883e 0x2af410f4037883e))) (q (q (w 0x17cc09e895280d7 0x206093806b0daa 0x190431d8a7510d1 0x1f2c08b80810c4e) (w 0xd9c4d281ef05fe 0x14cc2348abd0022 0x19d2040c1f9083e 0x18ec3b186bb0c22)) (q (w 0x208410b811700d6 0x25e40828c2b00a6 0x269404080a30242 0x2d04211841d06ce) (w 0xdf444b81270022 0x107c29984690702 0x492035c16300b2 0x1ac1638b4d0732)))))) (q (q (q (q (q (w 0x31dc01b816300b2 0x10742b88513116a 0xde20f8b410846 0x32b437a852d04e9) (w 0xdc54186e30dce 0x107c5a083670ae2 0xe201bc381024e 0x144c45a88970e6e)) (q (w 0x1041888003009a 0x116c17b8ac30aa6 0xe041be8377006e 0x107c5a084230ae2) (w 0x74408240378022 0xe605181fb0242 0xe40f580551271 0xa3448b8163166a))) (q (q (w 0x107418b84e70962 0x14cc01b80110846 0x2d042b888b518ee 0x22742404055883e) (w 0x22d419280550cfa 0x2d042b88cad0a66 0xe40b14055883e 0xd2c5a78587106a)) (q (w 0x10742b88349067e 0x1f0c1fd40398846 0x2b0c025812080d7 0x10742b8858703e2) (w 0x3314486404b8846 0x69e16381628103 0x73c0d38b3504a9 0x3844b241bb8ae2)))) (q (q (q (w 0xe145ef808081c3 0x144c01c81bb01c2 0x18400580c48073 0x38643e834b007a) (w 0x45c50b84090f11 0xcec5308793024e 0x6dc1b389a50026 0x72603781b1149a)) (q (w 0x23fc25289bf106d 0x2b0c4f9829d053e 0x736211841d0ae2 0x7640808a6118fd) (w 0x7320e8c571001e 0xacc14281c9018a 0x4407082c903a2 0x6dc2118163083a))) (q (q (w 0xdc01c857118ee 0x2d0402a85130a5a 0x80408b40c5883e 0xd2425287ed0386) (w 0x74456180c506ea 0x6dc0b180e10592 0x144c296803918ee 0x10744d2857100aa)) (q (w 0x4420f8b410846 0x23c42a4039806e 0x2d044d2857118ee 0x7e401c8b25083e) (w 0x15e418b887c80ab 0xa3445c81f50872 0x108c20e857102c6 0x5ec01c80370022))))) (q (q (q (q (w 0xc5a02ac055034e 0x2c9401b89a50ea6 0x1b7a01bc1f90072 0xd9c44e84e104ee) (w 0x217a062c41f1682 0x173c36980e1819a 0x15da0e4c6390be2 0x2c944d28037018a)) (q (w 0xde02a83dd0072 0x26942b889cf0add 0x72c0d1403983f2 0x32f401c843d0966) (w 0x225c1c28349067e 0x227c28e81bf09c2 0x2eac20f8b410ae2 0xe601b83dd0646))) (q (q (w 0x22cc27388730185 0x107c4d285331266 0x7e401c8317006e 0x7e44d280c280ab) (w 0x30c25889ce8187 0x31601b85710876 0x18b42e18a1f00cd 0x12c0a3810d099e)) (q (w 0x209c258811709d6 0x31440a8543087a 0x26942b880550a5a 0xe418b80370022) (w 0x156465828c8097 0x29b2033c8df022d 0x3160fc89a513b2 0x133c31689890e2d)))) (q (q (q (w 0x3141bf8117021a 0x22ac1d2803d028e 0x1540db88b5050a 0xc2c18b804b0592) (w 0x108c20e89a50072 0xdc008841f1682 0x18b459d85c28073 0x2154025c813099e)) (q (w 0xfd418b8a77022e 0x6c40db8285113e 0x107c4d2817b037e 0xe401b8bab0022) (w 0x2eac18640c583f2 0x83c5718078821b 0x15c4573822713be 0x6741e44079838e))) (q (q (w 0xe14220833f169e 0x107c0e38079062e 0x1de431640798646 0x43426780830096) (w 0xa3402a8079022e 0x2d044d28039018a 0xe601b8011083e 0x28b4514855f1575)) (q (w 0x7e44d2800d0cca 0x2b0c2a980528097 0x1e6077803880a7 0xe044d282250cbd) (w 0x45c2678794818b 0xdc1c08127134a 0x127c21d808b0072 0xa3403c80c500a6)))))))) (q (q (q (q (q (q (q (w 0x44211857102f6 0x11ea029c039006e 0x10ec232831913c2 0x1e60fc8bab134a) (w 0x6dc03c84bb0add 0x14c02a81bf0362 0xe41c08377024e 0x15c401b8bab0646)) (q (w 0x4420f8b41134a 0x157c39a403783f2 0x269431d87630ede 0xac0b8403983f2) (w 0x144043808d015e 0x49408f845908ae 0x15c40b185070a12 0x137a015c423083a))) (q (q (w 0x185a029c1f90982 0x17cc39a869f115a 0x2bc08f8d190c76 0x1e3454183a70722) (w 0x225c0158bab0b16 0x15c41c08127106e 0x2d04211841d134a 0x98413182590302)) (q (w 0xc94008828100fa 0x107c01b82650a66 0x4b4111402b83f2 0x325c31d405380a6) (w 0x754109806300a6 0x182c33c811708b2 0x51c0b1858b0e42 0xe1444b834b024a)))) (q (q (q (w 0x26942b881271106 0x604211841d06ce 0xa041fa826104c6 0x14cc19284690022) (w 0xac20f803704ca 0xf40b1876a8023 0x441ba89331166 0x99413182610056)) (q (w 0x107c20e80370302 0x1641c240118846 0x27ec31d402b80ba 0x14e260806a806f) (w 0xf202ac9a51a31 0x98c13081250696 0x16cc09e85ae80bb 0x5440a085da80d7))) (q (q (w 0x7e4029406b80d6 0x227201bc127006e 0x1b12029c62b0c6a 0x1b9c2e086ab165e) (w 0x12c38540798dbe 0x1f60c2817f0306 0xdc0298079113a 0x28a402e85fa806f)) (q (w 0x45c1bf8827057a 0x133c402880703ce 0x18c4312890d179a 0x15c431f86410c5a) (w 0x44211841d134a 0x1602029c037062e 0x9a41d38391015e 0xc2c0c080c1007a))))) (q (q (q (q (w 0x21e15d884080f3 0x274c4e087df0bdd 0x6f454c8a6b119e 0x146c4228a3b0456) (w 0x108c20f841d00f2 0x132c01b83170022 0x79c4d284cf022e 0xaf430a408b87ba)) (q (w 0x35445440af99e2 0xaf42ff85b1018b 0x3d430d40ef81fa 0x79c04580ef0d46) (w 0x14c1ee8011134a 0x24f459785ce8117 0x131c2b8882701df 0x3d64d284cf022e))) (q (q (w 0x2694047805d162d 0xc3c0088423083a 0x2cbc489410d806e 0xcec129895a828f) (w 0x29442758213092e 0x2c5c11581bf0362 0x108c20e857100ba 0xdc18b830f0022)) (q (w 0x10dc21288e682a3 0x3d40a8810c8347 0x133c08b808b02c6 0x14c01b8317134a) (w 0x3545bb81288117 0x3f404583dd0d22 0x1832045c9a500a6 0x79c03c823b052e)))) (q (q (q (w 0x209c1bf81a3145a 0x133c26581170e62 0x22c38386951386 0x107c20e89a50ae2) (w 0xdc18b83070846 0x324c062408b80a6 0x22c35287170bae 0x22e02983dd134a)) (q (w 0x1e43fb8cb11061 0x209c1bf81a3140a 0x133c26381170d72 0x1b0435686b10d6e) (w 0x107c20e89a50ae2 0xc1c3e183dd0846 0x3160298037062e 0x28ec03c8a3f16d5))) (q (q (w 0x1074059837f0576 0xc0c1878423083e 0x209c062808b0616 0x45c2b88037062e) (w 0x3d60fc89a5099e 0x3d4086c1470b99 0x3d626580c500a6 0x2bc26c80791475)) (q (w 0x3d41f4808f087a 0x108c20f841d03ce 0x22c01b830f0022 0x133c08b84c7018a) (w 0x131c07740af934a 0x3bc0d1810c81df 0xc5c1838571015e 0x132c0628053006e)))))) (q (q (q (q (q (w 0x28b403c89dc815f 0x1a4413837f0346 0x171c4e18a250e62 0x133c2658117015e) (w 0x107c20e89a50ae2 0xdc18b83070846 0x1b1a057c0c500a6 0x3140578b7716da)) (q (w 0x265c13f85f8815f 0xdfc413838b0096 0x133c0d1811703ce 0x1dd438b8cf90e76) (w 0x31404580af199a 0xf7400889a50ae2 0x14c01b8317060e 0x3c400e827c806f))) (q (q (w 0xdc42a401d8506 0xde0fc89a50f86 0x14e0fc8c1307f5 0xe2c03c87ab0b61) (w 0xdfc41381e7002a 0x173c1bd889d0346 0x131c2e881170b9a 0x14c26084cf0996)) (q (w 0x175c2e385b30b82 0x26942b885c30b96 0x1bc211841f083a 0x139447087ec802b) (w 0x15c405d89db1356 0x75433b841f083a 0x14c5288a3a80a7 0x1bb42b8889d104e)))) (q (q (q (w 0x13da045c1d50cee 0x200421881e715fe 0xdc045875b15b6 0x19a2057c6ed0ac6) (w 0x2ee34e86d30282 0x54034806f015e 0x45c26384cb0982 0x1ba057c9a5099e)) (q (w 0x22c66240bb8176 0xe2c0f380bb1002 0x1a40378037015e 0x45c26386ed002a) (w 0x206a057c9a5099e 0xdfc44e882700a6 0x1bfc3b681f70ece 0x131c08b80af0ebe))) (q (q (w 0x1bb426084cf0996 0xdc00889a50ae2 0x2eac0d18a12815f 0x2bc204885506f6) (w 0xd9c037801500d2 0x2ee0fc8571134a 0x2eac50983c10eb9 0x2ec204832f10aa)) (q (w 0x1a405783630626 0x26941b38011002a 0x2bc1b081f900de 0x275c1b3801500d2) (w 0x2be0fc89a5015e 0x24e4d28a250125 0x209c1bf80531459 0x1cd408b8731113a))))) (q (q (q (q (w 0x15c426084cf0996 0x14e373872f134a 0x1a40578c0f0125 0x22c08b4093802a) (w 0x2be3eb84cf0117 0x2ee54a89a5136a 0xda057c9a5015d 0x2a5451180930176)) (q (w 0x24e0fc89a50126 0x2c6205dc1f91439 0x86420a822700ba 0x2ec0478879022e) (w 0x108c20e89a50ae2 0x10f438586df024e 0x2c3a05dc0370126 0x83c20a81c700ba))) (q (q (w 0x1c2c01b8423083a 0x1743b2811680bb 0x2ec23984e708b2 0x24c09389a5087a) (w 0x1b1c59d811680bb 0x39c58c81a71472 0x35436f89a50ae2 0x2ee316806f0d22)) (q (w 0x3160fc85250e29 0x11cc27380bb14b6 0xdc02e881508d2 0x24c0088127002a) (w 0x1c5c29d89a5140e 0x560fc80930e0e 0x7545bb87590d8d 0x1b7c01b89a50ae2)))) (q (q (q (w 0x560fc80150126 0x18b4037897b0d21 0x269400a81170f62 0x24c5bb8093024e) (w 0xf41418c48802b 0xdc211841d017e 0x49c44e8375002a 0xf6083870b0dbe)) (q (w 0x79c4cb8333107d 0x1760fc80cd0fbe 0x58c304898103cd 0x1c1438387170c5a) (w 0x7d41c889628127 0xb1c08f812501fe 0x24c01e80bf0302 0x1c5444e805d0bce))) (q (q (w 0x18b438381270e0a 0x107c20e86df0e16 0x5401b80110846 0x5dc19389a8807b) (w 0x47c09280ff0056 0x255c23d402b858e 0x2d40bb899103f2 0x107c20e89a50056)) (q (w 0x308401e80150846 0x16a408f402b806e 0xaba049c0bf1286 0x24c44e802b0a22) (w 0x107c20e89a5058e 0x79c01e80370846 0x440c0851b1756 0x1fac30b402b83f2))))))) (q (q (q (q (q (q (w 0x209c23d40938f56 0x26942b887ab0c2a 0x224015809303f2 0x1f45d5818102f6) (w 0x26940f3855f0716 0x2312015c1f9007a 0x11ea044c03d134a 0x185404480f313fa)) (q (w 0xdc09a87ab0b62 0x79c2af838b1756 0x24e0fc803d134a 0x107403c82830095) (w 0xf400a8423083e 0x298c60d806680f3 0x26fc00786f5084a 0x15c40498079113a))) (q (q (w 0x157c03e8bab006e 0x7e4015803d134a 0x24e24a86f480cf 0x1a40a08c170259) (w 0x5401b89a50b9e 0x9ec46040bb807a 0x19e41c2864d0562 0x2fdc06c817103b2)) (q (w 0x2ec305843b1876 0x157c0158067106e 0x5401b89a50ae2 0xae0fc807d007a) (w 0x1e202ac1f900a9 0x3dc30e80bf184e 0x1dbc44e808901e6 0x1c0c2eb814100aa)))) (q (q (q (w 0x108c5d5807d0056 0x2292015c03d006e 0x35c0b88c9d12c2 0x227405f801d01b2) (w 0x108c20f841d06f6 0x9340b1801111ca 0x15c401b88b9088a 0xe3c5a6401d802a)) (q (w 0x1a4c42980d70b6e 0x3fc1c78b2080cf 0x58c00e831700ce 0x7600a80370022) (w 0xac4da80531385 0x2eac01e8037134a 0x22c392402b803a 0xdc4d284c1099e))) (q (q (w 0x28cc391898f007a 0xf44d2802b0e32 0xae0fc801d03ce 0x7e436589a5131d) (w 0x133c059891280a7 0x740f3802b00a6 0x2ca00ec03d002a 0xefc066881d081a)) (q (w 0x16f436c85e30276 0x117421e402b8d92 0x228455887b708ca 0x540ce80370022) (w 0x1ac4d2832900a7 0x7400880150056 0x17ba033c03d00d2 0x215426589c100ba))))) (q (q (q (q (w 0x5401b89a500ce 0x7e401e801d0022 0x1e60fc8b5280cf 0x19c03c882300a5) (w 0x1ac4d28299022e 0x4400a803d0056 0x1742d74053803a 0xd8a033c5c50baa)) (q (w 0x22e439584371596 0x158c5d58b250a76 0x15c4033806900a6 0x4400a803d006e) (w 0x1ac205801d06ce 0x444d2801d0056 0x201a00ec03d002a 0xdc01e801d015e))) (q (q (w 0x7e44d285ac8057 0x7600e802b006f 0x58c3c88c210f85 0x273c30581ed091a) (w 0x275c00e83810ae2 0x1ba015c1f9134a 0x182a01ec3dd1172 0x133c55e81170aba)) (q (w 0x741c08127134a 0x26940158d1a80a7 0x1c62015c1f900a6 0x2b2c2cf4053914e) (w 0x14c29d872b0eea 0x10dc029ca130ac6 0x10c45d58b251882 0x49c015885500cf)))) (q (q (q (w 0x2694008801d0702 0xb1457b407983f2 0x79c57f89ac80fb 0x283439287350eda) (w 0x10c403380790982 0x741c081270056 0x89c57440118022 0xae0fc89b8803b)) (q (w 0x19e2a584370a29 0x1e631580730dbd 0x79a044c24303cd 0x9240f3408b848e) (w 0x2ee28281e6815f 0x79a077c50903cd 0x152c0f340f58a16 0x43621b81e6820f))) (q (q (w 0xb8208fc4f50879 0x7e420b414783f2 0x5de0fc852682a3 0x14920d1c1f90a51) (w 0x7e42aa41a783f2 0x7360fc855a8397 0x15420e8c1f91951 0x9340f341d989ea)) (q (w 0x7ee28981e683eb 0xb8a100c24f03cd 0x13d421d421983f2 0x88e27a889e843f) (w 0x79a121c8a103cd 0x259c0f342478712 0x9364bf81e68493 0x15a2127c78103cd)))))) (q (q (q (q (q (w 0x7e447d425583f2 0x9d60fc883e84d3 0x79a13bc1f914b9 0x256c0f3427b9162) (w 0xa660fc898e852f 0xc8a14ec4f507a1 0x19f40f3429f89ea 0xb764e281e6855f)) (q (w 0x79a170c99503cd 0x13d444c42e391da 0xc0e3d781e685ff 0x79a186c9a103cd) (w 0x13d43da430f93ce 0xc8e27a83a0862f 0x79a18fc31f03cd 0x13d453343259486))) (q (q (w 0xcbe57881e6864f 0x79a199ca1903cd 0x13d457f433791ce 0xcd619a81e6868f) (w 0x79a1a5caef03cd 0x2d340f3436191ca 0xdc647a81e686c7 0x79a1bbca0303cd)) (q (w 0x23fc0f3437b966a 0xe160fc878686fb 0x79a1c4c9d103cd 0x7e45bc438d96d2) (w 0xe665e681e68723 0x1dfa1d0c96f03cd 0x1df40f343a783f2 0x4fe0fc813e8793)))) (q (q (q (w 0x31ea1e0c3c103cd 0x327c0f343d189ea 0xb5e16b81e687f7 0x79a204c57f03cd) (w 0x1f8c0f3440b8f3e 0x10763f381e6882f 0x79a20fc48303cd 0x13d452d44238a02)) (q (w 0x10de45281e6884b 0x266221dcc7703cd 0x32b40f3443d89ea 0x115e27a8cd68883) (w 0x79a073c0e703cd 0x29340f3445b9002 0x3460fc80d088bb 0x79a236c1f90abd))) (q (q (w 0x214c0f3437386e6 0x96e12d81e688f7 0x24821b6c1f906d9 0x15c0f3448183f2) (w 0x120e27a8baa80af 0x79a1c1c38303cd 0x1a4c0f342f985f2 0x129627a8642892b)) (q (w 0x79a259c5fd03cd 0x25740f344bb8fca 0x7e427a8d1a898b 0x137e49781e689b3) (w 0x79a23ec4f508f9 0x2a3c0f344e191ae 0x14060fc878a89cb 0x2d12282c1f91a1d))))) (q (q (q (q (w 0x13d43b8450789ea 0x142e27a8a2a8a13 0x79a289c4f51615 0x22e40f3451594e2) (w 0x127627a849c8a37 0x231a174c4f505d1 0x79a0fcc4f503f2 0x10b40f344db89b6)) (q (w 0xb5616a81e6885b 0x79a20ac41503cd 0x1d740f3417982f2 0x59e0b381e689eb) (w 0x79a0b1c16303cd 0xf40f341bb8376 0x19e03381e6807b 0x562148015085d))) (q (q (w 0x26d20f3cac50d99 0x131c2464429998a 0x2af423783e88a3b 0x149e32c85f88a4b) (w 0x14a635684c70d71 0x127201fc049007d 0x12645704049833a 0x47c523449d8a6a)) (q (w 0x6245cc86388a97 0x74c08b88790a96 0x70c00181d9134a 0x152e24c870f093a) (w 0x32aa05cc0b90245 0x11a43b3854d8a22 0x12dc08f84611422 0x126424e81ed0ed2)))) (q (q (q (w 0x2e413c81ca8aa3 0x1a0c38e87670a22 0x81c0c9819f02d6 0x12dc3b483510aa2) (w 0xa9c15084b91096 0x1ccc2a581e103be 0x12740f684a90a6a 0x1a0a05cc4990dea)) (q (w 0x11820b5ca11040e 0x12640ec454b965a 0x306060812283b3 0x45a2a8c5351369) (w 0x1d44264c56b0992 0x2e605c81d903a6 0x154467c854d19e1 0x77c2a5846902d6))) (q (q (w 0x2e425b849d023e 0x2e64d281ed0932 0x1ae4356852915c9 0x1b1c2ab860282d7) (w 0x9a430441d98da6 0x20240e683ed04f2 0x98c01f816b03b2 0x2a6438e82610972)) (q (w 0x7b40f081dd134a 0x70c24c80b90d7a 0x123a01fc5350952 0x33e43b487170656) (w 0x70c2548535007e 0x270c3a8403f8932 0x1cca01fc499007e 0x41409040b997b6))))))))) (q (q (q (q (q (q (q (q (w 0x12f434f41058146 0xa6434a416b8d3a 0x1a920ecc79b067a 0xd3434a41dd869a) (w 0xcf40f0c6a50f36 0x349c0088b9084c7 0x51e10b814684f3 0x17fc34581370c45)) (q (w 0xd36566868a8657 0x1a22247c7e11199 0x2b4077449996f6 0x2fc08a8b8c815b) (w 0x12760db809a822b 0x1a64195868f1705 0x2fc0748b8c8973 0x349205fc0330436))) (q (q (w 0xcc10d805b011a 0x27fc25c834c811b 0x12e6018852281d3 0x46407889010931) (w 0x1fc26081150226 0x14434f88cd04f2 0x6dc04d837900b6 0xc435286910ae2)) (q (w 0x3a400884b90d16 0x1a3c098832b069a 0x45407841138d32 0x1274078c05b119a) (w 0xc425c8113003e 0xcac098868f0d32 0x27fc074834d0022 0x1a4426781e08063)))) (q (q (q (w 0x76412d41138cce 0x123c02d81250866 0x1a6420d88cd078e 0xd3407481310d1e) (w 0x45619580bd13fe 0x213452782090215 0x86c0198b7b0d12 0x1a7c2608115085e)) (q (w 0x44c112822d121e 0x4c434786990d16 0x1a442b8832b0d4a 0xc4074834d0022) (w 0x3444344410b93fe 0x26406489e300c6 0x86c01984dd0136 0x1a6405e8115085e))) (q (q (w 0xcac098879b0d1e 0x1a5431180110ae2 0x42c4ff80e9069a 0x191421980ac817b) (w 0x7641e383cf0b6e 0x47421781250086 0xcc01680bf0436 0x243c02c809b012e)) (q (w 0xc44ff810b017a 0x3a42b8834d0022 0xcac098868f0d32 0x188c09e868a805b) (w 0x1022016c02d0bbe 0x2e7410d40319362 0x10bc34f869b022e 0xcf426084cb099e))))) (q (q (q (q (w 0x5743cd868f0d32 0x2b60f086910022 0x98c05ec15d1701 0x2b634c868f015a) (w 0x122a05fc0690c45 0x2fc01686230f36 0x2fe34880ad0b72 0x1a6c3cd80d10d21)) (q (w 0x1e6c26c40e98906 0x44e5b686a48217 0x1a640dc83f511dd 0x16e43cd802d0d1e) (w 0x1a44260869f015a 0x1a2208ac6230216 0x231416c80f309da 0xdfc41386951476))) (q (q (w 0x16e433581150ae2 0x1a7c34e8667015a 0x1a4426084c7099e 0x3a43cd8623005a) (w 0x44c34540e98216 0x772085c689005a 0x2b43cd8015067a 0x9a434e40158d2a)) (q (w 0x13c45b2845c822b 0x1a6c238845b021a 0x1a9429d811501a2 0x1a3c34c889d0d2a) (w 0x42c3cd81b90d22 0x5410d83f101d2 0x26d200ac6990d1e 0x1a9429d879b128a)))) (q (q (q (w 0x5605f8695002a 0x1a4205fcadb111d 0x540ad83f511de 0x188c01680ad0b72) (w 0x43456d40158f36 0x2a841138b22815b 0xdac11e40e982f6 0x5ec0e3828e8217)) (q (w 0x47623481a6822b 0x5e137801704d9 0x26a0ecccf30e7d 0x3ba0eec22f00b2) (w 0x12244da41e18116 0x8f628281168413 0x3272052c0a50a19 0x130435d425b8ba6))) (q (q (w 0xc24223891884c7 0xa3e1448a0484db 0x199216cc5111125 0x13043b7882706fe) (w 0x47a184c57119f2 0x6dc49189ef03aa 0xd361bf800c8657 0x6b61bf811f0359)) (q (w 0xd321b5c19f0f25 0x13044e18735104e 0x1114136434d8ae2 0xe5e1cb870884db) (w 0x84c0ea811f16c5 0xe9c2e443c7841e 0x2c4a1d3c1430d9a 0x8ac113893304ca)))))) (q (q (q (q (q (w 0x174c0b88a628913 0xa045398cba8917 0x26d2136c26d050a 0x19dc5834499897a) (w 0x12e651786da893b 0x104e4af8413129d 0x13b618384750445 0x1436404887f0db5)) (q (w 0x1c2a1c8c391022d 0x247413b45238996 0x60c59885230d6a 0xcd22a5c18502fe) (w 0x2cc4291854b0532 0x6140bf844b088a 0xcd639789a50306 0x13a456483810465))) (q (q (w 0x1124223818302fe 0x130c56c89b48467 0x1edc08b82330e9e 0x26942238445066a) (w 0x1cbc29d87568467 0x1a64138871e866b 0x11843a442338466 0x26d422384450a46)) (q (w 0x26941198189066a 0xcd424642338c6a 0x172c0ab82e684e3 0x5fc2358217045a) (w 0x1cf44d28183030a 0x1c2a225cac90466 0x26941388117099e 0x2c45fc42718896)))) (q (q (q (w 0x18d2058c1850976 0x2242225c27301aa 0x111c2228cc50986 0x12ee138874f134a) (w 0x1d3c59884bf0055 0x60c0c2817f04e2 0x130c27945238d6a 0x9c43a789a5022e)) (q (w 0x60c0c2817f0cca 0x112c32944f38d6a 0x13cc3db86990476 0x111c22284610312) (w 0x60c0bf86b5134a 0x1262223c523030a 0x9c43a78335134a 0x2c425d89b48897))) (q (q (w 0x111c225874b020e 0x1002058c335134a 0x13c3a58a29097a 0x5fc2358449088a) (w 0x8cc39e8183030a 0x2c4138874f066a 0x2694138874f047a 0x634353404f866a)) (q (w 0x334c3ba40b18d96 0x60e59289b482ff 0x61628688090d4d 0x3d6083843901e9) (w 0x69c0d1851102fd 0x68e027831082ff 0x221a119c04f1139 0x13c466423d809e))))) (q (q (q (q (w 0x91e027824684e3 0xa72003c04f000d 0x13c475429d809e 0xcd602789e88623) (w 0x37a16ec04f05b9 0x13c55340df809e 0x11160278a608803 0x2bea223c04f1461)) (q (w 0x13c5864449809e 0x12ee0278b148897 0x2c3a279c04f1705 0x13c0f2450d809e) (w 0x1076027841c83cb 0x86a291c04f195d 0x13c4c6421b809e 0x153602787f48a97))) (q (q (w 0x206a2a8c04f1555 0x13c21d4553809e 0x9e602782788877 0x6e2063c04f018d) (w 0x13c22d41b9809e 0x15560278c6a88b7 0x12aa2abc04f15f9 0x13c1bc44ab809e)) (q (w 0x34e02780d286f3 0x23a2adc04f0b29 0x13c23e408f809e 0x139602784e488fb) (w 0x2e3a2aec04f1625 0x13c0b3455f809e 0x15a60278cbc82cf 0x18822b5c04f0d9d)))) (q (q (q (w 0x13c26d456f809e 0x15de0278bb689b7 0x123a216c04f0859 0x13c046448f809e) (w 0x3c602780f0811b 0x122205ec04f0179 0x964192404f809e 0xc1410d83108913)) (q (w 0x1d0a180c3010616 0x20ba188c7410932 0x3ba169c2d312fa 0x3545e240f581ea) (w 0xbc417988888933 0x126431445798e02 0xa5441744998dc2 0x127214ac2cf0f9a))) (q (q (w 0xbbc54b449d818e 0x14ec380457f85e2 0xbbc2cb45818dca 0x15242bf459585e2) (w 0x95431445498c52 0x152437242558a76 0x15fe2ca87008a93 0x14ec1c185950dd1)) (q (w 0xa0414287010aba 0x165637284990d1a 0x55c0e883e70e01 0x8cc2a886e90b7e) (w 0xd9c37286c305d6 0x7462bf86e482af 0xd742bfc5170de5 0x4436e86e505da))))))) (q (q (q (q (q (q (w 0x165e1b381d10dd2 0xd7637282ed06b9 0x146a2cfc22b0425 0x126434686bd021a) (w 0x16b64d282548b53 0x16a437984c70e02 0xc922d4c6dd0dca 0x43449483258112)) (q (w 0x131c26786f30cda 0x1264346857104ee 0x15fa13bc6dd0b02 0xe3c123457f898e) (w 0x37c25880dd0616 0x41c2ca80890402 0x1264346810d120e 0xf9c20086e88b5f))) (q (q (w 0x16bc14b880b07ca 0xbc417582ef0e02 0x16a435482770dca 0x100608681070b2a) (w 0x16be3e784430dc9 0x2a7c10d80f90c09 0x1c042d786e9084e 0x1aa413b857f0802)) (q (w 0xbac17786dd0b52 0x16042cb85950dca 0xc941dd833281f3 0x12bc0ab8911048e) (w 0x41c08684e505c6 0x3e424c868d05d6 0xbcc177849081f3 0x55e07c86f30b02)))) (q (q (q (w 0x70c0ab84c70db9 0xcba13bc0f90de6 0x10d435442e3948a 0x83c10b822705c6) (w 0x126434686c3033a 0x1f7421b42f38e02 0x13240ab81c50d52 0xbbc13b82f30cda)) (q (w 0x160424c868d05e2 0x9de07c86f30dca 0xa04684857d0ab9 0x55a178c4990d1a) (w 0x1bcc33684c9038a 0x9dc35e86a901f2 0x51c386415785e2 0x1aa415d8157033a))) (q (q (w 0x1b0c17882770d7a 0x1c044d284990d1a 0xd7436e414781f2 0x51c1b380f90de6) (w 0x51e008857281f3 0x9520abc2e1055d 0x3e437786dd0996 0x3e638086e5134a)) (q (w 0x1b920e8c1d10dd1 0x3e437b84c10b5a 0xd9207cc6dd0e02 0x74212ac2ef05da) (w 0x16044da41d18ac6 0x1aa20e8c1d1134a 0x1cc31442778a92 0x95633686dd04aa))))) (q (q (q (q (w 0x19b412a84cf0db9 0x3e42bc86fc84ab 0xbbe19a804e85db 0x6740ea846f041e) (w 0x130437786f30dee 0x74417584cb098e 0x123424c868d04aa 0x120c36e82ed04ee)) (q (w 0xa1428640f981f2 0x6ec12941d18502 0x1632129c25f0e26 0xc2c16e833902ce) (w 0xdf412982af060e 0x6d408681070ae6 0x13ec0cf81a1049e 0xdf20cfc003000a))) (q (q (w 0xcfc1a0842704a6 0x137c0fd852b0346 0x41c0cf830308ea 0x1412781b5021a) (w 0x67e27d81a10012 0xddc1be842302f1 0x5e6083841f021a 0x19c14b8b6f09e9)) (q (w 0x1e440068207015e 0x107c0bc800b098a 0x282428b801108b6 0x93c0da810d020e) (w 0x48a033c19f09f6 0x2b4410082d7014a 0x25a424d816d068a 0x16343c882f70672)))) (q (q (q (w 0x135a052c1070a36 0x2b52057c38f072a 0x48e090812302b6 0x9ec10d84750a3d) (w 0x128405780bb0246 0x155c020804d1442 0x2c43084e1093e 0x41c0b180a5001e)) (q (w 0x67c12781b5021a 0x145c27d8067033a 0xd0c1b481a28083 0x2fa026c10d020e) (w 0xddc123892509b6 0x2c1be838f009a 0x68c18e83210672 0x4341a184e50712))) (q (q (w 0x13602082f5020e 0x1041a18ab90711 0x434083804d060e 0xabc2968336809b) (w 0x91a033c10d020e 0xc14033c067156a 0x104086810701ba 0x29418580dc814b)) (q (w 0x1632052c10d020e 0xa427181670426 0xc6419b8003141e 0xc341838041084e) (w 0x134052849b0616 0x43408382e104f6 0x102014c107028e 0x76a033c02900ce)))))) (q (q (q (q (q (w 0x223c1be851b0016 0xabc0d782070e26 0x169c190830d088a 0xbd40868107060a) (w 0x2940f6849b0082 0xa60338029009a 0x18c4a089db0ad5 0xb1412240418ae2)) (q (w 0x1af42a7811e809b 0x2960c9859e80cf 0x1a03ec07d0839 0x14ec3e440af850a) (w 0x40407f82930f8e 0x120c20786d68177 0x49c0298c40817f 0xe3c3d680ee80a7))) (q (q (w 0x4402982cb060e 0x146c218849715a6 0x7d429a80bf0052 0x2c940e7848303a2) (w 0x2fe13f850c80a7 0x304c0648b3b17ad 0x6f40488243022e 0x12cc0ca8539036e)) (q (w 0xb1c54a80bb000e 0xd2c0848111058a 0x3fc2418b2500a6 0x2843c44053934a) (w 0x6f408b810d0122 0x1c171832f036e 0x1af44d284b3015e 0xdf2048c34b0566)))) (q (q (q (w 0x7d435e80ff193a 0x45c43c89b48143 0x284057809105c6 0x42408882c5058e) (w 0x14c4d286bd0696 0x2860c786ba8123 0x14e452c89db0aa5 0x5ec4b640bb83aa)) (q (w 0x1cc41c6811681bb 0x1cd425f8be90172 0x2e626889a5136a 0x1a52084c47708b9) (w 0x1b2c5348117101e 0x159c3e18b25050a 0x4426940b98172 0x2e605c8735081e))) (q (q (w 0x1b2c2f5813d0c61 0x2e605c828b0223 0x178c2de813b0c4d 0x6f404d406b80d6) (w 0x1794008823d00b6 0x8c028807e8247 0x11fc19680990136 0x7ec1f9821b006a)) (q (w 0x48c028c8b5085e 0x2660b180110bca 0x1192028c01100a1 0x7040d9802f10ae) (w 0x34402d86d10136 0x14ec02883cb047a 0x4c409e86c50db6 0x6944d281630022))))) (q (q (q (q (w 0x99c3f0412380d6 0x25c017807f0086 0xf1411e805b0136 0x48c31580510836) (w 0x58c03581b70132 0x194409880b90022 0x18ac49a85e4805f 0x29bc06882348087)) (q (w 0x6cc16487e9164a 0x8f402d809b10fa 0x29ec42b8be30086 0x269403581a50452) (w 0x58c20d83c50796 0x5ec0be86510022 0x23f2028c02f0262 0x4641c68aaf0812))) (q (q (w 0x11fc196809b0636 0xfcc10d8a7b006a 0x10bc0db806b0086 0x5f4098801102c6) (w 0x14432888b503f6 0x60a017c28b005e 0x218a01ac9a5011e 0x2a543958717019a)) (q (w 0x2e43e1853b15be 0xd44d2828b005e 0x5946624051891a 0xa4028807f97c2) (w 0xd600889a5006a 0x14ec56f813f0e8d 0xcf43ea83a080a3 0x1bc3e189b511b6)))) (q (q (q (w 0x26d429d8c148133 0x26453488e90792 0xc0c4d2802f0172 0x15c4297844109ca) (w 0x26614580351516 0x2b7c42388390d49 0x20bc31b409b8a76 0x26c4da833d099a)) (q (w 0x83c07a88e90472 0x13ac1e984970726 0xc0c27280991056 0xa2c01a8a8b0172) (w 0x6c40df89a500de 0x15c42978441036e 0x26e2b881568133 0x119418983a900dd))) (q (q (w 0xec414580990872 0x14bc04d81b1037e 0xe343b44099850a 0x1e0c25f84bd0ec2) (w 0x220208cc505136a 0x1dba091c4d30692 0x1cfa08cc7c30232 0x9742808741071a)) (q (w 0x19640f381478f06 0x110a0abc1190f86 0x178c15d8b7d09aa 0x1bc1f38ca70772) (w 0x594282814682cb 0x51e08c87c302ae 0x1d0c36a85590d75 0x1cfa08cc119028e)))))))) (q (q (q (q (q (q (w 0x51e32c870901a2 0x51c1cb80d102a5 0x32240a8414780de 0x6c446081470e8e) (w 0x134c09183670346 0x15c43e1841f0232 0x46645a81fb0a1e 0x6c447181091595)) (q (w 0x4260bd81231096 0x12dc2828a690f05 0x1bc0bd81090ede 0x2b43b441098d4a) (w 0x4fc25f84bd0ec2 0x1dbc28287830c82 0x426084888100de 0x4242b180511529))) (q (q (w 0x46403787470bf2 0xd404c8285134a 0x42605c802f0516 0x1e0a09fc91f00dd) (w 0x12fc26185ef015a 0x31442f884430be6 0x22d4287813f0be6 0x120209fc3e70a76)) (q (w 0x1bc09f84d306ce 0x26414289a50232 0x424017828b006a 0xe9c474413f8172) (w 0x22042a8884b14d2 0x1bac0bd84d30246 0x1e0c53483108247 0x4fc09187430a0a)))) (q (q (q (w 0x269408c81090a76 0x26445a81fb050a 0x2e4017828b006a 0x26642d8332805f) (w 0x10442b180510c81 0x1d1c395873b01c6 0xbc18186650376 0x120c29a80e70132)) (q (w 0x33c1358b250f86 0x89433740998e56 0xbc3328975044e 0xe1c1ec877506e2) (w 0x120c39d83af08f2 0x33c1358b250f86 0x115434340b99596 0x10c432087170172))) (q (q (w 0x4343b0872b0132 0x10ea05cc483164a 0x426073810f124e 0x4ba04cc0b90131) (w 0x158c039836507b6 0x43e0148b248173 0x90c07f810d187d 0x1af4205847b0a36)) (q (w 0x261208cc41701b2 0xa04057412381aa 0x3464d280d0815f 0x105c16282c70875) (w 0x15c4413413f8ae2 0x298c4308316828f 0xfa408b81538ae2 0x55e4d2821f099e))))) (q (q (q (q (w 0x187c03180f30175 0x269413741658cd2 0xb1c0e7850682cf 0x5f64d282da82f3) (w 0x1eac1f0809f0001 0x4a41f681cd07da 0x45c039807100da 0x18c172821710ce)) (q (w 0x1dbc6008c4102fa 0x185c31d84870cb6 0x10a2000c9a50e6a 0x133c161406d934a) (w 0x1db2038c9a50b4a 0x234078409f868e 0x3c61ab8150811b 0x230a0a8cc410919))) (q (q (w 0xa455e417d934a 0x5460a88183998a 0x1aea0cac2bb059d 0x12ea0cfc6d516da) (w 0xac415680730652 0x63c08b8571024e 0x269426c4073934a 0x1cc0c7882d035f)) (q (w 0x5440cf80ff0496 0x1ce3b7800b0c76 0x17cc4db801309e5 0x1b5431d8073027a) (w 0x10bc26e821a833f 0xb240f781588367 0x106c24780a307ee 0x67c008827f0366)))) (q (q (q (w 0x17cc05a80d7011a 0x1cc09889b7027a 0x18ec00980050daa 0x1a7c50d863a80e7) (w 0x1cd40a8838b00e6 0x26d403886ba8147 0xf9405480a71512 0x1c94051842f0366)) (q (w 0x18ec39a81270022 0x56c05a81510906 0x4c27989a50026 0x1a44db812c80e3) (w 0x35403885d10e22 0x269431d80730d3e 0x32c52f40718e4a 0x174409d80730d3e))) (q (q (w 0x269431d80710be6 0x2a62a78164814f 0x1a143b684ed043d 0x1dbc10d896910ee) (w 0x15c40088039085e 0x4c05180bd0e22 0x1c42f981510016 0x1aea01cc725014e)) (q (w 0xcc420140a390de 0x1942c4859907d6 0x2a433480fb0ec6 0x1d3432d809d1376) (w 0x269407c863b0e6a 0xed40518b3b022e 0x5742e88985077a 0x32c01c81310daa)))))) (q (q (q (q (q (w 0x18ec0a880730d3e 0x1c9403885f30e6a 0x1dba01cc76f134a 0x18ec30b8735120a) (w 0x4a201cc1510072 0x26941024065934a 0x1ce4d282e680e3 0x4aa04ec9a50259)) (q (w 0x269409740a7934a 0x2f64d28218816b 0x22da07dc9a504e5 0x269445e4117934a) (w 0x4ae4d282688253 0xbf2096c9a512e1 0x269414c40f981f2 0x4ee4d288ee825f))) (q (q (w 0x20a0a8c9a50a41 0x26942364083934a 0x67e4d2836c82cb 0x1c6a0d9c9a516f9) (w 0x26943d041b5934a 0x23e4d2808e8377 0x1faa0dec9a5159d 0x26941ef41c1934a)) (q (w 0x7464d28d10839b 0xe420f3c9a503f1 0x269400b41ed934a 0x1064d28040802f) (w 0x14203fc9a500fd 0x269404c4051934a 0x2e64d280b88133 0x2048c091086d)))) (q (q (q (w 0xf72000c63b1806 0x153c05d40838106 0x7be0338a448177 0x157a0fcc6bd0a35) (w 0x15c408441fb8aee 0x5e60c081788213 0xea102c7f30871 0xd34383403b8016)) (q (w 0x8660d082fe840f 0x8a63d38a7f0269 0x9163ff80d502d5 0x1da43698b6d0d71) (w 0x93e3ce848c8497 0x1f242eb822d0765 0x32406b80d90276 0x7a408c843881af))) (q (q (w 0xa0c1998665039e 0x17e4048828704fe 0x1af4381813d05aa 0x1b5a08cc6db03ea) (w 0x90c0d08c9d02c6 0x2f2129c6c1092a 0x1b6c1fd82558566 0x17e408b872a84bb)) (q (w 0x94c12e866504fe 0x90c0d8832f0232 0x94e360849501e6 0x9765928cf90919) (w 0x4343b084cd0919 0x32405c425f865e 0x1cac39d82531596 0x97c38b891b081e))))) (w 0x1b04197825d021a 0x4a7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,72544219988851293713604640),(3,98967590600839),(6,1058468520059568296),(8,15101321425),(10,123707273224246),(11,10847144912743133724712),(14,1085496714558021798),(20,129208120254578),(21,7718420539),(22,12214255649),(23,136904164319346),(24,283147166870674634071845506761082805559410),(26,1121520017240039538),(27,901150),(28,131956496031856),(29,66497856892332171687223435),(30,137454121009238),(31,16846266539),(32,4523440384085792431522199460110351),(33,13087473697),(34,9187482954240879911051),(35,15705137295),(36,9261305957133176889459),(37,1004401684494221391),(38,9224214309501433757843),(39,9187564043225642967215),(40,67705454262620874900955167),(41,842273746169585787),(42,8188207183),(43,1099002568859426930),(46,56524034120300480143024153),(47,123709890822174),(50,17594266632214),(51,16846184635),(53,10201727009),(54,16108011642),(55,1491030),(56,495421800352890894),(57,4362469408),(60,13086613519),(61,11678122127),(62,562081301574764766021884788850),(63,1121522765012476015),(64,16108011706),(65,11610742870),(66,704545),(67,4612203968122623287322),(68,100617462112370),(69,102816485367922),(70,557131656484337686070839877773),(71,15704858735),(72,842273747042017394),(73,131954483093610),(74,126454038650904),(76,1004370894879383577),(77,1099002568859394162),(78,17594266599438),(79,1117024656835895408),(80,1080964527627829306),(81,8855274888140710928406),(82,1085494515534733454),(83,17594266632206),(84,71031291772820798623186975),(86,8855495628299160641650),(87,136901479989383),(88,837704717210738710),(89,127005874454574),(90,17044175241230),(91,842269347316768798),(92,37177826616394118884220950),(93,1058448728514576526),(94,4362567712),(95,824253301285781657),(96,66498779238556251163148428),(97,15705358522),(98,136347227324494),(99,6973711529761297465501),(101,83566574952471),(104,8188125263),(105,75263934305749616066535569),(107,40046705487307248743695671637253029919),(110,8671005642625155195053),(111,98968060395688),(112,3210089288932232732689),(114,75566350250608711869808815),(115,1017936123883069554),(116,75264524664630714949877933),(119,1126034061355532402),(120,4095614081911188881423),(122,1099004767009914994),(124,14942407690241203429452),(125,30239925518358),(130,66497856892333821558620298),(131,16846250098),(132,8670987650767372279922),(133,1085497268072366281),(134,129208120270962),(135,127008693510258),(136,10201284641),(137,819690870269198368),(138,8486344547104082747565),(139,391830761847865369),(140,6899906510476552708127),(141,1040455770481967273),(142,15637356660),(143,15705333875),(145,4243161012903638130719),(147,131956496654414),(148,68727597850734),(149,7181393999),(150,8892393607397393309728),(151,7718420571),(154,10470162465),(156,8486502173637977514081),(157,355801964828868625),(159,552179897323437446788677681266),(161,123155504037921),(163,1085496717779263661),(164,10470228001),(165,1085496718383653069),(166,123155772473377),(167,15033663521),(168,67078330392679),(169,71032730835086314187382899),(170,1008889883777048600),(171,69521462717971245600464975),(172,557135888979170513673707004049),(177,123710024679538),(178,563008783400951839),(179,3691397142),(180,194620672491619),(181,1080992565644091446),(182,873792345753075846),(183,1058448728716075162),(184,124804368777350),(185,277330306866150144393750085666),(186,873791246241448070),(187,8121122904),(188,8670811987840976789619),(190,66524816048160),(191,1117015861011308648),(193,131956495761519),(194,12483526717),(195,107214464712872),(198,409860003831472150),(199,1080966727188471920),(200,9150643509288452178040),(202,4611978784842451247129),(204,12483256350),(207,8670843515787280916512),(209,116561924391106),(210,10201186337),(211,8121122920),(212,9150643509288452087928),(214,1085494515534733427),(215,942190),(217,436884902009765920),(218,32987496529934),(220,8892344075502973329561),(221,102262903267360),(222,837753101896835104),(224,702630269064978460),(228,8633760852811381923919),(229,563017031416119388),(230,837705267973193759),(232,409860003764289550),(236,126458870415393),(237,837765199746654346),(238,72845455256526777952116872),(239,1053937981860438154),(240,9224471030625125965938),(241,1053944579064422538),(242,842272098110193806),(243,15704416366),(246,11677884523),(247,1022419931495760042),(250,102816619585650),(251,1116995523670302840),(252,124257364795506),(253,75264524615086169098813597),(255,37782289463144991374442527),(256,100617327632498),(257,1116994972370542650),(258,72846267156486791007436975),(259,8523400163738507927642),(260,8188182583),(268,69822329095781459772366963),(269,1013431425616593053),(270,355820107844632593),(271,15436898419),(272,1116992773347287094),(273,1121523865061326963),(276,1085489565650919455),(281,1085491219483205826),(282,1035911484024561697),(283,72544219934816898037104779),(286,1121520016837673154),(288,1058472918306521134),(289,842273746773524594),(290,8855491097756397395991),(291,9150643533480191475826),(292,9187564043225643262066),(293,128655343566880),(294,9187564043226247241842),(295,15704997998),(296,10469720097),(297,74960152882947016377098271),(298,12684107808),(299,15704473664),(301,581901642305875552849687175313),(302,1917052),(305,1080966172600033338),(310,136904701305004),(312,1013429226861772953),(314,66528238821401),(316,8302025737250526142609),(327,9187316312807323148346),(330,3210026235240525324313),(333,1004405533187612826),(334,9187564043225978830963),(335,136903225057395),(338,1022411130838671439),(348,1116994972639232032),(350,4612231017210325721117),(357,9150670557827942711496),(358,5050916748228279694518374927654944),(360,137451504312347),(361,5071065437035718897287591432028191),(362,10469916705),(363,1126024162059640946),(364,37783396492986990186684471),(367,648567827518980118),(369,619044979943412782976386547826),(372,1040432126954569774),(375,5050916749441153720920254195310767),(380,56524034345510701504708722),(383,6863013045421294633075),(384,8892344075503711551645),(388,69823694141345857815830607),(391,1121520564580032626),(399,1058472920589344882),(401,1121523865396904051),(403,648584874647511056),(405,1040434330005217395),(410,75264524660127665011499202),(411,1058473471284674674),(413,9866182799),(414,119309226336310),(423,1116978477548183583),(425,72845898136035275971076236),(426,302090920856209824533436432410),(431,8188182558),(432,137455598067826),(433,1098993770350174322),(437,8671010148973494255751),(439,788223404418801696),(440,1121511768487010418),(441,9003006506854553919602),(444,4888617846137127259714761394430097),(445,8670816494190054449266),(447,1085496718316134569),(449,9187564043226246914162),(450,7382720571),(455,14228807826),(458,14832787602),(460,7651319838),(462,136355885293748),(463,66498926925102680015872140),(465,465519862336850895076083253388),(469,48384350765078),(470,4095573548964786651151),(473,96768768655499),(475,725148263845945392),(480,1058472919582482546),(483,8523238031952899784819),(488,12483256435),(490,37783396492986988374745143),(491,4462667441652123926058495919726737),(494,1523798),(497,549489187821797402),(500,15705358447),(503,15033663581),(506,12215058455),(508,1080966172666748955),(510,436896998114123801),(511,1085494515534741673),(514,123155503128600),(515,4243161012903637934105),(518,355810211233259542),(521,1121528813870399603),(522,128657827004530),(523,58639839069354975934070898),(524,680079280008585230),(526,6936818041063652671602),(527,1126007121710071922),(530,136347294523470),(534,1004405528892137536),(537,14228807835),(540,15705358563),(541,1125998874433224818),(542,75564800543959236167942259),(547,810744701695393960),(548,842273747646120104),(549,75564763632450092364177562),(551,9224457533571548659885),(552,5030616996283765087465256223064198),(553,553999935684001830),(555,8523183987107499745395),(559,85767141728287),(561,68009751991577410062631048),(565,98967590600768),(572,544983388365709337),(574,75264524642107217510154355),(577,1007731),(578,9150666051479267508390),(580,1126036261452554354),(581,71032915140390865211629706),(582,999534),(585,14564352151),(586,842273745968218226),(590,8670811984542576214173),(593,4888645093211510583189242364878991),(594,75564763627946491797192819),(597,9224214304554571063450),(598,1085496168560591049),(601,842273745229897842),(604,702628070041321532),(612,11677851755),(617,136905372598441),(618,309521886228307428464094838833),(621,75264524642104469267742834),(630,1121523315305422963),(633,8302034738949739716753),(636,1085496168627437740),(638,8188182575),(639,1116976276444995614),(641,1121528813870096557),(644,1116976278525599832),(645,6863013050369096867955),(646,98967590625448),(649,6863013050369298194547),(650,581890458266250536891381235826),(651,15772401778),(654,8188158031),(655,136355885252788),(657,8228090128972100378763),(658,136904903041135),(659,5608247097605243535384),(660,128655343607866),(668,1058448728514699406),(670,1917038),(671,15704481907),(672,614074480144488859005058760726),(673,9187564043223831101620),(674,15705071739),(675,128655343599646),(677,72846451475293346767110286),(678,9187577559523358728417),(681,810744151738220686),(682,98967926169768),(683,98967590600871),(685,1085466478256726191),(686,9187564043223227007144),(687,75264524615086170843922592),(688,55011733120631324721995840),(690,72845455256526777952116878),(692,127005674012840),(694,1040455772025577647),(695,72846082666501665549590558),(698,100616857919578),(701,594267438187757212844725821495),(705,9150670557278186627245),(706,8389509211),(707,1126029113016328365),(709,1966314),(710,75566534713553545852207242),(711,1085494517749383337),(712,10884029392041627942946),(713,1818747),(717,8188215326),(718,136904701403248),(720,1035908187906162790),(723,127008761258150),(725,1080944184179867760),(730,1053922586415644778),(748,85767141990461),(750,1085496716772614289),(762,1040432131384664214),(771,107212852961311),(775,128657893744736),(780,100612898152512),(798,619039843484436965496116863146),(802,819735405792378934),(804,837749804301860922),(805,80273610948672),(807,80273610948686),(808,15033630753),(810,80273610948698),(814,136905372786883),(816,128658296397888),(818,98967590600828),(820,391843406298734606),(821,819734300642762767),(824,5608368711287790256159),(825,16108044410),(827,129205704024239),(831,9224214310602019102867),(832,563016481593065532),(833,9187564044875917033643),(848,8191178623677325320289),(855,1117015865373171770),(859,126456320352314),(862,16845856882),(875,14899699826),(893,4575310497569269276697),(902,72846414644858892733243558),(910,130304208887976),(930,78617229123610),(953,1035907085977788447),(955,85770228736031),(957,7969808679346279465096),(962,15033147422),(969,1058448728514674830),(971,1058439924568932382),(972,1058449279075868826),(974,15704998011),(977,414381199000559647),(978,9224430480085597937803),(979,15033565217),(981,562999986703556637),(985,8633913992245169733770),(987,1044962122311065775),(989,80273610948694),(990,562985691509030944),(991,129208119345182),(992,30239925461017),(993,1523835),(996,80273610948732),(997,1040432131049119914),(998,391848903789723673),(1001,1040432131183337622),(1002,3357699267022003896351),(1003,16107036702),(1005,16107036736),(1007,4464630029828476837910),(1012,1058448728581857446),(1019,102265050619931),(1020,9224407989025495703630),(1021,1121524411997741135),(1022,79173159346191),(1025,1040432130981970062),(1026,15435948062),(1027,15704383518),(1032,1053928081825734717),(1033,11677851712),(1034,127558852821201),(1035,15503745190),(1036,136904834932766),(1039,15435948118),(1043,1126032413765787821),(1047,47832447205407),(1049,1013431975439237276),(1053,68727597850712),(1056,517946946456313882),(1057,15033024545),(1059,1035927978108117031),(1060,1126003273486385203),(1064,136347294523422),(1072,1126029114626760843),(1077,63225878470694),(1078,126458870489184),(1079,63225878470678),(1080,103915594293390),(1082,66528306159694),(1083,563016481593024537),(1084,15704383535),(1089,131953543487632),(1092,4612235524110098907218),(1093,128657893703713),(1097,4280162589091381600311),(1098,4501523500381562552346),(1101,8486326530506415587462),(1105,15033122849),(1110,409857804741091353),(1111,436899747295928352),(1117,37783433278374451018612767),(1119,4501523518525920698394),(1124,1121528813870252208),(1128,1126029114626105387),(1129,36876296263881448235851818),(1134,123157785567328),(1140,1425454),(1144,15436038191),(1145,2914878315216154837009),(1147,75264524556531677361733805),(1156,15436562479),(1157,4243215057748501389391),(1158,1523822),(1160,1121528814205984976),(1161,15435948096),(1164,127558852821192),(1165,15772401851),(1173,127008761110697),(1176,15704383574),(1179,1085496716571312273),(1182,15704383552),(1183,7674696810111240904840),(1186,131953610055734),(1189,1013431976244936864),(1192,12482887707),(1204,14832722058),(1205,8892344075504718160017),(1211,9187564044875917402320),(1216,4612203982418153299997),(1217,1022384193407967314),(1218,517963990832963606),(1225,1058442131310518411),(1227,544983389170819097),(1230,4612231017210325770269),(1231,8228090130622240235674),(1233,102264245583904),(1235,6510321742),(1237,7158129430352400441490),(1239,127001244287006),(1240,62870636662092568835793031),(1243,131951059927073),(1246,16107036719),(1248,136354877866095),(1249,15704383578),(1251,128655075172406),(1252,131956831281216),(1253,131956831387759),(1254,563003285641371677),(1261,1126002723327918234),(1264,1040428282691068039),(1269,1085463728604979342),(1270,1044962122311000233),(1272,837699769408413722),(1284,8523413684433464967302),(1285,1116954837042126938),(1289,15436046438),(1298,79170877267999),(1300,98967590600734),(1306,596757829619333361351267836049),(1307,15704473630),(1309,1004401684494221423),(1310,309521584070639497802768932919),(1312,15704375326),(1315,127008760971398),(1321,1080949679992610849),(1323,6862977020473640075402),(1329,1058470169796796554),(1330,15435948122),(1334,1884224),(1337,136904432869548),(1341,96218610016391),(1342,15436038208),(1344,37783433413509929845137437),(1346,96768768532615),(1347,1085466478122491934),(1348,4243165518152532975647),(1350,9224457533572756398253),(1352,123159598211216),(1354,1007646),(1357,1085466478122246174),(1358,53332555817024),(1359,1085496168560730313),(1360,1121528814205984944),(1361,9664413729),(1362,8597025012095827361942),(1366,4612235521359776063548),(1367,1121523315976298665),(1369,1007694),(1371,544971292731113504),(1374,16108044399),(1375,1116976278525190177),(1387,4501523517975896342554),(1391,10201554968),(1392,15705358458),(1398,8187928623),(1403,124806650757288),(1404,74962256293718160435437736),(1420,98967590600782),(1421,43525904708527931017920543),(1422,72846082666528056580374688),(1426,1917051),(1428,136904768684213),(1429,102264782405655),(1433,4464630029828476887065),(1435,8892389092256384262289),(1436,1058448728514551943),(1439,1058468520529404079),(1441,131953275027628),(1448,4685689757393031021134186086137887),(1462,68723839295520),(1467,9664315425),(1483,9187564032778806075537),(1486,1085494517279613073),(1492,563016478237351968),(1494,3357663238224448061471),(1498,6973711533059362496566),(1505,1040455771018879110),(1512,3210089283435748392991),(1514,4243192539750297198647),(1516,123152752181295),(1520,15435948079),(1521,1121523314097250473),(1527,100617059377294),(1529,522480784801194034),(1540,1121528814003601498),(1541,6862625694617493258272),(1543,100061598179351),(1545,9664684048),(1548,1121521113329107097),(1551,614065412020142039976609316895),(1557,12483518599),(1558,6715006698880959242266),(1563,66528238903384),(1566,824242854582894622),(1568,16107135088),(1569,851283145185796126),(1574,1080962878159519856),(1585,1085496168560328873),(1586,85768417288256),(1587,102262836715584),(1600,837749804301860987),(1605,3357699267020460384281),(1609,102262903136283),(1610,123157785034785),(1614,1022419930287661190),(1616,842259452384034894),(1621,68727597858920),(1624,837755300987248698),(1625,644050482989621270),(1631,1053925883809448025),(1633,7158178974346951868550),(1634,16108011631),(1637,128658296504431),(1638,15436054639),(1642,1053968769125048378),(1645,9150233644879191466009),(1646,1035896640617848925),(1647,128653062004760),(1650,12483256384),(1656,136355146301551),(1658,102262836568097),(1660,15704490095),(1668,1121528813870252205),(1669,9187564045425672847533)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576435 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cc43880630369 0xaac0b782e30566 0x1af412988e903aa 0x190412e86c103ea) (w 0xacc05e86da836b 0x1da4264853c84a7 0xa04142866506f6 0x94e1298293036a)) (q (w 0x19940e382550555 0xa4c0da8281050a 0x94c36d81f50d7a 0x6d408c8640836b) (w 0x3de07b80648233 0x19920dac4c10edd 0xa0c046827906a6 0x3242fc821b04fe))) (q (q (w 0x744098813d0eee 0x1b0436d87030376 0x2a7c39d86410232 0xa402380630702) (w 0x9fc1418664808f 0x4f43bb85f90aca 0x23a40dd80470262 0x46436d8381146a)) (q (w 0x29a023c0290c82 0x11c2eb87fd0282 0x190408c8c930db6 0x60c48640478e2e) (w 0x1400f802105fe 0x1ec113870c811b 0xa440ad808d03ba 0x9f412c80190022)))) (q (q (q (w 0x7c01082ff02c6 0x171a046c17b000a 0x29e2f5863101c2 0x29c46981c306dd) (w 0x1ec0e481fd0166 0x86c217813102ba 0x14c41438475024e 0x1194046846f0a4a)) (q (w 0x4400484310872 0x58c01183dd0f86 0x1400f802105fe 0x57449f83a2811b) (w 0x119c06140a780b2 0x2360108023011a 0x24fc09089690b0d 0x24001805902b2))) (q (q (w 0x3860ad80110ae2 0x1ee03d81470101 0x64615829101c2 0x5ec0b1827d04b2) (w 0x8417f808d0052 0x1ea070c005003e 0xa40708287014e 0x646158011011a)) (q (w 0xbfc0b1827d04b2 0x66002801f0042 0x6fc23284f100d9 0x96400c843b036e) (w 0x8c00f827d05fe 0x442b880050042 0x1f7c2f940198f86 0x1db410c85130192))))) (q (q (q (q (w 0x26f4260818311d2 0x20409383dd000a 0x15439a4021921a 0x8609387c30042) (w 0x8641c580d90ce1 0x143208775008e 0x1ef2023c02107ba 0x152c10b827f00d6)) (q (w 0x27ac3d98213014a 0x2400188e90166 0x3640d2406d8342 0x204c01481cd0432) (w 0x1b40fe84cf10f2 0x5f2036c019000a 0x23a461e89eb00d6 0xe6415d84cf0432))) (q (q (w 0x1b4313862d0c7e 0x14001890d008e 0x11e0d080210032 0x86428980c90a81) (w 0x14a4267802911d2 0x11c35683dd000a 0x2bb2023c7c3091a 0x862036c7070f86)) (q (w 0x171c01480690832 0x23a44f587b3144a 0x1b2c318870700da 0x1400181a1008e) (w 0x23c4023c0210032 0x333448640698f86 0x9fc03589a30f7a 0x27ac10b822b0aaa)))) (q (q (q (w 0x23a40cd82150426 0x11c010801900d2 0x8435b848c8043 0x23a2010c7c3008e) (w 0x154a023c7c311e2 0x2fbc285827d0112 0x1a6001819b14ae 0xa4036c8790919)) (q (w 0x1a447480470432 0x1a600c87c3000a 0x49c3e187fb0919 0x94013846508de) (w 0x29ca03dc02100d2 0xc233807b14ae 0x9401380210032 0xa04010407b80d2))) (q (q (w 0x840db80068043 0x640018a57150a 0x1a403d8047004a 0x1b6c2c286ca800f) (w 0x6636380b3099e 0x2bb438a887517e5 0x36413e82390906 0x2bb2010c1a1050e)) (q (w 0x342405740258906 0x18b42f3805d0e2a 0x440108025024e 0x2bb43824021800e) (w 0x1c1a010c4830042 0x86241802115da 0x9c59c811f08cd 0x15405040258342)))))) (q (q (q (q (q (w 0x9f411f855b024e 0x8447483c7004a 0x68400382930906 0x10bc09880728043) (w 0x99407783730926 0x2a140f2821704c2 0x7d400c80110ae2 0x1c0d082430966)) (q (w 0x1b447440198042 0x8408780290032 0x865f0853c8033 0x3d2012cbe1035d) (w 0xb2c1328307071e 0x445a181b70aaa 0x1ac2c282de808f 0x125c057804708c6))) (q (q (w 0x7e40b18091039e 0x84012811903ea 0x32400d801f01b2 0x7f40038011000a) (w 0x1232002c01917c2 0x1c24a816300a6 0x6bc002801917c2 0x2b82002c01917c2)) (q (w 0x27aa00dcb250032 0x87c259401f80ee 0x66c00d8a630f26 0x1c00c800511d2) (w 0xf4424640038006 0x1d0c27985f2800b 0x294c4db8145027a 0x1e36a863b0df2)))) (q (q (q (w 0x6dc0c981d7041d 0x40452980008033 0x153c0c780ad094a 0x636a81d70016) (w 0x2e1fc88410d75 0x16aa00dc22d0da9 0x432010c64f0982 0x1b6a012c43117aa)) (q (w 0x2822023c641028a 0x4ac327405d83aa 0x41c2da865500d3 0x18aa036c16d083e) (w 0x8ec0c480fb01aa 0xbd4233407782da 0x1b40b6817100ee 0xf7413586490c8a))) (q (q (w 0x181c1f2810480ef 0x18ac0ff87a30262 0x19543e487bb0716 0x23a40ed81eb03d2) (w 0x1dc347856d0c96 0x19240b682f502e2 0x78c1e081da80ef 0x5c403b806d0ada)) (q (w 0x1b60b682f705ea 0x5c417a856d03d9 0x1c603c807080ef 0xbe40e780770b69) (w 0x12aa03bc16d00da 0x119c036854f0206 0x5c417a856d03be 0x1b7a03cc07702da))))) (q (q (q (q (w 0xbd42b688e915da 0xb14156805302e2 0x65c224818700f2 0x1dc0ef854f08ce) (w 0x5b417a81710ada 0x1a42da405380da 0x5b417a817100ba 0x14e32a805300da)) (q (w 0x6ba02ec58d03c5 0x14c2d088e9099a 0x41c35e81e280d3 0x62c266807080db) (w 0xbe40e188e90c8a 0x5b417b806d00ba 0x14c2d0806902e2 0x19241c2865480bb))) (q (q (w 0x34436f816c80d3 0x1512029c0530b42 0x1740298c810cee 0x130404f405382da) (w 0x209c474405d884a 0x201c3eb84cf00db 0xd5436340718c5a 0x1fa203bc2bb01fa)) (q (w 0x1cd203cc15308b2 0x1c5a03dc7070982 0x132c66e4081836a 0x269a044c9a7199a) (w 0x23603d83e7036a 0x1f0204fca9d06a9 0x5f425c40a18476 0x1cc0b981a6814b)))) (q (q (q (w 0x3f44cf86be814f 0x3f435340ad81e6 0x1c7422540af8d96 0x267c2b8858f09de) (w 0x99412c80ee81b3 0x3be29d820881c3 0x185a07accdb0c7d 0x1552081c61d0382)) (q (w 0x4161098215036e 0x1d1a08cccf511b9 0x1ddc3204047808e 0x180409b86248257) (w 0x26bc0a085ce82bb 0x4be260812e82db 0x1b620b8c20d11d1 0x3440ec4173957e))) (q (q (w 0x62e11688e8830f 0x8626080390041 0x23a20c9cce50919 0x8c421d419790f2) (w 0x2c620cdc571045e 0x13a427881f3036e 0x72a0d0c1270022 0x52c138842f07ca)) (q (w 0x13a425487170dbe 0x18240ad81270022 0xfa454f8918834f 0x2ccc2f341b5823e) (w 0x18b438b87ab034e 0x1c5438287070716 0x49c0da8563084a 0x69c11e8b28834f))))))) (q (q (q (q (q (q (w 0x1b7c0d081b50296 0x1464111414b824e 0x11466141a18a66 0x15c41688064808b) (w 0x6de11388e8834f 0x1ba0ddc1c711d1 0x3340d341bf8502 0x1ce405682b8834f)) (q (w 0x13fc1ee83bf022e 0x2db42f140ad87ba 0x2b610180ad0bf2 0x17aa0e0c18d0e71) (w 0xfd40e083bf0faa 0xf7427f80ad0442 0x75431e40ad8406 0x133c47481c39786))) (q (q (w 0x1c14498881f038f 0x27020e4c23f0ae2 0x15c46788715038e 0x70c65f41c7847e) (w 0x132c26388e90bde 0x71c1df85e7099e 0x15c4001823f0392 0xdac64e41c3881e)) (q (w 0x23a40a981910352 0x270445684cf0c36 0xefc39c8cf10e2a 0x2a465f41a980de) (w 0x179c26784c711d2 0x1bc27f81a90bee 0x6bc05681c30442 0x1c940d688e8815b)))) (q (q (q (w 0x207c26084cf1476 0x12a041c7050106 0x23a40d4c14706fe 0x270426084cf0eda) (w 0x32fa0e3ccf10e2a 0x17cc47485ef0352 0x130426784cb098e 0x20c0e383bf0bce)) (q (w 0x23a2056c0ad035e 0x6fc04141a997c6 0x1ab20dfc1af015a 0x342400641c79916) (w 0xfe429486b709a6 0x72e260811701fa 0x1cc20e3c011038e 0x134c265800d1a12))) (q (q (w 0x71c03d87071386 0x12a0e3c0110502 0x1c431681a1050a 0x6d20e8c5711032) (w 0x23a40c781470a4a 0x1fe20a3c4c1099e 0x52c237818f843e 0xa0451d8147024e)) (q (w 0x15c40e881c7050a 0x6bc056840f0762 0x11bc35b41c7837e 0x130408b80fd07f2) (w 0x744604807a83a3 0x254461641d18996 0x81c39841d183a2 0x133c26581cb11d2))))) (q (q (q (q (w 0x440e8814b0342 0x684269855c8397 0x20643eb8071100a 0x11bc5f041d18ae2) (w 0x149459f88e9137a 0xcac14641a18342 0x684267815711d2 0x71c00881d10396)) (q (w 0x103c05681af037e 0x63c51d41578762 0x49c0a584d308de 0x71c0e581a102ae) (w 0x6bc0e881bf0ae2 0xec42078011015a 0x17bc02788c882af 0x133c26585f311d2))) (q (q (w 0x6bc0ab85e70982 0x103c00883b1015a 0x23a45ce821a815b 0x1304267861b0eda) (w 0x1bfc07a87150266 0x3d61df84ff1382 0x4ce26884c1024d 0x4f4489829d0da9)) (q (w 0x10bc04280f503a2 0xec400880ad0262 0x3d620781af0266 0x55e2ed83e51511) (w 0x276c0a4825b00d5 0x80c0e1815303aa 0xa741bf804b02ae 0x23a42f785f1104e)))) (q (q (q (w 0x179c26784cb098e 0x4cc07a85f30bd6 0x4c4042842f035e 0x441d88571015a) (w 0x95420b404b881e 0xf7400181630d92 0x15c4025836100de 0x16143ba40ad881e)) (q (w 0x2b605683bf0e72 0x1b8c001813f02c5 0x189a07ac06f07ba 0x55e312864116da) (w 0x58c21d8c9d0535 0xc14081f503f2 0x1a920c7c0350ae2 0x123404cc53b0132))) (q (q (w 0x23a20dfc18f0343 0x2c940e1c40d0152 0x6fc34a8707091a 0x63c01a80f5019a) (w 0x2b44868037037f 0x1232056c04b081e 0x2b605681c795be 0x72e67880291381)) (q (w 0x7664988029103d 0x244c35b81950029 0x10ec1408b3f02c6 0x2f841f488e9104e) (w 0x72c01a84db199a 0x441d88571077e 0xd60ec83990306 0x131c2f780290be1)))))) (q (q (q (q (q (w 0x103c01a85e70996 0xefc0b940358096 0x65601a80ad010a 0x2b20edc0351219) (w 0x63c0d080350222 0x103c025819503b6 0xd601a81c7006a 0x1cea025c0b10c4d)) (q (w 0x21bc35840ad90ee 0x2db439d40b18d2a 0xe1c1b1418f8d62 0x6564cb82750a1e) (w 0x68634a82950d61 0x107205dc0bb11d1 0x20a03ec07d058e 0x1cac1ee81290392))) (q (q (w 0x1232094c06f0006 0x1cac29d812903b2 0x17fa0edc7290e32 0x261405641dd9302) (w 0x103c0ed80ad8a12 0x67c31241df806a 0x33443b8640833f 0x103c0ed850903be)) (q (w 0x14ec06841df806a 0x1ce43ba87150ebe 0x1a6c04c80d083c7 0xda0f2c6950d22) (w 0x25420f4c90d032a 0x65408b809d075a 0xd40f281e90732 0xe6401b41958052)))) (q (q (q (w 0xa40f18195019a 0xde20781db03be 0x76c01b80cf0159 0x1c1a056c035081e) (w 0x243404c8a950386 0x266067826b091a 0x2a44a8835b08f1 0x2f844748117013a)) (q (w 0xa406780990732 0xdc056802903c6 0x190201bc40f03b6 0x21dc04cc6db027a) (w 0x8d2056c173010a 0x14ec0d28a6d01a2 0xa404cc1110132 0xde2078037015a))) (q (q (w 0xf420a82a50121 0x1c6438287230252 0x15c4037872907ba 0x1dd40b28714807b) (w 0x24639c87670c7e 0xdc0ef81cb0a79 0x2db429440ad881e 0x23c67c893d027e)) (q (w 0x10540018b25091a 0x14a407982d2819f 0xe6449e8b6d0f9a 0x33c00a848d19f2) (w 0x2b42b88361164a 0x103c0ef8415007a 0x4f449e403d806e 0x2c9401e848d0732))))) (q (q (q (q (w 0x123201bc03703be 0xd4293403d938e 0x55401b80ad8bd6 0x33e01b85e30bda) (w 0x17e42fb80351075 0x3442f74111806e 0x179c0888029022f 0x33e01b80cf15be)) (q (w 0x179a078c0f10139 0xdc66f85f10a3a 0x3d42074037819e 0x6bc0378037050a) (w 0x3d600a8162819f 0x24340fc82fb027d 0xa1420781630006 0x2432088c1af006e))) (q (q (w 0x2122094c0cf034e 0x2734306882f058e 0x1b2c39686950e76 0x12345928051039e) (w 0x10ec0678035121a 0xbc08881290ae2 0x2432028c037035e 0x6bc01b8051037e)) (q (w 0x23a40e6881280a3 0x4461408a3a819f 0x4a60288037050a 0x60401a8985040d) (w 0xfa45468cc482ab 0x4a40678155043e 0xf7406680510ae2 0xe0c41383e88253)))) (q (q (q (w 0x10ec2078183019e 0x15c4094802f0502 0x2c2094c051006e 0x1aca058c0cd080e) (w 0xf74066818d1816 0x4a4066804b0342 0x33e2025c03507ba 0x55649e852916da)) (q (w 0x2db435b41738052 0x5cc0cac913199a 0xf7409480b10096 0x36a025c03500a2) (w 0xda058c5710cfe 0x1fc08840db84da 0x36e008803701b6 0x14944138d091135))) (q (q (w 0x1b7c0a58127008a 0xc06d81470162 0xdc2b8840f0022 0x2af2022c04b00a2) (w 0x2cfc058c525036a 0x36c203820681b7 0x114037804b006a 0x36e01b8051081e)) (q (w 0x133c4de846f0295 0x14401b80db11d2 0x54c47440db881e 0x2c406d821f17c2) (w 0x14401b8045081e 0x2cfc21c40458096 0x10cc1b840db861e 0xd4451d82610242)))))))) (q (q (q (q (q (q (q (w 0x19741268421047a 0x136c48889770706 0x60c008802f0052 0x36c413843a8223) (w 0x4441f48be111d2 0xbc20781630306 0xdc2b8804b008a 0xa041fa404580a2)) (q (w 0xdc01a8631130a 0x342c514404b8c5e 0x133c47481ad150e 0x12c0d788070fae) (w 0x12e02280370c5a 0x12c0228805035d 0x1143df8a408097 0x12c02283990096))) (q (q (w 0x18b454a80d08097 0x11602580450c6e 0x1944025c10f0919 0xe7a028c1af008a) (w 0x2e5c28182490736 0x1944022405980b2 0x206419a87d681a3 0x36e058801103a2)) (q (w 0x6e36a801b1191 0x6c09e80db135d 0x69426384cf11d2 0x44099806b0086) (w 0x11401b805101a2 0x6c04c80448037 0x15742608c4c8037 0x2b42f640459632)))) (q (q (q (w 0x14600d84050036 0x23a423782ef1191 0xdc09984cf0be6 0x5942f880110bca) (w 0x242c2f785f90bb6 0x17ac01a85e70bd2 0x2b7c246801b00a2 0x131c0e340358036)) (q (w 0x179c01a80290be2 0x2b7c08b801b00a2 0x19aa00dc01b0bce 0x2740e180f30082) (w 0x232201ac1d500ca 0xde237804f102a 0x13c01b8d0b1831 0x1ab201bc01b0516))) (q (q (w 0x10606a86af01e2 0x2be201ac03500dd 0xa2400d40519256 0x26626a81b280cb) (w 0x210a026c0ff0099 0x111a04ec88b098e 0x2b600d827f0506 0x302a068c28b051d)) (q (w 0x6a078c6b10d5e 0x14c25340f38aea 0x15c4004801305ee 0x45e141801a821f) (w 0x10ba08ac2270229 0x1f5436041218762 0x1a52094c73b0d4a 0x4a20a3c69d02ca))))) (q (q (q (q (w 0x1a52094c6a50152 0x8b4056417383ba 0x24dc10d8278815b 0x68600d822d173a) (w 0x69e1e7829d085d 0xf3c276821b085d 0x7220d6c0110036 0x1bc1ee80830006)) (q (w 0x17d2041c1af081e 0x1dbc00d819d01ae 0x133c47483090266 0x4a420781af0e2e) (w 0x6bc38b84cf11d2 0x9fc2b440d78106 0x15c4413837f0253 0x155406c41b38036))) (q (q (w 0x1824650844b133e 0x133c0a584730f56 0x15c40d988e9019e 0x20c1c581af0022) (w 0x366207800301ae 0x200c3e587a5046d 0x23a40eb8019033a 0x36409389bd0042)) (q (w 0x103c0d785710006 0x36660f86a28033 0x6fe1c584831112 0x222406a813b0ba9) (w 0x10c40df81a1002a 0xe2c207848305f6 0x23a400c80d70106 0x17fa0e1c1af099e)))) (q (q (q (w 0xfac1f680f90246 0x10fc0b485a3117e 0x120c06c81bf0fee 0x3540e086be81b3) (w 0x68447985ba81f3 0x3e451e86a70d56 0x54c06c801501aa 0x1134041840f0386)) (q (w 0x23a400c80d7090e 0xda06bc1af099e 0x133c47480d7079e 0xde0d7840f0036) (w 0x11a423784250189 0x6bc20780370296 0x49c01a80a2806f 0x1a7c06a89bd11d2))) (q (q (w 0x20c20781af0266 0x2f0a00cc019006e 0x144408e40358006 0x33e455e8cf1036a) (w 0x103c00c80378162 0x9fc0064019835e 0x23a4413801b022e 0x33141f4857117c2)) (q (w 0x17fa051c1af0032 0xaec15e8841002a 0x1fc144800c8163 0x1adc07e80b11382) (w 0x23a441380a302a6 0xfa46668913198a 0x15c400c821f17c2 0x6bc20780110036)))))) (q (q (q (q (q (w 0x23a441380f2801b 0x270c2b88707099e 0x1ac200cc1af00f6 0x1a54607886f0152) (w 0x1c1c26788e90032 0x20c0d7800d1386 0x23a40d085d6801b 0x1c0c3b784cf0282)) (q (w 0x4cc38b812b0db6 0x264c08b82368033 0x6cc09389b70042 0x340d78133033a) (w 0x4a2010c40f0006 0x26f45bb85dd0506 0x6c01088e9099e 0x103c00681af0022))) (q (q (w 0x21e401a88e88043 0x6bc2078021023e 0xd605685cc8043 0xd426580ad16ed) (w 0x33144748141104e 0x845f083e91226 0x8600681af0ae2 0xd60ae81a10b75)) (q (w 0x1e6008807909e1 0x8b42ea832709ed 0x10c4012803500f2 0x84016848305f6) (w 0x4c40d380830716 0x504207801b0022 0xb640ae4079801a 0xc9c449407f869e)))) (q (q (q (w 0x50401a81a10baa 0x4409881a700fe 0xb40d780190036 0x103c041800d0042) (w 0xd4007810e806b 0xd6010807902a6 0x20c1c584831305 0x22544688ad680f3)) (q (w 0x1e40a986a7015e 0x120c01a86d90a22 0x64010802d0106 0x3409881a7035e) (w 0x103c2b8801b0022 0x15ec000848a8033 0x1b5452981ad00ba 0x6437c8039136e))) (q (q (w 0xb409880830266 0x103c0d7800d0042 0xeac10d81208003 0x1b7c0a5845f08e2) (w 0x103c00884cf137a 0xb406a8131035e 0x66041800d0042 0x644748001006d)) (q (w 0x20c1c581af081e 0x1adc07e80868003 0x333448988e902a6 0x410f8be107d2) (w 0x34010802d035e 0x1cc40d088e88003 0x270c38384cb099e 0x1b9c1288aa300f6))))) (q (q (q (q (w 0x6bc207800d0002 0x18ac5b6819e8003 0x23a432088070c4e 0x6bc000862d099e) (w 0x6613f801a801b 0x18943cb81ef02a5 0x3400c802d147a 0x18fc474837f0ad2)) (q (w 0x19043eb80db099e 0x1c440386310c5a 0x20c00088050c56 0x62b8840f035e) (w 0x372006c0f10d65 0x27242464021844a 0x22c16280e4806b 0xde000857101ce))) (q (q (w 0x1f4a01ccc9d0a29 0x2b202ec4510402 0x164400b40718b06 0x1c341138568802f) (w 0xa40088183011e 0x640ce8001081e 0xa40aa890c8033 0x23a203cc001081e)) (q (w 0x654486407f8422 0xa0c09f407980f2 0x6c00181f905f6 0x10ea001c40f0002) (w 0x15c408a82050456 0x20e20780110002 0x1bc24680a91649 0x103c0b1800301ea)))) (q (q (q (w 0x2aca045c0790002 0x3d4037848d17a2 0x420781630006 0x22e04588e900f2) (w 0x12d428781e10875 0xeac0968177070e 0x86c21783b104e2 0x444047836119e2)) (q (w 0x442b88029095a 0x6c0ad842d0306 0x58c00180f501aa 0x103c04581d900f2) (w 0xdc04140a38002 0xfa447481090107 0x58c00180a317c2 0x103c000808b0306))) (q (q (w 0x42cd407980f2 0x1e603c808b952a 0x9c400884af0595 0xf34000857106c2) (w 0x15a051c01b081e 0x103c00083f10a3e 0x10bc1ce809a8153 0x1c42e6409b8152)) (q (w 0x6448983e90282 0x1e426784cb11d2 0x4207890d0306 0xa451a81968033) (w 0x103c00081830022 0xfa403888e88153 0x645bb80a917c2 0x4486818300f2))))))) (q (q (q (q (q (q (w 0x6600d8287081e 0x116410582d71355 0x13c438683d7012e 0x10bc13c822d00b6) (w 0x24f410d816d00b7 0x6c2b88029095a 0x58c03c81310022 0x131c20780010306)) (q (w 0x32aa038c4cf11d2 0x81423480570a1e 0x15e217822d09e2 0x33340a080a30b9a) (w 0x23a4038891307d2 0x4c400884cf0996 0x6420f818300f2 0x243400081cb0ae2))) (q (q (w 0x16c4744071881e 0xa425688790436 0x4c4008801b0ae2 0x103c000818300f2) (w 0x23a4051805680b7 0x2ddc02d8be107d2 0x440e580710e2e 0x60c0b180790262)) (q (w 0x6420f840f121a 0xfa200cc5710002 0x136c51d8be100da 0x641e7802f0512) (w 0x6c2b8890d0306 0x6620780110002 0x12e20780010095 0x304c29d81410db5)))) (q (q (q (w 0x15e03c8aa3091a 0x14e453d80750071 0x42402b80210876 0xdc2b883610006) (w 0x64000840f02c6 0x10e404d40218096 0x4c400880370042 0x4207816300f2)) (q (w 0x1232010c04b0032 0x2a8c3b983150172 0x6400180f501aa 0x214207800102c6) (w 0xde421d403780f2 0x400d85710336 0xe603c8131081e 0xe4026839501c1))) (q (q (w 0x440518b37085e 0x103c1b080790262 0x282a01cc0010ae2 0x310418a84530172) (w 0xe424688471426 0x3d403c808501aa 0x40b180190006 0x844748037081e)) (q (w 0x39c04d40218096 0x4c420780110002 0xe45bb404d80f2 0x13421c8021024e) (w 0x103c0b180790096 0x23a2010c0190002 0x24c24e8159006e 0x10ec243844f0b0e))))) (q (q (q (q (w 0xbc29189690ae2 0x40b1801900ca 0x6c01083cf085e 0x103c03c81310022) (w 0x23da01bc53d0096 0x1b7c0938b770336 0x10bc21d83f1006e 0x841e7802f00ca)) (q (w 0x4c4008801b0ae2 0x4207816300f2 0x8b406380308043 0x6c014816d011e) (w 0x60c03c81310022 0x23a4263840f0002 0xd840268083099e 0x40c180030ae2))) (q (q (w 0xc626788e9081e 0x19408881151475 0x133c4748031005e 0x103c00081830006) (w 0x8b44d88ca08007 0x21e404788e900fa 0x1e409880110036 0xc620780010306)) (q (w 0x13401880290071 0xc620780010306 0x28ec0cd83f111ed 0xf3c0178065085e) (w 0xc36f8b770062 0x640108183085a 0x1e409880110036 0x22c000840f02c6)))) (q (q (q (w 0x6742fa81048003 0x4600085168007 0x1dd200cc1190919 0x6e36c86a3010e) (w 0x8606587030371 0x94409e81b90bd5 0xbe00086cb0dce 0xa018c18d0019)) (q (w 0x3f401880c90e8a 0xe26788e9001a 0xafc16083c3014d 0x14441f38aad186e) (w 0x191c35386bf0d82 0x158c268844d0d66 0x21ac0d58016801b 0x210415b82b500e6))) (q (q (w 0x198c3aa86a50476 0x133c2b1835507ce 0x21c34b401781fa 0x5e07e80170e8e) (w 0x1b32018c3e706a9 0x3407e8017013e 0x24342b1844d0006 0x83c22b80be8007)) (q (w 0x36116819d0506 0x3541f183590169 0xe2c07e800d005a 0x2141148651192a) (w 0x133c47485630006 0xf72001c001121a 0x1afc2f08b2b0fbe 0x6e44ce8600802f)))))) (q (q (q (q (q (w 0x205c35f86c1002e 0x83a00bc001033a 0x2c6a01bc19d0092 0x5c5a88037045a) (w 0x133c47482e90ae6 0x5e0008003121a 0x6e42f0827507b9 0x2a0201bc0010d56)) (q (w 0x144401b86011962 0x158c35386bf0d82 0x6a01bc003121a 0x61405e401b81fa) (w 0x59c15d80208073 0xe400a823b1082 0x180a00ac00101fa 0x28415e85e30372))) (q (q (w 0x54362868b0db6 0xc00b80370036 0x2a2435540158002 0x8b42158b1d07ca) (w 0x4c404282290702 0x133c4748003002a 0x33e2001c001121a 0x2cc008852916a2)) (q (w 0x1041ee401591d2 0xc00a86890d66 0x1a9200bc90d099e 0x6e2b186970062) (w 0x6c010c0fd13e1 0xc00a801701fa 0x92a00ac90d099e 0x243426380150052)))) (q (q (q (w 0x17402940158006 0x278410788170022 0x5e116819d0766 0x27b42ab80ab0ef5) (w 0x169c0198247071e 0x2a34183831f08e2 0x10ea00dc10d020e 0x6c19b84730912)) (q (w 0x222c0868107151a 0x68a00dc1310ca2 0xe0454f86f51296 0xb5400d80290602) (w 0xc00a81310452 0x243426788e9098e 0xbc45140038002 0xc365818f002b))) (q (q (w 0x1ab45b687168007 0x2d44474401b8d8e 0xc00d402983fe 0x210c0dc845e8037) (w 0xbe00081a50dbe 0x1aea001c0030036 0x1dba00dc6ad025e 0x2eb44748b5100aa)) (q (w 0x15435d40318906 0x21c38b40338d5a 0x1ec24640378d22 0x126001801a8083) (w 0x12401880290e2d 0x21c3b740318006 0xc400d80fd0d3e 0x3f401b812f0006))))) (q (q (q (q (w 0x10400180310036 0x1a00dc4830006 0x1e000801b0006 0x13da018c0550d59) (w 0x23a40288431084a 0xe2c0d784c30982 0x6c04284830006 0x120c0018041000e)) (q (w 0x13042128892806f 0xc60428031091a 0xb4018807b035d 0x120c0018007006e) (w 0x15436340078036 0xc630c848c8037 0x120c01880210d15 0x13f2010c6a70d96))) (q (q (w 0x1b5424182e90c32 0x1b6a018c0070006 0x214018802d05b2 0x1a9c36c86d50042) (w 0x1e00180070d96 0x424685171579 0x84008879c8043 0x175a001c003000e)) (q (w 0x15ca003c7170276 0x14447440218002 0x6e00d86d48063 0x23a201bc56d11d1) (w 0x1a044e04017802e 0x22435b8ccd0576 0x12600181af10da 0x430981b90bdd)))) (q (q (q (w 0x6e40de83dc8097 0x12401c80010e06 0x126378804a8073 0x1232025c00112d5) (w 0x120c00180391396 0xe429b848c8073 0x1afc5b68038809b 0x13400186b680a3)) (q (w 0xe601c80511752 0x13601c8c670919 0xe402680031225 0x1e74026c0110073) (w 0x14e000859280a3 0x145a028c0510919 0x1440018cd50072 0x4466540558002))) (q (q (w 0x2db4001803900a2 0x19841c2403980aa 0xe435386cb009a 0x132c02440398006) (w 0x4f409b8cc5005e 0x21b400c8038809b 0x6601c81450006 0x643e1804d0919)) (q (w 0x64c00cc0390006 0x6600180191226 0xe6144828b0ab9 0x1ac436080ef0d11) (w 0x1c242608742809b 0x15613186ac80a3 0x4474851710f1 0x16e0c68a6480af))))))))) (q (q (q (q (q (q (q (w 0x109a02ec6fb0bf1 0x421540658002 0x1c600086d680db 0x20ca039c0011235) (w 0x409c40758002 0x1f600081b880f3 0x157a041c00101a5 0x42b740858002)) (q (w 0x22e0008b1c810f 0x1a82047c00103f5 0x411440938002 0x21403a805e8003) (w 0x754474405f811e 0x25e10788e880eb 0x23a204dc22b11d1 0x74c474409f842a))) (q (q (w 0x28e0ce88e88143 0x23a2053ca8711d1 0x298c47440a99356 0x2b640188e88157) (w 0x23a2057c7b711d1 0x2abc47440b183de 0x2e63cc88e8816b 0x23a205ec16f11d1)) (q (w 0x2dc47440bf87fe 0x3162ad88e8816f 0x23a2063c11b11d1 0x7dc47440c98322) (w 0x7600e88e88197 0x23a2049c09311d1 0x122c474404f809e 0x33e0fe80ce81a7)))) (q (q (q (w 0x15a00fc01f11d1 0x34474405783fa 0xaec1ea8630801b 0x640ab40d78c82) (w 0x36e35b890c81b3 0x201453288bb1999 0x36c11d8a7d091a 0x179a06dc0110f86)) (q (w 0x124265860900fa 0x189406b863e8093 0x35e06d80030c4e 0x36c06b80030f7d) (w 0x1a9c01286ca8007 0x3442f0402581b6 0x1ac4037838b07fa 0x346001826b0d66))) (q (q (w 0x13202ec05d0e8d 0x264005404d80aa 0x1f6c3eb808d00ee 0x1403d80510102) (w 0x2e135804d0f86 0x1443ed81450fad 0xb32002c00b000a 0xb32026c6330f0a)) (q (w 0x1584365405187ce 0xe402e8b6d0d9a 0x1413580d100de 0x194202ec0db0006) (w 0x36c002805d0072 0x22bc5ec405d8006 0x49401283ef091a 0xa3407680eb00de))))) (q (q (q (q (w 0x11f454882230762 0x3a40db822f03e2 0x12c46858503053e 0x2c32e846f1a12) (w 0x36c00187c304d6 0x2e02e817b0302 0x88a012c7c30035 0x534548812501d6)) (q (w 0x8bc0f8847d0286 0x34246858503053e 0x4c4002865d08de 0x36c001805d0016) (w 0x2e3e18032800b 0x123404088bb0fad 0x1f0c005823b0082 0xcec324400b804a))) (q (q (w 0x125c0b880230076 0x2d40d881a902c2 0x342c550855d0072 0x1f0c3568aed009e) (w 0xec19d8174804b 0x58424b81710046 0xe405a81b10352 0xac6858aa1008a)) (q (w 0xe042a18025009e 0x99411183a500ca 0xcd419180850a9a 0x2c237865d000a) (w 0x18b2011c0db0006 0x8c24684cf019e 0xc8c04240238f86 0x2c32e846f066a)))) (q (q (q (w 0xc00280230262 0x93c001c01101b6 0x17a002c003157a 0x62c045400b8c56) (w 0xc06140238702 0xce03e8134804b 0x644868003100d 0x14a402889c28073)) (q (w 0xc67c893d0c1e 0xe44868025000a 0xee4868003013a 0x1b2020c11f0825) (w 0x8cc10b8977076e 0x1041c1824d09f2 0xec67c893d0a52 0x243401c859d08de))) (q (q (w 0xc00284d1004a 0x1614386508007 0x9600189451219 0x941e882410069) (w 0x3314014807a806b 0x243404080550fae 0x960088025006a 0x9601289bd1219)) (q (w 0x960128abd1219 0x18aa014c1510c7d 0x66401440358032 0x1efa014c0190c6e) (w 0x151c31287d70056 0x18ec01480190fae 0xa1c0a440298032 0xa1c035402b8106)))))) (q (q (q (q (q (w 0xc012802d0052 0x16002802c8073 0xac0148003004a 0xb401481310072) (w 0x62014c003004a 0xb43158043050e 0x960148003004a 0x7e03c8093003d)) (q (w 0x7c319815f010d 0xa601987a6803f 0x188c31f8025003e 0x7e06c80030032) (w 0x94328802300d5 0x3400b402b8262 0xac00f8029004a 0xc00c8623004a))) (q (q (w 0x664576400d81b2 0x3600c800d0c5a 0x29940448a8907b9 0xfa435b886d0022) (w 0x26041ee4017921a 0x1240088ccd14ca 0x9400b890d07d2 0x33402d401181c6)) (q (w 0xf7448686b7012a 0x20141af40118022 0x2bda008c7c30022 0xa142948017803a) (w 0x243405782810146 0x9423780030d12 0xc059868a8033 0xa1400b811e803f)))) (q (q (q (w 0x44c05782810146 0x11bc0018019003e 0x33c4864017804a 0x66008800d002e) (w 0x26c19e82810ab9 0x9400181b7009e 0x1a0c0518096803f 0x232440a810d138e)) (q (w 0x11bc001890d003e 0x15c486401f804a 0x440068019003e 0x1f0c57680168033) (w 0x64316800d0022 0x29c3418096802f 0x7e14087bf0146 0x2a6c46483810099))) (q (q (w 0x714320821d0b66 0x5c4d78281003e 0x188c31286270c5a 0x9400180110032) (w 0x8c0c34011801a 0xbc00081310f86 0x5e48480250022 0x5e00b88051219)) (q (w 0x3400180050021 0x21419a829c800b 0x4c4209811f000a 0x5c006846f0022) (w 0x40054005804a 0x609880250f4e 0xa0402c82830ab9 0x23c4218651030e))))) (q (q (q (q (w 0xb4000800505aa 0x343e180110262 0x1a2000c0250006 0x3c00980090996) (w 0xe00086f10dbe 0x4001865d0069 0xe1628001804a 0x2002c54f0001)) (q (w 0x404000400980ea 0x3615380008017 0x2007c0ff0001 0xa8400040118552) (w 0x5e0dd80008027 0x200cc0a10001 0xb1c000401f8546 0xa60388000804b))) (q (q (w 0x2015c0730001 0x2c4000402d8156 0xe66218000806b 0x201dc43d0001) (w 0x2f400040438172 0x1265da8000808b 0x2026c0b70001 0x324000404f954a)) (q (w 0x1564ed800080a3 0x202bc0cb0001 0x19c000405981a6 0x17605d800080b7) (w 0xb2000c1790001 0x82016c00510c2 0x9401a400d801a 0x8c019806a80bf)))) (q (q (q (w 0xfa429e40238262 0x1142c540338056 0x94001855680cb 0x19400f802080cf) (w 0x5ac12280fa803f 0x1bc29f8239091a 0xcc06384850312 0xac08f801f00ca)) (q (w 0x3194340401f8052 0x1960be86db0d9a 0x1232034c09b18c5 0x51c348406b99e2) (w 0x594363406d8d4a 0x1c631386d30d96 0x302003c0070c81 0x4b41ba823300c2))) (q (q (w 0xfd4025800700e2 0x1e0bf807d0436 0x294408851d0bb1 0x11a4048800704ae) (w 0xfc009810b1232 0xcc034850d0042 0x47c00c8017003e 0x52003c0090a7e)) (q (w 0x134017804702ca 0x4e011888b0f4e 0x1e00f8009000e 0x12c4251814f00c9) (w 0x37c0628001003a 0x11402180550566 0x2fc002805100ba 0x60038033003e))))))) (q (q (q (q (w 0x35404f8cb308d5 0x9403380390006 0x3dc36540038092 0x5606a817d0c06) (w 0x5600a81730d49 0x21442fd83ed1559 0x6631386310c82 0xc00c80150121)) (q (w 0x2fc00882b300de 0x14fc0038033003e 0x20bc03640038002 0x18c44288bf2800f) (w 0xc11c806f000e 0x7c00080130002 0xe00680018052 0xf40378669146d))) (q (q (w 0x14fc001807f00c6 0x2adc03540078056 0x85c29f803d04ae 0xea003c02b000e) (w 0x2a402c888300be 0xcc007800b005a 0x14dc00d4005800a 0x134081812b026e)) (q (w 0xc0008005026a 0x1e9a002c58b000e 0x3c054400b8046 0x8c005814f0316) (w 0xc0008007000a 0x16c01040018052 0xe01980010062 0xdc0278027148d)))) (q (q (w 0x2400b811f08c2 0x1601980010146 0x118427384e30259 0x62c0db800b006a) (w 0x14056809700ae 0x400180a30166 0x19ca000c0290066 0xe01484830056)) (q (w 0xc014802b0081 0x79a000c0330002 0xa4000802b10f2 0x131c029848c8003) (w 0x436f802b0dea 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h59 h79 h92 h95 h96 h103 h107 h109 h119 h123 h126 h128 h136
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2576435 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1153 u151 151),(R u63 Z2392 63),Z3945⟩,⟨Z353,(R u92 Z1424 92),Z2696,Z4030⟩,⟨Z652,(R u98 Z1731 98),Z2948,(R Z4101 u126 126)⟩,⟨(R u82 Z910 82),Z2057,(R u63 Z3271 63),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1192,Z2468,(R Z3963 u79 79)⟩,⟨(R u1 Z423 1),Z1482,(R Z2748 u119 119),Z4047⟩,⟨Z721,(R u98 Z1828 98),Z3071,(R Z4118 u107 107)⟩,⟨Z963,(R u98 Z2160 98),Z3756,Z963⟩⟩,⟨⟨(R u65 Z227 65),Z1264,(R u34 (R u18 Z2557 18) 34),(R (R Z3980 u79 79) u126 126)⟩,⟨Z504,Z1515,(R u63 Z2814 63),(R Z4064 u126 126)⟩,⟨Z785,(R u98 Z1936 98),(R u63 Z3136 63),Z4136⟩,⟨(R u82 Z1012 82),Z2235,Z3905,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u92 (R u82 Z1325 82) 92),(R (R Z2642 u119 119) u123 123),Z4014⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1628 u28 28) u160 160),Z2897,(R Z4081 u107 107)⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1982 u167 167),(R u63 Z3236 63),(R Z4157 u126 126)⟩,⟨Z1074,(R Z2300 u173 173),Z3924,Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1158,(R u63 Z2399 63),(R Z3949 u103 103)⟩,⟨Z386,(R u92 Z1436 92),Z2703,Z4034⟩,⟨Z700,(R u98 Z1737 98),(R Z2961 u123 123),(R Z4105 u103 103)⟩,⟨Z917,Z2070,Z3317,Z917⟩⟩,⟨⟨(R u65 Z130 65),Z1214,(R Z2484 u128 128),(R Z3967 u79 79)⟩,⟨(R u65 Z446 65),(R Z1494 u95 95),Z2753,Z4051⟩,⟨(R Z747 u143 143),(R u98 Z1839 98),(R (R (R Z3096 u28 28) u59 59) u188 188),(R Z4122 u107 107)⟩,⟨Z970,(R (R Z2191 u59 59) u171 171),Z3854,Z970⟩⟩,⟨⟨(R u65 Z237 65),Z1271,(R u98 (R u82 Z2586 82) 98),Z3986⟩,⟨Z512,(R (R Z1548 u96 96) u126 126),(R u63 Z2821 63),(R (R Z4068 u96 96) u107 107)⟩,⟨Z789,(R u98 Z1943 98),(R u63 Z3140 63),Z4142⟩,⟨Z1052,Z2265,Z3909,Z1052⟩⟩,⟨⟨Z309,(R u82 Z1332 82),Z2647,Z4018⟩,⟨Z606,(R (R Z1632 u28 28) u160 160),(R (R Z2906 u119 119) u128 128),Z4085⟩,⟨(R u18 (R u1 Z840 1) 18),Z2013,(R u63 Z3244 63),(R Z4161 u126 126)⟩,⟨(R u82 Z1107 82),Z2333,(R Z3929 u107 107),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1179 u95 95) u119 119),Z2435,Z3954⟩,⟨Z400,(R (R u92 Z1446 92) u96 96),(R Z2726 u181 181),(R Z4038 u103 103)⟩,⟨Z705,(R u98 (R Z1745 u66 66) 98),Z2966,(R Z4110 u103 103)⟩,⟨Z949,(R (R Z2116 u107 107) u109 109),Z3489,Z949⟩⟩,⟨⟨Z184,Z1227,Z2488,(R (R Z3971 u79 79) u109 109)⟩,⟨(R u65 Z452 65),(R Z1499 u95 95),Z2783,(R Z4055 u109 109)⟩,⟨Z777,Z1860,(R u92 Z3117 92),(R Z4127 u109 109)⟩,⟨(R u92 (R u82 Z998 82) 92),Z2223,Z3896,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨Z275,Z1280,(R (R Z2616 u59 59) u179 179),(R Z3995 u107 107)⟩,⟨Z524,(R u63 Z1562 63),Z2859,(R Z4073 u96 96)⟩,⟨Z794,(R u98 Z1950 98),(R (R Z3175 u109 109) u126 126),Z4148⟩,⟨Z1059,Z2269,Z3914,Z1059⟩⟩,⟨⟨Z317,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2679,(R Z4022 u103 103)⟩,⟨Z613,(R u34 (R u1 Z1668 1) 34),(R (R Z2910 u119 119) u128 128),Z4092⟩,⟨(R u82 (R u65 Z866 65) 82),Z2021,(R u127 Z3255 127),Z4165⟩,⟨(R u82 Z1114 82),Z2368,Z3935,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1184,(R Z2460 u176 176),Z3958⟩,⟨Z404,(R Z1471 u157 157),Z2735,Z4043⟩,⟨Z717,(R (R Z1794 u103 103) u107 107),Z3007,(R (R Z4114 u107 107) u109 109)⟩,⟨Z953,(R u98 Z2152 98),Z3632,Z953⟩⟩,⟨⟨(R Z191 u66 66),Z1235,Z2537,(R Z3976 u79 79)⟩,⟨Z491,Z1503,(R Z2804 u126 126),Z4060⟩,⟨Z781,(R (R Z1900 u103 103) u109 109),(R u63 Z3126 63),(R Z4131 u109 109)⟩,⟨(R u82 Z1008 82),Z2230,Z3901,(R u82 Z1008 82)⟩⟩,⟨⟨Z287,(R u92 (R u82 Z1316 82) 92),Z2624,Z4008⟩,⟨Z546,(R u63 Z1569 63),(R Z2880 u184 184),(R Z4077 u96 96)⟩,⟨Z814,Z1974,(R Z3200 u190 190),Z4153⟩,⟨Z1069,Z2293,Z3918,Z1069⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u92 Z1375 92),Z2690,Z4026⟩,⟨Z628,(R u98 (R u65 Z1694 65) 98),(R (R Z2934 u59 59) u185 185),Z4096⟩,⟨(R u82 Z903 82),Z2053,(R u63 Z3267 63),(R u82 Z903 82)⟩,⟨(R u82 Z1121 82),Z2382,(R Z3939 u126 126),(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1154 u151 151),(R u63 Z2394 63),(R Z3946 u96 96)⟩,⟨Z380,(R u92 Z1428 92),Z2697,Z4031⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1732 98),Z2958,(R Z4102 u126 126)⟩,⟨(R u82 Z912 82),(R Z2059 u103 103),(R u63 Z3272 63),(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1202,Z2470,(R Z3964 u79 79)⟩,⟨(R u65 Z437 65),Z1491,(R Z2749 u119 119),Z4048⟩,⟨Z722,(R u98 Z1836 98),(R (R Z3092 u59 59) u188 188),(R Z4119 u107 107)⟩,⟨Z964,(R u98 Z2161 98),Z3773,Z964⟩⟩,⟨⟨(R u65 Z231 65),Z1265,(R u34 (R u18 Z2560 18) 34),Z3982⟩,⟨(R Z506 u66 66),Z1516,(R u63 Z2815 63),(R Z4065 u96 96)⟩,⟨Z786,(R u98 Z1937 98),(R u63 Z3137 63),Z4137⟩,⟨Z1023,Z2240,(R Z3906 u103 103),Z1023⟩⟩,⟨⟨Z300,(R u92 (R u82 Z1328 82) 92),(R Z2643 u119 119),(R Z4015 u126 126)⟩,⟨Z565,(R (R Z1629 u28 28) u160 160),Z2898,(R Z4082 u107 107)⟩,⟨(R (R Z826 u79 79) u96 96),(R Z1983 u167 167),(R u63 Z3238 63),Z4158⟩,⟨Z1075,(R Z2302 u173 173),(R Z3925 u96 96),Z1075⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1167,(R u63 Z2401 63),(R Z3950 u107 107)⟩,⟨Z389,(R u92 Z1440 92),(R Z2721 u181 181),(R Z4035 u96 96)⟩,⟨Z701,(R u98 Z1739 98),(R Z2962 u123 123),(R Z4107 u103 103)⟩,⟨Z935,Z2076,Z3318,Z935⟩⟩,⟨⟨Z139,Z1215,(R Z2485 u128 128),(R Z3968 u79 79)⟩,⟨(R u65 Z447 65),(R Z1495 u95 95),Z2755,Z4052⟩,⟨(R Z748 u143 143),(R u98 Z1841 98),Z3111,(R (R Z4123 u107 107) u126 126)⟩,⟨(R u18 Z971 18),(R (R Z2193 u59 59) u171 171),Z3866,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1273,(R u98 (R u82 Z2587 82) 98),(R Z3988 u96 96)⟩,⟨Z518,(R (R Z1552 u96 96) u126 126),(R u63 Z2823 63),(R (R Z4069 u96 96) u109 109)⟩,⟨Z791,(R u98 Z1944 98),(R u127 Z3161 127),Z4144⟩,⟨Z1053,Z2266,Z3911,Z1053⟩⟩,⟨⟨Z310,Z1341,Z2652,(R Z4019 u96 96)⟩,⟨(R u92 Z607 92),Z1659,(R (R Z2907 u119 119) u128 128),Z4086⟩,⟨(R u82 (R u65 Z859 65) 82),Z2016,(R u63 Z3245 63),Z4162⟩,⟨(R u82 Z1108 82),Z2337,(R Z3930 u109 109),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1180 u95 95) u119 119),(R Z2456 u176 176),Z3955⟩,⟨Z401,Z1447,Z2731,(R Z4039 u107 107)⟩,⟨Z706,Z1746,Z2994,(R Z4111 u103 103)⟩,⟨Z950,(R u98 Z2145 98),Z3498,Z950⟩⟩,⟨⟨Z185,(R Z1229 u96 96),Z2499,(R Z3972 u79 79)⟩,⟨Z455,Z1500,Z2789,Z4056⟩,⟨Z778,Z1866,(R (R Z3118 u123 123) u128 128),(R Z4128 u109 109)⟩,⟨(R u82 Z999 82),Z2226,(R Z3897 u79 79),(R u82 Z999 82)⟩⟩,⟨⟨Z276,Z1282,(R (R Z2619 u59 59) u179 179),(R Z3996 u107 107)⟩,⟨Z529,(R u63 Z1563 63),Z2862,(R Z4074 u96 96)⟩,⟨Z795,Z1955,Z3183,Z4150⟩,⟨Z1063,(R Z2271 u107 107),Z3915,Z1063⟩⟩,⟨⟨Z320,(R (R Z1367 u59 59) u155 155),Z2680,(R Z4023 u107 107)⟩,⟨Z618,(R u34 (R u1 Z1669 1) 34),(R Z2911 u128 128),Z4093⟩,⟨(R u18 (R Z900 u2 2) 18),Z2031,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R Z4166 u126 126)⟩,⟨(R u82 Z1115 82),Z2370,Z3936,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1187,Z2462,Z3959⟩,⟨Z405,(R Z1473 u157 157),Z2736,Z4044⟩,⟨Z718,(R (R Z1798 u103 103) u107 107),(R Z3013 u126 126),(R Z4115 u107 107)⟩,⟨Z960,(R u98 Z2154 98),Z3635,Z960⟩⟩,⟨⟨(R u65 Z221 65),Z1248,Z2538,(R Z3977 u79 79)⟩,⟨Z495,Z1504,(R Z2805 u126 126),Z4061⟩,⟨Z782,(R (R Z1904 u103 103) u109 109),(R u63 Z3127 63),(R (R Z4132 u109 109) u126 126)⟩,⟨(R u82 Z1009 82),Z2231,Z3902,(R u82 Z1009 82)⟩⟩,⟨⟨Z288,(R u82 Z1319 82),Z2630,Z4009⟩,⟨(R (R Z560 u79 79) u107 107),(R u63 Z1571 63),(R Z2881 u184 184),(R (R Z4078 u96 96) u126 126)⟩,⟨Z816,Z1977,(R Z3201 u190 190),Z4154⟩,⟨Z1070,Z2296,(R Z3919 u79 79),Z1070⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1381,Z2691,Z4027⟩,⟨Z633,(R u98 (R u65 Z1695 65) 98),(R (R Z2935 u59 59) u185 185),Z4098⟩,⟨(R u82 Z906 82),Z2054,(R u63 Z3268 63),(R u82 Z906 82)⟩,⟨Z1126,(R u63 Z2385 63),(R Z3940 u79 79),Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1155 u151 151),(R u63 Z2396 63),Z3947⟩,⟨Z382,(R u92 Z1429 92),Z2699,Z4032⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1735 98),(R Z2959 u123 123),(R (R Z4103 u103 103) u107 107)⟩,⟨(R u82 Z914 82),(R Z2060 u103 103),(R u63 Z3273 63),(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1211,Z2472,(R Z3965 u79 79)⟩,⟨(R u65 Z441 65),Z1492,(R Z2750 u119 119),(R Z4049 u126 126)⟩,⟨Z723,(R u98 Z1837 98),(R (R (R Z3093 u28 28) u59 59) u188 188),(R Z4120 u107 107)⟩,⟨Z966,(R u98 Z2163 98),Z3794,Z966⟩⟩,⟨⟨(R u65 Z232 65),Z1267,(R u98 (R u82 Z2577 82) 98),Z3984⟩,⟨(R Z509 u66 66),Z1532,(R u63 Z2817 63),(R Z4066 u96 96)⟩,⟨Z787,(R u98 Z1938 98),(R u63 Z3138 63),Z4138⟩,⟨Z1038,Z2261,(R Z3907 u107 107),Z1038⟩⟩,⟨⟨Z305,(R u92 (R u82 Z1329 82) 92),(R (R Z2645 u119 119) u123 123),(R Z4016 u126 126)⟩,⟨Z593,(R Z1630 u160 160),Z2901,(R Z4083 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1984 u167 167),(R u63 Z3239 63),Z4159⟩,⟨(R u18 Z1094 18),Z2329,Z3927,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1176 u95 95),(R u63 Z2402 63),(R Z3951 u109 109)⟩,⟨Z392,(R (R u92 Z1441 92) u96 96),(R Z2722 u181 181),Z4036⟩,⟨Z702,(R u98 Z1740 98),(R Z2964 u123 123),(R Z4108 u103 103)⟩,⟨Z940,Z2100,Z3327,Z940⟩⟩,⟨⟨Z172,Z1218,(R Z2486 u128 128),(R (R Z3969 u79 79) u103 103)⟩,⟨(R u65 Z449 65),(R Z1496 u95 95),Z2776,(R Z4053 u103 103)⟩,⟨(R Z749 u143 143),Z1850,(R u92 Z3112 92),(R Z4124 u109 109)⟩,⟨(R u18 Z983 18),(R (R Z2195 u59 59) u171 171),Z3868,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1274,Z2594,Z3992⟩,⟨Z519,(R u63 Z1557 63),(R u63 Z2824 63),(R Z4070 u96 96)⟩,⟨Z792,(R u98 Z1948 98),(R u127 Z3163 127),Z4145⟩,⟨Z1057,Z2267,Z3912,Z1057⟩⟩,⟨⟨Z314,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2670,Z4020⟩,⟨(R u92 Z610 92),(R u34 (R u1 Z1663 1) 34),(R Z2908 u119 119),Z4090⟩,⟨(R u82 (R u65 Z862 65) 82),Z2019,(R u63 Z3246 63),Z4163⟩,⟨(R u82 Z1109 82),Z2339,Z3931,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1181 u95 95) u119 119),(R Z2458 u176 176),Z3956⟩,⟨Z402,Z1453,Z2732,(R Z4040 u109 109)⟩,⟨Z715,Z1763,Z2995,(R Z4112 u103 103)⟩,⟨Z951,(R u98 Z2148 98),Z3553,Z951⟩⟩,⟨⟨Z186,(R Z1230 u96 96),Z2511,(R Z3974 u79 79)⟩,⟨Z486,Z1501,Z2795,Z4058⟩,⟨Z779,Z1875,Z3124,(R Z4129 u109 109)⟩,⟨(R u82 Z1000 82),Z2227,Z3899,(R u82 Z1000 82)⟩⟩,⟨⟨Z281,Z1285,(R (R Z2620 u59 59) u179 179),(R Z3998 u109 109)⟩,⟨Z531,(R u63 Z1566 63),Z2863,(R Z4075 u96 96)⟩,⟨Z796,Z1961,(R Z3198 u190 190),(R Z4151 u126 126)⟩,⟨Z1064,Z2283,Z3916,Z1064⟩⟩,⟨⟨Z329,(R u92 Z1369 92),Z2681,(R Z4024 u109 109)⟩,⟨Z621,(R u98 (R u65 Z1689 65) 98),Z2912,Z4094⟩,⟨(R u82 Z901 82),Z2051,(R u63 Z3265 63),(R Z4167 u126 126)⟩,⟨(R u82 Z1119 82),(R (R Z2376 u109 109) u126 126),Z3937,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1190,Z2463,(R Z3960 u126 126)⟩,⟨Z406,Z1479,Z2744,Z4045⟩,⟨Z719,(R u98 Z1826 98),(R Z3016 u126 126),(R Z4116 u107 107)⟩,⟨Z961,(R u98 Z2157 98),Z3639,Z961⟩⟩,⟨⟨(R u65 Z225 65),Z1260,Z2539,(R Z3978 u79 79)⟩,⟨Z497,Z1510,(R u63 Z2808 63),Z4062⟩,⟨Z783,(R u34 Z1911 34),(R u63 Z3128 63),Z4134⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2232,(R Z3903 u96 96),(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨Z293,(R u82 Z1322 82),Z2636,Z4010⟩,⟨(R (R Z561 u79 79) u107 107),(R u63 Z1572 63),(R Z2883 u184 184),(R Z4079 u103 103)⟩,⟨Z818,(R Z1979 u167 167),(R u63 Z3232 63),Z4155⟩,⟨Z1071,(R Z2297 u173 173),Z3922,Z1071⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z1393 u95 95) u123 123),Z2692,Z4028⟩,⟨Z634,(R u34 (R Z1729 u2 2) 34),(R (R Z2938 u59 59) u185 185),Z4099⟩,⟨(R u82 Z907 82),Z2055,(R u63 Z3269 63),(R u82 Z907 82)⟩,⟨Z1129,(R u63 Z2388 63),Z3943,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1156,(R u63 Z2398 63),Z3948⟩,⟨Z383,(R u92 Z1430 92),Z2700,(R Z4033 u126 126)⟩,⟨Z671,(R u98 Z1736 98),(R Z2960 u123 123),(R (R Z4104 u103 103) u109 109)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2064,(R u63 Z3274 63),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1212,(R Z2482 u128 128),(R (R Z3966 u79 79) u96 96)⟩,⟨(R u65 Z443 65),Z1493,(R Z2752 u119 119),(R Z4050 u96 96)⟩,⟨Z736,(R u98 Z1838 98),(R (R (R Z3094 u28 28) u59 59) u188 188),(R Z4121 u107 107)⟩,⟨Z967,Z2166,Z3813,Z967⟩⟩,⟨⟨(R u65 Z233 65),Z1268,(R u98 (R u82 Z2583 82) 98),Z3985⟩,⟨(R Z510 u66 66),Z1534,(R u63 Z2820 63),(R (R Z4067 u96 96) u103 103)⟩,⟨Z788,(R u98 Z1942 98),(R u63 Z3139 63),(R Z4140 u126 126)⟩,⟨Z1051,Z2262,(R Z3908 u109 109),Z1051⟩⟩,⟨⟨Z308,(R u82 Z1331 82),(R (R Z2646 u119 119) u123 123),Z4017⟩,⟨(R u92 Z594 92),(R (R Z1631 u28 28) u160 160),Z2904,(R Z4084 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,(R u63 Z3240 63),Z4160⟩,⟨(R u82 Z1103 82),Z2332,(R Z3928 u103 103),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1177 u95 95) u119 119),(R (R (R (R Z2430 u79 79) u103 103) u107 107) u109 109),Z3952⟩,⟨Z395,(R (R u92 Z1442 92) u96 96),(R Z2724 u181 181),Z4037⟩,⟨Z704,(R u98 Z1742 98),Z2965,(R Z4109 u103 103)⟩,⟨Z948,(R (R Z2112 u107 107) u109 109),Z3488,Z948⟩⟩,⟨⟨Z173,Z1224,(R Z2487 u128 128),(R (R Z3970 u79 79) u107 107)⟩,⟨(R u65 Z450 65),(R Z1497 u95 95),Z2782,(R Z4054 u107 107)⟩,⟨(R Z750 u143 143),Z1852,(R u92 Z3113 92),(R Z4126 u109 109)⟩,⟨(R u82 Z997 82),(R (R Z2196 u59 59) u171 171),Z3895,(R u82 Z997 82)⟩⟩,⟨⟨Z244,Z1277,(R (R Z2615 u59 59) u179 179),(R Z3994 u103 103)⟩,⟨Z522,(R u63 Z1560 63),(R u63 Z2826 63),(R Z4072 u96 96)⟩,⟨Z793,(R u98 Z1949 98),(R u127 Z3165 127),Z4146⟩,⟨Z1058,Z2268,Z3913,Z1058⟩⟩,⟨⟨Z315,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2678,Z4021⟩,⟨(R u92 Z611 92),(R u34 (R u1 Z1666 1) 34),(R (R Z2909 u119 119) u128 128),Z4091⟩,⟨(R u82 (R u65 Z864 65) 82),Z2020,(R (R u63 (R Z3247 u59 59) 63) u191 191),(R Z4164 u126 126)⟩,⟨(R u82 Z1113 82),Z2345,Z3934,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1182,(R Z2459 u176 176),Z3957⟩,⟨Z403,(R Z1470 u157 157),Z2733,Z4041⟩,⟨Z716,Z1782,Z3001,(R (R Z4113 u103 103) u126 126)⟩,⟨Z952,(R u98 Z2151 98),Z3613,Z952⟩⟩,⟨⟨(R Z190 u66 66),(R Z1234 u96 96),Z2525,(R Z3975 u79 79)⟩,⟨Z489,Z1502,(R Z2801 u126 126),Z4059⟩,⟨Z780,Z1888,(R u63 Z3125 63),(R Z4130 u109 109)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2229,Z3900,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨Z283,Z1286,Z2623,Z4006⟩,⟨Z541,(R u63 Z1568 63),Z2869,(R Z4076 u96 96)⟩,⟨Z797,Z1968,(R Z3199 u190 190),(R Z4152 u126 126)⟩,⟨Z1065,Z2286,(R Z3917 u126 126),Z1065⟩⟩,⟨⟨Z332,(R u92 Z1370 92),Z2682,Z4025⟩,⟨Z622,(R u98 (R u65 Z1692 65) 98),(R (R Z2933 u59 59) u185 185),Z4095⟩,⟨(R u82 Z902 82),Z2052,(R u63 Z3266 63),(R u82 Z902 82)⟩,⟨(R u82 Z1120 82),(R (R Z2380 u109 109) u126 126),Z3938,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1191,Z2466,(R Z3962 u79 79)⟩,⟨(R u1 Z421 1),Z1481,(R Z2747 u119 119),Z4046⟩,⟨Z720,(R u98 Z1827 98),(R Z3017 u126 126),(R Z4117 u107 107)⟩,⟨Z962,(R u98 Z2158 98),Z3670,Z962⟩⟩,⟨⟨(R u65 Z226 65),Z1262,(R u34 (R u18 Z2551 18) 34),(R Z3979 u79 79)⟩,⟨Z498,Z1513,(R u63 Z2811 63),Z4063⟩,⟨Z784,(R u98 Z1932 98),(R u63 Z3135 63),Z4135⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2233,Z3904,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1323 82),(R (R Z2641 u119 119) u123 123),Z4012⟩,⟨(R (R Z563 u79 79) u107 107),(R u63 Z1573 63),(R Z2884 u184 184),(R Z4080 u103 103)⟩,⟨Z821,(R Z1981 u167 167),(R u63 Z3234 63),Z4156⟩,⟨Z1072,(R Z2299 u173 173),Z3923,Z1072⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u92 Z1423 92),Z2693,Z4029⟩,⟨Z650,(R u98 Z1730 98),Z2947,Z4100⟩,⟨(R u82 Z909 82),Z2056,(R u63 Z3270 63),(R u82 Z909 82)⟩,⟨Z1139,(R u63 Z2390 63),Z3944,Z1139⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
