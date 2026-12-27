import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2404215 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 35737416622097) (lf 4722803383716721328160) (lf 11678277678)) (node (lf 114910844690577) (lf 102816351084699) (lf 7449927727) (lf 15435874368)) (node (lf 121506840682651) (lf 15638012041) (lf 8255135803) (lf 121506840682651)) (node (lf 127005875314855) (lf 14564368595) (lf 83572547584016) (lf 127005875314855))) (node (node (lf 10134610055) (lf 92487031319405306755432466) (lf 1876195) (lf 16241680498)) (node (lf 14161436819) (lf 4362592311) (lf 1085497268139327664) (lf 15033172058)) (node (lf 18144022470673) (lf 14832738445) (lf 1007711) (lf 18144022470673)) (node (lf 15637815465) (lf 6510288981) (lf 9664692240) (lf 15637815465))) (node (node (lf 10403029131) (lf 1482931) (lf 136905372803303) (lf 11677958190)) (node (lf 100065759912082) (lf 680003) (lf 136905641320661) (lf 16108003440)) (node (lf 53330676293649) (lf 1712209) (lf 8658034753) (lf 53330676293649)) (node (lf 3288703019) (lf 51133398278171) (lf 10201563160) (lf 3288703019))) (node (node (lf 918828892453707914) (lf 16711606453) (lf 16846184619) (lf 13087752250)) (node (lf 50029859676187) (lf 1026937276964864194) (lf 2039929) (lf 50029859676187)) (node (lf 10773348927599370633250) (lf 123709085556881) (lf 3178821) (lf 10773348927599370633250)) (node (lf 61026184060943) (lf 123709890863261) (lf 1335326) (lf 61026184060943)))) (node (node (node (lf 1597575) (lf 97318524526737) (lf 123709890896033) (lf 12483584058)) (node (lf 7674638256168252850316) (lf 1126003273486385306) (lf 62129856946225) (lf 1015872)) (node (lf 8117288054694580748428) (lf 1679563) (lf 68727732084797) (lf 8117288054694580748428)) (node (lf 127005338427527) (lf 14832836821) (lf 95667175669776) (lf 127005338427527))) (node (node (lf 13355901063) (lf 102816485367955) (lf 1892455) (lf 102266258800686)) (node (lf 99516339658901) (lf 4228341807) (lf 4501537042520553046098) (lf 16107044954)) (node (lf 35736342749209) (lf 14966988999) (lf 909407) (lf 35736342749209)) (node (lf 10994520700901422022666) (lf 8120901657) (lf 95667712540696) (lf 10994520700901422022666))) (node (node (lf 11476787339) (lf 2007221) (lf 136904835915945) (lf 13087719478)) (node (lf 396334361072549908) (lf 1728707) (lf 1103514964915290292) (lf 131956831289446)) (node (lf 123705863905425) (lf 53331750363153) (lf 3162371) (lf 123705863905425)) (node (lf 15906218155) (lf 4501428942933745811482) (lf 100066027552796) (lf 15906218155))) (node (node (lf 25840603750407) (lf 16711590041) (lf 137454793015466) (lf 15369453626)) (node (lf 32437673615371) (lf 15503794375) (lf 576527280676601944) (lf 32437673615371)) (node (lf 1417385) (lf 132505178546321) (lf 3162443) (lf 1417385)) (node (lf 4058562945234340462606) (lf 121510263619740) (lf 524318) (lf 4058562945234340462606)))) (node (node (node (lf 1335443) (lf 132503030849681) (lf 1013431976446263456) (lf 737315)) (node (lf 5570224147) (lf 68723839311931) (lf 132507057856721) (lf 15033983072)) (node (lf 8117414157133615890572) (lf 7315497035) (lf 4722929499901061201980) (lf 8117414157133615890572)) (node (lf 8486285992611741450374) (lf 7986683987) (lf 13087408144) (lf 8486285992611741450374))) (node (node (lf 92919001391241) (lf 133603213631667) (lf 127008828350631) (lf 11677679662)) (node (lf 2080579607) (lf 4228243487) (lf 1126034063570518226) (lf 15369764960)) (node (lf 53330676293663) (lf 13624729743) (lf 2056415) (lf 53330676293663)) (node (lf 102815948431499) (lf 136903762026649) (lf 13087473688) (lf 102815948431499))) (node (node (lf 13624500363) (lf 531458844581576726) (lf 8855486620552901755048) (lf 15369420854)) (node (lf 10268876937) (lf 1679555) (lf 991351) (lf 133057014022256)) (node (lf 123156108083344) (lf 14027432081) (lf 3178773) (lf 123156108083344)) (node (lf 12684992653) (lf 68725987057755) (lf 10469720092) (lf 12684992653))) (node (node (lf 9731956871) (lf 136351522816152) (lf 1941613) (lf 136351925076026)) (node (lf 102814874558603) (lf 7047028745) (lf 16712016089) (lf 102814874558603)) (node (lf 1876141) (lf 6107603027) (lf 3318163) (lf 1876141)) (node (lf 96218744414351) (lf 6510338079) (lf 15033171998) (lf 96218744414351)))) (node (node (node (lf 2617319431) (lf 1080961229026328744) (lf 16309346531) (lf 15435874339)) (node (lf 12013723795) (lf 103916399599773) (lf 132506990739632) (lf 16241942642)) (node (lf 3468267126628559273998) (lf 13758980237) (lf 1056879) (lf 3468267126628559273998)) (node (lf 11342766217) (lf 531476438982475798) (lf 126453501706256) (lf 11342766217))) (node (node (lf 900812294652559497) (lf 8929043885775664726162) (lf 127558852591782) (lf 126455514972206)) (node (lf 3691241495) (lf 576496490592469024) (lf 2007157) (lf 136354475212896)) (node (lf 53330676293661) (lf 114362766901390) (lf 8658067553) (lf 53330676293661)) (node (lf 12550791339) (lf 136903761928345) (lf 126454038577176) (lf 12550791339))) (node (node (lf 112709673787531) (lf 12282388631) (lf 15906660523) (lf 136351656640566)) (node (lf 7969714099905612644488) (lf 1876169) (lf 7986896951) (lf 16241361010)) (node (lf 1368227) (lf 16175079633) (lf 3309867) (lf 1368227)) (node (lf 1433647) (lf 53332555767837) (lf 131951865233436) (lf 1433647))) (node (node (lf 783705509597364358) (lf 4501284810151336230938) (lf 132507057627309) (lf 737344)) (node (lf 102264984453258) (lf 14564335817) (lf 8389615707) (lf 102264984453258)) (node (lf 56628540203047) (lf 133055135768770) (lf 3309941) (lf 56628540203047)) (node (lf 96218677297294) (lf 1843423) (lf 16241279006) (lf 96218677297294))))) (node (node (node (node (lf 1138823) (lf 62126769446959) (lf 4722803383716452892704) (lf 12214255651)) (node (lf 6493974569610265067656) (lf 846779546229620890) (lf 1648379043718676526) (lf 16107044928)) (node (lf 103914386186381) (lf 8560262142083443769480) (lf 2056435) (lf 103914386186381)) (node (lf 127004935774343) (lf 14832804051) (lf 85771570872336) (lf 127004935774343))) (node (node (lf 11208351879) (lf 102816619602099) (lf 1908965) (lf 16644333688)) (node (lf 7748434236364146507923) (lf 4362592303) (lf 1990771) (lf 827482)) (node (lf 35736342749213) (lf 15906480269) (lf 1007679) (lf 35736342749213)) (node (lf 1384585) (lf 6510288969) (lf 85772107743256) (lf 1384585))) (node (node (lf 11476770955) (lf 12685058227) (lf 132506789404873) (lf 102266795671606)) (node (lf 100065759912070) (lf 811075) (lf 136905641320629) (lf 16242221170)) (node (lf 88521223381137) (lf 62128917192781) (lf 8657969249) (lf 88521223381137)) (node (lf 11879686315) (lf 67626206978075) (lf 10469228572) (lf 11879686315))) (node (node (lf 1171471) (lf 12282306713) (lf 15235375275) (lf 12482986042)) (node (lf 50031738724379) (lf 1630279) (lf 4722911483303528562776) (lf 50031738724379)) (node (lf 1384611) (lf 132505178579089) (lf 3227973) (lf 1384611)) (node (lf 61026049810447) (lf 123160135106764) (lf 11677319198) (lf 61026049810447)))) (node (node (node (lf 1204363) (lf 132503030849709) (lf 1013431976714764496) (lf 524323)) (node (lf 7674638256168252850312) (lf 1126002723126591642) (lf 62129856716849) (lf 737347)) (node (lf 8117414157133615939732) (lf 1663115) (lf 68727731888189) (lf 8117414157133615939732)) (node (lf 127005875298439) (lf 16443449557) (lf 100065222246416) (lf 127005875298439))) (node (node (lf 13356032135) (lf 133603213615283) (lf 128108608643271) (lf 11677466670)) (node (lf 117108525703317) (lf 4228341791) (lf 4501537042520553046066) (lf 16241279066)) (node (lf 53328528793625) (lf 14027382927) (lf 909375) (lf 53328528793625)) (node (lf 102816082665643) (lf 66526963769369) (lf 100065759117336) (lf 102816082665643))) (node (node (lf 13624270987) (lf 16443220149) (lf 136905372803273) (lf 12214550582)) (node (lf 396334361072549896) (lf 1859779) (lf 1117027413064843444) (lf 133056342933606)) (node (lf 88521156264080) (lf 62128917192721) (lf 3187075) (lf 88521156264080)) (node (lf 12685025453) (lf 4501428942383386017818) (lf 102265050841116) (lf 12685025453))) (node (node (lf 96216999387275) (lf 16711491737) (lf 129757540335786) (lf 126456320278586)) (node (lf 50029859659787) (lf 13490512007) (lf 136905641238745) (lf 50029859659787)) (node (lf 1482921) (lf 132506252353681) (lf 3195211) (lf 1482921)) (node (lf 97318524510375) (lf 1826911) (lf 548894) (lf 97318524510375)))) (node (node (node (lf 1597587) (lf 132503030833297) (lf 1013430876934635680) (lf 1335386)) (node (lf 10403094675) (lf 68723570860061) (lf 132507057660081) (lf 1876163)) (node (lf 18144022454295) (lf 14027432139) (lf 4722929499900524331068) (lf 18144022454295)) (node (lf 8486322021408760414342) (lf 7986683927) (lf 9664413712) (lf 8486322021408760414342))) (node (node (lf 110511187435657) (lf 133602945163411) (lf 127558852821190) (lf 123156980039726)) (node (lf 3691192343) (lf 576496490592567344) (lf 1126034063570518194) (lf 126458870415456)) (node (lf 35736342732825) (lf 14966939791) (lf 2048222) (lf 35736342732825)) (node (lf 12550774955) (lf 136904298930377) (lf 10201284632) (lf 12550774955))) (node (node (lf 7453250302387237781643) (lf 531458844581478422) (lf 9150634525732254580904) (lf 126456051843126)) (node (lf 119307280490633) (lf 1745091) (lf 8121147447) (lf 136355548954736)) (node (lf 352291) (lf 15101206729) (lf 3277077) (lf 352291)) (node (lf 15906349229) (lf 53332555816989) (lf 123155772080156) (lf 15906349229))) (node (node (lf 11745239183) (lf 1531963) (lf 16175177933) (lf 12483264570)) (node (lf 85772310036618) (lf 14027399367) (lf 136905574121688) (lf 85772310036618)) (node (lf 1876149) (lf 7718264915) (lf 3228003) (lf 1876149)) (node (lf 96768768688294) (lf 778331) (lf 1875998) (lf 96768768688294)))) (node (node (node (lf 9597689991) (lf 1080961228892078224) (lf 8929260084949279064226) (lf 15436374118)) (node (lf 14161207443) (lf 103916332548268) (lf 1085497268139327664) (lf 16644595832)) (node (lf 3468267126078467915790) (lf 14832771277) (lf 1056831) (lf 3468267126078467915790)) (node (lf 15637749927) (lf 531476438982377494) (lf 131951059927056) (lf 15637749927))) (node (node (lf 1138699) (lf 8929061900174174208146) (lf 127008761233574) (lf 131953073193006)) (node (lf 100615582834835) (lf 576496490458251296) (lf 68727597867123) (lf 15033401440)) (node (lf 35736342700049) (lf 122059750981774) (lf 8658067521) (lf 35736342700049)) (node (lf 11745452171) (lf 1117015867454554312) (lf 131951596797976) (lf 11745452171))) (node (node (lf 95118293082253) (lf 12282290327) (lf 16846266571) (lf 12214829110)) (node (lf 1269787) (lf 1745101) (lf 974951) (lf 16644014200)) (node (lf 1400995) (lf 15101206673) (lf 3162419) (lf 1400995)) (node (lf 26941189349391) (lf 53332555702301) (lf 133051376877596) (lf 26941189349391))) (node (node (lf 88520417992841) (lf 4501284810151336165402) (lf 1080994217999302828) (lf 15033172032)) (node (lf 1286173) (lf 15638077641) (lf 8389615675) (lf 1286173)) (node (lf 100617059377319) (lf 116562394103954) (lf 3252619) (lf 100617059377319)) (node (lf 1450033) (lf 1843297) (lf 16643981342) (lf 1450033))))) (node (node (node (node (lf 1204359) (lf 62125695688721) (lf 123710025212121) (lf 12215148598)) (node (lf 7674566190327676371080) (lf 1126003273486450858) (lf 1974385) (lf 16241279040)) (node (lf 121508719763613) (lf 1663051) (lf 16846315707) (lf 121508719763613)) (node (lf 100617059360903) (lf 16443416787) (lf 9663922192) (lf 100617059360903))) (node (node (lf 13355835527) (lf 100617462112403) (lf 1941733) (lf 1335420)) (node (lf 10182981059645553156114) (lf 4362592287) (lf 67627817787443) (lf 1876058)) (node (lf 53328528793629) (lf 14027415751) (lf 974959) (lf 53328528793629)) (node (lf 1908905) (lf 8120967257) (lf 10200793112) (lf 1908905))) (node (node (lf 13624254603) (lf 16443154611) (lf 132506789404841) (lf 12214337590)) (node (lf 100065692762246) (lf 1630403) (lf 134706483601589) (lf 16644874360)) (node (lf 123705863938201) (lf 53331750395921) (lf 8657969217) (lf 123705863938201)) (node (lf 12684992683) (lf 4501428942933745877066) (lf 10940022812) (lf 12684992683))) (node (node (lf 25840603766799) (lf 16711606441) (lf 16845988011) (lf 123157785346106)) (node (lf 32437673615379) (lf 6912811079) (lf 576527280676700264) (lf 32437673615379)) (node (lf 1417379) (lf 132506252353737) (lf 3260741) (lf 1417379)) (node (lf 61026049777679) (lf 123160135106716) (lf 12214255646) (lf 61026049777679)))) (node (node (node (lf 1335435) (lf 97318524493969) (lf 1013431976714764448) (lf 1335360)) (node (lf 7674638256168252833928) (lf 1548349) (lf 4722875450107926216752) (lf 1597530)) (node (lf 8117414157133615939724) (lf 1679437) (lf 4722929499901061333084) (lf 8117414157133615939724)) (node (lf 6715398561535624495238) (lf 16443482325) (lf 102264245534736) (lf 6715398561535624495238))) (node (node (lf 7305658333200028598407) (lf 133602810945683) (lf 128108608643239) (lf 11677491246)) (node (lf 1237015) (lf 4228309039) (lf 4501537042520552914994) (lf 16643981402)) (node (lf 35736342749201) (lf 14966988943) (lf 778303) (lf 35736342749201)) (node (lf 96218878664843) (lf 136904298930389) (lf 102264782405656) (lf 96218878664843))) (node (node (lf 11476885643) (lf 1499191) (lf 136905372803241) (lf 123157516910646)) (node (lf 10805780631) (lf 11953940565911115726914) (lf 8121147507) (lf 136354877866086)) (node (lf 123156108116120) (lf 15101206733) (lf 3293443) (lf 123156108116120)) (node (lf 11879686285) (lf 1810525) (lf 10469507100) (lf 11879686285))) (node (node (lf 9731956875) (lf 100067639099544) (lf 137454792818858) (lf 131953878499386)) (node (lf 50031738740763) (lf 15503777927) (lf 16712114409) (lf 50031738740763)) (node (lf 1876137) (lf 8855446076609772716176) (lf 3244363) (lf 1876137)) (node (lf 97318524510351) (lf 6510338139) (lf 1597470) (lf 97318524510351)))) (node (node (node (lf 873787397950750854) (lf 132503030800529) (lf 1859683) (lf 15033720928)) (node (lf 14161191059) (lf 68723839311901) (lf 132506789224625) (lf 15436636262)) (node (lf 3468267126628559306774) (lf 14832738507) (lf 1056891) (lf 3468267126628559306774)) (node (lf 11879653543) (lf 7986634775) (lf 123154966773776) (lf 11879653543))) (node (node (lf 756688309946753158) (lf 133603213598867) (lf 127558852821158) (lf 11677769774)) (node (lf 2080563219) (lf 576496490592567328) (lf 1126034063570387122) (lf 131956428636256)) (node (lf 35736342732817) (lf 14966907023) (lf 8658067577) (lf 35736342732817)) (node (lf 11611234443) (lf 123709622395033) (lf 123155503644696) (lf 11611234443))) (node (node (lf 86321394720907) (lf 4353710854812276670486) (lf 9150666052578913616040) (lf 131953610063926)) (node (lf 10805780617) (lf 1679561) (lf 7986896999) (lf 16107143280)) (node (lf 417827) (lf 16174948553) (lf 3293461) (lf 417827)) (node (lf 15906218125) (lf 68725718605853) (lf 15369207836) (lf 15906218125))) (node (node (lf 11745222795) (lf 33539064487963) (lf 16175177901) (lf 548928)) (node (lf 102265051635858) (lf 14564270279) (lf 2056315) (lf 102265051635858)) (node (lf 1026919682631073954) (lf 6107586579) (lf 3211631) (lf 1026919682631073954)) (node (lf 96768768688270) (lf 6376087583) (lf 15435874334) (lf 96768768688270)))) (node (node (node (lf 11208302727) (lf 1466419) (lf 827491) (lf 16107044899)) (node (lf 12013756563) (lf 103915929829532) (lf 132506990543024) (lf 1015875)) (node (lf 1318945) (lf 15906513101) (lf 1007735) (lf 1318945)) (node (lf 1450153) (lf 531476438579724310) (lf 133050571571216) (lf 1450153))) (node (node (lf 5033287691) (lf 1482805) (lf 1908841) (lf 133052584837166)) (node (lf 100615582834823) (lf 581699) (lf 68727329415253) (lf 15435874405)) (node (lf 53328528744465) (lf 122059750949006) (lf 8658034801) (lf 53328528744465)) (node (lf 12550758539) (lf 1008925627771322520) (lf 133051108442136) (lf 12550758539))) (node (node (lf 112710479126669) (lf 100617260679318) (lf 15906463915) (lf 12482773050)) (node (lf 17044376608779) (lf 1876173) (lf 7986798647) (lf 17044376608779)) (node (lf 1466531) (lf 16174948497) (lf 3309875) (lf 1466531)) (node (lf 61026184060971) (lf 68725987057693) (lf 136349911810076) (lf 61026184060971))) (node (node (lf 114908697043081) (lf 4501284809600976371738) (lf 7584211047) (lf 827456)) (node (lf 33537319477275) (lf 14027399305) (lf 8255332443) (lf 33537319477275)) (node (lf 96218610196615) (lf 133055068520594) (lf 3187075) (lf 96218610196615)) (node (lf 35737416622125) (lf 4722803383716721393744) (lf 1015838) (lf 35737416622125))))) (node (node (node (node (lf 1335431) (lf 62126769446929) (lf 123710025212065) (lf 12482723875)) (node (lf 7674638247921714299016) (lf 1126003273486450842) (lf 62129856946257) (lf 16643981376)) (node (lf 6936696433977169445004) (lf 1486229663507824650) (lf 2056379) (lf 6936696433977169445004)) (node (lf 127005875364007) (lf 14295916693) (lf 10939924496) (lf 127005875364007))) (node (node (lf 11208417415) (lf 133602945179827) (lf 2007269) (lf 100067235512366)) (node (lf 86321931657363) (lf 4228341815) (lf 64329148424243) (lf 15435874394)) (node (lf 18144022437905) (lf 14966989003) (lf 974911) (lf 18144022437905)) (node (lf 1400875) (lf 6510288921) (lf 10939990040) (lf 1400875))) (node (node (lf 10403045515) (lf 1548469) (lf 136904835915977) (lf 12214362166)) (node (lf 1253401) (lf 1663171) (lf 136905641074869) (lf 1876092)) (node (lf 123705863938193) (lf 62128917192777) (lf 8657838145) (lf 123705863938193)) (node (lf 11611234445) (lf 4501428942933745877018) (lf 95667980976156) (lf 11611234445))) (node (node (lf 25840603750411) (lf 16711606425) (lf 137454793015498) (lf 12483076154)) (node (lf 50029859659795) (lf 6912794631) (lf 576527280676700248) (lf 50029859659795)) (node (lf 1482915) (lf 123709085524113) (lf 3342661) (lf 1482915)) (node (lf 4058562945784431820814) (lf 123160135041180) (lf 12482723870) (lf 4058562945784431820814)))) (node (node (node (lf 1597579) (lf 132503030849705) (lf 1013431976714698912) (lf 1597603)) (node (lf 3422724115) (lf 35738222026781) (lf 4722875450107657584688) (lf 15033172035)) (node (lf 8117414155484147122316) (lf 5436448843) (lf 4722929499901061333052) (lf 8117414155484147122316)) (node (lf 8486322024707362447522) (lf 16443416725) (lf 9664200720) (lf 8486322024707362447522))) (node (node (lf 84122371432583) (lf 102816619585683) (lf 128108608413863) (lf 13087653934)) (node (lf 30238650343447) (lf 4228309023) (lf 4501537041969656250418) (lf 1015898)) (node (lf 53328528793617) (lf 14966939847) (lf 4722915986902753198142) (lf 53328528793617)) (node (lf 11745468587) (lf 123709622493337) (lf 10201071640) (lf 11745468587))) (node (node (lf 13624369291) (lf 531458844581576742) (lf 9150666052579048063144) (lf 12214640694)) (node (lf 10805780629) (lf 1646787) (lf 8121147495) (lf 15436054630)) (node (lf 123156108116112) (lf 16174948557) (lf 3326211) (lf 123156108116112)) (node (lf 15906250925) (lf 53332555817037) (lf 13087506460) (lf 15906250925))) (node (node (lf 96216999387271) (lf 136351657132200) (lf 137454121730218) (lf 133053390143546)) (node (lf 102814874558611) (lf 1035937878814244998) (lf 16712114393) (lf 102814874558611)) (node (lf 1482925) (lf 1728595) (lf 3342667) (lf 1482925)) (node (lf 97318524477583) (lf 794719) (lf 737310) (lf 97318524477583)))) (node (node (node (lf 1105927) (lf 797232803100295312) (lf 13060754226330580041762) (lf 1876131)) (node (lf 10403111059) (lf 103916399665309) (lf 132506990739664) (lf 16107724912)) (node (lf 3468267126628559306766) (lf 15906480331) (lf 1056887) (lf 3468267126628559306766)) (node (lf 1384615) (lf 531476438982475846) (lf 15369109520) (lf 1384615))) (node (node (lf 900812294652502150) (lf 6863008549520194945170) (lf 1044962122311188646) (lf 15369355310)) (node (lf 2080563207) (lf 4722659250934311682080) (lf 1126033512673722546) (lf 133055940280416)) (node (lf 53328528777233) (lf 122059750981830) (lf 8658067569) (lf 53328528777233)) (node (lf 102816082649227) (lf 136904298930329) (lf 15369175064) (lf 102816082649227))) (node (node (lf 95117487743115) (lf 12282388647) (lf 15906660555) (lf 133053121708086)) (node (lf 14563877001) (lf 1745097) (lf 974963) (lf 136355683172466)) (node (lf 811043) (lf 14027399313) (lf 3178789) (lf 811043)) (node (lf 8707709976289488486540) (lf 68725987057749) (lf 126454307012636) (lf 8707709976289488486540))) (node (node (lf 11745222791) (lf 4501284810151336230954) (lf 15906480301) (lf 1597504)) (node (lf 102265051635850) (lf 15638012103) (lf 8389615731) (lf 102265051635850)) (node (lf 1368103) (lf 133604958691475) (lf 3285391) (lf 1368103)) (node (lf 96768768655502) (lf 778271) (lf 16107044894) (lf 96768768655502)))) (node (node (node (lf 13355786375) (lf 63225878470707) (lf 958565) (lf 16107462768)) (node (lf 14161240211) (lf 4362592315) (lf 132506722107568) (lf 1597564)) (node (lf 18144022470681) (lf 15906611405) (lf 1007727) (lf 18144022470681)) (node (lf 11879653513) (lf 1777753) (lf 136349106503696) (lf 11879653513))) (node (node (lf 5033385995) (lf 7852171315) (lf 66528037642343) (lf 136351119769646)) (node (lf 83573018345606) (lf 614467) (lf 112434676543674628493180980) (lf 15436914790)) (node (lf 53330676293657) (lf 122059348295822) (lf 8658034785) (lf 53330676293657)) (node (lf 6862972516324592599178) (lf 1117012018828214424) (lf 136349643374616) (lf 6862972516324592599178))) (node (node (lf 918828891648401546) (lf 12282405017) (lf 16846184651) (lf 12482797626)) (node (lf 32437673631771) (lf 1876181) (lf 974903) (lf 32437673631771)) (node (lf 1859747) (lf 132506252353741) (lf 3350935) (lf 1859747)) (node (lf 61026184060967) (lf 123709890928797) (lf 10469998620) (lf 61026184060967))) (node (node (lf 114910844559501) (lf 103916399648939) (lf 7584210991) (lf 1876032)) (node (lf 103914654638235) (lf 15638143177) (lf 8255332411) (lf 103914654638235)) (node (lf 127005338443943) (lf 7852433429) (lf 3219847) (lf 127005338443943)) (node (lf 35737416622121) (lf 4722803383716721393696) (lf 11677319203) (lf 35737416622121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b7610282070c55 0x1b742c482030b1d 0x18e403985988dbb 0xb8236fc47d08fe) (w 0x11fc31c46e185f2 0x120431d46e38d92 0xae2371c6e308fa 0x3b408a46e58402)) (q (w 0xfb409882a50dcf 0x1ba635685fb0ce2 0x1bae03983510675 0x10ca376c2070571) (w 0x133c27146ef8832 0xa8431346f1887e 0xfc420146f38546 0x3b433546f58262))) (q (q (w 0x140429746f78d4e 0x1bee15281188df3 0x14ba37ec19704b9 0xa8412746ff88fa) (w 0x1c060cd8454849f 0x1c0e19e83130dc1 0x1c161a8835705c1 0x100a383c1b903f1)) (q (w 0x80c15c47098682 0x4c405c86e68e17 0x6e42f346e787de 0x10f4271470d8bc6) (w 0x191415785e88e1f 0x134426d86cc8e23 0x1c5607681168e27 0x137c32c47178262)))) (q (q (q (w 0x1c0c19f471989a2 0x133c26986528e07 0x196426e86cc8e37 0xfc42f7471b8e36) (w 0xfd42f8471d87da 0x165238ec71d0d42 0x5238fc131025a 0xcf2390c15d046a)) (q (w 0x15f42ad472386b6 0xbdc21784528ab7 0x1c9e14882b28e4b 0x8da394c2490995) (w 0xa4415a472b8482 0x51433d472d8262 0x1cc61ac84968e5f 0xada399c1870869))) (q (q (w 0xd642084735854a 0x1ce614f82b68e6f 0x17a239dc3650821 0x1cf60a285f10a8e) (w 0x179a39fc3f30bdd 0x13e433942a7854e 0x14e434447418cc6 0x14ec35d472f8e5e)) (q (w 0x51439785470e87 0x1a3430980148e5f 0x198c07780f10c27 0x189434f80148e8b) (w 0x19dc30680148e8f 0x185434880148c1b 0x198430480148c2b 0x3dc00580f48c13))))) (q (q (q (q (w 0x3de1a682e081eb 0x17a230bc6170029 0x3123a4c29f0556 0x137c322474b812e) (w 0x1d3e26f85e48e9b 0x181632486050029 0x9723a8c4df0cb5 0xe9432c4753830e)) (q (w 0x134435c47558c9a 0x1d6627b85108eaf 0x5d23adc5610599 0x19c2312c6c70c4a) (w 0x13442fd475d89a2 0x6dc03a81f88ebf 0x5402381f88ec3 0xa24142809d04ae))) (q (q (w 0xa842f247638356 0x1d9e21384b28ecb 0x13414247698842 0x6e40f9476b850e) (w 0x1dbe156862a8edb 0x1dc628381b908d9 0x1dce33d82a10c99 0x1dd634384cd0d09)) (q (w 0x11a23bbc4d70d09 0xfe429947798832 0x1df61f784008ef7 0x1a1a3bfc419096d) (w 0x1b523c0c53b0a6a 0x1a1a3c1c6cf0882 0x1ae23c2c67b0a7e 0x1e163c285470a82)))) (q (q (q (w 0x1e1e0bf84450871 0xbba3c4c3f70bc5 0x11f434b478b858a 0xaac314478d8d2a) (w 0xaa42f3478f8bc6 0x1cfa154c78f0562 0x61c21c473f87ee 0x1e4e0c381f88f23)) (q (w 0xcf419d82ef00a2 0xa3c2ef479580ea 0xa8c2f147978522 0xac431547998bd2) (w 0x10ea3ccc799054a 0x523cdc2c50596 0x12c23cec6010c5e 0x7d23cfc421084e))) (q (q (w 0x79a3d0c075036e 0x11dc23547a38562 0x6423d2c309035e 0xbec229419182b2) (w 0xa123d3c49d0932 0xbfc24f47a98446 0xe9431f47ab85f2 0x1aec1ea86a08f5b)) (q (w 0x74c23647af8ba6 0xc7423d47b1838a 0xb6c1b647b3884a 0x2cc12947b585ae) (w 0x1ee625d84e68f6f 0xad23ddc2ed0679 0xea427347bd852a 0x1f0610f82788f7f)))))) (q (q (q (q (q (w 0x1a9a3e1c19d042d 0x139a3e2c64b02f2 0x87414247c78756 0x90412382868f93) (w 0x1f3614985128f97 0x17ea3e7c57d0a91 0x23e8c5fd0976 0x1e2a2a4c54b0a92)) (q (w 0xa419e42f385e6 0xcfc179833a8a97 0x7d40d3827a85e7 0x1f560fd82b68fa7) (w 0xad23ebc21d04a1 0x5dc12947d9851a 0x1f760fd82b88fb7 0xb820c7c159031d))) (q (q (w 0x5e40f447df86aa 0x57c210841a83d3 0x134027846e8837 0x1f8e14782b48fc3) (w 0x79a3f2c1b903e9 0x2bc12841e782f2 0x1fa60e781f48fcf 0x1fae0e281cb03e9)) (q (w 0xcf23f6c19503e9 0x110c24b47ef86aa 0x1fce1ac840a8fe3 0x166a3fac7d9050d) (w 0x13a23fbc63b0402 0x80c3fb47f98752 0x1b743fb47fb83b2 0x1ff617484328fef)))) (q (q (q (w 0x17320c8c1970321 0x10fc27247ff8526 0x200e1c482e09003 0x125c24e81a108a5) (w 0x201e1d982e0900b 0x1432404c16904e1 0xe0c170480b88e2 0x13cc12484c8901b)) (q (w 0x204610f84ac901f 0x114627981a508a1 0x3da409c18d0869 0xd6419b40f786a6) (w 0x205e2838466902b 0x169e2d885a70029 0xb3400087cf0ac1 0x58e0b180148f9f))) (q (q (w 0x203a1b2c36505c1 0x97240cc4f3084e 0x8c4145481b8462 0x207e25c8510903b) (w 0x1a22410c3d50a25 0xf9a411c5390a8e 0x100a1f2c3e505b6 0x13c19f43e78696)) (q (w 0x6cc0cb8174904b 0xa1c145825d048e 0xe3425848278462 0x20ae14787389053) (w 0x162a416c1a509e5 0x452417c62700ca 0x36c08a45218a42 0x1f1e26987c69063))))) (q (q (q (q (w 0xfdc419c0b10229 0x141411884b6906b 0x20e6266852e906f 0x20ee1f685390a5d) (w 0x1ef241ec373078d 0x150415a483f8a76 0x210e2a2852e9083 0x127a40ac3f91029)) (q (w 0xaac08a48458882 0xe4c1ff484781da 0x3b41e448498a2e 0x15f42b483069097) (w 0xf42b0c2cd0ac2 0xdc43e7403d861e 0xebc170437186ea 0xeb44034375876a))) (q (q (w 0xd7e1af83648ad3 0xd96122824b0509 0x15f615580df0229 0x1f3e21f83ab09d1) (w 0xf22403c5050a65 0x7e2426c4f907a2 0x157c2b747ed8fda 0x15be00083070a9e)) (q (w 0x12ca427c4cf0a5d 0x11d422a48518462 0x214e26284c102ea 0x12c425b82450995) (w 0xf4427c850c90ab 0x140c185846e90af 0x131411b48598832 0x216425884b7037a)))) (q (q (q (w 0x2c28186010832 0x2176059839a90b7 0x5d242fc0e10229 0x1144120886188ea) (w 0xfac1cd4863905a 0x219e29a864090cb 0xfac03687090671 0x21a61e886408e13)) (q (w 0x16a4095886b87fe 0x12d4431839f0762 0x140c31b86010982 0xfe4319863107d6) (w 0xdc41cc486d8bc6 0x18ca1a2c3eb068a 0x100a1b8c3f90e12 0xb9c1b88589068a))) (q (q (w 0x17fc316886505ca 0x137401d83eb0c6a 0xfe431986310c72 0x18aa01dc5e30172) (w 0x1eb401d82e58262 0xfe431985e310da 0xb9e29c86408077 0xfe417786330076)) (q (w 0xee42d86270c5e 0xec42d4812b1069 0x180426084b510c6 0xffa1a2c5030c6e) (w 0x2e408a437187a6 0x4ac2f14709855e 0x140c0de881c90b7 0x21be222843490cb))))))) (q (q (q (q (q (q (w 0x5d423d88718302 0x216425881b5098a 0x140c31b86010832 0xd142f1485985b6) (w 0xffa1a2c3f90c66 0xfac435487387a2 0xb9431883f90c66 0x18cc07683450f5a)) (q (w 0xfe431885e30552 0xffa1a2c8650c52 0xaa4297486b879a 0xec42c834490eb) (w 0x16a442d8832868b 0x218c11883b10552 0x18dc30084c1096a 0x178c06d83eb0a06))) (q (q (w 0x18cc1f584029067 0x1eb4172834107f2 0xce42f186331066 0xbbc1a2804707f2) (w 0xd1601d88590c5e 0x15a4173c2e70c65 0x18fc26084b510c6 0x21641a2883390ce)) (q (w 0x18bc31b86010076 0x16a201dc2db0a06 0xc2c01d43458256 0x12dc22c828a8077) (w 0x211a42cc5030e42 0x178c31980b905ca 0x18a41f583f90c62 0x143242cc62f10b2)))) (q (q (q (w 0x215c319485b87a2 0x11c442bc3f90c62 0x27425a84b90c82 0xec00a850310b2) (w 0x6fa42cc6010c5e 0x12dc23787210392 0x180441948778a06 0xb6c281862f0c6e)) (q (w 0x21e61fc86329067 0x12d425c88570c81 0x20cc42c86270466 0x11c428188770832) (w 0x1804317803b002a 0x18c442d863290af 0x18a443384fb07f2 0x1304390863f0c82))) (q (q (w 0x115c25884b70972 0x140c317803b10ae 0x211c314403b88e2 0x36c41a48578bc6) (w 0x21de17283fe90b3 0x178c31987ad10d2 0x21a61f583f90c62 0x14ba2b3c5670599)) (q (w 0x21b4434487b89f6 0x11ec0c1886e90d3 0xac21a418382ea 0x60c0b488530866) (w 0x140c20c84b1098a 0x20cc434418385b6 0x18dc300803b0306 0xfd409588568077))))) (q (q (q (q (w 0x1bc431d41838bc6 0x20ce28185328de3 0x2184228403b8076 0x11c442d4853905a) (w 0x215e32084f90972 0xad23f3c2af0fcd 0x1002430c291027e 0x4bc20148698682)) (q (w 0x13e4297486d8b12 0x21f60de872090df 0x21fe11b800b037d 0x18e2440c2af0a5d) (w 0x38c13c46f18de2 0x9419b42798526 0xd041fe48838676 0x221e014833e910b))) (q (q (w 0xbba444c3591105 0xce2441c3371106 0x21f40df42ef85de 0x8c443a488b8092) (w 0x220627c888090eb 0x13e444088750c4d 0x2c41cd48758bc6 0x22361cf83b70b52)) (q (w 0xaa415782310c4d 0x18ec29b8874911f 0x21d631c84db0dc6 0x1ca4261826502e9) (w 0x21d425a88810c4e 0x20cc1f585e309b6 0x14dc23b85030c02 0x1b8c31c86410c76)))) (q (q (q (w 0x18bc01d82e108e6 0x21fa43ac6310c6e 0x10d4015818110fa 0x5d426584490866) (w 0x12c425b846f048a 0xc5c23b88750832 0x18dc300803b05c2 0xf1a01dc5030c5e)) (q (w 0xfb4442487581da 0x171a43fc3d10a72 0xa3406d80fd0216 0xfb41e24881823a) (w 0xc7c18e840a9123 0x225618283c49127 0x189a44bc4db0c71 0x180415482af104e))) (q (q (w 0x14bc2f185030c6e 0xdec27c809b013e 0xfac01d862f0c62 0x150c44b86e31066) (w 0x209e32082db0c76 0x150c1f583d110ed 0x1eb432085e30c76 0xe041c2863108a2)) (q (w 0x18bc31b882705c2 0x20cc43c88330076 0x225e29b8640904f 0x116405882850305) (w 0x91c13484b30b52 0x140c300885310c6 0xb8431883850702 0x18dc317882708e6)))))) (q (q (q (q (q (w 0xfe431985e30076 0x1eb41ff41839066 0xb941e88183104f 0xfac1fc85e30c66) (w 0x60e32086311066 0x60c429c53b0c55 0xc1423741838c82 0xb6c23d83c50392)) (q (w 0x65c21a486386f6 0x60421a48998892 0x12ca44ec4491137 0xb3244fc4c3044e) (w 0x28443145638ac6 0xdbc28188570966 0x20cc1f581830832 0xec32083d109f2))) (q (q (w 0x20cc43c86370c5e 0xbb421d48578c62 0x10cc380843a90c7 0x2286076827a8e03) (w 0x13ca451c3f91065 0x222c19d48a58882 0x140c00a830b08de 0x8c19e488b8832)) (q (w 0x106444582ed0876 0x18cc3d6887e9117 0x18bc30087f31116 0x21da43fc64108ea) (w 0x178c31983d10f5a 0x12cc452887f07f2 0xe141c186310f12 0x190417083770702)))) (q (q (q (w 0x18bc31b885708e6 0x60c20c803b0a06 0xb841c284f290af 0x18cc23984410ad2) (w 0x190429b85390c76 0x60c42b88670c7e 0xee01d862f0c6e 0x178a0c1c3d11121)) (q (w 0xc244414345868a 0x21de17080f710af 0x18e426d86e30a5d 0x12d2445c4f910ff) (w 0x222a448c4c3044e 0xfac31d88970f32 0x222e32086311066 0x14ba44bc3d10c61))) (q (q (w 0x138a453c4f907ea 0x10fe21f84cf0a7a 0x1caa271c12b07fd 0x224425a822b045a) (w 0x11340e181750986 0xd3c2368497093a 0xb8444585030612 0x180431b803b0c5e)) (q (w 0x22a61e884009123 0x4bc320863f0a7e 0x18cc2c483eb0bc6 0x20141a0835f06c6) (w 0xb8401d88331122 0x18c444586370c5e 0x224615c862a9117 0x229a425c5011095))))) (q (q (q (q (w 0x12d42f1888f09b6 0x18e4281888b0982 0xec427185a89157 0x21a424e44e3873e) (w 0xfac23681c305ca 0x7ec1728890915b 0x5d44568327093a 0x178c271882d0482)) (q (w 0xf44455852b0dc6 0x12d401d86370c02 0xfac281888b0982 0x190441988791066) (w 0x21e6429864089c7 0x138e43c84e30c61 0x201243cc05f021d 0x178a378c6f1110a))) (q (q (w 0x4c41ff488b911e 0x21344408510911f 0x21361e884f907fe 0x1b8c32084cf114d) (w 0x21b231cc8670c72 0x18e4402834106ba 0x178c44586330f5a 0x18dc25a83f90c62)) (q (w 0x219c41983eb0a06 0x18e601d84e30c7e 0x1eb431883d10de1 0x12e432083f90c66) (w 0x20cc1f586370c72 0xec271863f10ce 0x103c1c4841089c7 0x5a422a88128c73)))) (q (q (q (w 0x1c8400a81bf0466 0x12c4260870105da 0x6fa378c051096e 0x1fca13fc27f038a) (w 0xe3437887f387f2 0x18bc31b86010716 0xc2417046018962 0x18bc31b86010de3)) (q (w 0x138c3bc841908ce 0x2132409c03b0a06 0xfb425884b90f5a 0xe3426086410c62) (w 0x119c18284b1071e 0x138c281803b0832 0x18bc37888130c66 0xec20c84670c6e))) (q (q (w 0x125a409c4e30a06 0x14dc31d884d8882 0xb84189864110aa 0xb9c31786370c02) (w 0x10643bc84671026 0xb9e01d850309c6 0xf1a271c0db0515 0xb2c20d460181c2)) (q (w 0x8ee0ae823a8837 0xdea0c6c1590319 0x109c264437b8592 0x8e60ae82388993) (w 0xde20dfc15b037d 0xb241be43798592 0x64e0ac819286fb 0x8da392c4230e49)))))))) (q (q (q (q (q (q (q (w 0x109c394423782ba 0x132e21384ca8e53 0x1152227c423089d 0x109423d44558846) (w 0x114e211845288f7 0x1de2395c15d0e55 0x57413f47798a06 0x107e20f84be84ff)) (q (w 0xc1a25fc5470de9 0x54c0d44307857e 0x5560aa822082a7 0x1f1a0abc157082d) (w 0xfd442341a98a7e 0x105e1fc88888443 0xf9a37ac29f0e4d 0xfbc42443e78a86))) (q (q (w 0x1c5e1f887168e4f 0x20ea373c2af0dcd 0xafc2b747c789f2 0x1e5600787948adf) (w 0xf12409c2af04a1 0x151c1ff483b89f2 0x21261f68872908f 0xf1a433c3f10229)) (q (w 0x5943b1486d87da 0x1f3e29f87ce8ec7 0x218242ec3a710b9 0xfdc4464861853e) (w 0x15362a680009103 0x582000c54f0001 0x159416641618aae 0x120e2ba8482859b)))) (q (q (q (w 0x15ca2a7c57f0ad5 0x15ec2b145578af6 0xb362bb82cc8ac7 0x15322aac5710aa9) (w 0x157c000454d8ae2 0x5660ac80148003 0x520b3c1670029 0x56c00a415f82be)) (q (w 0x5760ae801482b7 0x520b2c1650029 0x186c00a455f8bc2 0x15ae31080148acb) (w 0x522b8c61f0029 0x188c00a45738b8a 0x562c380148aeb 0x5d2003c00702e9))) (q (q (w 0x440ba400d801a 0x5d630781748023 0x55e20e82c302ad 0x1c92161c6930c2d) (w 0xb2c0af441d8336 0x5d6349817482bf 0x15922afc5ed0abd 0x1a642b545658d2a)) (q (w 0x15c634b85708ad7 0x15d22b9c5cf0ae5 0x164400a45758d36 0x15de29d86f4802b) (w 0x1c22127c4d3049d 0xaac38b457b87ee 0x161e1fa884a8aff 0x21222e2c0030f29))))) (q (q (q (q (w 0x14e445345e18a72 0x185e26787ce8c1f 0xcda30dc4df10b9 0x62c11b461f85c6) (w 0x188e050837a8c43 0x1bd6006800702b9 0x171a384c3f50bc5 0xf341f083c701c6)) (q (w 0x1c9614887388e2f 0x15ea3cac0b30731 0xe0c41447cf81c2 0x12cc1c284b69053) (w 0x204e05c88129093 0x46405b80b50001 0x208614988208003 0x103a425c4c11149))) (q (q (w 0x21761f08361028e 0x22263148291056d 0x3400880070f39 0x222e07088348f3b) (w 0x127a446c1291069 0x462448c4410faa 0x2e437d48a78172 0x22b614688409157)) (q (w 0x20f2457c3ad1095 0xdcc30048b189fa 0xf7c2e383cd0bc6 0xb8431e863109fa) (w 0x1c24451862f0c6e 0x38c1e346018c62 0x22ce27e852e8e13 0xea445ac0b10731)))) (q (q (q (w 0xf5414a8510916f 0x22ee25d88b989fa 0x22e625d88b90c55 0x11ea45ec47108cd) (w 0x178a45fc46f0392 0x56245ac4cd116a 0x13343dc48c18046 0x231627e88389187)) (q (w 0x10fa463c4b90951 0x13fc297443f8976 0x232e188856e9193 0x47428388890c81) (w 0x1b7420687990c56 0x18ec298840b06b6 0x18063bd86010fe6 0xe7c31f83731169))) (q (q (w 0xb8430083af0b52 0x228c31e862f0c6e 0xa44420463b8c62 0x18ee3c4863a9113) (w 0x4623c4c3730951 0x36c2bd48b58162 0x233e23a8498919b 0x18dc17083ad0c01)) (q (w 0xf1a300c63b0c5e 0xf1231dc0e107aa 0x1c3c24b48d189fa 0x1e7631b879c8e1f) (w 0xa1a469c139108d 0x105425548d5848a 0x140c20c88548957 0x236620c846691af)))))) (q (q (q (q (q (w 0x14ca46dc3190109 0xb5423d48dd89ea 0x2364237803b0392 0xbdc21a48df8832) (w 0x3c414448e18876 0x103a472c1bd11c7 0x141c29948e786be 0x205c0d9847a91d3)) (q (w 0x1fdc15c48eb88de 0x23be1a0877c91db 0x632434c8691121 0x224621a84330056) (w 0x23c612e82410475 0x119a479c0db022d 0x112c17048f588e6 0x23e6223843291ef))) (q (q (w 0xf5e1eb83a107f9 0xee61dc83b105c1 0x203a433c0b110cd 0x110445288fb871a) (w 0xe2418d86e091fb 0xb5c225880e8637 0x23fe23984968dc3 0x8e2480c19d0f39)) (q (w 0x240e1428289013a 0x241616b82fb101d 0x972459c8b30c79 0x88c1434907845e) (w 0xb6c3004909852e 0xd7c47f490b85ae 0x24360d9828491ff 0x21a2487c8991121)))) (q (q (q (w 0x8c414349118522 0x130c11584b49227 0x1e741348344922b 0x1e7602d8082868b) (w 0x125c24f84751201 0x12c431184b29203 0xf14182861e8c47 0x245e1cf861f872e)) (q (w 0x220a48cc373072d 0x245a48dc33705ea 0x13f426b8373110a 0x18c41cf863d0c66) (w 0x245e26b863c910b 0xcfa48ec1c9037d 0x44c2f1491f80da 0x44e19b82e3073a))) (q (q (w 0x41c0a0805b0b11 0x171c1a280ab0c56 0x12e414680fd105a 0x2414286851305c2) (w 0x36c31b862f0c82 0xc1408940fd823a 0x13f420083c5078e 0x12f4254411386e6)) (q (w 0x120c0ab83470ac6 0xc1c2b6854f0aae 0xf141e3830f007e 0x44c27e862d0c6a) (w 0x44e320842906e6 0x1584186831101f9 0xf141e385a9007e 0x10041fe83a3074e))))) (q (q (q (q (w 0x18b431a864107ae 0x18f41b984fd0c66 0x22cc31e81130682 0x3f63198885122e) (w 0x44e23a82130939 0x18bc37088951105 0x18f41b984fd0c6e 0x18aa0abc8b30dc6)) (q (w 0xd742c484010282 0x3f437181570682 0x18cc44289171166 0x55e1d3879481fb) (w 0x18c2186c267121d 0x26414340fd81fa 0x45c06e80008623 0x3761b9861e8003))) (q (q (w 0x3721a2c0ed0235 0x18fc26686330f5a 0xf5e31e84fd01fa 0xf5c1a087ad07f9) (w 0x3f631880fd0c66 0xc2c23780490675 0x120e18488f487af 0x1d6225ec4fd01b9)) (q (w 0x121c286454f8976 0xb82243c4bb07fa 0x20cc07e455786ee 0x1d6618a880281fb) (w 0xcea3cac43d0871 0x130425848038616 0x22561848336910b 0x215a3efc34f0fbd)))) (q (q (q (w 0x130c480485785aa 0x67424f48b389e6 0xb5416d83ba91eb 0x240605c82208777) (w 0xa2a3fec4430ff9 0xc544064917846a 0x3ac187856e901b 0x45c1e280b7016a)) (q (w 0xf41e240b58232 0x18d4200803d816a 0xffc1d183a109f2 0x18f41b9862d0bfe) (w 0x18cc2f186310c82 0xc3e220830c816b 0x178c31982e50169 0x20ec1b782e6816b))) (q (q (w 0x237c1868305088e 0x16a443f86410832 0x13e429883ff074e 0xc3641386310c82) (w 0xf2187c419061d 0x22cc22582e706de 0xe8c1d084010682 0x18b431a83ff073e)) (q (w 0x178c32084f90bfe 0x3f405a830d0c62 0xb9431988270c66 0x12ba01ec5e30c66) (w 0x62c43140b5843a 0x62c176843881fb 0x18cc44b864085cb 0x65421c403d807a))))))) (q (q (q (q (q (q (w 0xc3617488f885cf 0xe622b7c1950319 0x22d42f145ff86e6 0x18b4094862a8c5b) (w 0x16a419e80630bc6 0x2174300837505ea 0x242c07b83f90822 0xf40a3862f0c6e)) (q (w 0x209e389852e8c6b 0xfe419e82f5077d 0x18dc01e890b01ee 0x135c440487f8c5e) (w 0xb8c451863d10fe 0x242c07b83f9067a 0x21fe3178637007a 0x220626b80b10bfd))) (q (q (w 0x21fc44bc0631169 0x4740a285e30b52 0x3dc1fc840b081e 0x18bc31b803d1216) (w 0xdd431685a890ff 0x104417a833d00c6 0xfe443f83e10c02 0x18dc01e890b01ee)) (q (w 0x49c2f146018c5e 0x10441ba85a90c02 0x18dc48580f707f2 0xf8431a85890c5e) (w 0x18f22c4c03d10fe 0x18a41e28373100e 0xfe419d83050b0e 0x18bc31b890b01ee)))) (q (q (q (w 0x225c32084f9007a 0x4740a285e30b52 0x21fc1e686310b12 0x135c30f4587807a) (w 0x3dc1fc839f06e6 0x18bc31b803d1216 0x190431883d509ee 0x18a22c4c5870b8e)) (q (w 0x203c21588170e2e 0x224c25188b90c7e 0xc5416a8883066e 0x3dc2c4840b07d2) (w 0xfe431786371216 0x190431884f706e6 0x161e2c3803d0b8e 0xf42c388a30c79))) (q (q (w 0x161e1c682e0807b 0xf632088530079 0x125a2c4c37311a1 0x15a22d4c2e1063e) (w 0x146c3dc4601869a 0x1064380461f8a4e 0x9c04d81588c53 0x18be1e8865a8c5b)) (q (w 0x196a31ac3d1108d 0x6dc144463790e6 0x19061ee88468c7f 0x178238bc1b90515) (w 0x106423748538756 0x224e1e8864a90ff 0xe9c44bc3ef0805 0x1f563ea81f49167))))) (q (q (q (q (w 0x58245ac203056d 0x15320b0c1fd03fe 0xb820fec0e701d6 0x102c0ffc3e107be) (w 0x22e61e988d28a9b 0x1baa464c4d51191 0x90c14546eb8612 0x3430248d18512)) (q (w 0x1912469c6510022 0x224c32d488f911e 0x8c0f7856e9127 0x237e09886448adf) (w 0xe7c47cc88f0bc9 0x242e44985290a32 0x1914058812d0df5 0x189c03985e50b16))) (q (q (w 0x115c21b86530902 0x14a424f84970ade 0x10de03183f9066e 0x1bbc490c8810cad) (w 0x195423e86530bca 0x1c0c294864b086e 0x19341da83f90b56 0xbfc17a82f91216)) (q (w 0xe7c328864905ae 0x1c0e00388d2886f 0xfe432683d111f1 0x192c2948519073e) (w 0xf4406e48d38cb6 0x147c28c885a81bb 0x22042f2485b8976 0x216c32683750b56)))) (q (q (q (w 0x192423884730cb6 0x195c294839f0ca2 0x216c25d870e90b7 0x149428f80dc8e1f) (w 0x215a06ec65b0a52 0xeb42b488ff0882 0x194432480dd0c9a 0x3764698657073e)) (q (w 0x196c06e870f0cb1 0x195c2928519073e 0xe0425840dd8c96 0x20cc06e438b8716) (w 0x14641cf863681bb 0xfe432688df0a52 0x37632580dd0bca 0x17943268893111d))) (q (q (w 0x234c299463787f2 0x193409788728e1f 0xb84380858b075a 0xc2422f80730bca) (w 0xcdc19e865b0c96 0x194c313870f0a62 0x37432a847d08fe 0x14641cf86510c92)) (q (w 0x45a06ec4370a52 0x1bc0fb470180c6 0x216e10881f48e1f 0xff2447c1b90511) (w 0x14a428c839f1126 0x16ac419892087fb 0xe7c1fc80f7075e 0x192432880dd0a52)))))) (q (q (q (q (q (w 0xd041fe48938bca 0x224c32680dd07fb 0x1dc424981f481bb 0x10641c548938372) (w 0x37606e864a91bf 0xcfa47cc20b03e9 0xe041bd492180ea 0x249648c86569247)) (q (w 0x14a4292839f0832 0x1eca493c0dd05c6 0x6ec493846b0fd2 0x1d432a847d0ca6) (w 0xff432647b38c96 0x64c0fc43fd86b2 0xff43d947e98fda 0x196a1fec0750676))) (q (q (w 0x242c32647b38e4a 0xc2c46983fc9217 0x146431b833a87fb 0x192a31bc30b0a52) (w 0x1064469c6571232 0x14a429283d7124f 0x194c31b833505c6 0xff4313848101ba)) (q (w 0x140c46943d7873e 0x14a4292839f07ae 0x24921ebc0dd05c6 0x14a4292839f11be) (w 0x18de32980dd05c6 0x192c31b85031249 0x19541eb834f05c2 0xff4313848108fe)))) (q (q (q (w 0x14941cf86510c92 0x37417184370a52 0x14941cf891887af 0xff606e82e30a52) (w 0x18de32585030cae 0x1dec322871f0f65 0x179432181fb0422 0xd3c2398771093a)) (q (w 0x11f424086550c4e 0x1dc618485190ca6 0xd3c239842b092d 0x236446947b38906) (w 0xb8c49348d385c6 0x10d40bf8010924b 0x195c31184eb0986 0xfe432583bb1232))) (q (q (w 0x14a4292839f0ca2 0xbb430282db05c6 0x249429983d701ba 0x14a429288d308ee) (w 0x195423f86270612 0x18dc1cf87710f66 0x11740fc43bb81ba 0x195c1fe864a87af)) (q (w 0xcc401583d687fb 0xd6444188050f16 0x195406e83f90ad2 0x194c240862708fa) (w 0xb8431b83fd11be 0x192432884370776 0x23fc2b440dd9216 0x8440fb43ad875a))))) (q (q (q (q (w 0xf5e0bf84348777 0xa1a1fec6510e05 0x21741ba4437846a 0x1c0e2a3852e8c6f) (w 0x24c0884771854a 0x66c0c94093821a 0x236420c88be8f67 0x8ac26184b2917f)) (q (w 0x242e0bf81f291a7 0x2496144809d0509 0x17a2ffc4d70bfd 0x746084810b03a2) (w 0x249e07083f5022d 0x15e40aa84fb083d 0x1ada20fc23f0aba 0x13ec27b86650462))) (q (q (w 0x4de09b85c28abb 0x13ca2bcc8fb09e5 0x1f6c21d48c7918e 0x26604c815c8fb7) (w 0x12dc2588245046d 0x24a6103872491f7 0x7e2495c17704a9 0x1262496c15b02b2)) (q (w 0x66c0c6492f8392 0x20aa0c6c4330876 0xd742ca482b826a 0x24c610182010d6a) (w 0x2476237891d08cd 0x11ea499c2030e71 0x9421d493583a6 0xbac3f749378046)))) (q (q (q (w 0x24e622084348fdf 0x24ee20883df01ed 0x125a17bc2f70f15 0xc5c237493d8896) (w 0xe2c311431788d2 0x1bcc3b786448717 0xac415685e48de7 0x24fe2f086788edf)) (q (w 0x19ec2f4812f0b1d 0x55e26f81569283 0x23b24a1c47508d1 0x11fc3e349458ede) (w 0x19ec34186890cf2 0x9b439789450e9a 0x192a397c11d0ede 0x137c437476f89be))) (q (q (w 0x444043872e928b 0x10ec079803b003a 0x1dec19382ed03ea 0xa24027815d126e) (w 0x73c0ea81d308de 0x20a44a1845108d2 0x6cc18b82e1070e 0x1cac41682410dea)) (q (w 0x108c16484b30142 0x14cc258838b09e6 0x1cbe2a286d48077 0xee01d82d70c45) (w 0xc5c23489350511 0x34003856a926b 0x17cc008456b8d86 0x340038608928f))))))))) (q (q (q (q (q (q (q (q (w 0x1c30949498cd2 0xa9c2f2494b801a 0x56c0ac81f2854f 0x25360ba800d000e) (w 0x253e2af85f30019 0x251c4a785f3000d 0x7cc02388c0928f 0x444a448c183ea)) (q (w 0x253e0ba815a9293 0x25324a8c9251181 0x2544144494d8022 0x25344a9c1ab12a3) (w 0x1d924aac5ed0be6 0xaea388c711054a 0xdcc25642bb826a 0x24dc40085f48ecb))) (q (q (w 0x12ec25585270a36 0x17e42fe85270a46 0x61410e823103f2 0x17ec2f68763050a) (w 0x72c10585f70a0e 0x255e4a385e70386 0x170a4acc50712a9 0x256414682990576)) (q (w 0xaee10389470a36 0x7d415d80730b09 0x143a15dc9470356 0x17e42e187d1052a) (w 0xa0c28288c101de 0x1e9c23881d312aa 0x95c2fe82bb0bee 0x146c4ab81f3030e)))) (q (q (q (w 0x6ac2f985ed0a46 0x1d242f485e7128e 0x98c133825f0f32 0x4430642bb8e22) (w 0x6ac0db800712af 0x146c400495b8cfe 0x12ac49b48018a4e 0x1c00689568957)) (q (w 0x82c46049578cfe 0x7e4255876292bb 0x257434188010d02 0x8c412b86850976) (w 0x148c1428289043a 0x99c34386770a4e 0x1e643a4865d12b6 0x1c4412f826312ae))) (q (q (w 0x12ae15d82a50d12 0x12aa4aec3d50a19 0xa943a4865d0a0e 0xdcc31d44ab8576) (w 0x19e42e6852d0a46 0xa0c28280ef0d0a 0x256c255822f124a 0x98c3cc87490cba)) (q (w 0xa94344871104be 0x200434144ab8576 0x61c25d86810f4e 0x19fc28281f30d0a) (w 0x2124394452d8d0e 0xf5440f48018966 0x27c33c84b5103f 0xa2c23488c10836))))) (q (q (q (q (w 0x148c28d818704ae 0x7cc15286890cee 0xa640e985cd0a5a 0x1a24255828d0396) (w 0xa9432e895b12ae 0x97c13382630576 0xaee3a487990e22 0x12ae14581c5050d)) (q (w 0x10ea296c2ed0059 0x106421a495b8832 0x2586123828492bf 0x258e0ce819703e5) (w 0x7e24b2c38306f5 0x1fac1444967835e 0x9044b049698356 0xf441e985de92c3))) (q (q (w 0x25b60ac825c92d7 0x21b230bc6170d05 0xdc42e6496f87a2 0x10de282843686e3) (w 0x25ac2e883dd0d5d 0x22a61a588a892e3 0x41c085832100bd 0x25d60dc846e92e7)) (q (w 0x25de2c582a10b1d 0x258a3d7c9710f5d 0x27c25a49798372 0x7da21bc4370a0a) (w 0x1c3a4bdc9370312 0xf542f7417d82fa 0xd841b382e08e1f 0x8401381f686c3)))) (q (q (q (w 0x83c105894692fb 0x11ac281841a92ff 0x5bc4ac498188da 0x25660e981cf02d2) (w 0x17f425a881f0bdd 0xa64460809f0b86 0xa14145828d0396 0x250a40fc5ed0462)) (q (w 0x11fc2474983835e 0x7240e781f2891f 0x137c13385e4930b 0x13e42f749878ebe) (w 0x8544a349898bfa 0x110424c498b8426 0x1c262808708931b 0x23a24c7c36905c1))) (q (q (w 0x1c7431a499187f2 0xbfc22a471d87f6 0x17ba278c4f1034a 0xbd4377499387a2) (w 0x2c48e42ff85fe 0x26560c0817f046e 0x12dc261887d128e 0x106428185ed0962)) (q (w 0x26660508922932f 0x137c4cdc73f072d 0x130c4a381810bca 0x265c1b789990966) (w 0x11dc20c8317073e 0x237c170830911b2 0x26662f685f30a06 0x10d21c5c5030715)))))) (q (q (q (q (q (w 0x10641c584eb1332 0xe2e17482ed05c6 0x10642618899128d 0x106416d862289d7) (w 0x157c18588bf0a06 0x13ac25988a50142 0xbb420c85030716 0x157c18485568717)) (q (w 0xe2c0e481b511b2 0xbb428185f30bda 0xddc2af438b85d2 0x11bc18b830b05c2) (w 0x140c2f985ed0716 0xe2e17482ed0832 0x251c275c4490869 0xc2446c8477132e))) (q (q (w 0x130426182e1062e 0x17cc2f6838b0962 0xba417684190a06 0x13e44ae85c28717) (w 0x92c04f85ef021e 0x25431184b90996 0xc8c2fe885506f6 0x236429e8471063e)) (q (w 0xb6c24183090bee 0x17ec20c85030be6 0x17c41d283968aaf 0xc2c28188bf0fe6) (w 0xdbc1bb873f0abe 0x106428188df1052 0x11144ca8434872f 0x22fc0e4887d128e)))) (q (q (q (w 0x140c2f688d908de 0x9e42e1487d8832 0x6fc13f81c7021e 0xa9c2f384f9043a) (w 0x251c222849a84ff 0x117413f898312fe 0x9fc405846884ff 0x14d43f985f107a2)) (q (w 0x170a13fc30b09f2 0x20840ea81d3021e 0x17f427c847108f6 0x6bc22a8890854f) (w 0x6840fb480b82d2 0x251c0df817f086a 0x9fc15387791016 0x1c84119809d0bce))) (q (q (w 0xcc4192830b0abe 0x17bc2fe853510fa 0x12c425c84c5071e 0x20a446f8849072e) (w 0x17ec3af855705c2 0x17b417682e90716 0xb8c20c85030be6 0x11cc22182e084ff)) (q (w 0x115416a88be8663 0x12cc42484c30662 0x23640c68947044e 0xc02881bb036a) (w 0x66c28185f30bda 0x9fc37784190876 0x157c0c481be836b 0x12c425980a10456))))) (q (q (q (q (w 0x106421d816f0492 0xe2e28181b504fe 0xe2c1c284ed0995 0x157a1cbc27f0dde) (w 0x155e05084ed8c42 0x6d42ab83970965 0xe2c4a381b30a06 0x1bbc20c843b0336)) (q (w 0x8cc0c6439784fe 0x13b621d84ed000a 0x6cc2768397096d 0x6d41c58947035e) (w 0x106421d819b0a06 0x8da0dac27f0dde 0xe2e0b7818712b2 0x11bc13f830b09d9))) (q (q (w 0xe5e2818419036a 0x21c2c282050919 0xe5c118818d126e 0x12cc1c585e308fe) (w 0xb5c17d83010996 0x10ec0cd843d08aa 0x14dc238827f0dde 0x73c0b785fd0bee)) (q (w 0x11a418b847b03aa 0x8162818419036a 0x111c17084c10075 0x6d418b827f0dde) (w 0x17b42f984190a06 0x13b402782a68603 0x17bc18082310bce 0x2124258838b070e)))) (q (q (q (w 0x111c17084c11052 0x11ec29b816f040a 0x1bbc2f985ed0bee 0xc5c234827f0876) (w 0x106428181b508de 0x90442442058bfa 0x250c1988947054f 0x66c2f985ed040a)) (q (w 0x11a413f86ef0876 0x8162818419036a 0xcc44a3822d1091 0x66c2f985ed1286) (w 0x11a413f86ef0876 0x8142818419036a 0xb5c2608628845b 0x215422382e08603))) (q (q (w 0x17b405084b10602 0xc5c13f86ef0be6 0x81420c8503036a 0x5bc23d4205845a) (w 0x212417084470996 0xc5c11682050966 0x9fc37781b508d2 0x140c2f985ed0832)) (q (w 0x81602780f8836b 0xfe41ad80730675 0x179c27d85fc845b 0x208c3a1867a84ff) (w 0xcc63d686328603 0x16d21c5c2fb08a9 0x1ae21cbc3a50752 0xe5e1cb85bf074e))))))) (q (q (q (q (q (q (w 0x12362de83a70d6d 0x1260fb804903e5 0x13b616a83750e75 0x17d42abc1b50bf1) (w 0x1cee26784cd0c43 0x7da3a1c5030075 0x13ca0cdc1a10336 0x109c16f8423077a)) (q (w 0x6dc04c47ad85b2 0x17c2405c2870512 0x50638f85850282 0x11b238fc04500c1) (w 0xb6c1de431d863a 0xb24316482185aa 0x208e28188d88c5b 0x2502414c50311bd))) (q (q (w 0xb1c3ac487d8282 0x2036164880c8eb3 0x1c9246cc50711c9 0x141448b48df8a76) (w 0x1bd600886f491cb 0x107a469c50511a5 0xd5449e441f894a 0x153e29a854e894b)) (q (w 0x23e248bc3f30bfd 0xfd431d493d835e 0x9e627c82788c77 0x1b8238ac3f50e29) (w 0x135c48c46e185b2 0x222e08f888a9233 0x1dc2453c3f7114d 0x148c29043f187e2)))) (q (q (q (w 0x21563cf88548a43 0x218230dc3ef0c35 0xfcc45848618a72 0x230e29a88c29163) (w 0x24a22b0c2bf0ac1 0x141c47549298a8a 0x22fe28188be91d7 0x19024a0c2a10e15)) (q (w 0x14d441c46418272 0x21de1fc88769073 0x22da45dc5351175 0x14ec28843f787ee) (w 0x256629f82b4916f 0xf121e5c3f30795 0xfb420043c587e6 0xfd61fa88808803))) (q (q (w 0x100a440c2a10571 0xa8c385495d8a7e 0x121e294848692ff 0x2442294c4d30fb5) (w 0xfb41ff429f853e 0x231e26c88c68fb7 0x30606080050185 0x18ea061c1750de9)) (q (w 0xfbc0ab463b89f2 0xaae155871482af 0x229a1f7c3f31231 0x8d421b46f5855e) (w 0x1c561f688b8886f 0x20e2453c5451281 0x13441fb483989ee 0x1c962a3872487ef))))) (q (q (q (q (w 0x162245cc13f12b1 0x15144bf458987e6 0x121e28c84869223 0xa7a1f9c3f30979) (w 0x151c434429f8a8e 0x14663348948897b 0x132e42484cb0965 0x14ba434c18511e1)) (q (w 0xa5445b4919854a 0xac21787b29283 0x3c009860c885f 0x256623281f49293) (w 0x25fe21184250931 0x5924cac09f096d 0x89c1198957035a 0xc141e541ad9292))) (q (q (w 0x11524cbc33b1293 0xf2a22ac43511c2 0x1d42af499986e6 0xc5c23d499d80ee) (w 0x44496499f88d2 0x3400885749343 0xbca4d1c6c5000e 0x86a4d2c0030616)) (q (w 0x245c35049a7913a 0x124c23349a98d6e 0x26ae04b80f28927 0x1824d6c1af03e5) (w 0x116424c43238646 0x26c61ea854e935f 0x20024d9c5050509 0xf5445849b58462)))) (q (q (q (w 0x12ec36349b781c2 0x15aa4dcc6c50d86 0x442ba87470976 0x26e64dc8007001a) (w 0x57a4ddc00501e5 0x1084003800d0022 0x26fe0c38454937b 0x5624e0c2230185)) (q (w 0x12ec36849c38022 0xb1419b49c58daa 0x6e44a8491b9236 0xb4447549c78a0e) (w 0x27024e4c2cb058e 0x272e14582890532 0x26ca4e6c06f03f1 0x25c14149b38462))) (q (q (w 0x72c4ce822f120e 0x273e0d581f303f2 0x1e624e8c50708d1 0x274e3a485e70372) (w 0x141c234881f0835 0x61c0e985230a36 0x179c0d581cb03e6 0x1e6412389470e92)) (q (w 0x1d2428385e6903f 0xa1412b89ce93ab 0x1d242f381ab13aa 0xa124e7c81f0f32) (w 0x27563a485e713a6 0x27524ebc3a9122d 0x207c4e789c10a0e 0x207e3a485e70be6)))))) (q (q (q (q (q (w 0x6740cb89d303e5 0x207e388881f0f32 0x1faa175c2eb0671 0x7e24e7c28b008e) (w 0x273c14249d3830a 0x27562a785f8939f 0x27664cf81cf08d1 0x17ba461c3a91185)) (q (w 0x11f42fa49db8bc2 0x277e1d283fe93bb 0x26f2437c86f0bdd 0x26f24f0c96112c6) (w 0x243a4f1c26104ca 0x442d3490f8882 0x16dc00385b7001a 0x279e0d5892493cb))) (q (q (w 0x27a6008800702b5 0x974123819702ea 0x9ee3a4827a93d7 0x17423c7c78f0079) (w 0x45c15589ed81be 0x27c6220889093df 0x1f023d1c0650f45 0x3b44f647c189fe)) (q (w 0x27ce1d3891693db 0x136412849f58166 0x1c30a49f7843e 0x17a4fcc00d0022) (w 0x27ee088810b0082 0x27f607180ed0b85 0x179a4ffc0e10b95 0x16aa500c5ad0162)))) (q (q (q (w 0x1652501c0b90162 0x52502c1270256 0x1ac44fc4a07801a 0x44003856493f3) (w 0x15aa504c6bf001a 0xd7424f456b8022 0x3c00980f89417 0x283e05c8252941b)) (q (w 0x126a508c1b31365 0x4a415a4a1386ba 0x1e2620a8788942b 0x1aea50bc4fb0d75) (w 0x1aea50cc6b50a6e 0x1741f14a1b89f2 0x14ba50ec10b020e 0x286c3504a1f8902))) (q (q (w 0x288603286fa9437 0xdcc4084a238b2a 0x2896152881e9023 0x13ca513c2b1103d) (w 0x1a0a514c4270846 0xaca36ec7fb0dba 0x8623fdc5770e5e 0x67e0448085033e)) (q (w 0x8662dc81290be9 0xb2c16482d310a9 0x28b611884b49457 0xf22404c16f1011) (w 0x61c4c24a2f8a02 0x3b40328116930b 0x28ce03182aa9463 0x1152431c18910c5))))) (q (q (q (q (w 0x273a0cdc4350336 0x3bc14349cf836e 0x28de03887ba946b 0x7d251cc1bb03e9) (w 0x6544484a3b80ea 0x1dc0c281f69123 0x13ec3a488a0947b 0x3a42a448a18522)) (q (w 0x28fe0fd88de81d3 0x1064275c17f09d5 0x290e3a482b49483 0x14ba522c2910a76) (w 0x292627d8a478e92 0x1042525c73f0a5d 0x18dc526c3f906b6 0x24a2527c3f90c6f))) (q (q (w 0x13ec1f84a51825a 0x12dc424837a94a7 0xd7e457835e94ab 0x292a3e9c7490fa5) (w 0x14dc45445358a6a 0x93e0bb824e9153 0x10ea1a6c34d06e9 0xada457c1f7066a)) (q (w 0x8c3d94a578a8e 0x29663a486f88f67 0x1f022a2c5450571 0xebc1b047c18e92) (w 0x287a1b0c40d081e 0x80c46f4a5b89ba 0x243e20c890e94bb 0x12743d5831f05c1)))) (q (q (q (w 0x21fe281887e94bf 0x3a213bc74904ed 0x21742b440e581ca 0x1cda074c3f9149a) (w 0x15a4208473787f2 0xf7c1f080f714c3 0x10441f0856894c7 0x28411b43e1881e)) (q (w 0x297e1c48a5e846f 0x7da532c359093d 0x299e5198187147e 0x11b2534c1af08d9) (w 0x24ca535c1c3039e 0x23da499c5470522 0x11e624e849f08f2 0x11e41b1c363131d))) (q (q (w 0x23de02d808888f3 0x226a464c7491191 0xda43f8489b834a 0x110c1b4849e8fe3) (w 0xa443a4884086d3 0x29b62b4840c931f 0x2321b0c14906c1 0x34c088408d81ae)) (q (w 0x34e0cf80850396 0x1b5a06bc4f70d55 0x17ba537c4d109ae 0x29c6388864b141e) (w 0xf4432d8a0f0bf9 0x1ab2538c71114e2 0xffa539c6db07a2 0x7dc0bb871914e2)))))))) (q (q (q (q (q (q (q (w 0x29d629887f494e3 0xf4432586f50bdd 0x29de031830107fe 0x29dc32d86f50bf9) (w 0x17843254a7780c6 0x1b9437a85e894f3 0x19437285e894f7 0xc0453c8a7b94f6)) (q (w 0x1944554a7d8e22 0x1a2432d85fd1157 0x19437a4a7d94fa 0x1c4415c893e94ff) (w 0xae4344493f83f6 0x24fe0fd893f0e22 0x238a540c8730cf1 0xffa471c531036e))) (q (q (w 0x22b41434a838f5e 0x36c542c21d115b 0x161405c857b04a2 0x14c408e858b12ee) (w 0x164a128c4d10b1e 0x29dc53849778bc2 0x24fc53e803d14e3 0x283a53bc2bb0602)) (q (w 0x19419881f702ee 0x17ec37a80630fba 0xc0453b83a50eaa 0x18aa198c7190576) (w 0xe9453d893f14e2 0x47419886870c8a 0x167a198c2bb0602 0x253a128c33104a2)))) (q (q (q (w 0x7cc0fb81ab00ee 0x22b2198c7a1120e 0x26e427347a184ae 0x1e840f9881b0356) (w 0x5d449647a18a62 0xcc40fa81850356 0x3c4077811700c6 0x2552198c7a101b6)) (q (w 0x1f743d0833101fe 0xf2198c531023a 0x47419887a18dca 0x25b2198c14f0602) (w 0x5d40088007001a 0xe9419848ad9382 0x1dc0fc433189a2 0x6ac3b18185125b))) (q (q (w 0x43a3b1c2990a62 0x253e4e5893f838e 0x1a6c4d187630f41 0x53c180811d0662) (w 0x1d8c004860c8663 0xa6429889e711c6 0xa64298894e8f43 0x1e8401e806511e6)) (q (w 0xcc433f85e912ae 0x33415d811d029e 0x94412f8263019e 0x167c1d28976819b) (w 0x33608e80cd0b42 0xa72128c4451415 0xcc6143828b038a 0xc0454147a18a62))))) (q (q (q (q (w 0x72414448f3874a 0x20fc2ee494f83a6 0xaec47986870db6 0x33608e80cd0286) (w 0x28943eb8a2514e9 0x1f5e3ab85f10172 0x1f5a4b6c07703ed 0x17c4180864d119a)) (q (w 0x98c4fc47d78cf6 0x14c414382970532 0x12b41b986a092ef 0x12ec2ae821d0eae) (w 0x1ae44bb82310d6e 0x1d8c37286328abb 0x1f5c131825f13f2 0x19ec180811d144a))) (q (q (w 0x25de06685950d22 0x53a4dcc773107d 0x26e42e9497792ee 0x174a4dcc6bb0cf6) (w 0x29c635d867b107e 0x19ec4bb8143144a 0xe72066c11d019a 0x164a15ec2bd0582)) (q (w 0x113424f497780ca 0x1cd6100873494eb 0x7ec10088c10079 0x17dc0da89dc94ef) (w 0x29ee512852e93bb 0x2453bca770571 0xa042bd858b0c0a 0x6cc1fe428181b6)))) (q (q (q (w 0xa04142857b14fb 0x3bc07f80db0a62 0x17a140c11d01e2 0x71c02180c305ba) (w 0x14c43ec8289021e 0x14c408e82810fea 0x6cc53b405f944a 0xa062f68a2501de)) (q (w 0xa64140893f0511 0x33c02f8585128e 0x14c408e826904d6 0x17e0a180cd0602) (w 0x33e1ff83930229 0x14421c9c0750fd9 0x17a3fac3d109f2 0x195a02fc0cd04ce))) (q (q (w 0x35a49fc4df09ae 0x15ec32d40d789f2 0x2a0e41f85c894ef 0x47453b80db0af6) (w 0x2a1e512805f01b6 0xf4039870d10b5 0x277425e85f50902 0x2a2614a8a250a5e)) (q (w 0x13e4544883d0bf1 0xc04139870f0bde 0x137c2fe85c301b6 0x4740a78a870bca) (w 0x22da387c05f019a 0x6e44e64a878972 0x2a2626f8812939b 0x1e845418a8b843a)))))) (q (q (q (q (q (w 0x33408e82a504d2 0x17da546c70f00be 0x120423f85f5097a 0xf40398968951f) (w 0x251c14a852f151e 0x14c408e814f0b86 0x1742548c2a109be 0x9ac54884f9107e)) (q (w 0x334180811d04d2 0xa84546870f00be 0x25ac1ee85d08e1f 0xf7438785e487bb) (w 0x1aba1eec05f151a 0x72c4c6470f8f9e 0x474387496b83a6 0x1f3c2ef470f8bbe))) (q (q (w 0x5f6106817c951b 0x17c1ee870f0cb5 0x33a02fc3dd0bfa 0x13f435743dd81c2) (w 0x99c02f470f8db2 0x19408c405f819a 0x1d3440986449523 0x255a549c5e9043a)) (q (w 0xa1c14b829904d6 0x2e441885311526 0x2a4e38885e90c8a 0x2a4a54ac4f90cf1) (w 0x1f3c33c4a93823a 0x2a5e2f485cd023a 0x2a5a54cc0b91061 0x17c06686451526)))) (q (q (q (w 0x2a4e13380cc80bf 0x2a642f8405f80be 0x2a6653f8632952f 0x27e2319ca910c65) (w 0x6dc03a82990fda 0x27e2471c63311c6 0x2a6403b896904d6 0x8ac11a88e30c2a)) (q (w 0x8d605c8531023a 0x14c411c8297111d 0x1bd403187ec91c7 0x14c4492829913f2) (w 0x193447182290372 0x47411a8a7f007a 0x2a5c32685f10b2a 0x20c2114c64d023a))) (q (q (w 0x6e401e4235823a 0xa2c143828d0e6a 0x17c4298811d046a 0x17c40a780b90452) (w 0x1dcc33d80cd0602 0x33602f85950c9a 0x8a62e987cf0d41 0x3340a185f1023a)) (q (w 0x17e549805f0c9a 0x160a066c9770de9 0x8d63e786f500ca 0x1ab23b9c75507fd) (w 0xe942cf483193be 0x121c2fc48e387fe 0x1c3a53fc5f713ba 0x8a4326470f81ae))))) (q (q (q (q (w 0x1dae298876a8453 0x1ab2548c4490871 0x277c2fd4a93874a 0x4140808286952f) (w 0x29f254cc3e50a62 0x41408082891516 0x9a402f8531029e 0x2a0c3224a7d84d6)) (q (w 0x2a2432d4a839516 0x87453e81431506 0x17c54c8711023a 0x474409877294fb) (w 0x1c6402f8301079a 0x2a5a3b9ca7d043a 0xa240d9894704d6 0x14c408e81050202))) (q (q (w 0x20fc2e14a7d879a 0x1dcc2fe85e914fa 0x4743888a990482 0x99c3b9c30100be) (w 0x88c0d989a294fb 0xc041e6811d13be 0x17c08081050512 0x1dcc53e82630a62)) (q (w 0x17c54c805f07ca 0x18ce0d586328ee7 0x27e24efc3e500bd 0x16543e5826b0c66) (w 0x4140a181010512 0x14c408e80b913be 0x1dcc33d8a250be2 0x99c326410580be)))) (q (q (q (w 0x1f5a082c773020a 0x1572319c773023a 0x41431983e50202 0x17e02f87730d76) (w 0x40626f84db0ca5 0xd742268215093d 0xf9610481f4820b 0x11fc354455d8356)) (q (w 0x280c05985a48c67 0x8340bd81f68ee7 0x5ec0ce81f68faf 0x5d400689e893bf) (w 0x336066864a93d3 0x29f6008800d01e5 0x1bc640b82c70de1 0x16120f3c48103cd))) (q (q (w 0xc2c23648178dca 0x13a417187949507 0x5dc0bc86a70736 0x192c05c83a5141e) (w 0xe6e38c85ef0d5a 0x1e56131825f1159 0x2a0e29881bd1505 0x1b0a067c0cf0a5d)) (q (w 0x85424c479f8f3e 0x1b0c2b54a8b889a 0x2a5e26e860e8ad7 0x164a200c3d10801) (w 0x253a54cc5a107a2 0x264c2fe494f8a62 0x176414a86d49327 0x2a7602380f29537))))))) (q (q (q (q (q (q (w 0x2a7e2ec80e10d51 0x2356298829711a9 0x2a8606189e90515 0x27a2551c28d0e69) (w 0xf642b34aa58366 0x249c2e443d987b6 0x1ef435743db8c96 0x22842d045678ba2)) (q (w 0x1944bb81e30b1a 0x1abc14887348f7b 0x1632553c6630b26 0xaac32188ab9156) (w 0x2a9e3c78aa70f7a 0x2aa60768501019d 0x190c4a2c9450ce5 0x2e4110858c9557))) (q (q (w 0x190a556c82f00ca 0x33455682ab0dea 0x1be42c64aad8f1e 0x1e3c417806509be) (w 0x17c08e8aac8df3 0x29ec1488a8e955b 0x140426f85fd1326 0x1cf42f285e70bde)) (q (w 0x4740a78aad0be2 0x53e02f82a90f1e 0x1abc319829f0d4d 0x1cf63c784810cc6) (w 0x19b433582950979 0x228253dc6730b96 0x15ec08b865b03c6 0x120439e8a7b01da)))) (q (q (q (w 0x198a0f1c78f08fe 0x1aba39ec643128a 0x1cf4554876f10f6 0xc043d7822903c6) (w 0x1f3c2e541e38552 0x1a8448086648453 0x14ba43dc64d0e7b 0xf4c4a2c547151e)) (q (w 0x179c26f8501051e 0x17c42f285ef0b86 0x4740a7814303c6 0x53e02f82a90f1e) (w 0x17ec2fe83a513b5 0x190c45585e6851f 0x240451085929157 0x162a40bc8170172))) (q (q (w 0x205c32585e51462 0x1e3c08e88ab0f0a 0x205e02f814f0552 0x22ae2e487150c95) (w 0x1e3c1cd89010451 0x8a63c2873d0552 0x8a432687551155 0x170c3f185e68453)) (q (w 0x50c3c282a90452 0x17c08e814f102e 0x19e448085e8829f 0x197408e86450453) (w 0x15ea0a7c05f029e 0x99c0a740df81be 0x149428f8764829f 0x1cf654c8aa88737))))) (q (q (q (q (w 0x164a3b2c06512ee 0xaac357473d8e7a 0x8043f1c7390522 0xa7a39ec7650e7a) (w 0x17dc2fa85fd1326 0x17da3b2c47f0902 0x136c2fa829f1266 0x14042fe89930a5e)) (q (w 0x21ca3b2c7650bde 0xc9c24e4817874a 0x24ce2f086729157 0x19c41d28663023a) (w 0x164a4bbc14f00be 0x8040ee85a11142 0xada0eec7bd0fc6 0x7844f747bd8f2e))) (q (q (w 0x4740ee81430f7a 0x1f8e27d86ae8f7b 0x50c4b88aa90acd 0x25dc08e87bd0e7a) (w 0x159e02f82a90f1e 0x1cf615581e111bd 0x1aec3dec5010a5e 0x159c3ab86650d42)) (q (w 0x17c154878f023a 0x4741474567829e 0x159c2f88567029e 0x28c42c7428f8602) (w 0x50c1b84567823a 0x1e3c08e86790ace 0x1a1c1d2865d0552 0xa3c33d805f029e)))) (q (q (q (w 0x17e180828f0bd2 0x19e20a7c8df0d5d 0x4c42bd428f8556 0x29c48782388553) (w 0xa240d989730152 0x8e629888d9050e 0x8e41468a990979 0x166415480db0473)) (q (w 0x4c441780650b36 0xa9401e848108fe 0x4c4152811686e3 0x1bd21b8c371097b) (w 0x151c37245678262 0x20be152803d0262 0x20bc2cd82390b31 0x11fc098837101b6))) (q (q (w 0x99c152803d0902 0x2e4325423980be 0x228627c865a86e3 0x2e426d890f8a5e) (w 0x1b924b9c547054a 0x25de0988547054a 0x27be2c984f90b41 0x25dc2c584df0e05)) (q (w 0x25dc4f782a5007a 0x14ba518c2a5007a 0x99c5184a7b8e1e 0x2a641ff42398472) (w 0x151c4bb859f074a 0xa9401e82390262 0x151c15282b88473 0x8d42c549778262)))))) (q (q (q (q (q (w 0xa9401e882f0b26 0xf6211ac2390262 0xe9425f83490002 0x1a2c2e886ad1062) (w 0x4c42a386a30c22 0x6152803d00ca 0x151c2ee88170bbd 0x19400089270262)) (q (w 0x99c09882a5007a 0xf4c13388e28003 0x151c00085930b06 0x611c82350262) (w 0xae211ac2691379 0xf40f081310a8e 0x25843124239854a 0x27c424b847508b2))) (q (q (w 0x1e0c367835d020a 0x10ca1a4c5310daa 0x21321ecc2cb058a 0x20be1ae84bf88ea) (w 0x159c32a865307fa 0xff6240847f04d2 0xa9401e823904d6 0x151c152870a9063)) (q (w 0x5e450748e38262 0x11dc0cf4a31854a 0xb84378835100ba 0x10643a1830d0982) (w 0x1dc406b84779392 0x1a9c35786a5090a 0x2114109823481af 0x35c354835d13e2)))) (q (q (q (w 0x18c51886a704d6 0x20c432582a5007a 0x192c09886f50ede 0x8d61e1852081af) (w 0x18921e1c21311ed 0xd7408283c304d2 0x18c3b884f90daa 0x4c4152811911c6)) (q (w 0x23de2f0865a8a43 0x1c3a290c9730a41 0x11de36386cf08ee 0x11da11ac23507fd) (w 0xf4290877109f2 0x11de2428063054a 0x25ce15288310e05 0x14844b984f90691))) (q (q (w 0x11dc152803d1062 0x1bea1a4c83101ae 0xd2408c44778262 0x243a1a4c2a50262) (w 0x151c15283490172 0x1df21a4c0d71062 0xe8c1d0875b0686 0x33c073854910e6)) (q (w 0x191c301864f07a2 0x196c01e806700d2 0x20c40988547054a 0xd2426f851d01ae) (w 0x41420c89f081cf 0x148407386548a43 0xd2426f893f0202 0x39c393847681cf))))) (q (q (q (q (w 0x35c1a484df0c5e 0x238c01e40d78262 0xc3c35340e7854a 0x39c354870f1462) (w 0x8e4152803d0ee2 0x1dc427c8a8c81cf 0x39e11c80e70262 0xf4c11c88a1019d)) (q (w 0x39c32585c901c2 0x39e0988547054a 0x1dbc2e4862f07b9 0x39c37a423989be) (w 0xa942a381310472 0xf6c000805f01ae 0x151c152823901ce 0x17c00080d70262))) (q (q (w 0x7941528a0e81af 0x2102073c2a5007a 0xffc29786af0a16 0x151c15286ad074a) (w 0x13e436d41e58262 0xc3e1d287710473 0x79418782350a5d 0x4c42a382a501ce)) (q (w 0x39e09886f50172 0x1d5432d81310c69 0x35c38c80e70c96 0xa940f082b881af) (w 0x1772073c1310a8e 0xc2c02941e58f9e 0xc3e2b88055037a 0x35a1a4c3d1019d)))) (q (q (q (w 0x6c414443db84ce 0x142e14c8a1087bb 0x57c131825f000e 0x3c40778a550842) (w 0x26f2290c2310a62 0xa64265860384c6 0x8c42908287052e 0xe943ed46358a62)) (q (w 0x15d23adc6cd0e4f 0xf0c00347278e4e 0x18cc3a2835d00e2 0x62c29647718d4a) (w 0x14b601780bd00e2 0x1d1a393c75b0e4e 0x1c9c1e886cf0a5a 0x98c12f87710e4f))) (q (q (w 0x120413980f101de 0x1dc629889088eb7 0x20c600684251505 0x14c43528aa51395) (w 0xf0c41848e38ee2 0xc036830f06ba 0x98c47187710e4e 0xa6416f89ea861f)) (q (w 0x28c143828b06f2 0x2c11780a70176 0x11fc298875b061e 0x14ba187c6350902) (w 0x151c152837994de 0x148629087278e1e 0x132c14382990c05 0x180e3b885310462)))))))))) (q (q (w 0x1c9a3adc3a50bc1 0xf418785210c06 0xc3e0988547054a 0x44a290c0031375) (w 0x1b4c4d1860386ba 0x4c4131825f11e6 0xc3c152803d08fe 0x17c00080d707b6)) (w 0xe4f 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,37222907322361427375048855340345466911),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(29,9224493567318718955702),(30,95663820357678),(36,96768768655499),(47,8265145743407100141662),(70,65591900352349801517555852),(73,8117414157133615882380),(76,873796744135131270),(90,6604483882421463040082),(96,12215058583),(97,1026919683100868776),(102,6715263410657795768351),(103,21270122658906428032564200874558349338),(105,2676388908366093767978904646179397409430421644),(107,37222907322363846001491868091142381599),(110,119309226336310),(111,265742616732360733),(114,117570471193471488694116358),(115,4095614069264657670159),(116,75264044999724857205956753),(122,12483526811),(123,1026944424327389378),(126,127008761110663),(128,15436529783),(130,136905372278929),(137,132505111208081),(155,702614870398582801),(160,123154966519841),(167,405359704551063584),(169,1342104577746755594),(170,11289920815357093109778),(171,53331817324569),(172,873790146729820294),(173,873792345753075846),(174,873796743799586950),(175,124804368777350),(176,117269494144196338226946082),(177,873791246241448070),(178,873793445264703622),(179,873797843311214726),(186,107214464712872),(190,96218610016391),(193,4612235510914348630090),(198,8523413684433464967302),(199,1035927981531660455),(200,126455515504774),(201,1035927981128999046),(205,74962256293718159898493070),(207,594274089419844137426158207116),(212,544999333096251417),(214,601694174053664785228046057536),(218,16309346334),(223,837765199746654346),(232,544755278406032920444406988938),(238,3772884751700246585992271324512287),(241,41376765089125431677429437699639738399),(242,74959156740739992966660127),(243,3800308532600855977998),(244,33249260347934903093248014),(254,122407096840658888262115334),(255,8412728729037172129949),(258,111612913737874),(268,1035911484024561697),(272,409860003831472150),(276,35188331962400),(278,123708615549073),(282,2596452991836997541229434981572630),(283,950361788171845811),(284,136347697217627),(285,1089973376486105234),(295,752167662586880050),(296,1085494515601842321),(315,549472143847866410),(316,4612095880082298912797),(317,549472143847800858),(319,12483256350),(320,31074213647093863202019163078264078353),(327,288262813892468750),(335,41377110001486067257503549450413891616),(339,1126033512673747125),(340,436884901674082330),(341,409860003831472142),(349,1253439),(350,64877494820886),(353,125903880405126),(358,14794739153262386675778),(370,127558852468871),(371,1044962120431968425),(373,936859786657513607),(375,69520909383212929630978182),(377,1035949973643051142),(379,128108541304966),(383,133606166700233),(384,1835137),(387,181424519471114),(390,136904701657289),(391,22655762166280251473438406064832420133259671248927),(392,9224218816399394660499),(395,137454121754794),(397,1026942225639678146),(398,1126014819566698666),(401,1067447680156934282),(408,9224214308953087246490),(418,28413114347620815314534414),(420,174245343525680980377828019774692650115098),(422,8412728726838752854169),(431,616567590700032066023480500418),(432,68917073752787108832157841),(433,8892357580805304238225),(434,1126034609567867050),(436,1085494517279621265),(440,100061598179351),(442,8412728726838417309849),(444,74962329616766514150228030),(445,14228807826),(446,16242073746),(453,1117024664621293736),(457,96218677321867),(459,136354475475033),(461,522480786143404082),(470,75264524646614667106132162),(476,9187505488733100589209),(477,1085463728604979342),(481,72845455256526777952116878),(482,549489738181656650),(485,549489187821797402),(491,1044962122311000233),(492,15571148995),(493,41376765180734505741808587180975071263),(494,9224218816400669753483),(496,616563056637872157411526312093),(498,788225053955334286),(499,4169401061505165950993),(503,63228026224710),(504,4501537039220809932831),(505,67103057365634566492741720),(506,517963990832504857),(507,66525956661273),(510,338951480797982483338788203299492105281550),(512,4722929486155488034848),(523,132506252296327),(525,16242229475),(526,136355079839911),(527,14905523218638552064018),(535,128106460790951),(539,1099011912359174291),(543,4612231017211802476632),(551,1117024664621465768),(552,75264635363109006095352008),(553,1117020816129196200),(554,9150666051479267508390),(571,3579091724400834297870),(572,616566985757421325704538464401),(573,131957301805228),(577,137455128559821),(579,2535603294400293739227754827317336),(582,1089994265327452249),(583,4722875446807511826479),(585,9224457528623813443761),(594,136905372827849),(597,1126002723126616218),(606,3579091724400834330638),(607,1121528813870252205),(612,134706416484532),(613,9224489063168194543794),(625,1126002723126591515),(629,1121523315976298665),(630,596756016009306069164849627289),(632,16108036313),(645,1094477526070567069),(652,837768498281513018),(656,10470252679),(660,69823804902845402390650902),(662,1040432129505370247),(666,4612235524110300332094),(674,508942496181911584),(676,14351864145614343323654),(677,999913476620140679),(678,564568668182813988854263464093),(679,563016481593065532),(682,3318037),(683,15503081502),(685,3186995),(686,842269349196734606),(687,80273610948638),(688,3689727158897085054986),(689,14647165200672710262850),(690,1035908187906162790),(691,436884901674082318),(692,9187505493132019597506),(693,1089970077414260850),(695,100067437764751),(696,1080944184179867760),(697,702641815480746012),(698,1116972981198831736),(699,68723839295536),(700,9187568547375831818456),(701,30238717501466),(702,3468253615829677219862),(703,3579078213603831308302),(707,9039931538342447481026),(708,63228093358154),(723,684627416971264024),(724,596757225045801650684908077250),(738,8191291227412979114123),(752,563003285842886688),(767,517965640301740054),(768,9187505493132019638466),(769,16174653585),(770,819735405792378934),(772,837749804301860922),(774,80273610948672),(775,37783285790007848595865631),(777,80273610948698),(778,1008886590141939808),(779,8854982147566855520281),(781,53331012018201),(783,563016481593032767),(784,7651246110),(785,1126034063570518228),(786,98967590600828),(788,74962367014717751138255046),(790,116009685147786),(791,819708464737247286),(793,131948845154351),(794,74962366938132365196894361),(795,564568668182714883271296229521),(796,1013431976244936864),(797,562999986703556637),(799,9224218816400803971211),(800,4612122919274195460125),(878,1080959577744613423),(879,1035906536960811024),(880,1121529364297220297),(881,131956831797359),(882,4722659250933439135761),(883,3579078213603831504927),(884,9150422796067836272662),(885,122059549434001),(886,4722875425365826994193),(887,133606233923782),(888,8707890147764991492283),(889,12215238719),(890,30238717501454),(891,1035930175721955355),(892,253200324455578160109249047578596203552783),(893,3468280637427441385486),(894,100617260703894),(895,38690127764709004070862910),(896,5276192177532912787482),(897,36876591425296876916187198),(898,1026937277300359313),(899,102816082608270),(900,3468402267056396263453),(901,4722875425365827117088),(902,94012136865822),(903,1982587),(904,1491007),(905,16644882551),(906,436899197540114461),(907,1126002723126632602),(908,16644489335),(909,136354878374007),(910,4612122917624928018464),(911,918845935957803149),(912,8965991420966902775942),(913,1013431975237787790),(914,4612122903329330561056),(915,37222907322361427374900236552642240543),(916,16645005524),(917,102266796662930),(918,38690238350571463122575391),(919,131950053392449),(920,132506990739681),(921,1044962122311065775),(922,38688024574639534145527825),(923,132506252411040),(924,4722659249834732945440),(925,8121147422),(926,309518560870439562514044026911),(927,95),(928,12483256378),(929,1121530463943147702),(930,707150362641645626),(931,80273610948732),(932,516155),(933,100065961238662),(934,12214788160),(935,12214788126),(936,12214829175),(937,1040432131183337622),(938,1117015865104736310),(939,136354475204704),(940,1026942225639629000),(941,563016480385097760),(942,136351925067834),(943,16643973150),(944,102816082608267),(945,67404772622489923173589149),(946,41374817757423553734425962313312108574),(947,1126033512875180210),(948,137455262802098),(949,1004406083547447435),(950,102816149790886),(951,12214788186),(952,8228090130622240235674),(953,100065759125527),(954,136355683164224),(955,16241320000),(956,133606502359210),(957,2048225),(958,576514084792041504),(959,1126033513009266866),(960,16644055165),(961,1121524408642306150),(962,16644833409),(963,1085494517078286505),(964,8375371313497647243355),(965,126457260597382),(966,131956831969391),(967,102266259095598),(968,1044962120432017583),(969,1040432130981970062),(970,8412557571358731739286),(971,85766269542459),(972,1425471),(973,15503745190),(974,53199119357155448965939336),(975,137454323122290),(976,8228090128972771459226),(977,4058499894839288782865),(978,124258572689581),(979,74962293209726508034556072),(980,9224218816401341063338),(981,132505715417264),(982,136904567423128),(983,15033663581),(984,137452511010989),(985,1049465169229701263),(986,1080987070167130256),(987,531458844581478425),(988,4722929499351439794264),(989,1040453573673074823),(990,174245343444511726067505434725850502397983),(991,576527280676700185),(992,517946946456313882),(993,97318457409680),(994,1035927975893524519),(995,4612217503663067455550),(996,1126003273486385203),(997,137451504312474),(998,38690238463185095320100893),(999,409857804808216605),(1000,136347294523422),(1001,53199193063047703353057306),(1002,433330398336668531378723717152),(1003,824254950418817166),(1004,851250702679785504),(1005,4722803382617142657056),(1006,797207507151339552),(1007,1085492868750647490),(1008,137454121345163),(1009,8255127611),(1010,102816149790862),(1011,531454995955179545),(1012,8486322025257252274310),(1013,103915594293390),(1014,96218677321870),(1015,1085489569477017735),(1016,1085497268072161425),(1017,132506252443864),(1018,4722929496601251242044),(1019,1080959577744744497),(1020,576527280676601881),(1021,8854729923445251334192),(1022,132506655146185),(1023,702630265642000443),(1024,1126036262593773746),(1025,122059750490251),(1026,74962293209726508034818248),(1027,16309272763),(1028,16644415640),(1029,619028659481759488027248484486),(1030,1026942225236975816),(1031,9187568547375831777492),(1032,36876591452328370083684407),(1033,64874877435935),(1034,132506252296390),(1035,38690238458675448513257504),(1036,1121529363693240532),(1037,1094477526070509718),(1038,9224466514380846350490),(1039,516126),(1040,123159866613912),(1041,133606502359242),(1042,999907979330437259),(1043,74961886894908745120989246),(1044,133606166700245),(1045,4722659249284238778385),(1046,136905573990569),(1047,1121528813869965457),(1049,1990878),(1050,279240771163602969),(1051,1094498968359362743),(1052,4612231017211601076286),(1053,4612109407376003186762),(1054,4501523519625499467802),(1055,562985691710226461),(1056,544971293200973856),(1057,36876591438814822623879230),(1058,1121528813870252208),(1059,3579091739248066830368),(1060,1126033512673747122),(1061,9187573055923462799573),(1062,1121528814205984976),(1063,38690127778218153685532734),(1064,9224471048769685119159),(1065,4612231007314720849945),(1066,9224489063168194805970),(1067,1035949974046220482),(1068,698092029250625561),(1069,1085463728873414798),(1070,1013431975707648145),(1071,28413114347605971907616790),(1072,563003284097818649),(1073,127008761045127),(1074,1094477526070411403),(1075,3578947591070816616473),(1076,73146875099735434166681735),(1077,8154037394664548139040),(1078,4501442453732627988506),(1079,38690238445171796456488990),(1080,1085494518957400233),(1081,38690238350587407987572768),(1082,36875705900513246224801823),(1083,8486529218330721059010),(1084,4462635249165255837419295248351370),(1085,8264979114614570876959),(1086,15033565217),(1087,133606166577322),(1088,576496490122706976),(1089,8486502187386436911298),(1090,9224493566767822184658),(1091,999910178085257351),(1092,4612230989720588869664),(1093,409861653031788569),(1094,292768062720131097),(1095,1126003273486426266),(1096,70126220951324129169359015),(1097,8892272006913349509262),(1098,122059751006406),(1099,576514084523606048),(1100,136904701657257),(1101,127008761110697),(1102,1121523315976364201),(1103,9224493566767821938869),(1104,100063813263414),(1105,1990881),(1106,1121530463808970968),(1107,508942495712141344),(1108,37783101264018667076845585),(1109,1085497267535306928),(1110,68915671624575129729958038),(1111,8523413698176957669542),(1112,63228093358106),(1113,576514083986341913),(1114,38689795484596856615723040),(1115,4612235521359776063548),(1116,4464548950739855573017),(1117,4612231017210325770269),(1118,137454121730157),(1119,1094506666350182602),(1120,7158129430352400441490),(1121,68727597850649),(1122,38690090857708407898202174),(1123,616564265231199967617458257975),(1124,4722884457306845331515),(1125,4021727996733640753158),(1126,85215842402335),(1127,132506721845421),(1128,1126002723327918234),(1129,1121529913046163637),(1130,9039909001651069100186),(1131,9150679562278284198098),(1132,103366643654795),(1133,62871706699349633019265160),(1134,1818747),(1135,562985691509030944),(1136,127008761258150),(1138,1094477525197996179),(1139,596756016009306079611418329248),(1140,1818811),(1141,1080988169074720955),(1142,72541969292404120854446112),(1143,941322697374924832),(1144,8929061901822569136274),(1146,132506722107561),(1147,6715051742027816812576),(1148,1085463729074946190),(1149,75566829861463123251609746),(1150,75264561580636860640370904),(1151,72846340947976033335353538),(1152,409860005374984223),(1153,75566792796825545340256426),(1154,9187568545176003158217),(1155,842273746773524627),(1157,1040428282691272873),(1158,1126003273486450861),(1160,62126769430560),(1161,9224466514930870706330),(1162,9224493566766748229813),(1163,63228026224662),(1164,38690127764707354199203871),(1165,1035949974650224842),(1166,9224389961433719619722),(1167,999910181239398539),(1168,999910181239644299),(1169,14564352146),(1170,1126003273486385299),(1171,3357586662186302021646),(1172,4612194960923368357905),(1173,6161743979463571816470),(1174,96218677297287),(1175,1085495065357689003),(1176,8265082650124920168495),(1177,6862625694617493258272),(1178,9224453025022709416090),(1179,127008760782983),(1180,1121528813870399654),(1181,564568668182836511250043895965),(1182,132502896615566),(1184,4612235521359776063517),(1185,1126032413161791658),(1186,2776608854620200563410965466974038632587067422),(1187,98967590600734),(1188,914297800673083418),(1189,8412526040113757700186),(1190,8412526042313250930856),(1191,1067475719784079514),(1192,75565021909394468820607146),(1193,75565021909394468820607149),(1194,619026846056105053289840967710),(1195,98967590600768),(1196,1130515118712807566),(1197,133606166544550),(1198,4464548966684519170080),(1199,133606233923750),(1200,137451504312490),(1201,11745444009),(1202,14832787602),(1203,96218878623886),(1204,9224214306203972616334),(1205,1121528813870096557),(1206,96768768655495),(1207,4612235510914348630042),(1208,10469777501),(1210,1126024165214085295),(1211,53330676416543),(1212,12550791337),(1213,1040455770549117063),(1214,96768768532615),(1215,16175112368),(1216,129757808771242),(1217,1126032413161808045),(1218,1067480117562171565),(1219,10268631070),(1220,1007646),(1221,1085466478122246174),(1222,1121528814205984944),(1223,563016478237351968),(1224,1843387),(1225,6510321694),(1226,9224466535820987424915),(1227,67103057473724805773148186),(1228,549502382565310490),(1229,64877092290630),(1230,96217066496030),(1231,1126031863405969578),(1232,4624869764775942602002249773301894),(1233,1116991675178483832),(1234,126458736525451),(1235,616566683636709930837038432400),(1236,1089994261569142806),(1237,85772310077578),(1238,96768768712870),(1239,1085495068780265643),(1240,4612231017210325729309),(1241,1094478076094898346),(1242,9224489063168194601143),(1243,563013181447069725),(1244,1008906382558887968),(1246,124806650757288),(1247,74962256293718160435437736),(1248,8412557571359201657000),(1249,564559297457987292910505246854),(1250,1090003059340124272),(1251,873801694353686703),(1252,16107724987),(1254,842269348726972551),(1255,9224214307853374431371),(1256,129757540212906),(1257,824254950485901447),(1258,8928787148155472281630),(1259,544998782937538582),(1260,1126031863406010538),(1261,563003285641101342),(1262,133606769811486),(1263,100617059377294),(1264,9224394456786271568042),(1265,136904432869548),(1266,810742502202212376),(1267,9224218816400804126867),(1268,1026919682631098536),(1270,85765866643483),(1271,9664684048),(1272,75264524642109965081100456),(1273,517967289568665622),(1274,517967289568911385),(1275,517948045967941654),(1276,1008905284121591904),(1277,544755279439118145865691332752),(1278,85768014356507),(1279,6862891406993494630427),(1280,102264782405655),(1281,100065758928919),(1282,1008885483583037465),(1283,564555065922452710034360025104),(1284,1035926881885814886),(1285,132506721845393),(1286,13087752347),(1287,531458844581478431),(1288,1094478076094898349),(1289,1085497268139065489),(1290,4722659250934311542809),(1291,123153557487675),(1292,131956428775520),(1293,15033393248),(1294,554661217604986372478236524689),(1295,38690127764703505908482095),(1296,28412155049360144600317969),(1297,4543616306966976315880129274568726),(1298,532543),(1299,516143),(1300,16711983320),(1301,137455598461123),(1302,9224471048768611377335),(1303,3468402267055859392538),(1305,644064778452729887),(1306,9224218816401005322387),(1307,1040453573673099399),(1308,96768768458891),(1309,96768768688267),(1310,100617126535303),(1311,797205857883873312),(1312,1121529913381609641),(1313,576496490458341408),(1314,68723839295520),(1315,4722915986902753198139),(1316,4722929497701635309627),(1317,576527830432464958),(1318,123709554950289),(1319,68917073626653331433922705),(1320,4612194960923368349713),(1321,37783285790007846851010591),(1322,1126033512673460370),(1323,3578961118364319481888),(1324,4722897968105123438651),(1325,38690127697144561548058671),(1326,4612194960923368480800),(1327,72846193342493847952310448),(1328,616563056637872157412197679264),(1329,616563056637872164558351892637),(1330,132506722246832),(1331,4685689757393031021134186086137887),(1332,1126029662772125869),(1333,137452510912685),(1334,616563056637872164009267445920),(1335,16644980855),(1336,1008892084880916512),(1337,136347495702621),(1338,1121528812326486185),(1339,819723304050090010),(1340,6715177846115918069792),(1341,8928800657306295189566),(1342,8412526040113757782171),(1343,4868087826762924357080983756537886),(1344,38690238350587407786049568),(1345,129757338886283),(1346,619026542606899267359222423584),(1347,9039467613147485446204),(1348,3691397151),(1349,1121528814205477009),(1352,1121523314097201318),(1353,136345952141401),(1354,8389615680),(1355,309518259081850649407048310815),(1357,1080949679992610877),(1358,85772310036623),(1359,1080949679992332315),(1360,75566276283484032883556506),(1361,57126467636033914600153105),(1363,30908242731393818372715568976128901151),(1364,21269879237803836422943035495631028255),(1365,460568705461815858401733230650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404215,get4 s2404215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c62a387d91365 0x151c152870f019d 0x20c2067c9710262 0x1c2c54d4831809a) (w 0x10640c848e3856a 0x20c407980bb120e 0xa9429880cf136a 0x1c9c29080db0262)) (q (w 0x406b83db061e 0x6cc23440cf80be 0xde2418c531129e 0x97c3d082310e1e) (w 0xc3c2a382a50e4e 0x17c00080d707b6 0x71c0834001819e 0x33e29882990512))) (q (q (w 0x35e298829907b9 0x14c414388d90e41 0x1c0088a06861f 0xf6e12280c286f3) (w 0xf760988547154d 0x1c9e001800501f1 0xf0a3d0c4190dc5 0x3407c43c386ba)) (q (w 0x19b439e86d491e7 0x23ce00888f29213 0x11fc09889090c65 0x41407383fc9213) (w 0xa9401e83dd1212 0x1be408b40e78002 0x151c152803d019a 0x21ac06943dd8262)))) (q (q (q (w 0xe7c1dc83510112 0x34e02d81310a8e 0xe3429784b50e1d 0x14c43d881110706) (w 0xff602d8547054a 0x137c3b783490cb5 0xff417043498a3a 0x20c1ab835101a2)) (q (w 0x1cac10287dd0112 0x28340988547054a 0xc9c1fe40d180b6 0xa9417087dd0112) (w 0xff602d81310a8e 0xff41a887dd0111 0x29c04e80d90066 0x16c1e180d301a2))) (q (q (w 0x1c9c3a58a0d11e6 0xd24135826907ba 0xa942a3813101b6 0x1b1c3de86a481a3) (w 0x4c42a382a50cd2 0x34c38080d081a7 0xa9401e805f0692 0x36c00081310a8e)) (q (w 0x27c42b240d181ce 0x1c00889bd001a 0xff610988ce8787 0x3341ee80ed1555) (w 0x4c42a382a5007a 0xc540298164819b 0x43405583e305a2 0xbc0e181cb020e))))) (q (q (q (q (w 0x14e02d80850112 0x184c30487bd0e8d 0xa94029806d00e2 0x1ec2029c1310a8e) (w 0x41c0e580890666 0x16c2988053014e 0x14c43d8810680a7 0x184c3078746820f)) (q (w 0xb84004800f014e 0xd5c1a881070156 0x5c41528053064e 0x3b4321405380b6) (w 0x137c3b78349020f 0x18943968518862b 0x42c1d8838d105a 0xd262a382a5143a))) (q (q (w 0x1c00687bd0c25 0x151c15286250a32 0x9ac1a8c0d30262 0xf42a38131062a) (w 0x29c1a44357854a 0x334029829b06ae 0x151c098831500be 0x9a4152803d0002)) (q (w 0x14e13380d101ce 0x14c000813103c5 0x205c338405384ce 0x4c42a386730cc6) (w 0x196c3de864a819b 0x3460988547054a 0x3444bb81e10acd 0x346152803d019a)))) (q (q (q (w 0xfc4073c5010fc5 0x34638c80d1019a 0x53a0f1c50107e1 0x44c312414f8262) (w 0x98c0a787bd04be 0xd740988547054a 0x441a8414f8a4a 0x12f40728161047a)) (q (w 0x1a8c308868b08ea 0x15fc0f0852501a6 0x127423b80b704c6 0xd740a781fb03c2) (w 0xf448480cd03ba 0x3440988547054a 0x19c205bc00100a6 0x33633986630eb6))) (q (q (w 0x1ab436d83d11551 0x134452986ae81a3 0x33406884d103c6 0x2dc0988547054a) (w 0xc1a000c00100a6 0xb140c6403f807e 0x1d02029c2cb0012 0x9a44fc40b781ce)) (q (w 0x336220810507fa 0x1acc152803d1446 0xf423f84810d6a 0x1ae4152852f054a) (w 0x193426f80b90602 0x249c2e940d18002 0x1ae413380d081a7 0x33435940d18002)))))) (q (q (q (q (q (w 0x33623f84810d6a 0x14ba072c39f122d 0x1ae4152803d019a 0x1934180814109be) (w 0x1ae4133800101a2 0x150438540cd8002 0x53e268881281a3 0x53c10e88cd050d)) (q (w 0x150448c414f8a62 0x77610a825082c3 0x78e14c829713f1 0x1acc0ee89b9029e) (w 0x34435a81610902 0x193405c8a210b2a 0x134400082a5007a 0x97c0d989f8829f))) (q (q (w 0x87420a828510e2 0xdcc25d839b0952 0x14c435d86350d6e 0x11fc35a86a109c2) (w 0x150429784810d66 0xa9401e82a509a2 0xa9401e85411546 0xf42ca806501a6)) (q (w 0x3340a786a1054a 0x8bc51a40d38002 0x78c29888d90c2a 0x1ad4359852d03ba) (w 0xf4297847f0902 0x5862688541054a 0x34c0b082a514e1 0x34e00080cd029e)))) (q (q (q (w 0xbb419c84630a51 0x2584077816700e2 0x1a4429888d90f96 0xd7408989f90c9a) (w 0x44c4fc829703ba 0x1ad4359835d03ba 0xf4297847f0902 0x5042688541054a)) (q (w 0x193405c81230ba6 0x53e00080d3019a 0x78e07880ef0c29 0x174c0a081610199) (w 0x53c00080d30246 0x3340008a1a819b 0xa9429d87bc819b 0x53e29d891881a7))) (q (q (w 0x53c08d81e10565 0xa9401e853b0522 0x1aec00086a101da 0x199432684df0172) (w 0x1ad20a7c001019a 0x7ec4988203108a 0x1d5c26d86b30e72 0x1a8429d829101a6)) (q (w 0x1994152803d0d76 0x27e20b0c001019a 0xd740ee811304be 0x11fc24086b50d66) (w 0x14ec13387570a5e 0x50435d82a5007a 0x285c000814f02c2 0x600080cd0cca))))) (q (q (q (q (w 0x16c0d9847503ad 0x53e00085ee819b 0xf0c1c78281019d 0x229440782690b86) (w 0x25141cf829504d6 0x151c43e858513b6 0x264c2fe85f30546 0x17dc22085e509be)) (q (w 0x12042fa81b508fe 0x17e000805f0bc6 0x33e50582691315 0x17dc2fa844100be) (w 0x42f1847f0902 0x178c15185470a5e 0x17e00085e509be 0x17d40da87b90bf1))) (q (q (w 0x17ec29783a50902 0x17942fe84df00be 0x178c15185470bce 0x13e42fe405f8002) (w 0x17e0a7800100be 0x17f4151854710dd 0x2ec3ca414f8ebe 0xd7429681130abe)) (q (w 0x5042408a7f0bea 0x264c4ed814f09f2 0xe942fe85f30bde 0x19042e188d90bf6) (w 0x99c2fe85fb074a 0x2f405d855e829f 0x40a785e282c3 0x53e000805f0bce)))) (q (q (q (w 0x75e36a84f90d51 0x8f614c8297128d 0x17a128c3a50bb9 0x98c11e428184ce) (w 0xe942fe86410b86 0x53c00082810bf6 0x17e00085e700be 0x53e26d84d70d95)) (q (w 0xa062fd84cf0be9 0x44214dc001130d 0x33c0a043078156 0x17dc2fa87650882) (w 0xa8c2a3847f0902 0xc56239884c819f 0x3400380110ae1 0xd461b984ae8693))) (q (q (w 0x39c2974357843e 0x178c1518547019e 0x2752067c05f0002 0x17bc2fa83d1036a) (w 0xa8c148852f0902 0x17ec2a385fd09f6 0x17c00085e3019e 0x12cc050872a80bf)) (q (w 0xa6c02f40a18962 0x14ba000c0010be2 0x13e4344405f8de6 0x191452d8680819f) (w 0x295404f828681cf 0x4943e7429b896e 0xf0e54a86888737 0x431586f301ce))))))) (q (q (q (q (q (q (w 0x4144f840e78602 0x2384448836887bb 0x8ac4ab43e38886 0xee446343f19092) (w 0xd7424b841508e6 0x11fc341844107ba 0x18ac33f83730a5e 0x1d3432286f30cee)) (q (w 0xc2445e43dd8cf2 0x13041e882e10a1a 0xec344830d0972 0x14c41ee86850832) (w 0xee33c86770cfe 0x255a1eec9170cf1 0xf8c08982e1054e 0x1a0c0ee835d0906))) (q (q (w 0x1a1420c852f08fe 0xec34383a507ba 0x1bcc33b867f0a62 0x163c32280b90e9a) (w 0xee31585e900ca 0x4141fe826912ad 0x11042f486f510fa 0x18ac297847f0d06)) (q (w 0xf0c01d86450e9a 0x433d80e70de6 0x191405c83dc854f 0xa9c34383a50bd2) (w 0x19e2153c0010cf6 0xb821a2c0b9068a 0xf8c0ee883107e2 0x1bd408d887d01b6)))) (q (q (q (w 0x2e437986770cfe 0x106424186450bd2 0x1a0c1a2865d0a62 0xa9c342805f08fe) (w 0x19ec3a683c30076 0x17a432286f30c56 0xee18080e70002 0x1a0426d8a1f0c55)) (q (w 0x173202fc0010f32 0x33c02f40e7824a 0x17e18080010cf2 0xea067c3d30b99) (w 0x13fc32e42a784ce 0xf0e45587b0868b 0x1a0a1f1c0f10c19 0x20e44ab847f0c06))) (q (q (w 0x1f6c43e826304be 0x18ac342868907a2 0x1e641d286790f0a 0x19ec15386870076) (w 0x11d441143f18002 0x95c21d8455065e 0x98c12f880112ae 0x17c15383f10832)) (q (w 0x629880010076 0x295201dc1c313d1 0x160a02fc0c30022 0x2952153c125025e) (w 0x92c25943f18186 0x1b521fec5310486 0x161223bc5430a72 0x17e209bc2a7026e))))) (q (q (q (q (w 0x13ec36c42a789fe 0x13dc33744a989fe 0x1a9a254c4a90ce6 0x4842e944b389f2) (w 0xf0e23a83c2897b 0x16ba286c57b0be1 0x16922a1c1310256 0x8d22b3c131027e)) (q (w 0x8d6058852f074e 0xfc600889bd07e1 0xd222f1c0111295 0x1a942f143498d82) (w 0xde62cb83788bc7 0x180e43f81c91045 0x882307c3a70b81 0x4f42d246118162))) (q (q (w 0x4ac2c0412f825e 0x1a9a097c12f0b0a 0xe9c2dc413d89b6 0x1a8e26886ac8c6b) (w 0x1b4a37cc4d10bb9 0x2a04344470189a2 0x76400085e90a86 0x42d783a707f6)) (q (w 0x19e2385c3fb03b2 0x8440d472b8442 0x1d06076886c8e5b 0x1d2e33980ed0d5d) (w 0x1942c980ed0b19 0x1b2a3abc119022a 0x1b5a3b2c4cd099e 0x1d963b286cd09aa)))) (q (q (q (w 0x133436947858a5e 0x5d400389c28f73 0x8842e847bd801a 0x3bc2d3457d8afa) (w 0x6040d084348fc7 0x203e26786be9003 0x175a409c3a70b75 0xe9c2d6481789b6)) (q (w 0x20e61d385b29063 0x20c04482fd006d 0xbf60ea8322806f 0x28b2000c3eb0001) (w 0x76436e43238a0a 0x1b76126877287d7 0x9f206bc0f101ad 0x1d2413c427d8e92))) (q (q (w 0x1dce282885084f3 0x23fa428c5051229 0xb4442b42dd85ba 0xb3e16784ec90af) (w 0x1efa276c4df141d 0xa8450a47bf89a2 0x21ae1f688a88543 0x332372c2a30dc9)) (q (w 0x13ec3e640cd8426 0x1e9e4bf87a68f9b 0x26d2437c2d91209 0x13f4408487f8a0a) (w 0x1fee3a487fa9023 0x18da448c143149d 0xab40f346378286 0x1cd6096873483cf)))))) (q (q (q (q (q (w 0x342454c12d1441 0x13f41ab40d1855a 0x22ae283893486af 0xaca273c53f09cd) (w 0xfe453142b38546 0x11e60b88478917b 0x17fa42fc3ed10bd 0x135c1f943ed87da)) (q (w 0x106428184b087e7 0xb7616882dc8bff 0x13b2167c2d9059d 0x1d244fb44ed855e) (w 0x1fd629c87f4919f 0x21ba066c2990199 0x137c40842f985f2 0xd5e26f83569023))) (q (q (w 0x297a243c51f090d 0x84c23c486f92fe 0x217e092885e88f3 0x268a0e4c1c913d1) (w 0x117c21d48f389a2 0x241616484b091ff 0xefe2088639077d 0x1042149c2931361)) (q (w 0xebc473490986ea 0x2c44d443af881a 0x243e0bd876c91cf 0x199248ac22f02b9) (w 0x27244a84919874a 0xbca493c5070372 0x1152498c1f508ba 0x12f42f84455834a)))) (q (q (q (w 0x269209bc1370b2a 0xe9435d44bd80ea 0x24fe435858c926b 0x7b64c081ed0675) (w 0x251635383d1090d 0x3c1638079067d 0x19aa4a5c009058a 0x1aca4b8c66d08fa)) (q (w 0x179a4b9c6b508fa 0xe9435a42a7854e 0x2464338498b8da6 0x27f44f685ee9233) (w 0x4c04b880a9353 0x6ac4f4480b817e 0x1b4c23e86cc9363 0xf441b98740936b))) (q (q (w 0x19ac21f866e8e83 0x1224dcc6730cda 0x1ac51c49bb82f6 0x27260ad899e9387) (w 0x150e2a185670bd1 0x1a0c344843f0d09 0xa443fa443f8d02 0x1b544e286a90feb)) (q (w 0x27560c8881a9397 0x276e3a48a250cb9 0x27ae2b8847d0ac9 0x2ec0c8c191120d) (w 0x219407885cc93ef 0x281e2f4860d024a 0x157c2e180f110c9 0x281e50381390262))))) (q (q (q (q (w 0x11f436789450d95 0x276c25487650a5e 0x26e421f89cb11d2 0x10fe41983a511d2) (w 0xf8a4a2c1310bed 0x17a409285cd01de 0xa1c117815a87c7 0x1b440149b98512)) (q (w 0x182428086129007 0x283628086789397 0x9f2073c0e70bd1 0x25241794a0f843a) (w 0x100c24582b89293 0x122e506865c8807 0x14ba067c0cf0cf1 0x4c42e144038806))) (q (q (w 0x157a073c0e70272 0x4c42fa41398262 0x3bc09c4a0d8d02 0x18321f1c0e707c6) (w 0x4c424541398272 0x28cc4a44a1584fe 0x285e15285fa9293 0x209a40ec5051039)) (q (w 0x1b3423e8687142e 0x1ab2413c43f0da6 0x8e6413843f0472 0x17d221fc1310bf5) (w 0x19ac3c786cf01a6 0x1e3c3c284810d02 0x12f447489db0eca 0x1e3e10789ba8f0b)))) (q (q (q (w 0x132a3c2c8330f09 0x140c0af816702ba 0x19bc30f86728997 0x3b44a4461f8e92) (w 0x26ee4398672904f 0x209c4c949db874a 0xe94413c37307fe 0x1b6250bc8e913b6)) (q (w 0x285e1d28a1710e6 0x22da50dc71d0db1 0x287e1e884bb0522 0x2522510c5e10e8d) (w 0x2ec05380a306de 0xffc3d788350b82 0xfec43985fd01da 0x26ec3a48a210466))) (q (q (w 0xe9450b88e90f0a 0x83c0bd81f28147 0x19e444486ae814f 0x23a405186630e92) (w 0x18fc4dc40a391ba 0x1e161b9896e8c7f 0x1b62439c6850d12 0x276c439871d104e)) (q (w 0x198a413c4a901b6 0x209c33c86af1112 0xe9405188e90c3e 0x187e0a889fa8147) (w 0x209e027804705e5 0x28a439c09d1329 0x1d9453d40a39066 0x1e6401e8a0d0902)))))))) (q (q (q (q (q (q (q (w 0x4c44ab48898146 0x39c07883e291bb 0x150c4fb8a0687c7 0x14be50a852e9293) (w 0x14ba401c35d1005 0x283426784811292 0x22240518799007a 0x24c417b849a8a5f)) (q (w 0x844039835d067a 0x28c29783fb10fa 0xcc3c540a38472 0x17cc098867e8473) (w 0x126e48885f685ef 0x7dc0fc819d1361 0xb1416383368a5f 0x108c2128496866f))) (q (q (w 0x57c0b289c89113 0x22c0e680609263 0x2a1c2794061810a 0x5cc0b6826c9293) (w 0x1fa60db87e892df 0x2656360869705c1 0x23ea4d8c0b3119d 0x23ee16582c90026)) (q (w 0x15f24a4c4f51291 0x48c2c1457d8e7e 0x1cfc43a4583825a 0x26ee0fd872490eb) (w 0x17c2392c7250bd1 0x4be09785b5140a 0x27262f781310cf1 0x276e2f781230ba1)))) (q (q (q (w 0x17342d7811f0bd1 0x27ee09485a293ef 0x19da1ffc73f07fd 0x28fc24e4a058252) (w 0x27264e486a0940f 0x114250bc73f148d 0x14ec34144519452 0x48c4fd4a218a6e)) (q (w 0x288e26e8a4a93f7 0xf1a516c0ed0bd1 0x52420843c78e7e 0x48c2f8436786ce) (w 0x39e073867b0ba6 0xda208ac73f0229 0x1cfc52c43698422 0x203e40786c49463))) (q (q (w 0x17c243ac50110e9 0x15043444a338442 0x170a2a0c7810db6 0x27dc4fd85a50266) (w 0x177c09186888267 0x22d615188b48f03 0x27de357853b0cf1 0x1a2436a88a70cb5)) (q (w 0x8ac0d580c2946b 0x230251cc289050e 0x291e07880ef02b6 0x56a08bc73f022d) (w 0x26cc489804d01de 0x199409885e6949f 0x3bc0af4a538cba 0xf8e1f181e294b3))))) (q (q (q (q (w 0xa1252dc17f1521 0x297e39080ef02b6 0x297a52cc0f114b1 0x35c0064a5f81e2) (w 0x2884397868881af 0x7ec14689508e5f 0x11dc50c4951856a 0x175409185f288ef)) (q (w 0x170c09a85849433 0x254415c41358b06 0x10fe21f86b88b07 0x254632681310bc9) (w 0x2886489804d1365 0x474208836b0269 0x134c26c86d694c7 0x195c266865894e3))) (q (q (w 0x1cfc08c4a7194e2 0x46e39f811a8233 0xe721e4c73f0791 0x1cfc1cc439d8e7e) (w 0x1bee39f86fa8733 0x211a41dc73f1075 0x1cfc1f348478e7e 0x231639f88c487cf)) (q (w 0x232214fc73f053d 0x1cfc01e48c98e7e 0x190639f8640807b 0x2572384c73f0e11) (w 0x1cfc517495d8e7e 0x292639f8a48945f 0x22a253dc73f1551 0x1cfc38148a98e7e)))) (q (q (q (w 0x34e39f80d28e07 0x1c2a11ac73f0469 0x1cfc421470b8e7e 0x213e39f884e9087) (w 0x20f237fc73f0dfd 0x1cfc3ab483d8e7e 0xaf639f82bc8eaf 0x100a051c73f0145)) (q (w 0x258445644038e7e 0x29fe4b1873f8a62 0x1a124e9c02113a5 0x2412540c6d90a76) (w 0x1b742f249058596 0x14ec2e046dd9406 0x14ec33f4a878b5e 0x14ec33b4a8d8d8e))) (q (q (w 0xdbc4cd4a8f8d3e 0x2a461b783989337 0x2a5631184c300bd 0x14ee2fe853b0bd1) (w 0x64a540c8a31501 0x1ecc0fa4a998046 0x8844ff47b383e6 0x19408c49ff822a)) (q (w 0x29f653e8aa09547 0x422550c6370bb5 0x9241364aa580aa 0x1b0c47e87f2954f) (w 0x110434c86c3075a 0x1bb43424aa9829e 0x16741ef85db0242 0x18041ad80f7081a)))))) (q (q (q (q (q (w 0x149c28b86990d86 0x3de1fc8aa90da2 0x176c2de888b0d55 0x3dc20883e1076e) (w 0xfe429386990d86 0xf7e031811881ef 0xad42ed82950db1 0x47429385170d0a)) (q (w 0x269a28bc5f901ee 0x1bea445c1c308c2 0x195c3c989a780c6 0xcac2054aab89be) (w 0x10ec0fb81ff09e2 0x1184445830d0e66 0x1b0c3bd81871556 0x2aa434283f90d32))) (q (q (w 0x18f2278c4df0cae 0x167405884f11152 0x5140a386850b7a 0x53c07b811d0a2e) (w 0x9ea07bca6f0bf2 0xf4436c41db83b6 0x145e182883a89e3 0x195c53782670919)) (q (w 0x1aaa445c0f709be 0x17e4098888b1436 0x3de07b86b70d0a 0x225a445c1310bf1) (w 0x2c05f4a1b8682 0x11d44c64aa98006 0x2ab623f8a4a9557 0x46a557c0f71495)))) (q (q (q (w 0x222c3424ab181da 0x1fe03f81109117 0x292a559c86f081d 0x3b43554ab58e1e) (w 0x1a1409685f8956f 0x48c5504ab98b3a 0x2ae434c86850bf2 0x222e44586b70d86)) (q (w 0x16f4550c1290bf1 0x15aa445c6851116 0x2c41cc4ab984be 0xa8e15188429577) (w 0x16f2421c5e10d55 0x104a55ec13f0002 0x289441a4abf86ea 0xa8e23f82a29583))) (q (q (w 0xffa55ecabd0d6d 0x146c15d85af074e 0x61438343d387a6 0x1a141fa86788a37) (w 0x197438387989587 0x1dc2974ac58e92 0x9740ad8223158f 0x1dc2564c1b7120e)) (q (w 0x5ec0f58957148e 0x1d8c53f8ac9030a 0x1d2432e86770cfe 0xa2a0f5c7110f32) (w 0x6ac3b189cf1356 0x96c38847638a62 0x173407383d28ee3 0x19ec33c877103d6))))) (q (q (q (q (w 0x24b403a815c83d7 0x2b24111852f07a7 0x1c423b8c25d120e 0x845624a4784b2) (w 0x19743cc87110ee2 0x2b1633f86770e92 0x1a1c24f86170d01 0x67419a832d0f22)) (q (w 0x4429781a504ca 0x2b14306880b048e 0x291c3b182bb0b5e 0x1e6438887710a62) (w 0x19fc33b87490cba 0x1d2432e81eb0ec2 0xa2a0f5c67b0f32 0x16ba15dc22f012e))) (q (q (w 0xfe40f54617824e 0x1d86001882683d7 0x7ac3a488e90cb9 0x1c5e283871683d7) (w 0xf123b1c9f30cf5 0x2704145477186e6 0x202e0c3843a8f33 0x19ea4f9c34112b9)) (q (w 0x13f4525470b8e16 0x14c452f830e89fb 0x113622688f4861f 0x20f247ac3f90601) (w 0xeb4452483d87aa 0xfd429d4a478882 0xedc543839f1502 0x14ee4fb83010a82)))) (q (q (q (w 0x128c54685790fe5 0x1cbc29d85411502 0xc142c445798602 0x27dc18287708b13) (w 0x23f42bc844b1106 0x14541ac87f3079a 0x128c5468a8f11ea 0xc042a0872f1502)) (q (w 0x1c4d043018a76 0x145649e844b801a 0x14ee105892f11f1 0xcec043804505f9) (w 0x9ac13489e8810f 0x1506480864485fb 0x1f7c170884d10ad 0x27d42d74579894a))) (q (q (w 0x87c544472f8c8a 0x24be1fa85f691eb 0xf21ecc44107b1 0x4a433d493d8e66) (w 0x28940f549a18a86 0x2896032811693ef 0xf252fc3011495 0x27fc3314a878eae)) (q (w 0xa842da457d8afa 0x27fe180867b0c9a 0xf2517c305145d 0x4a444046f38de6) (w 0x12ce25986ce9103 0x27a22c1c1b90b05 0x6bc1f24a8d835e 0x2a3e29b8a4a87cb))))))) (q (q (q (q (q (q (w 0x452255c5310955 0x27dc5254395872a 0x297a564c301158b 0x90c25a4acb944e) (w 0x1272121c5310496 0x1414489424b86ba 0x1bc017808a9227 0xb3c0ff83ae959b)) (q (w 0x2b3e0318116875f 0x59a568c30107fd 0x13ca569c851013e 0xff414d4aa7954e) (w 0x249a14dc5050456 0x7ca493c1d3039e 0xd9a54cc1f51532 0x36c3e54367876a))) (q (q (w 0x45c031870695ab 0x2b660c4892c95af 0x127a2c1c5070b05 0xeba20ec41d0652) (w 0x141c4b043af828a 0x2b762408a4a95b7 0x253256fc1b90509 0x9ea570c299052e)) (q (w 0xbd43ac427b8522 0x17da17ac33b067a 0x35401a4ae3822e 0xcf40cb807b0036) (w 0xba420883030872 0x6e1fc83b3088e 0xd635a81310d05 0x1ee0bd82470691)))) (q (q (q (w 0x17dc4fb8123107d 0xa642ec86830daa 0x141c31f407b80f6 0x35603d81850d2e) (w 0xc0e07780f10ae1 0x95c1d9c5070509 0xeca31fc07b0356 0x27144a043b3809a)) (q (w 0x98434184370da6 0xf542ec86d50492 0xecc2b886a903ae 0x1b0431f89c10692) (w 0x176403d86d502f6 0x1ee0c280d50606 0x7cc4b181cb0691 0x4b415c40d5848e))) (q (q (w 0x1ac0fd859b0d06 0x6dc2fb81f903e6 0x5ee4fb830100f6 0x15c411186c1158d) (w 0x5ee03d817b045e 0xece12f82630691 0x1ee03d817b04b9 0x2b436083df0a5d)) (q (w 0x16ec2fb812913ee 0xecc03d825b0d06 0x14ac3ee876c82f7 0xf7e2dd85f70252) (w 0x1240fc806b0435 0x1ec12d83de8093 0x1ae34183010766 0x2b2427a88590f95))))) (q (q (q (q (w 0x1c042fb89f70252 0x16ec0bd868300d6 0x9941a4406b8766 0x26aa035c06b04c2) (w 0x274c1418303008e 0x96c360852f01aa 0x6ac0b7807b04b2 0x245c354406b80d6)) (q (w 0x3564ed867880f7 0xd6c03982f51499 0xfe41ad840f07f2 0x9661fc840e82f7) (w 0xed43ac82f586b6 0x22ec3684349949a 0x1a0c2ec86a90da6 0xf7e23f83b38daa))) (q (q (w 0xb740df842b08d5 0x2ab41d944378426 0x27dc01e8301086e 0xedc4118a6f0e1e) (w 0x2b2416e83de8767 0x29bc1d986f10856 0x215c41188950e1e 0x18e41b388910692)) (q (w 0xdd418f83b706b6 0x1b41fc8361149a 0x5ee0bd89f7007a 0x27dc180875f1495) (w 0x1a1c09185dc8767 0xf7c2688a5e87bf 0x5ec19d442b93ee 0x5ee1a4835b07f2)))) (q (q (q (w 0xd2635480ed0cd9 0x242a21bc5370dfd 0x2b74365452b841e 0x14de23985788a5f) (w 0x11ba2bcc3a507fd 0xe7231fc30b0376 0xabc40f46f18172 0x1db618988da8e03)) (q (w 0x1c1a188c0970621 0x1f760dc81f5032a 0x27454e482380e6 0xf9e1f386a8813b) (w 0x2166131825f0bc5 0x203fc08100fd 0x117419c408187f2 0x22ee01d898c9123))) (q (q (w 0x30a437c31b10dd 0x405f48db8416 0x27163718a4a9283 0x150c2da89a10be1) (w 0x276e1d385809343 0x292c54ec4d701ed 0x2b961808ab4958f 0x29b2573c3411165)) (q (w 0x21760ff885d028e 0x1a1218cc3190e3d 0xc4c18e43dd87ba 0xc0456e803c8627) (w 0x1c7e2408ac8863b 0x1ad24a1c5071285 0x2a7455a4a6d9026 0x1a0c54d82b695d3)))))) (q (q (q (q (q (w 0x2bb64c985f095d7 0x39c43e80f11549 0xbdc3584aa5823a 0x17d439a859885ef) (w 0xae2577c3010d02 0x73c5414af187d6 0xde02b803695e7 0xfe407389f715e1)) (q (w 0x15c036803680af 0xf40a6870b15e6 0x9944fb80c301ae 0xc11180010f5a) (w 0x7e201bc3f908ee 0x15e0db807504ae 0x106c4a14037806e 0xca425f414d8362))) (q (q (w 0x95c0a684410872 0x99411182310186 0xdc02b80010f5a 0x99c3d6403787f2) (w 0x30e0dc89d080af 0x1bfa0a6c1150bf5 0x11f435441b1899e 0x19cc49f866284af)) (q (w 0x239c2f843298cda 0xe5431d44778b6a 0x72445d439581c2 0x28842908ad304ca) (w 0x172c28289131366 0xf642ea828d0522 0x17a2267c8e3056a 0xe564fb883f072a)))) (q (q (q (w 0xddc1c18205021d 0x140c2ff8623070e 0xc3440642058832 0xdec04f8095021e) (w 0x283c25b40958cfe 0x3b410284c1012a 0x6cc0e381c50cba 0x180c2f4851d034e)) (q (w 0x227c44e867f00be 0x191426886870832 0x136c340850309be 0xc341704095953a) (w 0x74c50882050982 0x254234831703aa 0x227444f805f0c06 0x1a1c54e85030832))) (q (q (w 0x19fc26f864509a2 0x17e26d86810cee 0x173204ac3d114f5 0x2a7202fc39500be) (w 0x273c4d5410f8a16 0x133c01e41d58ea6 0xc04087833103aa 0x141402f839513ee)) (q (w 0x43e54e823102de 0x75654e850b102d 0x62c13880bd1035 0x177434d8299149e) (w 0xe5426881d5021e 0x5a40b78a9d0a0a 0x195447784be821f 0x9b20eac3d110d6))))) (q (q (q (q (w 0x5bc23c884b0762 0x15b401f420582d2 0xe442b183c5078e 0xffc1a183470742) (w 0x193c323851d0efa 0x81432a83d109be 0x196454e81d50b16 0xc04324810109a2)) (q (w 0xfe26f810f0c9a 0x43e0b8835f097d 0xfa0eac3f90819 0xfe54e85050ef6) (w 0x81608084191539 0x814469889907e1 0x134432c8a9d0a0a 0x81626f86510202))) (q (q (w 0x109c39482651529 0x8c428287731092 0x10644f18712862f 0xc5e54e8317153a) (w 0xcc60cb87cb13d1 0xfe01f83170409 0x1632102c83107fd 0x106433543178dda)) (q (w 0xd1e54e803f09b6 0x286a1afc14701d1 0x199442583b91062 0x12fc08787df069e) (w 0x198443882610a32 0x99c102410f8cd2 0x137c32184d10ce2 0xc5a102c66507a2)))) (q (q (q (w 0x19a4330820506be 0x19c454e810f0cda 0x190c26d866b09a2 0xfc2e5834709be) (w 0x17c1ca89f70602 0x3b42938834807f 0x17c13385b880bf 0x17d426d81010e26)) (q (w 0x1c0408d405f89b6 0x1343c98826821f 0x17e02f813c809b 0x4f616282c7067d) (w 0xcf203cc93700f1 0xa440d420580e6 0x8c39643178056 0xaec0e28310868f))) (q (q (w 0xcc44de87668623 0x8c4282881d038a 0x17a21afc247032e 0xe0e18082b5022e) (w 0x56c0af82c9106d 0x9741af89128723 0x10940e4435f8462 0xe561d284e68393)) (q (w 0x17342f481210b1d 0xb6c16e43c5826a 0xf1e283888e85bb 0x25d200dc3530035) (w 0x6cc4a143538a0e 0x11e655e888a88d3 0x1c2a267c2a51119 0x14fc051450b8602))))))))) (q (q (q (q (q (q (q (q (w 0x64600281908147 0x28e2293c505149d 0xf64523453f8a0a 0x5ee0a4817a8ac7) (w 0x21ba2b6c9270185 0xfe44a0464f92fe 0x1bfe44488048ddb 0x1c0a385c3371105)) (q (w 0xac43ab47038e92 0x144629c85108e53 0x4520f4c48103d1 0x135c27e42af855e) (w 0xac61588aa289fb 0x132225c1750895 0x4ac11a404d808e 0x1cb61808aea846b))) (q (q (w 0x28a201c5470805 0x11a42b640a389c2 0x6c629e81b089c3 0x1320f4c2ad03d1) (w 0x15ec32c404d8006 0x151e27d8a4a855b 0x10ea2b6c0b10b65 0x13ec332474988c2)) (q (w 0x136c2fa47578d76 0x1eb64fb803c8ecf 0x17e26d805f0cd5 0x17820a8c15103a1) (w 0xf442d94805874e 0x225c3be83a70c1e 0x3d40208110901b 0x1c942fe404181f2)))) (q (q (q (w 0x6bc54c40f58bce 0xd601a85f68223 0x1ad221fc43f0d0d 0x9e42e148179222) (w 0x209e46f86ba84f3 0x17a42fb82070b09 0x1a0207ac0f5107f 0x1a243228679152e)) (q (w 0x674487484b8cf6 0x172c14a867290df 0x22843e242958f2e 0x42a0bcc4b302f2) (w 0x83c46d40418082 0xf4e1e981f88217 0x11ba259c06303d1 0x16ba0e4c4670392))) (q (q (w 0x161c20544678ec6 0xb742b183ad0036 0xb7622083f906b2 0x1a021d6c889075d) (w 0xdea205c68308fa 0x11f436745638f6a 0x124a3b1c6d50b0f 0x2e42fa4325864a)) (q (w 0x13fc34244938ca6 0xc6c2d444ff8cba 0x140433445a98712 0x83c53a47978d4a) (w 0x130c44f8742911b 0x1260dd80488987 0x223e104820d128d 0x7640cb870d03e5))))) (q (q (q (q (w 0x1572450c88f04e6 0x1d622aec94700e6 0x8b4526836106ce 0x91c2ae436787f2) (w 0x91c2f689c6848f 0x15760b588a0848f 0x9cc0ec870d15b5 0x91e2ae8247111e)) (q (w 0x1576037802f0f39 0x297a450ca3f0bf9 0x1d9a45dc81f0ece 0x16a447e48d3836a) (w 0x234c54745a98882 0x2932469c5f713ba 0x4d446dc133076e 0xa8c01e48e3823a))) (q (q (w 0xdcc38485e691cf 0x179a384c5c31322 0xf3438448ef91d2 0x1c262fc81ff0bde) (w 0x6d62f985ed036a 0x101418d87591235 0x1cdc0da85f30bda 0x17cc2f687088637)) (q (w 0x1c262038833080b 0x17cc2f682db10ed 0x15a439b4759836a 0x17cc38485ed0eb2) (w 0xf343e688ee8e13 0x2a040ff85c30bfa 0x11c420384050946 0x17b40da87090dfe)))) (q (q (q (w 0x234c18d84090be6 0x207c4c485fd080a 0xc6e23e86be836b 0xa12202c4d914bd) (w 0x172a04ec289013a 0x27b433180e113fa 0x173c0918676880f 0x1c264fb857c8813)) (q (w 0x1d66322812d0b15 0x1762083c1070c95 0x16923e6c5f70246 0x11ba43bc5fb0752) (w 0x160c0dc82cb058e 0x1b8625186e091a7 0x21ca29bc2db0a6d 0x1932439c4190a06))) (q (q (w 0x2a64000450d8a1a 0x23f61d2839891df 0x7ac487c30115b9 0xf2493c68109b6) (w 0x122c493893780ee 0x256c01081eb1036 0x54a493c023004a 0x3ac0fe80ed0ab2)) (q (w 0x7a40f3810f0382 0x191405c8077007a 0x19d40f58063124e 0x19e42f480170c16) (w 0x8c012895b0d02 0x7ac2408936802f 0x1c8438b40258d02 0x166c09685f6821f)))))) (q (q (q (q (q (w 0x1d642f241538d06 0x163c1d786168383 0xeba0f3c67f0cee 0x4b42c085910b2e) (w 0x21d20f3c1e70252 0xc2c49041e986e6 0x20a417f82e083fb 0x15661d289f285ff)) (q (w 0x256a2c8c50b0079 0x1a042cbc18b05da 0x185e306877709b6 0x10ec2318ae70671) (w 0x268411a840b05da 0x84401d825f0b5e 0x61449681f70fae 0x17a433d8679007a))) (q (q (w 0xc044fb83f90a16 0x22ca33ac0710cfe 0xc0405e85af1342 0x27dc55a47218cf6) (w 0x273447847598602 0x11fc205803d0316 0xd6c34187210eb2 0x27dc19e834106ba)) (q (w 0x1c86306867500e2 0x102c24083bb0079 0x27dc0388ae50d02 0x185c39082ed0056) (w 0x19d4419402b8c1a 0xae01586170c1a 0xf2a33acadd0d01 0xfe4285472181da)))) (q (q (q (w 0x22ce12f803a9053 0x112c08588010815 0xdcc34284b7044e 0x28b452583cb06de) (w 0x118c23286790916 0x19fc18089f7060a 0x6bc03b81f70cba 0xf2e3068185125a)) (q (w 0x1a1a400c3d10d11 0x21f4400857904c2 0xec10d84170cf6 0x7dc0ce867f0602) (w 0x61449681af00ee 0xf2e33c83cb0c1a 0x27dc01e83010ce9 0x14cc47f833e8af3))) (q (q (w 0x15e4400c18b05da 0x122c4fb803d1052 0x8c00b88f08af3 0x18341e585790042) (w 0xc040128a4a802f 0x105405a402593ee 0x8c012807904ba 0x1a141b9860d0042)) (q (w 0x27dc01e8829100e 0x20a44004023802e 0x201c38780230cea 0xc044fb803d1052) (w 0x185c01580170c1a 0x1dc28d40238cf2 0x5c3068023004b 0x9c200bc6170056))))) (q (q (q (q (w 0x97401781a30446 0x262c4ae4023805a 0x16e203cc6d30d6a 0x271205ac5f5099e) (w 0x1f1a111c30113ee 0x180420643cb8902 0x16521f0c3e1117a 0x164c2c28581046a)) (q (w 0xae618082b88a37 0x108c12e81a51381 0xfb408a85f08af3 0x164c45485ee8c03) (w 0x19d608a85f88c2f 0x1f2c06d86170c02 0xc00b81a504e2 0x27dc01e887d0a62))) (q (q (w 0x62c176895b05ca 0x940008397000a 0x15e405688e907f2 0x18060c582e50366) (w 0xc4c236849106d9 0xfe4298832705f6 0x17e456085bc85f7 0x2b042d94313922e)) (q (w 0xa2406d83130bde 0x111424e82170396 0xf9c2c943138a62 0x16ec49786d086db) (w 0xc4c1b68a4b08fe 0x1c3c4fb803d0602 0xc4e5378001072e 0xc4a1b6c8090af1)))) (q (q (q (w 0x180417d833908ae 0x11dc1b680ad0042 0xc0028017072e 0xfe4012800110fa) (w 0xbb44ad88e905ca 0x23b217dc0fd0316 0xc0417282fb0882 0x21f40018005002e)) (q (w 0x23a41fc802513ee 0x1c23489c485f7 0x1c3c20d814f04c2 0x3ca189c2650602) (w 0x1c50884ab0532 0x15c189823104c2 0xc4e002800304ca 0x126a1b6c3010fb1))) (q (q (w 0x12643d0851b0562 0xf9e389803d08b2 0x2b41f3836d1365 0x295418082710dfa) (w 0x1f0c29880050462 0xdb600083131012 0xc8c24c85630671 0x2584124845908c6)) (q (w 0x202452a87c306da 0x14c41a38231062e 0x9417d83130002 0x5c47483f910fa) (w 0xdb64fb8003000a 0x1b2c2fa83f50b71 0xc043878add0d4e 0xbaa1f3c713072e))))))) (q (q (q (q (q (q (w 0x113c3d3835508ae 0x6943e18a5508a6 0xd1c118836d1012 0x417d831307ce) (w 0x14c41fc8025007a 0x9600289f711d2 0x25841aa846305d5 0x6941388453089e)) (q (w 0x3fc081819e84e3 0x20744d9849701e6 0xc19c846308ae 0x67e18b8071000a) (w 0xd041ae8897102d 0x26841cb8271033e 0xfe4000880914aa 0xc0440382310a0a))) (q (q (w 0x1c40018005002e 0x67e4fb803d004a 0xd6c4d0891100f1 0x1400b834106ba) (w 0x27dc01e80250006 0x9c611a85fa80f3 0x1ab42df83f50bf5 0x16fc09485fa85d7)) (q (w 0x1c3c389822285f7 0x1c7c2dc4223833e 0x17d2189c70f0e26 0xdcc4fb83f715ba) (w 0x1a9a18bc9f70a5e 0x27dc18b870f15ba 0xc4c38787130602 0x117410a8798862f)))) (q (q (q (w 0x1484043850708d2 0x1bfc1df801f028e 0x105c3f7833d1112 0x7e012807107f2) (w 0x1ab435c848104e1 0xc4c00f83170d9a 0xf418080790446 0x67c20d871313ee)) (q (w 0x7c00088e8803f 0xeb43b6806080f3 0x1e41fc8149082e 0x1c4004800306ba) (w 0x2714012801f005e 0xc04389819f0e1e 0x6941c5401f93ee 0x9400f82e506ba))) (q (q (w 0x1e603d86d080c3 0x7740898961000d 0x1c3c53782a300f2 0xfe4231839712b6) (w 0x1843dd83390a62 0x3f40118423015a 0x62c17682e50a5a 0x5c4fb803d003e)) (q (w 0x940388003000a 0x8e0c289cc803f 0x99c00fc025003e 0x8c40a7875880c3) (w 0x2684074813280f3 0x1e203dc009023a 0x8c420d84690dc6 0x7c1328261000e))))) (q (q (q (q (w 0x21e14c890c80f3 0x1429884ab01e6 0x1c03c88e90006 0x1e600f826504c2) (w 0x97425580871355 0x8d2043c5310006 0x1aa42fb86b5153a 0x3a64fb89110b76)) (q (w 0x1b442fb8a6d07e9 0x3a423f86a90b76 0x23a41fc80870462 0xb9407e844113c6) (w 0xc0403d80790316 0x940018005002e 0x27dc01e8061003e 0x2a74387871e80c3))) (q (q (w 0x5c407e87731412 0x1840b98421084e 0x7c13289f7007a 0x1a00fc0250046) (w 0x1dc0c2896700ae 0x1dc0c281f7033a 0x209c332402384c2 0x15e184891c804b)) (q (w 0x199435a8a5d0d75 0xd2426785ba80c3 0x2dc56440798bee 0xb92043c01f00f7) (w 0x19b433580e98882 0x16ea089c47f0902 0x51e2fb86b510ce 0x51a0cfc203091d)))) (q (q (q (w 0x28920a3c5f70692 0x123c2fb859b0692 0x10f44fb803d0fee 0x6bc130844a842b) (w 0x11240c58077125a 0x54a0c5c2e50846 0xf43fb8215091e 0xc044fb835b0316)) (q (w 0x1400b82e5087a 0xd04074801f0006 0xf40cf81468317 0x62c01182671342) (w 0x10f418089f70682 0xc002801705ca 0x239a0a3c0e9003e 0x2dc2cb8a9d0046))) (q (q (w 0x7c0018005002e 0x5c133807913ee 0x3a400f8003000a 0x52e133814a81d3) (w 0xb842b486390a9a 0x3a41fc8895146e 0xb942238423028e 0x392074c00905da)) (q (w 0x28a435286c30162 0x21a2072c5b70be6 0x2b418e8147800a 0x27dc07680b5022a) (w 0xc0028017016e 0x1c7a05ac0e9029e 0x1194443418b816e 0x614496877b028e)))))) (q (q (q (q (q (w 0x20d20cfc3f900ee 0x8562e085fd0e96 0x3a40a780b71595 0x27dc451819f007a) (w 0x17d405a86a68447 0x2d613388a301d2 0xf405a84810445 0x2d64fb88a3033e)) (q (w 0x53c05a818b0cd5 0x228c0cf803d01d2 0xf8409940b593ee 0x228c07280b5023a) (w 0x7c13383f90012 0x19603285a0816b 0x28c2072c0210a95 0x62e36786af0902))) (q (q (w 0x67e2fa80d30d4d 0x21c08984810316 0x5c074830100be 0xf400f8003000a) (w 0x99c4d089f70046 0x2d40114087816a 0x3641c4807e8047 0x72c04287050156)) (q (w 0x1a02dc79d00b6 0xbdc12f805b04c6 0x21f4038802f01ce 0x16e05e8009023a) (w 0x268203fc01f016d 0x1dcc3cb405b80b6 0x21621084270e1e 0x2ae04f809b06bd)))) (q (q (q (w 0x2d6118883714aa 0x27c12187eb0895 0xa2c4d981910dfa 0xccc0af84630576) (w 0x10643b4807f0616 0x8c427a8807016a 0x6e43d8828481b3 0x9240c886fd14fa)) (q (w 0x8c43b4809701de 0x1ab2074c0b50832 0x147c35c85bf04e2 0x13e42e041138a3a) (w 0x22d40eb41918b66 0x27bc42081131516 0x268441489890562 0x90c22c89e9007a))) (q (q (w 0x12ac05680bb051a 0xd7c489881d0e2e 0xc044fb832301d2 0x364118876907f2) (w 0x2ac27a8807016a 0x3a653f89d48157 0xb6c177889308f5 0x26f4121837b05ae)) (q (w 0x11c07486ed10de 0x2a0c0de886503a6 0xb2c055815f0ed6 0x1da405a841901b2) (w 0x1fc27a88070462 0x1fa2023c0b70e1e 0x19fa03fc00300ea 0x47420840ab9432))))) (q (q (q (q (w 0xc8404640d981ce 0xd6c08e80d906ea 0x39c1e2801302f6 0x4c1b080ab0266) (w 0xf1407380ab0266 0xac0918572811b 0xbc0bd808a8057 0xbe1ad800900e2)) (q (w 0x5ec04480591211 0xbc015800f00da 0x39c08e835b011a 0xae05583c50266) (w 0x10aa02cc4f9086d 0x174401e84f908fe 0x27dc5268367076e 0x175409a8781023a))) (q (q (w 0x170c07385cf13f6 0x23623e8a2280e3 0x64a06cc4550869 0x7600e81990146) (w 0x174a072c35d01c9 0x121c52540e984a2 0x14f42e987af01d2 0x3a62ee84f7099a)) (q (w 0x172c2e680711489 0x3a607483f911d2 0x44e0dc84e1133d 0xfe43d78a2f0ba1) (w 0x2154171899a826b 0x22fc16a82db0c52 0x170c1d28407026a 0x17742ea83f90ba6)))) (q (q (q (w 0x106428181130b96 0x171c2eb85030a66 0x1214292847f08fa 0x1032074c0e90bb6) (w 0x144a09ac40f069a 0x24e20ccc5390912 0x9f20e9c7bd137a 0x18d43594223834e)) (q (w 0x6de0db87928487 0x290a128c22714a9 0x141c08942718602 0x9f64fb8aae8227) (w 0xaee31e847f0e1e 0x9f6387830104f9 0x13c41ff83fb0919 0x1a142de813f0602))) (q (q (w 0x12fc3e142d58d56 0x2acc39b42e5908a 0x1b64069866e85db 0x3dc35583f911d2) (w 0xb5435b8aa10c7a 0xb562fc86850b7a 0x18e424e831f07d1 0xdac1d7814906c2)) (q (w 0x80c10086d10b3a 0x18f434c86c303f6 0x193a177c2d50d0a 0xbde1b08a4d02f6) (w 0x19ba189c3f90292 0x1a14180882b11d2 0xfe41d785db05de 0x11fc36883130b3a)))))))) (q (q (q (q (q (q (q (w 0x1b0c34c82d50c7a 0xc0415d42ef84fa 0x1a1423c88428577 0xc5e17786b7074a) (w 0xee42b5824909e5 0x41429b84bf0882 0x18f424086cb06ba 0x1a6416a82ef0002)) (q (w 0xc5c36c42d58d86 0xaec36882d50dae 0x178436c42bb84fa 0x1b5c35586b7074a) (w 0x1b2c23f86d105ca 0xaec3878a4b0902 0xc0434282ef08f2 0x3de31e80f713ee))) (q (q (w 0x3dc1a084010db1 0x11e435b83010d56 0x1c1a07bc68505de 0x258215dc0270042) (w 0x240a16ac5310372 0x141c1b242e58a0e 0x9ec34242ef8372 0x1a1213dc6d909f6)) (q (w 0x98c55c43178262 0x176c570866e863b 0x3dc36180e101da 0xa2455b866e8643) (w 0x36c29881c30396 0xc844a9866e869b 0x5a41a686ab01da 0xd3629880f70d32)))) (q (q (q (w 0xd5607b8699138d 0xd4a1b2c1b901ed 0x7d448583330836 0x3dc1aa832106ca) (w 0xc8635580ed0cde 0x2e42de831d0cad 0xa5c1e3431d8162 0x38407685db0cde)) (q (w 0xd9606d80f706ab 0x6540d083350871 0xd94337856b0fba 0xd3407b86ab01da) (w 0xd5435541958642 0x11f4368820f0ad6 0xd3419081950d96 0x65613e80f701b6))) (q (q (w 0x7ec1fc89770d6d 0xccc237427d8d0a 0x19ba190c53103ea 0xc840d381b904f6) (w 0x65407b841b04fa 0x195c0d7879284f7 0x45c05c831d00c6 0xc5c07b89f70cea)) (q (w 0x65413d83f90d6e 0x9ee1208752832b 0x19ba0cac1950bf1 0x27dc34c8583148a) (w 0x3de0ca888b01ee 0x6560c281870145 0x127c0fb842f0679 0xb9e0d082e684fb))))) (q (q (q (q (w 0x27820c4c1891399 0xc0415043178396 0x1a1418080f68543 0xc5c14240f78db2) (w 0xf4a18bc18703e6 0x6e40c3822f0cee 0x274c3f0860c863b 0x1d4c38b8317012e)) (q (w 0x25e0dc8507063a 0x17a418ecab10cf1 0x2b404b865d03d6 0xd363a9879300c6) (w 0xf7218ec1eb0639 0x1dec33d43558752 0x1dfc1ee4365874e 0x16bc04d80ad06ca))) (q (q (w 0xd340dd860d0176 0x15341e243658ea6 0xcac1cf84670442 0xf7433c807311c2) (w 0x140c230874901ee 0x197433f83650a62 0x17a40c380ad012e 0x6ec30680bb0cee)) (q (w 0x16ba1b2c753069a 0x92434385ff06aa 0x7dc0ce89e904c2 0x183404d80bb06ca) (w 0x19fc1a681af0376 0xd363a980ad030e 0x10f44f187f90d0d 0x10e421d85af0eee)))) (q (q (q (w 0x8405e896712b6 0xc043a9834d0052 0x2b0c2f4434d830e 0x17a4058831c86ab) (w 0x9944ab896700c6 0xd541d4868704c2 0xc7604b865d030e 0x36420a83510cf1)) (q (w 0x19fc112810b04ce 0x3dc1a6821d030e 0x42e315809709fe 0xd34085825f0475) (w 0x25c18e85af0eee 0x98c54640978c56 0x16bc04b81f30482 0xd340c3867f063a))) (q (q (w 0x6940d640978c56 0x42e0c381f312f6 0xec4ab81cf0ef1 0x1064113810b0342) (w 0xd340c3867f12be 0x86a04bc62b012e 0x102a085c1c3033a 0x6b6242847f012e)) (q (w 0x12b210dc83301ed 0x87c2a787c10782 0x89627d84d30976 0x3da11dc95b01ed) (w 0x159c2da431d89fa 0xac61588592869b 0x3da1aac50501ed 0x27d43574365900e)))))) (q (q (q (q (q (w 0xe2621383da86db 0xe2e1fc835905d9 0x3da1d4c3590675 0xb1c40a43ad896e) (w 0x27dc56743c1858a 0x1a1a1edc5fb078f 0xf6c0fa81fb056e 0x2494146830113ee)) (q (w 0x167a15bc0db0a0e 0x4842df86b906ce 0x1b1408e811f024a 0xadc08fc5dd0d36) (w 0xab2090c0ef0bf6 0x17ec078804d023e 0x13606d8ad90aea 0x1d842ba801f0559))) (q (q (w 0x17ea026c04d01b6 0x3c64fb80630232 0x1a1c14689f70fa9 0x1452092c0f10602) (w 0x11f436985070f52 0x1e4c366869b0d8a 0x11c4fb8a4b055b 0xa0a15bc301024a)) (q (w 0x1dc2ba8121045e 0xade09282b700ea 0x27dc078892b03f1 0xa0c10e82b70cb2) (w 0x27dc0a640f1824a 0x1962078c0f101b6 0x2e407841258172 0xa642fd811f029b)))) (q (q (q (w 0x234411789a30cb2 0x48428389250516 0x1dc0b2428392c6 0x268c0e587eb1476) (w 0x258c34d88d10512 0x1cfc09242b78506 0x47c078804d015a 0x1b140e589a3052e)) (q (w 0x1a6c14188c112c6 0x3c64b1814c809b 0xa144b182411345 0xc7208fc2b7009a) (w 0x196435689b3055a 0x1a1c2cf812d01e2 0xf4c0f7811f0412 0x258c4fb804d050a))) (q (q (w 0x1a6c14182b71182 0x13628385fb0602 0x1c6440e87930ec9 0x15d2078c04d00ea) (w 0x1c6c5388ad911ca 0x29ba078c0f1009a 0x3c602680f1103a 0x1c6208fcad90e25)) (q (w 0x1d40fc8713030e 0x3c4090811f0aea 0x71c18c404d809a 0x4f40bd808903ea) (w 0xf14039822d06b6 0x3c61fc811d0156 0xf7a08fc4a30eed 0x4cc2f484d104ce))))) (q (q (q (q (w 0x3c401e41218e9a 0x39c09989f708fe 0x4963418a4b01e3 0x5361808a490d11) (w 0x151a0f7c6770625 0x2ac0f742418602 0x7be0738133078a 0x1a0c07881211495)) (q (w 0x1a2427d89f703de 0x99c2e440f18602 0x261c09186f909be 0x13441ef41218266) (w 0x99c3a641ef8ebe 0x486099812103de 0x47407388db0789 0x27744c48a4a83df))) (q (q (w 0xa0e180812113ee 0x48c3e680e91495 0x13e4092830109f2 0x27dc141878101aa) (w 0x3a618081ef0242 0x17b416781b506c1 0xf14055811d07f2 0x48607380e90266)) (q (w 0x49618084f91589 0x12720dac3f901cd 0x298c1ba831f02f6 0x48420481b506c2) (w 0x3a41b581330156 0xbda090c3c501ce 0x2ac33b80e9023a 0x4840738133078a)))) (q (q (q (w 0x19e2055c0e707f2 0x19ec32285cd0736 0x1a1c13385ae81d3 0x33c1ff83a5074e) (w 0xfe4180867b01d2 0x16ba067c0ab0bd2 0xfec43e40e9869a 0x83446e888e8243)) (q (w 0x1cc00041b58412 0x834104844a83df 0x166409686808507 0x3c6078865c855b) (w 0x160203cc0790d05 0x169215bc5850252 0x4ee15b813b025a 0x164c3548a510cc5))) (q (q (w 0x1f0215bc5ef0d5e 0x6cc17242cf8522 0xb96298816f0f62 0xbde46b84c50bfd) (w 0x3da18cc20b1359 0x1064261431d8ef2 0x89c07b431f8a06 0x8ae11580f6844f)) (q (w 0x3da1b0c4b101ed 0x140c07b43d3896a 0xf7620c80f687b7 0x225a1efc4a30991) (w 0xc0427443e18602 0xfa618084e487cf 0xdf21bbc37701ed 0xc04289437d8946))))))) (q (q (q (q (q (q (w 0x1046180850e87ff 0x3da20bc3010ef9 0x130407b42318462 0x8ce11980f68833) (w 0x1ce215ac3010569 0x128c3ba442b8602 0x106e251841a885f 0x3da223c4a31031)) (q (w 0x1bbc07b44499036 0x114e1808a16889f 0x231222ac84901ed 0x128c17c445d8602) (w 0x119631180f685f3 0x1f6a233c3011191 0x128c478446d8602 0x121e3a180f688f3))) (q (q (w 0x20aa244c8bf01ed 0xc04159448d8602 0x123e43f80f68567 0x3da248c77301ed) (w 0x28ac07b449b9366 0x12c618087be893f 0x3da191c32301ed 0x284407b44b590a2)) (q (w 0x130644f80f6896f 0x2922261ca5501ed 0xc0451844c58602 0x139652080f68993) (w 0x1b92274c9dd01ed 0x1e8407b44f18602 0x13fe180873489f7 0x8d2281c4a314dd)))) (q (q (q (w 0x128c0a742358602 0xff61fe80f6829f 0x213a282c60301ed 0x128c3b2450f8602) (w 0x12a625184a88a27 0xa9a265c4cb01ed 0x128c53842a78946 0x148629380f68a37)) (q (w 0x3da293c53f01ed 0xc0427e452f91f6 0x14e640e80f689fb 0x240a1f8c3f101ed) (w 0xc3c07b453d8946 0x14fe1808880861f 0x3da2a3ca9501ed 0xa6c07b454b920a))) (q (q (w 0x153e18085828537 0x158e2518301158d 0x203204ac3010129 0x128c38745678602) (w 0xe461c880f68ad7 0x3da1afc35f01ed 0x1da407b4347868e 0x15d644280f68ae7)) (q (w 0x2ba22bcc30111a5 0x62a2c1c3010946 0xc04200418b8602 0x161625185a88803) (w 0x3da128c25101ed 0xbfc07b459790e6 0x11de251847685ff 0x2ab2046c3010119))))) (q (q (q (q (w 0xc044e245998602 0x51e25181468b37 0x3da087c10f01ed 0x2d407b40a18142) (w 0xc042518ab4816b 0x2ae05580f68603 0xb92067c0cf01ed 0xbdc07b42e58946)) (q (w 0x3de18f80f685ef 0xb82030c0610cf5 0x72418489950636 0xc7e26a8a5e8637) (w 0x32251c5e10b81 0x105a106c20d0412 0x2a4c350459d8682 0x24c07c810c8b3f))) (q (q (w 0x43609f834c8127 0x192a09fc4d50991 0x11c420845a989fa 0x1c4406e85a88823) (w 0x191409185e488e3 0x254432245a98b92 0x16a432486368b7b 0x1f455f45a98ca2)) (q (w 0xce01981ff00ba 0x1760e085a90b79 0x17602e83f90b79 0x16ac2f281290c89) (w 0x24ec0ea407d80ba 0x135c38883008383 0x16a6522865a83ab 0x1b7408a88e9020d)))) (q (q (q (w 0x192432881c1028a 0x11c438885e500fa 0x237c32d410787f2 0x16a62d486448b7b) (w 0x1dea2dfc64300fa 0x171e2df810706aa 0x189c08983dd0ca5 0x173e32a847f08fa)) (q (w 0x114a2eac3dd0225 0x4e434845db9396 0x17e6004800f0026 0x5a44c6820b13e1) (w 0x19941cd85e68bff 0x1f021cdc5cb0cc6 0x6ac54c46019352 0x10f41f4460382d2))) (q (q (w 0x188e50686b28c2f 0xeea313c3ed0d4d 0x1012314c00103de 0x166401e44058e02) (w 0x18d653c865a8c57 0x204231cc2690a31 0x142c04b463d8976 0x195e4ed85948c9f)) (q (w 0x4bc33d84f10b29 0x229412481d289e3 0x2b62337c20f0416 0x1ffc34446758372) (w 0x1ccc35f467f852a 0x12841b583788d0b 0x5b40b981fb0402 0x1b04212842302e2)))))) (q (q (q (q (w 0xa4415943798406 0x135c24886250cd2 0x1084399803d06f2 0x27dc4ab8423084e) (w 0xace0b9817102da 0x5cc15984db1411 0x19a2159c17102da 0x108411089170922)) (q (w 0xe7c09480b1084e 0x255c1338a290b6e 0x5c40b689470d4a 0x30c01e437982e6) (w 0x128621284210902 0x108c23e87310d81 0x1e5c22945b7884a 0x28242db82b30cd2))) (q (q (w 0x114e0b9816d02e2 0x16dc229845d0921 0x108450483790d8a 0x5c40b9816d084e) (w 0x85a1bcc6a513ee 0x5b424b897f06d6 0x85e212842302e2 0x1b0423f808514bd)) (q (w 0xde4399803d042e 0x27dc21184210566 0x25bc1db8a28810b 0x1a9427c86c6842f) (w 0x21427686508567 0x16dc21a86be86f3 0xacc52f84230842 0x134c4fb837902ee)))) (q (q (w 0x21432882170d8a 0xacc56440858be6 0x10cc2838324842f 0x128424b897f0d7e) (w 0xc9621284230842 0x99c1cf810d0bc1 0x133432886c5088e 0xb7c192821709b2)) (w 0x1ac44fb89570846 0x5c40b68625010a 0x42c6a502e6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123160269013145),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,100615112966208),(13,136904701649097),(14,8486502164842085818465),(15,12550856839),(17,136901480013959),(18,8264979067333490638880),(21,999899733059444767),(23,8412728695498912964743),(25,4624946521289065194346043797512329),(26,131956428636193),(27,9187482954240879911051),(29,1026919682966642856),(30,11677450286),(31,563015380470546464),(32,66497856892333821558685842),(35,1499259),(36,8855225379884650250379),(38,1116995523670524024),(41,127006680727726),(43,9224389963082987061386),(44,4612217505312737550398),(45,123157584338977),(46,100065826226209),(47,126456320417824),(48,8855446063958139985952),(50,648586519216644111),(53,1080966727188471920),(56,702623668639113244),(60,131953878827120),(61,12483215470),(62,12214255649),(63,1035930730847658123),(64,14966702233),(66,132506520608883),(67,16711606407),(70,549501283858890807),(73,66497856892333821558620298),(74,309518258860462682981649350687),(75,127005874454574),(76,873796744135131270),(78,9224218816400468443279),(80,9224471039421151887474),(81,8486502173637977514081),(83,1085468127255675049),(85,10469916705),(90,1126024164207419506),(91,1523835),(96,12215058583),(97,129757540212911),(102,1085470326144606353),(103,122606016413760),(104,4464621008333423632416),(105,309520676490623888115099762719),(106,10469720097),(107,68916999808162835058630795),(108,1117024664487215270),(110,119309226336310),(111,265742616732360733),(114,1085489566121599111),(115,15033663521),(116,123155503128600),(120,102265050890273),(122,8855274904082622709790),(123,136904701288562),(126,127008761110663),(128,15436529783),(130,136905372278929),(131,1013409982253522998),(133,131953275003024),(135,58639802121807688792850546),(136,8486322025807343886504),(137,131956563468463),(138,279240771163602966),(139,279240771163602958),(140,279240771163570190),(141,279240221072211982),(143,7986896960),(144,9664471073),(146,68727396483163),(151,123155504037921),(153,10470228001),(154,68917073752787108832215193),(155,123155772473377),(156,657601420891791393),(157,83572547919905),(158,14899765390),(159,517974437200093243),(160,123154966519841),(163,6863013050369096867955),(165,1121496923335000208),(166,64878568538171),(167,15436013683),(168,4543804506496269513908288044007562),(169,131951059927073),(170,11289920815357093109778),(171,53331817324569),(172,873790146729820294),(173,873792345753075846),(174,873796743799586950),(175,124804368777350),(176,824242854582894622),(177,873791246241448070),(178,873793445264703622),(179,873797843311214726),(186,107214464712872),(188,1035927978108117031),(189,8412728714192221315217),(190,96218610016391),(193,4612235510914348630090),(196,1040434330005020807),(197,1035896091935465519),(198,8523413684433464967302),(199,1035927981531660455),(200,10201554968),(201,1035927981128999046),(202,8191178623677325320289),(204,309521886228307428464094838833),(205,74962256293718159898493070),(207,569490201357028887910840393760),(212,544999333096251417),(214,100612898152512),(216,549505682576826430),(218,6641625099886482169889),(219,8523238035801190285451),(223,837765199746654346),(224,68917073752784909808959645),(228,1126024165214027944),(232,544755278406032920444406988938),(233,75264524642111064458494120),(234,12214755438),(235,16107135088),(237,36874451373274354178801679),(238,132506654679185),(241,8264983604474263158880),(242,74959156740739992966660127),(243,72846082666500015677251615),(244,517964540789874719),(245,524351),(246,71335109859450507744387247),(247,1008928922346332303),(254,122059079671947),(255,8412728729037172129949),(258,999913479774527633),(262,8412526042863006523531),(266,837753101896630304),(268,1035911484024561697),(269,1818738),(272,409860003831472150),(273,770182610449481754),(274,37783396492986988374745143),(275,100617462112370),(276,35188331962400),(277,102816485367922),(278,123708615549073),(280,102816619585650),(281,100617327632498),(282,35667370399226972550193177),(283,950361788171845811),(284,8486398574354611904646),(285,127006881923186),(286,851283145185796126),(288,563014831989833787),(289,1035951069798907993),(291,102816082436126),(293,132506990280849),(295,752167662586880050),(296,9224389950988023382130),(299,131948845260890),(300,123709823778976),(312,35738154917920),(315,549472143847866410),(316,5755947150982540312606),(317,1040432131384664214),(318,72845971922998924680749198),(319,12483256350),(320,136354877857822),(321,8412526042863006523534),(327,288262813892468750),(329,4612231017210325721117),(330,102265050898493),(333,1017936123883069554),(335,5050916748228279694518374927654944),(336,292766964819157017),(337,549504033309073455),(339,102262836715550),(340,436884901674082330),(341,409860003831472142),(342,1035907085977788447),(343,247715573772009494),(344,5313067643035485200406),(345,1876091),(346,35738289143840),(347,1080966174814715969),(348,35738289045536),(349,102816082485383),(350,7919394838),(353,125903880405126),(358,14794739153262386675778),(359,4612203968122623287322),(362,122608097337519),(366,9187564043226448666818),(370,8228157686815741288563),(371,127006882013353),(373,1116976278525599832),(374,72846082666528056580374688),(375,134702725243055),(377,1035949973643051142),(378,123709823385745),(379,9150625517432280096882),(380,136903225057395),(381,1116976278525190177),(382,1121521663084945561),(383,8523422702079556730994),(384,64878904459326),(385,8855279414832968810608),(387,66498779238544706291048588),(390,136904701657289),(391,67404772626995720615936114),(392,9224214310602019102867),(393,8892357587951122849937),(394,1121528813870252237),(395,619039843484436965496116863146),(396,132502896615590),(397,41543243216104227631549184819070304367),(398,129757875617906),(399,549502383840616510),(400,1017936123144822954),(401,1098993770350174322),(404,8855274904082622922784),(408,75566276283479634769928346),(411,14899871939),(418,102262836715584),(419,842273745229897842),(420,1080966172666748955),(422,1008889883777048600),(424,4501537041969656324146),(425,124258371461295),(426,16845856882),(427,517967839324758071),(431,842273745968218226),(432,1126034062429536370),(433,8892357580805304238225),(434,14899699826),(435,68917073626661577972457617),(436,1085494517279613073),(438,558509582222549017),(440,100061598179351),(442,8412728726838417309849),(443,117112149532786),(445,14228807826),(446,14161166451),(449,279256164393500686),(452,134702188298408),(453,1085491218274975904),(456,56524034345510701504708722),(457,96218677321867),(458,66528373276769),(459,136354475475033),(460,64877092290582),(461,1008908581581832247),(462,64876689539094),(468,1085491220154237070),(470,1126024165750882418),(471,72846193360510994301034649),(473,136347630026782),(476,9187505488733100589209),(477,1085463728604979342),(479,74961702850853658038632600),(480,16175079619),(481,9224457526973203611821),(482,10470162465),(483,78617229123610),(484,549489738181591066),(485,37783285758482651204272175),(489,1126034061355532402),(491,1044962122311000233),(492,136905372786883),(493,2056306),(494,15504007282),(495,134704402956403),(496,53332220182560),(497,8264983604474263158817),(498,96218878451854),(499,66528373178456),(500,66528373276776),(501,131951059410991),(502,517967289569181718),(503,63228026224710),(504,9224398956537406881906),(505,8191291180677627338840),(506,517963990832504857),(507,66525956661273),(510,1017936124017287282),(511,563017030879117372),(512,563003285842821152),(513,302093037066712476841127952416),(514,67077927714871),(515,102265050619931),(516,107212852961311),(517,131956831281216),(520,1067421839351775292),(523,53332488618016),(524,136905641074802),(525,15436898419),(526,9150670550679036493991),(527,14905523218638552064018),(533,292766965087731744),(535,136347428741184),(539,4612235522460697288766),(543,136354475212833),(548,842273746773524594),(549,8412526041763293757582),(550,136905372598441),(551,127558852591730),(552,9187577558973267247304),(554,1126024165952209010),(558,544998784213147710),(562,1126034062429552754),(563,63229301415995),(564,132506319282349),(566,436899747497443360),(568,119309226369078),(571,1008889887133007960),(572,6863013045421294633075),(573,131957301805228),(577,137455128559821),(579,1121530462801936498),(580,1080990917853790322),(581,12483256384),(582,292766414593564689),(583,1117016964952678514),(584,1099002566443196530),(585,126456051843095),(589,846779546565165170),(591,137455598067826),(593,5608247097605243535384),(594,136905372827849),(596,12483256435),(597,1004405533187612826),(600,8121122841),(601,644071375254183978),(602,1121511768487010418),(603,846779546565189746),(606,126458736795787),(607,1121528813870252205),(608,9224493557419087405170),(609,1126024163603136626),(610,68727396483131),(612,64878568759355),(613,9150458839161258426482),(615,35736208490521),(624,124257364730029),(625,1126002723126591515),(626,1121523312553697394),(627,545000433883291736),(628,131949046652958),(629,1121523315976298665),(632,1008889889079164975),(637,1080988716816547951),(638,63229301317694),(639,292766964282286097),(641,16643973235),(642,127007150415986),(645,123160268111919),(646,1008906378531831834),(647,549505682375499838),(648,4612235521360111829052),(649,136354877857907),(650,72846193220876314833387662),(651,914299450007707730),(652,837768498281513018),(653,136351656632435),(656,58639839069354975934070898),(659,68915708536074926610923634),(660,69823804902845402390650902),(661,1085494515534741673),(662,1040432129505370247),(663,1126007121710071922),(666,4612235524110300332094),(667,9187564041576778408130),(668,842273747041992818),(669,1085495065290580110),(670,75564800543959236167942259),(671,292764215570325529),(672,6715024705584699277343),(673,10201341985),(674,508942496181911584),(675,619045283687694375802805485682),(676,14351864145614343323654),(677,137455329632370),(678,564568668182813988854263464093),(679,7158178969941254324256),(682,3318037),(683,15503081502),(684,114907086069792),(685,3186995),(686,435807790716356108556700885127),(687,80273610948638),(688,3689727158897085054986),(689,67077927714878),(690,1035908187906162790),(691,83569393926176),(692,9187505493132019597506),(693,1007731),(694,83568923762711),(695,100067437764751),(696,1080944184179867760),(697,137454322860146),(698,9224493557421100908658),(699,68723839295536),(700,9224214306196724105248),(701,30238717501466),(702,6862891391048831197206),(703,3579078213603831308302),(705,7718420542),(706,616566985868173862585851461747),(707,126452159619183),(708,111608148492379),(712,1008928923754954814),(715,127003996086386),(716,549504033309048879),(717,8855473078960579854398),(718,114905475416096),(719,136354474967129),(723,684627416971264024),(724,100059517992992),(734,6714907609245273161760),(735,12483739702),(738,8191291227412979114123),(739,123707273224246),(743,8855279428574112505910),(746,1080990916712718450),(749,56220437682920203588845627),(752,563003285842886688),(753,98967590600794),(764,15033983009),(767,75264524664630714949877933),(768,702624767815409719),(769,8486344547104082747565),(770,819735405792378934),(772,837749804301860922),(774,80273610948672),(775,83571206004825),(776,409860003831472153),(777,80273610948698),(778,1008886590141939808),(779,128101225775220),(781,53331012018201),(783,4543804506497413293108400376414352),(784,7651246110),(785,126458870415393),(786,98967590600828),(787,8486020243945144647702),(788,8892339572451222691985),(789,783693413291532350),(790,116009685147786),(791,819708464737247286),(793,131948845154351),(794,819708464401399840),(795,68917073752772812697968785),(796,9187316312807323148346),(797,562999986703556637),(798,4612231017210325721143),(799,137454121509003),(800,563003285641371677),(807,1040454674191671360),(811,1008889889079107600),(823,75264524642111066874454191),(826,127006143799431),(831,102265050865723),(834,8560320698772996087910),(849,16643973210),(878,12215058455),(879,1035906536960811024),(880,1121528812863561843),(881,131956831797359),(883,3579078213603831504927),(884,9150422796067836272662),(885,122059549434001),(888,531469840704528415),(889,12215238702),(890,30238717501454),(891,1035930175721955355),(893,292751570045681678),(897,4501537039220809932859),(899,102816082608270),(900,837755294745616406),(901,1035949974046195912),(902,94012136865822),(905,16644882551),(906,436899197540114461),(907,102816284008602),(908,16644489335),(910,4612122917624928018464),(911,67078128984111),(912,4501415426636164587551),(913,1013431975237787790),(914,4612122900030057349150),(915,12483518599),(916,6862837339606965542934),(917,288262813892468758),(918,8855139778499266871328),(919,6715299453202066006080),(921,1044962122311065775),(923,132506252411040),(925,8121147422),(926,309518560870439562514044026911),(928,37783433386478436409106463),(930,707150362641645626),(931,80273610948732),(933,102262903136283),(935,12214788126),(936,12214829175),(938,1117015865104736310),(939,123157785567328),(941,563016480385097760),(942,136351925067834),(943,16643973150),(945,131956831387759),(947,15436013598),(951,12214788186),(952,549502382632558666),(957,2048225),(961,1121524408642306150),(962,4612235520810356006938),(963,1085494517078286505),(964,8375371313497647243355),(965,126457260597382),(966,131956831969391),(967,1085468127255666827),(968,1044962120432017583),(969,1040432130981970062),(970,8412557571358731739286),(973,15503745190),(975,137454323122290),(977,4058499894839288782865),(978,124258572689581),(981,132505715417264),(982,1425454),(983,15033663581),(984,137452511010989),(985,8597218666330316988586),(986,1080987070167130256),(987,531458844581478425),(988,1117024656970113136),(990,1026919682631073959),(992,517946946456313882),(994,1035927975893524519),(995,4612217503663067455550),(996,1126003273486385203),(997,137451504312474),(998,1080949679992610849),(999,409857804808216605),(1000,136347294523422),(1001,53199193063047703353057306),(1003,824254950418817166),(1006,102816082632846),(1007,1085492868750647490),(1009,56523075042764573104979992),(1010,102816149790862),(1011,531454995955179545),(1013,103915594293390),(1014,96218677321870),(1016,1085497268072161425),(1017,132506252443864),(1018,4612208489316584267835),(1021,1080899648723836976),(1022,132506655146185),(1025,132506050502795),(1026,563003285842427929),(1029,1040455772025577647),(1031,136354878759031),(1033,1080947480969617497),(1034,132506252296390),(1039,516126),(1040,123159866613912),(1041,102816082632849),(1042,999907979330437259),(1046,136905573990569),(1047,1121528813869965457),(1048,837753100084912186),(1050,279240771163602969),(1052,83569394008153),(1053,563000537063768138),(1054,4612235520809952845850),(1055,131951059410974),(1056,544971293200973856),(1058,1121528813870252208),(1059,436899747295928352),(1061,69521499588901809041162271),(1062,1121528814205984976),(1065,4612231007314720849945),(1067,126458737066189),(1068,100616857919578),(1069,1085463728873414798),(1070,616563056637872153013479776401),(1071,3579078211952684802070),(1072,563003284097818649),(1073,127008761045127),(1077,4612194978517701885969),(1078,4501442453732627988506),(1079,102816619552937),(1080,1085494518957400233),(1082,414381199000559647),(1083,136349643120670),(1084,4462635249165255837419295248351370),(1085,8264979114614570876959),(1086,15033565217),(1089,8486502187386436911298),(1094,1121528812326477993),(1096,1067467474185052302),(1100,136904701657257),(1101,127008761110697),(1102,1121523315976364201),(1104,797172872132165662),(1106,1121530463808970968),(1107,508942495712141344),(1108,292759816382890001),(1109,1080988167933608090),(1110,68915671624575129729958038),(1111,8523413698176957669542),(1112,63228093358106),(1113,8412539553661620387993),(1115,4612235521359776063548),(1116,4464548950739855573017),(1117,126452025376798),(1118,75264044999739702894657693),(1121,68727597850649),(1123,616564265231199967617458257975),(1125,4021727996733640753158),(1126,85215842402335),(1127,63225878470678),(1128,1126002723327918234),(1130,9039909001651069100186),(1132,103366643654795),(1135,562985691509030944),(1137,1121520012742893601),(1140,1818811),(1141,1080988169074720955),(1143,569520126145240954462455267481),(1145,1116991675178483831),(1146,63225878470687),(1147,6715051742027816812576),(1148,1085463729074946190),(1150,545000432608100374),(1152,409860005374984223),(1155,842273746773524627),(1157,1040428282691272873),(1159,549504032637960239),(1162,7158178974346951868550),(1163,63228026224662),(1164,1117015865373171770),(1165,1035949974650224842),(1166,9224389961433719619722),(1167,999910181239398539),(1168,999910181239644299),(1169,14564352146),(1172,4612194960923368357905),(1174,96218677297287),(1176,9224453007427771646086),(1177,6862625694617493258272),(1178,123153624801369),(1180,1121528813870399654),(1182,8560329705972249903150),(1186,1080925489730166817),(1187,98967590600734),(1188,621521163913794005111881080892),(1189,122058878337168),(1190,8412526042313250930856),(1191,1067475719784079514),(1194,619026846056105053289840967710),(1195,98967590600768),(1196,1130515118712807566),(1200,137451504312490),(1202,14832787602),(1203,96218878623886),(1204,9224214306203972616334),(1205,1121528813870096557),(1206,96768768655495),(1208,1080990366889271354),(1209,1080990369439408224),(1212,12550791337),(1214,96768768532615),(1215,16175112368),(1216,129757808771242),(1217,1126032413161808045),(1218,1067480117562171565),(1220,1007646),(1221,1117024664016519257),(1223,563016478237351968),(1224,1843387),(1225,6510321694),(1227,67103057473724805773148186),(1228,549502382565310490),(1230,96217066496030),(1231,1126031863405969578),(1232,15033630753),(1233,1116991675178483832),(1234,126458736525451),(1235,644050482989621270),(1239,1085495068780265643),(1240,63225878470681),(1242,1117024664419237999),(1243,563013181447069725),(1244,619028659481759492425294889094),(1245,6530710405377279090720),(1246,124806650757288),(1247,74962256293718160435437736),(1248,8412557571359201657000),(1249,96768768483467),(1252,15033122849),(1259,544998782937538582),(1260,1126031863406010538),(1263,100617059377294),(1264,9224394456786271568042),(1265,136904432869548),(1266,810742502202212376),(1267,9224218816400804126867),(1268,1026919682631098536),(1269,8855473063568490938479),(1271,9664684048),(1275,63),(1276,1008905284121591904),(1279,8264961083723387207711),(1280,102264782405655),(1281,100065758928919),(1282,107204598554649),(1283,72846488431801645016768544),(1284,1035926881885814886),(1285,132506721845393),(1286,126450683093025),(1289,1085497268139065489),(1290,102262836568097),(1294,554661217604986372478236524689),(1295,309521886523473348041890078779),(1299,516143),(1305,8264573740617845440534),(1306,1080963974448930848),(1307,1040453573673099399),(1310,100617126535303),(1314,68723839295520),(1321,123157785034785),(1323,3578961118364319481888),(1324,1022419930287661190),(1325,1121523314097250473),(1326,4612194960923368480800),(1327,67078129041470),(1328,616563056637872157412197679264),(1330,132506722246832),(1331,4685689757393031021134186086137887),(1332,1126029662772125869),(1333,137452510912685),(1334,1080987066072694873),(1337,136347495702621),(1339,819723304050090010),(1345,129757338886283),(1346,619026542606899267359222423584),(1347,56221470727570340897349654),(1348,3691397151),(1352,116006396297238),(1356,8486322025807343861928),(1357,1080949679992610877),(1359,1080949679992332315),(1362,8265132239754171080737),(1363,9187523502580377649304),(1364,10201784459),(1365,1121528813869990061),(1373,531473140044521497),(1380,8188248174),(1381,67078129041455),(1382,62870636662092568835793031),(1384,53332488683552),(1386,137451504312347),(1387,56523739175041337412280346),(1388,127005338452103),(1391,1126003273486450863),(1393,8854941592625858428942),(1398,15033147422),(1399,1035907085978009647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1084042835508c9 0x1e7a042c2df084e 0x4360b98573046e 0x5b4312857712ad) (w 0x25fc0fd817302e2 0x17ca042c0850cd2 0x24f210bc2550172 0x10840b9831b08fe)) (q (w 0x108c16f816d05b2 0x21436089f70d26 0xb661d28402846f 0x136426a86850ca1) (w 0x282423e846685bf 0x5cc0b680850d82 0x90218dc66902e2 0x1b044fb803d08fe))) (q (q (w 0x5cc0b68625010a 0x85a120c66902e2 0x9043998651043e 0x108c210843502ee) (w 0x85e18d866913ee 0xf6c086823714bd 0x85e15989f7042e 0x27dc01e82030ff5)) (q (w 0x189414880850d82 0x5c40b9816d12ae 0x108416f416d8cd2 0x8c16141738846) (w 0x1ccc11981bb101e 0xf6c0868573133e 0x5c4210816d02e6 0x8e10b80850846)))) (q (q (q (w 0x109c21084d70921 0x137c328410d8046 0x1084061410d821a 0x1b043158023084a) (w 0xacc4fb810d010a 0x21609c86148047 0x155a061c87d00da 0x120445d410d86fa)) (q (w 0x27dc4ce803d02db 0x5c62fa80470136 0x157c0b0808710ed 0x80e1be836482e7) (w 0x5860b889a502c1 0x58455481730731 0x1d9c04d836f015a 0x21c3af839882c3))) (q (q (w 0x2b455480bf02e6 0x23f20b8c09b06de 0x99c2f885fb0ebe 0xdbc05683f902e2) (w 0x5ce0dd879282e3 0x43210bc0471591 0x4360b881610136 0x58633c82210cb9)) (q (w 0x62a0b8c0470e3d 0xe5c1cc4237833e 0x21c1ed87130ef6 0xdf41b780ad017e) (w 0xf6c26142418136 0x90405e815f0132 0x26604d82c906fa 0x1d72120c37d0475))))) (q (q (q (q (w 0x90404c42b38442 0x42204cc62d0136 0x30c43e8055104a 0x156055811d0006) (w 0x116022804f0211 0x13e08e840d00a9 0x1043f5825f0019 0x30c43e8aa50fae)) (q (w 0x2ac02783f90002 0x25941bd837d070e 0x8c001811d1246 0x8c12f820c801b) (w 0xfe455480011386 0x1e3c12f85148083 0xdec16480410f6a 0x2aa400080750136))) (q (q (w 0xce4011809907f2 0xfe4554800100ea 0x10604c830b0132 0x12c028825b03f1) (w 0x50c394404b8132 0x12c01e857d008a 0x2aa400680ad13ee 0xdec1c38965021a)) (q (w 0x26c04c80410406 0xf448f87288097 0x80c02589f71242 0x2aa400680ad0082) (w 0x3604d810d0132 0xd543bd81b70001 0xacc356404186ca 0x524209404b84ce)))) (q (q (q (w 0x10fc025404f86b6 0xe74268804104ce 0xdbc1718923009e 0xdec16b878b00da) (w 0x1222025c96506fa 0x11608e80ab008a 0x51408480430f25 0x15f406d8063007a)) (q (w 0x11408a81190e52 0x27dc1fc87f30406 0xb6c1be89651246 0x2a1a021c37b070e) (w 0x5ca022c9f70b8a 0x1ed40228001066a 0x2a1a022c87d05ae 0x1e3c459405193ee))) (q (q (w 0x1d43c9818703ee 0x8c43e804500a2 0xd9419a8040808b 0x1e2c0258043008a) (w 0x2b41bd837d05ae 0x26c01480bf021a 0x23cc1ce4041801a 0x99c0b3816502c6)) (q (w 0x104171836f0592 0x26c0068029017e 0x24d436d400d815a 0x19fc14a865c8083) (w 0x1160e881368087 0x12e274898914bd 0xaec01e81790f45 0x9c11d80b713de)))))) (q (q (q (q (q (w 0x25b401e40518052 0x27dc02881fb07d6 0x42c4964051804e 0x297a02ac02712fa) (w 0x8ec080804b00a2 0xdf40628029004e 0x12e4fb800d0136 0x9c11d80550dc5)) (q (w 0x26c062802906fa 0x1a9a025c04b001a 0x884354805188fa 0xce423180a080ab) (w 0x26601483db0042 0x23f4050c6e90d0d 0x30c012867a8187 0x21f404c849509e6))) (q (q (w 0x2b44be892d03f6 0x112012c2bb004e 0x3e43948045823a 0xf41bd838705b6) (w 0x248c4b287f313ee 0x1fcc012800111d2 0x248c1bd838512ca 0x9c11d810106de)) (q (w 0xc014804b06fa 0x26c00680c1018a 0xf2c01e4025815a 0x7ec392409993ee) (w 0x3e42f3804512fa 0x17bc2fe80990576 0x9408085f50be2 0xc02587f30476)))) (q (q (q (w 0x340628029004e 0xb6c1be89651246 0x9604d837b070e 0x116013862901c9) (w 0x1a82025c8fd0d99 0x1aea04cc6ad11fa 0x1a8435986b500b2 0x12e23e804a80b3)) (q (w 0x12c3e380410731 0x12e08080ad0132 0x164025898b0731 0x8ec2288101015a) (w 0xa4013836f13ee 0xdec1c282d706fa 0x248c4b2804f008a 0x26c06280c1004a))) (q (q (w 0x145c237400d801a 0xf9c25d8040804b 0x8c170402787d2 0x12e0118568808b) (w 0x42027c02306e9 0x8c00340118046 0x16601183b8800f 0x1f7a04cc0230a99)) (q (w 0x8c4a6409b8046 0x31601189c08187 0x18da072c0231179 0x8c45640f98046) (w 0x42e01187948213 0x149a086c02313d1 0x8c06b41438046 0x52601181fe81af))))) (q (q (q (q (w 0xbf20b1c0230a29 0x8c1b141658046 0x6de011844a82e7 0x151a0e8c02307e1) (w 0x8c1d741ff8046 0x5ee011817a8407 0x217201dc0230075 0x8c3de420d8046)) (q (w 0x96e01183308483 0xd9a14ac02305b9 0x8c29b42b38046 0xb0e01185848577) (w 0x74a16bc02305fd 0x8c18941d38046 0x4d6011813485bb 0xa0a017c023005d))) (q (q (w 0x8c53042838046 0xb8601182f685bf 0x702019c0230065 0x8c33741c18046) (w 0xbde25c83d28047 0xa961528a851511 0x207c01e84810c41 0x506123814085fb)) (q (w 0xf4a11ec23d12a9 0x2e415e424787b6 0x2a2215ec4df0bd6 0x9d615084cf04ea) (w 0x93437981e10571 0x242c4d783d683c3 0x84417642a1888a 0xc4e1e8887485ff)))) (q (q (q (w 0xc6e16082bf0e41 0x60e16082bf0305 0x1a2c2f585010635 0x60e0c1869c857f) (w 0x26f2160c47514d1 0x29e160846f014e 0x7da0c1c1830d15 0x2784247431b841e)) (q (w 0x60e0c1868e864b 0x26e215fc2bf0cbd 0x11c0c1433191b2 0xafa0c1c2bd0c8e) (w 0x60e0c183f911d2 0x56215ec3db0ef5 0x56616984550466 0x1642157c0ed055d))) (q (q (w 0x5fc18d41eb83d6 0xb4e1328006857f 0x20c5778713121d 0x6740d1803d07ba) (w 0xb4c0038325091e 0xa341aa89f7068e 0x296426140838936 0x20c118835501de)) (q (w 0x3fc08182970532 0x19b2041c0470936 0x61c56b406b80d6 0x25a446881b681ff) (w 0x30a081c1b90fba 0xf7407b8321035e 0x5a408841a389ca 0xb4e1bb80448223))))))) (q (q (q (q (q (q (w 0xc6e29881cb0785 0x18cc35384e50079 0x27dc52f86a908fa 0x9943b74347890a) (w 0xf4453864a86c7 0x2dc132867912f2 0xd1e1b183470a46 0x289c32587c50f6d)) (q (w 0x18c41b182650b66 0xd9e1ee889886c7 0xd8e1fc800106c5 0xd8a1bac83907c1) (w 0x9ac1ba436386ce 0x22341a083f90d42 0xd1e1a386a906c6 0x19e42d981290bdd))) (q (q (w 0x17a21a3c34704d6 0x4ec2d7858f024e 0xd8e1fc89a0824f 0xd9e2f68a050b61) (w 0x1aea1bac26b06c5 0xde627c8191046a 0xdee4fb897114bd 0x25c406e890109d1)) (q (w 0xdf608080b714be 0x13ec52f84f91469 0xd1c1be89790f5a 0x40424389f706ea) (w 0x14c4277854b05ae 0xdf613583f91042 0x6440bc87b70cb5 0x2a242fa417989f2)))) (q (q (q (w 0x5e452f80dd0902 0x7cc12387ad043a 0x12641de84590702 0xb5c080837d0f56) (w 0xfe44108347090e 0x65c0d289f704d6 0x14c4277854b033a 0x139436740dd84ca)) (q (w 0x166452f86f308fa 0x5e605b87510daa 0x1bcc04684e50d65 0x17843268061011b) (w 0x1f1a030c179016e 0xa4426f8a570332 0x20c41d385af0b56 0x1664046419787a2))) (q (q (w 0x1840cb864d09be 0x19b2030c179016e 0x18435a86830fea 0x26c226406182f2) (w 0x14c42978061011b 0x18641684190972 0x1a7c41684190119 0x16644bc86f2811b)) (q (w 0x1d4404686d502f3 0x147c1bc8988811b 0x27dc0308751011a 0x9ac1fc80dd04ca) (w 0x1bca046c34706ea 0x11f423f85b90baa 0x16ac26f87c70b76 0xd042b34197900a))))) (q (q (q (q (w 0x27dc0308197089a 0x9ac1fc80dd04ca 0x65e1a3808d06ea 0x5cc4bc84f10f59) (w 0x1ad20b9c691089a 0x193426f817302f2 0x18404684f9032e 0x20b420c826513ee)) (q (w 0xdd413583f901ba 0xde42fe4061868e 0x31c1fd851d0a3e 0x2361fc86bb0d5e) (w 0x13840e883330fb9 0x166a063c29b06a6 0xf7405a40dd83b2 0x141c198417386aa))) (q (q (w 0x195400f830302f3 0x245a0cbc28d0d2e 0x82c35441a58172 0x91e353847d0222) (w 0x68c0d781cf0639 0xa5c14c81d08347 0x12720e7c5310a42 0x204c23a831d8416)) (q (w 0x27dc240847d007a 0x204c19382c08663 0x120423e8331007a 0x90c09289f70a62) (w 0xe5c130806103a2 0x58a121c3fb0a62 0x102c16083318666 0x5a40b785310cee)))) (q (q (q (w 0xb0419988f8868f 0x40a160c1af0a62 0x1bd42bd806301b6 0xdf64fb8ae286eb) (w 0x18ec1e480911195 0x4541ea83ff07aa 0x1f9401e806900ce 0xdf4031872d03f6)) (q (w 0x187436a8a9b03ae 0x27dc35485d90bee 0x19e4fb8562807b 0x2102034c3b50291) (w 0xcc044409193ee 0xce1ad817b0116 0x1a60e080690269 0xa3414885210cd9))) (q (q (w 0x2263418013000a 0x4d63418a450cd9 0x160a034c14500d1 0x264409a414593ee) (w 0xa6412d828a826b 0x140bc8507120e 0x3be11780ef0026 0x3e209ac1350da9)) (q (w 0x4a42dd81530026 0xfe434185f7026a 0x5262838374826b 0x17dc09a8a9f0229) (w 0x1f34341417b93ee 0x17dc05c813502f6 0x1aa44db86d482f7 0x4d609a85f70bb2)))))) (q (q (q (q (q (w 0xad20e0c3f90436 0x1ad42fb86830262 0x252117c9f70382 0xa2e4fb81310e7a) (w 0x1a0c36a80891535 0xaa43414089845e 0x70435a85f70caa 0x27dc08a40898112)) (q (w 0x8be4fb82b8822b 0x45a08cc9f70231 0x27dc08d411793ee 0x94e4fb82528237) (w 0x952154c9f70569 0x27dc41a425593ee 0xae64fb87c6856b 0xb321bac9f70a69))) (q (q (w 0x60c2a442cd8306 0xdf64fb845c8307 0x14a21c0c9f71171 0x27dc42f438593ee) (w 0x8d64fb8234870f 0x6c21ccc9f70a1d 0x27dc2a241b193ee 0xebe4fb8402873b)) (q (w 0x153a1dac9f709f9 0x27dc21b43b793ee 0x2564fb80948773 0xe0a1dec9f714ad) (w 0x27dc2bc438393ee 0xf264fb884a8787 0x166210ac9f70429 0x27dc18043cb93ee)))) (q (q (q (w 0xb664fb82d88603 0x78218fc9f7063d 0x27dc07f41e193ee 0xde64fb837881ff) (w 0x372046c9f70119 0x20c29c40dd93ee 0xb60c7802c8107 0xf20c7c0db0229)) (q (w 0x1a0a01ec5f7153e 0x1d42b843d5928a 0x40e283810287c3 0xe5205ac3550169) (w 0x141c1e1439589a2 0x31e29880c68787 0xb621f4c4d11591 0x140c01343eb89a2))) (q (q (w 0xf601e8682804f 0x22ac4f180910da5 0x5e42b88299037a 0xf4181819701de) (w 0x7c341824d0d2e 0x24625e86e2807b 0x3be43e81e70789 0x2b220bcc14f1591)) (q (w 0xacc09941978a26 0x4ce08e80e7078a 0x106a0dec56b063d 0x6ec31f80750f26) (w 0x98c0d9862483cf 0x2ac2e0808304be 0x1b6a159c6890252 0xf7436784810732))))) (q (q (q (q (w 0xc0e3398047091e 0x36c3f580630705 0xa1438b8325051a 0xd5418187ad0372) (w 0x1a22142c6730462 0x1892181c28d0552 0xa141308265096e 0x17f2142c30304e6)) (q (w 0x1aba142c2850566 0xfbc35742b38992 0x1a7c171839f05ae 0x1134263862485af) (w 0xba402282d7114a 0x15ba16bc4bf0d3e 0x26f422b833904c2 0xb5c219843905ce))) (q (q (w 0x1e0c42684bf108a 0xeea16bc4290daa 0x2b22173c18700e6 0x7ec11743038e26) (w 0x97411381b6864b 0x89e4b389df028e 0xeea0bcc56b02f1 0x26440a3406f80de)) (q (w 0x861fc821b0042 0x6140108707044d 0x8419281f6828f 0x140018017030a) (w 0x143918126800b 0x51c05e802907f2 0x12a456440058042 0x1ad407c85ba8043)))) (q (q (q (w 0x1f340a981310252 0xa634185f70d2e 0x195405ec3490af5 0xf3c253886c81f3) (w 0xb3420f815501d6 0x154c2aa855b0306 0x23c1bf80a50aa2 0x32c06482f10032)) (q (w 0xf9c129823f0256 0xeac05787e70352 0x10541ab83dc8033 0x29624087ac811f) (w 0x2be2fe81310d11 0x21f2064c9bd0391 0x22a065c3fb00e6 0xfec43e803106ba))) (q (q (w 0x32c107811d0a86 0x32e0dc818c8063 0x63421d81f10279 0xb140af852f0a62) (w 0x2e42f6412b82b6 0x87c26c817704aa 0xb1421d414782b6 0x4ac0ad815f028e)) (q (w 0x51e12686090c0a 0x47420483cd0125 0xdcc2f680d310ea 0x714309874709ae) (w 0x18343d681bf038e 0x57c0a386491016 0x24e304815b058a 0x4ac4058505037d)))))))) (q (q (q (q (q (q (q (w 0xb1c162815f0126 0xf0434b409382b6 0x51e0d980928257 0x24c28380f304b5) (w 0x56c0af82c50876 0xf043484155828e 0x97c1b385a710a6 0x23ac1ec869b0e8e)) (q (w 0x55414b82870e8a 0x10ec0c080c502ea 0xb140af81470a0e 0x9cc0ad82d1058e) (w 0x57c06540c58126 0x314049815b058a 0x1eb42408300818b 0x32e062856509aa))) (q (q (w 0x169c30982350abd 0x12cc09e40818102 0x24741c88605034e 0x32c0af82c707b6) (w 0x56c3d680c50aca 0xfe40408614828f 0xe4430284dd028e 0x120406583db123a)) (q (w 0x56c163815f0f5a 0x127a040c0c50aca 0x14c40d5817500c2 0x32c2ed86088197) (w 0xeb41b0824509b6 0x1594164815f0a62 0x32e040815b018a 0x182430984db0991)))) (q (q (q (w 0x32c1b280c50aca 0x14bc2bf80168197 0x18241ed855f0c26 0x205430a80810372) (w 0xb1c06280cb13d6 0xe2200bc15b058a 0xeb41b0849f00c2 0x6bc00b8063067e)) (q (w 0xb14164815f07b6 0x5e0ad8081058e 0x185428f87410c25 0x1d1c0dc8609102a) (w 0x31416382c513d6 0x5c040815b0abe 0x15940de80168103 0x49200bc081018a))) (q (q (w 0x72c144408189aa 0x178a062c5310386 0x1eb2065c26104ca 0x3b432e41478f22) (w 0x82443e41558cf2 0x5f42ae800682b7 0x39c43e8139036a 0x2b22003c001023a)) (q (w 0x1364180415f84fe 0x5de1e587ac82eb 0xf92010c4d90041 0x2b220bec7ad00e6) (w 0x67401d418189d2 0x1d5a0c1c1f703f2 0x2bc35d4185942a 0x5ee0bd8570815f))))) (q (q (q (q (w 0x157c00a812d0c19 0x6d623e8ac8831b 0x1cc3d641bd8d6a 0x70e17d8686837f) (w 0x2b220e2c2110f59 0x11fc0be41c78916 0xd2c2c085b3076a 0x105c2da41f18b6a)) (q (w 0x89e30785b48413 0x135c11382b90b69 0xdc48a423f8b66 0x35c3f184aa806f) (w 0x168c130826513ca 0x21d441880370c76 0xf442d88397010e 0x16cc1b982270b6a))) (q (q (w 0x1f2c13642458b4a 0xe5c1cf8531105a 0x253c24e8a6c84ab 0x27941a081f1018a) (w 0x36c12a88d50412 0x3842d182211062 0x89c2da83d1022a 0x16942d982450dba)) (q (w 0x187c14688b683e3 0x8260b48397020a 0x2a0c3d6882302a1 0x824536847b08fe) (w 0xe3c16d84b90b5e 0x95446a83df071a 0x45406d80e10b46 0x1b7411088310322)))) (q (q (q (w 0x16942d9822707a2 0x5a411f82450b6a 0x492070c0e903e2 0x16cc2d28095007e) (w 0x1eb20a8c2270b6a 0x29b40c8c47f0346 0x90c2d781d1053e 0x16cc1e8853104c2)) (q (w 0x38403082270b6a 0x68e0a88525072e 0x16ac0f8c9010b49 0x90a0d1c5b30346) (w 0x452104c0b507ba 0x9b411fc53115aa 0x54429282090dba 0x16d40d188310b4a))) (q (q (w 0xe5c03085b3044e 0xe9c070c0e901c2 0x199430886a082a3 0x54407081a38be2) (w 0x9cc01f86a08413 0x4940a882090d76 0x89e0a886a10d76 0x89a0c7c18f0955)) (q (w 0x9841cb42279342 0x2c44d082208487 0x38435082458be2 0xdc0c7425582a2) (w 0x90c04389a113f2 0x2c4348839704ca 0x95433280e10be2 0x2c411f403782a2)))))) (q (q (q (q (q (w 0x199407085f1031f 0x27fa121c15104aa 0x14c40d9853d051a 0x5243d6425b8be2) (w 0x1eb212ec6b508fe 0x195c19688a90fba 0xe5c12e8105089a 0x193407085f10162)) (q (w 0x199401b825b13f2 0x90c0a8822704aa 0xde4d081510cf6 0xad2082c9a10411) (w 0x9b429c820981b6 0x5442f881050366 0x14c412181d101c2 0x268401b839700c2))) (q (q (w 0x3862818300806f 0xda082c3cd03d1 0x29142f4403787f2 0x7a62f385fd02a3) (w 0xbaa113c5031591 0x5842f44243806e 0x95601b891682c3 0x1aba12dc98f0bf9)) (q (w 0x95612182551186 0x95405887d109cd 0x90e12180370a06 0x1a842f883731575) (w 0x90e01b85030486 0x28212ac1550569 0x11c56480b109a2 0x1a8c01f828484bb)))) (q (q (q (w 0xecc12e8ac904e6 0x28212ec243008e 0xc8a050c5fb0162 0xa34288800d0972) (w 0x148436d8a7306be 0x28405a801f14b2 0x17ec05883870bba 0x28628f86ad0d36)) (q (w 0x19ca12ac2550bd1 0x21842fe428590a6 0xa161428221050f 0xa1405882871401) (w 0x90c12e80a104aa 0xa1e52286ae850b 0x95414282898cc6 0x12e41b7832284ab))) (q (q (w 0x170a142c3f70962 0xe04320828d0a42 0x2d416582850bfa 0x6e404142b9803e) (w 0xae428580cf0f5a 0x90c12e80a104aa 0x14241ca4083806e 0x2862688ac90702)) (q (w 0x68a12ac2850be1 0x1ae412182550106 0x17ea041c9a10106 0xe120d1c6ad046a) (w 0x24042fd423587ba 0x2cc15785fa84ab 0x20c35686590ce2 0x3ee07d801884bb))))) (q (q (q (q (w 0x181c333839b0bce 0x8842fe42858c86 0xa2438c82850bc2 0x20c01b825d0dba) (w 0x192c13a866284bb 0x19c411085fa84eb 0x88457642af8d5a 0xabc5688679050a)) (q (w 0x20c38c80370dba 0x2341f4425d84ba 0x20c38c81a30142 0x94c0ef87ac811b) (w 0x1a6c32c822f076e 0x192c429865a8143 0x1af430c80188347 0x1eb417e8481070e))) (q (q (w 0x186c17182350786 0xdbc17b401984e6 0x2a2410e81570352 0x2840d180190bde) (w 0x1c6412185310dba 0x66046808304ba 0x23da046c5e10db5 0x17a2050c083006e)) (q (w 0x182c33e80cf01f6 0xdc04680a104e6 0x97404187190486 0x6600c86790032) (w 0x2cc3508a330cc9 0x2334152408d8c9a 0x1934046867b0be2 0x20c29880190d72)))) (q (q (q (w 0x20e14c81428033 0x661fc89a10031 0x2362d980370945 0x16bc2da834d0032) (w 0x98400cc3f90032 0x1140ac823a8143 0xb1c184830b065e 0x14c41ee8505061a)) (q (w 0x17c00c80b3810e 0x99429880a103a2 0x12aa067c019028a 0x14c405081d10412) (w 0x33c118801904ca 0x25401f40cf828a 0x137c325864d0ea2 0x85c01fc0cf07f2))) (q (q (w 0xfc0c7807a812b 0x3ee01f8ac8819f 0x174454482990f91 0x1a8432586af0c82) (w 0x3ec1bc81b30cf2 0x74401f803700f6 0x18404a80cf0a62 0xfe1fc8019028a)) (q (w 0x90400880bf08f1 0x33e1f68662812b 0x6404382610129 0x60a04ac01904ca) (w 0x193c0b78187134e 0x18cc417859281f7 0x3ec3d688a9122e 0x2c400c80370c9e))))))) (q (q (q (q (q (q (w 0x1a9c4c1825682b3 0x68e0678664831f 0x245c353818f0149 0xdc29881590836) (w 0xfe404a80b1007e 0x98405981d0812b 0x29600c80610a62 0x1ad2059c2c112e1)) (q (w 0x56635982c108fa 0x184435382c104ad 0x14c413081d10166 0x2ce052801900c2) (w 0x1a9c335828b0315 0x1eb428584810d66 0xfe429280a50166 0x199204ac03f012a))) (q (q (w 0x9d405882211266 0xdc04a80b102c2 0x644336409587f2 0x4405f8108814b) (w 0x6404380a104ca 0x14c418880be8167 0xc9c5358aaa817f 0x1eb423f803d097e)) (q (w 0x2cc05f80b101f6 0xf600c80870a62 0x1eb424086270d65 0x14c41fa818e817f) (w 0x11a437140fb8836 0xf420d80b301f6 0xfe404a803f006e 0x2ce16a8094807b)))) (q (q (q (w 0x25401e8a03047d 0x42629581d281f7 0x1fb20b0c9bd0225 0x4240b08a5b066a) (w 0x6407d81098372 0xfd42c940fb812a 0x14fc0fd82011416 0x1104553847103d6)) (q (w 0x1eb401e8019006e 0xfd4319416182d6 0xfc3d6816102d7 0xfb41584161806e) (w 0x5840e981dd08ee 0xdc07d87ad02d6 0xf4501803f0032 0xccc3ee81b681f7))) (q (q (w 0x254059816186a6 0x3ec05f80fb0836 0xf4501803f006e 0x5bc0b4826c8167) (w 0xf61fc803d0166 0x6401b8a910969 0x1ebc42340b39406 0x5cc059826c817f)) (q (w 0x18404a803f0a4a 0x562059c019007a 0x7440e78347017e 0x2d413080870596) (w 0x6403080370a62 0x31446685ce817f 0x7440d58a990416 0xfc29880bf05aa))))) (q (q (q (q (w 0x6401e8061012a 0x78408c40bf8166 0x120405880a10ca6 0x30401640a18f5a) (w 0xc3c01c8333065e 0x3342528981096e 0x74423a831b0366 0x2c41c385d70142)) (q (w 0x1a5435986810d4e 0x2fc3d686e30902 0x25401f85310166 0xfe400c803d00c2) (w 0x17c4576846c8033 0xb601b85ef07f2 0xb201bc5e10bf9 0x82c08840198032))) (q (q (w 0x661b18018805b 0x16d201cc6dd07d9 0x640748019011a 0xf6133801987f2) (w 0xf64452824902c5 0x7dc12f803a807f 0x640c387930fae 0x98c28c408d80e6)) (q (w 0xccc05340958032 0xb0404a81b90e0e 0x24641d740958a62 0x29e292851f0143) (w 0x6e407f891509c5 0x25403580a70cea 0x193c29881e704be 0x6400081870f36)))) (q (q (q (w 0x190c05c83ec80d7 0x18d204ac6631232 0x1341d280a78292 0x6400080950372) (w 0x68a026c14500d6 0x1ae48c86430172 0x97c13183310191 0x1e6c00c85310582)) (q (w 0x26145344095830e 0x3640c189bd0666 0x64298825f04c6 0x226c4df40b3830e) (w 0x404a80b2817f 0x24042cf40958032 0xa1c33c40b38eaa 0xa82060c0b9122e))) (q (q (w 0x30431a40cd841e 0x13602680950166 0x52433280b3122d 0x2e435080190002) (w 0x13602680950c9a 0xfc011832d1089 0x26c18a4023819a 0xf6401183b100b2)) (q (w 0x9a400c40238032 0x105421688c6807f 0x7e41998a6a812b 0x2ce0d7853103e6) (w 0x25406cc9d90641 0xfc28c81af0166 0x14c4331864306e6 0x641cf826b0046)))))) (q (q (q (q (q (w 0x3a619987ea812b 0x14f408480fb8f62 0x14c404a81b905aa 0x198c0d28642812b) (w 0xf428f8095014e 0x14f407482e4812b 0x19940a4864c814f 0x514026803d012a)) (q (w 0xef204ac0190002 0x3fe14880e98332 0x196a084c65b07a2 0xf432583730626) (w 0x2404326414991ea 0x2540a486a102b3 0x17f2026c04d007a 0x17a42fd83a50e3a))) (q (q (w 0x13404ac5ef0be2 0xb5405389468293 0x764386853104d6 0x400c85e704ce) (w 0x3fc2fe40a78032 0x5142f8851f15da 0x401185f70bd2 0x1340a480a70032)) (q (w 0x1cc1f18102809b 0x39c00c80010312 0x11ba053c04d10fa 0x12bc18284150446) (w 0xdcc076821f1332 0x294c04689c900ba 0x640008531014e 0x21f40a285250a3e)))) (q (q (q (w 0x107444840a7809a 0xd74314824b10b6 0x6400080730422 0x1054127819a81cf) (w 0x17410f80e706ae 0x504529843f011a 0x6400080730bd2 0x13405385ef10fa)) (q (w 0xf41ab805c811b 0x9a40db405d8032 0x23402e841509d6 0x21f403985ef07ca) (w 0x29c2f4814114a6 0x13602680190002 0x6412f82630185 0x236135863880bb))) (q (q (w 0x59447740a78032 0x24ca061c01904d6 0x40e33180ff9232 0x97c02e819d1345) (w 0x97c31241418032 0x67402e41458032 0x216400c4145828a 0x1d6c13381408293)) (q (w 0x27e20a0c1490032 0x50412f805d033a 0x13420d8983028a 0x17629880190002) (w 0x952035c06b0bcd 0x21b20a0c755074a 0x15ac07680c10c5e 0xde1b98141006e))))) (q (q (q (q (w 0x17bc2cf80c10c95 0xde02e806b006e 0xdcc18980ed14ed 0x50613489468183) (w 0x106c4c1826b0182 0x640008531009a 0xb1c00b846e828b 0x9a42f140178026)) (q (w 0x29c13581450293 0x13420d8983006e 0x17429880190002 0xdc43d85f0806f) (w 0x25840b0403780ba 0x44c180370372 0x13420d85310032 0x1761318018806f))) (q (q (w 0x29e29881af01b1 0x1740e48333036d 0x366298801904be 0x1b340a2c47d0991) (w 0x17da0b0c3a51316 0x19a0b2c5e9075e 0x124c05c865508fa 0x53c0b08165122e)) (q (w 0x167c1d786a880cf 0x53c03580670cf2 0xdc05380d90ad6 0x64000804d0836) (w 0x15ac0a7837a80cf 0x29c06c80c080d7 0x4026841b006e 0x20b40a040c18032)))) (q (q (q (w 0x179410f84ad0972 0x3642b5814f0182 0x106c01b80a706e6 0x30600c8001009a) (w 0x5062fa81b50bed 0x3041cf8471034a 0x3642b5814f00d6 0x13420d8037014e)) (q (w 0x19e03380190002 0x30635381b50d51 0xdc2b5814f00ce 0x51435a4067809a) (w 0x19c35086b30cca 0x44c0268037029e 0x106c00c8001006e 0x82c3014037809a))) (q (q (w 0x7bc1f280d880cf 0x106c00c800110fa 0x5e206cc037009a 0x30c0734113809a) (w 0x403983e50422 0x11f41ea80c38032 0x1340898121141a 0x1ad2090c0d9006e)) (q (w 0x21f4089847d0186 0xdc06c81210d66 0x171c2e44037809a 0x13614882930f82) (w 0xda061c25f0031 0x11f4329403787f2 0xcb429d40d98caa 0x742089c4bf0882))))))))) (q (q (q (q (q (q (q (q (w 0xdc298805d0582 0x51601689708243 0xdc29880b303a1 0x6400081870186) (w 0xe62059c01904c6 0x586335867112e2 0x5960598713042d 0x6bc19283c703e9)) (q (w 0x1420b5c0190002 0x7440b5834901da 0x584298816500ba 0x6400080c30242) (w 0x14601b80470166 0x1a04343840b0731 0x4061812100a2 0x99c05980470032))) (q (q (w 0xb4c0b340518032 0x18fc24188630ffa 0xdc29883dd05c2 0x2ce066851880bb) (w 0x1d52066c0ff0cc9 0x178453b40ff8dce 0x5642a080ed01fe 0xafc19a878681ff)) (q (w 0xf5c0d088ae8243 0xf7405381d102fe 0x332053c0370a62 0x19e2066c05101fe) (w 0x33606680ff8512 0x2ce01f81130165 0x2b2207bc03701ed 0x2cc07b81d1014a)))) (q (q (q (w 0x2dc00c80010a62 0x29626f803700c2 0x514059c1250ce5 0x184298803f03a2) (w 0x190c26f8663006e 0x640008643014a 0x8c01f80a6814b 0x29e06680190002)) (q (w 0xb600c802d0001 0x7ec48085bd0c89 0x91c03d40f78222 0x40401f81d101ee) (w 0x33403080a5014e 0x64000853100a2 0xf940e84051806e 0x14c43eb80c3014b))) (q (q (w 0x21f40f780370002 0xddc50e40a78032 0x267c31f80930b2e 0xf74170886307fa) (w 0x5bc00080370a62 0x402e80190152 0x17e401b80ab023a 0x176028801910fa)) (q (w 0xa0c0fb817f04dd 0x21f40f7800100ba 0x17602880a70032 0x4c4049c40b1591) (w 0x10fc26881bd09a2 0x61402e80e70c46 0x29202ec05110fa 0x7bc02e8061007e))))) (q (q (q (q (w 0x4298805110fa 0x254028c0370032 0x21f4073818080bb 0x9fc01b875f00ba) (w 0x1d3c381405d80a2 0x401184e9007a 0x179c2f885e90032 0xdc02e805104fe)) (q (w 0xf40168180812b 0x2543b3803f128e 0x174030805104fe 0x1d41c8402d806e) (w 0x11240c183170176 0x30c05a8231003e 0xdc00c8531030e 0xe940f285fa803f))) (q (q (w 0x7c568859f0eaa 0xb401b87af0156 0xa6a01ec0190002 0xfe01b802d07ba) (w 0x8f409c88cd0c09 0x82c56c814313ce 0x35c0e881ab0532 0x7c2988121007e)) (q (w 0x64000802d006e 0x401b85d5007a 0x175201ec02d0032 0xb400c80010046) (w 0x1fa011c037007a 0x27c00680f30216 0x8ac177871707a6 0xdc00c853102de)))) (q (q (q (w 0x14c407d849a801b 0x3ca01ec1ab006e 0x2a6406281cb13ce 0x7440d5803d00fe) (w 0x14600680370a62 0x6e43ee829d0139 0x1440b4800d0a62 0x3601680190002)) (q (w 0xa5c56f40518046 0x17601b85310456 0x26240eb839d0791 0x35c00381011592) (w 0x2a6403389e703f6 0x7440d58299007a 0x4011805100ba 0xdc298802d0032))) (q (q (w 0x13a42bd85ce80c3 0x50c06d806700c2 0xa6406b89e7000e 0x17429881d1007a) (w 0x4011803700a2 0x43a003c02d0032 0xb2c3ee807714b2 0x186437807f018e)) (q (w 0xb40118051000e 0x1e00c8001006e 0xdc298808303a1 0x174c09987ce8047) (w 0x19342f886a10d22 0x64000802d003e 0x6ac56c401f800e 0xfc01189f903c6)))))) (q (q (q (q (q (w 0x1c01680190002 0x4842ea401f803e 0xb400c8001003e 0x36006801f806e) (w 0x2a64326815b0af5 0x27e406d81ab007a 0xb402e85f10046 0x3403080190002)) (q (w 0x640008037003e 0x237a000c007005a 0x7d43d64007907e 0x61fc8000801b) (w 0x660c3827b0305 0x19c200fc0010435 0xb3c36d402386fa 0x16ca016c6870cb2))) (q (q (w 0x1a3406a81290406 0xb201bc0010cf2 0x10c154402d81da 0x16bc10185cc807b) (w 0xdc4e4403f8526 0x140c26480b2806f 0x1761d2850c80a3 0x1564030c001132d)) (q (w 0x69432682ab00c6 0x19e1b980ed00ba 0x1fe33289190bc1 0x1a42d68a0113ad) (w 0xdcc31d85cb00fe 0x19cc00086710cc2 0x34c53387ac8107 0x27634386db012b)))) (q (q (q (w 0x1961ae8065022d 0x2b403080190f5a 0xaac3ad891700c6 0x661b980ed074a) (w 0x1704101804304e1 0x149404a86bb0d3e 0xfc344409f8002 0x6404f86770cf6)) (q (w 0x4076856b056a 0x1442928083013a 0x19c0268a768033 0xb401fc54101da) (w 0x662b580190106 0x419b835d1295 0x94428280c8809b 0xf6c1ee800b0616))) (q (q (w 0xba4221844e80a3 0x132c1198455008a 0x3f4241849f00a2 0x1461ee83db10e2) (w 0x142033c0b10b5d 0xaf403f40838032 0x29da00cc0190ce6 0x20c2a080ed148a)) (q (w 0x12ec20840198032 0xa442088a0680ff 0x6407f40838976 0x294c10185ac8033) (w 0x10f4013409f8002 0x4423a82131426 0x28dc401808504be 0x10fc4d0826306ba))))) (q (q (q (q (w 0x1fc3f840278002 0x70c2e083bf0522 0x4a404f80270406 0x3bc1ae8337023a) (w 0x42b580190056 0x1fe3c2867a804f 0x1fc20783cd1161 0x15ac01381550d12)) (q (w 0x3bc1ae8037023a 0x9e02880010032 0x294c21f863d015d 0x103c08285ac80a3) (w 0x474094805105ba 0x3bc1ae8337006e 0x400c802700fa 0xcec031811a80a3))) (q (q (w 0x1440aa8999060a 0x3bc1ae80370ad6 0x64013807d0172 0x199200cc01f0002) (w 0x133433680278142 0x118c3c940518ce2 0x1fe11680bf00e6 0x1634050c207045d)) (q (w 0x8c23f87ad00fe 0x64331866d00a2 0x25436a40238ad6 0x81c16c859480a3) (w 0x118429940a5845e 0x2fc05280730f26 0x144180847f0f5a 0x8c2b58019013a)))) (q (q (q (w 0xb6204ec0010a06 0x1ab435086a90ad6 0x27600c8503013a 0x1682028c7b900a1) (w 0x11fc3d6807f0142 0x8c028809501c2 0x14600c809d0a06 0x1fc2c989290d5d)) (q (w 0x1aa4564847f0f5a 0x8c04e850300a2 0x3e2011c56b0032 0x9a028c0230032) (w 0x8c28d8051005a 0xebc326409d8ad6 0x3b404e805d034a 0x146c2b58051004e))) (q (q (w 0xfac35040278046 0x6401386ad0d52 0xb433840278ad6 0xb8c1b986f0805b) (w 0x16341ad8073067a 0x190c06887ad0142 0x9c028802d0a36 0x1722016c0010046)) (q (w 0x41c2c58207091a 0x18202ec0ed0af6 0x11fc3d6807306e6 0x3b402e835b1592) (w 0x146c2b58051005a 0x233a013c0270046 0x9c331864b06e2 0x97c0c140238046))))))) (q (q (q (q (q (q (w 0x11fc3d6818700e6 0x1ad443e89a1044e 0x23d403e40278262 0x15ac00c8a53004e) (w 0x1b42b840278046 0x7042dd80330a5a 0xb608e869702a6 0x1fc3cd8069024d)) (q (w 0x38423f87ad030e 0x4a400c802b005a 0xae0008023004e 0xcc017806d02f5) (w 0x1a5c0a987cd0b76 0x1cc0bb402d823a 0x19842c685ad0066 0x144467807c80a3))) (q (q (w 0x1f405c802d00e2 0x4742b580190056 0x140c0948123025a 0x2b22011c0270046) (w 0x19e42b58541035a 0x6b456540278cba 0x64341856b012e 0x1a22015c023085e)) (q (w 0x9c015807d0c7a 0x1974343842f0d06 0x7c00c80230cf2 0x8e03b83e08033) (w 0x1eb2013c0010a65 0xf2c336402b817e 0x1a417a8126805b 0x65a028c001023a)))) (q (q (q (w 0x144c1bd405d8032 0x1c62b5805c80db 0x1f4a04ec0010409 0x18c14888df03f6) (w 0x12a435680ed0556 0x12043d686710db6 0x21e2050c0190d9a 0x2a41e6834f051a)) (q (w 0x1842e085df0856 0xad438a81b710da 0xc640fd820f06e6 0x28f403b804100de) (w 0x28c0ca80030e4e 0x43a586af0952 0x1b3c24087ad007e 0x28425480190d5e))) (q (q (w 0x2844c7810300e2 0x1aea001c10300e2 0xe0018665148a 0x1b5201fc4a900d9) (w 0x12a428986cf036a 0x144c4da8ac88083 0x144c50f80c080c3 0xfc020801900c2)) (q (w 0xfe00184a90032 0x1ad435d847d06e9 0xc01f86b90d66 0xe25480190a26) (w 0x42eb82030b71 0x1a7c1018214807f 0x106001803d0002 0x17201fc695007d))))) (q (q (q (q (w 0x15ac00c80410ec6 0x1763388a450083 0x8bc0fd861714c9 0xc00c85130976) (w 0x20a001c04100ba 0xf04101405d89ee 0xee436940618002 0x1be27b85130d9a)) (q (w 0x1bc4c784f700d9 0xe00c80410006 0xc00c8345032d 0x1b600186888083) (w 0x1a1c036875b0cf1 0xc144cc406d8006 0xd1408b80630752 0x102c036867b02aa))) (q (q (w 0x400180410032 0xe00f80030cf2 0x67a020ca3d0f59 0x272036c5250902) (w 0x1cc0458acd0472 0x25cc3d6821106ba 0x21f4038806f8902 0x47400c86231342)) (q (w 0xc0a03bc0030262 0x3b404f40838032 0x11f41a4812b006e 0xc00c84070dee) (w 0xcc36f86c8806f 0x1a5401f85d70432 0x48c096811d055a 0xd6c17f40338252)))) (q (q (q (w 0x4ac08e81270b76 0xb74077403f8002 0xbc2b8409d8002 0x24409a8153005f) (w 0x4ac3d6803f013a 0x1c4019847d0902 0x4a408e801900ee 0x20a038c0010006)) (q (w 0x21f40378003030a 0x47400c86231342 0xba037c0030262 0x18404881530112) (w 0x120401b87ad007e 0x2dc041803308fa 0x6403880ab00de 0x40018129023a))) (q (q (w 0x6438981c6805f 0x7433d4033805e 0x8441dd82ed0116 0x3bc1ae87ad00e6) (w 0x1a04019840b0902 0x47401786770d0e 0xe00080190006 0x76134826b03a5)) (q (w 0xbe33184010ce5 0xce1f287d7036d 0x9f201bc4df00f5 0xfe000835d00e6) (w 0x5e004800f002d 0x220a030c36d0b81 0x4385406f8002 0x1ce00083f280e3)))))) (q (q (q (q (q (w 0x246a03bc00110ad 0x437540838002 0x22e00080988113 0xbca048c00111d1) (w 0x41df40998002 0x27e00081ec813b 0x80a050c0010145 0x410640a38002)) (q (w 0x29e000813c814b 0xaea054c001066d 0x417640ab8002 0x2be00082de815b) (w 0x7f2058c0011295 0x403440b38002 0x6000802880d3 0xa623e84df02bd))) (q (q (w 0x2d61ac80ab015d 0x1eb205dc1bb0f59 0x7cc3d640bf835e 0x3160fb87ac8187) (w 0x1eb2063c1870f59 0x1e943d6407580ea 0x22604487ac8193 0x1eb2066c22d0f59)) (q (w 0x13943d640d18f26 0x35e1c987ac81ab 0x1eb204fc09f0f59 0x13ac3d640db92b2) (w 0x39e1b487ac81c3 0x1eb2076c1630f59 0x6dc3d640ef8f66 0x3de56687ac81e7)))) (q (q (q (w 0x1eb207cc63f0f59 0xeec3d640498092 0x15e0ec805681f7 0x1eb2058c1d90161) (w 0x2cc3d640fd90c6 0x3fe09987ac8167 0x1eb2081c2e70f59 0xc743d641058306)) (q (w 0x42e0ad87ac820f 0x1eb2002c0050f59 0x76402640318062 0x14e0ec8052809b) (w 0x1eb201fc03f0f59 0xcc3d640238046 0x1fe03f87ac8067 0x131200bc2cb002d))) (q (q (w 0x17ba080c65b0202 0x43e2fe8291044a 0x71407d80f70325 0x2b242408031037e) (w 0x54408e887d06ba 0x17ec2f883810b4a 0x17f4148827f0bea 0xc2fb85e90bce)) (q (w 0x137c12685f50052 0x1c7c36740298006 0x137c38f866a8063 0x3ee00181e881ef) (w 0x4ea088c1b10be9 0x3fc1c580a3038a 0x17a42f681110bee 0xa407d827f023a))))) (q (q (q (q (w 0x9fc38f40298006 0xc26f85f50052 0xa400185fa8053 0x17d423e85f68053) (w 0x188c0da80008223 0x2dc1dc86728227 0x45e33684df0cd6 0x137c06083d101d1)) (q (w 0x2f42c3840b0522 0x2dc01b89730222 0x29742fe40bd822e 0xed44e440c18bee) (w 0x2dc26f811281d3 0x2e402a40bd817a 0x2dc26f8ac90222 0x3940284055822e))) (q (q (w 0x3fa072c11d00a3 0x2f40ba878d00a2 0x37402a811d0052 0x1aa2028c0b709be) (w 0x7a02aca5d01a6 0x27c24e405180a2 0x27e239834f0612 0x105c1a0858900e1)) (q (w 0x68c1e8839f0dc2 0x19cc2f380b90cc6 0x1c601480510cca 0x2f62fe874b0af5) (w 0x3760d389bb01dd 0xe61cf80590071 0x9401c80dd1291 0x17bc1b98277034e)))) (q (q (q (w 0x23d42f685f115da 0x27c05e82290522 0x14420d80b7049a 0x96038821f0052) (w 0x9424082370d01 0x7c01b84df00e2 0x21f40e2803e804b 0x188c24080e8806f)) (q (w 0x941268051006e 0xf432e4025803e 0x1b8404580430c02 0x27c057811d0096) (w 0x14401283590782 0x1a0201bc01f0052 0x2b2401cc48100da 0x2dc26f80f70062))) (q (q (w 0x47405a4031806e 0x9401880378782 0x17ea012c02900a2 0x642f485e7021e) (w 0x39c04e4029804a 0xc608e813b06d6 0x155a01ec3cd00e5 0x6601280290032)) (q (w 0x9432e808f0cf1 0x198c1e887708053 0xfe05b86650ce6 0x8a452283510d5d) (w 0x10e20a821f09b2 0x3ac2b08343082d 0x16b2028c0b9022a 0x198c1b98157011a)))))))) (q (q (q (q (q (q (w 0x11aa02cc0190cca 0xc2c05980490862 0x16ca024c0bb01ae 0x2bb441d406d8292) (w 0x26c403683731202 0x42038c019017a 0x1c404289a104d2 0xc1422f80e101fa)) (q (w 0x11ec01380490032 0x1b2024c059004a 0x18435d406d9362 0x9a44d881f080c3) (w 0x384235810d00da 0x6405b847b0086 0x10e012804900b2 0x6fc135826901e5))) (q (q (w 0x64021887d1342 0x12619486648087 0xa1a036c0f50be1 0x1b411480719202) (w 0x21f402180890092 0x82021c0430112 0x17da024c66d08fe 0x1a0c36a86a901a6)) (q (w 0x1364024802108fe 0x101423f80348043 0x10c010c021016e 0x10e1e8829e806b) (w 0x291433d872f0cf1 0x93402c801d00c2 0x1260128019006a 0xd4024801d1341)))) (q (q (q (w 0x197200ec019004a 0xe8402840358452 0x179c236803f0746 0x1994339866307a2) (w 0x3d201fc6670cda 0xd400e807102fa 0x1c42f84049807e 0x8401f80350092)) (q (w 0xd040178664806b 0x9400c8035097e 0x23c357402f803a 0x7ec017802911be) (w 0xd423a8aab0bfe 0x740128019049a 0x42c0df800c8053 0xa400e80bf10fa))) (q (q (w 0x4bc1838136801b 0x26c1ae81cd0586 0x12fc555896b05f2 0x93400680530042) (w 0x47400e80250032 0x81c29f400d8052 0x294034858d0b5a 0x198400d80b90e12)) (q (w 0x9400c800d0cba 0x174200dc66d0bce 0x37c34685b300d2 0x1a413c401d9202) (w 0x742f785ed0b4a 0x87c00680bd1362 0xa8c336401b8036 0x19dc07280f0803b))))) (q (q (q (q (w 0xa607280fe8043 0x4c16380cd0319 0x260148009001e 0x6c000817508fe) (w 0xa52000c019001a 0x64012800107b2 0xddc2ba4001801a 0x7fc0648044801b)) (q (w 0x3f407c8931001a 0xf7418683db01aa 0x1541e586d4801f 0x6000801e8027) (w 0x2c00680570089 0xc3e8400b87b6 0x1e00385fc801b 0x661b581c50159))) (q (q (w 0x6e01880a30789 0x962fe80430bdd 0x17c4153873b05b1 0xc2fb85fb0bd2) (w 0xaac15b4029803e 0x1d8a017c063037e 0x1ec4b8840b148a 0x21ac00a403180be)) (q (w 0x8c30987470c2a 0x75200ac075037e 0x1954326864b0212 0x2dc00086450c86) (w 0x314130803a8047 0xd6063826501a2 0xee2f38a010df5 0x4405f83250185)))) (q (q (q (w 0x98404b80c7002a 0x8c1328087006a 0x3a008c0290062 0xa401880010c92) (w 0x1e6c00740158022 0x440188015018e 0x97c019400f8052 0x4643e89a1037e)) (q (w 0x3e000800f00fa 0x432180d90201 0x7ec1178092802b 0x11c0a7809901b6) (w 0x540078027000a 0x18c017828e800b 0x17a200ac00500d6 0x6fc0358015000e))) (q (q (w 0xa040a04005800a 0x1400f40158006 0x11c0048014800b 0x3c000800500fa) (w 0x196c071883c800b 0x9c00f84f50c96 0x3c2e385c90c86 0x1fc00340158002)) (q (w 0x3c04b80030bce 0x15b2003c005002a 0x1e2011c1190556 0x291411785a1040e) (w 0x18c0df82670076 0x5404b8007006a 0x343c44007800a 0x7c3af85ef0056)))))) (q (q (q (q (q (w 0x11c00780090006 0x14000800700fa 0x42d48642800b 0x2844508040800f) (w 0x179c2f485fb000e 0x1742fe40098006 0x179c00485f106b2 0x1400185fb0bd2)) (q (w 0x20c412f85188013 0x9c22d8ad1020e 0x36339866307a2 0x3404186e100dd) (w 0x198c33983d10b3a 0x2413286610cca 0x3b2006c007000a 0x8a007c0a704c2))) (q (q (w 0xe9c38e401584ce 0x17f42f782670b4a 0x3c03180150bd2 0x14003800904ca) (w 0x9142da4015801a 0x3400a86a104ce 0x52a006c0070012 0x12c05786e10116)) (q (w 0x6fc00683590782 0x2404f8265001e 0x2600f8007000a 0x25c2fd825b0bcd) (w 0x3600380090006 0x51c082832b097d 0x1104130893913c6 0x1c00480c7001a)))) (q (q (q (w 0x2842f84007800a 0x13c09d400980b6 0xd6400c873700ee 0x17ec2f485ed0012) (w 0x1c03e8005023a 0x42004c0030002 0x1e6c04b81030036 0x1f40028009018e)) (q (w 0x42004c001000e 0x1f40048005006e 0x17d2002c001000e 0x42f2828102e2) (w 0x12003c003000a 0x42f280470796 0x1ca004c0030ebe 0xd741d285ef1326))) (q (q (w 0x3ec2fd887d0be2 0x242fb80070aae 0xf42f7400d8006 0xd6439b8259073e) (w 0x155c00485f7001a 0x3ec08e8003000e 0x1e01680048007 0x1a02000c0010b7d)) (q (w 0x6b40a64009863e 0x36000865d0d06 0x1e26b80b7000d 0xaca006c11f0019) (w 0x11fc26b800500aa 0x3e003800d000a 0x1ad436a828b0d51 0x1c0068005001e))))) (q (q (q (q (w 0x1400680070182 0xc2c0ae84c2800f 0xc34260800b0392 0xf6c1ee8017113a) (w 0x21c0028031000e 0x12003c0030002 0x2e26b80b7003a 0x3400580130181)) (q (w 0xaf405b800509ae 0x99c4d04007800e 0x1c005c0030002 0x2c41ad80a8801b) (w 0x3401088e301ca 0x1e0018005000e 0x202006c0e511c5 0x19ac33186730902))) (q (q (w 0x120409f400f800a 0x4600286af0d9e 0x1a9c15581db11bd 0xa4403d84d50dee) (w 0x3c00880390012 0x33a004c0b7000a 0x4e3328a011062 0xb5a00ac0670e55)) (q (w 0x1214002874b00ca 0x12fc06540178006 0xa4427f859306ba 0x4c00a8017012a) (w 0x2426b82670156 0x40038005009a 0x17d2000c01f0006 0x400280b702da)))) (q (q (w 0x179c2f485f1004a 0x600380030002 0x3c008803900f5 0x13414a814f000a) (w 0x1c0008003000a 0x260058001803e 0x4004800d0041 0xc0028007009a)) (w 0x122 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h43 h79 h92 h95 h96 h103 h107 h109 h117 h119 h123 h126 h128 h136
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2404215 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1190,(R Z2459 u176 176),Z3982⟩,⟨Z399,Z1490,(R u63 Z2824 63),(R Z4073 u96 96)⟩,⟨Z701,(R u98 Z1841 98),(R u63 Z3140 63),Z701⟩,⟨Z952,(R u98 Z2145 98),Z3895,Z952⟩⟩,⟨⟨(R u65 Z125 65),Z1260,(R u98 (R u82 Z2577 82) 98),Z4012⟩,⟨(R u65 Z452 65),(R u63 Z1560 63),(R Z2911 u128 128),(R Z4124 u109 109)⟩,⟨Z779,(R u98 Z1949 98),(R u63 Z3239 63),Z779⟩,⟨(R u82 Z1009 82),(R u43 Z2224 43),(R Z3917 u126 126),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u92 (R u82 Z1316 82) 92),Z2678,(R Z4033 u126 126)⟩,⟨(R (R Z561 u79 79) u107 107),(R u34 (R u1 Z1668 1) 34),Z2994,Z4146⟩,⟨Z797,Z2011,(R u63 Z3271 63),Z797⟩,⟨(R u18 Z1077 18),Z2283,(R Z3939 u126 126),(R u18 Z1077 18)⟩⟩,⟨⟨(R Z298 u66 66),(R u92 Z1424 92),(R u117 Z2744 117),Z4052⟩,⟨Z622,(R u98 (R Z1745 u66 66) 98),Z3071,Z622⟩,⟨(R u18 (R Z900 u2 2) 18),Z2052,Z3632,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1139,Z2370,(R Z3962 u79 79),Z1139⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1211,Z2476,Z3986⟩,⟨Z403,(R Z1497 u95 95),Z2863,(R (R Z4078 u96 96) u126 126)⟩,⟨Z719,(R u117 (R u103 Z1881 103) 117),Z3184,Z719⟩,⟨Z962,(R u98 Z2154 98),Z3900,Z962⟩⟩,⟨⟨(R u65 Z129 65),Z1267,Z2594,Z4018⟩,⟨Z497,(R u63 Z1568 63),(R Z2933 u185 185),(R Z4129 u109 109)⟩,⟨Z783,(R u103 Z1989 103),(R u63 Z3244 63),Z783⟩,⟨(R Z1048 u53 53),(R u43 Z2233 43),Z3922,(R Z1048 u53 53)⟩⟩,⟨⟨(R u65 Z232 65),(R u92 (R u82 Z1329 82) 92),Z2682,Z4037⟩,⟨(R (R Z588 u28 28) u140 140),(R u98 (R u65 Z1694 65) 98),(R Z3016 u126 126),Z4154⟩,⟨Z821,Z2029,Z3317,Z821⟩,⟨(R u82 Z1109 82),(R Z2300 u173 173),Z3944,(R u82 Z1109 82)⟩⟩,⟨⟨Z317,(R u92 Z1436 92),(R (R u117 Z2748 117) u119 119),Z4058⟩,⟨Z632,(R u103 Z1778 103),(R (R Z3096 u28 28) u188 188),Z632⟩,⟨(R u82 Z906 82),Z2056,Z3661,(R u82 Z906 82)⟩,⟨(R Z1155 u151 151),(R (R Z2380 u109 109) u126 126),(R (R Z3966 u79 79) u96 96),(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1218,(R Z2486 u128 128),(R Z3997 u109 109)⟩,⟨(R u1 Z421 1),Z1504,Z2897,Z4086⟩,⟨Z723,(R u34 Z1911 34),(R Z3200 u190 190),Z723⟩,⟨Z966,(R u43 Z2173 43),Z3905,Z966⟩⟩,⟨⟨Z184,Z1274,Z2636,(R Z4024 u109 109)⟩,⟨(R u43 Z519 43),(R u63 Z1573 63),(R Z2959 u123 123),Z4134⟩,⟨Z787,(R u103 Z1997 103),(R u127 Z3255 127),Z787⟩,⟨Z1057,Z2265,Z3927,Z1057⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1364 u28 28) u155 155),Z2696,Z4043⟩,⟨(R u92 Z605 92),(R u98 Z1731 98),(R u63 (R u43 Z3024 43) 63),Z4162⟩,⟨(R (R Z828 u79 79) u96 96),(R u103 Z2041 103),Z3412,(R (R Z828 u79 79) u96 96)⟩,⟨(R u82 Z1119 82),Z2332,(R Z3951 u109 109),(R u82 Z1119 82)⟩⟩,⟨⟨(R u103 Z333 103),(R (R u92 Z1446 92) u96 96),Z2753,Z4063⟩,⟨Z652,(R u34 Z1815 34),(R u92 Z3117 92),Z652⟩,⟨(R u82 Z912 82),(R u43 Z2065 43),Z3756,(R u82 Z912 82)⟩,⟨Z1167,(R u63 Z2392 63),(R Z3972 u79 79),Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1230 u96 96),(R u117 Z2525 117),Z4005⟩,⟨(R u65 Z446 65),Z1534,(R (R Z2907 u119 119) u128 128),Z4098⟩,⟨(R Z749 u143 143),(R u98 Z1938 98),(R u63 Z3234 63),(R Z749 u143 143)⟩,⟨(R u82 Z999 82),(R (R u43 Z2193 43) u171 171),Z3912,(R u82 Z999 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1285,(R (R Z2645 u119 119) u123 123),Z4028⟩,⟨(R u43 Z531 43),(R (R Z1631 u28 28) u160 160),Z2965,Z4139⟩,⟨Z793,(R (R u103 Z2007 103) u119 119),(R u63 Z3267 63),Z793⟩,⟨(R u117 Z1064 117),Z2269,Z3934,(R u117 Z1064 117)⟩⟩,⟨⟨Z277,(R u92 Z1370 92),(R u117 Z2733 117),Z4048⟩,⟨Z613,(R u98 Z1737 98),(R u63 Z3031 63),(R Z4166 u126 126)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z2045 103),Z3524,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1129,Z2342,Z3957,Z1129⟩⟩,⟨⟨(R Z347 u79 79),(R Z1470 u157 157),Z2795,(R (R Z4069 u96 96) u109 109)⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1836 98),(R u63 Z3127 63),(R (R Z670 u79 79) u109 109)⟩,⟨Z935,(R (R Z2111 u107 107) u109 109),Z3848,Z935⟩,⟨(R (R Z1181 u95 95) u119 119),(R u127 (R u103 Z2416 103) 127),(R Z3978 u79 79),(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1191,(R Z2460 u176 176),Z3983⟩,⟨Z400,(R Z1494 u95 95),(R (R Z2829 u39 39) u53 53),(R Z4075 u96 96)⟩,⟨Z705,Z1850,(R u127 (R u117 Z3161 117) 127),Z705⟩,⟨Z953,(R u98 Z2148 98),Z3896,Z953⟩⟩,⟨⟨(R u65 Z126 65),Z1262,(R u98 (R u82 Z2583 82) 98),Z4014⟩,⟨Z455,(R u63 Z1562 63),Z2912,(R Z4125 u109 109)⟩,⟨Z780,(R u98 Z1950 98),(R u63 Z3240 63),Z780⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u43 Z2228 43),Z3918,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1319 82),Z2679,Z4034⟩,⟨(R (R Z563 u79 79) u107 107),(R u34 (R u1 Z1669 1) 34),Z2995,Z4148⟩,⟨Z814,Z2025,(R u63 Z3272 63),Z814⟩,⟨(R u82 Z1103 82),Z2286,(R Z3940 u79 79),(R u82 Z1103 82)⟩⟩,⟨⟨Z300,(R u92 Z1428 92),(R u117 Z2745 117),(R Z4055 u109 109)⟩,⟨Z628,Z1746,(R Z3092 u188 188),Z628⟩,⟨(R u82 Z901 82),Z2053,Z3635,(R u82 Z901 82)⟩,⟨Z1145,(R (R Z2376 u109 109) u126 126),(R Z3963 u79 79),Z1145⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1212,(R Z2482 u128 128),(R Z3987 u96 96)⟩,⟨Z404,(R Z1499 u95 95),Z2869,(R Z4083 u109 109)⟩,⟨Z720,(R u117 (R u103 Z1894 103) 117),Z3187,Z720⟩,⟨Z963,(R u98 Z2157 98),Z3901,Z963⟩⟩,⟨⟨(R u65 Z130 65),Z1268,Z2623,(R Z4019 u96 96)⟩,⟨Z498,(R u63 Z1569 63),(R Z2934 u185 185),(R Z4130 u109 109)⟩,⟨Z784,(R u103 Z1991 103),(R u63 Z3245 63),Z784⟩,⟨Z1051,Z2242,Z3923,Z1051⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1332 82),Z2690,(R Z4040 u109 109)⟩,⟨(R (R Z590 u28 28) u140 140),(R u98 (R u65 Z1695 65) 98),(R Z3017 u126 126),Z4155⟩,⟨(R (R Z824 u79 79) u96 96),Z2031,Z3318,(R (R Z824 u79 79) u96 96)⟩,⟨(R u82 Z1113 82),(R Z2302 u173 173),Z3945,(R u82 Z1113 82)⟩⟩,⟨⟨Z329,(R u92 Z1440 92),(R (R u117 Z2749 117) u119 119),Z4059⟩,⟨Z633,(R u103 Z1779 103),Z3111,Z633⟩,⟨(R u82 Z907 82),Z2057,Z3663,(R u82 Z907 82)⟩,⟨Z1156,Z2382,(R Z3967 u79 79),Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1224,(R Z2487 u128 128),(R Z3998 u109 109)⟩,⟨(R u65 Z437 65),Z1510,Z2901,Z4090⟩,⟨Z725,(R u98 Z1932 98),(R Z3201 u190 190),Z725⟩,⟨Z967,(R u43 Z2180 43),(R Z3908 u109 109),Z967⟩⟩,⟨⟨Z185,Z1277,(R (R Z2641 u119 119) u123 123),Z4025⟩,⟨(R u43 Z522 43),(R (R Z1628 u28 28) u160 160),(R Z2960 u123 123),Z4135⟩,⟨Z789,(R u103 Z1999 103),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z789⟩,⟨(R u117 Z1058 117),Z2266,(R Z3930 u109 109),(R u117 Z1058 117)⟩⟩,⟨⟨Z244,(R (R Z1366 u28 28) u155 155),Z2697,Z4044⟩,⟨Z606,(R u98 Z1732 98),(R u63 Z3025 63),Z4163⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z2042 103),Z3417,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1120 82),Z2333,Z3952,(R u82 Z1120 82)⟩⟩,⟨⟨(R u103 Z336 103),Z1447,(R u117 Z2782 117),(R Z4064 u126 126)⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1826 98),(R (R Z3118 u123 123) u128 128),(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z914 82),(R u43 Z2076 43),Z3769,(R u82 Z914 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 (R u43 Z2394 43) 63),(R Z3974 u79 79),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1234 u96 96),Z2538,Z4006⟩,⟨(R u65 Z447 65),(R (R Z1548 u96 96) u126 126),(R Z2908 u119 119),Z4100⟩,⟨(R Z750 u143 143),(R u98 Z1942 98),(R u63 Z3236 63),(R Z750 u143 143)⟩,⟨(R u82 Z1000 82),(R (R u43 Z2195 43) u171 171),Z3914,(R u82 Z1000 82)⟩⟩,⟨⟨Z194,Z1286,(R (R Z2646 u119 119) u123 123),Z4030⟩,⟨Z541,(R (R Z1632 u28 28) u160 160),Z2966,(R Z4140 u126 126)⟩,⟨Z794,(R (R u103 Z2008 103) u119 119),(R u63 Z3268 63),Z794⟩,⟨(R u117 Z1065 117),(R Z2270 u107 107),Z3936,(R u117 Z1065 117)⟩⟩,⟨⟨Z287,(R u92 Z1375 92),(R u117 Z2734 117),(R Z4049 u126 126)⟩,⟨Z618,(R u98 Z1739 98),(R u63 (R u43 Z3035 43) 63),(R Z4167 u126 126)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z2046 103),Z3553,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1132,Z2344,Z3958,Z1132⟩⟩,⟨⟨Z384,(R Z1471 u157 157),(R Z2805 u126 126),(R Z4070 u96 96)⟩,⟨Z671,(R u98 Z1837 98),(R u63 Z3128 63),Z671⟩,⟨Z948,(R (R Z2112 u107 107) u109 109),Z3854,Z948⟩,⟨Z1182,Z2435,(R Z3979 u79 79),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1192,Z2462,Z3984⟩,⟨Z401,(R Z1495 u95 95),Z2859,(R Z4076 u96 96)⟩,⟨Z713,Z1852,(R u127 Z3163 127),Z713⟩,⟨Z960,(R u98 Z2151 98),(R Z3897 u79 79),Z960⟩⟩,⟨⟨(R u65 Z127 65),Z1264,(R u98 (R u82 Z2586 82) 98),(R Z4016 u126 126)⟩,⟨(R Z484 u2 2),(R u63 Z1563 63),Z2919,(R Z4126 u109 109)⟩,⟨Z781,(R u103 Z1985 103),(R u63 Z3241 63),Z781⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u43 Z2229 43),(R Z3919 u79 79),(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1323 82),Z2680,(R Z4035 u96 96)⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 (R u65 Z1689 65) 98),Z3001,Z4150⟩,⟨Z816,Z2026,(R u63 Z3273 63),Z816⟩,⟨(R u82 Z1107 82),(R Z2297 u173 173),Z3942,(R u82 Z1107 82)⟩⟩,⟨⟨Z308,(R u92 Z1429 92),(R u117 Z2746 117),Z4056⟩,⟨Z630,(R u43 Z1754 43),(R (R Z3093 u28 28) u188 188),Z630⟩,⟨(R u82 Z902 82),Z2054,Z3637,(R u82 Z902 82)⟩,⟨Z1148,(R (R Z2378 u109 109) u126 126),(R Z3964 u79 79),Z1148⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1214,(R Z2484 u128 128),(R Z3988 u96 96)⟩,⟨Z405,Z1500,(R Z2881 u184 184),(R Z4084 u109 109)⟩,⟨Z721,Z1905,(R Z3198 u190 190),Z721⟩,⟨Z964,(R u98 Z2160 98),Z3902,Z964⟩⟩,⟨⟨Z139,Z1271,Z2624,Z4020⟩,⟨Z512,(R u63 Z1571 63),(R Z2935 u185 185),(R Z4131 u109 109)⟩,⟨Z785,(R u103 Z1993 103),(R u63 Z3246 63),Z785⟩,⟨Z1052,Z2261,Z3924,Z1052⟩⟩,⟨⟨(R u65 Z237 65),Z1341,Z2691,Z4041⟩,⟨(R u92 Z597 92),(R u34 (R Z1729 u2 2) 34),(R u63 Z3019 63),Z4156⟩,⟨(R (R Z826 u79 79) u96 96),(R u103 Z2039 103),Z3325,(R (R Z826 u79 79) u96 96)⟩,⟨(R u82 Z1114 82),Z2329,(R Z3946 u96 96),(R u82 Z1114 82)⟩⟩,⟨⟨(R u103 Z330 103),(R (R u92 Z1441 92) u96 96),(R (R u117 Z2750 117) u119 119),Z4061⟩,⟨Z634,(R u103 Z1791 103),(R u92 Z3112 92),Z634⟩,⟨(R u82 Z909 82),Z2063,Z3665,(R u82 Z909 82)⟩,⟨Z1158,(R u63 Z2385 63),(R Z3968 u79 79),Z1158⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1227,Z2488,Z4000⟩,⟨(R u65 Z441 65),Z1516,Z2904,Z4092⟩,⟨(R Z747 u143 143),(R u98 Z1936 98),(R u63 Z3232 63),(R Z747 u143 143)⟩,⟨(R u82 Z997 82),(R u43 Z2186 43),Z3909,(R u82 Z997 82)⟩⟩,⟨⟨(R Z188 u66 66),Z1280,(R (R Z2642 u119 119) u123 123),Z4026⟩,⟨(R u43 Z525 43),(R (R Z1629 u28 28) u160 160),(R Z2961 u123 123),Z4137⟩,⟨Z791,(R u103 Z2002 103),(R u63 Z3265 63),Z791⟩,⟨(R u117 Z1059 117),Z2267,Z3931,(R u117 Z1059 117)⟩⟩,⟨⟨Z275,(R Z1367 u155 155),Z2699,Z4046⟩,⟨(R u92 Z608 92),(R u98 Z1735 98),(R u63 Z3029 63),(R Z4164 u126 126)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z2043 103),Z3418,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1121 82),Z2339,Z3954,(R u82 Z1121 82)⟩⟩,⟨⟨(R u103 Z342 103),Z1453,(R u117 Z2783 117),(R Z4065 u96 96)⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1827 98),Z3124,(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u43 Z2077 43),Z3820,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z2398 63),(R Z3975 u79 79),(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1235,(R u34 (R u18 Z2551 18) 34),Z4009⟩,⟨(R u65 Z449 65),(R (R Z1552 u96 96) u126 126),(R (R Z2909 u119 119) u128 128),(R Z4101 u126 126)⟩,⟨Z777,(R u98 Z1943 98),(R u63 Z3237 63),Z777⟩,⟨(R u92 (R u82 Z1007 82) 92),(R (R u43 Z2196 43) u171 171),Z3915,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R u1 Z207 1),Z1288,Z2647,Z4031⟩,⟨Z546,(R u34 (R u1 Z1663 1) 34),Z2971,Z4141⟩,⟨Z795,(R (R u103 Z2009 103) u119 119),(R u63 Z3269 63),Z795⟩,⟨(R u117 Z1069 117),(R Z2271 u107 107),Z3937,(R u117 Z1069 117)⟩⟩,⟨⟨Z288,(R (R Z1393 u95 95) u123 123),(R u117 Z2736 117),(R Z4050 u96 96)⟩,⟨Z620,(R u98 Z1740 98),(R u63 Z3036 63),Z620⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z2047 103),Z3560,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1133,Z2345,Z3959,Z1133⟩⟩,⟨⟨Z392,(R Z1473 u157 157),(R u63 Z2811 63),(R Z4071 u96 96)⟩,⟨Z674,(R u98 Z1838 98),(R u63 Z3136 63),Z674⟩,⟨Z949,(R (R Z2116 u107 107) u109 109),Z3866,Z949⟩,⟨Z1184,(R Z2456 u176 176),(R (R Z3980 u79 79) u126 126),Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1202,Z2465,Z3985⟩,⟨Z402,(R Z1496 u95 95),Z2862,(R Z4077 u96 96)⟩,⟨Z718,(R (R Z1875 u39 39) u53 53),(R u127 (R u117 Z3165 117) 127),Z718⟩,⟨Z961,(R u98 Z2152 98),Z3899,Z961⟩⟩,⟨⟨(R u65 Z128 65),Z1265,(R u98 (R u82 Z2587 82) 98),Z4017⟩,⟨Z486,(R u63 Z1566 63),Z2922,(R Z4127 u109 109)⟩,⟨Z782,(R u103 Z1986 103),(R u63 Z3243 63),Z782⟩,⟨Z1023,(R u43 Z2230 43),Z3921,Z1023⟩⟩,⟨⟨(R u65 Z231 65),(R u92 (R u82 Z1325 82) 92),Z2681,Z4036⟩,⟨Z565,(R u98 (R u65 Z1692 65) 98),Z3007,(R Z4152 u126 126)⟩,⟨Z818,Z2028,(R u63 Z3274 63),Z818⟩,⟨(R u82 Z1108 82),(R Z2299 u173 173),Z3943,(R u82 Z1108 82)⟩⟩,⟨⟨Z314,(R u92 Z1430 92),(R (R u117 Z2747 117) u119 119),Z4057⟩,⟨Z631,(R u43 Z1766 43),(R (R Z3094 u28 28) u188 188),Z631⟩,⟨(R u82 Z903 82),Z2055,Z3641,(R u82 Z903 82)⟩,⟨(R Z1154 u151 151),(R (R Z2379 u109 109) u126 126),(R Z3965 u79 79),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1215,(R Z2485 u128 128),Z3992⟩,⟨(R u1 Z414 1),Z1503,(R Z2884 u184 184),Z4085⟩,⟨Z722,(R u34 Z1906 34),(R Z3199 u190 190),Z722⟩,⟨Z965,(R u98 Z2163 98),(R Z3903 u96 96),Z965⟩⟩,⟨⟨Z172,Z1273,Z2630,Z4021⟩,⟨Z518,(R u63 Z1572 63),(R Z2938 u185 185),(R (R Z4132 u109 109) u126 126)⟩,⟨Z786,(R u103 Z1995 103),(R (R u63 Z3247 63) u191 191),Z786⟩,⟨(R u117 Z1053 117),Z2262,(R Z3925 u96 96),(R u117 Z1053 117)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1363 u28 28) u155 155),Z2695,Z4042⟩,⟨(R u92 Z603 92),(R u98 Z1730 98),(R u63 Z3023 63),(R Z4157 u126 126)⟩,⟨(R (R Z827 u79 79) u96 96),(R u103 Z2040 103),Z3327,(R (R Z827 u79 79) u96 96)⟩,⟨(R u82 Z1115 82),Z2331,Z3948,(R u82 Z1115 82)⟩⟩,⟨⟨Z332,(R (R u92 Z1442 92) u96 96),(R (R u117 Z2752 117) u119 119),Z4062⟩,⟨Z650,(R Z1796 u107 107),(R u92 Z3113 92),Z650⟩,⟨(R u82 Z910 82),Z2064,Z3670,(R u82 Z910 82)⟩,⟨Z1161,(R u63 (R u43 Z2388 43) 63),(R (R Z3971 u79 79) u109 109),Z1161⟩⟩⟩,⟨⟨⟨Z88,(R Z1229 u96 96),(R Z2511 u53 53),Z4004⟩,⟨(R u65 Z443 65),Z1532,(R (R Z2906 u119 119) u128 128),Z4096⟩,⟨(R Z748 u143 143),(R u98 Z1937 98),(R u63 Z3233 63),(R Z748 u143 143)⟩,⟨(R u92 (R u82 Z998 82) 92),(R (R u43 Z2191 43) u171 171),Z3911,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R Z191 u66 66),Z1282,(R Z2643 u119 119),Z4027⟩,⟨(R u43 Z530 43),(R Z1630 u160 160),(R Z2964 u123 123),Z4138⟩,⟨Z792,(R (R u103 Z2005 103) u119 119),(R u63 Z3266 63),Z792⟩,⟨Z1063,Z2268,Z3933,Z1063⟩⟩,⟨⟨Z276,(R u92 Z1369 92),(R u117 Z2732 117),Z4047⟩,⟨(R u92 Z611 92),(R u98 Z1736 98),(R u63 (R u43 Z3030 43) 63),Z4165⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z2044 103),Z3488,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1126,Z2341,Z3955,Z1126⟩⟩,⟨⟨(R u103 Z345 103),(R Z1469 u157 157),(R u117 Z2789 117),(R Z4066 u96 96)⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1828 98),(R u63 Z3125 63),(R (R Z668 u79 79) u109 109)⟩,⟨Z917,Z2100,Z3823,Z917⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 (R u43 Z2401 43) 63),(R Z3977 u79 79),(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1248,(R u34 (R u18 Z2561 18) 34),Z4010⟩,⟨(R u65 Z450 65),(R u63 Z1557 63),(R (R Z2910 u119 119) u128 128),(R Z4102 u126 126)⟩,⟨Z778,(R u98 Z1948 98),(R u63 Z3238 63),Z778⟩,⟨(R u82 Z1008 82),Z2223,Z3916,(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1297 18),Z2652,Z4032⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 (R u1 Z1666 1) 34),Z2990,Z4142⟩,⟨Z796,(R (R u103 Z2010 103) u119 119),(R u63 Z3270 63),Z796⟩,⟨Z1070,(R Z2273 u107 107),Z3938,Z1070⟩⟩,⟨⟨(R Z296 u66 66),(R u92 Z1423 92),(R u117 Z2743 117),Z4051⟩,⟨Z621,(R u98 Z1742 98),(R u63 (R u43 Z3037 43) 63),Z621⟩,⟨(R u82 (R u65 Z866 65) 82),Z2051,Z3613,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1136,Z2368,(R Z3960 u126 126),Z1136⟩⟩,⟨⟨Z395,Z1478,(R u63 Z2815 63),(R Z4072 u96 96)⟩,⟨Z700,(R u98 Z1839 98),(R u63 Z3137 63),Z700⟩,⟨Z950,(R u34 Z2137 34),Z3868,Z950⟩,⟨Z1187,(R Z2458 u176 176),Z3981,Z1187⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
