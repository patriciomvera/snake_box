import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2572718 : Store4 := (node (node (node (node (node (lf 155655) (lf 3288719377) (lf 16242229475) (lf 155655)) (node (lf 783705509597364358) (lf 279256166205636650) (lf 134156727894226) (lf 783705509597364358)) (node (lf 3959660571) (lf 127007486173319) (lf 95667175669776) (lf 3959660571)) (node (lf 3288670247) (lf 133605092925651) (lf 128658296356966) (lf 3288670247))) (node (node (lf 13356032135) (lf 1466419) (lf 1071983720075411622) (lf 13356032135)) (node (lf 1204243) (lf 33539064504349) (lf 7986896999) (lf 1204243)) (node (lf 121506840682651) (lf 15638012041) (lf 105563585773596) (lf 121506840682651)) (node (lf 102816082665643) (lf 14832803989) (lf 102816082665643) (lf 102816082665643))) (node (node (lf 10403045515) (lf 1089971177462849682) (lf 1071986469458690250) (lf 10403045515)) (node (lf 117108525703317) (lf 4362592311) (lf 16712007896) (lf 117108525703317)) (node (lf 4362346521) (lf 13758980237) (lf 126456051843126) (lf 4362346521)) (node (lf 4094042157) (lf 999917878962176198) (lf 4094042157) (lf 4094042157))) (node (node (lf 112710479126669) (lf 65424767508519) (lf 16040714415) (lf 112710479126669)) (node (lf 963870386017198214) (lf 106115489988768) (lf 3211559) (lf 963870386017198214)) (node (lf 30239724199943) (lf 8781650092566125297862) (lf 136352327729216) (lf 30239724199943)) (node (lf 279249568330465294) (lf 6174621722) (lf 279249568330465294) (lf 279249568330465294)))) (node (node (node (lf 1204359) (lf 106114751783085) (lf 65427989127207) (lf 1204359)) (node (lf 97316511015049) (lf 103916399648939) (lf 2007157) (lf 97316511015049)) (node (lf 483355) (lf 1035945575462789254) (lf 113259361976336) (lf 483355)) (node (lf 11879653543) (lf 117661972979858) (lf 136355146301546) (lf 11879653543))) (node (node (lf 92919001325703) (lf 11289920813158069854226) (lf 136904835915977) (lf 92919001325703)) (node (lf 12013707411) (lf 4362575901) (lf 7986798647) (lf 12013707411)) (node (lf 121508719763613) (lf 58829174300683) (lf 126454307012636) (lf 121508719763613)) (node (lf 129205167038635) (lf 531473140380483606) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 13624369291) (lf 3825639475) (lf 1071985919098699946) (lf 13624369291)) (node (lf 3691192343) (lf 4228341807) (lf 7785381948) (lf 3691192343)) (node (lf 106113677893777) (lf 15906611405) (lf 105565599039546) (lf 106113677893777)) (node (lf 12684992683) (lf 999917328870719638) (lf 12684992683) (lf 12684992683))) (node (node (lf 918828892453707914) (lf 100617327796375) (lf 59380607877168) (lf 918828892453707914)) (node (lf 119307280507029) (lf 12953452704) (lf 3326259) (lf 119307280507029)) (node (lf 127005338443943) (lf 8781650092566125265038) (lf 128656685744206) (lf 127005338443943)) (node (lf 131403384971431) (lf 761933) (lf 131403384971431) (lf 131403384971431)))) (node (node (node (lf 10134560903) (lf 106114751783057) (lf 128108608643239) (lf 10134560903)) (node (lf 114910844559497) (lf 103366643826842) (lf 136905641320629) (lf 114910844559497)) (node (lf 102265051635858) (lf 14564270279) (lf 128652524994576) (lf 102265051635858)) (node (lf 15637815465) (lf 14564368595) (lf 15637815465) (lf 15637815465))) (node (node (lf 900812294115631238) (lf 102816485367955) (lf 136355079848104) (lf 900812294115631238)) (node (lf 12013756563) (lf 103916399665309) (lf 66528440295481) (lf 12013756563)) (node (lf 8117414157133615939724) (lf 129206509461643) (lf 113261375242286) (lf 8117414157133615939724)) (node (lf 129204361715851) (lf 119311441748119) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 15944059559947) (lf 7852204085) (lf 15906717900) (lf 15944059559947)) (node (lf 100615582834823) (lf 516143) (lf 1958111) (lf 100615582834823)) (node (lf 105563922071696) (lf 1695823) (lf 126456320278586) (lf 105563922071696)) (node (lf 11879686285) (lf 136903762043081) (lf 11879686285) (lf 11879686285))) (node (node (lf 43433863553039) (lf 12282282134) (lf 65428794531939) (lf 43433863553039)) (node (lf 119307280490633) (lf 1745101) (lf 3342697) (lf 119307280490633)) (node (lf 100617059360903) (lf 114912858316945) (lf 126458199326806) (lf 100617059360903)) (node (lf 1071953480082833550) (lf 14832795804) (lf 1071953480082833550) (lf 1071953480082833550)))) (node (node (node (lf 11208351879) (lf 797232803100295312) (lf 1071984270166999238) (lf 11208351879)) (node (lf 7674638247921714299016) (lf 1548349) (lf 8121147507) (lf 7674638247921714299016)) (node (lf 3394471143134332141588) (lf 15638077641) (lf 113259898847256) (lf 3394471143134332141588)) (node (lf 58827831877675) (lf 14832836821) (lf 58827831877675) (lf 58827831877675))) (node (node (lf 9597722763) (lf 133603213631667) (lf 59380809154602) (lf 9597722763)) (node (lf 86321931657363) (lf 864795044787683500) (lf 136905574121688) (lf 86321931657363)) (node (lf 2214830105) (lf 128656686538890) (lf 105565330604086) (lf 2214830105)) (node (lf 1053944578930204810) (lf 122609976631495) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 112709673787531) (lf 16443220149) (lf 16040943823) (lf 112709673787531)) (node (lf 118209782145159) (lf 292768064666533920) (lf 3178789) (lf 118209782145159)) (node (lf 1482921) (lf 43435675926542) (lf 117660629778496) (lf 1482921)) (node (lf 15906218125) (lf 136903761928345) (lf 15906218125) (lf 15906218125))) (node (node (lf 113809185431687) (lf 66524279136281) (lf 134706483716307) (lf 113809185431687)) (node (lf 972861642219094152) (lf 127007486189767) (lf 3187075) (lf 972861642219094152)) (node (lf 819750800968704134) (lf 114912791167120) (lf 1884262) (lf 819750800968704134)) (node (lf 26941189333009) (lf 1859683) (lf 26941189333009) (lf 26941189333009))))) (node (node (node (node (lf 155659) (lf 4362477613) (lf 16242262243) (lf 155659)) (node (lf 927820697673220230) (lf 279256166205636634) (lf 134156727894194) (lf 927820697673220230)) (node (lf 237595) (lf 127008023044231) (lf 100065222246416) (lf 237595)) (node (lf 3825541159) (lf 118211795902611) (lf 133056342933606) (lf 3825541159))) (node (node (lf 7305658333200028598407) (lf 32439284441139) (lf 1908841) (lf 7305658333200028598407)) (node (lf 5570453523) (lf 4094124061) (lf 7986896983) (lf 5570453523)) (node (lf 103914386186389) (lf 8560262142083443769480) (lf 113260167282716) (lf 103914386186389)) (node (lf 96218878664843) (lf 16443416725) (lf 96218878664843) (lf 96218878664843))) (node (node (lf 11476787339) (lf 1089973376486105234) (lf 1071986469458690218) (lf 11476787339)) (node (lf 954862087250813074) (lf 4362592303) (lf 7315628093) (lf 954862087250813074)) (node (lf 4362346513) (lf 14832771277) (lf 128655075131446) (lf 4362346513)) (node (lf 4094009357) (lf 999917878962176150) (lf 4094009357) (lf 4094009357))) (node (node (lf 112711552868493) (lf 65424633258023) (lf 1076488969238724782) (lf 112711552868493)) (node (lf 963870385950048390) (lf 12953551024) (lf 3162411) (lf 963870385950048390)) (node (lf 56628540203047) (lf 8191291231262545068174) (lf 117661569302606) (lf 56628540203047)) (node (lf 279249018239107086) (lf 5503533082) (lf 279249018239107086) (lf 279249018239107086)))) (node (node (node (lf 1204363) (lf 97318524526737) (lf 531481937547378758) (lf 1204363)) (node (lf 114909770817679) (lf 103916399648923) (lf 8121131123) (lf 114909770817679)) (node (lf 102814874558611) (lf 1646665) (lf 117657408552976) (lf 102814874558611)) (node (lf 11342766217) (lf 133055135768722) (lf 136355683172466) (lf 11342766217))) (node (node (lf 92919001391241) (lf 102816619602099) (lf 136904835915945) (lf 92919001391241)) (node (lf 10403111059) (lf 106115557187765) (lf 7986667575) (lf 10403111059)) (node (lf 6936696433977169445004) (lf 129206509478091) (lf 100067235512366) (lf 6936696433977169445004)) (node (lf 129204227498123) (lf 531472590289027094) (lf 129204227498123) (lf 129204227498123))) (node (node (lf 13624500363) (lf 4094074931) (lf 1941613) (lf 13624500363)) (node (lf 5838675991) (lf 516155) (lf 7248511036) (lf 5838675991)) (node (lf 106113677861009) (lf 14832738445) (lf 113262180548666) (lf 106113677861009)) (node (lf 11611234445) (lf 1777753) (lf 11611234445) (lf 11611234445))) (node (node (lf 1171471) (lf 12282380454) (lf 7248412720) (lf 1171471)) (node (lf 119307817394327) (lf 178126521466952) (lf 3350935) (lf 119307817394327)) (node (lf 100616656707719) (lf 8781650092016033906830) (lf 133054732320846) (lf 100616656707719)) (node (lf 792729753094504590) (lf 761885) (lf 792729753094504590) (lf 792729753094504590)))) (node (node (node (lf 11208302727) (lf 106114751766673) (lf 131407277777095) (lf 11208302727)) (node (lf 114910844690577) (lf 103366643761306) (lf 136355885498580) (lf 114910844690577)) (node (lf 102265051635850) (lf 15638012103) (lf 136349106503696) (lf 102265051635850)) (node (lf 15637749897) (lf 14832804051) (lf 15637749897) (lf 15637749897))) (node (node (lf 900812294652502150) (lf 133603213615283) (lf 1925227) (lf 900812294652502150)) (node (lf 14161240211) (lf 103916399599773) (lf 545000433883349048) (lf 14161240211)) (node (lf 8117414155484147122316) (lf 128656686547147) (lf 1425454) (lf 8117414155484147122316)) (node (lf 129205167022219) (lf 122610110881991) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 24740957921293) (lf 12685058227) (lf 15906717868) (lf 24740957921293)) (node (lf 118207768879239) (lf 1581121) (lf 1949918) (lf 118207768879239)) (node (lf 105563922038928) (lf 43985767317574) (lf 128655343566906) (lf 105563922038928)) (node (lf 15906250925) (lf 119311441666201) (lf 15906250925) (lf 15906250925))) (node (node (lf 5301985295) (lf 100617260679318) (lf 64329148555315) (lf 5301985295)) (node (lf 720660063086346376) (lf 14228750536) (lf 3309941) (lf 720660063086346376)) (node (lf 127005875364007) (lf 114912858284177) (lf 128657222615126) (lf 127005875364007)) (node (lf 1071952929991475342) (lf 14832730268) (lf 1071952929991475342) (lf 1071952929991475342)))) (node (node (node (lf 13355835527) (lf 864788446912544912) (lf 1071984270166999206) (lf 13355835527)) (node (lf 7674638256168252850316) (lf 35738222026805) (lf 8121147495) (lf 7674638256168252850316)) (node (lf 3394471143134332141580) (lf 14027399305) (lf 1245208) (lf 3394471143134332141580)) (node (lf 58827831894059) (lf 16443449557) (lf 58827831894059) (lf 58827831894059))) (node (node (lf 10403029131) (lf 133602945163411) (lf 58830449360938) (lf 10403029131)) (node (lf 117108257235091) (lf 851282596235411612) (lf 16712106216) (lf 117108257235091)) (node (lf 2214830097) (lf 14027432139) (lf 113261912113206) (lf 2214830097)) (node (lf 1053944579064422538) (lf 122609976631447) (lf 1053944579064422538) (lf 1053944579064422538))) (node (node (lf 95118293049483) (lf 1098981675319574676) (lf 16040943791) (lf 95118293049483)) (node (lf 819738705199775878) (lf 292768064666468384) (lf 3195173) (lf 819738705199775878)) (node (lf 1482925) (lf 122609573945547) (lf 1572928) (lf 1482925)) (node (lf 8707709976289488486540) (lf 977398781112287384) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 113811198713999) (lf 35737953542169) (lf 134706483716275) (lf 113811198713999)) (node (lf 972865490711134344) (lf 127008023060679) (lf 3219847) (lf 972865490711134344)) (node (lf 1035923583082487942) (lf 114912656949392) (lf 1917034) (lf 1035923583082487942)) (node (lf 3288719401) (lf 63229100089443) (lf 3288719401) (lf 3288719401))))) (node (node (node (node (lf 141838208024582) (lf 4362477609) (lf 1892455) (lf 141838208024582)) (node (lf 927837190347636870) (lf 279256166205571098) (lf 134156727763122) (lf 927837190347636870)) (node (lf 32437539397651) (lf 963883583378350214) (lf 102264245534736) (lf 32437539397651)) (node (lf 3825606697) (lf 133605092909203) (lf 136354877866086) (lf 3825606697))) (node (node (lf 84122371432583) (lf 32439284424723) (lf 8121032807) (lf 84122371432583)) (node (lf 10134659219) (lf 4362575925) (lf 7986896951) (lf 10134659219)) (node (lf 121508719730843) (lf 1663051) (lf 117658213859356) (lf 121508719730843)) (node (lf 129204361732267) (lf 9003002018649834406036) (lf 129204361732267) (lf 129204361732267))) (node (node (lf 13624270987) (lf 1089973376620322962) (lf 1071986469458493610) (lf 13624270987)) (node (lf 954862087519248530) (lf 532543) (lf 7785513052) (lf 954862087519248530)) (node (lf 88521223381137) (lf 15906513101) (lf 133053121708086) (lf 88521223381137)) (node (lf 7315234829) (lf 972895731106496662) (lf 7315234829) (lf 7315234829))) (node (node (lf 112711552966797) (lf 2287648496959042666518) (lf 7248609360) (lf 112711552966797)) (node (lf 88520954929301) (lf 12953551008) (lf 3244331) (lf 88520954929301)) (node (lf 10847144912192706764806) (lf 8781587041621250719886) (lf 1687630) (lf 10847144912192706764806)) (node (lf 97318524510375) (lf 1810525) (lf 97318524510375) (lf 97318524510375)))) (node (node (node (lf 9799024774) (lf 106114751783081) (lf 531481937547378726) (lf 9799024774)) (node (lf 97316510998665) (lf 846779546229620890) (lf 13724918087124272185396) (lf 97316510998665)) (node (lf 102814874558603) (lf 7047094345) (lf 1179664) (lf 102814874558603)) (node (lf 15637749927) (lf 133055269986450) (lf 15637749927) (lf 15637749927))) (node (node (lf 110511187435657) (lf 100617462112403) (lf 136904835670185) (lf 110511187435657)) (node (lf 12013723795) (lf 106115557187757) (lf 2039929) (lf 12013723795)) (node (lf 8117288054694580748428) (lf 113813212455051) (lf 102266258800686) (lf 8117288054694580748428)) (node (lf 102816082649227) (lf 122610110882003) (lf 102816082649227) (lf 102816082649227))) (node (node (lf 7453250302387237781643) (lf 7852171315) (lf 893035) (lf 7453250302387237781643)) (node (lf 100615582834835) (lf 4228309039) (lf 974911) (lf 100615582834835)) (node (lf 88521156264080) (lf 15906480269) (lf 117660227125306) (lf 88521156264080)) (node (lf 15906218155) (lf 136903762043093) (lf 15906218155) (lf 15906218155))) (node (node (lf 3154255887) (lf 12282380438) (lf 6979977264) (lf 3154255887)) (node (lf 119307280507017) (lf 1679561) (lf 3293509) (lf 119307280507017)) (node (lf 127005875314855) (lf 1712209) (lf 136353267253326) (lf 127005875314855)) (node (lf 1071953480082866342) (lf 6241820701) (lf 1071953480082866342) (lf 1071953480082866342)))) (node (node (node (lf 13355786375) (lf 106114751733905) (lf 128108608413863) (lf 13355786375)) (node (lf 6493974569610265067656) (lf 846779546229620890) (lf 134706416484532) (lf 6493974569610265067656)) (node (lf 102264984453258) (lf 13490512009) (lf 85772107743256) (lf 102264984453258)) (node (lf 1044931881915957384) (lf 16443416787) (lf 1044931881915957384) (lf 1044931881915957384))) (node (node (lf 1138699) (lf 133602810945683) (lf 59380809351242) (lf 1138699)) (node (lf 14161436819) (lf 106115557138589) (lf 545000433077911608) (lf 14161436819)) (node (lf 8117414157133615890572) (lf 113263389532298) (lf 136351119769646) (lf 8117414157133615890572)) (node (lf 837765199746654346) (lf 122610110881943) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 86321394720907) (lf 12148170901) (lf 15906472108) (lf 86321394720907)) (node (lf 118209782161559) (lf 35737953509409) (lf 3162371) (lf 118209782161559)) (node (lf 160532187676712) (lf 43985767317518) (lf 136351925076026) (lf 160532187676712)) (node (lf 12684992653) (lf 136903762043033) (lf 12684992653) (lf 12684992653))) (node (node (lf 96216999387275) (lf 35737953558553) (lf 64329148424243) (lf 96216999387275)) (node (lf 7969714099905612644488) (lf 1630279) (lf 3342709) (lf 7969714099905612644488)) (node (lf 127005338427527) (lf 114912791199944) (lf 133055269191766) (lf 127005338427527)) (node (lf 1450033) (lf 14967038159) (lf 1450033) (lf 1450033)))) (node (node (node (lf 11208417415) (lf 864788446912512144) (lf 1044962122311188646) (lf 11208417415)) (node (lf 7674638256168252850312) (lf 35738222026781) (lf 8121147479) (lf 7674638256168252850312)) (node (lf 88521223397525) (lf 15638143177) (lf 95667980976156) (lf 88521223397525)) (node (lf 10994736874783114616842) (lf 14564368533) (lf 10994736874783114616842) (lf 10994736874783114616842))) (node (node (lf 11476770955) (lf 133603213598867) (lf 131407411962027) (lf 11476770955)) (node (lf 99516339626131) (lf 864795044384964764) (lf 16712106200) (lf 99516339626131)) (node (lf 4362346525) (lf 14832738507) (lf 117659958689846) (lf 4362346525)) (node (lf 1417261) (lf 118211661586583) (lf 1417261) (lf 1417261))) (node (node (lf 112710479093899) (lf 1499191) (lf 16040911055) (lf 112710479093899)) (node (lf 963853893275631750) (lf 292768064398032928) (lf 3227941) (lf 963853893275631750)) (node (lf 12081004712) (lf 113813078204559) (lf 126456722931776) (lf 12081004712)) (node (lf 1433647) (lf 6174687306) (lf 1433647) (lf 1433647))) (node (node (lf 113811198697611) (lf 66524816023577) (lf 134706483585203) (lf 113811198697611)) (node (lf 972865490711117960) (lf 127008023109831) (lf 83572547584016) (lf 972865490711117960)) (node (lf 1035927981128999046) (lf 1728595) (lf 1982578) (lf 1035927981128999046)) (node (lf 35737416622097) (lf 133606435250403) (lf 35737416622097) (lf 35737416622097))))) (node (node (node (node (lf 1138823) (lf 4362477585) (lf 65427989127239) (lf 1138823)) (node (lf 2951695242168969052172) (lf 279255615845777434) (lf 133605831098546) (lf 2951695242168969052172)) (node (lf 3959660571) (lf 1035941177416278150) (lf 105562780467216) (lf 3959660571)) (node (lf 7046897705) (lf 133055269994707) (lf 133056611369066) (lf 7046897705))) (node (node (lf 92918464454791) (lf 63225878470707) (lf 13282196222757367775272) (lf 92918464454791)) (node (lf 10403094675) (lf 4362575917) (lf 7986798679) (lf 10403094675)) (node (lf 103914654638221) (lf 7181295691) (lf 1277980) (lf 103914654638221)) (node (lf 102815948431499) (lf 1761367) (lf 102815948431499) (lf 102815948431499))) (node (node (lf 11476885643) (lf 1482805) (lf 1062978719843958954) (lf 11476885643)) (node (lf 1237015) (lf 4228341815) (lf 7785513020) (lf 1237015)) (node (lf 106113677893785) (lf 14027432077) (lf 136351656640566) (lf 106113677893785)) (node (lf 11879686315) (lf 999917878962077846) (lf 11879686315) (lf 11879686315))) (node (node (lf 918828891648401546) (lf 4353710855362368126998) (lf 7248609328) (lf 918828891648401546)) (node (lf 84122774184073) (lf 106115489988768) (lf 3162419) (lf 84122774184073)) (node (lf 100617059377319) (lf 8781650092566125297806) (lf 126457662455886) (lf 100617059377319)) (node (lf 131403519221927) (lf 761941) (lf 131403519221927) (lf 131403519221927)))) (node (node (node (lf 9597689991) (lf 97318524493969) (lf 128108608643271) (lf 9597689991)) (node (lf 114910844559501) (lf 103366643826858) (lf 136905641320661) (lf 114910844559501)) (node (lf 85772310036618) (lf 14027399367) (lf 126453501706256) (lf 85772310036618)) (node (lf 11879653513) (lf 7852433429) (lf 11879653513) (lf 11879653513))) (node (node (lf 110512261177481) (lf 133602945179827) (lf 128108541313192) (lf 110512261177481)) (node (lf 14161207443) (lf 106115557187741) (lf 66528440393785) (lf 14161207443)) (node (lf 8117414157133615939732) (lf 129206375243915) (lf 105564793733166) (lf 8117414157133615939732)) (node (lf 129205167055019) (lf 119311441748167) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 1155085) (lf 4094107701) (lf 130307900154029) (lf 1155085)) (node (lf 118207768879251) (lf 516151) (lf 966718) (lf 118207768879251)) (node (lf 105563922071704) (lf 8707854109071898132620) (lf 1523770) (lf 105563922071704)) (node (lf 12685025453) (lf 119311441764505) (lf 12685025453) (lf 12685025453))) (node (node (lf 5301739535) (lf 100617260679318) (lf 1990771) (lf 5301739535)) (node (lf 119307817394325) (lf 1745097) (lf 3318163) (lf 119307817394325)) (node (lf 127004935774343) (lf 5436465169) (lf 1753174) (lf 127004935774343)) (node (lf 1071953480082866318) (lf 14832795852) (lf 1071953480082866318) (lf 1071953480082866318)))) (node (node (node (lf 10134610055) (lf 864788446912544936) (lf 131407143526567) (lf 10134610055)) (node (lf 7674566190327676371080) (lf 102816283967642) (lf 136355885252788) (lf 7674566190327676371080)) (node (lf 1286173) (lf 14564335817) (lf 105563317338136) (lf 1286173)) (node (lf 1400875) (lf 14295916693) (lf 1400875) (lf 1400875))) (node (node (lf 2730307288387953983499) (lf 102816619585683) (lf 59380809351210) (lf 2730307288387953983499)) (node (lf 7748434236364146507923) (lf 106115557073053) (lf 136905641238745) (lf 7748434236364146507923)) (node (lf 1318945) (lf 128656552321162) (lf 102266795671606) (lf 1318945)) (node (lf 1053937981860438154) (lf 119311441649815) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 95117487743115) (lf 16443154611) (lf 16040943847) (lf 95117487743115)) (node (lf 118209782145171) (lf 292768064666533936) (lf 3350935) (lf 118209782145171)) (node (lf 1417385) (lf 43985767284750) (lf 113262583201856) (lf 1417385)) (node (lf 15906349229) (lf 136903762026649) (lf 15906349229) (lf 15906349229))) (node (node (lf 113809185431691) (lf 66524816023607) (lf 531488535422320690) (lf 113809185431691)) (node (lf 972865490711134356) (lf 118211393167559) (lf 3252619) (lf 972865490711134356)) (node (lf 127005875298439) (lf 114912791199888) (lf 136353804124246) (lf 127005875298439)) (node (lf 3288719405) (lf 14967029966) (lf 3288719405) (lf 3288719405)))) (node (node (node (lf 13355901063) (lf 864788446778294416) (lf 1071984270166769830) (lf 13355901063)) (node (lf 7674638256168252833928) (lf 4362575931) (lf 8121147447) (lf 7674638256168252833928)) (node (lf 103914654638235) (lf 14564270217) (lf 102265050841116) (lf 103914654638235)) (node (lf 10994736881380184383498) (lf 16443482325) (lf 10994736881380184383498) (lf 10994736881380184383498))) (node (node (lf 13624254603) (lf 837769598330101906) (lf 129207851638955) (lf 13624254603)) (node (lf 99516339658901) (lf 4362592315) (lf 136905574121688) (lf 99516339658901)) (node (lf 2214797329) (lf 15906480331) (lf 1490998) (lf 2214797329)) (node (lf 4094009387) (lf 122609976533143) (lf 4094009387) (lf 4094009387))) (node (node (lf 95118293082253) (lf 65424767508531) (lf 16040911023) (lf 95118293082253)) (node (lf 963870386017198226) (lf 106115557105825) (lf 3326245) (lf 963870386017198226)) (node (lf 1368103) (lf 122609439662223) (lf 128655746220096) (lf 1368103)) (node (lf 279249568330498062) (lf 6174687258) (lf 279249568330498062) (lf 279249568330498062))) (node (node (lf 113811198697607) (lf 1531963) (lf 133605898215603) (lf 113811198697607)) (node (lf 1269787) (lf 118211393151111) (lf 85771570872336) (lf 1269787)) (node (lf 1035927981531652230) (lf 7718232147) (lf 2031736) (lf 1035927981531652230)) (node (lf 4362477615) (lf 15705358563) (lf 4362477615) (lf 4362477615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x163628682010a65 0x163e10082070a5d 0x163c28081ff0a0d 0x163e18b82f28a03) (w 0x15fa2c8c06d03bd 0x2022c9c579084a 0xdc41b345958086 0x1666084854e8b2f)) (q (w 0x14aa2cdc3d305e5 0x133a2cec2c30582 0x634218459f8936 0x168e00b83688b43) (w 0xda42d2c33b0b1d 0xdc41b982f28b4f 0x16ae1a782f28b53 0x9c22d6c1af03e5))) (q (q (w 0xa3a2d7c0d102e2 0x7fc16e45b18472 0x126c24e85708b67 0x161425385768b6b) (w 0x12ac2a345b58b6a 0x127c29e45b7893a 0xdaa2dbc5b70aee 0x127c2a045a78b4e)) (q (w 0x12a42c245b98936 0x77a2dcc5b90a8e 0x50c28645bb8336 0x16fe11e800c8b7b) (w 0x8a426c84f909cd 0xa7c16b44e782aa 0x8417d817a8b83 0x17161ea84c08b87)))) (q (q (q (w 0xb6a2e3c2c505b5 0xbf41b045c9857e 0x166e1e7859a8b97 0x134a2e6c17303d9) (w 0x2c08845cf88c2 0x88414141118226 0x15b424f853a8227 0x156425585388ba3)) (q (w 0x17560d181ee8ba7 0x12f22ebc17304e5 0x6340ae45d987aa 0x156c13b857e8bb7) (w 0x12742bf42778a7e 0x8340ae45dd8ade 0x73c29b852b0556 0x1786104815c8bbf))) (q (q (w 0x15362a6849d0aa9 0x135e0aa84d709bd 0x178226fc04103e5 0x71c14745e1841a) (w 0x176a2f1c2ad05c6 0x176e25e84c10922 0x17961488047051d 0x322f3c043052d)) (q (w 0x17ae29985e9835a 0x11122f6c2cd0a5d 0xb0429f45ef835e 0x127c2bf45f18ab6) (w 0xff422145f38a7e 0xd8402280808beb 0x94c13545f786d2 0x17ee088804c8bf3))))) (q (q (q (q (w 0x17f616882cb0a59 0x17fe0b985f90bc1 0x18060b9845f083d 0x12c301c17303e5) (w 0x11841b483670612 0xa74294460580fa 0xb44297429d8aa2 0xb1416e452f858a)) (q (w 0x6b426f82928c0f 0xfec2bd44df89a2 0x182e12a80c48c13 0x7ba306c1030a4d) (w 0x782307c07d035a 0xe0c1e1461185a2 0x8340f84613879e 0x12842ba461582ce))) (q (q (w 0x8ac1474617894e 0x8dc13646198556 0xcec1bd461b819a 0x18761b4836b062e) (w 0x111230fc3eb0a4d 0x1152310c1c903ae 0xbc41bd4623868a 0xc041b4437b85de)) (q (w 0x189e15482d88c4b 0x18a6151819b0509 0x252113c2270505 0x10da315c03d0086) (w 0x1134262462d889a 0x18c60cb81e28c5f 0x6da319c19b03c5 0x18d614882970392)))) (q (q (q (w 0x1426c84f909a9 0xc3c184400582aa 0x18de24584c889ab 0xda231cc44d0995) (w 0x13541b3463b803e 0x71c0dc44d586d6 0x18fe15d82e28c7b 0x14d62aa819b0a69)) (q (w 0x1122320c16303c5 0x1122321c0470092 0x77a322c043008a 0x8040ef46478b1a) (w 0x192e0b181e08c93 0x19360e481cf03dd 0x5fa327c18903dd 0x11aa328c46108ba))) (q (q (w 0xbf41b54653889a 0x11742e5465588ba 0x195e1cc82f28b97 0x196600c802106c5) (w 0xf2232dc15b043d 0xe4c179465d85fe 0x8740ab821a8cbf 0x87621284668437)) (q (w 0x7ca330c1910981 0x116c1ff46638362 0x894002466588be 0x96424b42238446) (w 0x19a611c82728ccf 0xa5a335c42508d9 0x5ec135466d8472 0xab4149466f82b2)))))) (q (q (q (q (q (w 0xba40e782e48ce3 0x19d624484c88ce7 0xbca33bc42d0971 0xc44182402f805e) (w 0xfc417883f28cf3 0xfce024836a87e3 0x120233dc23904d9 0x115c2fa467d873e)) (q (w 0x19fe11c84868beb 0xa0a340c22d04d9 0x133a341c2cb053e 0xc3c20f46858932) (w 0x40414246878632 0xef41db83a48d13 0x1a2e2268434874b 0xf82346c14705c9))) (q (q (w 0x40c1f0468f8212 0xc9c21d4691864e 0x95c12c828e8d27 0x26c00780328d2b) (w 0xbf41e4400f813e 0x193c0f9469787ea 0x1041b3464f88c2 0x8e424146998092)) (q (w 0x121c12b84968d37 0x154026469d8902 0x1a860d9866c8d3f 0x102a351c21505d1) (w 0x6240bd440b8846 0x1a9e0b582708d4b 0x3ca354c2af0d19 0xb3c29546ab804a)))) (q (q (q (w 0x1abe22c84d28d5b 0x99a358c1b30b7d 0x41c141426784f2 0x7c1e142798546) (w 0x42434146b38782 0x1acc18383c08d6b 0x1ae624484c48d6f 0x1aee010801f04e1)) (q (w 0x9b435ec01d02f5 0x8e429546bf84d6 0x1af2295c5fd059e 0x1af6135826d02b2) (w 0x9b2360c10907bd 0x115c26946c3815e 0x1b1e21584c08d8b 0x1b26215816d0835))) (q (q (w 0x1b2e248822f0905 0x1082366c3010841 0xda22d0c4190b42 0x3fc1ef46cf8032) (w 0x1b4e25484ce8da3 0x9b236ac109050d 0xed42ed46d78442 0x1b6e0c6842e8db3)) (q (w 0x13b417546dd8982 0x13b606a826c85d7 0x1bc1aa46df8472 0x1b8e03783568dc3) (w 0x12e2372c3d70979 0x41c1f0440b8816 0xb1e163852c8dcf 0x110c220804b0669))))) (q (q (q (q (w 0x1ba615782908a5b 0x1bae14481c90369 0xf7a376c2fd0781 0x9d416e46ef8206) (w 0x9b400e826a8de3 0x182e054860a8de7 0x199a2e5c3f50b95 0x33c30946f5873e)) (q (w 0x183e230860e8c27 0x1a9a32ec3f50cb9 0xafc2e046a781a2 0x1a2616586888b83) (w 0x55237bc4ab099d 0x136c0aa44d989b2 0x55626e815489b7 0x136a26ec4f909c5))) (q (q (w 0x13dc0aa44db89f6 0xbae27782ea82ab 0x18a2271c4eb09d1 0x1c30242c98592) (w 0xe2405a848289d3 0xc9c1ee44eb8902 0x13de02381b689df 0xf8a27cc29f0b91)) (q (w 0xe4c33e44fb864e 0x120c1ca84868c0b 0x19f6193868a8c53 0xda41b08045066d) (w 0x1be622e84d286c3 0xe2237dc3eb0d21 0xdbc37046fd815e 0x1c060bb82708dff)))) (q (q (q (w 0x1212381c043036d 0xc0c1e4470586fa 0x11d623a83de8e0f 0x9e2384c4a5099d) (w 0x41c15184c908ea 0x1c2e15484c888eb 0x131a386c0190019 0xc9c1a9470f889a)) (q (w 0xb940e7821886a7 0x128c267471185d2 0x1bbe1f586ee8e27 0x11d238ac4890979) (w 0x2d4361447587d6 0x1c660b682708e2f 0xf1c1e080af0715 0x1c7612b82908e37))) (q (q (w 0x110238fc2fb0831 0x1c8e22b872187fa 0x572392c0d5078d 0x34c1e44727856a) (w 0x1cae1a080968e53 0x13c2396c0d90e0d 0xbb422a44f189ae 0x1cc624484828e5f)) (q (w 0x1cce21083130835 0x14b235ec6bd092d 0x1c861fe8721067a 0xa4a39ac049052d) (w 0x1ce60d98737821a 0x1cee17782fb0e35 0x1cc239ec23904d5 0xc9c1aa473187f2))))))) (q (q (q (q (q (q (w 0x135e26b84f486ab 0x67239fc1f505c5 0x5e20aac15509ca 0x67620d84190042) (w 0xbca272c3910b49 0x1c7a3a0c3d1079a 0xf5c179471f8852 0xd0c2c743d987b2)) (q (w 0x125425e458f8732 0xf1c20a82708e87 0x1d1e06a84c10e8b 0xf123a4c4570801) (w 0x12f41388395082a 0xa423a5c0d50982 0x12523a6c2b10456 0xac07d474f84b2))) (q (q (w 0x10bc0ac84948ea3 0x1d561d984188ea7 0xa3a3abc4910979 0x11223acc2390352) (w 0x118c269475b8356 0x1c0606887008ebb 0xa423afc34305e5 0x8cc24247618472)) (q (w 0xab417147638922 0x1d9e11c86be8ecb 0x1da61fe84570e3d 0x1dae22e82fd0831) (w 0xf1a3b6c1cd0369 0x322d1c2ff0b46 0x1dc603c876f80ee 0x1dce17782f70e35)))) (q (q (q (w 0x2da3bac04306cd 0x7d423340bb8176 0x1dde25d82e30846 0xbae17584f30919) (w 0x1232279c33d0cad 0x35c1e144d789ae 0x123c2404657870a 0xcac2cb47798702)) (q (w 0x165e129823e8657 0x120a32fc33d0cbd 0xc0420f477b8442 0xe441c5477d82ee) (w 0xf1c05786ec8eff 0x1a5a3c0c2fd07ea 0x16823c1c0b30156 0x11da3c2c419063a))) (q (q (w 0xfd426944778912 0xea61bf83a88f0f 0xea23c4c5bf0521 0x9aa065c4a30196) (w 0xe7c3a743a98442 0x1e2e15785fc8e9f 0x1e3625d839b0929 0x13223c7c34100cd)) (q (w 0x9dc25947158e2a 0x74057800c8967 0x1e4e17f83c68f23 0xa5a3cac1ad0525) (w 0xff42244797835e 0x1e6e0ff82da8f33 0xa9416c82510991 0xa6c13d82d8854b))))) (q (q (q (q (w 0xe6c1c8848084f7 0x1e760fe84f88537 0xe223cfc07d06d5 0x5f40f947a18722) (w 0x28c27347a38c9e 0x7c431e81f28f4b 0x1e9e0b4841a8c7b 0xcda37ec3910df9)) (q (w 0xcfc19a47a98676 0xb923d5c4490886 0xadc39347ad856a 0x4c405381348f5f) (w 0x8cc24884828f63 0x1ed60b481ec8f67 0x1ede14980b1051d 0x4b409781d500cd))) (q (q (w 0xf8619383e08f73 0x9d413b83d50a35 0x10de0cd84368f77 0x1ef617f807906c5) (w 0x12f23dfc15f03c1 0xf1a3a9c4c10ea6 0xaf23e0c3c10f22 0x1f160e787c384a6)) (q (w 0x8fa3e3c0ad0019 0x1f26243848104ae 0xf1a3d4c7a906d1 0xc1a272c36909ca) (w 0xf241e187cb8622 0x1f3e0b982708f9b 0x1064210818d02f1 0x1f4e357857a8fa3)))) (q (q (q (w 0xf1a3ddc7bb0a7d 0x1f5617f865d0722 0x1102312c45d0c49 0x10823b6c4490eda) (w 0x10bc25d47d785fa 0x1f6e17e87d08fb3 0x5ec0ac824304d9 0x95c25d47dd84e2)) (q (w 0x1f860ff86f08fbf 0xbf432a84e50d2d 0x1f8e17e841e89cb 0xa023f2c07103c1) (w 0x6c3e547e78336 0x11523e5c3c90786 0x7fc0ef47e983ae 0xea60af83a88fd7))) (q (q (w 0x15f23f6c1630af1 0xc4418447ef890a 0x14402980048613 0x110c19f8448800b) (w 0x14e1d684ea80a3 0x1b4284431189a6 0xa6c188433f80e6 0xf540a743118902)) (q (w 0x26404e806109d6 0x1426035833f0536 0x15e23f5c7eb0ab5 0x1fc629f86d38da6) (w 0x64c0c885090fd5 0xa6c18e82f3085e 0x1fce1b7846c8a13 0x14ca3fac50103bd)))))) (q (q (q (q (q (w 0x14e2284c52f0a12 0x14222cec59d0bda 0xa24171831108b2 0x8fc0c88197035e) (w 0x2d418e842f02b2 0x1fc2188c4830902 0x14fa284c53305a2 0xdbc28645ed8fda)) (q (w 0x14422d85088fdb 0x142614d831d05e6 0x1eec3fbc1ff0c0d 0x7fc2e347f98ab6) (w 0xc4618885088ff7 0x156a284c7ed08d9 0xc4425d47ed8b7a 0x120402986c48623))) (q (q (w 0x14c24047fd8536 0x16743f540538536 0x64401182e300d6 0x57401384bb0db6) (w 0x1ecc35882890352 0xec4269845b0906 0x65c1bc8481075e 0xdd41a2833b088e)) (q (w 0x14c357829b09d6 0x9e3fe8311062e 0xa6e11f81590fb1 0x116c14d80270a65) (w 0xc4418b805309a6 0x120c24080b50ffa 0x1fa41494027897a 0x198a029c0510886)))) (q (q (q (w 0x7240dc429b88b6 0xb1e16682c68623 0x7bc0f680410e19 0x198e16886ac89d7) (w 0x1ab614987b709d5 0xa42386c36f0ca5 0x8a3ecc2970392 0x1ccc18247e98602)) (q (w 0x1fae1fe8420860b 0xe223fec3fd0835 0x69431e47ff8726 0x1934149480183e6) (w 0x1cb43e548038342 0x1f2e33284828e5b 0x1f32402c45f09a5 0x5c41394807870a))) (q (q (w 0x202e22d87aa9013 0xa4a406c457083d 0x11741b5480f834e 0x204e15582e49023) (w 0xb3c17285df05d1 0x198c0ee827f0be2 0x202e0d7880a8bbf 0x1c122d6c45b0b59)) (q (w 0xb3c29f47058912 0x205e0ba81f0902b 0x20661a2831906e9 0x206e00b801d03e1) (w 0x9ac3e3881d89a2 0xc7436d481f84e2 0x208e25d84bd1043 0x12541cd82ef0db9))))) (q (q (q (q (w 0xbb41bc46dd9046 0x11c148437786ee 0xde612b82590d2a 0x13440e681d303d9) (w 0x7c402181b88d2b 0x20960ff821c8373 0x3d2413c47b0801 0xed41384829805a)) (q (w 0x1c6c00483069057 0x10ac20d482d8716 0x20c60248114905f 0xd8e1b184d106c9) (w 0xba21b2c3190861 0x2d41214833841a 0x10ba41ac25708fa 0x116c26948378632))) (q (q (w 0x20ee12b826a9073 0xb8a301c45f0c05 0x1ada0f3c4d303ce 0x7b241ec3c10626) (w 0x2b4121483f8086 0x7c2121c27104d6 0x6b43e3483f907e 0xb22420c2910526)) (q (w 0x2fc07e48438202 0xbb417883da908b 0x1bf61d886fc908f 0x17ba3c7c03f0f1d) (w 0xfd432a45ef88b6 0x21260a387ac8cab 0x1bb2425c14b0d45 0xfd43de46ed87ea)))) (q (q (q (w 0x1f561fa87d48f7b 0x1f5a3dac45f0f69 0x36440447d788ba 0x168e1fa85a29013) (w 0x9ea3b9c3f50ee5 0xb4c3dd427b857e 0xb4e23087a2857f 0x1f82272c3f509c9)) (q (w 0x11743ed47a38582 0x1cb600b872c8f77 0x1bc21e6c3cd0e95 0x2407046f18582) (w 0xf443b940df81be 0x139622e84e481c3 0x120a390c4570e41 0x133a3a5c629092e))) (q (q (w 0xc440f54773858a 0x1f6e18383c68623 0x208a3f0c01704e1 0x2cc243484d82e6) (w 0x21464268270909f 0x10c2429c04709d5 0x6d2399c41b0e66 0x215622184410096)) (q (w 0x120a213c4f1084d 0xdbc2b244f1882e 0x1fc31d48578a1a 0x8b4135463b88c2) (w 0x216e117840290b3 0x2176221805108a9 0x43a182c3050841 0xc84019485f8156)))))))) (q (q (q (q (q (q (q (w 0x218e020829290c3 0x219615682ab02b9 0xa42433c0ab0521 0x56c30c84f789ee) (w 0x62439e48698556 0x1134233486b8ece 0x21be004810e90db 0x1d92438c22b02b9)) (q (w 0x59c43248738412 0xb8a43ac2e303da 0x21de155861903ca 0x834171828910e9) (w 0x21e610682e290eb 0x1edc1498049021d 0x1d4e1cf875290f7 0xa4a43ec2a90c71))) (q (q (w 0x21fe14b88710566 0x1d262228749088d 0x2206109821510e1 0x9b2441c14905cd) (w 0x221611c873d003a 0x5ac443c87104d9 0xc0c20f4889803a 0x1f82445c3ff0cca)) (q (w 0xc5c26047e18032 0x8ac24a488d8632 0x104326488f8472 0x5c40f94891852e) (w 0x2246448828e9127 0xa5a44ac1cf107d 0x8dc13688978156 0x226e22d84489133)))) (q (q (q (w 0x110a44ec48b0e1d 0x130244fc85d03a6 0x35c136478d8f1a 0x228e0b9826a9143) (w 0x9b4138816d10e1 0x229e14482e2914b 0x1c161ef87050991 0x9c2454c42b0f19)) (q (w 0x101c3f948ab82ce 0xdbe1b786e3099e 0x16ea456c2cb0509 0x1b430848af8596) (w 0x10e60cd84389163 0x1432459c3270ac9 0xb2c0ef413f827e 0x22de0b18610916b))) (q (q (w 0x66c45ac06d1169 0x22ee16582829173 0x22f613a814105b1 0x15ba45fc88904e1) (w 0x12a4253853f01b2 0x230e1a684549183 0x33c462c0d30019 0x2326162855a918f)) (q (w 0x219c00648cb899e 0x9b400e825906f2 0x15f2466c25704d6 0x15bc2ee84a30922) (w 0x1cc0ff8610919f 0x232c46783f50aca 0x9ac0af85330ab6 0x1cc2b248d184ae))))) (q (q (q (q (w 0x233c30883f511a7 0xb8c0fa826b02be 0x1842467c25704b2 0x233c26748d580e6) (w 0x153c165853311a2 0x12442bf48cd919a 0x233e252849f0afa 0x133a249c39b0925)) (q (w 0x233429f88cf0cc6 0x233e0fe8606919b 0x8a424684e309e9 0x113421b4229849a) (w 0x25c0c78216849b 0x8e424242178136 0x199421e81b6891b 0x13d610982e689c7))) (q (q (w 0x23460ec81d30135 0x1dea46bc3e50261 0x344138477b8912 0x236e237824291b3) (w 0x2242257c4af098d 0x6c40f74891835a 0x8ec361848691bb 0x237e03e81ee8d87)) (q (w 0x133a470c07f0c79 0x5a441748e38596 0x239622d83fd105f 0x239e14f82cb05b1) (w 0x22ea474c25f0505 0x18a41c448eb8212 0xb2c13c48ed890e 0x220e108888291df)))) (q (q (q (w 0x89a478c14905d1 0x23a416c42278596 0x23ce0ff84f891d3 0x23d622683270871) (w 0x131a47bc2cb0501 0x8fa398c4370e62 0x1b432440b5816a 0x71c0e984448c93)) (q (w 0x20fc40d87c691f3 0x206e0b987cf04d6 0x23ee41182570db9 0x15d240fc83f103d) (w 0x9243d245758932 0x23f60b382428f4b 0x1eba422c0911089 0x23fe17282e9042a))) (q (q (w 0x240624e84a30b15 0x1cda481c01301f1 0x72415e4737835a 0xfda482c291052e) (w 0x57c318490780f6 0x22c2318c26b052e 0x17ac0af890983fa 0x574353861b04d6)) (q (w 0xa5c14882b10566 0x8e431b857c8d4f 0x2436382857c9217 0x243e07f861f0c6e) (w 0x24461d385dd1195 0x205a489c1fd0b8d 0x1c04006481780fe 0x245625384a30b06)))))) (q (q (q (q (q (w 0x142327c07d0c9d 0x11e425e491787fa 0x246e25587729233 0x11de1e584770979) (w 0x133a48ec07f03e5 0x14fc255891f8be2 0x1bbc1bf857c9243 0x1c4c2be49238e0a)) (q (w 0x32492c2390e27 0x1a9c136810d01a2 0x24842ad89250c36 0x1322353c50d02a2) (w 0x24a624489278c3e 0x249413680eb097a 0x156c0a285270552 0xb1449089110d4e))) (q (q (w 0x56c10c46a78ab6 0x2486171891182b2 0x572495c3210061 0x18540ae437986f2) (w 0x1ac036853310e6 0x14fc40a86f68c2b 0x106c215815c925b 0x96a497c3fd0f66)) (q (w 0x572498c4bd01de 0xb44299887310ea 0xde243ac22b124a 0xde626084bd031a) (w 0x185414b86310bd5 0x17941558299121e 0x186c13680d1001a 0x18c616885328c2b)))) (q (q (q (w 0xaac0ae81670c2a 0x341bc857f0bca 0x9ac2f180eb01a2 0x24b430d887504da) (w 0x1a9c0a3814b0a1a 0x1856215841e86f3 0x1a9e09481210521 0x24b2487c39f111d)) (q (w 0x129c2a0487590ea 0x82c0f749338956 0x59c0f849358342 0x1b240ae4937841e) (w 0x1ce41498403034e 0x128c48a8583021a 0x8e430d84d1094e 0x13441bc49398456))) (q (q (w 0xfd449ec56f1277 0x250603581e2927f 0x22fa27bc4f7051d 0x108421748bf81a2) (w 0xf141ca849508f2 0xc840188013002a 0x55c0ad84d101f2 0xfdc1ea84bd0b8a)) (q (w 0x42c08e83f7118a 0x312018c151021a 0xbbc01680f9014e 0x90423d8448814f) (w 0x134414787b710f6 0x10bc20783c4823b 0x5140ab815b014e 0x110c08780b3019e))))) (q (q (q (q (w 0x47431081d70092 0x56c0a284d10352 0x149c348857a814f 0x171425e80a70aca) (w 0x5141fb861f07aa 0x14ca018c93f0062 0x14cc0cb833f0fea 0x24fc15982930b3a)) (q (w 0x182a018c1510062 0x1c2c29340a78746 0xf5425e84890ab6 0xc40a283f70c3e) (w 0xac438e4031927e 0x23341198930823b 0x1b1c2be815d0562 0x192c2678579094a))) (q (q (w 0x14fc28683d503fa 0x24fc19f856f0ab6 0xc42ce85331276 0x176c497424182a2) (w 0x1a442bc857d0af6 0x187c26784a9094a 0x159429f852707aa 0xc412081450ade)) (q (w 0x167449d893f09a2 0x90624f84ce8063 0xc4190c57f0a7e 0x240c0bd40318b3a) (w 0x6341ea83cd0182 0x103e2e280d504e2 0xf142e18415085d 0x9c40c6840f0716)))) (q (q (q (w 0x3542e281510472 0x24fc1fb84ed07aa 0xf120a8c0310c36 0x5ec1e684150716) (w 0x63405380f9004a 0x171411c84bd04e2 0x24f427683d501aa 0xc430d8151028a)) (q (w 0x546085800c814f 0x1a142be43cd821a 0x14bc2bf86df081f 0xc6018893d014e) (w 0x132a053c07303c1 0x4dc479459d8c3e 0xc6018854f0a66 0x156a2e1c5dd099d))) (q (q (w 0x1efc13840318062 0xa0c11084ec8c17 0x1b7e2f2800c8507 0x245238ec239110a) (w 0x1ede30d89390bca 0xf623dfc16d0e79 0x4bc09584bd0696 0x47605f82b1023a)) (q (w 0xf641b88061012d 0x323fac02b0d8e 0x62404a48c5910a 0x57402a89038056) (w 0x1c7446282b10566 0x57238ec61b0e7a 0x160c15882b30fea 0x1ede25384a30f6e))))))) (q (q (q (q (q (q (w 0x17c1ec8371012d 0x9406888bf01f6 0x1b1c0ae47f580f2 0x1e40bb87e8917f) (w 0x21ba03cc02501a2 0x10c48147e9800e 0xa4414b82b302ba 0x1543a682390e7a)) (q (w 0x21be159880e8e9b 0x18ac481c1910f19 0x24560d3815d0056 0x24be00380090229) (w 0x4b2498c39f0979 0x1ec4418493980c2 0x98446a493b869e 0x24fe162893d85ba))) (q (q (w 0x1b7a3fec4230ff9 0x15e42be87010472 0x1b7e30d84a70946 0x246e2b7891b0a7d) (w 0x4344378055042d 0x250e30d87f5001a 0xa6448d86df0ee5 0x244c28646df8ade)) (q (w 0x1c743db84ce928b 0x15bc3fa800d00ee 0x2494491471d8c36 0x183429382c50c3e) (w 0x14cc01889450e3a 0x15fc36f856f058a 0xbaa36fc3f71236 0x11ac1f483e7061a)))) (q (q (q (w 0xbae2658467098e 0x250c1ad89150099 0x43402a874d023a 0x186c3fa800d00ee) (w 0x16f4293891b07ee 0xc42bf86df027a 0xacc158815c823b 0xfa60d4815c87cf)) (q (w 0x15bc08e849d0ee5 0x153c4798532823b 0x944263461b823a 0xa7c16b844d05d6) (w 0x334476425183fe 0xcc43ad42d784da 0x57416b823b001a 0x13441fe86c90d96))) (q (q (w 0xb5c128857a85af 0x128c2bc857d00f2 0x14cc25684cf094e 0x1e616285c30ade) (w 0x16f2128c055012d 0x153c48d861b00f2 0xea40f14079823a 0x1e41fb411d8502)) (q (w 0xb1449e877280f3 0x231c18183c48503 0x11e414885e5079a 0x134425c819d08f6) (w 0xfa20cec3d50d8e 0x15ec1fe85f50f66 0x108c233844b089a 0x1b1c252857d033a))))) (q (q (q (q (w 0x14fc24f857f07aa 0x15fc1ea86c707ce 0x4f42938773093e 0x1cc32585790502) (w 0x14cc03c83f50aca 0x14cc0ff853f058a 0x223c25e419d8a9e 0x1594039860a8503)) (q (w 0x354162853307ea 0x14cc0ff819d00f2 0xb5e49d8130833b 0x19439187210676) (w 0x23340ae82f3089e 0x1da401386c70ef2 0xbae1fe83f507aa 0x9a13bc2770b81))) (q (q (w 0x15f41fe82eb1252 0x192c2bc8277044e 0x15ec13f80310a7e 0x1594039829f0b76) (w 0x1e40ce810907ea 0xa0a018c2c50a66 0xa0e1628109053e 0xbcc15c81c900a1)) (q (w 0xff40138779119a 0x89c2bc857d0ed2 0x14fc13b80310c96 0x13442dd857b0506) (w 0x14cc1fa856500e6 0x1e4084827f058a 0x14cc0ff819d053e 0x1e626887aa8063)))) (q (q (q (w 0x67648085750aed 0x14f213bc2590979 0xa0e49985710952 0x185c2b884a30b05) (w 0xbae16182da858b 0x4b21d4c8271045 0x21521f3c2b903aa 0xfa626884430392)) (q (w 0x2d624080b50905 0x156a25cc1d70885 0x124425d40318062 0x14635880508a7b) (w 0x5722b8c19b0da9 0x12842a04575838e 0x1c242be4541894a 0xc9c37f45778a7e))) (q (q (w 0x133a30bc5650b7b 0x62420d461b8b72 0x1ac626882e90322 0x1b2612982590905) (w 0x1b56048808d069d 0x141118329006d 0xa8411281f902c2 0xa1c0ef81e30382)) (q (w 0x143419f8101050a 0x15940a3814b0a4e 0xfe431640058336 0xde01882e50d92) (w 0x5720b0c8570ca5 0xdc0b086a30426 0x66c00282e903ea 0x15dc29980310a9e)))))) (q (q (q (q (q (w 0x1c32002c53f0af6 0x1a8c01bc50d0b1a 0x14320fcc0310aca 0xb9c0fa82130e1a) (w 0x204c0fc815d055a 0x142bd85650062 0x143430b857a800b 0xc4002814b03f3)) (q (w 0x88e06a83f6800b 0x182a08ec19b0239 0x1602111c33f0446 0x1cfc2dd42258942) (w 0x1434038811d0532 0xa6419f811c850b 0x47617482e30296 0x131c26784710af9))) (q (q (w 0x94c22684370e62 0x84c172815d0532 0x153c08e814b0d46 0xc42a782850af6) (w 0x14cc00285650af6 0xa6430f8638800b 0x47601886a905c6 0x1a8c109881302b9)) (q (w 0x21d413542858296 0xa1426887110312 0x16f428642a18062 0x1408e82850653) (w 0x18c401885650af6 0x1b24358815c800b 0x424113857d07fa 0x153c039864b0af2)))) (q (q (q (w 0x73c0fa85650a7e 0x1417282e90532 0x47601886630a66 0x11a2142c49f0a25) (w 0x15e4225880d0846 0x57c0b182f5088a 0x7843718325032e 0x163442b86ff03be)) (q (w 0xcfc2b2853f0a1a 0x14268811d0296 0x47601886630a66 0x58e0d4887b11f1) (w 0xb94171814b0432 0x1426886a910ca 0x171208ec11d0062 0x15e424f857f0856))) (q (q (w 0x14fc2c6864b099e 0x474425833f07ee 0x47601886630a66 0x15b209dc13b0a4d) (w 0x94c0ae4219893a 0x4740e783f709da 0x159437f850c886f 0x574310832508d3)) (q (w 0x52c1fb84ed04a6 0x474268843705d2 0x14ca21bc031000a 0xb940a585fd0446) (w 0x47421b82e303ea 0x23bc29342238062 0x8ac0b1815c886f 0xb8c26883f709da))))) (q (q (q (q (w 0x1411186a910ca 0xdba0b1c031023a 0x14342bc82238b1a 0xfdc06a87190aca) (w 0x4742fe81631096 0xa2442e44718062 0x8e40c4840105c6 0x35427682710e32)) (q (w 0x11c41fb815709a2 0xc4002811d02c6 0x14fc37b856e800b 0x141fa8663023b) (w 0x624089826a82c7 0xa6415b810902ba 0x1aa434682e90a9e 0x2432089c849028e))) (q (q (w 0xa8c13c84750442 0xde415082e884f3 0x15bc26882790a9e 0x149c306861f07ea) (w 0x14cc0b182d10226 0x1b1a002c031000a 0x9b2018c4d10eaa 0x734391411390be)) (q (w 0x187c31b41638f32 0xa8610a88f084f3 0x6240c8873d0f19 0x8642b1437982b2) (w 0x11c62fc82428433 0x4ac09883a10185 0x11d60a484f48743 0x18fa27ac2d1099d)))) (q (q (q (w 0x5c33445638542 0x16ee1e8842e8aef 0x4ca305c4bd0976 0x183615b82e303a2) (w 0x11d230bc33d0099 0x20d425d4475856e 0x18fe39382e48c5b 0x1552325c4750292)) (q (w 0x32358c5510936 0x160a364c0d701b2 0x162a2c1c4990936 0x126428946df8942) (w 0x1e1439d85a08dc7 0x1b7c2c245a185fa 0x8ac43445838b06 0xbbc18e87428b0b))) (q (q (w 0x1afc115878d085e 0x159c250856a8dbf 0x1c4617e83c68ad7 0xb8a2c3c2250b0d) (w 0x1c7613586bf0312 0x1cc617e845d0b4d 0x19e600f83b70cf1 0xb8a340c0cd0d01)) (q (w 0x90a39fc91104b2 0x840bd47438dba 0x1d56226821c8e9b 0x1b142f1858502b9) (w 0x1d6e39e816d0472 0x134c2c284170e95 0x1da636282390e7a 0x1dce0b681910835))))))))) (q (q (q (q (q (q (q (q (w 0x323c2c58309e9 0x129c29247ab8366 0xd1446847b78a52 0x1622228c45308a2) (w 0xc6c01947f58936 0x15b218dc0950136 0x2182406c51300e2 0x76446148278326)) (q (w 0x14ae168852a90ab 0x1e62280c1dd0a01 0x434437479988ae 0x58e22b816290c3) (w 0xcaa143c2cb050d 0x118448e432b88b2 0xc6215803090d3 0x22a2433c0ad10cd))) (q (q (w 0xb0445e486f82b2 0x206e22f881a8583 0x1cc240fc4d1103d 0x50c489473187ea) (w 0x22a60a188ce90eb 0x168225ac49b0969 0xb2c3f345a187ea 0x15c616585708fcf)) (q (w 0x142a45ec1cd02b9 0x8644068071093a 0x142c24e85128433 0x230e10088ae901b) (w 0x230c2c448c78ae6 0x86440688c7093a 0x71c0db42198a9a 0x2036226857a8a9b)))) (q (q (q (w 0x13d2461c8e30a9d 0x80438648c7833a 0x15ec0cd86468e1b 0x7743ad854f0d8a) (w 0x1a22323c50d00da 0x191c0a485270546 0x153c362857b0336 0x15f42bc81dd0eb6)) (q (w 0x13d426684a3094e 0x9e42be46478ade 0xde40ae42798afe 0x230c1bcc1cf0556) (w 0xba42b7857d0946 0x1a2632388c705ca 0xb923adc1591205 0x1da443548c78c8e))) (q (q (w 0x234627884d2919f 0x16d435186f90431 0x96446885f88433 0x16d410c815d045e) (w 0x233c0e7864709ea 0x8660ee8689118e 0x86436285b509e9 0x14ca10cc64705d2)) (q (w 0x242c2bf4647841a 0x90c13582af0c3e 0xa640ac853302ce 0x191e10c864705c6) (w 0x7d42bd87550af1 0x1cca344c2e30afe 0x1a24399c17308be 0x86429986470806))))) (q (q (q (q (w 0x1d56165854e8d13 0x231e22d81af0d59 0x86429988390d11 0x21940ce88c28d13) (w 0xb92323c6890c8e 0x1a26174820d10ca 0x110a09dc13b0a19 0x21dc39e48d188b6)) (q (w 0x8e429986650e96 0x173c2a5466589a6 0x864332875491e3 0x20142da84cf0c8e) (w 0x15ea10cc2190a66 0x14ca323c57d113a 0x4e429346658f0a 0xffc2c2874a8f0b))) (q (q (w 0x167c2bf49018472 0x240e168859f8af2 0x1474485c3eb0e09 0x43414c80ff1206) (w 0x228400682e30d42 0x8e44808885119e 0xa3228ec2190cca 0x202413581e5079a)) (q (w 0x84416f814d10e2 0x191a332c873041a 0x1994171857f0532 0x1474344851d0432) (w 0x7a430c874a8c8f 0x191c26982390e7a 0x191e28e883907fe 0x21cc332c16702b9)))) (q (q (q (w 0x354138822b0a3a 0x1d5410c864709da 0x191e0fa821c8a3b 0x15e228ec51d099d) (w 0x15fc28e86898936 0x233e41c85328a3b 0x23f2480c689099d 0x82417148fd82b2)) (q (w 0x126427a490d856e 0x11742d049138afa 0x245648985328b43 0x1ccc22f87731035) (w 0x14743628403122a 0x134c22f8768922b 0x153c421857a8ed3 0x1da429988438a4e))) (q (q (w 0x201428e89150d8a 0xdc2b249158a3a 0x168417281490af6 0x1b143b482af0806) (w 0xde48a851d0432 0x1b1410cc8b90af5 0x5242a7850d0b1a 0xdc29989150a3a)) (q (w 0x5860b0857a806f 0x1b1417481f50df2 0x245401b88ff0a3a 0x1da641f86c8806f) (w 0x15fc28e8805006d 0x1476302869c806f 0x139c270800102c9 0x704125818109b6)))))) (q (q (q (q (q (w 0x22bc2b888ad03c6 0x7b2000c1090336 0x41c1f041658372 0x143403881de8303) (w 0x6165800080e3 0x85417041b980e6 0x9ac0f2828e8383 0x1d446e41e590e2)) (q (w 0x12d621284b48497 0x49e04e81270131 0xa4426dc2370019 0x237611c88ec89c3) (w 0x1dc198845906cd 0x2e40a280f286cf 0x2456110828691ff 0x11b248dc46106d5))) (q (q (w 0x25a258c2dd0962 0x116c125491d805a 0x248e1d181328497 0xe2c17783910fb5) (w 0x1dd602587748723 0x13821c8c3910f99 0x10426a44e18f2a 0x2c442744d58092)) (q (w 0x1f6e30283ee8f2b 0x1b3236bc6d71175 0x9c2366c17708ba 0xe2c32e484f81b2) (w 0x9ba3eac0090faa 0x572137c7d708fe 0x121a2eac5e10baa 0xd3a492c23b070a)))) (q (q (q (w 0x13e42a5492988a6 0xc4e18983069267 0x3249dc1ff03c1 0x7fc23347818f02) (w 0x1d4e3a984bc927b 0xb4a4a1c44d0d71 0x127c2a142d3835a 0x6c00b83c68a87)) (q (w 0x154c348851e928b 0x22cc34749478a96 0x4fc28d49498af6 0x156c0a0851a827f) (w 0x148409c85169297 0x14560a085148273 0xfba28bc5430b11 0x1f6a2a1c2ed05de))) (q (q (w 0x1c8639083fd0692 0x15ea28ec3f90a39 0x1f6e2b283e187c2 0x1dee45d877b0991) (w 0x25362b0849b0ab9 0x238a4a7c3e51291 0x253c390857f0d12 0x254614f855a8d13)) (q (w 0x254e1f287211291 0x254434483e50e29 0x1adc1be86c08e2b 0x198633082e892ab) (w 0x57415b88f905cd 0x24342ed49578cc2 0x140a4acc26b0e3a 0xb2c3f8495b8952))))) (q (q (q (q (w 0x255c094895912bb 0x13444a4844108f6 0x12441a4833d12aa 0x150c25e893105e6) (w 0x1c541f2895307e2 0x126c47147158d12 0x145609e85149263 0x50427c81ff119d)) (q (w 0x253c1ea855b0a36 0x17ca467c7150d12 0x88c2864953806e 0x1432111c2cb0292) (w 0x7d40ae82a106de 0x88c3d682e90ce6 0x15942bc82cb1072 0x233c1f8894f0e42))) (q (q (w 0x9c41d4826c919f 0x253c390844112ba 0xfbc27983490d12 0x233c26883b50a86) (w 0x16021d4c7150732 0x60429345818fea 0x156c09e85268303 0x2e406780f4827b)) (q (w 0x15ec0c0856481eb 0x1a2616e855a8303 0x1af2349c19b0d25 0x4e238ac69b0472) (w 0x14040ef41398a2a 0x1bf41364515867e 0x198e331861a8dfb 0x572377c6ef0a3d)))) (q (q (q (w 0x233e11987f58342 0x48409486a70526 0x1e2639b87888d4f 0xa424a7c5f10641) (w 0x1cf2467c293119e 0x16fc31a495582e6 0x5dc06c866892af 0x1d84023815092b3)) (q (w 0x1a9c173495d8b62 0xdf428e867c8d4f 0xf942a5855309de 0x1a6c37a895c8a3b) (w 0x5443c4495f92b2 0x25544a741518e6e 0x105c39e47378a3a 0xea428e894f09a6))) (q (q (w 0x1e262978320882f 0x5b4334c3bb0cd1 0xacc37a815d091a 0x1e244ac895d0562) (w 0xfc428e8737082e 0x257c3c444178752 0xea428e8737082e 0x19f42bd441787e2)) (q (w 0x10ac3fa81f28a3b 0x5d41e2841f002e 0x22fa39bc45f0606 0x1d8c39b81510566) (w 0xafc34447379232 0x82c0fa87ed0ab6 0x10ac0ae81a103b6 0x17c40a881751116))))))) (q (q (q (q (q (q (w 0x117c0b48614857f 0x6842d882be8c2b 0x1d8c30a815d0566 0xeb41d983490696) (w 0x153c40287370e82 0xc0c0ba8420857f 0x117c417417588be 0x544159815d0d13)) (q (w 0x153c15f87b302ea 0xafe1f884170752 0x1cde2b283f90a39 0x1b4228ec51d0ac9) (w 0x11f425e46d187ca 0x16fc0d388be8ec7 0x1ecc1e682910526 0x1d8c14847898a9e))) (q (q (w 0x1e24359837d0da2 0x1ecc45f46b38a9e 0x1ace2a786b30566 0x255a3b1c86102b9) (w 0x1b4431a4789879a 0x741e2837d08fa 0x153c1818421097a 0x134401887630f12)) (q (w 0x18d62a787b30d66 0x156c28d81410ff1 0x19fa359c3d50a66 0x1acc368c2390dfa) (w 0xafc39b854f0c6a 0xafe1f883a9082e 0x21e4467812105c9 0x16340384417855e)))) (q (q (q (w 0x4840a48293032e 0xb4415782e5055e 0x105c038c5330aca 0xfc41d482bf0a9e) (w 0x152c27785528243 0x16e448f42bf87ca 0xafc0a88885082f 0xffc302869d06fa)) (q (w 0x13be1d483f10242 0x1a6c2dc85df099d 0x4a61ff81290dea 0x13bc29787150c35) (w 0x1a741be82bf0252 0xea409083ff0c0a 0x2054267412987e2 0x54444284ef8b72))) (q (q (w 0x1c542774151855e 0xea415f812902a2 0x181434e837d07e2 0x1fc2094c12107fe) (w 0xafe09081518be2 0x12f4244862f0af5 0x4942f482968a5f 0x1d7411c880912ba)) (q (w 0x19ea2a9c3ff124a 0x19fc2a985e98776 0xea41f8854f057e 0x1a9a15fc12107fe) (w 0x1c415788790bc2 0xea42a787b3057e 0x4a409083ff07e2 0x4861d4854e80e3))))) (q (q (q (q (w 0xb640fa82990d59 0xd2419e85ee8253 0x178415786ac857f 0x12342428233082e) (w 0xafc1f78393073e 0xfc40d7845b0e42 0x1ada15fc12100e2 0x1d2a1ccc3930732)) (q (w 0xa4414b82b1087a 0x1c439086628753 0x1b2433d4417857e 0x16c2222c4450366) (w 0x11141d4843d024a 0xfbc38a8349067a 0x1c842a183f10732 0x12321d4c23900e2))) (q (q (w 0xea21c9c393073e 0xe4c35e848d0bd2 0x105c11c80710e42 0x1ada15fc121057e) (w 0x20543f8439f9232 0x105e03887210753 0x195c06c87ab088d 0x19b21cfc67b073e)) (q (w 0x1b4421e85b1024a 0x150c1f884d3073e 0xe4c1f7833d0692 0x1c415f8721082e) (w 0xafc2688444857f 0xe4c1f78349067a 0x1c620b80710242 0x48629086910abd)))) (q (q (q (w 0x15ea094c12905b9 0x11c2d842bf8652 0xe6441643298ec2 0x162a1c9c0710d6e) (w 0x151a1ccc49f094a 0xe661cc85450932 0x9cc40480d70019 0xe7e455888684e7)) (q (w 0x137a20bc0171125 0xf8a21ec4d1112a 0x7bc299444581fe 0x574156823e888f) (w 0x57224fc2e304a6 0xfac37344df845e 0x150e00c817c8a43 0x15161fa89450f01))) (q (q (w 0x23a22a9c1ff127d 0x15409645e9899a 0x81e10385c68bdf 0x7d42f8c81b0a65) (w 0x12f2302c2db0ff6 0xe541c546359076 0x198e03b83688caf 0x1a4604c805f029d)) (q (w 0x1a9e1fa80d90f25 0xdd2359c07306ad 0x2c06e46b78676 0x1a4404e46d1800e) (w 0x1b9e1fa87108d23 0x3f20c3c187084d 0x1d22213c12d0b1e 0x1dc12846fd868a)))))) (q (q (q (q (q (w 0x1c46005885284a3 0x18409680f1013d 0x1c8616184ce8e2b 0x7c23aec31f0065) (w 0x5a60b4861506be 0x24d21afc2d10c91 0x8dc44b464980ea 0x1e4e20b80dc8f13)) (q (w 0x10823d4c7a91235 0xdfc3f747ab88be 0x86428647f586fa 0xe1e41683868433) (w 0x133a3fcc10907c5 0xb0428d482d894e 0x14b2417c55b0a7e 0x1bc241dc4410676))) (q (q (w 0x59c40f46f18282 0x221e08588ec90a7 0x245a445c4a711c5 0xb14267489389a2) (w 0x9641298484912b 0x13440d284b8912f 0x21e40f282e28973 0x22fe15581e590e6)) (q (w 0x133a467c2af0525 0x2e409648e98b6e 0xab410486ac922f 0x141ed46ad8342) (w 0x219643282e29233 0x231e0eb81d3118d 0x150e0f7854303d9 0x247e16585df0a6d)))) (q (q (q (w 0x1e249ac04b06d5 0x1d410f494587fa 0x6b44a7c83f03e6 0x1e441ff867e92af) (w 0x6b40d7873d02e6 0x1b1c33c861492bf 0x209640688248cf3 0xba24b0c4a511c5)) (q (w 0x15f21bcc2e506f2 0xc7421749638942 0xbc18b809892cb 0x6c444d402f85e6) (w 0xcec395489b8662 0x20a60a288288e57 0x2624b3c10b0255 0x143a4b4c827106e))) (q (q (w 0x133c4b1855d040e 0x25ae46487ed040f 0x25ac4b6c0750019 0x25b40a6496b802e) (w 0x25ac41982af01d6 0x9c400b82990856 0x249a4b5c78d031a 0x15e2493c2af0532)) (q (w 0xb444b7c4cf12c6 0xb8a4b9c53312e3 0x12242608191124e 0x218c0404927897a) (w 0x21cc15681c71102 0x249c431c15d0eca 0x218a493c0170456 0x25ca431c0170456))))) (q (q (q (q (w 0x8e4431886f90de 0x25d44b5887892eb 0x8dc11c892710c6 0x258c26748638456) (w 0x138414c820690f3 0x1fb44648041002e 0x19e411c886300ea 0x73c420420780fa)) (q (w 0x5c22f881b12ae 0xc7414044e18082 0x8e43c6842f05de 0x81c27082818456) (w 0x2462103c86304d2 0x232428a431d876a 0x1344311883a89c3 0x188e21588948a2b))) (q (q (w 0x4fc4a5888105d1 0xb1427a4679826e 0x182630485789083 0x15f42b784a309e9) (w 0x249e0ff8652912b 0x13d44abc4a30af9 0x178445381ea92d7 0x574311878c914f)) (q (w 0x188e11582390eca 0xdfc4ab84770195 0x8842be856f0a36 0x136c06880d90472) (w 0x2640e581b68197 0xdfe19d86fc836f 0x11de3a083d901b9 0x14a428782a910e9)))) (q (q (q (w 0x223a26dc8790aba 0x156a294c90f1246 0x203449e42c38586 0x21f429246fd8ab6) (w 0x25ac292c5730ab2 0xe6c18f83da8ab3 0x65626084bb032a 0xa0218fc56b1195)) (q (w 0x81c30181eb0322 0x9a411582390f1a 0x14cc103c0cb035a 0x4cc00280c28737) (w 0x6442ba887e8ad7 0x43411582390f1a 0x69c0ed45738196 0x57421589708aeb))) (q (q (w 0xd241f885730aea 0x243c25e84770696 0xe6c0658007046e 0xd2e11c822b0f1a) (w 0x12f4077839d0185 0x8dc29481330262 0xf414940ef8456 0xd2c08680ef073b)) (q (w 0x18ac27045298196 0x3fc1f04573832e 0x187c18f85730526 0x14a42698005029e) (w 0x6440c9846305c6 0xe6c0ee80cb0856 0xc7e11c822b0f1a 0x134418283bf0841)))))))) (q (q (q (q (q (q (q (w 0x3fc30f87da8a53 0x3ba2b9c1a70526 0x5742b9810d00b6 0x32c115834b063e) (w 0xed435c84bc81df 0xc7e30f86c507ee 0x64c171809909b5 0x206418f82810322)) (q (w 0x12401d87490896 0x6cc39c82930082 0x8ac11c878d01de 0x3be1cd82d10196) (w 0xc7e3bf86570979 0xab41a5c7130a49 0x1b1c209815d0782 0x130418f82d108c6))) (q (q (w 0x774077861f09a6 0x8e411b822b0736 0x64431182bc89b7 0x1b14140883d02ae) (w 0x3bc18f82d109b6 0x8e411b822b0736 0xcbc3a444db8982 0x100c2948972865f)) (q (w 0x77426d800704d2 0x149611c80cb0736 0x3c28082db0ab5 0xab40e781d5029e) (w 0x14c20086c702ba 0xbbc17883750a4a 0x13440028679111e 0xa6416884bd09b6)))) (q (q (q (w 0x774077828b0512 0x75611c822b0736 0x1b143fd81210aad 0x4f43e181570502) (w 0xbc4176831d0532 0x187c00381d508ee 0x32c1cd81dd01de 0x10ac4b94121846e)) (q (w 0x1e34090867102ba 0x774077828b0512 0x48611c822b0736 0x13d44b187fb0ab9) (w 0x118c1bf837483ab 0x1402a84d3013e 0x75409b86790fda 0x10b421581930322))) (q (q (w 0x484157887f0f1a 0xa2414582990456 0x32c1cd81dd01de 0x1e6c2ab40ef8472) (w 0x1fb408685ee8243 0x1ada0eac137027a 0x21bc0ae42898632 0x9a443188a7055a)) (q (w 0x100a145c22b0472 0xc763eb86550662 0xc7406e80050df1 0xa2c17181910502) (w 0x3bc00382390f1a 0x9a40658863114e 0x372145c2370456 0xd8a1bfc00507ea))))) (q (q (q (q (w 0x21d4287439b868e 0x7fc43644018aba 0x133c4b185870aba 0x14cc115878d0846) (w 0x1abc11c828b1192 0x3bc37c820701de 0x1c077820706fe 0xd2a065c2370196)) (q (w 0x25c04a835b11f2 0x1d8c02b861f029e 0xfd4268842b02ba 0x23240038005104e) (w 0x6cc321805281df 0x3bc420420789a2 0x8e41fa822b0a66 0x2204168862281df))) (q (q (w 0x3be1fa80ef0a66 0x9c40a6818d0ec5 0x187c2ac428b86f2 0x1b742088763040e) (w 0xa2c2998271031a 0x3ba145c00507ea 0x8ac11c828b00ee 0x15c18d40ef8196)) (q (w 0x3bc3c6428b800e 0xa02077c22b0472 0x6b403e864f0c06 0x5cc36e40ef81de) (w 0x8ac11c839f087a 0x32c138431b8196 0xd2c45288fa8697 0x24ea1adc0cb0472)))) (q (q (q (w 0x156c1bfc8c911a6 0x22040a6439f8a66 0xe7c1bc8765000a 0xd6c43080ef02be) (w 0x3be06582710636 0x3218dc4110f19 0x1b7c077827102ee 0x55c11b82390196)) (q (w 0x103c2bf40ef90e6 0x8e429982d101de 0x244c2bf40ef90e6 0x794299439f8472) (w 0xabc13c41e5873e 0x79611c81e50532 0x7921cfc1af11a1 0x1992077c0ef06b6))) (q (q (w 0x219c006440f917e 0xaac2c281b3087b 0x136e207815d0c32 0x1a40cb8941005d) (w 0x1b440a682ed1132 0x123c15783db01ba 0x130425d871d076a 0x6340b681890f1a)) (q (w 0x14cc16884db02b2 0x9b40af86f306f2 0x9ac2f1840f000a 0x179421e402f81de) (w 0x1a607786f304da 0x5740b689030a65 0xbc20780690556 0xbe077826b0bc6)))))) (q (q (q (q (q (w 0x1a6268878700e1 0x2132077c20d10a5 0x207c14c861f0cea 0xaae10482e3121a) (w 0xb2c104881b1201 0xaac2bf802f0a9e 0x110419285208557 0x24c42bf44db89a2)) (q (w 0x96445185791046 0x5742a782530bf2 0x1496155802f01de 0x159425383f50add) (w 0x1566165836f099e 0x8bc45185738af2 0x16160fa85728aeb 0x11429487490805))) (q (q (w 0x105c3c987c707ea 0x424143819703e6 0x88447785271092 0x5cc45187cf10b2) (w 0x84428685750b0a 0x57429282e303ea 0x153c15584d101de 0x18042bc4287805e)) (q (w 0xd5c2328423080e 0x15940378857099e 0xb2c1fb83bf0a1a 0xbc2a782870896) (w 0xa6415a859c80df 0x100c399435785c6 0x228c31a829b045e 0x3403e857302e6)))) (q (q (q (w 0x5742d7868101d6 0xbc2a782ab01de 0x21541a4813281d7 0x37405e80ab08aa) (w 0x65c48a40bd829a 0x5360b888690de6 0x7d416f80eb0179 0xfd4143844b06ae)) (q (w 0x1434084806f029a 0x153c15580ef02ba 0x225c4b7406f805e 0x65c0f780750f22) (w 0x149c14c8101115a 0x524171881b103e 0xb2c268806f0422 0x3bc0ae802f0a9e))) (q (q (w 0x8742bf406f8556 0x9642ff88230af2 0xba417281f50bf2 0x3bc0ae82870896) (w 0x191c2bf40bd8556 0x94c2bc885105c6 0x1bc13687cf04ae 0x112c077815d017a)) (q (w 0x1302037c2ab050e 0x63417682f11232 0x374056826b08aa 0xf6a05ec06f000a) (w 0x12ec3c6848f0e5e 0x2f4138818d0982 0x2f60ae806f000a 0x153c286806d0c65))))) (q (q (q (q (w 0x1e3423d83e90af6 0x9c40af818d0976 0xbc037853304da 0x15e4100855881d7) (w 0x5b4077c54f0a1a 0x3ac06e80ad04d6 0xa840028533017a 0xbc15d878b02ba)) (q (w 0x3ba05ec2e300de 0x2f40b581950856 0x14cc17182bb0542 0x5740378005005e) (w 0x153c2b9850c817b 0x9ac25d847b0ee6 0x6240c882150eb6 0xbc26880bd03ea))) (q (q (w 0x156428640bd82ba 0x153c2bc82a10b1a 0x1b1c0c882e30576 0x57403783b50982) (w 0x22d205ec02f017a 0x153c28681970b1a 0x14cc268845310ba 0xa84075802f00de)) (q (w 0x1e34171847b0576 0x9c40c681890976 0x1bc2fe80bd04da 0x153a05ec15d005e) (w 0x3be01780eb91d6 0x90c23d84c30eed 0x1a3c0f0815f04d6 0x86447c8443064a)))) (q (q (q (w 0x74c0fa82cb09a2 0x14cc2a7806d038e 0x84c286802f00de 0x53605e829905c6) (w 0x656286858d1161 0x15ec1f485f50635 0x7240eb81010592 0x84c23a82e30a4e)) (q (w 0xbc2a78533032a 0x57c03781570d7e 0x534077822104d6 0x187c34740bd817a) (w 0x6e42bd8163064a 0x133c2be849b0af2 0x15942bf854f0d0a 0xc940b1857c81df))) (q (q (w 0x143410c86ff0d0a 0x163442b866b0af2 0x17f42b280ef08ea 0x3be299857f0a9e) (w 0x17f407783f50b85 0xbc2fe84ce81df 0x884475414d80de 0x126c2bc816d04d6)) (q (w 0x8541718299029a 0x3bc0ae857f0a9e 0x1bc01780bd04ba 0x1fcc3fe8218829b) (w 0x15e42be856502da 0x177424d849907ea 0x133c286857f09a2 0x3bc0ae814d0b1a))))))) (q (q (q (q (q (q (w 0x2f42fe825d0a9e 0x3be017806f0a66 0x53630f81810a9d 0x16c411c80470225) (w 0x13e414c851f0ec2 0x135a089c1ff0ff6 0xa9426581c5071e 0x40c08d81190e16)) (q (w 0x6141f5849d0946 0x46631382a905b6 0xc9434d85210a91 0x157a08dc72307fa) (w 0x112c244811b089a 0x46e1f584cb0992 0xff4244862f0abd 0x43c0598795090a))) (q (q (w 0x152411c87610652 0x157408d82990546 0x45c1f581190a72 0x129c4ab84ab1192) (w 0xca408588c4821f 0x45e4ab82b30ec2 0x117c2eb889110bd 0x44e08985328233)) (q (w 0x43c08b89050232 0x255c11c815b0ab6 0x1d841ff8886822f 0xe9c3db82b30eb2) (w 0x43c08b89570472 0x61a08bc4ab0a7e 0x14fa08cc467061a 0x25541ff411b8956)))) (q (q (q (w 0x19fc38b88ec8303 0x5c41e641c58472 0xff42d687970f6e 0x255c11c83a70302) (w 0x1e44247848c8303 0xf3409386a10b52 0x143c2b3818b12ba 0x22143b3826d10d6)) (q (w 0x1edc03680730e7a 0x129c1d383fd0b6a 0x62e03589570472 0x13dc29982990f35) (w 0x14cc0c589570472 0x44a0c0c06b0302 0x22141e687b702e6 0x255c39e8957074e))) (q (q (w 0x257c0f185328227 0x65c39e815f04da 0x7140c081130cda 0x232408b811b0472) (w 0x156c0878957074e 0x44e03e87c6821f 0x15e2087c10f0a9d 0xb3c2674117894e)) (q (w 0x11c30184d48303 0x21dc0ae418b88c2 0x14c410ec16710e6 0x134a121c8c905a2) (w 0x18c4143c46100de 0x792121c2431192 0x9aa065c8c90196 0x23c2065c0cb0486))))) (q (q (q (q (w 0x1bc06585fd0596 0x205446480cb0bfa 0x21cc0b388708197 0x2054065827104da) (w 0xbc01b41e59192 0x2322121c8c9102a 0x1b7a14dc815005e 0xa6c1ad81570df2)) (q (w 0x14c4121826d0a56 0x205406582d103ca 0x17f4143854a8197 0xb2c46488150196) (w 0x79611088ee8197 0x133a121c4890e1d 0x59c0b2429b8196 0xa1c2b2416582ba))) (q (q (w 0xdac19d8368850f 0x8662c68218854b 0xaae0ab82a10575 0x1afc15581950a65) (w 0x57c22e866f0e3a 0x1842155c269003a 0xaac26942df8b1a 0x5c03b87c68557)) (q (w 0xc6e0a48842861b 0xba41a4c1cf02b9 0x1abc18d86a305ca 0x1b44398842e8637) (w 0x12ec0a582ed05e2 0x18d412b82e508ee 0x1f1c18d81590bf2 0xc6e135830d015a)))) (q (q (q (w 0xba423881cf09bd 0xd5e13586a305ca 0x153c14c87e70fa5 0x189426f896e871f) (w 0xb8c04982150426 0xc3418d8357071e 0xc3601b826b0442 0x14342bd819b0b21)) (q (w 0x1abc17181f50a9e 0xe3c29982ab061a 0x14cc155826b0442 0x1a8c12983488557) (w 0x9b2186c2e505d2 0x5242a7852703ca 0x654155826d061a 0x14cc155827102be))) (q (q (w 0x79606582870aca 0x1d5c29e882104d5 0x1d343674287845e 0x8843fa42ab82f6) (w 0x149c30f88ef0d82 0x1eb40a48920861b 0x15bc18682b5856a 0x153c2b288cd07ea)) (q (w 0x7960f2806f01de 0x1c74435875b0501 0x90c411428185c6 0xa64156835b04d6) (w 0x15ec01b86f90502 0x7942b2802f0d5e 0xd6c207826a8487 0xbc01b824310e6)))))) (q (q (q (q (q (w 0xd2c13541e583ca 0xc3600c85768487 0xc6e3c481c910cd 0x2bc18d84e30cfd) (w 0xc6e33d800b0f12 0x3fc14c890b0a45 0x56c11c82b3120a 0x117435f434983ca)) (q (w 0x8e40ab834908c2 0x1f2c278817a8693 0xd2e0ac82590bf2 0xaf21c7c31b0019) (w 0xd240f2838f021a 0xaf611c84d30696 0x4fc16d85910a0d 0xef41b185a90a02))) (q (q (w 0x354476438f81ba 0x118c33f8629071e 0x1a840d683ff0a66 0x65c00680430096) (w 0x79406582bd0cda 0x134c33d82990636 0x1efc0ae42bd8472 0xd2411c834b057a)) (q (w 0x10f215ec88509a6 0x19ec15e8329110a 0xd2621686be857b 0x10f21a5c16b0485) (w 0xc6c269438f8652 0xe9e33185f68637 0x1e7a0e0c14b0381 0x117440b43e988c2)))) (q (q (q (w 0x101e22f87a687d7 0xe7a207c2cb0c65 0x55c145439f918e 0xd5e1bc83568517) (w 0x78a0efc2d103bd 0xb442c841e385a2 0x105e23087a885a3 0xd220c5c0410315)) (q (w 0x1c1d343498852 0x10b60a28714874f 0x1a5a1b7c2cb06dd 0x1334258426f84de) (w 0xb361668640885f 0x4820c5c0070315 0x7f416841218586 0xb4637a84848587))) (q (q (w 0xa8c13c822f0e09 0x187c293854f020e 0xbc077806f056a 0x7d44574037806e) (w 0xf7407f88d6820f 0x16d4267427987c6 0x14342c687e487bb 0x153c445856e887b)) (q (w 0x1d9c23e82690792 0x1b7405e86bf0e9a 0x208c2bc815b02ae 0x137c47d415b806e) (w 0xaea232c0370d7e 0x3418d854f0446 0x1b7405e82e305d2 0x11940ac818902d6))))) (q (q (q (q (w 0x15e401b81e502b6 0x88e0a4843682b7 0xc6e1658673087a 0x9c43e388c109e9) (w 0x14cc2bc815b04d6 0x14340a4835682b7 0x2f4362857b0e1a 0x153c4778527056a)) (q (w 0x79413582430442 0xad60ad8533006e 0x8b42a7831b02b9 0x14cc0f28221046e) (w 0x91c077422d82be 0x23bc2bd84e70d8a 0x5242a785270336 0x7ec23782e910ca))) (q (q (w 0x22540f181f503ee 0x2284039819511aa 0x5dc00680a1045a 0x56c15a815f02da) (w 0x2860f2825d0a66 0x56e050806f1071 0x95c31a89650975 0x1bc402874311fa)) (q (w 0xdc121826b0142 0x178418882e283ef 0xa1c12187e102b6 0x284037880503ee) (w 0x9c4056800d006e 0x1b0c006415b84d6 0x20141ff815b02e2 0x79a0fbc0a100de)))) (q (q (q (w 0x7dc36e882304b2 0x56c050806f100a 0x2840378839006e 0x20e42c6836e8143) (w 0x56e0f2850d0af2 0x15ec1a888b30dc1 0x14342a7885702b6 0x1b420adc1e506a2)) (q (w 0x1cfc3ee84bd076a 0x3bc0378005050e 0x2c003803702b6 0xcfc16f415b8142) (w 0x57c0f283510a66 0x87401b815b0486 0x56e01b815b0486 0x118c35080ff1215))) (q (q (w 0x149c36e835b09a6 0xa040ac81570532 0x1c0f2835102f6 0x52401782430142) (w 0xbe0ad803706f2 0xbc0b3821110c9 0xbe0ad80370486 0x1d7404c85a50bf5)) (q (w 0x7a402b89690982 0x1d0c2ea815d091e 0x1c411816704b2 0xb8c0508075005e) (w 0x844174814b0292 0xaea02bc15b006e 0x15c2fc81eb0346 0x1d417182e90292)))))))))) (q (w 0xbc0ad80a10422 0xd5c110822280af 0x79e2a7803704d6 0x1a940ac81570ac5) (w 0xbc02b81e702f6 0xbe050800702b6 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,34458333921648306532245518),(2,14966702233),(7,515043509127709532471063355532),(19,9187577560622870315190),(23,15436619959),(24,9187519004481060266153),(27,16644579511),(40,601710798849949524908637053062),(41,8781708649255543324826),(52,133605629862103),(55,122608500007087),(56,133605495595214),(60,8670987650768647307402),(80,12953510026),(83,355818458644340774),(90,9003105606937009897652),(93,64383048328715367900954771),(94,1121518915715260596),(101,639039),(111,117659959230615),(112,1121529362552316105),(117,12482740274),(119,122608500007092),(122,65289927079803932852248712),(131,797195961876471822),(135,864756555235934240),(136,12483526811),(137,7637758287066455728262),(139,15436013655),(140,297138254189121474909643866156),(141,12214788183),(142,14362787902),(144,7600923292381770801184),(147,62871116281940435107168392),(148,589315982439034068239185805344),(156,105563586494497),(157,10470162465),(158,12886179873),(159,10201727009),(166,128656686399644),(168,15436611766),(170,32038452888361113923944458),(176,128656686055472),(177,1094503917571096749),(178,589330187723301519778324537516),(180,616566079173786625917641416873),(186,1040455773166362759),(192,966711),(195,36271648864101102483046444),(197,67103279127421206809239691),(202,95667175677990),(206,136355683942519),(219,4746598883509989897574609851596936),(220,34458333921659301984124975),(224,869298093518168209),(226,1094498968627798199),(234,8117432186374928293921),(239,26391433527310),(241,25841342136334),(242,12953509966),(243,869296994946171025),(252,15705161872),(259,1058470172212813963),(267,515041091202301341315915432076),(268,1053937979980472367),(269,105564995960976),(274,1053968764628787306),(275,517946946456313882),(276,36272091640008663909163026),(288,8120680503),(289,136901748514982),(293,1058442681200550027),(294,58830449238063),(296,62871780292669494613074056),(307,36574359754197344811425814),(311,73450766905738507796660374),(313,7932924208295196278922),(315,136903694721205),(316,6936696433976229380170),(317,292766414929133593),(321,126458199982199),(322,1116971880411488272),(324,128107132076235),(325,53199119357152700186869899),(333,966734),(334,8486340029205837258813),(336,106114214764689),(338,8781650092016235233422),(341,589328980125760083290194509991),(350,1094496767792570446),(351,15704653903),(352,35738154885145),(353,35737282363409),(354,133056343752823),(355,102266258841655),(356,481917598876016666),(358,463901001343385614),(360,9150679556779517911218),(361,569514986882342018429739950214),(363,4787193422950786419182440184782988),(373,292766964349526048),(386,71939609680763667063554182),(388,1035947225669755014),(390,1094477526070321287),(393,1049465170840576134),(398,73148535450834849361936523),(399,136905439731858),(400,16644489278),(404,1094478076094898315),(405,8670969627573977489550),(407,8929287110393857392779),(420,9187527997933735002286),(421,1121499123834757255),(425,58829241442374),(426,58829241442318),(431,3154460689),(432,71939720343210412343918790),(433,936862535504150670),(434,136355079921832),(435,8670969628123867521163),(443,14027440272),(445,14295900304),(447,927847080717049894),(451,599232500440079157037668876488),(455,8965964399369407094918),(456,599232500440074650135412490374),(457,69521425977624183921295560),(460,136355683680375),(461,7637875395503328444557),(462,846779544618770571),(463,1058470169796796589),(464,465519862336850895076083253388),(466,73752592532275843088703636),(467,71939277558301698171453579),(468,1884342),(486,102814874558598),(492,136903761952921),(494,136354878636094),(496,128649035112474),(499,4462605538907061055616509398958228),(500,8191286724913870004363),(501,1040445325188653191),(504,1810588),(505,71939277553793147855814795),(512,8486367044206531674159),(515,1044962122311000233),(517,75264635254961033997729862),(519,481917598876090382),(523,70730351734178520023285898),(531,517507299247044817684809220232),(534,4462667441652123926058495919726737),(535,4464648038178196160544),(540,486447588594638895),(542,6420115499432135745574),(546,10402545738),(547,1071953479747092526),(552,1067481765285863566),(564,13825605706),(570,106114483200145),(571,9187455941986816770182),(585,136355885498585),(591,7121262966002171576466),(599,545000983101931577),(601,74960485185552973854310504),(602,66527366414392),(604,8670987650767506497709),(620,213308745809960),(621,8707921672963120128029),(622,3186987),(624,927847086018650154),(626,1040449725315334286),(627,34456378341592113233592338),(628,549710062648836114465542234251),(629,8781442908838840983698),(630,118209782366361),(631,16644882614),(633,121510599155912),(634,966703),(636,35738087718944),(637,58829375660058),(640,105562780344367),(644,79171817168944),(650,8670987650768848928940),(651,1117021362663121002),(654,15705161826),(661,133602676686911),(662,8781713157805590560972),(663,136904902901852),(666,9150422825756194070571),(670,136905507012789),(672,126456051982451),(673,71939572589096243238879400),(674,8523368657784717566090),(678,1053939631262097546),(681,4390680909651254829088),(693,37056693037560736136821593521637179532),(696,58827831918639),(704,1117021365884346474),(705,136355684073591),(710,11678122033),(711,14832836817),(713,16644882537),(714,783720353071489158),(715,851282596369686674),(716,1523739),(717,119311441690777),(719,16644882494),(720,9150675058678522634447),(721,8781623074816718921863),(723,71939277598836844201033870),(724,116562259992721),(725,71334740879533037279838348),(729,292768064398024736),(730,136354878636151),(731,136353804632183),(732,136354878374007),(733,9187528013878935609512),(734,7181295633),(735,1094477525801844870),(736,35738087784496),(738,136904768675993),(739,35738154827808),(740,292766965087731744),(741,1040449725382910154),(742,8781690611216795689130),(743,14899863727),(744,1117005969500332110),(745,963875885588340800),(747,1040432131183337622),(748,136905573982361),(749,1121529912374952103),(750,16644751479),(751,102816552321087),(753,106115422896301),(755,842270997189091467),(756,35967941480513217115717658),(757,842267148361449518),(758,126456051392551),(759,66496823744058005491163275),(760,127005875372078),(761,16644489335),(762,1094504467595583658),(764,103916131229862),(769,1040432130981970062),(770,8523219956523910791200),(771,35737886392352),(772,128658296430691),(773,1121530463070642344),(774,8117436682278578372756),(775,932347939015483531),(776,26391433494542),(777,999917329071677587),(778,1121523314097250473),(779,66800715464475091397607563),(781,136354878373950),(782,71939277598834094817542286),(783,1278045),(784,1071985917487980717),(788,133605831123122),(789,6494024117452704669832),(790,1121523864725569715),(794,1121515066753458342),(795,66528171753532),(796,7181402172),(797,8191291231260732743815),(798,71939720181062681064751242),(799,869289297358094493),(801,1071985919098314891),(802,1071985919098216587),(804,8781492448434943303819),(805,106114147655825),(806,1071960626908471438),(807,932341341543014539),(808,1076474122610204806),(809,7181303856),(810,1040449725315760270),(811,134706416476306),(812,8191291231262544814215),(813,864790646137094288),(814,968389382498336903),(815,121510196502728),(816,1121515067424448672),(819,136355885252797),(820,73450471757835527735664806),(821,66527366348848),(822,1094477526070542490),(825,12953428128),(827,1121530462131003561),(829,133603213631638),(830,7181451343),(831,1094498968359362743),(833,35738087735322),(834,8121114686),(835,1071983718934585510),(836,1121523315976298665),(837,7181451338),(838,106115489833113),(839,6174621755),(840,515041091276092816812334497928),(841,481939041500487727),(842,1067475718978773158),(844,8781650092566124912779),(845,1099011914909311159),(846,1117026313418997970),(847,61057026490673648194666635),(848,8966176068551893532811),(849,106114214789265),(851,972895730905047175),(852,106115422724249),(853,5903647236803349586055),(854,1071962826737049773),(855,15772401871),(856,1117019163908300858),(857,43985767284783),(858,4362559538),(861,13356163207),(862,74962440756647601322213550),(863,1035928531555958952),(866,15772475614),(867,136904701575337),(868,118209782145162),(869,1121529913046130869),(870,1040455772629557383),(872,117657945956491),(873,15435546679),(874,71334740848004539675189385),(875,824241199207899162),(876,75264598393051414915244183),(877,128108541313191),(878,1121529363558727847),(881,1116971880411979792),(882,136905573965977),(883,1040450275608486038),(884,869297544366366874),(885,851278747542053002),(886,1040450275608510671),(887,102265051037754),(888,35737819283481),(889,12282380423),(891,5838979127),(892,15503966415),(893,7181295645),(894,128655746203695),(896,127005875183751),(897,1053937981860438159),(899,8523395679382683172999),(900,7718027319),(904,1071953480082743435),(908,127005875314838),(909,8929224049554385174726),(911,9187550532427432255689),(912,7919378479),(914,8191327264457341984921),(915,869298643475431581),(916,8191322758108935299207),(917,7564079388915934544008),(918,67103316034432798030946439),(920,8523373161384681005198),(922,914333540640178315),(923,15705333966),(925,8929264585249633525961),(926,133603213631654),(930,70428452388232082201436310),(931,75264155666690598900261017),(933,1117026313418735794),(935,134706416558269),(936,7969754636150751019153),(937,9187568546275850387656),(938,1523775),(939,136905506881717),(943,121510263660744),(945,842272097640358027),(946,106115422879917),(948,71939019191277631579668631),(949,1044962122311327951),(950,71939757254709658328088714),(951,932325396946477190),(952,113809252556943),(954,8781650092566125043851),(956,1121529913046393045),(957,8966135483920189710362),(958,8781695141206782566535),(959,133055471313042),(960,8523368657784717525126),(961,1040449725315375251),(962,10469253145),(966,136905439903924),(967,111611974123661),(968,116009685147786),(970,133605830647955),(972,1094503917571096746),(974,292766414526480401),(976,119311374639250),(977,292764215503224857),(978,34457448275268036261675048),(981,1040455772025512102),(983,106115557032093),(984,8117414157133615882380),(985,1121529913046163637),(986,1040428282691272873),(988,544755278406032920444406988938),(989,69823804979453883109982342),(990,7933036814230610911367),(992,8191327264457341853834),(994,864795044317896860),(995,98416425255046),(996,8966135548799832473746),(998,69521425950599287017750662),(999,127005875363990),(1000,71939609680754869359984774),(1002,1089989321216409735),(1003,1040455773166624934),(1004,102816283992218),(1007,136904768397491),(1008,12282093703),(1009,8781695141207319634086),(1011,481918149437308975),(1012,10470252679),(1013,8966189605742276296870),(1014,12886081569),(1015,134154512908402),(1016,15436529726),(1019,35737886384160),(1020,5503533115),(1021,35738154819616),(1023,121510397894802),(1024,71937949244090909535092874),(1025,8781492448434943377550),(1026,15503966383),(1027,601708380518645410685210747014),(1028,968374537145409671),(1029,8670987641421523443850),(1030,1917037),(1031,846779545893945483),(1032,8523395674984100184206),(1033,106115422920864),(1034,1491007),(1036,130307765969102),(1037,127005875372207),(1038,1004399485672153223),(1041,136905574105255),(1042,1053908840170922031),(1043,128103306305670),(1044,65289410557456870878118033),(1045,1004422028345139366),(1046,6912925758),(1047,105565331324988),(1048,111612913737874),(1049,106114617516192),(1050,134704335896755),(1051,128108541386920),(1052,15772401839),(1053,8781713157805590585550),(1055,1071953480082833547),(1058,534853270023877722919169892497),(1059,119311374590104),(1060,106115020071065),(1061,106114214731921),(1063,118209782268039),(1064,1121530459916198038),(1065,1004403334030155945),(1066,1941645),(1067,13825605713),(1069,1053967119656853683),(1070,1071985919098454186),(1071,85772310077578),(1074,106115422879912),(1076,932341341542989959),(1080,842273747646120104),(1082,35738154819601),(1085,914334090999971996),(1089,869298093920854161),(1090,133603213631623),(1092,842273747176317063),(1094,16711819465),(1097,8966176092743834116266),(1101,1058470171138973835),(1102,66528171876412),(1103,1071985919098495146),(1105,127005875388591),(1108,35737886384145),(1109,100617059377302),(1110,32989308600346),(1111,481917598943272974),(1112,26391433494545),(1113,13825302603),(1115,463901001410535438),(1116,481917598943272977),(1117,32989308665882),(1118,130304208887976),(1121,1523830),(1124,1572927),(1125,1572982),(1126,134705141162158),(1127,869297543829495962),(1129,13824811023),(1130,43433930907686),(1132,100616455266439),(1133,837770148085809267),(1134,8966135550998922846354),(1135,8781582520977380950155),(1136,589330188498078278923557355655),(1137,966715),(1138,9187573052624927580329),(1139,35738087784480),(1140,136353804632126),(1142,1094498968627724434),(1143,3959832605),(1145,35738087710752),(1146,58829174169647),(1147,32989308665898),(1151,5792966772361025167496),(1155,1004420376393031823),(1156,35737282330641),(1160,99517682008208),(1163,66496823744058005826723980),(1165,8191286724913870004366),(1166,62871558931738411075223692),(1167,100066296062006),(1170,1094498968694874259),(1171,58829241327663),(1172,70730277951709674915332236),(1173,1049431081818857606),(1174,1491031),(1175,12483518599),(1177,7600896270784342130720),(1178,71939277553793148929556619),(1179,8781474434036165386382),(1180,66498483964537087903039633),(1183,35968458011863079627120672),(1185,16442548316),(1186,73450914551757489147560074),(1187,8634004070284359598138),(1188,128656685629499),(1189,12886147105),(1190,1117019164310954048),(1191,589317493596317651456383828107),(1192,12885401659),(1193,136354341593207),(1195,16241320023),(1196,8966158069546815512711),(1197,819734305005428752),(1198,8965964399369407144070),(1200,7718002743),(1201,16241320039),(1202,128108541452456),(1203,56826413324833400558870668),(1206,788210208870621318),(1207,16242229310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2572718,get4 s2572718 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2572718 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e01b824303cd 0x58405ec0bd0d89 0x7941a881f51222 0x56e02b8037005e) (w 0x58417185f90179 0xd4402b815b0b1a 0x15e01b802f03ca 0xbc02b806f1009)) (q (w 0x7940af843c80af 0x5cc299854f0596 0x792037c02f00ae 0x5cc299815f11aa) (w 0x9da05ec02f00ae 0x1b4436280ef076a 0x52c477822104da 0x2f40fa82e305d2))) (q (q (w 0x1bc32585270a9e 0x15c01b80a102da 0x11cc11440a1805e 0x18e4263810507da) (w 0xa8c16487e7049a 0x149c050880d0af6 0x9742a7806f0c96 0x14cc0b68037095a)) (q (w 0xde017805702e6 0xdc43281f511a9 0x57c0b681730a66 0xbe0f2802f00ae) (w 0x15f44b186090819 0x15e19d8332806f 0x15ea037c0410515 0x15e2050c54f0fce)))) (q (q (q (w 0x118446f4037806e 0x1dec30283fe817b 0x4242ad861f053e 0xbc09e88c90a9e) (w 0x41630f894881df 0x20520adc7850a35 0x1eaa0b0c8c9005e 0x81c40541e582e6)) (q (w 0x7a622a852c83cf 0x7de322889f03dd 0x4e609b812f0271 0x7ee2a786b50ab5) (w 0x454088803b0269 0x88e1f3812e843b 0x153c165802f0641 0x8a4341855a8453))) (q (q (w 0x18a4110854f0212 0x1de419042298ef2 0x18a41148239102a 0x14626880508453) (w 0x8b624084b70789 0x8de20381910f69 0x5741cf8649057d 0x134400281ad046e)) (q (w 0x8f400683f50aca 0x156c13a8128846f 0x1442bd41298d5a 0xbec1ac82f31166) (w 0x14cc3e8807305ea 0x1d8c0d3815b0252 0x159411484d102ba 0x8f4006881507ea))))) (q (q (q (q (w 0x8e429f82370a36 0x15fc2f9826680a3 0x146c06480510062 0x88429f8815046e) (w 0x1d942ad40518472 0x9940f0827503ea 0x14fc28d80730192 0x57c0b7815d0aca)) (q (w 0x14ac00285330842 0x8e402881750606 0x1461fa84d10442 0x134432181a91289) (w 0x159427d857a8193 0x1f6407f80c90253 0x1064210818d02ba 0x144243837d0772))) (q (q (w 0xd3a028c3f509a2 0x13ac10581d306ee 0x4543e881a30076 0x149a01dc92f1062) (w 0xd040d281c90ad6 0x58c449844f09b6 0xec2a781090252 0xfd438f82f304da)) (q (w 0xdf4028822900d2 0x6340ae83850776 0x121c1dc84210832 0x42427d403b89a2) (w 0xee01d874a8193 0x4a630f868f0ddd 0xfc2fa81d70266 0x58c32181ab064a)))) (q (q (q (w 0x10404c815282df 0x20640a68133026a 0x1a41fa81d303b2 0x5320bac02f000a) (w 0x29c499414d87ea 0x11c09b81db03ea 0xfd40ba8133026a 0xbc299855b00d2)) (q (w 0x88a053c14d00b6 0x1fec09b813f00de 0x29c14c81cf00df 0x5bc2ad815f029a) (w 0x3411480c3104e 0x14cc0b6815d02ee 0x10840b9800502c2 0x10641c2823f005e))) (q (q (w 0x14401d837d0772 0x9c2053c4d100d2 0x5be2688421077e 0x5d61d984150981) (w 0x5d40c6c22d0831 0x125c268816f04d2 0x29c240803b0452 0x636268818c82df)) (q (w 0x25120ecc8f70a9d 0x25444a341e1834a 0xb94096861f03b2 0x7b404581970392) (w 0x20c031820b069e 0x1a426886950c7a 0x482031c3f50672 0x73c093836d0d66)))))) (q (q (q (q (q (w 0x4cc0a98299026e 0x534032812d0c1a 0x1429980850066 0x18e03483f500c6) (w 0xb8c019869109c1 0x7240028533010a 0x7841448197038e 0x106c0318163128a)) (q (w 0xbcc0c682f502ea 0x1a74018871f02ba 0x2c3ca80a9015a 0x29c0b787c90012) (w 0x1344028803b0442 0xb32018c22907ea 0x15942bc853f00e6 0x18442a852c8067))) (q (q (w 0x1460cb80328077 0x14fc2a784a911c5 0x6942a140638af2 0x79c031408582ba) (w 0x1344042408b87ea 0x22e018808a810b 0x1102053c95b0a1d 0x2a6268834d0682)) (q (w 0xfd4299803100a1 0x1e4103806280a3 0xfd4018808b00a2 0x6a41a5815c80a3) (w 0x1a6c03c800d0d7a 0x1382045c2070472 0x1914099814f042e 0x6d415c80a90c86)))) (q (q (q (w 0x1a4268851503d2 0x14061802f0a66 0xc402889250116 0x2a60cb83f50452) (w 0x53c176800f09c1 0x454099883b0a5a 0x7240d581cb039a 0x65c0548157038e)) (q (w 0xbc299806909a2 0x249404580050186 0xfd4114803100a2 0x4cc30f84c4801f) (w 0x190c01f844b03ae 0x217403c84490886 0x134400280c3001e 0x2494114806907ea))) (q (q (w 0x59c427400f80a2 0x6940d8815d001a 0x1344262844b0886 0x22e0078051124a) (w 0x22a054c6430229 0x12e415c408b8c3e 0x54c01d8132815b 0x1a4061808b0446)) (q (w 0x134449280a90452 0x3c1fa81e7015a 0x1e201dc051005e 0x5740d2808b83ee) (w 0xec06a80a99156 0xfd42688051001e 0x79c05480b4801f 0x22a01dc4d1000a))))) (q (q (q (q (w 0x22ac0ae405189a2 0x79c05a8051034a 0x122424083f50776 0x8e40194051801e) (w 0x65c29983f5036a 0x2d401781fa8067 0x134442e8033040e 0x14424182210062)) (q (w 0x2d2019c00f0912 0x1c103817b04e2 0x14424083bb0062 0xcc0ab800f0912) (w 0x4cc19281288117 0x6a40e5892f0eda 0x22c03c86eb001a 0xec06180510066))) (q (q (w 0x12041be83bb070a 0x134400784890906 0x3e114806907ea 0x1a7426084230df9) (w 0x5941da83bb0a66 0xbc268873d04e2 0xce114800f02ae 0xee09b821d0271)) (q (w 0x14cc2ad83f506fd 0x1460af8167005e 0xca03cc6690cfd 0xeec34e84c10322) (w 0x9c40288229076a 0xc8c2d5403380a2 0x22e020811480a3 0x171c1f084c308cd)))) (q (q (q (w 0x14cc2b2855b03fe 0x454023808b03e6 0xec268813301fe 0x4543dc403b805e) (w 0x17c02d806502a6 0x1f1c037855a80b7 0x73c0e481ed0a66 0x134402d803b0532)) (q (w 0xbc007806907ea 0x57449280c300f2 0x121c26084230066 0x8a41dd869d076a) (w 0xee13880d901aa 0x19631e81a303e5 0x3c03c803b01dd 0x9a41dd84868077))) (q (q (w 0x3e00780ee80df 0xbc241822103f5 0x11f418983c480f3 0x125c27683d50b8a) (w 0xfd4002817100f2 0xec03780310452 0x88c045864c80f3 0x68c08a40a9826a)) (q (w 0x82c32681ef0266 0x2a40a9896d00b6 0x2a6017805b02e2 0x88c14c81370ff5) (w 0x5ec2ad892f0266 0x57402d80a90a66 0xbc018806909a2 0x30c007803b0066))))))) (q (q (q (q (q (q (w 0x19ec492822900f2 0x192007c03b00de 0xc43f8403389a2 0x1b5a007c00f102a) (w 0x4c409e40318212 0x164c259403b826e 0x167a02dc5b90afe 0xc82032c02f1192)) (q (w 0x19f428b40698472 0x1a2037c4cf0ba2 0x82c0fc406982c2 0x1a41fe860a80f3) (w 0x1472034c00f08f6 0x3c1fc806907ea 0xf54136882e80d3 0x12141838497078a))) (q (q (w 0x217c1c282ed05e2 0x1fa4024800d066a 0xa6415682b30c42 0x13440d483fd051e) (w 0x57403487d907ea 0x1cdc0074069801e 0x1a603480a987ea 0x11a2042c3fd0109)) (q (w 0x15ec45982b71106 0x824042854f020a 0xbc007815d07ea 0x1a4c2bd40ad80d2) (w 0xfe405ac5650a9e 0xff401780628187 0xfd405685330186 0x18a056c069001e)))) (q (q (q (w 0x3be0ae807907fa 0x3be077808503f1 0x14cc03183fd0185 0x3c1fa80ef0187) (w 0x1bc428d40ef80d2 0x82c0428736820b 0xfd400780ef02ba 0x3be14f82c0810b)) (q (w 0x3c1fa80850185 0x7740aa408580d2 0x1b2411080350d7e 0x1b5c45688bb030a) (w 0x9ec14f84f911ce 0x146c21981bd0ab6 0x153c084894b07fe 0x5cc03c87688187))) (q (q (w 0xff405a85330f9e 0xfe41fa84d10186 0x3543e7800480f3 0x1e406a80308187) (w 0x3c0ae80ad010a 0x11ec428403180d2 0x48606a800509da 0x230a018c29f0061)) (q (w 0x1ac44614127929a 0x48409380310273 0x1a405680790186 0xc6007808502ba) (w 0x542034c0cf11fd 0x166c07a407987fa 0x1e603c800e810b 0x2b6464894d099d))))) (q (q (q (q (w 0x14fa061c1ff0ab5 0x156c06180f5820a 0x20aa061c0050a66 0x9aa082c4bd1046) (w 0x41423d826d0db2 0x1940188157001e 0x19600783fd00f2 0x3c032871907fd)) (q (w 0x2d429940798062 0x107c0c8883f0e7a 0x5b403c83bf0d92 0xc41fc83f509a2) (w 0x1e6007806507fe 0x10ac30a83b30981 0x23241fc806e816b 0x1e4007806507ea))) (q (q (w 0x1941ff8031016a 0xc603c80c3001e 0x205405483fd0fe1 0x3e0078031005e) (w 0x232a018c8150641 0x8bc4514065805e 0xeec136406f801e 0x15e403788cd090a)) (q (w 0xc411780650936 0x1d5a032c57f001e 0x3c2488485075a 0x3bc2ad406f80ca) (w 0x524211850880f3 0xb940fa88ef0a4e 0x12ec28d8079093e 0x8d42a7853f0bb2)))) (q (q (q (w 0x884119822f04a6 0x1594032849100de 0x3e007815907ea 0x147a032c0cf016d) (w 0x4ca037c29f0552 0x4ba01cc0390116 0x212409d40a9843a 0x110445e8448816b)) (q (w 0x4dc41987ec816f 0x124436580268187 0x3be0d8894e804f 0xe273800302a9) (w 0x1d12082c0b912cd 0x1c84299412181aa 0x40c084851e824f 0x1ac03984468207))) (q (q (w 0x1141a7412f89a2 0xda402287808293 0x15ba0a6c5a30b96 0x3c403414f92ae) (w 0xa7c28341558012 0x5040874163805e 0x2564380850b09fa 0x141415484ff12ba)) (q (w 0xa64017850702c6 0x596204818682c7 0x5b611d80ab0bad 0xf0a0b7c3fd0f29) (w 0x5d60078381079e 0x24aa0c3c4570fd5 0x11743be418d8326 0x6a6017855a834b)))))) (q (q (q (q (q (w 0x252a0d5c3510535 0x15340db41b1805e 0x6de32c8270836b 0x1fb20dec363003e) (w 0x5c0db41c7805e 0x237416241b7837a 0x6f600483ff099e 0x32c0de81770485)) (q (w 0x221420141bd86a2 0xd4406583dd0d9a 0x67414d41bd837a 0x5dc180818706a2) (w 0x6760bb8243037a 0x2214379822b0db9 0x32c0ce83dd0486 0x164c236419d86a2))) (q (q (w 0x20040ae41bd83fe 0x1fc0b88007033a 0x1bc07541c988c2 0x1e3c1cd806680df) (w 0xae4497806f0742 0x9ac35d81530442 0x6a401781c9126e 0x1c0ce88010012)) (q (w 0x19e230807f02e2 0x5c403387df04d5 0x24c047812a81d7 0x18d43668964811f) (w 0x87c0478363087e 0x1fc0f88869005e 0x1aec2fc815908c2 0x20040b8826b04aa)))) (q (q (q (w 0x5c4230863d125e 0x674003806700fe 0x8840d480eb00de 0x23640b8819d04d6) (w 0x13e42a7406782e2 0x12f41d182f280df 0xa941ec80f9111a 0x19c00280d10556)) (q (w 0x840b581770032 0x282010c8d90026 0xd1c1a281db0532 0x22342d482f30436) (w 0x11640dd8533005e 0x7fc037408f800e 0x14cc0ce81a900df 0x4dc04b81c68143))) (q (q (w 0x4c00c83410142 0x1b74247808f036e 0x5dc411825702ba 0x84068826d0442) (w 0x140ce88d902d6 0x23c0db833700ce 0x95c0ae86dd091e 0x116413688230442)) (q (w 0x23640bb816b0042 0x67400380d1000a 0x23cc2a8401380ce 0x1f52010c56f094e) (w 0x5dc00386c904de 0xdb40ff846c811f 0x14cc178833706c6 0x1c0447087e107b6))))) (q (q (q (q (w 0x694211842908ba 0x1c04781a9033a 0x2861808177030e 0x5dc135847b0979) (w 0x49a050c0a10d9a 0x2842b7895700ce 0x15ba047c08f0352 0x1b6c31640a1822e)) (q (w 0x19741e8827104da 0x1f52075c6a701b2 0xfd435740f981b2 0x3ae04780ea822f) (w 0x3e60ce888501f1 0x3e407580210355 0x2441b44021811e 0x36417f861d0046))) (q (q (w 0x7c403383f50d4e 0x8e230807f02e2 0x6a401180210a65 0x4c1ea86a68043) (w 0xb4a009c0210362 0x132010c00700fa 0x1a6419680590eea 0x56432d402380ee)) (q (w 0x19e2cb82d080b3 0xbca047c29f0bd1 0x12a42bc40d9854a 0x36617e80d881d7) (w 0x3e600786ed0702 0x247a093c22f11d9 0x144a0b5c5df058e 0x1f403a856d0b7a)))) (q (q (q (w 0xffc2c48925001a 0xdf406441778b16 0x1fc39685550ada 0x162c0078177061a) (w 0x14d40fa81ef0b12 0x162445682db032e 0x1fe13f802f0ac2 0x118405180c90ad9)) (q (w 0x14d4124818509ce 0x22ec16d82d90332 0x158412e807f115a 0xba203fc02f1192) (w 0x12c20b40a3831e 0x195407140c99236 0x20fc03e804b02e6 0xd520bbc3eb0016))) (q (q (w 0x11743f1418586da 0x117417e814c831f 0x61e0c3857c833b 0x6520d2c283099d) (w 0x84c17441958bda 0x6de314857c8363 0x174a0aac1550af9 0x58426741bb8352)) (q (w 0x7264838004838f 0x72e107820b02b9 0x17320e6c1610349 0x50427e41d989a2) (w 0x1d434f41418286 0x76e2fa857c8287 0x15f2013c3fd004d 0xff42be41e1845e)))))))) (q (q (q (q (q (q (q (w 0x7a6237849483cf 0x100a0f6c5bf0af9 0x11ec2be41f788de 0x7ee23f857c83f3) (w 0xe2a103c4790af9 0xe042be421788de 0x876237838c8437 0x15f2110c3850af9)) (q (w 0x11bc122422388fa 0x8ae11c857c8453 0x15f2116c48f0af9 0x176c2be422f8476) (w 0x8d633f857c8467 0x1c6a11bc6a10af9 0x11bc39d423988de 0x8f63ab857c8477))) (q (q (w 0x15f2070c46f01c1 0x11bc3a7423f8f66 0x91e23786dc848b 0x15f2126c8850af9) (w 0x1cf42be42538d36 0x95e3e4857c84ab 0x15f2132c6cb0af9 0x1e642be426791da)) (q (w 0x9d6472857c84df 0x168213bc46f0b05 0x11bc1c8427b88de 0xa0e3ca857c8503) (w 0x15f2143c46f0731 0x25642be407180e2 0xa2e194857c8513 0x15f214dc46f0ea5)))) (q (q (q (w 0x11bc1c342a98cda 0xab629e857c8557 0x15f215ac46f12dd 0x11bc24942bb857a) (w 0xafe237878c857b 0x15f2160c46f063d 0x11bc19742c5871e 0xb2e237877e858f)) (q (w 0xc7201bc46f006d 0x11bc32b42cd88de 0x53e237814e85a3 0x15f20b1c1630af9) (w 0x49c2be400f801e 0x5be0b7857c824f 0x15f2033c0670af9 0x5d42be40f981f2))) (q (q (w 0x5b60b6857c82eb 0x15f20e2c1c50af9 0x1bc2ad4027804e 0xb662a084ce85a7) (w 0xb6e3d881150261 0x133a08cc11908d5 0x1a142a342df8942 0xb9622584c685c7)) (q (w 0xb8a17ec0f1012d 0x24407e42e3923e 0xbfe0e782b88123 0x1c2174c13705d1) (w 0x2f2180c5b7050e 0xb3c38441a38346 0xa601480f2859f 0xaea186c76f0fd9))))) (q (q (q (q (w 0xd8a188c351043a 0x156a189c0770b52 0x1164299857b124e 0xd8c1b5891b06da) (w 0x2bc3b883f5005e 0x119c226819e8637 0x154426c840909ba 0x60c0df819f89f2)) (q (w 0x77c267824f006a 0x1fdc3fd80810c22 0x32c03581dd03fe 0x1f4364408186a2) (w 0x252c040855a863b 0xaec06a86a7005e 0x157a040c3f506a2 0xc7e2a485071172))) (q (q (w 0x11b2040c0810a65 0x18440af818f0846 0x1ac040819d06da 0xc7429985010762) (w 0x8e41fa831b005e 0xdec040c3b107ea 0x12f413b418f8636 0x32c267818f033a)) (q (w 0xe5410d83b106a2 0x442040c3f50102 0x4461bd82170576 0xd44088810d033d) (w 0xd4017850107ea 0x21c027804d0282 0x93c0df81970306 0x21d416188b1099e)))) (q (q (q (w 0x19541a880cb00da 0x34017850106da 0x20d201ac1410d4e 0x130436d826b0486) (w 0x9f428984bd111a 0xb7432a803509fa 0x2bc1a880cb0282 0xbc28080d50762)) (q (w 0x152425082ba806b 0xd7c0cd84cf009f 0xd4283855d0abe 0xdac48d84590a66) (w 0xc6c04083630caa 0xfd401783510196 0x20616f82ba806b 0xbc065855d063e))) (q (q (w 0x1ac40cd85808223 0x9ac1498835097a 0x22c4267829902be 0x14120a0c8750586) (w 0x143c04081838ff2 0x12408881410103 0x14cc280800d0096 0x32c230845d08b2)) (q (w 0xc94017837d06a2 0xd4406580808223 0x90c13b4081864a 0x22bc2a841418576) (w 0x5920c7c2250942 0xbcc185846d085e 0x5961b6818f0436 0x5040b283310019)))))) (q (q (q (q (q (w 0x32c45884cf02be 0x22a412783f506a2 0xdb403680870386 0xdf4040887503fa) (w 0x1fe4027408187ea 0x32c040855d099e 0xfd4017837d06a2 0xdec11c404f864a)) (q (w 0xd443fc85490576 0xda4017832506fa 0x1a9c05783f50222 0x3e2040c0350762) (w 0x133a043c2cd0d0e 0x60c15d82c10dc6 0x204043815f1212 0xd44065804f0f02))) (q (q (w 0xbc3f6832506fa 0xd408882a506d2 0xfd405783b10d4e 0x40c0a98278809f) (w 0x206017837d07c6 0x1ac4326826502b9 0x232c04085510942 0x2061be802f0ff2)) (q (w 0x204146864d043d 0x9a41ff864f007e 0x12430181ef03e6 0x44400683310096) (w 0x14cc05783b10d4e 0xc9401780d5009e 0x32027c3f5006a 0x1a9c057804f008a)))) (q (q (q (w 0x1522027c0350762 0x1fe42a840818ff2 0x21c26784a10282 0xfd41be83510196) (w 0xda081c21b0762 0x12fc2bf8579084a 0x9ea01bc15f0db6 0xec40818037097a)) (q (w 0xdcc10d81f7072a 0xc941fa83690b52 0xd4198804f00ee 0x156c4128578806f) (w 0x13e01782c10afe 0x156c28d827d0b65 0xd22081c02f0afe 0x40c25e84c10446))) (q (q (w 0x14cc027821b05e6 0x11744a583510196 0xcb4198803708c2 0x3541d8802f015e) (w 0xec4353800d006a 0x17740d54035815e 0xd4057800d0026 0xdb40de855a806f)) (q (w 0xdac1b1845d097a 0x4b40c580490a66 0x1c18687ed00aa 0x13e017813d026e) (w 0x40e01f80490259 0x1934388884502b9 0xd8c02a80a9025a 0xc343f681d5126e))))) (q (q (q (q (w 0x40c02784d1000a 0xe241cb8395027a 0xbc09b87a10ffe 0xffc093404f800e) (w 0x68c125817702ba 0x134449b8091017a 0xdec368800500fa 0x8741c483970f42)) (q (w 0x24601b8035015e 0x2f613483ff04cd 0x24c41f824b1036 0xe241b1809106f6) (w 0x1f426880af043a 0xdc01a86d1000a 0x180c05e81f28123 0x1f404883310096))) (q (q (w 0xdc36884d1000a 0x2460578035043a 0x193c41b84bf07b9 0xd4406584e90c06) (w 0xe241ca82ef0f42 0x12c05780350122 0x202049c037008a 0x51414c818310ea)) (q (w 0x14cc09481030266 0xc9401f80490126 0x1ffc368802f06fa 0x2441888389072e) (w 0x2060578035006e 0x32c2b7810f099d 0x129c000409386a2 0x6299806d099e)))) (q (q (q (w 0x14cc000879d0abd 0x61a880cb07d2 0x22b425381630a1d 0x14440cd8109099e) (w 0x15bc017825d0002 0xd4406583e90a66 0x117425e83dc8003 0xd44065807706d6)) (q (w 0xbc000809280db 0x20b4200400180da 0x165401c826f0532 0x1b4000845906d6) (w 0x14cc2b78007005e 0x61a880cb07d2 0xe62ae829d0801 0xe422e837b074d))) (q (q (w 0x41f48533094e 0x1ffc1c48397072a 0xc442b780810f42 0x1b44027821d0122) (w 0xbc01b80af006a 0x28403b88108003 0x24404084cf0002 0xd401b83510196)) (q (w 0xd60a285ee8003 0xeac1ca84bd0bb9 0x15bc1be82f50f42 0xef405780c70712) (w 0x11740d240018002 0xd8a01bc3510196 0x61c0d2403986f6 0xbc419b801d009f))))))) (q (q (q (q (q (q (w 0x7c00b80070072 0x2bc10e838901c6 0xe61a880cb0002 0x32c1b5804f066d) (w 0x7c00e800706a2 0xe24178821d002e 0x7e00080af01c6 0x20740e5823d11d1)) (q (w 0xe401b801f000a 0x38c06f87a1043a 0x405783510196 0x4b201bc117003f) (w 0x1a1c06c4039828e 0xec40a687910a8a 0x13e1fa845d077a 0x1c24036c7f90a6d))) (q (q (w 0x2463dd817e8103 0x24401085d904f5 0xdac1928081003a 0x19441b0837b00ee) (w 0x32c3e0801d01b6 0xb44000837d06a2 0xbc401b81f7015e 0xfd41d883bd0472)) (q (w 0x40c09e401d803e 0x15040d54081826e 0x7dc00f801d0fae 0x57200ec001006e) (w 0x21c467818900b2 0x1f4064860f1006 0xfd422e814d021a 0x140c25f828480b3)))) (q (q (q (w 0x2460af84111162 0x140404885e7010d 0x1eec0fd82070dd2 0x11740a680590a66) (w 0x43401a81ab07ea 0x74057800701b6 0x7c1d883bd006e 0x17b445840878002)) (q (w 0x8429980918402 0xd40d58087014e 0x400380db021a 0x2440534087815e) (w 0x32c0108533099e 0x1f1439a409186a2 0xb404b80990296 0x12c01f82f310f6))) (q (q (w 0x16a403b8313065a 0x2660fd82968127 0x3e402583190ed6 0xfd422e814d06d6) (w 0x10c04c87ba817b 0x26605e800700fa 0x117404c804107e5 0xfd404380930122)) (q (w 0xef400e821b0762 0x400380db003e 0xd9420f4087815e 0x534402823d02f2) (w 0x24c0ac809108ba 0x86c00383f5018a 0x4c401e82948123 0x1c0c49a403d821a))))) (q (q (q (q (w 0x7ec01e82b3052e 0xfd422e80590f76 0x29a01ec10d000e 0xabc2ad84cf10ea) (w 0x4c202cc5330532 0xf40108059073a 0xf608683510196 0x24401e85a904a1)) (q (w 0xec404380e501ce 0x7410d8037077a 0x400380db003e 0x247432f403d815e) (w 0x1dc1898055028a 0x16414940878b52 0x6741b180210096 0x4341fa83510196))) (q (q (w 0x841a183ee8043 0x1a1c3af40218436 0x17b41fa845d029a 0x233c280861102be) (w 0x1ac03e80430a66 0x86c08680870042 0x741d8803d07e2 0x1c06d801f077a)) (q (w 0x14ca010c0af0002 0x1fe419283e90432 0xc94189403d87ea 0xdf42a787f9007a) (w 0xdc00e80210436 0xbca010c01f077a 0xc4c196803f123a 0x14ca01ec5a900ee)))) (q (q (q (w 0x3400b8417032a 0xef41fa8001015e 0x86c010804f006e 0x1fa201fc01f003a) (w 0x88c14b828f023e 0x16e425484bd00da 0x186a025c4cf06fa 0x111414b8223097a)) (q (w 0x1cac02587f90aa2 0x18ec0da8325066e 0x32c00880170f7a 0xfd4000837d06a2) (w 0x8402780370762 0x7410d803f0b52 0x84057800d003e 0xd4406587f08003))) (q (q (w 0x169a008c0010dda 0x5e1fa83b7079e 0x1c071802f0021 0xb640334011805e) (w 0xe421382af0b96 0x32c0a3802f0256 0x7602e832d06a2 0x116416c83ff04ad)) (q (w 0x10408680170caa 0x3b42cd832d003a 0x32c00880e907aa 0x36c07183510002) (w 0x1fba008c02f000e 0x1c405485970cce 0xa1c0c0401d805e 0x434017801d05c6)))))) (q (q (q (q (q (w 0x761e783d5028e 0xbc1ea83011185 0x51c09582af0072 0x3a400e859b00ba) (w 0x1c06d80e30762 0x3f200ec011005e 0x51c051401f8146 0x86017800701b6)) (q (w 0x1a3201bc21700e1 0x1c06d80210f5e 0x36c0a380fd005e 0x8600e802f000e) (w 0xa1a01cc1470ce5 0x4c201fc02f0982 0x133a020c05d0c2e 0xbec30d403f807e))) (q (q (w 0x1741bb82f30646 0xfc03881310982 0x7040c8820d02d6 0x38c170803902ba) (w 0x39c00e8011028e 0x36c01080c1017e 0xc82008c02f000e 0x1b4c01786c70eaa)) (q (w 0x1d543d7802f0a7e 0x46008801d055e 0x51c3d78123003d 0x36c00e80110d1a) (w 0xea2008c02f000e 0x2224121401d805e 0x861d78308803f 0x637680010dcd)))) (q (q (q (w 0x226c0ae835d1001 0x9d40f28265016e 0xe60b9845d03ce 0xfe000858f0b95) (w 0x12e252800f0375 0x12e02581a90a71 0xfda027c42b057d 0x9341e64059801e)) (q (w 0xf2417b815480bb 0xe0c05d40678442 0x14fc0b586f680db 0x15bc09b802f1066) (w 0x20a03ec94b001e 0x7c440e81c9061a 0x2942688005107e 0x64c0c880fd01f6))) (q (q (w 0x3c33082330982 0x20e03e813702ae 0xac03d85a90139 0x4dc02c80c3041e) (w 0x1f404183d7000a 0x95405088c280f7 0x1f60c4800f039a 0x1a240fc88a30239)) (q (w 0x5840c884bb00fa 0x13440b4407d801e 0x20c05084ce8107 0x3c0b0800500fa) (w 0x12ac0e3407d80b2 0x21e496856e8107 0x24e0078091805e 0x21a04cc11b0add))))) (q (q (q (q (w 0xb4c29940a3801e 0x3741388167014b 0x24c03d822b045e 0x164009800f00fa) (w 0xa643fd40a78146 0x2ac2ad806f0522 0x9b40b384770a66 0x16400980a704d6)) (q (w 0x211c051809300f6 0x292037c00f00fa 0x8cc0c8825510a6 0x24c03d81570982) (w 0x1be007808700de 0x20b2007c00f0d89 0x124029407b82c2 0x6cc22b826f03ce))) (q (q (w 0x334117826c8093 0x196110806480a7 0x181203ec1610d09 0x58415a409382c2) (w 0x2960b082408147 0x4202ec05d0551 0xdc3ff40118016 0x29e22d80ee806f)) (q (w 0x71a055c45d01b1 0xb3c29f40af84ee 0x2ee24d81c6816f 0x8ac12682c504d9) (w 0x30e2da81c6817b 0x3f2062c14f038d 0x258429f40c787b2 0x32e3e785328193)))) (q (q (q (w 0x6840d6887104e5 0x159206cc1d902e6 0xed431a40db87ea 0x1f3c12188db01bb) (w 0x37e1fa805902e6 0x15fa06ec0dd04e1 0x128424c857901be 0x164167853f01bf)) (q (w 0x236a071c1c707ea 0x14fc308815f01ba 0x12642bf88d3059e 0x1640718533038e) (w 0x38c29981ff07ea 0xb3c29f802f0ab6 0x14ca06ec3f500b2 0x13c06cc0d903fe))) (q (q (w 0x15fc017855b01ba 0x71c250857900fa 0x362027c3f500b2 0x12842bc804f02b2) (w 0x3741fa8059038e 0x14ca027c02f0ab6 0x90c40d815f0c22 0x1f4250857f0af2)) (q (w 0xfd402c804f038e 0x182421d404f81ba 0x7c42bd8173064e 0x4bc2998197035e) (w 0x1344027806b00e6 0x37406d83f500b2 0x13e1fa8059016e 0x184206cc4a509e9))))))))) (q (q (q (q (q (q (q (q (w 0x15fc12180db82be 0x234c06c853f00fa 0x3741fa80590a66 0x71a027c04f03ea) (w 0x13c1fa805901be 0x13e1fa8059016e 0x36610582090fd9 0x3ea06ec0d30d55)) (q (w 0x18dc2bf40df804a 0x84c10a863e81c7 0xab401385ba81cb 0x3941744027847a) (w 0x39609f815b026e 0x34c074c0110019 0x3be09b86a281db 0xa0a07cc6a901c9))) (q (q (w 0x1c4398832b07fe 0x4ac058825b057a 0x2341ea859b0f62 0x33c03480f70112) (w 0x23605f804f0c26 0xcac1ff802104ad 0x13c0388731007a 0x96a010c59b079e)) (q (w 0x2240108229057a 0x3dc079813507aa 0x234006801100aa 0x57401780bf01ba) (w 0x3bc09b80e501f2 0x84c39382e90426 0x6c2008c0ef05d2 0x212c0ae4021826e)))) (q (q (q (w 0x15ea010c0e50042 0x71a044c5270592 0x89c044802712a6 0x149c2a781010546) (w 0x564017853f009e 0x84429980110042 0x4dc010881305d2 0x8607280b50023)) (q (w 0x5e27280170001 0x9e069802902b9 0x4ec07280cf01d1 0x2942bf40298022) (w 0x4dc07b808987aa 0xa4072802f0a7e 0x4ac354892e8053 0x8401382b703a2))) (q (q (w 0xa4008813b026e 0x9c15b82e701ca 0x4dc09d80210052 0x14fa010c01101ca) (w 0x540c64027814a 0x3b402780fb078e 0x2e409b83d50982 0x4409d80e50042)) (q (w 0x15fc01780268023 0x1b12008c011002b 0xd1c04a4021809e 0x444a54029813a) (w 0x34c06f87ec811b 0x2360088137011a 0x18409b87e1012d 0x15fc01387ed027a))))) (q (q (q (q (w 0x1fb42cd802507aa 0x444a5808d0022 0x29600887ec813b 0x4405280251295) (w 0x15e40fa866a804b 0x4dc00d83030052 0xf542bf802506da 0x1fb44a5808d0b36)) (q (w 0x252a00dc011013a 0x29602780110e52 0x12d423682d50ab5 0xf2c1b680b1884a) (w 0x252c04683d50afe 0x10d205ac011013a 0x10c420e83f91166 0xae401481570032))) (q (q (w 0x15ec05f844d05fe 0x85c08a800f025a 0xc5c09e8025026e 0xf3c2d4834707aa) (w 0x2d42bc80070fda 0x294004809d0b1e 0x252c046859b0036 0xa2401340198022)) (q (w 0xf2c1b680b10af2 0x27404683d50afe 0x6600880191296 0x642bc82cb0e0d) (w 0x34c1b680090162 0x2341ea857f0796 0x13c008809d1296 0x85c05e80268033)))) (q (q (q (w 0x2c42bc83030792 0xf2c069836d0012 0xf3c02783d50afe 0x252c046809d0032) (w 0xd1c00c82db0022 0x4f4046858f0b36 0x4dc003809d1296 0x2fc17f40078022)) (q (w 0x2602a80350262 0xd0c1a38917042d 0x2cc10b401985e2 0x842bd40198032) (w 0x15941b682f506a6 0x6e1878007060e 0x252a010c04f0791 0x32a012c0110112))) (q (q (w 0x15ec193844d0872 0x15e4012853f001e 0xf542bf83cb0162 0x8400c80111296) (w 0xf3c09e836d026e 0x66008894b0b36 0x153c00c80d5004d 0xf542bf801b0aca)) (q (w 0xf0200cc0111296 0x1c92010c04f0436 0xb3c0104025809e 0x22642281ca8053) (w 0xc9c0be81db0af5 0x3fc02383e303d6 0x39c1ba812d068a 0x22404a802b005a)))))) (q (q (q (q (q (w 0x15944a5813700ea 0x2263f6813d00aa 0x7fc2e0825f0d69 0x2340448532811b) (w 0x14fc11c8037038e 0x1c006894b004a 0xf041be83c70a9e 0x6c02780110032)) (q (w 0x64012853f0052 0x96008894b0036 0x6401280cf078d 0x444a5804f0036) (w 0x5d200cc0110ab6 0x12a4250853f01aa 0x166c000857911c6 0x1fb42a783710b52))) (q (q (w 0x6600c80111296 0x15fa00dc2210785 0x131a012c5790176 0x14ca014c48b12a2) (w 0x7d40e5806b116e 0x2fc073809f012e 0xd9c297403780aa 0x6a044c3e50fda)) (q (w 0x1c4044800d019e 0x252c1ea8007009e 0x38414d401b8022 0x6c008894b07aa) (w 0xa0406a80b68113 0xbb40168085011b 0x13c00d80890726 0xf543f6813d000e)))) (q (q (q (w 0x6e00881371296 0x226003804f0119 0x184c3e688290555 0x13c04480cf0172) (w 0xf543f6813d000e 0x24e2044c0111296 0x184c1e182f30166 0x23602780cf0172)) (q (w 0xf1c16882f50815 0x256250804f0786 0x1764054825905fd 0x15ec1fd809501ce) (w 0x1541b382510136 0x384046800d061a 0x4f4003804f0112 0x252c1ea85790fda))) (q (q (w 0x9400881370036 0x1b5417940898032 0x4d441881d30182 0xb417f800902ba) (w 0x154128809b0056 0x252c09b800d061a 0x23204ac7ed027a 0x19e02780cf00ce)) (q (w 0xd417f808b0135 0x14fa01ac0550152 0xde09b80d5006e 0x27c04b808b0011) (w 0xdc1e38307062a 0x3404a8055006a 0x6c044823d00ce 0x1fb409e8007009e))))) (q (q (q (q (w 0x644a583d50af2 0x6e0128011026e 0x2e4067813701ed 0xd603e857e804b) (w 0x1c4012803787aa 0x184c179833d007e 0x20a2012c04f0036 0x5b4013406787a6)) (q (w 0xd3c22584390a66 0x5bc2bd8339064e 0x15fc03e85650016 0x4b41ea87830a9e) (w 0xbcc0128061011a 0x33c00c813700ce 0x2e4027801b0c26 0x4409e80110fda))) (q (q (w 0x130409080c8804b 0x153c0278071006a 0x1d1a013c01b0002 0xd400d80b7009e) (w 0x861d2802080cf 0x841798451069d 0x73c0ae825901ee 0x26c137802b005a)) (q (w 0x2a40458047012e 0x6409b812d0102 0x9400680550036 0x443f6813d000e) (w 0x15ea010c067004e 0x10c299826f115e 0x7d40e5806b008a 0x4dc073809f012e)))) (q (q (q (w 0x15400d854f0032 0x1fb40038025001a 0x4f401080bf00ce 0x52404d40478022) (w 0x1d440ae82ff03ae 0x11c1e382fb05e6 0x6c0278019026e 0x1c012800d00aa)) (q (w 0x30405f80270fda 0x11e008813d0042 0x57417981d305ad 0x25c04d802b005a) (w 0x304023803b0116 0x1540138021017e 0x4dc09e87ed001a 0x9400c80070022))) (q (q (w 0x4d404582fc8043 0x1fb409e81370076 0xfc03e8070804f 0x6c00c802709e6) (w 0x1541ea857f07a6 0x4f40038025001a 0x9e00880210fda 0x10b2016c3e50c6d)) (q (w 0x4f409b802d0012 0x41c2bd40098fda 0x24038826f085a 0x10c03a808b0a66) (w 0x64035830d008a 0xf4c179854f0036 0x341ea857f079e 0x1fb409e8007004a))))))) (q (q (q (q (q (q (w 0x9c14c80110042 0x3c0408928805b 0x1fb409e805500e2 0x112c014403f8022) (w 0x2041a740298022 0x11e3f6813d00aa 0xa402381250011 0x26c07881cf007e)) (q (w 0xa6401680ab012e 0xbcc2bf8055004e 0x4f43f6854f001a 0x841e783d307aa) (w 0x4409b804f004a 0x252c00d8019000e 0x2e403240098022 0x1c00681ed0216))) (q (q (w 0x4409e894b0012 0x8dc02483a88033 0x4409e8019021a 0xbec2bc401b8012) (w 0x166c17988b700a2 0x27c1a781f50322 0x14cc02e853f026e 0x754060806b0286)) (q (w 0xacc158815d0056 0x13418680710076 0x154086800b000e 0x252c004813d0032) (w 0x114c0c280110fda 0x1594035801b0af6 0xc34038803b0566 0x4340058007009a)))) (q (q (q (w 0x243f6801900aa 0x4aa005c011027a 0x77a010c0bf0562 0x3042d4856500e6) (w 0x18ac04b81f5084e 0x10c299815d0056 0x840cb81a7035a 0x6408687ed00aa)) (q (w 0x24008894b027a 0x3042134025826e 0xac04b80570b52 0xf417b82f2804f) (w 0x4ac02080710182 0x9c0ae82b30262 0x84012800b008a 0x6408680550036))) (q (q (w 0x4f44a58009026e 0x203a005c0110fda 0xacc082800d021a 0x24003813700be) (w 0x443f6813d1296 0x6e14980088033 0x444a580370015 0x15ec17282c6804b)) (q (w 0x15fa013c48b113a 0x9e0058027097a 0x9a014c0d50ea1 0x9e00582f103d2) (w 0x9140f480c103a9 0x38a016c13d1296 0x4dc0ea80c707ca 0xde3f6894b0056))))) (q (q (q (q (w 0x12b4245823b00b5 0xee008800b009e 0xbcc01d86770afd 0x9c01680370182) (w 0x6c14c80250052 0x840ae800b0fda 0x444a5813d021a 0x2e00c81370012)) (q (w 0x25c0fa836d0ca5 0x6cc021862b0af6 0x840ae802b0016 0x252c0048137021a) (w 0x6400887ed027a 0x57401580688017 0x2c006810b0042 0x252c0048007026e))) (q (q (w 0x6400887ed027a 0x574118806c8017 0x2e4414802b05e6 0x166c042810b019e) (w 0x2c02a8061001a 0x252c09e87ed0032 0x240038011026e 0x260d08532800f)) (q (w 0x15ba005c04f0189 0xa7c0494011809e 0x12c05080198a9e 0x43c008401b809e) (w 0x4408d801b04fe 0x262008c94b038e 0x440e3804f005e 0x5cc0f0826a8023)))) (q (q (q (w 0x13c2ee401b8016 0x44c01940218356 0xe445187cf02ba 0x6c010801300de) (w 0x44002800b02e6 0x15bc03d85508037 0x2844714021809e 0x16400d8021009e)) (q (w 0x13c043401b8016 0x5cc12a401b8036 0x44002892d0016 0x16027856f0036) (w 0x14005c07b0af1 0x15ba002c04f0ade 0x1441c40118106 0x8600286ae8037))) (q (q (w 0x201200bc06b002d 0x9e2998025800a 0x14cc0dc800f0af5 0x15bc12e8405004a) (w 0x15942a7857f093a 0x14362400f8be6 0xd400781c6804b 0xa600286f8801f)) (q (w 0x6c299400f801e 0xae00284d28037 0x4e2016c45f0a65 0x8140014033801e) (w 0x13e43fd82490406 0xa7c47388ad0d6a 0x97421980038212 0x13bc00780350272)))))) (q (q (q (q (q (w 0xa7c03f4037801e 0x12bc47340398b02 0x160401c844d053e 0x3c01981c70212) (w 0x3c0618035006e 0x3c056800f09de 0x3c00380c28067 0x23c0e3400f8066)) (q (w 0x642a785990a7e 0xce06b81548033 0x10cc0e384a10005 0x642bc854f04ba) (w 0x1ad410287a48007 0x22b43fc81990b92 0x22cc14f825d11ce 0x1664001857b0146))) (q (q (w 0x6403180190a9e 0x103c13185708007 0x201429980730af6 0x159400286c5000a) (w 0x254a00cc54f038e 0xbc29f4037800a 0x8b437240198032 0x1437c80188073)) (q (w 0x4600380108033 0x1c062403b8a7e 0x6600c801c807b 0xfe00285cf0a65) (w 0xda2020c0050781 0x1415d4043800a 0x160028022808b 0x14ca011c1710a65)))) (q (q (q (w 0x83c299404782e6 0x12e0ee858c8093 0x14ca026c1dd02f5 0x228c299404f9012) (w 0x156053853280a3 0x15ba02bc0d90a65 0xa9c08c4059800e 0x64007405b889a)) (q (w 0x61ea8000801f 0x146a02fc0190ab5 0x153c00c800100f2 0x15bc0758003001e) (w 0x17c12e892d038e 0xbe417940118022 0x18e008853e80c3 0x17c2a788f3007d))) (q (q (w 0x16e127805a807f 0x16a4021800500c1 0x128c461400588ba 0x162021c03f00b2) (w 0x14c006400b8016 0x3c009803f1296 0x12029c01900c6 0x1fb402980770072)) (q (w 0x64007803f1296 0x1601f80430016 0x1400c80030ab5 0x9c2005c00b0007) (w 0x1fb2007c0d10046 0x216a011c0030032 0x334006815d00aa 0x3c18280570092))))) (q (q (q (q (w 0x11c2f880cb00a2 0x2c0038005005a 0x14fc00c894b0046 0x2a001c0110006) (w 0x23d42a74007804a 0x15ec00180050aca 0x161158003800e 0xa003c0090005)) (q (w 0x8d400140098bc6 0x3e11f80028017 0xa008c2530005 0x95400140198d52) (w 0xb614580028047 0xa01cc2a90005 0x90c001403f808a 0x1160e280028087))) (q (q (w 0xa023c8130005 0x7c00140498bd6 0xe02e8002803f 0xcc00686670059) (w 0x441a881b7009e 0x2bc01f8005008a 0x161d4801b07fe 0x1e003801f0091)) (q (w 0xc07f861f07bd 0xcc1be80070072 0x6c1ff80450016 0x14051803f06a2) (w 0x572002c0270752 0x10a003c2a108ea 0x128427a400b81b6 0x94051400d8aba)))) (q (q (q (w 0x7fc039800a8023 0xbac02d87f68017 0x2c0d4401b83fe 0x155c00d85688017) (w 0x142568405005e 0x4400280b70016 0x894250801a8017 0x12b4005800d038e)) (q (w 0x4400280b7005e 0x36014800b806a 0x10c12381590099 0x2c05b8013000a) (w 0x34057400b801a 0x6c40ae400b8016 0x2e01e800a801b 0x71c00285530a7d))) (q (q (w 0x252c3d180048023 0x4429d85190ab6 0x8a008c55b1296 0x7fc308801382be) (w 0x156c00dc00b000a 0x44005803f00e6 0x1cc00d4011800a 0x6e005803f000a)) (q (w 0x7e29f84ab0e41 0x2c1a8803f01e9 0x44002855b03fe 0x44012801c8023) (w 0x149c00780068047 0x11a434586fb07f2 0x8c2bd800b1166 0x13d2003c5650022)))))))) (q (q (q (q (w 0x1c0028011006e 0x7400840078052 0x9843034007800e 0x42b2400f8c22) (w 0x7fc00f893f0ade 0x1c002855b0e42 0x5a000c53f02a2 0x7fc2e8800f08ba)) (q (w 0x156c0e385b70aa6 0x14fc0028001000e 0x156a000c00109de 0xec000c0010036) (w 0x1400981e2801f 0xc03981970016 0x409e800f007e 0x244000c00b000a))) (q (q (w 0x1a8c023800c8007 0x3600380010296 0x1714211804b08d9 0x7340038857000a) (w 0x22002c001005e 0x104c0ae80410446 0x17142ec823d0d8e 0x4005802b07aa)) (q (w 0x2001c003000e 0x140018009802a 0x1762001c00d0012 0x842bd80071286) (w 0xac22e81cd0006 0x187c0018001005e 0x64000802f0062 0x1000e)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h55 h61 h79 h92 h95 h109 h112 h120 h123 h125 h126 h128 h143
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u64 := (R u63 (R u62 (R u56 Z3266 56) 62) 63)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2572718 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z1192 56),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u1 Z9 1)⟩,⟨(R Z347 u79 79),(R (R Z1469 u61 61) u157 157),(R (R Z2959 u123 123) u125 125),(R Z347 u79 79)⟩,⟨(R u15 Z621 15),Z1791,Z3900,(R u15 Z621 15)⟩,⟨(R u18 Z971 18),Z2093,Z4153,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1235,(R Z2646 u123 123),(R u65 Z130 65)⟩,⟨Z406,Z1506,(R u63 Z3029 63),Z406⟩,⟨Z701,(R u98 Z1841 98),Z3946,Z701⟩,⟨Z1051,(R u98 Z2161 98),Z1051,Z1051⟩⟩,⟨⟨(R u65 Z231 65),(R Z1285 u81 81),(R Z2747 u125 125),(R u65 Z231 65)⟩,⟨Z498,(R u63 Z1560 63),(R (R (R Z3122 u92 92) u123 123) u128 128),Z498⟩,⟨(R u15 Z783 15),(R u98 Z1938 98),Z4044,(R u15 Z783 15)⟩,⟨(R u18 Z1087 18),(R Z2217 u123 123),(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨Z288,Z1350,(R u127 Z2852 127),Z288⟩,⟨(R Z563 u79 79),(R (R Z1653 u92 92) u95 95),Z3500,(R Z563 u79 79)⟩,⟨Z934,Z2005,Z4077,Z934⟩,⟨(R (R Z1154 u55 55) u151 151),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),(R (R Z1154 u55 55) u151 151),(R (R Z1154 u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1210,Z2603,(R u65 Z25 65)⟩,⟨Z385,Z1478,Z2965,Z385⟩,⟨(R u45 (R u15 Z634 15) 45),(R Z1796 u97 97),Z3906,(R u45 (R u15 Z634 15) 45)⟩,⟨(R u82 Z997 82),(R (R Z2112 u97 97) u109 109),Z4160,(R u82 Z997 82)⟩⟩,⟨⟨Z175,(R Z1259 u17 17),Z2681,Z175⟩,⟨(R u65 Z440 65),(R u62 Z1516 62),(R u63 Z3036 63),(R u65 Z440 65)⟩,⟨Z713,Z1868,Z3955,Z713⟩,⟨Z1058,(R (R Z2193 u47 47) u171 171),Z1058,Z1058⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1290 18),(R Z2752 u125 125),(R u65 Z238 65)⟩,⟨(R u15 Z518 15),(R u63 Z1568 63),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),(R u15 Z518 15)⟩,⟨Z817,(R u98 Z1948 98),Z4050,Z817⟩,⟨(R u82 Z1107 82),(R Z2222 u123 123),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1381,(R (R u56 (R Z2882 u55 55) 56) u184 184),(R Z298 u66 66)⟩,⟨Z595,(R (R (R Z1657 u92 92) u95 95) u128 128),Z3561,Z595⟩,⟨Z950,Z2009,Z4109,Z950⟩,⟨Z1168,(R u62 (R u45 Z2337 45) 62),Z1168,Z1168⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1216,Z2624,(R u65 Z116 65)⟩,⟨Z398,(R (R Z1496 u95 95) u125 125),Z2995,Z398⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1827 98),Z3913,(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1009 82),(R u98 Z2145 98),(R u82 Z1009 82),(R u82 Z1009 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1267,(R (R Z2699 u114 114) u120 120),(R Z190 u66 66)⟩,⟨(R u65 Z449 65),Z1532,Z3080,(R u65 Z449 65)⟩,⟨Z721,Z1894,Z4022,Z721⟩,⟨Z1065,Z2200,Z1065,Z1065⟩⟩,⟨⟨Z249,(R u18 Z1303 18),(R (R (R Z2800 u114 114) u120 120) u126 126),Z249⟩,⟨Z546,(R u63 (R u15 Z1573 15) 63),(R u127 Z3260 127),Z546⟩,⟨(R (R Z827 u79 79) u112 112),Z1958,Z4059,(R (R Z827 u79 79) u112 112)⟩,⟨(R u82 Z1114 82),Z2257,(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨Z310,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2914,Z310⟩,⟨Z606,(R u98 Z1739 98),Z3800,Z606⟩,⟨Z960,Z2041,Z4118,Z960⟩,⟨(R Z1180 u95 95),(R (R (R Z2378 u109 109) u112 112) u126 126),(R Z1180 u95 95),(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1231 u120 120),(R Z2641 u123 123),(R u65 Z126 65)⟩,⟨Z402,Z1500,(R u63 Z3019 63),Z402⟩,⟨(R Z694 u142 142),(R u98 Z1837 98),Z3928,(R Z694 u142 142)⟩,⟨Z1032,(R u98 Z2154 98),Z1032,Z1032⟩⟩,⟨⟨(R u65 Z221 65),Z1274,(R (R (R Z2724 u55 55) u61 61) u181 181),(R u65 Z221 65)⟩,⟨Z486,(R Z1548 u126 126),(R (R Z3118 u123 123) u128 128),Z486⟩,⟨(R u15 Z778 15),(R (R Z1904 u97 97) u109 109),Z4035,(R u15 Z778 15)⟩,⟨(R Z1074 u81 81),Z2207,(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨Z277,(R u82 Z1332 82),(R u127 Z2846 127),Z277⟩,⟨Z558,(R (R Z1629 u64 64) u160 160),Z3488,Z558⟩,⟨(R u82 Z907 82),(R (R (R Z1984 u47 47) u55 55) u167 167),Z4068,(R u82 Z907 82)⟩,⟨(R u82 Z1121 82),Z2269,(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z333,Z1404,Z2946,Z333⟩,⟨(R Z615 u92 92),Z1778,Z3866,(R Z615 u92 92)⟩,⟨(R Z964 u81 81),(R (R Z2062 u112 112) u120 120),(R (R Z4135 u48 48) u112 112),(R Z964 u81 81)⟩,⟨Z1188,Z2488,Z1188,Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u56 Z1197 56),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u1 Z12 1)⟩,⟨(R Z348 u79 79),(R (R Z1470 u61 61) u157 157),(R (R Z2960 u123 123) u125 125),(R Z348 u79 79)⟩,⟨(R u45 (R u15 Z622 15) 45),Z1792,Z3901,(R u45 (R u15 Z622 15) 45)⟩,⟨(R u18 Z972 18),Z2094,Z4155,(R u18 Z972 18)⟩⟩,⟨⟨Z139,Z1236,Z2647,Z139⟩,⟨(R u1 Z426 1),(R u62 Z1510 62),(R u63 Z3030 63),(R u1 Z426 1)⟩,⟨Z703,Z1850,Z3949,Z703⟩,⟨Z1052,(R u98 Z2163 98),Z1052,Z1052⟩⟩,⟨⟨(R u65 Z232 65),(R Z1286 u81 81),(R Z2748 u125 125),(R u65 Z232 65)⟩,⟨(R Z509 u66 66),(R u63 Z1562 63),(R u62 Z3197 62),(R Z509 u66 66)⟩,⟨(R u15 Z785 15),(R u98 Z1942 98),Z4045,(R u15 Z785 15)⟩,⟨(R u18 Z1093 18),(R Z2219 u123 123),(R u18 Z1093 18),(R u18 Z1093 18)⟩⟩,⟨⟨Z289,Z1356,(R Z2855 u120 120),Z289⟩,⟨(R Z564 u79 79),(R (R (R Z1654 u92 92) u95 95) u128 128),Z3517,(R Z564 u79 79)⟩,⟨Z935,Z2006,Z4103,Z935⟩,⟨(R (R Z1155 u55 55) u151 151),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),(R (R Z1155 u55 55) u151 151),(R (R Z1155 u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1211,(R (R Z2615 u55 55) u179 179),(R u65 Z28 65)⟩,⟨Z388,Z1479,(R u62 Z2966 62),Z388⟩,⟨Z650,Z1799,Z3907,Z650⟩,⟨(R u82 Z999 82),(R (R Z2115 u97 97) u109 109),Z4165,(R u82 Z999 82)⟩⟩,⟨⟨Z184,Z1262,Z2682,Z184⟩,⟨(R u65 Z443 65),Z1527,(R u63 Z3037 63),(R u65 Z443 65)⟩,⟨Z718,Z1881,Z4017,Z718⟩,⟨Z1059,(R (R Z2196 u47 47) u171 171),Z1059,Z1059⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1293 18),Z2753,(R u65 Z239 65)⟩,⟨(R u15 Z519 15),(R u63 (R u15 Z1569 15) 63),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),(R u15 Z519 15)⟩,⟨Z820,(R u98 Z1949 98),Z4053,Z820⟩,⟨(R u82 Z1108 82),Z2223,(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨Z300,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),Z300⟩,⟨Z598,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3613,Z598⟩,⟨Z951,Z2010,Z4111,Z951⟩,⟨(R Z1176 u95 95),(R u62 (R u45 Z2339 45) 62),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1222,Z2626,(R u65 Z117 65)⟩,⟨Z399,(R (R Z1497 u95 95) u125 125),(R (R Z3012 u114 114) u126 126),Z399⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1828 98),Z3916,(R (R Z668 u79 79) u109 109)⟩,⟨(R u82 Z1012 82),(R u98 Z2148 98),(R u82 Z1012 82),(R u82 Z1012 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1268,Z2700,(R Z191 u66 66)⟩,⟨(R u65 Z450 65),Z1534,(R (R Z3093 u64 64) u188 188),(R u65 Z450 65)⟩,⟨Z722,(R (R Z1899 u97 97) u109 109),(R (R Z4025 u48 48) u112 112),Z722⟩,⟨Z1069,Z2201,Z1069,Z1069⟩⟩,⟨⟨Z261,(R u82 Z1319 82),(R (R (R Z2801 u114 114) u120 120) u126 126),Z261⟩,⟨Z547,Z1606,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z547⟩,⟨(R (R Z828 u79 79) u112 112),(R (R (R Z1979 u47 47) u55 55) u167 167),Z4060,(R (R Z828 u79 79) u112 112)⟩,⟨(R u82 Z1115 82),Z2258,(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1393 u95 95) u123 123),Z2921,(R u15 Z320 15)⟩,⟨(R Z612 u92 92),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3848,(R Z612 u92 92)⟩,⟨Z961,Z2044,Z4119,Z961⟩,⟨(R Z1181 u95 95),(R (R (R Z2379 u109 109) u112 112) u126 126),(R Z1181 u95 95),(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1232 u120 120),(R Z2642 u123 123),(R u65 Z127 65)⟩,⟨Z403,Z1501,(R u63 Z3023 63),Z403⟩,⟨(R Z695 u142 142),(R u98 Z1838 98),(R (R Z3931 u48 48) u112 112),(R Z695 u142 142)⟩,⟨Z1038,(R u98 Z2157 98),Z1038,Z1038⟩⟩,⟨⟨(R u65 Z225 65),Z1277,(R (R (R Z2726 u55 55) u61 61) u181 181),(R u65 Z225 65)⟩,⟨Z489,(R Z1551 u126 126),(R (R (R Z3119 u92 92) u123 123) u128 128),Z489⟩,⟨(R u15 Z779 15),(R u98 Z1932 98),Z4038,(R u15 Z779 15)⟩,⟨(R Z1075 u81 81),Z2209,(R Z1075 u81 81),(R Z1075 u81 81)⟩⟩,⟨⟨Z281,(R Z1337 u92 92),(R u127 Z2847 127),Z281⟩,⟨(R Z559 u79 79),(R (R Z1630 u64 64) u160 160),Z3489,(R Z559 u79 79)⟩,⟨(R u82 Z910 82),Z1986,(R (R Z4070 u48 48) u112 112),(R u82 Z910 82)⟩,⟨Z1126,(R Z2271 u112 112),Z1126,Z1126⟩⟩,⟨⟨Z336,Z1406,Z2947,Z336⟩,⟨(R Z616 u92 92),Z1780,Z3868,(R Z616 u92 92)⟩,⟨(R Z966 u81 81),(R (R Z2063 u112 112) u120 120),(R (R Z4136 u48 48) u112 112),(R Z966 u81 81)⟩,⟨(R u56 Z1189 56),Z2499,(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u56 Z1200 56),Z2594,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z352 u79 79),(R (R Z1471 u61 61) u157 157),(R (R Z2961 u123 123) u125 125),(R Z352 u79 79)⟩,⟨Z624,(R Z1794 u97 97),Z3902,Z624⟩,⟨(R u18 Z981 18),Z2106,Z4156,(R u18 Z981 18)⟩⟩,⟨⟨Z172,Z1247,(R u56 Z2652 56),Z172⟩,⟨(R u65 Z434 65),(R u62 Z1513 62),(R u63 Z3031 63),(R u65 Z434 65)⟩,⟨Z707,Z1852,Z3950,Z707⟩,⟨Z1053,Z2166,Z1053,Z1053⟩⟩,⟨⟨(R u65 Z233 65),(R Z1287 u81 81),(R Z2750 u125 125),(R u65 Z233 65)⟩,⟨(R Z510 u66 66),(R u63 (R u15 Z1563 15) 63),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),(R Z510 u66 66)⟩,⟨Z814,(R u98 Z1943 98),Z4047,Z814⟩,⟨(R u18 Z1095 18),(R Z2220 u123 123),(R u18 Z1095 18),(R u18 Z1095 18)⟩⟩,⟨⟨Z293,(R Z1362 u155 155),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z293⟩,⟨Z592,(R (R (R Z1655 u92 92) u95 95) u128 128),Z3521,Z592⟩,⟨(R Z941 u17 17),Z2007,(R (R Z4105 u48 48) u112 112),(R Z941 u17 17)⟩,⟨Z1156,Z2329,Z1156,Z1156⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1213,(R (R Z2616 u55 55) u179 179),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z391,(R Z1494 u95 95),(R Z2989 u50 50),Z391⟩,⟨Z652,(R u34 Z1811 34),(R (R Z3909 u48 48) u112 112),Z652⟩,⟨(R u82 Z1000 82),(R (R Z2116 u97 97) u109 109),(R u82 Z1000 82),(R u82 Z1000 82)⟩⟩,⟨⟨Z185,Z1264,Z2693,Z185⟩,⟨(R u65 Z446 65),Z1528,Z3071,(R u65 Z446 65)⟩,⟨Z719,Z1882,Z4018,Z719⟩,⟨Z1063,Z2197,Z1063,Z1063⟩⟩,⟨⟨Z244,(R u18 Z1297 18),(R u62 (R u56 Z2755 56) 62),Z244⟩,⟨Z541,(R u63 Z1571 63),(R u63 Z3243 63),Z541⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1950 98),Z4054,(R (R Z825 u79 79) u112 112)⟩,⟨(R u82 Z1109 82),Z2252,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184),(R u15 Z308 15)⟩,⟨Z600,(R u98 Z1735 98),Z3639,Z600⟩,⟨Z952,Z2011,Z4112,Z952⟩,⟨(R Z1177 u95 95),(R u62 Z2348 62),(R Z1177 u95 95),(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1225,Z2630,(R u65 Z118 65)⟩,⟨Z400,(R Z1498 u125 125),(R (R Z3016 u114 114) u126 126),Z400⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1829 98),Z3918,(R (R Z670 u79 79) u109 109)⟩,⟨(R Z1021 u92 92),(R u98 Z2151 98),(R Z1021 u92 92),(R Z1021 u92 92)⟩⟩,⟨⟨Z194,Z1271,(R (R (R Z2721 u55 55) u61 61) u181 181),Z194⟩,⟨(R u65 Z452 65),Z1538,(R (R Z3096 u64 64) u188 188),(R u65 Z452 65)⟩,⟨Z723,(R (R Z1900 u97 97) u109 109),Z4032,Z723⟩,⟨(R Z1070 u81 81),Z2203,(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨Z275,(R u82 Z1322 82),(R (R (R Z2805 u114 114) u120 120) u126 126),Z275⟩,⟨Z548,Z1623,Z3317,Z548⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z1982 u47 47) u55 55) u167 167),Z4063,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1119 82),Z2259,(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨Z329,Z1400,Z2922,Z329⟩,⟨Z613,Z1746,Z3849,Z613⟩,⟨Z962,(R (R Z2058 u112 112) u120 120),Z4121,Z962⟩,⟨Z1182,(R u127 Z2425 127),Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1233 u120 120),(R Z2644 u123 123),(R u65 Z128 65)⟩,⟨Z404,Z1503,(R u63 Z3024 63),Z404⟩,⟨Z698,(R u98 Z1839 98),Z3943,Z698⟩,⟨(R Z1046 u17 17),(R u98 Z2158 98),(R Z1046 u17 17),(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z226 65),Z1280,Z2739,(R u65 Z226 65)⟩,⟨Z491,(R Z1552 u126 126),(R (R (R Z3120 u92 92) u123 123) u128 128),Z491⟩,⟨(R u15 Z780 15),(R u98 Z1936 98),Z4039,(R u15 Z780 15)⟩,⟨Z1076,Z2211,Z1076,Z1076⟩⟩,⟨⟨Z282,Z1341,(R u127 Z2849 127),Z282⟩,⟨(R Z560 u79 79),(R (R Z1631 u64 64) u160 160),Z3491,(R Z560 u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1997,Z4073,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1129,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z1129,Z1129⟩⟩,⟨⟨Z342,Z1413,Z2948,Z342⟩,⟨(R Z617 u92 92),Z1789,Z3895,(R Z617 u92 92)⟩,⟨(R Z967 u81 81),Z2064,(R (R Z4138 u48 48) u112 112),(R Z967 u81 81)⟩,⟨Z1190,Z2525,Z1190,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u56 Z1202 56),Z2602,(R u65 Z24 65)⟩,⟨(R Z377 u136 136),(R (R Z1473 u61 61) u157 157),(R (R Z2964 u123 123) u125 125),(R Z377 u136 136)⟩,⟨(R u45 Z628 45),(R Z1795 u97 97),Z3903,(R u45 Z628 45)⟩,⟨(R u18 Z985 18),(R (R Z2111 u97 97) u109 109),Z4159,(R u18 Z985 18)⟩⟩,⟨⟨Z173,Z1248,(R Z2671 u50 50),Z173⟩,⟨(R u65 Z437 65),(R u62 Z1515 62),(R u63 Z3035 63),(R u65 Z437 65)⟩,⟨Z711,(R u45 Z1866 45),(R (R Z3952 u48 48) u112 112),Z711⟩,⟨Z1057,Z2170,Z1057,Z1057⟩⟩,⟨⟨(R u65 Z237 65),Z1288,(R Z2751 u125 125),(R u65 Z237 65)⟩,⟨Z512,(R u63 Z1566 63),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z512⟩,⟨Z815,(R u98 Z1944 98),Z4048,Z815⟩,⟨(R u82 Z1103 82),(R Z2221 u123 123),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1364 u155 155),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),(R Z296 u66 66)⟩,⟨Z593,(R (R Z1656 u95 95) u128 128),Z3553,Z593⟩,⟨Z948,Z2008,Z4108,Z948⟩,⟨Z1162,(R u62 (R u45 Z2335 45) 62),Z1162,Z1162⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1214,Z2623,(R u65 Z115 65)⟩,⟨Z395,(R (R Z1495 u95 95) u125 125),Z2994,Z395⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1826 98),Z3912,(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1008 82),(R u34 Z2137 34),(R u82 Z1008 82),(R u82 Z1008 82)⟩⟩,⟨⟨Z186,Z1265,(R (R Z2696 u114 114) u120 120),Z186⟩,⟨(R u65 Z447 65),Z1529,Z3075,(R u65 Z447 65)⟩,⟨Z720,Z1888,Z4019,Z720⟩,⟨Z1064,Z2198,Z1064,Z1064⟩⟩,⟨⟨Z247,(R u18 Z1299 18),Z2789,Z247⟩,⟨Z542,(R u63 (R u15 Z1572 15) 63),(R (R (R u63 (R (R (R Z3247 u47 47) u55 55) u61 61) 63) u64 64) u191 191),Z542⟩,⟨(R (R Z826 u79 79) u112 112),Z1955,(R (R Z4056 u48 48) u112 112),(R (R Z826 u79 79) u112 112)⟩,⟨(R u82 Z1113 82),Z2253,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1391 u92 92) u123 123),Z2912,(R u15 Z309 15)⟩,⟨Z604,(R u98 Z1736 98),Z3756,Z604⟩,⟨Z953,(R u56 Z2021 56),(R (R Z4115 u48 48) u112 112),Z953⟩,⟨(R Z1179 u95 95),(R (R (R Z2376 u109 109) u112 112) u126 126),(R Z1179 u95 95),(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1230 u120 120),Z2633,(R u65 Z125 65)⟩,⟨Z401,(R (R Z1499 u95 95) u125 125),(R (R Z3017 u114 114) u126 126),Z401⟩,⟨Z671,(R u98 Z1836 98),Z3925,Z671⟩,⟨Z1023,(R u98 Z2152 98),Z1023,Z1023⟩⟩,⟨⟨(R Z218 u133 133),Z1273,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z218 u133 133)⟩,⟨Z455,Z1540,Z3111,Z455⟩,⟨Z777,(R (R Z1903 u97 97) u109 109),Z4034,Z777⟩,⟨(R Z1072 u81 81),Z2205,(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨Z276,(R u82 Z1323 82),(R u127 Z2843 127),Z276⟩,⟨Z554,(R (R Z1628 u64 64) u160 160),Z3328,Z554⟩,⟨(R u82 Z906 82),(R (R (R Z1983 u47 47) u55 55) u167 167),Z4067,(R u82 Z906 82)⟩,⟨(R u82 Z1120 82),Z2265,(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z330,Z1401,(R (R Z2935 u61 61) u185 185),Z330⟩,⟨(R Z614 u92 92),Z1777,Z3854,(R Z614 u92 92)⟩,⟨Z963,(R (R Z2061 u112 112) u120 120),Z4122,Z963⟩,⟨(R u56 Z1186 56),(R (R (R Z2430 u79 79) u109 109) u112 112),(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1234 u120 120),(R Z2645 u123 123),(R u65 Z129 65)⟩,⟨Z405,(R u62 Z1504 62),(R u63 Z3025 63),Z405⟩,⟨Z700,(R u98 Z1840 98),Z3945,Z700⟩,⟨(R Z1048 u17 17),(R u98 Z2160 98),(R Z1048 u17 17),(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1282 u81 81),Z2745,(R u65 Z227 65)⟩,⟨Z497,(R u63 Z1557 63),(R (R Z3121 u92 92) u123 123),Z497⟩,⟨(R u15 Z782 15),(R u98 Z1937 98),(R (R Z4041 u48 48) u112 112),(R u15 Z782 15)⟩,⟨(R u18 Z1081 18),Z2214,(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨Z287,Z1345,(R u127 Z2850 127),Z287⟩,⟨(R Z561 u79 79),Z1646,Z3496,(R Z561 u79 79)⟩,⟨Z917,Z2002,Z4074,Z917⟩,⟨(R (R Z1153 u55 55) u151 151),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),(R (R Z1153 u55 55) u151 151),(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨Z345,Z1447,Z2958,Z345⟩,⟨Z618,Z1790,Z3896,Z618⟩,⟨(R Z969 u81 81),(R u45 Z2076 45),(R (R Z4139 u48 48) u112 112),(R Z969 u81 81)⟩,⟨(R u56 Z1191 56),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
