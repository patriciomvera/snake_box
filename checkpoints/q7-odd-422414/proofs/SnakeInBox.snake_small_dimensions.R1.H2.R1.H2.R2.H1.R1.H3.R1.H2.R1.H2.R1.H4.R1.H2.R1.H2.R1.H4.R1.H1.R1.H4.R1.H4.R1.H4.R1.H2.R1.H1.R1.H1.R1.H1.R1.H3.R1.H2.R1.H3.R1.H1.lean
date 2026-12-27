import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2523274 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126456320278586) (lf 90119) (lf 90119)) (lf 1053937981860438154) (lf 63228026200147) (lf 134706483601589)) (node (lf 96216999387275) (lf 133602945163411) (lf 66526963769369) (lf 3252619)) (node (lf 12282159251) (lf 11584834534455804051498) (lf 139103053717661) (lf 3473751)) (node (lf 1843353) (lf 7047159881) (lf 130307900334251) (lf 3383707))) (node (node (node (lf 13355835527) (lf 117661569302606) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 1089988771796639890) (lf 13872528070709319761976)) (node (lf 1140973581) (lf 12416622741) (lf 136904298930329) (lf 3244315)) (node (lf 14563877015) (lf 68723570860077) (lf 15101305049) (lf 3342691)) (node (lf 56628540203047) (lf 12175328513094859710474) (lf 13429734148749316948012) (lf 128652524994576))) (node (node (node (lf 5033385995) (lf 123159932829786) (lf 5033385995) (lf 5033385995)) (lf 26941189365777) (lf 16443416725) (lf 1990843)) (node (lf 10403094675) (lf 101717107957927) (lf 14832853195) (lf 3359031)) (node (lf 10404224881745549475850) (lf 1432179320012849198) (lf 127558852821190) (lf 3178861)) (node (lf 7046766631) (lf 7315497035) (lf 132507057856689) (lf 133051108442136))) (node (node (node (lf 95118293049483) (lf 136354877866086) (lf 95118293049483) (lf 95118293049483)) (lf 63225610018867) (lf 118761685926086) (lf 139104664527069)) (node (lf 954862087519273109) (lf 11511308765289616048152) (lf 68725987057741) (lf 3227973)) (node (lf 51131384569877) (lf 127008023060679) (lf 132506789404841) (lf 3309941)) (node (lf 58827026571307) (lf 113813011087502) (lf 16443662547) (lf 1490998)))) (node (node (node (node (lf 1204363) (lf 136351925076026) (lf 1204363) (lf 1204363)) (lf 7315234859) (lf 63227757748243) (lf 1135043461982863572)) (node (lf 11745239183) (lf 1089973376486105234) (lf 119311441764505) (lf 3416479)) (node (lf 14429642887) (lf 12685107379) (lf 9298167940976811278492) (lf 3359067)) (node (lf 15100780689) (lf 15638143177) (lf 15772442795) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 128656685744206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11142112670088899641358) (lf 6241820755) (lf 136904835801273)) (node (lf 97316511015053) (lf 16443154581) (lf 9150593986187708924056) (lf 3260709)) (node (lf 14563877001) (lf 103916399665309) (lf 194620672491619) (lf 3457383)) (node (lf 127005338443943) (lf 129207314784459) (lf 132507057873069) (lf 138548129792016))) (node (node (node (lf 13624254603) (lf 133055537627226) (lf 13624254603) (lf 13624254603)) (lf 132503030849709) (lf 52232775720983) (lf 1135040162709586106)) (node (lf 12013723795) (lf 828762948696850582) (lf 14698569883) (lf 3506487)) (node (lf 12550643867) (lf 1745101) (lf 127008761233574) (lf 3285391)) (node (lf 11879653543) (lf 15906480331) (lf 16175169712) (lf 1277980))) (node (node (node (lf 774704907479523466) (lf 138554169589866) (lf 774704907479523466) (lf 774704907479523466)) (lf 63225878470707) (lf 1777753) (lf 1056831)) (node (lf 30238247673863) (lf 136901614297257) (lf 123709890978005) (lf 3162443)) (node (lf 10478164998020038606860) (lf 127007486173319) (lf 136905372803241) (lf 3408249)) (node (lf 58827026554891) (lf 5302198289) (lf 1099011914909499570) (lf 123157516910646)))) (node (node (node (node (lf 2617434119) (lf 1785946) (lf 2617434119) (lf 2617434119)) (lf 11879686315) (lf 120410953392339) (lf 2039929)) (node (lf 13892706443) (lf 4094107701) (lf 136903762043081) (lf 3547567)) (node (lf 1253401) (lf 12550824107) (lf 6510338127) (lf 3490139)) (node (lf 1482921) (lf 1663051) (lf 1941613) (lf 100065222246416))) (node (node (node (lf 756688309946753158) (lf 138552290541646) (lf 756688309946753158) (lf 756688309946753158)) (lf 97318524477583) (lf 14832804051) (lf 136904768684216)) (node (lf 11879456905) (lf 31339772796951) (lf 50033349713947) (lf 3408175)) (node (lf 1269787) (lf 139100905906333) (lf 1892455) (lf 3309929)) (node (lf 127005875364007) (lf 129206509461643) (lf 1135039063399415980) (lf 1245208))) (node (node (node (lf 11476885643) (lf 128657893703776) (lf 11476885643) (lf 11476885643)) (lf 132503030833297) (lf 12617996333166656897046) (lf 14020102025498824900700)) (node (lf 14161436819) (lf 100617260679318) (lf 53332555817045) (lf 3391803)) (node (lf 14698111123) (lf 56630151028807) (lf 66527500755017) (lf 3359091)) (node (lf 12416589993) (lf 1062970472097464460) (lf 64329148555315) (lf 123155772080156))) (node (node (node (lf 1171471) (lf 136355683172466) (lf 1171471) (lf 1171471)) (lf 11289920813158069854226) (lf 66526963769431) (lf 8658067569)) (node (lf 47832446984199) (lf 833265998702641304) (lf 139103053766869) (lf 3440975)) (node (lf 1269911) (lf 1035941177416278150) (lf 1925227) (lf 3539321)) (node (lf 129204361732267) (lf 6510190609) (lf 66528306159669) (lf 133053121708086)))) (node (node (node (node (lf 11208302727) (lf 1966192) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 120410953375891) (lf 13872528070710125199448)) (node (lf 113811198697607) (lf 12685058227) (lf 123709622493337) (lf 3522835)) (node (lf 10330573028832560988180) (lf 1548349) (lf 1843297) (lf 3408225)) (node (lf 30239724216359) (lf 50033081278475) (lf 68726792478797) (lf 117657408552976))) (node (node (node (lf 1138699) (lf 128657222615126) (lf 1138699) (lf 1138699)) (lf 96768768688270) (lf 16443449557) (lf 2072795)) (node (lf 5570224147) (lf 11437260579666835947542) (lf 12765570287405265141786) (lf 3211569)) (node (lf 50029725442059) (lf 1135011022027194524) (lf 1612345848116297766) (lf 3441003)) (node (lf 1035923583082487942) (lf 1053962173263995018) (lf 7584194665) (lf 123155503644696))) (node (node (node (lf 1155085) (lf 138553498501216) (lf 1155085) (lf 1155085)) (lf 1080961229026295952) (lf 119311441748167) (lf 16980549869)) (node (lf 99516339658901) (lf 31339772715033) (lf 51133398294557) (lf 3162431)) (node (lf 8043618171440365453450) (lf 56630687883271) (lf 13282160193960348811304) (lf 3506547)) (node (lf 15637881001) (lf 13893189830) (lf 1666395641519816754) (lf 136349911810076))) (node (node (lf 43433863553039) (lf 102816485367955) (lf 66526963769429) (lf 8657969249)) (node (lf 10268893319) (lf 1116994424494424216) (lf 123709890928797) (lf 3162451)) (node (lf 1286297) (lf 598087) (lf 1630362445917470794) (lf 3391869)) (node (lf 129205167055019) (lf 7584096273) (lf 13724936103172250435636) (lf 113262180548666))))) (node (node (node (node (node (lf 141838208024582) (lf 128655343566906) (lf 141838208024582) (lf 141838208024582)) (lf 1053944578930204810) (lf 63227623530515) (lf 139104933028053)) (node (lf 113809185431691) (lf 133603213598867) (lf 103972048137830297449857048) (lf 3293443)) (node (lf 14429642899) (lf 11584834534455804051482) (lf 139103053652125) (lf 3490135)) (node (lf 1843345) (lf 14564270279) (lf 15906726091) (lf 3408255))) (node (node (node (lf 11208417415) (lf 119860592590926) (lf 11208417415) (lf 11208417415)) (lf 11142112670088899674150) (lf 1089990970819895442) (lf 136905641238745)) (node (lf 3288473615) (lf 16443187381) (lf 136903761928345) (lf 3522845)) (node (lf 12416393365) (lf 68723570860061) (lf 15101296856) (lf 3359079)) (node (lf 56628003266567) (lf 120410416455883) (lf 13429788193594314162220) (lf 131951059927056))) (node (node (node (lf 9597722763) (lf 126458467762266) (lf 9597722763) (lf 9597722763)) (lf 62125695688721) (lf 9003002018649834406036) (lf 1925339)) (node (lf 12013707411) (lf 101717107957911) (lf 14832853147) (lf 3408183)) (node (lf 10404368996933625331722) (lf 178126521466952) (lf 127558852821158) (lf 3244397)) (node (lf 3825606697) (lf 761933) (lf 16175169768) (lf 136349643374616))) (node (node (node (lf 112711552835723) (lf 138553901154406) (lf 112711552835723) (lf 112711552835723)) (lf 63225878454323) (lf 118761685926038) (lf 139104664395965)) (node (lf 1237015) (lf 101717107974297) (lf 68725987057693) (lf 3293509)) (node (lf 51131384569869) (lf 118210990497927) (lf 136904835915977) (lf 3342709)) (node (lf 58827831877675) (lf 6510207053) (lf 16443662515) (lf 113261912113206)))) (node (node (node (node (lf 9799024774) (lf 138550948364346) (lf 9799024774) (lf 9799024774)) (lf 4094042157) (lf 63228026183699) (lf 1117027414004367540)) (node (lf 13892722831) (lf 1482805) (lf 123709622509769) (lf 3449251)) (node (lf 14429905047) (lf 12685107371) (lf 9298154428528259072156) (lf 3391835)) (node (lf 123155772539024) (lf 14564270217) (lf 129207851638955) (lf 3539327))) (node (node (node (lf 13745036271623) (lf 131955220676686) (lf 13745036271623) (lf 13745036271623)) (lf 11142112669538808283150) (lf 7852433491) (lf 136905574121688)) (node (lf 9731956873) (lf 9002857885867424759956) (lf 1794139) (lf 3309861)) (node (lf 14564139161) (lf 103916399599773) (lf 15705358563) (lf 3506535)) (node (lf 100616656707719) (lf 120410282221707) (lf 139104396091597) (lf 85772107743256))) (node (node (node (lf 10403045515) (lf 136354072559706) (lf 10403045515) (lf 10403045515)) (lf 97318524493969) (lf 52232641470535) (lf 2072701)) (node (lf 14161207443) (lf 101167352135846) (lf 14698504347) (lf 3522871)) (node (lf 14698127515) (lf 14228750536) (lf 1908841) (lf 3375473)) (node (lf 12416524455) (lf 13758980237) (lf 16175136944) (lf 113260167282716))) (node (node (node (lf 918828891648401546) (lf 133057014022256) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225610002451) (lf 53332287348821) (lf 778303)) (node (lf 47830433718279) (lf 136901614297241) (lf 123709890977997) (lf 3244363)) (node (lf 10537361549) (lf 127008023044231) (lf 1080992019110232232) (lf 3424633)) (node (lf 58827831861259) (lf 7584096335) (lf 2007157) (lf 126456051843126)))) (node (node (node (node (lf 4764917767) (lf 1835104) (lf 4764917767) (lf 4764917767)) (lf 12684992683) (lf 133605092925651) (lf 66528306077785)) (node (lf 113811198697611) (lf 7852204085) (lf 119311441666201) (lf 3383707)) (node (lf 48929945346069) (lf 12550824091) (lf 6376087639) (lf 3539291)) (node (lf 1482925) (lf 50033081294923) (lf 68727060930667) (lf 102264245534736))) (node (node (node (lf 900812294115631238) (lf 119861129461846) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218744414351) (lf 16443416787) (lf 1121530463204868280)) (node (lf 792713258540826760) (lf 30239992635415) (lf 12765570287955625001034) (lf 3440943)) (node (lf 32437539397651) (lf 1135011022429913260) (lf 57731273482311) (lf 3342697)) (node (lf 127005338427527) (lf 1053962173398221003) (lf 1080994218401956012) (lf 113259898847256))) (node (node (node (lf 13624369291) (lf 131956428636256) (lf 13624369291) (lf 13624369291)) (lf 132503030800529) (lf 12617969311018801217558) (lf 14020102025498824900668)) (node (lf 7748434236364146507923) (lf 1515577) (lf 53332555817037) (lf 3473723)) (node (lf 12550627467) (lf 56630687899719) (lf 66527500754985) (lf 3391859)) (node (lf 11879653513) (lf 1695823) (lf 64329148424243) (lf 126454307012636))) (node (node (node (lf 25839664226315) (lf 138554706460786) (lf 25839664226315) (lf 25839664226315)) (lf 102816619602099) (lf 53332287348761) (lf 8658067553)) (node (lf 10268893331) (lf 1116994424628740264) (lf 139103053766861) (lf 3457359)) (node (lf 1269903) (lf 1035945575462789254) (lf 59930565173323) (lf 3187075)) (node (lf 102815948431499) (lf 7583932433) (lf 68727329415221) (lf 136351656640566)))) (node (node (node (node (lf 13355786375) (lf 1982578) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 133605092909203) (lf 13872528070710125199416)) (node (lf 13892968591) (lf 12148170901) (lf 136903762026649) (lf 3490073)) (node (lf 10330573028832560988168) (lf 33539064504349) (lf 6510321753) (lf 3440993)) (node (lf 56628003282983) (lf 58829174300683) (lf 68726792478765) (lf 119856431841296))) (node (node (node (lf 1812062219) (lf 131955757547606) (lf 1812062219) (lf 1812062219)) (lf 96768768655502) (lf 14564368533) (lf 2072763)) (node (lf 5570256915) (lf 11437233557518980268054) (lf 121510733439179) (lf 3162419)) (node (lf 50031738724379) (lf 4228341815) (lf 1612345848116068390) (lf 3457387)) (node (lf 1035927981128999046) (lf 1053962173398212746) (lf 62129722695729) (lf 126454038577176))) (node (node (node (lf 42333143965709) (lf 128658296356966) (lf 42333143965709) (lf 42333143965709)) (lf 1080961228892078224) (lf 119311441748119) (lf 16980549853)) (node (lf 954848893111279762) (lf 66524279136297) (lf 51133398229021) (lf 3350935)) (node (lf 1286173) (lf 12027736546106405347334) (lf 13282196226605859799080) (lf 3178869)) (node (lf 15637749897) (lf 113813011087502) (lf 1666395641519685682) (lf 138548935098396))) (node (node (lf 43433863536651) (lf 133602810945683) (lf 53332287332377) (lf 3162371)) (node (lf 12282175639) (lf 1531963) (lf 139103322218701) (lf 3359063)) (node (lf 1286289) (lf 7047028807) (lf 1630362445917470762) (lf 3416479)) (node (lf 129204361715851) (lf 1728595) (lf 139104933028083) (lf 117660227125306))))) (node (node (node (node (node (lf 1138823) (lf 131953878499386) (lf 1138823) (lf 1138823)) (lf 1417261) (lf 63228026216531) (lf 139104933028021)) (node (lf 9731956871) (lf 837769598330101906) (lf 123709622509781) (lf 3326211)) (node (lf 118209782145171) (lf 11584834534455803985946) (lf 9298167940976811344076) (lf 3539287)) (node (lf 10537345169) (lf 15638012103) (lf 15906726059) (lf 3441023))) (node (node (node (lf 13355901063) (lf 123159127523406) (lf 13355901063) (lf 13355901063)) (lf 11142049619144025096206) (lf 1089990970954113170) (lf 136905641238713)) (node (lf 10035244958226898321416) (lf 12685058197) (lf 8265118743802991411352) (lf 3178789)) (node (lf 119309428007061) (lf 68723570810909) (lf 1859683) (lf 3408231)) (node (lf 56628540137479) (lf 129206509478091) (lf 139104396091627) (lf 133050571571216))) (node (node (node (lf 10403029131) (lf 128657491050586) (lf 10403029131) (lf 10403029131)) (lf 11216124826914795126824) (lf 1761367) (lf 1925307)) (node (lf 14161191059) (lf 101717107859607) (lf 14698569931) (lf 3424567)) (node (lf 10537361555) (lf 1679561) (lf 1044962122311188646) (lf 3309933)) (node (lf 7046832169) (lf 893005) (lf 132506990739632) (lf 138548666662936))) (node (node (node (lf 112711552868493) (lf 131957099724906) (lf 112711552868493) (lf 112711552868493)) (lf 63225475784723) (lf 118761685827734) (lf 1139544861982818492)) (node (lf 30238247673875) (lf 136901614297269) (lf 68725718556701) (lf 3342661)) (node (lf 10478164980977407000588) (lf 127008023109831) (lf 136904835915945) (lf 3252619)) (node (lf 32438747488267) (lf 5302231057) (lf 134706483585203) (lf 117659958689846)))) (node (node (node (node (lf 1105927) (lf 1687630) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 12470404365078758055954) (lf 1135041812513849524)) (node (lf 113811198713999) (lf 3825639475) (lf 136904298930391) (lf 3482023)) (node (lf 118209782145159) (lf 12685107355) (lf 6510338139) (lf 3440987)) (node (lf 160532187676712) (lf 15638012041) (lf 15772246187) (lf 83572547584016))) (node (node (node (lf 22541666230281) (lf 133054732320846) (lf 22541666230281) (lf 22541666230281)) (lf 97318524510375) (lf 7852499029) (lf 136905574121656)) (node (lf 11879456911) (lf 1499191) (lf 51133398278171) (lf 3326245)) (node (lf 119309428007049) (lf 139100906021021) (lf 16242229475) (lf 3539303)) (node (lf 127005875314855) (lf 129207314800843) (lf 139104396091565) (lf 100065759117336))) (node (node (node (lf 11476787339) (lf 138553095848026) (lf 11476787339) (lf 11476787339)) (lf 132503030849705) (lf 52232641470487) (lf 68727329366077)) (node (lf 12013756563) (lf 101167352135830) (lf 990912328639266970) (lf 3211577)) (node (lf 102814874558611) (lf 1630279) (lf 66528037642343) (lf 3457393)) (node (lf 11342766217) (lf 15906611405) (lf 132506990739632) (lf 117658213859356))) (node (node (node (lf 918828892453707914) (lf 136355548954736) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225878437907) (lf 48934106603545) (lf 210015311609918)) (node (lf 47832447000599) (lf 136901614280857) (lf 139103322218715) (lf 3359055)) (node (lf 14832345243) (lf 1035945575865450695) (lf 1117020816129196200) (lf 3449251)) (node (lf 102816082665643) (lf 6510206993) (lf 68727597867123) (lf 128655075131446)))) (node (node (node (node (lf 4765048839) (lf 1884262) (lf 4765048839) (lf 4765048839)) (lf 11611234445) (lf 118211795902611) (lf 66528305946681)) (node (lf 11745222791) (lf 7852171285) (lf 136903762043033) (lf 3375377)) (node (lf 48932092846103) (lf 12550758555) (lf 6376087631) (lf 3318163)) (node (lf 12081004712) (lf 58829979623499) (lf 62129722712141) (lf 1179664))) (node (node (node (lf 900812294652502150) (lf 123159664394326) (lf 900812294652502150) (lf 900812294652502150)) (lf 792729753094504590) (lf 14295916693) (lf 2072819)) (node (lf 1204243) (lf 34638307581975) (lf 12765570287955625000986) (lf 3457327)) (node (lf 50029725442067) (lf 1135011022429913244) (lf 57731273482279) (lf 3359083)) (node (lf 127005875298439) (lf 981897982156300426) (lf 1135037413930401964) (lf 117657945423896))) (node (node (node (lf 13624500363) (lf 133055940280416) (lf 13624500363) (lf 13624500363)) (lf 797232803100295312) (lf 12617996333166656798742) (lf 14020102025498824769596)) (node (lf 15944596496403) (lf 31339772813337) (lf 68725987057755) (lf 3506491)) (node (lf 14698111115) (lf 56630687948871) (lf 66528037642313) (lf 3424627)) (node (lf 15637815465) (lf 12322848423038629232654) (lf 63228563054643) (lf 128653330300956))) (node (node (node (lf 43431850270731) (lf 138555109113976) (lf 43431850270731) (lf 43431850270731)) (lf 100617462112403) (lf 48934106505241) (lf 8658034801)) (node (lf 100615582834835) (lf 1116994424628740248) (lf 121510733389981) (lf 3490127)) (node (lf 1237135) (lf 1035945575865442438) (lf 59930565173291) (lf 3219847)) (node (lf 129205167038635) (lf 7584096329) (lf 13724918087124272185396) (lf 138550679928886)))) (node (node (node (node (lf 10134610055) (lf 2031736) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 1089990970954121427) (lf 13872528070710125068344)) (node (lf 7600842263877932630150) (lf 16443154611) (lf 136904298930377) (lf 3522841)) (node (lf 10330573028832560971784) (lf 68723570860085) (lf 8657838173) (lf 3490145)) (node (lf 56628540153895) (lf 58829979607051) (lf 68727060930637) (lf 123154966773776))) (node (node (node (lf 5033287691) (lf 136353804124246) (lf 5033287691) (lf 5033287691)) (lf 96218677297294) (lf 16443482325) (lf 1990891)) (node (lf 82814444134824463330082835) (lf 11437260579666835849238) (lf 14832853203) (lf 3309875)) (node (lf 50031738707987) (lf 4228341807) (lf 1612345298024710182) (lf 3506539)) (node (lf 1035927981531652230) (lf 1679437) (lf 8657969261) (lf 128653061865496))) (node (node (node (lf 95117487743115) (lf 131956831289446) (lf 95117487743115) (lf 95117487743115)) (lf 1466419) (lf 119311441649815) (lf 16980484317)) (node (lf 954862087250813074) (lf 66524279136281) (lf 68725718605853) (lf 3547567)) (node (lf 33537051025429) (lf 118211393167559) (lf 136905372803303) (lf 3228021)) (node (lf 1400875) (lf 13893189774) (lf 1666395090623021106) (lf 1425454))) (node (node (lf 43433863536647) (lf 102816619585683) (lf 66526963769417) (lf 3187075)) (node (lf 14429659287) (lf 33539064422427) (lf 123709890863261) (lf 3408215)) (node (lf 1843357) (lf 729161) (lf 1630362445917274154) (lf 3441021)) (node (lf 837765199746654346) (lf 50033618231379) (lf 136905641320661) (lf 119859250413626))))) (node (node (node (node (node (lf 1204359) (lf 133053390143546) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 50033618214931) (lf 136905641074869)) (node (lf 96216999387271) (lf 1089971177462849682) (lf 136903762043093) (lf 3350935)) (node (lf 12282159239) (lf 11584834533905444192282) (lf 9298167940976811344028) (lf 3178841)) (node (lf 15100780697) (lf 13490512009) (lf 130307900137643) (lf 3473791))) (node (node (node (lf 13356032135) (lf 126457662455886) (lf 13356032135) (lf 13356032135)) (lf 11142112670088899674126) (lf 1744981) (lf 136905641107641)) (node (lf 9731956877) (lf 16443220149) (lf 9150562459341049888920) (lf 3195173)) (node (lf 12416393353) (lf 68723570745373) (lf 63229100089443) (lf 3424615)) (node (lf 100617059377319) (lf 113813212455051) (lf 132507057873101) (lf 136349106503696))) (node (node (node (lf 11476770955) (lf 131956025983066) (lf 11476770955) (lf 11476770955)) (lf 97318524526737) (lf 52232775721043) (lf 1794235)) (node (lf 10403111059) (lf 100617327796375) (lf 120410684874907) (lf 3473719)) (node (lf 10537361547) (lf 1745097) (lf 127558852591782) (lf 3342701)) (node (lf 7046897705) (lf 14832738507) (lf 132506990739632) (lf 102265050841116))) (node (node (node (lf 112711552966797) (lf 136355146301546) (lf 112711552966797) (lf 112711552966797)) (lf 32439284424723) (lf 118211594469526) (lf 1056863)) (node (lf 47830433718291) (lf 101717107875993) (lf 68725718491165) (lf 3162439)) (node (lf 10478164998020038606868) (lf 118211393151111) (lf 136905372803273) (lf 3375481)) (node (lf 58827831894059) (lf 6510207049) (lf 16309182643) (lf 119858981978166)))) (node (node (node (node (lf 4764852231) (lf 1753174) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 12470512451469814947858) (lf 1135043461982617780)) (node (lf 11745222795) (lf 7852171315) (lf 123709622509721) (lf 3514795)) (node (lf 7896026202252887867526) (lf 102816351084699) (lf 6510338135) (lf 3473755)) (node (lf 1417385) (lf 1044953874296258696) (lf 1062978719843958954) (lf 85771570872336))) (node (node (node (lf 40133852274697) (lf 136353267253326) (lf 40133852274697) (lf 40133852274697)) (lf 97318524510351) (lf 14564368595) (lf 136905573990584)) (node (lf 11879456909) (lf 34638441930803) (lf 51133398212635) (lf 3359023)) (node (lf 7969822186296669536392) (lf 139100905971869) (lf 16242262243) (lf 3211625)) (node (lf 100617059360903) (lf 120410416439435) (lf 132507057627309) (lf 102264782405656))) (node (node (node (lf 13624270987) (lf 126458870415456) (lf 13624270987) (lf 13624270987)) (lf 132503030849681) (lf 12617996333166656897094) (lf 68727329235005)) (node (lf 14161240211) (lf 101167352037526) (lf 1810525) (lf 3359035)) (node (lf 12550627475) (lf 47834058006599) (lf 62129454243881) (lf 3482023)) (node (lf 15637749927) (lf 15906480269) (lf 1990771) (lf 119857237147676))) (node (node (node (lf 918828892453732493) (lf 138554572243056) (lf 918828892453732493) (lf 918828892453732493)) (lf 11289668611578937106450) (lf 53332287348809) (lf 8658067577)) (node (lf 47832446984211) (lf 136901614182553) (lf 123709890977949) (lf 3408207)) (node (lf 8117414155484147122316) (lf 963883583378350214) (lf 1117024664621220008) (lf 3506553)) (node (lf 96218878664843) (lf 7583948817) (lf 66528306159701) (lf 131953610063926)))) (node (node (node (node (lf 9597689991) (lf 1917034) (lf 9597689991) (lf 9597689991)) (lf 15906218155) (lf 133605361377491) (lf 66527500640313)) (node (lf 13892706439) (lf 12416622771) (lf 136904298930389) (lf 3522833)) (node (lf 10330428896601853558792) (lf 846779546229620890) (lf 6376054863) (lf 3375457)) (node (lf 1368103) (lf 58829979639883) (lf 62129722712109) (lf 113259361976336))) (node (node (node (lf 900812294652559497) (lf 126458199326806) (lf 900812294652559497) (lf 900812294652559497)) (lf 96768768688294) (lf 14832836821) (lf 2072811)) (node (lf 3422740499) (lf 11437260579666835947558) (lf 12765570287955624935450) (lf 3522863)) (node (lf 32437539397643) (lf 1135011022429847708) (lf 1612345848116297798) (lf 3391851)) (node (lf 819750800968704134) (lf 1053955576194228362) (lf 1974385) (lf 119856968712216))) (node (node (node (lf 7453250302387237781643) (lf 136354475212896) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1080961229026328720) (lf 12617996332616565440534) (lf 14020102025498287898684)) (node (lf 46731190542357) (lf 66524279136309) (lf 53332555816989) (lf 3522875)) (node (lf 14698373275) (lf 56630151012359) (lf 66528037642281) (lf 3473779)) (node (lf 12416524425) (lf 113813078204559) (lf 1666395641519816786) (lf 131951865233436))) (node (node (lf 43431850270727) (lf 133602945179827) (lf 66526426882073) (lf 8658034785)) (node (lf 118207768879251) (lf 1116994424628641944) (lf 139103322218709) (lf 3539279)) (node (lf 10335993998) (lf 1646665) (lf 59930564976683) (lf 3375485)) (node (lf 102816082649227) (lf 7583899665) (lf 13724936101522781667380) (lf 1523770)))) (node (node (node (node (lf 11208351879) (lf 2064508) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 981902380739747986) (lf 13872496542763149099064)) (node (lf 1187857) (lf 12685090997) (lf 123709622395033) (lf 3162395)) (node (lf 12416393367) (lf 33539064438813) (lf 12987084341976450695256) (lf 3514795)) (node (lf 30239724199943) (lf 12175256455500821782538) (lf 68727060930605) (lf 126453501706256))) (node (node (node (lf 2885902347) (lf 138552827412566) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 14832803989) (lf 1990875)) (node (lf 10134659219) (lf 11437260579116744491030) (lf 121510733439131) (lf 3326259)) (node (lf 50031738707979) (lf 4228309039) (lf 128108608413863) (lf 3539307)) (node (lf 3825541159) (lf 630859) (lf 13577380161132188991536) (lf 131951596797976))) (node (node (node (lf 112709673787531) (lf 133056342933606) (lf 112709673787531) (lf 112709673787531)) (lf 32439284441139) (lf 118211661586583) (lf 16980484285)) (node (lf 954862087519248530) (lf 66524279119897) (lf 68725987057749) (lf 3178821)) (node (lf 51131384569883) (lf 127007486189767) (lf 132506789404873) (lf 3277173)) (node (lf 32438747504683) (lf 13893157006) (lf 16443662563) (lf 102266795671606))) (node (node (lf 9731956875) (lf 133603213631667) (lf 53332287234073) (lf 3227907)) (node (lf 118209782161559) (lf 32439015923739) (lf 139103322218653) (lf 3424599)) (node (lf 1253521) (lf 860233) (lf 1630361895557480490) (lf 3359103)) (node (lf 1053944579064430763) (lf 63227757764691) (lf 136905641320629) (lf 123157785346106))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21de3ca82430fb9 0x1c8a43cc34d08c1 0x1db435947238f02 0xf7243ec72710f7) (w 0x153442b487f809a 0x12043dd4881909e 0x214c24087be9107 0x2341ee488590da)) (q (w 0x2184441884e910f 0x22263b6876a9107 0xd2a445c01d07bd 0x1e0435744938926) (w 0x223e3b6871a911b 0x153430c48918ed6 0x1a4c3bf866c9127 0x225e3c08766912b))) (q (q (w 0x2266345876b0c39 0x1c5c3bfc7810efd 0x1c8c3b3489b8cda 0x227e3c086ce913b) (w 0x63437187150d55 0x1a3439448a18686 0xb32452c53d1147 0x1dfc3b348a78396)) (q (w 0x224c454c66d0eff 0x22b644b86c09157 0xf62457c2d30599 0x73c2b748b186ca) (w 0xd2c1d3800a9167 0x1dba45ac35d06ce 0x12c1ee476f8d1e 0x22e60fc823c916f)))) (q (q (q (w 0x1d2a45dc1a10445 0x7c1ef48bd911a 0x211c26b87d6917f 0x23063c4866c8faf) (w 0xf7a461c34d07c1 0x231e03888c5869a 0x1f72464c3f90f29 0x79c11348cb867a)) (q (w 0x1aee3b986ba919b 0x15b2467c10b02ed 0x183a468c3850a7e 0x6401a460f8546) (w 0x235612485c491a7 0x207a46bc2970509 0x2366408881309da 0x150a46dc5a50b85))) (q (q (w 0x20542ae88dd8362 0x207440c87dd0fc2 0x207c19687f691bf 0x1de43bd8718865b) (w 0x238e349877691c3 0x1bca38ec71f0e39 0x1c7c37a46f38e9e 0x239634586c48deb)) (q (w 0x1c5c384c7810e11 0x23a634786d491cf 0x1c42475c77b0da1 0x1c243bb48e991d2) (w 0x1e163c2866c91db 0x23be27d84f70695 0x124a478c3af1019 0x1a3435a44938912))))) (q (q (q (q (w 0x2c048882491e7 0x204c287880e91eb 0x5440aa800a91ef 0x23ee3c086c091f3) (w 0x1b223b7c76f0c39 0x1db437f468f8d1e 0x1bee3c086fa91fb 0x1d3c3c348ff8ece)) (q (w 0x8a435ac66d0d6a 0x1ade34886b69203 0x1bc23b7c76f0e05 0x6c4168490391fa) (w 0x13ce279834a920b 0x18ba483c77b0ef1 0x73c0ca4909892a 0x2c0aa88109217))) (q (q (w 0x24361fd80cf096a 0x63436687750d4d 0x243e04d81768d9b 0x8e2488c4e90695) (w 0x1b7c1a149138136 0x63434386ac922b 0x1ab62fd862e8d0f 0x18bc31885ff1215)) (q (w 0x245e0fb800a9217 0x2a48cc41908c5 0x203420c891b8122 0x53c005491d9022) (w 0x5da490c153123f 0x24960a98923811e 0x1f72493c91b1019 0x1f8404d8929867e)))) (q (q (q (w 0x23ac361492b901a 0x24be15f8303125b 0x1bf4385c77b0e15 0x2072499c4b51263) (w 0x23bc29149358cde 0x24e63188567126f 0x18aa49dc36507bd 0x19d440e493d8bf6)) (q (w 0x25062d585c8927f 0x250e40986771039 0x14ec4a2c8a30e01 0x1b124a4c455128f) (w 0x1db4378487b90f6 0x25361d383dc9297 0x8f24a7c1b10a8d 0xdcc02a89518362))) (q (q (w 0x254e04983df07ba 0x255642f84051085 0x206a4abc1f70479 0x19044acc811080a) (w 0x85c11b495b8c8e 0x25624aec2490b92 0x14ea4afc6430c7a 0x149c42849618a9a)) (q (w 0xa6e14d80de92c7 0x5ba4b2c1f70471 0x170a4b3c5030662 0x105423149698b5e) (w 0xa22244c48912d7 0x1e224b6c29d0bc6 0x9f416647898e3e 0x172a4b8c0f512df)))))) (q (q (q (q (q (w 0x1a343a649738712 0x216426e88408e9b 0x17b430e47d18fa2 0x1cd63c0873492eb) (w 0x172a4bbc36907bd 0x79c18249798a96 0x64417a497b8646 0x22f42df42f585ee)) (q (w 0x22f63b6875485ef 0x17223c0c7810ea1 0x16442e2497d8b22 0x26060ec85ca92ff) (w 0xbca4c1c36707bd 0x9524c2c18f0326 0x1dec361498783a2 0x238c3a849898ea6))) (q (q (w 0x9a419185d90caa 0x1d9c31048e38cce 0x1954345877c9317 0x40c005476b8ed6) (w 0xf7a4c7c109131b 0x241c3b44991804a 0x230e1c888c29327 0x2656115887b056d)) (q (w 0x26524cbc87b0455 0x2656335826903ce 0x112e2ee844b0a79 0x1a944ccc7730cf5) (w 0x7a44cdc18d0006 0x17bc30e41e983c2 0x267e3bd8752933b 0xae24d0c7810ecd)))) (q (q (q (w 0x1d9c361861d0892 0x1d443a986930d12 0x1872224c66b0cce 0x113422382b9115a) (w 0x19ac33384490bb6 0x112611f85c8888f 0x14f2226c1e70455 0x16442e148ad832e)) (q (w 0x19f433d80029347 0x26961d783dc8cf7 0x41c4d3c1010015 0x1df644c877c9353) (w 0x111a44cc02707bd 0x176a223c5ed05ba 0x84410149ab8bda 0x26be3bd86b0935b))) (q (q (w 0x26c63358269060d 0x1b5a4d9c1a10455 0x17b432a46918d22 0x26d604b89828daf) (w 0xf724dbc0e302ed 0x25c1ee49b98136 0x26f60d0853c9377 0x1b1a4dfc89f0eed)) (q (w 0xeb41ee49c18d1a 0x27161fc882a9387 0x18824c5c54d1315 0x24b415b49c78a9a) (w 0x13c627884f2925b 0x182a279c66b1365 0x6844ca49b38872 0x272e3a7873a9393))))) (q (q (q (q (w 0x26c64d8857f0da6 0x273610982190471 0x6ec4e7c1c90471 0x274e028823c93a3) (w 0xc0a394c9c10e51 0x79c2be49c184d2 0x275e3bd873693ab 0x1db439c49d98d86)) (q (w 0x175c2bc87558eaa 0x1a2435884f293b7 0x1d563aa857e93bb 0x170a4efc6910601) (w 0x26bc39b49e18abe 0x278e045818a935f 0x1be24f2c23f0b95 0x112a4f3c6df0ee6))) (q (q (w 0x1a2434587530e4e 0x19ac11586b10d66 0x1d4e2a585368897 0x2a374c7730dd1) (w 0x26c3ee49e9812e 0x271e33389c693d7 0x20424f6c5930cad 0x203c28989ef8c86)) (q (w 0x145c1ec880c93e3 0x10bc29149f3901e 0x9c47c84cd11ee 0x203c289881113e6) (w 0x27de2e1881893eb 0xe7c2be85910b26 0xc33f86810dd6 0xc14229813701d6)))) (q (q (q (w 0x14fc36887370dfe 0xdcc344868b077a 0xc8c35886b30696 0x1f2411584690706) (w 0x5f40f385230f62 0x5dc03889eb0302 0x27d421080b50196 0x65c33584cd07f6)) (q (w 0x205c28b880d11ee 0x9c47c834d13e2 0x191c3fb863f13e6 0x144c4088639103e) (w 0x974166439f901e 0x6e40f3844b0396 0x27ac0ba8527037a 0xf7440a80710136))) (q (q (w 0x13a4275834b06be 0x18fc3fb881b073e 0x203447b81970c8e 0x203c28988110a2e) (w 0x27cc01389f1102e 0x112e16e881c873f 0x125c3d884471039 0xd7c291834b0932)) (q (w 0x203428988110746 0x8c0bb44478a2e 0x73c2a04681812e 0x23dc0de81b7088e) (w 0x207c4f8852f0982 0xe7c26586810c72 0x1f841348517101a 0x191c3fb863f1036))))))) (q (q (q (q (q (q (w 0x1bae40785131022 0x7240dd844707bd 0x1b4418081dd0472 0x1f2436183230d12) (w 0x5dc071817d057e 0x1f8413486eb0136 0x130447b81970cd6 0x18fc40d86470fee)) (q (w 0x132c3408639103e 0x20341cf85131022 0x382375c80f0a2e 0x27d606982a10876) (w 0x1b44180825d059a 0x8ac19186b10d12 0x5f40f385230f92 0x5dc03889eb0302))) (q (q (w 0x1a0400586eb0202 0x132c26087f7103e 0xebc32384c50c72 0x20444f88817073e) (w 0x23dc28b8513101a 0xe7e0cb866b101e 0x192418b82330401 0x33c20d8193053e)) (q (w 0xe8c1d281cb05f2 0x4141a582cd08ce 0x123c24684850916 0xf5c02785230016) (w 0xd74242834a8d03 0x1922375c46708c6 0xe9429585e91242 0x1214307834b0996)))) (q (q (q (w 0x118c1b2835d091a 0x14c00580cf08ce 0x42c34082cd02ee 0xe0c1b84681873e) (w 0x119c4fcc46313e3 0x27420c81b113f7 0x5dc02781830016 0x1454408810b11f2)) (q (w 0x119a4fec39f101a 0x3440bb89ff87ae 0x14c0bb4a01819a 0x1a04500800b124e) (w 0xe7c4fe83d30216 0x5dc20c89fe8d03 0xebc08588f90016 0x14342888811101a))) (q (q (w 0x280e067800a93ff 0xd742324a0580a6 0x10c42914a078916 0xd2c505c42f1413) (w 0x1992506ca070dd6 0x72c17c829f0546 0x123c2468a01059a 0xe9c29186810016)) (q (w 0x42c50683c70792 0xe7c4ff881313fa 0x1a0401388be8d03 0x27fe263817693fb) (w 0x2032507c5151022 0x9c2338a0f13fa 0xe7c340801f0046 0x9c00f83db0d03))))) (q (q (q (q (w 0x283e1f7881893fb 0x145440884c902ed 0x9c23389fd101a 0x27f61cf801f0046) (w 0xe7c23184bd0a45 0x12344ba881c9423 0xb341698a1108d2 0x207c191830104ba)) (q (w 0x1a243b386d10c72 0x8ac35786b10d26 0x19ac33387dd03ce 0x1f240bb8071032e) (w 0x42c321881702fa 0x18fc40d85111026 0x145440889fd11f2 0x148423146af873e))) (q (q (w 0x1fda509c4cd1423 0x23c3578a158c8e 0x5dc50984190016 0x204c408810b11f2) (w 0x1a041cf85110a2a 0x1db439346af93fa 0x8ac43e853c8edb 0x1fdc40a81e70a4e)) (q (w 0x191c1a68365102e 0x206c3ee84670c86 0x18fc038809b123a 0x19ac25588f902ee) (w 0x1abc40689fd032e 0x8a243ec39f0216 0x21dc2a6859105ee 0x172c034881907a2)))) (q (q (q (w 0x6e40c781c9039e 0x22c0be85210fba 0x5dc03880910136 0x1a040cb866b0cce) (w 0xd9440a86eb13fa 0x2074357880d08ce 0xe7c0858463091a 0x21f4408850d1026)) (q (w 0x21f645381b885ef 0x2034493809b019a 0xd9417b83dd0216 0x20344fe868108ce) (w 0xbde1cf810b0d5e 0x249c406868107b9 0x1abc4fe82f7019e 0x24761b283e0914f))) (q (q (w 0xb340e588b10371 0x5dc493809b01a2 0xe7c08582f7114e 0x1abc40689fd0d02) (w 0x1a0622c852285ef 0x148a357c4eb0695 0xc8c3e448a789d2 0x8c013846693fb)) (q (w 0x285e21b834a9427 0x6f250cc5270a79 0xe7c45882f71372 0x7c01383da9437) (w 0x149c4524a1b9436 0xafc40a86c7143b 0x1184071834d06c2 0x65c335848b08c6)))))) (q (q (q (q (q (w 0x244417b87e1073e 0x13ac40b87f704d2 0x133440d86430c8e 0x204450988f90c7e) (w 0x203428885151026 0xbdc3f0839f1436 0x286e04787dc9223 0x7c16e800b132a)) (q (w 0x5dc3d8881d00e2 0x65c22d848f091a 0x148c17b87e1073e 0x205c25e84c90832) (w 0x206c32387f70c86 0x26561cf8911082e 0x22c44dc80970379 0x204428a880d07ba))) (q (q (w 0x265617b839f132a 0x249e4068097124d 0x2044406841907ba 0x2654409850d0a22) (w 0x204a488c39f1222 0x20441d2850d0dd6 0x281449081510406 0x154005898f02ee)) (q (w 0x724488839f0472 0xd940de81bb031e 0x265601382f7073e 0x281601388f902ed) (w 0x20724e8c9d10379 0x287e2f585ed0c56 0x27441b088a70695 0x263c22e80550756)))) (q (q (q (w 0x14544098811140a 0xe7c4ca880d0a22 0x229e013891105ee 0x118a4cac3ef0f29) (w 0xf5c4fc49d18706 0x9c027800b0832 0x1bb644b86ec93f3 0x60c44bc9951031)) (q (w 0xd2c1e485c3140b 0xd8429f8463090a 0x20444c7841913f2 0x2c28885151026) (w 0x229c1eb804f101a 0x229e488839f004e 0x27e620c810308cd 0x1502510c8a7073e))) (q (q (w 0x10541a583a50a5e 0x6dc23381cf0836 0x1454406809b131e 0x229c17b8a211022) (w 0xe7c488804f0016 0x204c4c78a069447 0xe7c255850d076a 0x2042512c3451222)) (q (w 0xe7c5118a2513f2 0x2444027800b114e 0x1454510881093f3 0x27e40de809b101a) (w 0x244417b804f0016 0x27e60a8817685ef 0x1454510c3df1019 0xe7c4c789f91022))))) (q (q (q (q (w 0x288e00582f7114e 0x229c23084bb0a45 0xe7c28888130916 0x288448885151022) (w 0x204225dc2f7114e 0x23c6286851111e2 0xf7a512c19304b5 0xbde17b8a27914e)) (q (w 0xd2c208848508c1 0xe7c28a88110756 0x23c440984bb114e 0x2032208c9111446) (w 0x289a17bc41105ee 0x284a208c2f7003e 0x7c488839f13fe 0x145440882f70046))) (q (q (w 0x1f7217bc411101a 0x7542b6439f847a 0x2064208c5c30b92 0x1cec2be85910b26) (w 0xc8c18286d30d1a 0x132c1dc44bb8cd6 0x33c233880e914f 0x244640881590a26)) (q (w 0x229a4ffc0530996 0x149c4d84a2380a6 0xb4431a87e11036 0x3344078365102a) (w 0xe8c40881590a26 0x14c098839105ee 0x132c1dd49b18fee 0x27fc51189b10997)))) (q (q (q (w 0x20424d8c053102e 0xe941d4880d0a2a 0x1214245834a8753 0x204c407846313ff) (w 0xed42888517098e 0x204a263c053101a 0x144c286880f141a 0xea426383ad1022)) (q (w 0x7740f3839e8753 0x205c17b89b1098f 0x1f824d8c7f70752 0x288e16982dd059e) (w 0x132e1d480530995 0xd9424684c70975 0x33c407881308c6 0x56448885130a1a))) (q (q (w 0xd1426583a31022 0x14c098839105ee 0x1f243fb83a9102e 0x14c45389b1103e) (w 0xd9c23344bb8752 0x14340be88128997 0xeea453c14b1022 0xf7a488c05302ae)) (q (w 0xd24407814f116a 0x55c40883b90a26 0xea445384bb1222 0x20621d4c17700a6) (w 0x12ee11f82430b92 0x1acc2be82230b22 0x1b14344868b0e6e 0xd2a362c66b0d86)))))))) (q (q (q (q (q (q (q (w 0x268430e48a7893a 0x18ec40f85ed0bae 0x205429389c90fee 0x206c29787e10a92) (w 0x288c1fd841b05a2 0x1ec440e84671402 0x205c0c08469091a 0x199c1e383a50a46)) (q (w 0x203c1eb807105ee 0x1f741e989270a26 0x203c50683a90136 0x1122488c8110a26) (w 0x97416849a18b22 0x1b4c27983010fc2 0x1cec344868d0d62 0x2054293857f0e6e))) (q (q (w 0x207c3fb85490646 0x18e4323881b0a5e 0xe4417b866b0c7e 0x205c1d483d700e2) (w 0x5f43e489eb075a 0x2852279c3a91222 0x205c4f584f303ce 0x13ce1d48911075a)) (q (w 0x14344088419124d 0x23dc40984671223 0xea41e983d709e6 0x26c60c782f889e7) (w 0x145440884c508cd 0x13cc4068517101e 0x9a416887e0898b 0x289e2ed8a0184ba)))) (q (q (q (w 0x1b7c33e86f9081a 0x19541f484e50686 0x1a4c34487510ef2 0xc8c30e87670ed2) (w 0x206c40f87f70bda 0x191c3e48a230f2a 0x5f40c1863f0c72 0x12341de87b1103a)) (q (w 0x118c23489ff091e 0x8400580b50832 0x13c17b8667098a 0x204428888130752) (w 0x203428b880f0a2a 0x16444fb43a989e6 0x13164ff8522881b 0x149c34987510bad))) (q (q (w 0x152430e88150ece 0x207c40b852f0bda 0x199c51186390c86 0x1fda279c81b05ee) (w 0xfec279467d83ce 0x123440e87b108d2 0x119c20b8465091e 0xf6a279c3a913e6)) (q (w 0x144420c880d124e 0x13cc47b881308ce 0xea41ec44f38752 0x13cc4088515101a) (w 0x1be6218834a89e7 0x19442a5854d0819 0x199c3b387770c36 0x18c4151860c881b))))) (q (q (q (q (w 0x8447c49f38c56 0x204427983a907ba 0x1b3c500830293ef 0xc8c30e87670d26) (w 0x288c40d881f0bda 0x18fc31c87b1103a 0x118c234848f091a 0x1a0417b866b0cce)) (q (w 0x1f240ab87f70262 0x203c27988110296 0x1a064fb880d0a2e 0x1a04357c4e90d5d) (w 0x145c40788f906c6 0x204427989f7101a 0x1a4c3a88a2686c7 0x199c19186550eee))) (q (q (w 0x12f4231468185ee 0x13ac1a584f30706 0x11dc3be475189d2 0x287c40e86551446) (w 0x1ec431f881b13e6 0x133c17b86670302 0x13cc1c2838309da 0x1fdc1918751101e)) (q (w 0x13a4275834b0c8e 0x146446c84ef0f92 0x1dec37e47519022 0x3b418084530da2) (w 0xc8c3f081e704d2 0x1f243d882d113d6 0x5dc0c080d1101a 0x203c210851702fa)))) (q (q (q (w 0x1fdc234842f08b2 0x148c40d881f102e 0x18e4321864707f6 0xd8c3a884cd0c7e) (w 0xea417b866b1022 0x20621b1c4f3069a 0x86c2c9856d0b8a 0x19140348817031e)) (q (w 0xc8c2c887f707a2 0x1a243bc86550ca2 0x1f24333861d0ed2 0x27743f04453903a) (w 0x17a418282810da2 0x14ac09d832303ce 0x190431e87f7102e 0x114c2f585ed1036))) (q (q (w 0x26e43ee866b09ba 0x145440688b1102a 0x20743e48513101e 0x20643b389c688a7) (w 0x76436785cb0d26 0x97417c830703a2 0x1f8416882cf04ea 0x205c09d81e71392)) (q (w 0x18d431b87f71036 0x249c229881f0c76 0x1f7433580710122 0x203445888151372) (w 0xea4289880f0a2a 0x1ec440e8a230f92 0x27fc24683dd05ee 0x6040c1846908b2)))))) (q (q (q (q (q (w 0x13cc503852302fa 0x144c4078515101a 0x1fda229c3a906c6 0x205c50f86450d02) (w 0x14f429d85270a96 0x8a4359868b0e4e 0xd2c40d83cd0976 0x1f241fd84310836)) (q (w 0x19ac290817d08c6 0x20544dc87dd069a 0x207c26783a91162 0x1e540388a0711de) (w 0x203c22989270116 0xd8c28a880d0a26 0x34450844bb89e6 0x12ec0d087e105a2))) (q (q (w 0x26e43ee82f7124e 0x145440688b1102a 0xea41b18513101e 0x145440683dd08a6) (w 0x20621b1c3a906c6 0x11dc30e44538b26 0x95a333c5ed0977 0x238a12bc259031e)) (q (w 0xb3c40e87e10bda 0x1f240c5812b092a 0x207c21b834b09ea 0xd7417b84cf09e2) (w 0x191c3fb84630116 0x244432188170a4e 0x23e431f881b02ee 0x2054286881106ce)))) (q (q (q (w 0x204c288880d06ca 0x13341b188f709e6 0xd9c47c81771222 0x14342888811101a) (w 0x13cc1b188f71026 0x23c41ee42598752 0x1444406898f0122 0x205a1b1c2591026)) (q (w 0x20721d4c8150a4e 0x149c47144f18c5e 0x190c32388170fee 0x2364267881b143e) (w 0x13bc3e485190956 0xe141b088150c7e 0x42c3f084bd08c2 0x13a4275834b13fe))) (q (q (w 0x962274c36304b2 0xeac26244ef931e 0x13bc2748363099a 0xe7a262c4ef02aa) (w 0xafc18081a103ba 0x13a4291836289df 0xd8e262825908b6 0x131628685231025)) (q (w 0x17b4274c6411035 0x1a4c0f3840d0fee 0xb7415e86c10d8a 0x68412c80e30cd6) (w 0x14ec39482bc881b 0x18bc2a582d309e7 0x684206881d0c56 0x8f440b843d0fba))))) (q (q (q (q (w 0xe4402a83b1116a 0x38c17b866b07ba 0x3f43d8810b0fc2 0x249c0c18795099e) (w 0xd3412c898f0206 0x23bc40f8365102a 0x204c28a880d06ba 0xd8c40884c50a1a)) (q (w 0x13162f5862a881b 0x249c406840d07bd 0xd8c40881030a2a 0xe9c1ed440d84b2) (w 0x2034206845d13fe 0x249c4c7850d1026 0xd8c40881030a2a 0x7642b5436384b2))) (q (q (w 0x18c2206c62b0c5e 0x7bc12d81d103aa 0x8f2288c23b047a 0x5d41ef468183f6) (w 0x1a4e4e5857c8d17 0x23dc17b84470a91 0x207c1d6852f0982 0x18fc40d82690c72)) (q (w 0x26a43f086470fee 0x204428b880d075e 0xd8c12c880f0a26 0x1b0c36984ee888f) (w 0x1cdc39d86890d1a 0x96407182f70cd6 0x13bc263857e89df 0xc8c22388150a4e)))) (q (q (q (w 0x9a40be81750f92 0x191c40d881f0fee 0x23dc17b863f0c72 0x1f841d688170722) (w 0x145c40683af1352 0x96440785131022 0x5d41ee42f786c6 0x145c40682f7088f)) (q (w 0x96612c8363101e 0x6e217bc09b07c1 0x21f416843638396 0xc4cc86de898f) (w 0xbc01584ef8686 0x46408d80d701aa 0xbe13f82d08057 0xdba06bc673103d))) (q (q (w 0xd2428441198706 0x764317411b8a0e 0x274423345078c56 0x1a2613a82cc8a13) (w 0x1a36336877f0c39 0x226c28f46b38bda 0x1b1638587828d83 0x1354367c66d0966)) (q (w 0x13ba368c50d0ce6 0x118a1c9c3930732 0xf342da46df891a 0x15fc17f85dc8e6f) (w 0x117c22e84428ea3 0x1dfe2c985788efb 0x6e00d83870069 0x15742e548b583ae))))))) (q (q (q (q (q (q (w 0x101c1fe84ee91b3 0x127c24c834a880f 0x238e11f8978893f 0x1cda453c497114d) (w 0x23c62e585c3043a 0x12cc39d874f0e1d 0x108a39dc3970afe 0x119a3a7c6430c7a)) (q (w 0x135425b48f786ca 0x25e64e7823c9223 0x147a45bc053116d 0x1d624ccc4b511ce) (w 0x271e38885d70e3e 0x1a3e15c868f0e05 0x1bfe37f888f0a3d 0x223e0d685610a85))) (q (q (w 0x272637283e70685 0x1b024e7c4810a3d 0x7240dc49d1899e 0x19b43c4870293bb) (w 0x1e0e3c1866c8f13 0x1e0a4fbc4e30d81 0x1944500c7790ef6 0x287e26a86c09423)) (q (w 0x147a372c6e50685 0x1de63bc877b0e32 0x1c0a3bdc09102ed 0x1a443c54a278e3e) (w 0x28ae33683071453 0x1b2a516c7770ca1 0xae43c586cb8dba 0x942314a2f8cda)))) (q (q (q (w 0xbac3174a3188c2 0x28d619183029467 0xafa51bc4690a45 0xdc42304a398d96) (w 0x26ec1b94a319462 0x12342064a3b87b2 0x28fe2468522947b 0xb2c16680230371)) (q (w 0x290e1e685229483 0xb3a522c54d0a6d 0x32c1664a4783a2 0x150c0e586309493) (w 0x6b42a14a4b8aca 0xd0a527c565149b 0x22c1ee46e18dc2 0x150c013836e94a3))) (q (q (w 0xda42a44a538a82 0x1504459854894ab 0x295e2ae862a9167 0x29661a583a51475) (w 0xd0a52dc1cf0ad5 0x1e1c33646e38dc6 0x14f40e0855a8f0f 0x279c1a14a5d8a6e)) (q (w 0x279e2a585c28687 0x19b2388c71f0e21 0x1cac3a94a299452 0x1c0e381871f0b86) (w 0x186252fc06b02dd 0x28a41814a618ed2 0x1c9e4a587269453 0x1b1633686c50969))))) (q (q (q (q (w 0x170a4a5c36508c1 0x7344694a638aba 0xa6e061829a91a7 0x1222449c6751125) (w 0x19c4b3448981ee 0x1a06047868080cf 0x24ba488c50d1221 0x143450f492f8676)) (q (w 0x2666286899892cf 0x1442486c2591219 0x1a0c0014511811e 0x1a1634280028d07) (w 0x2f2001c67f0005 0x1a940c640bd8d32 0x1a66353818c8cff 0x632352c6a90319))) (q (q (w 0x1b641a0418d8d56 0x19b63c5866c8683 0x1a5a34dc71f0d35 0x1b7434e46978dba) (w 0x1a8e36e86a28d3b 0x1b9a05ec6dd0179 0x1dcc34f46a78ee6 0xd063b983408d3f)) (q (w 0x1d7234cc7750d31 0x1d9400146a98eca 0x1aae3b286e08007 0x1a0a352c7490d49) (w 0x1c5437146838e2a 0x1afe36d86be8db3 0x2342342c6db0d09 0xcf44bd46db839e)))) (q (q (q (w 0x1b8600289528dbb 0x2432371c67312cd 0x1c2c37746e78262 0x63c2b685ca8e2b) (w 0x104438fc5b5043a 0x1d7609d8a348e93 0x1e0a3b2c01f05a1 0xe5c36747738e16)) (q (w 0x1dd61e685c88d9f 0x22823c5c37d1141 0x2772468c5510aa6 0x243616682cb020e) (w 0x254e00380cb098d 0x114217ec2fd0af9 0xf5247fc61d11fe 0x16ac20849039206))) (q (q (w 0x25ee02783b892cf 0x16d250fc3df07b2 0x28d62e185cb043a 0x12da532c39107b9) (w 0x4ec32b8a6791da 0x107a534c32309ba 0x1341004a6b8196 0x29be0cb854694db)) (q (w 0x12da538c00702b1 0x4041664a738ee6 0x15744784a758502 0x29e612e88ae94ef) (w 0x119a53dc9d70af1 0x1c542594a7d86d6 0x29fe48387248e2b 0x1142476c8ed0969)))))) (q (q (q (q (q (w 0x12d2540c4b51262 0x23fa541c7590e22 0x1c4439548ff81da 0xe5c1aa85370966) (w 0x4ec4768654950b 0x15cc32848ed8646 0x2a1e48384b30bae 0xf7a544c6f307a9)) (q (w 0x13c0028a8b86e6 0x28ec547c3b9151b 0x1d742e984b49523 0x16a42e44a938caa) (w 0x2a5e0768450952b 0x23fa54cc01f0015 0x1dac30e48ff85ba 0x1cc636c87308ed7))) (q (q (w 0x2a6e34c872f0ab1 0x113c2bc89cb0e01 0x10141cb83550a4e 0x140488a8a953b) (w 0x2a86027800a953f 0x2282476c4dd11d9 0x148a2cec59f0b3a 0xfec231459f892e)) (q (w 0x2a962d485c49547 0x2a4e26e813b1525 0x108c553c0d112a5 0x2aae45e870c9553) (w 0x119a4e3c9c70965 0xd0c2074aad8042 0x103e0e385588687 0xd2a2acc0fd08c5)))) (q (q (q (w 0x1d1a280c5010a06 0x164c32847478d0e 0x11840658422955f 0x2ace1b08ab188ca) (w 0x194432a820f0b41 0x2ad62af85408b43 0x119255bc3610a81 0xe142e14ab981fa)) (q (w 0x188414985f69577 0xf241db45f78c32 0x1864207861c876f 0x2af6158826e881f) (w 0x119253ec10d14f9 0x1a1c3994abf869a 0x1de63bc86549583 0x168636c87450b41))) (q (q (w 0x150a3a2c5ed155d 0x1192557c549070a 0xe2446d4ac386d6 0x2b1e06682cc958b) (w 0x2aca564c355089d 0x152c4bf4ab3868e 0x157c51a497f847e 0x9fc165455f868a)) (q (w 0x2b0e0848ac29597 0x195a566c5a514c5 0x9c0db48e191c2 0xa22567c5430a82) (w 0x2b4616882cf052e 0x18ba569c107036a 0x2b5e1698ad588d2 0xd2a56cc5a70b85))))) (q (q (q (q (w 0x121c1a54adb8ace 0x158c2a04add8922 0x2ade2b18ab695bf 0x2b862a0838314a5) (w 0x126e251849b0695 0x295c251c43d13e5 0x159c4f94ae38aba 0xb943164ae5868e)) (q (w 0x1b40594ae78c0a 0x1e1445e85d695d3 0x2bb60e885ca95d7 0x18ba577c27d05a1) (w 0xa9c3064af185ca 0x2bd6174863095e7 0x7443184af78aca 0x148a57cc5690b8a))) (q (q (w 0xf1c51f4afb899e 0x15ac0c8860c95fb 0x2c064778a3e95ff 0x2c0e28f88e7096d) (w 0x1e24564c4051591 0x2c1626c84ee8f13 0x2b3a578c5ff15e1 0xc8c5494a4b9496)) (q (w 0x2c1e1b285409527 0x2c261ec83831475 0x2c2e1a685270a6d 0x1192586c6070c5d) (w 0x1032445c3671116 0xd2a587c3470c06 0x1ba41d04b118866 0x6e21d0c3bf122a)))) (q (q (q (w 0x17e2374c5690aba 0x2c4e2eb85dd051e 0xf7a54bc473152d 0xd94458888b1542) (w 0x18ce2f586329543 0x2c562f982610bb1 0x1144227801306b5 0x2a84065846486b7)) (q (w 0x1682550c94b06ca 0x2ac22d0c651078a 0x147a58bc34706ba 0xfec23348919122) (w 0x154c0ce85389633 0x16e41a685369637 0x1b643b085f48b73 0x285e1e38a16963b))) (q (q (w 0xf7258fc54b0a8d 0x4142314b218762 0x170a592c41b1647 0x15744588b278792) (w 0x2cae20d84629653 0xd94458897b07bd 0x1c7e1e4871e92f7 0x1042596cb271469)) (q (w 0xe1451a471f8e3e 0xd1431f863d143e 0x2cc62d285c8965f 0x188237cc3c70df1) (w 0x1b643b048a99152 0x119c1eb84cc8db3 0x2cd60f5857e9667 0xf7a59bc3911375))))))))) (q (q (q (q (q (q (q (q (w 0x10bc2114b398116 0x1194065894a9677 0xe244594b3d86ca 0x289c3ac4b3f8a82) (w 0x2d061a68b388eb3 0x6da56fc35f15bd 0x10142284b438392 0x124e2498ab8968b)) (q (w 0x23fa55cc405089d 0x262a47fc5ed080a 0x24c422b498b912a 0x23a41824b478966) (w 0x2d2e0e482549693 0x2b925a6c4210999 0x2b1450f4b4f8b9e 0x1b92562c3450706))) (q (q (w 0x18aa5a8c26f0d7e 0x23bc2b385c30cc2 0x181431746618a46 0x2d5621e834a96a7) (w 0x14da5abc6910609 0x9a449747298e52 0x2d662ae8540925f 0x147a5adc6230b85)) (q (w 0x1832470c4e311c2 0xa9c3164b5d8872 0xb3c080828896bf 0x138c3bc4b618596) (w 0x100c157826e8ef3 0x1aec29485d70bb2 0x1674343867f0e42 0x19a42f6876a84df)))) (q (q (q (w 0x1ae1e5806a855f 0xc8c2ab855504dd 0x18644498327064a 0x19543a286510c3a) (w 0x1c5c3c086690bda 0x1c6c4448719120e 0xf2e09d84b484df 0x155601180cb0015)) (q (w 0x1fa22abc4e30dad 0x1204371459d87da 0x1d1619186568d77 0x13e627e84f90695) (w 0xe9444344fd8a46 0x22d40ed8630910f 0x8c45a148938036 0x135c4cc4b43803e))) (q (q (w 0x2d96124823896c7 0x2d9e0a880f302ed 0x107a1f0c09307c1 0x6ec11e4b69885e) (w 0x10144994b6b92f2 0x26b411e49339572 0x80c11b4b6d8476 0x2dc656c88a696df)) (q (w 0x17225b9c1a90a85 0x26c1ef4b758b0a 0x16762ce879096ef 0x12ca535c42f14d5) (w 0x2b22473c51f11ce 0x113a481c3551206 0x17da498c4b91262 0x227429d45f78db2))))) (q (q (q (q (w 0x22762a686d98c42 0x8da5bcc1cf0375 0x4ec36e4b7b8352 0x2dfe0cb823c96fb) (w 0x4b609681d7006d 0xc8c36e89bf13d9 0x2e0610d80688dbb 0x1032251c4a30c55)) (q (w 0x14da206c9f315fe 0xa7414348e391c6 0x175c4c482bc95ff 0x18ac31885eb05a6) (w 0x11842aa84649313 0x2e1612485c89707 0x11924fcc10313f1 0xd9c2658b879676))) (q (q (w 0x2e26064800a8997 0x2dac0dd818f0405 0x2e2e5b5805116da 0x2db25c6c8b702ed) (w 0x26e25c7c23d00a2 0x2e4e11e8b9180aa 0x27ea5cac59b0ca5 0xfbc3ce4b978832)) (q (w 0x2e6e0d882ce9733 0x62a4c1c09b1305 0x1545b54b9d8256 0x2e7e1ef83dd06ca) (w 0x15042a481cf036d 0x10441e483dc9743 0x2e96292857e9747 0x15f2496c92d0605)))) (q (q (q (w 0xd942a449af935e 0x2ea61a6853c974f 0xb325d5c3651741 0x6e40c881cb0512) (w 0x2e1c2334bad95a2 0x68c0cd899a975f 0x2ec612187928337 0x176a5d9c2690bb5)) (q (w 0x1adc1114bb5933e 0x2ee613482b6976f 0x119222cc45907bd 0xbc25ddc389070a) (w 0x2ef63178507053e 0x27c2331c66315e5 0x27c623384630042 0x2efe5d6801f15a1))) (q (q (w 0x2f0600f80210a91 0x118a5e1c5ed0c35 0x7444c04bc58952 0x54406581769303) (w 0x14004810e978f 0x2f2e4d481769793 0x2e22532ca650af9 0x2f3616782cb020e)) (q (w 0x213a4c9c9930ca5 0xe141ef4bcf8342 0x15742a14bd1946a 0x17b4240876a97a7) (w 0x97c18e83008ed7 0x25c4bb425f8676 0x79c293857a97ab 0x2f661af88ee97af)))))) (q (q (q (q (q (w 0xdca5edc3c70771 0x25344534bdd870a 0x2f7e1c18372929b 0x170a5f0c5270bb1) (w 0xfbc3c94be38ace 0xfac4064be58ff2 0x204a5f4c81317cf 0x1ad41154beb87d6)) (q (w 0x24a649487e08d6b 0x2062480c1a11201 0x1b8c4084bed87d6 0x2f3e5e787e897df) (w 0x20622cec59d0fc5 0x5b42854be997d2 0x277c336416d8a46 0x2fc61f7880493bf))) (q (q (w 0x2a625f9c4711331 0x2a6611c82370096 0x1fe45fac3ed0f25 0xa1a5fcc08917ef) (w 0x108a5fdc3170c82 0x27b225fc4bf0862 0x19ac334839714ce 0x19a44c9861a94cf)) (q (w 0x2ff60f681949327 0x2ffe3ca83ef1019 0x2a62600c3f91025 0x15344c94c038492) (w 0x25400549938b26 0x301e0bc8334980b 0x204a604c0fb005e 0x1e040c087770aae)))) (q (q (q (w 0x19a4168825d0bb2 0x1f242f680fb0632 0x1f7419e87f70656 0x302440d8527046e) (w 0x84c40e88150c96 0x204a2abc1950432 0x302e3ca8c0987da 0x303e0bf8c0d8302)) (q (w 0x744199830b046d 0xa7c49482f3130a 0xbcc173855685e7 0x301a179c29f0c96) (w 0x264c2f6881b0c82 0x86410f85c91032 0x207417981cb032a 0xc6440a864b05a6))) (q (q (w 0x2544e642f3853e 0x155c0dd82368aaf 0x24a40ca82130432 0xa7c17982eb05de) (w 0x92444b892a85df 0x2ff411b823d048e 0xcec3fb8929032a 0x60460442f38fc2)) (q (w 0x224606892a8aaf 0x26160e889290476 0x301e079814f02ed 0x8f2606c3971021) (w 0xcec3fb8c11862a 0x3e40bb89290fc2 0x1fdc11e81f70016 0x304e49487e10676))))) (q (q (q (q (w 0x304c60ac08f1809 0x135439d4c139252 0x206c408892b0a4e 0x774320864702ee) (w 0x34c409831707f6 0x304c0c080f3029e 0x261417982970542 0x19ac3f0833b0fee)) (q (w 0x2062179c2ef102a 0x1d9c30d854d12ba 0x17b429385d90f02 0x19a412e82811036) (w 0xb8c0ca881505a6 0xbcc175881d05ce 0x1fdc19e87dd05a2 0x257617980fb15de))) (q (q (w 0x30124c2c0fb05a1 0x92411b823b03de 0x304e60a8176980b 0x204c60bc3ed1019) (w 0x249a60dc7951833 0x307607d8177181e 0x1f242ed84dd1505 0x55c0a4881b1022)) (q (w 0x2a0e098866b005e 0x206438485931459 0x204460284d5096a 0x2b4419e84170fba) (w 0x15641fd8a830fee 0x19a42348471101e 0x28b609880fb0cd6 0x20644c9817913f9)))) (q (q (q (w 0x264e19e87dd180a 0x1fdc0178be11035 0x18743b387811326 0x307407d8669145a) (w 0x20640bf88c89327 0xcf43ee8c05145b 0x17b440d802f0fee 0x15624c9c0fb1326)) (q (w 0x6044094a838256 0x25744c2825d1326 0xbac1738195103a 0x205416982f305c6) (w 0x203c55f853a85e7 0x1c3c23886131146 0x137409d84b51332 0x60409587c91026))) (q (q (w 0xfec3fb881102f2 0xb042f486410c7e 0x65c335866901f6 0x25762f6881b0bd6) (w 0xcec4c2c6410fed 0x17b440d895d0fc2 0xbcc2b8852b102a 0x204c1ef8c1692bb)) (q (w 0x2540bf81810f2a 0x264e49481bb004e 0x187255fc2f30396 0x203c23888919122) (w 0x204c2ac84dd183b 0x5e40c0812b0f92 0x307e169866b0cd2 0x308600f809b0371))))))) (q (q (q (q (q (q (w 0x154c1f883251141 0x22243bb861b0caa 0x1c34384847d08f2 0x5dc09884b51332) (w 0x204c1fd84dd1842 0x60460f87c90f2a 0x303c406817902fe 0x3ec169866b0cd2)) (q (w 0x72c1718195040a 0x20544ae82f3157e 0xfc60d787dc864b 0x5543fb800b067a) (w 0x3ec5b3817702ae 0x2d9e238880e8aa7 0x34c19184190ef2 0x48c3fb87c91026))) (q (q (w 0x54418b81790302 0x7c0dc8233182a 0xb0419288110aa6 0x19a44ae8abf01f6) (w 0xbcc0e582ef0cd6 0x207417589928247 0x48e17981cb0246 0x1e52177c1530015)) (q (w 0xcf43fb42f387da 0x6c40da87dd1242 0xcec49087f6864b 0xc9449487e10366) (w 0x154e1f6892a864b 0x47c3ca881302ee 0x48c192817f0302 0x249c59e8c1c8ef3)))) (q (q (q (w 0x206c2f683ed101a 0x204c3fb84e30c82 0x4ac19e87c90f2a 0x1f740bc817f0302) (w 0x3ec0d8881d02ee 0x19a4192877905d6 0x1de609182d30cd6 0xb4419e827d0fed)) (q (w 0x24ac04d89270fba 0x232c3fb495d901a 0x22dc4908b6d1327 0x20344ae817717aa) (w 0x1e5440983ed0ae2 0x48c0bf8181023e 0x2abc1b741238ef2 0x2afe2f6881a8ef3))) (q (q (w 0x1fda5eacc010f29 0x1f7419e8c018c8a 0x2032607c123102e 0x2243ca809b0aae) (w 0x203a60fcc0f183b 0x2032611c81506aa 0x307c0bb4c2585e6 0xcec17187e0983f)) (q (w 0x744613c7f7032a 0x8f411d81f903e2 0x7e40f88c269853 0x30ae1fc8818984f) (w 0x1f8417181950492 0x60419d87951026 0x8e432287f702fe 0x303c61481cb184e))))) (q (q (q (q (w 0x307c0b98123102e 0x1f8419d8c00981f 0x48c40b8c0f01f6 0x7440e582368247) (w 0x307e31b881e981f 0x2e3c6094c278246 0x2245ff4c13982a 0x10145f94c298136)) (q (w 0x22943874bf38cd2 0x1194373834d185b 0x135c5f9880f0ab2 0x4ac09887c91026) (w 0x149c0bb81790302 0x205460e8c27102e 0x3ec0cb81b1035e 0xcf43ee82eb103a))) (q (q (w 0x2460e8b6c985f 0xcf43ee8c2f1826 0x18e43fb881b1022 0x207c07d863b0c6a) (w 0x107a609cc270246 0x18ec3fb4c1d8862 0x304c3f0833b184f 0x2652091c123103e)) (q (w 0x7c45b64c138112 0x16b45c24c2f847a 0x30c61f687fe970b 0x8d2619c09502ed) (w 0x271211ac1d10396 0x135c3ed49c587da 0xfe43ff47db89aa 0x54c5fb4c358f26)))) (q (q (q (w 0x2c0a78bf6986f 0x24843ff4c37986e 0x29f653e89f09873 0xb4461dc325098d) (w 0x30f6085800b019a 0x30fe0c5848d05f1 0x64c08582d10396 0x8b445a82150166)) (q (w 0x2ba2620c10b05a2 0xe944dc4887910e 0x221c085818b0dd6 0x8b41b88c410406) (w 0xe0c0a28c3d0362 0x33c23388b508c6 0x2c06682d102e6 0x1baa443c10b0246))) (q (q (w 0xdc41278b9d1746 0x2ba623384630706 0x2074574889d1031 0x19a440a819505ca) (w 0x72c0cb814505a6 0x119c1a6846308d2 0x33416881b1019e 0x91c61f489d8216)) (q (w 0x48c11c889d0326 0x33416881cb028a 0x221c00580cf08c6 0x3341688c3b0216) (w 0x272443c10b0016 0x308244ec9f10362 0x5cc4434ae991ee 0x2e760858c3a910f)))))) (q (q (q (q (q (w 0x207c5d1c39714d1 0x16443a78635102e 0x19ac334852107a2 0x2d8a3a7c42f0f92) (w 0x1d3c4ff4b638cd2 0x10bc2118b631026 0x20443e483fb08d2 0x308631a816c8e9f)) (q (w 0x207461dc2e50329 0x2d8c0598481048e 0x108c61088130316 0x22d41b88345068e) (w 0x1f24408874f08ca 0x48c40687b10fee 0x51c02980090262 0x221c0258155008a))) (q (q (w 0x6c44fd83fb0396 0x22dc08582c1173a 0xfac423474f910e 0x12043db48b59046) (w 0x8f44c94b9d9096 0x221c02580510e9e 0x18ac32d89f28e9f 0x11941b88bbb0a46)) (q (w 0x221e17c818b187e 0x105420d80890246 0x27c406882d10396 0x42c047800b0136) (w 0x15b24f9c74f119e 0x172c5f84c219776 0x1fe44f982e51842 0x8c40e580890f26)))) (q (q (q (w 0x26c4f880d105a2 0x233c085808f0016 0x260417c49f38e9e 0x26045f288049303) (w 0x118c1f687ff091a 0x6c4168829701a2 0x26c3fc810b0246 0x260646780890f26)) (q (w 0x26044f9817d1861 0x26c04487f90f26 0x1d3c467808f0016 0x27ce04487949303) (w 0x305a5f2c74f119e 0x15ba5f8c8cf0136 0x2fc44094c318b92 0x80a5f2c74f17ca))) (q (q (w 0x7645bd85430b12 0xa5c17c818f03a2 0x283a5f8c1b105a2 0x72c1188c210b96) (w 0x2fc44f880d105a2 0x20340478123091a 0x233c04487950136 0x228c29d4c218216)) (q (w 0x206425a854d0e1e 0x19ac29185cb099e 0xb944434c3d8276 0xdc45dd8c3d103a) (w 0x72c0d88231102a 0xd3440882d1032e 0xfec20c841501a2 0x30842318465164a))))) (q (q (q (q (w 0x26045f2817d0f92 0x22404d808f0016 0x42c3a788cf0246 0xa5c168474f9326) (w 0x48c4c982f9035e 0x264c04a823a9303 0x26025f2c1d10396 0x30863a78be50216)) (q (w 0x6bc04a8c2f0329 0x2f9461082e51326 0x5da3a7c74f000a 0x1f824e9c08f13a6) (w 0x2f963fb833b8676 0x30863ff84d70f8d 0x2f92015c0e90055 0xa7c18b40e98e9e))) (q (q (w 0x8d611a82f1052e 0x42c0b8800b03ee 0x305407481230212 0x284c0138b86987b) (w 0x55c320823d1883 0x2f9c40c4c4382ee 0x2c18a8c42988b 0x305461e817702a6)) (q (w 0xfac3d14c3d81d2 0x221c19581948f47 0xc5c20a841b053e 0x72c0d88233113a) (w 0x24003827d05a2 0x27d64fa8462910f 0x53c08189f302ed 0x30ca4f9c0e9187a)))) (q (q (q (w 0xc444fa4c438212 0x310c00581030246 0xbd2623c0e903ee 0x14640c54c498246) (w 0xbc2625c09f0246 0x204a626c48d0a0e 0x18346248c4d1896 0x3126074863b0246)) (q (w 0x2eec1b88a57141d 0x62c246862b08ca 0xa8c04f81231256 0x2a26544870e9777) (w 0xbd2625c4b3069a 0x27cc0918c491776 0x8cc168809b0206 0x1054068810302ee))) (q (q (w 0x310c0058c470836 0xb425ddc0e903ee 0xc545dd4c47835e 0xe2c0964bbb81d2) (w 0xe2e4c68176825b 0x2bbc2a9c5531025 0xe2c0ba82330016 0x2eec0be81491886)) (q (w 0xe2e07481f713e6 0x54c04788cf0469 0x1c44e8aee846b 0xbd42468552931b) (w 0x27cc04f8463131a 0x5dc04d838b046a 0x30f408180e9029e 0x221c17842358246)))))))) (q (q (q (q (q (q (q (w 0x34418b829f181e 0x40c0bb809b046a 0x27c1c58c3d029e 0x8d6074812313e6) (w 0xe2e59e8629160d 0x27d42a9c4150695 0xce408d821f07a2 0xeec0bd8183014e)) (q (w 0xc5c55b838b013a 0x240a781b902ee 0x14bc323863b000e 0x72c17c86410c8a) (w 0x119429f862a814f 0x221e2118433085e 0x221c03f8c3f08c5 0x5dc00f81b90016))) (q (q (w 0x1904323830d0656 0x2a186c1cb05f2 0xc5c0a988879882 0x48c0538195061a) (w 0x24a416081cb0216 0x3a43208647046a 0x54c0a78886814f 0x1904053829f062e)) (q (w 0xb0408580e90c8e 0x2a053c2351252 0x249a186c07f010a 0xc24074488787da) (w 0x8d4494810b05a2 0x30fc0ec8542931b 0x108a4f9c46313e2 0x27ce04889f31416)))) (q (q (q (w 0x25c0108b8714f9 0x191c29789f30016 0xa5c017817d0c8a 0x29c577830d05a2) (w 0x24a407481230216 0xc4c46749f3846a 0xb4407489f31417 0x29c11a89290216)) (q (w 0xb4450580e893e7 0x8d4494810b014e 0x29f60b7818a9417 0x8400581530086) (w 0x10bc21a843108ca 0x10e211830d0216 0x150c0ec862905f1 0x2444f886450a5e))) (q (q (w 0x118c23380210016 0x27cc50586470086 0xb445778297131a 0x48c07480a7005e) (w 0x10e11a89290216 0x134053c0210015 0x2c50982d0931b 0x26344678153061e)) (q (w 0x2272187c10b08ce 0x5dc0e58ae902f6 0x53c13e8aef13ea 0x42c18780070012) (w 0x60c08d83d0861f 0xe2c04e83bb02f6 0xbe455b834b042a 0x14bc1008193042e))))) (q (q (q (q (w 0x5dc0e5863b0c8a 0x106420a841b12a6 0x240a7827d15de 0x10c187810b000e) (w 0x48c07482351252 0xeee18882d0861f 0x5dc026800b003e 0x8d449480430216)) (q (w 0x10c18a830f01d2 0x840bb404381d2 0x1c541ea40e98212 0xfb43d042358cd6) (w 0x208c1f6879a861f 0x1f3c271884c8e2b 0xfb441147cf8fb6 0x19ac33488908fb7))) (q (q (w 0x2eba448c4810bda 0x19a447f489d8c82 0x2a0247fc4770cd6 0x3245fd49538cd6) (w 0x1bfc5a2498d862e 0x27ce29387ea8dff 0x27d63358a89096d 0x214a505cc2b0f29)) (q (w 0x208a540c8251732 0x1e8c3cb4a8987de 0x1e8e5408797938a 0x27161a283470a15) (w 0x8ea3e8c7cf0fa1 0x150a540cbc10366 0x19143208ae98a5e 0x74011823a9733)))) (q (q (q (w 0x163c31e852c975f 0x18bc1c48a5a8b1f 0xf0c3c54a5b8c5a 0x194410581c30522) (w 0x70e33885bf0ca6 0x2de14680b71579 0x172a105c55d0b89 0x9342e5428d8ad2)) (q (w 0x199414f862c8523 0x1adc38245c58c0a 0x2af61cb84b68f17 0xdc2393c7270a6d) (w 0x2fee2118ab1000e 0x18a40ec83890add 0x30f60f3857a9857 0x1b261fc5650a85))) (q (q (w 0x64c19b4c49808e 0xf1c50f4335866a 0x204a19bca3b06e6 0xcc43324c4d81ae) (w 0x22943c34c4f8a02 0x10145a348a58a4e 0xcf409d8a7298a3 0x1fcc23b87ac867b)) (q (w 0x314e10f85c894e7 0x25408381af0051 0x11c423b87b898ab 0x1f0c239885698af) (w 0x12043da4c5998ae 0x34414447b5906a 0x25b22f2c29d0bca 0x257c40b496d85f6)))))) (q (q (q (q (q (w 0x267c2ec85db0a4e 0x20341aa853b0e4a 0x33440d81770136 0x6c440a896d14ea) (w 0xb34167825d032e 0xb1c11e496d8bd6 0x41c080800b03de 0x14ec1aa8a2098b7)) (q (w 0x133c32a87770e46 0x17ec40f83230a46 0x17ac0be87c90cd2 0x288640a81970a96) (w 0x18bc21e865b0c19 0x6c45ee8a210a46 0x5d40ca8c5b0596 0x18c42a5896d020e))) (q (q (w 0x2032510c80f0c5e 0x149c1aa88171642 0x1ddc39185390a76 0x205429184cf0caa) (w 0xb2c19181970362 0x181414e881b103e 0x5d40058a2115e2 0x19a44b68101020e)) (q (w 0x17ac0be87c9101e 0x25b6318854b0c5e 0x69c2b485111799 0x25b60c1863112da) (w 0x41c0058c050a21 0xb940ca8a218202 0x274c0054c5b85d2 0x15ac1c2838d18aa)))) (q (q (q (w 0xb440bb80cd180a 0xba4172819518b6 0x20442b386ae93a7 0xfbc1cb85231032) (w 0x14dc39586f507aa 0x27d2602c54b0a4e 0x137409d858f0722 0x8dc40f8811043a)) (q (w 0x205c0f886370c86 0xd54140881b180a 0x26c0ba880d05a2 0x20544e98071182a) (w 0x5f43e4880f0cd6 0xb940ca81830f2a 0x25724e9c96d05d2 0x2064617817507de))) (q (q (w 0xbec4e9855d0a22 0xb940ca81830f2a 0x20424aec96d05d2 0x257c321881f11da) (w 0x177c29789d38c6e 0x17ac33586690a86 0x19ac33489d293eb 0x301632d852293a7)) (q (w 0x206262dc2fb0c92 0x194c2c8859311aa 0x316c31c881f0646 0x19a42eb87810eee) (w 0x235640b881b0bd6 0x18e462dc4a30a45 0x149c46a84051022 0x206c2f589d3102e))))) (q (q (q (q (w 0x1f2431589f5102a 0x2356407881302fa 0x23542f18a2105a1 0x6540c1895d0c56) (w 0x204c4b682e905ca 0x20341c889b88bc7 0x13742c98a6714d2 0x18f440888170276)) (q (w 0xc8c33586690c7e 0x235640f881918b6 0x235646a82490b95 0x20324aec625180a) (w 0xe441cb82f785ee 0x14e439587110972 0x206c293813b080a 0x18e431a88171022))) (q (q (w 0x2c724e9c66b0c6e 0xa5402d84b5080a 0x130c0b381691022 0x283a02dc4cf0262) (w 0x16c0bb82310b92 0x133c32a86570b22 0x1a8c38889070a46 0x14ec396872b0e4a)) (q (w 0xc8c5bb880d06aa 0x152c5ee89d3103e 0x19ac334895d0c56 0x5f43e4881d101e) (w 0x20540cb81830f2a 0x6c416281af00b7 0xba417281950bc6 0x11d440e881312da)))) (q (q (q (w 0x203c23b846d08e6 0xa563d8833b08d2 0x204c2f384bf0a45 0x305440e88cf0902) (w 0xb342f280d10c5e 0xa54085874f08c6 0xcec17d84690f62 0x31643da883c852b)) (q (w 0x130e14e82ca897f 0x13ae27583ab0999 0x178e23083851461 0x1ef2396ca7f0a71) (w 0x8da3a7c85108e6 0x16cc33247b5809a 0x264a2d9c34909ee 0x203a14ac2fb052a))) (q (q (w 0x18c440e84710926 0xcc1a2838d070e 0x11a416781a7035e 0x2d9c40e438781f6) (w 0x10d422085590c5e 0x5e41c3812f0536 0x3ec166846902fe 0x264c0918be51026)) (q (w 0xa540c0829505f6 0xa6e0498b9e852b 0x17721c3c7b50475 0x10d62028b450eb2) (w 0x124e0ea81cf0475 0xf7a3acc921119d 0xd145e847b597ba 0xd141dc83dc907b))))))) (q (q (q (q (q (w 0x25be080896e92bb 0x12fa4b2c08f12c9 0x12e24fac4690c62 0x19ac1cb8527185a) (w 0x299e49081769443 0x101429e894508ad 0x12924a2c66b0a4e 0x29aa534c3450692)) (q (w 0x10f43314a6b88b6 0x1ae024806a8cc7 0x27b236bc66f0dad 0x144c5a249ed8ce2) (w 0x2c7660a892894ff 0x311a5a2c1f116c9 0x14545644b9f821a 0x2b4e0038ad29593))) (q (q (w 0xa6a3c4c5150f11 0x19c436e429b800a 0x19d633a88aa8dbb 0x1cea359c66f0d65) (w 0x144c498473b8a2a 0x24c62898b469157 0x2a5a542c5171509 0x144c55c4a978a1e)) (q (w 0x2c5e2488b169573 0x1b3a44ec6471139 0x144c49946cf8a2a 0x240e28b89029267) (w 0x31423b5c66f0ed5 0x145c54e4b478a26 0x2ab600e8aac953b 0x1dba5e8c1af15a1)))) (q (q (q (w 0x2d8a3b7cab90bda 0x149c29c4c05880a 0x29c60028a70985b 0x311e013853f16f1) (w 0x2386335866911c1 0x20c4628c3ed0f51 0x1e3c1f687ca98b3 0x317e19188e098bb)) (q (w 0x154630c2170405 0x26c4dc82390b0e 0x317e14a8c5e98c7 0x318611b838718c1) (w 0x10c40d8a9d101d 0xcec14a82cd0c6a 0x319e31c881098cb 0x2c080827518ca))) (q (q (w 0x319640688170676 0x233c1ba89d3101d 0x65c047823900a2 0xcec0d88815035e) (w 0x31943e482fb1326 0x152c631859102fa 0x6540d888150b96 0x31840d785ad034e)) (q (w 0xbec4c9833b0b92 0x274e0bf88d286eb 0x80c02380b3071a 0xfb43ca80890472) (w 0x16b440683751026 0x17242e58c6318c2 0x274a1bac2fb1326 0x11c2da80b3068a))))) (q (q (q (q (w 0x22411c82170406 0xcd415549d398c2 0xb1c2b680db0c46 0x290c0c0817d058a) (w 0x6540bb83450692 0x8e410b80510b6a 0x69c0d88009011e 0xb94166433598c2)) (q (w 0x6541a282750ada 0x16c4b64c658b6a 0x184445384271706 0x6c42b6834b06e2) (w 0x6bc0058101034e 0x25b619d82fb1326 0xc8c293872d0dad 0x133c53a87c91036))) (q (q (w 0x148c40e82f902fa 0x25b41c485670302 0x40463281930b5e 0xfa440983350016) (w 0x20544e9879507da 0x65c0d881a7035e 0x152c6318c61101a 0x264c19d85cb0b92)) (q (w 0xdd440f881705f6 0x8540bd8c48866b 0x15b41c680b3068a 0xfb43ca80890472) (w 0x69c36d8b77101a 0x22461242158362 0x85411d809b06eb 0x264c5ba8236842b)))) (q (q (q (w 0x14ea396c33505f6 0x190c4e2496d86aa 0x15b44b9852302fa 0x169439681b1034e) (w 0xcec10a88130b92 0x85619a82fb1326 0x2a344c1010d11 0x8ec11c81af03f6)) (q (w 0x2a540ca472d982a 0x243448bcd034e 0x25cc2d48c3a92e7 0x172c10a85690b92) (w 0xbec4c983350e5a 0x2afc30e42158676 0x16a61cb8902866b 0x17a44b9c0cf02ed))) (q (q (w 0x2c06889fa93a7 0x6e254ac043059a 0x218a55fc289000e 0xb325c1c83106aa) (w 0xdc42324c3b8532 0x318e00e82ce9893 0x65252dc1b114b5 0x296c00585ff03de)) (w 0x8ec11c81a7035e 0x52dca75182a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,218254266155014),(13,109412682498185),(21,46524764892700989860755427303318700039),(23,1094477526070509718),(33,14429921343),(45,1410064282317896805247320395069539670397882568004799553595),(51,9334975834338937225364),(53,111611974123661),(83,109411206029450),(91,1378133375638200343),(94,130869245464505973024653331),(107,16912490593),(116,118210855911559),(140,977398780709625990),(141,1135030266232520860),(145,12416393279),(150,119309427933321),(182,76170628652458287556034715),(198,222104838832168),(205,31131758528153741401669642),(225,63145794036037720617211347521329856569),(244,32340684347767820887670790),(261,1121528814205984944),(266,132502962823227),(282,227808473316528056540720521230),(299,131953275027600),(300,95),(303,11585118260682304167978),(311,7160000111673110308158931550593053),(326,136905372336297),(328,132506721837225),(330,5973205051),(333,968387731553378443),(343,309521584070553927758970847288),(375,102814740267142),(377,9664471119),(378,136351858475160),(379,111063963394126),(382,109411771653769707727052827),(390,9799082127),(391,1053921484756230223),(402,127004801458239),(406,103914385932346),(410,113647955844436297746415672),(411,579425459774628592790361669766),(413,12214329403),(414,316941063208429071974319644701),(416,1751934893556154414),(417,34457559077345613054541842),(429,6937391252185562137352696987500616),(433,1035929630799093894),(442,113261442883681),(451,96768768655499),(453,75264155684704447117074579),(457,27506161805062804009533446),(463,93469629595694),(464,3911088088881111302154),(468,128658296430691),(475,1067481768373346442),(477,842273747109200022),(485,104575551798932480008347677),(496,932356186829086859),(504,100616522227758),(515,27506272503542194532073478),(518,623997044361407791259610415304),(519,7627077366491404415415201427030088),(520,1117025214578606280),(538,284755831186615783449415794710),(547,13893189783),(548,16175169585),(549,136343267500057),(550,91277847263391892178780174),(553,131949784834155),(556,977399330801049742),(580,118211795427475),(585,128104850071694),(589,136903761952921),(591,123709622419609),(593,9298280542513307295960),(605,113643749955257344492765209),(607,1117015867252736089),(609,1103483076057931942),(610,136904768684149),(611,8486326530506415587462),(613,73148055835488931839885447),(628,1532018),(629,8302021236950171861131),(631,3099395317538511470598),(632,134154915610744),(633,257522660594037598166517596182),(636,123709890822301),(638,123709555277981),(640,139103053611165),(643,136905573990569),(644,118211594494102),(648,75264487681039784630943883),(681,968389932053233811),(682,116009685147786),(683,10268303377),(684,118761685926041),(687,1135039612953878729),(711,1062978720112394410),(718,1008919578443644982),(719,136904298954965),(720,7707632599820903830494030546501704),(724,284758551601751309691831050254),(729,626471413208890032881357258924),(732,13208765035231608365154),(738,9335174027362191507637),(753,8597218685024632193230),(754,134704335896755),(763,62476312257366017395436919340032163912),(775,1135043461982617785),(793,1121523865061097589),(816,1139547611097473240),(817,134706416558269),(819,930969599781064652067789275161),(822,237503102304318),(826,36574286196931022201487422),(829,213856219643910),(830,102261762416683),(831,213308745809960),(832,129204361674891),(833,222652312666118),(834,224851335921670),(835,224853617901608),(836,101167352160403),(837,13893157015),(838,38690090862203211029659704),(839,12654745688531666354198),(840,3547451),(841,1914089222441615402),(843,3547409),(844,216057524879400),(845,3514649),(846,3547417),(847,3186971),(849,3547421),(850,220455571390504),(851,3187015),(852,3252597),(853,218258695880776),(854,1139547611231617208),(855,123709890977992),(857,37783396492988639521259576),(858,38689094494803009225408526),(859,3547439),(861,4612231007314721095705),(863,3350835),(864,4722803383716721393726),(866,38689094629935189986885658),(869,3547447),(870,172077059768360),(871,38689574245281106435366974),(872,4612122917624525439038),(875,14020088512500852293692),(876,316949223900487379383126261798),(877,136355079839911),(878,309519165923766777377276010522),(879,1121520016703504534),(880,7896138818633998917771),(881,563003285842886718),(882,224306009833544),(883,1558361479949893724),(884,9187564044322335940742),(885,8302003222551797006486),(886,3088719),(889,3481935),(890,3514703),(892,121510196502728),(893,3383639),(895,2596433184796368979650289248952342),(897,12655551931824233791558),(900,3383643),(901,3416411),(904,3514715),(906,981897978128900186),(910,3514721),(911,76171477306278366437531848),(913,3383655),(915,1508763056686776390),(916,1400676665629884486),(918,1058446529558601874),(920,198467486580808),(922,3383659),(923,1135037413930541228),(925,32342381650910976496230442),(930,114852675792881974466011165),(931,200664362090536),(932,76171477306278366437540040),(934,3481969),(935,8634085116382599127127),(936,7505387856700126030729720984199195),(937,1612416766616289350),(938,1670894292203814954),(940,968376736503939206),(942,94905288935628472513347613),(946,824256598411174023),(949,309521584070576447955929595929),(950,3449191),(951,2596457950851484363689409118781496),(953,190773858123838),(954,132505983885488),(956,69823804974949734867583110),(957,113809789468811),(958,73752592532275843088703636),(959,13356005721448725102666),(960,3383667),(961,228707009282110),(962,230906032537662),(963,233105055793214),(964,316947410474810426097557692478),(965,2810159),(971,131955220938849),(977,131956429406352),(986,8597218683924583137414),(999,1135026963334570077),(1000,1135030266030686301),(1003,8855419025868775497821),(1005,981897974974726161),(1054,9298244509316563935374),(1083,95667176218673),(1084,118761685925959),(1085,2548015),(1086,69519986937908557633470598),(1087,113813010866315),(1088,9150621011627119288416),(1089,9150621011629736509529),(1090,9150666047626010296409),(1091,80273946189841),(1092,3449209),(1093,118761685901447),(1094,3383599),(1095,1085494518957400233),(1096,309521584070576447956130922521),(1097,1121515067826962569),(1098,227057741840446),(1099,16107307087),(1100,113810661818503),(1101,194072393007166),(1102,968382784086392978),(1103,3383611),(1104,3099395317540793450536),(1105,3481959),(1106,316947410622438425180156444710),(1107,136904298930380),(1108,38690090808160015501213752),(1109,27506309415048039130251290),(1110,1612380482732572742),(1111,100617260548153),(1112,127008023109834),(1113,9150666051479267770566),(1114,1080983771161567322),(1115,13892804747),(1116,1058448728514674830),(1117,91277699689437103546294314),(1118,3449203),(1119,113812742398087),(1120,235304079048766),(1121,113808983547975),(1122,13892698183),(1123,13892116495),(1124,9664602209),(1125,11677458491),(1126,91277847263391892245962766),(1127,118209782169742),(1128,36573880323514957748928556),(1129,109962371203209),(1130,41875732761688347537956920597972213789),(1131,837771247731761298),(1132,136905372786864),(1133,139104396075240),(1134,1044962122311065775),(1135,8338468814851498491950),(1136,37782916796574629567627293),(1137,13208954180917661319217),(1138,3449143),(1139,316941969976585272188461531210),(1140,2842939),(1141,3416379),(1142,316950433268988321034756644893),(1143,139103322218696),(1144,1135039612953886941),(1145,3481903),(1146,8264798949191549976654),(1147,1040449725517127830),(1148,14698111110),(1149,3383607),(1150,3449175),(1151,309521584070549423609587621913),(1152,316943783365179566349508534286),(1153,284757342233196325944452268046),(1154,1040432131183337622),(1155,3416445),(1156,1121530462063755417),(1157,9187573042176412975271),(1158,8486331036855090684078),(1159,113811198787734),(1160,12765709902292852490266),(1161,113811266068650),(1162,213310893555784),(1163,842269349062525062),(1164,986407080079573139),(1165,113809252540550),(1166,1040449725315760270),(1167,102814740201606),(1168,12550627462),(1169,96217603424395),(1170,102816082477195),(1171,9799065678),(1172,12215238719),(1173,100065155334207),(1174,153522700935649406041897353242),(1175,34758831188952051053969430),(1176,27808651550416138681237526),(1177,34760011924706101771681818),(1178,16644055165),(1179,139103322177736),(1180,9335174030110500782264),(1181,127008023109774),(1182,1139547611231748312),(1183,16644055153),(1184,139104395829424),(1185,16644833409),(1186,2332742054721546724482533413928982),(1187,1544791853705510950),(1188,257522661479598424338324570134),(1189,1040450275608510671),(1190,9187491977934419378315),(1191,1044962120432017583),(1192,1040432130981970062),(1193,227808473537925018619830550550),(1194,8929260079443331440723),(1195,842269348726947979),(1196,133055537406035),(1197,12550070355),(1198,8634058125027780444298),(1199,15771295827),(1200,13208413754460270542886),(1201,8634085096041432768608),(1202,102816149790859),(1203,9335169526511208865992),(1204,132506722082989),(1205,972895731307430035),(1206,13208337187767973437478),(1207,102816686727315),(1208,842274297670213779),(1209,116008544264334),(1210,113643749973274493660627000),(1211,127007485706375),(1212,96218677321870),(1213,8634116677871190270156),(1214,16174678125),(1215,132498466873393),(1216,614074481362280254979976519743),(1217,118211392954503),(1218,1990714),(1219,833263249520951440),(1220,41376927422658410936198717563786805270),(1221,316949224232528776009641082936),(1222,56826413423925238221193367),(1223,14429642890),(1224,113809588076679),(1225,12483674175),(1226,9664602191),(1227,11474154062865580212238),(1228,38689205310399632647012378),(1229,1918659564040838266886),(1230,113643749955256794804297784),(1231,3416435),(1232,16174129201),(1233,16175136877),(1234,120410415939723),(1235,100615448510598),(1236,12282159242),(1237,13651153631026661179442),(1238,1053944579265749130),(1239,1364650067902414890),(1240,1116994424494465176),(1241,1117027414004408500),(1242,14430101639),(1243,10335928343),(1244,13893189807),(1245,13893189767),(1246,13208332681418425950255),(1247,3121467),(1248,94904919870141509616984090),(1249,129207314800782),(1250,1135028616763613340),(1251,287236849347507371761057022026),(1252,1837521979918901324),(1253,3481963),(1254,103915594293390),(1255,106390195037559124554121241),(1256,8154037394664548139070),(1257,73753441132023584887300238),(1258,13355929156954310008879),(1259,3416427),(1260,2974007),(1261,35063092006408789468790858),(1262,1035925232752582790),(1263,38689094494810157191938090),(1264,132506990731465),(1265,1008920126454694031),(1266,16175136817),(1267,16175169641),(1268,113809252540554),(1269,13892706350),(1270,14020088508102268911676),(1271,1925210),(1272,8486470663288824971407),(1273,8486321992267675230262),(1274,8560298174177856389209),(1275,38690238350587407786033181),(1276,120410952851598),(1277,8486470663288824971398),(1278,85770296074299),(1279,123709622509772),(1280,209465555796030),(1281,116008879734918),(1282,16107970639),(1283,1013428127551529110),(1284,123709555384531),(1285,16107307105),(1286,1013428127551553686),(1287,16106774545),(1288,38690238436163497690366014),(1289,118211594215559),(1290,1794106),(1291,121510599155912),(1292,13208386729563971436582),(1293,9597706286),(1294,15680250435441051353126),(1295,1053962173465329862),(1296,19109822912278910582534009236425588762),(1297,747680009636225049),(1298,1080963428250878096),(1299,3514711),(1300,38689094494810157191938074),(1301,38689094494809606832078874),(1302,16107380833),(1303,38689094494807957900247062),(1304,8486475169637500305608),(1305,1121530462130856089),(1306,1135039612953886924),(1307,15101296729),(1308,15975159621249294188566),(1309,1035945575932575944),(1310,75264635363109005894017224),(1311,136904298954967),(1312,8486331036855090659496),(1313,130307229155533),(1314,13208413754460270772294),(1315,824256049930616982),(1316,950360688727310483),(1317,75264192600716640590938286),(1318,1044962122311065769),(1319,1121523315976364201),(1320,13893189777),(1321,8560329705974331457736),(1322,1040455772629418119),(1323,1121530463808970968),(1324,8671005660219757420744),(1325,75264598469595566888583343),(1326,891425031574052344718489616454),(1327,4462635249165255837419295248351370),(1328,15348267596606889328728),(1329,136905372827879),(1330,13356375032561155268650),(1331,102814404690054),(1332,1008925627905581208),(1333,119861331779735),(1334,1053937981860438159),(1335,127558852591655),(1336,981886983818403975),(1337,9150404799260976144438),(1338,133603012305043),(1339,9298280541963685781725),(1340,100615380738099),(1341,1878060425422848074),(1342,554663635456598577389639958668),(1343,12618090910408166268950),(1344,1040455770549117063),(1345,118211594363033),(1346,2170475350252355925755882562535503),(1347,4650209049288385189583074884517069763633700946),(1348,981897976048467985),(1349,8486466158039527440518),(1350,8486466158039729242251),(1351,579425459663930110101102878920),(1352,70730646931632093518201032),(1353,517286693199637728055689100903967705489437),(1354,569517405434962012344515870783),(1355,12618009843415447429145),(1356,792729753094414482),(1357,33853797224871843798024232),(1358,284758853980834210783664201807),(1359,1035945575932559499),(1360,127008090284239),(1361,118761685434451),(1362,1085496718383251629),(1363,1035943925054292115),(1364,73148498570860252624249006),(1365,3039579),(1366,118211594018951),(1367,127008761258150),(1368,8929206035155875692742),(1369,8929264583050610270409),(1370,1085494518957547718),(1371,1121523315976626377),(1372,12618090910408166268998),(1373,132506990485703),(1374,104576031423286146071388186),(1375,599232499111751435999570624679),(1376,198465338834984),(1377,127008090284167),(1378,9335137988668561154249),(1379,828762947153215635),(1380,103367400792108542938767439),(1381,1094477526137757862),(1382,1139547611097555175),(1383,8560329705972183711912),(1384,8929061901822569136274),(1385,1089998115900416135),(1386,136905573728345),(1387,136905572950073),(1388,132506923630797),(1389,1121528814004502732),(1390,136903762043084),(1391,1121523315976560841),(1392,8560329705974532849870),(1393,76171514204273961841959128),(1394,9298280542513911234761),(1395,1139547610493149365),(1396,1089999768255258790),(1397,38689906390261073732845630),(1398,132506721919145),(1399,842273746773524627),(1400,1121529912375042229),(1401,1135041812513849533),(1402,1121523865061089449),(1403,1121523315305275561),(1404,1121528814205862057),(1405,15101263965),(1406,1121520016703463627),(1407,1103514961828012178),(1408,1139547610023649480),(1409,316941969976585272188461465626),(1410,230284353173706338266110836742),(1411,1044962122311327951),(1412,1035947225669820618),(1413,13208765036330985783399),(1414,1121515068766748853),(1415,9335174029561080512725),(1416,134704336044232),(1417,921139219441970303187357958226),(1418,13651153627726985224245),(1419,9187568539678377894089),(1420,118210788769875),(1421,13208413748962376736809),(1422,100065357193279),(1423,127006881923177),(1424,129206508961931),(1425,972895731106373779),(1426,1094493471136735379),(1427,132506722083019),(1428,9187564043225576104141),(1429,1094493471136465043),(1430,1135039612953886923),(1431,1135040712935071945),(1432,139104396075184),(1433,544759813907237043329574289551),(1434,13355924648406880313355),(1435,13892640843),(1436,13893157009),(1437,1089990971155439762),(1438,1040450275608486035),(1439,9150666051479267909830),(1440,13892722759),(1441,100067437764751),(1442,1085496714558021774),(1443,34760011924705551143452694),(1444,12802319643320634392602),(1445,797232803100287120),(1446,599229478014840648822615654546),(1447,9298280541962477576307),(1448,207996898847108949220239237138),(1449,1139547609419415733),(1450,134705007132872),(1451,15975159623998677270554),(1452,1121528813870399686),(1453,1121531013564825817),(1454,1135041812513890484),(1455,1121523863249158325),(1456,8929061902373466046630),(1457,29319808829438024038457370),(1458,1085463729074946190),(1459,117655865139289),(1460,981904030141407378),(1461,8486322025257252274310),(1462,8633913992245169733770),(1463,70729023428980979902234762),(1464,9187564045425740357849),(1465,1044962122311000233),(1466,132506923172011),(1467,13893157039),(1468,1049465169229701254),(1469,1040428282691272873),(1470,94905289007702009469853725),(1471,96218677100583),(1472,797222905616375946),(1473,9298194954321929101383),(1474,139104395583661),(1475,73148055835491134084399250),(1476,98416425255046),(1477,579425458483194356600140841094),(1478,113809520967819),(1479,8633913992245169840270),(1480,113811198926987),(1481,932341341274357899),(1482,114852675792886373519163437),(1483,69521315270132641979064454),(1484,127558852501670),(1485,1040432681274695830),(1486,9150566928848098377817),(1487,968374537145409671),(1488,8523413684433464967302),(1489,2596457946922180315549132560752669),(1490,1630427866859126826),(1491,1040455773166624934),(1492,1612398074918617126),(1493,69823804979453883109982342),(1494,599232499111764944048062873734),(1495,96768768532615),(1496,6862837375892594237487),(1497,13651113095329265180727),(1498,1878064824006098994),(1499,15975159617400802197542),(1500,93695994050526330485137446),(1501,7932933213844915060799),(1502,9187577545776375971992),(1503,599232499111764944048062873743),(1504,127008760782983),(1505,113643749973274493660758072),(1506,614085967264501865862002835606),(1507,120410684416142),(1508,963870386017198219),(1509,100615649869962),(1510,101167352037514),(1511,8486511180284925698087),(1512,73146875099735434166681735),(1513,1121528813870399654),(1514,15033565297),(1515,109412029912708484048576559),(1516,9335092956520846581959),(1517,1053963823470960778),(1518,1049465171377447046),(1519,1035947225669755014),(1520,13651113095330943262770),(1521,136905372827849),(1522,12483739711),(1523,13825351777),(1524,16107962574),(1525,15033311311),(1526,16106922063),(1527,981853444753784894),(1528,5030609566225640842468400150265994),(1529,299616249703458678613350015002),(1530,837748702038319162),(1531,927843787484176442),(1532,7600896324115890970682),(1533,4908912642396202648349303235002568),(1534,842272098110234792),(1535,13825605745),(1536,1925178),(1537,8892118868581959295122),(1538,284755528844466903999616098330),(1539,102814606057614),(1540,15033032721),(1541,15033565263),(1542,119853948723275),(1543,101716571013289),(1544,842269348727054478),(1545,96216864923727),(1546,11745247375),(1547,13825220625),(1548,15034073105),(1549,15034073232),(1550,995415378779332754),(1551,1925244),(1552,8264979100320718872634),(1553,126458199138375),(1554,13825605729),(1555,2072634),(1556,11745222769),(1557,131957033476281),(1558,13208386729564038815782),(1559,6862977020473640075402),(1560,9150648038178524889256),(1561,96217603424391),(1562,1008908580776976442),(1563,7600756695484408275002),(1564,1008891537675518010),(1565,851281496925184150),(1566,13355929156955920621615),(1567,1121523315976249510),(1568,73148055835466941607329927),(1569,118209245298823),(1570,16107815009),(1571,128106460790951),(1572,69521204589668203077222534),(1573,492728548786953075409384194062),(1574,16913268865),(1575,9335151509361906786461),(1576,1134986279256858703),(1577,132503836164269),(1578,891813343278465159),(1579,1008889887535603799),(1580,1135020365459718241),(1581,9298280542513307328728),(1582,927827294809759772),(1583,4612172460517686206493),(1584,8744810635517526139046),(1585,828762947891355783),(1587,2072666)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523274,get4 s2523274 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523274 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31963e4817b1191 0x1f2262fc59318be 0x317c409817d11aa 0x205c40f82fb1326) (w 0x65440c823903e2 0x18942fd82e905ca 0xbec4c98a5b0c4e 0x2064614833b042a)) (q (w 0x17ee10a82fb1326 0x2356080828105a1 0x31a611d8c5f982a 0x31ae17d8c291325) (w 0x7bc29589d30015 0x17ec635823903e2 0xba40ca82c1058a 0x85440c8a5b05ca))) (q (q (w 0x264c63481b1035e 0x20622fdc33b05f6 0xbec4c982151852 0x296e0f8819493a7) (w 0x2884166881705ca 0x2c40880cd080a 0x5dc098805111f2 0xd540d781a7032e)) (q (w 0x264c19d81b1102a 0x287440b4a2185f6 0x40422a872d0e02 0x19ac1aa8a2101c6) (w 0x8e42fd881b052a 0x8ec0d88815032e 0xbec4c9833b13a6 0x233c0288a948bf7)))) (q (q (q (w 0xf4c2fd880f0216 0x8ec0d781b10472 0xbec4c9833b13a6 0x1cb64ae83728bf7) (w 0x6540f88a1d96ee 0x5141668bbb05ca 0x14447c800b019a 0x6bc0d381b102ee)) (q (w 0x288617d89930676 0x2c5ddc05507b9 0x17ec4068a210202 0x274c11d81af0472) (w 0x17ee17d89930676 0x274e1f781830f29 0x2a64510c0510015 0xb3c06681af1533))) (q (q (w 0x2882614c043059a 0x305411d8239035e 0x2ddc4064a21819a 0x1c8c29d834d06aa) (w 0x20542a686210ece 0xb340cb832505a6 0x207414a866905a2 0x2064614880f1442)) (q (w 0xbec4c985fb042a 0x40454c4a218676 0x264c19d8a21020e 0x19ac4a44a2185f6) (w 0xd341aa82f69293 0x15440a854d1292 0x8ec11c81970362 0x4044078c150016))))) (q (q (q (q (w 0xa5407181070216 0x207417d89930676 0xbde2fd82151032 0x20346098a2102ee) (w 0x264c51082f7121e 0x85610a881905f6 0x15ba17bc5890a5d 0x253a2b7c543155e)) (q (w 0x209a2c4c54b069a 0x20ba2fdc79f07de 0x1a240ca4a2187da 0x218c2a688749533) (w 0x1b6633486d89827 0x23c21188f9119d 0x27ec2328a95085e 0x30a60d881af0216))) (q (q (w 0xb22634c55d0c59 0xd4c2034c6b84ea 0x2a636c35906a7 0x2c0a637cbcd035e) (w 0x204409d8b0389ae 0x5ec3e48c6f075e 0xa5433586690d12 0x91c0ca880d0676)) (q (w 0xe4410a88cb0496 0x243c162823c98e3 0x31ce4dc88b700aa 0xcec17d81071301) (w 0x20542a686d89303 0x4041688bf1032e 0xa5417d89810016 0x48c16988cb0676)))) (q (q (q (w 0xb9414b8c73103a 0x91c0ca80890676 0x2ddc1a682150496 0x20344dc8c711196) (w 0xfe41f588cb0f2a 0x2fc654c8c6e8db3 0x5640d783ad16d9 0x184402d4c718016)) (q (w 0x22ac1c182f907fa 0x96c40783730326 0x20440e580430362 0x3340a882cd05a2) (w 0x5f40988c71000e 0xd341c8890f0302 0x26c5bb89b91352 0xfbc1fb880d1026))) (q (q (w 0xcec14a82fb0f2a 0x1b642db88cb042a 0x16c0c1881280b7 0x18c440e405b8db2) (w 0x65c1c189490a9a 0x203c37088150f6a 0x233c4a8823d01c6 0x22dc1a68055121e)) (q (w 0x20345bb89b918e6 0x204c0c1879507de 0x1436c833b052a 0x16e02d88cb011e) (w 0x26421fec4051155 0xa7416646d98132 0xc8c36b4c718c5a 0x217c2a6887098e7)))))) (q (q (q (q (q (w 0x1de63bc854890e3 0x26a44878101158d 0x4040bb4ac798de 0x31de1cb84b898eb) (w 0x269a63cc9b90ef1 0xa5c17282d11302 0x9240ca833b179a 0x232c02d8819049a)) (q (w 0x23c5c94981842a 0x232c19d81b11302 0x15ec2c889e09727 0xdbc22a87011396) (w 0x206414a866b069a 0xcec467880f00b6 0x31f61cb857e98f7 0x18fc3b388110e6a))) (q (q (w 0x31ec4a7854b0c42 0x1a0440b82950cd2 0x15463c852503ba 0x38c172881d05a6) (w 0xa5c1688b93101a 0x233c1268249032a 0x14047823d00a2 0x16c40c81b11302)) (q (w 0xb2c19d82151196 0x233c63c852f04ee 0x1a0411e805500a2 0x6544c08005011e) (w 0x6c440c8249049a 0x16c46582150676 0x170c1e78a349727 0x15c2a586350c7a)))) (q (q (q (w 0x65c11680e31292 0x9dc00582cb059a 0x9240ca829514ea 0x20341aa8215049a) (w 0x16c40c88cb1372 0x233c4078b93102a 0x5f460443cf8676 0x163c2d3806f18f3)) (q (w 0x93c3ca82491726 0x854465805b1032 0x2c4d48c6a80df 0x15a635c22d03f6) (w 0x31ac0bb89a900de 0x8541268249032a 0x232c19d89b9101a 0x15ea037c05b1032))) (q (q (w 0x152c11e81dd1346 0x272c29e8537032e 0x19ac22a87011146 0x232c02d8819052a) (w 0xcec467880f06aa 0x268e5c988150a4e 0x206c0378817136e 0x232c4dc880d079e)) (q (w 0xd1c1a4874880df 0x18d431f841f079f 0x4044d1881b0bd2 0x205c295817701c6) (w 0x233c5c989b9101a 0x1bc17282a3052e 0x93412481950676 0x854465805b1032))))) (q (q (q (q (w 0x26a41628680936f 0x232c03789b702ee 0x160c2e1406f8676 0x20341aa89490a96) (w 0xa5434083b1032e 0x203c465805b1032 0x5dc071833b119e 0xeca4dbcb93102a)) (q (w 0x206c2a5863f164e 0xf4c1aa89a31292 0x203c02d8819052a 0x26dc40b80e3119e) (w 0x26a402a823d032e 0x205403781771196 0x1b824a4c33b1726 0x251440d8635165e))) (q (q (w 0x232c02d88190676 0x17a24a2c811101e 0xd345bb46018c02 0x252440683af128a) (w 0x15440b823d032e 0x5dc07189a9136e 0x205419d88cf00de 0x232a037c8cb1726)) (q (w 0x19a4581494596ee 0x10c16649498cd6 0x28744af88aa9347 0x54440889a3101e) (w 0x2c4d4839104ea 0x25141a688b71372 0x2e4c19d8295101a 0x20641268249032a)))) (q (q (q (w 0x4c410a88cb00b6 0x14ac2f4494580de 0x9d453a82a30c7a 0x137460f8816936f) (w 0xa541fe8933072e 0x206c06789b687fb 0x20443e4835507fa 0x2a540a88145101e)) (q (w 0x2e4c40a833b0016 0x20641268249032a 0x4c410a88cb00b6 0x26de4a283d300de) (w 0xe5c2f483fb1155 0xd5431e88170a56 0xb344d182a3101e 0x205419d829504ee))) (q (q (w 0x93412481951726 0x854465805b1032 0x30a41a383709607 0x232c19d84250846) (w 0x30a61aa83fc964f 0x2c9c61489fb101d 0x20443e48b031036 0x1440aa8147047a)) (q (w 0x205446589b70012 0xf4c03781311726 0x17ac2f449b7928a 0xc8c26e86550dce) (w 0x14f42928635103e 0x206c451870b120e 0x1c0437e8197058e 0x8f440887c907fa))))))) (q (q (q (q (q (q (w 0x5540a3835508aa 0x42c4d4880f00a2 0x4c44a289b701c6 0xa54335866900de) (w 0x232c5c988150676 0x40413a82d080df 0xcec0378c150462 0x20641268249032a)) (q (w 0x16e10a88cb00b6 0x2602037c4d5103d 0xcec02d8005035e 0x16b42e4405b9196) (w 0xa561c68034842b 0xb3219dc08d0165 0xfbc41643fd81fe 0x1e9643586e78f4a))) (q (q (w 0x1832465c2730329 0x36c15549458866 0x26de2f687f29303 0xf723f2ca730fc9) (w 0x93c11c4a73845e 0xca413983169607 0x9be137851e964f 0xb3a0a6c14d062d)) (q (w 0x8c1664b93804a 0xb32565c27f1596 0x30a601181ab1196 0x108a635c6450a5d) (w 0x19a44e74a099412 0x11dc53f466b8cd6 0x318e00f8c62939f 0x31ee13f82730c19)))) (q (q (q (w 0x172a63fc4051509 0x4141664c81845a 0x32160d882ca9907 0xb3416781ad1195) (w 0x19bc50086d6990f 0x32262b085ca9403 0x322e3168b5d0c61 0xf5215cc2690571)) (q (w 0x2a646c8c10dea 0x5d42324b3d967a 0x23bc1ae848b07be 0x324613a82ca991f) (w 0x233263fc52718fd 0x26be02d81e7135e 0x1fea649c55d159d 0x201c40087fd0b52))) (q (q (w 0x149c42145a99006 0x20941cb88408ff7 0x16c19f87de992b 0x30f44ec82b6992f) (w 0x9a419f85270342 0xf04215873093b3 0x17641bd81c50ab6 0x14e429e857f0bba)) (q (w 0x149c0f389d90446 0x1b1c4e588a311e6 0x9a415b86c3133e 0x13ca363c33f0342) (w 0x38c23144f38342 0x276602d8bb88e63 0x79c0d0822310f6 0x1fa43ff8851109e))))) (q (q (q (q (w 0x19b243dcc9710aa 0x19c43c34bb7976e 0x16c5144bb980b6 0x325e04a823c9453) (w 0xafa64cc4390c1d 0x18144a1426784ce 0x10145d94c9b989a 0x17d435f87629767)) (q (w 0x2b52138c28f04e2 0x21dc40c428f8bd6 0x1fb40d0885a8beb 0x30f235fc229119a) (w 0x2245814ad58b26 0x26c60c989b0993b 0x1b925a4cb49096d 0x2d8226fc4e109be))) (q (q (w 0x6cc52a44e18b9e 0xb6c16b868694ab 0x32864e5857a993f 0x1de2651c0930471) (w 0x6bc11d4ca59782 0xebc2aa4ca78132 0x32a61d689ba8aab 0x30fa655c05b1129)) (q (w 0x2d5c3364c3f8352 0x32b62c88a6296af 0x243a657c3eb1075 0x26c4e14cb18262) (w 0x2dac0138b769967 0x15dc25b4cb5847a 0xfbc41045778cae 0x32de26b83ca8caf)))) (q (q (q (w 0x172a65cc42b0bf1 0x16c4e04cbb8ace 0x28a61348a289383 0x156a65ec31f0cfd) (w 0x32fe29c853d06f6 0xada1e6c3cd0695 0x16fa660c2db0332 0x79c4ef45bf8b26)) (q (w 0x16c49649df80b6 0x330e2d5834a925b 0x32e62ec8cb90bb9 0x17242e585af15b5) (w 0x33160f3830095b7 0xb2c1c38baf1711 0x17725d7c1b11736 0xe1c5b74cc78a4e))) (q (q (w 0x133c18c866496df 0x332e31a852e9993 0x18142b583890c5d 0x764526456b95ce) (w 0x1d1e3a385a2949b 0x149c3c189d70afd 0xa6414f82ca999b 0x27561cb89d4999f)) (q (w 0x207a668c1a716c1 0x11c45104bef97de 0x334e37187e69443 0x335643a84d51095) (w 0x147a66bc34d0a8d 0x25f44364a219442 0x336611d87dc92fb 0xa3266dc4691331)))))) (q (q (q (q (q (w 0x8641054cdd84a6 0x26411e421f843e 0x147c23887a699bf 0x138c62c4a219442) (w 0x28865108ce198ba 0x18ba671c43d18f5 0x11cc3d846638cc6 0x147c26a87da99cb)) (q (w 0x10dc1c484a48fb7 0x8e2673c62f0c5a 0x33ae0f68ce9848e 0x1fd2225c44b0f61) (w 0x65c66b4cd399a6 0x92c0d3823a99af 0x944129819499db 0x6841aa88a499df))) (q (q (w 0x33ce2b485c299e3 0xede02a8587076d 0x161e40680790f29 0x306060844101bd) (w 0x1ea63d484d50f35 0x1f2a67ac67b0e81 0x2d8267bc8230276 0x5fc6124cf9835a)) (q (w 0x33f628d84b499f7 0x1fd267fc55d0c61 0x9dc1fe4d018dc6 0xf9c26f4d0385c6) (w 0x265e4cb82be89bf 0xe00186a10281 0x18c20a0c1a112d9 0xca40ca46a18ea6)))) (q (q (q (w 0x9a420285dc8ea7 0x34162f58bb292db 0x341e43484d51089 0x31a2684c2190429) (w 0x4fc3414d0b8bfe 0x343e2d58a629a1b 0xb82686c13d1a19 0x15745f642e18d9a)) (q (w 0x34461ff84ee8d9b 0xd4e228835308a9 0x2062689c4d70f91 0x8440ca4d1597d6) (w 0x34660d08c2c9a2f 0x20a268dc19713b1 0x11c43464d1d861e 0x33de67b87f89a3f))) (q (q (w 0x348662c89f718b9 0x348e40281e710c9 0x20ba5d8cbb11009 0x2022692c7b30902) (w 0x12043c64d278902 0x147c69283ed0f4e 0x2d4e1728b529a4b 0x21d63e2848110e9)) (q (w 0x34a628c87d10d81 0x3162693cd270f5d 0x21d2695c51f09aa 0x20fa696cd2509aa) (w 0x34aa697c7c508e6 0x181c2524d2d9a5a 0x222421685f69a63 0x153433a83f50786))))) (q (q (q (q (w 0x1f6a1fac6c10f0a 0x34b43d4884d173a 0x117c2a445f79a4a 0x20c1ef47a9858a) (w 0x2e7602e80b28fb7 0x2ca692cb3f08c9 0x1acc4354d2d8036 0xd946924d3390de)) (q (w 0x2acc2aa88b09a4b 0xd9459f88b31296 0x9c5d645558ade 0x33e2459caa715a2) (w 0xd3458c4ab38322 0x2cfe699886c9633 0x12a267cc36508c9 0xe0e23184670706))) (q (q (w 0x287a254cc210ff9 0xd9445885c90792 0x9422e81189843 0x34ce01381b88233) (w 0x2afe5208abf16c1 0x28424e8c46913a1 0x11cc41d4a118b26 0xf7c3cb47bf8f7e)) (q (w 0x1d3e3a788389a6b 0x2f323cbc0910f2d 0x19d269bc00b036a 0x2445c646758bda) (w 0x34e6048893a971b 0x5da69dc05b0dc5 0x76c14a4d3d8626 0x30615480c083b7)))) (q (q (q (w 0x268a14ac635165d 0x8842fa42a98216 0xc0e02d83028beb 0xc1a182c05b0609) (w 0x16c180430780b6 0xd0602d83408603 0x23323aec05b0eb9 0x143465b48cd80b6)) (q (w 0x2cbe1728c709347 0x30ea54ac10b1529 0x16c5a44c3b853e 0x240619f89009693) (w 0x1afa515c05b1455 0xcfc27946bf80b6 0x2d5e02d8b5689e7 0x33c2286c50d0dfd))) (q (q (w 0xcfc4cb45178a2e 0x265e02d8a928dff 0x3232549c05b186d 0x143c5104c378a2a) (w 0xd4e28983528a1f 0x330215cc05b0571 0x145455e4a21867e 0x2af602d8cc48a2b)) (q (w 0x10d23b7c66f0edd 0x94456d44358a26 0x145e19f85168a27 0x5cc0ab8c410eb1) (w 0x845c34c418216 0x135c3c74aad955a 0x1b043eb83f90f36 0x1f5e10b81948f1f)))))))) (q (q (q (q (q (q (q (w 0x268a5c3c2110401 0x4ec3ea4c718ee6 0x1c2c4cf8a86991b 0x186429985d6950f) (w 0x24cc3868889117a 0x20ea299c405096a 0x148a32bc7990cae 0x90c3d0479999c6)) (q (w 0x10d2121c1e71a46 0x1acc609483b8a4e 0x1f445004c139152 0x32de42b885510b2) (w 0x115453f83551085 0x331609d86dc9983 0x15ba678c27d0015 0x304c4384d238362))) (q (q (w 0x24c59048719152 0x21c64388b3e9827 0x1d6259fc3f510c5 0xb3c63781af011e) (w 0x42c154804304fa 0x350613b82a89a7f 0x3342539ca730b1d 0x73c2aa4cd18322)) (q (w 0x73e5838ba71a4a 0x2a8a2aac6b71199 0x13746394b0788d2 0x34960f38a2a98e7) (w 0x2172031c06307a1 0x65c4b04d438bf6 0x65c6164d45869a 0x352613e8c829a8f)))) (q (q (q (w 0xe1a137c4e304dd 0xa046414d4b834e 0x1f042a68bc29a9b 0x220c43a88850ece) (w 0x1f0643888950902 0x1f22438c1051231 0x206440f881b04de 0x206a441ca0b02f6)) (q (w 0x205440c881f0cea 0x9bc0bd87c68ceb 0x9fc43e802e84df 0x2f0e02d87f69233) (w 0x1e5a396c72d07bd 0x1204441479780fe 0x41426348838f62 0x164c0e14d4f84fa))) (q (q (w 0x11e443a88850f7a 0x1ddc30b86150902 0x22543e086750e96 0x190444186450a32) (w 0x349c1378c348387 0x16c4058805100e 0x12043d8426f8a32 0x9be13786750c2f)) (q (w 0x18fc40884d5167d 0x2f0c2e786c11032 0x28b430b81c304de 0xb440688ad08387) (w 0x185e0418b2084df 0x203c286817b1a25 0x2bba33ac0e30216 0x70a3a5c27d10fa))))) (q (q (q (q (w 0x135c28647bd8c76 0x202e044818a8f83 0x203c3d8812307f9 0x1fda43ec4710902) (w 0x5da441c05b0f7a 0x5da442c92100fe 0xfd2516c9210116 0x20541fc87950cea)) (q (w 0x42c25f864b18ce 0x3ec44181c30a32 0x19d43cb81768ceb 0x1e5e04588c88ceb) (w 0x2c080817717ce 0x2c2c40b46758cea 0xfac406861707b6 0x1e143b6854d07ea))) (q (q (w 0x204420b8bac8c2f 0x3fc23183fb19fa 0x11c4240880f0f62 0xfe43ca861708d2) (w 0x205432588c10e22 0x4c4029804b0012 0x135c0a287c8882f 0x203a585c6c118ce)) (q (w 0x2cfe234847108c6 0x2c06380cf1616 0x220c3de8675082e 0x31c00544178386) (w 0x105e20b88188ceb 0xd341fa8b77104d 0xfac513845514fe 0x203c3258c671182)))) (q (q (q (w 0x233c07180fb097e 0x70c28c808f02ee 0x1e3a1fac4171106 0x204230bc8150c2e) (w 0xfec3fb87c918e2 0x11c4407810b167e 0x54c0a381550c2e 0x70c325804b00a6)) (q (w 0x2bba1fac3f51106 0x32440ca4617820a 0xd344b08197185e 0x1e540468ced07be) (w 0xfac1fc82d3101a 0x1e3e3c2876d1316 0x2cfc2328d4504dd 0x11c44078105164a))) (q (q (w 0x1db4005878f08d2 0x70c31d88150f0a 0x70e1fa84171106 0x1b041facd131021) (w 0x204463b880c882f 0x70c40c478f902e 0x23c46741c3903a 0x220e080890e8f7b)) (q (w 0x1c443608b070969 0x49417c49619182 0xb4406981a70542 0xa0420d8d4d164a) (w 0x11a43984125820a 0x17a431a8c988e63 0x5dc44387949317 0x243e080e3110a)))))) (q (q (q (q (q (w 0xc5a442c8111036 0x143412e84d5065a 0x5dc02a80e3086a 0x305c17d809107ba) (w 0x1e5440788150a4e 0x1f24322881702f6 0x20444078471110a 0x3ec0c5432d9036)) (q (w 0x1106220816e910b 0x3122196c6410659 0x221e2118347085e 0x42c048891913e2) (w 0xcb400488cf0f7a 0x21fe02a887e865b 0x1c6248cc0811605 0x10142f6851f150e))) (q (q (w 0x203c40b881f10fa 0x4043a547199036 0x17c45a8487d8016 0x2d457585dd06f2) (w 0x2c2938405089e 0x341c41f887310c6 0x1b0437184d109a6 0x1e1445e88c1144e)) (q (w 0x2c1e2028cc6907f 0x168243ec32d10f9 0x135438c4b0b89aa 0x18ec005881f04fa) (w 0x1c6643e8d3f065a 0x1c6431d8b67107d 0xab417d832d0c8a 0x206c359881e907f)))) (q (q (q (w 0x206c452881690fb 0x11941a68b51902a 0x2bbc0cb887d08d2 0x18ec6a482d3020a) (w 0x191438c883f0016 0xcb64088641065a 0x2eb238cc6e3103d 0x114241fc0090216)) (q (w 0x2eb243ec45518da 0x21f442f4b678012 0x38c5b3487d94fe 0x1b0451384d310fa) (w 0x203c23880391182 0x221e44389fa96cf 0xcb45e1883f16cd 0x21f4071892296cf))) (q (q (w 0x23043608a2709a6 0x1ef440784710072 0x21f65b3832d1786 0x207a44dc89b1a55) (w 0x2d9e4c986e30c6a 0x2d9a61ac80f08e2 0x249c4674c49865a 0x2cfc2f384c698db)) (q (w 0xcb443e8c350216 0xd2a61ac87d1892 0x34ec40f4c4992ce 0x203a63bc47118e3) (w 0x18d43fb8c770f7a 0x21f643e832d186a 0x333261ac24d1a95 0x205c33d81e7073a))))) (q (q (q (q (w 0x2ae40098379122a 0x2eb405a881b14fe 0x13444608a27134e 0x225438b851f09a6) (w 0x1fdc40787dd1326 0x12e263bc32d10fa 0x19ec1ad813f0736 0x4c1bc89150d4e)) (q (w 0x216c05a8a7f1572 0x31dc005885f12aa 0x23043888a27101e 0x134c268887d0fee) (w 0x264c44a87170a3e 0x12246244013865a 0x16b432f8a5e90b7 0xe0c0c583490822))) (q (q (w 0x4145e5808b10b6 0x118c4fd80c3158a 0x2c0828aa7098e 0x1c6443e85190026) (w 0x1c5c28f84cf0386 0x4e1968993112a 0x42c23288b3167d 0x11a42388383901e)) (q (w 0x2d9c009c32d0026 0x262c592485b865a 0x2c6a68281154e 0x216c238880f10bf) (w 0x4e009852b10fa 0x1c6242dc4710e31 0x216c1c148b39326 0x22cc23489930c6e)))) (q (q (q (w 0x18f4009832d0c6e 0x1c42d440138026 0x220c08081770ff2 0x20321c1c05b0016) (w 0xf2420845a99106 0x22ce50f83d9068a 0x206c40a87890b51 0x203c23883830016)) (q (w 0xe0e196887d0026 0x2c55c88831705 0x23043718a2710e6 0x4c4078bc308e2) (w 0xe0c31b832d10fa 0x16a65e187188707 0x1e3a38cc8831529 0x20341fd83970ea2))) (q (q (w 0x205c293888313f6 0x22f44608711020a 0x16c3c189d70f0a 0x1fdc31b88151036) (w 0x4c1c1800b0b52 0x2a922d4c32d10fa 0xb8c40181950492 0x201c6938719114a)) (q (w 0x2d4238cc34d1002 0x1ddc585487380b6 0x14ec309881f112a 0x1e143b6847d08f2) (w 0x21cc2b8881500b6 0x11a4232834d0b6e 0x2d42439c1c3020a 0x1c6402d88730c6e))))))) (q (q (q (q (q (q (w 0x320c0cb81a70db6 0x1194068826f069a 0x4142d48469167e 0x21f419683830016) (w 0x5da1c1c1c30026 0x2c441810117f2 0x16a431a8c708b53 0xcb443e80130706)) (q (w 0x496092800a865b 0x49440784710659 0x4e43e80130706 0xa2414e82990cc9) (w 0x4e0098810824b 0x22b4167432d8c8e 0x2bac3ab81231146 0x205440b85270bae))) (q (q (w 0x152c59684cc8707 0x133c575861907f6 0x225436085270ece 0x16c40a8643102e) (w 0x16a640f85ed0fee 0xfec1a686430705 0x1ec407f8b3f08ca 0x11a42388481101e)) (q (w 0x206c40f85ed0b52 0x16a60bd8bf48707 0xe0a36dc0d11491 0xcb60e18013065a) (w 0x4a1c1caa71759 0x2032196c32d0c72 0x18fc19647199846 0x247c0a980138026)))) (q (q (q (w 0x21ce324832d8026 0x34a243ec10b110d 0x22b60058bc3028a 0x247e40f84e30f91) (w 0x21ca524c8b71a41 0x1914439c01311f2 0x203c42d881094bf 0x20fa42dca5f1786)) (q (w 0x21f241fc85b14be 0x2442d883f1826 0x297c456883f90e6 0x280c59f485b8026) (w 0x4c41f885b0cea 0x2ea233ac8730c86 0x65c38b83e10e46 0x8f4293851f1526))) (q (q (w 0x201c40184a91232 0x146402d89931002 0x12e028804b00a6 0x105a391c8b7110d) (w 0x70c00981590096 0x51c005404b865a 0x2a025c0130096 0x11c4407810b0e46)) (q (w 0x1f1a025c0130096 0x16c40387fd180a 0x62a20bc80f082e 0x26c09582031606) (w 0x27ec2638463170a 0x31c06680091906 0x51420b8145019e 0x19d409881c30a32))))) (q (q (q (q (w 0x12c06380cf167e 0x19d431b832d0026 0x206a025c6750c72 0x205c40a87f717ae) (w 0x2c0a387ce882f 0x12a469287d48ceb 0x19d2254c25d028e 0x11c44c986c10c6a)) (q (w 0x22bc68f4675901e 0x31c06785e90bd6 0x14ac4c98675019a 0x22dc5494675901e) (w 0x1c8e00580511232 0x14448c88b71135 0x183a391c7230016 0x33c2f482cd079e))) (q (q (w 0x18d439180cd018e 0x204440784710cea 0x14ac02580130386 0x12a426340c7865a) (w 0x14ac098810b10be 0x42c4b084d70fba 0x146406380130262 0xcb402588111326)) (q (w 0xf3e6a08194865b 0x21d2254c1471491 0x2582307c1951a06 0x183c085881109aa) (w 0x246460183cf0952 0x4c40058051186a 0xcb431a80c70026 0x320a196c1c30096)))) (q (q (q (w 0x33c59283cf9316 0x4c063832d019a 0x12c31f852b0096 0x31f2009c04b0c7a) (w 0x205c025c80d0a4e 0x2072063c81b1022 0x1024688432d8026 0x183e23484628953)) (q (w 0xb4233ac17d02b1 0xe8c45347239132 0x6bc04c8b6c8f8f 0x284c26488ce8f9f) (w 0x1ff629785488993 0x132a403c31305a1 0x1c55644cb800e 0x180613b8600907f))) (q (q (w 0x233a42dc0dd02dd 0x2c048885f916e 0x281c2a986ea90e7 0x1bae04889a48aa7) (w 0x2e7243ac65b0c55 0x4145cb487d84a2 0x22b60488b209137 0x11942f3853f05a1)) (q (w 0x1ea431748af88c6 0x2aca3d4c94b039e 0xe944ff4961949a 0x10442d389fe9317) (w 0x148c245898b1162 0x1160228068934b 0x2caa000c0010055 0x141dc402b8206)))))) (q (q (q (q (q (w 0x281e5e481769407 0x172c1c781d30061 0x18bc46b85e883a7 0x2b8246bc5fd0826) (w 0x7241464a498aba 0x324c2ae8543051b 0x2a4e0fb8b6a94bf 0x207402d866f0d9d)) (q (w 0x204440b880d103e 0x18f431a84cf0fee 0x2a5623183fb0c82 0x205c40f86dd1031) (w 0x14443ee87f70f92 0x295c31588af188e 0x5640028371152a 0x118c232841b0bc2))) (q (q (w 0x5f40c18171138a 0x190431e8635099e 0x96444a41598262 0x1b7622587e08a23) (w 0x11940bb841b014d 0x29e0ac898f08c6 0x145244ac3c70765 0x207c337813b0ee6)) (q (w 0x20443e48817101a 0x9645f2881d0fee 0x18d4267810b152b 0x1f22552c6410c7a) (w 0x1c2c3fb88110796 0x65c2fa82290d62 0x2a5445782d111e2 0xdc403887dd1326)))) (q (q (q (w 0x5dc49183fb0bce 0x133c552846308ca 0x60c00286410c7a 0x179e12c8635138a) (w 0x1a8c02b805902d1 0x14545a4871303ba 0x207c09d8323072e 0x20443e48817101a)) (q (w 0x190431a84cf0fee 0x29c0ac863d112a 0x331440c405984b2 0x20443e48817103e) (w 0x17841b88a570fee 0x23c23184650fba 0x18f4267805902ea 0x18d44e280050c82))) (q (q (w 0x5f40ac80a70bce 0x8400e846480b3 0x164c3388ba2814f 0x204440b880d103e) (w 0x56612c88190f92 0x20743d886bb1025 0x1b3a0b4c81100b6 0xc3c428437180b6)) (q (w 0x28c41fd881106e2 0x23c40b48a770ace 0x31340bd863d099e 0x16408d8179101a) (w 0x316442c41698c6a 0x16408d816902f6 0x5ec3d141698c6a 0x16431a81690236))))) (q (q (q (q (w 0xc3e1f5886e82d3 0x1ffc3fc85a90235 0x190431a816900b2 0x5a6409852100b3) (w 0x2d221b8c2590ee5 0x178612c813b0646 0x16c4e845e7872e 0x5a402c825901ae)) (q (w 0xbf428a40d78c6a 0x5a639a8709072e 0x1ffa17ec1091711 0x46c32085210b52) (w 0x35c3fc80590a42 0x1ffa02cc6410c6a 0x5ec3ca40d787d6 0x9640d086b48b53))) (q (q (w 0x1aee2b48af48d6b 0xff239acbd51031 0x19c440c43fd85d6 0x216612c8caa8ee7) (w 0x20623bfc3970efd 0x28bc3f0486f927e 0x8ea44ac2590dba 0x19e440c48af849e)) (q (w 0x1b0612c86c08cf3 0x207a28fc2590a3d 0x28144064935926a 0x225e44b880c927f) (w 0x1e541cb807907a9 0x264e12c880d102e 0x1e463cf81a10f21 0x118c23283fb1895)))) (q (q (q (w 0x5ec61249d184b2 0x2012552c813152b 0x207a06bc7f901ae 0x10dc51847738ee6) (w 0x6843f744378862 0x9643c24aad90ba 0x1b1612c86c48f0b 0xb32405c80b02ed)) (q (w 0x10dc5fd4a6b94d6 0x1d7221bc0591462 0x2a4dfcc73137e 0x2ace1688b9f020a) (w 0x12da227c259089d 0x96425a44b784b2 0x12ce12c84b2896b 0x115a22ac25908a9))) (q (q (w 0x964228445784b2 0x12e612c84b888a3 0x1aca1eac25907a9 0x96451746b384b2) (w 0x23b612c88ec945f 0x19b2346c2590d19 0x9643c1466d84b2 0x230612c88c08f07)) (q (w 0x271a3c3c2590f0d 0x96451549c784b2 0x265e12c89969457 0xcf21adc25906b5) (w 0x9641e5433d84b2 0x229612c88a48797 0x2802575c25915d5 0x9645dc4a0184b2))))))))) (q (q (q (q (q (q (q (q (w 0x15de12c857695eb 0x33324efc25913bd 0x9645db4b0b84b2 0x240612c89009643) (w 0x28a2595c25916ad 0x9642994a2984b2 0x284612c8a108a67 0x330259fc259196d)) (q (w 0x9642fb4b4984b2 0x22a612c88a88bef 0x2a1a4fbc25913ed 0x9640094a8784b2) (w 0x2d4612c8b508027 0x70a3c7c2590f1d 0x96447341c384b2 0x96612c832c91cf))) (q (q (w 0x101a196c1310971 0xf541f2807500ee 0x2a3a203c355072e 0x2d5e2e48a3b0792) (w 0x115221bc6af086d 0x3b43958b67944e 0x1ec43f088150a6e 0x1f1c5844b838e32)) (q (w 0x5ac0224b97891a 0x17241e880af0436 0x19a43478450808b 0x5ac07687b082d7) (w 0x113a0b5c80f0fc2 0x5f43e4468f928e 0x29ae53585e8928f 0x5ac38082ff0d25)))) (q (q (q (w 0x17a41fd844f1156 0x16440ca829705ca 0x172c2e1821d03a2 0x128423482d30c52) (w 0x17820b5c48d101e 0x7743e485e189ba 0x1f740cb823d02fa 0xf540a0853b00e2)) (q (w 0x115438086f31146 0x155437b4b9f81da 0x9243ee899300f2 0x144c56d8795047e) (w 0x1f845358277032a 0x18b42a58569173e 0x203438c839702d6 0x2044246880f08d2))) (q (q (w 0x14ac40b84a10f62 0x9c5c9416b902a 0x2c63183df0a27 0x22ea2aaca6b0502) (w 0x1c143ee86b703ce 0xdcc013845519be 0x95237bc669069a 0x1c04c82850326)) (q (w 0x79c0d086fe8133 0x9ec0ca82490fba 0x1fdc12e80990016 0x27aa04cc0710fc2) (w 0x114438286b70d7e 0x2b404c85e907f6 0x3b437b83df00e2 0x15a431485550fc2))))) (q (q (q (q (w 0x2a34596823f135a 0x20540b58b0916ae 0x203c24e84690a56 0x205c25087b1091a) (w 0x26e412a40998fee 0x11520b5c3dd015a 0x1b2c47e82bd19ae 0x14942bc873f0e72)) (q (w 0x5ac4068a49072e 0x65417287e101da 0xb4c0e885910b5e 0x31a453185cb165a) (w 0x1ec440b80990aba 0x18f425084690cd2 0x2044246880f0c82 0x18d440f88a70c7e))) (q (q (w 0xe5c03c89ae8133 0x1e545848591101a 0x94c59685c30fba 0x205c3fb8195049a) (w 0x94e2e5823f1022 0x65213dc969114d 0x172c12985430392 0x18f432085df04f6)) (q (w 0x17fc31a848d0c7e 0xf5204cc0990c46 0x148a129c3550e4e 0x26640d859f0132) (w 0x18ac2e185fd0799 0x1fdc1918abc84f7 0xa1640f88170f92 0x179c1c88a3b1019)))) (q (q (q (w 0x145ed43cd8bc2 0x2dfa2aac3371476 0x228c1ea853b00e2 0xe5c28a870f0de6) (w 0x7740f387dd0e32 0x1f243fb813b079a 0x203440a881f102e 0x9ec53b854b0aaa)) (q (w 0x206c27c863d0c82 0xf364088099099e 0x2641e6817d1389 0x74a1e6c0990a42) (w 0x6240c3856706ba 0x11820c4c48d09f2 0x235a0e9c3d90df2 0xac49344f98a56))) (q (q (w 0x13e22f0c3d307ba 0xac08586410c7a 0x178457e8a0d0a16 0x6244e2827b0aba) (w 0xf3424680591116 0x652015c0991036 0x32ec5f181d1043a 0x159c31586310bfe)) (q (w 0x206c01586af093a 0x1abc291402b8132 0x26600f81ba80b3 0xf2a02ccb9700b1) (w 0x5043f3418991d2 0x148a0a0c8431066 0x1dd4285427b8cc6 0xb408b43cd8a46)))))) (q (q (q (q (q (w 0x7441f411785b2 0x33fc151894489f3 0x11fc372450b94ae 0xa8c178447b88f6) (w 0x15741468b9888ff 0x10c44dc8aa8851b 0x178608584630df2 0x179e17284c30c5d)) (q (w 0x6d41b486450ff9 0x9d4641466395a6 0x1bfe082896a8def 0x18c431785671621) (w 0x18e2d780628e4f 0x33420a6c27d0299 0x130c634483f83a2 0x106447b484385ca))) (q (q (w 0x23a63018a5691af 0x876531821d11b1 0x25a60038aa713f5 0x1dda4b5c08f16c9) (w 0x79c51549ad8a22 0x4bc060862e935f 0x644078c0508d2 0x5dc09889211882)) (q (w 0x1fdc4b882cf124e 0x3ec09187c900b6 0x42c3e0880e8033 0x301440740c181c6) (w 0x249c0bb81311882 0x1fdc16682cf04fa 0x25c633480c100b6 0x301409889e302ed)))) (q (q (q (w 0x3044b88043101e 0xf4c3e488130cd2 0xd3459b88aa8183 0x243c098892116ee) (w 0x1fdc69f880f1022 0x135c409497180b6 0x278e0bd81830f92 0x2aa61aa83971262)) (q (w 0x5f43e481351609 0xfb41f480771026 0x1e3c01d8aa90f2a 0x1bcc38583d50786) (w 0x115c49887010dfa 0x12ac2b8839707a6 0x264c1a0493186aa 0x11d438789150de6))) (q (q (w 0x1ec43c788ab01da 0x12ac0bb81810262 0x28dc227434181c6 0x1c41ea86f111fa) (w 0xf4c26d84d90682 0x30244a3809f099e 0x24c41aa8571072e 0x136c4f1879489b7)) (q (w 0x5fc672881289b7 0x1c3447e844f0306 0xd541cb84db0966 0xd0423687b09327) (w 0xf941f688130302 0x23f422789930f2a 0x12cc11a870d00e2 0x15c41cb893109b6))))) (q (q (q (q (w 0x8d21a0c35507a6 0x44c1c981650142 0x1a8c47e845701ce 0x11b425a87130e1a) (w 0x191440b40a188ea 0x131a0b2c39701cf 0x2b2c620446d8eca 0x23f40508ac888eb)) (q (w 0x1c6420284b50e1a 0x136e407880d102a 0x28620280a11265 0x14bc01b838d0a89) (w 0x24a22a2c64515ee 0x11dc40e85451822 0x44402d87f708d2 0x9cc2a282f88ecb))) (q (q (w 0x34dc168812d03ae 0x1d944a980ed0fc2 0xc94050834d0052 0x2034006811109b6) (w 0x5c4098805b0fee 0x1014003800502e6 0x27c408880f1036 0x27c2ab87b0813f)) (q (w 0x11cc602409f901a 0x60c0bf88130f62 0x4c440d809f0f2a 0x1ec204fc811101e) (w 0x29fc40840a182fe 0x177455584b8825b 0x136e202834083af 0x205a2a2c32b0299)))) (q (q (q (w 0x19144ad88110682 0x155e02d87f70c8e 0x1d96202834101cd 0x24c6406805b0fee) (w 0x2daa4a9c5ed103d 0x20544988a1d03f2 0x24a4222805b0fee 0x16fc40c49939022)) (q (w 0x150c11f854b0aba 0x29924f1c6690476 0x8b42e588190b26 0x1d344e589e30a7e) (w 0xf7c1a684570e02 0x77440f8811080a 0x13744a34a37902e 0x12cc554c81314cb))) (q (q (w 0x1cf447e8711152e 0x82c40c4aab8e72 0x2aac2be85910b26 0x20343bc8397045a) (w 0x19140ee8817146e 0x18ec14f881f062e 0x11144c98c3f05e2 0x16c3fb89290fc2)) (q (w 0x204420282f50f62 0x16c3fb881b18d6 0x1c07186410c8e 0x3cc064814f0012) (w 0x16c3fb810102ea 0x23841278452946f 0x1ec4409818b08e6 0x16c50a44538f92))))))) (q (q (q (q (q (q (w 0x114c0c1825a91c3 0x2074153832918d2 0x8e44c988ff032a 0x273440d881f12f2) (w 0xc64320863b0616 0x1ec43f08009000e 0x24a432288171022 0x2aa2229c05b0fee)) (q (w 0x2ddc49f4a1589aa 0x11a41a6881319fe 0x1bf42288457152e 0xaac2f58a15150e) (w 0x23fc40e8c3f032a 0x256c40d8993103e 0x19040f682f70c76 0x191440b8453062e))) (q (q (w 0x5d451b88e11022 0x3cc3f089290f62 0x53c08080c9017e 0x1fdc33480070012) (w 0x278a229c0e300b6 0x205440e870f0e9a 0x136c47f852f0966 0x205c1cb85cf080a)) (q (w 0x261602d89849327 0x1f8450a89931036 0x1ec40118811163a 0x945bb880d01f2) (w 0x8e49484530016 0x8c4c9c63b103d 0x34d2011c05b0fee 0x6ec3188cff188e)))) (q (q (q (w 0x11c411e8979103a 0x204c4c2881b0f82 0x5e40c081210f92 0x7dc5e4812302fe) (w 0x19a44088023000a 0x2c7449480e3088a 0x191c02d87f708a6 0x1fdc322805b0fee)) (q (w 0x33fc507402380b6 0x111c4068779058a 0x26142978107088a 0x60c3ca84690c8a) (w 0x11cc4098477103a 0x1fdc01180fb0f62 0x155c406444780b6 0x5d4223881507ba))) (q (q (w 0x1bf438584b2888f 0x29fc50a8405072e 0x1fdc322881701c6 0x20344c989e380b6) (w 0x191c40884471036 0xf7402d87f7130a 0x23145a3444782ea 0x38c31d881f142a)) (q (w 0xe440ba805b0fee 0x28de4c2881b088e 0x2bcc234847709e1 0xb1c40f831713c6) (w 0x20543bc863b058a 0x20341d984db0692 0x248422284ab146e 0x206c40b80fb0f62))))) (q (q (q (q (w 0x1fdc32289850a5e 0x2c223805500b6 0x8e2298023020e 0x8c1d9c6471021) (w 0x2faa011c05b0fee 0xba416644478306 0x13c6470881088a7 0x13ba4f1c2330ef1)) (q (w 0x136409c813501d6 0x23f425984b914fe 0x101437786f10e16 0x152c5438a608273) (w 0x207c2a08a150bda 0x191431d88170a5e 0x205409c83d5069a 0x11a43e487b11206))) (q (q (w 0x204c291817d0302 0x19a41f283e907da 0x10142e7805b0fee 0x594278413989e2) (w 0x176a1f2c05b0fee 0x26742f786bd016e 0x19a402d83930d06 0x3b44e740b78732)) (q (w 0xf9409c43998f62 0xf960d885488273 0x2da26cc34d0e32 0x1e044448ab9069e) (w 0x147c38b871b0df6 0x135c09a80eb11ce 0x315c3e487c1180a 0x5fc0bd88130f62)))) (q (q (q (w 0x13c420286690306 0x13c44988814816f 0x299a1a7c3d3026b 0x299c3fb45ef8366) (w 0x5da35ec02300b6 0x1bee2f786ef9822 0x1c42c387dd069e 0xf4c05b87950272)) (q (w 0x4e6011805b0fee 0x2d8a1a7c36916ed 0x23fc4c9471b88e2 0x1ec423b89710fc2) (w 0x1f2438d88130302 0x1fdc48781310292 0x1014255802300b6 0xb4c25d478189e2))) (q (q (w 0x2a1c13e8769059a 0x60450a89270f62 0x16c3fb866902ee 0x24a427884050046) (w 0x12ee2f6880d0f02 0x20543d884770a65 0x24843318181142a 0x207c2f684bb0262)) (q (w 0x19a432288170c76 0x173c278805b0fee 0x4e440687811252 0x52438d87c88a67) (w 0x1fdc04b81770262 0x198e278802300b6 0x62c593864514d9 0x6b409189b105f2)))))) (q (q (q (q (q (w 0x249c13e8aef059a 0x248412c8a2d02ee 0x24a429988130cc6 0x184409c880d0f02) (w 0x8c02d87f70cd2 0xa09cc4f1080a 0x239c4cc80eb073a 0x7d426a88170a1a)) (q (w 0x56c31d8545103e 0x1ec40c5819508e6 0xb34229812305ca 0x249c04580b504fa) (w 0x8c02d87f702ee 0x19a440984f1080a 0x1ff2001c3d31252 0x2484322832506d2))) (q (q (w 0x173c02d87f70006 0x11cc0b288e683eb 0x19a402d87f70f62 0x204c27887c909ae) (w 0x7d44068aa519f6 0x59640984f1080a 0x1fdc00187651019 0x59440a84f100b6)) (q (w 0xd0400c8ce48007 0x19143e48817180a 0x205400181310292 0x16c3fb892902ca) (w 0x204c27884050b9e 0x11141e9809e8007 0x173c04fc4f10956 0x1fdc0a487c91242)))) (q (q (q (w 0x286440b416580b6 0x1f845a388b9056a 0x641a680270722 0x11cc3d88b771372) (w 0x20341a78815180a 0x12d438788a302ca 0x52460a87c909ae 0x1fdc098814f1242)) (q (w 0x13c420285cf00b6 0x204a00cc0031026 0x8c00c890f06ea 0x1b342a141658006) (w 0x5942f788b90a5e 0x64487880d026a 0x16c3fb88130006 0x4e440e85cf0046))) (q (q (w 0xfbc5ac881882cb 0xe5c50a8235069a 0x1bec038809b101a 0x191440f88170a5e) (w 0x8c02d87f70c76 0x226460841f589e2 0x4d4487809b1242 0x1fdc0c1879503ea)) (q (w 0x10142e7802300b6 0x4e440e816509e2 0xc4c391880c856b 0x8c0bb89210aae) (w 0x2054189c05b0fee 0x26521a0c2b51252 0x155c493434f810a 0x20541a0846d04fa))))) (q (q (q (q (w 0x24a4011805b0fee 0xdbc5ac4341856a 0xf4c31d88970abe 0x19145e08183088a) (w 0x34a1b4c05b0fee 0x167c1b7c41d01c2 0x249c13e82cd05ca 0x24840c0817d06d2)) (q (w 0x12ac01184451782 0xd04322852f09e2 0x4e440e805b0fee 0x173c0b282b51252) (w 0x5dc19288068273 0xad449483410272 0x13a4011805b0fee 0x1f2209cc05b0fee))) (q (q (w 0x1fdc09881491292 0xda440a416580b6 0x13c440b852f09b6 0x8d215ac81b0006) (w 0x243c40684d9072e 0x101409c84cf088a 0x14bc40b84f11036 0x261402d87f70c8a)) (q (w 0x8d6011817700e2 0x15d42c884490449 0x225c4e38651032e 0x17b43bc86b70eee) (w 0x2f043898709016e 0xad440a84b3103a 0x19a41e98557072e 0x101409c84cf088a)))) (q (q (q (w 0x18ec40f84f11036 0x1fdc322852f102e 0x8963ee807100b6 0x2d6440c85f50b7d) (w 0x207c33485410a96 0x1fdc32288170c76 0x14fc25142b580b6 0x207400182b50a42)) (q (w 0x1c343a688890cce 0x206c09c86690e1e 0x1914297863b103e 0xad63ee805b0fee) (w 0x1484251853f07b1 0xe40d81390006 0x315c5368b270181 0x20744d882f90976))) (q (q (w 0xad425983910006 0x6b416981230f62 0x1d2c13e8aef059a 0x203449380970116) (w 0x207c40b8235044a 0x1fdc31d864502ee 0x101409c84cf00b6 0x13c401189851036)) (q (w 0x60447e83988007 0xfb425988130e1a 0x1f8409c84cf072e 0x2dc3ca84f1080a) (w 0xc494890f101a 0x16c3fb80e70046 0x7d43ca40b79036 0x207461986bd0112)))))))) (q (q (q (q (q (q (w 0x206c2028135016e 0xc494890f09e2 0x16c3fb86410046 0x4e4267809e8007) (w 0xc0a487c91242 0x8e4c2805b0fee 0x204c00c8bf31039 0x4c409c84cf09e2)) (q (w 0x6600189851036 0x115c07683130fc1 0x1ec440a83df069a 0x249c00c818112ee) (w 0x1c3447e8023101a 0x261440d8405096a 0xc098814f1242 0x1fdc2788139099e))) (q (q (w 0x11d4167400380b6 0x10c5bb89290033 0x8e1b38109029e 0x203c49081091139) (w 0x16c3fb814f0006 0x4240a78018813f 0x9c08486ee8033 0x644948173013e)) (q (w 0xc40780431242 0x27fa00cc05b0fee 0x225c4e8852100c6 0x321c0278071072e) (w 0x221c31d881f142a 0x318c04e810b130a 0x352463683d31a7e 0x6446781830086)))) (q (q (q (w 0x1fdc001880f1022 0x16c3fb80e700b6 0x18e02d87f70c8e 0x27e001898f101d) (w 0x222440e86dd12e9 0x27443868469091a 0x18ec40f8a150966 0x24ac20d83971036)) (q (w 0x19a40bb8071163a 0x205c47088110302 0xc40780190c8a 0xfec02d87f700c6) (w 0x116c3208a08816f 0x203c47080b70206 0x2de02d87f70006 0x118429f88f10a45))) (q (q (w 0x207436e82af08d2 0x6ec50a82a718d2 0x206c40f833904b6 0x8e44e6823d12f2) (w 0xc5c320863b0632 0x4240ba809f03ee 0x60c0c0817d0086 0x6432288e11022)) (q (w 0x18c4948003101e 0x30605b805b0fee 0x190440f88890669 0x207436e863b0de2) (w 0x11a4246839707aa 0x118c038892b069a 0x2dc060817708ce 0x6043348645102e))))) (q (q (q (q (w 0x1fdc001880f0032 0x2384408806300b6 0x187437683d4816f 0x207c40b85ed072e) (w 0x1b7431d881b0c8a 0x11a42468283103a 0x1c458e892b069a 0x19a40bb846708c6)) (q (w 0xc40780190302 0x2044031805b0fee 0x1a1a060c0b711c2 0x12dc372815d022e) (w 0xc9c2b985990702 0x1944200861b0c3a 0x2a1c3b385d90dae 0x1a6c388899f120e))) (q (q (w 0xaec36486c311f6 0x31a440e86dd0bda 0x64c1458a1504b6 0x207c40b81970376) (w 0x25e440d8aff050e 0x18ec3228239047a 0x1f2402186690c82 0x1ec40c1879502fa)) (q (w 0x238440887e10302 0x40c08480e304ba 0x2dc17e81f702ea 0x16c3fb8003101e) (w 0x30408bc0631252 0x2c7408b81768183 0x18c05b80c101a2 0x1b7444840198032)))) (q (q (q (w 0x1ec400c8813103a 0xfac3ed880c80c7 0x18b440c825b188e 0x64c26a806318d2) (w 0xa1c40f88110376 0x8f44bc881b15fe 0x190431d86470472 0x5d417e892903ee)) (q (w 0x42c084810301fa 0x1fdc001880f0086 0x18e00c881300b6 0x1e5405bc0191811) (w 0x306494892b0112 0x18c02d87f71a7a 0x11941fd8cda822f 0xbca091c0271426))) (q (q (w 0x31046368177061a 0x352413f8063059e 0x203c02d87f70086 0x6440981170006) (w 0x45e1cb881680c7 0x16c3fb80231241 0x27a011c003101e 0x24ac01181770536)) (q (w 0x18c1548929101a 0x2dc011c003101e 0x30205bc17b0f2a 0xc40780630552) (w 0x7dc48c8bec8183 0x5dc07e809f0316 0x16c3fb80b70182 0xaa449480191026)))))) (q (q (q (q (q (w 0x8c001880f00c6 0x8ec48580c6813f 0x93c40e8ceb03ba 0x20643358815193a) (w 0x272c38b87b11586 0x1c240bf846907d6 0x14543ca81650e1e 0x10c2b883ed072e)) (q (w 0xf4c03182a91252 0x5cc49081310046 0x1f2426b8003101e 0x27c0ab88110292) (w 0x64409805b0fee 0x205c09188b88047 0x1f2440884d70046 0x5240ab817102e6))) (q (q (w 0x24a404f81311242 0x6440980630552 0x19a43fb8003101e 0x1014362400380b6) (w 0x8e57686308033 0x2a12021c4050971 0x2dc452b40638a4e 0x1014347409f8aba)) (q (w 0x8f426681971022 0x2404780470842 0x86c057806904aa 0x17241e8854b0ad2) (w 0xac2e785c3008a 0x1234407849708d2 0x31343b98935114e 0x1a667a85a2808b)))) (q (q (q (w 0x1fdc53283cb128d 0x2b2437e870b0c8a 0x101440a8a59101a 0x190c5b888110aba) (w 0x125c24e84690056 0x1dcc49a848d101e 0x150a057c81f189a 0x157410e88d91696)) (q (w 0xe5c4068b091372 0x2de0c1848d0722 0x25c31486e91799 0xf641ef8b2d074e) (w 0x292438c40c196ee 0xd3407687e10182 0x229c234844f14fe 0x2bc29784a10f62))) (q (q (w 0x123440784050b9e 0x313449a87730056 0x1c2c05b84b2818f 0x205c53280c70dfa) (w 0x173c057852f103e 0xac246880f080a 0x2de62689350ee6 0x24ba063cbc70841)) (q (w 0x65c0d787e101da 0x5540a88b6d0016 0x1fdc19184cd0262 0x2fc45c141238c8e) (w 0x152c31485690492 0xf241d58b2d0b92 0x161c3ee80c70246 0x125c23485cf00e2))))) (q (q (w 0x12843d8848d101e 0x1abc0be87c90306 0x229c24e80b71022 0x2bc40b88150a4e) (w 0x24d43b9802b103e 0x279c12940c7989a 0x2332091c3910792 0x1ce435b876d11c6)) (q (w 0x149c2e784170e7e 0xac0578817102a 0x1fdc62689350ee6 0x3b459787e0826b) (w 0x13981c6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5679292589441038801361746496987143),(1,63),(9,74961887142613322904313953),(12,38689869393186286123597850),(13,109412682498185),(17,1121528813937426601),(21,9298280541963080966258),(23,1094477526070509718),(33,12765664862997775466522),(34,5111751594317690521869949558644806),(37,109415387251655096578826282),(44,9187514500331408580808),(45,516155),(49,2332742055024220923773504356761679),(51,9334975834338937225364),(52,307042983687456023622700843014),(53,111611974123661),(55,138544975421531),(76,1035927981128999055),(79,9187577559523358728417),(80,1187864),(83,118761685377159),(87,138554237460609),(91,138553028780123),(94,130869245464505973024653331),(96,5111783787106199751614443285954743),(99,9298194960374746325007),(107,1080987069697179706),(115,1532010),(116,118210855911559),(139,128648968003659),(140,119310837670039),(141,1135030266232520860),(145,596749063873650560816187564046),(146,76473487377727441545355410),(150,12618554794363924963350),(154,5111736738129380705673943858929678),(156,9187523483332547649559),(160,7261672156419722481872720093634607),(166,6936818045461833425043),(172,76171182126839191989092411),(180,1022571117394871315027036971067),(181,932356185419776168),(182,76170628652458287556034715),(196,11621863147636018077725),(198,222104838832168),(205,31131758528153741401669642),(225,74962256289190918019350625),(231,74962330121229603585056975),(233,8154433776310527000774),(235,34760233285631686878838810),(237,128103306305670),(244,32340684347767820887670790),(261,1121528814205984944),(266,139104395591853),(270,136905372786861),(271,1121528813870096557),(289,594281947880267333963476230187),(299,131953275027600),(300,9150620989088540393569),(303,11585118260682304167978),(307,93694038682141518159069203),(311,8929174493463661822102),(312,36272091640008663909163026),(317,9187568543526735552696),(322,94909975052706117683920943),(326,1121528813870080169),(327,136901546647641),(328,132506721837225),(330,133606837706953),(333,968387731553378443),(340,118209782366271),(348,11437499272096421175318),(368,4427475311459307946008),(375,102814740267142),(378,136351858475160),(379,16242204843),(384,1414163272303001642),(385,1414163272303001626),(386,1414163272302936090),(387,1414162721943142426),(391,1135039055814991951),(406,1558330689328922698),(411,579425459774628592790361669766),(413,7637744776267170939016),(414,38689020838445948128845853),(417,34457559077345613054541842),(423,78624142008399),(425,6936839127603273488371326264623110),(429,846849518089030855946956030024),(433,1035929630799093894),(439,329429556983314167756427346892381201023123),(440,23287824446),(449,599232500034115663481835536518),(451,96768768655499),(453,75264155684704447117074579),(457,27506161805062804009533446),(463,93469629595694),(464,3911088088881111302154),(468,128658296430691),(473,1531994),(475,130305953980587),(477,842273747109200022),(485,12765561280206010277917),(486,623994625882480176606483972252),(487,5030639288877022623496438497558675),(490,1504245711217672206),(496,932356186829086859),(498,1040455772025577647),(504,100616522227758),(506,119857237205085),(510,1121514516997619865),(515,6774589757921262547334129345167377),(518,623997044361407791259610415304),(519,7627077366491404415415201427030088),(520,1117025214578606280),(523,109416715953224384858914863),(538,34760233285634986286137366),(539,69521536658088626178605256),(544,74054823978158554413744268),(547,9731711055),(549,136349642858551),(550,91277847263391892178780174),(551,1540279456911474758),(552,1540279456911474710),(554,1540279456911376406),(555,1540278906820018198),(556,977399330801049742),(566,8486326530506415587471),(573,1837521980254421017),(575,1103483625746530456),(580,118211795427475),(585,128104850071694),(589,136903761952921),(591,123709622419609),(593,9298280542513307295960),(596,34759827421229969580310534),(601,1558296054712647754),(602,1558296054712647706),(604,1558295504352788506),(607,1117015867252736089),(609,1103483076057931942),(610,136904768684149),(611,8486326530506415587462),(612,8080642278821190549639),(613,8929206034605582499975),(623,1837537373954220111),(624,6863017558368784269427),(628,1532018),(629,8302021236950171861131),(631,3099395317538511470598),(633,31435871654542306642878486),(636,1089990971020664967),(638,123709555277981),(640,139103053611165),(643,136905573990569),(644,118211594494102),(645,76171514204273961841918163),(647,7140032177226189398194074076061783),(648,27717009470),(649,109413756493959),(650,12765628834750780792858),(651,316947410622438421332469669935),(655,1585337444088905816),(681,8302003220902327795859),(682,70730646945145091893354696),(684,118761685926041),(687,1135039612953878729),(693,626472924366146514227314466984),(695,9150666051479267508390),(699,63145347830456800377835441619514777626),(707,113259361722383),(708,1040432130981437511),(711,1062978720112394410),(718,1008919578443644982),(720,7707632599820903830494030546501704),(724,1286160),(729,626471413208890032881357258924),(732,13208765035231608365154),(738,9335174027362191507637),(752,4908912643302970804541818580566199),(753,8597218685024632193230),(754,134704335896755),(755,1121515066753458342),(762,131951059410991),(763,7140032177226632345236223594332257),(765,1035941173657477222),(768,8966135550450710536373),(775,118211594076249),(779,968376736504135827),(793,1121523865061097589),(811,1080981572138696790),(816,1139547611097473240),(819,930969599781064652067789275161),(822,28992077886),(826,8302016720153049448586),(828,16107184225),(829,213856219643910),(830,102261762416683),(831,213308745809960),(832,129204361674891),(833,222652312666118),(834,224851335921670),(835,224853617901608),(836,101167352160403),(837,13893157015),(838,4722911482202137542712),(839,31435871735624144177905702),(840,3547451),(841,1914089222441615402),(843,3547409),(844,216057524879400),(846,3547417),(847,3186971),(848,108208048306936699987705926),(849,3547421),(850,220455571390504),(851,3187015),(852,3252597),(853,218258695880776),(854,1139547611231617208),(855,123709890977992),(857,4612231017210124419128),(858,38689426536200734379425806),(859,3547439),(861,1121528812863414441),(863,747786514375139103323181146126),(864,576514084792107070),(867,2434173912501107104681488659439663),(869,3547447),(871,38689574245281106435366974),(872,4612122917624525439038),(876,113811198763143),(877,116010826260627),(878,136351656902713),(879,1121520016703504534),(880,7896138818633998917771),(881,563003285842886718),(882,224306009833544),(883,1089984369185931377),(884,9187564044322335940742),(885,14698537099),(887,842269348727013518),(889,3481935),(890,3514703),(891,968375087236817043),(892,121510196502728),(895,972895731307700371),(897,12655551931824233791558),(900,3383643),(901,3416411),(904,3514715),(906,981897978128900186),(908,126458200178759),(910,3514721),(911,76171477306278366437531848),(915,9187564034978970435768),(916,1400676665629884486),(918,579425459663930110096941596806),(920,118211593576471),(922,16107962512),(923,1135037413930541228),(925,32342381650910976496230442),(930,114852675792881974466011165),(931,37480832969660159670714408),(932,76171477306278366437540040),(933,69520134534379144305860742),(935,8634085150470546735193),(936,7505387856700126030729720984199195),(937,851283145454321821),(938,1670894292203814954),(940,968376736503939206),(942,11585118278274758623261),(949,309521584070576447955929595929),(950,3449191),(951,309521584070549424160954171448),(953,16913399937),(954,132505983885488),(956,8523413693231168536710),(957,113809789468811),(958,73752592532275843088703636),(959,109412398870107956041179215),(961,27918336062),(962,28186771518),(963,28455206974),(964,316947410474810426097557692478),(965,2810159),(967,12766200861180406939674),(968,8486322008206566809616),(971,113809050968161),(972,76171366553746431651799219),(977,131956429406352),(978,1090003065044598898),(980,40546362808845060489775204407403012247),(986,8597218683924583137414),(990,968374536943911051),(991,8855401009271242760281),(995,9187491979034602627275),(999,70729798237272470224715911),(1000,1135030266030686301),(1003,130304208887976),(1010,9150548930945954291766),(1021,8486484121854260568154),(1022,1089999768187879590),(1029,8264929560728911937686),(1053,284758551601751309691830812694),(1054,9298244509316563935374),(1055,8929061901823307538601),(1057,9187564043223428407462),(1068,27717009467),(1069,4462655056206179551408873255616652),(1071,968387731620216971),(1079,16644964481),(1080,986407080079843475),(1081,968387731620249734),(1082,1139547610493460696),(1083,95667176218673),(1084,118761685925959),(1085,40213893525861084426401216250113294383),(1086,8892109845987662585992),(1087,13892935819),(1088,9150621011627119288416),(1089,932345739924947091),(1090,1008906932315152528),(1091,599232500292500697545736077446),(1092,3449209),(1093,118761685901447),(1094,3383599),(1095,1085494518957400233),(1097,1121515067826962569),(1098,74960116115567355374223382),(1099,16107815056),(1100,113810661818503),(1101,69521315270132644193656966),(1102,968382784086392978),(1103,3383611),(1104,3099395317540793450536),(1105,3481959),(1106,38689869460746876463071270),(1107,136904298930380),(1108,4722911475605067776056),(1109,27506309415048039130251290),(1110,15772278923),(1111,1085463728604979342),(1112,127008023109834),(1113,74962293200719308108980422),(1114,1080983771161567322),(1115,13892804747),(1116,1058448728514674830),(1117,91277699689437103546294314),(1118,3449203),(1119,113812742398087),(1120,28723642430),(1121,113808983547975),(1122,13892698183),(1123,13892116495),(1124,9664602209),(1125,842273747646120104),(1126,11142315338119512449038),(1127,118209782169742),(1128,36573880323514957748928556),(1129,109962371203209),(1130,133602945056915),(1131,8523382168583599734931),(1132,136905372786864),(1133,139104396075240),(1134,1044962122311065775),(1135,8338468814851498491950),(1138,3449143),(1139,38689205310399632647012426),(1140,9335174030110903435477),(1141,3416379),(1142,38690238436154151035953181),(1143,139103322218696),(1144,1135039612953886941),(1145,3481903),(1146,8264798949191549976654),(1147,1040449725517127830),(1148,14698111110),(1150,3449175),(1152,4722830383871055749134),(1154,1040432131183337622),(1155,3416445),(1156,1121530462063755417),(1158,8486331036855090684078),(1159,113811198787734),(1160,12765709902292852490266),(1161,113811266068650),(1162,213310893555784),(1163,842269349062525062),(1165,113809252540550),(1166,1040449725315760270),(1167,138548934877277),(1168,12550627462),(1169,96217603424395),(1170,102816082477195),(1171,9799065678),(1172,12215238719),(1174,18136064262251954405949466),(1177,34760011924706101771681818),(1178,16913465473),(1179,139103322177736),(1180,9335174030110500782264),(1181,127008023109774),(1182,1139547611231748312),(1183,16107970766),(1184,139104395829424),(1185,16644833409),(1186,1135041812513841332),(1187,1843228),(1189,1040450275608510671),(1190,9187491977934419378315),(1191,1044962120432017583),(1192,1040432130981970062),(1193,138546586230899),(1194,8929260079443331440723),(1195,842269348726947979),(1196,133055537406035),(1197,12550070355),(1198,8634058125027780444298),(1199,15771295827),(1200,8929264587446643253417),(1201,8634085096041432768608),(1202,102816149790859),(1203,9335169526511208865992),(1204,69521167655635012883234963),(1205,1085463729074946187),(1206,111829881506892948957519927),(1207,102816686727315),(1209,116008544264334),(1212,96218677321870),(1213,8634116677871190270156),(1214,1116989472665108589),(1215,132498466873393),(1216,4949432886693967323635782427803794),(1217,118211392954503),(1219,833263249520951440),(1220,41376927422658410936198717563786805270),(1221,8670983143871089336523),(1222,56826413423925238221193367),(1223,14429642890),(1224,113809588076679),(1225,1532028),(1226,9664602191),(1227,7708172398800220013494626989596701),(1229,1918659564040838266886),(1231,3416435),(1232,16174129201),(1233,12765583798204147130397),(1234,74962293205220159091564751),(1235,100615448510598),(1236,12282159242),(1237,13651153631026661179442),(1238,25569525822),(1239,4722848400468722704410),(1240,136351858401432),(1241,1117027414004408500),(1242,14430101639),(1243,9150404784419448447030),(1244,13893189807),(1245,13893189767),(1246,13208332681418425950255),(1247,37783396492986988307562525),(1248,11585073225236054728730),(1249,129207314800782),(1250,1135028616763613340),(1252,1837521979918901324),(1253,3481963),(1254,103915594293390),(1256,534855082268526168386226962446),(1257,15100420175),(1258,109411771653779054783848495),(1259,3416427),(1260,11437499272096421175334),(1261,35063092006408789468790858),(1262,1035925232752582790),(1263,4722848401019082522671),(1264,132506990731465),(1265,571996610354788214841436921990),(1266,16175136817),(1267,16175169641),(1268,113809252540554),(1269,13892706350),(1270,14020088508102268911676),(1271,1925210),(1272,8486470663288824971407),(1273,8486321992267675230262),(1274,8560298174177856389209),(1275,4722929486155286560797),(1276,120410952851598),(1277,8486470663288824971398),(1278,85770296074299),(1279,123709622509772),(1280,4612231017210392854588),(1281,1053962173263995015),(1282,16107970639),(1283,7896026203352466571403),(1285,16107307105),(1286,1013428127551553686),(1287,16106774545),(1288,38690238436166247341850686),(1290,8389369947),(1291,121510599155912),(1293,9597706286),(1294,4746653365566915461932287771361414),(1295,1053962173465329862),(1296,11437526291494759424041),(1297,747680009636225049),(1298,1080963428250878096),(1299,3514711),(1300,4722884429816101527578),(1301,576493191252230170),(1303,4722645736836559159318),(1304,8486475169637500305608),(1305,1121530462130856089),(1306,1135039612953886924),(1308,15975159621249294188566),(1309,1035945575932575944),(1310,75264635363109005894017224),(1311,136904298954967),(1312,8486331036855090659496),(1313,130307229155533),(1314,13208413754460270772294),(1315,824256049930616982),(1316,75264524642109967430238414),(1317,75264192600716640590938286),(1318,1040455771153162409),(1319,1121523315976364201),(1320,13893189777),(1321,8560329705974331457736),(1322,1040455772629491847),(1323,1121530463808970968),(1325,1058444880224018600),(1326,891425031574052344718489616454),(1327,9187564043226314096814),(1329,136905372827879),(1331,102814404690054),(1332,1008925627905581208),(1333,604188189753717388217981264050),(1334,1053937981860438159),(1335,127558852591655),(1336,981886983818403975),(1337,71335294362919492103053487),(1338,133603012305043),(1339,9298280541963685781725),(1340,100615380738099),(1341,1878060425422848074),(1342,554663635456598577389639958668),(1343,12618090910408166268950),(1344,1040455770549117063),(1345,118211594363033),(1346,2170475350252355925755882562535503),(1348,981897976048467985),(1349,8486466158039527440518),(1350,8486466158039729242251),(1351,579425459663930110101102878920),(1352,70730646931632093518201032),(1353,69520134529876093897367686),(1354,13825712225),(1355,12618009843415447429145),(1356,828762948294213779),(1357,33853797224871843798024232),(1358,284758853980834210783664201807),(1359,1035945575932559499),(1360,127008090284239),(1361,118761685434451),(1363,1035943925054292115),(1366,8855473083357954695207),(1367,127008761258150),(1368,8929206035155875692742),(1369,7932924208295196278922),(1370,1085494518957547718),(1371,1121523315976626377),(1372,12618090910408166268998),(1373,132506990485703),(1374,11585037196439035723823),(1375,599232499111769452597506064552),(1376,198465338834984),(1377,127008090284167),(1378,9335137988668561154249),(1379,932346290217803914),(1380,103367400792108542938767439),(1382,1139547611097555175),(1383,8560329705972183711912),(1384,8929061901822569136274),(1385,1089998115900416135),(1386,109412398870107956040917039),(1387,136905572950073),(1388,132506923630797),(1389,1121528812594921645),(1390,136903762043084),(1391,1121523315976560841),(1392,8560329705974532849870),(1393,76171514204273961841959128),(1394,9298280542513911234761),(1395,1139547610493149365),(1396,1089999768255258790),(1397,4722888963654916128830),(1398,132506721919145),(1399,842273746773524627),(1400,1121529912375042229),(1401,1135041812513849533),(1402,233104854622267),(1404,1121528814205862057),(1405,15101263965),(1406,1121520016703463627),(1408,1139547610023649480),(1409,1085463728873414798),(1411,111829881547431942942285874),(1412,1035947225669820618),(1413,38689869460746876731506730),(1414,1121515068766748853),(1415,9335174029561080512725),(1417,921139219441970303187357958226),(1418,13651153627726985224245),(1419,9187568539678377894089),(1420,118207566995527),(1421,13208413748962376736809),(1423,127006881923177),(1424,4722645732437975711782),(1425,972895731106373779),(1426,1094493471136735379),(1428,9187564043225576104141),(1429,576493741612023834),(1430,1135039612953886923),(1431,1121523862846480534),(1432,139104396075184),(1433,544759813907237043329574289551),(1434,13355924648406880313355),(1435,13892640843),(1436,13893157009),(1437,1089990971155439762),(1438,8523368657784717525126),(1439,5111781311527983705351631355232316),(1440,13892722759),(1441,100067437764751),(1442,1085496714558021774),(1443,34760011924705551143452694),(1444,846820508149126327687409426454),(1446,599229478014840648822615654546),(1447,9298280541962477576307),(1448,73148646198809848877400102),(1449,1139547609419407541),(1450,134705007132872),(1451,596757829582484924594896044208),(1452,1121528813870399686),(1453,1121531013564825817),(1454,1135041812513890484),(1455,1121523863249158325),(1456,8929061902373466046630),(1458,1085463729074946190),(1459,1932092624492609558),(1460,981904030141407378),(1461,8486322025257252274310),(1462,8633913992245169733770),(1463,8633913992795529773222),(1464,9187564045425740357849),(1465,1044962122311000233),(1466,132506923172011),(1467,13893157039),(1468,1049465169229701254),(1469,1040428282691272873),(1470,94905289007702009469853725),(1472,797222905616375946),(1473,4665484109443093349866081937457239),(1474,139104395583661),(1475,1053939631262097546),(1476,98416425255046),(1477,579425458483194356600140841094),(1478,13892763787),(1479,8633913992245169840270),(1480,113811198926987),(1482,114852675792886373519163437),(1483,9187514500331408662735),(1485,1040432681274695830),(1486,6494033116405420875912),(1488,8523413684433464967302),(1490,1630427866859126826),(1491,1040455773166624934),(1493,69823804979453883109982342),(1494,599232499111764944048062873734),(1495,1040432681274704047),(1496,8855274904080005603375),(1497,111829918476942290041921591),(1498,1878064824006098994),(1501,113810930253963),(1502,9187577545776375971992),(1503,599232499111764944048062873743),(1504,127008760782983),(1506,614085967264501865862002835606),(1508,963870386017198219),(1509,100615649869962),(1510,101167352037514),(1511,8486511180284925698087),(1512,73146875099735434166681735),(1513,1121528813870399654),(1516,9335092956520846581959),(1518,1049465171377447046),(1519,1035947225669755014),(1520,13651113095330943262770),(1521,136905372827849),(1522,12483739711),(1523,13825351777),(1524,16107962574),(1525,15033311311),(1527,1135026959375073342),(1531,927843787484176442),(1533,4908912642396202648349303235002568),(1534,842272098110234792),(1535,13825605745),(1536,1925178),(1539,102814606057614),(1541,15033565263),(1542,119853948723275),(1543,101716571013289),(1544,842269348727054478),(1545,129206509232267),(1546,11745247375),(1547,13825220625),(1548,15034073105),(1549,15034073232),(1550,995415378779332754),(1551,1925244),(1552,72846414748459278966317232),(1553,126458199138375),(1554,13825605729),(1555,2072634),(1556,6899911046515666509959),(1557,131957033476281),(1558,13208386729564038815782),(1559,6862977020473640075402),(1560,9150648038178524889256),(1561,96217603424391),(1562,1085468127255666827),(1563,38688983890914605919617038),(1564,1008891537675518010),(1565,103916131229846),(1566,13355929156955920621615),(1567,1121523315976298665),(1569,118209245298823),(1570,16107815009),(1571,128106460790951),(1572,9335169526511208923336),(1574,16913268865),(1575,9335151509361906786461),(1576,1134986279256858703),(1577,132503836164269),(1578,891813343278465159),(1581,9298280542513307328728),(1582,927827294809759772),(1583,1094475326510383247),(1584,8744810635517526139046),(1586,7584096284),(1587,2072666),(1588,1121530463808970936),(1589,16242204859),(1591,828762948495360138),(1593,114852565094406981922807837),(1594,100615649910926),(1596,10536738833),(1597,9298262511619103187123),(1598,13355924648408021327914),(1599,284758551638698843234070356047),(1600,1085495065290563751),(1602,1040432681274720431),(1603,8523238036351483216022),(1604,132506654736553),(1605,9298280542513306992820),(1606,8633778846318163615771),(1607,1139534415615680719),(1608,828762948898177171),(1609,75264524642109965081100456),(1610,8265123242997524987979),(1611,96218677297287),(1613,134705208270977),(1614,132502896590993),(1615,1842038771873669164),(1616,1914089222441812010),(1617,932341891634380939),(1618,8523413693231168536719),(1619,932345739992227975),(1620,129207314800775),(1622,136905372786797),(1623,1080981564823355471),(1624,113811198754843),(1625,129207314800815),(1626,8486434619096563007630),(1628,921139219441970303187357696050),(1630,14314948153214964662301),(1631,891425031574052344718489354278),(1633,1139543212782420168),(1636,1139544861981777981),(1637,16980459747),(1639,103916131229862),(1640,8929061902373466005673),(1641,76170370235846239772459062),(1642,9298276025712023183453),(1644,96768164479022),(1646,136905372278929),(1647,932341341542989959),(1648,9298086840444423774301),(1649,9298262516566905512115),(1651,75264635291046463315312792),(1652,788225053955334286),(1653,842269349196734606),(1654,824254950418817166),(1655,132503232192657),(1656,842273747645841542),(1657,136905372827817),(1659,8043708259925653831707),(1660,1040450275608486038),(1663,1121528813870317752),(1664,76169041687463665823367222),(1666,111834677736913307106238519),(1668,139104395698349),(1669,9187573055923462537397),(1670,1824007880823758854),(1671,1139547611097522381),(1674,16107962447),(1675,98967926169768),(1676,108203104088588605979025455),(1677,11437733490063571353655),(1678,1053955572166901857),(1681,74962256293718160435437736),(1686,60150553536430057217704076),(1687,9298122867041077305433),(1688,616568194535689516738900566168),(1689,1035937327380496551),(1692,127008023109771),(1697,1080990368231719014),(1699,13208620921142909927527),(1700,968376736571383955),(1702,1094492919300546707),(1703,69521167570066619963170950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523274 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x297439781c10d31 0x78c29b853d06fe 0x1c0445189cb0af6 0x654145813908aa) (w 0x18442db85cb049a 0x16bc09a87dd0fee 0x48c32380450b22 0x205401588170a4e)) (q (w 0x1ec4057817d101a 0x11a4453880f0942 0x2dc40886af0ee6 0x123438c80c7093a) (w 0x2d3209ccc4d126a 0xdc62a8a9911f2 0x152c31485691706 0x16bc09a87dd0272))) (q (q (w 0x48c32380450b22 0x1c641b68527018e 0x11a401585cf102a 0x1284246880f092e) (w 0x5f40c180af102e 0x127405b88110d5e 0x31343b98935114e 0x14bc2468a49101a)) (q (w 0x1dcc01585cf015e 0x5aa022cc4d126a 0x87446c85430392 0x1141d18b970aba) (w 0x2bc29780b71022 0x1dcc01585cf114e 0x952022cc4d126a 0x11462d40af8136)))) (q (q (q (w 0x24d43b9802b0b9e 0x191456840b7989a 0x6043d880ed0fc2 0x2d1c0038027004a) (w 0x2044267834d17ba 0x1abc1e383b90722 0x148c5718a3b151a 0x3134022802b0b9e)) (q (w 0x24d440780b70ace 0x1d743fb40c78ee6 0x34c12e881f0f92 0x5d404b800b0c8a) (w 0x13f406383df02e6 0x10fc54683b90df2 0x1c4c34883c70696 0x2b8c51d83910966))) (q (q (w 0xac20284cf0b9e 0x2dc2b386af1022 0x31342918935101e 0xed205bc0450ee6) (w 0x6043d840c7878e 0x1f22091cc4d01da 0x12d43fb81358276 0x48c22b86fd0e16)) (q (w 0x7f411685e70fc2 0x19142c78211032a 0x133c521877519e6 0x173c022852315c6) (w 0x1dcc0158811080a 0x1ec209ccc4d126a 0x115c08987e11466 0x1a4447e81671382))))) (q (q (q (q (w 0x24cc389870d0d46 0x1f2409d83cb0646 0xac2028045103e 0x204462689350ee6) (w 0xd2c21e8c010227 0xd5426780c70272 0x20342e78ae3102a 0x11429189c5016e)) (q (w 0x24d43b9802b101e 0x341408940c7989a 0x1bf44cf86450fee 0x2044202812308ae) (w 0x313449a87730056 0x163c0fd890c8247 0x290c3ba83c7053a 0x10f4312834b0c1a))) (q (q (w 0x191425187f70226 0x271406381230fc2 0x2b8c40a8355099e 0x313401585cf0a46) (w 0x203449a8773008a 0x1aba063c80f016e 0x173c29180c715ca 0x1dcc0228c4d0056)) (q (w 0x31e626817d126a 0x20442028063102d 0x23c42a585670d5e 0x133c05b880d101e) (w 0x173c2918ae3102a 0x1dcc0228c4d0056 0x1f7205bc0c7126a 0x2d140ca40c78452)))) (q (q (q (w 0x48e14d87dc8227 0x40c3f084f30016 0x152c40a86af0bc2 0x74c1a6888b0946) (w 0x173c5728ae3086e 0x118c07187730056 0x10f431782d30862 0x24d405b8c4d0a46)) (q (w 0x26c4c34139808a 0xbc20aec0ad0326 0x2ba0aec15d0302 0x2b4317860d0326) (w 0x2bc2f0815c815f 0xf341a58afd07ba 0x10dc27e86af0272 0x148c251856915c6))) (q (q (w 0xac2e780b715ca 0x1dcc49a8045189a 0x4bc06280de8057 0x1160c5855901fa) (w 0x40c03380c508c5 0x652057c145032a 0x108c231817100ce 0x5e405780dd0c72)) (q (w 0xcc64d802b008a 0x159c2b4888b0696 0x24e435686310c5e 0x323c29140458056) (w 0x2de0158943015f 0x16b43158c9b0329 0xac5f1856701bb 0xa6c04d8b6c81bf)))))) (q (q (q (q (q (w 0xb9431b81bb0273 0x222c4c381950c76 0x74406f834b1652 0x2dc022802b015e) (w 0x1f2438589a282bb 0x1afc2ac86b107f6 0x1c42f082f110f6 0xf1c3fb881107ba)) (q (w 0x18ec3ee86370c72 0x313c68482490cca 0xb4c11f815d0326 0x16ac2e186251652) (w 0x2bc0e880df0696 0x18d405b80450056 0x159c66140458056 0x2dc02285cb0b92))) (q (q (w 0x19e440940458056 0xac02280af02bb 0x2ef40c985b2808b 0x141c29787a905e2) (w 0x18bc08f894b0826 0x2c3c67c815d0c06 0xac31b886f0056 0x5966848194815f)) (q (w 0x1f820b3c6370055 0x205440b881b0d8e 0x59614f816482d7 0x2dc301862f0a0e) (w 0x5c60158045015e 0x6ec1c3816b0fb9 0x222c3fb82e50016 0x16b42e0863b032a)))) (q (q (q (w 0x16dc20a84310cca 0xb4c283862b0c22 0x59c31a86030c5e 0xac05780b711d2) (w 0x149c39482b883a7 0x205440b881b0fc2 0x18ac2a5802b184e 0x42c071862f05a6)) (q (w 0x74c2318461069a 0x23a40b3863502e2 0x11405780b70c06 0x1bdc0ca40458056) (w 0x57401586651a12 0x2de6848254815f 0x62c28180af0249 0x188c3148569059a))) (q (q (w 0x42c24a8add0b86 0x12340ae802b0c6a 0x2e2c22e8176815f 0x4964c18b770136) (w 0x49412a8c4f0315 0x170c3118569015e 0x2b742d58b290b92 0x57424884950056)) (q (w 0x2be17d8045091a 0x2ba092c63b0055 0xac09287f70c6e 0x8c431a87fc815f) (w 0x34244d9866482e3 0x7d612a86350326 0x17242e1856102e2 0xd9449d89a50b56))))) (q (q (q (q (w 0x122c62488ef0696 0x2bc4a1886f090a 0x22ca022c02b008a 0x23bc55d89e10c6e) (w 0x250c437852309da 0xac291865d0056 0x18ec10140af9286 0x29b45dd417190fe)) (q (w 0x287a0fec9b90402 0x15a4576422597b2 0x16ac2b38a90846b 0x2cc42e488d90b96) (w 0x5960b2802a84a7 0x189433286370aa9 0x94c2b3855d0b82 0xa0c06e85c28507))) (q (q (w 0x8d4015804502ca 0xac0578661015e 0xa1e2e0863081bb 0x1f84293875512d9) (w 0x1f7455f81e71036 0x1fdc30281950492 0x205c40a863b0c5e 0xe4431b880f1022)) (q (w 0x298c2e18a3b0ad2 0x374356828717c6 0x2bc022802b04a6 0x18ac1c28a1e81bb) (w 0x18dc0ae852309f6 0x148c477865b0056 0x2bc01580dd02ba 0x3761c88042815f)))) (q (q (q (w 0x2bc143c6390055 0x21bc24e815c815f 0x250c11a8164855f 0xabc1438ac4846b) (w 0x1722157c0af0056 0x16ac1e881871702 0xad6477834b094e 0x4ec0f3825d060d)) (q (w 0x1a443e487dd01a6 0x5f40b9809b02ea 0x10ec40d8ab90e0a 0x11a400482b5085e) (w 0xd341438811015e 0x250c15783dd07b2 0x18ec3fb8045101e 0xac31b8635102e))) (q (q (w 0xad64dd83dd1236 0x261c31a823115d1 0x16ac1a5843918d2 0x15745668a63043a) (w 0xa1c51d83dd04a6 0x11405782af056a 0x1e2c55c42b58056 0x18d43fb881b119a)) (q (w 0x21dc31b88170c76 0xd3403889b90fba 0x203c40883d907ba 0xac1438469008a) (w 0xad615a8819015e 0x1d5c4e585bd0af1 0x4ec18242bb8a4e 0x1cfc0be86910f92))))))) (q (q (q (q (q (q (w 0xc643fb81e70afe 0x175c2f586650c76 0x206c20285270576 0x206445383c90c6a) (w 0x203c1c8802b02ba 0x285c1438811008a 0xaee15780af056a 0x188c2b480b70cc9)) (q (w 0xac2d582530b86 0x2a3c14380af008a 0x205414380450576 0xabc05782b5142e) (w 0x2a3a05bc5710442 0x15c405b886f12ce 0xa1c15780450056 0x9465840b7856a))) (q (q (w 0x2ddc1a68bdf1156 0x18d440d840508d2 0x11440783910056 0x2bc15a82871022) (w 0x59c40b80b70fba 0x31a411a8a7c816f 0x126c02984390876 0x16ac03583b90696)) (q (w 0x2b34531821d142e 0x2bc015894302ba 0x2dc15a8287055e 0x1ae09d894680a7) (w 0x1fdc15dc4051156 0x206a179c125101e 0xd3417982fd8c6a 0xee4408804f07be)))) (q (q (q (w 0x114015834902ce 0xe4414380af08d2 0x1722027c053056a 0x170c2b0802b03ea) (w 0x8c42a441f590de 0x1ac455834d07be 0x1fdc297881b080a 0x7d431d8635101e)) (q (w 0x285c0b383c90b92 0x21bc40884a7093e 0x2bc23480450056 0xad41c88287055e) (w 0x8c60278053016e 0x96c48986891741 0x14bc31d81930406 0x3232179c6370c6a))) (q (q (w 0x2af41818845157a 0x97411486b111d6 0x5d43ee80d30bea 0x864070891302e6) (w 0xbcc0ca82130662 0x65c00586650632 0x15243118c2b0aca 0x1c41eb8bc10a82)) (q (w 0x18dc29784a10cd2 0xa1c0278635083a 0x1fdc1d383c9008a 0xad405788a71a1e) (w 0x18ec11880b700a6 0xaec408404f8056 0x1fdc02783df069a 0xa1c05784691036))))) (q (q (q (q (w 0x203c31a82b50722 0x14c022802b0c76 0x2bc15782b5142e 0xf7a027c183008b) (w 0x14e2e48abb015a 0x23ba027c04f02b9 0xb4c0b5405380a6 0x1844531862f05ca)) (q (w 0x14c4a187f7032a 0x754128824f0fba 0x197432d85c90b86 0x18d431b863b008a) (w 0x14e02785b70056 0x326c31782350cc9 0xac2e48251032a 0x14c291894319ba))) (q (q (w 0x110a057c04f008a 0x18bc14182a103a6 0x19640ca834b0c56 0x2bc2d685ab0cbe) (w 0x148c4a18cdd01be 0xac31c804500a6 0x272c20b4053809e 0x1c043ee8ae7159e)) (q (w 0x94c55c824f0b82 0x287c56e834d101e 0x16442d685ab032a 0x11a431b852f0c76) (w 0x206c31c881100a6 0x250c66e802b0c6a 0x2c22057c04f008a 0x287c56e8bdf1406)))) (q (q (q (w 0x1afc4638536816f 0x1cfc39c86b70eda 0xf4405483dc81bf 0x2dc06f857f0722) (w 0x149c0f382991482 0x20540ca87dd0cca 0x93c2a586230c52 0x170c531823f04a2)) (q (w 0x206c66e80af0b92 0x1144a187f7102e 0x18d431c86370c76 0x60c029804f0056) (w 0x285c52840a9808a 0x13c0298ac50152 0x11601580450c72 0x2032027c7110a29))) (q (q (w 0x16443814053808a 0x149c1aa8a9d1592 0x1aac1f4879c8153 0x145425c84290a3a) (w 0x6541458cb905fe 0x1d0c12782490d52 0x78c0f385a30fba 0x1c444eb899f18fa)) (q (w 0x192c29b872b0e4a 0x16dc4a186110056 0x149c029839702ba 0x102c13681d6815f) (w 0x7ac0f1806881bf 0xc14664851480d3 0x1cf4348871101c3 0x37c0348c7d0e7e)))))) (q (q (q (q (q (w 0x175a0b5c3970c96 0x1ce439d88bd085a 0x1a448a8c7d0802 0x5ac09f813d0cf6) (w 0x192c057835106ae 0x14c0ae85b70056 0x10b44ed40698a4e 0x1ce445e84ad1626)) (q (w 0x7ac070416b8af2 0x4f406f40e1827e 0x12e40b584b281bf 0x1a143b186e50802) (w 0x541a880e101be 0x1db438885390a6e 0x1cfc39c873d0d22 0x188c2b480690af2))) (q (q (w 0x16ac2e485c30a96 0x2a44078add077a 0x11a4015864b0a4e 0xe5c4a1861102ba) (w 0xac40882fd00a6 0xac40a88170c72 0xac613802b0c6e 0x2b746658ae0802b)) (q (w 0x157453188db0b56 0x250c022802b002a 0x18d4015401582ba 0x37e124819480d3) (w 0x15741058c3f0b8a 0x3860ae89430056 0x4f63d880ed0fc1 0x1c2c25c806b184d)))) (q (q (q (w 0x205c02983970dfa 0x203c034881b080a 0x18dc31c8811090a 0x27520b5c0150056) (w 0x1adc4e582231342 0x79c25c87130e1e 0x1f7431d87f700d6 0xd342a481970362)) (q (w 0x29fc55c8815027a 0x14bc202816b1592 0x20441cb80691036 0x18dc40788170c72) (w 0x19a4242849900a6 0x5ae00a84690056 0x54110818303e9 0x199415184c282e7))) (q (q (w 0xc120e9c1b1199e 0xf520ebc20f0412 0x65c3798549069a 0x9a44e0892d0da6) (w 0x2940b1851483eb 0x1dc43b386970e12 0x1d1c2f5802d0c3e 0x7d418c820f0cca)) (q (w 0x2f2104c3970c96 0x1dc4072840b01aa 0x17ac3a0861f0cf6 0xc6410786650b46) (w 0x14449140bd8c96 0x15245b6823d08ba 0x2f4496819701ab 0x824038807700ea))))) (q (q (q (q (w 0x1ec43e487e104d2 0x60425386dd103a 0x20342db846902fa 0x152c40b87f7008a) (w 0x5ac4f0834b077a 0x75412481950516 0x8fc12787950b86 0x1d600a802b0b92)) (q (w 0x7d40cb807101a9 0x47203bc269125a 0x3940f5899b005a 0x415c830702c2) (w 0x1a74365869102d2 0x17ac30f87710ece 0x1dc18c831f0cca 0x1f84134817d0f92))) (q (q (w 0x11a4015881d0f62 0x20341cb87f7002a 0x129c36e8817008a 0x27841a583bd0a96) (w 0x9240ca828b02d6 0x93c3ca85c303aa 0x74c0c080750b92 0x5cc3ee8249032a)) (q (w 0x18ec2e485c303aa 0xac31b86391022 0xe245704001802a 0x203ac34b13fe) (w 0x1d427d85ab00d6 0x1fdc0b58015008a 0xac31c88110c76 0x2054054880e8003)))) (q (q (q (w 0x20440008c490916 0x18dc31c88170a5e 0x206c0b584690056 0x6022880d002a) (w 0x1fb203ac015114e 0x65c3488ccf1382 0x1f5434787050276 0x2a42028ac91006)) (q (w 0xcbc40883550632 0x654022880d0056 0x188c3328d09102a 0x17242e1854b03aa) (w 0x1d452484fb0b56 0x18dc31c880f0a5e 0x206c000848d0c76 0x5423480450056))) (q (q (w 0x2814029400180d2 0x572000c0150002 0x145200ac81913a6 0x18aa03ac71115f6) (w 0x2a652b80778bc6 0x28c42ae80e11495 0x196432d8abb0a46 0x1184022802b0152)) (q (w 0x1d436440bd8002 0x1fdc40b86dd0572 0x42c05e89430fc2 0x14bc2ac846301c6) (w 0xac31d8637101e 0x173c1fd80150002 0x4943fb4075880a 0x2f2035c94300d6)))))))) (q (q (q (q (q (q (q (w 0x42c01586370a5e 0x1d4035880f08c6 0x5400085cf080a 0xbf4015406b87f6) (w 0xac03582fc80eb 0x1ac143881080d7 0x2f62e1801480d7 0x199206acbfb0839)) (q (w 0xd24301872702ca 0xa1c000804501aa 0x2f42ae85690ace 0xac4a18635002a) (w 0x10c431a80d481c3 0x2f42b3855d01c2 0x5400080450056 0x343205ec2871286))) (q (q (w 0x1d8429b84b906ae 0x1cf42fc876d0e22 0x149c2bc89db0e72 0x18ec3fb80691036) (w 0x65440a84270516 0x159c2b4855d0696 0x54015864b0a96 0x205c1cb89430c22)) (q (w 0x149c26289da80d3 0x449e881b072e 0x1072070c02b1286 0x23a42a0834b06c2) (w 0x24f429780e1102a 0x16ac2d2881700d2 0xac05e85910b5a 0x250c03580150002)))) (q (q (q (w 0x295a034c2871022 0xac05eca630cb2 0x47600a89430002 0x14dc0578a7b0e49) (w 0x203c1aa8a850786 0x17243fb854b0bc6 0x114015863b0b86 0x20441cb806b0002)) (q (w 0x20540b388170a4e 0xa1c0348075023a 0x250c0008af9002a 0x2a440740af802a) (w 0x1ce43b6853706aa 0x276c2bc854b0bd6 0x205c1cb852701c2 0x205405785910b4a))) (q (q (w 0x20440348075023a 0x1140158943050e 0x11603580150002 0x203a01dc03b0cf5) (w 0x2054558854b00c6 0x23bc4f08abb0b86 0x1ac26784f70cba 0x204431b88170002)) (q (w 0xac31a881b0c72 0x1142918045002a 0x157452940018002 0x131c0668176802b) (w 0x4040048007013a 0x600080528057 0x18aa022c21d0329 0x652029c5c30cb2))))) (q (q (q (q (w 0x14c2b480638b5a 0x14c2b4819480d3 0xbc4218855880d7 0xd2c301862f0cca) (w 0xf7454683a7119e 0x159c0058091116e 0x1ac68480530ad2 0x2c8c141407580d2)) (q (w 0x18ec31c8b61154e 0x2a62e489dd0c6a 0xf7403886bf0fed 0x199407b84630df2) (w 0x159c31282f10506 0x23cc2e4823f0ad2 0x2be31c80010f0e 0x2ac423183d712e5))) (q (q (w 0x200448087de81c3 0x40c07040f78d7e 0xd2c1e883df17ba 0x2bc31786030cb6) (w 0x1c42b3821b0c72 0x1f743c388f301ee 0x92403a80a91252 0x342431a863700a6)) (q (w 0x1a42e4823f00d6 0x1fc203ac63b0002 0x14ec29b81a10a4e 0x2a629d81a10fda) (w 0x1c41ef834d102a 0x1e1c3b688f301ee 0x24a43ee863b0f0a 0x8fc029854b0002)))) (q (q (q (w 0x18d42e486370492 0x2432057c06900d6 0x92468486390506 0xa22070c5c91116) (w 0x1c05780e10c76 0x1a4035863500ea 0x101425a406980a6 0x10545c6800a80d7)) (q (w 0x94c50f84430efa 0x170415086390cba 0x16942b385ab0696 0x14c03486050c5e) (w 0xd343b680a880eb 0x22c1ef8785102a 0x18dc09c82550fba 0x222c0dd80750b92))) (q (q (w 0x15a42a580010506 0x18e41728be50326 0x1a4302862f053e 0x14e31a863b00a6) (w 0x14a034c40508ad 0x1d64068053817a 0x2a62ec88bd0f09 0x115a057c1f119d1)) (q (w 0x26b432940bd944e 0x3de5da878281c3 0x147a08ec6930f0d 0xa7c5af412589aa) (w 0x18ac23f86308273 0x5864e5878682bb 0x3862c9867101c1 0x26611c8099046d)))))) (q (q (q (q (q (w 0x59629c88a30f0d 0x12e20b3c0010a21 0x5a61cb8c7d0baa 0x2a6a0b5c1b319bd) (w 0xb743464173838a 0x31a45ae8cfe83a7 0x4761cb811c83eb 0x1e3a104c32b0ea5)) (q (w 0x90c5d8420f92b2 0x2052109c2290456 0x11bc372421b948a 0x1b64487422388d6) (w 0x8d62f688ec8463 0xd54121cb671181 0x28fc246843684a3 0x5c09380308507))) (q (q (w 0x151c1ef81cb0156 0x158c1af8631071e 0x2a8c25a4017893a 0x2ae5e089508063) (w 0xe1c11e808104b5 0x49e23486a08103 0x149c3c282510eda 0x5842bf428786aa)) (q (w 0xabe5a3881082c3 0x28aa15aca390cd9 0x19c446042bb84d2 0x22dc46787b485e7) (w 0x26c1728ac7000a 0x80c08186ee85ff 0xf745bb858d17ba 0x21fc04d8b790016)))) (q (q (q (w 0x311c3778202861b 0xf745bb86d90b1a 0xc3643f830d0136 0xc3411e8c4716ed) (w 0x64c04d855d05fe 0x18e431b83b885ff 0xc4e3cc862e861b 0x2082054c5270151)) (q (w 0x20b44148827160e 0x258c42743259046 0xcbe6718ce6864f 0x215441a84351081) (w 0x1084217862e866b 0x11cc3c64341928a 0x1a61aa806886bf 0x2112096c12d101d))) (q (q (w 0x31ea1b0c84917c2 0x5ba1b3cce30882 0x5f4252832f0876 0x3ec085832b00c2) (w 0x6542b389a902a6 0xb0c13f8c8b0ad2 0x33bc059432f84e6 0x3ec13981750316)) (q (w 0x1407d81db092e 0xb0c1398c8b1352 0x11421b4c32f04fe 0x203c1b6c25112aa) (w 0x1e1447e88bd064a 0x129427580c10006 0x30623480010696 0x125c1b4805d0315))))) (q (q (q (q (w 0x38c12e832f0182 0x9f41a0815301f6 0x42c0028bdd0ace 0x15a40ca89a90c8a) (w 0xb0c13981f51916 0x1841b3405d84fe 0x1fc5ce40618656 0x1407d81db19de)) (q (w 0x2212060c273032a 0x338c03080c10a46 0x15a40ca805d0c5e 0xb0c139827f1916) (w 0x17631d89a902a6 0xcd2030c09107bd 0x182060c855064e 0x42c4d4800517be))) (q (q (w 0x76e048895680c3 0xb0c1ef8bdd0c61 0x42c0308091000a 0xc46040619352) (w 0x146c40941f58002 0xcbe00080031422 0x214a19acd2f1025 0xb0c18943418f7e)) (q (w 0x26a431d8091129a 0xd9e5b381f48627 0xcbc19a4369901e 0x1d3c1a0862f0bd6) (w 0x18ec189836908d2 0x38c0308549069a 0x42c02e82c70586 0x18613f852f01f6)))) (q (q (q (w 0x22f4192836d195d 0xc0fa8785144e 0xd02060c0010182 0x1e1445e832517d6) (w 0x14bc3bc80c10006 0x42c00280e30002 0x26a402e806101f6 0x30612e827f058e)) (q (w 0xfbc29b85270f41 0x2d241aa87011146 0x208c41d88288627 0xc4e2fd86e70626) (w 0xc962ed840506c1 0x322a197cb491045 0xc3c143358c76 0x42f58325133e))) (q (q (w 0xc4a192c27f04ba 0x350c192862f08d2 0x60c13983350a96 0xb0c02e80610182) (w 0xc4e12e827f01c6 0x21944158003050d 0x60c6a180010626 0xb0c02e80610182)) (q (w 0x3040c187a501c6 0x1de413f805d00c2 0x42c030852f000a 0x195c13f82c71352) (w 0x17403080c10306 0x17632386450216 0x2cec31784330845 0x3061728d0a80c3))))))) (q (q (q (q (q (q (w 0x9dc2ff8a6b15e1 0x1ae4122428785ca 0x3b422a42458d32 0xdcc1a3816c8587) (w 0x304c4d4416d97be 0xc965ef83de8627 0x2f7a19ac63d15a1 0x69c5b7434188ba)) (q (w 0x34cc45f4361832a 0x17416743698372 0x106c082846686db 0x2c1c408437586ca) (w 0x205c40a880f1036 0x2054054881a871f 0xa42054c001102e 0x93464442918ad2))) (q (q (w 0xe76238851e8733 0x5da1b6c36d0595 0x123c2914097812e 0x6ac174836c8757) (w 0x14e56e8052876b 0x6d60da81ab06d1 0x226a1b4c0071a9d 0x7bc4b543bd800e)) (q (w 0xf1e19f88ba8787 0x4a092c6730249 0x1c3a540138cee 0xf3633786668797) (w 0x2d4211ac66f0469 0x412c43d18006 0xf5e068846284b3 0x27da1f4c09b1439)))) (q (q (q (w 0xc05444138ce6 0x105e00088948153 0xd02213c0010d81 0x18440094341804a) (w 0xf4600083d08027 0xf5a19fc33f0d69 0xb942b543d78192 0x41608289688853)) (q (w 0x30ca20bc003082d 0x2f0449d443181f2 0xc845ca44359756 0x21541938164886f) (w 0x33843604165909e 0x6dc0e48c888877 0x2dcc0ea8b7a836f 0x10fe0e48a46887b))) (q (q (w 0x2db2220c4d51061 0x110441144458366 0x112603788108883 0x113a06fc24d01bd) (w 0x61400d444f86aa 0x22645b6401b8166 0x270c11881570136 0x191c5b641858136)) (q (w 0xad2118c6430136 0x431f881b04d2 0x23e448780e30006 0x65c32387f70fc2) (w 0x23e400588830462 0x148a0c2c6eb030a 0x27c5b8801716aa 0x243a00bc55d15b2))))) (q (q (q (q (w 0xe34097409f8242 0x2060fd80808243 0x23c2118c4df0a3d 0x17a215ac5c30cba) (w 0x2c941408d4d0c4e 0x106c1ba852b079e 0x26fa1bacb250502 0x158c49b438d84d2)) (q (w 0x18ec50f8cf6879f 0x133c00080030032 0x148c27684fb09fe 0xfbc0c1879e88a7) (w 0x152c2298c7f10ba 0xf3c47783850ace 0x200a1e7c523099e 0x116e02d84538c76))) (q (q (w 0x62229c13b08a5 0x116c22980198002 0x133c27f83cf0faa 0x2ddc54443cf8a46) (w 0xe140c1879b04ae 0xf3c4778567108e 0x1b9a12bc52309da 0xf3e43583d30306)) (q (w 0x13ec1e78a1f1059 0x95c31a852309da 0x148c47783850ace 0x95c558880e84af) (w 0x18d427b88ef070a 0x21d431b852309da 0x1bcc1ea42578a46 0x128467f43cf8f0e)))) (q (q (q (w 0x41b8820e88a7 0xdc60f38b2a841f 0xe5c3c389cb0af1 0x116e0008811102e) (w 0x1c5223ac2f70a91 0x11fe3608c5d09ae 0x12160f2807b067d 0x15e2133c0ef04cd)) (q (w 0x14e21dfc3bf078a 0x20020dfc1c7037e 0x1fb20e3c8030a4e 0x26c65a43c593e6) (w 0xf1e0f383c68917 0x203440b83971615 0xcfc3ee890f0c8a 0x123e40a80030002))) (q (q (w 0x17b44f687330ab5 0x207c18c8687142a 0x175c31d831704c2 0x119c1fd80d10bba) (w 0x22940e2837b069a 0x81c0d085271a32 0x5dc038833f1202 0x1e0c4cf85110eee)) (q (w 0x43ee87850eda 0x205407387e10006 0x2c3bd888681cf 0x12ac2e784f901ce) (w 0x1bd41ea40e782ee 0x2274103c8c1069a 0x19144938817072e 0x1c400180010012)))))) (q (q (q (q (q (w 0x236440e449982ee 0xfac36088190902 0x2b440987b107ea 0x2740c1817f02f6) (w 0x5dc0018001101a 0x126c6358baa8937 0x173c27c80e70932 0xf52073c1770956)) (q (w 0x1c2c37a84b31632 0xe5c3c188c1142a 0x191431d8817103e 0x5dc03880030002) (w 0x39c4878499901a 0x123c103854881cf 0x203440b852f072e 0x4487823303f2))) (q (q (w 0x77403885cf0006 0x14bc2c588b0840f 0xcfc40a849b1756 0x77402682070fba) (w 0x43f084f901ce 0x5dc03884ab0b9e 0x4ac1c589b081cf 0x80424d812b967a)) (q (w 0x8cc1b186450a5e 0x1340058d490c2e 0x12ac2e780e709f2 0x87c68a420782ee) (w 0x203404e881d0306 0xc263812b1402 0x285418c80090216 0x4ac44184988257)))) (q (q (q (w 0x191c0ca881f1022 0x72c18b829f0c76 0x14bc40d8d4904fa 0x233c00f810b0c82) (w 0x119c1a68c36803f 0xe5c50a89d11676 0x205c00180011022 0x18ec40f86470257)) (q (w 0x249c085864100e2 0x264a00fc8cf003e 0x249c038810b0256 0x233c00f8aef0c8e) (w 0xeca00fc10b0c82 0x206c322801f040e 0xf3a00fc10b0c82 0x4ae00180011846))) (q (q (w 0x4aa0e5c2e30329 0x81e4088817072e 0x31f401f835709dd 0xefc1bc840b0802) (w 0x1b3c293851507aa 0x1e1c4e586f3072e 0x346210fc8c10e22 0xec41f043638a9a)) (q (w 0x11221d8cb3d06ca 0x25a1e7c63f0c6a 0xb4412e89af0262 0x5ec3e443e1820e) (w 0x1fdc00083e08817 0x6d611081b5102e 0x2c0da87cf0fb9 0xf860838096836b))))) (q (q (q (q (w 0x2cdc25c44498262 0x44608711091f 0x206c20284490006 0x6d465488110c7a) (w 0x55c1f041b58016 0x112640781b50016 0x10141f08131091d 0x1124320881b1022)) (q (w 0x6d400581f50e22 0x1c7c1ee41b5901e 0x7600e89908893 0x345c46582e30591) (w 0x123e08382d08593 0x1424cc0070369 0x114651384508937 0x126a24ec00717a1))) (q (q (w 0xc336449f936a 0x143e744a38002 0x140498a92894b 0x7b412482368127) (w 0x21fc02b44a7835e 0x20c45b83a700be 0x17e0c88a2480af 0x20e2a181d90add)) (q (w 0x24ea011c5690045 0xeec56844ab8136 0x11d43bc8007004a 0x4640ae42f785ee) (w 0x5ec60543bb8a82 0x11cc473447582fa 0x12de0d98c96896b 0xf5c14e836d0511)))) (q (q (q (w 0x33fc520862f0372 0x1b0426889c8853b 0x2f4a1ebc3e308f6 0xaf225dc55d1902) (w 0x11dc16144c385ba 0x131617582cc8587 0x2412221c6070885 0x3ec5cd44d9852e)) (q (w 0xf7402a895c89b7 0x6c457744df86e6 0x7540e4854689d7 0x13c61a2896689df) (w 0x254200fc921003d 0x13ce4828101182a 0x241427981fb1351 0x1e542e38a0e89e7))) (q (q (w 0x20342c0823b0112 0x293421f81d9181e 0xa5c06682f9121e 0x1a045c48bcd0016) (w 0x13cc0d8861115a6 0x20320ecc1110c8a 0x13de3ca83ef0136 0x13e606f82471032)) (q (w 0x6540f88c2f046e 0x2413a8b6105d2 0x207432284f30362 0x20463741f183b2) (w 0x6440c982e51086 0x76440e81f10512 0x20632284f30362 0x20644a8824709ed))))))))) (q (q (q (q (q (q (q (q (w 0x9d406f8d17032a 0x1f74322883f09e6 0x37c07d8ad081bf 0x191404087b10362) (w 0xb9c52d40df8fba 0x37c5d78237052e 0x13cc0d880810f62 0x2042040c63d0fba)) (q (w 0x172404140df8ede 0x2ebc040852f0362 0x21c460640838fba 0x6c4406877907aa) (w 0xf941a68081102e 0x1e1c379809b0fba 0xc00080830c52 0x14bc5e0807111ba))) (q (q (w 0x2c3ee8baf0102 0x8bc0268bc118c2 0x1f74040852f0362 0x26e446787788107) (w 0x14028805503b3 0x14bc0d8808316da 0x20e18887dd0102 0x191c23b80df103d)) (q (w 0x203c40e87b10c76 0x2ff455982e505c6 0x26c206fc2d303ee 0x3d6101800b01ea) (w 0x3d402a804d03b1 0x32140128a4d01be 0xf941a68083120a 0x6c440d80810a5e)))) (q (q (q (w 0xe1c4d441d98fba 0x24140d882e51a2e 0x14bc0418c85149a 0x7620f8c7dd0102) (w 0x37c0f880f500a2 0x24146428025149a 0xd3440d81b10106 0x1f74040852f07ca)) (q (w 0x20c04789508107 0x14bc05589a70fba 0x2ae3ee80830102 0x241414b84f90329) (w 0x8dc21e80ab1736 0x6c4297808312a2 0x1152041c0810fba 0x317c04140ab8b12))) (q (q (w 0x3d63ee81b101bf 0x2e241f7887f1019 0x7444a78c850a26 0x206412d843f03aa) (w 0x8ec4a882110f2a 0x7663ee81b101ea 0x149431f8c0d02c1 0x2e4440688cf0ef2)) (q (w 0xc000800500a2 0x254404081dd102e 0x1f7404181b101ea 0x65413b89051352) (w 0x8ec10881d9049a 0x1f740d880f512a2 0x7440e540818106 0x9dc085890481eb))))) (q (q (q (q (w 0x91c12581950106 0x2aa0e5c0810fba 0x11dc46088a9144e 0x1ec440e81cb101e) (w 0x38c16980f505ca 0x65413b8905190a 0xc00082470496 0x20604080830fba)) (q (w 0x2040d880df0475 0x11dc1b340818fba 0x2ae2fa88cc8107 0x1aac13284030bb9) (w 0x1d1c3a087430cf6 0x8340e285bb0b46 0x2c841bd803d001e 0x19b435b8c2d0456))) (q (q (w 0x1e0c4cf87871146 0x3e29381610782 0x206a01ec63d1035 0xc8c50040df8c7e) (w 0x72e2f680e081eb 0x3da0ecc5270efd 0x9a45008a29095a 0x134c48a41f18bda)) (q (w 0x13b4112420d89a2 0x1edc23b884a8423 0x89622a8457080a 0x118a117c9f102ed) (w 0xe1445942658bca 0xd342a442758ada 0x123453f880e84ef 0x22dc005429788d2)))) (q (q (q (w 0xd9e044817685cf 0x212c08e83ef12f9 0x20621bdc00110ce 0x72e40f88170396) (w 0x2072108c4fb0421 0x86c40c4387871a 0xa262e782888437 0x206a201c5ff1035)) (q (w 0x173c304443d8bd2 0x134e2e7860a89a3 0x206a276c5cf0a5d 0x173c21144f38bbe) (w 0x13de00086208847 0x186a27cc0010c31 0x173c20e44fb8002 0x10862e78420883b))) (q (q (w 0x206a212c5cf0849 0x4329441b8836 0x13fe000865489fb 0x206a281c5cf0c91) (w 0x17f440d427f84fe 0xa06140881a8a0f 0x26ca286c5cf0a59 0x451745118b9e)) (q (w 0xbe017881a8a27 0x19b2207c001081d 0x43c2451b8002 0x147e00087828a3b) (w 0x1e1a296c0011181 0x4367452f8002 0x14e653a881a8a67 0x2b4a29ec001132d)))))) (q (q (q (q (q (w 0x43c445418b9e 0x155600088588a8b 0x206a2abc5cf162d 0x173c5d64295852a) (w 0x15962e78ad08ac7 0x2bca206c5cf0819 0x173c5df45678b9e 0xcf6000833c8ad3)) (q (w 0x2baa2b5c0011149 0x42bb456d8002 0x15d600089de8ae7 0x2c822bbc0011615) (w 0x4480457f8002 0x162600085a08b03 0x145a287c0010a1d 0x451445178002))) (q (q (w 0x73e2e781ce8b17 0x17da2c6c5cf167d 0x4454458f8002 0x167e00087448b33) (w 0xf422d0c5cf19a1 0x40e143d18b9e 0xe0e2e783828387 0x132a137c5cf04dd)) (q (w 0x173c44344cb8b9e 0x16ae2e789608b47 0xcfa2d7c6011035 0x173c285433f8002) (w 0x9ee2e7827a8a17 0xdba06ac5cf01a9 0x415d436f8b9e 0x94600082508577)))) (q (q (q (w 0x4720b0c00102c1 0x41ce411d8002 0x90e0008242873b 0xe3a060c0c11035) (w 0x173c645438f8b9e 0x1862e780608b67 0x2cea054c5cf0151 0x173c0b245bd8b9e)) (q (w 0x421d41658002 0x3de00080f68877 0x206a21bc001086d 0x423f4287850e) (w 0x83e2e7820e88ff 0x74a2dfc001135d 0x411841d38002 0xdd61ba881a8463))) (q (q (w 0xdc2242c0010909 0x410f43718002 0xf3e1e7881a843f 0x12721ebc00107ad) (w 0x173c14e449d8b9e 0x12d600084b4853b 0x206a17bc5cf05ed 0x400745c591aa)) (q (w 0x600081f0801f 0xca063c877018d 0x1c09781cd02fe 0xce16080c90186) (w 0xff407f849504c9 0x482064c2eb1212 0x18c414480330186 0x1472019c2eb16a6))))) (q (q (q (q (w 0x9c44e40ff91ca 0x25408480070dde 0x205402588108243 0x4be1fa85148097) (w 0x14b20e6c0030b19 0x13e00184dd009e 0x7c60a7812105dd 0x13ea132c1210015)) (q (w 0x39c40842c18bda 0x40c15684e90c8e 0x1f82073c26503e2 0x39e09080e7003e) (w 0x1ec440e86dd0ed5 0x1f2423484128243 0x65415383290c5e 0x9741698317139a))) (q (q (w 0x48407f82bf057a 0x204440f8813142a 0x25e449280fd01c6 0x1ef431d800309d2) (w 0x8f40cb864703e2 0x1f84073808f03ee 0x48607381f10f7a 0xb4c623806108c1)) (q (w 0x3fc24682bd02ba 0x280440e4061832e 0x204440f8a1500c2 0x38c00481210fc2) (w 0x13a44bc892501fa 0x1ef4323863b0006 0x23c0fb823d03e2 0x1ef43f0406181ce)))) (q (q (q (w 0xafa090c0e703e2 0xc5c12e812101fe 0xc0cb80610632 0x23c49280e3047a) (w 0x1860f880e703ee 0x5ec0ac805712f5 0x64403087f704b6 0x15cc18240e78326)) (q (w 0x3fe09d84dd0646 0x204c1f6829b1019 0x23ac07f87c902fa 0x14b428f87770e22) (w 0x1843fb8be502ce 0x39c12787950243 0x39e40b881f1022 0x13b420b855d0775))) (q (q (w 0x1fdc06f80e304d2 0x566030818501fa 0x56440c844704b5 0x64c0738185101a) (w 0x91c0ca40e78322 0x9340ac41f18496 0x61440683ef1032 0x564090881082b3)) (q (w 0x207c07381f10f2a 0x164c08e40e7902e 0x37c46c88111032 0xafc15e82690dba) (w 0x2474406851d11ca 0x8ec0ee8055032e 0x38c07e80e70472 0x1843fb881f17ca))))))) (q (q (q (q (q (q (w 0x1f22073c08f102e 0x51c4068811009e 0x248c69c813102aa 0x39e40b881f01ce) (w 0x4860058c150889 0x1ddc07f84750f91 0x23ac296871102ce 0x55603087f70a3e)) (q (w 0xfb426685211025 0x1e541a683d50722 0xd9c038846708c6 0x20440a889f90832) (w 0x14b437a812102aa 0x39c4c784ab101a 0x18440f8be5102e 0x1e542558c1881cf))) (q (q (w 0x1f22090c1770112 0x4840be848d070e 0x1fdc40f8463007a 0x6243ae412180c2) (w 0x55463c87c882ab 0x4841fd841b04d2 0x5dc0448a150f2a 0x203403087f7103e)) (q (w 0x49440941218956 0x1b5440e871d0dbe 0x118c3ae838d08d2 0xf406787c904d2) (w 0x190c4088121028a 0x263c03087f7103e 0x4a405880368243 0xa42a3838909de)))) (q (q (q (w 0x6cc1b58ac30476 0x263c090800b182a 0x1f24191858a8053 0x1fdc4918131028e) (w 0x1d744f7403780c2 0x1843fb881f0f92 0xfb41d8880c8163 0x190c408812508d2)) (q (w 0x5ec0be87951026 0x23ac002881f0162 0xafc36486c30e3a 0x207c134803701c6) (w 0x1a040cb80610fee 0x2f94073803d0052 0x14f43e4402980c2 0x2c60a38922806f))) (q (q (w 0x39e62189230015 0x3282090c1b105ed 0x20a4094c52f0a4e 0x15ea0a3c003104e) (w 0x14bc4e5811d0ff6 0x184154892882ab 0x2104238884a82b3 0x164400181548313)) (q (w 0x1ef45f2415583ba 0x15ec29388148473 0x108411c852f1396 0x2402884cd0692) (w 0x80c0ff87370b6a 0x16440aa86470c72 0xedc10b858503ba 0x16440ee8585028e))))) (q (q (q (q (w 0x35606a8a30828f 0x51e2c28147102d 0x16d426683490841 0x85c2c286390e6e) (w 0x348a0aac0510012 0x11743eb85c10bce 0xf942d5823b0aca 0x2427681b111ba)) (q (w 0x161410b81ff009a 0x92e2c288168473 0x4860d88ab30241 0x2072132cc810a85) (w 0x22f43f082691356 0x207c5f287f70a3a 0x133411c83fb0976 0x140c39b85b102aa))) (q (q (w 0x1440a384ed076e 0x5562c2821703fe 0x204408ec11d1019 0x7742c887f700b6) (w 0x16e0aa86390496 0x5da0aac17d1929 0x34b40c541ff8232 0x26020ffc1ff0ab2)) (q (w 0x108c0ff83ab05ea 0xdec3d341ff89a2 0x148c2348599105e 0x6c36e858f192a) (w 0x18ec0ff816f01b2 0x15f4296871d0c8e 0x5643eb852f1396 0x1de42a585610b82)))) (q (q (q (w 0x297c0db8ba10a86 0x51c27681dd0b22 0x14400480050496 0xc44185804d008e) (w 0x16d41a4873703ee 0x161402d863b0b62 0x3ec643401b842e 0x6c44787d705c6)) (q (w 0x18ec2d8814709da 0x56610b858500b6 0x13b43bc82c502ed 0x18ec26882ab0eb2) (w 0xa7408c8b2e83ff 0x15745ac801505ca 0x36c0ff4119911e 0xc2c026805102b2))) (q (q (w 0x46400483490622 0xd1400d888f0fae 0x85c31d85b10b6a 0x51c002805b03ee) (w 0x55206dc58509da 0x272c059857d0b1e 0x1c742bf852f047e 0x1f74001819703ea)) (q (w 0xd4165863b0c8e 0x36c0b780d90542 0x6c44787d70232 0x1cdc2da85b1068a) (w 0x18ec185831103ee 0x144023804d00b6 0x85c0ee8591000a 0x92c0a3858509da)))))) (q (q (q (q (q (w 0x1de430784f68037 0x2fc0bb8233103a 0xbd436e82ab018a 0xc541858a810622) (w 0x1844f18c06808f 0x134428e8889008e 0xc4409084bb0692 0x1704540800b0a96)) (q (w 0x80413285610fae 0x16d42d8814709da 0x161400d82030c76 0x204200dc003042e) (w 0x205a00dc01b01be 0x7742c88003023a 0xa1a00dc01b0b0a 0x7f2023c0c10a56))) (q (q (w 0x85c2c285b50792 0x85c2c281710036 0x268c3ec404d8036 0x5fc3cd405190ae) (w 0x2ce07d84c480b7 0x1f7a060c1910851 0x31640188011a32 0x3663f082690151)) (q (w 0x205440b8d190fc1 0x46613485be81b7 0x1b7208ec13b0031 0x23f428e41218302) (w 0x19920aaca7f028f 0x864199415996b6 0x5c613480f682df 0xcc41c482b50cc9)))) (q (q (q (w 0x64c28885ad189e 0x5662d6815883fb 0x63c10582491925 0x5045d980c483ff) (w 0x9242a5880f0fba 0x170c3b688bd01aa 0x7fc28e8be30b92 0x13b40ac807507a6)) (q (w 0x199431b85eb0c06 0xbf400182ad0c76 0x31631c83310b5a 0x3142d68be30a01) (w 0x31431b81fc818b 0x140455d8ab48283 0x5662d6863709da 0xc28985590895))) (q (q (w 0x118c3fb80e304d2 0x10140b887f683fb 0x19942f580030c76 0x20442d6833102b2) (w 0x7f440741718c72 0x10cc0a0863b02e2 0x1994062819309a6 0x3162d6833102b2)) (q (w 0x20520a0c40501ed 0x1adc40b87f7078e 0x8543ee823f0a36 0x18dc00180c5170a) (w 0x212a062c2fd0c76 0x4ec08c405180a2 0x1f7440887c90fee 0x31431c82150492))))) (q (q (q (q (w 0x18dc40b82fd0c76 0x4ee0f78ca2818b 0x81a09ac1351021 0x249a0acc80d0b0e) (w 0x1fc4ca4171869e 0x5c649381710016 0x7be1ff842d0ad9 0x10720fec40506b5)) (q (w 0xb7435941ff885e 0x3b40aa884d1096 0x1acc15880f68417 0x1f0c20281550bda) (w 0x8563d687b70f8a 0x47210bcd010fd1 0x1ee43db87af09ae 0x7e4276411d8f56))) (q (q (w 0x8e61af879c83f3 0x33fc52b82a30329 0x2a5a125c24d0492 0x335442b4265880a) (w 0xd340a382248537 0x1f44157414796ee 0x5ec4dc8391030a 0x207214ec25b0306)) (q (w 0x5dc071829d0aba 0x2c0ea834d029e 0x76c11d85430a92 0x7562768a550136) (w 0x6a40ae84690485 0x2f605e852c853b 0x301c0bb80e30539 0xd34001809b029e)))) (q (q (q (w 0x47c318429d8a7e 0x24940a98bc9013e 0x14fc40e829d0016 0x2ddc0ea84ed14aa) (w 0x13ac48b409f8c8a 0x126c4a881db1352 0x51a08fc09b0362 0x184460380030c8e)) (q (w 0x26c0a7817701c6 0x27e08f880f013e 0x51e0b581f914a9 0xf7c1d3853f1469) (w 0x19140bf825b07ba 0x259449289791792 0x51c005891703b6 0x26e08f809b013e))) (q (q (w 0x26c3bc864509d9 0x305204fc63b012a 0x254490831704f2 0x554408411f8466) (w 0x7fc00580d301c6 0x203c490862f08d2 0xa643238003054a 0x2802069c29f054e)) (q (w 0x207c40887c909ba 0xc069881d028f 0x47c18c82090c8e 0x23c04f81a9032a) (w 0xeca047c63b012a 0x20743e48a0109ba 0xc18c8329103e 0x6541cc8734813f)))))))) (q (q (q (q (q (q (w 0x27c19c817d02f6 0x34e0e5881c813f 0x47e207837f09f1 0x13441a38c3114a5) (w 0xc5c155822d009a 0x301c13c80bf05ea 0x13b453389210016 0x2fe0d981910c8a)) (q (w 0x1c5c15f850f0fd1 0x97428e816711ca 0x38c0bc818102fe 0x24940a98bc9062e) (w 0x203c0cb80bf03ee 0x3e400540bf8006 0x9dc121416b980e 0xc407816b097e))) (q (q (w 0x8f40fb864509da 0x191c13b822482d7 0x604407851d11fa 0x1914276800302d6) (w 0x4c40ab820e82d7 0x38c0b541a982ee 0x1914001880f0352 0x124c5b940bf817e)) (q (w 0x191427680bf032a 0x18ec047809b013e 0x204450a8532811f 0x203440f881712b6) (w 0x27e0018647101e 0x5600a8a49169d 0x18ec322809b013d 0x27f440f409b8fba)))) (q (q (q (w 0x1ae26e806a813f 0x162c00c864f01ed 0x147a05fc269080a 0x287a0b5c9ed120e) (w 0x59c38b41a9869a 0x72e2c981288367 0x132a0eac10d0939 0xc05e410d821a)) (q (w 0x27e04f87f683f3 0x43a0ffc3f9179d 0x1a2a116c0cb0302 0x74116824388be) (w 0x148c25e8c1c845b 0x96e116810b0196 0x2da4217842101bd 0x8b408580cb04b6))) (q (q (w 0x1ec4041881c845b 0x96e085880e8107 0x9de065810b0369 0x204417e806f0969) (w 0xfec1c883af084a 0x9dc04887b107ba 0x96c08580fb0196 0xfec07181f880df)) (q (w 0xf7c1a6825b04ef 0xf4c083806f11ea 0x43a037c22d0196 0x1be03780cb003a) (w 0x8b61a483a3083d 0x1ba028c0511011 0x109401e406f8486 0x1bc07e80cb075a))))) (q (q (q (q (w 0xc0d480bc8487 0x8b440780e307f6 0x90c065806f01fa 0x2f41d7800a817b) (w 0x1be03780cb01f2 0x117c407834d04ed 0x1e42037c06f07b2 0x14ac21e40bd83fe)) (q (w 0x334c3f440cb807a 0x6a600182150416 0x15d433d831b1979 0x46413481370266) (w 0x130a0ccc199033e 0x30a41b6419f81da 0x2a820ffc19305ca 0x1042105cb2915ba))) (q (q (w 0x123455042159576 0x8461088522845b 0xdd2121c10b05a1 0x262c458425b807a) (w 0x7fc1da819484ef 0x5542f58ad683ff 0x58213cc0f70a26 0xa662b880030752)) (q (w 0x203a14ec2fd103d 0x2140bb420f841e 0xa7e2408426810b 0x1ee03e807b0cf5) (w 0x1f7203ec26f0999 0x5e4287426f80c2 0x12e401d87068547 0xee1c9848307aa)))) (q (q (q (w 0x8e20d9c0030365 0x8e6001843b07da 0x1b42152cc9109c1 0x88426342a78006) (w 0x59e00181668553 0x115a155c0030a25 0xabe001856b0566 0x109a158c0030a3d)) (q (w 0xc00c42b38006 0x8a600182288033 0x8aa113c003044d 0xc15e422b8006) (w 0xade00182b6857b 0x1aca15fc003057d 0xc37142cb8006 0xbd6001851c85df))) (q (q (w 0x14ca17bc0030a5d 0xc2a2430b8006 0xc5600189888623 0x15b2194c0030ad5) (w 0xc50043318006 0xd1e00185768667 0x16621a7c0030afd 0xc209435b8006)) (q (w 0xd9e0018bee86bf 0x942109c0030425 0xc07042518006 0x586001816081c3) (w 0x592179c00305e5 0xc21d41658006 0x3de00180f686d7 0x116a1bdc00308fd)))))) (q (q (q (q (q (w 0xc0e943878006 0x99e001826683a7 0xf5a10fc003043d 0xc00043898006) (w 0x3e001800e8003 0x51a063c003018d 0xc0e541478006 0x3d600180f48397)) (q (w 0x5aa0aac00302a9 0xc08e416b8006 0x4a60018128823b 0x34a1c6c0030899) (w 0xc05f40d38006 0x7be00181ee817f 0x9e20cfc003033d 0xc10742798006))) (q (q (w 0xa7e001829e841f 0x50210bc003042d 0x1b2c15e40038006 0x1fbc3ee8aad0946) (w 0x6de0db81bc8283 0x23a014c2ad0051 0x63c0dd406180c2 0x1fdc2c587e0811f)) (q (w 0x5965e781648377 0x351a0dec6b70945 0xe6631882a50a96 0x11421d1cb6d0fb9) (w 0x74c15581f50ba6 0x23620e9c2dd01da 0x8fc11442ab8496 0x21e04388ae8453)))) (q (q (q (w 0x8ec16781d10329 0x22e4003833485bb 0x6be08381af012a 0xc0a19ac39b1669) (w 0x205a181c301007e 0x11ac1c9439b8cfa 0x80c0478b6c8727 0xeae2c88128811f)) (q (w 0x2e6a1d6c5350bb1 0x11a415943af89b2 0x5a60b483068763 0xae2183c4d50665) (w 0xafa199c2cb0e62 0x16f423343b3832e 0x74468b43b588ca 0x162a0e8c23b047a))) (q (q (w 0x11a4550423b813e 0xede284834a847b 0xeee11f85c90be9 0x207a1e4cc9d0fb9) (w 0x1fdc3e4881d01ea 0x23604687dc87ab 0x1f721ebc5ed09f1 0x5c440c424f849e)) (q (w 0x1ee03d867e82e3 0xf66232845908cd 0x582026c04d0b91 0x294a01fc03f0082) (w 0x9243ee40418abe 0x7b60f687dc82c3 0x1faa124c4a70fb9 0xf963f187e70622))))) (q (q (q (w 0xfbe6348d3119fd 0xde40fe86a70419 0x7d41598a271572 0x23f40aa832e83fb) (w 0x8361f282f501da 0x1f72197cb650fb9 0x16ac69142918522 0x7460e88b9a86f3)) (q (w 0x20ba1f2c2eb09b5 0x7421fec3eb073a 0x2a820e8c1b1075e 0x8f4407427784ee) (w 0x65c038838c847b 0x203a1d7c54907be 0x11a4238840f9542 0xde61bc87dc8827))) (q (w 0xff61ce83fd10d9 0x8c2111c2230461 0xf8c1f386e508f2 0x6c4152800a8463) (w 0x106e0ea8012854b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,37783396492986988374745143),(1,522480784801194034),(7,2515303550009019421672902249234470),(9,1035928528602734689),(10,623997044324473768516387455091),(11,9187564045425673248975),(12,517964540790104090),(13,15906488491),(14,13892771975),(15,118210050842758),(17,136905372663977),(20,1135034114120212535),(21,8486430116046624153744),(23,842273746773524594),(24,104580053358461655569883162),(25,42041886221535592520729387290466631795),(27,940939013525543582905609707579),(29,258938448241298791826545500775206501218662569782427654),(30,1925234),(31,58830448975883),(32,623994626214584628575316132046),(33,12765664862997775466522),(34,1121528813870022824),(35,75264524655616365983866994),(37,109416273159295822887477290),(38,16174678187),(39,4612167953620597448730),(40,856729468851422489244722987090),(41,9335174030109829619916),(43,113813211979915),(44,9187514500331408580808),(45,119857035821072),(46,1121499123834839191),(47,131953543487632),(48,74961924054142260266500211),(49,1139543212782157992),(51,9334975834338937225364),(52,103367400792108542871592982),(53,104576695600647841765367834),(55,14161666199),(58,1139547611097399374),(59,75264635318065312367788238),(61,23878203610465966420541455),(62,4462672391598191393412995985096819),(64,15503646766),(65,1116976276310638614),(66,84672462856327),(67,1085463728604979335),(70,113809185431598),(71,4746653355894328169277149863297158),(73,8486434621845811880075),(75,113809789468807),(76,8486322025807343861928),(77,8523359635189950996526),(79,138550948626493),(80,1187864),(83,118761685377159),(84,1053968764427460658),(85,91282754466637057448337422),(87,1058442131310518414),(88,96217804750987),(89,136901480038553),(91,75264266383184937822576844),(94,69521499588920504027045927),(95,37783175023969513712836634),(96,9335174029561080242357),(98,139104395567159),(99,11142617126028152455182),(100,1121514517198987417),(101,1099004767009914994),(105,9298276037814301646908),(106,569518312498405754068088193139),(107,1080987069697179706),(108,8634112154473709068347),(109,108207494967663784778072111),(110,12766061192959392145434),(111,1794162),(112,563013732679901244),(115,968370137488081042),(116,118210855911559),(122,4612231017210392829981),(123,63779392602162),(127,940939013525403961419945697309),(130,8486470661088258408595),(134,8043748803868984664179),(137,8892389088408227872910),(139,128648968003659),(140,4243233054552609906714),(141,1135030266232520860),(142,554663030919910800977254080536),(143,113652309244507547402813528),(144,136354542829625),(145,968387731553083438),(146,1585335794821455960),(147,108208048162776981355307078),(148,517973337956999210),(149,1035945567341592590),(150,12618554848791562485782),(151,856720399398518237010145697818),(154,119857236893723),(156,136904768463029),(157,932341891634405515),(158,100065759387671),(160,72544035498902454085812246),(163,9298140883638408863804),(166,6936818045461833425043),(170,517963990832963606),(172,70730646931632093450600495),(174,9187523502580377649304),(176,132503030833198),(178,579425459885146873213295001647),(179,413),(180,60154585300451411963409791226657194010),(181,563012083009683516),(182,5111736740548413319382673162199174),(183,1135011022429913265),(184,16107323535),(185,33853797224871843798065196),(194,14698537135),(196,9150593986729276547159),(198,222104838832168),(204,34760565182894980355907613),(205,31131758528153741401669642),(207,11437526309087280939033),(212,5111781306087595994025131221123159),(215,129204898619527),(217,353),(218,963884131992879242),(219,1085467577432727686),(221,837769593967050778),(222,303),(223,1612345298024603689),(225,9150666050926625734753),(227,8634112156672665083962),(229,4612203994514123972650),(230,623996741465770981068261556284),(231,74962256293718162583183475),(232,1040432130981806222),(233,4464630028179209642009),(234,7932937721842857205875),(235,1414190210337841178),(236,896306371617738378730550288463),(237,932347938948300939),(244,32340684347767820887670790),(246,102815948431406),(247,517967839459205205),(248,98967926202513),(250,428),(252,47834259308566),(254,34760380886610823061626958),(255,1121499123834781831),(259,8634112174271494742030),(260,103916399558813),(261,1121528813870309583),(262,569518312129322200471960215577),(263,8634058128876406464538),(264,9335106470618532085967),(265,747788327911460538984306098190),(266,1117025214578606279),(267,9298167919527810760758),(269,13208949747138566045766),(270,136905372786861),(271,34760565381073707878440974),(273,123323420671523352918745164),(274,846825948315481241548315213846),(275,1360113478899417102),(276,1360184397399375886),(277,1360112928808026126),(278,1121523315909517519),(279,8486470663288825004182),(280,15054128499943426236495),(282,37783396492986989851140125),(284,5111721879523256576128576716988495),(285,76169189527141825707958298),(286,127007485272150),(289,118209782366374),(290,4132304886632685076520),(292,8892172917275247042606),(293,9187564043225642967215),(295,132503030603822),(296,463919145969901590),(297,76473745654661373983580336),(299,1139547610023657649),(300,1117019163707097185),(301,968387731620257906),(303,11585118260682304167978),(306,103367400765086945107173401),(307,11437373171306787553299),(311,14429937710),(312,36272091640008663909163026),(314,614091105900306089425457766568),(315,1058472921126330575),(316,616528899539132577154924429334),(317,9187491977383455948915),(319,102816619585650),(320,100617327632498),(321,9187514500331140137160),(322,94909975052706117683920943),(323,9187496482082192269426),(324,837768498751094899),(326,1121528813870080169),(327,136901546647641),(328,136905372278830),(330,132505044328562),(331,103372345069028722682322966),(332,1035891143395065898),(333,9298276029017134923869),(334,1015922),(335,66526963793945),(337,871585959134056321372469862487),(338,571984519989683841333472575603),(339,563003285842837578),(340,8486326530504804843567),(341,1121528813870317743),(343,6936868843000473018281953585455155),(344,416),(345,6510313560),(346,132506856521949),(347,1396146674501828646),(348,11437499272096421175318),(349,517946396431958042),(350,1396146674501730326),(351,1396146124410372118),(352,13872514559911175979064),(353,12618117929805699014681),(356,3793263735438554786575352534868118),(357,563016481593032760),(366,55314997863460324112515214),(368,4427475311459307946008),(371,113809856544902),(375,68725987041368),(377,28723617905),(378,420),(379,424),(382,2072690),(383,9187564044324550647983),(384,1414163272303001642),(385,1414163272303001611),(386,1414163272302936090),(387,4612231017210728636476),(389,481935743771099215),(390,139101912785034),(391,1135039055814991951),(392,4243215057748501389391),(393,1058459724167897239),(394,5050894460773731803735194545209366),(402,8486479672687170011270),(403,8634112177563386011744),(404,517972787932479526),(406,1558330689328922698),(407,1085462629361762350),(408,63779392733266),(409,6288079354822128305727094372368439),(410,13355924648407215857675),(411,579425459774628592790361669766),(413,7637744776267170939016),(414,3394610777814538248221),(415,463901001343385614),(416,126458401448087),(417,34457559077345613054541842),(419,517972787932512298),(423,26391433527334),(425,6936839127603273488371326264623110),(429,66527433523256),(431,68725987016733),(432,70729023460508926341406892),(433,886401642377635721902182293551),(435,138553095626840),(436,8486470650642897944723),(437,9298086840444423774296),(438,1121499123901980838),(439,296761785104262134830914751935056557793395),(440,481918149437284378),(442,8634044614227690414194),(444,614090803558139171936909811758),(445,8043708243432174264408),(449,569516195771272647961903939699),(451,1053962166820683855),(452,1837521980388663321),(453,75264155684704447117074579),(454,11142315338119445266446),(455,111834272426527470155358258),(457,1967619063543171546052846694842374),(460,59488003666212613389503346504907972711),(461,128655343083563),(462,1585333595798208599),(463,93469629595694),(464,3911088088881111302154),(465,8633913987295756763182),(468,128658296430691),(469,1067416340786896938),(470,111829918476949987696984103),(471,747785607533313106172325617711),(472,14563418204),(473,1396207697397170198),(474,8043748798918967836787),(475,968390482211733654),(477,129752036155439),(478,8486488680436113793171),(479,199018786078797),(481,132502896615563),(482,8634112154473641828406),(483,91277847448039477437923375),(484,132502560841774),(485,8486344547653704138899),(486,113643639274792352479641625),(487,7651205213),(488,1053968764359983142),(490,9298276008122253205596),(491,13872514559911175979096),(492,968387732626915470),(496,113811735658631),(498,1121523313090617497),(500,579425459663930110099156189318),(503,5050916748231932676825507436077208),(504,100616522227758),(506,119857237205085),(510,106394622792125094088638551),(513,136905640812658),(515,6774589757921262547334129345167377),(517,1187868),(518,623997044287575771271648575603),(519,127008090218582),(520,1117025214578606280),(521,1040445321497026649),(523,1116992773346967574),(525,569517404697092263138888147041),(536,96217603448967),(538,8523413693780991590574),(539,14020088509751536082989),(543,100617193595030),(544,9298140911124588765262),(545,75263749811297729922900116),(548,623996742093032377856529334414),(551,12618036865563303231567),(553,9187564043226247004313),(554,1540279456911376406),(566,8486326530506415587471),(573,1837521980254421017),(578,3800385095994014294027),(580,118211795427475),(581,1035941725963935914),(583,100617260679303),(588,963884131992813703),(589,117661637206151),(591,13893034119),(593,432),(594,8634008573885799587975),(596,34759827421229969580310534),(601,1558296054712647754),(603,127005338452103),(607,1117015867252736089),(610,1121496924475826326),(612,8080642278821190549639),(613,8043748803866770071667),(623,4746653365566915461945483857084550),(628,1532018),(630,15705333875),(632,1139547061341700301),(633,16443531378),(636,1693419988130267224),(637,1693419988130267192),(638,1711436585663037500),(639,1711436585662906428),(641,1135035763589070963),(643,136905641074802),(645,76171514199764863649734771),(646,15436898419),(647,871585959134056323021737304151),(650,12765628834750780792858),(651,34760565381070958293868591),(668,101167351881842),(670,940939013525403965817992208413),(672,1040433780785995891),(681,8302003220902327795859),(682,3383355),(683,9187460451637516640371),(684,118761685926041),(687,1135039612953878729),(689,569508639874179046496250413171),(690,6863013045421294633075),(691,1135041810500395123),(692,569508639874179046496250486899),(695,9150666051479267508390),(698,481918149437308975),(704,463901001410535438),(707,113259361722383),(708,940872213068901052624216424520),(709,517946946456313882),(711,871585959134110393705593700449),(718,1008919578443644982),(719,14020088505352482938909),(720,6863017558368448749683),(721,569518312461471699435135221875),(724,1286160),(725,8523413677836462268531),(727,8338887703498350567538),(729,9298280537012527595635),(732,13208765035231608365154),(735,481917599077490714),(738,100616455217266),(762,131951059410991),(793,1121523865061097589),(826,8302016720153049448586),(829,213856219643910),(831,213308745809960),(833,222652312666118),(834,224851335921670),(835,224853617901608),(840,3547451),(844,216057524879400),(847,3186971),(850,220455571390504),(859,3547439),(861,1121528812863414441),(869,3547447),(877,116010826260627),(878,136351656902713),(879,1121520016703504534),(880,7896138818633998917771),(882,224306009833544),(884,9187564044322335940742),(885,14698537099),(889,3481935),(890,3514703),(891,968375087236817043),(895,972895731307700371),(904,3514715),(908,126458200178759),(910,3514721),(918,579425459663930110096941596806),(922,16107962512),(932,76171477306278366437540040),(936,7505387856700126030729720984199195),(942,11585118278274758623261),(950,3449191),(956,8523413693231168536710),(957,113809789468811),(967,12766200861180406939674),(971,113809050968161),(977,131956429406352),(986,8597218683924583137414),(995,9187491979034602627275),(1000,1135030266030686301),(1010,9150548930945954291766),(1029,8264929560728911937686),(1054,9298244509316563935374),(1069,4462655056206179551408873255616652),(1071,968387731620216971),(1081,968387731620249734),(1084,118761685925959),(1086,8892109845987662585992),(1087,13892935819),(1088,9150621011627119288416),(1089,932345739924947091),(1094,3383599),(1095,1085494518957400233),(1097,1121515067826962569),(1099,16107815056),(1103,3383611),(1104,3099395317540793450536),(1105,3481959),(1107,136904298930380),(1110,15772278923),(1112,127008023109834),(1114,1080983771161567322),(1115,13892804747),(1116,1058448728514674830),(1118,3449203),(1121,113808983547975),(1122,13892698183),(1124,9664602209),(1126,11142315338119512449038),(1127,118209782169742),(1128,36573880323514957748928556),(1129,109962371203209),(1131,8523382168583599734931),(1132,136905372786864),(1133,139104396075240),(1135,8338468814851498491950),(1138,3449143),(1147,1040449725517127830),(1148,14698111110),(1150,3449175),(1159,113811198787734),(1160,12765709902292852490266),(1161,113811266068650),(1163,842269349062525062),(1167,138548934877277),(1168,12550627462),(1169,96217603424395),(1170,102816082477195),(1171,9799065678),(1179,139103322177736),(1181,127008023109774),(1183,16107970766),(1184,139104395829424),(1187,1843228),(1192,1040432130981970062),(1193,138546586230899),(1197,12550070355),(1199,15771295827),(1207,102816686727315),(1215,132498466873393),(1217,118211392954503),(1219,833263249520951440),(1222,56826413423925238221193367),(1229,1918659564040838266886),(1233,12765583798204147130397),(1236,12282159242),(1237,13651153631026661179442),(1240,136351858401432),(1242,14430101639),(1243,9150404784419448447030),(1244,13893189807),(1246,13208332681418425950255),(1253,3481963),(1254,103915594293390),(1259,3416427),(1260,11437499272096421175334),(1262,1035925232752582790),(1266,16175136817),(1267,16175169641),(1268,113809252540554),(1269,13892706350),(1271,1925210),(1272,8486470663288824971407),(1274,8560298174177856389209),(1277,8486470663288824971398),(1283,7896026203352466571403),(1285,16107307105),(1286,1013428127551553686),(1293,9597706286),(1296,11437526291494759424041),(1297,747680009636225049),(1299,3514711),(1305,1121530462130856089),(1309,1035945575932575944),(1310,75264635363109005894017224),(1311,136904298954967),(1313,130307229155533),(1314,13208413754460270772294),(1316,75264524642109967430238414),(1319,1121523315976364201),(1320,13893189777),(1321,8560329705974331457736),(1327,9187564043226314096814),(1329,136905372827879),(1332,1008925627905581208),(1335,127558852591655),(1336,981886983818403975),(1337,71335294362919492103053487),(1339,9298280541963685781725),(1340,100615380738099),(1345,118211594363033),(1349,8486466158039527440518),(1354,13825712225),(1355,12618009843415447429145),(1359,1035945575932559499),(1360,127008090284239),(1367,127008761258150),(1371,1121523315976626377),(1372,12618090910408166268998),(1376,198465338834984),(1378,9335137988668561154249),(1379,932346290217803914),(1386,109412398870107956040917039),(1389,1121528812594921645),(1390,136903762043084),(1391,1121523315976560841),(1395,1139547610493149365),(1399,842273746773524627),(1402,233104854622267),(1406,1121520016703463627),(1408,1139547610023649480),(1409,1085463728873414798),(1411,111829881547431942942285874),(1414,1121515068766748853),(1415,9335174029561080512725),(1418,13651153627726985224245),(1421,13208413748962376736809),(1423,127006881923177),(1430,1135039612953886923),(1433,544759813907237043329574289551),(1436,13893157009),(1440,13892722759),(1441,100067437764751),(1447,9298280541962477576307),(1449,1139547609419407541),(1451,596757829582484924594896044208),(1461,8486322025257252274310),(1463,8633913992795529773222),(1466,132506923172011),(1467,13893157039),(1470,94905289007702009469853725),(1474,139104395583661),(1475,1053939631262097546),(1478,13892763787),(1479,8633913992245169840270),(1483,9187514500331408662735),(1488,8523413684433464967302),(1490,1630427866859126826),(1491,1040455773166624934),(1493,69823804979453883109982342),(1504,127008760782983),(1506,614085967264501865862002835606),(1509,100615649869962),(1510,101167352037514),(1513,1121528813870399654),(1521,136905372827849),(1523,13825351777),(1524,16107962574),(1531,927843787484176442),(1535,13825605745),(1539,102814606057614),(1544,842269348727054478),(1545,129206509232267),(1546,11745247375),(1547,13825220625),(1549,15034073232),(1551,1925244),(1552,72846414748459278966317232),(1554,13825605729),(1559,6862977020473640075402),(1562,1085468127255666827),(1564,1008891537675518010),(1565,103916131229846),(1566,13355929156955920621615),(1567,1121523315976298665),(1570,16107815009),(1576,1134986279256858703),(1577,132503836164269),(1586,7584096284),(1587,2072666),(1588,1121530463808970936),(1591,828762948495360138),(1593,114852565094406981922807837),(1594,100615649910926),(1615,1842038771873669164),(1618,8523413693231168536719),(1619,932345739992227975),(1622,136905372786797),(1625,129207314800815),(1628,921139219441970303187357696050),(1631,891425031574052344718489354278),(1637,16980459747),(1644,96768164479022),(1646,136905372278929),(1653,842269349196734606),(1654,824254950418817166),(1656,842273747645841542),(1663,1121528813870317752),(1671,1139547611097522381),(1675,98967926169768),(1676,108203104088588605979025455),(1677,11437733490063571353655),(1678,1053955572166901857),(1692,127008023109771),(1700,968376736571383955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523274 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbbc23c847d0b11 0x10760b3877709aa 0x107e0f1859b0af5 0x1854407841b01b1) (w 0x1c5c3fb82b3073a 0x9b4342441b82ce 0x236c1c2841084db 0x12943ee43858b4a)) (q (w 0x108623482ee8823 0x1122211cca70fb9 0x261c67f4425907a 0x87452488d90556) (w 0x109e17286f68557 0x2be0578ced0329 0x1682214c491169d 0x49445a442f85d2))) (q (q (w 0x65c58f835a824b 0x1bac46b800a8867 0x98c18e85748877 0x9ac13081e8863b) (w 0xf1c051833e83d3 0xacc1ce823c8147 0x199211ec1f50e3a 0x3c4de42618b22)) (q (w 0x15f42f58260801f 0x133c25684af01ee 0x28a130c2b113ae 0x17b420e40a383ce) (w 0x11c4092830e883b 0x4961fe84410536 0x14a43908c9f0665 0x176419083fb101e)))) (q (q (q (w 0x17b400089ab0006 0x128c36582690a62 0x30f2000c2f5117a 0x1ec1c64003801e) (w 0x66418d831f0266 0x1adc13485750232 0x11041ce400f8946 0x138c2cf407b905e)) (q (w 0xc3e4dc87dc8537 0x13fa14dc5930535 0x138c191835f051e 0x2132147c1670eee) (w 0x4a2132c7c504ca 0x79c1e38d1912fe 0x27641d684fa8637 0x74a190c2690bda))) (q (q (w 0x101c3d341d388ee 0x69e0d387dc8647 0x1f720fdc1fb0fb9 0x88404e4095812a) (w 0x93612687dc813b 0x952100c2210401 0x7dc3ee42558442 0x6c60d887dc83ef)) (q (w 0x1f72044c0890fb9 0x91c3ee42338466 0x6e611081b8848f 0x261a199c6e10fb9) (w 0x27343ee435f8442 0xff65b587dc875b 0x1f72203c2210ac5 0x2ddc3ee443d9306))))) (q (q (q (q (w 0x11161108ba08883 0x2eaa223c2210ad1 0x2e143ee44498442 0x113660887dc8897) (w 0x1f72228cc2f0fb9 0x22e43ee4237846e 0x116648787dc88af 0x1f7222dcc6f0fb9)) (q (w 0x884374445d958e 0x11d658187dc88cf 0x1f7223ecc150fb9 0x25443ee433b8676) (w 0xfa61f487dc88ff 0x1f72241cceb0fb9 0x8841b4449194e6 0xe0e110838286d3))) (q (q (w 0xf2a249cc130fb9 0x220c3ee43cb8442 0x127649187dc892b 0x1f72252cc350fb9) (w 0x8844ee44a7924a 0x12b61108a5e8957 0x1f72257c80b0fb9 0x44c3ee44b5987e)) (q (w 0x11b6110846c8227 0xaa082c2210209 0xf0c3ee402b8442 0x12e648987dc8787) (w 0x2e1a04cc0990fb9 0xbfc3ee44bb8442 0x76e0ed87dc85ff 0x10d21b0c3610fb9)))) (q (q (q (w 0x10c43ee44358442 0xc4e18987dc8863 0x6da0c2c1850fb9 0x122c3ee41b78442) (w 0x24e04987dc8917 0x1f72063c221018d 0x39c3ee44bd922e 0x92e12587dc81cf)) (q (w 0x1f720f8c1f10fb9 0xa43ee413b8276 0x12de25b87dc8053 0x1f72030c0610fb9) (w 0x2e3c3ee40b18162 0x131e5b787dc8987 0x1f720a0c2210281 0xb743ee422187ca))) (q (q (w 0x23e04787dc85bb 0x1f72043c0870fb9 0x32cc3ee41af835e 0x2be05787dc87cb) (w 0x1f72217c42f0fb9 0x7443ee441b8836 0xa9615287dc83a3 0x9e20eac1d50fb9)) (q (w 0x11cc2074279880a 0xd34219440f88d2 0xe161c284408867 0x1204050c0a10f29) (w 0x13360c2836707f2 0xfe429d8b410f29 0x153445184cd0342 0x204c40c881f15ea)))))) (q (q (q (q (q (w 0x2fa431b87f7102a 0x37c1b344cd903a 0x1d9c190803c899f 0x22f425186cb02ce) (w 0xc863fb881f05ea 0x13462b8841d13dd 0xf2269c64306cd 0x204c26685b709a2)) (q (w 0x133640e8637103e 0x133440a81210641 0x48640e8637055a 0x155c56e8b0f0695) (w 0x3dc2a586328643 0x118c1a683fb0a76 0x1b2c15f80e308ca 0x3de17a876d0946))) (q (q (w 0x207c408853d18c9 0x18dc32188131032 0x128c34881670eee 0x11963fb81f50e22) (w 0xda266c5a90f91 0xde321881102fa 0x1192268c81f0fee 0xbcc38887f7006e)) (q (w 0x1ddc31b881f1032 0xf4251869102ce 0x57417f811285e7 0x11a43e481790522) (w 0x18dc40f83670a7a 0xab44f581851022 0x136e0bc87b089b3 0x14f408a84e18f92)))) (q (q (q (w 0xd9c40889d9057e 0x18dc32181a1103e 0x2054409826909b2 0x59c3bb82f30fee) (w 0x1c4425186910d96 0x45601e812103ea 0x169c1d284910b91 0x1fdc09a858a8923)) (q (w 0x18dc321817d013e 0x45601e811509b3 0xf22271c17f17ed 0xfb43c9824f16ea) (w 0x45417987ff0ff2 0x14f460b84cc85e7 0x1ddc4098811103e 0x1c44251869102ce))) (q (q (w 0x5fc62844eb83ea 0x13ac17944ef8f8a 0xf408a86430c6e 0x3c4342822285e7) (w 0x134a111c3e304ce 0x88c40780f708d2 0x121415f89d905a6 0x203440f82690342)) (q (w 0x1c5c3fb88151026 0x45425186cb02ce 0xf417986370242 0x18dc01b881e81ef) (w 0x1ddc3488711006f 0x1fdc0b384a303ea 0x3de01e80f7022b 0x204c408847103f9))))) (q (q (q (q (w 0x44f74121903a 0x3dc2b88637103e 0x601e881d0fee 0x136a0a8c15108b1) (w 0x2fc2028135152e 0x2fe409881f1022 0x2064408875d18c9 0x9a42518691103e)) (q (w 0x190c31b88130fee 0xa405f880e8447 0x654176815c817f 0xbbc234802319fe) (w 0x307c2ae88131022 0x190c00080f7055a 0x87423242238446 0x136411180f70002))) (q (q (w 0x3de246880e8003 0x4a2000c0010079 0x122c0ee83df0b72 0x1db415680d713d6) (w 0x200c0e3880105ea 0x23a06bc001100a 0x116401284df0246 0x7741ef82bb0262)) (q (w 0x27ac31c808f8916 0x2fa4091c001055a 0x52c11d41c781ae 0x38c1d9414b8262) (w 0x27ac37584590746 0x52c5f482238002 0x35c13484a30d96 0x27ac04741c7838e)))) (q (q (q (w 0x71c06b8001055a 0x52c111408f97d2 0x1fdc13484a30d96 0x35e047893f0c72) (w 0x17ac40785571479 0x1fda0a5c5d9160e 0x17b440e41238246 0x205c1d480d90296)) (q (w 0x22f440a881f1022 0x4156812305ea 0x1fdc13480d7011e 0x1de24680768247) (w 0x2c6c2f883511141 0x10ac03b881d148a 0x17ac2cb859507f6 0x3641c3838f0bba))) (q (q (w 0x206440688170752 0x9a43b682ad102a 0x23c00082f5117a 0x23e09187f701ae) (w 0x203440881d9102d 0x35e40a881f1032 0x10240e081a51335 0x17742f983290a6e)) (q (w 0x36438c841f066a 0x207c40688170752 0x275c3b682ad102a 0xbd445e82690562) (w 0xf1c2dd8c3c8247 0x206440b83a901b6 0x1adc3fb82ad102a 0x275c17a876d0946))))))) (q (q (q (q (q (q (w 0x23e04780010562 0x73c0a5c121101d 0x2fa429883d3030a 0x203c09e84168383) (w 0x83a0e3c1cf0302 0x71c49f41d9826a 0x23c27682ad0382 0x70600087f704d2)) (q (w 0x23649d808d0e69 0x4f40e3c1790f91 0x204420282791346 0xab4046880f030a) (w 0x204c0fa871104d2 0x9e2046c813188a 0x2adc5804223827a 0x604111423b811a))) (q (q (w 0x23411d880f18ce 0x23c27682ad0382 0x23600087f704d2 0x204c05f81851889) (w 0x7d4513808d011e 0x60c5ff40bf8fee 0x440c8503030a 0x282046c0bf011a)) (q (w 0x98415983f9081e 0x205c40c86391022 0x79c0478813188a 0x205c2ba83190232) (w 0x2343fb82690002 0x5f431c8134811f 0x205c08c808f017f 0x23e3fb8001011a)))) (q (q (q (w 0x204c5058a5117cd 0x207c2c9857d0722 0x275c0f38819011e 0x43fb88170562) (w 0x1a44142817d011a 0x9a4000808d0946 0xbf4046c08f0fee 0x1ddc14d8c64811f)) (q (w 0x205c40c87f702ce 0x204c047881f0002 0x204407f89468383 0x23411dc0df0447) (w 0x207c40b81c10fee 0x128c34881670eee 0x23600081f50e22 0x67c23b84330585))) (q (q (w 0x67e0c087b10dba 0x88a046c08f0119 0x1b7468d408f830a 0xab4127817f098e) (w 0x70604687f70002 0x88e0f1831f0601 0xb5c0bc82450f92 0x65c4ec86dd05b6)) (q (w 0x16dc156823f098e 0x23440e8001102e 0x1a4436587f704d2 0x27ac2618458847f) (w 0x65c0718c17048b 0x1fdc4ec82b904c3 0x99e00084a30d96 0x6141fa823d0835))))) (q (q (q (q (w 0x1e5440e8267182e 0x425186cb0382 0x2762133c08d018a 0x5e436e841704c2) (w 0x1b2c0e0879504ce 0x406282ad0946 0x204c3fb8269011a 0xb4052426185fa)) (q (w 0xe7c33d80710cfe 0xc7c0b181dd03d6 0x4d42c582bb0a2a 0x65414586391022) (w 0x131c122824d101a 0x4407281970f92 0x105c4ec80e302fa 0x8fc38881c10f2a))) (q (q (w 0x128c0fa86950d96 0x9a440b80c50aaa 0x6043d882ad0dba 0x404687f704c2) (w 0x57c0e3401185fa 0x207418d8815047a 0xbd43b684a30d6e 0x23413485750232)) (q (w 0x440b80110fee 0x203400781c6805b 0x128c3658a21005a 0x443fb8269103a) (w 0x150a007c001102e 0x6841ad88150a96 0x1ec44ec8481032e 0xab4276800f0dba)))) (q (q (q (w 0x128c365881d0fee 0x204c17e80010022 0x5f40cc87c8801f 0xb625186cb13b2) (w 0x3c0c086dd05fa 0xab43fb88170022 0x2b042ad400f8002 0x203c4f883a28023)) (q (w 0x38c09e82450162 0xab44ec82b9032e 0x50a052c1790002 0xaec258803f0176) (w 0x1a7c35281e30532 0xb6465c875b0ebe 0x5e43d880a505aa 0x1b2c308864b02b6))) (q (q (w 0x17741fd88170946 0x22f413480010752 0x32e201fc00f05ea 0xcd4145867b0eb6) (w 0x914126880d032a 0x69407180b9098e 0x192c4ec82b9032e 0x128c3658611018a)) (q (w 0x440b82b113ae 0xbd445e82690bba 0x1a92052c00f011a 0x6fc65c875f0446) (w 0xfc3e480a50526 0x205c05488150752 0x1a44308864b0002 0x22f4134876d0946)))))) (q (q (q (q (q (w 0xbf43fb800f05ea 0x27641698c68807f 0x150c0ca81970c0a 0x157406284ed096a) (w 0x1b2c000803f05fa 0x3c04687f70946 0x79c0d08002807f 0x1db440b88150752)) (q (w 0xe17a82b113ae 0xfc3fb864b0002 0x332c25640a585fa 0x4156803f014a) (w 0x912007c00f011a 0x276415c819701c6 0x254c054403f8002 0x1fdc13480a5903a))) (q (q (w 0x266a062c001001e 0x6940ce80b9066a 0xfc4ec82b9101a 0x3c40b881f083e) (w 0x2ec341403f8002 0x9a415681bb0606 0xacc1df847a8173 0x32fc0d280b90c9e)) (q (w 0x63434c86870e5e 0x177401f81bf05c2 0xea440f85f3083e 0x205c40980a9102a) (w 0x128c34886cb0b6e 0x184415889d70eda 0x1fdc17a88bd04d2 0x4046800f018a)))) (q (q (q (w 0x15d43268c3c807f 0x205c05483a90006 0x1fdc13482b113ae 0xfe000803f0007) (w 0x17ac03b8123101d 0xfec04782ad01b2 0x207c13485dd014a 0xfc3fb88170752)) (q (w 0x128c34881670eee 0xbd445e81f50e22 0xa01fc001001e 0x2b6a001c03f0002) (w 0x13404c403f82c2 0x3fc27040778522 0x207c1b388110902 0x1ddc00180df011f))) (q (q (w 0x1c44251869102ce 0x440b87f703ea 0xbfc60b4099801e 0x93c0ae81950f2a) (w 0xa4403b817902c2 0x204423480ff0f92 0x26440e80df06ce 0xab440b8813103e)) (q (w 0x1a440b387770006 0x3c0fa87110946 0x1de04687f70002 0xc40b823b103d) (w 0x128c34881670eee 0x400781f50e22 0x37a03bc7f700ee 0x28c26640038006))))) (q (q (q (q (w 0x1a44001881116fa 0x1fdc40b8815103e 0x3c25186b700ee 0x4d41b840038002) (w 0x2661a6844080ef 0xe740c28a95123d 0x1ddc38b8813011e 0x1c44251869102ce)) (q (w 0x67c047c81d03ea 0x1fdc40e8029101e 0x289c25186cb0006 0x4007881703ea) (w 0x104c08f4029855a 0x1a1c3998231101a 0x9a42f68a21086e 0xc298808d0b6e))) (q (q (w 0x59c3bb87670e2e 0x1a440f3825f0d96 0x3c40f87f70946 0xc1e7823c8147) (w 0xd0c05d85148153 0x135423c84710616 0xf9c06f881106ce 0x28c054880d07c6)) (q (w 0x3c40f81f50e22 0x1b740c382848147 0x3c156802d04d2 0x4d2016c7f70002) (w 0x5f404f837101be 0x204c016800f0fee 0x128c348881d0146 0xa60148001102e)))) (q (q (q (w 0xfb459683dd1019 0x23641278b430f2a 0x157415684ed17a6 0x92c23484ce805b) (w 0xd9a051c81311b2 0x28a054c7b108e6 0x2340018029005a 0xb64098001001e)) (q (w 0x114c67f813d01ed 0x65c4ec82bf05a6 0xab4276826917a6 0xd3453782bc8147) (w 0x4f4634845505a6 0x11a4250880f0806 0x92c53b8a3f032a 0x28c10e85cb049a))) (q (q (w 0xa42ae82ad005a 0x289c25186cb0006 0x3c04687f703ea 0x32b461e400f8002) (w 0x275c00784ad0a4a 0xab43fb88170562 0xa40018001011a 0x61453882588003)) (q (w 0x43f040039026 0x114402f82dc801f 0x51400583f10846 0xa622c89eb02f6) (w 0x27c53881c30399 0x3c18984590052 0xb631b86430926 0xf142a680990a6d)))))))) (q (q (q (q (q (q (q (w 0x43f787f30fd6 0x23601682f50eda 0xc9c44088c50a6d 0x10440e18853109e) (w 0xbd43b689eb011a 0x2c4014402d805a 0xb6016803c8053 0x3c20881c31025)) (q (w 0xc4c0e8402d805a 0xb4046c9eb001e 0x13b41bc87e08147 0x28e01680010146) (w 0xbf406f82170fcd 0x28c3f487f30826 0xe8a058c001005a 0x6c423f80b990fe))) (q (q (w 0x28c01e89eb0162 0x2bc0c5402d805a 0x124c22e82eb05ca 0x27ac00783130052) (w 0x1d4402140a3805a 0xbd445e81f50e22 0x10e20282b113ae 0xf640cb834d07a1)) (q (w 0x2be4f5810b048a 0x62c12380650675 0x3242ab8029006a 0x65424f810b0642) (w 0xa631c842f0182 0x3ec16289f502a9 0x11641cf87b501c6 0xfa41ee88b700aa)))) (q (q (q (w 0x319c31c8029101e 0x2a014c9eb093e 0xd637589a902a2 0x3c24f80290a06) (w 0xd82014c02d0146 0xb9c46740658276 0x127c051c9eb04b6 0x141c282885a8163)) (q (w 0x3ec16380cb0316 0x5bc0f8839f00de 0x15402483a708b2 0xfa400488b700ca) (w 0x14ac14380b107ba 0x127c17e8035007a 0xb401489eb001e 0x345c17282a48053))) (q (q (w 0x10bc23f8cd903f6 0x6c423f80b90362 0xa44f5800f093e 0x2e41cf402d805a) (w 0x6c401e804993d6 0xa4016800f0163 0xb606e83dc8053 0x1a44388877709a1)) (q (w 0xa425181f502ce 0x19205cc03d0c6e 0x2ee453830d04ae 0x2ec1a28afd06e5) (w 0xa406083df07ba 0x148a05dc0b90822 0x140c1ee87c70982 0x2ee01480b90176))))) (q (q (q (q (w 0x3062468557126d 0x2be00780b9015d 0x116407180990449 0x2bc40783e9116e) (w 0x104401a80290302 0x27ac05d81f5144e 0x207a04cc0b9001e 0x17ac40c881701c2)) (q (w 0xe7c03782c70196 0xfa445b805508b2 0xd404f80a307ba 0x26417e89eb02fa) (w 0x2e4014800f0822 0x6c405c80488053 0xd2a014c029001e 0x1262148add161a))) (q (q (w 0x10a456e86ff0695 0x18c421c834a80ab 0x160c3da8be30c5a 0x44c172804907ba) (w 0x2662488637093e 0xe442bc85910429 0xc92051c3dd07be 0x109c00540af8822)) (q (w 0xfc1ee8195074e 0xa40578053090e 0xe1401440538822 0x2e64f5885e815f) (w 0xb8c0a284750315 0x2e422e800b0406 0x233c12281a7032a 0x10444f580290216)))) (q (q (q (w 0x210402188508173 0xe4412c87ff064e 0x2e4208880f07ba 0xd4014844b13d6) (w 0x197429140438822 0x2e3413a83410b86 0x110427883b9094a 0x104401a804307ba)) (q (w 0x27ac0078029015e 0x1b4127833a8087 0xb4446989b10316 0x2c0668489028a) (w 0xd741a5845908ba 0x4344f5831307b2 0x1b61898459116e 0x22dc00581450005))) (q (q (w 0x1264007831308b2 0x3c1898459116e 0xd245418bc48007 0x1b422e835d019e) (w 0xc08683d90016 0x22dc1f289eb0052 0xe007831308b2 0x11041d28a0d02d9)) (q (w 0xf9400181af07ba 0x27ac007831308b2 0xa402184250086 0x14c03a400393d6) (w 0x10bc01a80990a06 0xf4c4f58003093e 0x192001c00f0052 0xa4252819502c2)))))) (q (q (q (q (q (w 0x1cb41ba800a8087 0x1bc2d7834a80a7 0xf7422c83a7052a 0xd40298043116e) (w 0xa401e84110a56 0xe007800313d6 0x27ac1d14029811a 0x13b45d38aaf0666)) (q (w 0x3c00181b10052 0xe00780030162 0x41c042817b14e1 0xfe40e187950053) (w 0x101a01ac8191026 0x42c46782a9019a 0xe441968c748087 0x22b41ee84050016))) (q (q (w 0x190c4088043101e 0x4340da40538006 0x176a032c005000e 0x17c413186e50802) (w 0x7940ef819b0d0a 0x68c11383f307ee 0x31c2fa8795016a 0x14c038808b124e)) (q (w 0x205440e881100ca 0x190c1e987f71032 0x128c35b81f50e22 0xc00782f5117a) (w 0x40414082a880db 0x1b6036803c811b 0x79c1a388c30435 0x205c40a881d0752)))) (q (q (q (w 0xbd43b6806d0fee 0xe6c11340998006 0x264038808b0bea 0xc25186b700da) (w 0x4c412e85be8133 0x42c46780af8552 0x2be05781768163 0xd4c2ca83950af9)) (q (w 0xe437584771022 0x20c00587b106b2 0x2bc071810101f6 0x20643fb80b1101e) (w 0xe6c40e8815102e 0x275c0fa8a2700da 0x2e600780030562 0x2ae038808b0155))) (q (q (w 0x25c06f86750069 0x2e40028007020e 0x205c25186b70156 0x3c03680030fee) (w 0xdc01e40358132 0x1c4412c88130fee 0x1a440b3877703ea 0xbf201bc00f0946)) (q (w 0x275c21280a30752 0x1712036c8170562 0x23340cb83bb0756 0x1c40458927071a) (w 0xdc40b839b00da 0x1fdc40a84a30d6e 0x3c01a800307a6 0xde12d8872806b))))) (q (q (q (q (w 0xd6007849f0069 0x22c41d783911749 0xeba036c1e706ca 0x2662768ab9069a) (w 0xd4209863709a5 0x84a051c81d1026 0x31d435b80710116 0x2c251819711f2)) (q (w 0x16ac2a080030ade 0x2e6375803509da 0x1adc1bf81731199 0x1ddc21b84f900e2) (w 0xc7463a84a30ece 0x23e400581670bda 0xc3fb8817103e 0x104c37585410a62))) (q (q (w 0x28c05c86390b6e 0x2e640e8035001e 0x203c35b89d700d9 0x20440fe84a30562) (w 0xc1e987f7102e 0x28c01a84130a62 0x28e409881d0172 0xbf41b340b981be)) (q (w 0x2e405180350826 0x24ea051c813103a 0x2e61ba8d3913d2 0x207c2028235128d) (w 0x190c40787f71022 0xd4051863704ee 0x31653c82ca8177 0x31205dc0bb0079)))) (q (q (q (w 0x207c142810108ee 0x60431c800b0f62 0xc01a85410dd6 0x8442348098818b) (w 0x5f406285031022 0x1a444eb806d101e 0x128c1588a270d6e 0xd4001881703ea)) (q (w 0x2ec00780a30fee 0x1fdc03b8816806b 0xbf406f817d013e 0x28c00180bb006a) (w 0x13b42564035903a 0x1de59683dc80db 0x2e5c02c8075169d 0x2f8c51d405987a6))) (q (q (w 0x4a41a385910722 0x20643cb80528133 0x7d44098711093e 0x11cc0964053801e) (w 0x3ec00587b10dd6 0x2bc40780e30202 0x205c40980ab0162 0x1adc0fa8a27093e)) (q (w 0x14c00780030946 0x28e01e80538fee 0x282a058c8ad0015 0x205c40f829b0816) (w 0x2ee3bb87f71032 0xbf4062c1671026 0x2c2029c0530146 0xd9a051c00f093e))))))) (q (q (q (q (q (q (w 0x2c6550843b08d2 0xd9c23983f90141 0x2c440786430143 0x40440c8637093e) (w 0x14c00788130146 0x1ec414480b28147 0x7f4234847316a6 0x204c493893b101e)) (q (w 0x319c17e853107a6 0x2c601a8053001e 0x312059c10b11ed 0x62058c0a30162) (w 0x51440780c587ea 0x1e5c63a893b0262 0x319c31c82fd1032 0x2c400780531026))) (q (q (w 0x51404f830480a7 0x227c0558c750262 0x205c1cd80bb111a 0x1b6a05dc0030fee) (w 0x2e405984ed0716 0x2c402980ba8167 0x14e40980a3001e 0x42c1c1842108c5)) (q (w 0x127c02980030416 0xe82051c035001e 0xa9c09f846f08d6 0x257c26a801905de) (w 0x207c40880a3101e 0x190c2b883d30fee 0x28e409803d0c6e 0x62c033843f04a9)))) (q (q (q (w 0x22c06180cd1282 0x101c1548383076e 0x42c06484870086 0xf4c03a849f0006) (w 0x2f32033c2fd006a 0x2a7c2558a6905d6 0xc0338253016e 0x1d456280a3093e)) (q (w 0xd4007863907a6 0x2b9c022406780a6 0x13b4033855d149e 0xd4007805305fa) (w 0x13d40c540678146 0xe0c04580551666 0x32402188f90016 0xd424f80030216))) (q (q (w 0x26440a40558dd6 0x15400188170736 0x19c05180350a06 0x95202ac053001e) (w 0x31d404588d9043a 0x15452788f90016 0xc27685030dd6 0xd4029800f093e)) (q (w 0xda02ac0670146 0x2a7c0054037893e 0x127c02a8295006e 0xc0468053001e) (w 0x1d602a800f093e 0x127c005809100ed 0x157400780670146 0x19e01a805300ea))))) (q (q (q (q (w 0x19c29c82e90089 0x15406f804700ea 0x28c01a800f00a6 0x12a2029c115008f) (w 0x68c03981f906ee 0xd341b9880f01c6 0x10c057834f119a 0x2ac2fa879507b6)) (q (w 0xe441e086b70306 0x127c14c81290946 0x1f8440b839b102a 0x14c00180010fee) (w 0x14e01e8043808e 0x15d4216813304e1 0x27c070816b06e2 0x205c40f817d0f92))) (q (q (w 0xc00087f71032 0x11c17e80350c22 0x10e021805300ab 0x205c1cd80c10131) (w 0xc40a81150a06 0x10c01a8059006a 0x18a45e64053808e 0x2d5c59685230956)) (q (w 0xdc51d8a9f066e 0xbf401e80df052a 0x10c029800f093e 0xde01a80470006) (w 0x190c40f853d1021 0xb463340438c6e 0x10c40b80ab017e 0x1ddc0fa87110d22)))) (q (q (q (w 0x1adc0be87c902ce 0xdc116880f0946 0xc3fb8035008e 0x3842e88ad4805b) (w 0xb404f881f050a 0x1a444eb8043102e 0xac43e487770e22 0x5f40b381f50946)) (q (w 0x11c00187f71032 0xb401e8054805b 0x293c0c18254805b 0x87400184ed00da) (w 0xdc02388d9002e 0x2f4a00bc02d006a 0x95463481c909e6 0x236400b818306be))) (q (q (w 0x11c01b802d043a 0x2fa4001c0350006 0xfc40838564802f 0x23e4073402d800e) (w 0x6c42d1810b077a 0xc0ea810b0aca 0xde50d800a806b 0x10e00183bd0069)) (q (w 0x5c0c1800317fd 0x1a440840179032 0x9c2b24047901a 0x42c08283b50b46) (w 0x31440840538006 0x2d3c14140559026 0x93c00d85c880b3 0x404087e08037)))))) (q (q (q (q (q (w 0x1aec0318a6280cf 0x15745738d0f114e 0x93c026801680c7 0x1672026c0170792) (w 0x204a036c0030002 0xc0b387170a1e 0x10c0bc880f00e7 0x75412c407580da)) (q (w 0x1cc0e6880f011b 0x1b403a8179013e 0x1c5c2c7881280e7 0x190c0b380758006) (w 0x1ce026863700e6 0x20bc430832300a1 0x3474238846f0312 0x1bcc1bd808d101e))) (q (q (w 0xc0fa871105ee 0x254101839e80a3 0x204a002c00507e2 0x112c002808d84b2) (w 0x1cc026806d002e 0x34740478bf68133 0x1b4021880f0006 0x1440e6408f9026)) (q (w 0x23c03a8179013e 0x1b403981670132 0xcd4136404d809a 0xea405288170462) (w 0xc3fb880d103e 0x18e400682f71396 0x1c74409881d0026 0x36007864303ea)))) (q (q (q (w 0x4e007802904b1 0x203c31b82a300e9 0x1c740b3800f00a6 0x204c009800303ea) (w 0xa400181588053 0x3402988130026 0x36033804d001e 0x4e409891f07a9)) (q (w 0x3092014c63902f6 0x204c014804d8006 0xcf431b81168053 0xfd440880130f92) (w 0x5ec00187f7101a 0x134409800d0052 0x4e0c1800d9026 0x2344254813703ad))) (q (q (w 0x13f427382df0aa2 0x17b407a82cb09f2 0xffc31c881f013e 0x11dc128844f01d6) (w 0x19c0218815101e 0x6043d88003101a 0x289c25186910ece 0x1ddc0be87c903ea)) (q (w 0xa640e87f70aaa 0x101c22384c90ac9 0x81412a40438216 0x152c46885cd0356) (w 0x13e416f8a23080e 0x20c23b83cd01c6 0xac021880f0e32 0x1d9c3d88017102a))))) (q (q (q (q (w 0x17b400187f70aaa 0x90c3bc402b903a 0xa14115825d032e 0x150432184ed0736) (w 0x139427e85910056 0xf5404f85ed09ce 0xa403c8639103e 0x1adc348817d0f92)) (q (w 0x1e542aa84a30eee 0xc3fb880d103a 0x340c0800f0026 0x360be800c8027) (w 0x1e3c08583fb13f5 0x112c31b8005041e 0x1f2409a8c73103e 0x5c00187f71022))) (q (q (w 0x1ddc0fa8711001a 0x204009800f02ce 0x205a002c81d001e 0x207c31b839b02d2) (w 0x20443e4813518e6 0x3400187f7101a 0x1ddc34889cb0e22 0x59c25182f703ea)) (q (w 0x1640e8013000a 0x5ec0be80031835 0x4e01f8194801b 0x1ecc3db80690f75) (w 0xae001880c8053 0x2c3e983990fa9 0xdac24e828f08d2 0x190c47c84e309de)))) (q (q (q (w 0x44401680030c72 0xbac07d802b02fe 0x3c11082f71146 0x13ba01fc005001a) (w 0x17ac3e8809f09fe 0xdec2348a330066 0xc0b38777007e 0xac167817f0222)) (q (w 0xbac0c080fb098a 0x204c002800d001e 0x33c25740338302 0xc085803513f6) (w 0xb447c403f805a 0x6c1e4402d801e 0x474239837b0037 0x13628c80170006))) (q (q (w 0x13431c801b0471 0x203c28c80170006 0x3c28c803f0056 0x6e4098033001a) (w 0x123421386ff0025 0x3c2178017006a 0xad403e4013800a 0xf4429b81970a96)) (q (w 0x4ac38c83a90722 0x16dc001800111be 0xbdc451850d002e 0x1844016817700e2) (w 0x190c015801b0026 0x942016c005001e 0x237c38c83a9024e 0x18442db80030002))))))))) (q (q (q (q (q (q (q (q (w 0x228c407850d002e 0xf0c0ca82e505ee 0x190c01680e31352 0x14007842f002e) (w 0x6015801b0026 0x204409a806b103d 0x34015c7f70f92 0x4c0fa8711101e)) (q (w 0x1fda016c0010036 0xce31b800303b2 0x4c000800d005a 0x203a000c0670036) (w 0x18dc32180530056 0x10a009c1f50e22 0x14da00dc003020a 0x164400d871913ce))) (q (q (w 0xea440b857b0096 0x228c00b88150736 0x4c00182f71396 0x4e0078001001a) (w 0x6e40780330055 0x233c46c80710451 0x128c0cb88f90d6e 0x18e42768bd3002a)) (q (w 0x150400080030c86 0x600b8013000a 0x4d41fa83b10061 0x1c443fb88131022) (w 0x3c000810b03ea 0x1c4400d402b801a 0x1234285401b83ea 0x42c01580630dbe)))) (q (q (q (w 0x3c00080170036 0x6002800d0026 0x4d440b804f0539 0x1fdc40688110f92) (w 0x4d2002c03d0006 0x1c443ca891102f6 0x207c3fb81f5182e 0x37c408839705fa)) (q (w 0x2034000803d102e 0x652001c8130006 0x12006c3c3094a 0x37c001817d0002) (w 0x60c04e40018002 0x1617d80008007 0x2007c63b0001 0x9cc00040138c8e))) (q (q (w 0x6e3228000802f 0x2015c1570001 0x524000402d82a6 0xce0a780008063) (w 0x201ac3170001 0x9fc000403d89d2 0x10e0f68000807f 0x2026c1f70001)) (q (w 0xc24000405184fa 0x18e0f9800080a7 0x2033c32b0001 0x256c00040699242) (w 0xbe017800080db 0x30e2039caef0001 0x11340004005800a 0x1e6603800080eb))))) (q (q (q (q (w 0x203ec98d0001 0x120c000408188ae 0x23e1b480008107 0x204ccd490001) (w 0x129c000409f8796 0x2964b780008147 0x2055c14d0001 0x82400040af851a)) (q (w 0x2de0ed80008163 0x205cc36d0001 0x24c000405d80ba 0x2ee16480008127) (w 0x205fc2490001 0x12f4000401f803e 0x30e13780008183 0x2030c0610001))) (q (q (w 0x33c4000409b8136 0x60ff8000818b 0x2e2064c43d0935 0x175a065c2e9034e) (w 0x3361e287f5136e 0x962067c26b0d09 0x20f454f40d98192 0x65417280b881bb)) (q (w 0x37e06580430466 0x602180010181 0x1162070c4d70031 0x1cb4013802500ea) (w 0x3964f580930882 0x39e06180130036 0x3ae433841d10d1 0xa9c3e8817904c9)))) (q (q (q (w 0x33407583970616 0x4942db8811080a 0x23f4407800f00f6 0xbd445e81670e2e) (w 0xaba07ac0c30036 0x20941aa8b07080a 0x1fa4427884110a2 0xbd447e88bd01ea)) (q (w 0x4c00d880f01ce 0x145207ac03d0186 0x12fc15940f789ae 0x3ec25f815481ff) (w 0x20d4002845901c6 0x32401e80d91082 0x2540bb40058186 0x36612c80c9820e))) (q (q (w 0x20cc41080f70f99 0x3843e540f79072 0x93405d40e19046 0x21c1cf8cd90316) (w 0x3841f58819017e 0x2040fa871101ee 0x41c04a83f1005e 0xc401680330016)) (q (w 0x1406180d90262 0x14dc3098330805f 0x149c45184050622 0x210442882f7007a) (w 0x20641a884f06aa 0xbc42b88250036 0x3d40618013000a 0x1104012872c800b)))))) (q (q (q (q (q (w 0x27ac04984590036 0x11cc10640258186 0x21e103880c805f 0x6c0bb809380e2) (w 0x2ee0618013004a 0x3cc060803707f9 0xbc05d80e30052 0x30c0fa8a27101e)) (q (w 0xde01e8013004a 0xf4014c02f0051 0x254218817701c6 0x940fa8037144e) (w 0xde00980c3101e 0x110401389eb00e9 0xdc01680330016 0x38c07c8028804f))) (q (q (w 0xfb402d87b680eb 0xbc00787d10032 0x4c4009880f01c2 0x30c01380370062) (w 0x7bc01d4019807a 0x3c407680ef06fa 0x7e418586f50e22 0xc4442881f5064e)) (q (w 0x21043f4801b080a 0xf4427882506aa 0x1844009801901ce 0x66061880f000a) (w 0x9e02e80a30189 0xd416281390b65 0x402e80b70f6a 0x125422c800f1352)))) (q (q (q (w 0x1401e89eb093e 0x2f2a000c0c30032 0x116a01bc04d01be 0x2a4407403b814a) (w 0x4c061803b05d6 0x65c38c83d080b7 0x2560618a1b073e 0xdc04a805b1025)) (q (w 0x6c01e8001001e 0xfa2000c0050032 0x83c002c0c3093e 0xb409880c30036) (w 0x4c000803d00b7 0x12c40b40018032 0x12e06180e48033 0x12c052c131041d))) (q (q (w 0x9600980248097 0x5dc07180471029 0x4c0fa8a27101e 0x11f401e80c3004a) (w 0xff40ee8018808f 0x1c04982f71396 0x94009803d008e 0x12a00cc01b0186)) (q (w 0x30c00d80190056 0x1f24027881e8033 0x9640b880d1022 0x2a00cc0190079) (w 0x8cc039404787e2 0x1344d480c102ee 0x34a025c0190192 0x6c01a800f0632))))) (q (q (q (q (w 0xe7a026c04b007a 0x3140518a1b058e 0x64064804b009a 0xb40158004809b) (w 0x13e015805a800b 0x13c01f848f0015 0x1340168033008e 0x5f40a3403f8032)) (q (w 0x207401e80350632 0x12c000800f0026 0x5c00680c4808f 0xfc00c80c9008e) (w 0x1600280a4801b 0x6401e804f0019 0xeb402f8194801b 0xd406b89eb0972))) (q (q (w 0x32c01b800f0306 0x6c01e82f71396 0x6400680130002 0x340138018802f) (w 0xc3c3da8b2c804f 0xcba01fc0c313d6 0xec17283390126 0x5f401a80c30026)) (q (w 0x3c0138017007e 0x6400d80c9006e 0xfc04a8001001a 0xdc0078027002e) (w 0x3400d803d0192 0x6c01e80050032 0x600c80c30026 0x207c40983071021)))) (q (q (q (w 0x362348878800b 0x5e40f806d1355 0x6640f806b1021 0x9e00080af0089) (w 0x10c01bc0610079 0x64c01b403b8002 0x11641d6807c807f 0x494409404593d6)) (q (w 0x203c00981f50e3a 0x30c04d8045001e 0x1b7415b87e0808f 0xc6401a825d0302) (w 0x23942b7819701a6 0x11c00d84ed05ea 0x30c04d800f031e 0xfc01e80010076))) (q (q (w 0x12dc005403b8002 0xcc01680010086 0x401d8037007f 0xee0448082806f) (w 0x2042023c49704f5 0xdbc31780e3052e 0x60417880470ace 0x14c1d68a1b0016)) (q (w 0x5f40fa8a270026 0x3c25b80450f46 0x10c01f803b006e 0x30c04d8193031e) (w 0x4f415f40378002 0xd412e81810fc2 0x65c47287a3006e 0x6c276877905ea))))))) (q (q (q (q (q (q (w 0xfc02284b7101e 0x26c01d81930086 0xde01e80010186 0x5a002c3190009) (w 0x3c002803504ba 0x1640782f5117a 0x5e18c8067028d 0xadc2a587e506b5)) (q (w 0x5c01a825d14a6 0x142af81810dba 0x13b400784a30d96 0x64c022801b0026) (w 0x58411b8197103a 0x9c061809b0086 0x404d8193007e 0x1601e80370186))) (q (q (w 0x6c4f584ed1949 0x30c04d804308fe 0xf400080050362 0x1f841b188168003) (w 0x7a2002c815103a 0xca42a782bf06b2 0x205c06d81a10396 0x4200bc815103e)) (q (w 0x160419f81c503c2 0x9e4f285808023 0x119c0dc81910b65 0xf5c40f40378172) (w 0x1fc503403b903a 0x145c428403f82fe 0x11604287a28087 0x247c3d8840f0565)))) (q (q (q (w 0x204c464817b02fe 0x11e5f4800f1032 0xf44037800d06cd 0x6843bd801b0dd6) (w 0x204c40a87e10016 0x11c5f48001001b 0xfc464404b801e 0x12c40c88130016)) (q (w 0x1adc05e80c68097 0x5dc038808b0946 0x5a026c8190206 0x23240bf801b027a) (w 0x1b2c40c88130fc2 0x3c17a876d0946 0x2fa4000804d101e 0x25a00bc04b008e))) (q (q (w 0x2fa400b801d803a 0x11e08484ca802f 0x11c025c055101d 0xac018813117d2) (w 0x2ca00bc01700d2 0x1dec005808f0036 0x13624f80010216 0x203c40c80a11025)) (q (w 0x2fa40078013009a 0x5c24f8069002e 0x27403c404f97d2 0x12029c00902fe) (w 0x482002c4ed0892 0x203c29883eb0026 0x7c40c808d1026 0x112027c017009e))))) (q (q (q (q (w 0x5c0278107012e 0x2c0328be8808b 0x114016802b0066 0x152c18a4017802e) (w 0x20541d480db0342 0x12b4000402d8fc2 0xd5c06783888067 0x6844de87b1057e)) (q (w 0x1b2c3b688150752 0x203440884a305ea 0x38c07e88130fc2 0x6c27680330b46) (w 0x5c000800b0072 0xaac0ac40398026 0xfc00d84ed008b 0x400980390016))) (q (q (w 0xacc0b24039802e 0x172c06a854b08d2 0x6c00784290fa2 0x23641178419082a) (w 0x5dc04e80ad02f6 0x12ca01fc0090206 0xc4420284d50726 0x1edc3e280f107ce)) (q (w 0xa43d687b30f76 0x7d43888a27005e 0x1fa4021884e8053 0xcc0078029104a) (w 0x203c009801b09da 0xe405a8053007e 0x1ec2014c0170002 0x5ec3e8881d053e)))) (q (q (q (w 0xbe0fa871d0b1e 0x2034408830b102d 0xacc234855907f6 0x3c01781790fa2) (w 0x204c00d80290026 0xe60db8778805f 0x334153851710c5 0x1ec20280eb072e)) (q (w 0x22f40fa871d1022 0x3c01c881305ea 0x6c276802f101e 0x5c2db80010026) (w 0x3a41da40298052 0x6a2017c0070212 0xa8a01fc80f097e 0x10e407803f02fe))) (q (q (w 0x562017c013005d 0x7d45138075010a 0x4c27680170066 0x400d802f101e) (w 0x6cc021404f8052 0x3c009802f009e 0x3e40bb40438052 0x213c00a8bc1007e)) (q (w 0x4c017880f0a2e 0x6c2768851001e 0xa402188250fd2 0x163a014c0170002) (w 0x20442b403f8546 0x30ec01a4043904a 0x14e00f8028809f 0x18c01a821918a5)))))) (q (q (q (q (q (w 0x15602e89a9032a 0x154154825d071d 0xb9417482f5117a 0x13b40008015006e) (w 0xa400d8013001e 0x203a01bc053002e 0x7d438e8813007e 0x1f4407f881280ab)) (q (w 0xdc02a817b02fe 0xde009800f00a6 0x14e2768015010d 0x20cc41b87d1043d) (w 0xfc68e81791042 0x10c0fa871d0b1e 0x841da80531782 0x41c042817700e2))) (q (q (w 0x4c0078037000e 0x5c014801b09da 0x12415084428043 0x3374449887d032a) (w 0x15c08d834b0e92 0x117c081800b0dd6 0x2ce40bb835d0682 0x11240bd808b02fe)) (q (w 0x32014c00109da 0x42768449001e 0x3601081030036 0xd9c58a83810021) (w 0x205c1d480db103e 0x1db440987e1102a 0x1844008c2f5117a 0x5dc03884ed0892)))) (q (q (q (w 0x11e412088d0806f 0x1e542c08b15077e 0xea406d881f06ce 0x1f8440e8815102e) (w 0xbd445e876d1026 0xdc01fc2b113ae 0x4c006817700e2 0x4224800f0052)) (q (w 0x13b400b80210b6e 0x20f4545400d8036 0x86401a402982ea 0xd62e484bb04aa) (w 0x3c27680330051 0x8400d8017001a 0xdc1e98120806f 0x3440780210026))) (q (q (w 0xdc2988028806f 0x6c00b800d001e 0xcc00840298042 0x5c2db80010c22) (w 0x4c038800f09da 0x4600d802902ee 0xfc1e985310241 0x1c404580130022)) (q (w 0x203c007802902ee 0x6c0108001001a 0x16ca006c021003a 0x2b7c2ae82c507de) (w 0x289c096401197a6 0x372014c4bf03ea 0x24400780290022 0x38c08580fb1352))))) (q (q (q (q (w 0x6c00984ed002e 0x2aa008c00d0042 0x23640c584bb0162 0x7c0a5888f098a) (w 0x22c15485310016 0x443bd8177018a 0x400d84ed0026 0x8400683d3002e)) (q (w 0x36010800d07c2 0x2034408812f102d 0x6c0fa87111026 0x3401580310262) (w 0x26d4034800c8023 0x4c402540118022 0x44006802b0062 0x5da008c183001b))) (q (q (w 0x74c40e40038006 0x6dc5e98058802f 0x13b4006848d112e 0x3c00880010036) (w 0x207c160881c8043 0x87c2a188148053 0x204401484dd0a96 0x1f2440f8587102e)) (q (w 0x225c0db8013101a 0x8436e81670ece 0x400d84ed0022 0x86006817d001e) (w 0x4c043803902e1 0x84087817700e2 0x86000801b09da 0xe00481030005)))) (q (q (q (w 0x440ac8039112d 0x3401080130006 0xe000801b09da 0x54008c01302b1) (w 0x400ac4ed112e 0x152c02080108043 0x203c40e84770076 0x59c3b384ed0f62)) (q (w 0x3c010893f0023 0x6c001801f0306 0xf42001c001001a 0xd343f088150342) (w 0x10d4006848d08c2 0x1bc00d800109da 0x140a0401f8006 0x3c00f86dd084a))) (q (q (w 0x1db43bd809101c6 0x421a82f50016 0x7e001801b09da 0x7c087877b0015) (w 0x8c01a401f8006 0x10540688a43081a 0x123436f85570aa6 0x9c40c40218012)) (q (w 0x1f8400288150a96 0x3c01086dd0052 0x59c17a87670eda 0x10d40bb80710026) (w 0x6c27680010206 0x7c00680030306 0xd34222802c800b 0x2044202829703f2)))))))) (q (q (q (q (w 0x13b4000813d0026 0xbd43b681f5144e 0x1400d800d101e 0x1f8400b87b0803f) (w 0x14407801f002f 0x26c41af8c20800b 0x2c04f8099039e 0x4085804d0ef6)) (q (w 0x4c006818309da 0x7e446184b2803f 0x101426e80e30e22 0x20443e4877b03ea) (w 0x6d440f880f02e2 0x1dc2ae8a9e8043 0xf4c0da8927107a 0x87444782548047))) (q (q (w 0x8c010402791b2 0x20640de80c68043 0x1c42368197004e 0x14463a810100e6) (w 0x13b4000800f0042 0x340be80130306 0x38c46282248043 0x4c005877b0122)) (q (w 0x8440781f5144e 0x6c0018005003e 0xbe4100804e8017 0xb3423681ad1362) (w 0x14463a810100e6 0x7c010800b0012 0x400d8003000a 0x1624680a68007)))) (q (q (q (w 0x225a004c02f0005 0x4c00e84ed008a 0xc0c180010036 0x203c00b8009001a) (w 0x6c00a40098012 0x25c0c18005001e 0x5c2002c10702ee 0x6c017800f0022)) (q (w 0x41c04b8177000a 0xc00381830012 0x340c0800d0002 0xe00c87c88003) (w 0x4c400d800f0049 0x1600080310056 0x1c440238003101d 0xc4098806903ea))) (q (w 0x3c00280010056 0x7a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h55 h59 h61 h79 h80 h95 h96 h111 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2523274 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4059,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1072 u81 81),Z2070,Z3001⟩,⟨Z329,Z1277,Z2242,Z3322⟩,⟨(R u79 Z550 79),(R Z1469 u61 61),Z2374,Z3721⟩,⟨(R u80 (R u79 Z810 79) 80),(R u34 Z1813 34),Z2733,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4103,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R Z2114 u97 97),(R Z3096 u59 59)⟩,⟨(R u40 Z357 40),(R u82 Z1328 82),Z2268,Z3445⟩,⟨(R u80 Z598 80),Z1509,(R u80 Z2474 80),Z3774⟩,⟨Z935,(R Z1875 u33 33),(R Z2776 u50 50),Z3913⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4124,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1185,(R u98 Z2163 98),(R u127 (R u125 Z3163 125) 127)⟩,⟨(R u65 Z437 65),Z1369,(R u125 Z2310 125),Z3572⟩,⟨(R Z639 u15 15),(R (R Z1574 u15 15) u32 32),(R (R Z2641 u119 119) u123 123),Z3810⟩,⟨(R u18 Z974 18),(R u34 Z1911 34),Z2898,Z3937⟩⟩,⟨⟨⟨Z281,Z4156,Z281,Z281⟩,Z1239,(R (R Z2217 u111 111) u123 123),Z3220⟩,⟨(R Z511 u66 66),(R Z1420 u32 32),Z2343,Z3635⟩,⟨Z690,Z1780,Z2680,Z3848⟩,⟨Z1027,(R (R Z2010 u111 111) u119 119),(R u125 Z2944 125),(R (R Z4035 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4063,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1083 18),Z2080,(R Z3012 u114 114)⟩,⟨(R u79 Z334 79),(R Z1286 u81 81),Z2253,Z3331⟩,⟨(R u79 Z556 79),(R u125 Z1480 125),Z2379,Z3733⟩,⟨(R u80 Z818 80),(R u98 Z1839 98),(R u125 Z2744 125),Z3885⟩⟩,⟨⟨⟨Z139,Z4109,Z139,Z139⟩,(R Z1154 u55 55),(R u34 Z2122 34),Z3117⟩,⟨Z382,(R u82 Z1334 82),Z2275,Z3493⟩,⟨(R u80 Z609 80),Z1532,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3789⟩,⟨Z950,Z1886,Z2783,Z3917⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4130,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1212,Z2177,(R u125 Z3175 125)⟩,⟨(R u65 Z446 65),(R Z1388 u95 95),(R u125 Z2321 125),Z3578⟩,⟨(R u79 Z647 79),(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3823⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),(R (R (R Z2909 u104 104) u119 119) u128 128),(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4161,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1248,Z2223,(R u63 Z3236 63)⟩,⟨Z520,Z1429,Z2356,Z3661⟩,⟨(R Z695 u16 16),Z1791,Z2691,Z3859⟩,⟨Z1039,(R u40 Z2018 40),(R Z2962 u123 123),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4069 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1103 82),Z2091,Z3071⟩,⟨(R u79 Z341 79),(R u18 Z1299 18),Z2257,Z3339⟩,⟨Z565,(R u125 Z1491 125),(R u63 Z2390 63),Z3739⟩,⟨(R u82 Z907 82),Z1852,Z2753,Z3901⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4113,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1161,(R u98 Z2148 98),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u80 Z396 80),Z1344,Z2294,Z3538⟩,⟨Z618,Z1546,Z2594,Z3799⟩,⟨Z961,Z1894,(R Z2801 u114 114),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4136,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1224,(R Z2193 u59 59),(R Z3198 u61 61)⟩,⟨(R u65 Z452 65),(R (R Z1393 u95 95) u123 123),Z2330,Z3591⟩,⟨(R u79 Z657 79),Z1752,Z2655,Z3833⟩,⟨(R u82 Z1007 82),(R Z1955 u104 104),Z2921,Z3952⟩⟩,⟨⟨⟨Z300,Z4165,Z300,Z300⟩,(R Z1259 u17 17),Z2229,(R u63 Z3266 63)⟩,⟨Z532,(R Z1441 u96 96),Z2361,Z3683⟩,⟨(R u80 (R u79 Z751 79) 80),(R Z1795 u97 97),Z2700,Z3864⟩,⟨Z1053,(R u40 Z2026 40),Z2969,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4075 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1113 82),Z2103,(R Z3092 u59 59)⟩,⟨Z345,(R u82 Z1319 82),Z2262,Z3410⟩,⟨(R Z588 u16 16),Z1500,Z2435,Z3759⟩,⟨Z922,Z1867,Z2761,Z3907⟩⟩,⟨⟨⟨Z194,Z4119,Z194,Z194⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),(R u127 (R u125 Z3153 125) 127)⟩,⟨(R u1 Z421 1),(R Z1364 u59 59),(R Z2302 u61 61),Z3546⟩,⟨Z627,(R Z1552 u96 96),(R (R Z2616 u55 55) u59 59),Z3805⟩,⟨(R Z966 u81 81),(R Z1903 u97 97),(R u40 Z2871 40),Z3931⟩⟩,⟨⟨⟨Z247,Z4140,Z247,Z247⟩,(R Z1233 u96 96),Z2198,(R u125 Z3208 125)⟩,⟨Z497,Z1402,Z2336,Z3606⟩,⟨Z669,Z1766,(R Z2670 u50 50),Z3840⟩,⟨(R u82 Z1011 82),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z3959⟩⟩,⟨⟨Z310,Z1267,Z2235,(R u63 Z3272 63)⟩,⟨(R u79 Z543 79),(R Z1446 u96 96),Z2368,Z3697⟩,⟨(R u80 (R u79 Z804 79) 80),(R u40 (R u34 Z1800 34) 40),(R (R Z2721 u55 55) u61 61),Z3874⟩,⟨Z1064,(R u40 Z2031 40),(R Z2991 u50 50),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4060,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1074 u81 81),Z2074,Z3003⟩,⟨Z330,Z1280,Z2249,Z3325⟩,⟨(R u79 Z551 79),(R Z1470 u61 61),Z2375,Z3722⟩,⟨(R u80 (R u79 Z812 79) 80),(R u98 Z1827 98),(R u125 Z2734 125),Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4104,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1151 u55 55),(R Z2115 u97 97),Z3111⟩,⟨(R u40 Z363 40),(R u82 Z1329 82),Z2269,Z3458⟩,⟨(R u80 Z603 80),Z1510,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3784⟩,⟨Z936,Z1880,(R Z2779 u50 50),Z3914⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4127,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1192,Z2166,(R u127 (R u125 Z3164 125) 127)⟩,⟨(R u65 Z440 65),Z1370,(R u125 Z2312 125),Z3574⟩,⟨(R Z640 u15 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2642 u119 119) u123 123),Z3813⟩,⟨(R u18 Z981 18),(R u40 (R u34 Z1916 34) 40),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3938⟩⟩,⟨⟨⟨Z283,Z4157,Z283,Z283⟩,Z1242,(R (R Z2219 u111 111) u123 123),Z3222⟩,⟨Z512,Z1423,Z2345,Z3639⟩,⟨Z691,Z1781,Z2681,Z3849⟩,⟨Z1032,(R u40 Z2013 40),(R u125 Z2945 125),Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4064,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1087 18),Z2083,(R Z3015 u114 114)⟩,⟨(R u79 Z335 79),Z1288,Z2254,Z3333⟩,⟨(R u79 Z557 79),(R u125 Z1482 125),Z2380,Z3735⟩,⟨(R (R u80 Z829 80) u96 96),(R u98 Z1840 98),Z2745,Z3886⟩⟩,⟨⟨⟨Z146,Z4110,Z146,Z146⟩,(R Z1155 u55 55),(R u34 Z2125 34),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u80 Z384 80),Z1337,Z2276,Z3495⟩,⟨(R u80 Z610 80),Z1534,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3791⟩,⟨Z951,Z1887,Z2793,Z3918⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4131,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1214,Z2181,Z3177⟩,⟨(R u65 Z447 65),(R (R Z1389 u95 95) u123 123),(R u125 Z2322 125),Z3579⟩,⟨(R u79 Z648 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2647,Z3826⟩,⟨(R u82 Z998 82),(R u98 Z1938 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3949⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4162,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1251,Z2224,(R u63 Z3246 63)⟩,⟨Z521,Z1430,Z2357,Z3665⟩,⟨(R u80 Z699 80),Z1792,(R Z2696 u114 114),Z3860⟩,⟨Z1043,(R u40 Z2019 40),Z2965,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4070 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1107 82),Z2093,Z3085⟩,⟨Z342,(R u18 Z1303 18),Z2258,Z3341⟩,⟨Z569,(R u125 Z1492 125),(R u63 Z2394 63),Z3741⟩,⟨(R u82 Z910 82),Z1854,Z2755,Z3902⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4114,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1167,(R u98 Z2151 98),(R Z3123 u128 128)⟩,⟨(R Z402 u104 104),Z1355,(R Z2297 u61 61),Z3539⟩,⟨Z624,(R Z1548 u96 96),Z2597,Z3800⟩,⟨Z962,(R Z1899 u97 97),(R Z2802 u114 114),Z3928⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4137,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1227,(R Z2194 u59 59),(R Z3199 u61 61)⟩,⟨Z455,Z1394,Z2331,Z3594⟩,⟨(R u79 Z658 79),Z1754,Z2656,Z3835⟩,⟨(R u82 Z1008 82),Z1958,Z2922,Z3955⟩⟩,⟨⟨⟨Z303,Z4166,Z303,Z303⟩,Z1262,Z2230,(R u63 Z3267 63)⟩,⟨(R u79 Z539 79),(R Z1442 u96 96),Z2363,Z3684⟩,⟨(R u80 (R u79 Z752 79) 80),(R Z1796 u97 97),Z2706,Z3866⟩,⟨Z1057,(R u40 Z2027 40),Z2972,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4076 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1114 82),Z2106,(R Z3093 u59 59)⟩,⟨(R u79 Z346 79),(R u82 Z1322 82),Z2265,Z3437⟩,⟨(R Z590 u16 16),Z1506,(R u40 Z2446 40),Z3760⟩,⟨Z924,Z1868,Z2762,Z3908⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4120,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2158 98),(R u127 (R u125 Z3154 125) 127)⟩,⟨(R u1 Z424 1),(R Z1365 u59 59),Z2307,Z3553⟩,⟨Z628,(R u63 Z1566 63),(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨(R Z967 u81 81),(R Z1904 u97 97),Z2872,Z3934⟩⟩,⟨⟨⟨Z262,Z4153,Z262,Z262⟩,(R Z1234 u96 96),Z2200,(R u125 Z3209 125)⟩,⟨(R Z507 u66 66),Z1403,Z2338,Z3613⟩,⟨Z671,(R Z1769 u33 33),(R Z2673 u50 50),Z3842⟩,⟨(R u82 Z1012 82),(R (R Z2006 u104 104) u111 111),(R (R Z2935 u59 59) u61 61),Z3960⟩⟩,⟨⟨Z316,Z1271,Z2236,Z3317⟩,⟨(R u79 Z544 79),Z1447,Z2369,Z3716⟩,⟨(R u80 (R u79 Z805 79) 80),(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),Z3875⟩,⟨Z1065,Z2064,Z2992,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4061,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1076,Z2076,Z3004⟩,⟨(R u79 Z331 79),(R Z1282 u81 81),Z2250,Z3327⟩,⟨Z554,(R Z1471 u61 61),Z2376,Z3724⟩,⟨(R u80 Z814 80),(R u98 Z1828 98),(R u125 Z2735 125),Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4105,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1152 u55 55),(R Z2116 u97 97),Z3112⟩,⟨(R Z374 u16 16),(R u82 Z1331 82),Z2271,Z3488⟩,⟨Z607,Z1519,Z2488,Z3786⟩,⟨Z937,Z1881,Z2781,Z3915⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4128,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1204 u32 32),Z2170,(R u127 (R u125 Z3165 125) 127)⟩,⟨(R u65 Z441 65),Z1375,(R u125 Z2319 125),Z3575⟩,⟨(R u79 Z645 79),(R u98 Z1735 98),(R Z2644 u123 123),Z3816⟩,⟨(R u18 Z983 18),(R u40 (R u34 Z1917 34) 40),(R (R Z2907 u119 119) u128 128),Z3939⟩⟩,⟨⟨⟨Z289,Z4158,Z289,Z289⟩,Z1245,(R (R Z2221 u111 111) u123 123),(R Z3229 u128 128)⟩,⟨Z515,Z1424,Z2348,Z3641⟩,⟨(R Z693 u16 16),Z1789,Z2682,Z3854⟩,⟨Z1037,(R u40 Z2015 40),Z2948,Z4039⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4067 u32 32) u96 96),Z88,Z88⟩,(R u18 Z1089 18),(R Z2086 u33 33),(R Z3016 u114 114)⟩,⟨Z336,(R u18 Z1290 18),Z2255,Z3335⟩,⟨Z558,(R u125 Z1483 125),(R u63 Z2385 63),Z3737⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1841 98),(R u125 Z2746 125),Z3895⟩⟩,⟨⟨⟨Z158,Z4111,Z158,Z158⟩,Z1156,(R u34 Z2134 34),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u80 Z387 80),Z1341,Z2283,Z3496⟩,⟨Z611,Z1536,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3792⟩,⟨Z952,Z1892,Z2794,Z3923⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4132,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1215,Z2183,Z3195⟩,⟨(R u65 Z449 65),(R (R Z1390 u95 95) u123 123),(R Z2324 u111 111),Z3582⟩,⟨Z650,Z1746,Z2652,Z3829⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),(R (R Z2911 u104 104) u128 128),Z3950⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4163,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1254,Z2227,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z522,Z1436,Z2358,Z3680⟩,⟨(R u80 Z701 80),(R Z1793 u97 97),(R Z2697 u114 114),Z3861⟩,⟨Z1051,(R u40 Z2020 40),Z2966,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4073 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1108 82),Z2094,Z3087⟩,⟨(R u79 Z343 79),(R u18 Z1308 18),Z2259,Z3392⟩,⟨Z575,(R u125 Z1493 125),(R u63 Z2396 63),Z3756⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1860,Z2756,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4115,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1176 u95 95),(R u98 Z2152 98),(R u127 (R u125 Z3151 125) 127)⟩,⟨Z406,Z1358,(R Z2299 u61 61),Z3540⟩,⟨Z625,(R Z1549 u96 96),Z2598,Z3801⟩,⟨Z963,(R Z1900 u97 97),(R Z2804 u114 114),Z3929⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4138,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1229 u96 96),(R Z2195 u59 59),(R Z3200 u61 61)⟩,⟨Z460,Z1397,Z2332,Z3595⟩,⟨(R u79 Z659 79),Z1763,Z2664,Z3837⟩,⟨(R u82 Z1009 82),(R Z1984 u55 55),Z2932,Z3956⟩⟩,⟨⟨⟨Z304,Z4167,Z304,Z304⟩,Z1264,Z2232,(R u63 Z3269 63)⟩,⟨Z541,(R Z1443 u96 96),Z2364,Z3686⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z1798 u97 97),Z2707,Z3868⟩,⟨Z1058,(R u40 Z2028 40),(R Z2989 u50 50),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z4077 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1115 82),(R Z2111 u97 97),(R Z3094 u59 59)⟩,⟨Z349,(R u82 Z1323 82),Z2266,Z3439⟩,⟨(R Z591 u16 16),Z1507,(R u40 Z2449 40),Z3762⟩,⟨Z926,Z1872,Z2767,Z3909⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4122,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),(R u127 (R u125 Z3161 125) 127)⟩,⟨Z429,(R Z1366 u59 59),(R u125 Z2308 125),Z3560⟩,⟨Z637,(R u63 Z1568 63),(R (R Z2620 u55 55) u59 59),Z3808⟩,⟨(R Z969 u81 81),Z1905,(R u40 Z2873 40),Z3935⟩⟩,⟨⟨⟨Z276,Z4154,Z276,Z276⟩,Z1235,Z2205,(R u125 Z3211 125)⟩,⟨(R Z509 u66 66),Z1404,Z2339,Z3620⟩,⟨Z677,Z1777,Z2678,Z3845⟩,⟨Z1023,(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z2938 u59 59) u61 61),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨Z319,Z1273,Z2240,Z3318⟩,⟨(R u79 Z545 79),Z1455,Z2370,Z3718⟩,⟨(R u80 (R u79 Z807 79) 80),(R u40 (R u34 Z1810 34) 40),(R (R Z2724 u55 55) u61 61),Z3876⟩,⟨(R Z1070 u81 81),Z2065,Z2994,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4062,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1077 18),Z2077,Z3007⟩,⟨Z332,(R Z1285 u81 81),Z2252,Z3328⟩,⟨(R u79 Z555 79),(R Z1473 u61 61),Z2378,Z3725⟩,⟨(R u80 Z816 80),(R u98 Z1829 98),Z2736,Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4108,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1153 u55 55),Z2117,Z3113⟩,⟨(R u80 Z381 80),(R u82 Z1332 82),Z2273,Z3489⟩,⟨(R u80 Z608 80),Z1520,Z2499,Z3787⟩,⟨Z948,Z1882,Z2782,Z3916⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4129,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1211,Z2171,(R u127 (R u125 Z3166 125) 127)⟩,⟨(R u65 Z443 65),Z1381,Z2320,Z3577⟩,⟨(R u79 Z646 79),(R u98 Z1736 98),(R (R Z2645 u119 119) u123 123),Z3817⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),(R (R Z2908 u104 104) u119 119),Z3945⟩⟩,⟨⟨⟨Z293,Z4160,Z293,Z293⟩,Z1247,(R (R Z2222 u111 111) u123 123),(R u63 Z3235 63)⟩,⟨Z516,Z1428,Z2349,Z3642⟩,⟨(R Z694 u16 16),Z1790,Z2690,Z3858⟩,⟨Z1038,(R u40 Z2016 40),(R u125 Z2957 125),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4068 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1094 18),(R Z2088 u33 33),(R Z3017 u114 114)⟩,⟨(R u79 Z340 79),(R u18 Z1297 18),Z2256,Z3337⟩,⟨Z562,Z1490,(R u63 Z2388 63),Z3738⟩,⟨(R u82 Z906 82),(R Z1850 u104 104),(R Z2749 u119 119),Z3896⟩⟩,⟨⟨⟨Z159,Z4112,Z159,Z159⟩,Z1158,(R u98 Z2145 98),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u80 Z393 80),Z1342,Z2285,Z3536⟩,⟨Z615,Z1545,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3794⟩,⟨Z960,Z1893,Z2795,Z3924⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4135,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1218,(R Z2191 u59 59),Z3196⟩,⟨(R u65 Z450 65),(R (R Z1392 u95 95) u123 123),Z2329,Z3589⟩,⟨(R u79 Z656 79),Z1751,Z2654,Z3830⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),Z2912,Z3951⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4164,(R Z299 u66 66),(R Z299 u66 66)⟩,(R Z1256 u17 17),Z2228,(R u63 Z3265 63)⟩,⟨Z528,Z1440,Z2359,Z3682⟩,⟨Z722,(R Z1794 u97 97),(R Z2699 u114 114),Z3863⟩,⟨Z1052,(R u40 Z2021 40),Z2968,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4074 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1109 82),Z2102,Z3091⟩,⟨(R u79 Z344 79),(R u82 Z1316 82),Z2261,Z3399⟩,⟨(R Z586 u16 16),(R Z1494 u95 95),(R u63 Z2399 63),Z3758⟩,⟨Z917,Z1866,Z2757,Z3906⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4118,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),(R u127 (R u125 Z3152 125) 127)⟩,⟨(R u1 Z420 1),(R Z1363 u59 59),(R Z2300 u61 61),Z3543⟩,⟨Z626,(R Z1550 u96 96),(R (R Z2615 u55 55) u59 59),Z3803⟩,⟨(R Z964 u81 81),(R Z1901 u97 97),Z2859,Z3930⟩⟩,⟨⟨⟨Z244,Z4139,Z244,Z244⟩,(R Z1232 u96 96),(R Z2196 u59 59),(R Z3201 u61 61)⟩,⟨Z472,Z1398,Z2333,Z3596⟩,⟨(R u79 Z660 79),Z1765,Z2665,Z3839⟩,⟨(R u82 Z1010 82),Z1997,(R (R Z2933 u59 59) u61 61),Z3957⟩⟩,⟨⟨Z307,Z1265,Z2233,(R u63 Z3270 63)⟩,⟨Z542,(R Z1445 u96 96),Z2367,Z3688⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1799,Z2710,Z3873⟩,⟨Z1063,(R u40 Z2030 40),(R Z2990 u50 50),(R (R Z4050 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z4078 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1120 82),(R Z2112 u97 97),(R Z3095 u59 59)⟩,⟨Z353,(R u82 Z1325 82),Z2267,Z3441⟩,⟨(R u80 Z597 80),Z1508,(R Z2458 u16 16),Z3763⟩,⟨Z934,(R Z1874 u33 33),Z2768,Z3912⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4123,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,(R u98 Z2161 98),(R u127 (R u125 Z3162 125) 127)⟩,⟨(R u65 Z434 65),(R Z1367 u59 59),Z2309,Z3561⟩,⟨Z638,(R u63 Z1571 63),Z2630,Z3809⟩,⟨(R u18 Z972 18),(R u40 (R u34 Z1906 34) 40),(R Z2881 u55 55),Z3936⟩⟩,⟨⟨⟨Z277,Z4155,Z277,Z277⟩,Z1236,Z2211,(R u125 Z3212 125)⟩,⟨(R Z510 u66 66),Z1410,Z2341,Z3632⟩,⟨Z681,Z1778,Z2679,Z3847⟩,⟨Z1025,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u125 Z2943 125),Z4034⟩⟩,⟨⟨(R u79 Z328 79),Z1274,Z2241,Z3321⟩,⟨Z548,Z1464,Z2371,Z3719⟩,⟨(R u80 (R u79 Z808 79) 80),(R u40 (R u34 Z1811 34) 40),(R (R Z2726 u55 55) u61 61),Z3880⟩,⟨(R Z1071 u81 81),Z2067,Z2995,Z4056⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
