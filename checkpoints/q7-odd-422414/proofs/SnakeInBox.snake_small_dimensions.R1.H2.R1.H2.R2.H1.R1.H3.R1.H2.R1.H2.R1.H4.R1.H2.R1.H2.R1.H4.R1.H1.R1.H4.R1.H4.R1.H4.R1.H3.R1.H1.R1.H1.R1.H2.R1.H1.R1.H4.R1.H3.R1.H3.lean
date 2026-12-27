import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133054732320846) (lf 90119) (lf 90119)) (lf 32439284424723) (lf 7852433429) (lf 3293467)) (node (lf 113810124955787) (lf 136901614280857) (lf 120410684874907) (lf 3539279)) (node (lf 7896026205551489900678) (lf 118210990497927) (lf 127008828350631) (lf 3408255)) (node (lf 319523) (lf 14832738445) (lf 134156727763122) (lf 16107421726))) (node (node (node (lf 4764917767) (lf 136354072559706) (lf 4764917767) (lf 4764917767)) (lf 1482805) (lf 12617996333166656897046) (lf 3162407)) (node (lf 5570256915) (lf 12550824091) (lf 761885) (lf 3318163)) (node (lf 50029859659795) (lf 7047159881) (lf 132506789159081) (lf 1179749)) (node (lf 1876141) (lf 114363102478478) (lf 1117027413064843444) (lf 15435874339))) (node (node (node (lf 1812062219) (lf 136355146301546) (lf 1812062219) (lf 1812062219)) (lf 1499191) (lf 5973401673) (lf 3473719)) (node (lf 954862087519248530) (lf 1532087) (lf 6375989279) (lf 3211625)) (node (lf 120409073901723) (lf 99740291233316286277107722) (lf 129758144512170) (lf 10201374744)) (node (lf 1035927981061849222) (lf 1728595) (lf 136904768684216) (lf 15369420854))) (node (node (lf 86321394720907) (lf 100617327796375) (lf 136903762043033) (lf 3178821)) (node (lf 84023517546404981246148614) (lf 1745101) (lf 860261) (lf 3309941)) (node (lf 10551960965571011592206) (lf 5436448843) (lf 16175136976) (lf 128653330300956)) (node (lf 837764100167843978) (lf 133605361377491) (lf 3326211) (lf 136351925076026)))) (node (node (node (node (lf 1204359) (lf 15369683030) (lf 1204359) (lf 1204359)) (lf 92484965266054652776169490) (lf 14295916693) (lf 3359007)) (node (lf 927828394321764486) (lf 33539064487979) (lf 120960977551514) (lf 3277139)) (node (lf 10330573028832560988168) (lf 127007486173319) (lf 127008761233574) (lf 3539327)) (node (lf 1368227) (lf 44535523139655) (lf 8121131123) (lf 12215148598))) (node (node (node (lf 10134610055) (lf 1966181) (lf 10134610055) (lf 10134610055)) (lf 4094107701) (lf 119311441748119) (lf 3309867)) (node (lf 10403111059) (lf 1548349) (lf 121510666338460) (lf 3490145)) (node (lf 50031738707987) (lf 13490512009) (lf 1925227) (lf 16241524850)) (node (lf 3691307015) (lf 5436465229) (lf 66528305946681) (lf 1966115))) (node (node (lf 5033385995) (lf 30239992635415) (lf 66526426882073) (lf 3359035)) (node (lf 17044108140551) (lf 499769) (lf 193520355475536) (lf 3391851)) (node (lf 1286173) (lf 129207314784459) (lf 7315742797) (lf 133051108442136)) (node (lf 15637881001) (lf 50033618214931) (lf 208914994790492) (lf 133053121708086))) (node (node (lf 112711552966797) (lf 3825655861) (lf 977398781112287384) (lf 3293509)) (node (lf 118208171548823) (lf 1630279) (lf 1908965) (lf 3424633)) (node (lf 1302683) (lf 7315529805) (lf 64329148424243) (lf 10603487262)) (node (lf 15906218155) (lf 1089990970954121427) (lf 3514795) (lf 15435874371)))) (node (node (node (node (lf 1335443) (lf 133055269191766) (lf 1335443) (lf 1335443)) (lf 133603213615283) (lf 16443482325) (lf 3490079)) (node (lf 936828446616682632) (lf 1414163272303001642) (lf 6241869901) (lf 3424599)) (node (lf 7969822186296669536392) (lf 1035941177416278150) (lf 1621361843598295112) (lf 1179683)) (node (lf 160535408967714) (lf 12322848423588720623686) (lf 7852679221) (lf 13825064995))) (node (node (node (lf 13355901063) (lf 16643981413) (lf 13355901063) (lf 13355901063)) (lf 7852236853) (lf 972895731106496662) (lf 3522863)) (node (lf 14161240211) (lf 4094124085) (lf 778327) (lf 3260771)) (node (lf 120407194837147) (lf 15638012041) (lf 1630362445917470762) (lf 10200834072)) (node (lf 10847144912192639614982) (lf 114912858316945) (lf 1693419988130136120) (lf 16643981347))) (node (node (lf 10403045515) (lf 1396146124410372118) (lf 5973286937) (lf 3522875)) (node (lf 30238650327059) (lf 680003) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 10478164998020038557708) (lf 120410416439435) (lf 130307900154029) (lf 100066027552796)) (node (lf 7181131819) (lf 102158438002440724053245970) (lf 3129438) (lf 117660227125306))) (node (node (lf 5301723147) (lf 66524279136281) (lf 1794139) (lf 3342663)) (node (lf 118208171532435) (lf 56630687948871) (lf 57731273482279) (lf 3219847)) (node (lf 10671595673) (lf 14027432139) (lf 1666395641519685682) (lf 10603749406)) (node (lf 352295) (lf 1089990970954113170) (lf 3211543) (lf 16643981379)))) (node (node (node (node (lf 1543626759) (lf 126458467762266) (lf 1543626759) (lf 1543626759)) (lf 133603213598867) (lf 48934106587207) (lf 3227941)) (node (lf 1812127763) (lf 12685107379) (lf 761941) (lf 3359067)) (node (lf 32437673631771) (lf 5973286983) (lf 136904835915977) (lf 1179715)) (node (lf 1417385) (lf 114912858300615) (lf 136905641320629) (lf 14630469667))) (node (node (node (lf 110511187435657) (lf 133056342933606) (lf 110511187435657) (lf 110511187435657)) (lf 16443187381) (lf 118211594469526) (lf 3326259)) (node (lf 86321931657363) (lf 499741) (lf 6376087631) (lf 3424615)) (node (lf 120407060603019) (lf 58829979639883) (lf 130307900334251) (lf 10201096216)) (node (lf 127005875298439) (lf 132505178579089) (lf 136905574121688) (lf 113261912113206))) (node (node (lf 13624369291) (lf 12416639143) (lf 136903762043093) (lf 3440961)) (node (lf 47830836371463) (lf 11953940565911115726914) (lf 1053968771944571042) (lf 3424627)) (node (lf 14832607389) (lf 981897982156300426) (lf 132506990739664) (lf 117658213859356)) (node (lf 102815948431499) (lf 118211795902611) (lf 3227907) (lf 126456320278586))) (node (node (lf 5301854223) (lf 11511308765289750364184) (lf 12765570287955624935450) (lf 3342667)) (node (lf 118209782145159) (lf 118211393167559) (lf 1612345848116068390) (lf 3441021)) (node (lf 10604478616) (lf 14832771277) (lf 134706483585203) (lf 10604027934)) (node (lf 1466419) (lf 7852433491) (lf 3490073) (lf 15369617486))))) (node (node (node (node (node (lf 155659) (lf 136353267253326) (lf 155659) (lf 155659)) (lf 63225878470707) (lf 14564368595) (lf 3375389)) (node (lf 113810124955783) (lf 136901614182553) (lf 120960977617098) (lf 3244369)) (node (lf 7896026205551422750854) (lf 127007083520135) (lf 127558852821190) (lf 3441023)) (node (lf 352291) (lf 15906480269) (lf 1099011914909499570) (lf 133051511095326))) (node (node (node (lf 4765048839) (lf 15435874405) (lf 4765048839) (lf 4765048839)) (lf 3825639475) (lf 12617996333166656798742) (lf 3211559)) (node (lf 5570453523) (lf 12550758555) (lf 121510733455517) (lf 3375457)) (node (lf 32437673615371) (lf 14027399367) (lf 8855486620552901755048) (lf 15436218470)) (node (lf 1876149) (lf 114363102445710) (lf 2039929) (lf 15436374118))) (node (node (node (lf 2885804043) (lf 16242311282) (lf 2885804043) (lf 2885804043)) (lf 31339772796967) (lf 8120901719) (lf 3506487)) (node (lf 1237015) (lf 1532063) (lf 6241853521) (lf 3309929)) (node (lf 120409073868947) (lf 120410416455883) (lf 129758144315562) (lf 126454038577176)) (node (lf 12416524455) (lf 63227757764691) (lf 7852630109) (lf 126456051843126))) (node (node (lf 112711552835723) (lf 12282290327) (lf 136903762026649) (lf 3195205)) (node (lf 100615582834835) (lf 1876173) (lf 893029) (lf 3342709)) (node (lf 1288081172555055126) (lf 6241755211) (lf 132506990739664) (lf 16107405340)) (node (lf 1053936882281627786) (lf 120410953375891) (lf 3350935) (lf 13825065027)))) (node (node (node (node (lf 1335431) (lf 126458199326806) (lf 1335431) (lf 1335431)) (lf 92487031301390908245950482) (lf 14832836821) (lf 3408159)) (node (lf 927828394254614662) (lf 33539064487963) (lf 120410617757850) (lf 3293523)) (node (lf 12416393367) (lf 127008023044231) (lf 1908841) (lf 10201727000)) (node (lf 1400995) (lf 44535523139599) (lf 66528306159701) (lf 12482723875))) (node (node (node (lf 11208351879) (lf 1966309) (lf 11208351879) (lf 11208351879)) (lf 3825639445) (lf 119311441649815) (lf 3359023)) (node (lf 12013723795) (lf 4094124085) (lf 121510666272924) (lf 3514795)) (node (lf 50031738707979) (lf 14564335817) (lf 59930565173323) (lf 16644178040)) (node (lf 6912663591) (lf 5436465225) (lf 66527500640313) (lf 1966243))) (node (node (lf 5033517067) (lf 1396146674501828646) (lf 8120901717) (lf 3391803)) (node (lf 30238650343447) (lf 21475328056) (lf 193520355442768) (lf 3457387)) (node (lf 51131384569877) (lf 120410282221707) (lf 1639370194860933196) (lf 136349643374616)) (node (lf 15637749897) (lf 63227757748243) (lf 208914994790460) (lf 136351656640566))) (node (node (lf 1171471) (lf 66524279136309) (lf 1117012018962530456) (lf 3342661)) (node (lf 100615582834823) (lf 47834058006599) (lf 1941733) (lf 3449251)) (node (lf 1302679) (lf 5436448781) (lf 63228563054643) (lf 10940039198)) (node (lf 15906349229) (lf 981902380739747986) (lf 3547567) (lf 15704342595)))) (node (node (node (node (lf 89070240874630) (lf 136353804124246) (lf 89070240874630) (lf 89070240874630)) (lf 133602810945683) (lf 16443416725) (lf 3522847)) (node (lf 1204243) (lf 1414163272303001626) (lf 761947) (lf 3490135)) (node (lf 1269787) (lf 1035945575462789254) (lf 136905372803303) (lf 1335440)) (node (lf 1384611) (lf 12322848423588720623630) (lf 8121131061) (lf 13825761358))) (node (node (node (lf 13356032135) (lf 16644874360) (lf 13356032135) (lf 13356032135)) (lf 12416622771) (lf 118761685926038) (lf 3162419)) (node (lf 14161436819) (lf 4094124061) (lf 778319) (lf 3309923)) (node (lf 102814874558611) (lf 1663051) (lf 1630362445917274154) (lf 10939990040)) (node (lf 100616656707719) (lf 132505178595529) (lf 1693419987324829752) (lf 16644333688))) (node (node (lf 11476787339) (lf 12416639155) (lf 8120901657) (lf 3350935)) (node (lf 47830836371475) (lf 811075) (lf 106994141352965631956762658) (lf 3482023)) (node (lf 14832345243) (lf 129206509461643) (lf 132507057627309) (lf 102265050841116)) (node (lf 7181000715) (lf 102158438020455122562727954) (lf 3162371) (lf 119859250413626))) (node (node (lf 2080497671) (lf 3825639449) (lf 51133398278171) (lf 3162443)) (node (lf 118209782145171) (lf 56630151012359) (lf 56631493189671) (lf 3375485)) (node (lf 10671595665) (lf 14832738507) (lf 1666395090623021106) (lf 113260301500446)) (node (lf 352271) (lf 1744981) (lf 3293463) (lf 117661569302606)))) (node (node (node (node (lf 2617368583) (lf 128657491050586) (lf 2617368583) (lf 2617368583)) (lf 6863008549520194945170) (lf 48934106587159) (lf 3260709)) (node (lf 3422740499) (lf 12685107371) (lf 6241820701) (lf 3391835)) (node (lf 50029859676187) (lf 7047028807) (lf 136904835915945) (lf 13825605710)) (node (lf 1482921) (lf 113813078204559) (lf 134706483601589) (lf 14631067738))) (node (node (node (lf 900812294652502150) (lf 136354877866086) (lf 900812294652502150) (lf 900812294652502150)) (lf 16443220149) (lf 1777753) (lf 3359031)) (node (lf 99516071190675) (lf 103916399665309) (lf 6376087583) (lf 3457383)) (node (lf 120409073885339) (lf 50033081278475) (lf 130307900137643) (lf 113259898847256)) (node (lf 819747502366670982) (lf 132505178546321) (lf 136905574121656) (lf 117659958689846))) (node (node (lf 13624500363) (lf 12416639127) (lf 119311441764505) (lf 3506497)) (node (lf 47832447049751) (lf 1679561) (lf 1089997568963535010) (lf 3506547)) (node (lf 8117414155484147122316) (lf 1053955576194228362) (lf 16175169768) (lf 119857237147676)) (node (lf 129205167038635) (lf 133605361361107) (lf 3260675) (lf 128655343566906))) (node (node (lf 113809185431691) (lf 136901614297269) (lf 12765570287405265141786) (lf 3359055)) (node (lf 6715326495144419672198) (lf 127007486189767) (lf 1612345298024710182) (lf 3539325)) (node (lf 10604478608) (lf 15906513101) (lf 133605898215603) (lf 15369224222)) (node (lf 32439284441139) (lf 7852466261) (lf 3522841) (lf 126457662455886))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119861129461846) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 63225610002451) (lf 14832804051) (lf 3391773)) (node (lf 711647915559436422) (lf 833265998702641304) (lf 990912328639266970) (lf 3260753)) (node (lf 1253401) (lf 127008023109831) (lf 127558852821158) (lf 3473791)) (node (lf 417827) (lf 8707854109071898132620) (lf 133605831098546) (lf 136350046027806))) (node (node (node (lf 11208302727) (lf 15436914790) (lf 11208302727) (lf 11208302727)) (lf 4094074931) (lf 12617996332616565440534) (lf 3309863)) (node (lf 12013707411) (lf 102816351084699) (lf 121510733389981) (lf 3408225)) (node (lf 50029859659787) (lf 14564270279) (lf 9150634525732254580904) (lf 15704653930)) (node (lf 1026919682631073954) (lf 113813011087502) (lf 66528306077785) (lf 15704342563))) (node (node (node (lf 5033287691) (lf 16644964472) (lf 5033287691) (lf 5033287691)) (lf 31339772796951) (lf 5973401625) (lf 3522871)) (node (lf 17044108140563) (lf 1499295) (lf 1585318752055656528) (lf 3342697)) (node (lf 120409073868939) (lf 129206509478091) (lf 129207784521898) (lf 128653061865496)) (node (lf 11342766217) (lf 63228026200147) (lf 7852630077) (lf 128655075131446))) (node (node (lf 95118293082253) (lf 828762948696850582) (lf 136903761928345) (lf 3227973)) (node (lf 118207768879251) (lf 1876181) (lf 958565) (lf 3252619)) (node (lf 1288081172555055118) (lf 7315497035) (lf 1990771) (lf 133051376877596)) (node (lf 12684992683) (lf 133605092909203) (lf 3449251) (lf 14362001475)))) (node (node (node (node (lf 1204363) (lf 128657222615126) (lf 1204363) (lf 1204363)) (lf 92487031319405306755432466) (lf 16443449557) (lf 3440927)) (node (lf 9731956873) (lf 33539064422427) (lf 1810525) (lf 3342675)) (node (lf 14563877013) (lf 1035945575865450695) (lf 66527500755017) (lf 10470162460)) (node (lf 1466531) (lf 44535523106831) (lf 66528306159669) (lf 12483584058))) (node (node (node (lf 13355835527) (lf 16241279077) (lf 13355835527) (lf 13355835527)) (lf 7852204085) (lf 118211661586583) (lf 3440943)) (node (lf 14161207443) (lf 4094124061) (lf 121510263619740) (lf 3539297)) (node (lf 85232590831888008332066826) (lf 15638077641) (lf 58830516477995) (lf 85772107743256)) (node (lf 6912532487) (lf 1513254010252525640) (lf 1693419988130267224) (lf 16241279011))) (node (node (lf 11476770955) (lf 1396146674501828630) (lf 5973385241) (lf 3473723)) (node (lf 47830836387863) (lf 581699) (lf 1859683) (lf 3244397)) (node (lf 10478164998020038606868) (lf 129206375243915) (lf 132507057873101) (lf 86871887822876)) (node (lf 1400875) (lf 63228026183699) (lf 208914994659388) (lf 12482797626))) (node (node (lf 2080497675) (lf 3825655833) (lf 1117012018962432152) (lf 3162439)) (node (lf 118207768879239) (lf 56630151028807) (lf 2007269) (lf 3539321)) (node (lf 1302671) (lf 7315628109) (lf 1666395641519816786) (lf 100066161770526)) (node (lf 15906218125) (lf 1089988771796639890) (lf 3383707) (lf 1966147)))) (node (node (node (node (lf 1105927) (lf 14630559834) (lf 1105927) (lf 1105927)) (lf 133603213631667) (lf 9003002018649834406036) (lf 3178789)) (node (lf 1543675923) (lf 1414163272302936090) (lf 6241869853) (lf 3539287)) (node (lf 17044376608787) (lf 1646665) (lf 132506789404873) (lf 12214992950)) (node (lf 1417379) (lf 12322848423588720590862) (lf 112434528969722038816768052) (lf 14362001443))) (node (node (node (lf 7305658333200028598407) (lf 128658296356966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12148170901) (lf 972895731106496662) (lf 3277107)) (node (lf 7748434236364146507923) (lf 4094074909) (lf 778271) (lf 3342691)) (node (lf 120407060603027) (lf 50033081294923) (lf 1630361895557480490) (lf 100065759117336)) (node (lf 127005875314855) (lf 114912858284177) (lf 136905641238745) (lf 102266795671606))) (node (node (lf 13624270987) (lf 101717107957927) (lf 66526426767385) (lf 3375425)) (node (lf 47832446984211) (lf 630857) (lf 106994141370980030466244642) (lf 3359091)) (node (lf 12684861581) (lf 129207314768011) (lf 1067481769849749676) (lf 10469531676)) (node (lf 58827831861259) (lf 120410953392339) (lf 3187075) (lf 12483076154))) (node (node (lf 43432789794823) (lf 8120639541) (lf 12765570287955625001034) (lf 3244363)) (node (lf 118208171532423) (lf 98530627489893313900199942) (lf 1612345848116297798) (lf 3391869)) (node (lf 10671562897) (lf 15906480331) (lf 134706483716307) (lf 117658348077086)) (node (lf 319503) (lf 5973385299) (lf 3375385) (lf 119860592590926)))) (node (node (node (node (lf 4764852231) (lf 16107913306) (lf 4764852231) (lf 4764852231)) (lf 8929043885775664726162) (lf 48934106488855) (lf 3309861)) (node (lf 5570224147) (lf 103916399648939) (lf 761933) (lf 3473755)) (node (lf 50031738724379) (lf 5973352521) (lf 136905372803273) (lf 14362476630)) (node (lf 1876137) (lf 114363102478534) (lf 136905641074869) (lf 1335397))) (node (node (node (lf 1138699) (lf 16108044394) (lf 1138699) (lf 1138699)) (lf 16443154581) (lf 5973401685) (lf 3408183)) (node (lf 117108257235091) (lf 103916399599773) (lf 6376054863) (lf 3539303)) (node (lf 120407194820755) (lf 58829174300683) (lf 129207851638955) (lf 117657945423896)) (node (lf 1035927981128999074) (lf 941365585509941392) (lf 136905573990584) (lf 119858981978166))) (node (node (lf 7453250302387237781643) (lf 101717107859607) (lf 136903762043081) (lf 3522881)) (node (lf 47832446984199) (lf 1745097) (lf 1089999767986790562) (lf 3539315)) (node (lf 1302559) (lf 1053962173263995018) (lf 132506990739664) (lf 10469810204)) (node (lf 129204227498123) (lf 120410819158163) (lf 3285391) (lf 16107651130))) (node (node (lf 113809185431687) (lf 136901614297257) (lf 121510733439179) (lf 3457359)) (node (lf 7895918115861830975622) (lf 113812943986823) (lf 128108608643271) (lf 3359103)) (node (lf 10604445840) (lf 14027432077) (lf 134156727894226) (lf 126454441230366)) (node (lf 63225610018867) (lf 5973385237) (lf 3162395) (lf 128656685744206))))) (node (node (node (node (node (lf 1138823) (lf 14362124374) (lf 1138823) (lf 1138823)) (lf 63225878437907) (lf 16443416787) (lf 3490077)) (node (lf 927828394321764490) (lf 1531963) (lf 120960977617050) (lf 3162451)) (node (lf 10330573028832560988180) (lf 118211393151111) (lf 127558852591782) (lf 3506559)) (node (lf 811043) (lf 1695823) (lf 2007157) (lf 12214255651))) (node (node (node (lf 13355786375) (lf 15704342629) (lf 13355786375) (lf 13355786375)) (lf 7852171315) (lf 119311441748167) (lf 3162411)) (node (lf 14161191059) (lf 846779546229620890) (lf 121510666338508) (lf 3440993)) (node (lf 50031738740763) (lf 15638012103) (lf 9150666052578913616040) (lf 1966224)) (node (lf 1368103) (lf 1712209) (lf 66528306077753) (lf 15704809578))) (node (node (node (lf 2885902347) (lf 136355683172466) (lf 2885902347) (lf 2885902347)) (lf 31339772698647) (lf 66526426882121) (lf 3211577)) (node (lf 30238247673875) (lf 12483739806) (lf 193520355475544) (lf 3359083)) (node (lf 6862900449933387776138) (lf 113813212455051) (lf 1941613) (lf 16107372568)) (node (lf 15637749927) (lf 63228026216531) (lf 7852499005) (lf 16107618358))) (node (node (lf 112710479126669) (lf 1515577) (lf 1117012018962530504) (lf 3260741)) (node (lf 100615985504407) (lf 125358554317000) (lf 1876195) (lf 3375481)) (node (lf 1288081172555022350) (lf 6241787981) (lf 64329148555315) (lf 136349911810076)) (node (lf 11611234445) (lf 133605361344659) (lf 3482023) (lf 14630469699)))) (node (node (node (node (lf 1335435) (lf 16107880534) (lf 1335435) (lf 1335435)) (lf 133602945179827) (lf 14564368533) (lf 3473695)) (node (lf 14026940557) (lf 32439015923739) (lf 6241869909) (lf 3359063)) (node (lf 14563877001) (lf 963883583378350214) (lf 1621353597059760200) (lf 10604380190)) (node (lf 1859747) (lf 43435743043599) (lf 7852679253) (lf 1335363))) (node (node (node (lf 11208417415) (lf 16242221170) (lf 11208417415) (lf 11208417415)) (lf 4094074901) (lf 118761685926086) (lf 3457327)) (node (lf 12013756563) (lf 499771) (lf 778331) (lf 3162467)) (node (lf 85232590957988797898440714) (lf 15638143177) (lf 1630362445917470794) (lf 86871619387416)) (node (lf 56628540137479) (lf 132505178595533) (lf 1693419988130267192) (lf 16241680498))) (node (node (lf 13624254603) (lf 1396146674501730326) (lf 8120901705) (lf 3506491)) (node (lf 47832447000599) (lf 614467) (lf 63229100089443) (lf 3309933)) (node (lf 10478164998020038606860) (lf 129207314800843) (lf 132507057873069) (lf 10940022812)) (node (lf 3959775243) (lf 102157552558725185994768402) (lf 208914457788476) (lf 113262180548666))) (node (node (lf 43432789794827) (lf 8120639543) (lf 1117012018828214424) (lf 3211591)) (node (lf 118209782161559) (lf 56630687899719) (lf 1892455) (lf 3187075)) (node (lf 10671579287) (lf 7315496973) (lf 1666395641519816754) (lf 102265185058846)) (node (lf 1062952877763674252) (lf 1089990970819895442) (lf 3178765) (lf 16241279043)))) (node (node (node (node (lf 1006706695) (lf 15369715802) (lf 1006706695) (lf 1006706695)) (lf 133602945163411) (lf 1761367) (lf 3195173)) (node (lf 1812111379) (lf 1414162721943142426) (lf 6241869853) (lf 3211609)) (node (lf 17044376608779) (lf 5436416071) (lf 132506789404841) (lf 12483428410)) (node (lf 1482915) (lf 12322848423038629232654) (lf 136905641320661) (lf 14362632278))) (node (node (node (lf 84122371432583) (lf 16108011622) (lf 84122371432583) (lf 84122371432583)) (lf 16443154611) (lf 118761685827734) (lf 3309875)) (node (lf 46732801187861) (lf 499765) (lf 6376087639) (lf 3359079)) (node (lf 102814874558603) (lf 58829979623499) (lf 130307900334283) (lf 102264782405656)) (node (lf 127004935774343) (lf 132505178595473) (lf 136904835801273) (lf 12214362166))) (node (node (lf 11476885643) (lf 101717107957911) (lf 103972048106303450790821912) (lf 3408193)) (node (lf 30238650327047) (lf 827477) (lf 133606435250403) (lf 3391859)) (node (lf 14832345229) (lf 1053962173398221003) (lf 1080994217999302828) (lf 113260167282716)) (node (lf 10994736881380117200906) (lf 133605092925651) (lf 3195139) (lf 15369453626))) (node (node (lf 5301723143) (lf 8120639513) (lf 12765570287955625000986) (lf 3293515)) (node (lf 118209782210711) (lf 98531217785703672605851654) (lf 1612345848116297766) (lf 3416479)) (node (lf 10537345169) (lf 13758980237) (lf 134706483716275) (lf 119857371365406)) (node (lf 166029074677774) (lf 6241820755) (lf 3424537) (lf 13825253454)))) (node (node (node (node (lf 2617434119) (lf 133055537627226) (lf 2617434119) (lf 2617434119)) (lf 8929061900174174208146) (lf 12617996333166656897094) (lf 3326245)) (node (lf 3422773267) (lf 12550824107) (lf 6241755165) (lf 3490139)) (node (lf 32437673615379) (lf 7047094345) (lf 136905372803241) (lf 14630912090)) (node (lf 1482925) (lf 936862535504150670) (lf 1103514964915290292) (lf 1876131))) (node (node (node (lf 1006739467) (lf 133056611369066) (lf 1006739467) (lf 1006739467)) (lf 9002857885867424759956) (lf 66526426882133) (lf 3424567)) (node (lf 117110136316053) (lf 103916332548268) (lf 6376054815) (lf 3178857)) (node (lf 120407194820747) (lf 99740291179273090748661770) (lf 129758144512202) (lf 119856968712216)) (node (lf 1035920284480454790) (lf 1080978823225868432) (lf 1121530463204868280) (lf 12214640694))) (node (node (lf 147339658502154) (lf 12282388631) (lf 119311441666201) (lf 3547567)) (node (lf 84022336846697872777953286) (lf 1876169) (lf 827491) (lf 3277173)) (node (lf 17044242358287) (lf 1679437) (lf 16175169744) (lf 126454307012636)) (node (lf 129205167022219) (lf 133604958691475) (lf 3293443) (lf 133053390143546))) (node (node (lf 113810124972175) (lf 136901614297241) (lf 121510733373595) (lf 3490127)) (node (lf 7896026205551489900690) (lf 127008023060679) (lf 128108608643239) (lf 3383707)) (node (lf 1335331) (lf 15906611405) (lf 134156727894194) (lf 128653464518686)) (node (lf 63225878454323) (lf 7852499029) (lf 3244315) (lf 16107814990))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe42424c3e1085d 0xb4c27a484b8966 0x61c27b484d859a 0xcac173484f8302) (w 0xe9419183a090a3 0x1ade37f86b690a7 0x1bfc30448558caa 0x58c42cc65510af)) (q (w 0x18b6375862c90b7 0x217642284530e8d 0xe8242fc12702c5 0x17ac32e48618762) (w 0x1ae4375860c8cbb 0x219637586e890c7 0x21a62d788678cb2 0xb9a435c4d70a05))) (q (q (w 0x1bfc315486d88be 0x21be37586a68c57 0x16c426586e98dd2 0x21ce25a84ca90e3) (w 0x174243ac8570d45 0x18442f488778e0e 0x174243dc16710f3 0x1b9c43ec5ed0dfa)) (q (w 0x220637f86e690ff 0x1bf2441c87510e5 0x22162e886a30dfe 0x1bfc32448878996) (w 0x1872444c6a30c93 0x222e0c886690d42 0x21fc2d8488d85b2 0x22462f386ba911f)))) (q (q (q (w 0x220c0b1489389f6 0x225637385ae9107 0x120a440c8810c75 0x71c2934897869e) (w 0x226e1f084829133 0x214244ec0290745 0x22861d1889f86e2 0x228e1d883b505cd)) (q (w 0x184a452c34705cd 0x12543b146138bd6 0x1b4c30748a7903a 0xab43b148a98c5e) (w 0x22b617483a29157 0x2012457c0ed086d 0x592458c4af0962 0x22841d248b3824e))) (q (q (w 0x12bc25a87769143 0x1c741828722916b 0x63410c8012916f 0x18ce37786329173) (w 0x22ee0c8820b0c2a 0x168245ec26f0495 0xcac21b48bf8472 0xebc17348c18646)) (q (w 0x59a461c3230622 0x8cc10d48c58196 0x23263248654918f 0x232e15782cb0522) (w 0x1702466c403113d 0x1bdc35248cf88c2 0x234e26488d18dea 0x1bca46ac7970025))))) (q (q (q (q (w 0x1aac35448d78bda 0x19f246cc65b0d53 0x1aac33f48db8da6 0x17962f2863e8cff) (w 0x1322304c8d70c11 0x1bdc32b48d790ea 0x12dc3bb48dd8dea 0x4d409c801291bf)) (q (w 0x238e37f869891c3 0x17a432748e58d46 0x23a637b864a91cf 0x239c34f48eb8c16) (w 0x1e3447087d291cf 0x1e6e3cd801291c3 0x238409d8133026e 0x23b647186f291c3))) (q (q (w 0xe723c6c78d0025 0x1c0c2e848ef860a 0x21b622d886c8e07 0x1fca478c5e70c5d) (w 0x1dd2479c773097e 0x23ce47984c1097a 0xb9c3cfc79f0025 0x23de257881691eb)) (q (w 0x16c231dc6ff0c75 0x18ec32a48f990ce 0x23f60fc829291f7 0x184412785e90c85) (w 0x2406375869091ff 0x241621189038c1a 0x1b9c347c6ff0d1d 0x24262f2860c920f)))) (q (q (q (w 0x4a485c87d0ca9 0x1b4c38247898f12 0x18c2317c5d10c5e 0x9bc40946318bd6) (w 0x1f2a487c7bb121b 0x1a8a488c7bb0886 0x1bdc37a49138d1e 0x17a62f48610922b)) (q (w 0x185a308c4610b79 0x191e0c886470de2 0x186c10685dd0c69 0x20243cb81a48bbb) (w 0x245e33082d88f2f 0x178e0c885e30c3d 0x8ae16c822b1115 0x15fa30fc0ad090d))) (q (q (w 0x1322445c4e709da 0x12c43e84919910a 0x24761f184329237 0x19ea48fc4d70a81) (w 0x2486351867b8dfe 0x183a491c6f70d35 0x144c405492591b6 0x18b431f4927901e)) (q (w 0xe7402a80848c5b 0x24140b3463f8746 0x237e46f8774920b 0x237c25f84bb1009) (w 0x24a61a8848291bf 0x9e2495c3c71031 0x4a13cc8310c8e 0x12d43ba46478f26)))))) (q (q (q (q (q (w 0x12d43be47938962 0x24be267877e925b 0x302498c4b50f06 0x12d43bd40c1846a) (w 0x24d625a876a9267 0x24de27384ed0af9 0x116c49cc3d90865 0x6fe0c481be9277)) (q (w 0x1c1a49ec1c70ac1 0x13b42dd47078d56 0xcbc2b0493f89d2 0x150c26e49418656) (w 0x7ac2a1494380b2 0xdec2ab494583ca 0x1bfc363494789d6 0x252618483a28d8f))) (q (q (w 0x252e15981d10529 0x1b5236cc6eb0db1 0x237416546d58dfe 0x128415c894d8b9a) (w 0x1ef40d58818929f 0x254e32486e692a3 0x15524aac3a70745 0x1954165455589d6)) (q (w 0x18b631681f692af 0x18544acc6ef0ba5 0x74c4adc191000a 0x257e22985b092bb) (w 0x1b5a4b0c5890f09 0x7440fb46d78dee 0x2596199852e92c7 0x174e2ea85d30009)))) (q (q (q (w 0xe8a2eac3230625 0x16242b849678062 0x93c44085b292d3 0xe942ea83a092d7) (w 0x25b620284ac8bab 0x25be136826f0e95 0x1f820dec1890379 0x12cc400497183a2)) (q (w 0x25d625987b892e7 0x25de25784b30fe9 0x19424bcc3b305cd 0x151c2e745eb8bd6) (w 0x16242e646518a7e 0x128415985cc92f7 0x25fe136873c92fb 0x13ea4afc27112bd))) (q (q (w 0x139c26d49818356 0x179c32044db831e 0x15c02c85448bcf 0x26161a783a49307) (w 0x261e02980550a89 0xd3c4c4c4b10fe5 0x1dca4c5c4b31162 0xd3c4c6c4b3096a)) (q (w 0x12d4397498f916a 0x264e25a876c9323 0x26224cac2030ae5 0xf8c24549898966) (w 0x24d400949978286 0xb2c47d824c926b 0x21b407284309333 0x266e0a184868863))))) (q (q (q (q (w 0x1b2a4cec4b50efd 0x179c35d499f8da6 0x1aee10182928bcf 0xfb2364c6f70d91) (w 0xecc1d149a1880e 0x26960ba871c9347 0x92a4d3c5eb0521 0x12bc3e949a98356)) (q (w 0x26b625788189357 0x1984343c6ef0d0d 0x26c628584f4935f 0x122a339c6ef0ce5) (w 0xbe421b49b3869e 0x26de1f0848a936b 0xe9235cc6eb0d71 0x1441d049b9860a))) (q (q (w 0x26f620582e69377 0x26fe1bc88c10866 0x10ca4e0c2f90739 0xdcc24349c3864a) (w 0x23364668436938b 0x121a4e3c3070871 0xb9a4e4c2e70816 0x8e42cf49cb880a)) (q (w 0x26fa4e6c5b90b82 0xbe424483791396 0x27461a1839e939f 0x179e27c85e7049d) (w 0x16e42de81c90a45 0x1cce399801293a7 0x17b62f686f30b9d 0xb6400289590cc1)))) (q (q (q (w 0x7ec100895a8cc3 0x64e0c9801292b3 0x27562dc84ed1399 0x120a4ebc4cd0afd) (w 0x139c26c49d98806 0x12a417084aa89b3 0x12ae1f084328953 0x121c4edc4110af9)) (q (w 0xd3c1ce49dd87b6 0x16e40e485bc93bf 0x270e4e1843893c3 0x2422eec5dd0321) (w 0x22324f1c3790702 0x173c13a840106de 0xb2c0a6814f0b9a 0x180e32a86030de6))) (q (q (w 0x58a4e2c9c50915 0x16124f2c4bf019a 0x140426d49e7842a 0x27a637b860a8a03) (w 0x131a4f5c589111d 0x248c3804885910a 0x27be2e8847513db 0x19824f8c4af0926)) (q (w 0x180a4f9c3350676 0x141a301c2b90236 0x15f24fac32d0646 0x1641ad49f789ae) (w 0x59a4fcc4870906 0xb2a4fdc24d1212 0x23e416549fd8572 0x11d42f6869891f3))))))) (q (q (q (q (q (q (w 0x9c194803a8bdb 0x27fe28985608d33 0x280621189130995 0x174234dc9e90d35) (w 0x27a636987058e0a 0x11e2501c50b0ac1 0x1a72502c3390236 0x14d423a86cb0da6)) (q (w 0x154c17346cb8672 0x58a369c9410ab6 0xf541ac4a078232 0xc1421c4a0985ce) (w 0x283624984789417 0x131a4ddc0591375 0x1aac36d4a0f91ca 0x19e2508c69f0ada))) (q (q (w 0x1419f85e10ca6 0x132c49083909427 0x21e643c8162942b 0x1a46348886f098d) (w 0x6d4437c5170a09 0x28661d584ca942f 0x221250dc4931109 0x49c43c4a1d891a)) (q (w 0x17443838692943f 0x131a510c4230e0f 0x288e37a86f70d4a 0x2212512c7010ba1) (w 0x1bdc3804a278942 0x172437ac5d10dea 0x19ae33582d88e03 0x6942ab81b710dd)))) (q (q (q (w 0x21be0858284836f 0xabc16588dd0b9d 0x28a606d816691bb 0x1bf437f86a30991) (w 0x1bfe24989188dfb 0x2882349c6ab0d25 0x77c45c4a2181b6 0xa5c2f587089457)) (q (w 0x1bdc5124a2d8ba2 0x28c632e89fc945f 0x197c3224a338d5a 0x174412687090c8b) (w 0x10bc0188432946b 0x28e613f85be946f 0x28ee1d0802d0739 0xe9251ec27f0b79))) (q (q (w 0x28fe4e383070052 0x10ba520c2b30525 0xc4a521ca370622 0x173a522c39d1476) (w 0x36c0b148d391a6 0x2926383841e948f 0x292e35389010841 0x146c28281c30b81)) (q (w 0x146c0da85048387 0x1664107857e949b 0x199633282d8949f 0xc3a507ca0f08e9) (w 0x140c528c5050066 0x2956184850894a7 0x226628188990a11 0xa54325ca2f0c95))))) (q (q (q (q (w 0x295e28985b8945f 0x286a52cc02b0745 0x49c14b4a1b895e 0x10d61748434852f) (w 0x291252dc43b1109 0x71c2914a5d868a 0x29862c385cc94bf 0x298e2cc820f0b01)) (q (w 0xb62532c12708f1 0x12ec2e846698cd2 0x161411b85a094cf 0x21fc2d94a698afa) (w 0x29ae13b82ca90ff 0x13d2536c6e90b59 0x26bc16c4a6f8a22 0x29c623185bc935f))) (q (q (w 0x122a34fc6ab0d3d 0x27a433e4a73828a 0x27a606d824c8cfb 0x131a325c64b0525) (w 0x16c1ac4a339466 0x299a53ac5410a7e 0x246237ec4930dfa 0x27b423b4a67891a)) (q (w 0x7940f049ed8ba2 0xc14217429d853a 0x29e6289855894ef 0x1362060c0a50181) (w 0x63410f44d9831e 0x6ee0c481ba843f 0x167a0e0c1890381 0x63c26e459f89da)))) (q (q (q (w 0x8760c6821c89bb 0x78a0f0c18b03c1 0x63410d41e38316 0x22fe27688be8437) (w 0x148a2d0c4ed0b41 0x13a4293452389d2 0x155e27585568a4f 0x231a292c4e90a49)) (q (w 0x63414e48c7831a 0x143e270850e853b 0xcfa1a0c2cf0681 0x60c0eb433f859e) (w 0x1446270851083af 0x8322cac4e50b29 0x614105420d830a 0x8260c282088417))) (q (q (w 0xf4a2a5c4e30a95 0xb441e743d385a2 0xf4616883d0879f 0xbda0d8c1810361) (w 0xb3417a42f7859a 0x134e0c384d285eb 0x1352268c18709a1 0x12d446244d5830e)) (q (w 0x24ee072893a918b 0x283242fc4bb10bd 0x12d44594a0d895e 0x22ee0c288ba9167) (w 0x284a13cc7b104f1 0x63c4a14a13859e 0x25760c1895c9287 0x27ca500c4b11401)))))) (q (q (q (q (q (w 0x12cc50a49f3859e 0x220e25a8882942b 0x6da37ec4b50df9 0x177c00241b78016) (w 0x17862f080048bbf 0x122ebc5d70009 0x176c00245d98bb2 0x176e30a8190800b)) (q (w 0x64230ac6170321 0x186c0c846178c32 0x64630e81908c33 0xb6230dc66305b1) (w 0x1c242e842d98cce 0x181637b86048ba3 0x17e22fbc6eb0bed 0x1aac30345f98d56))) (q (q (w 0x17ee32f85fa8c0f 0x19b230ec6ef0d5d 0x1bbc2fe465f8dde 0x188637786208bfb) (w 0x175a313c6ef0c4d 0x1bc430a45d78de2 0x186e378861a8c2b 0x185a2ecc6e50bb1)) (q (w 0x1b9433246178dca 0x199636886b08cc7 0x12333c6d10d09 0x1b4430c40058da2) (w 0xb6636882d88c33 0x18022f9c6a10be5 0x1a8433b46018d42 0x19de350868a8cdb)))) (q (q (q (w 0x19a22efc6a10bbd 0x194c31c46698d42 0x178632985e08c73 0x4a0c4c1890025) (w 0x63c0094197832e 0x5fe0bf8012831f 0x4a0c5c18b0025 0x654009418d831a)) (q (w 0x194e3c78012832b 0x4a342c79d0025 0x1e8c009468b8ed6 0x1aae3d780128d43) (w 0x4a357c7ab0025 0x1ecc00946b18e9e 0x1b963d380128da3 0x692009c7130025))) (q (q (w 0x3c0d2400b8016 0x4600881a4801f 0x13420d2c2d309a5 0xb4c26a44d185a6) (w 0x69626f81a489a7 0x134a268c4df09a1 0x139c26e44d389be 0x137625f8a4689ab)) (q (w 0x2882375c0571285 0x13ac0db46ef897e 0x10940af8396836f 0x248c48088db08f6) (w 0x1bc651287030e0a 0xfaa37bc1b90435 0x1c26059818d0616 0x15540cc85250ac1))))) (q (q (q (q (w 0x2902389c55f0a4b 0x95c463474f823a 0x3c005818c8ed7 0x1e7615682ca8f1f) (w 0xce44f747a384ee 0xfac059857e8f4f 0x1ebe1bf855e8f57 0x18da3d9c50d1119)) (q (w 0xabc14949438bbe 0x16c4483842093df 0xab408c8292920f 0x29061a18a449443) (w 0x16124edc40513b5 0x592523c57f080e 0xd7253dc397124a 0x29f61d1839d00aa))) (q (q (w 0x59c06c80d30bc1 0x173c476847894ff 0x23b61598497023a 0x173a540c59714ad) (w 0x125c50246098c12 0x2a0e2f086b4940b 0x1602542c5e10d19 0x7e44eb4a878782)) (q (w 0x2a26185843893af 0x17321e6c3cd13e5 0x33c4834a8b8dea 0x242e48582ca920f) (w 0x11d42b6852b0b91 0x236c1cb4a8d922a 0x1c18983a2951f 0x2a46522835d00aa)))) (q (q (q (w 0x155a549c5690b99 0x2a5e2a28a9583d2 0x33c2104a998a7e 0x241e13889069537) (w 0x1b3a54ec6690d85 0x143a367c54b0cd2 0x134230ac6150d82 0xd3c2444a839506)) (q (w 0x2a860a08488953f 0x23e2551c06b1159 0x19c417b48f98b12 0xd3c54c4aa58bc2) (w 0x2aa608984dc954f 0x16f2555c3c10865 0x11da556c2670b0e 0x11d2557c11b092e))) (q (q (w 0xb421c4a119422 0x26be4d783d09563 0x15ca559c0e90865 0x2b41f74ab5899a) (w 0x152a55bc437085e 0x1454281454b8d9a 0x135c55cc2ff0d9b 0xc9c19185589577)) (q (w 0x157c196855a957b 0x22be18588ae957f 0x14fa560c4d714d1 0xd8c1c84ac389ae) (w 0x642f04ac586ce 0x2b1e1ca8391008a 0x107c211809d07a5 0x4c609884869593)))))))) (q (q (q (q (q (q (q (w 0x822565c50f0b59 0x1b045654acd848a 0x28c1e74acf8c36 0x14fa568c56f0ada) (w 0xd02569c54d0692 0x2b561ca8391008a 0x1b12544c0f91511 0x1a4420f4ad78bc6)) (q (w 0x288e51185cc8d23 0x236616588d9098d 0x14544e182630a0d 0x4e44db4ad985fe) (w 0x5141aa848895b7 0x2b7e2c3857e95bb 0x2b8628483270a09 0x1682525ca4b098d))) (q (q (w 0x12842634ae38476 0x2b0c1b98a7495cb 0xc2c21b4ae789ae 0x235e46b816295d3) (w 0xfb2575c0b90169 0x172a576c4890162 0x44c47e4aef855e 0xfaa578c4870b02)) (q (w 0x107a579c359001a 0xf0420f4af585e2 0x2be62d485cc95ef 0x2ada301c4970c05) (w 0x158257dc2dd05fe 0x30c5554afd8a2a 0x2c061e0857095ff 0x2b7a581c3330911)))) (q (q (q (w 0x7341484adf899a 0x129425182e6960b 0x15141bf8a94960f 0x161c2dd4a958a7e) (w 0x245416585cd04ce 0x132435686a50cba 0x10da584c9ff074e 0x144c5844b0b81ea)) (q (w 0xc0618084369613 0x234a586c5c30a5d 0x6ea469c4a10566 0x2c3e28285030066) (w 0x10da588c10b0b79 0x16f2589c2ff08ba 0x22141338b158876 0x9645874b178596))) (q (q (w 0x96628281c30b82 0x2c662a683b90ab1 0x2c6e1e580d30849 0xb9a58ec54d0a7d) (w 0x11641734b1f8a3a 0x15c0f04b2188ba 0x2c8e29f85450aa2 0x2ba2592c5190a05)) (q (w 0xc945294b2781f2 0x118c1734b298a06 0x3344414b2b88ca 0x295c20889cc9107) (w 0xde44284b2d8a26 0x14744e648518816 0x2ab41654b2f85ba 0x120a556c2af0b9a))))) (q (q (q (q (w 0xabc1654aed95da 0x2cce09a84869663 0xbc41c48b0d15a1 0x144c12c438994de) (w 0x2cd60778178961b 0x273259bc1f904c9 0x19e24e6c2dd065a 0x2b5403780750bc2)) (q (w 0x2b561788b1b072a 0x2ce638186d90ad9 0x16e459dc50b09f1 0x2cfe13d85bc967b) (w 0xf3213ec27d0b81 0x10ec50d43c5878a 0x1c1c1e38af4879b 0x2bd61d3855e8e0f))) (q (q (w 0x2c3a59fc599167d 0xf9c2c24b418386 0x2d161578b089687 0x86a57ec32b15f9) (w 0x8cc05782530542 0x2d260658162968f 0x2d2e1bf83750905 0x16025a6c37905cd)) (q (w 0xb2a5a7c5990422 0x1eac2be4b51856e 0x96626b82588f57 0xb9a5a9c61d0bb5) (w 0xc142814b558a9a 0xe741928a4496af 0x2d6e201889696b3 0xb9a5aec34315d9)))) (q (q (q (w 0xb5417b4b5f868a 0x2642f08a130ce2 0x11d423b80210092 0x782338c421083e) (w 0x227421b4a1383d2 0x1ec1d2489d860e 0x2d8e20382e696c3 0xcfe48b8673067d)) (q (w 0x19ce2088407112d 0x2d7254dc4451535 0x12419f4b5d85c2 0x59408b8a7e96cb) (w 0x2da6583848896cf 0x2dae2c881fd0add 0x108420f802105ed 0x19c61e3867096db))) (q (q (w 0x2dbe16e82f9156d 0x1514029c0530741 0x102c5ad4b7186a6 0x2c761a28b1c96b7) (w 0x22ea374c6e9098d 0xf7c1734b738446 0x2dde01581ba96eb 0x1b8633486e10b29)) (q (w 0x27c25bcc3731379 0xfec3704b7b8782 0xd4c1d04b7d8462 0xf94079843296ff) (w 0x2e0e2cb857c9703 0x2df42e44b8587ae 0x50c2454b7d8b9e 0xd144304b8787ce)))))) (q (q (q (q (q (w 0x23bc1ba855890c3 0xe725c4c3af0a26 0xebc4bc4b8b868a 0x2e3628e856092f3) (w 0x27025c7c2e70766 0xf9421949c18766 0x96628982589723 0x15f252ec2db14b9)) (q (w 0xb842334b9387b6 0xbe453e446785b6 0x157c1ba8524972b 0x272e1b989ca8a4b) (w 0x1a8c34788e30ce1 0x18d41044671898e 0xba450184f4972f 0xe6c2424b998746))) (q (q (w 0xc7c5674b9b8872 0x80c4cc4acf8b5a 0x7560ea85349333 0x141a52ac1b914a9) (w 0xf9c5994b9d8372 0x6e418485069667 0x2e8620183ee973f 0xc1421b80ad14ed)) (q (w 0x140c19788989747 0x29b653684ca974b 0x2e9e28d82830b81 0x1412592c2fb1649) (w 0xb9a5d4c517127a 0x23f42c04bab86f6 0x2ebe1ba839c975b 0x107a5d8c3c70841)))) (q (q (q (w 0xf942174bb3878e 0x239c14a4bb585f2 0x2ede322824e91cf 0x2ee6173837f0ab1) (w 0x167a5ddc5b50ab1 0x135c44c4bbd881a 0xbc0568188977f 0x2f0e18384369783)) (q (w 0x5341b583fd0455 0x1284519422b829e 0x28ce13b87ca87fb 0x286a5e2c0e90e69) (w 0x114c5e24bc788a6 0x15125e2c7cb1222 0xec41ae4bc989ae 0xacc2e74bcb874a))) (q (q (w 0x10dc20188a0979b 0x22125e7c9c7060e 0x9dc46c4bd188a6 0x48c2f048d988a6) (w 0x9d45a84bd3823e 0xb2c11685cc96a3 0x4942ef4bd5856e 0x9cc1654bd78242)) (q (w 0x3c3c44bd98556 0x2f6e00587c10022 0x2f7620684030af9 0x100c1f54bdf89ae) (w 0x2f8e1bd854297c3 0x21ca5f2c4fd0ab1 0x15942804be79226 0x122405884828a03))))) (q (q (q (q (w 0x2416066890497d3 0xd7257ac54715e9 0xb742364beb86e2 0x1f045ed446b88d6) (w 0x2b0c26b8a9688db 0x2f6e19782e6952f 0x2fb626b8bdf1652 0x2fbe3c488b91685)) (q (w 0x2fc610885990afd 0x2fce05489bb0f11 0x2fd608d84bb02c9 0x1c3a5fbc2fb05cd) (w 0xedc3c04bf980fa 0x1d325fec98d17f7 0x1ec1d04bff8566 0xe7a600cbfd131a))) (q (q (w 0x22d2601c30700fa 0x142c2ae4c058916 0x1614448893109ea 0x14a44a584d90c9a) (w 0x1bcc4be4c07925a 0x160414a85870c92 0x2c8c2a184db039a 0xb9c1bf8c07133a)) (q (w 0x1d3415984830816 0x2bc09a84330ede 0x301408980a90286 0x1e041ce82e905f2) (w 0x23bc45a893307c6 0x25f63c98bfd131a 0x300c4be8c011269 0x25f65fe898d0f26)))) (q (q (q (w 0x2676183807d0745 0xb9c49d813502f1 0x24cc1a183a305f2 0x1e4c5fe899d126a) (w 0x263445a897d06a2 0x1af41338a309803 0x1d342928b990b7a 0x121c583840b0822)) (q (w 0xd0c17389dd1262 0xc14496898f09b2 0xf8c1d182f91802 0xd445fe899d126a) (w 0x22d43c9898d12fa 0xd0c4e446bd9266 0x16040cd85a09263 0x140c28384d50376))) (q (q (w 0x2584373895e9463 0x161412787830c76 0x28c449684d90356 0x263c49882dd065e) (w 0x9c405580a90186 0x26442178b210f0a 0x264c49983430862 0x1af41cd843901e6)) (q (w 0x2ff44ce893507c6 0x22d44be83510f26 0x121235ec781131a 0xe741d2885100a2) (w 0x80c2b7479386a2 0x24b61d9839c916b 0x1c3a498c5870b7d 0xdec5b846bd8d7a))))))) (q (q (q (q (q (q (w 0x10bc5e084369267 0x142c0d3896a926b 0x1af24afc5030a12 0x7c429846bd896a) (w 0x25f60f4855492d7 0x6324c6c9c51391 0x10145a6498f8156 0xc8c4c8c48b0912)) (q (w 0x272611b821a9327 0xe8a518c5850afa 0x23341d14b4d97d6 0x10cc1928310919b) (w 0x2ff61f18beb8872 0x1612600c3e10b09 0x300e1f0857d046e 0xf84601821b0b09))) (q (q (w 0x14240e381ba980b 0xdd41d04c078a06 0x302e461855f1813 0xc1c4e38403086d) (w 0x303e2668534981b 0x155a608c30b0a11 0x284c29f4c1386fe 0x270c4c64a138a8a)) (q (w 0xc142844c158866 0xe944c983a0982f 0x306617f82e69327 0x151260dc305180d) (w 0x6b44ad4c1d869e 0x3086267856c983f 0x150a611c1690d79 0x5ac35e4c258a8e)))) (q (q (q (w 0xe844e783a4984f 0x30a636b8570939f 0x1cfa615c4af0e3d 0x80c1254c2d895e) (w 0x13a45ab8824985f 0x12bc3de4c3189ce 0x26e44668a0a9867 0x109c45048cd860a)) (q (w 0x12bc40e4c358806 0x30e61ba855e986f 0x30dc605cc0b05cd 0x270c21c88cd179e) (w 0x207a61dc8f7186a 0x13342c18c3d895e 0x92c27d81f90406 0x160e0d5863b0d6e))) (q (q (w 0x25bc2c186551661 0x30ec22d8459081a 0x30cc61a843905d2 0x26b416189ab058a) (w 0x160e47b86bd119a 0x1af416182af1355 0x30ac0ba8c2c9877 0x30ae35e82cb04da)) (q (w 0x30b613784af1041 0x30b412582031879 0x1adc27c850b0b72 0x30ec61586550c76) (w 0xb0c4d583d7080e 0xbe460581ab0d7a 0x160c219843705d2 0x23dc5e788cd135a))))) (q (q (q (q (w 0x30dc35e82c51866 0xb4c26f895a8b07 0x26ae182850691ef 0x160e35e816b0b05) (w 0xf5461a89b511e9 0x20aa47ac79f182a 0xe6427484eb0ab2 0x20aa4d6c439182a)) (q (w 0x302e27484eb0ab6 0xd0c4e74c2b979e 0x122a3cfc8f50f3e 0x302c4e748f5935a) (w 0x23d41f1879f06a2 0x308c2c18c271856 0x1e7e25987f88b07 0x26b61978327086d))) (q (q (w 0x92c4e7c1f10521 0xb2c32a863b0c92 0x1cec3ab826d055a 0x80c38d817502e6) (w 0x25d416184b30f9e 0x30541f08973058a 0x25dc35e81690f3e 0x5b435e816b0b06)) (q (w 0xb428445838d7a 0xbfc4c6479f8056 0x10da4b9c4390866 0x26b4173497585fe) (w 0xb6c4608b9492ef 0xfb42028488931b 0x262c4c94b9594e6 0x262e2c188b11312)))) (q (q (q (w 0x203a611c40507d9 0x156a613c5830962 0x133c2a3890d124e 0x195429a85330596) (w 0xa443268649133e 0x193640882af0406 0x243616589a512fd 0x160c35e82c50f76)) (q (w 0xbf617e89a292ff 0x27741f382e711aa 0x14d40fc84cd0b0a 0x195432486c70522) (w 0x20340e8864d12fe 0xccc1a183511316 0x1eec0b688091326 0x5a4161891b058a))) (q (q (w 0x160c4588c271312 0xb0c48d82af0d7a 0xe8a0b4c5830d7a 0x5b61d98561064e) (w 0x14120b4c4b102d1 0xe9c50145838a26 0x1af604189488c9b 0x16e2458c94116a9)) (q (w 0xc9c189491b9362 0x262628e855892ff 0x231c0d18bdb0b75 0x15842ab41a38436) (w 0xcbc2dd82850332 0x13ac59582e7113e 0xa7c5f885410a8a 0x15fc2be80b30346)))))) (q (q (q (q (q (w 0xdd42a241a397ba 0x109c187498b8a82 0x268e0038b71180e 0xa7c10d819f03c1) (w 0x153429189a30166 0x86c0cd82db06f6 0x268e059898b053e 0x268c29f834d03c1)) (q (w 0x86c463819f0b76 0x2cc0d1898b053e 0x1c3a0d1c57f0afa 0xe524d1c71b00f2) (w 0x18bc0fb49a585e2 0x2f6e03c887a9363 0x1d5a613c0db0841 0x30b63e787730232))) (q (q (w 0x1f743c081190ec5 0x30de2a785409867 0x1f1c49384dd0f01 0x30ec484824a9877) (w 0xc2428481a70f8e 0x13bc0fc8353031a 0x1c1878c069213 0x46c3b14c3b86b2)) (q (w 0x30ec484881d0f02 0x102416182a102b6 0xb9c5c289db07b6 0x262c61b826713a6) (w 0x15040f681eb0a8a 0x8cc3c788c703b6 0x16e427489e10b7a 0x15fc2be80b30346)))) (q (q (q (w 0x203c06d89fa8813 0x1c9c048806b0f8e 0xb0c3c088f304ce 0x231c0fc87ab154e) (w 0x24262bf857d0166 0xcb4484886f1359 0x7b420482dd0662 0x76c61b898b0a82)) (q (w 0x16f4119878f118e 0x68c2dc84e913c2 0x68e2bf857d0166 0x1eaa204c9fd0e99) (w 0x14fc244855705c2 0x242602d8057152a 0xabc4d3c9a70ba1 0x3c005878c935b))) (q (q (w 0x1aa436d49fb8fae 0x27ee00889fa8db7 0x1dec005800f0d15 0x155261dc77b0022) (w 0x156c2b08c3d86f6 0x1ba637485b0987f 0xc3a620c3090069 0x135c2844c4395c2)) (q (w 0x311e26b8504988b 0x31263b384530e59 0x312e41084530e7d 0x6962f186b50349) (w 0xd6a626c3e517d5 0x1a72627c48b138a 0x1a7623a82e9151e 0x2a3e24984a10eb5))))) (q (q (q (q (w 0x1f0a628c5891001 0x161c5434c53899e 0x10cc51b80fa950f 0x315e0f48c3a98ab) (w 0x122262cc54f0a85 0xef262dc3550272 0x1f434543bd85c2 0xc8c49e4c5d80f6)) (q (w 0x148629085050a06 0x2b36111809b1599 0x51a62fc5130ab5 0x5a44424c6180b2) (w 0x319628f856098c7 0xb9a633c33908f1 0x4ec2434c698776 0x2adc004831098d7))) (q (q (w 0x2c845f04c6d87de 0x15fc05982530b7a 0x31be29b83750346 0x16dc0e4832f0a4d) (w 0x31c60e885308393 0x21aa639c4930eed 0x284a63ac32f064a 0x31de0da821b001a)) (q (w 0x16142cc8a2b1876 0x1a2a63cc4d70afa 0x242605985791212 0xf04524c1691491) (w 0x135c4c5843b18f2 0xd1456185510eea 0x31ee3bd8bdf05ce 0x24262be89090afd)))) (q (q (q (w 0x24242da8c7b0a09 0x1dec5ef82e7163a 0xc2418282e909ae 0x70c61d490985f6) (w 0x31f626b859918f7 0xd4c56184d71265 0x2cc3458353152e 0x242463e857f14ae)) (q (w 0x2dd2484c30909ae 0x774561868b068a 0xc243bd890903d2 0xf7c345490985f6) (w 0x15144c5835305ce 0xc2426b877b1212 0x146c282490985f6 0x2b0c2a88c791876))) (q (q (w 0x1664173898b068a 0x1dec484857d0b2e 0x242617d830909ae 0x11dc21f844716c9) (w 0x1a3c471841f08ea 0x1d3424b85c90de6 0x2c43bb88df02b6 0x1dd43bc877107ce)) (q (w 0x2dc4345443f8782 0x168411d843e888f 0xf9c05387ab0b0e 0xe0c1bd8a69088e) (w 0xd14561854706fe 0x14a43bd82e106be 0xe0e3c2838709ae 0x10fe24984430d21))))))))) (q (q (q (q (q (q (q (q (w 0x111e3a682a902b5 0xf6c3bb88df087d 0x141221fc7750782 0x28ac61d851718ee) (w 0x2b0c2a28a9703d2 0x254c2d6469189ae 0x2c3c3a6850b0e9e 0xa740cc81e702b6)) (q (w 0xa763b781f903c2 0xa7461b8ba91875 0x1d3214ec3530886 0x23b40f681eb02b6) (w 0x2c3a476c5470aae 0x247c0f081990a4e 0x2bc3b7829d11da 0xd4c34588b9042e))) (q (q (w 0x237c34883330732 0x161c2cd84130eee 0x291c21f857d112e 0x1e141c182e713b6) (w 0xc2417d87751212 0xba426b877b060a 0xe0e02d81e0853b 0x25cc1ac82e114d1)) (q (w 0x6645878327061e 0x85c05780ab0706 0x135c3bd80090166 0x78221fc05b053a) (w 0x1c2453448df8332 0x1dec384c35905c2 0x23b626b829d00b6 0x44c148815b17fd)))) (q (q (q (w 0x7945128a2d11d2 0x104c46f8c3b03ce 0x276c1ed857d0b36 0x23cc476834905ce) (w 0x10fc345830b0606 0xa7426b877b0ede 0x10fe0fc805b039a 0x1dec1a489dd05cd)) (q (w 0xa94181870909ae 0x135c3bd843f1172 0xfaa152c05b053a 0x1a2a21fc30f0012) (w 0x10fa384c30b07ca 0x1a2a46fc2e70692 0xb6c1818a7507ce 0x1614523870911be))) (q (q (w 0x1dec29d805b054a 0x1a2a152c29d09ae 0x23b657983e706aa 0xb7417f830314d2) (w 0xa944c5829d0ef6 0x25cc187490989ae 0x24ce00480af0156 0x294c0cc8c370a4d)) (q (w 0x24cc345830b036e 0xd541ed857d0b36 0xb9c5238541053a 0x1dec152898b1212) (w 0x125c223493389ae 0x21f437985c90b96 0xf5c2be85870826 0x1c0278059061e))))) (q (q (q (q (w 0x24cc3bb83590972 0x151c48482e713b6 0x1dec15285411316 0xa9614e877309ae) (w 0xf5c2be859b0d21 0x111e26b82e1148e 0x111c173854d0f01 0xa743bd8007061e)) (q (w 0x29a2348c2a51586 0x1dec1858709088e 0x29a2223c2a509ae 0x237221fc4d7087e) (w 0x44439782710926 0x8cc11a876f0eda 0x151c0db8211041e 0xb842a28ac303d2))) (q (q (w 0x10fc26b8a4717be 0x111c18780270062 0xa743bd87770d22 0x6da21fc2a50f0a) (w 0xb841ed857d0b36 0xb9c56987808d23 0xa743bd830f0d22 0xa942a28ac303d2)) (q (w 0x111a348c43f09ae 0x10fc34889b700ae 0x10fe26b82a50a8a 0x111e0fb80911345) (w 0x111a348c0910e1d 0x7344c3804d0c5e 0xca419182a50a8a 0x69c17f829d11e6)))) (q (q (q (w 0x111e26b843f15c2 0x284a317c3e714d1 0x1124483876d0582 0x2f0405381110e5e) (w 0x161c53488bf0782 0x111c345862f0f56 0xca4570877511e6 0xb7419282ff0606)) (q (w 0x1dec3c282a5087e 0x31ea152c29d09ae 0x23b4561854503d2 0x135c16d83250606) (w 0xa942cc8597053a 0x2b0c28d8c56887f 0xb9c46f8a531316 0x135c3bd8709087e))) (q (q (w 0xa942cc8597053a 0x14140198c78887f 0x2b0c0f48c3b0a36 0x1a2a223c2a509ae) (w 0x14145878033042e 0xdd453c87808c5f 0xb9c4c5844706e2 0xa942cc85970ef6)) (q (w 0x664317444789ae 0xc9428c8c7b09ae 0x166421f8585088e 0x68a21fc2a509ae) (w 0x135c223c57f041e 0x284c5ef88de8c5f 0x2cc10d82530b7a 0x22fe26b857d0afe)))))) (q (q (q (q (q (w 0x18bc45f82150345 0x1c24059868b0606 0x1dec21f857d0afe 0x856152829d09ae) (w 0xd543bd8c6f0af9 0x8540ee85410a8a 0x1702181c4d7054a 0xc9428c8ae104aa)) (q (w 0x262c181859705ce 0x83c5268c3b03ba 0x135c15282150ef6 0xc9428c8b4084ab) (w 0x86c515898b05ce 0x135c3bd85970b32 0xa9410a800d000e 0x135c12a81a304aa))) (q (q (w 0x7143484255854a 0x7a40268c3b128e 0xb9c17f88ec838b 0xa743bd85451316) (w 0x291c2c28215000e 0x71214ec4d704aa 0x141402d8ac3130e 0xa740ee8c3b0a36)) (q (w 0x9542bf8599042a 0x70a0e2c4d7054a 0x7142a682e71282 0x16c0ee8ac31876) (w 0x15fc5238599053a 0x1dec152821504aa 0x145417341c589ae 0xb6c54b42158a9a)))) (q (q (q (w 0x291c2cc82150a4e 0x301c61d820f0afe 0x1c02d81dd1586 0x135c28481c70ef6) (w 0x78212ac1c510d6 0x8440f0429d97e2 0xb040f042a58afe 0x10fe04d85dc8607)) (q (w 0x1bb4322824f0496 0x1de43b4826f0b5e 0x142c2b281e1050e 0x161c11081a710d6) (w 0xa94181876d0f0a 0x142412a819f053a 0x1e0214ec4d7038a 0xa7420385a10a26))) (q (q (w 0x1a2a152c1c510d6 0x146e05983038dee 0x95428d82a50afd 0x71c14e8c3b03b6) (w 0x71443584d70a12 0x2410b8c06854b 0x1612181c5090606 0x30ec0ed8303054a)) (q (w 0x14240e38255053a 0x9560e2886b09ae 0x110c13880cf12bd 0xbc01281110e5e) (w 0x1dd43b68509180e 0x8cc11a857d07ae 0x2f7c523859b041e 0x30dc10a87851876))))) (q (q (q (q (w 0x71c3bd87810a26 0x15040e2886b0a12 0xe820e2c4d704aa 0x224c3824233869e) (w 0x112439a4235899e 0xcb429342558f96 0x110c222874a853b 0xc0e229873c854b)) (q (w 0x87a28dc4530e5d 0x18be11b85790166 0x204a348c3c10b09 0x1fca152c2a50606) (w 0x290a376c73b088a 0x1d2237bc42f064e 0x13642c24709888a 0x224e07787748ef7))) (q (q (w 0x15f4055825f1391 0x291c5ee83d70866 0x23760e28782917f 0x30fc2dd840d1161) (w 0x147c61f48b18b82 0x13a423485b891bf 0xb9616f84ed05ca 0x11a2476c0790f71)) (q (w 0x297a479c2db05c2 0x110c181490789d2 0x242603f8c5c8607 0x1e3a499c4bb14c9) (w 0xecc4c4478f8022 0x254e25f8c26928f 0x1baa4afc4b71761 0x12ec55746eb89ce)))) (q (q (q (w 0x25ce25c8a048977 0x2c6a4c4c2df165d 0x12fc51449c9897e 0x28a625a8876940b) (w 0x85247bc18711ed 0x24dc534421589d6 0x26be16889ae9457 0xcfa370c4e50dc1)) (q (w 0x12e4383433f859e 0x237e0cc88de8e0f 0x1b4a365c4b90d95 0xb6c52046d38342) (w 0x297e0c08c1e9483 0x24123d9c4e10f65 0x12fc53f4905897e 0x1bc626086f094cb))) (q (q (w 0x19c2534c4c115a9 0x1c0444671895e 0x240804087810e 0x12c454d408981fe) (w 0x40625b8bb281ff 0x1e9a258c45d16dd 0x11fc1ae44b78972 0x1f5c4fd47a780b2)) (q (w 0x291c2d0857e93f7 0x2a5e0148ab094ff 0x2a6e0038009028d 0x2942557c48d090d) (w 0x13da528c86b09ae 0xd3c4c94ab1899e 0x2bce17884f895ab 0x2c6e27484eb0ab5))))))) (q (q (q (q (q (q (w 0x14162828ae10a4d 0xe0e2a083830a7d 0x2cbe2a0898b0aad 0x2c00780110da1) (w 0x310c2844b419066 0x1c1a985d496cb 0x2dd62c4881096df 0x1cba5d4c3310075)) (q (w 0xf1c2b648939126 0x3c008818e9763 0x6225d9c4e70016 0x101c2cf4bff8022) (w 0x307e2c488428b3f 0x1eea613c5890f95 0xf842be425584aa 0x315e1f08a369887))) (q (q (w 0x45608b81150bc1 0x122262ec0c90bc1 0xd545394c6f8276 0x298653085bc98ef) (w 0x26f202fc05f02a1 0x5462198439064a 0xcb6196832b0b81 0x25ea4dec3c1155d)) (q (w 0x2a1c2e646f58dea 0x1a7c3798a8788ee 0x25ea557c87710fa 0x15c2468c4c711a2) (w 0xbc43b94c79937a 0x31f61a78a4498f7 0x7163c181c50efd 0x26da5decbbd0b81)))) (q (q (q (w 0x62a63fc05700b6 0x191a640c0110016 0x1fe4008800f0016 0x1fec0d587b88ff3) (w 0x321608c875a9907 0x2c3a643c1651166 0x2a742884c898a26 0x32160938c84953b)) (q (w 0x322e06d80cb0e79 0x1f122f3c1ab0bcd 0x1cda646c7b503a2 0x1d22647c16917a2) (w 0x1d325e8c16917a2 0x1d4a648c11d024e 0x3343e84c938236 0x1eea64ac7370ede))) (q (q (w 0x322e6458735019a 0x325e0d580cb0e85 0x3c008800b0d41 0xedc2b04825904a) (w 0x326e1f08c149933 0xcbe193832f1091 0x3276191832b1091 0x2ac0c683510ded)) (q (w 0x315c424858109fa 0xb9c5bc841113b6 0x271464d89b7065e 0x29ea197c3e1090e) (w 0x1e41cb4a7b8982 0x36c1274b7985e2 0x32864c78432993f 0x22f427b858713ad))))) (q (q (q (q (w 0x21942f286b90b5e 0x15761db855c93af 0x942651c26d0595 0x3b40c54ca58402) (w 0x1e40b34ca781ca 0x165431c86e29953 0x2c52105c2270416 0x13a42dc4b158b0e)) (q (w 0x3410d44ed89da 0x32b605584329957 0x19a2473c8e708f1 0xadc2f14caf8932) (w 0x32ce0b4890a9963 0x32d624e84990cd5 0x32ba50cc44f1431 0x164c0d24caf893a))) (q (q (w 0xc7c2d641a58b12 0x32e613585e2996f 0x26ba65dc4831009 0x4ec54f4cbd8142) (w 0x32fe1e0856c953f 0x2522660c06b0745 0x2ccc3ac4cc380fa 0x123424984a1100a)) (q (w 0x331e4cf8530998b 0x2352664c34f17d1 0x2be44424ccb9476 0x32d4666c87d0de6) (w 0x2d441658a190bc6 0x255a667c87d0d46 0x333a4abc87d199a 0x2f02666c87d0caa)))) (q (q (q (w 0xd3c51d4ccf86a2 0x1ec1a883a099a3 0x33561fa83d099a7 0x16ea66bc1230ba5) (w 0x185c2a54cd98a26 0x185e25a890a8a97 0xd3c40281271419 0x4e46654cdb8666)) (q (w 0x20142468cc50912 0xd142a14ccb8926 0x124c65d4cdd8a9a 0xd242a14cbb891a) (w 0x10ec5404cdf8a9a 0x27fc1d3897910e6 0xd4446a4ce19012 0x1b8c2ca4ce39986))) (q (q (w 0x161452383ea8dc7 0x24544918a8699cb 0x339e06b85d2950f 0x25400c831d0cc1) (w 0x17341b5803f0802 0x5940b184c70992 0x1aa4379814f029a 0x193c32486070bd2)) (q (w 0xacc08c84a10526 0x99c30b403f896a 0x49c2448804812b 0x161c580414d8226) (w 0x1006101864a86d7 0x29e2327c4951231 0x10ec52b4b01874e 0xabc04a4ce98b0e)))))) (q (q (q (q (q (w 0x170420686d299d7 0x249c62f8cd91162 0x33b64058809101e 0x174432e82af1219) (w 0x174432e8b16921b 0x33be1748b3a962f 0x2c5e2e68587162d 0x13dc27d831b0a21)) (q (w 0x1f440b4890c99e3 0xb9a486c2c70f76 0x33ce2af894106fe 0x2b7e6388adf0b95) (w 0x176c66bc11f19ad 0x339e0688ce699eb 0x1ad436284d319e1 0x33e622784c499ef))) (q (q (w 0x269a67dc2270b99 0x16342b749a783a2 0x33f6359819109a2 0x177a67fc4810a89) (w 0x1dd2680c07300da 0x102c6794d039916 0x124c0938a8699e7 0x34161578cb2950f)) (q (w 0x135c5b24d078fa2 0x261c02b899296cb 0xabc6664d098a8a 0x31f42924ccd8fe6) (w 0x32bc1db83151996 0x1f940c8880f0e3a 0x12843ac8795100e 0x5a44ab8493100a)))) (q (q (q (w 0x332a685c2af1026 0x203c38e83b719c6 0x124c40284a10eb2 0x255c13a8d0b198a) (w 0x1f44157881302d2 0x32bc0c849579a0e 0x1f944ab8ccc998b 0x204c0b48795100e)) (q (w 0x32dc44349578fa2 0x1b9c2f18cb5089e 0x1f9415786f510fa 0x1f440b48795100e) (w 0x255c5ba88111026 0x255e4098d0704ea 0x23f609388fd150d 0xb9c3cb83db14c5))) (q (q (w 0x153c2a6851f0a3a 0x298e404855f0ac2 0x2a1e2cb8bdd0b79 0x115e30d869708ad) (w 0xccc37988e31265 0x14742a38a450b9e 0x1c741db8c990abe 0xabc0b48493168a)) (q (w 0x2d6428e85c08d2f 0xedc38e493398fa 0x25e263ec90d14c6 0x44c26c855f13ba) (w 0x2b7c14a8ce10a8e 0x192436389150d52 0x195432b865b03f2 0xabc40482cb1196))))) (q (q (q (q (w 0x20340e88697100a 0x1b1e2cb8b928caf 0x3264520851d05ce 0x13bc26c871d076e) (w 0x31f432b826719da 0x1f444048697100a 0x195e407877512ae 0x17341fc80a30415)) (q (w 0x248c48a829308ee 0x49c459860b11d2 0x2224578420b8926 0x16f421d840b0996) (w 0x165c1ed858104a6 0xe9c1dc83bb05ce 0x20144048a630e3a 0x195c3f980790416))) (q (q (w 0x255c2d185650eea 0x24341208169055e 0x2543ba420b8fa2 0x2c7a04ac7d1055e) (w 0x195e2af85610aa6 0x195c34bc3b918d1 0x293c3cb8a871113 0x25467684ef09b2)) (q (w 0x24344ab880911be 0x256407820b0e3a 0x252105c1d10521 0x2dca04ac90d058a) (w 0x298e14a8291013e 0xd0417683ab0721 0x242a1c8c6790cd6 0x1f44157816904ce)))) (q (q (q (w 0xedc66d89328cf3 0xbcc1cb49338fa2 0x5341c8833317a6 0x1fcc03c81650246) (w 0x127424c88051266 0x2c5c38e848d0926 0x1bcc309867f0d3e 0x13bc43e85d110ee)) (q (w 0x1f94407867919da 0xabc0b48795100e 0x14a43ba89570fa2 0x1234199814c9267) (w 0x1b2458b82950a6a 0x174451286f30bd6 0x19e467684cf10fa 0x20444ab82af02d2))) (q (q (w 0x1f4440681d1012a 0x243204ac7751266 0x235204ac095058a 0x298c165414d81c6) (w 0x24ce19285068cf3 0x133c51286c90a69 0x21ec00f8cd692af 0x17a403c81f702ca)) (q (w 0x2a1e38288f110ee 0x178c56fc6c519e1 0x13d418c85ac95e3 0x2c7e5aa855e962f) (w 0x6425aac0791165 0x85c5a14b939a02 0x22c6458855a9687 0x1d42634c5890ec9)))))))) (q (q (q (q (q (q (q (w 0x286c3de4c7d84de 0x250e4a1820c9997 0xcfa666c4931041 0x17fc0974cdb8092) (w 0xda42e7412f8bb2 0x17fe13481910cd2 0x3386236851f0f8d 0x338e16682d10849)) (q (w 0x250e0c2809f1285 0x150a676c04d02b5 0xae43ab45518aa2 0x342e17889809a0f) (w 0x4ba686c2690bb5 0x317a687c06f00ea 0x15ec0d14d118a6e 0x7ac62f4d138af2))) (q (q (w 0x11041d58a009a2b 0x76c2a84a0185d6 0x345e0358a048aa3 0x21ec33f841d0729) (w 0x2a2a68cc877110e 0xedc6324d1b8926 0x23b6476876c9a3b 0x28ce4b78a330e69)) (q (w 0x1cba68fc799025d 0x348620b8c8b019e 0x32a2691c1db186d 0x3c6404d25819a) (w 0x349e14085bc9903 0x106e34f841b08ed 0x21e25afcb5f0a7d 0x106e44288770836)))) (q (q (q (w 0x21e434984730841 0x1c52239c877110a 0xb2c694c72b04de 0x242e137890a9a57) (w 0x34b63c080791409 0x302697c4930e3d 0xae43b140c18826 0x34ce02381d69a63)) (q (w 0x126e24f849b0cd5 0x127e3b6890b0f09 0x21e220dc1270835 0x192a485cbdb185a) (w 0xc5c5644d3583f2 0x17a40f988b29a6f 0x49c1578877145e 0x139427085ac9a73))) (q (q (w 0x34f628985c09a77 0x34fe40280db0f79 0x1b3a6a0c5e917e9 0x327a6a1c5c906d2) (w 0xd8423c48fb91f6 0x124451289191246 0x1f40dc8c409a8b 0xb2a620c03701d6)) (q (w 0x32c465a4d479a62 0x352e09387b49a93 0x353609c81350c8d 0x353e41084930835) (w 0x34024b8c9711081 0xd8466d4d51813e 0x3862f880e099b7 0x176c0b2828d150d))))) (q (q (q (q (w 0xaac03c8a290bd2 0x176c31081b0851b 0x18b631682508be3 0x7ba543c22d0b95) (w 0x19603281db0a9e 0x1a2a6a9c4cd09f5 0xeac67c40e381c6 0x11e41e2847699f3)) (q (w 0xa042cc85bc878b 0x2bce0d58af29aab 0x177a6abc2f109f5 0xaec3cb4d598086) (w 0x31f663e87669ab7 0x35763dc826f1005 0x357e22083ab110d 0x358610183c70ae5))) (q (q (w 0x20543cc87e71119 0x20a43f6888c9ac7 0x7ac61f4d658f52 0x4ac2ef4d678ab6) (w 0xf0c33041298252 0xa5e0e882968257 0x14126b4c1ab1561 0x1e3c6724d6b8376)) (q (w 0x1e1408c894a9adb 0x20f26b7c7e10ece 0x1dba6b8c7dd03a2 0xf426b9c7cf00f2) (w 0x33423943d18d0e 0x2ecc6b64473888a 0x2c3cd4d6d8022 0x20da008c011001e)))) (q (q (q (w 0x114c4014d7585e2 0x205c0084d778e76 0x205e22987e08023 0x35e65e481e91585) (w 0x1d9a40bc8170e6d 0x12843ab4d7b8942 0x35fe25087629afb 0x1b426c0c34f1425)) (q (w 0x2f745154d839376 0x205c5038c489b0b 0x361e5d284369893 0x1c5a6c4c379094d) (w 0x362e0b1871f024e 0x63a6c6c2e108dd 0x21026c7c0f301f2 0x4e42424d6f9ade))) (q (q (w 0x20c401f8766890b 0x36463f087f10f62 0x361a6c9c9eb1085 0x20826c3c3051862) (w 0x12342498d7b18b6 0x2d861a98b609b2b 0x29dc57d8ccf11dd 0x2d5c5d28899053a)) (q (w 0x141427783051862 0x7dc0238164853b 0x2bee2778d869133 0x17442f486311131) (w 0x211244cc06d10ee 0xc1421b4ba59b26 0x361e0ef8544999f 0x2ffe007800b17fd)))))) (q (q (q (q (q (w 0x1e46b981270fe9 0x11ba6c9c16702c6 0x365e2198439064a 0x22826ccc3051141) (w 0x46c3e94d9b80d6 0x7e46c84d9d8ea6 0x368601981be9b3f 0x368e3f089a71081)) (q (w 0x3696503885f0eb5 0x203a6d3c18b0a89 0x1f426d4c747088a 0x1f826d5c737088a) (w 0x24dc64d4c8f991e 0x1e9a6d6c3e1027e 0x72c5d447a786e6 0xcbe274832e9753))) (q (q (w 0x2692690c2411a41 0x12d450349a5897a 0x2de625e8b78940f 0x273250cc4b31431) (w 0x138c36742df85be 0x6960c381a48d9f 0x34922a5c4e30a95 0x1f9c68f44bd897a)) (q (w 0x12d625a88d6939b 0x195a46bc18512b1 0x68444446578342 0x13062608bda8343) (w 0x22c225fc4bf16cd 0x12bc47e48899636 0x23f62598cf89163 0x319a032c2bd00c9)))) (q (q (q (w 0xcac16f49598972 0x69627281a485bf 0x346a5b3cb1b19e5 0x12e41e244af895e) (w 0xe462598390878b 0x32021dec2dd0779 0x1b5c54641e983d2 0x31ec3be44b39246)) (q (w 0x120c10b8c608973 0x1f92546c585090e 0x110c3e84bdb99c6 0x319e6c887848fa3) (w 0x31a25cbc005172d 0x31a62e785cb0942 0xa7263dca270ea5 0x2d5c60b8afb038e))) (q (q (w 0x2aae21d8aaa853b 0xf8454689db1455 0x18e0318384951b 0x2d063cb84431681) (w 0x203a640c06b1309 0x1f82679c8450886 0x32143bb4cf98fa2 0x62c5974d1b9922)) (q (w 0x16042068d96965f 0xf945c0821701e6 0x2476079891c9a3f 0x1eca0aac1550121) (w 0x221c1b384990b26 0x9dc442888f10fe 0x1ea43f688370e8e 0x1d1c1578a6a9a4b))))) (q (q (q (q (w 0x10442c04d918fba 0x217642e8d249b5f 0x1434692ccc51109 0x20dc60f8db18b5a) (w 0x34ec13a87a90fda 0x2e9643e86e7174a 0x15c44bd81ff1989 0x1f7460f8843055e)) (q (w 0xf043d487ed1052 0x113c04a80ef0866 0x1b5c5d2843b0886 0x217443e8a250de6) (w 0xabc3ef4ba58582 0x307e2d485890596 0xd546d9c13916d1 0x298c35783151ae2))) (q (q (w 0x1d8c40e8b331a4a 0x286c5a882cb091a 0x1ea42b28885144e 0xabc41588290fda) (w 0x17442f5887d0caa 0x2e9416082410fba 0x36de0ba87269b6b 0x164c2e783651ac9)) (q (w 0x27c443e84af0de6 0x1f74157844f0896 0xf041f0881d0926 0x110c04a80ef0866) (w 0xb045d28db50876 0x3bc0a6436590ba 0x38e07380e2829b 0x12241e0848d1495)))) (q (q (q (w 0x1ec5bf40e78916 0x110c219809490bb 0x5343994a4b8876 0x5d43a34ba58152) (w 0x3bc624872e9acb 0x217c6254c498186 0x30c077872f102e 0x30c43c88929b6b)) (q (w 0x36e60bb87269127 0x35660c880191ab1 0xb2a1b2c3651089 0x2aac23b4a87950e) (w 0x2aae43b869f110a 0x15ca6ddc8790186 0x14a6dec185030e 0x2d446d8405380b6))) (q (q (w 0x195438188650b12 0x110c50d4db190fa 0x36d607b8db49b7f 0xb8438983a70dfd) (w 0x28b43c546ff85ba 0x2232389c183030a 0x19545a889f1066e 0xd84446433790fa)) (q (w 0x124c5a889f11232 0x113c225887d0caa 0x36d452583c11b83 0x17a450d845319f2) (w 0x1f543e6878b10ee 0x1de43b48dc09b87 0x49c4f882cf058a 0x36d45258aab0782))))))) (q (q (q (q (q (q (w 0x114c24988770bd2 0x370c50d8443012a 0x63453f4aab8582 0x33126e1c18f032e) (w 0x36c45a886f5089e 0x371643e8655055e 0x20643cc88150fce 0x2aac6e3c81f0fa6)) (q (w 0x19dc69b4dc98582 0x12645a881911a4a 0x19542218887110a 0x349643b869310fa) (w 0x1ecc6b1831709f1 0x298c0f887990fce 0xabc5a884990596 0x1ae443e8655102a))) (q (q (w 0xd9c2e885eb0e06 0x15941208885110e 0x32bc2e64d379032 0x2d4416581910b52) (w 0x21f43798655055e 0x1f9c69b8dcb889e 0x37243e98799102a 0x1aaa555c2c11556)) (q (w 0x1a840bf86531b62 0xb742924d378d0a 0xfb644383a707da 0x9dc53585c7111d) (w 0x149643e8655110a 0x1d2439c87311b89 0x3bc29287370e86 0x149643e86e71a76)))) (q (q (q (w 0x14942b084e912ed 0x341a583ed07aa 0x221c1d383651556 0x6146d843ed8582) (w 0x2d44662452592d2 0x1eb469247398f42 0xb3418b87390a4a 0x221c4428095083e)) (q (w 0x1b6443b86930caa 0x21f43738d3b0e06 0x25dc1f18d3692ef 0x121c24483c107da) (w 0xb042388885091a 0x149440043ed9556 0xb3418b873905e2 0x12241e0834f083e))) (q (q (w 0x1b642468d3b090e 0x221c32a86e70d26 0x21f443b8703110a 0xd5469b4525812a) (w 0x2874243848907c6 0x2aac16083ed0a4a 0x1f7c61087da87db 0x307c2e682af0fb2)) (q (w 0x133c6e287da8a4b 0x15b40c282d309be 0x1eb46e5497792d2 0x29ae3ef882d0fde) (w 0x25dc16984df0e71 0x307c2928a6b0ada 0x21f43798655089e 0x205a292c7030db2))))) (q (q (q (q (w 0x123407786f5055e 0x14941e084871496 0x25de221809514d6 0x122c07783550e65) (w 0x25448e84531496 0x1722399c43b0886 0x12343798655183e 0x21f429f84890a8e)) (q (w 0x194c6e286aa94d7 0x1a843c6868502fe 0x307c1aa8a6a983f 0x110c04a891d12ee) (w 0xb0426d83ed0876 0x5dc38d43ed9556 0x29ae49e81be92ef 0xb3404a82f10e71))) (q (q (w 0xb343c88d248e73 0xd440bf8d24983f 0xb3418b8739183e 0x1b9c3498d3b083e) (w 0x21dc44288870caa 0x254221847110fa 0xf041f383e10582 0xfb42b284870912)) (q (w 0x128c515417f9556 0x1ccc07b8c4909b2 0x17a404a83e10866 0x21dc21d844308a6) (w 0x2aac1f682c1110a 0xe720bfc17f091a 0x36d404a43ed92f2 0x1cce22184531496)))) (q (q (q (w 0x1f9c40c8db1103d 0x21f43738a1b1a76 0xfbc37f8dc6983f 0x17a460f87330162) (w 0xd94160871310ee 0x1bd237fc17f0226 0x1ac435582b90942 0x1ac609d8143028a)) (q (w 0x28bc0e88a270ec1 0x4e4399cc7b055e 0x4d43994c1f8226 0x1ac40898c1f1a6e) (w 0x292c1e085248e67 0x110c22981131126 0x33ac1324525827e 0x6340c4878d0d16))) (q (q (w 0x247429282c5174a 0x10ec2218453012a 0x5fc37f86b10e66 0x88c2a58c688a4b) (w 0xd9c157864b0596 0x221c63d86550de6 0x14a4389887d110a 0x260c0898d37026a)) (q (w 0x62c67f46b189b6 0x2545d2891d1496 0x1ac421d844308a6 0x14941608dc91306) (w 0x992292c4db02fe 0x1752358c26714d6 0x161237fc05900a2 0x3492399c0af0162)))))) (q (q (q (q (q (w 0x307c38986850ca6 0x1a1622184710226 0x252389c48d0905 0x159455582c10d0a) (w 0x2a32342c17f0a4a 0xb144f3818d0272 0x1ccc34283e11802 0x5fc29284d91556)) (q (w 0x223c1d386b08d0b 0x1ce457b46b1910e 0x35f469d84831abe 0x2194480865d091a) (w 0x110c38185d1110a 0x160239ccb6f012a 0x12b40a8841104be 0x153439c83e10906))) (q (q (w 0x4e44c1854309ce 0x370c02c805100ae 0x1a141b2817f0582 0x1ac2342caab0a4a) (w 0x50c2c08a4b0b0e 0x1a1405780a90162 0x2aac292817f06ca 0x1dfc4ac877282ff)) (q (w 0x2172292c77718e6 0x276c2534685876e 0x4ae1e5812a8d63 0x20841608d390fc1) (w 0x1ce60bf82c50f0a 0x15c242ec3b719a5 0x19ac11681ff0786 0x357c532827906c2)))) (q (q (q (w 0x1ec40668b791a32 0x1b6433f88310fe2 0x17a465480790e06 0x7fc52f457190ee) (w 0x1fc44b88da303ee 0x1f842e886311062 0xd546ca86509127 0xa340b2811f1126)) (q (w 0x1cac42e880300f2 0x17a437982c10fc2 0x1ec41b2887710fa 0xb143c288310fe2) (w 0x136c41d86d1007a 0x194639c817f108e 0xa5c23d81f90d21 0xe8426c88410666))) (q (q (w 0x1cac40183b70d0a 0x49c4598b5500d6 0x1a7c2f582c10fc2 0xd9443b85d10bd2) (w 0x208432882c50f0a 0x1caa14bc17f0da2 0x354c2a2469190ba 0x25c40f882f106aa)) (q (w 0x326c5318813039a 0xa3465486170186 0x1ae42f586911006 0x21dc38185d10bd2) (w 0x20cc41887f10f62 0xa5c16087e10aca 0x20ec1b282410ca2 0x5fc36882c50f0a))))) (q (q (q (q (w 0xe744bf855c852f 0x255c63883330a8e 0x20ec4208971099e 0x15761db87e1108e) (w 0x157407983e311e9 0x1b2426d800d1b02 0x2ff404a455d944a 0x185c06181230ae2)) (q (w 0x1e414684c102ca 0x1f84395855d1006 0x90443b85e90582 0x20c43f887b106ca) (w 0x20ec14b82c50f0a 0xa3639c817f108e 0x16822aecd4f1025 0x103c68f85810176))) (q (q (w 0xf940798b81016a 0xb043f082170aba 0xb143c28297051a 0x19fc5bc40bb82fe) (w 0x157641d881310ee 0x15742b8c0f31935 0x1364199834f1006 0x2ec1f385850916)) (q (w 0x1e14419828d042e 0x2ee14b817f058a 0xa361a7899113bd 0x2614509830909b5) (w 0x271a14bc007069e 0x15760048c0d07de 0x15ec28381c904c9 0xabc10541c9982e)))) (q (q (q (w 0x1a4602a83a28ca3 0x1ce610b83e50b09 0x20ce00681451729 0x2bb2449c34b0905) (w 0x156247ac2e106ea 0x2ff24acc4e909d6 0xc9c18849e781e6 0x298e0408b7e9497)) (q (w 0x2e8c49a818f182d 0xf8c4cd4a6b860a 0x224e44989f8951b 0x2aae4fc83550905) (w 0x142257bc3c112d1 0x2de6574830b005e 0x2602419c3511065 0x34846814b7f85d2))) (q (q (w 0x179e17485e6972b 0x27e25d1c1ab1179 0x20da5d2c2e107b6 0x2e425d1c7c71746) (w 0x6545974b9181e2 0x30644244b2f831e 0x2c2e1838b0a97fb 0x1f143a8894b0f69)) (q (w 0x2ca62898b289297 0x322260cc959171d 0xabc4cc48df91be 0xb9a60fc26d1333) (w 0xdec29f482b9056 0x2a0e1698a829843 0x127a1abc37306ad 0x12dc3bf449f82d2)))))))))) (q (q (q (q (q (w 0x11da624c7770ee6 0x217c34d8169024e 0x236615788d898d3 0x3622638cc4b18c5) (w 0x5a443b4c7b877a 0x1cba662c6a91913 0x23660b4878511b2 0x26ba669c2af093d)) (q (w 0xacc4734ceb8242 0x1c5a473c169023a 0x34d45574cff82e6 0x5a469c4aaf82d2) (w 0x328c065885a9a07 0xb74253485b82d2 0x1ebc2534d1985b6 0x31ec0b58433080a))) (q (q (w 0x2aba68fc4a902e6 0x245457c4d25824e 0x5a451288850c2e 0x5a40d589b095f3) (w 0x135c1bf86b09363 0x17ac5d646b195ce 0x129c37d84050822 0x12342a3837f0b9e)) (q (w 0x31ec38781270abe 0x5dc46c4ae7855e 0xeac5ea86e091b3 0x197448a83fb0752) (w 0x28942578a1b1232 0x30ea5d6c1690ba2 0x15842af851f0a9e 0x34de1338b309a6b)))) (q (q (q (w 0x1dcc46c85a31759 0x12a42b2848d0ee2 0x12346928ae7055e 0x298246cc2af1a3e) (w 0x289430b891504ce 0xde43d74a6182d2 0x2be453088208f5f 0x123446c8777055e)) (q (w 0x2a046c448d99a3e 0x147c0084a6193fe 0x9f628f827c95cf 0xa1c3c081711b21) (w 0x174432e8aaf024e 0x12a442282af02d2 0x2072557c8d9091a 0x16f246ccaaf11b2))) (q (q (w 0x19742e685871a6e 0x5a451289150ba2 0x236646c848d055e 0x1cea3b5c0ab0ed5) (w 0x13b44e94aaf82ee 0x22c647488b089db 0x13f42be49d38c16 0x5a45334bad8b72)) (q (w 0x347e5d6842e94cf 0x2872692c1691231 0x23660b488d90876 0x21f250ec43b18c5) (w 0x13a45874d3982d2 0x16120cec4e7033a 0x353e2198a310156 0xc026afc2750bb5))))) (q (q (q (q (w 0x5a4263430181f2 0x1d5c25d87729b13 0x1d8425d877e9b23 0x5a423a8d910672) (w 0x36460b48a248977 0x6ac38a4d959246 0x5a45454da38e46 0x5cc16187169517)) (q (w 0x31526d8c4a911b2 0x25f42af4cad995a 0x22bc45c497d8f5e 0x1c5c4be82a700ba) (w 0x236463d817d010e 0x55c0a9815906ae 0x2f5a0abcdb10952 0x364c0b281910192))) (q (q (w 0xadc26386ad0c26 0x1cdc3f08af9102e 0x1f543e6876f1ae6 0x36ba4bec1690f16) (w 0x31ee3d782e7080a 0x1ebc17384051959 0xb040bb819d18f6 0x12340ab817712fa)) (q (w 0x12a45308d1911b2 0x5dc38f41579b62 0x1234530815718e2 0x5a42468a5b0952) (w 0x14942258cbc82af 0x6763c287791892 0xcdc2ed812107a1 0x112c22782b71b76)))) (q (q (q (w 0x1dcc6ae88850c2e 0x1f8c3c888030ffa 0x5a42b284170fee 0x2894491819c866f) (w 0x34941d483ab110a 0xf0421a419d82d2 0x5a419c84b7072e 0x10d622589ae87a3)) (q (w 0x10cc21b83c10d39 0x1ebc253452582d2 0x55c26c89db0d3b 0x11345ea888c82af) (w 0x1f9c39f888508a2 0x25f60b48799102a 0x59406880d7025d 0x1ddc03c88990982))) (w 0x19542f4897d02e2 0x289443e8877122a 0x1e643f381490356 0x87d82d2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,981883686357368922),(9,80274013634694),(31,30225580726323327115976733),(41,114363102224523),(47,703230943738553392418940682250),(49,71334740861516989502693515),(50,8892389092256384262289),(67,113260302041231),(68,963870386419859607),(74,14362820694),(93,9150620989089882619998),(96,134702188167317),(112,118477903405421912725274630),(113,6752197464743073595422),(115,66196141802112751541870614),(127,1540278906819895321),(128,12618090910408166268998),(138,123615100178952994481725446),(148,122407096840672632358789126),(149,19109680895795185690677187267669344262),(151,1825580289944514897476308764278790),(152,990912328638914717),(166,6752197464743073595478),(168,8412710711340798935190),(170,7674696801314141225096),(171,73451135926196073838338254),(180,95),(182,132505044328590),(191,9150620989088540336222),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,222108060123170),(201,92918531571846),(202,95117554827398),(203,99515601338502),(206,41210814492983769188717764017052573726),(208,1121528812594897041),(209,9187577560622870315190),(210,66528306053219),(216,1324114369164140550),(219,71637378225854510466957447),(221,100066833784966),(222,126456052383911),(223,126455112851590),(224,126456052375686),(225,1121523315976634537),(226,1040418382992457758),(228,330794342172799683370721218246018749218966),(234,13355924648406880313355),(235,1342130966965346314),(240,102266125508746),(241,128654404575370),(244,1067478468093370536),(260,11289668611578937106450),(261,1414189110893436978),(262,11289920815357093109778),(266,8892398125847945208020),(269,837769598330101906),(270,1089971177462849682),(271,1089973376486105234),(277,3166841946426044148032764345845685444191428634),(281,1058466322915647630),(282,4243233078744483151910),(298,9150548930945954291766),(300,9187573055923731357912),(316,9150125523854927757336),(318,1121528812863414441),(326,71032804604059206840533146),(331,73148683042801838890008711),(334,74962330121229603585056975),(338,136353804386393),(364,14794739153262386675778),(367,136905439715529),(370,136904567341208),(378,12027664488512367419398),(379,12027736546106405347334),(382,1085481323139809415),(384,972895730502393991),(385,117657945710681),(406,136903225057464),(407,1094502817254269082),(411,41210997074287005165171593389793828942),(415,262473514573395310948597170186),(416,12175328519691929477130),(427,1053963823470985419),(434,9150666050926625734750),(437,1666466566462398514),(449,1062978719843827884),(452,152227352245898735853383168924944594676844371489284072748893200456),(456,555396320233986056471557229193251877568522),(478,117112015798416),(482,57491443542417847953778846112267059206),(486,1777755),(487,12470404365078758055954),(488,6774859662701926515321313128210446),(489,12470512453668838203410),(502,8892357580805170086086),(510,51682952544285),(512,4243174508307478405146),(516,1441238752646594590),(525,3468402267056731807775),(536,68916704763853643288092819),(538,2454453842597238586166346861051922),(543,34458075469069042502090775),(547,9187577560622870315189),(555,2434136767347830231678982132613144),(563,136354006221005),(565,136354006220952),(566,819754099772031030),(569,423388398590615577),(578,8117553796212875042955),(589,15052993575241854238749),(591,1116992773749702686),(596,14832844956),(597,1094495120471548054),(599,7785373756),(600,9187568539678377894089),(601,1032477055856009047308482863186),(602,414375148263784470),(603,481935743771099215),(604,8486430102296889712670),(605,856725236946700818914455806034),(606,1288077327485624345),(607,1012721393541574235948121825294),(608,5301854230),(616,194620672491619),(617,194621209395299),(618,16242262243),(620,15705358563),(621,16242229475),(622,1288077325875011610),(630,9187577558973267247304),(640,124807925784691),(642,9150666051479267508390),(647,197919140266056),(648,197920146923592),(653,711652312129151006),(656,1085494518957547689),(657,1080992019110232232),(658,534855082268526168386226962446),(659,1117024664621220008),(677,490950638600355874),(680,1058458625931436205),(682,130307833036972),(683,131957301805228),(686,8929206034605582499975),(696,73450656243292862095245459),(705,1121528813870399654),(714,13724918087124272185396),(719,134706416476340),(720,136355885252788),(744,3539038),(745,14351864145614343323654),(746,8486466158039661658246),(747,14499438098204019736582),(748,14647012050793696149510),(749,213311967100962),(750,34458075469069042502090770),(751,14942159955973048975366),(752,15089733908562725388294),(753,224856839192610),(754,3449143),(755,7342272572326255452182),(756,3514655),(757,3547451),(758,32644465531862044113453116),(760,30831297992210755663183878),(761,3318039),(763,3449113),(764,3514649),(765,3547417),(766,3186971),(767,517245814935963457858698799387290901078050),(768,3318043),(769,8356652368420498398775396960296989),(770,3416349),(771,3514653),(772,157787167096892),(776,1121530462063755417),(777,3547423),(778,3874275677621411282978),(779,4026990623),(780,220458792681506),(781,14499591248083033849922),(782,3187043),(783,990912324880752787),(784,3186983),(787,3186987),(789,3383599),(790,2029367051181713702926),(791,134704335896755),(792,3547439),(793,3186995),(796,3350835),(797,3383607),(799,7674777888648294695046),(802,3547447),(803,927821796849270862),(804,3383611),(805,423371354281492506),(806,16174096465),(807,51683154067485),(808,172630506692658),(809,80273610948675),(811,1121528812595183789),(814,3547457),(815,3187015),(816,2028448957264014187361744988487686),(817,14647165200672710262850),(818,3285347),(819,3285329),(820,14942313105852063088706),(821,15052993570294320398402),(822,3318091),(824,19109802627393729415829663466943692834),(825,1103511116020621519),(827,3318099),(828,792376530025791166083477454890),(829,3383631),(830,2744414),(831,3514703),(834,1085496716705276043),(835,3187027),(837,711649014735487006),(839,3383639),(840,936862535571259531),(841,3514711),(843,1085492868750647441),(844,109412682498185),(845,2842911),(846,132505983992020),(847,3514715),(848,1035908187906162790),(852,3514721),(853,1089951383434608754),(855,131951194357894),(856,8966176092743700005070),(859,3383655),(860,3449191),(861,11585073225236054728730),(862,1040445877024710791),(867,1121529913046425813),(868,3416427),(869,32342381650910976496230442),(870,1085494518957547718),(871,4021867635813772755010),(872,1116972981198831736),(873,1085495068109471917),(874,3383667),(875,3416435),(876,3449203),(877,3039585),(880,297140974714950986839901093940),(881,15053083660431359901748),(882,1053922586415644778),(884,4464634535077707710520),(885,1090000867430719627),(886,963883580156223566),(887,396364600662482975),(888,27506272499040244306853919),(890,544998783139414076),(891,8597218685024632193230),(894,6107562015),(895,8486466158036507517062),(896,63778922938460),(897,3440734),(898,3473502),(899,4243215057748501389391),(900,1089954680358510679),(905,120410617757789),(921,133605830647955),(924,1094498968694874259),(935,1414180314733232157),(949,102266997989527),(957,1094503367748239538),(964,819735405792378934),(966,837749804301860922),(967,1026919683100868776),(969,68916852369334729495330955),(971,963869287847886934),(973,981864992377716826),(974,175925820325917),(975,127008760782983),(977,1441218405171699737),(979,128657693171867),(981,9003105606939157643476),(983,16175046861),(985,299613227610234533880162320418),(1000,963872582959571002),(1020,927840490828922958),(1035,1116994972370542650),(1042,1035926881885814886),(1045,131955624083656),(1049,8929210537655454359691),(1060,1094495120471548102),(1061,1504246261309063238),(1062,196819561537603),(1063,196819561537571),(1064,125359158403281),(1065,113813011112078),(1066,2941249),(1067,3383583),(1068,2629919),(1069,270246216292581401),(1070,1085487920612253835),(1071,1288079525166702614),(1072,1058459725644046478),(1073,2941215),(1074,3449209),(1075,3088705),(1076,1445722008624889912),(1077,1094503917638443206),(1078,1026940026482163865),(1079,833265998702641303),(1080,4464634535077439209528),(1081,193519952723999),(1082,2892063),(1083,3506270),(1084,51679127093270),(1085,51679127060494),(1086,4421954037901634223180485184929847),(1087,544992735825428536),(1088,3088695),(1089,3247018814123008016409),(1090,6308986968),(1091,6308954192),(1092,1121528813937164460),(1093,16309330098),(1094,30226244885683271100694562),(1095,544999332895195192),(1096,3481959),(1097,8634067138824709456011),(1098,1855549574715605048),(1099,1058466873409683663),(1101,1094495670428688586),(1102,972895730972352647),(1103,1026940026280878283),(1104,8412692695292820635790),(1105,1026937277300465809),(1106,8412670174545636294795),(1107,131956026343517),(1108,2482463),(1109,131951864815675),(1110,114363101986887),(1111,1040450275608043655),(1112,15385678982215023157279),(1113,1288079525166702606),(1114,13651113095330338922551),(1115,932354533937168470),(1116,1094477525801844870),(1117,4206308038458818846738),(1118,1396182408629731366),(1119,1094498968695120058),(1120,118211527385238),(1121,72846267160992591470190726),(1122,1288059732078305294),(1123,837771247731761298),(1124,2629947),(1125,32439351525418),(1126,8523422700980246069390),(1127,1121523864993988761),(1128,4464630031478080340028),(1129,486440442171711517),(1130,963850593868234838),(1131,30225580726326077035724806),(1132,8966113035201688485947),(1133,3481935),(1134,1058472916629209118),(1135,9187564044875917443254),(1136,707150362641645626),(1137,3383643),(1138,2892123),(1139,3394610777814538207261),(1140,3416379),(1141,2580767),(1142,927841589400092687),(1143,1040449725382910154),(1144,3481903),(1145,119311374590104),(1146,8929291605748087439565),(1147,445884951620042758),(1148,544998782736498744),(1149,11843201539279130247199),(1150,1585333595462557769),(1151,1292563883072208918),(1152,3449175),(1153,2810143),(1154,3247018808625449869326),(1155,1080992019110232231),(1156,932325396946477086),(1157,62266542610603331790561302),(1158,117660227911766),(1159,1117010367546572857),(1160,1117010367546597430),(1161,2892119),(1162,3416445),(1163,14315123807345938333762),(1164,6308986960),(1165,108208048433055081740124230),(1166,986407080079843475),(1167,1094504467595583658),(1168,2892111),(1169,3416411),(1170,2744607),(1171,1121524414682021974),(1172,990912328639307915),(1173,8486484121853924925523),(1174,1085481323207401670),(1175,8633787858466026315806),(1176,1121523865061097589),(1177,1044962121707233446),(1178,972895730300936330),(1179,16309330130),(1180,972895731307430035),(1181,118211795427475),(1182,132505111175335),(1183,16711983288),(1184,16175014089),(1185,282270278373146871828672757766),(1186,129206173802669),(1187,1121528814205788361),(1188,1040445877024571527),(1189,94909310753744483003056154),(1190,63777848918072),(1191,7785087005),(1192,1035947773277192231),(1193,12617969311018801094687),(1194,113812742193233),(1195,4243233078744483184682),(1196,16175112400),(1197,30225580694789332557447174),(1198,32342455320772237928316934),(1199,12618090910408166268950),(1200,1116979576859156510),(1201,1360145915297710094),(1202,1630414672786972770),(1203,936862532081139847),(1204,1666398390298755122),(1205,1630362445917470759),(1206,121510196510876),(1207,136349642858551),(1208,1117021362931564587),(1209,12765628834200219279389),(1210,1040450275608436886),(1211,113260235006030),(1212,1085492868750647503),(1213,1711434386572542012),(1215,1049465171377447046),(1216,1612345298024710199),(1217,129207784136843),(1218,1058466322848465038),(1219,129207784038539),(1220,1121529364297220297),(1221,129207784546474),(1222,8634058129426230091926),(1223,98416425255046),(1224,8412701700842472407194),(1225,8412701699742960402574),(1226,13651108582383788974135),(1227,986406529451647123),(1228,517946396499173398),(1229,990912328639144083),(1230,968388282986668167),(1231,3481963),(1232,1103514963975757970),(1233,113260302041103),(1234,12322888959833724805134),(1235,481936841202163762),(1236,1396172513092231218),(1237,1044962121573064870),(1238,51681006338090),(1240,56628540162062),(1241,1058466323049865370),(1242,972895730905194646),(1243,1094495120404332698),(1244,1040449725315760270),(1245,114363102093451),(1246,120406858768467),(1247,8412710711340798976150),(1248,1085485721589465289),(1249,118211594494102),(1250,120410617782426),(1251,968389382498336903),(1252,12618090908207934595091),(1253,1026942225236975816),(1254,539769060099315557196938428422),(1255,1414163272303001639),(1256,8080610766820489085070),(1257,10589525523050539737119),(1258,1121529363693240532),(1259,1042418959786412277014991396902),(1260,990912329109119178),(1261,133605831188693),(1262,1094498968963555482),(1263,1058466322915647686),(1264,136905573990569),(1265,995408227322675336),(1266,1288077324264357913),(1267,69521315270132644193656966),(1268,11437373169657520209951),(1269,544998783139381304),(1270,423388948615282714),(1271,172627285393434),(1272,6107578442),(1273,2028466290842674116885172300431366),(1274,127007620407462),(1275,1099011915513651410),(1276,8634067138824709456076),(1277,837768498281513018),(1278,21475295261),(1279,136905372786896),(1280,47834058006550),(1281,16174940265),(1282,1288077325875011598),(1283,1288061931101593622),(1284,564565645462391544464620978314),(1285,1040449725517127830),(1286,190221619118106),(1287,3468402267056799105098),(1288,287236849347507371761057022026),(1289,1058470170803519626),(1290,396360752975921222),(1291,1085494518957400233),(1292,193522167308361),(1293,745560),(1294,1777756),(1295,423388396711567382),(1296,1414162721943052317),(1297,522469239996219452),(1298,3407966),(1299,6308954141),(1300,3506207),(1301,1117026313418997970),(1302,423370803921633306),(1303,423371354281426970),(1304,8966135548799832473746),(1305,136351656902713),(1306,423369154989801494),(1307,118761685926023),(1308,9187577554574280941721),(1309,114363102478471),(1310,1121530462130856089),(1311,968389382498762887),(1312,8486488679886492393677),(1313,8486475169637500305608),(1314,8486466158589753508040),(1315,133605831123122),(1316,48384350765126),(1317,1049465170840576134),(1318,1121523315976364201),(1319,1121529913046130869),(1320,73450914556265487358607560),(1321,8560329705974331457736),(1322,1040455772629557383),(1323,1121530463808970968),(1324,936862535235461255),(1325,14563393628),(1326,8671005660219488985293),(1327,31133529501157608485175306),(1329,1058460275534192779),(1330,1012721393541574235948121702410),(1331,1810512),(1332,31243321878943707634555287773012210295862385197087),(1333,8523368657784717525126),(1334,4464634540575400067152),(1335,891425031574011810672575840326),(1336,1121530461929537689),(1337,986403780672577675),(1338,8707921672962785788108),(1339,1040450275608510671),(1340,1121528814205984976),(1341,2914918868503522131982),(1342,8634058125577939419334),(1343,1117026313418735794),(1344,9187573055923462799573),(1345,32040297801453765893636102),(1346,12507189738243388162054),(1347,1711543787509481525),(1348,1040449725516931207),(1349,7785381948),(1350,990912328974688403),(1351,14631010397),(1352,579425459663930110651060027592),(1353,14020043460559512240179),(1354,1080993118353596618),(1355,118211594018951),(1356,1080993118353457354),(1357,837756402579759239),(1358,36271648855100501573304386),(1359,8670960626971927077021),(1360,990912328102273183),(1361,114363101405199),(1362,2068998919981883390543564107759622),(1363,8855495625552529318092),(1364,1288114711418036255),(1365,8117553796213143863435),(1366,14020966784803711713339),(1367,927827844632526872),(1368,13208386729564038815782),(1369,972895731106177177),(1370,1666456664415027250),(1371,8929206035155875692742),(1372,1085494518957662409),(1373,8966203116541158547657),(1374,132506990485703),(1375,16175169737),(1376,74962366992199753001500882),(1377,1094504467595583690),(1378,12322848430735546228806),(1379,67963555842068352477073370509482319890),(1380,6937420966373282454330931436748870),(1381,113652309244507546731610184),(1382,1378133375638200343),(1383,62476170260686008290953803965177364546),(1384,916177787583101432530488442964),(1385,1085496717980950733),(1386,8670996655768945770638),(1387,198468560125986),(1388,8892371093253520957623),(1389,8966104026352293486731),(1390,1058466873409495179),(1391,15054155518791203438630),(1392,127008761258150),(1393,136355885252797),(1394,193520355442717),(1395,75264524651112766155096154),(1396,1040450275608019079),(1397,63475173277808086433841299),(1398,8929215044004330766538),(1399,208914994790459),(1400,886401339703400408729478545442),(1401,13208337187767973437495),(1402,16174129233),(1403,1666447868724928562),(1404,66526627987487),(1405,74962256293718162583183510),(1406,132506655072457),(1407,118761684885527),(1408,1121528814205984849),(1409,120960977158219),(1410,1414224295265525810),(1411,1026942225773822109),(1412,9187564043217454989372),(1413,972895730904850567),(1414,1121528813870399704),(1415,1044962122311057576),(1416,1121530462130610327),(1417,1121523315238314134),(1418,136901546647641),(1419,931039112868096016611281748041),(1420,1085496718383489169),(1421,1974501),(1422,1085496717980852429),(1423,8892389114798990295240),(1424,1121521666105204940),(1425,8670987640872774353051),(1426,1121523315976560841),(1427,1040450275608289415),(1428,75264524642109967430238414),(1429,1121521666105114777),(1430,75264561580636860640370904),(1431,1080993112984207494),(1432,21475319864),(1433,1094495670428213395),(1434,968374535803076759),(1435,828762947891413043),(1436,522480785271013458),(1437,1612416766616059942),(1438,108208048433055081739894822),(1439,1121529912375042229),(1440,9150548929847785488473),(1441,1094498968963309715),(1442,9187564043217454989371),(1443,12416606363),(1444,10551960978765486702617),(1445,130306826453197),(1446,70730204160228680669446282),(1447,1121529911972421813),(1448,21475827765),(1449,195170025242658),(1450,1288079526509109279),(1451,1044962122311327951),(1452,8486479672687237652682),(1453,1058466323519676623),(1454,8929215044004330725581),(1455,71335294353922738880110792),(1456,1058459725174284427),(1457,1103507267192979656),(1458,73450914551752541345202310),(1459,132505983983824),(1460,8412701696994047139994),(1461,1666395090622799925),(1462,6937391252185562137352696987500616),(1463,8671005660219421343883),(1464,1058470171206344843),(1465,4206308040108220506130),(1466,1089988765688963158),(1467,100066833784975),(1468,1040455773233799303),(1469,14160715850),(1470,63140763971218915807341201539184787522),(1471,1612398074918617143),(1472,1094493471136735379),(1473,1121529913046376658),(1474,1121529913046393045),(1475,1094495119531794579),(1476,9187564043225576104141),(1477,1058460275534569670),(1478,136905372598473),(1479,9187564041576107335884),(1480,1094493471136538771),(1481,30225580694789333429927951),(1482,7896026205551489114135),(1483,1338782651207984607975840436797446),(1484,108207753123015370616922210),(1485,544759813907237043329574289551),(1486,1044962120432017543),(1487,1044962121035997319),(1488,1089990971155439762),(1489,11438062316066542919730),(1490,8966171583096624423118),(1491,1121523315305160857),(1492,128103306305670),(1493,1067478470241165512),(1494,75264635376620353927921863),(1495,1067467474789310662),(1496,13651113095330339184727),(1497,124806650757288),(1498,8966090515553747280019),(1499,1950089428668301334),(1500,72846340947973834312122568),(1501,9187582063123053093072),(1502,9187582063672540201140),(1503,614091710584585833374241325254),(1504,116009685147786),(1505,972895730904776839),(1506,9150404803113427607606),(1507,8120918041),(1508,1094503917571096746),(1509,579421832554398342737652990090),(1510,1711427238203187229),(1511,8412683685340961161351),(1512,1089954680828477532),(1513,123615100291544634567647238),(1514,208928684867637),(1515,122407096840658888262115334),(1516,175925820301337),(1517,1540348726613663766),(1518,133605831155925),(1519,1094503917571219669),(1520,981904030141407378),(1521,1058460825156141226),(1522,8892393620048891740359),(1523,188572150399007),(1524,120960977551507),(1525,8486470663288824971398),(1526,601709892008019875145216278732),(1527,601707171482019217629267410998),(1528,1121529913046163637),(1529,62871780391747587306209334),(1530,1288079523287638030),(1531,8523422699330979070151),(1532,932331993881960478),(1533,941366132178296862),(1534,601708682971479263127449272524),(1535,1026919682631073959),(1536,1094498968963571890),(1537,1094498968963571893),(1538,73450582456316567458594962),(1539,1040455772025569414),(1540,1067467474789310606),(1541,229),(1542,968391031765778567),(1543,1630427866859126826),(1544,1040455773166289031),(1545,131957301944492),(1546,8412701704141543784598),(1547,1040455773166624934),(1548,9187564032779745878220),(1549,8523413693780991590534),(1550,1058470171944542378),(1551,517946396431818774),(1552,1058470171273437386),(1553,1089992620221554834),(1554,129206173646957),(1555,1116992770998689846),(1556,1878064824006098994),(1557,968387729405624455),(1558,7600896314770914394139),(1559,11437499272096421175334),(1560,125908511481958),(1561,1080966175754780699),(1562,8412692696942356586638),(1563,1085496717980573866),(1564,132505111470283),(1565,810742502202261534),(1566,130307833077932),(1567,132506856521900),(1568,8523328107792261324935),(1569,1099011914909573335),(1570,1094503917571063974),(1571,1094503917638443174),(1573,1117012564556595289),(1574,73450730012249808406995078),(1575,8634062630277010899082),(1576,1089984367642452046),(1577,8486321992267675230262),(1578,65289927304997658451706002),(1579,1094495120471548039),(1580,1085496716369961130),(1581,1058466873409249419),(1582,1012654900665982928595003260938),(1583,136905372827879),(1584,7490215850328657715346),(1585,753752),(1586,136905372598441),(1587,9150422816962517073970),(1588,3394610782212584628246),(1589,990912328639144093),(1590,4908912642396202648349303235002568),(1591,990912328102273181),(1593,119857371389982),(1594,1094503917571219657),(1595,1058466323049701515),(1596,111833718681875605451677746),(1598,1116992773615460380),(1599,1094495120404078731),(1600,1058466322848464911),(1601,1035941176207327271),(1602,981870484633411611),(1603,86446239585475346231975950),(1604,428),(1605,963870386016215063),(1606,1053944579600334891),(1607,1116994972370567226),(1608,711654509138894875),(1609,6862891406993494630427),(1610,7896044219949998620695),(1611,8486186851288941322263),(1612,132506722099345),(1613,8966144560948835467414),(1614,1094495120404390089),(1615,11437373169657520111647),(1616,7969961829223145488518),(1617,175925887426585),(1618,11437247068317056942099),(1619,968367938397724810),(1620,1288081175776321558),(1621,837769598330101899),(1623,1824012830908153922),(1624,224856839266338),(1625,491576),(1626,1837523629790265410),(1627,13872496542762075299913),(1628,15089981642828732096546),(1629,963885782534955094),(1631,1666447868389384290),(1632,114363102445583),(1633,1040445877024596103),(1634,353),(1635,1914089222441812010),(1636,1058466873409659027),(1637,119858981961782),(1638,136354072559709),(1639,1040450275608486038),(1640,1058466322915647623),(1641,1116992773749694494),(1642,12470512453119216607250),(1643,117570471193471488694116358),(1644,1121530463808970936),(1645,262473514573408822846990909467),(1646,1085496716705767594),(1647,1085496717511073962),(1648,9187527987488173162550),(1649,1540282755446235158),(1650,8966135553199758000274),(1651,117570471175457090184601610),(1652,1121528813869506649),(1653,18943527406226498510409414831570673691),(1654,66497856824778177679360139),(1655,1612416773058781222),(1656,13283268087715086483494),(1657,136355549724761),(1658,247607957310049702933336121350),(1659,123323642009943586420613158),(1660,1117010367815032890),(1661,1711418439962632243),(1662,8195009592078595304595242908794914),(1663,102265252978746),(1664,14942159955973921456143),(1665,6107389983),(1666,483384),(1667,113260167282749),(1668,71032804635591001771688075),(1669,13208332681419566997559),(1670,1747451634826797090),(1671,14955417426364607916704153666395979791),(1672,9187564045425673265355),(1673,9187573052623585460403),(1674,1121528813870096557),(1675,1288108114348269599),(1676,14832845001),(1677,981871590654828571),(1678,1121528812259319953),(1679,75264635376620353927962834),(1680,711652309847171095),(1681,1085496717980688557),(1682,753744),(1683,1121530462130839705),(1684,136351656837177),(1685,1441288232415395900),(1686,10552618560939690156087),(1687,14630912093),(1688,16107405373),(1689,1342130966965346331),(1690,75264524660114467851583518),(1691,21476352059),(1692,413),(1693,206716307021912),(1694,1121528813870317752),(1695,8043744286519219970071),(1696,1932094270001618958),(1697,7707602883516972952303497768403010),(1698,51683154042906),(1699,175937967849528),(1700,3689767689094104064034),(1701,6863008500583537827867),(1702,8080601732130087682126),(1703,73450582442805770187129014),(1704,122406174435901208373977103),(1705,1612413468081176614),(1706,1121529912375025817),(1707,13208332681419566997542),(1708,247607957051754753504219119631),(1709,64684505060910222651138134),(1710,1117005969499996217),(1711,1747463182584586274),(1712,111829881506892948957519927),(1713,8043185786288417079348),(1714,131952066830360),(1715,132506856521917),(1716,13208386729564038815799),(1717,74962256293718160368271494),(1718,73450656238788712510881960),(1719,94909827478753528142594168),(1720,131957100331051),(1721,927843788423381007),(1722,1080990360245231687),(1723,1117005967486820430),(1724,1094503917571096749),(1725,136349911810141),(1726,113260167405646),(1727,16107405405),(1728,8670987648569691291786),(1729,74961075593972016821092472),(1730,1117026313419038930),(1731,1058470170803527819),(1732,23623073880),(1733,86446239720610825192595478),(1734,1117012018358452376),(1735,1022435325195247754),(1736,416),(1737,708167596529302829299073802262),(1738,347),(1739,9150553451042148909206),(1740,69823878775441777262977166),(1741,8412692695292820635663),(1742,8043618171433854951451),(1743,9150422828507389165599),(1744,126457193234599),(1745,126456052187175),(1746,86446239585475346231975958),(1747,8670987639219748421766),(1748,131955757875289),(1749,963872585039945786),(1750,8966104026349407748235),(1753,8412701696994047139979),(1755,16107430041),(1756,16107413657),(1757,7932523340643722059802),(1758,203417369329699),(1759,8120918103),(1760,299611716120950154612213039138),(1761,1117026308049682566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67244cc133031d 0x25f62b284170982 0x1e446d83d11079 0x25f40ce87050186) (w 0x123420b82c3066e 0x23640ab87dd0aca 0x5a42468a5b02d2 0x23640ab87dd0582)) (q (w 0x161451b88b8833b 0x4cc0f182a6866f 0x2ecc5d38c55001a 0xf440cc886e87a3) (w 0xb0c68f85c10aee 0x10cc21782c109fa 0x55c25487dd169e 0x22621e8c19d11b2))) (q (q (w 0xce441e486f826e 0x1e0244cc169072e 0x1a8c33d889900f2 0x3ec21c82e9098e) (w 0x19ee0b4843b0ffe 0x66401d89e30e4d 0x86404582a703c6 0xb0c437867b001a)) (q (w 0x2c84230848d0582 0x32a43c0403b89ce 0x1ffc26386ad0c26 0xc2c21c80c301ea) (w 0x34641e8843b0076 0x55c254819d0fba 0xee0b4848d11b2 0x1ffc1e8c6cb1079)))) (q (q (q (w 0x133443782a7039a 0x16f40cf8284898f 0x54c15381e313c2 0x78e0038ae901da) (w 0x11dc47186a31b11 0xf42273c1690226 0x1ffc27382a7039a 0x131c16081e30876)) (q (w 0xec1e0857b0aea 0x12a40ce84cd0fba 0x56424688d902ae 0x4cc357403b8952) (w 0x62c1534133826e 0x4de19b88b907ca 0x174035867d1131 0x4cc09b800f03b2))) (q (q (w 0xe0460381c305d2 0xb8c3ee87ff17e2 0x1f741608b7902d2 0x32c654405d82b2) (w 0x5a43e387810e8e 0x4de2468a1c8267 0xec4ed84a700ba 0xd5c25488d9033a)) (q (w 0xee0ab881d02ae 0x12dc1e08a1d1485 0x346424687ff107a 0x55c40e81570076) (w 0x1c2668a128077 0x272c174831109f6 0x1f5c1e68a43086e 0x93c06186b91a32))))) (q (q (q (q (w 0x179413787d90356 0x1f8401d86b10e06 0x23643da816911b2 0x112c6758dc080bb) (w 0x24644428dbb0752 0x1e2c20b82c50ede 0x1aa447e87cd0faa 0x1f843e7848d10ee)) (q (w 0x23642b2805d02d2 0x10142058a4280bb 0x56613789d682af 0x1ac468c81570d39) (w 0x325c3be419d8076 0x179451a824b0356 0x20da0ecc1690e06 0xadc67d41e39352))) (q (q (w 0x2e8c02482cf1286 0x11dc5978015108a 0x290c1e083e508ea 0x289448a89230aca) (w 0xb8e0b487030bca 0xb3c02480151285 0xf9423a8477165e 0x161c11385810782)) (q (w 0x223c0f181690aca 0xb8c21d884504de 0x1f1c2a181df053e 0x17945128923091a) (w 0xdfc1b981690e06 0x17446c8157094e 0x67401d86b11a32 0x1f1a02ec05d0582)))) (q (q (q (w 0x13b20cec8370356 0x14fc50e8a430aea 0xdfc02e869d091a 0x1ac40ab84a706e6) (w 0x21f202ec03b1a32 0x129a0f1c48d06be 0x1ac440c81e302ae 0x1fd401d84a91a32)) (q (w 0xb0402e87bd11b2 0xee02e88d90fa6 0x32a202ec1690e05 0x27b20f1c16911fe) (w 0x147c2ac422782d2 0xcde628880285c7 0x58a1abc1690dd1 0x5a40b3416382d2))) (q (q (w 0xe060b4841e82cf 0x5921e8c1690995 0x5a40b0416582d2 0x107e0b4847882c3) (w 0x11d223bc16908ed 0x5a4264447582d2 0x129e0b484c488f3 0x1092211c1690845)) (q (w 0x5a4210442582d2 0x11ee0b4847a8843 0xe521c9c1690725 0x5a41cb439582d2) (w 0x13160b4887a872f 0x27aa263c1690bd9 0x5a451a44c982d2 0x139e0b4888e8997)))))) (q (q (q (q (q (w 0x1c122bdc1690ba1 0x5a450845d182d2 0x19ee0b48ac68bdb 0x2b2233ec1691459) (w 0x5a443c469d82d2 0x1b2e0b48ac48d63 0x234a374c1691689 0x5a4584470382d2)) (q (w 0x1f5e0b48b6c8e0b 0x26b2437c169110d 0x5a411a487782d2 0x21e60b48b38846b) (w 0x21c243dc16914d9 0x5a45a4487182d2 0x1c060b4870090fb 0x1bd2442c169190d))) (q (q (w 0x5a432546f582d2 0x221e0b489a68c97 0x255a327c1690c9d 0x5a420d488f82d2) (w 0xff60b483fc8837 0x28ba469c1691a89 0x5a467148d982d2 0x11ce0b4847291c7)) (q (w 0x3692200c1690801 0x5a46c548ff82d2 0x255e0b48ae49233 0x242a43fc16910fd) (w 0x5a46c9490b82d2 0x269e0b48a2692fb 0x12ca4d4c16917b5 0x5a446844b382d2)))) (q (q (q (w 0x5fe0b4817e91a3 0xd924d6c1691445 0x5a450f436582d2 0x272e0b48ca8935f) (w 0x283a073c16901cd 0x5a405d49d782d2 0x33642898bbc8177 0x27866a08c8882d3)) (q (w 0x108a4b9cd9512e5 0x2e543b649e38d26 0x94c46349eb9916 0x125e24b88e6918f) (w 0x1092473c54f0abd 0x248c23b49ed9206 0x217c64944778c16 0xd0c4774a0f82c6))) (q (q (w 0x28765908a6a9423 0x167a50fc87508f1 0x288e52b8d3d0472 0x289622684510cd5) (w 0x24e2513c07b0745 0x5dc3b2493981e6 0x28b2517c495145b 0x3e45e14a358236)) (q (w 0x16f428e8b6294b7 0x1e41ca4a618b82 0x18e2a9806294db 0x16f413282c10c5d) (w 0xea424884788aa7 0x2b16230817c8c5f 0x1782563c11902c9 0x1242f04ac9818a))))) (q (q (q (q (w 0x2b9623c8393196a 0x2c26003800d01f9 0x2ce642b86a307a1 0x19861fb80a10cc1) (w 0x2a1a5a2c3e31415 0x2a1e65a85e31962 0x317a5a4c92108f1 0x25c0b14b4f8a9e)) (q (w 0x154a04bc0c5020e 0x10cc2e08327120e 0xc9e230827f086e 0x110c64486a9094d) (w 0x241e309857a894f 0x15ea5b1c9151b21 0x66c2934b6d8cba 0x2de60e8867c8a4f))) (q (q (w 0x327a490c9210729 0x277a5cac60d0bca 0x15ca5dec32b064a 0x2d341d24bc38daa) (w 0x50c0568c4e97b7 0x2f0e5e186a29893 0x582628c3c7044d 0x133c4204c7193da)) (q (w 0x1a6e34d847a98f7 0x2416174806b1209 0x1a06340861302c9 0x25e41738a7914b9) (w 0x80c3ee4947928e 0x321e47584dc94bb 0x942645c9030841 0x1bdc2dc4c938406)))) (q (q (q (w 0x31b41f44ca994ae 0x1a06340839287d3 0x1f22636c51314a5 0x13e427a81ab099e) (w 0x32f61e38424995b 0x23fe47f8a0f0fa5 0x283e29f837114e9 0x140a671c48d08f1)) (q (w 0x1092675ca530646 0x17a40b24cfb8d26 0x347e03c8d199912 0x14d2614cc291b21) (w 0x10926a0c183030e 0x58623d8161071e 0x157a6a2c8db0ba1 0x124c6c44d8b876e))) (q (q (w 0x369642c81629b27 0x15826adc2bd1ab5 0x2c40cb4daf8a2e 0x36d627e85b89b63) (w 0x93a6ddc99f0ba1 0x22442e84dc183ea 0x2fda6e3c4f71b8b 0x228c1d083a30686)) (q (w 0x177611285dc97ef 0x168c487886913f9 0x243c69c889490d3 0x372628588958b46) (w 0x32ca6e5c27109cd 0x5dc38e4dcd84de 0x9bc43883031b9f 0x253c3ac8b750f76))))))) (q (q (q (q (q (q (w 0x2dd43dd826f074e 0x153c6d787968607 0x135426d83030abe 0xf0465d4871901e) (w 0x151c29b88790e02 0x136c266881118be 0x21c4409880f09aa 0x32ee1d3886e929f)) (q (w 0x161c52b843b13fe 0x203c4388813129e 0x37242b0487189b6 0x203c4098b750606) (w 0x253e21d886e8607 0x22241d3823914ae 0x67c18185130ac2 0xc0e40784db10e2))) (q (q (w 0x2894438ccb10595 0x1d640bb873d04da 0x1e54403849d0942 0x34e432a87bb0fca) (w 0x1c741d3886f1a4a 0x2a7e5838a9e9b5f 0xd25bacb751129 0x9b4061873d006e)) (q (w 0x81446a824b04a2 0x1dc38e88f70126 0x88427b806b00e2 0x6ac4d8830d037a) (w 0x249c289851d0f2e 0x142c5ba88130a3e 0x1914408880f0f76 0x1fcc2e888910af6)))) (q (q (q (w 0x77c0ed8561006b 0x36bc407890d039a 0x16742548414837b 0xb9c0bb8b2b017e) (w 0x147c28e8ba90f2e 0x13c40983f10122 0x1c006898706aa 0x1c74285803516ea)) (q (w 0x30dc6d788090ac2 0x6f44c58545101e 0xb2412540358606 0xd9c38085cf0ace) (w 0x7cc0c883930cd2 0x15ec3228d390de6 0xfcc1768c890cfe 0xb9c11084f909ee))) (q (q (w 0x249c28e87970356 0x142c5ba88130a3e 0x1eec3f28795100e 0x2244408880f1012) (w 0x1fcc01a85610ba2 0x262c4078c371b5e 0x15042a385450666 0x204a01ac303037a)) (q (w 0x142c5ba8d69124e 0x174444888110f76 0x203c01a880d0ac2 0x158440740359b5e) (w 0x142c5ba40bf9b5e 0x203c05f85131026 0x20346e28d68837b 0x1fc1d143039022))))) (q (q (q (q (w 0x26c46998164861b 0x2f5c0688162882b 0x1dd420a80731a02 0x6442ed8627061a) (w 0x1c742a787970442 0x2dd4409851f0abe 0xa1c3f28795100e 0x20143098529121a)) (q (w 0x224427c82e913be 0xc0c2bd80350ba2 0x1eec0d580bf0a16 0x203c6d781bd1016) (w 0x6f64878cb2806b 0xc0e2bc82a1090d 0x6f6407851f0379 0x83426986650c69))) (q (q (w 0x92c12784f70136 0x2db44fe420d8356 0x10566ad8759061b 0x243c2de843b134d) (w 0x356c3ac841504ce 0x1056154890d037a 0x1ae42d785930419 0x255a106c8650bca)) (q (w 0x243c2de84a98876 0x204c65c85ae8af3 0x157c34b8597196a 0x6ac27c82ed0e3a) (w 0x20243f28795100e 0x224469c86e70b0e 0x204a332c5470ba2 0x17343328927112a)))) (q (q (q (w 0x1eec69c86f30b96 0xaa4285880f006a 0x1d62332c4150b0e 0x145c4098d5b10d2) (w 0x203c486880b124e 0x201620a85870a16 0x243c165820d0cb1 0xd42b282870f76)) (q (w 0xaa42858813121a 0xdc432b420d900a 0x165c3cb82e7128a 0x2034106851f0a3a) (w 0x8ec01a880f1012 0x25e432b420d882a 0x1fcc3cb8a4714fe 0x14a433281bd09b2))) (q (q (w 0x20142778299041a 0x243440780351012 0x6f620a823b0552 0x8361868dcf0eb1) (w 0x1ac42628d510995 0x250a11dcb510322 0x16bc020801b0b26 0x58c0b3824d049e)) (q (w 0x196442b863b10ca 0x8344f5823b0caa 0x1e5440382c30eea 0x159414387bb0fca) (w 0x204c285890d006a 0xd24637420d921e 0x195c1be81ee8477 0x1e5c17381db0a9e)))))) (q (q (q (q (q (w 0x7be40485990b2e 0x7bc0d184cd1b8d 0x6f4285890d006a 0x6ac407851d0a3e) (w 0x7be10689270f76 0x2c1c034810d02b5 0x1d64173873d0276 0x15e42018be104da)) (q (w 0x86412582670b7a 0x1eec2bf857d03f2 0x1e5c28e81bd1012 0x147c01a890d17e2) (w 0x68438e4069901e 0x165c407851f0f2e 0x15ec351864500d2 0x7bc26c8d3917e2))) (q (q (w 0x243401a87bb0356 0x834493880f0a26 0x2d8c2e74035817e 0x5946ac829480d3) (w 0x23a464485e90d62 0x110433540bf9b22 0x128469241bd887a 0x8364f18c8883df)) (q (w 0x8bc4ad429985e2 0x42404b8107002e 0xabc034401782ce 0x25e2c4870080d3) (w 0x121a084c4cf106d 0xb2a117c48318c2 0x3e43574017802e 0x36ec29a430d81e6)))) (q (q (q (w 0x108c69f877686fb 0x9bc3f044158202 0x207409387dc8af3 0x19661b6854a8caf) (w 0x2882332c2030cf9 0xcac1df467d91d6 0xb4c29787ea8657 0x1a5c58f471d859e)) (q (w 0x1d662a689468e7b 0x9bc1618d050fbd 0x16523cac2c50f92 0xabc03485cb07fe) (w 0x20422cacd390de6 0x118c5308af30dee 0x1a5c1dc88010a16 0x157c6c5855b1072))) (q (q (w 0x1b7c2ca854718be 0x9b413487490c32 0x1ae43948b3104ce 0x20b469c805d0caa) (w 0xb143e4882f0f5a 0xb0c3ca88470fbe 0x339c3e445959086 0x1e0c68187de8c33)) (q (w 0x241c45946df8b2a 0x136c27e8c988f2b 0x21741db8d8113be 0x176c15586788f2f) (w 0x7dc0b2801f19ae 0x34e432a81d1098a 0x15ec2f586130c62 0x1fce2a38d8a8f77))))) (q (q (q (q (w 0x1ac1d083330a66 0x7446c886c90f76 0x1b7c40f8797107e 0x1fbc1db82c70482) (w 0x16543c187ad105a 0x1eea36fc8430fbe 0xaac2ed47978482 0x20160af8ce70526)) (q (w 0x1ac42658cd71a19 0x15ec2f588d7100a 0x1b7e36f8728900b 0x2afc2a38a8700d1) (w 0x1eb441687ef062a 0x202669c86f30caa 0xbac53283a90cd5 0x28241c983971022))) (q (q (w 0xfcc62d84870666 0x1cf45838b6905c2 0x48c39487651012 0x59440f81130232) (w 0x3224309867f16aa 0x20b43f780790af6 0x16543c1882f0f5a 0xb1a175c8011086)) (q (w 0x30e239ec0790f2e 0x20fa3cbc48906e2 0x1b7c40082eb0e7a 0x1e0c3d6882d0fde) (w 0x3422175c7df0b2a 0x2a430f46df869e 0x536075814c8c3f 0x21a046c08d0221)))) (q (q (q (w 0xe5a043c69712f2 0x9b4127473d80f2 0x36c4f68a049013 0x12244b6848a901b) (w 0x21a64288b669027 0x240463189bd0841 0xbc465e489580ba 0x235e1b88be291ab)) (q (w 0x23ae5908b2b01f9 0x16f41f7c40707dd 0xd342a1490d9742 0x272c492873c921f) (w 0x249e6398d24924b 0x305c4dc835309a9 0x24fc13f82e4928b 0x251e43a816685cb))) (q (q (w 0xa1220dc4930835 0x165c5408cd908c6 0xa160cc819f0342 0x9ee13d859919b1) (w 0x11a24a3c06b128d 0x336469e840d1282 0x64468084c488d3 0x105c23488291283)) (q (w 0x88c1338185020a 0x11a606688e3019a 0x61423488311281 0x9dc06688e30446) (w 0x238e057818a88d3 0xe8a37fc0070dfd 0x281a4a0c3a506e2 0x368452c467d8cfa)))))))) (q (q (q (q (q (q (q (w 0x3cc21c495b837e 0x1aaa4b6c30507ca 0x36224dec143028a 0x110c1e849e38886) (w 0xb9c590830094b3 0x24401b81788603 0x7a627581e8806f 0x279a071c0eb01c5)) (q (w 0xdfc47a44eb8012 0x224e494889286ff 0x312247ac9291555 0x2c6c43449e7801a) (w 0x25f60ae897c90d3 0x10ca0abc2dd02ad 0x138430a4a618166 0x198616886608c2b))) (q (q (w 0x4aa20ac4170829 0x724505412b85a2 0x17fe16485fe8393 0x5a20bfc5a302fd) (w 0x2ac5304169833e 0x72618281c894c3 0x315a193c0ef064d 0x1045024a8788c2)) (q (w 0xa1461e4aab825e 0x1db2142cc5f13fe 0xc2c0c74abf84de 0x36b464d8439027a) (w 0x228c4ce4b1f87c2 0x9c6138835696c7 0xc140038d991269 0x2d9e60d8c170f3e)))) (q (q (q (w 0x2db64298bab0741 0x1cfa5bac575085d 0x1544c84ba1819a 0x1dac2c04bab80a2) (w 0x2eb62cb8bac97c7 0x274e15789d31165 0x283e2a68a0f0abd 0x30de39f80cb0f79)) (q (w 0x30f639b82770fc1 0x1f3a624c0cb1395 0x31863b987f5024e 0x592637ccab03c1) (w 0x1612442c8851b3a 0x250a655c3e50432 0x9441278cbd8446 0x34ce077817c9a13))) (q (q (w 0x1ed269fcabf0f09 0x9bc42245798af2 0x9bc5984d518f8e 0x5926ccc8211ab7) (w 0x1e43ff4b399672 0x39405a4d9d8f02 0xabc15c8752816b 0x36ee24987f49b5f)) (q (w 0x16026e4c7b30c29 0xe026e7c3e70432 0x308c2454dd185e2 0xd8419f4c238912) (w 0x73403589b0867f 0xb8429f854516da 0x7a42a24dd3868a 0xd446d94dd58a7e))))) (q (q (q (q (w 0x2440bb86989b67 0x35d66ba87fe8d33 0x2ee620588511771 0x10843e180cf0e85) (w 0xd5456d4dd79ba2 0x135c0e18dd495b7 0x111e2cc84469bb3 0x263c054818f0b09)) (q (w 0x28dc1aa8433090e 0x32d22ccc89b07c2 0x376e6c483d10756 0x1e126eecbd50bb5) (w 0x8aa6efc72f04ee 0x1a444e0422b863a 0x37a348c2f912f2 0x14c2000c0030002))) (q (q (w 0x25b43bd4003834a 0x2cb206fc21707ca 0x157a298c5131772 0x161c545477b8a8e) (w 0x46c64887529517 0x58a642cc850fa6 0xab43ab447788ee 0x37860e888d89923)) (q (w 0xb2a6a5cd4b0f79 0x11243974de39aa2 0x1545354de58f0a 0x29ae44e88ef0746) (w 0xb2c23c822b1b11 0x215c30286550d46 0x126a6f3c2ad0c16 0x21ce23c88730882)))) (q (q (q (w 0x313201dc9b70075 0x15944c44c4d8012 0x27145908ca89313 0x73c03889b09953) (w 0x329606a8ca49bd3 0x37ae1b083690a5d 0x37b662f837b13fd 0x16f23acc2e10eb1)) (q (w 0xf6c5ad8581168e 0xecc4bc89910b2e 0x135c39943b3869e 0xf5c22d8432968f) (w 0x31d449a8ae09bdf 0x328249ac4d705fe 0x32861eb8a4717ba 0x283a6f8c96f0595))) (q (q (w 0x133c3ec4a0f95a6 0x314c3e24df38fb6 0x2d6c5de82e698a7 0x37d63628510977b) (w 0x34626fbc62903ad 0xf8454b4d198226 0x37e6035880c952f 0xb9a6fdc3ab1a49)) (q (w 0x21ba5efcbdf18ea 0x49c23d4c758886 0x37fe15c875e9bfb 0x20544168bb1100d) (w 0x20ea403c4e509be 0x16f2405c80b14b2 0x2ec608881770182 0x13646208cd90e4d)))))) (q (q (q (q (q (w 0xd0c170827f0f56 0x5dc01b47ab868a 0x16d42ac872700fa 0x28ec1ba83770f56) (w 0xde21d8cbb058a 0x72c0888db90181 0xdd41b8855f0a46 0x25e439340c185b6)) (q (w 0x30451d83b10f57 0x17042de857714aa 0x3ac132893f006e 0x28ea01bc2e104fe) (w 0x295429183af1872 0x28ea060c2db09aa 0x16ec060834511ae 0x66c0cf823703c2))) (q (q (w 0x1c0048037043e 0xb0413f80eb04ca 0x14745d88726806f 0x87c2cb82e70662) (w 0x2cac2e085bd046e 0x99449f8009006e 0xde160827f01d6 0xcb42de841305cd)) (q (w 0x25041728b2b0222 0xac13f80eb12b6 0x9401981b30372 0x11146314025806e) (w 0xde16087dc8057 0x1e045ec8cf513c9 0x1d1c3f688290f52 0xdc162857b0cba)))) (q (q (q (w 0x17a40128095002a 0x2e7a060c2c11912 0x1b400b41118a26 0x36ac64a876f098a) (w 0x1f5439b87cd0f16 0x99c598857b0cba 0x32242f485f9004a 0x6ce160857b0cba)) (q (w 0xb9c1ed85970b01 0xc24014825f1282 0x8de5cf84e90a32 0x44c3c088830e8d) (w 0x10ec2318851090e 0x165c2c082530b7a 0x2541d382e707b6 0x146446689491282))) (q (q (w 0xc245cf82c509d2 0x8de11b81110582 0x44411b807d0e4d 0x277c5ae83be846f) (w 0x2a6c583807d0222 0xc244c28083051a 0x2e7c27485190582 0x94e52a823709aa)) (q (w 0xa41298ac515d1 0x13544c2807d0106 0x8de52a8309046e 0x363c57481c90ab9) (w 0x72652a81b9000e 0x7240128da910dd 0x1e02129c111046e 0x94c23983a70d7a))))) (q (q (q (q (w 0x2540128747103a 0x44411b81c90582 0x7265208c188223 0xa44b342378222) (w 0x67c2aa855e84a7 0x29041608009043e 0x1b1c0888a3b069e 0x8dc12984d904ca)) (q (w 0xd3c2b0851f12b6 0xb140d981111476 0x1df46818818843f 0x6ce16281b2846f) (w 0x1cdc3b784730fa5 0x176c66b864a84bf 0x31cc272822d03f2 0x256c03485cb04ca))) (q (q (w 0x147c2a3884d109e 0x22442b0855f0a16 0x34e42e88cb30de6 0x94c12f82af046e) (w 0x9410f82c50366 0x44400a82c1012a 0x1184041817c8223 0x296c07c8bcf133a)) (q (w 0x2c82088c9590222 0x4441d78a5b1636 0x254222870a8367 0xb04012886f076e) (w 0x44608883a70366 0x274441541b38e4e 0x10ec22e886f074e 0x3e41838c0d0aba)))) (q (q (q (w 0x6cc03e811114b6 0x30210fc1110182 0x231c445425f8222 0xb0407c8009179e) (w 0x6cc03e821f04be 0x1f407c8bce843f 0x87c49f40c18182 0x30608881b30182)) (q (w 0x96012846114b5 0x150a088c0f9138d 0x26ca0d9c35300a6 0x10da10fc0ad0152) (w 0x16a4257425f9b42 0x37e2172ccb318c6 0x361451b433185d2 0xefe1db82528763))) (q (q (w 0x2c7c09e81411809 0x10b451844e99936 0x165c5fe4555980e 0x5bc4e28ca91642) (w 0xf8449b83e109d2 0xc8c5ba8ab889d3 0x2a0452b856105ce 0x144c58d8ded1642)) (q (w 0x2ffc5d985828aef 0x2ddc0178bce8d8f 0xb9a385cc171836 0x1184559482b9282) (w 0x10cc5f185bc909b 0x782427c3d70b2e 0x7861d78cdd11ce 0xb7422c83d71485))))))) (q (q (q (q (q (q (w 0xc14618882a9107 0x222e47284749057 0x20ae53b83d71055 0x16fa463cdb5085d) (w 0x2eb421748e597c6 0x353a49bcb2105ce 0x10e249fc42f09fa 0x15f42c084fd0156)) (q (w 0x24fc27e8caa8afb 0x15f62be85b5085e 0x32ca49fc20f19c9 0x1eb42f18cb104e6) (w 0x2f6467a4949905a 0x256e221895692b3 0x36024b3c3a719a1 0xc7c6e449d18dbe))) (q (q (w 0x139c43f823107fe 0x36241e883671966 0x9dc3f787ad198a 0xea46e449e588a6) (w 0x21bc11883ff063e 0x32cc5e884e710fe 0x114c13b87ef0f5a 0x27943a443ff8e92)) (q (w 0x142c2f3883888a7 0x2c842b089ff085e 0x9b43c189c50196 0x26f43e4859507c6) (w 0x21744ce82c10d56 0x6422f3c82f076e 0x20b43d689bd97aa 0x245432a83a90cd2)))) (q (q (q (w 0x34e4692844d08a2 0x179c4008c631b22 0x211c3a4882d0fde 0x20424f2c4531086) (w 0xbac3a489e50056 0x30c26087828057 0xba419984371542 0x322433f83950726)) (q (w 0x16562ca8782872b 0x179c400839500f2 0x1f7c5ec8190872b 0x204424e8669072a) (w 0x113438484510986 0x20b43f787ad0876 0x123422988470e92 0xe562bd865d0056))) (q (q (w 0x376a384c28705d5 0x1e0e41687ef1292 0xb0440880ff0f91 0xf043c188010bce) (w 0x12344d3876518d6 0x32243548693108e 0xac1ca87090fbe 0xbaa015c4530e92)) (q (w 0x210a07fc7c90582 0x894125402b8056 0x19ac41c85e30356 0x17941d383a913fe) (w 0x32cc423844d08a2 0xffc631805d1a4a 0x210c41687ef0f5a 0x1b8a175c74904da))))) (q (q (q (q (w 0x151c6588701056e 0x318c659844d1b16 0x210c41687ad17a2 0x124c175880104da) (w 0x3fc0158749103e 0x123c1d5866a8057 0x18bc5128c6310de 0x1ca207fcc890d52)) (q (w 0xbae0bb802b8056 0x484358809d08f5 0x1f7a1cacc890d3e 0x12fc3dd876518d6) (w 0x1a3441f800500da 0x207c1e982330d12 0xf0441687ef0f5a 0x34c06c83f70926))) (q (q (w 0x17a437784230702 0x12341d182e90d26 0xffe64486a91b12 0xb9a228ca2f0055) (w 0xd0c229c6ab1276 0xbe4228881f10ba 0x36241ff8811060e 0xe8464486a9105e)) (q (w 0x210c1db802b0746 0xc1c17c845287ff 0x32b2229c02b105e 0x20e4189850b004a) (w 0x211c4ff856102da 0x20fc22988110886 0xe8442e82330686 0xedc01583a305d2)))) (q (q (q (w 0x114451a841e804b 0xccc1ff8025103e 0x322434f802b0742 0x210c1db805d0d72) (w 0xac5fa8a2c804b 0x940358c890bd2 0xb0430c85da87ff 0x20b43f787ad056a)) (q (w 0x2714256899a88a3 0x99c04680bd014e 0x2b1c3ef84510c2e 0x207c0bb8765022e) (w 0x1f4355802b07fe 0x44c26280c300f6 0x17a4012806b02ca 0x12a451640259912))) (q (q (w 0x3224354802b004a 0x2dc15a805e804b 0x19ac24d81910bde 0xea408a85df0ba6) (w 0x1cf41c983170042 0xae08b809900f2 0xae42e683fb1119 0x34946fd83a917aa)) (q (w 0xccc244848d18c6 0x1d9408d881f0056 0x13040b2811305d6 0x1954012880100f2) (w 0x181c2f4867f122a 0x1eb46448d911a72 0xe4a012c82d0fde 0x121c199848d1692)))))) (q (q (q (q (q (w 0x338c241402b8916 0x1a0442b83330d46 0xae015811302ca 0x2832012c0250e51) (w 0x16ac54e405f8666 0x942ca408d8642 0x29e140823e804b 0x2de1e480d302c1)) (q (w 0x2f64ff851319d5 0x373208acac91449 0xc7c30a41619962 0x112c118888c847f) (w 0xb2c43f85af063a 0x34e432a805d10ca 0xbae17d892c856b 0x1ac4659828b0995))) (q (q (w 0xffe224820c8793 0x58a15fcd15057d 0xb7434844499556 0x114e3b585c088a3) (w 0x11ee26b8ad317d9 0x245a254cc450049 0xb9a247c48f0922 0x30ba248cb21109e)) (q (w 0x2ff225fc203139e 0x165625284a31642 0x16622f3cc010049 0x22c401245ef97be) (w 0x1d1c06787c68c33 0x1a3635f8cf08d03 0x15ac2c2c5850049 0x24ca348c3c1099a)))) (q (q (q (w 0x313401246ab8a32 0x1bbe06d84c48dc7 0x192c11386f31525 0x340c3e747099a72) (w 0x347c3a4c7f50e53 0x6140c0862c8ecb 0x1714297462d8306 0x1e0e09389ee8ed7)) (q (w 0x27da05bc121016d 0x12122cdcac10b36 0x92242c351160e 0x135c22347ad923e) (w 0x1f2659d85c08f77 0x9228dc51b0f09 0x83c01243e187c2 0x8461088024841f))) (q (q (w 0x92109c2130049 0x1604012457f8afe 0x135e26b80248b03 0x13523efc8b90049) (w 0x15d401244d58aca 0x8762b2821c8aeb 0x921ebc3d70049 0xf7c01243db87b6)) (q (w 0xfc62b283f087bf 0x921f3c3e70049 0x165c01243e587ca 0x86610c80248b2f) (w 0x1baa10bc2170049 0x26dc01246eb8aca 0x20062b289a08fdf 0x275226dc56509b5))))) (q (q (q (q (w 0x277401248118aca 0x20b65158024903f 0x2ada417cac10049 0x2a0401248398aca) (w 0x210e55d8024907f 0x92423c86b0049 0x291c012486b93b6 0x22c65c28024911b)) (q (w 0x9245cc5651659 0x2b0c012425984b2 0x21264248024923f 0xb7a496c56515d9) (w 0x2e0401242df8aca 0x24ee59f80249267 0x924a4cb870049 0x2f7401249a1977e))) (q (q (w 0x273e5da8024936f 0x92258c5650961 0x301401249d59666 0x2776601802493b7) (w 0x920d1c1a30049 0x2fbc01249e597e2 0x28b653f80249457 0x92517ca510049)) (q (w 0x310c0124a3598ae 0x22fe45f8024948f 0x92518ca310049 0xcbc0124a5198fe) (w 0x29fe64e8024865f 0x92540cc9b0049 0x33940124a4f949e 0x2a765e480249527)))) (q (q (q (w 0xa72550cd790049 0x27dc012429d8aca 0x2aae6d6802493ef 0x9239cc7390049) (w 0x15941bf4ab39686 0x2ade6e1802486ff 0xa5a2aec5650ab9 0x15c401242978aca)) (q (w 0x20ce2b288328ae3 0x92399c7330049 0x226c0124ab9974a 0x2aee5fe80249137) (w 0x920acc1590049 0x344c0124ac19722 0xcde2b283369587 0x5a2511c5651445))) (q (q (w 0x35b401241698aca 0xfa62b283e8958b 0x922cfc5650b3d 0xc0c0124ac9988e) (w 0x9ee13d80248607 0x2432142c2850049 0x2a1c012490d8aca 0x25162b28944950f)) (q (w 0x921f7c56507dd 0x2eb4012496d92da 0x2c6e5c1802495db 0x9258fc5651845) (w 0xec01245998b32 0x2cb66ec80248077 0x92223c4470049 0xecc0124adb95b6))))))))) (q (q (q (q (q (q (q (q (w 0x37e06f80248767 0x92599ccab0049 0x274c0124b3f9b9e 0x24d649a802493a7) (w 0x92298c5650a61 0x2d1c012493f927e 0x2d1e5ef80249687 0x92274c4e90049)) (q (w 0x15944034937926e 0x15562aa80248acb 0x92403c8e50049 0x213c012482b9056) (w 0x23966508024909f 0x92255c4ab0049 0x15dc0124b499bde 0xec61d880248aef))) (q (q (w 0x92441c8830049 0x2a5c012457d8afa 0x2d765b28024952f 0x9223dc47b0049) (w 0x165401244918922 0x17be2f780248b2b 0x925b2cd550049 0x1eec012459b8b36)) (q (w 0x1eee45587dc804b 0x287600680091439 0x21fa5bac26d1965 0x15c6764b7784de) (w 0x17442678cc69703 0x2e1622188209707 0x9ee13d84d9149d 0x7fc10582311851)))) (q (q (q (w 0x25525c3c57b0bd6 0x307c3e3495580d6 0x80c5bc4b918e8e 0x10ec4d3875096f3) (w 0x2eb616d8d8c974b 0x1322496c9d91259 0x1724ecc7cb1466 0x2ed64af8bb19202)) (q (w 0x16024ecc43b13b1 0x7e42c04bbf815e 0x2f3e03584c49793 0x34925e8cd050f69) (w 0xeec2b14bdd8926 0x158e13782ca8777 0x1b321ddc51d0775 0x47441046cd957a))) (q (q (w 0x16bc43382ca957b 0x2af43b3486784de 0x46e08d8d1e957b 0x2a025efcc8b02cd) (w 0x276c2f387330156 0x1f2c51983568e67 0x161c21d886d1642 0x271426c87c1148e)) (q (w 0x276e1f08487091a 0x15402780910e29 0x28d442487890652 0x27141738a7f13b6) (w 0x8641f0881f0fde 0x1f0426c87330bce 0x179c1818a46809f 0x13a02ac7c10e66))))) (q (q (q (q (w 0x28d455d878918ee 0x8641f089c51642 0x13e3e087330bce 0x28ac543814102f1) (w 0x20b4027813b028a 0x21ac3e0873307c2 0x157c3e3404f80aa 0x136429b8a15074e)) (q (w 0x271c174830b0f72 0xccc02783e10872 0x15651a843b1136 0x30c07a86b10ed9) (w 0xf84243811300aa 0x13f42ac87c680ab 0xb9c5a583430622 0x1604192840d113e))) (q (q (w 0x2a405784390956 0x121c02c80550f12 0x13c1f087c11136 0x5062c38bc880ab) (w 0x5e63e3886900a9 0x4fc1d384b50ed9 0x87c089878917e6 0xf8453b84d91366)) (q (w 0x28d402a848d009e 0x8660bc84ab0186 0x151c30589151799 0x1db43a88543140e) (w 0x4fc56d8a510f6a 0x11fc054878918ee 0x30c51a8055091a 0xc0e1f081790956)))) (q (q (q (w 0x11e46c4844d1a85 0x1db2192c6a30de6 0xd540c780f1124a 0x13c18187ef0666) (w 0x30c42482e9146a 0x8643dc81790956 0x1f1c2748bc48607 0x1bec3098a070eda)) (q (w 0x30c24685cd135a 0x1d4415982190956 0x13c26c82ff160e 0x1543e081791092) (w 0x1db45e28c628653 0x160440381f9007e 0x1efc3da83290b0e 0x12341f087b70f0e))) (q (q (w 0x2c1c3a884fd0956 0x212402784d905fe 0xc0c02a87c102f2 0x29cc1998924807f) (w 0xb0c4f3876d0f12 0x28d41f08303007e 0x12ac061884905d2 0xfe10c87b902f2)) (q (w 0x1bc34e890302c9 0x245c5e985e10d0e 0x13e06980d90cd6 0x28641e883670932) (w 0x1edc3c387bf13c6 0x15601f803508e2 0x20b428582dd145d 0xf044fb85870b5a)))))) (q (q (q (q (q (w 0x1a9c34788650702 0x1f2c48880550d46 0xfc01a84d7017a 0xea40274055870e) (w 0x1f2c4888c751432 0x11c43db87870f7e 0x3224354803f006a 0x2f6266891a809f)) (q (w 0x13c2318b1b0b2e 0x5744f583f307b6 0x5e602e86b9007e 0x142c2ac83b90e29) (w 0x2b4c2a684cd09ea 0x278c1fb8dd08433 0xd43e58911009e 0x32243548693007e))) (q (q (w 0x2cac69b85c0809f 0xb9c027851d0f82 0x197435c81790432 0x27ac3e0857b00ba) (w 0x1f1c02a87c302ba 0x301a027c7b5007e 0xf6c51880558012 0x1f1c569851505ce)) (q (w 0xbc43e184d7108e 0xd43e0804f05d2 0x2fa43c4404f807e 0xebc51d87c11b66) (w 0x2e9416d84a50686 0x86650185ac82f3 0x1f0459087cb184e 0xc0e02e88650876)))) (q (q (q (w 0x32342e18cbf18d5 0x2d64199888f0a5e 0x123436c86c90606 0x314c631805d1b22) (w 0x1f145d2843b0f86 0xc0e3e08179177a 0x2b3a194c6c31595 0x21bc1b3849910ca)) (q (w 0x1f2c6138c6300ba 0x1edc3df84ef11be 0xee626a87c70876 0x2ef41dc8cbb0605) (w 0x10ec3e087c702f2 0xc0e21d8cba82f3 0x286c3de81790f71 0x4c44f543f78876))) (q (q (w 0x1f0c6eb82990782 0x1ef41fb87c713fe 0x12341818ba51436 0x174480843b18c6) (w 0x1f045958b21006a 0x12646138ace8263 0xd9c21d87b70f7e 0xf1c3eb43038f96)) (q (w 0x32bc613832887ef 0xca63e587b70f7e 0x4c43e0886d13b1 0x11360bb8714881b) (w 0x4c45d2840d08d6 0x2b4426783028263 0x16b418f82d90d12 0x1efc43787cb10ca))))) (q (q (q (q (w 0x17436c87b706be 0x286c6138c630932 0x4c423384170876 0x1f1456987c68607) (w 0x1a2456884cd0606 0x1b642d6831f05b2 0x21bc3de849910ca 0x105c50d8c6300ba)) (q (w 0x10ec3e58467184e 0x4c41af87b70f7e 0x2b4c1dc8c528607 0x286c3de8131099a) (w 0x1f0a206c7c70876 0x168c3e283b90712 0x17436c86b90606 0x1b0c2068d910d92))) (q (q (w 0xeac16c8689195e 0x286c3de81790f72 0x318c24c87bf10de 0x1edc098835f0876) (w 0xd242a6838482f3 0x1f1c38a806702f2 0x21bc3de848d074e 0x2e9421d8a1b18c6)) (q (w 0xa044fd41318262 0xb6636c805c82f3 0x3222181c91307a1 0x2ca44c4438599f6) (w 0xe9c5ee438998da 0x103613f88ce8773 0x1a2c07180c11bc9 0xba45fd8a2688c7)))) (q (q (q (w 0xf0402e8901084a 0x38c061870f0eea 0x119e5d8842081c7 0x30c0718b0908c6) (w 0x38e3ba80ad0782 0x11e2231c44308cd 0x34cc071446b9116 0x11fc1db8a2688ff)) (q (w 0x10a452d868b085a 0x38e3c080ad01c6 0x302c22888a507d9 0x302c4518a2688a3) (w 0x1ec451839e88ff 0x30c5e783a489d3 0x38c06184c489eb 0x1a6a297c3a500d6))) (q (q (w 0x1c5c48c85c3824e 0x4c1a882c10e3e 0x20aa347c3c10666 0x1a6e277894513ea) (w 0x10a452d868f0a5d 0x1a3e06180ad01c6 0x2ea2e1c5c310bd 0xf5c131890d0d36)) (q (w 0x296c05683a31146 0x1a3c03d825b0852 0x302c297805906a2 0x98e64286b084b7) (w 0x228c34dccc10989 0x1e342e1879b07aa 0xccc347825b0582 0x30c2148a5b0a5e))))))) (q (q (q (q (q (q (w 0x302c07180ad0782 0x2404152842084b7 0xb04347c09500ba 0xf0406180fd0182) (w 0x28e207ec25b015a 0xed45a084070a46 0xe8c21088a3076e 0x17403589010026)) (q (w 0x6540c983c1098a 0x366a291cc0b032e 0x53429184c50806 0x2b406180fd01d6) (w 0x3f6605825b01c6 0xb0406083c10d1d 0xb9a0a6c509031e 0x250426a89f507b6))) (q (q (w 0xa4284898504a6 0x3ac0a645239816 0x30c07e8509031e 0x3ae5e0825b015a) (w 0x5dc07ec9071231 0x2c2406182c104c6 0x38e071825b01d6 0x14ba0a6cc0b09d1)) (q (w 0x38e07580e306a2 0xba4075c3c10709 0x10b406182c1012a 0x35a439240e381c6) (w 0x22212dc7150e46 0x20040448b2b1622 0x40c01880291282 0x98e60580e3015a)))) (q (q (q (w 0xb9c044810b0659 0x94c4a0826307b6 0x2b408180290062 0x1eaa044cc0b01c6) (w 0x2b4081825307b6 0x34aa131cc0b01c6 0x21e2196cd390caa 0x1b2440584cf0ed6)) (q (w 0xcb469c8d910d46 0x94c1d383c104c6 0xa401883a50666 0x22407180ad0206) (w 0x110c181842084c7 0xf0406182631082 0xa40188985006a 0x2b40818253074e))) (q (q (w 0x1082131c08901c6 0xedc644869319e6 0xf04061808904c6 0x2b40818253006a) (w 0xc4017852301c6 0x22607180ad0206 0x1a8c131cd2f08f1 0x94c181c3a71a72)) (q (w 0x38c05681030112 0xe9c199846a865b 0xa40188253074a 0x13a64f8877688d7) (w 0x20842218be70841 0x13b401a80c313e2 0xccc1ae84a909d2 0xf0412983a5074e))))) (q (q (q (q (w 0xa4018802f000e 0x101c17082dd07e2 0xcb45f083bf07d6 0x38c05681030112) (w 0x1ddc639846a8063 0x11e44a383a48113 0xe9c0098d2f06a6 0xee41ce41038c7e)) (q (w 0x40c3bb868b06a6 0x2b4061817d01da 0x131a081c031085a 0xa9c2a383330552) (w 0x44c3c685410a8a 0x1e6c249847718d2 0x329c345818f131e 0x2b41e080c301da))) (q (q (w 0xe9c37e417d8062 0xedc1e08089103a 0x5f407d8103133a 0x2d8401880ad01c6) (w 0x226018842d0206 0x1ab430981670f01 0x144244848d08f2 0xe9c4c2806b069e)) (q (w 0x63c2a2410393be 0xa41f681030316 0x2241ea8985069e 0xc421680ad0186) (w 0x59c34540899816 0x2b4061806b0052 0x32242f483a50207 0x1c9a0bec031085a)))) (q (q (q (w 0x10b41f6817d029a 0x536605803107aa 0x30c39389790d35 0x302c01883d5085a) (w 0x17a408183a282fb 0x10b40be88a31912 0xc40a6835107aa 0xbf43c041039816)) (q (w 0xb9c081868b0052 0xf540a6834306a2 0x40e6058031015a 0x169c13385bf0f09) (w 0x6ac6b4824f0a16 0xf041f7892f10f2 0x1ae42bd86450efe 0x2274345414d80ba))) (q (q (w 0x5341eb845112f2 0x2b4061877d0f02 0x224018842d0852 0x302c071876d0206) (w 0xf5c4bc8780829b 0x534216842914d6 0x306a0becc0b0062 0x5f426a8c17005e)) (q (w 0x22401880e3029a 0xbc60d81c0829b 0xc404484d501c6 0xd7427a814c82fb) (w 0x10a4216883905c2 0x70604481030062 0xc74129c5ff13f9 0x1e6440a87bd0eb6)))))) (q (q (q (q (q (w 0x11d46928c630fce 0x34e43798655151e 0xe941998c890d3e 0x34a217ec4c500d6) (w 0x42c127850b0b7e 0x5dc38a8da304b6 0x17432286b905fa 0x70400380fb0af6)) (q (w 0x13541f9817d182e 0xf04061883907de 0x10b421480e3015a 0x53404480310206) (w 0x1c646d18d088217 0xa1c01e871500e6 0x29ac1d3826282fb 0x1314351864502fa))) (q (q (w 0x5dc69c857b0d62 0x53408184290186 0x1c07d8031085a 0x2b608580ad01c6) (w 0xf5c056847f02f5 0x2b6018842d0216 0x3f2071c0c30d35 0x38c60583d71146)) (q (w 0x53408180c3015a 0x2b6018842d0216 0x30c262806b17b5 0x5340448103085a) (w 0xc60b58031015a 0x302c215845b1141 0x2b628f88ce8113 0x38e6058b2118a9)))) (q (q (q (w 0xb9a07ecb1d141d 0x302c46141039816 0x536605886c8217 0x10c20b5cc0b137d) (w 0x302c504417b9816 0x706605882e82fb 0x2a007cc0b001d 0x302c5c7400b9816)) (q (w 0xb9e60588b884b7 0x214217ecc0b1641 0x302c583432d9816 0xfae6058b2a877f) (w 0x30521f7cc0b1341 0x302c3c943f19816 0x10a660588cc880f 0x264a215cc0b1321))) (q (q (w 0x302c3c744319816 0x11de6058c3488d7 0x54223fcc0b12f1 0x302c54041519816) (w 0x13d66058b5e89d3 0xfb2291cc0b16d1 0x302c2b843ed9816 0xa36605828c8a5f)) (q (w 0x1a5a2a0cc0b1575 0x302c56245719816 0x18fe6058a9e8b4f 0x2fda347cc0b1145) (w 0x302c36f46979816 0x1b7e6058b628d37 0x2eaa37dcc0b17fd 0x302c04346fd9816))))) (q (q (q (q (w 0x1d6e6058b66810f 0x2db23b5cc0b11d5 0x302c180478f9816 0x1e4e6058bb88603) (w 0x1d623d5cc0b1b65 0x302c1d947599816 0x1f066058ad48767 0x14c23ebcc0b1ba5)) (q (w 0x302c5a345319816 0x1c2e605870a9003 0x1b1a403cc0b126d 0x302c4e846c79816) (w 0x20ae6058bbc9017 0x12422f7cc0b0bdd 0x302c2ca44919816 0x166e605859a8b2b))) (q (q (w 0x11ea242cc0b0909 0x302c50e447b9816 0x1cce6058732905f 0xfd40508a8507a5) (w 0x1d41788299070a 0xf4e26286b10082 0x1eda406c80d0fc9 0x351439e48398582)) (q (w 0x26a2436c7e310a3 0xdf2445c7e501b6 0x1f3416982cf03a2 0x1f9406d85c2913f) (w 0xc466745c38fce 0x2bd438e48a194ee 0x364433f86c91096 0x14a416782cd1912)))) (q (q (q (w 0xbf445048a38fc6 0x317a45ccb89114b 0x3644364871d0a8e 0x228444548c38a52) (w 0x156c285887f0876 0x1dc446187f104de 0x1c742a38c890d26 0x14a44518d910d92)) (q (w 0xe122adc89f0586 0xb4c4ca471d81b6 0x2c74400488b85a2 0x2d6c1f648a389ae) (w 0x202c45085c29187 0xa1c16882cf1146 0x21b42ad87eb09ae 0x37f22e1c2cf059a))) (q (q (w 0x222a436c2d1059e 0x170e2e182d985b2 0x101423f88ef1019 0x1f044d9848900d6) (w 0x1fac16882cd069e 0x10442f744058ab6 0x210c5698a470206 0xb3442845ef89ae)) (q (w 0xc14461480d859e 0x31c2428c34f1142 0x194c06d83091902 0x51442881430fca) (w 0x20343f184050226 0x156c3f582d1059a 0x1c72202c5c30f9a 0x275a2e1c2d1059a)))))))) (q (q (q (q (q (q (q (w 0xb44167888b8926 0x170c3f288a10876 0x1f8a202c4050fce 0x101620285c3901a) (w 0x230e20282c30ee1 0x210c45f80fd0205 0x230c2ad87eb09ae 0x1f9c24b87549087)) (q (w 0x2bc435881f02b6 0x28b4081821b014a 0x67c0f281e701fa 0x1b3462f8383039a) (w 0x135c12082cf0f5a 0x156c3f588c30f9a 0x2b241cc893c814b 0x2a7428b8521061e))) (q (q (w 0x6dc637846b180e 0x153c2a684d7145a 0x1f9c24984c6836f 0x166c587821507b6) (w 0xabc12c81b70336 0x2942a3854d1002 0x135c12082d1059e 0x230c3e6855b0fd6)) (q (w 0x1f32052c2d91086 0x10143b880a50586 0x6de2218a48814b 0x12d20f2cd45072d) (w 0x13ea0b5c16b0186 0xb4c16681ab1b8a 0x2963f680a50fd2 0x6de16882cd036d)))) (q (q (q (w 0x1d6a0f3c4d71015 0x85626b88a1136e 0x227a168cd9510d9 0x1fac05287b70582) (w 0xb66052883885a7 0xc3e44f81e70fd5 0x1dc424683a702d5 0x1fbc08982c51376)) (q (w 0x2943db83511252 0x1e453d416b87c2 0xb3c16681130733 0x30c49244058ee2) (w 0xb343b8840509d2 0x5ae0b587e3059e 0x1edc0b580f71555 0x14dc2af416b814a))) (q (q (w 0x194c50a83b1074e 0x1f8c275843b05fa 0xd3c2f785990692 0x5ac1f082cf059a) (w 0x226c05287b70fda 0xddc0488718859b 0x10e41ad802706e2 0x1edc54b80f90222)) (q (w 0xf8444d816b014a 0xdc45f242cf859a 0x13ac1ad84391696 0x194c06f80f31566) (w 0x1edc44d82cd059e 0x5ac1f087ed014a 0x1edc434893281bf 0x51a166c7ed014a))))) (q (q (q (q (w 0x13a41608151094a 0x2943db865301f2 0xb3406f816b07c2 0x2943db82c501be) (w 0x29416287b681bf 0x37c0db87e4828f 0x9f449d8bb282d7 0x2d640dbc80b11ce)) (q (w 0x1f8c1d9834f061e 0x37c44f880d0fd6 0xb043f681470ee2 0x5ac3f880a50f6e) (w 0x964451847a81bf 0x21b4162877082d7 0x1edc06f87e70f9a 0x322434f82c1014a))) (q (q (w 0x2ab206fc0a50f6e 0xb443b842cd8876 0xb3e05287b7058a 0x1f9a168c43b1115) (w 0x21b43f587e31016 0xb043e6889f101a 0x37c26d8d911246 0x2943db81470ee2)) (q (w 0x1c641db87ec814b 0x1fb206fc06b0466 0x148c25182fb07da 0x5943aa81130912) (w 0x28a42f480df158e 0xd3c05281470ee2 0x2963e682cf0fce 0x37e1a4817d090d)))) (q (q (q (w 0x51c3b880a50b85 0x228419688ee814b 0xb4c16c80a4828f 0x5f61a28102814b) (w 0x135c0cd820f161d 0x37540da821a859f 0x6d626b8ac9059e 0xb3e037812502c9)) (q (w 0xb4e05280c518b9 0xb2a16cc5710abd 0x40a187c16310b2 0x3084668435b8b3a) (w 0x121a1b8caa7069e 0x328a1bbc3d502ae 0x40a202cc4910b2 0x11f40a8447b87aa))) (q (q (w 0x131e17e85c0892f 0x1fba275c0831855 0xedc4ce455b869e 0x10cc2058d968b33) (w 0x194e23d81508b87 0x32f2366c6610841 0x28141288c9f0082 0x294309864509ba)) (q (w 0x1d560798b448e33 0x178a3adc0091836 0x3fc2658cb3044a 0x28b23b8c0a504da) (w 0x20044ba47b789ae 0x2ddc3de47cd8206 0x247c199888b1042 0x211c28583ef0a9a)))))) (q (q (q (q (q (w 0xfbc2da81a287df 0x10e40dc83c107c2 0x10ec40088470952 0x1c574830b126a) (w 0x23940e043ef89ae 0x1f8e26b800d07ca 0x149e10d85270369 0x149c516819b1ad5)) (q (w 0xf5c3e682db06ea 0xfbc3f184d71462 0x1f341eb84328a4f 0x361c29347cd9002) (w 0x135c2a68b2f06ea 0x149e1f787e30f9a 0x6d40e580910e4d 0x135c4c38a2d001e))) (q (q (w 0x7dc4548884836b 0x8f45c087ff00f2 0x14142bf81a715c6 0x23740da819b041e) (w 0xec2a68527058a 0x247c1bd8b71009a 0x15c02d81dd03be 0xb841f787e30316)) (q (w 0x135c3e6898b039a 0x2934527800e8077 0x111c596404d89ae 0x1346038a31084e) (w 0x341a681dd03be 0x135c3e6898b07de 0x664637404d8076 0x161456482130376)))) (q (q (q (w 0xf9459987390afa 0xfbc01d804d0316 0xee26b87cd1316 0x294427488e30bcd) (w 0xfbc3e6898b0076 0x19546f1403b89ae 0x1c42e9404d9a72 0x339a02dc0a500ee)) (q (w 0x62e0528d1f008e 0x62c0ccc2c30f01 0x16c0fb82890fba 0x92c04d82250bb6) (w 0x1f1c0ce8d51049e 0x17943ff88290f52 0x1342e888f100ba 0x5cc16187ba836b))) (q (q (w 0x5920e5c04d0e4e 0x339c68081f7008e 0x176c0c881cb0f02 0x2e8c127809b044a) (w 0x1342f288f10bd2 0x67402e85d11912 0x21143e387a91052 0xf920e5c0a51aa2)) (q (w 0x1a3c3578b8b09aa 0x100c0a6807b00fa 0x1d1c6678429060a 0x32c01a8a0b15f6) (w 0x1f1c2628a050186 0x176a03ecc890bd2 0x93c1258ce7044a 0x1c9c03e81f500da))))) (q (q (q (q (w 0x20a402e804d0bca 0x72c6a887c70f52 0x30c214407d814a 0x178c07f41dd806a) (w 0x7d438c420f814a 0x36c262857b00e6 0x48400e8aa48427 0x1ac41c284410082)) (q (w 0x2941e38bb5098a 0xa262868b16847b 0xd3623a84c31095 0x6040c38d570f41) (w 0x11d62cb8580888f 0xeac1678ce7091d 0x32244378c630bd2 0xc2c2544505814a))) (q (q (w 0x10bc03d832a8a1b 0x1432195c3a5073a 0x26e2017c3ef005e 0x4cc3ff43ef969a) (w 0x3d41f789070582 0xc2c003802901da 0xb445744029805e 0xc2c01484390782)) (q (w 0xbc41e881d0672 0x1ffc36f872681eb 0xa421c83d701ea 0x5cc39340298616) (w 0x351453640f58ec6 0x34c430481648267 0xdbc2a542d18f02 0x1ea4168814f17aa)))) (q (q (q (w 0x182c48a86051a62 0x59442b86550ec6 0x514357414f8f02 0x1eec65942d18286) (w 0xfbe0f98ac686df 0x1e0464488d90bd2 0x14363dd87630fba 0x4d409e81430226)) (q (w 0x7fc6ac8ac68a4f 0x1ac432588d90bd2 0x1e0441487a91912 0x2943dd87630fba) (w 0x225c1bc82328afb 0x12ac37184d91056 0x2c405780a90bce 0x2be06d86b08153))) (q (q (w 0x181632e85eb0cf1 0x10ec22e82711089 0x34e41924271891a 0x9c44e78c4f0a52) (w 0x161c2088103062a 0x39405587470b02 0x2714414800d09d2 0xf9c2938487091a)) (q (w 0x36a444a40ab814a 0x2ac40785270d02 0x18266db82718f8e 0x1e043588db91865) (w 0x9c4304878101b6 0x2ae3e380ab101e 0x85c2c082af1515 0x121c24687dd07ce))))))) (q (q (q (q (q (w 0x2ae1f380ab0a4e 0x12b401583a702a9 0x10143a387270072 0xa9c6ce81030552) (w 0x1ffc04584110f02 0x26cc59f82c30a7a 0xb043e38487138a 0x2ac00487df0b0a)) (q (w 0x3429383e70916 0x131403586968073 0x36c3c084d90e4e 0xb043e3882f101e) (w 0x271424385810822 0x161401c84d9189e 0x3405587df07ce 0x1f43c085270012))) (q (q (w 0x149c01c8c4f0582 0x1e041f3800d0156 0x143a01cc0ab0586 0x5dc3b1408b8d8a) (w 0x8341c6886e8157 0x3342628da902ab 0x2aa138c80f0e8e 0x364447487271442)) (q (w 0xb143ee81f90f02 0x1ffc0ba8d2c8157 0x1f1c64485e90e4e 0x3622055c80f0156) (w 0x1a8c243848d1b52 0x2ac05985271a72 0x344c7852707e2 0xfc2055c0b30012)))) (q (q (q (w 0x35c4447438d931e 0x10164d9883d106e 0x1f74304c2af110d 0x2ac4d981f9107a) (w 0x1bba055c0b30a4e 0x10c233cc7811b3a 0x17a429387811a2e 0x11e44aa8a048dbf)) (q (w 0x12343c086a90bd2 0x195437982528e73 0x1d8c23c84411a72 0x1aa441487a9077e) (w 0xf0c211899b091a 0x1e0406d8693084a 0x29401c880f0f8e 0xf0e5928cf284a7))) (q (q (w 0x36c349842304a6 0x135440787c70f02 0x1ce2129c039069e 0x203c4cd825305d2) (w 0xf0c08142538f8e 0x94c1e083dd12a6 0xe41a1834f09aa 0x203c3e387810d26)) (q (w 0x94e3e3880f0dbe 0x94a1e1c3a708f1 0xf0c4ef42538586 0x17ac58243c385f6) (w 0xdfc36e85430566 0x148c08185730ec6 0x346c083c3099a 0xf0424680390fba))))) (q (q (w 0xdfe293847d07ba 0x1241e1c5c50a65 0x258c2b981a911ee 0x2e1c478899f0dae) (w 0x221c2e88d911852 0xdfc41e8d7116f2 0xf0423e843100d6 0x1f7410185270126)) (w 0x47d8072 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10256632915856673923083),(1,109412251314170315234132010),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,981883686357368922),(9,80274013634694),(11,3568508561317665567577733999289327069268459530),(18,1121525515335147634),(20,72544072554542733112434802),(21,8080619704192298377230),(23,1058472920454586482),(24,14161666199),(26,14362787926),(27,16107626554),(28,131956093378674),(29,1058472920454709362),(31,986406528108871734),(38,136355549462588),(39,4766908530817115286564888622915607),(41,114363102224523),(42,1040455772025569427),(45,1751943688038268943),(46,420),(47,190229135450138),(49,72845898136035275971076235),(50,8892389092256384262289),(52,7248511035),(62,1117024662876241951),(67,1085484072455880847),(68,8006855315719552426126),(69,224307419332680),(70,31737992514565309171515449),(74,14362820694),(75,66528171884636),(82,67),(83,75264635128894884081246356),(84,69521315270104604231188594),(85,1080984319575875731),(86,9187564034427402395801),(87,47832447049754),(90,64987511238522682488291475),(91,856757880895007686586643243027),(93,1117019163707261062),(94,108208048433061136637419590),(95,2028404386586416956817021562208274),(96,136903090692231),(111,4766911016672049768654339180806282),(112,118477903405421912725274630),(113,616559127075475008566062153874),(115,8080583716077814079510),(117,116004315774998),(122,16107429916),(126,132506923581645),(127,15052993574142812373017),(128,12618090910408166268998),(129,14228750536),(132,1080990362124509283),(133,8892366588004559020166),(136,968389382498607239),(138,16617155269953007911884985071055224838),(141,50033080918045),(148,122407096840672632358789126),(149,2332724718724998253256490438705158),(151,1825580289944514897476308764278790),(152,119309226369078),(153,43985767284767),(155,1810649),(160,115456573587507),(163,1040453024387555530),(166,119311441690777),(167,72541379050624864860979214),(168,995413729243398294),(170,396364601266192399),(171,1035949424760234190),(172,127243907139973097386860582),(176,1842038774759350306),(177,157232243359766),(178,157232243359758),(179,157232243326990),(180,9187564043223495450739),(181,75264524660127114853007474),(182,132505044328590),(188,75262495293066586417733690),(189,7933045819780329840787),(190,1058462474557808840),(191,126456119214201),(196,91819019944070),(197,117570950790807954636660759),(198,98416089710726),(199,124804368777350),(200,222108060123170),(201,92918531571846),(202,95117554827398),(203,99515601338502),(204,16107659294),(206,131956831862823),(208,1121528812594897041),(209,9187577556224219463794),(210,66528306053219),(216,1324114369164140550),(217,1062978718636040331),(218,1117024664419942582),(219,41377110011418001719386098565645787250),(221,100066833784966),(222,15052993573043837698114),(223,126455112851590),(224,9150643533480191475826),(225,1121523315976634537),(226,1040418382992457758),(228,616566985831239838194300747983),(229,136355549855926),(234,13355924648406880313355),(235,1342130966965346314),(236,8486213926214160539698),(238,8523328107241766830103),(240,8892389103253648261258),(241,2914837795464362057750),(242,43435675926542),(243,8671010166567828144242),(244,130304208887976),(247,655389),(260,11289668611578937106450),(261,1414189110893436978),(262,48384350666774),(263,3689758685742200274969),(264,102816485367922),(265,513458190168809503),(266,8671010164368804855922),(267,100617327632498),(268,13873037025297109516376),(269,837769598330101906),(270,819754100241612915),(271,1058466322848080019),(275,50583642456090),(277,386577386038335467288934415984107809120282),(279,66499000698567076326113426),(281,1058466322915647630),(282,517972787932479526),(283,1035947771666677819),(285,8670960626971792859293),(286,284757040001736913736708644886),(287,472934041403162658),(297,8701748001008970314938574265827475),(298,9150548930945954291766),(300,9187564045425673175154),(301,1121528812595175628),(303,8486475169634681413782),(305,193528677400656),(312,1080981568514285599),(316,9150125523854927757336),(317,9187564044872695849074),(318,1121528812863414441),(322,75264524655623512742043762),(324,113652235457531251960594505),(326,8670956116774760267930),(331,71032472508611135775236211),(332,463919145969901590),(334,74962256293718162583183475),(338,136353804386393),(346,299612925268085654981729255458),(351,9187564043223831101620),(358,14020966784795390189627),(359,1288079526508879883),(360,1080984319642787974),(361,15089589791725851959306),(364,132506990575761),(367,136903225057395),(369,1121528814205796521),(370,66526628241468),(371,9187564043225978830963),(373,1085494517682487497),(378,12027664488512367419398),(379,12027736546106405347334),(382,136903762043084),(384,9187446939189165613191),(385,14631444624),(390,1080982120351064202),(391,270246766048395286),(402,1020097655131082324934474088473),(403,9187559539076192723097),(404,7626800084242881631041392283811894),(405,594276206368351686514341101707),(406,14832836817),(407,1049459124130234482),(408,7342448203917374709791),(411,1117005965138223182),(415,262473514573408822846990909450),(416,12175328519691929477130),(422,856755455849129258633535242310),(427,544999332760977464),(429,1121531011081502901),(434,1117024664419754118),(437,1666466566462398514),(439,131953878859832),(440,8855495625552529318023),(443,8486488680436583743642),(446,58830449360938),(447,3925257865064391933871252506945329667046006834),(448,1540279456911474758),(449,1062978719843827884),(450,47834259308566),(452,75264524642109967228846195),(454,66196621669706980796743814),(456,555396320233986056471557229193251877568522),(457,1504246261309063182),(458,50032745373715),(459,1504245711217672206),(460,355825057190371354),(472,9150602992287317287026),(473,75264524660120517112094834),(476,1712219),(477,1121528814205739153),(478,117112015798416),(479,121510733349021),(481,13355969689350956359722),(482,57491443542417847953778846112267059206),(484,265743168031678486),(486,1777755),(487,12470404365078758055954),(488,23623041104),(489,2312449737668424247285254487007254),(491,118211795902578),(493,120410819158130),(495,117112149532786),(496,120410953375858),(498,118211661160562),(499,120410684416114),(500,569518312498392242719450267763),(501,136903761952921),(502,1085484072322023622),(503,1288061931906916381),(504,986406529988247702),(507,6937391256114866212516770131591240),(510,5906038813),(511,544983388365463574),(512,517946946456313882),(514,4868347823490909365433087015411786),(515,8080651300866537078923),(516,1441238752646594590),(518,1121523864993980569),(522,846816880043695580120248672326),(525,50033618018335),(527,1558296054712582170),(528,1540279456911474710),(529,1540279456911376406),(530,1540278906820018198),(532,1040449725315334286),(533,986403230916870298),(536,986402131404865678),(538,2454453842597238586166346861051922),(543,34458075469069042502090775),(547,1612415116274950179),(548,3189129079498663883898924197566310465832894470),(550,100066095472694),(552,8892299034010014236811),(553,9187523502580646174871),(555,2434136767347830231678982132613144),(561,66526292623382),(563,48384350765078),(564,846820805547273054909689438226),(565,98968060395688),(566,819754099772031030),(569,50033617788953),(570,1121513419297931378),(571,977399330801049742),(572,23623073872),(573,986406530055766216),(574,479157454150338758170103348226886827401271),(575,132505379938511),(578,8080619774019407945867),(583,14315123812294747291714),(584,9187446934790850691186),(587,8154447287109207810198),(589,15052993575241854238749),(591,1116992773749702686),(595,66526628208720),(596,1058472919313989746),(597,986407080079573106),(599,7785373756),(600,9187460451637516640371),(601,126034796857422979273547858),(602,414375148263784470),(603,481935743771099215),(604,8486430102296889712670),(605,856725236946700818914455806034),(606,1288077327485624345),(607,94912114339021036592758839),(608,5301854230),(610,2080555022),(611,1121523864994152632),(612,66528171720760),(613,30790016974870),(616,194620672491619),(617,194621209395299),(618,15705333875),(619,129208120270962),(620,15705358563),(621,15436898419),(622,1288077325875011610),(627,66528238829624),(628,986406526230118514),(629,968387730009669767),(630,9187577558973267247304),(634,8707921672962383143112),(640,124807925784691),(642,247615514166455059375844483095),(646,1080966175754780698),(647,197919140266056),(648,197920146923592),(653,1116979579207753758),(656,1085494518957547689),(657,986399382491603098),(658,534855082268526168386226962446),(659,131956093444243),(663,8080642278820318175346),(664,9187564043225978699891),(672,69823546729544850863652978),(677,490950638600355874),(680,1058458625931436205),(681,75263602214811197378969750),(682,4685796232327918672635962653196402),(683,131957301805228),(685,8670956121173276180594),(686,8043748803866770071667),(689,175929981108279),(690,1666451723256750181),(696,132505379938449),(698,134705409843314),(699,1121528813870309490),(700,1116994974383554617),(701,432),(702,72542412077327681184808978),(703,134155586650226),(704,134154512908402),(705,1121528813870399654),(706,124258908258418),(714,75264155662188648540119154),(715,136905641074802),(716,1085485721588998279),(717,9150643533480057020530),(719,134704335847539),(720,136355885252788),(723,8043744285425212391538),(737,9150580474289180573846),(744,424),(745,14351864145614343323654),(746,8486466158039661658246),(747,14499438098204019736582),(748,14647012050793696149510),(749,213311967100962),(750,34458075482583139919085586),(751,14942159955973048975366),(752,15089733908562725388294),(753,224856839192610),(754,3449143),(755,1017933926738837618),(756,3514655),(757,3547451),(758,35063091961364546388115530),(759,8892389116448727556210),(760,30831297992210755663183878),(761,3318039),(763,3449113),(764,3514649),(765,3547417),(766,3186971),(767,63140358268550226789391943284380065826),(768,3318043),(769,8356652368420498398775396960296989),(770,130870426281325365985460266),(771,3514653),(772,7181131826),(776,1121530462063755417),(777,3547423),(778,472934040799182882),(779,4026990623),(780,15385098017863092363295),(781,14499591248083033849922),(782,3187043),(783,120960977133715),(784,3186983),(787,3186987),(789,3383599),(790,30238918754318),(791,193520154042445),(792,3547439),(793,3186995),(796,3350835),(797,3383607),(799,8670956116774760177821),(802,3547447),(803,927821796849270862),(804,3383611),(805,32989308665882),(806,16174096465),(807,6107562013),(808,172630506692658),(809,8154447287109207785622),(811,1080983769818849307),(812,490950639741206562),(814,3547457),(815,3187015),(816,2028471242300489109506482273075206),(817,14647165200672710262850),(818,517946396431958042),(819,3285329),(820,14942313105852063088706),(821,15052993570294320398402),(822,3318091),(824,19109802627393729415829663466943692834),(825,1103511116020621519),(827,3318099),(828,1080977170870493239),(829,8296332496021207130562548075782162),(830,265739867886166038),(831,3514703),(832,1080963976328306711),(834,1085496716705276043),(835,3187027),(837,711649014735487006),(838,14316285755842821373990),(839,116562259992721),(840,97863179329587),(841,3514711),(843,8523382166934332252302),(844,62871485180793112279236748),(845,1058470171944542347),(846,846853145309220565352855535686),(847,3514715),(848,1035908187906162790),(852,3514721),(853,1121523315372531878),(855,131951194357894),(856,2080587798),(859,3383655),(860,3449191),(861,11585073225236054728730),(862,1040445877024710791),(867,9187564043223227007144),(868,3416427),(869,1504253408134668358),(870,3813563557349565451057300626683036591835922438),(871,4021867635813772755010),(872,1116972981198831736),(873,1085495068109471917),(874,3383667),(875,3416435),(876,3449203),(877,3039585),(880,297140974714950986839901093940),(881,8486470661086043594866),(882,1053922586415644778),(884,1121528813869301819),(885,1062974317032202355),(886,963883580156223566),(887,47832447049742),(888,27506272499040244306853919),(890,66528171753532),(891,8597218685024632193230),(893,98967590600871),(894,986403230782185611),(895,1035945575932190859),(896,7785513052),(897,59378997092381),(898,1121528813869301820),(899,4243215057748501389391),(900,4243165518150721036314),(901,8523413693780991590568),(905,120410617757789),(908,8782565635006407006921443971874822),(910,391858252256043039),(916,927843783927250975),(921,8338914727845095194738),(924,1062225097410426388178673524791),(926,1504245711217672223),(932,981897980947316767),(935,1414180314733232157),(938,8523382168583600005267),(940,9187564045424532250829),(941,8523413695980551921811),(946,981897980946931738),(949,75263639076759851607670918),(952,30226503153601753919987734),(957,16174940269),(961,1414180314733232159),(964,819735405792378934),(966,837749804301860922),(967,1067469673812541582),(969,1085495068377948360),(970,50031738740750),(971,1085488471173865626),(973,981864992377716826),(974,175925820325917),(975,127008760782983),(977,1441218405171699737),(979,128657693171867),(981,986402131270672523),(982,1062978720179241074),(983,16175046861),(985,299613227610234533880162320418),(987,9150643533478043730034),(992,1058466322848104590),(996,108208048306936699987476518),(1000,963872582959571002),(1003,8670987641972486627383),(1007,842271545871089778),(1015,986406529451376754),(1017,132505043869805),(1020,927840490828922958),(1024,1058472920589369458),(1026,2028404386284037846894330958135302),(1027,75264155635162102235725938),(1028,1396146123604959254),(1029,1058470171944542394),(1032,1121523865061326963),(1033,986400482137440410),(1035,1116994972370542650),(1039,1017933926604423282),(1042,1035926881885814886),(1045,1058466323519627468),(1046,1117016966630621298),(1049,8080637788417044865139),(1055,9187564043225643262066),(1059,1058473471284658290),(1060,986407080079966322),(1061,1504246261309063238),(1062,1121514518809403545),(1063,9187451444438664429682),(1064,8892389116448727556303),(1065,113813011112078),(1066,2941249),(1067,3383583),(1069,270246216292581401),(1070,1085487920612253835),(1071,1288079525166702614),(1072,1058459725644046478),(1073,2941215),(1074,3449209),(1075,544999333566054455),(1077,124259646742642),(1079,720976),(1080,1842148176166322210),(1081,1010265461218737063579445616669),(1082,2892063),(1083,3959832618),(1084,63779392733266),(1085,544999333566283856),(1086,1288059732078313497),(1087,66527433523256),(1088,3088695),(1089,9187514494833447780466),(1091,58827899101234),(1092,1121528813937164460),(1094,124259109585010),(1095,517972787932512298),(1096,3481959),(1097,1053963273782313099),(1098,986372986695770134),(1099,1058466873409683663),(1100,100954161428869262558674958),(1101,990912328974811250),(1102,972895730972352647),(1104,127008090284239),(1105,8892389116448593272946),(1106,1121523315238363340),(1107,131956026343517),(1109,131951864815675),(1110,114363101986887),(1111,1040450275608043655),(1112,1121520566459342962),(1113,1288079525166702606),(1114,13651113095330338922551),(1115,932354533937168470),(1116,1121528813870309583),(1117,4206308038458818846738),(1118,1396182408629731366),(1119,1017931727581429874),(1120,118211527385238),(1122,1288059732078305294),(1123,75264635322574959376261330),(1124,2629947),(1125,32439351525418),(1128,544998783005163580),(1129,6107537434),(1130,103367400792108542871592982),(1131,129206643695786),(1132,32989308600346),(1133,3481935),(1134,1058472916629209118),(1135,9187564044875917443254),(1136,707150362641645626),(1139,132506923434157),(1140,3416379),(1142,927841589400092687),(1143,1040449725382910154),(1144,3481903),(1145,119311374590104),(1146,990912328639283339),(1147,445884951620042758),(1148,544998782736498744),(1149,11843201539279130247199),(1150,1585333595462557769),(1151,10552519497145680912406),(1152,3449175),(1154,7342448204467465871385),(1156,932325396946477086),(1157,7600896314770914009110),(1159,1062978718434410635),(1160,1117010367546597430),(1162,3416445),(1163,14315123807345938333762),(1166,986407080079843475),(1168,1589814654229069838),(1169,3416411),(1170,355825057190371350),(1171,119857371283486),(1173,8486484121853924925523),(1174,8117553800061971415155),(1175,8633787858466026315806),(1176,1121523865061097589),(1177,972895729294139506),(1180,972895731307700371),(1181,1121515066753458290),(1182,132505111175335),(1183,68312352552513623454531698),(1184,113813212414094),(1185,282270278373146871828672757766),(1188,986399381619105906),(1189,94909310753744483003056154),(1190,63777848918072),(1191,1777744),(1192,1035947773277192231),(1195,23623041053),(1196,6490618681125844504299610919084038),(1197,193522167373853),(1198,32342455320772237928316934),(1199,12618090910408166268950),(1200,1116979576859156510),(1201,1360145915297710094),(1202,1630414672786972770),(1203,1058466322847948881),(1204,1666398390298755122),(1205,1630362445917470759),(1206,8523364149785433104498),(1207,136349642858551),(1208,1117021362931564587),(1209,481935193209561117),(1211,113260235006030),(1213,1711434386572542012),(1214,10552519508142810456086),(1215,1049465171377447046),(1216,1612345298024710199),(1217,129207784136843),(1218,1058466322848465038),(1219,129207784038539),(1220,1121528812863561843),(1221,129207784546474),(1222,8634058129426230091926),(1223,98416425255046),(1227,986406529451647123),(1228,517946396499173398),(1229,990912328639144083),(1231,3481963),(1233,113260302041103),(1234,12322888959833724805134),(1235,720925),(1237,1044962121573064870),(1238,63777849147452),(1239,50031738740758),(1240,56628540162062),(1241,1058466323049865370),(1242,972895730905194646),(1244,1040449725315760270),(1245,114363102093451),(1246,14906680755344290578466),(1248,1085485721589465289),(1249,118211594494102),(1250,120410617782426),(1252,12618090908207934595091),(1253,157235464626198),(1254,539769060099315557196938428422),(1257,513460389258977294),(1258,990912325082046578),(1262,1017933926738862194),(1263,1058466322915647686),(1264,50029859676174),(1265,193522167414871),(1266,1121520564580032626),(1268,11437373169657520209951),(1269,963870386419859479),(1270,1292580927314640918),(1271,172627285393434),(1272,6107578442),(1273,2028466290842674116885172300431366),(1275,1099007517198532722),(1276,8634067138824709456076),(1277,837768498281513018),(1278,21475295261),(1279,136905372786896),(1280,47834058006550),(1282,1288077325875011598),(1285,1040449725517127830),(1286,190221619118106),(1288,8523382168583667310797),(1289,1058470170803519626),(1291,1085494518957400233),(1292,193522167308361),(1293,745560),(1295,19260997712),(1297,9187564043225643245683),(1298,15052993573043099418649),(1299,936862535235281035),(1300,3506207),(1302,1117016964482875506),(1303,71032952232058840738758770),(1304,8338874179505261527154),(1305,136351656902713),(1306,986407080079450226),(1307,118761685926023),(1309,114363102478471),(1310,1121530462130856089),(1311,968389382498762887),(1312,8486488679886492393677),(1313,8486475169637500305608),(1314,8486466158589753508040),(1315,1099002568590942322),(1317,1049465170840576134),(1318,1121523315976364201),(1319,1121520564311597170),(1320,986406527370879090),(1321,8560329705974331457736),(1322,1040455772629557383),(1323,1121530463808970968),(1324,193522167373904),(1325,972895730905047175),(1326,1080966172868272179),(1327,31133529501157608485175306),(1328,118761685672083),(1329,1058460275534192779),(1330,1012721393541574235948121702410),(1331,1810512),(1332,31243321878943707634555287773012210295862385197087),(1335,891425031574011810672575840326),(1336,1121530461929537689),(1337,986403780672577675),(1338,8707921672962785788108),(1340,1121528814205984976),(1342,8634058125577939419334),(1345,32040297801453765893636102),(1347,9187464955233519591538),(1348,1040449725516931207),(1350,990912328974688403),(1351,14631010397),(1352,579425459663930110651060027592),(1353,8338910223695174844530),(1354,1080993118353596618),(1355,986406525491798130),(1356,1080993118353457354),(1357,837756402579759239),(1358,1058472919582457970),(1360,1058472919582482546),(1361,114363101405199),(1364,1288114711418036255),(1366,14020966784803711713339),(1367,927827844632526872),(1368,13208386729564038815782),(1369,1017933924591100018),(1370,1666456664415027250),(1371,1116972981198831730),(1372,8634067138824910782578),(1374,9150566931048664883227),(1375,819742001720664094),(1376,972895727683526770),(1377,9187537010630480781426),(1379,1288061931101593614),(1380,1058473471284396146),(1381,113652309244507546731610184),(1382,1378133375638200343),(1384,916177787583101432530488442964),(1385,1085496717980950733),(1387,198468560125986),(1388,8892371093253520957623),(1389,8670956121169920614514),(1390,1058466873409495179),(1391,15054155518791203438630),(1392,127008761258150),(1394,3925385788800568782393503336359646221803044870),(1395,75264524651112766155096154),(1396,1040450275608019079),(1397,63475173277808086433841299),(1398,75264155639667351533183090),(1399,208914994790459),(1400,886401339703400408729478545442),(1401,13208337187767973437495),(1403,1666447868724928562),(1404,66526627987487),(1406,132506655072457),(1407,118761684885527),(1408,1121528814205984849),(1409,120960977158219),(1413,972895730904850567),(1414,1121528813870399704),(1415,1044962122311057576),(1417,1121523315238314134),(1418,136901546647641),(1420,1085496718383489169),(1421,1121520566325100658),(1422,1085496717980852429),(1423,8080637785666051260531),(1425,8670987640872774353051),(1426,1121523315976560841),(1427,1040450275608289415),(1428,75264524642109967430238414),(1431,1080993112984207494),(1432,21475319864),(1433,1017931725836279922),(1434,968374535803076759),(1435,828762947891413043),(1436,396360749754302478),(1437,1612416766616059942),(1438,108208048433055081739894822),(1441,1058472916428152946),(1444,968391028141899890),(1445,130306826453197),(1447,1121528814138876077),(1448,21475827765),(1449,195170025242658),(1450,1288079526509109279),(1451,1044962122311327951),(1454,71032915262005098922950770),(1458,1121515066619011186),(1461,1666395090622799925),(1463,8671005660219421343883),(1465,4206308040108220506130),(1466,4026982425),(1468,517972784979566618),(1469,14160715850),(1470,63140763971218915807341201539184787522),(1471,1612398074918617143),(1473,517973337956999210),(1474,1117012560395837527),(1475,517972786523103285),(1477,1058460275534569670),(1478,136905372598473),(1480,8855256894083367919638),(1481,30225580694789333429927951),(1482,10588822942266880737311),(1483,1338782651207984607975840436797446),(1484,108207753123015370616922210),(1485,544759813907237043329574289551),(1486,1044962120432017543),(1487,1044962121035997319),(1488,8043465012764586795031),(1491,1121523315305160857),(1492,128103306305670),(1494,136354006147224),(1495,1067467474789310662),(1497,124806650757288),(1498,517963990832963606),(1499,1950089428668301334),(1501,9187582063123053093072),(1503,1098993768202395762),(1505,1589833896957722674),(1507,8120918041),(1509,579421832554398342737652990090),(1510,1711427238203187229),(1512,102266795655222),(1513,123615100291544634567647238),(1514,208928684867637),(1515,122407096840658888262115334),(1516,175925820301337),(1518,745552),(1519,3247018815222519611406),(1524,120960977551507),(1525,8486470663288824971398),(1530,1288079523287638030),(1532,932331993881960478),(1539,1040455772025569414),(1540,1067467474789310606),(1543,1630427866859126826),(1544,1040455773166289031),(1545,131957301944492),(1547,1040455773166624934),(1549,8523413693780991590534),(1550,1058470171944542378),(1554,129206173646957),(1555,1116992770998689846),(1556,63779392602162),(1557,968387729405624455),(1558,7600896314770914394139),(1559,11437499272096421175334),(1561,1080966175754780699),(1563,8043600154838469697559),(1565,810742502202261534),(1566,1116994972370288697),(1567,132506856521900),(1568,8523328107792261324935),(1573,1117012564556595289),(1576,517964540790104090),(1577,8634112154473641828406),(1578,65289927304997658451706002),(1580,1085496716369961130),(1581,1058466873409249419),(1583,136905372827879),(1584,8043708259925788049435),(1585,753752),(1586,136905372598441),(1587,9150422816962517073970),(1589,990912328639144093),(1593,119857371389982),(1594,8120885328),(1595,1058466323049701515),(1596,111833718681875605451677746),(1597,9150638968851158327395),(1598,1116992773615460380),(1601,1035941176207327271),(1602,8043618172539943247899),(1603,1418681715068755994),(1604,428),(1606,1053944579600334891),(1607,1116994972370567226),(1608,927827290380279867),(1609,11437499272096353927190),(1610,7896044219949998620695),(1611,8486186851288941322263),(1612,132506722099345),(1615,11437373169657520111647),(1617,175925887426585),(1618,11437373171306787553299),(1623,1824012830908153922),(1624,224856839266338),(1625,491576),(1626,1837523629790265410),(1627,13872496542762075299913),(1628,15089981642828732096546),(1629,1712216),(1633,1040445877024596103),(1636,1058466873409659027),(1637,119858981961782),(1638,136354072559709),(1640,1058466322915647623),(1641,1116992773749694494),(1642,12470512453119216607250),(1643,117570471193471488694116358),(1644,1121530463808970936),(1645,262473514573408822846990909467),(1647,1085496717511073962),(1648,9187527987488173162550),(1651,117570471175457090184601610),(1652,1121528813869506649),(1653,8560329705974331482318),(1655,1612416773058781222),(1656,13283268087715086483494),(1657,136355549724761),(1659,123323642009943586420613158),(1660,1117010367815032890),(1662,8195009592078595304595242908794914),(1663,102265252978746),(1664,14942159955973921456143),(1665,6107389983),(1666,483384),(1667,113260167282749),(1669,13208332681419566997559),(1670,1747451634826797090),(1671,14955417426364607916704153666395979791),(1672,9187564045425673265355),(1676,10402127886),(1677,981871590654828571),(1678,1121528812259319953),(1679,5301854234),(1680,711652309847171095),(1681,1085496717980688557),(1682,753744),(1683,1121530462130839705),(1685,1441288232415395900),(1687,14630912093),(1690,75264524660114467851583518),(1692,413),(1693,206716307021912),(1694,1121528813870317752),(1695,1116992773749678110),(1696,199018785882147),(1697,7707602883516972952303497768403010),(1699,175937967849528),(1700,3689767689094104064034),(1701,8043618185727237677083),(1702,8080601732130087682126),(1704,136355549462585),(1705,1612413468081176614),(1709,175929981100087),(1710,1117005969499996217),(1711,1747463182584586274),(1712,111829881506892948957519927),(1713,8043185786288417079348),(1714,131952066830360),(1715,132506856521917),(1716,13208386729564038815799),(1719,94909827478753528142594168),(1720,131957100331051),(1721,927843788423381007),(1722,1080990368231252039),(1723,1117005967486820430),(1725,136349911810141),(1726,113260167405646),(1727,16107405405),(1728,8670987648569691291786),(1729,74961075593972016821092472),(1731,1058470170803527819),(1732,23623073880),(1733,132506990534801),(1735,1022435325195247754),(1736,416),(1737,23623065688),(1740,11807033219734508625975),(1742,131955221053455),(1743,9150422828507389165599),(1745,126456052187175),(1746,176473696845846),(1747,8670987639219748421766),(1749,963872585039945786),(1751,12483526717),(1752,950359037580492934),(1755,16107430041),(1756,16107413657),(1757,119860592615502),(1758,203417369329699),(1759,8120918103),(1760,1396146674501599247),(1762,359),(1763,57181517660198),(1765,544999332492271641),(1768,12618036865563303231567),(1770,1058470170803470504),(1773,15054128486197316149314),(1774,14316384944985584926754),(1775,1116979579207491614),(1776,58827899101210),(1779,710607809089796823097303867418),(1780,463914196288331787),(1781,1630361895557537869),(1782,136905372786893),(1784,1441288230401441847),(1785,8634112156672665083962),(1786,224308425990216),(1787,1819512527466618890),(1791,126454307012669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe44d984d500a9 0x156293848b0736 0x14240d38963006d 0x122c035839b00aa) (w 0x174447884d5107a 0xde01c85271366 0x36bc32885670b99 0x1563ee848d0946)) (q (w 0x23a402a86970e4d 0x34e46c8837d0de6 0xccc24380371ae2 0xb0401c883d0916) (w 0x15f202ac5271366 0x149c202439b9866 0xccc16080550072 0x22aa02ac5270916))) (q (q (w 0xe9c2534405877e 0xbec59283a3108a 0x121c2468037080a 0x1d6c40787dd0a4e) (w 0x122419983c2806f 0xdc1e0847d1852 0x34e42e886a3133e 0x13546b888870eb6)) (q (w 0x1f741018527107a 0x13345e140378072 0x36040a383c106fe 0xdc664834f1366) (w 0x1f741018527001a 0xcc44ef40378072 0x2a8c1c243318f82 0x1e041e080db098a)))) (q (q (q (w 0x203c1ee868f0586 0x1c9c16087c707c6 0x59406c8cd686ff 0x1f743d4878102ce) (w 0xf0e0528c890bd2 0x17444788b9312c5 0xf0c2ed4405814a 0xb143c0840503ea)) (q (w 0x203c41487a90126 0xf0441e8b8707c6 0xf0e01c837f0fba 0x80c01b81090ae5) (w 0x364436b83c30f8e 0xdfc3ee83c1107a 0x30cc0a740378072 0x123417d85230213))) (q (q (w 0x277c035807f09b6 0xd3c3e08d811992 0x1c9c34780370a52 0x149c00683dd06fe) (w 0x15602a80378072 0x1543e3820310ed 0xdc4d980391ae2 0x266202ac7dd0a4e)) (q (w 0x1ce21bfc26d0196 0x67411a82e90586 0x20f44078253106e 0x15416087c71336) (w 0x149c01b89b31912 0xaa465142538072 0x1d1c69c86550f8e 0x67411a82e902f6))))) (q (q (q (q (w 0x241608c1b106e 0x26cc41e803909aa 0xdc2938055138a 0xe34153417b84a6) (w 0x133c1be81cd02f6 0xccc1298c1b106e 0x135402a82c10916 0x2401b89b3107a)) (q (w 0xde01c8527001a 0xb0c16087c70cf2 0x30c2604055901e 0x1e0402a83e307e2) (w 0xdc3ff85270586 0x20f2055c0ab00ab 0x9c43ff417b899e 0x36e41cd42538f02))) (q (q (w 0x15401b809304a6 0xc341f840378072 0xdc1f18527001a 0x1d1c0658b9084a7) (w 0xe6a138c7c70f02 0x94c13880b50172 0x1543ee85270126 0xdc1f180ab0072)) (q (w 0xda055cdb7006f 0xf8c1f84037858a 0x2e440618681101e 0x1f7429380ab006e) (w 0xea01bc03900aa 0xf0455a403981e2 0x2ae0f988d880ab 0x10ca05acd030fb9)))) (q (q (q (w 0x2944ae40b981ca 0x94e052860281e3 0x12138c0a50bb1 0x2942ef4005814a) (w 0xe6e05285e0871b 0x198a1e1c0a514c9 0x29433443dd814a 0x11f6052891687e3)) (q (w 0x186a253c0a50cd5 0x2942e94527814a 0x15f605285d68acf 0x2df22e9c0a50cf5) (w 0x29437045d7814a 0x177e0528a688bb3 0x19c22f0c0a517ad 0x2945e94603814a))) (q (q (w 0x19460528a5e8c37 0x1b3a331c0a50f65 0x2946574669814a 0x19c60528cb48cd7) (w 0x34021c8c0a50721 0x2946734679814a 0x1a060528cd68cf7 0x17fa24dc0a50935)) (q (w 0x29409745ff814a 0x1a5e0528d42825f 0x343a367c0a51285 0x29409446df814a) (w 0x1b860528a248253 0x2fa39cc0a515c9 0x29440240bf814a 0x5e05280168eb7)))))) (q (q (q (q (q (w 0x6f222bc0a508ad 0x29411541bd814a 0x1ece0528dda8457 0x379a3ddc0a510e5) (w 0x29407f47cd814a 0x236052808c81ff 0x2e5a3f1c0a512b1 0x29415a47e5814a)) (q (w 0x11260528448856b 0x123a3f3c0a51a91 0x29408a448f814a 0xc960528324822b) (w 0x15ea052c0a507a5 0xf4e3e3819d176e 0x1fae3e387e984da 0x1e0439381731a8d))) (q (q (w 0x1f1c13687eb0196 0x13a23f5cd390caa 0x1040b147ed85a2 0x184c2fd8017118a) (w 0x36244b786ad0cba 0x123407187c70e8e 0x271406180f901da 0x1ea441484e9090e)) (q (w 0x28d421d803707c2 0x52c6c440e382ba 0x215c2fb86a3020e 0x32c42d887d0c1a) (w 0x35441fe410784da 0x1d8c0838747150e 0x10ec07181130276 0x66416087c7146a)))) (q (q (q (w 0x41e174892481c7 0x1e0407d814d085e 0xd4416087ff0586 0x122c4e280c30666) (w 0x38c16887ed0d5e 0x1faa071c03707c2 0x14ac2eb414b8582 0x286c190849313e2)) (q (w 0x1f5c41e81cb0b46 0x67427d84f9099a 0x364402e89150d72 0x20dc08187c706be) (w 0x20a445082f90582 0x66617480e3103a 0x1c9c44c81731b39 0x322425b867f114e))) (q (q (w 0x2074188803b107a 0x6643ff82e901c6 0x10cc21b83c107ae 0xb461b281b48397) (w 0x20f42eb81df1849 0x12dc48a8333066a 0xf044148d9113e2 0xb4450d84930b46)) (q (w 0x1abc0e5831505fe 0xf5c0cc87ff103a 0x10dc21983c107ca 0x19ec26041cb81c6) (w 0x1c9c0ba87810bb6 0xd3419d849317aa 0x20743d488291436 0x322434f867f0ffe))))) (q (q (q (q (w 0x15ec32e8d91122a 0x52c3e3874701c6 0x6640e580290582 0x10cc17483c107ae) (w 0x20741e680e3086e 0xba46a9402981c6 0x11840fc842f0b0a 0x179435c874704a2)) (q (w 0x67402e826d1aa2 0xc4061883707a6 0x52e16087c70052 0x1184074807d0f01) (w 0x52c45082c10052 0x372c2da88448333 0x16040d385871356 0x132c2f281f9049e))) (q (q (w 0x9b4450843b00ba 0xc406181990e8e 0x52c16087c70052 0x139c0a084ca8297) (w 0x1d1c07487808283 0x1ea441487710982 0xa406180e3103a 0x38e0a587ff0f8e)) (q (w 0x3dc3c08d9d0989 0xa4061814b01c6 0x38e0ae8c848053 0x242a046c4e10119) (w 0x4e428640f782ba 0xd44245814b8226 0x52a0ccc2c50582 0xe820a5c2c1058a)))) (q (q (q (w 0xd44028814b08fe 0x110c6b7414b87b6 0x364448088e90702 0xbec3d5809500ba) (w 0xb141608a9d13fe 0x11fc02983c10fde 0x122c1ed83ed05d2 0x5fc395405386a2)) (q (w 0x14c520800704b6 0xf6c3f7885d08fe 0x10c2029c3510916 0x1ec39341cb86a2) (w 0xd44029843105a3 0x1441a8885280a7 0xde44dd433580a6 0x52c162800d045e))) (q (q (w 0xcee02981390582 0x13645b78b3502a1 0x14419d810310d6 0x3409c822f066a) (w 0xb1416080530296 0x14c0a5819882a3 0x295c63a8c668333 0x10442c081f90332)) (q (w 0xe9c19683790206 0x5444dc83a1012a 0x1440a5822f066a 0xb0416280530272) (w 0x1c5a029c351001a 0x3ac242414b90ba 0x1c34011801f012a 0x4641c68c1715c2))))))) (q (q (q (q (q (q (w 0x258c3878191034e 0x1c4401e806b0102 0x15ec318885d0e42 0x644220866a8047) (w 0x22dc1d38d2510de 0x81c01183a50742 0xabc4438de103fe 0x217438887210e4a)) (q (w 0xd4402984d509de 0x100c20340238296 0x3ae18288a108a2 0x14c07588330045) (w 0x105c37f8b1e8047 0x52e0298351001a 0x30c24487af0ca5 0x32242f4870f02ce))) (q (q (w 0x217403580510102 0x8c0a580951382 0x1c4c692415186a2 0xe841d3847f07aa) (w 0xd44011814b012a 0x1c32011c2c102a2 0xe9c2a387170e06 0x2c7c09c89bb0dd6)) (q (w 0x1a6c26d80eb1066 0xd44006885d0046 0x44c286802380a6 0x8c16840eb827e) (w 0x54608c88d88297 0x3ae075814b0395 0x121416d82f90655 0x23041ce414b86a2)))) (q (q (q (w 0x52c01887ab05f2 0xd440068b1f06a2 0x8c075813900a6 0x27b426e40238582) (w 0x356c420405381b6 0x1bf2075c7c50fb6 0xd44018839d1182 0xb440e5414b8396)) (q (w 0x52c17c81030f5e 0x122c1ea83510912 0x1ac377414b86a2 0xd40e5807b0e2a) (w 0x1ec38780230296 0x287a03dc1cb0102 0x2061988a05074e 0x136c1d38a671135))) (q (q (w 0xd4434d823316de 0x1d320a5c07b00a2 0x8d4391419983de 0xba439987251b46) (w 0x1c42e83a50baa 0x514028802306a2 0x72e0a584d900f6 0x52c26c87330dfd)) (q (w 0xb46011807b028a 0x252a195c0db0f8d 0x15ec2f581390226 0x52c011807b028a) (w 0xcd65bc87dc8663 0x1f6c3b082ad0801 0x44c1688331066a 0x5140a581cb0272))))) (q (q (q (q (w 0x814128414b80f6 0x150c2a387028397 0x15c0898b790efe 0x8c3b683a1074e) (w 0x4e43a6805106a2 0x1ec0a2813f0ede 0x7141598de085a3 0x44c3a6876f05a2)) (q (w 0x52c09f81450272 0xacc46c42d180f6 0x2bc64687510f6a 0xb440a281390226) (w 0xd440a589b9006a 0xcc6011807b00a2 0xf0444b848d0969 0xba408980db00a6))) (q (q (w 0xb441d083a7074a 0xcc401189b9006a 0x52c03d805106a2 0x31d42dc87ca85a3) (w 0x1e3c415867305a2 0x1a6c2a188d709fa 0xe8401a83a70662 0x1440a589b9074a)) (q (w 0xd44011807b00ae 0x8c6648da68047 0x1465f48023031e 0x185c1d582310c29) (w 0x15e63a84e710fe 0x1cca03dc3e1090d 0xc2c5ce414b9666 0xb466e28ab08463)))) (q (q (q (w 0xebc2a681b303c1 0x78609c85228367 0x6f2198c1131a3d 0x35420e85d30d96) (w 0xc5c1b38660866b 0x16c42b4824c8677 0x272436f434d84de 0x30aa1a8c8d505e2)) (q (w 0x30cc286436581f2 0x75619e81d487a7 0xa4614880470525 0xfb632582450d61) (w 0x142201c5670bb5 0x12166688407869e 0x375225ac4d71461 0x44c33244fd9766))) (q (q (w 0x15a621e89f28a1b 0xf1c05b86f10882 0x1a4c2f482f10e0e 0x79205bcc890d3e) (w 0x2eb441541e585e2 0x29743e345b99142 0x37b417e8a568bef 0x144c0b488888ca7)) (q (w 0x37b417e8d3c82d3 0x19cc11c86528ce7 0x1aec46485628ce7 0x1bae30a85ae8d37) (w 0x1ac403a81210735 0x1efc07f82d3098a 0x32242f482cf0f0e 0xe4c1b18d2481ff)))))) (q (q (q (q (q (w 0xd8e644867f0752 0xe4e0b280750789 0x11f2070c57d01c1 0xb3c33d85050896) (w 0x40a1e2cc890bd2 0x6e460845058a9a 0x1bf622c884e8de3 0x15bc2b384e50bb5)) (q (w 0x1bfe0c18203039e 0x19ba381c4d7161d 0x153c6c5466f8afa 0x10a404488a08e0f) (w 0x1c3617f81028113 0x2efa1a5c34b0a45 0x634516471387ca 0x136441647ab831e))) (q (q (w 0x1fae21d88a08faf 0x10023f6c9c30205 0xf5c23a47f19a36 0x2036018842e900b) (w 0x129a407c58915dd 0x394371482f8bc6 0x87610e82a69067 0x11de21b84770871)) (q (w 0x120602c848106b9 0x1c66183091795 0x1ac457f82269073 0x9c433a8340844f) (w 0x108c18b83d084e3 0x19d624e8671037a 0x186a421c1131129 0x193443f484f80ea)))) (q (q (q (w 0xba43e4485390de 0xc4127842f04ce 0x336c4f840318186 0xfc4361850e8f93) (w 0x216e09086b090b3 0x217600d801d0469 0x21a6023804906f9 0x174a436c5e10321)) (q (w 0x206220ec0d3083a 0x1aca2e9c799014a 0xabc5ba487387e2 0x9440fc869090fb) (w 0x272a348c1ab1a16 0x55426248858c26 0x139c2e38cb29117 0x10822e3c27718c6))) (q (q (w 0x21942f28901069a 0x226630a85ac869b 0x7402083670d99 0x13146318693062e) (w 0x21bc644820d0d62 0x1b365da8799102a 0x21bc3fb87910675 0x10400e888b18c6)) (q (w 0x1a4c21086b1098a 0x2c6a00ec20d1912 0x2ed43e9433b87b6 0x17a432a8016913f) (w 0x197c24745f98bf2 0x1a4c080831707ee 0x4066448c6310de 0xeac34e868708f9))))) (q (q (q (q (w 0x240446d86cb0932 0x1742e88c6310de 0x7425c820c87ef 0x59402481e488fb) (w 0xeac6e8812b00de 0x184c48088db0d96 0x1744631886f01b2 0xbc414c857b00ba)) (q (w 0x123e1c686248533 0x2ce2312c1770ea1 0x2204617465f8226 0xa622d9c50b0b66) (w 0x1f3c3e887d50f16 0x36c64946cb8fc2 0x220601b86ae8fa3 0x33cc41b88290531))) (q (q (w 0x229e02e86b9088e 0x1dba454c4431b25 0xe6a365c0950d96 0x234c0de80d301b2) (w 0x1ee2080c101047a 0x1efc06d87870532 0x111c14c48ab81b6 0x11f245bc05d0d72)) (q (w 0x5dc38b447d9156 0x60c0c081f69157 0x2306669876e8303 0x13e06d804f0f71) (w 0x200a461c4431115 0x110c3d8883b014a 0x1efc1fb48c5803a 0x2e5450248c98f72)))) (q (q (q (w 0x233e302857a919b 0xa2c36748d383a2 0xe6c35a428b844a 0x2d442ed48d789a6) (w 0x239669d883091c7 0x32c4475c44b094d 0x28642498a1b05ca 0x22cc3ea87e10c5e)) (q (w 0x60464486a90bd2 0xb962bd863100f2 0x162c15588670361 0x129c2ed86230a1e) (w 0xe6c2b3857d0d8a 0x8439e42ab803e 0x33f4336838d0682 0xaac4b181f7051e))) (q (q (w 0x347c4be8123023e 0x1f4c4108a1906c6 0x1e40c082e5102a 0x17a433f86a90c62) (w 0x3644644857b0dae 0x12da147c38709de 0x1f6c4f188fd086a 0x124c6c987d50fc2)) (q (w 0xb9609381210c5e 0x30c50d803b19f1 0x347c2608b5505ca 0xa3c64485e90d52) (w 0xb963358190851f 0x197457c8a1916a2 0x32242bd82af0d52 0x1e6440a87d31042)))))))) (q (q (q (q (q (q (q (w 0x115430a428f851e 0x1cdc61e84c90b5e 0x162469c86e70f16 0xabc35d43418fc2) (w 0x49c68f44358f96 0x12de157869a88ab 0x1cfc625827711f1 0x36f4080450f9042)) (q (w 0x10a404a8565078e 0x1b5c061806b00da 0x13bc6c889af0f2a 0xa3c3a44101824e) (w 0x162e3f580948afb 0x1f84454849318c6 0xa3c64486a90202 0x356c3dc41018afa))) (q (q (w 0x13222bec7cf1006 0x305a311c7e10af2 0xa3c394466d8312 0x24fc55084fc8d37) (w 0x1aee26b800d06a6 0x40c17d8515108d 0x1aec55b8217111a 0x295458e88011142)) (q (w 0x1e3235dc4d7142e 0x1c5c1db8599144e 0x40434d830512da 0x1a6e67c8d928203) (w 0x340c0808d390d46 0x1ca60ae82c68203 0x1ac4b141018202 0x1d2628483a3034e)))) (q (q (q (w 0x53422d80871715 0x2284182850f0112 0x1be44328218810f 0xabc2af85470b96) (w 0x2545c282198b12 0x1f4c1578821010e 0x21c1db871e810f 0x7c0b3408782ba)) (q (w 0x176c20286790d02 0x81c0ff86130322 0x206c443857b1bc2 0xabc40a8799010e) (w 0x234c40d40878fa6 0x90415780870d76 0x1f4c14787f5102a 0x69c2d940878202))) (q (q (w 0x228460b8b570876 0x143e1378d04851f 0x1f4c41080870f7a 0x11543ff40878202) (w 0x16ce3ee881d0203 0x33e2080c1010fb9 0x363a35dc43b1142 0xa7421489b906a6)) (q (w 0x110c45080948df3 0x21c05a47958876 0x11e2043c087103a 0x1eca05ac3a9093a) (w 0x9cc2f186e18dc2 0x9cc0c847eb816a 0x45608a87b284e7 0x2cc432d86a9016a))))) (q (q (q (q (w 0x324169838d04e6 0xb4e3f5827884e7 0x1d4c6d784a10de9 0x152c33580968cb7) (w 0x35cc1b18b510322 0x1e2c3e787e11432 0x1974294815d0faa 0x219e69c86a30af6)) (q (w 0x16440ff8c7917a9 0x1304598827304f2 0x347c0898123023e 0x90441887b11006) (w 0x34e4379857b0cba 0x238a36bcd910dae 0x1cc3fb87910d02 0x19642e548a980f2))) (q (q (w 0x16245a886f50cb3 0x19744548181055e 0x34e4379857b0c62 0x2ae15780aa91a7) (w 0x219c36b88d302ca 0x14a4043857b0c26 0x18a61c6862890cf 0x1baa469c8d31a3d)) (q (w 0x32cc373844f056e 0x15e43c58d390c46 0x13bc375c7e10b12 0x62c68648e390ce) (w 0xabc2608cb310ee 0x1ec440187cb0406 0x37c29148fd9062 0x14a446940df98b6)))) (q (q (q (w 0x240e43388e311fa 0x25a4227849d0cc1 0x23e44a6812301ae 0xabc25b89990daa) (w 0x357419b86550406 0x1fdc3c8857d0f72 0x219c47188fd1206 0xeac13a82e4896f)) (q (w 0x13bc63a805718c6 0x1f843c587d50dab 0x21c2f7809519f2 0x1a62433c7dd096e) (w 0x261c395881300c2 0x33ac0dc8ab706aa 0x40c28a8ae1108e 0x285c5598ad3103e))) (q (q (w 0x18619885ef09ae 0x60402b86811abd 0x364373863111ca 0x222c68f8d390af6) (w 0x18402bc44300f2 0x17bc04a886709de 0x6f2030c4b7010e 0x1a8c30d8331816a)) (q (w 0x222c69c86b100ea 0x20c43d88813898a 0x254030804f1186 0x219c25b80870bde) (w 0x18602b8094809f 0x135c1f088bf0381 0x21c277884500c2 0x13e0278867096e)))))) (q (q (q (q (q (w 0x1a1c33583170d39 0x1a4c24c85db0322 0x185c5148af904ea 0x18622182af18ea) (w 0x11c43fb87911006 0x1f3c04385ef012a 0x2b244c1832e8bdf 0xbc2f38261131e)) (q (w 0x1ffa130c4d70076 0x13e25b804f0bde 0x87c1df8d9f04c9 0x121436882fb0a02) (w 0xd3c1db8c41073a 0x1d2a10fc0231016 0x8cc1ce82a5120a 0xd3c39583b7043e))) (q (q (w 0x1d9a10fc851012a 0x1ac17d8ac7077e 0xedc119839d090a 0x2cc432a88570e56) (w 0xd3c3f0821f04ce 0x2e7c285887a843f 0xd3c2428051074e 0xefc6d788d0873b)) (q (w 0xe762c4839d091a 0xbac42880950886 0x13c043821f069e 0x1ac1d3865e843f) (w 0x10ec22f828d096f 0x228418286f911de 0x2112146c34f0b72 0x12dc14b445f843e)))) (q (q (q (w 0x220458f8cd1096f 0x110c011834f006e 0x87c22f828d012a 0x10d210fc087009e) (w 0x1d9c2918113190e 0x80c04a80db0cfa 0x87c3f087cb10a2 0x13c043834f05d6)) (q (w 0x39c3068aa8851b 0x214404a80db069a 0x117e1a786bb0f6a 0x1406157844311a1) (w 0x121402884b70911 0x2542808443091a 0xd3c10f845f10a2 0xa36146804f010e))) (q (q (w 0x1f21a6c0db0699 0x79c027821f051a 0x12d2027c087009e 0x135c40f83db1686) (w 0x87e157897a83cf 0x35ba146c65b0fc1 0x5742bd85eb0dea 0x12d64f187e088bf)) (q (w 0xaaa25bccf90c45 0x258c1b181810eba 0x286408c8123023e 0x35f44698d1f00f2) (w 0x18c469c86a309de 0x17ac6b780f70af6 0xa346d7857b08be 0xd0207bc04f02ba))))) (q (q (q (q (w 0x15ec32e8b511156 0x11ea146c4ef0fc2 0xd0609c84870696 0x2cc21a5c01f01c1) (w 0x1954351845f8fd6 0x258c139834a88f7 0x48c08f80790982 0x1ec440188411a3e)) (q (w 0x15ec31882411062 0x123c0d8434b882e 0x48c08f8181003e 0x347c03c84c112c6) (w 0x18c412084ef11a6 0x7c262448f8af6 0x22a434084050a03 0x21dc46c85db040e))) (q (q (w 0x1ff40e882af16a2 0x195424787f70f22 0x13c1a582079a72 0x123e0de87b28697) (w 0x2d4091815f0786 0x1ec44018d1f1026 0x17a469c86a31062 0xd2c04a82071912)) (q (w 0x3de02780f7051a 0x1f2c103c2030c11 0x34e432a80eb0fc2 0x2b42146c0f7009e) (w 0x1a2427284df05ae 0x48c08f80050556 0x347c0c08363003e 0x286403c84c112c6)))) (q (q (q (w 0x17436c8d390d46 0x1bac20b857b0c62 0x13bc2be80eb051a 0x34e432a808708e2) (w 0x12da00fc04f01ee 0x2542be828d00ae 0x3dc69c8655003e 0x1264334401f89de)) (q (w 0x129c22587b281ef 0x9e2146c0b51432 0x2cc444381ff08d2 0x322432a8693055e) (w 0x24c3aa80951a72 0x13541208a550da2 0x21043f080870046 0x145c3854279809e))) (q (q (w 0x6c3ad42ab96ae 0x1f4426e8a050246 0x17a42f282ab012a 0x9e43e58c8900ba) (w 0x135441887b10fc2 0xc7c42c401b809e 0xd9c2c484990b5a 0x1f5435d8c6310de)) (q (w 0x9e669c86e709de 0x8c60b87550311 0xc7c33442ab94aa 0x162424c85ad0b96) (w 0x34e437986e7055e 0x17c420242d786ce 0x61443b431f84ea 0x364598831f863e))))))) (q (q (q (q (q (q (w 0x74417489c9041a 0x23941d382d70e92 0x13bc2218c7513c6 0x1a8c2bd86310cba) (w 0x32243498d390dce 0x25400d82790482 0x13c26a801f0556 0x163411f420d810e)) (q (w 0x15e443784e710fe 0x8fe277878b0d76 0x2284098826f051d 0xa3e65b832884f3) (w 0x278c221834d0b12 0x1a8c02e84ef18ea 0x9e404a8d390dce 0x6c106823f09aa))) (q (q (w 0x220200dc01f009e 0x6c043802314aa 0x83602784d5003e 0x174221834d0f8d) (w 0xa7404a820d108a 0x7c02784d50036 0xabc4b888ce8037 0x6c12087e11062)) (q (w 0x363c505401f809e 0x83601183e10556 0x46415683ed0f39 0x37c211fcd390caa) (w 0x195439582af02ee 0x1f8411f87671a72 0x1ea00fc01f0f96 0x318c358848d0226)))) (q (q (q (w 0xf8421d8a0b0186 0xda42ec42799142 0xabc69280690b9a 0x19d2155cd390de6) (w 0x110421e82ab0bc6 0x1a4c0898269112a 0x322435883c90d46 0x2be2155c0db1a72)) (q (w 0xb5e3a98daf0942 0x22143564329803e 0x123440b834b9b12 0x13a403d80c301de) (w 0x11c41f08a8911c2 0x33e436a434d8f9e 0x6c194834d012a 0x1e2c3ea801f010e))) (q (q (w 0x63c41643298f9e 0xd3655c89d51126 0x1504061843b0695 0xefc25184a51386) (w 0xf84544834d091a 0x13a4077872c8697 0x32cc089811904ee 0x6c0438daf1a3e)) (q (w 0x37821a6c329003e 0xd343fe8c2d1922 0xd36194804f02ba 0x3bc2468d771b11) (w 0x34e4274807b0d46 0x13c1a6834b1a9a 0x6c04383e11512 0x1fdc3c880608697))))) (q (q (q (q (w 0x11c42778057069b 0x254194801b010e 0x1f3202bc01f0696 0x30cc1178ac7091a) (w 0x1ea441480370ec6 0x1ffc194c15d00f2 0x6340c785e68697 0xf2606b816686cf)) (q (w 0x1c5a02bc0570e51 0x275439b878d1882 0x318c24682d70b8e 0x83404a84430046) (w 0x11a642186b085af 0xc7a25bc7a500c1 0x90427784b703a2 0x11a406980d91662))) (q (q (w 0x34e432a86e711ca 0x13c16b844308e2 0x15c043820d012a 0x502106c01b003e) (w 0x10ec1378a0b0186 0x506450803f07c2 0x27ac4ad844d0ea1 0x254221846901b6)) (q (w 0x57469c86a30282 0x15c00f80870036 0x110c234401b841a 0x131442786b0803f) (w 0x35c068839a80af 0x1a042ed405780ae 0x5060b28181010f 0x20a46b882af0c09)))) (q (q (q (w 0x542106c57b0fba 0xd940bf4151855a 0xc7e037816485af 0x382226c8a70129) (w 0x504091811f17b2 0x542608d9d1a3e 0x19540ae824102fe 0x18c464485e91a72)) (q (w 0x20a43d487ff0af6 0x1ffc22681b5082e 0x136c405444d8036 0x2864225869688d3) (w 0x16242498bdd1436 0x1f543f087d30f9e 0x12de69c86f30d46 0x139e41084551005))) (q (q (w 0x2d44291c54b0b95 0x1e642c480b5055e 0x1bcc351865508aa 0x36ec10f44559a72) (w 0x1bcc25b84e708aa 0x82457b421f9a72 0x347c0898099090e 0x3e450984970982)) (q (w 0x136c120817f000e 0x1c0b087b4800f 0x1b2c1468b510c72 0x1e2c3f087d90f9e) (w 0x1a8c32a815d0faa 0x6c02e86d91a72 0x173407b85ca800f 0x28642c480b5055e)))))) (q (q (q (q (q (w 0x34e437986a30a52 0x2d4432c85cc81ef 0x3dc3c88337055e 0x1bcc32a85290dae) (w 0x62c2ed40f79a72 0x80c13488770982 0x20c43d887cb1662 0x152a0b0cd390caa)) (q (w 0xabc5a885cb0f0e 0x5842c48d5b016a 0x195400380f70afa 0x2b4c69c86f30d46) (w 0x6c26d8529043e 0x33340938708800f 0x1f84157880b1042 0x112c227869681ef))) (q (q (w 0x1bcc2498bdd1436 0x11a43e941619a72 0x14a43ea858902c2 0x12743cc854a843f) (w 0x2d4457c85cb095e 0x1bcc32a8589055e 0x151c40743379a72 0x87c19b834f0a7e)) (q (w 0x1bcc29484db01ee 0x1e003801b1a72 0x113207bcd031039 0x211426d817f06e2) (w 0x1c00d87dd01ee 0x87c157804c843f 0xeb2003c0070fba 0xa3404b8d250a92)))) (q (q (q (w 0x18dc31c86670cd6 0x37ac692404d8c6a 0x16bc3f3844b0cc6 0x90413785630c46) (w 0x15bc051804d0412 0x1b643648b510512 0x197435486e70d72 0x21e469c805d1b22)) (q (w 0x37cc2bd85891912 0x1e2c3f087db0fb2 0x33433a404d8faa 0x101204bc5e3012a) (w 0x48c08f81ff0ca2 0x1ec44188de1110e 0x134157883b1082 0x148a10fc01b000e))) (q (q (w 0x32cc379849d04ea 0xcde1578d3915f2 0x614201444d8f4a 0x37844438123023e) (w 0x9d42e584e3089a 0x5469c8cb30de6 0x20ba226c2af02fe 0x1f0c3df87870512)) (q (w 0x1264137827518a6 0x32cc37386b9093a 0xabc69c805d15f2 0x87c2c4844d0b12) (w 0x1e00d8007009a 0x32242f483ef02a1 0x26c0ff80be809b 0x1a5a05fc6b10c96))))) (q (q (q (q (w 0x54623c8d89063a 0xe8a10fca5b02fd 0x57c05243ef88fe 0x3e40bf444d83ca) (w 0x5dc3b3445589d2 0x2a4088878c88d3 0x179a054c02307c2 0x8c1f08111031a)) (q (w 0x224c0c644979566 0xe9c242418d8b0a 0x12164f18a59091a 0x1f84410807913a5) (w 0xfb4659449d800e 0x186430544b78f96 0x2dca273c2af10be 0x19543c18b310136))) (q (q (w 0x148e305885711d2 0x10ec1d389331b05 0x2ec3528d9308f2 0xd944108ccd0c32) (w 0x139c291816500d6 0x208409382af1062 0x127440182410fc2 0x208409384b7000e)) (q (w 0x2ee00d87e1055e 0x192c65980d316e5 0x90405d80950d62 0x20841578127096e) (w 0x2ee00388310fc2 0x5fc14680150735 0x49409083658d46 0x1f543c587d31a72)))) (q (q (q (w 0x205469c8364893b 0x49c091811f0f32 0xf3410f4365893a 0xd9463087d3043f) (w 0x5407043cd82ba 0xb5c035816702fe 0x17a413b8241082e 0x47c3cc8c891966)) (q (w 0xf3415781270246 0xd960ae836518c2 0xf3600d80bb1a3e 0x87e3e9821f0f9d) (w 0x26c11188151175 0x1ac43258cb31a06 0x87c15783650482 0x1c05d801b079a))) (q (q (w 0xad62d282b4843f 0x286c5ee8161016a 0x1e2c3ea826f0d46 0x19546a58d5b0fa6) (w 0x2baa1b2c5291a72 0x2adc1f280e514c2 0x227438b87dd0d0a 0x2f74647843b074e)) (q (w 0x38c08984931436 0x356c1b28c610fa6 0x34e432a815d1a96 0x1c05d8d1f01c7) (w 0xee41d04365843e 0x1cdc5a48103068a 0xbe43e987b50196 0x3821dcc0c308ee))))))))) (q (q (q (q (q (q (q (q (w 0x9dc3c3809b0086 0x2cc46ad864b11b2 0xd942be83b9055e 0x1ac40b2806b0032) (w 0x322432a85e901c6 0x1c20b821f1a72 0x1a6c3e940198176 0x38e69c86a30087)) (q (w 0x1863cc881500c1 0x25405d80e3024e 0x38a05dc0070032 0x17a405d81650156) (w 0x1b3a00cc0191912 0x327c4f48125035e 0x1f4c3da857909ba 0x2ae003801b0fb2))) (q (q (w 0x18609380611041 0x18446c81f302c9 0x32242f480e3055e 0x186003821f012a) (w 0x176a05dc5dd0499 0x48405d80e38cf6 0x10ec11340bb824a 0x2ec0d7c4931436)) (q (w 0x1ed42bc8b510ac6 0x1f543c587e10fa6 0x34e432a805d0bca 0x366205dc00700c2) (w 0x378410fcd4b024e 0x195407580bb055e 0x6603080191a72 0x2ae3f08b510155)))) (q (q (q (w 0x87c26e841b0f79 0x179400c80950156 0x322402e86550bd2 0x1f8200cc0611a72) (w 0xbbc172406188aa 0x121c055c3c10702 0x1f5467c84b5091a 0x1a4c35187d90f16)) (q (w 0x34e432a8b511912 0x2ee04a81130fc2 0x12242b3848d1bb9 0xccc024809901b2) (w 0x1954238844d014a 0x87e0898d390de6 0x6408980610175 0x35ca030c01b000e))) (q (q (w 0x2a603584e90152 0x2d4405dc6790321 0x34c113cd390caa 0x59406180a9012a) (w 0x32242f480610d62 0x1f540ae8019000e 0x18600d87e10f16 0xe5c1b0804904e1)) (q (w 0xd543eb40a9934a 0x11543b386d10946 0x13a43f7807b01f2 0x93608983e10a5e) (w 0xbc40af80d90151 0x322433f8803118a 0x6f2138c83b0f62 0x1a46318d2506d2))))) (q (q (q (q (w 0x1224035848d0786 0x14a4138834f0f82 0x47c091811308e2 0x1ec44188c890bd2) (w 0x1a44b8860480d3 0x9342bd80950482 0x1a641882af0232 0xe340c884e5066d)) (q (w 0x1ae422388c501b2 0xabc659827500ba 0x11c42948485069a 0x34e4351811f0246) (w 0x110c472814084e3 0xf04231815f01b2 0x9c426c881f105a 0x34e437380950226))) (q (q (w 0x15ec3188c890bd2 0x934659806904ea 0x172a034c2af0232 0x1a20a0c4e509c6) (w 0x18400c80070036 0xa4c11182d280d3 0x182c42b88e90d46 0x20c41578163061e)) (q (w 0xccc1cc424d8f62 0x2a6c1df82e91136 0x13a45f589c30872 0x9041c3824d0186) (w 0x26b2126c3e102ba 0x1c4c246843b0b0e 0x1b442ad88970956 0x125c08884d91b1e)))) (q (q (q (w 0xabc12688030046 0x50445d411187c2 0x1bcc13a809b049b 0x34e465986b10c96) (w 0x44615782410222 0x1bcc06982230499 0x34e465986b10c96 0xabc0348111012a)) (q (w 0x1c00d824100c2 0x27c36f40618032 0x524034c4cb098a 0x30c3da878b095a) (w 0x41c42441118f9e 0x156c1bb8110820f 0x13a403d89c509b2 0x11c400d83e10e66))) (q (q (w 0x1842bc80070032 0x27c2ee407b8226 0x25406d8cb30996 0x1e2c3ea800700f6) (w 0x1ee03085790f6a 0x12943a941118d62 0x5341a483fd1136 0x32c25587370876)) (q (w 0x1ccc26c81110186 0x1ed400c80070036 0x252088c0610af2 0x1ed403d8111015e) (w 0x394368407b80c2 0x44c56d84e901da 0x356c1f684d918fa 0x32cc01f8733047e)))))) (q (q (q (q (q (w 0x2be69c8655055e 0x5043d882ab0f95 0x2bc04a8d390de6 0x1ec1578cb31466) (w 0x1c00c801b00c2 0x19c418b83808223 0x57c24383c30782 0x278c63a8895091a)) (q (w 0x4446ad87871222 0x1a8c32a81130246 0x50464486930bd2 0x2bc04a8d390de6) (w 0x1ec1578cb31466 0x6c003801900c2 0x9d404d88ba8033 0x12dc1f6864b0d62))) (q (q (w 0x32cc37981410032 0x18403d82af1a72 0xbe40be4007800e 0x6e3e681648033) (w 0x1860a689b50205 0x8bc66f81570959 0xf840068a5115b6 0x58c08980e680f7)) (q (w 0x39e19c81e4815f 0xe9c1de894f1021 0x44600389ff0a26 0xafc089808f02b5) (w 0x8e420986b111fe 0x10cc69e8a570186 0x32242f484591446 0x1c16f85310ae2)))) (q (q (q (w 0xf1c15787d2811f 0x99c2c38cb30ada 0x17436c8d3d14ae 0x25467584cd129e) (w 0x4444ff83a7011e 0x1a047c0070a26 0x153c37d411193fe 0x3f44008a750386)) (q (w 0x144c01284d71592 0x5f61818110804b 0x1c120e1cded0205 0x1d92117ca8f1b5e) (w 0x7b4117815b0226 0x103c62f8c3f1ace 0x4442b8883f0816 0x144c047802502fa))) (q (q (w 0x2cdc149408f800e 0x1f1c15784008223 0x1f4a0adc6570fba 0x23c2d9417d97ba) (w 0x8be03a83c8811f 0x2541c58b7b1485 0x1a4c5ee88d5098a 0x8e650d843b1912)) (q (w 0xc441f9801513e5 0x290c21b852507d2 0x25406c80b6847f 0x8e4061815f047e) (w 0x10ec1c989890242 0x286c2f4869f0756 0x1f3c2498c8917ba 0x2de3ea878b0fb2))))) (q (q (q (q (w 0x49c15784930e11 0x27ea05bc007016e 0x175a11cc27d1276 0xea41d5823f8ef6) (w 0x2f7450d86f3074e 0x1f543e784931a72 0x49c3b2424d8b46 0x1c04780b7049a)) (q (w 0x545258436816f 0x1cfc070840d08c2 0x48c08f80c30fd6 0x90420b8d1f0982) (w 0x1a8c3fa88150f32 0x34e432a87d31662 0x49e2618aac802b 0x25445b85df0876))) (q (q (w 0x1e643e98529002a 0x19fc3798655102a 0x1a8c05a8c890d26 0x563fa88191a72) (w 0x82c4b181ff0ca1 0x2fc0ea811f00f2 0xabc00a881b099e 0x364431885eb0d92)) (q (w 0x20643e980070af6 0x1fd440a8799011e 0x14742484015816e 0x2fe2af85610a9a) (w 0x756091811f0ca1 0x82e05f85710e3d 0x19fc054424d9106 0x34c06c8c891a3e)))) (q (q (q (w 0x93404a85d305e2 0x1e6440c852900f2 0x3cc37140a98fea 0x97c2a9843281e7) (w 0x1cfc07780ad08c2 0x20543cc82670fd6 0x38430d811481df 0x258c04d8123035a)) (q (w 0x215c315897d02ca 0x3bc59888cb0caa 0x74430286ad016a 0x2064120841700f2) (w 0xabc3fa88150f32 0x54054881b0fa6 0x2a605b8007011e 0x2ab425384c30839))) (q (q (w 0x10ec220843d016a 0x195435186f30cfe 0xbc469c8c8907ee 0x5405480950ba6) (w 0x20643cc88150fea 0x1c04780b70fa6 0x5440e8101002b 0x33544f840158e52)) (q (w 0x108a047c4171436 0x25417880db037a 0x141cd8689011e 0xe5431782cf045e) (w 0xce435185e90d26 0x1ed43ed8d391912 0x1f543c587d90f9e 0x14c422e82e6811f))))))) (q (q (q (q (q (q (w 0x288c1a482fc8153 0x2de05484870912 0x36bc21d8b2711c1 0x2382070c7051b12) (w 0x38425087530462 0x44c0b288570d46 0x1c2898471016e 0x325413f816881c3)) (q (w 0x1c0ae80e10982 0x384130816a81c3 0x1c3e7815d1ae6 0xac1d3856081c3) (w 0x144c586842701df 0xbf42cf84328203 0x140a08acded0ca6 0xe2428984d50202))) (q (q (w 0x1f3c0ae84d51ae6 0x295a080c0e1000e 0xcb4015824d8aea 0x144c2b083a719d6) (w 0x15d41d3802a84bf 0x1b4c138ca5713fe 0x2ae44ff8c3f19d6 0x4046b9857704be)) (q (w 0x1c0ae851301c2 0x38600a87dd0f9e 0x2cc4080c26702d1 0x1c13bcd390caa) (w 0x1d8a155c0e104fb 0xafe619801b8036 0x42624683bf0211 0x53e6198d7f029d)))) (q (q (q (w 0x182c47485b70221 0xc340898b2702ca 0x53c1a080df1102 0x1464294815d0212) (w 0x37e27f8079055e 0x260c084ca950911 0x37c3788b2f06aa 0xc9206fc007006e)) (q (w 0x272c2df88570b0e 0x2c4c28380c304ba 0x12341df845d05fe 0x316c0f083150a52) (w 0x103403c8747029e 0xdc41486af06aa 0x1c118852902ba 0x5415580e101be))) (q (q (w 0x12341df82be81bf 0x44641487a902ba 0x5746198d7f0035 0x220200dc8290f52) (w 0x314139414f8de2 0x6c1a0814e83c3 0x1c28c84d50222 0x38415580df00f2)) (q (w 0x215c23d401b802a 0x1d1c01e81e11396 0x13543d48829029e 0x1c06f801b081a) (w 0x6e15580e1002a 0x1c9c3a3817707a5 0x32242f4815d097a 0x1ffc00d82ab012a))))) (q (q (q (q (w 0x2c04015401b8556 0x2b6424880791696 0x16541a5403d87c2 0x150206fc00707c2) (w 0x44616d82dd08ba 0xf406f88931101 0x1c13083e11512 0x40c1ed8aec807b)) (q (w 0x2cbc0dc84a915c2 0xd241aa880104b2 0x29345598a4f1baa 0x9fc66c40df89ae) (w 0x40c138857511e6 0x97c0778ab914a6 0x3be06f851300f2 0x3bc57e82711619))) (q (q (w 0x90410640ef80f2 0xf400380ef01be 0xf600a80e10036 0x2bf44fc824d1619) (w 0x123455c81c305b6 0xf43ff80df0dd2 0x5400380e10036 0x26243d781028037)) (q (w 0x12340ab8d890876 0xbf44c48102807b 0x37e26d8ad306ee 0x1cf42c882f30fc9) (w 0xf04199856d0ae6 0x37cc43484870912 0x26401e80df0fb6 0x90468f84c10226)))) (q (q (q (w 0x1b64644867f0f16 0x1f6469c86a300ba 0x177c2618696807b 0x1b042c38a6f099e) (w 0x36ac2208527147a 0xa64178843b087a 0x1ae405a803d012a 0x1a8c379867f0d26)) (q (w 0x1f6469c8c8900ba 0x11c42d187d50f16 0x1164521403d800e 0x11744c440e187aa) (w 0x44c3d7879681df 0x3bc07081031a3e 0x53e00a801b000e 0x1bcc32a82cd18c5))) (q (q (w 0x208c24741579a72 0x7860de82988373 0x6e42468b0303c9 0x48c1e1820d82ae) (w 0x1e468f83630226 0x1a8c2f486b9088e 0x25469c8c8900ba 0x1c00a803d029e)) (q (w 0x3243f1403d8036 0x13040c088290e8e 0x18c419380791a3e 0x1c69c857b0caa) (w 0x32600d803d0fba 0x36430d882903c1 0x17a41b184c502ca 0x5040f0414f9912)))))) (q (q (q (q (q (w 0x1bc1cd82af016a 0xbc44e4814f00ea 0x1a4c69c86f30d46 0x1ae422388371912) (w 0x1f74064809500ba 0x75201ec01b007a 0x1ff4443896303fe 0x59408980df055e)) (q (w 0x18c464485e90f9e 0x1c3fb87fb0af6 0x23640ff808680eb 0x1cc15781f310ee) (w 0x1f3c3fb8075010f 0x2abc61640758f22 0x5742628165019a 0x21c38d8c890bd2))) (q (q (w 0x1fdc00a8075012a 0xf43ff87cf0f22 0x1dac229403d8036 0x13a419789c501f2) (w 0xeec521407587c2 0x36242e4843b0a8e 0x28d41ba8bba810f 0x123444d818d13f2)) (q (w 0x215c48a86a3010e 0x1d408981650c16 0x136452385850b0e 0x1f741d38717017e) (w 0x5741f080f30056 0x32610f8d1e810f 0x1e2c3ec8087012a 0x41a043c0790faa)))) (q (q (q (w 0xccc06180f90ed6 0x57424584e9138a 0xe9c05f40cd87c2 0x16140fc89ee81bf) (w 0x41e1f080df09b2 0xba444d83330e79 0xc341808439094a 0x41c19481391102)) (q (w 0x182c30788e911b6 0xac066811302ca 0x1e41f080f31106 0x2e341df402b810e) (w 0x111c30d820c819b 0x1a8c35c811301b2 0x17468f84c106c6 0x21c01580951a72))) (q (q (w 0xf400d800700f2 0x1ec26c402b802a 0x1d407c85e70c8e 0x1ff203ac0f309d2) (w 0x23a414a81d1017e 0x24203dc7cf0c16 0x1fb454d802700ce 0x30c0358beb0872)) (q (w 0x15c403d816302ca 0xabc03a81130e36 0xf8444187cf02ba 0x33da013c0070ffe) (w 0x73c0f981f10786 0x168c157860503a2 0x1e443e787f70482 0x1ae464485e90af6))))) (q (q (q (q (w 0xf4013809500ba 0x6c01587fb002a 0x1a4358401b800e 0xe9c13380c303de) (w 0x27fc0b48673022a 0x9e3da87cf0f16 0x10ec1738a23090d 0x36c502811302aa)) (q (w 0x17a4013809509ba 0x11c43e787b51912 0x1c92013c27d000e 0x1eea015cda312c6) (w 0xd441cd812b0752 0x11044e4838500de 0x36c50284dd045e 0x1f3c3da847d05e2))) (q (q (w 0x5743ea878b0fb2 0x1a4c2f48d390d46 0x62c346403d9912 0x35cc0d589b10982) (w 0x1ed40818ad31be6 0x5743c587d90f9e 0x136c02e86b90b46 0xb434c406981c2)) (q (w 0x10dc033851f1496 0xb609887511022 0x209c1c884991bb9 0x15c33d8609106a) (w 0xac2b8802d0406 0x46409180c30302 0x11c468f84c100f2 0x19fc69c86f30caa)))) (q (q (q (w 0x1a42bd86311912 0x3840818ad306be 0x1842015c4db01de 0x1cec133802d8b0e) (w 0x80c1bf8b310ade 0x1ff43fd87b9099e 0x1a40818ad30056 0x34e432a80ef01c2)) (q (w 0xae26d805d0db2 0x36c15781411025 0xe6a02bcd390de6 0x272406c861b063e) (w 0xbc405a8813037a 0x15c3e187bf08fa 0x34e4351815d088e 0x1ae464486930bd2))) (q (q (w 0x320c3e8405780ba 0x25401e80570f72 0x9c02e85e50056 0x9e00d8015000e) (w 0x104430f88f5031d 0xf544638433146e 0x204428c81028057 0x9c3e3402b8056)) (q (w 0x9c3ee403d8036 0x9a408f840280af 0xabc59884010522 0x34e432a87a91052) (w 0x17a4117857b0bd6 0xf402b82031912 0x9e01387ff004e 0x107201ec01b0e51)))))))) (q (q (q (q (q (w 0xfdc0de843b024e 0x1ed43df8471016a 0x195401f80950f0e 0x19fc69c86f30d46) (w 0x25417880a51912 0x1f0c3dc8787007e 0xf54386405788e2 0x318a033c433086e)) (q (w 0x118425540699afa 0x1d60c7866c80df 0x29c203dc875015d 0x110c03d40878b2e) (w 0x1c0a03dc34f090a 0x19a052c5150a42 0x3b403a40af829a 0x288c44b407581ca))) (q (q (w 0xbac3ac85311056 0x143205fc34f10a2 0xf2c11689b30dfe 0x15cc2b781a90782) (w 0x132c2f286d90fa2 0x39606d820300ba 0x40a052c4d70149 0x3ce26b81e715a6)) (q (w 0xedc6c58baf14f9 0x15bc1fc83ce81f3 0x6bc40c41078ae6 0x130464182508233) (w 0x48e0d787f4823f 0x221a093c18711ad 0x202095c1ff0562 0x1412040c3c1091a)))) (q (q (q (w 0x19bc17a41398a3a 0x53e06d80d701a2 0x1f4a0aac2230d9d 0x36c04a8733011e) (w 0x93a047c4d90f6a 0x6ac039825102aa 0xe346fb41558082 0x35c0af89b1008e)) (q (w 0x2034030416981a2 0x18608182f9029a 0x19140b1815502cd 0x23543e741558c26) (w 0x35820b1c7d90fa6 0x33220c5c0dd1506 0x277c48483a714ce 0x278c2c541d5930a))) (q (q (w 0x78664486a918c6 0x27c20ffc58902c1 0x2b043c6420d878e 0xd0c1bc889a843f) (w 0x3542b4422d9422 0xeac50d89f101ba 0x1a4c3e7817d02c6 0x1b641e38dbd1912)) (q (w 0xd5458f416380ba 0x2e209fc00d027e 0x187c219423187c6 0x1a441c2424d87c6) (w 0x37a4652812701ba 0x14a40d582f11a16 0x17435c857b0c8a 0x97650d83f6824f))))) (q (q (q (q (w 0x173212fc4a11799 0x128415989a7162a 0x22d2130cd390de6 0x1dbc3be892f12c2) (w 0x9ce28e810284e3 0x1564058055112d 0x10ec22288a10069 0x4a6094819084fb)) (q (w 0x9fe00382411181 0xe3214ac17306dd 0x2d24030429981ba 0xac60b98dae8557) (w 0x9fc68287171966 0x5d469542b384de 0x34e432a82af0482 0xabc69c86551be2))) (q (q (w 0x9fe13f82b30fc2 0x17042de836b0ded 0xafe12082c68567 0xb3e27284df0add) (w 0x371a159c4610565 0x142c49842d38356 0xba41e084f91852 0x94406184370866)) (q (w 0x17435c857b0c8a 0xbbe1f9845685bf 0xd3c1b88a9500a1 0x56e0ad878080a3) (w 0xbce26d82411016 0xbce17980270f01 0x1c9a17ac46105bd 0xbcc3ee887d1aca)))) (q (q (q (w 0x1224035808085e7 0x2061a787c11366 0x1c9c4c082e903a9 0x57440584cd106e) (w 0x75602e86b9057e 0x49c01a80e900dd 0x21f441b87ff0e8e 0xafc179824103aa)) (q (w 0x17fa037c27f0fba 0x286c24983fb063a 0x20a440e84af17ba 0x19541578b310f52) (w 0x1f740378d390de6 0x7562668b7e80df 0x20205ec0bd0345 0xcfa179c4dd0226))) (q (q (w 0x137421e89f1024a 0x40a17cc035078e 0x13141ec806b10c2 0x16640b484330f1a) (w 0x14a425881af0062 0x17435c857b0c8a 0x1a143ec81ab0f16 0x202c3e98a1b0876)) (q (w 0xbe413f806f09b6 0x1f4c0be8a1b063a 0x1f543b7880b0e2e 0x184c1c385290482) (w 0x17cc4db0af6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,10256632915856673923083),(1,109412251314170315234132010),(2,1805962143481282566),(3,16644522015),(5,98967590600839),(7,98967590600843),(8,981883686357368922),(9,80274013634694),(10,119860593377311),(11,435608955238972847604334823372807269957642),(12,8670938105125499658439),(13,113262181408799),(14,927789907588669462),(15,986354844686344214),(17,14698537099),(18,75264524660127114785833074),(19,113262180851743),(20,131955825270898),(21,616563963406010338278819594355),(22,1121514517064523893),(23,1058472920454586482),(24,59489240974911546821687636308655530022),(26,14362787926),(27,16107921555),(28,8671010164365583343730),(29,1058472920454709362),(30,13825949727),(31,986406528108871734),(33,12987624840460242468922),(38,3959676957),(39,1117021915707818015),(40,1080993118353580239),(41,3210102802481504575514),(42,916146661580637557451899428914),(43,5050889509923626730718228717682719),(45,1751943688038268943),(46,420),(47,190229135450138),(48,968390482010407065),(49,72845898136035275971076235),(50,8892389092256384262289),(51,8523382169133892862102),(52,113260167364686),(55,1080993118621745207),(58,8523364149783419871370),(61,71032472508575397955493910),(62,1117024662876241951),(64,71032472508593539897548831),(67,1121513417552896114),(68,1040449725315358862),(69,224307419332680),(70,472926894779105337),(71,4746653361939104872796741085421591),(74,14362820694),(75,58492968928515302833575016622564040729),(82,8892389116447519326322),(83,75264635128894884081246356),(84,9187564043225978822771),(85,6937106526278979338240560225222690),(86,9187564034427402395801),(87,8523382168583398432918),(90,23622967373),(91,616566986015761324875904663667),(92,972895731106128019),(93,3689583020616311783439),(94,7261719206000008070234621592002630),(95,75264524660127114852950131),(96,136903090692231),(100,542252195393335264318257905695),(102,9187564037728286408861),(111,75264524660118316544573521),(112,75264118759691102709203144),(113,30225174866419711819833354),(114,4766908537161503903782619054530591),(115,3948067152569081389070),(117,11807033228537045106794),(119,1121528812796452979),(120,3948053620326769246214),(121,596758131850837812301245366386),(122,16107429916),(123,131956025548831),(124,8892384605701469159569),(126,132506923581645),(127,6715024713830700933145),(128,1121528813869490233),(129,14228750536),(131,916177787546131378791088799762),(132,8855495625552529277082),(133,8892366588004559020166),(136,9187519000632232583282),(138,75264524642103917632733299),(140,8486484176829505855514),(141,50033080918045),(143,767592345192441855355444781078),(145,8043748803312181567514),(147,71028598223926865468809271),(148,30226503063528112105152518),(149,63229099728949),(151,222846737750257574251306500102),(152,119309226369078),(153,43985767284767),(155,1810649),(156,9187564046525453377748),(159,8670956120620299018355),(160,25502195772),(163,1040453024387555530),(165,8338914727844826472562),(166,119311441690777),(167,193140409412957761349448032266),(168,114860939893693500724314196),(170,130870426294835065087320086),(171,16710860859),(172,127243907139973097386860582),(173,8855419042366148034675),(176,544999333700599899),(177,38219726954197442889527173948455206967),(178,157232243359758),(179,157232243326990),(180,262474420308425724203454652439),(181,75264524660127114853007474),(182,132505044328590),(188,75262495293066586417733690),(189,1080992561147732067),(190,119859250331706),(191,126456119214201),(192,20267163662),(196,91819019944070),(197,4125794409231288888138392282597397246993645578),(198,579424250811919991410277793906),(199,124804368777350),(200,222108060123170),(201,92918531571846),(202,95117554827398),(203,99515601338502),(204,86871888232478),(206,131956831862823),(208,1121528812594897041),(209,9187577556224219463794),(210,66528306053219),(215,118203607146522),(216,1324114369164140550),(217,1085496716705767610),(218,1117024664419942582),(219,41377110011418001719386098565645787250),(220,123323421144404062571716684),(221,100066833784966),(222,1837523629521952844),(223,126455112851590),(224,9150643533480191475826),(225,1121528813870285000),(226,1040418382992457758),(228,616566985831239838194300747983),(229,11437499269896189689875),(234,1612413474523897911),(235,1342130966965346314),(236,8486213926214160539698),(238,8523328107241766830103),(240,1040445325859299420),(241,2914837795464362057750),(242,463918595677175822),(243,71032915284526946693070962),(244,130304208887976),(247,655389),(255,544998783944786011),(259,63229099728951),(260,11289668611578937106450),(261,5050916749440637140021448926969946),(262,63228026216522),(263,3689758685742200274969),(264,102816485367922),(265,513458190168809503),(266,8671010164368804855922),(267,100617327632498),(268,8892267458778668662843),(269,837769598330101906),(270,465521978768795551508016021619),(271,534855083596993508710563070010),(275,4464562444494226735119),(277,47189622319132747471766728702609825818),(278,8523382168583600185458),(279,1288072927828500487),(280,986407080079597715),(281,1058466322915647630),(282,517972787932479526),(283,1035947771666677819),(284,616566985314582368297614721082),(285,8670960626971792859293),(286,284757040001736913736708644886),(287,63143218375517312339117699236176166984),(294,990912329042026643),(297,1020099166066955370942114816029),(298,9150548930945954291766),(300,9187564045425673175154),(301,1121528812595175628),(302,4206308057152865558598),(303,208914457518109),(304,136901546172445),(305,193528677400656),(312,7505105642341250392962945882972190),(313,1121528814004502732),(315,1121528813869490235),(316,8523382168583599439903),(317,9187564044872695849074),(318,1040445325590601753),(319,16644522039),(322,75264524655623512742043762),(324,113652235457531251960594505),(325,4206132396422405898246),(326,1837662170134642767),(327,511825889608658945858178486160667854905398),(328,1414163272303001611),(330,1080966175821799480),(331,71032472508611135775236211),(332,122406949217166702147682314),(334,74962256293718162583183475),(338,136353804386393),(341,7933032308978427805810),(344,102265252880445),(345,7505108117011849831872943969165362),(346,299616854277035434073016172578),(351,12483543095),(358,14020966784795390189627),(359,203417369485362),(360,517972787999858726),(361,57181517660215),(363,8486470661638013960313),(364,132506990575761),(367,5050854846392788943917650935169062),(369,1121528814205796521),(370,450411094860005410),(371,9187564043225978830963),(373,1085494517682487497),(375,527398728199910118375115259928),(377,86446867058562753167286303),(378,5050852361142391573011155040747558),(379,12027736546106405347334),(380,581901339336546373295715860535),(382,136903762043084),(405,1080963971965771799),(406,14832836817),(407,1049459124130234482),(408,15054128486197383323727),(410,55497297295264351977437296352259489815),(413,1121520566727778418),(427,544999332760977464),(429,1121531011081502901),(433,5302231054),(435,8080642258478279213170),(446,58830449360938),(449,1062978719843827884),(450,47834259308566),(452,75264524642109967228846195),(454,1823976541990764550),(458,50032745373715),(461,1841990940500246534),(462,39050758155080653800114281304336261208),(472,9150602992287317287026),(473,75264524660120517112094834),(482,20106601902536183983818464085584109591),(488,23623041104),(491,118211795902578),(494,1787984033285242952),(495,117112149532786),(496,120410953375858),(498,118211661160562),(499,120410684416114),(500,569518312498392242719450267763),(501,136903761952921),(503,1085484072321990798),(504,1824012830304206920),(511,544983388365463574),(512,517946946456313882),(513,3689583020615439302662),(514,264949393729511753329133477906),(515,1058466873409659014),(516,1441238752646594590),(522,846816880043695580120248672326),(527,1558296054712582170),(528,1540279456911474710),(529,1540279456911376406),(530,1540278906820018198),(532,1040449725315334286),(533,986403230916870298),(536,986402131404865678),(538,94909827244530060749135898),(543,34458075469069042502090775),(547,1612415116274950179),(548,389297983337219435691907687651816637612038),(552,8892299034010014236811),(559,106397278492697938893226009),(563,48384350765078),(564,1116976829959176220),(565,98968060395688),(566,819754099772031030),(569,50033617788953),(570,1121513419297931378),(571,968387732626915470),(572,23623073872),(575,132505379938511),(576,1053958324973297819),(578,12987566294214372171863),(583,15054128486197249040460),(587,8338914727846504489074),(589,1837523629790265373),(591,1116992773749702686),(596,1058472919313989746),(597,986407080079573106),(599,7785373756),(600,9187460451637516640371),(601,126034796857422979273547858),(604,8486430102296889712670),(605,856725236946700818914455806034),(607,94912114339021036592758839),(608,5301854230),(610,2080555022),(611,1121523864994152632),(612,66528171720760),(613,30790016974870),(616,194620672491619),(617,194621209395299),(618,15705333875),(619,129208120270962),(620,15705358563),(621,15436898419),(622,1288077325875011610),(628,986406526230118514),(629,968387730009669767),(630,9187577558973267247304),(634,8707921672962383143112),(638,1058456975187476648),(640,21442557231111),(647,8120655927),(648,197920146923592),(653,1116979579207753758),(658,534855082268526168386226962446),(677,490950638600355874),(680,1058458625931436205),(682,4685796232327918672635962653196402),(683,131957301805228),(686,8043748803866770071667),(689,175929981108279),(690,1666451723256750181),(691,1751918947952836614),(696,132505379938449),(699,1121528813870309490),(701,432),(703,134155586650226),(704,134154512908402),(705,1121528813870399654),(706,124258908258418),(715,136905641074802),(716,1085485721588998279),(717,9150643533480057020530),(719,134704335847539),(720,136355885252788),(723,8043744285425212391538),(737,9150580474289180573846),(739,8120893465),(744,424),(746,8486466158039661658246),(747,7707612789455434058513330266013768),(748,36272091640008665385730100),(749,213311967100962),(750,34458075482583139919085586),(752,14942272545964605792262),(753,224856839192610),(754,3449143),(755,1017933926738837618),(756,3514655),(757,3547451),(758,35063091961364546388115530),(761,3318039),(763,1080966177365057587),(764,71288207874337424463977372383640207370),(765,3547417),(766,3186971),(767,7707563265203885106126945597710370),(768,3318043),(769,2332739578539273610330769466179618),(770,130870426281325365985460266),(771,3514653),(777,3547423),(778,472934040799182882),(782,3187043),(783,120960977133715),(784,3186983),(786,819739254552182812),(787,3186987),(788,1346594981489491974),(790,30238918754318),(792,3547439),(793,3186995),(797,3383607),(799,8670956116774760177821),(802,3547447),(804,3383611),(806,16174096465),(807,6107562013),(808,3800479667736824397834),(813,837755300718993466),(814,3547457),(816,2028471242300489109506482273075206),(818,517946396431958042),(823,1472695771055865862),(824,224307083714632),(825,1121528813870309557),(826,123323421648806121728303126),(827,3318099),(828,1823976542863245327),(829,14351814606019314769930),(831,3514703),(832,14351832620417824284678),(834,1085496716705276043),(837,711649014735487006),(839,116562259992721),(840,886458763679773548575596142614),(841,3514711),(847,3514715),(848,1035908187906162790),(852,3514721),(853,1121523315372531878),(855,131951194357894),(856,2080587798),(859,3383655),(860,3449191),(862,1040445877024710791),(867,9187564043223227007144),(868,3416427),(870,8043298378478862458902),(872,1116972981198831736),(876,3449203),(877,3039585),(880,15054128486196712144921),(882,1053922586415644778),(884,1121528813869301819),(885,9150422830153904996410),(886,963883580156223566),(887,47832447049742),(890,66528171753532),(894,1121514519010951282),(895,7504776309181013238409391975317510),(896,7785513052),(898,1121528813869301820),(899,1085496716705505425),(901,8523413693780991590568),(908,8782565635006407006921443971874822),(910,391858252256043039),(921,8338914727845095194738),(924,479173069921944431444519306120177656119302),(926,1504245711217672223),(932,747785607533317614725862613051),(935,1414180314733232157),(940,9187564045424532250829),(952,30226503153601753919987734),(957,16174940269),(964,819735405792378934),(966,837749804301860922),(967,1067469673812541582),(969,1085495068377948360),(970,1040445325859299417),(973,981864992377716826),(974,175925820325917),(975,127008760782983),(977,1441218405171699737),(979,128657693171867),(981,9150395788766475239538),(982,1062978720179241074),(985,1837662168725258319),(987,9150643533478043730034),(992,1058466322848104590),(996,2150183033501095959570290290786331),(1007,842271545871089778),(1010,143617366974359995321851920390),(1012,8855473083354129309718),(1013,12986958231288796168217),(1014,968390482211733654),(1016,65892287042749350055206967),(1017,132505043869805),(1020,927840490828922958),(1026,1121514519010885746),(1027,75264155635162102235725938),(1028,1396146123604959254),(1029,1058470171944542394),(1032,1121523865061326963),(1039,1017933926604423282),(1042,1035926881885814886),(1045,1058466323519627468),(1046,1117016966630621298),(1049,8486470661086244921458),(1052,70730683825116388485349511),(1055,9187564043225643262066),(1059,1058473471284658290),(1060,986407080079966322),(1061,1504246261309063238),(1062,1121514518809403545),(1064,8892389116448727556303),(1065,132499272040504),(1066,2941249),(1067,3383583),(1069,50029859618835),(1070,517972787932028935),(1072,1058459725644046478),(1073,2941215),(1074,3449209),(1076,58830448975883),(1077,124259646742642),(1078,30226503031993018907582470),(1079,720976),(1080,1842148176166322210),(1081,1598832848935682120),(1083,3959832618),(1084,63779392733266),(1086,3959873561),(1087,66527433523256),(1088,131956093304966),(1089,9187514494833447780466),(1091,58827899101234),(1092,1121528813937164460),(1094,124259109585010),(1095,517972787932512298),(1096,3481959),(1097,1053963273782313099),(1099,1058466873409683663),(1100,930967483828753349902627930146),(1101,990912328974811250),(1102,972895730972352647),(1103,65893319875755051472863254),(1104,127008090284239),(1105,8892389116448593272946),(1106,1121523315238363340),(1110,114363101986887),(1111,1040450275608043655),(1112,1121520566459342962),(1113,1288079525166702606),(1116,1121528813870309583),(1118,1396182408629731366),(1124,510086306516632160042480091190),(1126,3209985700643714883598),(1127,4206308041757823516714),(1128,544998783005163580),(1133,3481935),(1134,1058472916629209118),(1135,9187564044875917443254),(1136,707150362641645626),(1139,132506923434157),(1141,15053088154683460649032),(1142,927841589400092687),(1143,1040449725382910154),(1144,3481903),(1147,445884951620042758),(1149,11843201539279130247199),(1152,3449175),(1159,1062978718434410635),(1160,1117010367546597430),(1162,3416445),(1166,986407080079843475),(1168,1589814654229069838),(1169,3416411),(1171,119857371283486),(1173,8486484121853924925523),(1174,8117553800061971415155),(1175,8633787858466026315806),(1180,972895731307700371),(1182,132505111175335),(1184,113813212414094),(1188,986399381619105906),(1192,1035947773277192231),(1195,23623041053),(1199,12618090910408166268950),(1200,1116979576859156510),(1201,1360145915297710094),(1202,1630414672786972770),(1203,1058466322847948881),(1205,1630362445917470759),(1207,136349642858551),(1209,481935193209561117),(1211,113260235006030),(1213,1711434386572542012),(1215,1049465171377447046),(1216,1612345298024710199),(1217,129207784136843),(1220,1121528812863561843),(1221,129207784546474),(1222,8634058129426230091926),(1227,986406529451647123),(1228,517946396499173398),(1231,3481963),(1233,113260302041103),(1235,720925),(1240,56628540162062),(1241,1058466323049865370),(1246,14906680755344290578466),(1250,120410617782426),(1252,12618090908207934595091),(1253,157235464626198),(1254,539769060099315557196938428422),(1262,1017933926738862194),(1263,1058466322915647686),(1264,50029859676174),(1265,193522167414871),(1266,1121520564580032626),(1269,963870386419859479),(1272,6107578442),(1275,1099007517198532722),(1277,837768498281513018),(1278,21475295261),(1279,136905372786896),(1280,47834058006550),(1282,1288077325875011598),(1285,1040449725517127830),(1286,190221619118106),(1289,1058470170803519626),(1292,193522167308361),(1293,745560),(1297,9187564043225643245683),(1303,71032952232058840738758770),(1305,136351656902713),(1306,986407080079450226),(1309,114363102478471),(1311,968389382498762887),(1313,8486475169637500305608),(1314,8486466158589753508040),(1315,1099002568590942322),(1323,1121530463808970968),(1329,1058460275534192779),(1335,891425031574011810672575840326),(1337,986403780672577675),(1340,1121528814205984976),(1347,9187464955233519591538),(1350,990912328974688403),(1351,14631010397),(1352,579425459663930110651060027592),(1353,8338910223695174844530),(1355,986406525491798130),(1356,1080993118353457354),(1371,1116972981198831730),(1372,8634067138824910782578),(1374,9150566931048664883227),(1375,819742001720664094),(1377,9187537010630480781426),(1380,1058473471284396146),(1381,113652309244507546731610184),(1382,1378133375638200343),(1385,1085496717980950733),(1387,198468560125986),(1390,1058466873409495179),(1391,15054155518791203438630),(1395,75264524651112766155096154),(1396,1040450275608019079),(1400,886401339703400408729478545442),(1401,13208337187767973437495),(1404,66526627987487),(1406,132506655072457),(1413,972895730904850567),(1414,1121528813870399704),(1415,1044962122311057576),(1420,1085496718383489169),(1422,1085496717980852429),(1423,8080637785666051260531),(1425,8670987640872774353051),(1428,75264524642109967430238414),(1431,1080993112984207494),(1432,21475319864),(1433,1017931725836279922),(1437,1612416766616059942),(1438,108208048433055081739894822),(1444,968391028141899890),(1445,130306826453197),(1447,1121528814138876077),(1448,21475827765),(1449,195170025242658),(1451,1044962122311327951),(1454,71032915262005098922950770),(1458,1121515066619011186),(1461,1666395090622799925),(1466,4026982425),(1473,517973337956999210),(1474,1117012560395837527),(1484,108207753123015370616922210),(1485,544759813907237043329574289551),(1487,1044962121035997319),(1488,8043465012764586795031),(1491,1121523315305160857),(1492,128103306305670),(1497,124806650757288),(1507,8120918041),(1512,102266795655222),(1514,208928684867637),(1518,745552),(1519,3247018815222519611406),(1530,1288079523287638030),(1532,932331993881960478),(1539,1040455772025569414),(1540,1067467474789310606),(1543,1630427866859126826),(1545,131957301944492),(1547,1040455773166624934),(1549,8523413693780991590534),(1550,1058470171944542378),(1555,1116992770998689846),(1556,63779392602162),(1557,968387729405624455),(1559,11437499272096421175334),(1563,8043600154838469697559),(1565,810742502202261534),(1567,132506856521900),(1576,517964540790104090),(1577,8634112154473641828406),(1578,65289927304997658451706002),(1580,1085496716369961130),(1583,136905372827879),(1585,753752),(1586,136905372598441),(1589,990912328639144093),(1593,119857371389982),(1594,8120885328),(1595,1058466323049701515),(1597,9150638968851158327395),(1601,1035941176207327271),(1604,428),(1606,1053944579600334891),(1611,8486186851288941322263),(1612,132506722099345),(1615,11437373169657520111647),(1618,11437373171306787553299),(1624,224856839266338),(1625,491576),(1628,15089981642828732096546),(1629,1712216),(1633,1040445877024596103),(1637,119858981961782),(1638,136354072559709),(1640,1058466322915647623),(1644,1121530463808970936),(1647,1085496717511073962),(1648,9187527987488173162550),(1652,1121528813869506649),(1655,1612416773058781222),(1656,13283268087715086483494),(1663,102265252978746),(1665,6107389983),(1666,483384),(1667,113260167282749),(1669,13208332681419566997559),(1670,1747451634826797090),(1672,9187564045425673265355),(1676,10402127886),(1678,1121528812259319953),(1679,5301854234),(1680,711652309847171095),(1681,1085496717980688557),(1682,753744),(1683,1121530462130839705),(1685,1441288232415395900),(1687,14630912093),(1690,75264524660114467851583518),(1692,413),(1694,1121528813870317752),(1695,1116992773749678110),(1696,199018785882147),(1699,175937967849528),(1709,175929981100087),(1710,1117005969499996217),(1713,8043185786288417079348),(1714,131952066830360),(1716,13208386729564038815799),(1720,131957100331051),(1722,1080990368231252039),(1725,136349911810141),(1731,1058470170803527819),(1732,23623073880),(1733,132506990534801),(1736,416),(1737,23623065688),(1742,131955221053455),(1745,126456052187175),(1746,176473696845846),(1749,963872585039945786),(1751,12483526717),(1752,950359037580492934),(1757,119860592615502),(1758,203417369329699),(1759,8120918103),(1760,1396146674501599247),(1775,1116979579207491614),(1776,58827899101210),(1780,463914196288331787),(1781,1630361895557537869),(1782,136905372786893),(1784,1441288230401441847),(1785,8634112156672665083962),(1786,224308425990216),(1791,126454307012669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12bc18e858f0bfd 0x4b463989271436 0x2640a485fd0cf6 0xa440c182510bb6) (w 0x6ac13484010fe2 0x8dc59882af10ee 0xbe410182cf1016 0x191469c86f30caa)) (q (w 0x17436c857b0bd6 0x142c40842f989b6 0x1e3417483d909f2 0x2c2c01884370866) (w 0x17435c857b0c8a 0x314421e87c885ff 0x298c17f8035078e 0x286c1d3831d0876))) (q (q (w 0x6ac3e9817d0926 0x9043ea87d91016 0x9fc26d83870a52 0x98409642ff85f2) (w 0x124c1668a1a8603 0xb3669c86f30caa 0x17f404c83018602 0x7c4181c5db04a2)) (q (w 0x9a420082910306 0x2cc4157887704ce 0x57417f8203059e 0x191469c865505f2) (w 0x17436c857b0bd6 0x7544ef42f984fe 0x17435c83b31016 0x87a0eac27f00de)))) (q (q (q (w 0x15ec322803109d6 0x9fc0d5805d0d72 0x10644f8421f8fb2 0x161c2ec80bd06c2) (w 0x87c01a843d02a2 0xe9c18e843b14c6 0x124c5ee8a1b17aa 0x1f6415f81d50fa6)) (q (w 0x19542d185290faa 0x1ae469c86f30d46 0x9fc17c824100ba 0x142c26682d282a3) (w 0x21c0d185bb0e86 0x2cc4133825b0b2e 0xbe40d9815110fa 0x1bc1208d390caa))) (q (q (w 0x1674573415184fe 0x1cfc1f585bd0b82 0x36ac067889e83ab 0x87e12080350e6e) (w 0xfac04382730b81 0x83610687d284e7 0xbf44c480e10205 0x9b4067899881c3)) (q (w 0xb4e1668776819f 0x329406e839b091d 0x193442542f9816a 0x1f643e782f115e6) (w 0x17435c8c890cfe 0x329414c825085ff 0x60c0e781f10322 0xb3c598887704d2))))) (q (q (q (q (w 0x191469c86550406 0xbfc02e86d90af6 0xd409f8a130666 0x9fc1208ad301c2) (w 0xafc03784db02a2 0xfa45ba82ee827f 0x3bc0b98a431b5e 0xeac01a843b0e2e)) (q (w 0x5f405a81631436 0x9043ea87cf0fa6 0x58e69c86a30b46 0x73c0f883030801) (w 0xabc13382690306 0x80c1678b3110ee 0x191469c865502c6 0x57402e86d90af6))) (q (q (w 0x5f606e803482c7 0x54415f813f02c5 0x271209fc06f04fe 0x212421c82fd02de) (w 0xf84266898105d2 0xb1c02e86b90e66 0x21343a141638482 0xf840b187d910fa)) (q (w 0x2f720b1c241058e 0x82a06fc7d301be 0x58c44180df059a 0x9fc0a8813f00de) (w 0xc8421e887281bf 0x2bcc05a825d09a6 0x1f643e782f11a16 0x1ae469c86a30faa)))) (q (q (q (w 0x153416c416380ba 0x1cec38d8273010e 0x178c05a81b882df 0x5040b78127088e) (w 0x2cc4157826704d2 0x1bc294816310fa 0x34e437986a30caa 0x9fc0a8805d0d72)) (q (w 0x90406f8035027e 0xb6409c856080df 0x5dc3a640df8ae2 0x1e0414a8726824f) (w 0x2114137806f009e 0x19142f584be8273 0x904375413f855e 0x143c0a8c06f09de))) (q (q (w 0x2af466f80ae82c7 0x1bfa074c17301d2 0x26407484d102fa 0x7c42f182510d6a) (w 0x1cac6f88269039a 0x10d41578b3110ee 0xb3c0b187850f62 0x195432285eb0db2)) (q (w 0x80c69c857b00ba 0x13bc294824102a2 0x3a609c806f009e 0x62a041c083052d) (w 0x35436e86490522 0x2cc44cc813f0caa 0x11e20a8c2af0406 0x6a412841638bfe)))))) (q (q (q (q (q (w 0xe42aa417d81ba 0xe626b802f0076 0x2c3c0cd821b0f6d 0x3cc0e0851507ce) (w 0x10a079c4d703ce 0x9bc3518cb3055e 0x13c46e80391a72 0x1bc074813901e6)) (q (w 0x10f42ff40438482 0x2f7465986f30882 0x60e1578d391436 0x58e35186f302c5) (w 0x19240be81290525 0x20c40c141298c76 0x208466687e10f62 0xd409c80f30086))) (q (q (w 0x3a402788dd0072 0xe0a021c24100de 0x260c0c4404f8aae 0x2a417e80b7049a) (w 0x2fc28183890066 0x10c02785130b06 0x2c8c084403380de 0xce0198ad30692)) (q (w 0x15cc08983c10915 0x17436c82030cca 0x13e26681cd0a7a 0x5f42c886ff10ed) (w 0xf2c2b7857b0c8a 0x17436c82030ae6 0xae17e802a81d3 0xd426680e90fb9)))) (q (q (q (w 0x1bc02180330056 0xb9c24140e98482 0x317c07440f39446 0x2c7a084c06f0086) (w 0x12b40dd81530012 0xcb420586ab127a 0x14dc079892d0f26 0x3a4289802b0212)) (q (w 0xcc03780430482 0x150c02787dc8057 0x13e01583490066 0x17436c85f70ae5) (w 0x9040278b4b0782 0x37b40158033099a 0xae03780430056 0x56a019c3eb1a4d))) (q (q (w 0x1d3c07a404f8482 0x80c2bd85eb103a 0x9a4094816281d3 0x180c21e81510882) (w 0x3d624982af0406 0x13e02780e90fb9 0x13a074c2e90709 0x2e9c0bc41098056)) (q (w 0xac10f83eb1a7a 0x10c08488b90eb2 0x124c374412980de 0x2e9c14086c68273) (w 0x3d20a8c3eb1a7a 0x33c39f87410e62 0x1d64094803502a2 0x14a412083871172))))) (q (q (q (q (w 0x10c084802b09de 0xb8440840cf80de 0x3d6289815108c2 0x319469e81790e6d) (w 0xadc1d3843b041e 0x124c3828d2518c6 0x1e2c3ea87d30f9e 0x10c03780cf04ee)) (q (w 0xf42015c1090056 0x10ec1d380550db6 0xd3c45088ef028e 0x154072803480ab) (w 0x202c26687dd0406 0x156120806f009e 0x1e0404180370329 0xac027802300aa))) (q (q (w 0xac0378043169e 0x1c9c6b28780809f 0x13c3ee803d10fa 0xac0378043169e) (w 0x14407b87dc8057 0xac29481c509ae 0x14a40e2803d00de 0x60a027c06f0056)) (q (w 0x5043d4881d0926 0x1f7469c86f3055e 0x135c0288039006a 0x13c015824100de) (w 0x9a42f1848e80ab 0xabc59881410f52 0x1bcc3ee87ff016a 0xd469c86550d46)))) (q (q (q (w 0xac02780550072 0x27fa01cc24100de 0x3f42cb81030646 0xe428981a3108e) (w 0x1bc021802b09ae 0x1184118402b8482 0x10e0bd88368073 0x221c0d582c9185d)) (q (w 0x2504452404f8406 0x5d43c04055860a 0x7ec1008243080a 0x21f443b8cb30e8e) (w 0x1c9c15788290f52 0xac3ee883d1ae2 0x20e17d810280df 0x804121805b12c5))) (q (q (w 0x15ec31888870bb6 0x2b5c28840cf84d2 0x159c164829081cb 0xbd401a80dd194a) (w 0x9443d287451a1a 0x191412081ab009e 0x80c167857b0bd6 0x9b4133805d0db2)) (q (w 0x1f8467f865a809f 0x1c0758271040e 0x1b6469c86550482 0x2bc206ec02b00ba) (w 0x34e432a82cb056e 0x2bc2075c05d0d72 0x1f640d580eb04d2 0x1ae43c587d51be6))))))) (q (q (q (q (q (q (w 0x4fa075c02b00ba 0x3ac1038835009e 0xac2bd80dd0b46 0x3761588716809f) (w 0x11845b281a113f5 0x347401a87371692 0x30c04780db0196 0x90400381550e2e)) (q (w 0xac2bd804f00de 0x3742b1408f8fb2 0xadc21f40dd8fc2 0x1954165824b049e) (w 0x3ae2bd86451a72 0x1fe6c5807f1811 0x161c39984af0fa5 0x10ec0de85bd006a))) (q (q (w 0x15c403f87cf0f66 0x1a8c26c82410e2e 0xd7c04382690bc6 0x99c136873704e6) (w 0x1f543ec81ab01d6 0x374037804f0f16 0x34e432a808f0ede 0x2cec2b0407f8056)) (q (w 0x23e23f83ef05d2 0x6ac07582c900fd 0x1e2c3ec804f0faa 0x172c0168a4480ff) (w 0xebc2af854706ea 0x1d2a016c27305b6 0x356c43e8d2b02ea 0x34e432a82bf055e)))) (q (q (q (w 0x72206ec07f0482 0x19d40ab410988fe 0x178c0d58de905f2 0x1a8c3d288350ffa) (w 0x3224349857b0c8a 0x9a437982af0282 0x4a669c86551662 0x15fc2c386750b99)) (q (w 0x6140fc82450bc6 0xd40848129110e 0x136412087330676 0x1bc64486930d46) (w 0xabc0a0804f01ba 0x195459882690de6 0x4a603f802b1a72 0xc02016c02d0e89))) (q (q (w 0x176c4b185fd0082 0x221c0c282010486 0x15ec318802d1bc2 0x21f437982af0282) (w 0x1954598826904ce 0xb3440d402d9a72 0x33c16687f48083 0xb40208887030a)) (q (w 0xabc0a08b310252 0x1954027806f01ba 0x1fc0158d390de6 0x422016c2bf02ba) (w 0x32c4045404f8676 0x21bc67485ca80ff 0x27fc62f83a70a8e 0x1c5a045cd390de6))))) (q (q (q (q (w 0xb40378241050a 0x70a067c02b04fe 0x34f466c8afd0b2e 0x135406740dd84ce) (w 0x904016806f11be 0x3412067c02b04fe 0x237c26a80cf01ba 0x9fc120802d00de)) (q (w 0x135446f402b8056 0x63c0c48582805b 0x247409b8b9a80df 0x22cc5d040cf87c6) (w 0x24e408140dd82ce 0x10ba094c0ef05fa 0x11d209bc2fd07aa 0xac3e3413f87be))) (q (q (w 0xb140038780828f 0x12146394153828e 0x1e1416b809513c6 0xac3b68c890d52) (w 0x1e140bf8bf9000e 0x55e003802b0eda 0x28ec199877b0a65 0xb5c04a8c75074e)) (q (w 0x54c0bf8d910d92 0x744015876d0f0a 0x1c3b781570efe 0x1db43c2817f17f2) (w 0x1c520a9c0070056 0x36220abc02b02e6 0x125408e864f0456 0x1aa430382ad0f3a)))) (q (q (q (w 0x47669c86551912 0x1e8c69581750e69 0x1ed40ab8751055a 0x34e432a802b0f96) (w 0x54e0a982c502a6 0x23443bb848d080d 0x23743ca82af1436 0x1c0a987850ede)) (q (w 0x14541ce8c7282af 0x1e545cf82af11a2 0x54c46e878102ae 0xac3b6876f0f0a) (w 0xccc6074157800e 0x74418288ef0e92 0x19d4000812c82b7 0x27c2f185f30c02))) (q (q (w 0x269c5a88de10322 0xabc2e388771b26 0x1b241d3815b012a 0x1a4c35486550c62) (w 0x15ec6c881e110de 0x1de43b48c891a72 0x1dbc0ab877f03a2 0x1e140a987950056)) (q (w 0x4b61628001800e 0x21bc3e383a70431 0x1f2c0a987950f6a 0x4f424341578056) (w 0x332c011878907ce 0x21bc24683a70d7a 0x1f2c3ca800103c2 0x4b40a981570056)))))) (q (q (q (q (q (w 0x30401188808003 0x3dc3c0412d8002 0x3de3ee82c7025a 0x4b626d8b1d0251) (w 0x25452283330419 0x2624342878d025a 0x286c1d3843b0e2e 0xb1c06087d317ba)) (q (w 0x426d80f71016 0x7542c88096825b 0x40c2e785cb0252 0x14742a3854d0a9e) (w 0x1a1464c8d8b0f36 0x1e6440a82670e3e 0x32cc48a86930d52 0x3046c88c891a06))) (q (q (w 0xabc00080f7058e 0x25e26d880b025a 0x14742a389651489 0x44c64c8d8b019e) (w 0x1ac26281650186 0x1e3438b83b71732 0x3043ed87d91be6 0x1b2401180f7058e)) (q (w 0x1ae464485e91b22 0x33e04b800100ba 0x187c13280b3090d 0x1d840df80cd026a) (w 0x13413383b71a3a 0x3043728b310e4a 0x195401180f7058e 0x1752026c0011a72)))) (q (q (q (w 0xedc1d780850252 0x223c39140858182 0xedc00980850666 0x2e0a042c1d10182) (w 0x74435080130fe6 0x7443bd8b828027 0x19e428086808167 0x64420285db1bc2)) (q (w 0x1e84411812b055e 0x21400980930166 0xb1c06080cf009a 0x8c04b800101ee) (w 0xfd42c784b28027 0x37ac1d6868307ba 0x2f7450d8493063a 0x1f543ed8df30fa6))) (q (q (w 0x1c7a026c6c9070e 0x8dc6818b830fe6 0x3644026804103a2 0x404b801301ee) (w 0x13664c87168027 0x4c000851304ee 0x20ac0db401381ee 0x3dc16380010766)) (q (w 0x1c5c3838238812f 0x3dc1638c630876 0x25c3e984930002 0x2ce00980f70366) (w 0x1bf40f980dd0129 0x99c12d860504e6 0x19541578b310282 0x34e42bd89150bd2))))) (q (q (q (q (w 0x3dc0158d911912 0x6cc04b80b30002 0x13a059c01301ee 0x10ca027c4d9092e) (w 0x16f440283d704ae 0x68407c859712fe 0x147c38b843b13f6 0x9ec060804d1436)) (q (w 0xb1c07b804f0fa6 0x33605980130002 0x74415781410c09 0x36442bd8041122a) (w 0x4c059804f0056 0x33400082c701ee 0x10645182588027 0x96c23f8b4b14f1))) (q (q (w 0x85c1f385810b2e 0x2ce060802300de 0x144c02682af0115 0x4e00080f70026) (w 0x426d880b05a5 0xb4a026c0130ede 0x3dc02681b3012e 0x136009876f0002)) (q (w 0xb4c01180850abd 0x3dc1638b830a8e 0x1dfc0e8877d0002 0x216009876f009a) (w 0x134042804f05a5 0x1dbc00080f7058e 0x4e43bb404d8026 0x13413b80b3009f)))) (q (q (q (w 0xb1c00080130ede 0xabc467400181ee 0x13616280008027 0x21600082c5028d) (w 0x151c0b9825f0ea1 0x34e437987151b16 0x214000802b0f6a 0xf43b64001809a)) (q (w 0x1e02026c0010056 0xb14000804d0036 0x25ea026c02b0f8e 0x2165a882af05ca) (w 0x377c3c2851b10a5 0x22e003804d02ee 0x22e04580070e1d 0x349463183a911d5))) (q (q (w 0x9d42f18a190936 0x1e146448cb30d52 0x1dbc15687790ed2 0x1d3400080070ee6) (w 0x126a003c0070116 0x9c02b408b8bc6 0x4015801b002a 0x49c3974015800e)) (q (w 0x2cc413387eb04c2 0x19543bc87690ede 0x1c3878d390d46 0x5600a80010ee6) (w 0x7c421e808d09f1 0x2d4370401b816a 0xf6000803c804f 0x1c00a82770099)))))))) (q (q (q (q (q (q (q (w 0x13a02bc03d0ede 0x15c441f840b1572 0x15c46e870f13fe 0x400a803d0ede) (w 0x212003c007009a 0x195435186f31432 0x1efc3dc87cb1a72 0x401587b50f0e)) (q (w 0x1a00ac007058a 0x117c39a403d82e2 0x34e432a86a3007a 0x1ee43df87870f6a) (w 0xb1401ec02b0002 0x99c130404f800e 0x13c3a882ad1966 0xb1401580150f6a))) (q (q (w 0x15342af4015800e 0x318c13a808a809f 0x21bc1d582ad1966 0x1efc3c3803f1222) (w 0x1d443e580010f72 0x5401587b5007a 0x1ed408e87bc80af 0x15c01587bf0f0e)) (q (w 0xf6015803d0ea2 0xf601e82c5000d 0x232202bc9111435 0x4c35488910036) (w 0x2f4464485d105e2 0x1efc3da816b0f86 0x25423880010f72 0x5401e802b007e)))) (q (q (q (w 0x1efc0094001809a 0x1ed400a8001191a 0xb343da40018056 0x43de803d0056) (w 0x600382c50056 0x8440004007850e 0x5615d80008027 0x200dc1db0001)) (q (w 0x1f7c000402b83be 0x1360a28000807b 0x2042c1430001 0xa9c000408b8276) (w 0x25600381d6811b 0x204bc0070411 0xb0c00040b38582 0x33614f80008183))) (q (q (w 0x2067c2a10001 0xa6c00040dd8546 0x3e615e800081ef 0x208ec00711c1) (w 0x2524000412795ba 0x4ae53980008253 0x2b32096c9e50001 0x31ac0004135800e)) (q (w 0x4ee63b80008273 0x273209ec5510001 0x1c0974141800e 0x1960328000825f) (w 0x20a1cd870001 0x2a3400041458c7e 0x54e6918000828f 0x1f920abcb330001))))) (q (q (q (q (w 0x1c224415b800e 0x5ae11d800082bb 0x1c620b8c9970001 0x1c1094173800e) (w 0xa6014800082eb 0x5a2000c21d0001 0x1c2ee4169800e 0x556003815482f3)) (q (w 0x15ca003c00701d5 0x34404d809d18a6 0x27741d887aa8137 0x224a04ec3e10296) (w 0xf8404e85a110d6 0x15b204ec9dd148e 0x20ea075cc53184e 0x1afc537414b98f6))) (q (q (w 0x1c020bdc67b029e 0x2e620bec4e509c6 0x8bc6ae417f899e 0x36c3228c9f02e6) (w 0x1e1455f840882e7 0x6262cb84ec8307 0x1a820c5c3c710f1 0x1c72042c085009a)) (q (w 0x10545c28911078e 0x6566448693006a 0xb2a0cdc39b0519 0x128446841a391f6) (w 0x6ce3e587511222 0x1ee43de89730ea1 0x6d20dbc76d0f8a 0x5920dac78100fa)))) (q (q (q (w 0x2320dcc4c502d2 0x92a0ddc2a903f2 0x2ea0dfc1fd04d2 0x207454c8333072a) (w 0x1ac6ce805110c2 0x1ea439385290372 0x2bc20e0c8290f02 0x6fc0e081c38086)) (q (w 0x1742f488910bca 0x20dc0ce8c890ba2 0x136c3d488290f8e 0xe8a0e4c1b50b46) (w 0xa0c05641cf876e 0x7463a18035015b 0x32242f481810371 0x89a0dcc5d111e2))) (q (q (w 0x13e427d84e1030e 0x30c068847705d2 0x1ac0d585d11122 0x14a40dc826f049e) (w 0x75602e85e50356 0x6fc2ed867b049d 0x17946ae87f70f22 0x75e036807900ba)) (q (w 0x75401a826f193d 0x6ac02e85e503ae 0x13ea0eac5290372 0xccc174839511ee) (w 0xedc41083a10746 0x200c39581bf0f82 0x1cc03c806d03aa 0x14a40d581b900d6)))))) (q (q (q (q (q (w 0x17942e888910392 0xc8403f41d580ba 0x158c26485af03b7 0x208c41d858904de) (w 0x195437381d50f42 0x76c2d841d59a72 0x195437385630b5e 0x16c3b941db84de)) (q (w 0x2340e689b11932 0x142c0fc820503bf 0x17942ed85af117a 0x1c3c15482b70dce) (w 0x6ac6598d3900ba 0x1df44b08785157e 0x7240ea87690ef2 0x1cf44d98d5c83ab))) (q (q (w 0x178402485af0f7a 0x6b432884f109e6 0x7863e587bf0f0e 0x79e0fb80470129) (w 0x30a42b783c103c2 0x176c3138633012e 0x13140b280990322 0x17a43df87870a52)) (q (w 0x34e43738c890cfe 0x17436c85d111e2 0xe841998394812f 0x89c3e083b70f7a) (w 0x2d4404b806b11da 0x309c69c86550e2a 0x1efc3e1876d0f96 0x7560e481d50f0e)))) (q (q (q (w 0x7860fe826b0495 0x35a41c684e10321 0x6e404d80d703a6 0x23c426281811362) (w 0x78436c85d11122 0x7ee02e85e50356 0x35c0e9839b15bd 0x1b6426289b10136)) (q (w 0x174444881ab00ba 0x80627085ae83a7 0x1b9c04d826f044e 0x162402e86d91a72) (w 0xedc45641fb83f6 0x92c0c281fa8407 0x1742f2826f049e 0x73c40141fb8356))) (q (q (w 0x1cac174806b00f2 0x52c420898103a6 0x174444881fb0f62 0x73e2c481da8297) (w 0x52c3d088231076 0x11420141fb9a72 0x1164d8837d10ba 0x93c2d58cbb0ac1)) (q (w 0x81402280f10042 0x26042b781e10a16 0x1dfc49781ab1ad2 0x1de43be89610f0a) (w 0x174444881fb0ed2 0x78602e86d90bca 0x1bd42e5836d0cc1 0x7ee051815b044a))))) (q (q (q (q (w 0x7ec0d680210469 0x17a4262816510d2 0x1b642b786f31912 0x1744448828900ba) (w 0x1bd20fdcd390dce 0x56c1cd82250ce2 0x28c0fd807300da 0x309c3e2856f0512)) (q (w 0x1db40758c530f96 0x7843c387bf0f86 0x17437388910db2 0x7240ea8d390ba2) (w 0xd417e82de8147 0x92c128826701b6 0x56e02e85e50356 0x2cf20eac1ab19e1))) (q (q (w 0x10cc21b859f05d2 0x30c06d803505fa 0xedc13142078356 0x131c01a4209874e) (w 0x224427c83850a16 0x8241d1420b8ba2 0x83e03587c1041b 0x1b0c0ea84df0bb5)) (q (w 0x1cc2d186790ace 0x81429481b900da 0x1744448815b03fa 0x7420fec15b030a) (w 0x17a42628a050196 0x347439141d19912 0x744108c0790ff6 0x3f40a981fd104a)))) (q (q (q (w 0x74626d81c90146 0xd20fecd1d0e1d 0x349443780e1066a 0x1dcc69a83a7124e) (w 0x1de43b480fd03fa 0x322433f81531876 0x136c0e480a303a2 0x93c133888881fb)) (q (w 0x147c02e85e501fa 0x7443be8c3b0356 0x72405184db02a6 0x6e426781d281fb) (w 0x7462e888f10302 0x15ac39282030415 0x19e436181d5099e 0x93c0c2820504ce))) (q (q (w 0x23c170820702b6 0x17942e888910b46 0x74e03581ab00ba 0x27c11180f10089) (w 0x5ec358824f04a2 0x133c6b482350636 0x74c3fe87f70f22 0x744039807900da)) (q (w 0x174444885a30356 0x37fa022c05d0bca 0x99c659872302ee 0x1184219859f0b7a) (w 0x30c06580350e86 0x32242f484c5140a 0x8c41ae409f808a 0x345d4810f0626))))))) (q (q (q (q (q (q (w 0x7b400080910012 0x157c17081eb03d2 0x6841d083a30ac2 0x1c8c412816d076e) (w 0x1ac03c82110ff6 0x392000c045013e 0x35a44c0831b16d6 0x1de43be877f125e)) (q (w 0x224436c80010ed2 0x168c07e85d100ba 0x1ce2000c1c90146 0xe9c09982ed0042) (w 0x13140b280990ac2 0x3224354867f0bd2 0x23b4006c7870f7e 0x338438a8d1d0f72))) (q (q (w 0x2463b6815308da 0x15bc09a82250595 0x19543df86510b22 0x18d402e86d91a72) (w 0x163c381ad000a 0x8418d839b1be9 0x1404fc23505a2 0x13140b2809b10d2)) (q (w 0x32242f487870b46 0x314c3e1805d0db2 0xedc0bf40058f8a 0x3f603588ed0e2a) (w 0x224404887c5000a 0x43e1876d0ba2 0x60e484db0146 0x20dc64485e90381)))) (q (q (q (w 0x1f1c000822109b6 0x24618d814e800b 0x168c3d488290385 0x224411081ab036a) (w 0x143e388370ba2 0x26241ad40058002 0x9242f081068147 0x1314502816501a2)) (q (w 0x17a433b81a903ea 0x41e02e86d91912 0x1b433c867b0395 0x23c42f2810703ee) (w 0x187426885d100ba 0x411081910bb6 0x1df441187a10a52 0xfac0518032820f))) (q (q (w 0x32c0f984c48067 0x7344c580330e86 0x1400084db020e 0x18a404a40a38efa) (w 0x34e40ed4047808e 0x208c3d081078b12 0x83a051c0a31076 0x2602087cc9919de)) (q (w 0x56c174820511ee 0x88426d8b1d041e 0x6e403680730002 0x1aa42e888910a52) (w 0x4ce00280a31912 0x19e433d8205023d 0x1e443fb81910bb6 0x179400082210266))))) (q (q (q (q (w 0x6e4036807900ba 0x72a08fc5290146 0x83c0eb413381a2 0x4cc47b84fb05d2) (w 0x6e4039806d023e 0x14a400280010442 0x224464486a90356 0x28c02e85e50ba2)) (q (w 0x2dd40dd81d8823f 0x262c019872f04da 0x14ec1d0413589b6 0x1cba0a7cd8b076e) (w 0x31c13380350566 0x814128824b01aa 0x1ac0a7877300b6 0x1c3c09a81cd1362))) (q (q (w 0x1400082210bb6 0x17436c85e50356 0x47c3bc87690146 0x1c3c28581de80b7) (w 0x16bc2ed81f9040a 0x60c4b088bd002a 0x1de402d87851a7e 0x4110811f0ed2)) (q (w 0x1b9c32a81ab000a 0x28c02e85e51a72 0x96c16e8144802b 0x3840f2803480b7) (w 0x1d44569805b0f72 0x178408b80490f7a 0x1e1c26d81ad0ca2 0x2640f387c30f7e)))) (q (q (q (w 0x17a429484c502ca 0x16e2e888f11912 0x16c47681f5021d 0x6442ed87150c4e) (w 0x1e1c00280010442 0x3224354876d0f7e 0x543e185d11122 0x7fc3e087bc80b7)) (q (w 0x88404b806b11da 0x1f2c3b687bf0a52 0x1f0c000805b184e 0x5dc3af4015802a) (w 0x32c33d8743022e 0x32242f484c502ca 0x4cc33c405b8f42 0x176c391805b03ea))) (q (q (w 0x179400082210322 0x1df441187a100ba 0x13dc2858c3e80b7 0x744039806d11ee) (w 0x2244110819f0266 0x6ac02e85e50ba2 0x1de44978af0812f 0x7842d180970ed2)) (q (w 0x224400280010442 0x16c0d580150ba2 0x174444880fc80b7 0x194404f40a38f8a) (w 0x1efc3c382210b46 0x3ac61381fa813f 0x26c434809f0f96 0x17a405184c502ca)))))) (q (q (q (q (q (w 0x1e1c02e86d91912 0x314c3b687c30f7e 0x1400a805b0f8a 0x1668c80018002) (w 0x2ea00ac92b00a5 0xd42cc86a10126 0x8cc1d182e9002a 0x140358723076e)) (q (w 0x1e8426d89830442 0x44c68f87fb1046 0x41c41d40058002 0x144128d190422) (w 0x136c0a987a11046 0x36c421940058002 0x1caa00ac2fd1856 0x14e3888721044e))) (q (q (w 0x26040c384df01c5 0x14c1db83a305d2 0x1ac4c18b1d002a 0x224429481b900da) (w 0x1ac406880c30ba2 0x262a00ac2210226 0x89c401803301ba 0x543fb873b0f22)) (q (w 0x32c29481b91a3e 0x5608986b101a2 0x137c1138a0d1041 0xba41998981030e) (w 0xedc11983a30742 0x1ac58e820700a6 0x322434f85290372 0x1ac406885d11122)))) (q (q (q (w 0x89c05688028067 0x1fdc39d87910ff2 0x34401a80150066 0x6e435880db0196) (w 0x40898d1f000a 0x1626d81530a52 0xccc3bb8c73083d 0x40898545183a)) (q (w 0x53c387401589b6 0x540e689b100d6 0x3840c140158efa 0xd640f2808b006a) (w 0x7344c585450666 0x136c00089831362 0x543b98d390caa 0x143be8c890d3e))) (q (q (w 0x14e34884248067 0x3541cd83310f65 0x14c02dc7790ed2 0x26e3b9877d0972) (w 0x262c2a280e106b1 0x27e26d898301ba 0x64412582050719 0x26c01a809f1a7e)) (q (w 0x1dcc019807100ee 0x22442f281bf002a 0x174349869f0d52 0x1df40d58c890ba2) (w 0x400287690ef2 0xe8402f87bc800b 0xedc0b2806b0466 0x1ee438a85e90d3e))))) (q (q (q (q (w 0x143b68d1f1912 0x13d2002c0010226 0xbf422c83450f1e 0x157459780b10866) (w 0x1f44c180510962 0x59403586b10186 0x32242f484dd006a 0x136c0b28d9d0226)) (q (w 0x32242f480010226 0x1f1c0028781000a 0x24427b4005800a 0x22443d480431302) (w 0x46200ac1ab0ba2 0x20dc3918599010a 0xce0898d1f0ff6 0x52c2d180970089))) (q (q (w 0x17a426e80350066 0x400281131912 0x1b401a8033002a 0x347c358816509ba) (w 0x32242f480010226 0x8140784015800a 0x26c407285890ade 0xc6c02e86d916d6)) (q (w 0x22446b481ab046a 0x4e40cc40438ba2 0x1643d3848106ba 0x841274045874e) (w 0x17940728043157e 0x1b645b587790ed2 0x6ac11a831b00ba 0x862e888911ad2)))) (q (q (q (w 0xe944a080450745 0xe3c0f985348087 0x8403580430ee6 0xba42e8892f133e) (w 0x1df40d5877f046a 0x560028001002a 0x1ac3e383b71731 0x347c0b287150f72)) (q (w 0x54629876d0f86 0x15ec02e86130d72 0x600080050226 0x30c01a84290ffd) (w 0x1e403586b109ba 0xa72002c57b0c26 0x8f440e401580aa 0x9bc41881908043))) (q (q (w 0x772021c24f037e 0x15ec30986b109ba 0x1660fa81d6808b 0x5600a879f1835) (w 0x370202fc6ef0069 0x25bc2bd807d8c8a 0x246015890e810b 0xd2409e81271826)) (q (w 0x118445780af0d5e 0x30c06580370e8e 0x13445b54097898a 0x26e2f086b30322) (w 0x1ea40b28829103a 0x131430986d901ae 0xd404b857b00ba 0x25e29484ef0dde))))))))) (q (q (q (q (q (q (q (q (w 0x1ea441481cf1089 0x13bc04b809f9a72 0x45204bc7810002 0x1314051c0c30ce6) (w 0x2ee5a780f48163 0x4e413389fd0ead 0x31e1738a231a7a 0x11943c983491259)) (q (w 0x33a42b640d587d6 0x17a070c3c712be 0x11c0fb40b18162 0x7dc1248572808f) (w 0x271426681cd0782 0x15ec3188ad319be 0x1d2a071c05d0db2 0x2bc21d896f0992))) (q (q (w 0x2be06180e300ce 0x26e418809b1041 0x9bc2c48201039d 0x2bc373809b01c7) (w 0x1b640b281810226 0x32c06b85e90c62 0x32242bd8d3900ba 0x17c29484ef098a)) (q (w 0x26e04b80010162 0x337c18581370205 0x51c09380dd0d16 0x2a607780a9016e) (w 0x28c3bc87690ee1 0x2a43bb80bb0e5e 0x14e404640a38002 0x1d340fc8c5f0116)))) (q (q (q (w 0x2dd44fe84cb0552 0x2a62bd865d04da 0x194057cb1902a1 0x19744fe870f0e9a) (w 0x34f2058c5130af6 0x1cbc058826701aa 0x1dda054c5130152 0x322434980a901c2)) (q (w 0x13343ba805d0db2 0x348408080b08153 0x28c3ba83890152 0x26c3b98001012e) (w 0x1de43b481ce812f 0x25c058c7851a72 0x25e00084ef0136 0xe9c0638bdd0fe9))) (q (q (w 0x144c58c89ff05fa 0x15ec32e89a30002 0x7621d801c816f 0x31c2c3818b0fe9) (w 0x36c266801d14ae 0x197405b80350712 0x25c03c8d9d0af6 0x7604b80590002)) (q (w 0x1dd41c4805b0151 0x1aa403b80710146 0x367400087731912 0x740588097003a) (w 0x27f200ec00109de 0x4bc02dc5db04d2 0x1cf419e83390cf6 0x1d1c230843705d2))))) (q (q (q (q (w 0x30c0c08829107a 0x19fc06b80cb01a2 0x281401a81650cba 0x18c42628c890bd2) (w 0x36743ff801d0af6 0x1c4277809e80e3 0x27f423440718002 0x7da03bc57b0cba)) (q (w 0x9a4123809781e2 0x1d2c3958077013f 0x32c06888411062 0x15ec31884c501ae) (w 0x34e437384ef01c6 0x1de2bd86310302 0xce4631843b0a49 0x1da051c821199a))) (q (q (w 0x237c02c84d511be 0x7426a800100e2 0x2c2038c78100b3 0x13bc038807791be) (w 0x16400e84d50002 0x15cc1248046803b 0x5450584cd0782 0x35c0b287a9006a)) (q (w 0x1b6406180d101b6 0x17426285e90c62 0x11e2948c890af6 0x11c26a801500bd) (w 0x1540448084808f 0x1560358001003a 0x1f0402a80210069 0x14089815f0f52)))) (q (q (q (w 0x11c035838709de 0x572010c001003a 0xe9c0d381ef0266 0x1abc1848cc30a12) (w 0x17a42388023006e 0xde2bd86451912 0x207460383c701d1 0x1ea439380371072)) (q (w 0x54002803502be 0x1ac039802109aa 0x16000801d008e 0x560c880d70bc1) (w 0x216c17b8dbd0cdd 0x6545c283190832 0xd402e86d90d9a 0xde21e81628043))) (q (q (w 0x1e640a0856700b5 0xd44e48425078e 0x1f0402a82e90aca 0x1b64089815f041e) (w 0x11434986a90cba 0x14644857b00ba 0x1b40358001003a 0x330a023c09b00e6)) (q (w 0x15639586d1076e 0x35ec368896708f1 0x1c2a02cc02300f6 0x16e60b8b57038e) (w 0x10a02fc01f1081 0x154049838d03ea 0x17c6a0801f0046 0x1b2408984310666)))))) (q (q (q (q (q (w 0x15ec6c880450c8a 0x1314039806d00d6 0x135402d803501b6 0x82021c4d511be) (w 0x1b401a80db070e 0x13bc262804300e6 0xd406d800511be 0x7402384d500b6)) (q (w 0x863c080058002 0x152c36282d51595 0xd5c2e482291972 0x128448a886511a2) (w 0x12143a686a50d4e 0x25843c281450886 0x214405f82eb0eea 0x1da400e84ef069e))) (q (q (w 0x14a400280010ef2 0x34fc1ab40438042 0x31cc21d89610f0a 0x7400088a11172) (w 0x1160218021000a 0x6c2f6833318b1 0x11e0a884cd0b0e 0x1d645868a570e5e)) (q (w 0x180c3c2843b04fa 0xe1c2778c731b7e 0x14a40008769003a 0x1143ba83c70042) (w 0x7600280430eee 0x7426a80770041 0x1600084ef000a 0xf8c2a680910f11)))) (q (q (q (w 0x4c42198ae900ce 0xe2468880f2803b 0x2d4450c88988043 0x843e58c271222) (w 0x1aa432e86e7003a 0x32242bd8d390186 0x1e1c09884ef0982 0x144c057401d8f72)) (q (w 0x1d443e5871500ca 0x3fc4f081ff0e6a 0x1ef43dc85290f7e 0x178a00ec7c7003a) (w 0x862bd865d16a2 0x1efc3c38043851a 0x237c64486a90f96 0x743e387b909aa))) (q (q (w 0x143b6800111da 0x11600287c6803b 0x5143a882b90365 0x22841a780bf05d6) (w 0x11c39a40558262 0x9f43ac8b0d14ae 0x36fc1e386030f96 0x13bc02a87bd0926)) (q (w 0x228401a83870f0e 0x278a023c5290262 0xd44888c75051e 0x1a8c3738c270f96) (w 0x114023802d1a72 0x14098801d1142 0x21b2000c00109de 0x32c4370400596a2))))) (q (q (q (q (w 0x1aa405a87eb1966 0x1fac438401d9912 0x19543518027804e 0x18840d88096805b) (w 0x2540fb40458bb6 0x6042ed86510c4e 0xd4c0a140478c62 0x6059800080ab)) (q (w 0x6e00d80f90119 0x1d1a000c0c10001 0x1cea02fcd4704da 0x14a033cc831012) (w 0xd3c0b8405385e2 0xec0ab80fa80e3 0x23b40b3407789ae 0x108c34a861302e6))) (q (q (w 0x2d7460381a705d2 0xd400084d711ba 0x1de0178076810b 0x1f1c50288570059) (w 0x1ffc3a388290f52 0x1ee2044c0351b3a 0x2372046c73b04da 0x24600080770112)) (q (w 0x135c0488b2904b1 0x28ba048c00100ee 0x166c16e800b0a2e 0x2e26b8153105a) (w 0x1fdc3c880170e75 0x1e432e86130bf6 0x10845ef869500da 0x214044800b0782)))) (q (q (q (w 0x23740488a33054a 0x403b89eb006a 0x237426087fe8017 0x401440778002) (w 0x1cbc136876c810b 0x1d0c41180268113 0x1a8c32a81e30356 0x1cd2048c9cb10ae)) (q (w 0x244013c7bf004e 0x23c432a86a30302 0x1e44e5860f10ae 0x24e0dc87428123) (w 0x3fc61b40958196 0x404a8735007e 0x1c5204ac09100f2 0x14a404a409781be))) (q (q (w 0x26e0aa857a812b 0x1cec3dc87fb0196 0xb204ac001012a 0x72016c24f0c76) (w 0x1cbc3b987790ed2 0x337a04ac095003b 0xf8427487ed01ba 0x24e13680928153)) (q (w 0x30dc04980ff0e69 0x14a426080c30152 0x220c04480790002 0x21404a8a33011a) (w 0x1ee2049c00b0002 0x4048809582ea 0x1df40d5802c8123 0x1de439787730eda))))))) (q (q (q (q (q (q (w 0x222016c0910ed2 0x27ac016808d0982 0x2e0058093006a 0x1df4016c1ab000d) (w 0x2e059800a8113 0x1d2a048c4c10129 0x35c09287410336 0x13a40138c370196)) (q (w 0x44c04c80c30302 0x1304354865d0c62 0x1e4644857b1a3e 0x9e00080290aee) (w 0x32c00381f50989 0x1fdc3c8873b0f72 0xa42bb8a33004e 0x404840278002))) (q (q (w 0x9e013803513d6 0x18c4048c09f000d 0x1d0439887450af6 0x34406580d7192e) (w 0x24e03c80010982 0x1cd401f80ff0f79 0x1a049c0010126 0x1e443dc8c83011a)) (q (w 0x2c00080930fee 0x27ac260400b804e 0x18ec03685f88127 0x1bb403388cd0c86) (w 0x1cec3dc8c83011a 0x27ac04987f70f22 0x74013800b006a 0x21ba005c0c10166)))) (q (q (q (w 0x641d1401d888a 0x413c40198742 0x19e0008174804f 0x1ef2046c4d700a1) (w 0x1f1a049c73508e6 0x25601a878100ce 0x1c5204cc0b3010a 0x405981751932)) (q (w 0x2cc45c80350a26 0x2bc142870e815f 0x2c05980990082 0xf8451f40af8002) (w 0x17c0898da48163 0x2cbc66881450856 0x8c000834f0252 0x17c1da872680bf))) (q (q (w 0xd3c0948b2f19a2 0x17e00580230002 0x17c39a83a70039 0x2c44f5803519a2) (w 0xd3c0118129165e 0x1e0400580010166 0xe7c196889a803b 0xbf41838a970686)) (q (w 0x55c2f38c55007a 0x8c00080b307c2 0x7426c809500bf 0x76057800b0166) (w 0x33440cb819309f9 0xd3c1d988e70252 0x42204ac0010046 0x25426c833b00be))))) (q (q (q (q (w 0x2bc0058001003a 0x17e04d8742803b 0x1d0c05ac169035d 0x1d1a05bc0cb0e62) (w 0xa44f587c70fd2 0x2ee05780010166 0x132c039806d0515 0x9b45ba84c50d62)) (q (w 0x17e000805f0002 0x14a402f80b7186d 0x684412405f8166 0x13140aa82110e46) (w 0x242039c57b0002 0x1cc43a1808f00d6 0x34406b80b70e82 0x1cc61b80cb192e))) (q (q (w 0x15ec02e86310d72 0x17c26c812d1162 0x11b202fc0010166 0x409688b10342) (w 0xf409f8096811f 0x23c26c86850f12 0x17c38a85991a3a 0x23a02fc0010166)) (q (w 0x17a047c0b31a3a 0x2c05780bb003a 0x1df4136802c80bf 0x1de4397876d005b) (w 0x2cc057805f0ed2 0x5d401a405f8002 0x2ee00080b30123 0x1da43bc802d0e5d)))) (q (q (q (w 0x1db2016c0010176 0x17c01a802d0126 0x7605980af003a 0x1fa013c0270015) (w 0x21fc1ff8cb30636 0x1efc39a87cb04aa 0xd44f580670f0e 0x2cc00e8a33004e)) (q (w 0x1ac106402789de 0x26341eb846e805b 0xb426280c31416 0xc1469c86a30052) (w 0x405982151142 0x301c44680828053 0xb600080b3007a 0x12a400981c708d5))) (q (q (w 0x241848a93108e 0x1b400b4009805a 0x95432a85f50c26 0x13143c387bf0e6a) (w 0x27ac0ba8d390af6 0x28cc0138029006a 0x400580b3003a 0x17140d2896a8027)) (q (w 0x36440ed86c9000e 0x7143c2849f1a72 0x4c3b487790eda 0x2cc00e8a3309de) (w 0x2c455b40138002 0x4011834f00e2 0x1312013c00b002f 0x89a014c57b00fa)))))) (q (q (q (q (q (w 0x1ef43e584c510b6 0x9c01487870f7e 0x9e059801d1466 0x30c1f085c3112d) (w 0x5940928046805b 0x15ec6598613056e 0x1f0c3e580c5044e 0x2dc3c387bf0e6a)) (q (w 0x14a4013802d186e 0x2cc00e80131466 0x1f2a005c0010016 0x1cd43de8027978e) (w 0x191426281f5049e 0x5e2016c0b30af6 0x3440ec87410e62 0x1cd202fc0010196))) (q (q (w 0xb461b805f004e 0x2c26c809d1966 0x2cc00e80131466 0x284113400b8002) (w 0x95426286b108ce 0x19c3c387bf0f96 0x74005803513d6 0x1da4003400b8166)) (q (w 0x9e3b680010ef2 0x1db4016c77d0356 0x7451980130016 0x1fea005c0c10166) (w 0x42bd84c102aa 0x7603c81b88027 0xd3c03880b1165d 0x16202fc0010046)))) (q (q (q (w 0x16604588570d46 0x201a036c0010135 0x408883e1138a 0xbc09d803c80e3) (w 0x426b83e10bce 0x207c067888c80fb 0x234195807680ff 0x1f401a800111ba)) (q (w 0x2b4c052810280ef 0x1dc00084d700fe 0xb740c440778166 0x2814431898080fb) (w 0x1e046ce8d75106e 0x134c1348b5280ff 0x674414807f119a 0x43c08d9d0f52))) (q (q (w 0x1dc04280350a52 0x12940b5407f8f8e 0x10ac06e85428107 0x2c1f5846506f6) (w 0x1f43478726811b 0x63c51d8077011a 0x409480510046 0xd9a028c07f069e)) (q (w 0x2a1c1f080390276 0x27f203ec0010016 0x1d7c2508957006e 0x195435180531046) (w 0x215c2f289010d72 0x28044e5862d0c1a 0x5ba01bc0db00f2 0x320c68381a304ce))))) (q (q (q (q (w 0x2c0828001006e 0xde03e8035012a 0x6ac6d180651049 0x14c0f1897680a7) (w 0x20c13982670506 0x36c04a800b0002 0xde01b807d006a 0x34d41d3892108f1)) (q (w 0x1a8c35b80bc80a7 0xe9c2b884790b2e 0x128402989a31a6a 0x1dcc000800b16ca) (w 0x30ec032870e80a7 0x1d3404182730506 0xdc25c877d00a6 0x254005800116ca))) (q (q (w 0x2cc03e803500a2 0x434053403780ee 0xb8c2ac8bb30b6a 0x4f404680cd01ee) (w 0x2b4c2a6834919be 0x27f2029c00b07d6 0x165c13380bd10aa 0x236000800b010e)) (q (w 0x6842b88c6508d9 0x23604680968127 0xa0c23680650e29 0x2343a8808304e6) (w 0xdc3dc87c305e2 0x1f401a805316ca 0x40598051012a 0x211201bc0770016)))) (q (q (q (w 0x17c01a80db00f6 0xdc03f87810f8e 0x3b422d80a880a3 0x20cc09d8ab7146a) (w 0x14e005800107c2 0xd402fc0db0025 0xdc028805300f7 0x34fc044407d80ee)) (q (w 0x403e87690ef2 0x232203ec077006e 0x24443dc87c305e2 0x4029803500fa) (w 0x14401b807708e2 0x20402c82f280a7 0x36c000834f0252 0xb200bc017006a))) (q (q (w 0x14c03b80171a7e 0xedc38a4017806e 0x4a400b87891476 0x144029834f0046) (w 0x20da00bc0b30002 0x19c01a402380da 0x14602b87bc806f 0x1ec441080b500d9)) (q (w 0x10401240539076 0x7440c40258002 0x6c3af401d8fea 0x6e45fa88250066) (w 0x6e64485e90a52 0x268c03c81a10ff1 0x10cc561801d0036 0x220c5b280730186)))))))) (q (q (q (q (w 0x40058461015a 0x14a400b8099004a 0x5c04c802500f6 0x1d440328ce08037) (w 0x46c0068b650e2a 0x1ee44768a1b0876 0x400d87bd0f86 0x5c04c80250016)) (q (w 0x153c6c58722801b 0x2d2400c401b904a 0x6e4018806b0412 0x179435c801b0356) (w 0x14a4644805d0d52 0x11845b280ad004a 0x5c04c80010016 0x362c03687228033))) (q (q (w 0xa0c14085a70a9e 0xd43ac80db04e6 0x94006800b0032 0x6600b80010132) (w 0x2d94632870708d9 0x2f7421d83a70e2a 0x2c00c87bd1436 0x5c0008099001a)) (q (w 0xd7c2a585d6801b 0xc745ea826704e6 0x318c48a8655000e 0x31cc6c88d390356) (w 0x1de43b689270efa 0x168c012800d0ed2 0x5c294800b0002 0x36ec2e4400d8132)))) (q (q (q (w 0x18f446d89150e7a 0x2b240d382510c82 0x3c0fc85470a2e 0x16143d683330b0e) (w 0xac0a189f70b36 0x301c55b82e9085a 0xec01781570186 0x3e00084d702a6)) (q (w 0x13043fa8dbf1005 0x5c007803501b6 0xad2007c00d0132 0x58450d83630b52) (w 0x1f2c3dc88ed17ba 0x3c3c387bf0f7a 0x3e00680170a52 0x16c58e80550011))) (q (w 0x426b8153001e 0x1fea004c099002e 0x3e41187a10086 0x22f4270818502f1) (w 0x3c00cc1ab02b2 0x32cc35485e501a2 0x9bc644805d0026 0x3e000852900a6))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,109412251314170315234132010),(2,792318198838445379469753671686),(3,4206308039558531694626),(4,1058472918240182303),(5,152),(6,136904969732254),(7,614089292363935152650464976927),(8,981883686357368922),(9,1035941167684116502),(10,247615512948848341776001622039),(11,15772377246),(12,1042439209293935858050276974610),(15,986354844686344214),(16,224858248871970),(17,1080990358097354774),(19,819741997358432286),(20,30790016819222),(22,8486322015903752314910),(26,14362787926),(27,117659958435871),(28,1121516718168154259),(30,98415552807026),(31,986406528108871734),(34,50180527311278158083044586524420194310),(35,1072088114355838773471186370570),(38,14698111115),(39,132506923434189),(40,1117012568718098486),(41,614087780763925213562572038175),(46,420),(47,1035941169831796767),(48,968390482010407065),(49,72845898136035275971076235),(51,5838921759),(52,113260167364686),(54,56628540071958),(55,9187564043220945027206),(56,1121523315506864282),(58,8523364149783419871370),(61,8486466157488562954271),(66,1966295),(67,1121513417552896114),(69,14698127515),(71,75264524619585921307779126),(72,963870383466274847),(73,75264524556517382770794550),(76,1966238),(78,74962034910267431640809586),(79,6125552649696460206311655654670342),(81,614084153875493171257078833166),(85,6937106526278979338240560225222690),(86,1121528812796190873),(89,183),(92,972895731106128019),(96,159),(100,542252195393335264318257905695),(115,3948067152569081389070),(132,75264524637602519310827727),(133,8892366588004559020166),(140,8486484176829505855514),(142,86322065752154),(145,8043748803312181567514),(149,120410617757835),(150,136904365744242),(156,120960977617053),(160,65889777709046191922167814),(166,119311441690777),(176,544999333700599899),(178,157232243359758),(190,827484),(192,20267163662),(198,579424250811919991410277793906),(200,222108060123170),(215,118203607146522),(219,70730204155713533485744182),(222,1837523629521952844),(237,124523824054846281285558306),(275,4464562444494226735119),(278,8523382168583600185458),(287,63143218375517312339117699236176166984),(297,1020099166066955370942114816029),(302,4206308057152865558598),(313,9187564028380088311922),(326,1837662170134642767),(341,7933032308978427805810),(407,1049459124130234482),(413,1121520566727778418),(433,5302231054),(482,20106601902536183983818464085584109591),(496,120410953375858),(498,118211661160562),(504,1824012830304206920),(552,8892299034010014236811),(572,23623073872),(575,132505379938511),(591,1116992773749702686),(597,986407080079573106),(604,8486430102296889712670),(605,856725236946700818914455806034),(608,5301854230),(610,2080555022),(620,15705358563),(628,986406526230118514),(689,175929981108279),(699,1121528813870309490),(701,432),(716,1085485721588998279),(744,424),(747,7707612789455434058513330266013768),(749,213311967100962),(752,14942272545964605792262),(753,224856839192610),(754,3449143),(755,1017933926738837618),(756,3514655),(778,472934040799182882),(786,819739254552182812),(829,14351814606019314769930),(841,3514711),(852,3514721),(860,3449191),(868,3416427),(898,1121528813869301820),(926,1504245711217672223),(973,981864992377716826),(1060,986407080079966322),(1087,66527433523256),(1102,972895730972352647),(1104,127008090284239),(1112,1121520566459342962),(1133,3481935),(1134,1058472916629209118),(1142,927841589400092687),(1144,3481903),(1160,1117010367546597430),(1162,3416445),(1169,3416411),(1171,119857371283486),(1192,1035947773277192231),(1235,720925),(1240,56628540162062),(1246,14906680755344290578466),(1272,6107578442),(1285,1040449725517127830),(1292,193522167308361),(1293,745560),(1347,9187464955233519591538),(1351,14631010397),(1352,579425459663930110651060027592),(1371,1116972981198831730),(1404,66526627987487),(1448,21475827765),(1514,208928684867637),(1518,745552),(1585,753752),(1593,119857371389982),(1601,1035941176207327271),(1604,428),(1638,136354072559709),(1656,13283268087715086483494),(1679,5301854234),(1687,14630912093),(1692,413),(1695,1116992773749678110),(1710,1117005969499996217),(1713,8043185786288417079348),(1736,416),(1757,119860592615502),(1759,8120918103),(1760,1396146674501599247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x322401086a90519 0x1e1c3df87cb0f72 0x6c007807a8037 0x3e0068009002e) (w 0x30c15583af009d 0x2c029826f0052 0x11a00dc0010a52 0x164c0928121044e)) (q (w 0x1f2c0b081af0af6 0x1e1c3df87bd0f86 0x26400b85290036 0x3e007800d0012) (w 0x1b441d8dbf1031 0xd4028801b81b6 0x3400b8009001e 0x34fc46e802c8013))) (q (q (w 0x400680090eda 0xf9405c40098166 0x1ba006c0010016 0x2a1c01c8071009a) (w 0xd2007c0010016 0x5e06180db09d2 0x7600080850121 0x3e00e800f006d)) (q (w 0x63409583730959 0xf8401c85e7007a 0x419d800b150e 0xd406d80228043) (w 0x3c26c8021004b 0x22c00b80228053 0x8e00780010052 0x474085832f0ac1)))) (q (q (q (w 0x2a1c23088490042 0x136419d84710016 0x42402f40218002 0xcec0118021006a) (w 0x24000800f09b2 0x128415c8704801f 0xa60bb800a8047 0x8c015c7510e2a)) (q (w 0x3243dc402d8f8e 0x1f0c19d87c70212 0xfc01a802d09b2 0x400787870f7e) (w 0x42bb400f8012 0x92017c01d006e 0x27a012c02f010a 0x25443fa800700f2))) (q (q (w 0x5f425d87991036 0x34406b84330782 0x23c400080130186 0x5f411f40318ba2) (w 0xc74018806106be 0x168c23c8c63074e 0x118469c86a31162 0x2a3c00084d90016)) (q (w 0x50402589b08063 0x1e468f873d1032 0x19ea019cdbb0926 0x1cf40c085db0092) (w 0x236c47880791a3e 0x14b40fb40398ba2 0x320c27d89f102be 0x1fec3fa87fd0246))))) (q (q (q (q (w 0xcc0be8bd50072 0x10dc21982e90782 0x4c06180d101ae 0x34e432a800b08c2) (w 0x236c478805d0d72 0xd1c03140138ba2 0x123424980110f36 0x5f418e823e8023)) (q (w 0xd7c008847918c6 0x4c030847f113a 0x1184006812d0b46 0x4458800b015a) (w 0x52426c8d390d46 0x364449189150062 0x3c0178009004a 0x6da006c0010122))) (q (q (w 0x46005808f02ee 0x4e47680e70f71 0x24c16e82e11521 0xe9c00880350026) (w 0x1f0c3de8bdd0e2a 0x13643e38001025a 0x3c006802d0f8a 0x3e3c0800d8012)) (q (w 0x8c3a680290e1d 0x1dca007c00d001e 0x4240de84b904ba 0x43bc8021006a) (w 0x14ac1fa89f08023 0x286c18e85d707e2 0x443bb8c73124e 0x178c1af86c519e2)))) (q (q (q (w 0x9a413980870322 0x1c48a86b904ce 0x6ac3c08d9100ba 0x1db43bf800f0efa) (w 0x168c00687690ef2 0x1e004800b0002 0x3702006c01d0f8d 0x179426084c51aba)) (q (w 0x347c034400f80ba 0x12ac089808b0876 0x400780c3002e 0x8b40a64011800e) (w 0x2c00080111142 0x112008c0010122 0x3640698b51044e 0x174400f865511e2))) (q (q (w 0x1f2c01f80351a72 0x443c387bf0f8a 0x13bc00380090002 0x200c03c80a28023) (w 0xf146b140139082 0x21fc2d7844b09ca 0xd8c50c8b510c2a 0x34e437386a30caa)) (q (w 0x1744478818104de 0x1fdc2f089bc802f 0x59400b87f51b76 0x23c469c86550302) (w 0x48a00bc0d70ba2 0x4c00b807902be 0x24542f4800f0186 0x13bc0038d911912)))))) (q (q (q (q (w 0x318a007c0090022 0xf9455b85991a5e 0x116c22880751416 0x3c45083050876) (w 0x3400080070016 0xaa006c0370022 0x1ef42498af90572 0x1c008800d0f96)) (q (w 0x2d440558138801b 0x1a4c32a848d0ea2 0x322469c8c63134e 0x1efc3e587c31222) (w 0x27401a80670f0e 0x3400484d90002 0x2f5400a400f800e 0x2084666806d035e))) (q (q (w 0x1954418883b0f62 0x4600d80351a72 0x462009cdc10989 0x208c3d08819000a) (w 0x62002cd390caa 0x35c00285e50002 0x9bc2b1801301a2 0x245400d80350022)) (q (w 0x179469c86551b22 0x1c006800f00ba 0x113c12986248003 0x1f2c3de8a1b0e2a) (w 0x34e400087870f7e 0x6003800b001e 0x1b240ed85c50005 0x364469c81ab03e2)))) (w 0x1de43b48027093e 0x1dfc3c28d3f0eda 0x2cc00380010012 0x182)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h23 h24 h32 h48 h55 h59 h61 h62 h80 h95 h97 h112 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u32 (R u24 (R u23 Z1184 23) 24) 32)
  have u20 := (R u32 (R u24 (R u23 Z1187 23) 24) 32)
  have u8 := (R u32 (R u24 (R u23 Z1190 23) 24) 32)
  have u56 := (R u32 (R u24 (R u23 Z1191 23) 24) 32)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4111,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1247,(R u34 Z2137 34),Z3447⟩,⟨Z341,Z1436,Z2320,Z3688⟩,⟨Z563,Z1781,Z2636,Z3882⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1949 98),(R (R Z2961 u123 123) u125 125),(R Z3977 u56 56)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4131,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1288,(R Z2193 u59 59),Z3498⟩,⟨(R u1 Z424 1),(R u95 Z1485 95),(R u62 (R u48 Z2345 48) 62),Z3756⟩,⟨Z631,(R u34 Z1813 34),Z2692,(R Z3910 u8 8)⟩,⟨(R u82 Z912 82),(R (R Z2008 u111 111) u119 119),(R Z3017 u126 126),Z4005⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4160,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1341,(R u48 Z2228 48),Z3577⟩,⟨(R Z510 u66 66),(R u127 (R u95 Z1592 95) 127),(R u63 Z2402 63),Z3794⟩,⟨Z660,Z1877,(R (R Z2748 u119 119) u125 125),Z3932⟩,⟨(R Z969 u87 87),Z2064,(R (R Z3122 u123 123) u128 128),Z4043⟩⟩,⟨⟨Z275,Z1381,Z2259,Z3632⟩,⟨Z536,(R u98 Z1739 98),(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨(R Z746 u16 16),(R u34 Z1906 34),(R (R (R Z2910 u88 88) u119 119) u128 128),Z3956⟩,⟨(R Z1070 u87 87),Z2102,Z3327,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4117,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1256,(R u98 Z2152 98),Z3460⟩,⟨(R Z351 u87 87),Z1452,(R (R Z2326 u111 111) u125 125),Z3703⟩,⟨(R Z590 u16 16),Z1791,(R (R Z2646 u119 119) u123 123),Z3886⟩,⟨(R u82 (R u65 Z859 65) 82),Z1959,(R u62 Z2966 62),Z3984⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4145 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1299 18),Z2200,Z3524⟩,⟨(R u65 Z443 65),Z1500,(R (R Z2378 u112 112) u126 126),Z3762⟩,⟨Z637,(R u98 Z1829 98),Z2700,(R Z3915 u8 8)⟩,⟨(R u23 Z934 23),(R u48 Z2013 48),Z3087,(R Z4009 u56 56)⟩⟩,⟨⟨(R u1 Z212 1),Z1355,Z2233,Z3589⟩,⟨Z517,(R u32 (R u24 Z1617 24) 32),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3803⟩,⟨Z671,Z1886,(R u62 Z2761 62),Z3937⟩,⟨(R u82 Z1011 82),Z2077,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4047⟩⟩,⟨⟨Z293,(R u32 Z1395 32),(R Z2271 u112 112),Z3639⟩,⟨Z545,Z1746,(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨(R u95 (R u80 Z753 80) 95),(R u34 Z1917 34),Z2922,Z3961⟩,⟨(R u82 Z1109 82),(R Z2111 u97 97),Z3337,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4121,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1268,(R u98 Z2160 98),Z3465⟩,⟨(R Z402 u88 88),(R (R Z1469 u31 31) u61 61),(R u48 Z2331 48),Z3719⟩,⟨Z615,(R Z1795 u97 97),(R (R Z2673 u20 20) u56 56),(R Z3898 u8 8)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R Z1979 u55 55),(R u62 Z2972 62),Z3993⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4149,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1306 18),(R Z2218 u111 111),Z3543⟩,⟨(R u65 Z450 65),(R u62 Z1507 62),(R u63 (R u48 Z2388 48) 63),Z3771⟩,⟨Z648,(R u98 Z1841 98),(R (R Z2722 u55 55) u61 61),Z3920⟩,⟨(R Z941 u20 20),Z2041,(R (R Z3094 u59 59) u64 64),Z4013⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1367 u31 31) u59 59),(R u48 Z2241 48),Z3596⟩,⟨Z524,(R u34 (R u1 Z1668 1) 34),Z2511,Z3823⟩,⟨(R Z697 u16 16),Z1893,Z2789,Z3944⟩,⟨(R u23 Z1038 23),Z2088,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4054⟩⟩,⟨⟨(R u23 Z316 23),Z1404,Z2276,Z3651⟩,⟨Z551,Z1763,Z2598,Z3868⟩,⟨(R u80 Z804 80),(R u98 Z1932 98),(R (R Z2935 u59 59) u61 61),Z3967⟩,⟨(R u24 (R u23 Z1130 23) 24),(R Z2116 u97 97),Z3424,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4127,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1280,Z2172,Z3491⟩,⟨(R u1 Z417 1),(R u95 Z1474 95),(R u62 (R u48 Z2341 48) 62),Z3733⟩,⟨Z621,(R u34 Z1801 34),Z2681,(R Z3904 u8 8)⟩,⟨(R u82 Z906 82),Z1985,Z2995,Z3997⟩⟩,⟨⟨⟨Z185,Z4155,Z185,Z185⟩,(R u82 Z1329 82),(R (R Z2222 u111 111) u123 123),Z3561⟩,⟨Z486,(R u62 (R u32 Z1516 32) 62),(R u63 Z2396 63),Z3787⟩,⟨Z653,Z1866,Z2733,Z3926⟩,⟨Z963,Z2053,(R (R Z3118 u123 123) u128 128),Z4038⟩⟩,⟨⟨(R u65 Z238 65),(R u95 Z1372 95),Z2252,Z3616⟩,⟨Z530,(R u34 (R Z1729 u2 2) 34),(R Z2537 u97 97),Z3837⟩,⟨(R u80 Z713 80),(R Z1900 u97 97),(R (R Z2906 u119 119) u128 128),Z3950⟩,⟨Z1057,Z2094,Z3321,Z4059⟩⟩,⟨⟨(R u23 Z320 23),(R Z1418 u20 20),(R Z2300 u61 61),Z3670⟩,⟨Z558,Z1777,(R (R Z2619 u55 55) u59 59),Z3876⟩,⟨(R (R (R u80 Z826 80) u96 96) u112 112),(R u98 Z1942 98),Z2948,Z3973⟩,⟨Z1235,(R u34 Z2125 34),Z3437,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4112,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1248,(R u98 Z2145 98),Z3451⟩,⟨Z344,Z1440,(R (R Z2323 u111 111) u125 125),Z3691⟩,⟨Z564,Z1782,(R (R Z2641 u119 119) u123 123),Z3883⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1950 98),(R Z2963 u125 125),Z3978⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4141,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1290 18),(R Z2195 u59 59),Z3500⟩,⟨(R u1 Z426 1),(R u95 Z1487 95),Z2362,Z3758⟩,⟨Z632,(R u98 Z1826 98),Z2696,(R Z3912 u8 8)⟩,⟨(R u82 Z914 82),(R (R Z2009 u111 111) u119 119),Z3071,Z4006⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4162 u56 56),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1343,(R u48 Z2229 48),Z3578⟩,⟨Z512,(R u127 (R u95 Z1595 95) 127),(R u48 Z2446 48),Z3799⟩,⟨Z663,Z1880,(R (R Z2750 u119 119) u125 125),Z3934⟩,⟨(R u82 Z998 82),Z2067,(R u62 Z3194 62),Z4044⟩⟩,⟨⟨Z283,(R u95 Z1384 95),Z2265,Z3633⟩,⟨Z541,(R u98 Z1740 98),(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 Z1910 34),(R (R Z2911 u88 88) u128 128),(R Z3957 u56 56)⟩,⟨(R Z1072 u87 87),Z2103,Z3328,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4118,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1259,(R u98 Z2154 98),Z3462⟩,⟨(R Z352 u87 87),Z1453,(R (R Z2328 u111 111) u125 125),Z3704⟩,⟨(R u80 Z597 80),Z1792,Z2647,(R Z3895 u8 8)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1962,Z2968,Z3985⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4146 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1302 18),Z2205,Z3536⟩,⟨(R u65 Z446 65),(R u32 Z1501 32),(R (R Z2379 u112 112) u126 126),Z3763⟩,⟨Z638,(R u98 Z1836 98),Z2706,(R Z3916 u8 8)⟩,⟨(R u23 Z935 23),(R u48 Z2016 48),Z3091,(R Z4010 u56 56)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1363 u31 31) u59 59),(R u48 Z2235 48),Z3591⟩,⟨Z518,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3806⟩,⟨Z690,Z1887,(R (R Z2776 u22 22) u56 56),Z3938⟩,⟨(R u82 Z1012 82),Z2080,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4048⟩⟩,⟨⟨Z300,Z1398,(R Z2272 u112 112),Z3641⟩,⟨Z546,Z1751,(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨(R u95 (R u80 Z756 80) 95),(R u34 Z1918 34),Z2932,Z3962⟩,⟨(R u82 Z1120 82),(R Z2112 u97 97),Z3339,Z4093⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4122,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1271,(R u98 Z2163 98),Z3467⟩,⟨Z406,(R (R Z1470 u31 31) u61 61),(R u62 (R u48 Z2332 48) 62),Z3722⟩,⟨Z618,(R Z1796 u97 97),Z2678,(R Z3899 u8 8)⟩,⟨(R u82 Z901 82),(R Z1982 u55 55),(R u62 Z2978 62),Z3994⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4150,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1316 82),(R (R Z2219 u111 111) u123 123),Z3553⟩,⟨(R u65 Z452 65),(R u62 Z1510 62),(R u63 (R u48 Z2390 48) 63),Z3773⟩,⟨Z650,Z1852,(R (R Z2724 u55 55) u61 61),Z3921⟩,⟨Z951,Z2043,(R (R Z3096 u59 59) u64 64),Z4014⟩⟩,⟨⟨(R u65 Z232 65),(R u95 Z1368 95),(R u48 Z2242 48),Z3613⟩,⟨Z525,(R u34 (R u1 Z1669 1) 34),Z2512,Z3830⟩,⟨(R u80 Z701 80),Z1894,Z2795,Z3945⟩,⟨(R u23 Z1039 23),Z2089,Z3317,Z4055⟩⟩,⟨⟨(R u23 Z317 23),(R u32 Z1406 32),Z2283,Z3661⟩,⟨Z554,Z1765,Z2610,Z3873⟩,⟨(R u80 Z805 80),(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61),Z3969⟩,⟨(R u24 (R u23 Z1132 23) 24),Z2117,Z3428,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4128,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1282,Z2174,Z3493⟩,⟨(R u1 Z420 1),(R u95 Z1475 95),(R u48 Z2342 48),Z3735⟩,⟨Z622,(R u34 Z1802 34),Z2682,(R Z3906 u8 8)⟩,⟨(R u82 Z907 82),Z1997,Z3001,Z3998⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4156,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1332 82),Z2223,Z3572⟩,⟨Z488,Z1532,(R u63 Z2398 63),Z3789⟩,⟨Z654,Z1867,Z2736,Z3928⟩,⟨(R Z964 u87 87),Z2056,(R (R Z3119 u123 123) u128 128),Z4039⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1373 95),Z2253,Z3618⟩,⟨Z531,(R u98 Z1735 98),(R Z2538 u97 97),Z3840⟩,⟨Z722,(R Z1901 u97 97),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3951⟩,⟨Z1058,Z2096,Z3323,Z4060⟩⟩,⟨⟨Z330,Z1424,(R Z2302 u61 61),Z3680⟩,⟨Z559,Z1778,(R (R Z2620 u55 55) u59 59),Z3879⟩,⟨(R (R (R u80 Z827 80) u96 96) u112 112),(R u98 Z1943 98),Z2958,Z3974⟩,⟨Z1236,(R u34 Z2131 34),Z3439,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4114,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1251,(R u98 Z2148 98),Z3452⟩,⟨(R Z347 u87 87),(R Z1441 u96 96),(R Z2324 u111 111),Z3692⟩,⟨Z565,Z1789,(R (R Z2642 u119 119) u123 123),Z3884⟩,⟨(R u18 (R u1 Z838 1) 18),Z1955,(R (R Z2964 u123 123) u125 125),Z3979⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4142,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1293 18),(R Z2196 u59 59),Z3505⟩,⟨(R u65 Z440 65),Z1490,Z2364,Z3759⟩,⟨Z633,(R u98 Z1827 98),Z2697,(R Z3913 u8 8)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2010 u111 111) u119 119),Z3085,Z4007⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4163 u56 56),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1344,(R u48 Z2230 48),Z3579⟩,⟨Z513,(R u127 (R u95 Z1598 95) 127),(R (R u48 Z2456 48) u64 64),Z3800⟩,⟨Z664,Z1881,(R (R Z2752 u119 119) u125 125),Z3935⟩,⟨(R u82 Z999 82),Z2070,(R u62 Z3195 62),Z4045⟩⟩,⟨⟨Z287,(R Z1391 u123 123),Z2269,Z3635⟩,⟨Z542,(R u98 Z1742 98),(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 Z1911 34),Z2912,Z3958⟩,⟨(R u82 Z1107 82),Z2106,Z3333,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4119,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1260,(R u98 Z2157 98),Z3463⟩,⟨(R u80 Z384 80),Z1455,Z2329,Z3706⟩,⟨(R u80 Z604 80),(R Z1793 u97 97),Z2655,(R Z3896 u8 8)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1965,Z2969,Z3986⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4147,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1303 18),Z2211,Z3539⟩,⟨(R u65 Z447 65),(R u32 Z1503 32),(R (R Z2381 u112 112) u126 126),Z3764⟩,⟨Z640,(R u98 Z1837 98),Z2719,Z3918⟩,⟨(R u23 Z936 23),(R (R Z2034 u8 8) u56 56),(R (R Z3092 u59 59) u64 64),Z4011⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1364 u31 31) u59 59),(R u48 Z2236 48),Z3594⟩,⟨Z519,(R u34 (R u1 Z1663 1) 34),Z2488,Z3813⟩,⟨(R Z694 u16 16),Z1888,Z2782,Z3940⟩,⟨Z1023,Z2083,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4051⟩⟩,⟨⟨(R u23 Z314 23),(R u32 Z1400 32),(R Z2274 u112 112),Z3642⟩,⟨Z547,Z1752,(R u98 (R u82 Z2587 82) 98),Z3864⟩,⟨(R u95 (R u80 Z758 80) 95),(R u34 Z1922 34),(R (R Z2933 u59 59) u61 61),Z3964⟩,⟨(R u82 Z1121 82),(R Z2114 u97 97),Z3341,(R Z4095 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4125,Z88,Z88⟩,Z1274,Z2166,Z3488⟩,⟨(R u1 Z408 1),(R (R Z1471 u31 31) u61 61),(R u48 Z2333 48),Z3724⟩,⟨Z619,Z1799,Z2679,(R Z3901 u8 8)⟩,⟨(R u82 Z902 82),(R Z1983 u55 55),Z2989,Z3995⟩⟩,⟨⟨⟨Z139,Z4153,Z139,Z139⟩,(R u82 Z1322 82),(R Z2220 u123 123),Z3559⟩,⟨Z455,(R u32 Z1512 32),(R u63 (R u48 Z2392 48) 63),Z3774⟩,⟨Z651,Z1854,(R (R Z2726 u55 55) u61 61),Z3923⟩,⟨Z952,Z2044,Z3111,Z4034⟩⟩,⟨⟨(R u65 Z233 65),Z1369,Z2243,Z3614⟩,⟨Z528,(R u34 Z1719 34),Z2513,Z3833⟩,⟨(R u80 Z711 80),Z1898,(R Z2804 u126 126),Z3947⟩,⟨Z1043,Z2091,Z3318,Z4057⟩⟩,⟨⟨Z318,(R u32 Z1407 32),(R Z2297 u61 61),Z3665⟩,⟨Z556,Z1768,(R (R Z2615 u55 55) u59 59),Z3874⟩,⟨(R u80 Z808 80),(R u98 Z1937 98),Z2946,Z3970⟩,⟨(R u24 (R u23 Z1135 23) 24),(R u34 Z2119 34),Z3432,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4129 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1285,Z2179,Z3495⟩,⟨(R u1 Z421 1),Z1478,(R u62 (R u48 Z2343 48) 62),Z3738⟩,⟨Z628,(R u34 Z1810 34),Z2690,(R Z3907 u8 8)⟩,⟨(R u82 Z909 82),(R (R Z2005 u111 111) u119 119),Z3007,Z4003⟩⟩,⟨⟨⟨Z194,(R Z4158 u56 56),Z194,Z194⟩,(R u82 Z1334 82),(R u48 Z2224 48),Z3574⟩,⟨Z489,Z1534,(R u63 Z2399 63),Z3792⟩,⟨Z657,Z1868,Z2745,Z3929⟩,⟨(R Z965 u87 87),(R Z2059 u112 112),(R (R Z3120 u123 123) u128 128),Z4040⟩⟩,⟨⟨Z244,Z1375,Z2257,Z3619⟩,⟨Z532,(R u98 Z1736 98),(R Z2539 u97 97),Z3841⟩,⟨Z724,(R Z1903 u97 97),(R (R Z2908 u88 88) u119 119),Z3953⟩,⟨Z1059,Z2097,Z3324,(R Z4061 u56 56)⟩⟩,⟨⟨Z333,Z1429,Z2307,Z3684⟩,⟨Z560,Z1779,Z2623,Z3880⟩,⟨(R (R (R u80 Z828 80) u96 96) u112 112),(R u98 Z1944 98),(R (R Z2959 u123 123) u125 125),Z3975⟩,⟨Z1239,(R u34 Z2132 34),Z3441,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4116,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1254,(R u98 Z2151 98),Z3456⟩,⟨(R Z350 u87 87),Z1447,(R (R Z2325 u111 111) u125 125),Z3697⟩,⟨(R Z588 u16 16),Z1790,(R (R Z2645 u119 119) u123 123),Z3885⟩,⟨(R u18 (R u1 Z840 1) 18),Z1958,Z2965,Z3983⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4143,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1297 18),Z2198,Z3517⟩,⟨(R u65 Z441 65),(R Z1498 u125 125),(R (R Z2376 u112 112) u126 126),Z3760⟩,⟨Z634,(R u98 Z1828 98),Z2699,(R (R Z3914 u8 8) u56 56)⟩,⟨Z917,Z2011,Z3086,Z4008⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4165,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1349,Z2231,Z3582⟩,⟨Z515,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3801⟩,⟨Z665,Z1882,Z2753,(R Z3936 u56 56)⟩,⟨(R u82 Z1000 82),Z2076,(R u62 Z3196 62),(R Z4046 u56 56)⟩⟩,⟨⟨Z288,Z1394,(R Z2270 u112 112),Z3637⟩,⟨Z544,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 Z1916 34),Z2921,Z3959⟩,⟨(R u82 Z1108 82),Z2109,Z3335,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4120 u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1265,(R u98 Z2158 98),Z3464⟩,⟨(R u80 Z394 80),Z1464,(R u48 Z2330 48),Z3716⟩,⟨(R u80 Z609 80),(R Z1794 u97 97),(R (R Z2670 u20 20) u56 56),(R Z3897 u8 8)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1971,(R u62 Z2971 62),Z3991⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4148,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1305 18),(R (R Z2217 u111 111) u123 123),Z3540⟩,⟨(R u65 Z449 65),(R u62 (R u32 Z1504 32) 62),(R u63 (R u48 Z2385 48) 63),Z3765⟩,⟨Z643,(R u98 Z1839 98),(R (R Z2721 u55 55) u61 61),Z3919⟩,⟨Z937,Z2040,(R (R Z3093 u59 59) u64 64),Z4012⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1366 u31 31) u59 59),(R u48 Z2240 48),Z3595⟩,⟨Z522,(R u34 (R u1 Z1666 1) 34),Z2499,Z3816⟩,⟨(R Z695 u16 16),Z1892,Z2783,Z3942⟩,⟨(R u23 Z1037 23),Z2086,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4053⟩⟩,⟨⟨Z315,(R u32 Z1401 32),(R Z2275 u112 112),Z3644⟩,⟨Z548,Z1754,Z2594,Z3866⟩,⟨(R u95 Z762 95),(R u34 Z1924 34),(R (R Z2934 u59 59) u61 61),Z3965⟩,⟨(R Z1126 u88 88),(R Z2115 u97 97),Z3372,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4126,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1277,Z2170,Z3489⟩,⟨(R u1 Z411 1),(R (R Z1473 u31 31) u61 61),(R u62 Z2339 62),Z3726⟩,⟨Z620,(R u34 Z1800 34),Z2680,(R Z3902 u8 8)⟩,⟨(R u82 Z903 82),(R Z1984 u55 55),Z2994,Z3996⟩⟩,⟨⟨⟨Z172,(R Z4154 u56 56),Z172,Z172⟩,(R u82 Z1323 82),(R (R Z2221 u111 111) u123 123),Z3560⟩,⟨Z478,(R u62 (R u32 Z1513 32) 62),(R u63 Z2394 63),Z3784⟩,⟨Z652,Z1860,Z2732,Z3924⟩,⟨Z953,Z2047,Z3117,Z4036⟩⟩,⟨⟨(R u65 Z237 65),Z1370,Z2247,Z3615⟩,⟨Z529,(R u34 Z1726 34),Z2525,Z3835⟩,⟨(R u80 Z712 80),(R Z1899 u97 97),(R Z2805 u126 126),Z3949⟩,⟨(R Z1048 u22 22),Z2093,Z3319,Z4058⟩⟩,⟨⟨(R u23 Z319 23),(R u32 Z1413 32),(R Z2299 u61 61),Z3668⟩,⟨Z557,Z1769,(R (R Z2616 u55 55) u59 59),Z3875⟩,⟨(R u80 Z814 80),(R u98 Z1938 98),Z2947,Z3971⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u34 Z2122 34),Z3434,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4130,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1286,(R Z2191 u59 59),Z3496⟩,⟨(R u1 Z423 1),(R u95 Z1484 95),(R u48 Z2344 48),Z3739⟩,⟨Z630,(R u34 Z1811 34),Z2691,(R Z3908 u8 8)⟩,⟨(R u82 Z910 82),(R Z2006 u111 111),(R Z3016 u126 126),Z4004⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4159,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1337,Z2226,Z3575⟩,⟨Z501,(R (R Z1548 u96 96) u126 126),(R u63 Z2401 63),Z3793⟩,⟨Z659,Z1875,(R (R Z2747 u119 119) u125 125),Z3930⟩,⟨(R Z966 u87 87),(R Z2063 u112 112),(R Z3121 u123 123),Z4042⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u22 22),(R u95 Z1379 95),Z2258,Z3620⟩,⟨Z533,(R u98 Z1737 98),(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨Z735,Z1905,(R (R (R Z2909 u88 88) u119 119) u128 128),Z3955⟩,⟨Z1069,Z2100,Z3325,Z4062⟩⟩,⟨⟨Z335,Z1430,Z2311,Z3686⟩,⟨Z561,Z1780,Z2624,Z3881⟩,⟨Z830,(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125),Z3976⟩,⟨Z1242,(R u34 Z2134 34),Z3445,(R Z4110 u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
