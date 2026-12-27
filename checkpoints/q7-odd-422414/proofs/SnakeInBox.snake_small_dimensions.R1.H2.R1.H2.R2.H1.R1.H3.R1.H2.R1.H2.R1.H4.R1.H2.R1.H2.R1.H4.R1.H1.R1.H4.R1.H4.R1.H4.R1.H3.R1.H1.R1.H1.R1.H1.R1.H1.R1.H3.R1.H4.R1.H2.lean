import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 90119) (lf 9150449853405433594024) (lf 1657386792527921200) (lf 16644333688)) (node (lf 47832447000599) (lf 7047028807) (lf 139104597410012) (lf 737358)) (node (lf 11879653543) (lf 14832803989) (lf 3473751) (lf 11879653543)) (node (lf 8855234388183685070992) (lf 1612345848116297798) (lf 9664315408) (lf 8855234388183685070992))) (node (node (lf 2617434119) (lf 12685058205) (lf 134156727894226) (lf 136351119769646)) (node (lf 10478164998020038606868) (lf 58829174300683) (lf 3383707) (lf 16643981398)) (node (lf 15772016811) (lf 8120901657) (lf 3309923) (lf 15772016811)) (node (lf 7852171315) (lf 108807751456828358694338600) (lf 13087473688) (lf 7852171315))) (node (node (lf 111062084059275) (lf 12953526449) (lf 136905641320629) (lf 12885450816)) (node (lf 811043) (lf 1504245711217672206) (lf 3326245) (lf 16242221170)) (node (lf 26941189349391) (lf 8389369885) (lf 3457393) (lf 26941189349391)) (node (lf 11437233557518980268054) (lf 1630361895557480490) (lf 13087506460) (lf 11437233557518980268054))) (node (node (lf 1204243) (lf 1679561) (lf 136905641238713) (lf 1597526)) (node (lf 100617059377319) (lf 63227623530515) (lf 3260741) (lf 100617059377319)) (node (lf 97318524526737) (lf 106993846205060452603936802) (lf 3375485) (lf 97318524526737)) (node (lf 101717107974297) (lf 139104396091627) (lf 12886237248) (lf 101717107974297)))) (node (node (node (lf 1138823) (lf 12617924778) (lf 132507057856689) (lf 105564793733166)) (node (lf 10330573011789929414664) (lf 14564270279) (lf 3162371) (lf 15704342606)) (node (lf 12416589993) (lf 1540279456911376406) (lf 3440987) (lf 12416589993)) (node (lf 1466419) (lf 127558852821190) (lf 126453501706256) (lf 1466419))) (node (node (lf 13356032135) (lf 16980091037) (lf 2007157) (lf 13087719478)) (node (lf 1286297) (lf 100344827939109294114947084) (lf 3326223) (lf 15435874394)) (node (lf 3288703019) (lf 119311240331416) (lf 3457383) (lf 3288703019)) (node (lf 16443154611) (lf 136904835915977) (lf 15369175064) (lf 16443154611))) (node (node (lf 918828891648401546) (lf 614467) (lf 139104933028053) (lf 12885639232)) (node (lf 1859747) (lf 5436465225) (lf 3326251) (lf 128658296356966)) (node (lf 11812593834) (lf 121510263619740) (lf 3391859) (lf 11812593834)) (node (lf 12349530278) (lf 129758144512170) (lf 15369207836) (lf 12349530278))) (node (node (lf 12013707411) (lf 1876173) (lf 136905574121656) (lf 1876163)) (node (lf 127005875314855) (lf 133055135768770) (lf 3391821) (lf 127005875314855)) (node (lf 132503030849705) (lf 8634112179769926238370) (lf 3473789) (lf 132503030849705)) (node (lf 136902151184567) (lf 139104127639725) (lf 1335374) (lf 136902151184567)))) (node (node (node (lf 1204363) (lf 1548349) (lf 132506722107568) (lf 11677646894)) (node (lf 12416393353) (lf 15638077641) (lf 3260675) (lf 16912449614)) (node (lf 1400875) (lf 5973401673) (lf 3375457) (lf 1400875)) (node (lf 12148170899) (lf 1908841) (lf 136349106503696) (lf 12148170899))) (node (node (lf 40133852274697) (lf 532535) (lf 68727329415221) (lf 12214640694)) (node (lf 1581209) (lf 13758980237) (lf 3522841) (lf 16643981402)) (node (lf 11879686315) (lf 1558296054712647706) (lf 3391851) (lf 11879686315)) (node (lf 16443220149) (lf 136904835670185) (lf 133051108442136) (lf 16443220149))) (node (node (lf 43433863536651) (lf 1663171) (lf 9298262528114529304756) (lf 128655746220096)) (node (lf 1417385) (lf 7583965261) (lf 3522871) (lf 131957099724906)) (node (lf 35737416622097) (lf 193520221225040) (lf 3252619) (lf 35737416622097)) (node (lf 35737953558553) (lf 68727060930667) (lf 133051376877596) (lf 35737953558553))) (node (node (lf 29139004497941) (lf 47834058006599) (lf 2072701) (lf 15705071722)) (node (lf 127005338427527) (lf 102762974726248130400632852) (lf 3440975) (lf 127005338427527)) (node (lf 106114751766673) (lf 860261) (lf 85771570872336) (lf 106114751766673)) (node (lf 106115288703129) (lf 132507057627309) (lf 1335397) (lf 106115288703129)))) (node (node (node (lf 1597587) (lf 12953559221) (lf 1666395641519816754) (lf 126455514972206)) (node (lf 50029725442059) (lf 58829174317131) (lf 3449251) (lf 15435874390)) (node (lf 129204361732267) (lf 8120901717) (lf 3490145) (lf 129204361732267)) (node (lf 16308920467) (lf 66527500755017) (lf 10939990040) (lf 16308920467))) (node (node (lf 80396297311661228071944203) (lf 1581121) (lf 112434528969722038816768052) (lf 131953610063926)) (node (lf 12953264273) (lf 15906480269) (lf 3195173) (lf 15705350250)) (node (lf 12685025453) (lf 6241869901) (lf 3285391) (lf 12685025453)) (node (lf 31339772796951) (lf 1925227) (lf 95667980976156) (lf 31339772796951))) (node (node (lf 26939175854089) (lf 11953940565911115726914) (lf 1693419988130267224) (lf 138551351017536)) (node (lf 1876141) (lf 1728595) (lf 3350935) (lf 133057014022256)) (node (lf 62125695639569) (lf 23623041104) (lf 3449251) (lf 62125695639569)) (node (lf 66524816023593) (lf 68727060930637) (lf 11678277678) (lf 66524816023593))) (node (node (lf 30238247673875) (lf 56630151012359) (lf 1711436585662906428) (lf 16241942642)) (node (lf 8486322021408760414342) (lf 14832836821) (lf 3424597) (lf 8486322021408760414342)) (node (lf 132504104607913) (lf 1908965) (lf 100065222246416) (lf 132504104607913)) (node (lf 136902151184553) (lf 1974385) (lf 15704342563) (lf 136902151184553))))) (node (node (node (node (lf 286727) (lf 9150418326558640242840) (lf 1657386792527724592) (lf 16912449571)) (node (lf 47832446984211) (lf 7047028745) (lf 139104597409980) (lf 827470)) (node (lf 12416524455) (lf 47834326425623) (lf 3490135) (lf 12416524455)) (node (lf 8855301943827497320592) (lf 1612345848116068390) (lf 9664380944) (lf 8855301943827497320592))) (node (node (lf 4764917767) (lf 16980091061) (lf 134156727894194) (lf 138550143057966)) (node (lf 10478164998020038557708) (lf 129206375243915) (lf 3424519) (lf 16912449622)) (node (lf 129204361715851) (lf 136903762026649) (lf 3342691) (lf 129204361715851)) (node (lf 12416622771) (lf 108807751488355205353373736) (lf 10201186328) (lf 12416622771))) (node (node (lf 15944059559947) (lf 106115490054320) (lf 139104664576213) (lf 13087801408)) (node (lf 1368227) (lf 1712209) (lf 3162411) (lf 16644874360)) (node (lf 97318524510375) (lf 139103053717661) (lf 3482023) (lf 97318524510375)) (node (lf 101717107957927) (lf 130307900334283) (lf 10469621788) (lf 101717107957927))) (node (node (lf 1812127763) (lf 1745097) (lf 136905641107641) (lf 737347)) (node (lf 96218610196615) (lf 63228026216531) (lf 3293509) (lf 96218610196615)) (node (lf 132503030849709) (lf 106994141352965631956762658) (lf 3391869) (lf 132503030849709)) (node (lf 136901614297269) (lf 132507057873101) (lf 1335363) (lf 136901614297269)))) (node (node (node (lf 1204359) (lf 1540274) (lf 132506990739664) (lf 11677491246)) (node (lf 10330573028832560988180) (lf 15638012103) (lf 3187075) (lf 16107044942)) (node (lf 15637815465) (lf 1540278906820018198) (lf 3473755) (lf 15637815465)) (node (lf 11289650596080848748562) (lf 127558852821158) (lf 128652524994576) (lf 11289650596080848748562))) (node (node (lf 108862792335495) (lf 139101174472885) (lf 68727597867123) (lf 12214452278)) (node (lf 1286289) (lf 14027432139) (lf 3375377) (lf 15704342618)) (node (lf 4094009387) (lf 136354006204568) (lf 3506535) (lf 4094009387)) (node (lf 12685090997) (lf 136904835915945) (lf 126454038577176) (lf 12685090997))) (node (node (lf 43431850270731) (lf 680003) (lf 139104933028021) (lf 12885729344)) (node (lf 335907) (lf 7583965263) (lf 3211569) (lf 133056342933606)) (node (lf 11812593830) (lf 138553297895580) (lf 3506547) (lf 11812593830)) (node (lf 12282380454) (lf 129758144315562) (lf 126454307012636) (lf 12282380454))) (node (node (lf 14161436819) (lf 1876181) (lf 136905573990584) (lf 15435874371)) (node (lf 127004935774343) (lf 116562394103954) (lf 3457357) (lf 127004935774343)) (node (lf 106114751783057) (lf 8929260084949279064226) (lf 3506557) (lf 106114751783057)) (node (lf 101717107875993) (lf 130307900154029) (lf 1335382) (lf 101717107875993)))) (node (node (node (lf 1335435) (lf 68723839311901) (lf 1990771) (lf 11677679662)) (node (lf 14564139161) (lf 15638143177) (lf 3293443) (lf 737366)) (node (lf 10994466657705893576714) (lf 8120901719) (lf 3408225) (lf 10994466657705893576714)) (node (lf 16308936883) (lf 66528037642343) (lf 138548129792016) (lf 16308936883))) (node (node (lf 1138699) (lf 532527) (lf 68727597867093) (lf 15369420854)) (node (lf 1581201) (lf 14832771277) (lf 3244315) (lf 16912449626)) (node (lf 12684992683) (lf 1558296054712582170) (lf 3457387) (lf 12684992683)) (node (lf 9002857885867424759956) (lf 8855486620552901755048) (lf 136349643374616) (lf 9002857885867424759956))) (node (node (lf 43433863536647) (lf 1728707) (lf 9298276040562678857908) (lf 131954281152576)) (node (lf 1482921) (lf 7583965257) (lf 3162431) (lf 133056611369066)) (node (lf 62126769446959) (lf 193520221225040) (lf 3375481) (lf 62126769446959)) (node (lf 66524816023607) (lf 62129722712141) (lf 136349911810076) (lf 66524816023607))) (node (node (lf 46731190542357) (lf 56630151028807) (lf 68727329366109) (lf 16107044931)) (node (lf 127005875298439) (lf 14564368595) (lf 3457359) (lf 127005875298439)) (node (lf 132504104607917) (lf 893029) (lf 9663963152) (lf 132504104607917)) (node (lf 136902151184565) (lf 8855504637150434525356) (lf 1876131) (lf 136902151184565)))) (node (node (node (lf 873787397950750854) (lf 12953559213) (lf 1666395641519685682) (lf 128654538260526)) (node (lf 1270030489893355530) (lf 58829040082955) (lf 3482023) (lf 15704342614)) (node (lf 11611234443) (lf 5973385241) (lf 3514795) (lf 11611234443)) (node (lf 8929043885775664726162) (lf 66528037642313) (lf 95667712540696) (lf 8929043885775664726162))) (node (node (lf 11476770955) (lf 1441187618913452080) (lf 112434676557187076642734132) (lf 133053121708086)) (node (lf 105563586494608) (lf 1504246261309063238) (lf 3227941) (lf 16107044965)) (node (lf 15906250925) (lf 8389369947) (lf 3375473) (lf 15906250925)) (node (lf 3825655847) (lf 1630362445917470794) (lf 100066027552796) (lf 3825655847))) (node (node (lf 26939175837705) (lf 1646787) (lf 1693419988130267192) (lf 639043)) (node (lf 1876149) (lf 50033618231379) (lf 3522881) (lf 138554572243056)) (node (lf 62126769446929) (lf 193520221225040) (lf 3506553) (lf 62126769446929)) (node (lf 66524816023577) (lf 68727060930605) (lf 12214255651) (lf 66524816023577))) (node (node (lf 47830433718291) (lf 126457260597442) (lf 1711436585126035516) (lf 16644595832)) (node (lf 1384489) (lf 16443449557) (lf 3359063) (lf 1384489)) (node (lf 132503030800529) (lf 1941733) (lf 105562780467216) (lf 132503030800529)) (node (lf 136902151184537) (lf 62129722695729) (lf 15704809578) (lf 136902151184537))))) (node (node (node (node (lf 548871) (lf 9150449853405299277976) (lf 1657386792259289136) (lf 16912769148)) (node (lf 47832446984199) (lf 99135754527527676485877768) (lf 139104597278908) (lf 1876046)) (node (lf 11342766217) (lf 1540279456911474758) (lf 3359067) (lf 11342766217)) (node (lf 8855301943827497287824) (lf 1612345298024710182) (lf 9664413712) (lf 8855301943827497287824))) (node (node (lf 79187223900077411688054791) (lf 12684992669) (lf 134156727763122) (lf 105565330604086)) (node (lf 14832607389) (lf 112163810721930) (lf 3358987) (lf 827482)) (node (lf 15771984011) (lf 136903761928345) (lf 3359079) (lf 15771984011)) (node (lf 12685058227) (lf 136905372803303) (lf 10201251864) (lf 12685058227))) (node (node (lf 24740957921293) (lf 1597507) (lf 139104664576181) (lf 12885540928)) (node (lf 1400995) (lf 5436465229) (lf 3244331) (lf 16912449637)) (node (lf 96768768688294) (lf 139103053652125) (lf 3506545) (lf 96768768688294)) (node (lf 101167352135846) (lf 130307900334251) (lf 10469687324) (lf 101167352135846))) (node (node (lf 3422740499) (lf 1876169) (lf 136904835801273) (lf 1597530)) (node (lf 127005338443943) (lf 50033618214931) (lf 3342661) (lf 127005338443943)) (node (lf 106114751783081) (lf 106994141370980030466244642) (lf 3416479) (lf 106114751783081)) (node (lf 106115288719529) (lf 132507057873069) (lf 1597603) (lf 106115288719529)))) (node (node (node (lf 1335431) (lf 1540266) (lf 132506990739632) (lf 13087653934)) (node (lf 10330573028832560988168) (lf 13490512009) (lf 3195139) (lf 16241279054)) (node (lf 15637881001) (lf 1777753) (lf 3490139) (lf 15637881001)) (node (lf 12282405043) (lf 127558852591782) (lf 131951059927056) (lf 12282405043))) (node (node (lf 13745036271623) (lf 139101174472877) (lf 66528306159701) (lf 12214517814)) (node (lf 1581213) (lf 14832738507) (lf 3490065) (lf 16107044954)) (node (lf 4094042157) (lf 136354006106264) (lf 3211625) (lf 4094042157)) (node (lf 16443187381) (lf 136905372803273) (lf 128653061865496) (lf 16443187381))) (node (node (lf 43431850270727) (lf 811075) (lf 9298276040563618513076) (lf 15369502784)) (node (lf 10773348927599370633250) (lf 5436465169) (lf 3162419) (lf 136354877866086)) (node (lf 11745444006) (lf 138553297830044) (lf 3277173) (lf 11745444006)) (node (lf 1515577) (lf 129207784521898) (lf 128653330300956) (lf 1515577))) (node (node (lf 115460667506835) (lf 1026937276964864194) (lf 136904768684216) (lf 15436636262)) (node (lf 100617059360903) (lf 1744981) (lf 3359055) (lf 100617059360903)) (node (lf 132504104607919) (lf 8929278099347788546210) (lf 3383707) (lf 132504104607919)) (node (lf 136901614297257) (lf 139104396091597) (lf 737315) (lf 136901614297257)))) (node (node (node (lf 1597579) (lf 68723570810909) (lf 64329148555347) (lf 11677769774)) (node (lf 972878684850651272) (lf 1663051) (lf 3326211) (lf 827478)) (node (lf 10994736874783114616866) (lf 5973401625) (lf 3440993) (lf 10994736874783114616866)) (node (lf 12282388627) (lf 62129454243913) (lf 85772107743256) (lf 12282388627))) (node (node (lf 1812062219) (lf 450607) (lf 68727597867061) (lf 126456051843126)) (node (lf 12953297049) (lf 15906513101) (lf 3522845) (lf 15436914790)) (node (lf 11611234445) (lf 1810525) (lf 3506539) (lf 11611234445)) (node (lf 1499191) (lf 9150634525732254580904) (lf 138548666662936) (lf 1499191))) (node (node (lf 9961448974183116652550) (lf 1859779) (lf 2039929) (lf 133053792796736)) (node (lf 1876137) (lf 7583965201) (lf 3211583) (lf 136355146301546)) (node (lf 62125695688721) (lf 23623073880) (lf 3408249) (lf 62125695688721)) (node (lf 31339772715033) (lf 68726792478797) (lf 138548935098396) (lf 31339772715033))) (node (node (lf 954862087250813074) (lf 56630687948871) (lf 1711436585663037532) (lf 16107724912)) (node (lf 6715398561535624495238) (lf 14832804051) (lf 3490127) (lf 6715398561535624495238)) (node (lf 132503030833297) (lf 958565) (lf 10939924496) (lf 132503030833297)) (node (lf 136901614280857) (lf 9298226494919463764140) (lf 15435874339) (lf 136901614280857)))) (node (node (node (lf 1543626759) (lf 12953559197) (lf 1666395090623021106) (lf 131953073193006)) (node (lf 1286173) (lf 58829979639883) (lf 3514795) (lf 16107044950)) (node (lf 15772000427) (lf 8120901705) (lf 3539297) (lf 15772000427)) (node (lf 1482805) (lf 66528037642281) (lf 100065759117336) (lf 1482805))) (node (node (lf 13624254603) (lf 12953559225) (lf 139104933028083) (lf 136351656640566)) (node (lf 352291) (lf 1504246261309063182) (lf 3260709) (lf 16108003440)) (node (lf 15906349229) (lf 6241869853) (lf 3408241) (lf 15906349229)) (node (lf 3825655831) (lf 1630362445917470762) (lf 105563585773596) (lf 3825655831))) (node (node (lf 10035389090457605750792) (lf 1679555) (lf 1693419988130136120) (lf 1597518)) (node (lf 1026919682631073954) (lf 63228026200147) (lf 3547567) (lf 136355683172466)) (node (lf 91880723694654925561987088) (lf 1859683) (lf 3187075) (lf 91880723694654925561987088)) (node (lf 66524279021593) (lf 68726792233005) (lf 12215148598) (lf 66524279021593))) (node (node (lf 30238247673863) (lf 109964519030918) (lf 139104664527037) (lf 16913031292)) (node (lf 3825606697) (lf 14564368533) (lf 3408215) (lf 3825606697)) (node (lf 132504104607889) (lf 2007269) (lf 9664225296) (lf 132504104607889)) (node (lf 136901614182553) (lf 62129454063665) (lf 16107462768) (lf 136901614182553))))) (node (node (node (node (lf 9518817198302440800262) (lf 12685041835) (lf 132507057856721) (lf 100067235512366)) (node (lf 1253401) (lf 14027399367) (lf 139104060407996) (lf 15435874382)) (node (lf 15637749927) (lf 1540279456911474710) (lf 3391835) (lf 15637749927)) (node (lf 8855301943827363070096) (lf 128108608643239) (lf 15369109520) (lf 8855301943827363070096))) (node (node (lf 11208302727) (lf 16980091053) (lf 133605831098546) (lf 12214362166)) (node (lf 990895282651824268) (lf 1679437) (lf 3211535) (lf 1876058)) (node (lf 8633859947400709554314) (lf 136354006204616) (lf 3408231) (lf 8633859947400709554314)) (node (lf 12148170901) (lf 132506789404841) (lf 10201284632) (lf 12148170901))) (node (node (lf 42333143965709) (lf 581699) (lf 134706483601589) (lf 12885606464)) (node (lf 1466531) (lf 62127843434573) (lf 3309867) (lf 16913309820)) (node (lf 96768768688294) (lf 138553297895628) (lf 3359091) (lf 96768768688294)) (node (lf 12349530290) (lf 129758144512202) (lf 10469720092) (lf 12349530290))) (node (node (lf 5570256915) (lf 1745101) (lf 136905574121688) (lf 1597541)) (node (lf 100616656707719) (lf 63228026183699) (lf 3457353) (lf 100616656707719)) (node (lf 97318524493969) (lf 133606435250403) (lf 3441021) (lf 97318524493969)) (node (lf 106115288719513) (lf 139104127639757) (lf 639011) (lf 106115288719513)))) (node (node (node (lf 1597575) (lf 1458346) (lf 132506990543024) (lf 11677581358)) (node (lf 10330573028832560971784) (lf 14564335817) (lf 3227907) (lf 16643981390)) (node (lf 15637749897) (lf 5973401685) (lf 3318163) (lf 15637749897)) (node (lf 133602945179827) (lf 127008761233574) (lf 133050571571216) (lf 133602945179827))) (node (node (lf 22541666230281) (lf 9298023808193998979228) (lf 68727329415253) (lf 12214550582)) (node (lf 1253521) (lf 15906480331) (lf 3522833) (lf 16241279066)) (node (lf 7315267629) (lf 1558296054712647754) (lf 3359083) (lf 7315267629)) (node (lf 12685058197) (lf 136905372803241) (lf 131951596797976) (lf 12685058197))) (node (node (lf 43433863553039) (lf 1630403) (lf 9150688575524852891828) (lf 126456722931776)) (node (lf 1482915) (lf 62127843434513) (lf 3309875) (lf 138553901154406)) (node (lf 1450033) (lf 6241853521) (lf 3342709) (lf 1450033)) (node (lf 31339772813337) (lf 1941613) (lf 131951865233436) (lf 31339772813337))) (node (node (lf 15944596496403) (lf 1630279) (lf 1121530463204868280) (lf 15704342595)) (node (lf 127005875364007) (lf 7852433491) (lf 3408207) (lf 127005875364007)) (node (lf 132503030849681) (lf 827491) (lf 83572547584016) (lf 132503030849681)) (node (lf 136901614297241) (lf 139104396091565) (lf 1335386) (lf 136901614297241)))) (node (node (node (lf 1335443) (lf 68723570745373) (lf 1666395641519816786) (lf 15369355310)) (node (lf 50029725442067) (lf 50033081294923) (lf 3350935) (lf 1876054)) (node (lf 11745468587) (lf 66526426882073) (lf 3473761) (lf 11745468587)) (node (lf 16308953267) (lf 62129454243881) (lf 10200834072) (lf 16308953267))) (node (node (lf 2885804043) (lf 174826644226094) (lf 68727329169461) (lf 128655075131446)) (node (lf 12953297041) (lf 15906611405) (lf 3178789) (lf 15704342629)) (node (lf 15906218155) (lf 6241869909) (lf 3178861) (lf 15906218155)) (node (lf 3825655859) (lf 9150666052578913616040) (lf 10469269532) (lf 3825655859))) (node (node (lf 1187857) (lf 827469) (lf 66528306077785) (lf 136352327729216)) (node (lf 1482925) (lf 114912656949392) (lf 3277119) (lf 138554169589866)) (node (lf 62125695672337) (lf 23623073872) (lf 3424633) (lf 62125695672337)) (node (lf 66524279136281) (lf 68726792478765) (lf 11677319203) (lf 66524279136281))) (node (node (lf 954862087519248530) (lf 47834057990151) (lf 1711436585663037500) (lf 16241279043)) (node (lf 8486285992611741450374) (lf 16443416787) (lf 3391829) (lf 8486285992611741450374)) (node (lf 106114751733905) (lf 1876195) (lf 95667175669776) (lf 106114751733905)) (node (lf 106115288604825) (lf 9298240007367613317292) (lf 15436374118) (lf 106115288604825)))) (node (node (node (lf 4764852231) (lf 16980123837) (lf 134706483716275) (lf 133052584837166)) (node (lf 33537051025429) (lf 50033081278475) (lf 3547567) (lf 16241279062)) (node (lf 11745452171) (lf 5973286937) (lf 3162467) (lf 11745452171)) (node (lf 3825639475) (lf 62129453998121) (lf 105563317338136) (lf 3825639475))) (node (node (lf 13624500363) (lf 12953559217) (lf 136905641320661) (lf 138550679928886)) (node (lf 417827) (lf 1504246261309030414) (lf 3309861) (lf 16241279077)) (node (lf 1433647) (lf 68725718605853) (lf 3441009) (lf 1433647)) (node (lf 3691307031) (lf 1630362445917274154) (lf 10469531676) (lf 3691307031))) (node (node (lf 11879456909) (lf 1745091) (lf 1693419987324829752) (lf 704579)) (node (lf 1368103) (lf 50033483997203) (lf 3178821) (lf 138554706460786)) (node (lf 106114751783085) (lf 63229100089443) (lf 3219847) (lf 106114751783085)) (node (lf 106115288719541) (lf 110016824868412175078228012) (lf 12885426211) (lf 106115288719541))) (node (node (lf 47830433718279) (lf 1646665) (lf 139104127525053) (lf 704590)) (node (lf 7046832169) (lf 16443482325) (lf 3424599) (lf 7046832169)) (node (lf 7084346957107568115856) (lf 1892455) (lf 13087408144) (lf 7084346957107568115856)) (node (lf 7084382990303170461848) (lf 1657386792527921232) (lf 16241680498) (lf 7084382990303170461848))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5560aa815b0c11 0x5542bb81530af5 0x55616582ba82a7 0x136a370c56d0a49) (w 0x15642ab449f893e 0x155c2ac853e89b7 0x1b961b383888dc7 0x1b9e11982310c0d)) (q (w 0x155c374c5590a29 0x1174376c3590dd7 0x1bc61c984588ddf 0x154a379c56d0aa5) (w 0xe4c37883810dc2 0x138c28784be8deb 0x14a237bc259019a 0x40c0e345298936))) (q (q (w 0xeda37dc1cb0df3 0x15b429d46fd820e 0x1c06375845c8dff 0x1c0e250851106b1) (w 0x532256c51b0959 0x65c0e347058242 0x1ab419e85ce8e0f 0x1c2616a83588b9f)) (q (w 0x169419e80a90b89 0xd5c18983210d26 0x66400d470b86b2 0x1574266470d818e) (w 0x1c3e0d68452899b 0x1bfe1ff86ff0a49 0x464388c1630291 0x4cc09b84828e27)))) (q (q (q (w 0x1c5e1f0840a8e2b 0x196238cc0ef0715 0x7c406e471b843a 0x1c6e114871a83e3) (w 0x1c762b185650a25 0x1c7e33085eb0035 0x1462390c4a10ac1 0x150c27947238a36)) (q (w 0x13d628d84f489e7 0x1444392c56d0a09 0x19942f7801a8e4f 0x181433e801a8bdf) (w 0x190c2f0801a8cfb 0x7c60fb81f08bc3 0x6a0fbc0ef028d 0xdf424045f38be6))) (q (q (w 0x156427f472986f6 0x1cb62b684fa8e57 0x177400d472f8aa6 0x1cac27845dd8c52) (w 0x18b40e986a08e63 0x3bc0e547338c8e 0x18b4189863c8e6b 0x1ce639685108e6f)) (q (w 0x158a39dc3570612 0x14641ab473d8aca 0x59406e449d893a 0x1a5c2f586110432) (w 0x17ac06e473f8272 0x31c10445eb8d2e 0xdf42414741818a 0x1d040f8874386f6))))) (q (q (q (q (w 0x1b1c30280dc83e3 0x33424b84c08c0b 0x130627682be892f 0x108a3a0c43d08d5) (w 0x87c105474586fa 0x1d2611a86088e8f 0xf2a260c4a10981 0x1304288474b8242)) (q (w 0x1d360b682428983 0xf221adc71d06b5 0x15b4276471d86ce 0x141a3a8c5110e9f) (w 0x1d4e27e85078aca 0x1d5636783a50db5 0x532294c5290a01 0xb8c354475781de))) (q (q (w 0x84c31147598d96 0x47c106475b8b72 0x1764306801a8ebb 0x19742f4801a8ebf) (w 0x1d860d380768bd3 0x3da3b1c11f0291 0x41c20840f78186 0x103414883b48ecb)) (q (w 0x5940a54767881e 0xdf4234476981c2 0x6540e3476b86f2 0xa3c14984108edb) (w 0x126e24d85408edf 0x1dc630883130c41 0x1dce099813d0795 0x80a3bac56d0a5d)))) (q (q (q (w 0x151a3bbc0d101ae 0xf3c20647798ada 0x103415a83f48ef7 0x1df606a810d0822) (w 0x159a2a3c7210a8d 0x12662ab84790932 0x82a1fac37b07e9 0x15522b3c1a30356)) (q (w 0x157424447218e7a 0x33400384b70eff 0x1e0e216845c8f03 0x15223c2c32108b9) (w 0x159429347878aca 0x152620e83850a92 0x1a3c4c0b10b49 0xefa244c48b0912))) (q (q (w 0x1cf429e448b8a5e 0x122e250848a8a5f 0x16ca3c5c42b0835 0x11e20e8c1d103a6) (w 0x75c3c2478d8856 0x3241bb836a8f0b 0x1e3e375845e86d7 0xf223c8c39308bd)) (q (w 0x74c33d479387c2 0x6a424241d38c86 0xcd421484848f2b 0x1e662a185328f2f) (w 0x1e6e09981390291 0x14c23cec1010291 0x75c3c445318aca 0x90a3c4c1b50e66)))))) (q (q (q (q (q (w 0xbfc243479f83ca 0x1e8e10f84848f43 0x16323d2c4110ca5 0x5460a9861d02a2) (w 0x14ea0a9c3d108f5 0x75c32b47a78e5a 0x1eae1e884028f53 0x195a37cc6f901ed)) (q (w 0x1eb6214842b08ce 0xed2379c6f309d9 0x1ebe205840f0216 0x119c23681ad08a1) (w 0x1ece1e886528f63 0x1ed6215831708b9 0x60e0c280d10305 0x6161c8842908cd))) (q (q (w 0xeca3dbc39108d9 0x1ee6233846b021a 0x72a3ddc1230299 0x166400d47bd8df2) (w 0x14fc20245998b42 0x12842b0847a8a7f 0x1c3bf84de8943 0xc401684df84b2)) (q (w 0x22c046807300de 0x1dfe08480dc8b43 0x83a3dfc1970395 0x86c10647c1832e) (w 0x1f1617d84808f87 0x9f21b4c37706d1 0x99c1a647c78512 0x146c2a2434b8696)))) (q (q (q (w 0x119c086846a869b 0x1f2e0cb84268f93 0x1f3601781dd0119 0x1f3e14b829f09bd) (w 0x1f4614882870719 0x12040d5813d01b9 0x14123e9c46b0f92 0x18b2250c32f0942)) (q (w 0x1032282c62f05c6 0x1d441a847d582f2 0x1f6616582bd0faf 0xd623edc3a50821) (w 0x1f7e18487dd8e72 0x11b43d884410efd 0xb6c26f477f88ce 0x150c28547e185ca))) (q (q (w 0x14ce1e0832f0a66 0x1bb422f47e3853a 0x1f961c986ed8642 0xd523cec79d0299) (w 0x1fa619887e78e4e 0x143420b851b0a95 0xd361a685188fd7 0xfda3f6c1970845)) (q (w 0x404106841108fa 0x114a23ec0f501a2 0x37423687ef87d2 0x6a423e80e90386) (w 0xbac1c58421084e 0x1f1c131828b050e 0x11f61b383c904fa 0x3743e3c3e5076d))))) (q (q (q (q (w 0x1f1a3f8c447087e 0x63c0e180dd08d6 0x1fc4210842305e6 0xbaa3e3c10704da) (w 0x1fbc06e47f38c1a 0x1fcc21084270352 0x3d43e382630752 0x17641c4838f020e)) (q (w 0x11f41b3860d0c2e 0x17641e683c90546 0x441b3860d0c2e 0x1092151c12501eb) (w 0x1d4415d43a98312 0x15da3e3c35908fb 0x1fbe3e382cd015e 0x10441e2805f0081))) (q (q (w 0xb3430e84210aee 0x55421483910586 0x13c43c2845f0576 0x13fc2b685590aa6) (w 0xc5c040830909f6 0x166c0eb861104ea 0x10630382a30c32 0x184413a87710fdd)) (q (w 0x183c15186190082 0x844106404188aa 0xf84311833b08f6 0xe4c210861d078a) (w 0x15843c2845f0852 0xc2427d856d0aa6 0x184413a83170102 0x18641e7859b03ae)))) (q (q (q (w 0x188a02fc6070546 0x1c0c29244f187c2 0x14841b285258702 0x1f3c24983990a1e) (w 0x9d40418085000e 0x15dc16687df059a 0x184413a8771015e 0x182c22a804100be)) (q (w 0xee420986150bae 0x1864303803305da 0xce30982a30c1e 0x68c020c3e501b9) (w 0x17e23587c90f72 0x1c0e30481f901b9 0x68c10682310ee6 0x14ac1c0839108d2))) (q (q (w 0x176418485030a36 0x166a3f7c6070c2e 0x9d43f783230102 0xf1402f830d0c22) (w 0x10fc210842506ba 0x186430386170bb2 0x13c6278861c8fdf 0x13fe27f86e906a9)) (q (w 0x183c3f780330c41 0x4943e040338546 0x1ba61d3838a8547 0x166a3f9c32106a9) (w 0xd941c047f58162 0xa8c01947f78a42 0x1fe60cb84248067 0x1dc422e81bd0611))))))) (q (q (q (q (q (q (w 0x155427e861104ea 0x84423b85630aca 0xa8c3108607041a 0x10a421f84430c46) (w 0x183c07a84210c32 0xf3c019803f0786 0x109c1e2820e8067 0xd5207ac60d0e1a)) (q (w 0xa8e2b185650a26 0x155619d83c388ea 0x16e2019c03301e9 0xcec19e86230452) (w 0x1fee059857681eb 0x10fc30787f90fdd 0x110c2aa86228fdf 0xd341ff47fd8852))) (q (q (w 0x1dcc06e47ff86aa 0x10940738209088e 0x1f2c0cb87bf078a 0x139627282589003) (w 0xd6419d82cb09e1 0x15b428884f186aa 0x185c2ec88009007 0x6fc18448018c0e)) (q (w 0x15b429584fb070a 0x201628c85110a36 0x10841ae827509e2 0x18441e786130ffa) (w 0x1fbc3b888010c1e 0xa92278c6190066 0x13c413387ef8c1a 0x1ba2278c0330012)))) (q (q (q (w 0x3ae06e83f701d6 0x1fc41c480290715 0x111c22180eb01a2 0x13c413383670842) (w 0xce30b85d90066 0x1063e480410f71 0x119a075c6ff0701 0xb2c0754407880e)) (q (w 0x146c28144f18726 0x1ba6092870c8a07 0xe4c37886e307fd 0x1822371c6190c3a) (w 0x137426846ff8162 0x146c2b5847a89a3 0x1b8a3f8c3550a32 0x90a371c61d0596))) (q (q (w 0xb2c1ab47fd82f2 0x722403c60f1003 0xb2c20148098052 0x81c121860f029e) (w 0x14f4373860903f2 0x114c06e85630aca 0xf3421481a908ea 0x188c30b85d90842)) (q (w 0x68c37387028a7b 0xc343ff839108d2 0x187430b85d90f72 0xe4c3b887fe8e07) (w 0x183c16587030c42 0x186430e853d083e 0xf3c0cb86230676 0xf9c1f183eb055e))))) (q (q (q (q (w 0x185c306803304da 0x159428988068a7b 0x109421484750ac6 0x18741e7833b0a7a) (w 0x9b41f3862307c6 0x14f630b860d0066 0x184a075c39101d5 0xa4374453d8a7a)) (q (w 0x114c1d583890716 0x109c1e681a901ba 0xfac29e83670842 0xcc13682af07ce) (w 0xce30686170bb2 0xd5a29ec2d506ad 0x145c1ab45638e4e 0xb2c1ff85410a86))) (q (q (w 0xffc3d383048e07 0xd623d3c2cb04ea 0xffc2a085430a2e 0xc1440184fa8a83) (w 0x1fea401c60f04ea 0x1f7418247fb85aa 0xd9407547dd8596 0x143c0fe852108da)) (q (w 0x96422084e301ba 0xc5418787b90b36 0x1f7418687710622 0xfac30782cb04ea) (w 0x17642eb860b054e 0xee420986170c2a 0x186401982d9079e 0x183a075c6110c3a)))) (q (q (q (w 0x18843b883930f4e 0x9b417982f70f72 0x183430b861101d6 0x186401982d9079e) (w 0xe4c1c040eb8c3a 0x1f7608481c88f4f 0x6ac21183c50411 0x1764235804100be)) (q (w 0xf8c13682f705e6 0xcc30b860d01d6 0x145439583068083 0x1043b8880280bf) (w 0xcc308861305b2 0x40c23640418c32 0x372075c3ab0716 0xbdc220826d07d6))) (q (q (w 0xd9c075846b07d7 0x201e0d180dc9007 0x1212405c0e90715 0x9b417982f50fa6) (w 0xfaa3e9c3e7087a 0xc34020836701d6 0x176430b860d0066 0xf3c214855487d7)) (q (w 0x183401987d30c46 0xcba2aac5d90c2e 0xf3414a87e78fce 0xbac13383f7026e) (w 0xb642aa842300d6 0x188c19d804106ce 0x185c30680330fa6 0x4f410645558bb2)))))) (q (q (q (q (q (w 0x374406c1370fa7 0x3ac40184230346 0xd9c2aa830d07d6 0x185c30680330082) (w 0x9f2075c6130bb2 0xa61c4838b0052 0xfae1c486fd071d 0xa4165839107fd)) (q (w 0x13ec2b6853b0c1e 0x18343088771060a 0x187401982d9079e 0xd9c07583eb04de) (w 0x119a075c6170082 0x64c06e43eb874a 0x108c1b38029074e 0xf941f1826d05ee))) (q (q (w 0x183430b85d901d6 0xce02083670066 0x1822020c43d0901 0x143c3fb40eb8eb6) (w 0x1c3f08493072a 0xc2414f82e5003a 0x13ec0aa82bf060a 0x146c2b6852b09da)) (q (w 0x9d41a885190a22 0x41c1d9453b8596 0x72437ec46d0aab 0x63c21247f783de) (w 0x1fdc373418f8882 0xc542cd80b10c12 0x182c19d853b061a 0x186430b86150bae)))) (q (q (q (w 0x1fde30786110c3a 0x9b415383b90826 0x200e30986170c1a 0x109415682070795) (w 0x188c21e80410906 0x183413680331006 0x138c12c48038c2e 0x12fc1c0850f04e6)) (q (w 0x3f421080cd06ba 0x10142148433086a 0x14ac2a286f108be 0xf6c28c851b0ab6) (w 0xb2c1c987ff06a2 0x138e1ae842081fb 0x108421381a908a5 0x1564097853e901f))) (q (q (w 0x1b8c29b855707be 0x147c214855d08b2 0x182c1ae83650842 0xee420986150bae) (w 0x187416586190726 0x18641c9852486cb 0xd941efc61d0596 0x11621b2c60f04ea)) (q (w 0x3f430745378dd6 0x18542eb860b0676 0xd9431082a70c32 0x187415386190ee2) (w 0x9b440186110c42 0xd9630986170c1a 0x1dcc20583af01b9 0x120c15682b3034a))))) (q (q (q (q (w 0x14fe21e8041084a 0x155e15e875106ad 0x108430384610391 0xc241ae80df037e) (w 0x14ac27d83810706 0x1464288851b0ada 0x63c37341bf8722 0x5f40ba860901ba)) (q (w 0x6fc1a882cd0aee 0x1764205840f075e 0x7220bec2750c2e 0x37c19480dd03fa) (w 0x181c1c2877f031e 0x1034402852b0262 0x14640df835d0a36 0xaac1a883c70796))) (q (q (w 0x188c19d817d0586 0xcc306826d0a7e 0x184413a85d90c2e 0x14fe0f78706831f) (w 0x166c37f86e38dce 0x183c308818f062a 0x1f3a0c7c3650c32 0xe6401082e505b6)) (q (w 0xe041c282bb060a 0x15b429584ed09f6 0x1cec28c85110a36 0x121a010c27506a2) (w 0xcf431185b90452 0x18443b880210676 0xacc30783c706ba 0x18843d782c30556)))) (q (q (q (w 0x18542eb860b031e 0x183413686190066 0xd620c7c3650c2e 0x63c30942db8982) (w 0xd9628d850c831f 0xb2c14b87d702a9 0xc3430787f704ea 0x104c30b861d0f72)) (q (w 0xcec308843f0c32 0x5ec09888068983 0xd440df840d08d2 0x17640be82c305ae) (w 0x183c13a84250c2e 0x7ec3718608837f 0xc3418a846b0b36 0xcec30c81bf09db))) (q (q (w 0xb0c23e8350837f 0x183c276827502fa 0x13040df83cb052a 0x10fc13380330772) (w 0xcec30c8611031e 0x1f2411380dc82fb 0x10424182f9034a 0x185c2ec817d0c46)) (q (w 0x63c21f84250066 0x1bcc378417d8c26 0xf643ff41bf82aa 0x13060cb86e688fb) (w 0xf241e3803f0549 0x3f4165847c89db 0x11cc37a40fd8726 0x3f613a80fd09e2)))))))) (q (q (q (q (q (q (q (w 0x9d4210835d07bd 0x120431143df8c32 0x182c01083350676 0x1492010c6150bae) (w 0x11ce30c840d0722 0x1ebc16180210c25 0x185c307877107be 0xd7430886210c32)) (q (w 0x86019817d0842 0x6fc1ae8295078d 0x1f1a07ec27501fa 0x3720dfc3c7052a) (w 0xd74239817b02ea 0x1ebc16182d7037e 0x183c13a80fd0c3a 0x18542ec85d70c16))) (q (q (w 0x188c3b886190c2e 0x8421484470886 0x63c13386210c22 0xaea010c17d0066) (w 0x9d40aa40fd84ea 0x99c01f87ee82fb 0xcc1b383c70e3a 0x1304304418f8042)) (q (w 0x118406e81310486 0x6a430b85d90756 0x1084243880f0052 0xab438e8427040e) (w 0x185c306818f04da 0x840198367078e 0x63e1d2840a8043 0x1d820dfc25506d5)))) (q (q (q (w 0x3241b4436b80d2 0xbae12982ea86d3 0x11421efc37d089d 0x3241b6444386fa) (w 0x9ee127827a86db 0x66a13ec24f04f9 0x314093419b818e 0xa9612882a4824f)) (q (w 0x3e2174c25305d1 0xdf422640f98186 0x11361be870e888f 0xfca227c37d08a5) (w 0xde41d943f386f6 0xede1bc83b68767 0xed21fbc37b07ed 0x8e40a843b586f2))) (q (q (w 0x45605e811482a3 0xe8a1d0c3710741 0xdd421d43a386e2 0x10e61ba84388877) (w 0x44a05fc0bf0315 0x3041b14113817a 0xd8606083608317 0x1f3a1b1c7890d41)) (q (w 0x92c3f044518492 0x114e24980068497 0x1a239c495000d 0x123c003447d891a) (w 0x1e2488006891b 0xe2012c4a30049 0x12dc0664039894a 0x124625c80cc891f))))) (q (q (q (q (w 0x332249c4bb0199 0x12fc0664495897a 0x128e26b8236819b 0x8da252c4d5046d) (w 0x138412c423789a6 0xa16273828484b3 0xaa225bc4eb0551 0x13dc17842a989d2)) (q (w 0xbc627c82f08973 0x12e2154c5650551 0x156401244b98aca 0xbc62ac82f0804b) (w 0x12da142c5430509 0x15b401c44b78a86 0x12be26e84ae8073 0x12d2258c4dd0961))) (q (q (w 0x157428f44b589ba 0x12f62ae84c28977 0x11f211bc55d046d 0x157c248447d8abe) (w 0x12362a8848c8923 0x1a249c5510925 0x14e424a40078a72 0x96629c8258892b)) (q (w 0x12a2229c50f08a5 0x136426444a989b2 0x11ce26c8472897f 0x6a061c0c30035) (w 0x32400d40cf819e 0x316062801a8193 0x6a063c0c70035 0x17c400d44c18bc6)))) (q (q (q (w 0x13262fb801a8987 0x6a269c5ff0035 0x180400d44d58bfa 0x13662fd801a89af) (w 0x37200dc5750035 0x4c06e400d801a 0x5e00b80dc8027 0x62a06ec5e501b9)) (q (w 0x9341b0418b849a 0x62e1b7818a86c3 0x17ca1b0c36f06c1 0x9541b444dd8cd2) (w 0xdb61bb836c89c3 0x1302064c2550191 0x199c2614245848a 0x37633480dc8983))) (q (q (w 0x134a261c66d0991 0x19d426a44c98cf2 0x135633d84d689a7 0x6a26bc67109b1) (w 0x87c0f8401b8afe 0x3f614e80fc83e3 0x31a26cc50709dd 0x108a273c013001a)) (q (w 0x133a274c2eb00d6 0x1cbc18344eb88a6 0xbdc21344f188ba 0x4ec1fa42f78846) (w 0xfca27bc40b0822 0x138a27cc485027a 0x11cc29144e385b2 0x5c006875e89f7)))))) (q (q (q (q (q (w 0x87c243450d8026 0x146621484208a1f 0x9e60268279057d 0x13c226cc4d9065d) (w 0xa7425044f18102 0xd9429544a187a2 0xa7413a8381065e 0x7cc0fc850c8703)) (q (w 0x204183451b8c2e 0x13c60eb84f08a3f 0xcfc109849908b9 0x9c422844998856) (w 0x13ee27d83608a4b 0xc141dd87990a01 0xb8c14e827506be 0xd741e3861a8a73))) (q (q (w 0x1ec2284543879e 0x156621586228aa3 0x15761ed83d90ded 0x12022afc3d107fd) (w 0x159622484f989f2 0x10322b6c3a50051 0x10a4235457587ca 0x17663f5832e8aff)) (q (w 0x121a286c6170a19 0x9b207ac33501ea 0xcba1a1c343068a 0xa54197434585b2) (w 0xd9c16c83c70bc7 0xbe43e245e58042 0x17ce1e884748be3 0x3ae05480b101d5)))) (q (q (q (w 0x1032276c26109d9 0x1792148c40f0522 0x13b6306836709da 0xb022f2c367101d) (w 0x17de13b8309003a 0xf1a2fdc72306a9 0x6e405f45fd86ce 0x17fe16583588373)) (q (w 0x11e228cc2d90a31 0x98c01046018546 0x17ca2f2c6170bca 0x9841fb45f38856) (w 0x17f41e68033026e 0xa2c1c5403386ce 0x87c106428b871e 0x17e02f83548bfb))) (q (q (w 0x66a333c34106a9 0x83c1068669834a 0xa3c14987168ce3 0x11140c984228cf7) (w 0x179414a8344888b 0x9d418243458066 0x1b8e10884788bcb 0x86c379c11d0419)) (q (w 0xb1c1ec83fe8deb 0x1bfe04c824a858f 0x9b2387c2270a19 0xa240144717875a) (w 0xc8c136471d8712 0xeb43d84323864a 0x78c23443ad84c6 0x88c242472f8896))))) (q (q (q (q (w 0x12f408947518896 0xe441c44761891e 0x1e260ca81ca8eff 0x126c23a818507fd) (w 0x616289873d0a2e 0x8843d7c18d0415 0xeac0f6846c8f63 0x166c04086068f73)) (q (w 0x1f3e0ca875e8f8b 0x1c9e1aa87270665 0x1c723ebc2e30bc9 0x14d2306c60d06ce) (w 0x65c10547e18e46 0x1fbe165855e8fd7 0x1fde22081930849 0x1c3a3ffc3ef0905))) (q (q (w 0x13a4210470f8356 0x200e10d824289d3 0xeca402c0ad0b71 0xf8c13643b38216) (w 0x10740d0843a900f 0xc5428f41a1882e 0x147e2b2826c8877 0xd522b2c34d0805)) (q (w 0x98c1a446eb8dd6 0x204610f8208901f 0x82371c4290dc5 0x17c4136481385e6) (w 0xc9a33dc3e10cf6 0xe9c3ea48139026 0x20560cc820e8fab 0x1b8e10586e30849)))) (q (q (q (w 0xe6c29bc53706b1 0xb4044481785a6 0xeac0fe846c9033 0x207613383f29037) (w 0x1c2440fc34d0809 0xb8c183482185aa 0x209617183049047 0xc2e19787530615)) (q (w 0x3f23a9c44b08d5 0x11b2413c29d09b2 0x4ec241482983f2 0xa1402c815c9057) (w 0x124413984cb057e 0x185421784310aba 0x101409785d70c16 0x1fc202cc49b07fe))) (q (q (w 0x864286412f8682 0x16430c42739006 0x8e413980fb0756 0xd0423c85110e9e) (w 0x144c39e80ad0b72 0x10140a782430422 0xb2c1ac85170936 0x14ec30840598722)) (q (w 0x187c276861904e7 0x175c305861500b2 0x186c16385110e4a 0xd041ff83cf0fde) (w 0x145c24d80ad0b72 0xe4430782cb06b2 0x166309830d08ca 0x10ac30d88130c3d))))))) (q (q (q (q (q (q (w 0x1cf423d847907a2 0x16e41a083550a26 0x4341218211015a 0x187431083b70216) (w 0x164149830d0c46 0x110a02cc6230c3a 0xb1e234828585f6 0xffe16a85650e11)) (q (w 0x1802218c0b30301 0x2b42dc84658682 0xa8422944ed8422 0x2343e3806f00fa) (w 0xa861418281011e 0x139414c80470551 0x35c21842998542 0x9cc30942a181a6))) (q (q (w 0x9ce307860d0c32 0xc342eb860b0c2a 0x10a423a83d90772 0x1cf415084430826) (w 0x16e41a083550a26 0x188c30e8243015a 0x13b423482fb061a 0x11a4214830d0c46)) (q (w 0x16e41a083c28543 0x10a41868623015a 0xa8430d83d108d2 0x187a150c6230c3a) (w 0xb6417181c10752 0x1cb41c6843b01be 0x1474288861909a2 0x1cec1a8826f04ea)))) (q (q (q (w 0x183c19d80810596 0x181c2cd86130c22 0x73423181e903f6 0xc34311861d0542) (w 0x85c37b41fb80b2 0xb44169839d0866 0x100c200847508f6 0x145c289849b0e7a)) (q (w 0x14341a0819d06aa 0x5dc05b81710b72 0x182c30a83ff0aee 0x2fa0b8c14f0bae) (w 0x105c20c82e1036e 0x123c29184cd06c2 0xe74150c55d092e 0x1164378845d042a))) (q (q (w 0x1de439e84db08f2 0xd5428885130a2a 0x205c05685b90682 0x175c30586150856) (w 0x166a154c3db07a2 0x15742bb81dd0172 0x10d421982d305aa 0xe4c378845f080a)) (q (w 0x126c26d860d0c32 0xd041aa85170a2a 0xaa430f80ad0b72 0x53c0b883d10c36) (w 0x175c30586150486 0x186a0b8c30d0c3a 0x11ec1e883d904e6 0x187c1aa85130e7a))))) (q (q (q (q (w 0x13b42dc842b0682 0x18540b88211015a 0xc3430e85d70c16 0xa6c08941718c42) (w 0xb2c3074273877a 0x10d4219855d0806 0x117c22e839d0736 0x145c28a849b09b6)) (q (w 0xa6e2eb860b0c2a 0xb4623d83fb08bd 0x129430782990c35 0x11c25b82950066) (w 0x33426584e502ba 0xff40968491092e 0x187c2ae829b08f6 0x10ac21a84330c32))) (q (q (w 0x11741c9839d0736 0x12c439e84db08be 0x147428b85130a2a 0x2b42dc834106aa) (w 0x5c40e680930b36 0x185402c81fb0c42 0x188c30e85d70c16 0x157202cc30d0472)) (q (w 0x122049c4350866 0xe6c15041718562 0x1bc410b8215073a 0x17cc23a845d08b2) (w 0x14443bc842b08f2 0x145426d85130e7a 0x10ac154847483f7 0xe740ee845e8533)))) (q (q (q (w 0xcc139861a83bb 0x57402384b7052a 0xb543db84048067 0x145c24d80b30aee) (w 0x576121814f06aa 0x187c30c83450c25 0x57431082990726 0xffc20283d10c36)) (q (w 0x53c059857705aa 0x1444392861d0486 0x144c39e85170936 0x576311805906aa) (w 0xe6c22f81d7046d 0x166c0ee8093091e 0x11ac31084350162 0x13b423d842907b6))) (q (q (w 0x1cf426d815d0422 0x18541aa85130a2a 0x8e430e85d70c16 0x1842049c62300b2) (w 0xe44202415d862a 0xd5c28b846d0936 0x53c059857705aa 0x157410a847884e7)) (q (w 0x1014201839d08ae 0x145c289849b0e7a 0x16e42bb82d506ae 0xc842cd80b50172) (w 0x9cc3108319063a 0x182c30a8243029e 0x15fc23c40b58bae 0x1c8c3fd83568173)))))) (q (q (q (q (q (w 0x2d410880b90ad6 0x188419087f4816b 0x16430e8093016a 0xd0440240938c46) (w 0x24e3118093016b 0xa6c39e84db05a1 0x186a05cc5130a2a 0x61428d83d10dea)) (q (w 0x2cc2bb82d506ae 0x12f40c58032830b 0x186429184e50996 0x10cc24b8491091e) (w 0xfec1c9839b07fa 0x117c22e861f01fe 0x136c09681fb042a 0x145414d85b90eea))) (q (q (w 0x2e405685110a2e 0x175c305861506aa 0x73411c86230c3a 0x24c30e81850c42) (w 0x188c05a862300b2 0x188405a81848067 0x2c42cd80330642 0x164311861d0126)) (q (w 0x52c07883688067 0x108431d40598242 0x24e16c835d082a 0xcf431f82290b75) (w 0x48410740b58676 0x4b6092820e8173 0x61610681a5041d 0x18cc00b80130bb9)))) (q (q (q (w 0xa6619e87e884e7 0x1dfa139c00d04e5 0xbcc210429b86ba 0xd741c442a185f6) (w 0xac6090820c8553 0xbaa168c3670541 0x12c12542d385e6 0xc660c9820885c3)) (q (w 0xf341e482af0549 0xcac131832c863b 0x9ce31982728657 0x3e2196c1990415) (w 0x11042114345820e 0x3940a343698326 0xb541ad8152873b 0xea60d4819a86b7))) (q (q (w 0x19c21e1c1a5045d 0x3bc0e443fd823e 0x314061814c8803 0x10c60b680ba882b) (w 0xd2222bc2930719 0x12462428483056e 0x119a252c76b0d85 0xdbc3c044bd861a)) (q (w 0x14c429344cb849a 0x11da266c3850782 0x1dbc40344ed8e42 0x10c02287808a37) (w 0x25c03780a08087 0x28621e84e8808b 0x89c24145278542 0x68c1bc84e707d2))))) (q (q (q (q (w 0x149c23587c908ce 0x108c210825300d6 0xabc1e6406b887a 0xb2c2c042af8792) (w 0x14ee16784048a4f 0x159637387490c49 0x18422a0c2cb0a81 0x18d22bfc62d046a)) (q (w 0x11a2300c619046a 0xb2c15e460d8212 0xcf42b183328ce3 0x44c22984c68ac7) (w 0x4c00684c88227 0x57c00644c78d82 0x30c0a346f182ca 0x374009800d018a))) (q (q (w 0x1d26391854a8e43 0x1c823bfc3130fd1 0x45c1064721802e 0x120c17f83de8f03) (w 0x13b422d47b7890e 0x13b600b85e088b7 0x193408b811f001a 0x3400984ec8fe3)) (q (w 0xbdc22644ed8c9a 0xad41fa444d8846 0x158a3fac40d0822 0x52a3fdc29d059a) (w 0xb34385480582c6 0x201e057857b0c8a 0x1952409c3130c8d 0x1bac22e48178f7e)))) (q (q (q (w 0x20b616685568dd7 0x1fc4417c79b0419 0x7bc0fa856509da 0x802418c1030162) (w 0x4cc10542018ace 0x70c2768833841e 0x40c058820103c2 0x155a418c8310403)) (q (w 0x1b8a2abc2cd053a 0x1954015811f0e1a 0xb64171826f029a 0x13c19782bb0c12) (w 0x191c3248557053a 0x1444392874f0c86 0xb341ab85130e7a 0xd04057857b0c8a))) (q (q (w 0x2c404880a90b7a 0xa2c13e46e39062 0x201c409870084fb 0x1efc32a842b0e03) (w 0x2c42b281ef0cae 0x70c1074807839a 0x784276811d100e 0x1b8c328856503d6)) (q (w 0xd9c1c748078162 0x13b408c882e9063 0x20d605881f503fa 0x80441bc3670715) (w 0xc1417284508403 0x9e413a83990576 0x19541c882010c9e 0x204c215843308be))))))))) (q (q (q (q (q (q (q (q (w 0x136c41a86570e02 0x144428a874f0e5a 0x15ec166833f06ae 0x191c32286490b7a) (w 0x192c0e680a9015e 0x1b8c32888070bbe 0x6ac10442018162 0x191c13a86448733)) (q (w 0x42408181468867 0xbfc3f583de8dc7 0x89c0f784870906 0x7ac27682010cb2) (w 0x832380c0b103c2 0x89c3808807826e 0x7ac27682010cb2 0x1dfa380c0b103c2))) (q (q (w 0x4243f8477f85c6 0x83241ac14d0296 0x13b43f88839844e 0x15942b388350206) (w 0x2c410086590e02 0x1c063d083de8403 0x80411988330a19 0x1e240e181eb03c2)) (q (w 0x8bc1a484808f43 0xdf4134826b06f6 0x82c08b80170152 0xcf42ab4481841e) (w 0xfa61f483c89067 0x1e8216dc2cd05b5 0x2c43c481c30902 0x20ba240c1eb03c2)))) (q (q (q (w 0x70c0a647a1822e 0xe2c13d482f841e 0xac1bb826506f2 0x47c20a80ed001a) (w 0x2443d080dd105e 0x24624081eb03c2 0x1c3c30f878d0c45 0x83c10681970422)) (q (w 0x3ac1ad861c8903 0x1c5430d840d0c46 0x120408e8131026e 0x117c22e83910852) (w 0x144c28a873d09b6 0xc4c19e82cd06ae 0x183c30985b90aee 0x188405480af0c22))) (q (q (w 0x7bc0f580910a1a 0x80411981cd03c2 0x786081814a8123 0x80437384818212) (w 0x20d43d08272906b 0x80411885670dce 0x68c1cc40918122 0xe6638084468403)) (q (w 0x111e16682d50d15 0x175619d833d0ba9 0xd62373c0c30395 0x1f92293c7090a4e) (w 0x1d3c15e470185aa 0x20d61f0840c8fcb 0x62a41dc07d0b41 0x20f624b85238a46))))) (q (q (q (q (w 0xaf241fc29d0575 0x1f841e04841853a 0x1f8619e829d06aa 0x210e32882310c6d) (w 0x1432422c35f0999 0x106a423c4ed0466 0x136416047498e92 0x184c11a862e89b3)) (q (w 0x171c1a086b29093 0x10ac2c7484b8baa 0x10f4241484d8b26 0x13fe27f8822909f) (w 0x1012428c35f0c69 0x1d3c2a282bf0502 0xc402e84ab095a 0x8d42bc4405859e))) (q (q (w 0xa5c12544ab8aee 0xadc1f944ad853e 0x2156090831c90a7 0x215e32782310c69) (w 0x13b442cc23104e5 0x16ec11885bc90b7 0x217e09083cc90bb 0x218613283790051)) (q (w 0x18bc431c2310c91 0x1964118863e90cb 0x15e4118857a90cf 0x21ae09086e290d3) (w 0x214e24188530909 0x52a436c0f10295 0xacc1a4486f81c6 0x1552159c2ff0686)))) (q (q (q (w 0x1556234846b0526 0x110c17d82630df9 0x99c16b46fd8aaa 0xaa613782a890e3) (w 0x1cc618287310575 0x1960cf80650371 0x121a0cfc21f0485 0x10320dcc4830566)) (q (w 0x7e40cf42b3874a 0xcce14e833290e7 0x21d614982890dc9 0x13c243bc3ab0715) (w 0xcd424344f1862e 0xc401786f690f3 0xc2e171830a8063 0x1bde31e83170b39))) (q (q (w 0x129243dc1e908d9 0xc542d9487d8626 0xc842d2487f8626 0x21fe43f86a11103) (w 0x11da441c29d0dad 0xc542d645478a8e 0x11a417d851a910b 0x52a28dc46d0fea)) (q (w 0x1fd2443c10b020e 0x6441054889875e 0x22360a1820c9117 0x224610c888f8486) (w 0xc543efc2750fbd 0x2c42cc86610102 0x39416586290986 0x134c06e865d01c2)))))) (q (q (q (q (q (w 0xd6c34548938186 0x225634486910b02 0x160c351835b0d39 0x9d43ac48978d36) (w 0xc1c16c84270612 0x1cb444a88970102 0x21fa44ac3550a22 0x16d244bc30d08da)) (q (w 0x16b42b785af06b6 0x18e41ad863e9133 0x226444a86370af2 0x1c8244ac345112e) (w 0x2252430c0e510c2 0x225643083450fea 0xddc27080e50e41 0x48410388951133))) (q (q (w 0x86c10f81491096 0x2cc0588211047e 0x643b6888f015a 0x1d9444948959122) (w 0x223c11f821b0e42 0x137444880b305ae 0x2254061825d04b6 0x1d7411f876289bb)) (q (w 0x3e41b688608ecb 0x3740e1870d0242 0x1e84105820d0ace 0x1374120823d0206) (w 0x63406e423d8eca 0x8c42ee80e1038e 0x211200cc0190c86 0x18ec13a84dd853a)))) (q (q (q (w 0x19123b2c62d0c56 0x8c4219865509ba 0x44409088430eca 0x404072814910ae) (w 0x37c386819110b6 0xcba26ec8650186 0xd9407e8305069e 0xd3e14e84f50a06)) (q (w 0x196432b83350081 0xb2c1e88393104e 0xe0c1e7840d0ca6 0xd3c29a852b077e) (w 0xd7c32a842705b2 0x215c1a28433099a 0x191414e864701be 0x1e3432b404190ca))) (q (q (w 0xbcc392846b0ac2 0x195416c82e9065e 0x1964211806d1096 0x88c0d881af0442) (w 0x191414e804110c2 0x444105821110ca 0x83c09088430286 0x1cdc1aa40418eda)) (q (w 0xbcc392846b0a22 0x1b416c82e9065e 0x1b60d881af0846 0xb0c16584110c71) (w 0x1d9421382d9104e 0x216c430810710ae 0x18b4315829d00da 0x37c0208231016a))))) (q (q (q (q (w 0x50c088820b10ca 0x1db410781211086 0x1914118862a8083 0x109442582d90fc6) (w 0x226411181b10442 0x210c020835d06da 0x83c08881210286 0x1db443284dd0416)) (q (w 0x1e8411e80190186 0xd7c29483848033 0x131c35c82750fae 0x3bc0cb83c90d6a) (w 0xdec353868510fa 0x139c2f5885b06ee 0x1d8c10781a50202 0x54008811f0eba))) (q (q (w 0x8f406f87a10032 0xde419484668033 0x106132837d04d6 0x81441781430e42) (w 0x244081856710b6 0x6611e80190f42 0x1b631682310c8d 0x9840d7c2670651)) (q (w 0xba612a836c847b 0x220201ec03d02e1 0x5c27341718626 0xd3e13283ac868b) (w 0x44a1b6c0c10995 0x1dac2aa4113817a 0xeb60688888870b 0xa921b9c3730ab9)))) (q (q (q (w 0xfe1e383c9007e 0xff21a2c0dd0689 0x3c02c43fd8022 0xfce09b83f280b3) (w 0x9d4166804f057d 0x119e3bb88028867 0x113e17b844f0845 0xafa265c2e30531)) (q (w 0x90a26ec04d04ee 0xb3430744e78eee 0xb342c944f58aee 0x9841fa45298d22) (w 0x14ae166857a87eb 0xfa2aac2ab0549 0xddc2aec26906f6 0x7940ef850c8ecb))) (q (q (w 0xde41bd840c8fc7 0x1a4413a86ce905f 0xed61fa83b48d9f 0xd6429384470b19) (w 0xe2c14583b687eb 0xef40ee883c8517 0x144428a877509b6 0x23c02d80a283bb)) (q (w 0xede025845280b7 0x30a1dec04d00b9 0x1c9a293c1c901da 0xabc1fb4727867a) (w 0x5c20a43f78792 0x3743788013108b 0x130a430c15f02ca 0x57c3788013002e))))))) (q (q (q (q (q (q (w 0x5c26a46f182ca 0x21f6361800d0026 0x1a8a13ec27d071d 0xf02440c69f0856) (w 0xc843754889853a 0x1bb616686ec911f 0x224610d82190e41 0x1a3c35887d70d41)) (q (w 0x136c22f86cd0dba 0x224e28885150e5a 0x11923cfc1790f3d 0x65c22648958642) (w 0x105e1718416889b 0xe661f783990ffd 0x226619083410dd5 0x1b1a3e7c7cf038d))) (q (q (w 0x226e36186c10856 0x135433e842b098d 0x226c0068013002e 0x4c00b80c88cfb) (w 0xd12064c377001a 0x5c061489d831a 0x22860af8802913f 0x228e36d842b0db1)) (q (w 0x18f2095c12b0ec1 0x90a3b0c63b0856 0x229e0fc88a582ca 0x22a644e82250419) (w 0x14be0a9852f0f55 0x83a455c16f0291 0x22740e348a99152 0xd343d540e781ce)))) (q (q (q (w 0xb9c24448ad86ae 0x1edc40e83de85cf 0xb5437743df90a6 0x4e40a5481d8642) (w 0x22c639e878c915f 0x22ce1fb813b0791 0x1fd21c0c2e30701 0x3a444e43b5876a)) (q (w 0x21ea45ac1c70392 0x5941ce42c7858e 0x11a4142846c90f7 0x22e60fc83ab116f) (w 0x106243dc12110f5 0x7b406445478a8e 0x88c10548bb83c6 0x4c00b8598917b))) (q (q (w 0x16662d4800d0b52 0x5c009800d09ad 0x3840e448bf8d72 0x3120f5c1eb1183) (w 0x374461c017001a 0x72c0e381ab0206 0x4c00685e8918b 0xb5a2f4c685002e)) (q (w 0x231e206841107da 0x2326241840908d1 0x90a1c0c35f0701 0x31410448c99192) (w 0x37400b8013001a 0x23241be844b068a 0x87c12181730ffa 0x232621e84688ffb))))) (q (q (q (q (w 0x3406e80c51021 0xd14408c013002e 0x7e41f7837b1197 0x9ca466c7fd03e6) (w 0x7cc0fc81e9046a 0x87c24148cf8ffa 0x5b4417872091a3 0x7e40f988cf0a1a)) (q (w 0x1ce41a948cf8ffa 0xd4e04083151046 0x1ff424184610819 0x2334467822d02e6) (w 0x18dc420862a88c3 0x6e009801a8ffb 0xfa2263c017098d 0x39c0e443e9823a))) (q (q (w 0x9d414e86c8919b 0x51a467c2bf057a 0x149a469c2090386 0x235e3b188d58eda) (w 0x20f621584351079 0x23661c588870515 0x8740a983410b89 0x1e2438f48db8422)) (q (w 0x237e04881c691bb 0x17aa43bc0e510ed 0x14ea470c16902c6 0xbdc175453b82b6) (w 0x68c3a642eb884e 0x6943ca42f7834a 0x238e21e84848f2b 0x1aa472c33b08f1)))) (q (q (q (w 0xe4425e48e786ce 0x10441f88716897b 0x6a437e43f1881e 0xd7c20e4717870a) (w 0x6e614881b891d3 0x1d0446482930765 0xece086880a8523 0x712405c44b10a5)) (q (w 0x1032475c1a50356 0x21643f8451b8a36 0xb8c431850490b3 0x14443bc842b0836) (w 0x1954118863a90c7 0x21640c9886710c6 0x82c0c4820d0f42 0x195c118863c90b3))) (q (q (w 0x2164437801890c7 0xd542b2814b10c6 0x1d9c21188a290b3 0x210c078805906b6) (w 0x11ec23c83cf0032 0x219c0a585130e7a 0xd540a4812110c6 0x8bc06980db0362)) (q (w 0x8440a487a1040e 0x1f8202cc8590aca 0x18ac1adc42306ba 0xd6c32a48598ec2) (w 0x119442c82310c8a 0x1e3442e88651086 0x444090886310ce 0x8bc0d881a5041e)))))) (q (q (q (q (q (w 0xd54289873d0422 0x76407e883c86b7 0x8ec16687e107ae 0x176c315812f08ca) (w 0x76611882130c62 0xcbc13883d50495 0x20fc26e804b077e 0x19141668833053a)) (q (w 0x210c0ec864b0bbe 0x147424f885d10ca 0x14443ba87250e9e 0x484431886706aa) (w 0x1e841ad820d0222 0x16602c814f0aca 0xc4c39b82310cad 0x235a02cc84b00b2))) (q (q (w 0x6340f587a101ba 0x8cc30f41d9838e 0x8cc311423b8caa 0x1e3424fc65906b7) (w 0xb8c3c5423b8476 0x1de411986490caa 0x19623c5c3550a22 0x8ec075878b0466)) (q (w 0x3ae1aa85130e7a 0x3ac32b82330c41 0x1dc4119865681d7 0x212c075823b8626) (w 0x764117888c81d7 0x65c0c680eb0f42 0x1640e381c90312 0x884112827280b3)))) (q (q (q (w 0x76608b87f481d7 0x22723b8c2e30835 0xe323c5c8a9022e 0x2a402c483d84de) (w 0x144c458858e80b3 0x71c1098355032e 0x21a405485711096 0x164c2c8857b0626)) (q (w 0x4c373405980b2 0x227406e8017001a 0x16604880588dcf 0x82c1078133045d) (w 0x223616c87f890b3 0x162451c56710b1 0xec0534059815e 0xebc28d403b841a))) (q (q (w 0x8341e1820e91af 0xc3423248ed8242 0x1196234846d0852 0x17562ea83410b8d) (w 0x181c42180df0e09 0x10cc07e82750706 0x14ec31c83a50c6a 0xb3410984650722)) (q (w 0x1b8424d80910af2 0xd5c28885170e9e 0x18ac3178579059a 0x175411885bb015e) (w 0xaca1c1c0a900b2 0x219a09cc13d0272 0x22ac38b43838706 0x71a29dc76b01de))))) (q (q (q (q (w 0x7ac44e48ef83de 0x14ec0a641eb8f42 0xa742a1453b823e 0xcbc20e847b052a) (w 0x144c39287790e7a 0xb8c16683570a22 0x183c30f86130aee 0x2bc2ea81eb0eb6)) (q (w 0x14fc47781890466 0xd6a2a1c1ef0ed6 0x23bc0f7876b03d6 0x16405483830a86) (w 0x125c07e852286b7 0x85442187e10826 0x4841868285042e 0x11a423684650222))) (q (q (w 0x8bc07d8887041a 0x16f42ef864b09da 0x15943d08659059a 0xcbc14e88428707) (w 0x195410682e30242 0x15941c18193034a 0x1444392874f0122 0xd0432282cd06ae)) (q (w 0x1bfa1c1c6590b7a 0x1c9c19785f704e2 0x194414e883f07aa 0x11ec18685650242) (w 0x159c0d8821108d6 0xe0c42c820f0416 0x1d3c39687250e7a 0xb341ab85110a26)))) (q (q (q (w 0x192c2bd86450c92 0x2a42de83410bbe 0xd6c02c80af0cb2 0x119621784508707) (w 0xcc420d8271012e 0x1de415f82bd09ba 0x13c288874f0e4a 0x624304835705c6)) (q (w 0x23bc0f582cd0caa 0x19142de86490a7e 0x1642bd80a90baa 0x19642ef864b0c9a) (w 0x166057838306b6 0x7ae31a83a50c71 0x16321adc17911ad 0xe0e22385810596))) (q (q (w 0x111e40181310f85 0x148e1a081fb0a79 0xe3202cc0b100b1 0xbf4235453f8756) (w 0x1a403a819b087e 0x4d606b8135014e 0xf402482b9078d 0x1d401d80a7024e)) (q (w 0x64c106843f083e 0x984024403d8332 0xbec03a8329014e 0x47c443846d08d2) (w 0x138401586e880eb 0xca4210827b04be 0xb4c08781070756 0xf423584690526)))))))) (q (q (q (q (q (q (q (w 0x64c0cc834500ea 0x11aa015c20d0ed6 0x98413384430652 0x4403480a70092) (w 0xa4c0d7403d8336 0x29c23584690092 0xf40d381a90076 0xae10681350056)) (q (w 0xd6419d82cd0d01 0xa4c194403b86aa 0xf6235846905f2 0x1d608b88870689) (w 0x884103879d10b5 0xca4236410f8aca 0xd1c03a8261026b 0xac01e82ff0352))) (q (q (w 0x7fa015c20d0ed6 0x43c01581a30902 0xae02c85650f42 0x5220cdc33b09fd) (w 0x1c320d7c11702c2 0xbec142832904b6 0x221c437846d08d2 0x6bc3b5834502ce)) (q (w 0xae055802a8443 0x7460e887a90b3d 0x117c22c81930ec2 0x1d61c8837900ea) (w 0x1cec42b80df1079 0x20416687df0382 0x8c40e8859f0c8a 0x215c15483c08383)))) (q (q (q (w 0xb3407e829d107e 0x210c03a81c10c56 0x1d3c3ba886309b6 0x1454088812109a2) (w 0xec106851d0a22 0x2194434810f0676 0x6242b287a110ce 0x2ac015805910fe)) (q (w 0x1784084886e8057 0x64c0cc885b0442 0x2043ae84ff0caa 0x6bc2cf83c3062a) (w 0x2ec2b288650462 0x1d601580591096 0xa743f08093065d 0x83408881211086))) (q (q (w 0x10a42b281af0786 0x144c392873d08f2 0xc5410983550a22 0x18fc315862f0b76) (w 0x2ec03a859d0c4a 0x1d601580591096 0x10ec3f084e30ca9 0x167c32284290856)) (q (w 0x24e0e882310dd6 0x18ec197835d0a31 0x126414e87e10dd6 0x1674312862b03b6) (w 0x48442188630126 0x6bc1e1820d0222 0x1594433886510ba 0xd54288872d0e4a))))) (q (q (q (q (w 0x2ec425807510fe 0x882015c0590056 0x1d60c681970a76 0x2302049c1ed0689) (w 0x166a087c78b03da 0x11920d7c59f0466 0x2094197841b04e2 0x1ec39687250ef2)) (q (w 0xec27f851100fe 0x175c30f833b05c6 0x184c2bb860f0c2a 0x119420d41c1862a) (w 0x8c138807b057a 0xb6c27f874f0ef2 0x13c19d82e30a22 0x192432a803b059a))) (q (q (w 0x192c2ef857b0c8a 0x127c18a81c10466 0x2ac0878023835e 0x10401581970312) (w 0xc540d7403b80b2 0x70603f8524821f 0x209419781d1885e 0xb8c022847909fe)) (q (w 0x183c30a85d70c3e 0x184c30485b90eb6 0x1c94396851d096a 0xd54289873d0a22) (w 0xcbc04b81d08443 0x132c27f88250836 0x1914324865505c6 0x8cc32585df0b7a)))) (q (q (q (w 0x1de4392872d0442 0x127c0e8c3550a22 0x43e0878221835e 0x63403a87a10125) (w 0x2ec425810f0082 0x65c0c480590076 0x2ac011403b8056 0x8c42582208047)) (q (w 0x1f740a5402390fe 0x2400c407581c2 0x81406e85270392 0xec01187a100ea) (w 0xac0cb8195031a 0x1952011c0590312 0x230a015c6490336 0x11aa01dc0dd0026))) (q (q (w 0x252049c44b03ea 0xcd4375410f80ee 0x66e24184870852 0x1bca0fac6c1098d) (w 0x89c4034221844e 0x11240dc83f084b7 0x96c10687ff0262 0x30c0e241b9844e)) (q (w 0x7bc3b588cc84f7 0x1914027857a83df 0x98c3b7810e8553 0x96c3db410f918e) (w 0x1d0c1058345032e 0x9ac1a487288573 0x89c15c426b84d2 0x186c07e861885f7)))))) (q (q (q (q (q (w 0x193a17ec6130c1e 0x1914324865101fa 0x14443a782fd0466 0xc3417ec38307ea) (w 0x31c01380f3012a 0xd2403b825d0372 0x121c241811b05fe 0x89c12d8221041a)) (q (w 0x6340e4826b0eda 0x9e2b28091038e 0x1de3af82330bc1 0x5409282af0645) (w 0xc9446382fd00ee 0x41c0df846d061a 0x211c0f788b50202 0x724135876d004e))) (q (q (w 0x2440e3818d032e 0x34417d40158aca 0x83409283de804f 0x187c3eb86188373) (w 0x193a0f7c6130c1e 0x8cc322865302fa 0xa543a7872d03de 0xbf41fa83cd0a22)) (q (w 0x43c0dc82070476 0x40408381bf00ee 0x211c45a80e7020a 0x65c0c68015004e) (w 0x2bc13581c70392 0x2442b2876d0152 0x207c400401580b2 0xec10740598596)))) (q (q (q (w 0x8cc3234105868a 0x5600a810f8c22 0x5f61ba837108b1 0xe220dcc3a508d9) (w 0xf2211dc255049e 0x6a127c80d023a 0x41200dc00d002e 0xd12082c223044e)) (q (w 0x31c13d425b8352 0x434081838a818f 0x9ee23e84a684bb 0x26e24684b30135) (w 0x10cc36642fb80ce 0x1a241e8868a85fb 0x3400b84d2864b 0x4f43fa43478026))) (q (q (w 0xd9c01f43c3881a 0x9d41af854887e3 0x4f609e83c8887f 0x14c16282c90495) (w 0xb0415d832f00a2 0x14e38d85bc80a3 0x11c419a833d090a 0x103c0ba857a8577)) (q (w 0x11a20bac2c3059a 0xcf42de42c98882 0xfb61f6818e8887 0xb2c32983ef02e9) (w 0xfbe098803a82eb 0x2c400a44498216 0xe661168398802b 0x82c107821b0075))))) (q (q (q (q (w 0xd1400b82ea88b3 0x11e6027858888cb 0x10ce36484330b15 0x12060d281b10845) (w 0x9a41bc82d709ed 0x324232448d84ca 0x127e08081c888cb 0x32418e855d0075)) (q (w 0x12ce0b98242894f 0x17ba263c03d0909 0x134600b8013001a 0x1a3a1a3c6bd068d) (w 0x1342269c5a30642 0xb2c3d244d18d4e 0x78c3a944e38586 0x8b40f482b889ef))) (q (q (w 0x227440842b9888e 0xae615c821f0e86 0xae40ef818d038d 0x79424f82428573) (w 0xae615c821f093f 0x72200dc5870035 0x15ec0bd84e3020e 0x191416582cd0ca6)) (q (w 0x14662b3820482f7 0x1c5432a84290ee1 0x82c1068189032e 0xd6428887790a4b) (w 0x78c0bac84702ea 0xc5432486450a32 0x146632380150b3e 0x14640d58227108d)))) (q (q (q (w 0xcbc03f85508a33 0x195417184ff0f06 0xd0c105827f032e 0x192c2ef864d0c8a) (w 0x191c18a86490c86 0x7060e0832e84ff 0xb8c27f8825012e 0xbd43fc86550efe)) (q (w 0x9fc2de834905da 0x1cb439284db056e 0x144428a84850576 0x66c37783590852) (w 0x192432585df0c8a 0x542cf8647062a 0x138c0f68657039a 0x191428c8109021a))) (q (q (w 0x1e0c0e088248337 0x1efc32a82e309fe 0x1cb439284db008a 0x14742888515096a) (w 0x8a42de833d06b2 0x195c271819b0422 0x7b40848103021a 0x177c32281cd0a32)) (q (w 0x167c18a86490c96 0x5d20cdc647002a 0xc5432486450f62 0x5d632380150b3e) (w 0x1f5c32785251169 0xd54288872d0ef2 0x19140ba85bd067a 0x167c18a86490c9a))))))) (q (q (q (q (q (w 0x1fac32a8647002a 0x88c42341758336 0x7220bac175044e 0x1cb43eb864f01d2) (w 0x1c1c32a41c18a22 0x5ec1ac81c18382 0x191c18a819b02ea 0xae4322859f0c92)) (q (w 0x1a420bac13f002a 0x1a8a0cdc5c30682 0xb1a13fc5b5062a 0xebc12a82530f96) (w 0x35406880d306b6 0x111c45a42b983ca 0x71c0cb86fc8577 0x34c15c82bb0392))) (q (q (w 0x3da15cc1e501aa 0xaec0e4844701ce 0x3de09f81e90ed6 0x9a41bd803f0919) (w 0x6040c683450192 0x90c05981c7088e 0x1bac226867c84d3 0x181443e80c90676)) (q (w 0x1b72163c1cd09a2 0x117c35886a1104a 0xba41c7839104de 0x70c0cb840d0ece) (w 0x5cc105880d0dea 0x1aba0b9c0d9039a 0x1acc2f686ad03f6 0x7ee33186b10b8e)))) (q (q (q (w 0x160434587010d0d 0x1a8217ac5a30d1e 0x233a17ec59105fa 0x1bac4268881009e) (w 0xdc40fd82f505fa 0x65c174828b1126 0xe0c10586f50386 0x1d3c39684db02e6)) (q (w 0x212c1aa85110a2a 0x77c16380b3015a 0x3dc43f8269039a 0x7d20b9c13f002a) (w 0x1fcc38385131162 0x166443e82c71096 0x86410d821d0c0a 0x3dc43f81730422))) (q (q (w 0x14207bc13f002a 0x1acc35186910d9e 0xa5423d86030d8a 0x1fd420683cd079e) (w 0x1a44192847a80a3 0x233c07e847882e7 0x236c34d42698866 0x7ec13486a30d3a)) (q (w 0xfdc0b982fd02fa 0x65c0df80510706 0x7240e38107040e 0x354068823f0576) (w 0x1444392874f0422 0x145426d85130e7a 0xae443f884b06aa 0x794059849f043a))))) (q (q (q (q (w 0x14609f801501ee 0x1c1a011c0230415 0x26427540f78ace 0x132c031807f017e) (w 0x3dc32a802b03a2 0x13b40ce87b10b7a 0xcec32085df036a 0x191c18a86590c92)) (q (w 0x8a015c0150b3e 0x65c42c4023844a 0x62442c40bf81ae 0x192419d80bf03a2) (w 0x35c2cf83150cb2 0x54323802b0046 0x8e0ba8051027e 0x5ec084810d09c5))) (q (q (w 0x704324402b8c8a 0x205a05fc6470c8a 0x195c195845d0f5a 0x7340f68103021a) (w 0xd4428a84db017e 0x191c19d83150056 0x19642cf80230c92 0x4fc00a817500a2)) (q (w 0xae25283448047 0x1d0415083b10651 0x35c1cc40519192 0x1a34166858e817f) (w 0x144416687e481ef 0x5ee11684b282eb 0x4c06e800d113d 0x706415885282fb)))) (q (q (w 0x1fd20e8c43d0709 0x4ec0c041fb874e 0x896085838a8303 0x8b62d783150d39) (w 0x1712134c8850d35 0x72215cc595062a 0x1592063c0c701e6 0x1ad437842bb8162)) (q (w 0xbf623885d4858f 0x22e205fc461017d 0x35c013434381a6 0xd464178766804f) (w 0x2312095c0bd0255 0x3858266 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(10,1425561),(11,1026919682631073939),(12,11745419398),(13,810742502202146832),(16,8966176081197418266670),(17,12281446447),(18,127242025229758921382625287),(19,139104865411245),(20,1044962122311205058),(21,6789212565475876470904),(24,16617053857904990317674203731435069449),(25,1135039060446134318),(28,124824321182498850242396171),(29,1026919682631098536),(30,1121530462466408600),(31,129758144512204),(32,16711983256),(33,16616688715103144019930474951534026758),(34,85837127803408787347546131),(40,76473745663672969271255192),(41,864795040625983516),(44,508963938672173104),(45,386607293668238145668766643469147292467217),(47,414379550068850710),(50,168229104672791),(53,1139547611231772898),(54,12886392918),(58,12282355881),(59,864786795765776518),(72,1515673),(73,1139547609419391129),(77,19948530528354027813552134),(80,1139547611231699156),(90,851280391373021238),(92,15772041391),(95,1139543762806513837),(97,873790146729820294),(98,873792345753075846),(99,8523269561548874596490),(100,124806650757288),(102,14905419600110310195234),(103,873797843311214726),(110,107214464712872),(115,8412544060559849742471),(117,851280396406726710),(122,9335115446472846041134),(123,133050571571281),(124,1035927981128999046),(126,100949254004974105169363023),(130,139103523283112),(135,12886327382),(137,19948973322278186973741062),(138,1342130966160048171),(147,1053937981860438154),(149,30225396227355194209665034),(150,15772041355),(151,563009332955283485),(154,9187523500382562484376),(156,1121528813870096557),(158,1058470169930997930),(168,1080959577744744497),(169,14020088508102268911676),(170,1504264403250921542),(174,95663484682265),(184,10201538649),(185,114857251103395480815124540),(186,1589814104137277454),(189,1139543209829400749),(190,1026919682631073959),(192,8855504605810728960144),(193,1080969475564880016),(194,1482922),(197,194621209362531),(199,1121528814205984976),(205,138548934844494),(207,139101174431920),(208,921139219441970303187357958226),(215,105564794454040),(220,1121528813870317752),(223,16242229475),(224,9335151511563211866289),(232,76473745663680668939780263),(233,1116999922856960055),(236,76171219020335033976479915),(238,264157013802066686670622294039328351100254361189892121),(240,101716638163113),(245,9187527987483609186358),(247,103372086837106047573483566),(248,1139516821013364889),(250,1089970077414260850),(251,1040432131049119914),(253,76171219020334484220641449),(256,12416622762),(272,16980467885),(274,1040455770616176806),(278,131951596798041),(283,213859307012142),(285,15571148995),(286,14564303000),(290,80273610948675),(293,2028466291749516060052333485178886),(295,15772434605),(300,14794739153262386675778),(301,1103507265045233832),(302,127008761127081),(308,128653061865561),(309,16980418716),(313,819754099772031030),(316,12322888955985366491143),(317,9998432544218889142278),(318,127008760971398),(319,138548666663001),(322,1135041812513890484),(325,9150666051479267508390),(328,76473745663680668939780273),(332,409875950105501722),(333,127006881423459),(336,133605831155925),(337,25569230936),(338,13691871370),(340,864770297587687439),(343,129207784546474),(344,15772123311),(345,1121528814205984944),(348,85772108242972),(349,12215238809),(355,8486371567602402451558),(356,1121529913448792245),(360,1094503917571219669),(361,14564352146),(365,396360202615660558),(368,136128068501602596246709990553058151620614),(371,963152110539021030930667094022),(372,16242262243),(373,133605830836370),(376,127243722573444371188432916),(378,74962256289173876259799096),(379,1085473625216540847),(381,25087645880359067341373446),(382,10470006877),(389,34760011924705551143452694),(396,133603280724138),(398,129207784259722),(401,9187505488733100589209),(402,1080992561818869838),(405,16644776088),(406,16308994195),(409,12765628834750780792858),(417,9298280542513239957673),(418,1026919683100868776),(419,1080962878159519856),(421,16913244316),(422,3023201),(423,9298280542513911234761),(424,9150670557827942449320),(425,34760011924705551545983001),(429,5111783787105978287095069350920361),(432,194620672491619),(433,136345213673527),(434,3514715),(436,136905506963637),(437,116560246309013),(438,29922832695026112912244742),(441,2535581007851665260734022372622370),(448,284758551638698843234070356047),(449,16107307089),(450,8412566578558389280906),(462,1040428282691272873),(464,13282196222757367775272),(465,13282196226605859799080),(468,1103514961828012178),(470,9298280541963685331113),(473,1040455771153162409),(474,5111781311226231937892171847663784),(475,1002755310541218761608228102150),(478,82209907568657337390530567),(481,9298244509318241558704),(495,626472622208523650349258932396),(500,139103993348269),(501,1121530463808970968),(502,9335174030110903369933),(503,1026919682966642856),(504,1094504467595583692),(505,1080994218401956011),(506,193530153795672),(507,9298240006267967209642),(510,133053122207883),(511,508966137426739217),(512,127005942538415),(514,34155069318466083049578510),(515,9187577559523492823249),(522,873794544776331398),(523,13651113095330339184727),(536,8892127876879786115216),(540,13724918087124272185396),(541,1540278906819895321),(543,284758551601733291994249576486),(545,864776896603971648),(546,139104530219189),(547,12953518253),(548,1049464069583937707),(551,9298276039463032750258),(552,2028466290842674116885172300431366),(553,14942159955973048975366),(555,1040450824424702118),(556,1026926829993607336),(557,37783396497499936803749944),(560,139104932995265),(562,1094500065857601704),(563,9150454355355390812312),(569,15089733908562725388294),(574,14499438098204019736582),(576,133605830926517),(580,14351864145614343323654),(581,1860046026913169450),(583,14315123789751604543522),(584,1139544860371943580),(585,14647165183078376472610),(586,14794739135668052885538),(587,15089887040847405711394),(588,309521584070549424159477661725),(589,3481969),(590,28790456400),(591,106115490046121),(592,309519165923766794971811274812),(593,219906620964910),(594,15369437304),(595,1058444880022667402),(596,3350799),(597,100067236249616),(598,2028466291749516073564784185065478),(599,3547409),(600,3547417),(602,3547421),(603,128452353245149422426865676),(604,126034796753829742013726740),(605,3187043),(606,136905573081177),(607,3350827),(608,80273610948709),(609,1035908187906162790),(611,9335174031757284933784),(612,1089951383434608754),(613,4243161012903637917722),(614,32342566145363964701524006),(617,136349643120718),(618,1116972981198831736),(619,1053922586415644778),(620,27808651527896491276943374),(621,3449209),(622,12322816898391328563207),(623,2028448957264014187361744988487686),(624,15705358563),(626,15052993570294320398402),(627,74960522106096258035064984),(628,134156727894228),(630,864790096045736000),(632,4464634531228745654297),(633,3481935),(634,95667175956526),(635,1139547609419407541),(636,9335151511563212128460),(637,262474119589653374185372729350),(639,4243165518152600313878),(641,3514711),(642,100063276326966),(643,3416411),(646,810743601982406702),(647,139104060408001),(653,5111783787106126014170596113776812),(655,5132066196407620016681475903127746),(657,20771641890461717246030027230554595345),(659,7158165463547801387146),(660,138548129792081),(661,864770298728800320),(663,37783101309053563100954672),(664,3416427),(665,32342381650910976496189482),(667,544999333566283856),(668,284758853980834210783664201807),(670,193521630543889),(671,1121523314097201318),(672,508966138500808783),(675,37783212025555599678210098),(682,14027415690),(683,3948017612972642934798),(684,9297942706013082640430),(687,13577366650333239771216),(689,409871551522119706),(690,12886393006),(691,1515701),(694,9187564043226314244290),(698,1085496718383251629),(703,12215238742),(716,810742502202212376),(720,3122240455364105195389349438561857214248787978),(743,131951865233501),(748,35063091961364546388115530),(750,819735405792378934),(752,864771402066083904),(753,1558357077675171922),(754,12618036865563303231567),(756,98967590600782),(757,98967590600790),(760,139104060383445),(761,114852565094406983399596124),(765,28790456408),(766,16980123818),(767,193521630511183),(768,126456052432998),(770,1135006073687965820),(774,1121530463204548777),(819,193522435817501),(820,1089975025887764626),(824,1504264403250921486),(829,76473450479740094625972418),(830,76171477310752275358351477),(871,1135033558256771143),(880,3383655),(881,101716571013289),(882,1094503917638443206),(883,1026921332435419304),(885,544999332760977464),(886,4464580483633425621009),(887,544999332492476472),(891,9150404799260976144438),(892,8486326530506415726726),(893,12282380457),(896,4464621029224211488785),(897,508966138500841551),(898,15772016806),(899,16308961463),(900,193521630511121),(901,23623311440),(902,1094481374092542086),(903,9334903783343110029358),(904,132502896615594),(905,132506923163821),(906,139104596893867),(907,5111783787408652626005323712716967),(908,1044962122311065775),(910,1044962122311344322),(911,80273610948694),(912,8412526042313250930856),(913,3514721),(914,3383643),(917,3449175),(918,3383639),(919,1139547610493149365),(920,26599578134329822517215302),(921,1116998272918667321),(922,127005875388591),(923,136351656386614),(924,2892119),(925,3394597274163891191830),(926,3416445),(927,869298643810304046),(928,1139547611231617208),(929,16980418748),(930,133606032556210),(931,16980123826),(932,1589834447854387250),(933,129758144315567),(934,1085473625686343855),(935,3383631),(936,139104932823221),(937,1139547609419415733),(938,9298280537558256320614),(939,127005875364010),(940,1089997560506671187),(941,9297942725251046023214),(942,12617900171),(944,9150675031733708955702),(945,11812593803),(946,1925349),(948,106115154436265),(949,16711983288),(950,12349530259),(951,132505715417264),(953,129206173802669),(954,3383659),(955,1116994424628682904),(956,3383667),(957,132506721845357),(958,76171219020309195453202601),(960,12617900205),(961,13872496542212319518776),(962,1693419988129865753),(963,3416435),(964,12282282131),(966,14020088512500852293692),(967,1589837195895308344),(968,13872496541113814548536),(969,1139543212648317098),(970,139102986346675),(971,139100838338653),(972,3481963),(973,12685009069),(974,11745444009),(975,1085473625686335657),(976,1433773),(977,139104597278913),(979,13208413754460270772294),(981,13577366650333239574576),(983,12617965749),(984,12282405021),(985,8855301915235832389696),(986,113643639274792352479641625),(988,1121523315305275561),(989,129204361674891),(990,1035928531555958918),(991,16308953254),(992,16308953258),(993,12953428138),(994,6715398552734161813527),(995,396360752975921222),(996,136905573990569),(998,84629271881429188815798289),(999,6789226073523697532974),(1000,127007620407462),(1001,15906218154),(1002,1085497268072095913),(1003,103367400792108542938767439),(1004,4169378540207890579470),(1005,1121528813870252208),(1006,100617193595046),(1007,3800425643785501401110),(1008,32342381646405727399788573),(1009,7121276478999942758446),(1011,414381199403401290),(1012,414381199403401242),(1013,16308994231),(1014,134156727894199),(1015,13577366650333239771215),(1016,7084360468456138932288),(1017,193522167414809),(1018,9298244509318241452204),(1019,136905506832565),(1021,3948013102772590428177),(1022,100953939833753197487767566),(1024,193521630543951),(1026,132502896615590),(1028,109413756493959),(1029,76473745650166568704188588),(1030,1941677),(1031,121509726724252),(1033,105561237168192),(1034,16308846739),(1036,84628054112583101765001223),(1037,1121523315305160857),(1038,4464634545520651739153),(1040,508963938403483665),(1041,12618090910408166268950),(1042,12618090910408166268998),(1043,264950301641537240492568870991),(1044,1121523865061171369),(1046,414374601393577998),(1047,16175112368),(1048,1094503917571063974),(1049,3948013102772590354446),(1050,1139543212648366256),(1051,1094503917638443174),(1052,16979959978),(1053,25577393810342749760629556947743772732714110763015),(1055,12322906976431257542726),(1056,12322906976431257542670),(1057,128655746842730),(1058,564559297458000805908477722758),(1059,864790096179986600),(1060,12215238746),(1061,16912711773),(1063,1139547611231781052),(1064,8486321992267675230262),(1065,9335151511563211866284),(1066,129207784300682),(1067,126456723587174),(1068,1135012671294685340),(1069,864791196094267560),(1070,105565331357724),(1071,129207784521903),(1072,1026926829993599151),(1074,12886392922),(1075,138551351492732),(1076,105565331259408),(1077,129205032837289),(1078,127005405601927),(1079,96768768680071),(1080,117112015749264),(1081,1139547607875846313),(1082,1094503917571219657),(1083,1121523315976298665),(1084,139104060145757),(1085,1058472918978519209),(1086,1116991675178483832),(1087,16644243545),(1088,1135040155125456982),(1089,9298212923638247186507),(1091,15637799081),(1092,13355924648408021327914),(1093,12617949331),(1094,134156727541843),(1095,544999332760715289),(1096,8412584596255299461288),(1098,4612231017758000914457),(1099,127555698098265),(1100,4612231017757732479001),(1101,1135043461781430389),(1102,1026921332368310440),(1104,106115221545133),(1105,1135012671630229660),(1106,869298094524981417),(1107,1121502422705234089),(1108,1026921331764297885),(1109,132502896590993),(1110,4612194984015327526960),(1111,103915594293414),(1113,9298240006267967250602),(1114,1040456870597681324),(1115,9298280542513306992820),(1117,1121521114201645228),(1118,16980025522),(1119,1053941280395296874),(1120,101167352111273),(1124,1139547611231748280),(1125,9335079428127026675880),(1128,139104597409985),(1129,6936809038262981484714),(1130,873799495061987466),(1132,9150666051479267565734),(1133,114855074157851280117948502),(1134,824250000536027222),(1135,12282380441),(1136,1085466478122491990),(1137,1139547611231649980),(1138,1711436585662898236),(1139,1139547611231772903),(1140,13651108587333000773682),(1141,103916131229862),(1142,9298217464626907807900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6a1ccc76b0e2d 0x20bc28d435b88c2 0x35606a835a8763 0x28a1adc2cd0579) (w 0x98c43840a380e2 0x10ce11c8022879b 0x91c33b88250cbd 0x161419e8570889b)) (q (w 0x123609b803a88f3 0x9f2129c2530841 0x3400980170186 0x3bc145401781ba) (w 0xd461da83508187 0x151a1dac4330065 0x1272215c42b06be 0x12762b5834105aa))) (q (q (w 0x12ce2f5831310f9 0x714268c1430411 0x138e08b803a838b 0x18720e2c89d0389) (w 0xdca275c6530466 0x239228cc5f90cde 0x110a151c33b0546 0x1be43c444438156)) (q (w 0xcf427f451b832a 0x83c45e87f08a4b 0x82c0ca80c48a77 0xb8c47440c5841a) (w 0x151e07081468a87 0x1d74062454982d2 0x2440818204818b 0xa3404a45518ace)))) (q (q (q (w 0xd7c44440958512 0x195432486510c8a 0x53408484e2851b 0x76c24c455d8296) (w 0x122e088848a8933 0x1616047807309c9 0x20ea28cc3d10a31 0x56c29740018002)) (q (w 0x14be2ac861e82b7 0xc22acc0710115 0xc6045808d00e2 0xfa0adc21302b5) (w 0x5d41ab43e187c2 0xa6a0bac2cd009e 0x20fc1dd87ef04de 0x15a43a787750936))) (q (q (w 0x54c1e882cb0ac2 0x5bc0a5429b853a 0x161e130880e8ad3 0x11d20adc2cf02b5) (w 0x45c1a242cf864a 0x3440fd43258326 0xd402682fa83f7 0x1c9415e832f0666)) (q (w 0xb341ab85110e9e 0xc9410542fb853a 0xb2c3684589841a 0x14fe072853e8b1f) (w 0xb0415f829d0b1d 0x1584245820c8583 0x122e1e8829d08ea 0xab615b82ad0e95))))) (q (q (q (q (w 0x87c42981c108cd 0x1d343c081f08383 0x87c15841f1843e 0x119e0848290856f) (w 0x1b9c44e8201038d 0x38437181c88403 0x22bc3ae42018402 0x16461d788288b1f)) (q (w 0x1c82129c25504a5 0x18da2eac1f903e6 0x45c2f545ed853a 0x67c43985fd03e6) (w 0x1d0c27145ef8d46 0x87c43985fd03e6 0xc7c27244e3833e 0x464174431b8636))) (q (q (w 0x584436814704fa 0x63c09d87da863f 0xc54057859e8277 0x444471828c831f) (w 0x13bc10686570a62 0x1cc407e82290626 0xcf416686590b7a 0x9d41dc829d0676)) (q (w 0x110c2bd428d866a 0x63c182428d851a 0xa3419785090e56 0x209c2958275053a) (w 0xa36171818f851a 0xb8c0c788550ca1 0x5bc3d943058c8a 0x167c05d8315025e)))) (q (q (q (w 0x8440a944438b7a 0x1e843ce801282a7 0x141c19744ef823e 0x144438544fd89fa) (w 0x142616682bd0e9e 0x1144054807b0b3d 0x192c19e83370b7a 0x106a295c6490bbe)) (q (w 0x1e0c21684cf00ca 0x19614f845108a6 0x194031852b0661 0x9dc39684db1046) (w 0xb6c288851504e2 0x177c32583130e16 0xb3432482e30c82 0x18e3c385070a12))) (q (q (w 0xb3403185130e15 0x133e077838e80c7 0x136c412827100c9 0x144428a872d0ef2) (w 0x25c03f87e706aa 0x16f429284cb067a 0x2bc055859f0626 0xb8c32085df0c96)) (q (w 0x643dd40658c92 0xa3418280090ca2 0x104c324864f037e 0x132e0788018860b) (w 0x9bc40982cd0e61 0x1944174829d071e 0x182418284cb0e0a 0x1942bd80630552)))))) (q (q (q (q (q (w 0x191432482e30826 0x1824011856480c7 0xaa6182864480cb 0x196402c80ab05f9) (w 0xe943a88653030e 0x21dc1c584ed0722 0x52c3d082e9029e 0x191415484cb0e0a)) (q (w 0x18c32b841300ca 0xbf6076801880c7 0x2e427043058f7e 0x1e6c23281930902) (w 0x132c00c80e30b12 0xcec24545078c9a 0x5a421486590ca6 0x81c42d842111c6))) (q (q (w 0x63c175836905b2 0xc14324864f09c2 0x1e840a587050ca2 0x19540328507029a) (w 0x21dc192418f80c6 0xc341fa42eb85d6 0x5a40b3810908da 0xb4c2354305910e)) (q (w 0x11943fb84410ace 0x222429a8723060a 0x4440c782eb06ba 0x19340a587a1029a) (w 0x141c38286510c92 0x63e031865500ca 0x148407e818b1111 0x1444229874f0eea)))) (q (q (q (w 0xd5c3fd804d006a 0xd616682fb0aae 0x14e19d833d00a5 0x59c221853b0cb1) (w 0xd42bd80af0156 0x52c088821100a6 0x1840cc8815065a 0x141c3828651031e)) (q (w 0x19432486410bbe 0x1c12030c0630caa 0x71a032c5650a0e 0x2be0cb87bf0aa2) (w 0x141c2b240fd80ca 0x10840d484648317 0x15ec1ae8167084e 0xb943ba80351112))) (q (q (w 0xd543f3851105b2 0x195432085df0c9a 0x194a01ac649053a 0x5a41e7857b07fe) (w 0x16f42c484870156 0xcec19e80530cb2 0x52c088814f006a 0x19340c5814d0f42)) (q (w 0x194432b83130c92 0x18c32a806101fa 0x195403080af0aca 0x13b2029c64500c6) (w 0x71c09981ab0206 0x1efc3e087eb00c3 0x1841054063832e 0xa343224061841e))))) (q (q (q (q (w 0x46c32880c70c9e 0x19543248643023a 0x8c304406380c6 0x18c44e80af81c2) (w 0x1840e181950c9a 0x22a4113834a80c7 0x18c10680af113a 0x186029864d00c2)) (q (w 0x68c011855d0c11 0x193403081c90396 0x194414e87e68047 0xcd407887051026) (w 0x1924171864500a6 0x18601185650552 0x6438282e904f9 0x8c2b286550552))) (q (q (w 0x1dcc23f822e80c7 0x64405282a50e96 0xab41fe85e10562 0x19540308062814b) (w 0x294005866880c3 0x159402980b90562 0x55432940a58046 0xe3c1c5826f074a)) (q (w 0x13cc031864501e2 0xba414e832f0a16 0x18432b80a50ca2 0x192432a82e30552) (w 0x15943228053066a 0x44401a40618046 0x62c0a587a1029a 0x14c19a86570626)))) (q (q (q (w 0x104c01185650c8a 0x1d041a5406380c2 0xc542cf80910152 0x5340888035061a) (w 0x18c3d0818b0296 0x15943228053066a 0xd603084130046 0x18401a80650ca1)) (q (w 0x1042011c6470046 0x209201ac3af0c1a 0x3442240538a06 0xe9411d40618026) (w 0x19611d802880c7 0xfe1e382ab007d 0xa601482870711 0x1092052c8610295))) (q (q (w 0x2292057c1b1034a 0x71412140b983ca 0x86405cc8a10172 0x3041e040c781b6) (w 0x15d42f540fd817a 0x23840a3839d070e 0xcec1aa411b8242 0x62e1d3841082ab)) (q (w 0xb220c7c1170f85 0x39405241a583e6 0x71634b818f0bd6 0x8be10c821b0bd5) (w 0x1b2143c1930415 0xa1e143828d8432 0x15fc14381c500d9 0x64c240820a838b))))))) (q (q (q (q (q (q (w 0x394112839c850f 0xfdc15b806c844b 0x1b2152c3f90242 0x21bc20a42a982ca) (w 0xaa433081990ec6 0xfd444388968333 0x15ac39180b10166 0x229c214821108ee)) (q (w 0x66422784230baa 0x1a5c35183d100da 0xa9434d82a907f2 0x2920ccc28701a2) (w 0x1b434b819f0206 0x29614382a90332 0x6662f5818f00d9 0x822052c287014a))) (q (q (w 0x8260908193051a 0x138410482a90331 0x4840a481c5014a 0x2960e280a509c2) (w 0x223a0ccc33d0d25 0x112c0cc86a106c6 0x2b42e288530852 0x14f20ccc0b10b4a)) (q (w 0x1a8c1a087ab069a 0x1cfc0af85eb0332 0x4fc1fc814f02ca 0xb5405685c50d36) (w 0x17aa0ccc0b30b06 0x1a8445381f30f02 0x14f4289873d0be6 0x7162bf82430682)))) (q (q (q (w 0x1a840e084291039 0x7340e286a30bde 0x171434d83f90486 0x160c05885a5015a) (w 0x18b42bf81990166 0x1a8c24e88da8333 0x17142c18199043e 0x1a6c03680ad0166)) (q (w 0x15fc052869e8333 0x2942bf41998332 0xfdc43d81be814b 0x63c090821f045e) (w 0x15fc0cc80a50562 0xea052c06d07f2 0x214c0d483df114e 0x35c4054199822e))) (q (q (w 0x826118862c838b 0x1e4a146c4090715 0x1f8434942a58242 0x2b40b885c50cfe) (w 0x1a6c34f869906be 0xe4401484108553 0x169405985830dda 0x90c33f81cd03e2)) (q (w 0xaa4330816d043e 0x7c410f820d0222 0x1a7415282090c8e 0x3940a541f1814a) (w 0x1a74230806c8413 0x7c60f886a1014a 0xe94330871d07d5 0xd3c2b642a58d42))))) (q (q (q (q (w 0xaa6350866108c6 0x6c40d484d10761 0xaa40dc828501ae 0xe2c0f88661054a) (w 0x29434e86a1074a 0xa960b6806c850b 0xaa6052869d0822 0x844117873308b5)) (q (w 0xf3c22a8391041a 0x198401482a88557 0x294152869c8553 0xe7415582a8854b) (w 0xaa609083c9054a 0xaae20687d30fe9 0xe7415bc22f00d9 0x52a164c2a5041a))) (q (q (w 0xbdc10542d38996 0x7ec2f5806d045e 0xaa41648117054a 0x29434e82851102) (w 0x1fd20fdc1f10d46 0x48408b8351110e 0x522142c16d08aa 0x29434e828502da)) (q (w 0x7ee0fd81f100da 0xeb42ea822f0485 0x5b434b8121022e 0x1a84036816d0292) (w 0x7c4052869d03f6 0x34c15b820c83e3 0x29434e81bf0236 0x15fc0f882e90242)))) (q (q (q (w 0x5e40f082428237 0x1a742f5857f043e 0x2c43bb41f1814a 0x29434e846102f6) (w 0x7c40c988bc82f7 0x5ee036811b02f6 0x1b42bf8887045d 0x1d34086858883e3)) (q (w 0x1a7434b806d0afe 0x1b60f8811b014a 0x15fa08dc78f0ccd 0x8d431641f1854a) (w 0x7660ec82aa83f7 0x764117c1210291 0x29434e817b00da 0x1b60fd861103e2))) (q (q (w 0x296187831109c9 0xc541ac87391045 0x5343ce80f882f7 0x85410b848e81f3) (w 0x3b433a80c483b3 0xd1c0d581c683e3 0x1e6c07086bd113a 0x6342ae41f183e2)) (q (w 0x7c435e81c90396 0x209417184fc83e3 0x31e0ef80c683f7 0x57c08b821b11a5) (w 0x1da400d42859142 0x19ba063c0c7050a 0x926124824d0776 0x4840a481010e09)))))) (q (q (q (q (q (w 0xa96114820c849b 0x832154c2290415 0xbe424842ab824a 0xb263388690856f) (w 0xf2a0b1c1630689 0x8cc01142e5823a 0x5760d7815d0467 0x22da175c4330465)) (q (w 0xe62182c1ed075e 0x7b418281c9116a 0xc160c68197068a 0x1baa187c1e9088d) (w 0x212c21986210a5e 0x7340f480ad10fe 0xa1400a8197088e 0xa141878026850b))) (q (q (w 0x1d0c24f8344850b 0xc3e142818d043e 0x1ad41c984b30a6d 0x226c00d80c305aa) (w 0x5940f883770d86 0x10cc01980b902d6 0xc3c142818d032e 0x10cc286401b8486)) (q (w 0x90c00d879f02da 0x225200dc285031a 0x166c2dc86210a5e 0x65c00a84330c46) (w 0x2e610e8211061e 0x5b42a4882f1121 0x10aa05cc2070172 0xfdc35a88bf07a2)))) (q (q (q (w 0x7d4064802b0186 0xae0c483450c0a 0x7c401581650a8d 0x2e41da818d032e) (w 0xa1400d8211040e 0x4841e4401b861e 0x1de420c835f0d72 0x1ad43f1845d0aa6)) (q (w 0xdec1c584330642 0x21f433e859906f2 0x7941a281f50192 0x6c0e681c303ce) (w 0xa140c681970312 0x1294182401b861e 0xc3c00d845503d2 0xae0e3801b850a))) (q (q (w 0x5b441740b983d2 0x226405b85c88187 0x30c35e8701018e 0x1b1c3f187190d6a) (w 0x1fb446884330cfa 0xde41bd86c30b52 0x2e41bb837d01b2 0x7940ef81e7039a)) (q (w 0x77c0f284590056 0x1ab200dc01b0056 0x159c01d402b89fe 0x18c33a40b78206) (w 0xc5404083088173 0x45c2ea82428187 0x62063c1491122 0x31c06cc14b01c6))))) (q (q (q (q (w 0x66c456416b8d0a 0x17a40e281df8d22 0x53c0b2815f047e 0x8a0f2c6890d16) (w 0x10e20f3c23109c6 0x10ec177868106a6 0x85424a854d00da 0x1cb439e8173059e)) (q (w 0x5640ab85110a26 0x1a440cd81df06ae 0x1a0c34481e503ce 0x2b42e185810bce) (w 0xe0c34580b10b46 0x8c22a81b50166 0x8fc15841738462 0x8c4011817302d6))) (q (q (w 0x5ce265870482d7 0x63c2f482190561 0x4440ee418f90f6 0x148c21a8157041a) (w 0x70434881df07a2 0x196c34182310046 0x1c041ac85c30bce 0x75c37784290d16)) (q (w 0x134c0da868f0b46 0x66c0a941578d12 0x1a240e081570d22 0x144c214873d031e) (w 0x75c1ac86ef05ea 0xe0c0b5868f09a6 0x2cc2c080ad0d16 0x8c0da80b10b46)))) (q (q (q (w 0xe4408d41538462 0x86c0abc6910fea 0xcd43f9416b843e 0x156c0d68723090a) (w 0xe44086845f0bd2 0x1bbc2148490831f 0x63c20882c3079a 0x5ac3a6877702ae)) (q (w 0x2cc34784d303ae 0x2c42d180ad0b86 0x8c4011816d036a 0xeb4063415782a6) (w 0x5b4342815708c2 0x8bc0a982310046 0x8c4011815302da 0x18aa0a9c2350c1e))) (q (q (w 0x55e0a9860f05d6 0x17a20a9c1530c55 0x1d43d088d50ace 0x5ae32e815302ae) (w 0x47c00c858f0401 0x54c0ab816b0012 0x3243a241538d0a 0x65c3e08133016e)) (q (w 0x72c3f581ab0206 0xd5205bc197038e 0x5bc20841578626 0x63e1bd848c82d7) (w 0x54a0cdc4dd02a5 0x20cc0a941ab8ff6 0x6d626c8152835b 0x54a0e0c2db02a5)))))))) (q (q (q (q (q (q (q (w 0x2c28d41dd8dda 0x796416815283bf 0x54a0f3c23b0e39 0x1f7c0a941e9880a) (w 0x3560fc80d48403 0x182014c23b0051 0x5a4104406181ba 0x6001800081bb)) (q (w 0x352001c1210331 0x1400040d581a2 0x1619d829a8003 0x13820ccc3a50761) (w 0x38c0a242098756 0x51621487a281c7 0x86e10f87431195 0x4e25387650025))) (q (q (w 0x66603181390331 0xc5413f833b0b4d 0xd1210ec35906ae 0x22cc0a4423b8f2a) (w 0x103c224840a84ff 0xfe15783e3007e 0x1aca142c1010fb9 0x1a4436d82c91106)) (q (w 0xabe00f84888537 0x21ba01fc03f07c1 0x5a40b142c982ce 0x17fc39c85e482c7) (w 0xb5617184f0859f 0xb6e13a835f0f4d 0x62a175c43d0f91 0x504089418b82f2)))) (q (q (q (w 0x7c04c80970252 0x20fc19983bf0f56 0x1d3c39287750936 0xf4440085110a2e) (w 0xd042be858d0706 0x1d3c4204113853a 0xe0c40085110226 0x152089c3410b1a)) (q (w 0xaf441f801f04f6 0x26404b85110e9e 0x4a614e856306ae 0x1dd41df81110291) (w 0x160a0a0c29d0a22 0xf3c0a08355062a 0x15bc09482c3081e 0x8d4255816d0162))) (q (q (w 0x15cc2be801b0af2 0x1f6a089c1130682 0x18da0a0c2b3056a 0x86418c427b90a2) (w 0xd1423388728567 0x9b215ec7470566 0x1a52168c2d110ea 0xdbc35286bf082e)) (q (w 0x43444e42f586ea 0xc161bc81c90396 0x2362184c3e50795 0x1264310430f81e2) (w 0x1882188c5b90b36 0x1c941d285610f1a 0xcfc250832f0c3a 0x186c2dc875b053a))))) (q (q (q (q (w 0xb64299431988e2 0x119414380af06ba 0x1431c81690b12 0x53431b8111053a) (w 0x1e8426588ed0296 0x2174319833f0426 0x11c40a9863b0aca 0xba2002c0230462)) (q (w 0x3bc38280ef0f7e 0x223429940af800a 0x1f0442c81110362 0x54c14e81970fd6) (w 0x187c19f83670c36 0x11c41ae80af0b72 0x187a057c0050466 0xfba0d8c233016e))) (q (q (w 0xecc0a587350346 0xde413e88090eae 0xb6607784cf0e32 0x1600280af0362) (w 0x24182811d0639 0x54c1c5827d0632 0x8cc30882e30046 0xc42057c00505b2)) (q (w 0x19430e834f10fe 0x186c18c84a103ce 0xcfc30882e30826 0xc46238875b0b72) (w 0x2bc18ec1c31145 0x4f444e40af88e2 0x1f3c09682ab024a 0x4b630b80e901e6)))) (q (q (q (w 0x4f61c7880904f9 0x237c131836b0129 0xc6418880650712 0xb8c057813d025a) (w 0xb6401181530c22 0x178a057c233000a 0xaac2a5877306ca 0x3cc0c487cf083a)) (q (w 0x3ce0e481c7116a 0x18841e782e51175 0xcbc3da847b052a 0x1de41b285530ac2) (w 0x72c0c4841d0a96 0x734048859b063a 0x1d6c1bb835d01e6 0xba42dc833f0046))) (q (q (w 0x104c057861105c6 0x3ce002823308e2 0xba407980ef0e09 0x2be0028413015e) (w 0x1b40f5873703f5 0xe2c13785050942 0xcfc1bf84cb071e 0x104c174885d0426)) (q (w 0x5cc31b829d000a 0x2bc01182310aca 0xbec31b400582a6 0x2ac43481730676) (w 0x54c2b285db0c4e 0x1404e80230462 0x3ce17482d8815f 0x4b607787050f7e)))))) (q (q (q (q (q (w 0x1ec03f829f0135 0xb8c27f87e70fd2 0x43c0ae81b100ff 0x166c2eb860b02a6) (w 0x4f6054809d0466 0x57403f412d825a 0x166c2eb860b02a6 0x120f5c2330c22)) (q (w 0x1619d80af025a 0x47c00480190299 0x1fe18a807e815f 0x7405284a900a9) (w 0x14cc16282cd006e 0x209c18581b503f6 0x130426b829d06be 0xb8c0a98275048a))) (q (q (w 0x15740208204803b 0x3b429380750122 0x1e22005c00b001e 0xcec00e40558032) (w 0x2c02a871f0992 0x1ec405b81bf10aa 0x760028233015e 0x484158879d01d5)) (q (w 0x21a419d82fb1086 0x54c2ed86270156 0x15604e80230462 0xcec03f80b70d95) (w 0x17d4335869902a6 0x7405485ab000a 0x76002809d00aa 0xa742a58365065d)))) (q (q (q (w 0x132426b854305c6 0x6240ca84c30e3e 0x82c06d838480ab 0x215402a820f10b2) (w 0x140a980b7037e 0x15619f8471003a 0x3b4005818d0395 0xae40fd405580aa)) (q (w 0xa7446a884b0122 0x6fc2e888550b9a 0x9d42e080af016e 0x54c2e584710b8a) (w 0x7400280af00aa 0x21a40ad863880ab 0x1c3443782c902d2 0xa1c3d0885908ca))) (q (q (w 0x2174314847102a6 0x138401182310c66 0x11c43d088ed0c6e 0x1d8203ac0230462) (w 0x1f9c1c08429097a 0x18d4282806d0bb2 0x8c118863b000a 0x18dc13d8153053a)) (q (w 0x1d431d81bf10aa 0xcfc0118231000a 0x2bc00e805510ba 0x139421b80cc803b) (w 0x5202ac395072e 0x6c42b24075803a 0xd5439c87d6814b 0x54c052810f02ba))))) (q (q (q (q (w 0x1d419f80050c32 0x1600e82330b72 0x1594002833b0279 0xd9c2744005803a) (w 0x12e4214842f0c76 0x25c22882ed00e6 0x9c431a824b0532 0x144c13a83150336)) (q (w 0xaec2ce85db0c62 0x5d414f82970b76 0x8d402787fd057e 0x212c1ab85110e9e) (w 0x2cc25582cd015a 0x1400d847102a6 0x76002801b00da 0x168402183d5096d))) (q (q (w 0x75c22e84350f9a 0x1400d806c80eb 0xf541f8861a814b 0xa9c02384b7079e) (w 0x12b42b180990496 0x9d4138861f0c32 0x66c061843b06a6 0x175c2cd85b9014a)) (q (w 0x1cb400e86070c2a 0xd5c28885170e9e 0x2cc42584ab059a 0x54c23882bb015a) (w 0x5cc00ec0050036 0xc54040805e814b 0x36e11f88908187 0x1d6415982c7045d)))) (q (q (q (w 0x48405885ab0186 0x1400d80a50c6a 0x6c036833b003a 0xacc0df40a5800a) (w 0x8bc0b6886104fe 0x2941bf87650242 0x29600e800508e2 0x754017839f0b09)) (q (w 0x131425f84930636 0x1cc26f40c386e2 0x234047804b00f2 0x4017839f00ba) (w 0x1e41db405d86e2 0x54c28c803103d2 0xf6c06683d90002 0x26402580388063))) (q (q (w 0x1e42298043053e 0x33401880730116 0x14441b8800100ba 0x6740618115095e) (w 0x16b40b2815f117e 0x19bc2e6858b0162 0xf6405286370bf2 0xf6c02c851d0962)) (q (w 0x1eac00e813f0806 0x212c1ab85170936 0xfe41c1814f015a 0x11c400d81530166) (w 0xe5428c4031800a 0x106420d836105ba 0x69436984690852 0x75c24786d50976))))))) (q (q (q (q (q (q (w 0xdc412081b703aa 0x14443bc80590722 0x17e431b840307b6 0x22fc0ce80b10b5a) (w 0xd5c28b849b0f56 0xe0c0a780ad1096 0x6c0a980b307f2 0x594052815f08e2)) (q (w 0x1b5201cc01d000a 0xc4186832108da 0x126c3d585ad0072 0x1641ab83910a2e) (w 0x2c4052814f0482 0xfe41c180ad1096 0x1423881530166 0x3fc10a812a8063))) (q (q (w 0x7c01b80670136 0x9241df840308f6 0x2104199832f01fa 0x1dd424d873d107e) (w 0x145c289874f0e4a 0x29400e813f0a22 0xfe41c180ad1096 0xdc400284710166)) (q (w 0xde1e88153053a 0x212c0a980399002 0x10e0028471015a 0x2940a9803904d1) (w 0x11c4056884b0162 0xf443814039800a 0x11c40a980ad1096 0x294134804b800a)))) (q (q (q (w 0xe601c80050162 0x16b41ab80370095 0x2b442580b1014a 0x11c405983f90706) (w 0x1f440c4037800a 0x264157407d8912 0x1f1c3ec87e700ce 0xb9a033c1530ac6)) (q (w 0xe6c1608439009a 0xfe417784e50502 0x1f2045c54f06e2 0x22c14c8097013e) (w 0x125c0338297053e 0x85c10a80ff091e 0xe0c09783ff08ea 0xdc01c815307f2))) (q (q (w 0x19bc2fc863706e2 0x14443a7851d0962 0x173429e85130e7a 0x29402180b30b16) (w 0x11c400d80ad1096 0xb41de4067800a 0x10d414183a080fb 0x1c4151808f00aa)) (q (w 0x14b424781d9039e 0x11f4244845308e6 0xa0c1b9405586e2 0xcc410a808905be) (w 0x25c022806f00f2 0x17e431b80370072 0x147425a84b10cde 0x173429e85110e4a))))) (q (q (q (q (w 0x29402180b30b16 0x11c400d80ad1096 0x158a037c067000a 0x2260a9829f0132) (w 0x18dc01c806f00a9 0xf6c258866f0bf2 0x19c1fd807d07b2 0x212c29e851d095e)) (q (w 0x173404480370b16 0xe0c05280ad0086 0x11c40a980b307f2 0x17202ac0050036) (w 0xf641fd805503aa 0x147425784b100ce 0x19bc2e6858b0a7a 0x29402186370bf2))) (q (q (w 0xfe41c180ad1096 0x11c400d81530166 0x10e01b8039000a 0x123c0ec807100b5) (w 0x42d080790912 0x1b24137853e8003 0xb40268279004a 0x86445f80450912)) (q (w 0x1b5412188a10422 0x6f40e781d7091e 0x1d3c00081cd0376 0xf640ac84b1096a) (w 0x1474288851507b6 0x14f42a0808900b2 0x19bc35b85cd0b16 0x10c02586370bf2)))) (q (q (q (w 0xe0c01880370072 0x29400e815307f2 0x6c056884b0166 0x36a000c00508e2) (w 0x75c3a686d5075a 0x960b686b9039a 0x1684016c08100d9 0x1adc2c586d1004a)) (q (w 0x182018c01b0166 0xf5c1b68887033a 0x45c1df88890fea 0x5b441781490222) (w 0x29400e800508e2 0x156201bc153053a 0xf5c247802d039e 0xdc35d81d9025e))) (q (q (w 0xccc00f80970912 0x224018883f1082 0x212c052801d02a6 0x12c40008471015a) (w 0x1dd4392874f0a3a 0x1400d81550a22 0x54c089858a8063 0xe600280b3014a)) (q (w 0x20fc00f8045006d 0x18e431b87fd03b2 0x1dd401882370c62 0x147428884b50e9e) (w 0x7409f823902aa 0x11c4056884b014a 0xe416680890002 0xc6002801b02a6)))))) (q (q (q (q (q (w 0xde00d831500d9 0x122424781d90145 0x12dc04b801f07ba 0x11c2b187c703ca) (w 0x2240188257052e 0xd5c28e84b50a2e 0x54c01c82cd006e 0x11c400280ad1096)) (q (w 0x30444485f88063 0x20fc3374043817a 0x10c0188045848e 0xd5c288874f0eea) (w 0x2940a98039059a 0x1423880ad1096 0x15c417d85cc8063 0x232023c5b70b7e))) (q (q (w 0x1c251802d03aa 0x2104199801f012e 0x1e0658153107e 0x5b40ee80c70da9) (w 0x18dc35c86d1004a 0x3ec09f8239000e 0x2cc0238089005e 0x1c943a7851d0962)) (q (w 0x54c16683570a22 0x11400d80ad1096 0xd5c01b85110e9e 0x11c01c8031059a) (w 0x2cc052801d02a6 0x1423880ad1096 0x5c408d401f8002 0x31c3a685b3039a)))) (q (q (q (w 0x45c3fa888701b6 0x16bc2ca816d0292 0x29400e801f0b52 0x1423880b1015a) (w 0xa3c203401f8002 0x11d416b82030852 0xad406b80d11142 0x103420887f5079e)) (q (w 0x1a012c01b08e2 0x14b403a83a3005e 0x25c140847d005a 0x6ac41f8037009a) (w 0x18e42d7829d035a 0x4fc11c86730da2 0xdc400080b1003a 0x12c428b8089003e))) (q (q (w 0x136c392874f0a3a 0x14443ba80430a2a 0x11c01c82cd06ae 0x11c4056884b0166) (w 0x54c05280050036 0x1c0b68024800f 0xb341ab85130e7a 0x740a980470072)) (q (w 0x212c05880b3014a 0xe440028471015a 0x48413f4005803e 0x7633c80c4800f) (w 0x7400487af0015 0x7632a82310c76 0x2407688eb0015 0x643c484c8803f))))) (q (q (q (q (w 0x43574025815e 0x3840e540018dbe 0x8cc118861f0c76 0x22f410f803b0caa) (w 0x82c10781330002 0x7430f402d8d82 0x8d430f402f8466 0xbc00d863b0006)) (q (w 0xb41fc86c1040e 0x18ec00f80248007 0x195411982310c3e 0x4001820d0bfa) (w 0x1b7c00286ae8003 0xe1200fc7470007 0x22f4105820f09de 0x8c431d86c10006))) (q (q (w 0x7c119861f0caa 0x7410381488007 0x1b0400d818d02c6 0x7600086d90006) (w 0x21fc36580810401 0x7d42ea80dd0d3e 0x1b0410381170e9a 0x16c400182f702da)) (q (w 0x195405980f70162 0x1b6400e863b0462 0x19540b681490002 0x1b6400e863b0462) (w 0x6c31d40018002 0x430f82350466 0x52c2b484308003 0xba40a1838a8007)))) (q (q (q (w 0xa200ec2b1041a 0x8a00fc13b074a 0x142d340258036 0x139c3fa40298b6a) (w 0xb600d816d0786 0xbe12a825110bd 0x5b410f82b110a5 0x87c0d4820a8063)) (q (w 0xc60b2821b0062 0x90c2b381e10e41 0xc610f87430062 0xc401bc1171071) (w 0xd5c17187488063 0x62405983831092 0x2fc03680010e8e 0x4dc28783350852))) (q (q (w 0xc400d88390e2a 0x4c421e84e68073 0x1f0c10f801b0e2a 0xaf201cc0390162) (w 0x214c473806b078a 0x87c3a1843d109e 0x11ba01dc4610072 0x21cc084810b056e)) (q (w 0x10e10f80ad0436 0x68c0cf80b30301 0x23443a3804301a6 0x161c09a404388c2) (w 0x21cc084810b05fe 0x2b4021844b0436 0x16ba021c0390062 0xd4a022c56f07fe))))))))) (q (q (q (q (q (q (q (w 0x11e31c86ad0b9e 0x11402383ff0955 0x1b400088970706 0x49c1f38049014e) (w 0x1d1c1d4801100d2 0x424085814f02ee 0xf3c10d820d10e6 0x10c3d1850f0ea2)) (q (w 0x87c00d84610076 0x1d1a008c0390062 0x20431c403b8326 0x1f1410040438b5e) (w 0x12ac0e082cd009e 0x54c30080b304ea 0x1b4008887f0036 0x512022c01b0062))) (q (q (w 0x6c3154049866a 0xf7c0d488528097 0x10b4178404d8416 0x1ec181845100e6) (w 0x119202ac27704e2 0xec3728831020e 0x1ff418380550002 0x9dc31784ad067a)) (q (w 0xd6c15f826f04e2 0x144428a874f0e5a 0x2b42dd82cd06b2 0x11401c821f0e86) (w 0x1b437b86310bb6 0x13c2ce80110c7a 0x12c018801b0c0e 0x12e059801b0af2)))) (q (q (q (w 0x171c16a804909fd 0x149442440498ba6 0x126056801b0092 0x1242ca85250b4d) (w 0x6c018806d015a 0x4008887f0096 0x1f4416b40498076 0x1f5412182b50206)) (q (w 0x12410d81790316 0x1140598039043e 0x20411a859a8093 0x6c018806d0092) (w 0x11e41aa40498096 0xd542e7804f8e12 0x173c01540558e46 0x26427d402b8086))) (q (q (w 0x21404185970b2a 0x113421d87e9083a 0x1b442482e31046 0x1ac2021c00110fe) (w 0x106c17185a70f0a 0x10c19a87a30852 0xdfc02785110e5a 0xe402683b9008a)) (q (w 0x152c2ad821f0062 0xac02580b300aa 0x124008887f0002 0x1d1c0c4801b00da) (w 0x42c41b4043815a 0xd9c12e819f0202 0x404004827c8097 0x9742fe819f024e))))) (q (q (q (q (w 0x214c20f80390062 0xec10d804b0416 0x11401c821f0086 0x96a01cc0b10092) (w 0xd4c359403b86fa 0x11647382908087 0x12e0b3816100c1 0x2026c3670001)) (q (w 0x104c174404f8e1a 0x16e21e800080ab 0x6fa02ec1970001 0x8400040678826) (w 0x1a615080008043 0x2035c41307f9 0x104c1a1406f8e0e 0x1ce464800080e3))) (q (q (w 0x203ac4450001 0x104c0f7407991ce 0x1f6209844c80f7 0x2028c0510001) (w 0x1624000408383a2 0x2262338000810b 0x2045c7c10001 0x94c000408d8142)) (q (w 0x25e209831e811f 0x204cc4130751 0xbac000409b816e 0x2861688000813f) (w 0xbd2051c41301e5 0x104c00e40a58826 0x60228000803b 0x11607781190299)))) (q (q (q (w 0x11840b681990e99 0x21940028866814f 0x8e1188022816f 0x18fa05ec0d10ef9) (w 0x1b5a05fc62f000a 0x3e2060c6ab000a 0x9ea061c0090246 0xcd42048533003a)) (q (w 0x222c04c823b0906 0xa74111820b0296 0x35c090863702a6 0xb8c088863301a6) (w 0x5a442d401d80da 0x45c018801d0296 0x18d413a84cc803b 0x7406f84cb04f6))) (q (q (w 0x4840368637053a 0x184a00ec11102a6 0x2092018c623000a 0xcf418981570e72) (w 0x32e16587c6818b 0xb8c15685ed065d 0xcd40a9862f0692 0x1c9403680390aca)) (q (w 0xcd417c83550a22 0x17b43f340cd861a 0x1e84030824d067a 0xe42b2862f05c6) (w 0x54c186863300da 0x2fc2dd80cd0ea2 0x18d40b98842819b 0xcf43f38275053a)))))) (q (q (q (q (q (w 0xe431782e3018a 0x18f40a9830d017e 0xaec19540c580da 0x3162dd80cd018a) (w 0x52a01bc03704e5 0x1a066c0e502ce 0xa2422b4007809a 0x314054832a81a3)) (q (w 0x741f9887881c3 0x1594152807f0562 0xc8c008806d0b3a 0x54c05f822901c2) (w 0x18cc31486270bb6 0x4631780c5013a 0x98406280a90651 0x157a008c01104ce))) (q (q (w 0x221c030407f8722 0x164116802a8153 0x54c06380b1029e 0xde4032402b9096) (w 0xe44015405984ca 0x8d404c803308d2 0x2fc10c820b1116 0x104056801b00da)) (q (w 0xae0f980d30162 0x6e401882350189 0x2b400d802b014e 0x8ac263402b83e6) (w 0x2c40f9802b0896 0x15400188d88057 0x2b4001c1730996 0x218406340338162)))) (q (q (q (w 0xcc015804100e2 0x2fa015c0390162 0x1060188033846a 0xae00d80390056) (w 0x152038c0ef0295 0x42412e839d0242 0x29e13581048133 0xc2204cc099035d)) (q (w 0x154155811d0aaa 0x7e09d801f0272 0x6bc05182270561 0x2640ff85990052) (w 0x26601580910ace 0xa41138781035d 0x8c2ce40c58056 0xac06285a9116a))) (q (q (w 0x443a940c58132 0x14fc42d80b70046 0x1444396882504de 0x1d4405b40d386aa) (w 0x6841ae838f02fa 0x9c429f82590a9a 0x209403e80a504de 0xb8c22a872d0ef2)) (q (w 0xcdc19d833500da 0x5ac36d407d8672 0x29616185290eaa 0xfb406480cd0705) (w 0x54236832303ce 0xd1a064c2c30ed6 0x1d4406483a50756 0x17fc1ac80b9014a))))) (q (q (q (q (w 0xcd419d807d0a22 0x1b4015837f01a6 0x1f63b580150802 0x1f408b8839016d) (w 0x219400a84010056 0x1f600a84010056 0x2dc011844b006d 0x1f4186846b1036)) (q (w 0x54c00a84010056 0x35c01d88bc806f 0x6cc18084908077 0x1f611184850552) (w 0x117c3b1886d09a9 0x192052c3910812 0x136c0528389012a 0x19600a83550a2a))) (q (q (w 0x19404ac0230e6d 0x5420080370056 0x1f40c881a700aa 0xec2428483066a) (w 0x19600a80dd0446 0x54200802b016d 0x33c0e985dc814b 0x3c4146886c8173)) (q (w 0x120c03e81910172 0x294111803b00ca 0xdc200806b0056 0xee02a801501ba) (w 0x19600680f11009 0x9f40be81170e21 0x15402c803b00ca 0x4a01dc01501ba)))) (q (q (q (w 0xec3898121030a 0x152009c01501ba 0xee18780f10e0a 0x5f2032c7050029) (w 0x61403280e50f42 0x19600a87650242 0x19402a801911b1 0x5401b80130076)) (q (w 0x4e0438099018a 0x9b201bc37700b1 0xee19380630282 0x166009802b0175) (w 0x72a031c07102b9 0x28a032c4010346 0x13d2035c1f70242 0x1e5c377407d80e2))) (q (q (w 0x18840f5822903b6 0x1ac0d780310c26 0xac012809d0026 0x63c07a406b80fa) (w 0x184c0f582a509ee 0x1ac3dc80710062 0xac00980630466 0x159202cc059013a)) (q (w 0x166015805905a6 0x18e16187db0705 0x16401580230021 0x1f6c1e6803a8023) (w 0x8840be403b8ede 0x1cbc1c6805501d2 0x2084137839103ce 0x184c2bb861d104a))))))) (q (q (q (q (q (q (w 0x1c40a882330062 0x4401280370076 0xac1ac85110e5a 0x1641958063061a) (w 0x44038810f0026 0x1141a240118056 0x72408487350346 0x4401b80a301de)) (q (w 0x5fc00f8026804b 0x940c18031050a 0x9601582330022 0x7446c8877030d) (w 0x132c0a687a100aa 0x159405b886502e6 0xac0088023004a 0x4140e280028023))) (q (q (w 0x5cc055804b02de 0xdc01580b705a6 0x159400880cd0026 0x22ec00b40038056) (w 0x5e01b81ed03c6 0x33404b806500c1 0xc008803701de 0xb2c09481ea804b)) (q (w 0x88430e80f50c36 0x4402b801f101a 0x175c305803102a6 0x4c01282330c26) (w 0x5c45a40118056 0x4600180370022 0x107413780530a95 0x1bec1ae838d0312)))) (q (q (q (w 0x211c074825d021a 0x4401388b50ace 0x8cc018861305c6 0xc012815d021e) (w 0xe01580370026 0x1b1c13582290905 0xdec1be86a7000a 0x147a006c00d0023)) (q (w 0x4433d40138022 0x7e00880e6802f 0x212012c0110ab9 0x4403040278022) (w 0xde00880c68057 0xfa01dc01102f9 0x44050403f8022 0x12e00880da808b))) (q (q (w 0xd42008c0110151 0x30c42a4053817a 0x89401d828a80af 0x48403c807507d2) (w 0xaa003c04d000e 0x48412687a1030a 0xee05880b68057 0x230401d888700e5)) (q (w 0xca201dc1fd002a 0x16443b780d504be 0x6c019404d82f2 0x6000819e8067) (w 0xec02681f90066 0x1340fc80008067 0x412680308003 0x102000c03b0066))))) (q (q (q (q (w 0x59406c40338036 0xf427c40338066 0xcc04f805b047a 0xec0fc804d0002) (w 0x14410480728003 0xb5c06685648067 0xca417c8013006a 0x27c11e800101a2)) (q (w 0x40c0f6805b011e 0x232009c03b0066 0x4c270403380d2 0x1592009c09f0066) (w 0xf1400081ed0dc6 0x27c01980130be2 0x51c1198020806b 0x17c41e280350106))) (q (q (w 0xcc000826305e6 0x4c00b80450112 0x16c047803b047a 0x21ac2b24017813e) (w 0xca4149807303da 0xec04f8013002e 0x405b40138002 0x13aa000c09b0026)) (q (w 0x1ab2009c01b03e2 0x5e01c86db000a 0x12c071804f041d 0x1d8c158802f0242) (w 0xce058804c8043 0x15c016c8870059 0xe400d800300ce 0xd4010802c806b)))) (q (q (q (w 0xe4058816d0066 0x14c00180268043 0x1d3401b82b10eee 0x2c401c80210096) (w 0x102010c01b02da 0x6c01082bb0092 0x30403f83888043 0x1514137817300aa)) (q (w 0x10c100873b0d52 0xc540bd80470bf6 0x2fc014884b0102 0x2c405683830082) (w 0x6c03680390166 0x12c013402d8042 0x164c1e982e08067 0x180c362829b0d66))) (q (q (w 0xca01ac7ef0a82 0x1cea019c02d01ca 0xa44258081062a 0xe341378037817e) (w 0xe0c01c80ad0162 0x6c010806d0166 0xd400b40338066 0x9dc02f874f0936)) (q (w 0x204288851704e2 0x30410e8037062a 0xe4405f80291096 0x2c401680070066) (w 0x54c1c18039015a 0x6c03680b30042 0x1b3c00286a8800f 0x1b401c815304ea)))))) (q (q (q (q (q (w 0x2c401b80070036 0x841c18039015a 0x1600d806d0166 0x1400d80390081) (w 0x1e001806e800b 0x4c00a815d059d 0x10fc30d81250f26 0x1864308861305c6)) (q (w 0x1403381530466 0x2400387bd0312 0x37c00282330062 0x10fc1f4861a802b) (w 0x624018861305c6 0x5403b81c7003e 0x1864308815301be 0x1c03380050466))) (q (q (w 0x1e6444440158392 0x1ba00bc5010c26 0x5600381df002a 0x135c21f82e30cc9) (w 0xbc06f818900ba 0x71c00786610cda 0x54c05788d50392 0x1e00a876d000e)) (q (w 0x1400485670015 0x6446e4009800e 0x8cc3088009015e 0x159c0034009800a) (w 0xb6a005c007004a 0x117c04d85530dc2 0x1c0e681530726 0x5a007c009062e)))) (q (q (q (w 0x54c04d807b06be 0x1411986190012 0x4c01f861a802b 0x186403382cf002a) (w 0x184c00182e302ba 0x54c04d85670062 0x1c04880050466 0x5600581110012)) (q (w 0x1cb400985530f21 0x734018807b106a 0x8cc30c8009000e 0x4243108317000a) (w 0x22c423830503da 0x141198091035e 0x1c00a85670012 0x540458067049e))) (q (q (w 0x8341138030802f 0x14e200dc0050466 0x3c00986130ef6 0x7b40848621062e) (w 0x63400d8847060a 0x22c00481530396 0x1c04881af002a 0x8cc00b861b0c32)) (q (w 0x540458003000a 0x2e17e80098016 0x14119870f0415 0x1c00481c30206) (w 0x8cc00580310016 0x3ac0534007800a 0x1c05f8565004e 0x4004c0050046))))) (q (q (q (w 0x1400380948003 0x1d4164800c8017 0x22ac2b4801d0032 0x1f1c31c82cd10d2) (w 0x215c27082750196 0xa743d0800b00da 0x2fc2b2802b1086 0x14011862f02a6)) (q (w 0x9bc3e3400d800e 0x59c06e838d0706 0x2416984cb110e 0x210c14e800d0006) (w 0x15940a9800b0056 0x1401180070c5e 0xcd405a84868013 0x14e413a81fb079e))) (q (q (w 0xc4218857053a 0x1b40a980010056 0x1c05f862f0aca 0x600480050046) (w 0x244049801108d9 0xc343d083150b3a 0x1b405f80090002 0x1401180070aca)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h48 h55 h59 h61 h79 h80 h93 h95 h112 h119 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u77 := (R u111 (R u80 (R u79 Z754 79) 80) 111)
  have u75 := (R u111 (R u80 (R u79 Z757 79) 80) 111)
  have u71 := (R u111 (R u80 (R u79 Z759 79) 80) 111)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1442,(R (R Z2881 u55 55) u64 64),Z4014⟩,⟨Z522,(R u34 Z1802 34),(R (R Z3224 u125 125) u128 128),(R (R Z4104 u103 103) u109 109)⟩,⟨(R u82 Z997 82),(R u98 Z2161 98),Z3721,(R u82 Z997 82)⟩,⟨Z1231,(R (R Z2615 u55 55) u59 59),(R Z3906 u103 103),Z1231⟩⟩,⟨⟨(R u1 Z102 1),(R u93 Z1532 93),(R (R Z2959 u123 123) u125 125),Z4032⟩,⟨(R Z694 u16 16),Z1868,Z3341,(R Z4122 u107 107)⟩,⟨(R u93 Z1064 93),(R u48 Z2242 48),Z3773,(R u93 Z1064 93)⟩,⟨(R u18 Z1297 18),Z2671,Z3927,(R u18 Z1297 18)⟩⟩,⟨⟨(R (R Z244 u71 71) u77 77),(R u80 Z1649 80),Z2995,Z4065⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1984 u47 47) u55 55),Z3496,Z4148⟩,⟨Z1132,(R u48 Z2345 48),Z3829,Z1132⟩,⟨(R Z1365 u59 59),(R (R Z2726 u55 55) u61 61),Z3948,(R Z1365 u59 59)⟩⟩,⟨⟨Z406,(R u98 Z1735 98),Z3112,(R Z4082 u107 107)⟩,⟨Z948,Z2074,Z3637,Z948⟩,⟨Z1211,Z2511,Z3873,Z1211⟩,⟨Z1423,Z2781,Z3988,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R u93 Z1495 93) u95 95) u125 125),Z2898,Z4019⟩,⟨(R Z587 u16 16),(R u98 Z1827 98),Z3317,(R Z4109 u103 103)⟩,⟨(R u82 Z1007 82),(R (R Z2195 u47 47) u59 59),Z3737,(R u82 Z1007 82)⟩,⟨Z1235,(R (R Z2641 u119 119) u123 123),Z3912,Z1235⟩⟩,⟨⟨(R u65 Z130 65),(R u93 Z1536 93),Z2965,Z4037⟩,⟨(R u80 (R u79 Z804 79) 80),Z1929,Z3390,(R Z4127 u109 109)⟩,⟨(R u18 Z1077 18),(R (R Z2271 u107 107) u112 112),Z3789,(R u18 Z1077 18)⟩,⟨(R u82 Z1323 82),Z2681,Z3933,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u34 (R u1 Z1666 1) 34),Z3003,(R Z4069 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u48 Z2016 48),Z3525,Z4153⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2377 u109 109) u112 112),Z3835,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R Z2748 u119 119) u125 125),Z3954,(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1740 98),(R (R Z3119 u123 123) u128 128),Z4090⟩,⟨Z952,(R (R Z2111 u107 107) u109 109),Z3672,Z952⟩,⟨Z1215,Z2537,Z3877,Z1215⟩,⟨Z1427,Z2788,(R Z3994 u103 103),Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1500,(R (R Z2910 u119 119) u128 128),(R Z4023 u107 107)⟩,⟨(R u80 Z608 80),(R u98 Z1837 98),Z3323,(R Z4113 u103 103)⟩,⟨Z1023,(R u48 Z2228 48),Z3758,Z1023⟩,⟨(R u93 Z1267 93),Z2647,Z3916,(R u93 Z1267 93)⟩⟩,⟨⟨Z159,(R u63 (R u31 Z1560 31) 63),Z2972,Z4042⟩,⟨(R u80 (R u79 Z809 79) 80),(R u98 Z1938 98),Z3439,(R Z4131 u109 109)⟩,⟨(R u82 Z1103 82),(R (R Z2299 u47 47) u61 61),Z3803,(R u82 Z1103 82)⟩,⟨(R u82 Z1332 82),Z2693,Z3937,(R u82 Z1332 82)⟩⟩,⟨⟨Z316,(R u98 (R u65 Z1692 65) 98),Z3016,Z4074⟩,⟨(R u82 Z906 82),(R u48 Z2025 48),Z3579,Z4158⟩,⟨Z1190,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3854,Z1190⟩,⟨Z1400,Z2755,Z3958,Z1400⟩⟩,⟨⟨Z471,Z1751,Z3177,Z4094⟩,⟨Z962,Z2140,Z3683,Z962⟩,⟨Z1222,(R u34 (R u18 Z2557 18) 34),Z3896,Z1222⟩,⟨Z1432,Z2795,Z4003,Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u93 Z1527 93),(R (R Z2934 u59 59) u61 61),Z4028⟩,⟨Z627,Z1855,Z3333,(R Z4118 u107 107)⟩,⟨Z1053,(R u48 Z2235 48),Z3762,Z1053⟩,⟨(R u93 Z1280 93),Z2655,Z3921,(R u93 Z1280 93)⟩⟩,⟨⟨Z218,Z1606,Z2989,Z4046⟩,⟨(R u80 Z820 80),(R u98 Z1950 98),Z3489,Z4144⟩,⟨(R u82 Z1113 82),(R u48 Z2331 48),Z3823,(R u82 Z1113 82)⟩,⟨Z1344,Z2700,Z3943,Z1344⟩⟩,⟨⟨Z359,(R u34 (R Z1729 u2 2) 34),(R (R Z3092 u59 59) u64 64),Z4078⟩,⟨(R u82 Z912 82),Z2064,Z3613,Z4162⟩,⟨Z1201,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3861,Z1201⟩,⟨Z1412,Z2767,Z3982,Z1412⟩⟩,⟨⟨Z515,Z1765,(R (R Z3200 u61 61) u64 64),Z4098⟩,⟨Z967,(R u98 Z2154 98),Z3710,Z967⟩,⟨Z1226,(R u98 (R u82 Z2583 82) 98),Z3901,Z1226⟩,⟨Z1438,Z2859,Z4007,Z1438⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1444,(R (R Z2883 u55 55) u64 64),Z4015⟩,⟨Z528,(R u34 Z1815 34),(R (R Z3225 u125 125) u128 128),(R Z4106 u103 103)⟩,⟨(R u82 Z998 82),Z2185,Z3722,(R u82 Z998 82)⟩,⟨Z1232,(R (R Z2619 u55 55) u59 59),(R Z3907 u107 107),Z1232⟩⟩,⟨⟨(R u1 Z103 1),(R u93 Z1533 93),(R (R Z2960 u123 123) u125 125),Z4033⟩,⟨(R Z697 u16 16),Z1888,Z3343,(R Z4123 u107 107)⟩,⟨Z1065,Z2265,Z3774,Z1065⟩,⟨(R u82 Z1316 82),Z2673,(R Z3928 u103 103),(R u82 Z1316 82)⟩⟩,⟨⟨Z249,(R (R Z1654 u95 95) u128 128),Z2997,Z4066⟩,⟨(R u82 (R u65 Z859 65) 82),Z2011,Z3517,Z4150⟩,⟨Z1156,Z2374,Z3830,Z1156⟩,⟨Z1369,Z2732,(R Z3949 u103 103),Z1369⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1736 98),Z3113,(R Z4083 u109 109)⟩,⟨Z949,Z2076,Z3639,Z949⟩,⟨Z1212,Z2512,Z3874,Z1212⟩,⟨Z1424,Z2782,Z3991,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R u93 (R Z1496 u77 77) 93) u95 95) u125 125),(R (R Z2906 u119 119) u128 128),Z4020⟩,⟨(R Z588 u16 16),(R u98 Z1828 98),Z3318,(R Z4110 u103 103)⟩,⟨(R u82 Z1009 82),(R (R Z2196 u47 47) u59 59),Z3738,(R u82 Z1009 82)⟩,⟨(R Z1256 u29 29),(R (R Z2642 u119 119) u123 123),Z3913,(R Z1256 u29 29)⟩⟩,⟨⟨(R (R Z139 u71 71) u75 75),Z1539,Z2966,(R Z4038 u103 103)⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1932 98),Z3392,(R Z4128 u109 109)⟩,⟨(R u18 Z1081 18),(R (R Z2272 u107 107) u112 112),Z3791,(R u18 Z1081 18)⟩,⟨(R u82 Z1325 82),Z2682,Z3934,(R u82 Z1325 82)⟩⟩,⟨⟨Z304,(R u34 (R u1 Z1668 1) 34),Z3004,Z4071⟩,⟨(R u18 Z885 18),(R u48 Z2019 48),Z3546,Z4155⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2378 u109 109) u112 112),Z3840,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R Z2750 u119 119) u125 125),Z3955,(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1742 98),(R (R Z3120 u123 123) u128 128),Z4091⟩,⟨Z953,(R (R Z2112 u107 107) u109 109),Z3675,Z953⟩,⟨Z1216,Z2538,Z3878,Z1216⟩,⟨Z1428,Z2789,(R Z3996 u107 107),Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1516,Z2912,(R Z4024 u109 109)⟩,⟨(R u80 Z610 80),(R u98 Z1839 98),Z3325,(R (R Z4114 u107 107) u109 109)⟩,⟨(R Z1044 u29 29),(R u48 Z2229 48),Z3759,(R Z1044 u29 29)⟩,⟨(R u93 Z1268 93),Z2652,Z3917,(R u93 Z1268 93)⟩⟩,⟨⟨Z194,(R u63 (R u31 Z1562 31) 63),Z2977,Z4043⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 Z1942 98),Z3445,(R Z4132 u109 109)⟩,⟨(R u82 Z1107 82),(R (R Z2300 u47 47) u61 61),Z3806,(R u82 Z1107 82)⟩,⟨Z1337,Z2696,Z3938,Z1337⟩⟩,⟨⟨Z319,(R u98 (R u65 Z1694 65) 98),Z3017,Z4075⟩,⟨(R u82 Z907 82),(R u48 Z2028 48),Z3606,Z4159⟩,⟨Z1191,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3858,Z1191⟩,⟨Z1401,Z2756,Z3959,Z1401⟩⟩,⟨⟨Z472,Z1752,Z3194,Z4095⟩,⟨Z963,(R u98 Z2145 98),Z3684,Z963⟩,⟨Z1223,(R u34 (R u18 Z2560 18) 34),Z3898,Z1223⟩,⟨Z1433,Z2802,Z4004,Z1433⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u93 Z1528 93),(R (R Z2935 u59 59) u61 61),Z4029⟩,⟨(R (R Z639 u15 15) u29 29),Z1862,Z3335,(R Z4119 u107 107)⟩,⟨(R u93 Z1057 93),(R u48 Z2236 48),Z3763,(R u93 Z1057 93)⟩,⟨Z1285,Z2664,Z3922,Z1285⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1632 u16 16) u64 64),Z2991,Z4047⟩,⟨(R (R u80 Z829 80) u112 112),(R (R Z1979 u47 47) u55 55),Z3491,Z4145⟩,⟨(R u82 Z1115 82),(R u48 Z2332 48),Z3826,(R u82 Z1115 82)⟩,⟨(R u31 Z1346 31),(R (R Z2721 u55 55) u61 61),Z3944,(R u31 Z1346 31)⟩⟩,⟨⟨Z365,(R u98 Z1730 98),(R (R Z3093 u59 59) u64 64),(R Z4079 u103 103)⟩,⟨(R u82 Z914 82),Z2065,Z3619,Z4164⟩,⟨Z1202,(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3863,Z1202⟩,⟨Z1413,Z2768,Z3983,Z1413⟩⟩,⟨⟨Z516,(R (R Z1793 u103 103) u107 107),(R (R Z3201 u61 61) u64 64),Z4100⟩,⟨Z970,(R u98 Z2157 98),Z3716,Z970⟩,⟨Z1227,(R u98 (R u82 Z2586 82) 98),Z3903,Z1227⟩,⟨Z1439,Z2872,Z4008,Z1439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1446,(R (R Z2884 u55 55) u64 64),Z4016⟩,⟨Z532,Z1824,(R (R Z3226 u125 125) u128 128),(R Z4107 u103 103)⟩,⟨(R u82 Z999 82),(R (R Z2191 u47 47) u59 59),Z3733,(R u82 Z999 82)⟩,⟨Z1233,(R (R Z2620 u55 55) u59 59),(R Z3908 u109 109),Z1233⟩⟩,⟨⟨Z113,(R u93 Z1534 93),(R (R Z2961 u123 123) u125 125),Z4035⟩,⟨(R u80 Z713 80),(R (R Z1900 u103 103) u109 109),Z3361,(R Z4125 u109 109)⟩,⟨(R u93 Z1069 93),Z2269,Z3784,(R u93 Z1069 93)⟩,⟨(R u82 Z1319 82),Z2678,(R Z3929 u107 107),(R u82 Z1319 82)⟩⟩,⟨⟨Z261,Z1659,Z2998,(R Z4067 u103 103)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 Z2013 48),Z3521,Z4151⟩,⟨(R (R Z1176 u71 71) u95 95),Z2375,Z3831,(R (R Z1176 u71 71) u95 95)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2733,(R Z3950 u107 107),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1737 98),Z3117,(R Z4084 u109 109)⟩,⟨Z950,Z2077,Z3641,Z950⟩,⟨Z1213,Z2513,Z3875,Z1213⟩,⟨Z1425,Z2783,Z3992,Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R u93 (R Z1497 u77 77) 93) u95 95) u125 125),(R (R Z2907 u119 119) u128 128),Z4021⟩,⟨(R Z590 u16 16),(R u98 Z1829 98),Z3319,(R Z4111 u103 103)⟩,⟨(R u82 Z1011 82),Z2223,Z3739,(R u82 Z1011 82)⟩,⟨(R u93 Z1262 93),(R (R Z2645 u119 119) u123 123),Z3914,(R u93 Z1262 93)⟩⟩,⟨⟨Z146,Z1541,Z2968,(R Z4039 u107 107)⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z1936 98),Z3397,(R Z4129 u109 109)⟩,⟨(R u18 Z1087 18),(R (R Z2274 u107 107) u112 112),Z3794,(R u18 Z1087 18)⟩,⟨(R u82 Z1329 82),Z2690,Z3935,(R u82 Z1329 82)⟩⟩,⟨⟨Z307,(R u34 (R u1 Z1669 1) 34),Z3013,Z4072⟩,⟨(R u18 (R Z900 u2 2) 18),(R u48 Z2020 48),Z3553,Z4156⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2379 u109 109) u112 112),Z3847,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨Z1394,(R (R Z2752 u119 119) u125 125),Z3956,Z1394⟩⟩,⟨⟨(R (R Z455 u75 75) u77 77),(R u98 (R Z1745 u66 66) 98),(R (R Z3122 u123 123) u128 128),Z4092⟩,⟨Z960,Z2117,Z3680,Z960⟩,⟨Z1217,Z2539,Z3881,Z1217⟩,⟨Z1429,Z2793,(R Z3997 u109 109),Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1519,Z2920,Z4026⟩,⟨(R Z615 u75 75),Z1852,Z3327,(R Z4116 u107 107)⟩,⟨(R Z1045 u29 29),(R u48 Z2230 48),Z3760,(R Z1045 u29 29)⟩,⟨(R u93 Z1273 93),Z2653,Z3918,(R u93 Z1273 93)⟩⟩,⟨⟨(R u1 Z205 1),(R u63 (R u31 Z1571 31) 63),Z2978,Z4044⟩,⟨(R u80 Z815 80),(R u98 Z1943 98),Z3458,Z4142⟩,⟨(R u82 Z1108 82),Z2329,Z3808,(R u82 Z1108 82)⟩,⟨Z1341,Z2697,Z3939,Z1341⟩⟩,⟨⟨(R Z321 u15 15),(R u98 (R u65 Z1695 65) 98),Z3071,Z4076⟩,⟨(R u82 Z909 82),(R u48 Z2031 48),Z3608,Z4160⟩,⟨Z1192,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3859,Z1192⟩,⟨Z1402,Z2761,Z3960,Z1402⟩⟩,⟨⟨(R Z509 u66 66),Z1763,(R (R Z3198 u61 61) u64 64),Z4096⟩,⟨Z964,(R u98 Z2148 98),Z3686,Z964⟩,⟨Z1224,(R u34 (R u18 Z2561 18) 34),Z3899,Z1224⟩,⟨Z1436,Z2804,Z4005,Z1436⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u93 Z1529 93),(R (R Z2938 u59 59) u61 61),Z4030⟩,⟨Z671,Z1866,Z3337,(R Z4120 u107 107)⟩,⟨(R u93 Z1058 93),(R u48 Z2240 48),Z3764,(R u93 Z1058 93)⟩,⟨Z1288,Z2665,Z3923,Z1288⟩⟩,⟨⟨(R u65 Z227 65),(R u80 Z1644 80),Z2992,Z4048⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1982 u47 47) u55 55),Z3493,Z4146⟩,⟨(R u82 Z1120 82),(R u48 Z2333 48),Z3827,(R u82 Z1120 82)⟩,⟨(R u31 Z1347 31),(R (R Z2722 u55 55) u61 61),Z3946,(R u31 Z1347 31)⟩⟩,⟨⟨(R Z378 u16 16),(R u98 Z1731 98),(R (R Z3094 u59 59) u64 64),(R Z4080 u103 103)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2070,Z3620,Z4165⟩,⟨Z1203,Z2488,Z3866,Z1203⟩,⟨Z1414,Z2773,Z3984,Z1414⟩⟩,⟨⟨Z520,(R (R Z1794 u103 103) u107 107),Z3221,Z4102⟩,⟨(R u18 Z981 18),(R u98 Z2158 98),Z3718,(R u18 Z981 18)⟩,⟨Z1228,(R u98 (R u82 Z2587 82) 98),Z3904,Z1228⟩,⟨Z1440,Z2878,Z4010,Z1440⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u93 Z1478 93),Z2897,Z4017⟩,⟨Z565,(R u98 Z1826 98),(R (R Z3227 u125 125) u128 128),(R Z4108 u103 103)⟩,⟨(R u82 Z1000 82),(R (R Z2193 u47 47) u59 59),Z3735,(R u82 Z1000 82)⟩,⟨Z1234,Z2624,Z3911,Z1234⟩⟩,⟨⟨(R u65 Z117 65),(R u93 Z1535 93),(R (R Z2964 u123 123) u125 125),Z4036⟩,⟨(R Z722 u77 77),Z1905,Z3384,(R Z4126 u109 109)⟩,⟨Z1072,(R (R Z2270 u107 107) u112 112),Z3786,Z1072⟩,⟨(R u82 Z1322 82),Z2680,(R Z3930 u109 109),(R u82 Z1322 82)⟩⟩,⟨⟨Z262,(R u34 (R u1 Z1663 1) 34),Z3001,(R Z4068 u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2014,Z3524,Z4152⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2376 u109 109) u112 112),Z3833,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R Z2747 u119 119) u125 125),(R Z3951 u109 109),(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1739 98),(R (R Z3118 u123 123) u128 128),Z4089⟩,⟨Z951,Z2083,Z3656,Z951⟩,⟨Z1214,Z2525,Z3876,Z1214⟩,⟨Z1426,Z2787,(R Z3993 u103 103),Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R Z2909 u119 119) u128 128),(R Z4022 u103 103)⟩,⟨(R Z591 u16 16),(R u98 Z1836 98),Z3321,(R Z4112 u103 103)⟩,⟨(R u82 Z1012 82),(R u48 Z2224 48),Z3756,(R u82 Z1012 82)⟩,⟨Z1265,(R (R Z2646 u119 119) u123 123),Z3915,Z1265⟩⟩,⟨⟨Z158,Z1552,Z2971,(R Z4040 u109 109)⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1937 98),Z3399,(R Z4130 u109 109)⟩,⟨(R u18 Z1089 18),(R (R Z2297 u47 47) u61 61),Z3801,(R u18 Z1089 18)⟩,⟨(R u82 Z1331 82),Z2691,Z3936,(R u82 Z1331 82)⟩⟩,⟨⟨Z310,(R u98 (R u65 Z1689 65) 98),Z3015,Z4073⟩,⟨(R u82 Z903 82),Z2021,Z3560,Z4157⟩,⟨Z1182,(R u48 Z2446 48),Z3849,Z1182⟩,⟨Z1397,Z2753,Z3957,Z1397⟩⟩,⟨⟨Z460,Z1746,(R Z3123 u128 128),Z4093⟩,⟨Z961,(R u34 Z2125 34),Z3682,Z961⟩,⟨Z1218,(R u34 (R u18 Z2551 18) 34),Z3895,Z1218⟩,⟨Z1430,Z2794,(R Z3998 u109 109),Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1520,(R (R Z2933 u59 59) u61 61),Z4027⟩,⟨Z625,Z1854,Z3328,(R Z4117 u107 107)⟩,⟨(R u93 Z1051 93),Z2233,Z3761,(R u93 Z1051 93)⟩,⟨(R u93 Z1274 93),Z2654,Z3920,(R u93 Z1274 93)⟩⟩,⟨⟨(R u1 Z206 1),(R u31 (R (R Z1574 u15 15) u29 29) 31),Z2984,Z4045⟩,⟨(R u80 Z817 80),(R u98 Z1948 98),Z3488,Z4143⟩,⟨(R u82 Z1109 82),(R u48 Z2330 48),Z3810,(R u82 Z1109 82)⟩,⟨(R u31 Z1342 31),Z2699,Z3941,(R u31 Z1342 31)⟩⟩,⟨⟨Z353,(R u34 Z1724 34),Z3085,Z4077⟩,⟨(R u82 Z910 82),(R (R Z2059 u103 103) u112 112),Z3610,Z4161⟩,⟨Z1198,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3860,Z1198⟩,⟨Z1404,Z2762,Z3981,Z1404⟩⟩,⟨⟨(R Z510 u66 66),Z1764,(R (R Z3199 u61 61) u64 64),Z4097⟩,⟨Z966,(R u98 Z2151 98),Z3708,Z966⟩,⟨Z1225,(R u98 (R u82 Z2577 82) 98),Z3900,Z1225⟩,⟨Z1437,Z2805,Z4006,Z1437⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u93 Z1530 93),Z2947,Z4031⟩,⟨Z677,Z1867,Z3339,(R Z4121 u107 107)⟩,⟨(R u93 Z1063 93),(R u48 Z2241 48),Z3765,(R u93 Z1063 93)⟩,⟨(R u18 Z1290 18),Z2666,Z3925,(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u80 Z1646 80),Z2994,Z4049⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1983 u47 47) u55 55),Z3495,Z4147⟩,⟨Z1129,Z2339,Z3828,Z1129⟩,⟨(R u31 Z1358 31),(R (R Z2724 u55 55) u61 61),Z3947,(R u31 Z1358 31)⟩⟩,⟨⟨(R u80 Z393 80),(R u98 Z1732 98),(R (R Z3096 u59 59) u64 64),(R Z4081 u107 107)⟩,⟨Z917,Z2071,Z3632,Z4166⟩,⟨Z1210,Z2499,Z3868,Z1210⟩,⟨Z1421,Z2778,Z3987,Z1421⟩⟩,⟨⟨Z521,Z1799,Z3223,(R (R Z4103 u103 103) u107 107)⟩,⟨(R u18 Z983 18),(R u98 Z2160 98),Z3719,(R u18 Z983 18)⟩,⟨Z1229,Z2594,Z3905,Z1229⟩,⟨Z1441,(R (R Z2880 u55 55) u64 64),Z4012,Z1441⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
