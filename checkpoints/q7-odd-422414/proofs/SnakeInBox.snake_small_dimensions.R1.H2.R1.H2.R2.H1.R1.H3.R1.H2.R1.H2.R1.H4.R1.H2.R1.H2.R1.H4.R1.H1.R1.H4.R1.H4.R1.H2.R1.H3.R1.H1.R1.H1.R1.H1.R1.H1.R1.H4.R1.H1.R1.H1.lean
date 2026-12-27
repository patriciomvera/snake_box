import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 155655) (lf 102816082665643) (lf 13893165199) (lf 139104597409980)) (node (lf 43433863667727) (lf 32439284424723) (lf 121510733439179) (lf 3359035)) (node (lf 31337759301653) (lf 16711622839) (lf 136905372803303) (lf 3342709)) (node (lf 10671546511) (lf 15503777927) (lf 1990771) (lf 100067235512366))) (node (node (lf 11208417415) (lf 7315267629) (lf 63228026200147) (lf 3416479)) (node (lf 1187857) (lf 1089973376620331187) (lf 139103053766861) (lf 3244363)) (node (lf 50029725442067) (lf 103916399648923) (lf 15906726115) (lf 3383707)) (node (lf 30239724216359) (lf 8560262142083443769480) (lf 66528306159701) (lf 126456320278586))) (node (node (lf 5033385995) (lf 1360112928808026126) (lf 14564368595) (lf 3522845)) (node (lf 12013723795) (lf 16443187381) (lf 194620672491619) (lf 3309923)) (node (lf 120407194820755) (lf 12685107381) (lf 139104396091597) (lf 133050571571216)) (node (lf 1035927981531660455) (lf 1053955576194228362) (lf 1117027414004367540) (lf 128657491050586))) (node (node (lf 95117487743115) (lf 11879702701) (lf 66526426865689) (lf 3408175)) (node (lf 30238247673863) (lf 101167352135830) (lf 15638257863) (lf 3244397)) (node (lf 10478164998020038606868) (lf 1515697) (lf 1695919) (lf 1277980)) (node (lf 12416589993) (lf 14832738445) (lf 136905573990584) (lf 133056611369066)))) (node (node (node (lf 1204363) (lf 102816082649227) (lf 62127843434569) (lf 25636634718)) (node (lf 87420906365063) (lf 11289668611578937106450) (lf 120960977617098) (lf 3506491)) (node (lf 10330573028832560988168) (lf 136901614280857) (lf 136905372803241) (lf 3424633)) (node (lf 1302673) (lf 7047028807) (lf 1666395641519685682) (lf 113261912113206))) (node (node (lf 1122313) (lf 11611234445) (lf 14698586323) (lf 3547567)) (node (lf 10035389090457605750796) (lf 1482805) (lf 139103053652125) (lf 3490127)) (node (lf 32437673615379) (lf 103366643826858) (lf 1062978719843958954) (lf 3506559)) (node (lf 56628540203047) (lf 58829979639883) (lf 68727597867061) (lf 136351925076026))) (node (node (lf 11476770955) (lf 11745452199) (lf 16443449557) (lf 3490079)) (node (lf 14161436819) (lf 31339772796951) (lf 15705358563) (lf 3457383)) (node (lf 120409073868947) (lf 139100906021045) (lf 1080994218401956012) (lf 113259898847256)) (node (lf 1384489) (lf 7315497035) (lf 70926621024345) (lf 1884262))) (node (node (lf 1171471) (lf 11879686289) (lf 16711885001) (lf 3522863)) (node (lf 10671562903) (lf 31339772813337) (lf 15504007335) (lf 3408241)) (node (lf 14832607389) (lf 1745097) (lf 62129722695729) (lf 136349911810076)) (node (lf 15637881001) (lf 52232104534087) (lf 70926889492541) (lf 136355548954736)))) (node (node (node (lf 2617368583) (lf 1053944579064430763) (lf 132505178595529) (lf 3162371)) (node (lf 113810124955787) (lf 133602945179827) (lf 120410617757850) (lf 3178821)) (node (lf 14564139161) (lf 9150418326558640242840) (lf 1117020816129196200) (lf 3187075)) (node (lf 1253521) (lf 14564270279) (lf 134706483585203) (lf 128655075131446))) (node (node (lf 900803498022609030) (lf 15906349229) (lf 14698569875) (lf 3490065)) (node (lf 5570224147) (lf 4094107701) (lf 1135028616763637916) (lf 3391835)) (node (lf 50031738740763) (lf 1548349) (lf 62129722712109) (lf 100065222246416)) (node (lf 100617059377319) (lf 120410416455883) (lf 139104933028083) (lf 126457662455886))) (node (node (lf 13624270987) (lf 26941189365777) (lf 14564352151) (lf 3227941)) (node (lf 46732801187861) (lf 1396146674501828630) (lf 57731273482279) (lf 3309929)) (node (lf 8043618172539944263826) (lf 12685058205) (lf 1974503) (lf 128653061865496)) (node (lf 3825606697) (lf 14027432139) (lf 13872528070710125068344) (lf 2031736))) (node (node (lf 43431850270727) (lf 16174686353) (lf 136903761928345) (lf 3309875)) (node (lf 10671546515) (lf 66524279136281) (lf 66528037642343) (lf 3539313)) (node (lf 1288046537603203086) (lf 56630151028807) (lf 13577380161132188991536) (lf 113260301500446)) (node (lf 32438747504683) (lf 12322848423588720623630) (lf 14020102025498824769596) (lf 138555109113976)))) (node (node (node (lf 10134560903) (lf 1417261) (lf 941365585509941392) (lf 3260675)) (node (lf 6420178585566483398790) (lf 133603213631667) (lf 68725718556701) (lf 3342661)) (node (lf 17044376608779) (lf 1414163272303001626) (lf 1630362445917470794) (lf 3416479)) (node (lf 1482921) (lf 14027399305) (lf 1099011914909499570) (lf 138550679928886))) (node (node (lf 5033271307) (lf 26941189349415) (lf 5973385299) (lf 3522841)) (node (lf 82814444134824463330082835) (lf 12685058227) (lf 6375989279) (lf 3318163)) (node (lf 102814874558603) (lf 68723570860077) (lf 13429788193594314162220) (lf 1179664)) (node (lf 100617059360903) (lf 129207314800843) (lf 139104664576181) (lf 136353267253326))) (node (node (lf 7453250302387237781643) (lf 62125695688721) (lf 14497235094) (lf 3309863)) (node (lf 17044108140563) (lf 101717107957911) (lf 1612345848116068390) (lf 3441003)) (node (lf 33537051025421) (lf 16980091037) (lf 1925327) (lf 100066027552796)) (node (lf 11879653543) (lf 14832771277) (lf 136905641107641) (lf 133056342933606))) (node (node (lf 25840603750411) (lf 63225610018867) (lf 12765570287955625000986) (lf 3424567)) (node (lf 12282224791) (lf 101717107974297) (lf 66527500754985) (lf 3473779)) (node (lf 1288081172555022350) (lf 15503794375) (lf 16175177937) (lf 131951999451166)) (node (lf 58827026554891) (lf 14027448519) (lf 139104664527037) (lf 58827026554891))))) (node (node (node (node (lf 141838208024582) (lf 96218878664843) (lf 936862535504150670) (lf 139104597278908)) (node (lf 87420906365067) (lf 63225878470707) (lf 121510733439131) (lf 3391803)) (node (lf 48932092846103) (lf 136901614297257) (lf 136904835915977) (lf 3252619)) (node (lf 87421510402190) (lf 1035941177416278150) (lf 64329148555315) (lf 113261375242286))) (node (node (lf 13355901063) (lf 7315234829) (lf 63227623530515) (lf 3449251)) (node (lf 26939175854093) (lf 1089971177462849682) (lf 121510733389981) (lf 3359055)) (node (lf 32437539397643) (lf 103916399583387) (lf 15906726059) (lf 3408255)) (node (lf 56628003282983) (lf 1663051) (lf 66528306159669) (lf 128655343566906))) (node (node (lf 5033517067) (lf 97318524510375) (lf 14832804051) (lf 3408159)) (node (lf 14161207443) (lf 16443220149) (lf 194621209362531) (lf 3359079)) (node (lf 102815008776331) (lf 12685107373) (lf 139104396091565) (lf 136349106503696)) (node (lf 1035923583082487942) (lf 1053962173263995018) (lf 1135041812513849524) (lf 131956025983066))) (node (node (lf 774704907479523466) (lf 11879702697) (lf 66526426767385) (lf 3440943)) (node (lf 30238650327059) (lf 101167352037526) (lf 15638257831) (lf 3342701)) (node (lf 10478164998020038606860) (lf 12617973936) (lf 1080992568866095278) (lf 126454307012636)) (node (lf 11879653513) (lf 8707854109071898132620) (lf 1121530463204868280) (lf 136355146301546)))) (node (node (node (lf 9799024774) (lf 129205167055019) (lf 62127843434513) (lf 8658067577)) (node (lf 113809185431687) (lf 11289920813158069854226) (lf 990912328639266970) (lf 3522875)) (node (lf 10330573028832560971784) (lf 12416524441) (lf 132506789159081) (lf 3449251)) (node (lf 10537345169) (lf 5973352521) (lf 1666395090623021106) (lf 119858981978166))) (node (node (lf 13745036271623) (lf 15906218155) (lf 16309199059) (lf 3383707)) (node (lf 10035389090457605750792) (lf 3825639475) (lf 1135028616763703500) (lf 3539279)) (node (lf 50029859659795) (lf 103366643826842) (lf 1941613) (lf 3539327)) (node (lf 56628003266567) (lf 50033081278475) (lf 13724918087124272185396) (lf 138550948364346))) (node (node (lf 13624254603) (lf 11745452175) (lf 14564368533) (lf 3522847)) (node (lf 15944596496403) (lf 31339772698647) (lf 16242229475) (lf 3539303)) (node (lf 120409073868939) (lf 103916399599773) (lf 1135037413930401964) (lf 119856968712216)) (node (lf 3288670247) (lf 5167996941) (lf 70926621024313) (lf 1917034))) (node (node (lf 25839664226315) (lf 16174686381) (lf 14564270233) (lf 3244337)) (node (lf 10268893319) (lf 66524279136309) (lf 15503777959) (lf 3441009)) (node (lf 8117414155484147122316) (lf 1745101) (lf 70926084186161) (lf 138548935098396)) (node (lf 15637749897) (lf 52232104534031) (lf 68727329366077) (lf 138554572243056)))) (node (node (node (lf 4764852231) (lf 1053937981860438154) (lf 114912858284177) (lf 3187075)) (node (lf 96217938911367) (lf 102816485367955) (lf 1810525) (lf 3195205)) (node (lf 119309428007049) (lf 1531963) (lf 1117024664621220008) (lf 3219847)) (node (lf 86871888822416) (lf 15638012103) (lf 134156727894226) (lf 131953610063926))) (node (node (lf 900812294652502150) (lf 15906218125) (lf 16309182611) (lf 3522833)) (node (lf 3422773267) (lf 7852204085) (lf 1135028616360984732) (lf 3473755)) (node (lf 87421711769739) (lf 33539064504349) (lf 68726792478765) (lf 102264245534736)) (node (lf 100616656707719) (lf 113813212455051) (lf 136905641320661) (lf 128656685744206))) (node (node (lf 11476885643) (lf 62125695688749) (lf 14564253847) (lf 3309861)) (node (lf 954848893111279762) (lf 1396146674501730326) (lf 56631493189671) (lf 3342697)) (node (lf 8043618172539944263818) (lf 16980091061) (lf 1974479) (lf 131951596797976)) (node (lf 7046832169) (lf 14832738507) (lf 13872528070709319761976) (lf 2064508))) (node (node (lf 25840603766799) (lf 8855234388183685070992) (lf 1117012018828214424) (lf 3326259)) (node (lf 12282159251) (lf 66524279119897) (lf 62129454243913) (lf 3359091)) (node (lf 10551960965571011592206) (lf 56630151012359) (lf 13577380161132188794928) (lf 1294366)) (node (lf 58827026571307) (lf 12322848423588720590862) (lf 14020102025498287898684) (lf 58827026571307)))) (node (node (node (lf 10134610055) (lf 3288703019) (lf 1080978823360118928) (lf 3293443)) (node (lf 7600842263877932630150) (lf 133602945163411) (lf 68725718491165) (lf 3211591)) (node (lf 32437673631771) (lf 1414163272302936090) (lf 1630362445917470762) (lf 3473789)) (node (lf 1482925) (lf 15638143177) (lf 133605831098546) (lf 113262180548666))) (node (node (lf 1812062219) (lf 1360113478899417126) (lf 6241820755) (lf 3375389)) (node (lf 10134659219) (lf 12148170901) (lf 1576312102422429726) (lf 3342687)) (node (lf 120407060603019) (lf 68723570860061) (lf 139104396091627) (lf 126453501706256)) (node (lf 127005875364007) (lf 120410416439435) (lf 139104933028053) (lf 138552290541646))) (node (node (lf 15944059559947) (lf 62125695672337) (lf 14497136790) (lf 3244331)) (node (lf 30238247673875) (lf 101717107859607) (lf 1612345298024710182) (lf 3457387)) (node (lf 51131384569883) (lf 9298010295745849426076) (lf 1925295) (lf 102265050841116)) (node (lf 12416524455) (lf 15906513101) (lf 136904835801273) (lf 136354877866086))) (node (node (lf 43432789794827) (lf 32439150206995) (lf 12765570287955624935450) (lf 3473719)) (node (lf 12282159239) (lf 136901614297269) (lf 66528037642281) (lf 3506547)) (node (lf 10551960965571011592206) (lf 13490512007) (lf 16175177905) (lf 133051511095326)) (node (lf 58827831861259) (lf 13893198023) (lf 139104664395965) (lf 58827831861259))))) (node (node (node (node (lf 1138823) (lf 102815948431499) (lf 1712209) (lf 139104060407996)) (node (lf 96216999387275) (lf 63225610002451) (lf 121510733373595) (lf 3440955)) (node (lf 48932092846089) (lf 12416622745) (lf 136904835915945) (lf 3375481)) (node (lf 1302685) (lf 1646665) (lf 1666395641519816786) (lf 1425454))) (node (node (lf 13356032135) (lf 11879686315) (lf 63228026183699) (lf 3482023)) (node (lf 44531361898505) (lf 1089973376486105234) (lf 139103053766813) (lf 3408207)) (node (lf 50029725442059) (lf 102816351084699) (lf 15772442827) (lf 3441023)) (node (lf 56628540153895) (lf 50033081294923) (lf 68727329415253) (lf 131953878499386))) (node (node (lf 9597722763) (lf 11879702699) (lf 16443416787) (lf 3440927)) (node (lf 12013756563) (lf 9002857885867424759956) (lf 194621209395299) (lf 3408231)) (node (lf 120407194820747) (lf 12685107357) (lf 139104127393965) (lf 138548129792016)) (node (lf 1035927981128999046) (lf 1053962173398212746) (lf 1135043461982617780) (lf 136354072559706))) (node (node (lf 918820095555379338) (lf 11879702673) (lf 16711885013) (lf 3457327)) (node (lf 30238650327047) (lf 100617260679318) (lf 128108608413863) (lf 3285391)) (node (lf 14832345243) (lf 178126521466952) (lf 1974385) (lf 128653330300956)) (node (lf 15637815465) (lf 1695823) (lf 136904768684216) (lf 138554169589866)))) (node (node (node (lf 1105927) (lf 129205167022219) (lf 132505178595533) (lf 8658067569)) (node (lf 113810124972175) (lf 11289920815357093109778) (lf 120960977617050) (lf 3350935)) (node (lf 14563877015) (lf 16711622825) (lf 136904835670185) (lf 3473785)) (node (lf 1286297) (lf 7047159881) (lf 134706483716307) (lf 1490998))) (node (node (lf 40133852274697) (lf 12685025453) (lf 133605361361107) (lf 3244301)) (node (lf 7674638247921714299016) (lf 4094074931) (lf 995415378645057692) (lf 3162451)) (node (lf 32437673615371) (lf 103366643761306) (lf 68727060930667) (lf 83572547584016)) (node (lf 10847144907794660253702) (lf 58829174300683) (lf 13724936101522781667380) (lf 119860592590926))) (node (node (lf 10403045515) (lf 792729753094504590) (lf 16443482325) (lf 3178789)) (node (lf 29139004497941) (lf 30239992635415) (lf 16242262243) (lf 3178857)) (node (lf 6862900449933387776138) (lf 139100906021037) (lf 1135039063399170220) (lf 1245208)) (node (lf 3825541159) (lf 6241787981) (lf 13872528070710125199448) (lf 1966192))) (node (node (lf 43431850270731) (lf 11879653521) (lf 16711884953) (lf 3162419)) (node (lf 12282175639) (lf 31339772715033) (lf 1044962122311188646) (lf 3457393)) (node (lf 1302559) (lf 14228750536) (lf 70926084153393) (lf 100066161770526)) (node (lf 8560118009301034123400) (lf 52232104501263) (lf 14020102025498824900700) (lf 136355683172466)))) (node (node (node (lf 4764917767) (lf 1053944578930204810) (lf 132505178579089) (lf 3195139)) (node (lf 113810124955783) (lf 133603213615283) (lf 68725718605909) (lf 3227973)) (node (lf 1269787) (lf 32439015923739) (lf 1925227) (lf 3375485)) (node (lf 160532187676712) (lf 14564335817) (lf 134156727894194) (lf 133053121708086))) (node (node (lf 900812294652559497) (lf 8707709976289488486540) (lf 133605361344659) (lf 3490067)) (node (lf 5570256915) (lf 7852236853) (lf 6376087631) (lf 3490139)) (node (lf 102815008792731) (lf 68723570860085) (lf 68727060930637) (lf 113259361976336)) (node (lf 127005875314855) (lf 129207314784459) (lf 136905641320629) (lf 131955220676686))) (node (node (lf 13624369291) (lf 26941189333009) (lf 14161600663) (lf 3326245)) (node (lf 954862087250813074) (lf 1396146124410372118) (lf 1612345848116297798) (lf 3359083)) (node (lf 8043618171440365453450) (lf 12684992669) (lf 1974447) (lf 138548666662936)) (node (lf 7046897705) (lf 15906480331) (lf 136905641238745) (lf 128658296356966))) (node (node (lf 43432789811215) (lf 1466419) (lf 1794139) (lf 3359031)) (node (lf 100615985488007) (lf 66524279021593) (lf 62129454243881) (lf 3391859)) (node (lf 1288081172555055126) (lf 1468216364308684806) (lf 13577380161131920359472) (lf 126454441230366)) (node (lf 58827831877675) (lf 12322848423038629232654) (lf 14020088509751603462204) (lf 58827831877675)))) (node (node (node (lf 11208351879) (lf 4094009387) (lf 1080978823360086160) (lf 3326211)) (node (lf 7600842271574581174410) (lf 133603213598867) (lf 139103053766869) (lf 3342663)) (node (lf 50029859676187) (lf 1414162721943142426) (lf 1630362445917274154) (lf 3539325)) (node (lf 12081004712) (lf 14564270217) (lf 2007157) (lf 119859250413626))) (node (node (lf 5033287691) (lf 1360113478899417102) (lf 7852433491) (lf 3391773)) (node (lf 14161191059) (lf 16443154611) (lf 1859683) (lf 3514795)) (node (lf 120409073885339) (lf 68723570810909) (lf 139104127639757) (lf 128652524994576)) (node (lf 127005875298439) (lf 129207314768011) (lf 139104933028021) (lf 1785946))) (node (node (lf 24740957921293) (lf 62125695639569) (lf 14094483606) (lf 3309867)) (node (lf 17044108140551) (lf 100617327796375) (lf 15638257891) (lf 3539307)) (node (lf 10478020865789331144716) (lf 1548473) (lf 1892559) (lf 113260167282716)) (node (lf 11342766217) (lf 14027432077) (lf 136905574121688) (lf 138553901154406))) (node (node (lf 25840603750407) (lf 63225878454323) (lf 12765561280206010400794) (lf 3506487)) (node (lf 6715326495144419672198) (lf 12416639145) (lf 13282160193960348811304) (lf 3539315)) (node (lf 10671579287) (lf 15503843527) (lf 16175145137) (lf 136350046027806)) (node (lf 10994736874783114616842) (lf 113813078204559) (lf 139104127525053) (lf 10994736874783114616842))))) (node (node (node (node (lf 1204359) (lf 129205167038635) (lf 62127843434573) (lf 1056863)) (node (lf 113809185431691) (lf 63225878437907) (lf 120410684874907) (lf 3473723)) (node (lf 10330573028832560988180) (lf 16711622837) (lf 128108608430249) (lf 3408249)) (node (lf 1302681) (lf 5973286983) (lf 1666395641519816754) (lf 102266795671606))) (node (node (lf 7305658333200028598407) (lf 12684992683) (lf 1522266157712302098) (lf 3514795)) (node (lf 44533509398543) (lf 1089973376620322962) (lf 139103053717661) (lf 3457359)) (node (lf 50031738724379) (lf 846779546229620890) (lf 15772442795) (lf 3473791)) (node (lf 30239724199943) (lf 58829174317131) (lf 68727329415221) (lf 133053390143546))) (node (node (lf 10403029131) (lf 11879702695) (lf 14832836821) (lf 3473695)) (node (lf 14161240211) (lf 1499191) (lf 133606435250403) (lf 3424615)) (node (lf 120409073901723) (lf 16980091067) (lf 1135039063399415980) (lf 86871619387416)) (node (lf 1035927981531652230) (lf 1679437) (lf 2039929) (lf 138553095848026))) (node (node (lf 918828892453732493) (lf 16174686383) (lf 14564368537) (lf 3506479)) (node (lf 10268893331) (lf 1515577) (lf 15504007367) (lf 3375473)) (node (lf 121508719730843) (lf 1679561) (lf 70926084186217) (lf 131951865233436)) (node (lf 12416524425) (lf 52232238784587) (lf 2072701) (lf 133057014022256)))) (node (node (node (lf 1543626759) (lf 837765199746654346) (lf 114912858316945) (lf 8658034801)) (node (lf 96217938911371) (lf 102816619602099) (lf 120960977551514) (lf 3547567)) (node (lf 14563877013) (lf 16711622809) (lf 1080992019110232232) (lf 3539321)) (node (lf 1286289) (lf 14027399367) (lf 134706483716275) (lf 126456051843126))) (node (node (lf 92918464454791) (lf 15906250925) (lf 16309248211) (lf 3375377)) (node (lf 3422740499) (lf 7852171315) (lf 1135028616763703452) (lf 3359067)) (node (lf 50029859659787) (lf 102816283967642) (lf 62129722712141) (lf 86871082516496)) (node (lf 10847144912192706764806) (lf 12175256455500821782538) (lf 13724936103172250435636) (lf 1687630))) (node (node (lf 11476787339) (lf 1450033) (lf 14564352199) (lf 3195173)) (node (lf 46731190542357) (lf 1396146674501828646) (lf 1892455) (lf 3211625)) (node (lf 8043492070650799079562) (lf 139100906021021) (lf 1974507) (lf 126454038577176)) (node (lf 7046766631) (lf 7315628109) (lf 13872528070710125199416) (lf 1982578))) (node (node (lf 25839664226311) (lf 16174686377) (lf 136903762026649) (lf 3277107)) (node (lf 100615985488019) (lf 66524279136297) (lf 1908841) (lf 3482023)) (node (lf 17044242358287) (lf 1630279) (lf 13577380161132188991568) (lf 102265185058846)) (node (lf 1400875) (lf 12322848423588720623686) (lf 14020102025498824900668) (lf 138554706460786)))) (node (node (node (lf 9597689991) (lf 1053944579064422538) (lf 132505178546321) (lf 3227907)) (node (lf 113811198828687) (lf 102816619585683) (lf 68725718605853) (lf 3293509)) (node (lf 17044376608787) (lf 1414163272303001642) (lf 59930565173291) (lf 3391869)) (node (lf 1417385) (lf 15638077641) (lf 134156727763122) (lf 136351656640566))) (node (node (lf 1138699) (lf 1433647) (lf 1089990970819895442) (lf 3424537)) (node (lf 5570453523) (lf 12416622771) (lf 6376087583) (lf 3539291)) (node (lf 120407194837147) (lf 33539064438813) (lf 68727060930605) (lf 119856431841296)) (node (lf 127004935774343) (lf 120410282221707) (lf 139104664576213) (lf 133054732320846))) (node (node (lf 13624500363) (lf 62125695688745) (lf 14497235142) (lf 3211559)) (node (lf 1237015) (lf 101717107957927) (lf 1612345848116297766) (lf 3391851)) (node (lf 1286173) (lf 16980091053) (lf 1925351) (lf 86871887822876)) (node (lf 7046766601) (lf 13758980237) (lf 136905641238713) (lf 131956831289446))) (node (node (lf 43433863553039) (lf 32439284441139) (lf 12765570287955625001034) (lf 3408183)) (node (lf 10671546503) (lf 12416639157) (lf 66527500755017) (lf 3424627)) (node (lf 1288081172555055118) (lf 13893181639) (lf 16175177961) (lf 128653464518686)) (node (lf 58827831894059) (lf 14027448523) (lf 139104664527069) (lf 58827831894059)))) (node (node (node (lf 13355835527) (lf 4094042157) (lf 1728595) (lf 3350935)) (node (lf 7600842271574581174406) (lf 837769598330101906) (lf 121510733455517) (lf 3195211)) (node (lf 32437539397651) (lf 103916399648939) (lf 1630361895557480490) (lf 3359103)) (node (lf 1368103) (lf 15638012041) (lf 68727597867123) (lf 1523770))) (node (node (lf 2885902347) (lf 1360113478899384334) (lf 7852466261) (lf 3490077)) (node (lf 10403111059) (lf 12685090997) (lf 63229100089443) (lf 3162467)) (node (lf 102815008776339) (lf 68723570745373) (lf 139104127639725) (lf 131951059927056)) (node (lf 819750800968704134) (lf 981897982156300426) (lf 1135043461982863540) (lf 126458467762266))) (node (node (lf 9887797121271134789642) (lf 11216124826914660876304) (lf 1777753) (lf 3359023)) (node (lf 30238650343447) (lf 101167352135846) (lf 128108608643271) (lf 3178861)) (node (lf 10478164980977407000588) (lf 1548465) (lf 1892527) (lf 119857237147676)) (node (lf 15637749927) (lf 15906611405) (lf 136905574121656) (lf 131957099724906))) (node (node (lf 43432789794823) (lf 63225475784723) (lf 12765570287405265141786) (lf 3522871)) (node (lf 1253401) (lf 12416639129) (lf 13282196226605859799080) (lf 3309941)) (node (lf 10671579279) (lf 13893165191) (lf 1085497268139327664) (lf 138549069316126)) (node (lf 10994736881380184383498) (lf 13893197967) (lf 139104597410012) (lf 10994736881380184383498))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e123f9c42f08ad 0xdb23fac73904b2 0x1cc11e47f7872a 0x1fee39086c28ff3) (w 0x1b1c3fec70b0cc5 0x1f2427887d08fff 0x200e02780989003 0x1e7a384c70b0e11)) (q (w 0xe5423948058262 0x2026235836c900f 0x173232fc7210cbd 0x4c43d0480b89e2) (w 0x1c7c304480d8f7e 0x1c84382480f8c56 0x204e390871e9023 0x194a40ac7210d01))) (q (q (w 0xd940ca86970d72 0x206631286c8902f 0x76c170481b89b6 0x204e4098704903b) (w 0x1c142e7481f8c12 0x204640886749043 0x1fda411c42f0911 0x1c84373482587a2)) (q (w 0xdb238fc71f104f 0x166a414c40f0826 0x18a4325482b818a 0x18c635e86308c97) (w 0xcb2416c1a90475 0x20be11e811503de 0x1822418c65f0dcd 0x192431387298e52)))) (q (q (q (w 0x199437786469067 0x20de0988176906b 0x20e63eb81b50f25 0x20ee3de84b70ee5) (w 0x2a41ec1f70479 0x1c44336483f853a 0x19b60ca828b0c9a 0x1712420c0f90305)) (q (w 0x13ec2b848438582 0xe5422d484584ae 0x209c3614847871e 0x2126275845a8d87) (w 0x1802425c2b7053d 0x1792426c2270456 0x16c42cb484f88da 0xc16182819c90a3))) (q (q (w 0x1aa2353c6ef0d4d 0x214e33386a98d7a 0x1aba42ac6230cf1 0x189c34446af8e42) (w 0x216638c868290af 0x215c35a485b8c86 0x1c96392860890af 0xc2c182485d8c46)) (q (w 0x12841d8848e860b 0x119e233880890bf 0x1eba404c6250cc9 0x1e12430c00b0122) (w 0xb4a431c7af012e 0xeec02c486585ce 0x542433c7af0016 0x19d20a8c1530012))))) (q (q (q (q (w 0x204416941538e42 0xb4c313867c90d3 0x2154322486b8c92 0x15d431486f090db) (w 0x1994377872690df 0x21c611f86658c12 0xdb2439c6290cd1 0x1c6438b48758942)) (q (w 0x21e6313864890ef 0xb8243dc46d0bc1 0x9840ce487d8222 0x8fc313866690ff) (w 0x1a441b246278c92 0x65430f86548c93 0x19561dd848e8c3f 0xca2440c5b10bc1))) (q (q (w 0x220e1a18363044a 0x2a442c3470655 0x60a443c143027e 0x222e0a18889811e) (w 0x19da133c26706c5 0xb5418c888d90b2 0x22462d88594911f 0x1ac2449c7210d45)) (q (w 0x16c42ee48958e32 0x22663538646912f 0x182c3e8489b87e6 0x227e30787d0913b) (w 0x19e2313c62702e1 0xb9c2f047fd8ffa 0x228e0a880589143 0x1362452c3bb0911)))) (q (q (q (w 0x1b0c2ba48a789e2 0x22a625f87768d87 0x12fc3e5477b8ef6 0x1ef2456c7cf1157) (w 0x5e2457c761023a 0x1d8a458c23f106a 0x22ce3d087750236 0x1f3245ac83302f1)) (q (w 0xa3c194489f913e 0x189437648b78682 0x1f4c24b87bc8ddb 0x167c2e848b98ec2) (w 0x1b5639086d49177 0xcec45ec1f70635 0x65c0cd8310917f 0x230e195879e9183))) (q (q (w 0x23161d1841f0921 0x1bda463c8310ae1 0x232634286f78e16 0x1c8437948cb8b0e) (w 0x1c8631486fc8de7 0x9a466c1db0381 0x6a43df48cf86fe 0x1bcc37348d18f16)) (q (w 0x2356214836c91a7 0x1bd446bc7190ced 0x236e13a832891b3 0x237615b82bf0655) (w 0xb3a383c8770e0d 0x90246fc2410ffa 0x7dc46f48e18ffa 0x12d43de48e38506)))))) (q (q (q (q (q (w 0x1c4430848e58f5e 0x654001864d11cf 0x23ae0f981f911d3 0x1bd2476c59f0ef9) (w 0x204416748ef8e32 0x23c637987049023 0x1d32479c1f70481 0xb5247ac18705e2)) (q (w 0x1b1247bc58711b2 0x1f4247cc6f50e32 0x23b43bf48f591ea 0x184c308800291db) (w 0x184e42c86c48c23 0x162247dc8770dd1 0x50400548fd8b3e 0x240638c866091ff))) (q (q (w 0x5a425949038d06 0x241e22184b2920b 0x70446783990069 0x24261ad83628383) (w 0xb4a485c1470919 0x10441b6490d8352 0x2446141831c921f 0x1a2a489c1a90481)) (q (w 0x35c0c146298c52 0x24560d484da8d17 0x19ea48bc8150e29 0xcbc3cf49198c4a) (w 0x9d448ec2831237 0x248607b800a923f 0x248e16788d90b11 0x161a492c4f10ba5)))) (q (q (q (w 0x209c35149278b3a 0x1ebc25c87728d47 0xee641d83b9104f 0x233a494c59d0bfd) (w 0x15c2467c1d903c6 0x2234167492b9002 0x21d624e8874925b 0x231c11e492f8912)) (q (w 0x231e30387850fea 0x238a498c4490b81 0xaf430148e38352 0x1bd648086f49267) (w 0x24a62c2852b1251 0x123249ac59d0c05 0x1bbc36d49378292 0x1b2249dc6871273))) (q (q (w 0x184c48849199232 0xa0c18c493d89b6 0x25060fb851c927f 0x14744a1c93b0635) (w 0x251e38c86d6928b 0x24ec28d49498cee 0xbf41b1493b8636 0xcc4341831a9297)) (q (w 0x18a418b494d8c42 0x20c6418823c929f 0x8f4480c9010dad 0x25443049518a3e) (w 0x1e7a4a9c8e507ca 0x11343024955827e 0x1ab638886ac92af 0x180a4acc59f0f75))))) (q (q (q (q (w 0x181c492495b868e 0x257629685f2924b 0x136a4afc27505c1 0x1b5c363851f07d2) (w 0x198433186210c46 0xfa625f81f70482 0x15ca36bc42f0921 0x1c2c36349618a5a)) (q (w 0x207640e81c28d8f 0x258e010802508b9 0x11644b2c44706d9 0x100a4b3c3d9108e) (w 0x162a4b4c01d004a 0xb5425f867f0e42 0x25ae012845a8e43 0x11624b6c6f50b15))) (q (q (w 0x5040c1496f8722 0x135c28b85708283 0xdfc22e45178476 0xb4c3fe823a92e3) (w 0x235e46b86b08ffb 0x16224b9c27505c9 0x25d62cf85d111e2 0x17742f282c10b85)) (q (w 0x8ec268851a92ef 0x1b9c33086db0ae2 0x1a1c31586210c4a 0x14b418d86810d06) (w 0x18860fb86070676 0x1462340c275065d 0x246416946839252 0x16742ee492989b2)))) (q (q (q (w 0x15c42f684ef12f3 0x25ee30386e70e2a 0x1b9c33186c90a2d 0x19ec31586230c4a) (w 0x13c416986750cf2 0x145e0d4860705e2 0x17742f081e90a1d 0x18961de84908c47)) (q (w 0x19a2315c9390a39 0x2074172466990de 0x1b2622184568ceb 0xd9400188e70d21) (w 0x32c016802b0d23 0x41e0838109019e 0x4262af855b0991 0x21be13b828111d1))) (q (q (w 0x13c40d486c309ad 0x17ec16185c48d87 0x1b0e30386c291cf 0xb924bec1f71275) (w 0x13bc2ef497f8532 0x260e14c832e9303 0x17fa4c2c3430659 0x125c2f949878892)) (q (w 0x12c24c4c6070a5a 0x1162257c4af06d6 0xed424744b1885e 0x11342c9498b8942) (w 0x143423485dc931b 0x17740f485e0931f 0x25be4b7845c9323 0x1e063c080730e61))))))) (q (q (q (q (q (q (w 0x264e1ec83e10159 0x265624883d30919 0x190a4cbc2990b35 0x216c0bb49998e32) (w 0x182440985d09337 0x1c8a4cec59f1027 0x182423b899f912a 0xe941d586909343)) (q (w 0x122402a83c0874b 0x21b40bc43ab891a 0x16442e049a385a2 0xf7c2a549a5857a) (w 0x269e0a3832a8a97 0x26a628f83150b15 0x5d24d5c52d0a31 0x266435849ad8262))) (q (q (w 0xea408e847a8d63 0x1b6c37786b29333 0xaf416183288db7 0x26be08d81748ddf) (w 0x16524d8c37d08b9 0x217433c49b38532 0x20cc0ba467985a2 0x26d6106898290bb)) (q (w 0x18224dbc1d90385 0x1c6439149b98e46 0x17b438bc6090e2e 0x1a6634c83648e47) (w 0x60a4ddc7150bdd 0x14242ef49bd8122 0x270601881ec937f 0xc744e1c6290e55)))) (q (q (q (w 0x245c2f949c58c12 0x19fe347867e938f 0x8e22b802308b1 0x2726011838308ad) (w 0x202a4e5c3030bc9 0x840e149cd903e 0x174a4e7c2df05c2 0x1c7c30449d1903e)) (q (w 0x274e27884d48e3f 0xb824eac2fd05bd 0x1a541b249d78186 0x276618082e28d2b) (w 0xb824edc5b10bfd 0x4c418e49dd8bb2 0x27860ef850e93bf 0x4c423d49e385c6))) (q (q (w 0x1a5e34b836493cb 0x164a4f3c3b50911 0xaf42e249e9897a 0x13fa4f5c5930b36) (w 0x27b626a84db039e 0x122235ac6bd0d69 0x52c24849ef888e 0xc644e1860893e3)) (q (w 0x27ce19883629387 0x49c304899f08f1 0x27d60f48362933f 0x22d21bec37d08ad) (w 0x1d40bb49f780ea 0x27ee1b783f293f3 0x226e03a889b02ed 0x20ea4fec3010bc1))))) (q (q (q (q (w 0x1134473495392a6 0x202e307880a91cf 0x21124d6c4b71359 0x23d441348458c1e) (w 0x226e25c889a93ff 0xa30dc61b0005 0x1854001461d8c3a 0x185e30b80028c2b)) (q (w 0x2e2001c6190005 0x19340ca40b98c6a 0x18d632781948c33 0x652326c6510329) (w 0x1a4c1b241958ca6 0x12ee35d84ba86cb 0x1822327c72b0c11 0x1c6431e46098e4e))) (q (q (w 0x18de38586368c7b 0x2e231fc6bd0c7d 0x1a3c31940b98d7a 0x18e634786388c67) (w 0x1afa320c68f0c81 0x1c4c34f46518e22 0x185638986148ca7 0xd9231ac7130c69)) (q (w 0x1c0c30b43658e26 0x1936381864c8c2f 0xa347c7030d29 0x1ae430d40038dca) (w 0x1a4e35c86968c37 0x1872339c68d0ce5 0x11144d2461d8d1a 0x1a5616c884a8d1b)))) (q (q (q (w 0x26e234bc0c108b1 0xea44d0469f912a 0xe2e1c588168d73 0x1aee27b84f9102d) (w 0x19d235ec0530425 0x53a35fc0070186 0x84a372c32b00a6 0x1c0e197832b044e)) (q (w 0x100a385c009018e 0x1c7c2b9471186de 0x1c6622882e08e27 0x2632393c61b0ce1) (w 0x11142cd472b8886 0x22640bb498d8b2a 0x180c11885489343 0x280624b8998934b))) (q (q (w 0x84a4f4c41f13d1 0xcbc1a18a03809e 0x23ec2f74a058656 0x266e4cd831a91f7) (w 0x9d4503c41f0b2d 0x102c4d083f09413 0x3bc17049a180ea 0xd1c3024a0b8536)) (q (w 0x27ce17389f2941b 0x262389c52d0e25 0x76416f4a0f809a 0x284e1c0845c9423) (w 0x2856038837307e5 0x6721d2c4250749 0x285e1838425861a 0x116a50cc6a707e9)))))) (q (q (q (q (q (w 0x16742c24a1b81ae 0x287e34986d0943b 0x288629b8535102d 0x15ba47fc14511fd) (w 0x26942ff4a238e3e 0x289620f8458934b 0x289e173859d0bc1 0x1afa514c3010bc9)) (q (w 0xb0c2e046bf8192 0x28b61a0832c9457 0x28ac3024a2f8546 0x107c22b4a2b8bfe) (w 0x28ce1ac86049463 0xdb251ac3a908ed 0x1b8a51bc4a70952 0x111c4c346e38c3e))) (q (q (w 0x14b42f649879456 0x115c06184369473 0x3a422d4a3b88b6 0x174c15985ac947b) (w 0x28fe21585928567 0x16dc51f4a418892 0xace15985cc947f 0x1172521c5b90b29)) (q (w 0x284a522c38101d6 0xdbc22d4a1381f6 0x29261bc8456948f 0x123a525c59f1471) (w 0x1652526c14b077a 0xd1c1964a4f8b3a 0x294e1c0845a94a3 0xcba52ac2b90545)))) (q (q (q (w 0x9d41684a57945e 0x83409c832c94b3 0x297606282e094b7 0x1af252fc0c90e15) (w 0xcb2530c32b044a 0x15ba531c343040e 0x28ea29ac4070a6a 0x1622532c369071e)) (q (w 0xa6416f4a67883e 0x293e25e8a4e94d3 0x127e251849f06d9 0x7f2251c59d0bbd) (w 0xd8a535c64d0cb6 0xe8c3414a6d8602 0x1a0e246848f083e 0xb9417182b70549))) (q (q (w 0x29c607a81bd14df 0x27ea539c96b05c9 0x27ee0c1845b00d2 0x29d6234846506d9) (w 0xdb253bc053041d 0x25da237c47108de 0xf643fb4471889a 0x170c2f047f7888e)) (q (w 0x29ee18785e494f3 0x840ed82db037d 0x177a16dc45b09da 0x179253ec5bd05f6) (w 0xd3430242db85b6 0xc8c2944a7f8a7e 0xed44c5853d0c0a 0xcb406282a29503))))) (q (q (q (q (w 0x155c2654a838652 0x2a1e2348874950b 0x2a2639286f70b09 0x2172545c2c30b85) (w 0x14144e54a8d822a 0x2a4618685e4951f 0x2a4e28781990b85 0x16521d2c4210749)) (q (w 0x10d42cd442193ba 0x2a5643a89da93bb 0x67254bc52b0c01 0x37c0ba4a9986ae) (w 0xf7c1ea84889537 0x2a7e25089da953b 0x2a862178a9d14e9 0xcaa551c3d906d9))) (q (q (w 0x2a8454f4aa58532 0xd3c2564a9f94ea 0x2a862d889db0c02 0x15d2553c5430c01) (w 0x12f42944aa98e3e 0x2ab61a183629557 0x3f2557c299139d 0x7942874ab1800a)) (q (w 0xda42dd86229567 0x142428081c2956b 0x2ae629f8600956f 0x2aee1b483771475) (w 0x17c255ec0f90325 0xd9434d4abf8b3e 0x2b0e1b484ac9583 0x13e627c81a509ad)))) (q (q (q (w 0xd8c277824f0ae1 0xf4c4b24ac58bbe 0x10cc0798458958f 0x2b2e2d985929593) (w 0x20744bf4acd8856 0x1034487481d8532 0x243e15c829e881b 0xa22567c6b102f5)) (q (w 0x1a4c37f42898cde 0x2b4622084368cdf 0x26c2569c3d50c09 0x28aa4d8c0c7017e) (w 0xdb256ac36b0a82 0x278c2ef4ad787b6 0x278e4c8830308a2 0x28f256cc36b0a91))) (q (q (w 0x215c18d4a3d88ce 0x2b6e13a82de90af 0x180256ec5bd0bc1 0x16f42ef4adf87be) (w 0x9bc50b819d15c3 0x1fdc2ee4ae384d6 0x37c4d14ae58bfe 0x2ba62dc860295cf)) (q (w 0xc6a575c5b90c01 0x8bc3004aed8c52 0x2bc6127836295df 0x170a031c04500c5) (w 0x2bd62ef8af38892 0x11e257bc2c30bbd 0x30c0054af9824e 0x124257ec02115f7)))))))) (q (q (q (q (q (q (q (w 0xff6218845d07fa 0xcba57fc33b0be5 0x3c40c14b01841a 0x4ac097861a9607) (w 0x4be14a83288257 0xcaa159c66f0565 0x16d42ca466f853a 0x27a44d54b05852a)) (q (w 0xcb4062832893d3 0x2c2609388be960f 0x2c2e08e84b702ed 0x1e12586c04d0015) (w 0x15744134b0f8ac2 0x25ce4b9878c9623 0xd608981e70069 0x25ca089c2e50f19))) (q (q (w 0x1bcc11f858b0352 0x25ce37886e710e6 0x100a4bec33b12f9 0x2c4e1bf89710036) (w 0xcec45f891712b9 0x180c37b8a1c922f 0x100a50ec3310db2 0x123258ac37f0116)) (q (w 0x67c11f4b1790ea 0x6a443489249633 0x15742b087c90f0a 0x2a434c2f1104e) (w 0x1a0a58dc0f301f6 0x135a58ec94711de 0x283a58fc6d90d8e 0x12443fb84031626)))) (q (q (q (w 0x283e22b85610912 0x188a238c4710bb9 0x1612549c9771526 0x16742f148f991f2) (w 0x2c664398b189643 0xa8a591c559104d 0x1a042c54b25857a 0x2ca62958572964f)) (q (w 0xb9c2c288d905a5 0x23662ee85e50b3a 0x2bf622b8afd08b5 0x1164595c4470919) (w 0x136a596c0c1018a 0x52400549199232 0x1d8448b879f0296 0x1f4c08a8493093e))) (q (q (w 0xfec49784910912 0x181c22e897106ee 0x1e142a987cd1076 0x209c2ac87cb0ac2) (w 0x2c4c3fb8022965f 0x121405f814b0016 0x2cc6597883b104e 0x21a63e888690e99)) (q (w 0x1e3422f8a7508ce 0xeec1fd8b1b08ae 0x1f3441d89950922 0x2cbc06b88270aa6) (w 0x2cce043800a87f7 0x1fdc50784031626 0x2cbc05f882708a6 0x283e1fd883b090a))))) (q (q (q (q (w 0x21d43b089170fa5 0x283c22b8377093e 0x181c2498b310f3e 0x1e142a987cd1076) (w 0x209c2ac87cb0ac2 0x21a248bc3fb022a 0x8c075845f14ea 0x2c6c00583b10f1a)) (q (w 0x2fc48b88a50912 0x1f3459780d707f6 0xfee41d88270aa6 0x14ac29689870fa5) (w 0x202c478858490d3 0x1fd44b9857091e3 0x100c4b48b1500d2 0x180c118854907b6))) (q (q (w 0x16742cf87d31456 0x1f44400886911e2 0x1f3c214841f0c0e 0x1594228844f08be) (w 0x1f2c2b08785090e 0xfec2178559115a 0x209c2ae87c91076 0x177c15f842491e3)) (q (w 0x1fd44b9857109de 0x100c4b48b1500d2 0x180c29583db0a8a 0x1f3c20f86070bfe) (w 0x1e142438451089e 0x10bc2ac88ad0ac2 0x15743e4883b07f6 0x10964788a75104e)))) (q (q (q (w 0x33c06c827f0171 0x1d84347864d0c2e 0x1e7c1d7813d0d42 0x146c0fb81f903e6) (w 0x107c23a83e50a32 0x1e1408a87730f9e 0x156445687cb0ac2 0x1f2441d83fb085e)) (q (w 0x24e437d88270aba 0x22f43cf40b98df2 0x14ac3028331068e 0x45427a84f30172) (w 0x15843c2855d0f92 0x18a441385590f96 0xb8c3c640cf8dfa 0x33c26b819f0352))) (q (q (w 0x17642c286f91032 0x1f3c20f84250b3a 0x22b42b0878508a2 0x20ec1fd842f0ab2) (w 0x34413855d0f92 0x11b43a68a75078e 0x8e428d40cf91e2 0x206449c857109ae)) (q (w 0x44a09ec6070dda 0x15743e4819f0352 0x8e641385610f0a 0x15bc3fa84051629) (w 0x135c3fd86e70ae2 0x1be42c582750472 0x1f3c20f8607027a 0x22b43e585610f0a)))))) (q (q (q (q (q (w 0x20ec1fd842f0ab2 0x1096413855d0f92 0x7cc28d89010475 0x8e434c861f04a6) (w 0x161413a82af0b4a 0x13d427980b90b16 0x33c3e9852d084a 0x29d423683c70e9a)) (q (w 0x1f3c20f800d11e2 0x15843c2848708a2 0x10bc2ac88ad0f96 0x15743e4883b07f6) (w 0x253430240b9904e 0x188411e87d30cc2 0x103c39c87f500e6 0xe540fb836d07b6))) (q (q (w 0x4ec201879f0ec2 0x2e4005804d0296 0x15643e487850f96 0x1dcc413855d0ac2) (w 0x45422784290862 0x2e641d83fb090e 0x123a067c8730479 0x8fa212c83b0772)) (q (w 0xffc24746698cd2 0xffe05c883b104e 0x9c28c819f163d 0x2c1ce880110d2) (w 0xec41dd836d14ea 0x22b41ff848f0746 0x10943e58b110f92 0x10bc21888270172)))) (q (q (q (w 0x1144227883b0852 0x154c3e640b987f6 0x2e641380b907ff 0x10964b081f71061) (w 0x1a862ce86010fa5 0x16144b083310a56 0x23bc373831b0a36 0x198432f8859128e)) (q (w 0x107c30381f7047a 0x20ec1fd842f0f9e 0x20c646c87d08ff7 0x2c6c3c681a90d86) (w 0x1cc3fd879f0296 0xe5c20987390fea 0x10bc3e7841f080a 0x1e143b9883b07f6))) (q (q (w 0xddc22d80d7022a 0x6c58646c3904e 0x116c36188698806 0xfec218882706ee) (w 0x115443446c39076 0x20ec1fd8431104e 0x24ec50e87d290d3 0x14ac0fb897d0a36)) (q (w 0x4ec1f1879f0ec2 0xdfc00580470296 0x10c420f886908b6 0xdb408a87850f9e) (w 0x1f2c21788ad0d86 0x1f342ae87c90ab2 0x209c2b0848f0aa6 0x20ec1fd84290172))))) (q (q (q (q (w 0x1e340d48626808f 0x1fec3cf814b1636 0x1ce43fa80d700e6 0x10141fc840f08b6) (w 0x22b4361836d008e 0x1f243c287cb022a 0x15842ac848f0f9a 0x1dcc41385530aba)) (q (w 0x20ec1fd8429085e 0xfdc41340478172 0x26ac3e943f7808e 0x1b144a38b1d07f3) (w 0x1e1445681a909ae 0x158427787cd0f92 0xfdc1d085530aba 0x116c58d80190f1a))) (q (q (w 0x1f2c1b6800b06ee 0xee41d883bb090e 0x209c05c80470746 0x10bc3e784290862) (w 0x1e7a023c83b07f6 0x15843c281f714ae 0x120c2178431104e 0x7bc41d83fb008e)) (q (w 0x200453a85dc8173 0x161426b859d09de 0x198433188ef0d8e 0xddc20180691226) (w 0x1f3c20f885f10ea 0x154c3e68483085e 0x1f242b087850352 0x11c24088270aba)))) (q (q (q (w 0x1c421dcc83b07f6 0x1b1c12084db00d2 0x146c36e86d910e6 0x2e41dc87d30a5a) (w 0x6a42a987cd058e 0x15743e485610f0a 0xfec0238481104e 0x15643e543b99076)) (q (w 0xee641383b907ef 0x13bc4008a751451 0x20ec1fd848310be 0x189e3e68827008e) (w 0x7bc0fb82751235 0x23bc12086c38b16 0x135c36586c510e6 0x11c24187cf083e))) (q (q (w 0x10bc59188ad0f96 0x1c463e4883b07f6 0xcbc3fa883d0f3d 0x8e458d804f010e) (w 0x21cc477858b04ea 0x1f3c20f86cb0d8a 0x22b43e580470906 0x20ec1fd842f1646)) (q (w 0x154c3e680690f92 0x8e641385610f0a 0x7bc0fb8a510f3d 0xfec59187cb0906) (w 0x2cca3fdc0471076 0xfec21888270116 0x3440af408b9076 0x187c31e80410072))))))) (q (q (q (q (q (q (w 0x14c433083af06ca 0x231c11e89510792 0x194c3fd808b0fea 0x13541ba869b0d3a) (w 0x1c440d181ab0472 0x1a43e687850c4e 0x1d8420185530ac2 0x21d4252838506ee)) (q (w 0x1f2c249847507ca 0x2c8c45683b90f1a 0x209c2ae87c9085e 0x20ec1fd80470902) (w 0x1be4593879e81a3 0x231c09e81ef03ee 0x11c24187cf083e 0x10bc59188ad0f96))) (q (q (w 0x1e143e4883b07f6 0x278a045c08b00d2 0x25a40e181990b86 0x11c4228846913b2) (w 0x10a404584ef1002 0x10bc45683b90f1a 0x1f4c29685650f92 0x157459187cb01a2)) (q (w 0x20ec0238481104e 0x22e41383ff07f6 0x14b4525813d0e35 0x2a4c3e687d11002) (w 0x100c1bb844f0aa6 0x10a430387850116 0x22b43e584930f9e 0x15743e4842f1646)))) (q (q (q (w 0xfec0238481104e 0x158406887d31076 0xc0405c408b904e 0x161437e8873047a) (w 0x20042f285dd0b3a 0x1f3c20f86070aea 0x1fd41cb87f7080a 0x1e1403984110f9a)) (q (w 0x22b43e584130e72 0x15743e4842f0ab2 0x11c04583d906da 0x1dcc41d83fb0852) (w 0x1b0c11e40b9904e 0x1bc437388730de6 0x1f243e588ad0172 0x1fd4039855d0ab2))) (q (q (w 0x10bc3e7841f0f0a 0x1ce420887cd0906 0x11c1ec836d0826 0x22c41d83fb0852) (w 0x209c2b08773104e 0x22e1e88418808f 0x50205ccb2b06d9 0xcec3e940d181e2)) (q (w 0x239424f88750ec2 0x5060c28760827b 0x57e472813d091d 0x8e624783e100b1) (w 0x25c41b2cad108b5 0x304005438586fe 0x123c2218aa2875f 0xaf414f43b98922))))) (q (q (q (q (w 0x20aa1fdc59b0b26 0x61402344118866 0x11c61c883828827 0x10c4313c45d08b2) (w 0x23c04981810016 0x1584472855f008e 0x23d440089288c7b 0x67c0e281db0bca)) (q (w 0x1c242e741c5808e 0x18042ba859d0dd6 0x15243e888f51002 0xd7c1b082610bca) (w 0x62425987390816 0x157c0238607030a 0x15543e687af0ab6 0x1f3a329c24f0ac2))) (q (q (w 0xb4413a859b123a 0x714329824c8d87 0xe4c248848d00ae 0x1154229836706d2) (w 0x157c3e4836f0706 0x1e3406b85550f9a 0x2c0a2818301f2 0x11c31e88e501a2)) (q (w 0x93c12641c58ac2 0x1ce4205819f0aea 0x27fc2f284ef0312 0x1ba416a82d105ce) (w 0x247c2c588ef0cee 0x15543e687af0c0e 0x60c07c878d01ae 0x1f2c25f80470c7a)))) (q (q (q (w 0x15842af87c90ab6 0xb444f983168ca7 0x162c37e867f0c52 0x914104879f0506) (w 0x107c25f865303de 0x1f243f984570f9e 0x35c2ad87cb0abe 0x5140c180f90f1a)) (q (w 0x18f447280d10016 0x7160e28561008e 0x2494387867f0d85 0x15c53a87d111ea) (w 0x117c2288491132a 0x35c07c878d038a 0x42400581450306 0x15543e6855f0f92))) (q (q (w 0x1584472863d01a2 0x10bc2cd41c5808e 0xa0c361c7cf0ca7 0xaf42cd471184ea) (w 0x1f4a38dc42f0b26 0x1be42de86ed12c2 0x1674224858708e6 0x112c06947fb8c0e)) (q (w 0x11641bd87fb058a 0x1fee02380f708ba 0xc640fd821d11d1 0x162c37e8629063a) (w 0xa9c25f87fb083e 0x674154871b0f9e 0xd7c130826306c2 0x67c0d2824d049e)))))) (q (q (q (q (q (w 0x1f2416882cf01b6 0x3442ad87cb0abe 0x61c3a682c7001a 0x1c440c487390816) (w 0x1e7c08a81370212 0x71407b8183028e 0x1ebc02388e50c7a 0x6962aa87cd0ac2)) (q (w 0x1174301837b10e9 0x162c2c3841f0b3a 0xa7c2cd41fb897e 0x26aa10ec42f0e36) (w 0x1bb449c857307ce 0xcec29683190d0e 0xd7c30242a78c0e 0x24bc43a83c1153a))) (q (q (w 0xdec12782a70fa6 0x1ebc4b1845d049a 0x45400285550f9a 0x1e7c38881370ec2) (w 0xb1c10e87cf097e 0x71407b8183028e 0x2394023863d01a2 0x1f242ad87cb0212)) (q (w 0x672153c5610abe 0x180c13082630b7a 0xcc419d87d306c6 0x69418c82e713fe) (w 0x162c37e867f0c52 0x12fc153841f0906 0xb1c388821d0f9e 0x1f2c2af87c90212)))) (q (q (q (w 0x1e7c08a80d10ab6 0x60c09b8761028e 0x239431e81c501ee 0x9320d2c0470ac2) (w 0x1e340dc82e306c2 0x18f40e280f7034a 0x44423941a5808e 0x116422485d906f6)) (q (w 0xa94217859308ba 0x11c07b82e505c6 0x7ec29687d2854f 0x1a1449c86f70a36) (w 0x1f3c18e84bf0d0e 0xa9c3c6821d0e22 0x92410a819b044e 0x51c3cf81a503de))) (q (q (w 0x1407b8183022a 0x1f2c31e80d1038a 0x156c47287c90f9a 0x1584084855f0aaa) (w 0x82452b41a5808e 0x7ee1af832c838b 0xf9e47288ff008d 0x22ea05cc9950171)) (q (w 0x18f630387d113fe 0xb9417182b7054d 0x12fc48c82d48e23 0x209e481831a8ff7) (w 0x1f32415c1f70f95 0x110422d483b9002 0x1e7a42fc37f12e2 0x24b418c48699056))))) (q (q (q (q (w 0x9d41418112915b 0x22ee2ab87c88227 0x1e1432f823f0352 0x102c59448bd834a) (w 0x153c26587cd0a52 0x1b9c463c6070aae 0x22f636b87af117a 0x8f4478c903062d)) (q (w 0x22f43e581f71207 0x1f3c48f81a50f0a 0x8fa45ec3310dae 0x1f343e487f50352) (w 0x6943c2854f0aae 0x246628785de922f 0x24f248dc37906d9 0x24760d481f7097e))) (q (q (w 0x6640ed82a505c1 0x201a494ca6f0386 0x17fc4ed859110fa 0x103c3fa86210fa6) (w 0x1fdc423836d07b6 0x117422d84030856 0x1e14023817d022a 0x2b7c301440f834a)) (q (w 0x13640cf82e306ba 0x113c2c886231002 0x133c3e6804702fa 0x202c3e8487d86de) (w 0x117c2ce85b1125b 0xdb443e84590b26 0x1f34023817d147e 0x24ee19d898890fb)))) (q (q (q (w 0x1f34207837710f9 0x206426785150992 0xc7434287090d0e 0x6943c281f704ea) (w 0x1c5449d87d3022a 0x19d413a831d102a 0x1ef402a81151252 0x133c3e681330ec2)) (q (w 0x50c3cf878503ee 0x6940be88ff0016 0x6243fa440f808e 0x24ee0d2804710fb) (w 0x1f4447a88010b9d 0x181c2ca859d0b62 0x1f3c31087d3008e 0x1c2418e82751222))) (q (q (w 0x8ec330866310b2 0x1324207878d0352 0x1e1408a851503ee 0x50c3cf81330ec2) (w 0x24ec02381a50016 0x4ce1fb84cf0f9a 0x2c2424b833b138d 0x68c474440f8c0e)) (q (w 0x154c09949118356 0x1f3a099c55d0f92 0x2474264893d8b36 0x6943c287c90a2a) (w 0x19d408a878d07ee 0x5f422e836f034a 0x255406280c7008e 0x4ce02381331362))))))))) (q (q (q (q (q (q (q (q (w 0x180c30083df0959 0x25362ca8321123b 0x254618d88c90b09 0x16123cac7870f2a) (w 0xc6c3d38955897e 0x2326464858892e7 0x1e8c3f082830632 0xc341b1497d8f22)) (q (w 0x1cca0e0c1c1119e 0x16744a848cf84b2 0x254630285ff0662 0x24ec02386210281) (w 0x2542310c1a50f0a 0x100c25f884715ae 0x10bc24384830f9e 0x18843e9841302aa))) (q (q (w 0x1408a879f03ee 0x25c420f885f000e 0x1f2c0d2878506fe 0x1f242a987cd0ab2) (w 0x4cc023817d0aba 0xf0c1e98a0c8827 0x15c4202852b0806 0x202c38686ed0aea)) (q (w 0x16742d887d11002 0x24ec3e48607129a 0x18860238135028e 0x29406582e70215) (w 0x167411f88eb0bbe 0x13bc27a84d1067a 0x146428e89890bda 0x24e438a85730ae2)))) (q (q (q (w 0x11cc43986390dda 0xd9c35b86b30d5e 0x181c1d183c308fa 0x702052c52d08be) (w 0xcc42ce85950532 0x1ba443b89890bda 0x100c202880712c2 0x6243a68739014a)) (q (w 0x1f4c45c852d030e 0x10dc3de87610c42 0x24ec2098147026a 0x1f2c26487cd0f92) (w 0x1e142ac85530aba 0x25c422d841f08be 0x1c006837f10be 0x4540be8133000a))) (q (q (w 0x2960d280470c0e 0x8ec16a81ef0d01 0x1e7c4bd865f02a6 0x14b428b840f0fa2) (w 0x6a449d85590f96 0x1d34085c1a50f0a 0x3e407484510f1a 0x294023818301ae)) (q (w 0x22e43de87610fa6 0x1f4428b83f68267 0x7060d287851276 0x25841d984050805) (w 0x42c3e5845314ea 0x70449d86070ab2 0x3e43c680e90e9a 0x42e05280d7008e))))) (q (q (q (q (w 0x101422983a30805 0x12fc4b0897b1356 0x42a207c6070a5a 0x42e3b0867b0dda) (w 0x8ec11f806f11d5 0x251c373840e8827 0x1f2c20986610cbe 0x6a449d82850ab2)) (q (w 0x1d340e081a50f0a 0x11c07c878d01d2 0x13242cd41c181ae 0x1ce40e087cf0ab2) (w 0xbb417482750312 0x6a408582d305aa 0x3dc005878d0e9a 0x35c07880f901d2))) (q (q (w 0x6943c284cf008e 0x22e409981830f7a 0x42e3e980a5008e 0x4ce0528183008d) (w 0x13bc2ce88fb0ae1 0x12420e0c5e50bc2 0xcfc29b81c108a2 0xeec17682e90c3e)) (q (w 0x3a407b800b0e9a 0xb9c47a813301e2 0x1f4c49d80a50c0e 0x11c0b684750976) (w 0xf84259413387ca 0x123c24888670852 0x2c3fe83bb03de 0x60c06880d701ee)))) (q (q (q (w 0xf9402381a90266 0x24ec0d28785014a 0x1e340c2810b0ec2 0x42e02380a51082) (w 0x135a099cac106e9 0xeec00541c189de 0x294420878c867f 0x23bc2c4440f808e)) (q (w 0x11d633b82830827 0x145c25f83971061 0x1f3c3e588750352 0x15643c2893b0e9a) (w 0x107c22884550806 0xeec36b848f0922 0x103c08580a5034a 0x11f602380e901ae))) (q (q (w 0x12ee49d85170fa1 0x1641a383570421 0x1fdc1ed83dd0c0a 0x114c53a83b30806) (w 0xd74256860287b7 0x16c431185e106ce 0x134655a8047030a 0x7bc28bc8730475)) (q (w 0x23dc26d891f0d96 0x35c05287cf097e 0x28ec1b7840f0352 0x188c2ce810b156a) (w 0x134426785651576 0x69428a84bb07b6 0x42c2678565014a 0x35c0c4873904b2)))))) (q (q (q (q (q (w 0xfdc23e8047081e 0x3a40d2874d0f0a 0x3c407b800b008e 0xa0c16740e9808e) (w 0x11c07481828217 0xaf430040a5814a 0x2942ae87c881d3 0xf6e0d28784814b)) (q (w 0xffa207c26b1559 0x211c1dc40a5814a 0xe6c1c9845a87ff 0x7dc48b87ca88fb) (w 0x1ebc39c8077047a 0x12ee0d280a50f0a 0x6a401383810f91 0x13460d28785033e))) (q (q (w 0x1466243842f118d 0x29d426d83b51555 0x146422e845906de 0x1f2c2ab87c91002) (w 0x6943c281ef03ee 0x15d447281470f3e 0x1ce420585730a56 0x181c3d780470312)) (q (w 0x21bc18e45199276 0xa40eb84d10a32 0x15d42b9822300b6 0x18c437380a90156) (w 0x199c32f88590d8e 0x102c25d86610cc6 0x24ec0c4873900ee 0x4540d287850c0e)))) (q (q (q (w 0x51c3cf83e7001a 0x60c09b87610f5e 0xa602380a511ca 0xfa40ebc21d0f9d) (w 0x1f2c3e484c90352 0x1e14472854f0aa2 0xb1c3d7879f034a 0x51c0d2878500ee)) (q (w 0x88e3d788e5008e 0x88c25dc1890e71 0x153c3e54223808e 0x1f3228cc1f709a3) (w 0x2940c180290446 0x14643c24029808e 0x23940a3879f034a 0x251c3624223808e))) (q (q (w 0xfb41f584db0a3e 0x10bc3e783e9097e 0x1e14472819f12c6 0x132438883e9834a) (w 0x15443e4854f0f96 0x51c3d7879f0446 0x88e47283e7008e 0x11cc1f5c52513dd)) (q (w 0xdec08884c90602 0x117422c8a13054e 0xb94171842f0522 0x1bb449542a794de) (w 0xc644f086870bbe 0x14ac2a6833b06ce 0x83c30185290fa6 0xb5c0cd82b9057a))))) (q (q (q (q (w 0x6943038275054a 0x132c3e6893b0f3e 0xdee03b823e841f 0x624387873910e6) (w 0x1e1402387d1124a 0xb9c49d87af034a 0x1f3410782e10602 0x2bf422f87c9033e)) (q (w 0x6f44b1842f004a 0xfa2107c8e5054e 0x120c10787cb03ee 0x6f44b187c9090e) (w 0xa43c68223054e 0x1e143cf87af0ec2 0x51c1f38115034a 0x11c0c18145026e))) (q (q (w 0x158a014c0a511ca 0x15443e44137834a 0x27fc4088924841f 0x155c3e542238fa2) (w 0x34401442a783ee 0xa605288e5008e 0xdb422f83790fe5 0x165c2ce844d0ba2)) (q (w 0x1f444ff82d104ea 0x3e43c680d70c0e 0x2944728995091a 0xf9e023802902fa) (w 0x11342cb884b0bc5 0x1fcc26f837906da 0x19fc38483e714ea 0x132428f86dd0db2)))) (q (q (q (w 0x123407c821d097a 0x7dc18983a3132a 0xef43e581a50f0a 0x3dc005817d0922) (w 0x2394023802901e2 0xcec3b3421d814a 0x216428e83170a5a 0xb4433d86771272)) (q (w 0x1f4c2a8844d1142 0xde458b836d093e 0x7dc0be80d711ca 0x1f3c14181a50f0a) (w 0x11c01480f90f1a 0xf9e0528a7508ae 0xf9c3e481a90ff5 0x1e1453a845706de))) (q (q (w 0x1f3c14180d7034a 0x11c01480f90f1a 0x174431e86a087cf 0x4f41bc845708be) (w 0x14ac25f83310f92 0x1c1428e851f062e 0x19dc0a9893910b2 0x1f444ff82d10cf6)) (q (w 0x8743e7828307ce 0x6943c2860703ee 0x123407c878d01ae 0xef43e583a3132a) (w 0x3dc005817d0922 0x2394023802901e2 0x139c264413d814a 0x12cc223872b0fe6))))))) (q (q (q (q (q (q (w 0xae40b482a3068e 0x4f43cf832f065a 0x12344ca83bd00ae 0x3e40be88e50922) (w 0xa407880f70016 0x104a09ec0a5008e 0xb443e986770b3e 0x15243e889ff0c02)) (q (w 0x35c27685510a06 0x107c02380f90f1a 0x13343e7802908aa 0x4f4214836d085e) (w 0x1c820a9c0a511ca 0x1784289421d8352 0x13b40a9855106ce 0x1f2c266821d0f92))) (q (q (w 0xaf40df832d041a 0x6640cd82b9056e 0x6943c282750546 0x3e43c6817d01ae) (w 0x11c07880f70016 0xa422a8451083e 0x239409e842f0f9e 0x2afc3e94153814a)) (q (w 0x181c33b8877068e 0x141c0ce41bf8662 0x173a1f3c8750692 0x1f4c2cf8abf0e0e) (w 0x67c27684ef07ce 0x1f444ff81bf05a6 0x124c19888e50c0e 0xfa61ae85e087cf)))) (q (q (q (w 0x1f221f6c5fb1515 0x27fc1f381bf121a 0x124c0d287850fa2 0x133424783ed07d2) (w 0xcac1068057040a 0x5f406b8153065e 0x3dc00580f90f1a 0x1154228804701e2)) (q (w 0x10bc3e784290052 0x54e05288e5027a 0x164250835700cd 0xc5c55f81ef0fa6) (w 0xb4433b885910ee 0xfb41f487d113fe 0x239430384930902 0xcc40238189030a))) (q (q (w 0x6fe3c687cf0506 0x16244ff859d07d1 0x1a1442a86f705a2 0xef43e581f7062e) (w 0x239419881bf091e 0xa0c20f81a50f0a 0xb6a0dfc78d0f9e 0x28ac3e942db8a06)) (q (w 0xc5c2c4852b0bd6 0x24e442c88ef0a3a 0x27fc168867b0cee 0x7dc10e87c905b6) (w 0xef41b687cb099a 0x1e1424783a3076e 0x2c0be80d7034a 0x114420f80f101ee))))) (q (q (q (q (w 0x1e7c141842908aa 0x4f421787cf02a6 0xa407c878d11ca 0x16216dc0a5008e) (w 0x83a119c22b0466 0x1e143e58549043a 0x167c3e984a1034a 0xb4433b88ef0b12)) (q (w 0xa0c20f80d713fe 0x3e43c681530f3e 0x8cc21787cf0fa2 0x239409e82db0902) (w 0x3c405280f70016 0x876023802902fa 0x148c02c818900cd 0x6fc3008233043a))) (q (q (w 0x3dc00584510852 0x1674240817d01e2 0x167c3e984a50942 0xb4433b88ef0b12) (w 0xa0c20f80d713fe 0x3e43c681530f3e 0x1f3c3e880470052 0x294472813d085e)) (q (w 0x289c2c4406785b6 0x87642a86f705a2 0x1640f7815f062d 0x614259836707c2) (w 0x140c3e4415f808e 0xb5417381a90bca 0xf9e0d2878505a2 0x8cc283c3070339)))) (q (q (q (w 0x16742f089910c02 0xf9c33b88ef0b12 0x874342815f10ea 0x6fc16d848100ce) (w 0x1f3c0a9879f0506 0x107c228842f0852 0x5f406b88e5027a 0x3dc00580f90f1a)) (q (w 0x294023802901e2 0x11c19d81408053 0x176c4b3857e80cf 0x122c3e684590fa2) (w 0x14b420f859f05c6 0x93c0cf83a30a56 0x147c28d858b0b0e 0x24e437b823d0482))) (q (q (w 0xc5c34386851012 0xa40c0817f00d2 0x1e140fb88e5008e 0x19d2052c067034a) (w 0x29413a8113003a 0x11c0148181034a 0x23c2052c7c9097e 0x2943c689130506)) (q (w 0xa403481f700ce 0x2963e481a50f0a 0x23bc28f88c50b15 0x12fc4898661128e) (w 0x2cb44ca8904827b 0xae41518431126e 0x4f40f7832f065a 0xa40bf80690f1a)))))) (q (q (q (q (q (w 0x1f3c0d28785008e 0x7c238414191ca 0x6720a9c45d08b2 0x1f341a1835d137e) (w 0x124c55f895d0fa2 0x181c0058051091e 0x1e7c014804702fe 0xcc447287d3014a)) (q (w 0x741ae82e282bf 0xa5c1478a8b02be 0x10a40bf832f065a 0x2943cf814111ca) (w 0x162c37987150fa6 0x11c0c08153083e 0x1f3c3e484bf0052 0x6fe18087d082bf))) (q (q (w 0x15fa10ec607157e 0x17ac2e887d10bb6 0xb9c249845f043a 0x123c1ff87cd08b6) (w 0xe8c296801f05c6 0x2c1158225033e 0x84c120851f0a36 0x1c540af81ef009e)) (q (w 0x1bcc43989390e0a 0x5042c586fd0df2 0x1e140bf80690c0e 0x54c218841f034a) (w 0x145401480470302 0x2943cf87c9097e 0x50647287d30f9e 0x1e7c0a082751409)))) (q (q (q (w 0x5fc0d287cf014a 0x14543e980470052 0x160c0e085de814b 0x123c24985f106ba) (w 0x1b1c31e8a75076a 0x198433188770e12 0x1e3422f81a91226 0x7400f82e508b6)) (q (w 0x13c1988a8b0016 0x9d4197832b03de 0x1e140bf80690c0e 0x10c421487c9034a) (w 0x2943e587d30f9e 0x11c0c08153085e 0x1eba0a0c8e50052 0x288427984d906e2))) (q (q (w 0x123c17684930be6 0x11b41da87cd0e9a 0x16942d38a750a9e 0x1b1c2c4863d059e) (w 0x23bc43b870910aa 0x6a448986610cc6 0xcac17283310f1a 0x1e140bf80690c0e)) (q (w 0x1f3c20f87c9034a 0x10bc05287cb0fa6 0x117c00e81ef0282 0x13c005801f08b6) (w 0x60447281530862 0x24620afc0470052 0x1c2431e84690a9e 0x66415b82bd0cc6))))) (q (q (q (q (w 0x1a43c682a31226 0x10c43e481a50f0a 0x2943e587d30f9e 0x11c0c08153085e) (w 0x70622f88e50052 0x67418189750fa1 0x704171828f05ce 0x7c22d845f02be)) (q (w 0x13c103800b003a 0x10c420f860703de 0x2943e587d30f9e 0x11c0c08153085e) (w 0x57e0a088e50052 0x1f3422d845f1015 0x2934005854f003e 0x1c1438a8abf0926))) (q (q (w 0x181c2cf85890de6 0x1f3c218841f0f92 0xcb419881410fa6 0x10bc05287cb02be) (w 0x5fc472818102a6 0x14a20a0c0470052 0xed424781c187be 0x29d423e8976843b)) (q (w 0x1f4410ec21d06da 0x10a40bf815f0282 0x10bc05287cb0996 0xa4023818102a6) (w 0x8743e5414191ca 0x5fc21784cb014a 0x60447281530852 0x248a052c0470052)))) (q (q (q (w 0x1e140d4828313fe 0x74537415f834a 0x167c0af421d9252 0x23c4120415f8fa2) (w 0x57c05281ef0467 0x8743c681a90506 0x1f4c0a0879f00ce 0x1f240d2878500d2)) (q (w 0x10bc3e78431083e 0xa4023818102a6 0x117c52340a591ca 0x13c411184d90283) (w 0x19ec40c854f0f9a 0x27fc47182cf0f96 0x1f240d480690fa2 0x8743c682830f0a))) (q (q (w 0x10bc3e781a50862 0xa4023818102a6 0x25e20afc79f11ca 0xdb453a858908fa) (w 0x1f2c33b898b11de 0x5fc03488e3059e 0x1f240d48429083e 0x8743c682830f0a)) (q (w 0x10bc3e781a50862 0xa4023818102a6 0x2940af879f11ca 0x29d423e85e48447) (w 0x7dc09e42db86da 0xb9c16d898b0f96 0x1e34141815f0446 0x5fc034879f043a)))))))) (q (q (q (q (q (q (q (w 0x10a43e481a50f0a 0x54c21787cf0862 0x29401480470302 0x1504506413d91ca) (w 0xcb20afc8e50942 0x144027848f07da 0x116c2ee801f0016 0x5fc1b68a7508fa)) (q (w 0x54c21784310852 0x239401480470302 0x57c2b1421d827a 0x5fc0d2821d1316) (w 0x23940528029008e 0x1a34300415f827a 0x876196832b0a46 0x2940bf8137068e))) (q (q (w 0x6040a9815f027a 0x213209bc0470052 0xcac02782130d1a 0x4dc2a78347065a) (w 0x54c052813d02be 0xa40c0817f034a 0x13c10b40a5808e 0x4f62a880a4826f)) (q (w 0x117422c83790171 0x57e20588608173 0x1624154828711d1 0x1e32111c59d0b82) (w 0xd4c45e82a505c2 0x1e7c111860106ba 0x14ac298802b14a2 0x15d42b980ab09f6)))) (q (q (q (w 0x197c47786310dce 0x1f4411f86610cce 0x28f4234819f0e9a 0x11f41bc845b09da) (w 0x1a430388750942 0x1e1412c804f006e 0x1ce40af87cf034a 0x1f3400280090106)) (q (w 0x10a420f848f027a 0x155c26687cb0922 0x5fc02886d7014a 0x11c014818111ca) (w 0xcc4196879e8447 0x21dc11e895d03ee 0x258437886e910e6 0x155c3e582230fa6))) (q (q (w 0x1a4303848f0926 0x14405288e502fe 0x6943c28259009e 0x24041873902be) (w 0xa409e87cd000a 0xa9c4814083808e 0x1f3c03480670226 0x1ce412c801d085e)) (q (w 0x2e4218800b0112 0x23940bf8181014a 0x1f3401480470106 0x19e0d28785027a) (w 0xa8c2cf81bf05c5 0xcb413a82b90b12 0x1bcc11e81ef065e 0x15c437886e710e6))))) (q (q (q (q (w 0x133429684ed09de 0x19c3cf85570f96 0x107c03486070fa6 0x7c00e842f0f9e) (w 0x2c044873904b2 0x60405280b90862 0x11c04188e502fe 0x1e1409e87cd0052)) (q (w 0x17542ff4067834a 0x21d424783d51456 0x1334276847d06da 0x155c529801f003a) (w 0x10a4218800b00ce 0x29404180b9085e 0xa40c0817f11ca 0x25b411f4067808e))) (q (q (w 0x1e343cf81a90506 0x1f3c33a870b097e 0x1f2421980c904b2 0x1f344a987390f96) (w 0x23403481a507b6 0x107c2ae8553012a 0x604033840108ba 0x2a041c0470052)) (q (w 0x5fc2ac808307fa 0x19c04a80910302 0x2b6a014c0470052 0x18a411d8317033e) (w 0x3d41d7404790e6 0x1f22033c2e305be 0x76448440838352 0x70c0cc808d832e)))) (q (q (q (w 0x29617082df01ea 0x44e13b8335062d 0x23a209ec52d0bdd 0x161a0afc05b00ba) (w 0x16c44d941a5897e 0x88e1a38600837f 0xa9e03b80810e5d 0xa9c3b880730e69)) (q (w 0xb6e2058574854f 0x22d219ac6650481 0x6a443843d58102 0x20e041878c87b7) (w 0x164a1f3c32106c5 0x46c3ae43ff885e 0x268a238c79b0ee2 0xe5c2f144fb8052))) (q (q (w 0x253c3274519872a 0x1536131887e8a6f 0xcba10ac2270429 0x15841d545a5828e) (w 0x178e0a1832c8ba3 0x17ae2418443086d 0x17ce300844d0b81 0x181e2ca898d1085)) (q (w 0x29fa310c2bf0651 0x17ce1a6853f0be6 0x12444ca80970781 0x18e64ab85c0812f) (w 0x84c1ef85550a91 0x18f642686030c02 0x8ac2a485550425 0x18f41b5844d0c0a)))))) (q (q (q (q (q (w 0x188615b86208cbf 0x1e7a2dfc6390b7d 0x4242ca4639910e 0x1a8623e85108d03) (w 0x116c01384690069 0x11642ec8592806b 0x1b661d483ee8d8b 0xd92374c4330c4d)) (q (w 0xf021b2c963004a 0x60a379c491132a 0x342383c0f70126 0x1c1c0058431012e) (w 0x25e1058209028e 0x11dc1b78a190d65 0x1c360a3832c8e17 0xcaa388c01f0305))) (q (q (w 0x26c0c147218546 0x3dc38847fb875e 0x1c8646e87208e23 0x1d023fec9590f6d) (w 0x1802405c7450b3e 0x154426448118af6 0x16c430048318a9e 0x217e25f878e9087)) (q (w 0x281a430c3df0a91 0x218430148678b3a 0x8c07e48618c02 0x21d4256487188b2) (w 0x113451b83d910ff 0x22f61cd89e09143 0x1792462c5df0bc2 0x170c224836913c2)))) (q (q (q (w 0xf341c548c7918a 0x15bc10f81d10562 0x18342b885ef0bda 0x106c1b3841c83a3) (w 0xf3627885708717 0xd8a20dc58f0995 0x2284302441d868e 0x1540a645ed8c02)) (q (w 0x15fc2a88510829b 0x16f41a486008a23 0x238e18385e09143 0x1072472c5091521) (w 0x251c28d48f1861a 0x11ea47bc1f71372 0x105c1b648fb8752 0x23e647c84d49207))) (q (q (w 0x10dc51d80070705 0x18342968a22920b 0x7a41cd85129213 0x7dc28d45138bb6) (w 0x2436219859a8bb7 0x1f4a489c3011559 0xc0416f489d913a 0x154c2ae850e922f)) (q (w 0x12fc40d86089233 0x247e06482a49037 0x143a491c2bd0b22 0xb7a492c3970aaa) (w 0xe4c4e4492b857a 0xd5c1b1493b88ae 0x304152494d84c2 0x6724a7c2e305be))))) (q (q (q (q (w 0x21024a8c26f04d6 0xe4c2f24953910e 0x123445c495788ae 0x9b40ce49678926) (w 0x2043c4496d84d2 0xfb622683ec92e3 0x27922f5c0c70bd5 0x18344b04975896e)) (q (w 0x25e63058abe92c3 0x26624aec60d12b9 0x12e44fc497b896a 0x262625a8a00930f) (w 0x20da4ccc39514c9 0x66c2f944b7896e 0x20de23489568be7 0x17424abc00714e1))) (q (q (w 0x183c4e645d18ab6 0x2676305899c9347 0x27a4d0c4b91341 0x14d204ec09d000a) (w 0x183c525409f8c1a 0x26c62508a808a6b 0x1ae20e2c0090389 0x183421246b9896a)) (q (w 0x26ce1608362884b 0xf0a4dfc8c11559 0x16524e3c055090a 0x9324e6c98d0b8a) (w 0x1a43454215842a 0x278e25f84d693b3 0xd8a460c8c106c5 0xd8a4f2c2f706a6)))) (q (q (q (w 0x31415249ef85ee 0xa9400381c293f3 0x28061c1845a93ff 0x2312502c01b05c5) (w 0xaf44fc4a078376 0x164a4fcc18305c2 0x13c43f84a0f88a2 0x15843d74a138fba)) (q (w 0x1c603880aa9433 0x177a50ec5010bbd 0x102c3d74a238afa 0xaf41704a278e72) (w 0x3bc52e4a3d8bbe 0x292e1d4851e948f 0x1dc2526c44508b1 0xe7c0194a5d8aa6))) (q (q (w 0x29960b28192873f 0x265a538c26b1225 0x2fc1954a8188a2 0x22dc35e832a9523) (w 0x252a54ec3410336 0x3b4170494b84de 0x181e14c86069547 0x181236dc6db0a3d)) (q (w 0x6d42644aab8a86 0x16fc5534abb939a 0x7645344abf8a86 0x19411a4aaf955e) (w 0x93416b832880cb 0x2b5e147819c9583 0x2b6e12488b70339 0x170a56fc2611559))))))) (q (q (q (q (w 0x167c3f34b09888a 0x125c3e24b0d8fd6 0x9141b147698ed2 0x2c462cf87968f8b) (w 0x2c4e186826306c5 0x53a58bc55f0991 0x2c1e583832d00aa 0x173a58ec44d1525)) (q (w 0x3340af4b1f89e2 0x5860b181610196 0x18720b1c42f0045 0x27c208bc119022e) (w 0xd2c56b4119877a 0x14a21a5c32f065a 0x9b456b4a85950a 0xa641944b2384d2))) (q (q (w 0x2ca607982e0964f 0xa64534802105c1 0x6cc56b82e09657 0x176422c4b2d8042) (w 0x2cc62df8600965f 0x2cce34685eb0c05 0x116422e839112c9 0x17ca59bc603166b)) (q (w 0x17ce1a18207164e 0x21845988ad90b81 0x2c1e2428b0695b3 0x244a59cc1e50839) (w 0x745024b3b845e 0xe5c1ca85e4803b 0xa6414785c2872f 0x2cf64778586940b)))) (q (q (q (w 0x2cfe56c822f1661 0x2b5a5a0c2590e5d 0x2d0e17082e3036a 0x1c5e305871712f1) (w 0x219e23c88670be1 0x1ca440786b50e2a 0x1dec27884d692f3 0x2d1657a8a288ef7)) (q (w 0x16a40ca4b478a12 0x177c57985e49693 0x2d3618685051697 0xb425a7c30d0bbd) (w 0x2d3c2834b518506 0xc0c0ce45078bbe 0x11140114b4f85f6 0xcaa2e1caf30b86))) (w 0x15c36b4b538692 0x232418e4b5580a6 0x123c2448115083e 0x1193))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(14,101167351849095),(17,14497235079),(20,95),(26,616553988218233288327626342535),(35,1072111691360620170398830813226),(49,774704907479539853),(50,4787153802823830210221431613161610),(51,828762947891486858),(56,82209907568657337390530567),(65,126456051392551),(69,941365585442832528),(70,76169189653278356785127580),(75,986391134476787871),(78,927837191354318991),(79,13577366650333038239821),(82,5111736728760132059917142681968796),(92,1040451924539949206),(103,1950085030084952078),(104,120407194755214),(116,1139540460714762419),(131,5679292589441038684265956960772106),(132,1859759),(133,11437499272096421175334),(137,11585118260682304167978),(139,1841989291971141638),(140,1058466323049701515),(149,1824007878944710662),(151,1094478076094881962),(153,3099404326940413845510),(155,1053944579064422543),(158,114852675792886373922201660),(160,10067058759),(166,7490215850328657715346),(168,981886983952629915),(169,1035943376841785487),(175,15717511525130361974661126),(176,5760432126539666074735619711574022),(177,133605361385607),(202,222104838832168),(210,13651113095330943262770),(223,9335174031210079281335),(224,8670987649669068832938),(226,8929066404873044705419),(232,63145794036037720617211347521329856569),(235,8338914711901907861618),(253,102816216858778),(263,1974374),(266,579413066993516285054074077322),(270,76473708734147778764562586),(273,139104597409979),(281,18136064235225958058344462),(284,66196252698791761784455307),(307,132503769120943),(324,14757656497436332810258),(339,927828394320977935),(345,62476312257366017395436919340032163912),(365,111225898279992691517685777),(386,12416549017),(410,4722789847075960176654),(415,986402131471908998),(421,6899906535768945041562),(434,8929206008213478195335),(445,11142189231282564939793),(446,127008090243279),(450,8929206030203710750855),(453,131955422773392),(459,136903225057464),(463,1049431082355728518),(466,34759974995184208725999622),(469,8634067138824709456076),(471,98416425255046),(476,986403230916870298),(486,111225898316026438285582384),(490,4722789864668481708054),(493,38689426680315922522431502),(499,842274297401966747),(500,136905573990589),(501,8670992152169989972178),(502,134706416558269),(507,1695850),(508,13356577678601401155658),(509,8966135548799832473746),(510,8080606234080112173199),(511,134156727894235),(518,132505379938511),(519,132503702012077),(520,133605830647955),(521,1878064824006098994),(525,134705611301043),(526,139100771778736),(528,75264598406563314047271062),(530,309519165923712734181814820878),(563,14564294809),(567,136903761952921),(568,7600896314770914394139),(570,11474397294631538090039),(574,15638012054),(591,121510733349021),(593,136904768422005),(599,138553297944732),(600,133605361385622),(603,1288079525166702606),(605,1302544),(616,1974378),(636,13208413748962376736809),(637,2066283061724846407694),(643,136905574121644),(648,74962293209714411527602344),(649,131957033476281),(651,1950085030084952102),(652,1121530461661241528),(666,114852565094406983399596124),(667,4722789854223926706218),(677,1135037413930541228),(678,12081045679),(722,986391134678106271),(735,9150688575525389566132),(737,1135041812513587335),(744,990912328639283375),(749,13355929156955920621615),(753,846779545692659851),(757,133055739748507),(758,1139540462124204220),(761,9335169523209788121261),(771,76171477315281164759933111),(772,28455207006),(776,213856219643910),(777,2941243),(778,216055242899462),(779,218254266155014),(780,213308745809960),(781,222652312666118),(782,224851335921670),(783,224853617901608),(784,102816753819818),(785,9187577558973267247304),(786,1058466323049431179),(787,1035943376841785478),(788,3547451),(789,1914089222441615402),(792,3514641),(793,3547409),(794,216057524879400),(795,3449113),(796,87421577379898),(798,9335151508261589835914),(799,3514653),(800,3547421),(804,213310893555784),(805,3547423),(806,218256548134952),(807,28992077918),(808,3187043),(809,133605831172274),(810,990912328437547147),(815,9335106460720444039306),(818,20335034462),(820,316946806048744545341571121166),(822,34456378341592113233592338),(823,1094478076094660755),(825,3350835),(826,8486326530506415587462),(828,4722789852024635015190),(831,3547447),(832,134156727500975),(833,7505387898412236316570225952514146),(837,87421510336535),(838,136355885244595),(839,218258695880776),(840,3099395317538511470598),(841,222656742391880),(842,837771247530205330),(843,118761350127763),(844,224306009833544),(847,23287824478),(848,1117020816128934038),(849,3023183),(851,3481935),(852,3514703),(854,3187027),(855,3383643),(856,2842911),(858,3514715),(860,4722848418613416312911),(861,36573880323514957748928556),(862,1053937981860438171),(863,1035943925054292115),(865,124259512238194),(866,9187573047675716051094),(867,3449191),(868,121510532128966),(874,3383659),(875,133605361270938),(876,100949253964441708053258310),(877,1562807901146923050),(881,200664362090536),(882,539798683541831705747122258066),(884,8966153560996902494342),(886,3481969),(887,134702725243050),(889,8634062630277010899082),(890,3039535),(891,3449203),(897,8633918497494601515146),(899,96217939001479),(900,3449209),(901,492728548786953075409384194062),(902,986391685037899935),(904,109412078534791),(905,38690238422652149052342320),(907,4612231017210527318076),(908,977397129965658290),(909,133605831172277),(911,24764219486),(912,73146948904731627220058258),(913,4722929496601989464156),(914,28186771550),(915,168776242905094),(916,28723642462),(917,133605831188693),(948,9150566931049000927325),(957,7261701871814302299406950306463774),(960,6715398548333900587023),(970,40212919851325221130617428677056872474),(994,103366442475691),(1017,133605361385670),(1018,95667176218673),(1019,14832836817),(1020,11142049619144025038865),(1021,510085402036187522577743298694),(1022,9298248997517256466510),(1023,2941231),(1024,136354877808745),(1025,6420237140058287759494),(1026,102260688543771),(1027,1117012018828288152),(1028,3481903),(1029,9298248963432396005392),(1030,8486484160886587252763),(1031,27717009502),(1032,1139544862318100657),(1033,4722911482202540408888),(1034,3383611),(1035,3099395317540793450536),(1036,3481959),(1037,38689869460746878073749542),(1038,73450729886136376067539078),(1039,25301090398),(1040,15200693644017212915768),(1041,133605428519114),(1042,119311240405195),(1043,1364623676401860634),(1044,116562259992721),(1045,128646820257835),(1046,11142297321521979711530),(1047,91280836198875739233411086),(1048,1974499),(1049,19261292638),(1050,2482463),(1051,136903292166328),(1052,8855198355534348337206),(1053,136355549855849),(1054,11142315338119512449038),(1055,1094477525801844870),(1056,100615985512590),(1057,1139547611231781052),(1058,13577348635934796931113),(1059,14027399318),(1060,127008089890966),(1061,837771247731761298),(1062,139104596893867),(1063,136904768422041),(1064,1139547611231568050),(1065,2744623),(1066,3449143),(1067,1562782060006162458),(1068,3416379),(1069,2580767),(1070,576512431430516758),(1071,8486321992267675230262),(1072,9335151511563211866284),(1073,87420771614766),(1074,1396217593001721878),(1075,517286691759710441107412338424200550645786),(1076,128655343083563),(1077,1292563883072208918),(1078,2547999),(1079,17833685210871661313736710),(1080,7969939295830436675730),(1081,3547439),(1082,139103053766856),(1083,3416445),(1084,3514655),(1085,136905573728409),(1086,95668182851633),(1087,9335047913376606388380),(1088,1139547611231617208),(1089,102816686686381),(1090,139100771729562),(1091,102815008776326),(1092,788217356300238987),(1093,842269348257251467),(1094,2580791),(1095,18136064257745605194104854),(1096,1139547611231699122),(1097,3383631),(1098,3416411),(1099,1139547611231748312),(1100,2744607),(1101,2951834874649078087697),(1102,16913465473),(1103,16644964481),(1104,1139547610761617589),(1105,4422065477593258662771390460035211),(1106,990912328639307915),(1107,13208413754460270542886),(1108,8633787858466026315806),(1109,128650578813027),(1110,18136064262251954405949466),(1111,119857236664347),(1112,28411527860064937010446350),(1113,8486340030308973068315),(1114,576512431430483982),(1115,102816619602090),(1116,138553096110173),(1117,1925222),(1118,1080992019110371495),(1119,94905289007684416478355482),(1120,9150431837357253959832),(1121,103366039650362),(1122,9187577558973266985127),(1123,623997044361407791257462669479),(1124,544759813427198308464242081834),(1125,1418697662014439474),(1126,1035929631336022183),(1127,6862837375892594237487),(1128,8486484158686758821927),(1129,3039601),(1130,120410684883144),(1131,2842935),(1132,5050894460773731803735194545209366),(1133,103366643761203),(1134,102816753819802),(1135,16926990841658739207225358),(1136,1400645325454360590),(1137,136905573990581),(1138,136905372663977),(1139,136355885326525),(1140,1918659564040838266886),(1141,32340684347767820887670790),(1142,9298275992726473170974),(1143,3416435),(1144,1139547607473193129),(1145,11142315338119445266446),(1146,136350112620599),(1147,38689611206327097360867375),(1148,35063091988392191936053318),(1149,104576031423286146071388186),(1150,13651153631026661179442),(1151,120407194820742),(1152,2973999),(1153,1085484072456257681),(1154,599232500292505204447992463560),(1155,1135028616293875868),(1156,4612194984016132948048),(1157,990912328639144095),(1158,133605830836371),(1159,851282596369686674),(1160,31131758528153741401669642),(1161,1121499123834814637),(1162,13208332681418425950255),(1163,136901480038566),(1164,128106997809320),(1165,127007821758663),(1166,9335151499467107565724),(1167,1089987120784113843),(1168,87421309042826),(1169,134704335896755),(1170,1049465171041706152),(1171,1666466560019808306),(1172,599232499111764944048062873734),(1173,1103483076057931942),(1174,13873068499916429254744),(1175,1139531116342493384),(1176,1117027414004408500),(1177,1139531664621740211),(1178,139102986403957),(1179,990912328639144083),(1180,3481963),(1181,1049465171511754958),(1182,124258908258418),(1183,11585073225236054728730),(1184,13355929156954310008879),(1185,1634839654044090394),(1186,32644945066126123295129626),(1187,3416427),(1188,2974007),(1189,132503769112745),(1190,139100570378413),(1191,8929061902373466046630),(1192,16174710961),(1193,842273746303697030),(1194,13651113095330943262802),(1195,8929264565456209174663),(1196,9298086821201158496334),(1197,139104597278907),(1198,14020088508102268911676),(1199,101167351906355),(1200,13577366650333239574576),(1201,14094229639),(1202,121510599164104),(1203,1135022565288525917),(1204,936862535503896711),(1205,118758464209031),(1206,12081045649),(1207,14094508182),(1208,7600878243190485016591),(1209,503670080150627156714921133455495775207450),(1210,12765561280205473407007),(1211,9298280542513307254996),(1212,4929066279031579845472555744329754),(1213,104576031414278396255133725),(1214,4908922536243855549962810896646170),(1215,1094477526070509718),(1216,136905573728361),(1217,1094477526070542490),(1218,102815948423322),(1219,1288072926217846801),(1220,104576695564619044209549341),(1221,1139539913039519898),(1222,133605831123122),(1223,136905573867689),(1224,136905573990569),(1225,8154384215269987958920),(1226,120410617782426),(1227,1094498968359362743),(1228,133055538405577),(1229,28411970635968100591419406),(1230,4612231017210527285304),(1231,38689094629935189986861085),(1232,4169319985712931749905),(1233,4464634545523806421080),(1234,9335151511563212128460),(1235,986391685037965471),(1236,7505387856700126030729720984199195),(1237,13356005721448725102666),(1238,1288079525166702614),(1239,10551960980964509982742),(1240,9335110971468977643707),(1241,134702792351920),(1242,8966176068551893532811),(1243,1035925232752582790),(1244,27918336094),(1245,15200693646216236204092),(1246,932332544376094859),(1247,9150427333757626589336),(1248,4706014259679983407852216439144582),(1249,4722789854223926706202),(1250,4722789853673566847002),(1251,1053963822531436699),(1252,1035946675645563080),(1253,1121523865061089449),(1254,9298276039463032750258),(1255,8486331036855090659496),(1256,4722911475605470642232),(1257,13208413754460270772294),(1258,100617260703910),(1259,950360688727310483),(1260,87421509361679),(1261,1139547611231781084),(1262,1094498968963268755),(1263,11584965138294637936671),(1264,1080992019110232231),(1265,13208386729564038815782),(1266,139100503318704),(1267,1058466873409683661),(1268,896342341883292443312474710090),(1269,9298276039463033012434),(1270,891425031574052344718489616454),(1271,103366375415984),(1272,986403780672577675),(1273,11811659833),(1274,128105722544297),(1275,4722789864667407892497),(1276,606663766124940578133015445646),(1277,827009234103651465859982557263),(1278,136905573990583),(1279,599232499111751435999570624679),(1280,8486475164689026433158),(1281,1053937981860438159),(1282,9298262511619103187123),(1283,75264635363083714307678375),(1284,134156726722611),(1285,1094475876803010707),(1286,139104060407995),(1287,1099011914909556887),(1288,828762948696940713),(1289,9298276032309361516649),(1290,100949106390483070995275783),(1291,16711622828),(1292,1433678),(1293,14497136663),(1294,1121530463808970936),(1295,198467486580808),(1296,37783101318056363772248104),(1297,1121530463808585905),(1298,14496743507),(1299,113259362263121),(1300,136904768684215),(1301,9335169527061367455956),(1302,102816485294234),(1303,73146911988722182323912850),(1304,14497136723),(1305,139104060407965),(1306,104576031423286146071412815),(1307,139103053611165),(1308,114852675792886373922201692),(1309,1089990971088339142),(1310,9187523484988258820246),(1311,139104530219221),(1312,133605831155925),(1313,1139544311555596466),(1314,127007687123079),(1315,828762947421692051),(1316,127008090243273),(1317,13355924648408021327914),(1318,134704671662230),(1319,133602609111139),(1320,139100771664026),(1321,127008089751687),(1322,1089975025887764626),(1323,8929066404872709161106),(1324,1396214294534086678),(1325,1058449279075721355),(1326,132501754986526),(1327,1053958323832209555),(1328,70729097265498520244568235),(1329,129205167038618),(1330,995382389470593168),(1331,1666447868389384242),(1332,1094477526137757862),(1333,32038452888361113923944458),(1334,136901815623856),(1335,8929061901822569136274),(1336,1121528810917257389),(1337,972878136772575367),(1338,16711885004),(1339,837765199746654363),(1340,76171514204260216671240372),(1341,136904768684185),(1342,1139547610493149365),(1343,1139539913106481325),(1344,8966135552648190288023),(1345,8929070911221921120426),(1346,1090000867967975594),(1347,1139547609755246809),(1348,4722888963654916227154),(1349,1135041812513849533),(1350,698128317295091734),(1351,1121523315305275561),(1352,846779546229465235),(1353,623997044361407791259610415304),(1354,9335174031210750632136),(1355,139104597016685),(1356,139100905963688),(1357,10551960978765486702617),(1358,8633918500243850543278),(1359,1139547611231641817),(1360,626472924476854018960980017339),(1361,101167352135833),(1362,1094478076094898330),(1363,1139544862318100653),(1364,4722875446808451612720),(1365,1139543211641372845),(1366,102816686669997),(1367,73450729886136926427553966),(1368,6715326495144419672203),(1369,1080992019110232241),(1370,9335174029561080512725),(1371,9187564044322335940742),(1372,1139544861915447469),(1373,5111781311830583937523975525310631),(1374,824244503917551760),(1375,76473708765689468830515373),(1376,465521978879489530049099808910),(1377,995415378108162204),(1378,911199133549168778855748345964),(1379,121510599155912),(1380,133605159788691),(1381,1121529913046376658),(1382,136905506963669),(1383,12802463742563576889358),(1384,1089990971155439762),(1385,1139531665762771132),(1386,9335169527061703000269),(1387,842273747646120104),(1388,626472622208523650349258932396),(1389,6899906538517992636583),(1390,1139547609419415733),(1391,102816686661805),(1392,1139547610493157557),(1393,1139547611097530545),(1394,9335174031760506552529),(1395,28411823044005510452027406),(1396,1139544311153000629),(1397,1139544312226742453),(1398,1950091627960025114),(1399,1139544858761240749),(1400,12617973809),(1401,1135041812513890484),(1402,76171514204269013099806900),(1403,1121523863249158325),(1404,104575551798932480008347677),(1405,116008611299462),(1406,118760544723082),(1407,114852675792881974466011165),(1408,1058448728715903115),(1409,87421510377614),(1410,1121529913046163637),(1411,547230857286301562250231775387),(1412,1135041812513841332),(1413,1288079523287638030),(1414,9298249016208954138736),(1415,1695790),(1416,9150404784419448447030),(1417,136901815558313),(1418,936862535503716487),(1419,15705333935),(1420,1950150451093954574),(1421,12282159242),(1422,5111783788315420822729688700616904),(1423,113643749955257346237980728),(1424,1121523865061097589),(1425,842273747646161041),(1426,1103514961828012178),(1427,1094478076094898346),(1428,101167352135827),(1429,1094477526137757831),(1430,6899911046515666509959),(1431,1121531011484033174),(1432,9335169527061367193780),(1433,76473708765672976156090523),(1434,121510129402006),(1435,9335151495068524183702),(1436,1139538811380236457),(1437,1121526611894001837),(1438,1878064824006230066),(1439,626472622208523650349258932401),(1440,5829819707764255350814),(1441,8523238036351483216022),(1442,76171514204269010885206196),(1443,623997044361412269568255492265),(1444,14905532228039044595752),(1445,9298280542513306992820),(1446,9298280542513239851177),(1447,136901614297260),(1448,11437499272096421175318),(1449,1139513522210095258),(1450,133605361016971)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d5e03a8833096d 0x266a5acc2fd0339 0x1e6c3b8847100e6 0x1ec40d487889337) (w 0x67c2a8806716b7 0x33406588e896bb 0x90403580a302ba 0x1a1c34488090c7e)) (q (w 0x15fa051c2510636 0x153c1e0854107a2 0x17ec28c857e8197 0x1eb424785fd10ea) (w 0x2d740518115024e 0x1cd44cd81870e92 0x7241ac875d0662 0x7dc00680cb061a))) (q (q (w 0x153c3d985550f06 0xd4c0ce826f0a12 0xa41a3879b06ae 0xf2421e81328147) (w 0x146c2c585870712 0x1bdc26d84d70a3e 0x1a1c34288191272 0x1edc14184bf062e)) (q (w 0xa7c3d884c91122 0x67c0d981b70f12 0x32e006879b0f66 0x60c11d8115104d) (w 0xa4051899b16ba 0x1cd400b801906b2 0x7dc06581ed005e 0x1ecc2aa87830f36)))) (q (q (q (w 0x9bc19883470a9e 0x6740058509061a 0x1d7a00bc35706a6 0xbe0bb84b70236) (w 0x24a4051c10d1579 0x161c37a823a8197 0x4ce439883c819b 0x6de1b1857d15c5)) (q (w 0x2a62128c4ef0945 0xf460db83c186a6 0x3c40f689f9038d 0xc600381930062) (w 0xc640fb811b0ec9 0xbc3218859062e 0x26c2368030805f 0x15541cb836d082a))) (q (q (w 0x16ec2a8857f081a 0x177c2f285f90b62 0xd641a380070012 0xf4413781b70a12) (w 0x10362d885de8063 0xf44284884f0325 0x2512251c1b706b2 0xea43de451983ee)) (q (w 0x60431346f58f5e 0x11723b2c00500b2 0x1d9400580f70e22 0x189a388c3b9086e) (w 0x1d9621b8155000a 0x1e0e42c88ef12e5 0xfcc0d484d30f29 0x1e0c33086a50482))))) (q (q (q (q (w 0x1e8439980770d4b 0x1dc4aa87408f07 0xa0c46446a58d4a 0x1bdc352878f0fb2) (w 0x107c3c1831b0d0a 0x7dc3cf46a58912 0x5c4be80290d4a 0x1d942448145083e)) (q (w 0x4540be817f13f2 0x1e1420c83dd0e22 0x10141cb808b0422 0x16ec2a8857f0aaa) (w 0x177c2ce85fb0bf2 0xd1c19884a30aa6 0x6dc2a7835906ae 0x1424206803104de))) (q (q (w 0x10541b6401787a2 0x17e42dd857f072e 0xf44284826f036e 0xf4428480170bbe) (w 0x176c4a482ce802f 0x150c0ce40318352 0x6de00b830d060e 0xc614184bf0061)) (q (w 0x287a1e8c3470651 0x74c27f83c9087a 0x147c2c585870712 0xc411d84d709b6) (w 0x206440484bf03ee 0x19dc477867b1272 0xc60d48283059e 0x1e12251ca17002d)))) (q (q (q (w 0x266420c46a58aaa 0x16ec42184ad031e 0x175c2bf83d90aa6 0x9ac00b83570c02) (w 0x21d2388c1b70946 0x15fc1878193082e 0x5c1ab86010bae 0x1294251826b036e)) (q (w 0x32437947658e22 0x51c102832b0e42 0x154c38887650e1a 0x210c00b83010a9e) (w 0x1c460db84a306ae 0x1e8a032c21700c9 0x23642c484bf0506 0x90403b87b6842f))) (q (q (w 0x1f843d3874103ee 0x19dc40488ef042e 0x85e0d482d30cf6 0x1e843ec847516a1) (w 0x35c20f878d042e 0x12c10bc1830922 0x15c10b4045808a 0x8dc0228235026e)) (q (w 0x1940a285530aa2 0x8dc0c48185095a 0x116135857f07b2 0x64c1c784a51475) (w 0x12e1ec88430832 0x12c0c7841710fd 0x15fc2a983d9008a 0x175c2ec85bb0a9e)))))) (q (q (q (q (q (w 0xc0417386010b3a 0x210c1358017061e 0x1a940db84a306ae 0x7dc3c840178e22) (w 0x5c30240458f0e 0x5e0db84a306ae 0x12e09381310ead 0x25ea032c11d0eb5)) (q (w 0x20d425b4137912a 0x214c1f841b7847a 0xe8c28e4217847a 0x1cc0db42358a56) (w 0x105e28b864e836f 0x11d63cb81a90fb5 0x6da251c073096d 0x2cd424641b783ee))) (q (q (w 0x1fca28bc42f132a 0x1fca388c3930736 0x24ea390c38f072a 0x137c060800b0776) (w 0x1cac0b187f30b2e 0x1c441b68ac7089a 0x12344ca85170dae 0x18343044741885e)) (q (w 0x1d6e08d8a9a8eaf 0x2c9a3b2c2951485 0x2043d74783840e 0x1e5604088b08f13) (w 0x1ce23d3c0df0e99 0x19cc38047b780ee 0x16ae157828b0b56 0x2c9a339c52d0bb5)))) (q (q (q (w 0x29da380c343040a 0x1f6629489b10ab6 0x84a3f0c2990b2d 0x1c4a413c1090a4e) (w 0x11ea389c60d0816 0x207c2e7485790ae 0x21fe36084c2903f 0x1842464c9390a35)) (q (w 0x2bb432748d9825a 0x21dc44a8866928b 0x238e2da88e290cf 0x299a4a4c0e50c21) (w 0x16c430149558b3a 0x25ee3078b1e92e7 0x176a419c833130d 0xe2427f497d897a))) (q (q (w 0xb3a4ccc4d709b6 0x68416748d791ae 0x5bc16a499b85de 0x293c2f749b18482) (w 0x4a446c4a1f8bb6 0x69c0d0861911b3 0xc5c08989b10672 0x18a433f8873138a)) (q (w 0x38c4a441138c9e 0x131626284d68673 0x9d429bc1f70a6d 0x13042d185869293) (w 0x180a260c6c1032a 0x1e430d4a3b90ea 0x32414f4a4f80fa 0x155c26684ec94cf))))) (q (q (q (q (w 0x2a6641a823c94ef 0xc5a20ac4151205 0xaf4463490383ee 0xe6c5594a9b918a) (w 0x28da559c881081a 0x220420689730736 0x143c1cd85e0957b 0x290a571ca7d0b7a)) (q (w 0x10fc2d64aed8522 0x14e221fc5cf0ba6 0x1b4c4cc45ad8dc6 0xae415f82de8ba7) (w 0x2c7e1b884d48dc7 0x25025aec081096d 0x6c44a749418752 0x18b630b862c96bf))) (q (q (w 0xd2a146c7270519 0x20d4120434b8272 0x20d60f7872782f2 0x1792146c0b30519) (w 0x1f325b0c36d0a1a 0x25c43b64b638c1a 0x2d96040817892e3 0xc262de83090bc1)) (q (w 0x2aaa49ac9350b11 0x4743e14aab869a 0x2c641714b678ece 0x2da6098885c9633) (w 0x22d432780d71631 0x2dae0da894e9633 0x2c2a5b6c5010bc9 0x2b5c4e74b6f90f2)))) (q (q (q (w 0x14003814e96e3 0x67456b8b52829f 0x2dce098878696a7 0xe0a5bac509109d) (w 0xd343c14b77800a 0xbe41488aa296f3 0x238647082d485f3 0x270a502ca050bc1)) (q (w 0x1bd43e549c38506 0x11ec1d2847896f7 0x2dfe14a832a96fb 0x2e063d9852d0f69) (w 0x2d825c1c50d06d9 0x16d42ef4b61956a 0x277e0fb89de970b 0x1b6e0fb86db12e9))) (q (q (w 0x278a5c3c2250339 0x9bc0ce4b898352 0x2afa5c5c34715b2 0x4744d04b8d86ae) (w 0xd4c430411d8752 0x2d043bc4b8f8336 0x192c11f81771683 0xb0c2ca4b9190e6)) (q (w 0x1e940fb87de9727 0x289c03b8424972b 0x9ca5cbc7af0e72 0x8ca5ccc1990336) (w 0x233c3d2423383ee 0x1ed412c8734919f 0x1dcc08d89868e6b 0x2e6e0c681870ec2))))))) (q (q (q (q (q (q (w 0x6725cec26b06c5 0x4ac5a44b9f84d2 0x5dc25b80dd0f52 0x29a45a24b4982f2) (w 0xbf40cc81d903ca 0x2e8e5c087ba9743 0x23ea5d2c6e3129d 0x24625d3c1770d62)) (q (w 0x11c442e4ba98736 0x66c5c64bab87aa 0x1e0e1a18782971b 0x12425d6cb23139d) (w 0x943134baf817e 0x11725d8c2e308ba 0x2ece17184eb89d6 0x143a5daca4113d5))) (q (q (w 0x2d625dbc5df08d2 0x20c42cd4bb985ee 0x1eac09887c69777 0x1324228859a977b) (w 0x1cdc0988732977f 0x1cde0bc817500e6 0x2aee0cc8abb13a9 0xc0430384e90991)) (q (w 0x2f0614c82e112fe 0x2d12245c3a30915 0x2e25e1c301147a 0x31453782e50192) (w 0x2daa05cca6f05ca 0x29c45b84a6f8332 0x103c56b4b6b8602 0xa3c54e4b71939e)))) (q (q (q (w 0x294c28984ec953b 0xb5c102800b0702 0xb5e195832d052e 0x143c1b4839b14f1) (w 0xc044e7828f168a 0xbf40cc8b468a27 0x29e61ab8b9c94a7 0x9ac2bf88470bd9)) (q (w 0x2bb40ce83570a86 0x154400b86a11062 0x594241814e8d43 0x24ce1a98932908f) (w 0xe442738a3f08e5 0x21825a3c45908ba 0x283c4404aef95de 0xd5c55c4a0f8b62))) (q (q (w 0x11741c884729573 0x16c4462439188b2 0xd9c1e18968973b 0xdfc57e8473100e) (w 0x13c44e8437f800a 0xb941bf8674900f 0x273c0ec836292d3 0x16fc55c49d185be)) (q (w 0x17022dfc3570a7e 0x2a2e0c931149a 0x67435f82fd1656 0x1e0c2938aed132e) (w 0xa6419580530ac6 0x2a526c347164e 0x2cda423ca0d108e 0x294416c8b330b82))))) (q (q (q (q (w 0x10742a2822b0652 0x2bf659f8ad91662 0x2b5a59bc26d1759 0x107417082e303b2) (w 0x2f1603488b4975b 0x283a025c04b0631 0x211a5e3c5590992 0x265c195822b018e)) (q (w 0xd1c14c8701164e 0x211e1178272818f 0x1c544a38275143d 0x287e40789b90a6e) (w 0x29b25e4c5011451 0xb6a5e5cb990586 0x29b25e6c2590e3e 0x231c4a74bcf86b6))) (q (q (w 0x94064892897a3 0x2a8c22d845905c6 0x940e14bd381da 0x2aa62788aa8804b) (w 0x27fe4e789ff129d 0x67209ec59f0279 0x3b417c82e3036a 0x2f56577836285f3)) (q (w 0x1d7e4d789ad0ebd 0x2ecc491835717a9 0xbfc0768aa305f2 0x1c8a17cc5510aae) (w 0x1cc58c4bb38a5a 0x2a7427489cc97ab 0x2f5e2ab829914d2 0x17b25ecc16514a1)))) (q (q (q (w 0x4345d64397872e 0x21025edc2ff1452 0x70c002801d02aa 0x3e45d882e3085e) (w 0x291c3fd4bdd9416 0x288a3fdc2a50012 0x25743e14a23857a 0x2f7404682e2948f)) (q (w 0x236052829101f2 0x268a052c2370ac5 0xfac5204bdf8b3e 0xfae21781630722) (w 0x271a520c0950ac5 0x7ac1cf49c787a6 0xe7e25a86d883d7 0x16fa36cc0171719))) (q (q (w 0xbec51e45bf8336 0x2a460608a90947b 0x1e525a6c1991699 0x183c1e647958972) (w 0x294e00b8a52879b 0xf5255fc19b157d 0xc045a243d58972 0x2c1e583832c968b)) (q (w 0x23ea25cc4b91065 0x14f43ec4833896a 0x23ee25a8b7c8fb3 0x15fa25ac4b516ad) (w 0x12cc5abc3df07b2 0x26125bec429091e 0x254a5c6caad044a 0x3e40bf814706ca)))))) (q (q (q (q (q (w 0xb5c520800a86cb 0xcac501804f052e 0xb5e42080f9065a 0x2cfa501c22b0339) (w 0xaf44e74a419732 0x2e644f74be18c02 0x8941094be386a6 0xb5c2f58b3497cb)) (q (w 0x1334301836307be 0x3e42e08a411662 0x158a16bc34717c6 0x4fc00581bd06fe) (w 0xcac029865f028e 0xb5c14c897f164e 0x61c0c480f9068e 0xdfe5ac8bac85af))) (q (q (w 0xfae21783eb0c4d 0xdfc0cb86a1157d 0xdfe2a78347153a 0x1336170891f1761) (w 0x15ec07445c196b2 0xbdc1a989ef05c2 0xdfc2a986d90b82 0xa5c1b28b8c81d3)) (q (w 0x3e417182e1175a 0x247e29687ca8cbf 0x1fd439c87130f5d 0x14b450f4a41846e) (w 0xbf420e4a1f8676 0x2fa62a987ae97cf 0x46c3cf4beb8102 0x21e417081770532)))) (q (q (q (w 0x2fb645a872901ae 0x280c1158b8b17cd 0x2e2e1a38b3114a2 0x1cf245dc8bb0f95) (w 0x2e560fb8b9504b2 0x1c7e296871f0799 0x1f3c3e988b90e2d 0x1cc5854be78fa2)) (q (w 0x1dfc3a287c70ed6 0x1dae1a0819c8e8b 0x2e840ce47c78686 0x2d12116c22d0682) (w 0x10925d0c19903ca 0x2f5c55744258816 0x1f2c29b879e97af 0x1f345ef87c897df))) (q (q (w 0xa225efc7d30f9e 0x2aec4e740038006 0x132414c86070aaa 0x1c7c3e542898a9e) (w 0x1f343e487d10fa6 0x1fd43e6471f849e 0x1f2a5f9c18917e3 0x1f3c3e687d3027a)) (q (w 0x1f444078715027b 0x207a5fac3630662 0x207e3e9859f1002 0x1f4417387cf0f9a) (w 0x2fe638f8bf517ef 0x1ebc3b980811631 0xb6c46985889633 0x167c4008275083e))))) (q (q (q (q (w 0x1f4c3d782e11762 0x1ce43e787cd0fa2 0x234e0c480f917e6 0x268c40781031041) (w 0x1ebc2cf880107aa 0x1f443e9874d0ee6 0x234c3e787cd0f92 0x1f42410cbf90ab2)) (q (w 0x207e3e787cd103e 0x1732410cbf71041 0x1c2405585cf020a 0xb6c37886eb0c66) (w 0x20843c241058816 0x132454e89cc8c67 0x25e43de46eb8532 0x1cea410c7d31172))) (q (q (w 0x20824bcc7d704b2 0x4e419881150296 0x2ca40058363136a 0x1e0c5dc8b2b17ae) (w 0x18ce31982990dd6 0xb8c14781b10339 0x3e45fb8adf05c2 0x13c408246eb8c66)) (q (w 0x1de43bd87748f07 0xd0454683268ef7 0x35c0cf82430ef6 0x153414782e105be) (w 0x4f23bdc7250d8e 0x1c543bd83630662 0x2f14126477b901e 0x35c07d800b0412)))) (q (q (q (w 0xb8c14b828f0a9a 0x12fc26b819f05be 0x1f943ee8a130efe 0x1c9436387ef0fd6) (w 0xc9c06b8a8c8fcb 0x98c56b87c705c2 0xb7c190848e8fdf 0x25740d884930ed2)) (q (w 0xd8c19883450f8e 0x146c1d181ef0fde 0x1df425f852d1356 0x1fb43f487db0fc6) (w 0x18cc56f87e50ef6 0x251c40787150dd6 0x286a375cbf71372 0x22dc4e6476986de))) (q (q (w 0x181c14c8a690492 0x18cc2ad84c90dd6 0xa6438f8bf48c0f 0x18ce30382ff1546) (w 0x1e143e687f51631 0x15642ad8191030e 0x181e30382ff0c66 0x18ce4a781d913fd)) (q (w 0xdd2375c2630339 0x68c40b469d8d3a 0x22e44ae452f8a5e 0x2d223bdc3310e3f) (w 0x1ef40e480a704b6 0x6743a687390ee6 0x6341aa818f030a 0x17bc27889090ef6)))))))) (q (q (q (q (q (q (q (w 0x22e23bdc52d0662 0x16741ff877b06a2 0xd8c198895d0bde 0x1f2c29683cd049e) (w 0x192c37387150fa6 0x181c264864f101e 0x11a3bdc7c917f2 0x1dec3e6404783ee)) (q (w 0x1f96303879e8ef7 0x1ce43b980a7096d 0x29e0c781850f7a 0x29c45c8aff0ec1) (w 0x16741ff89090a5a 0x1c1438a85710b9e 0x193c40786ed0c96 0x132429687e50eae))) (q (q (w 0x13c43bd82e717f2 0x1f343e487d30f96 0x156c3c240a78fa2 0x1f961ea87728ef7) (w 0x1d3446987af0206 0x207c22f8bd30ab2 0x181c053878517be 0x18ca081c0a70ab6)) (q (w 0x2045f647ed9732 0x1fbe3b987af0ec2 0x156c2ac8785011a 0x23605386070206) (w 0x68c262410397ee 0x1a64349861f0d82 0x27c23184610b52 0x1ebc40382190b9e)))) (q (q (q (w 0x1f240ce874d1002 0x1bb440c880f0e0a 0x14542c0809f8eae 0x282457c44c585ce) (w 0x16a640a86af0632 0xbf417f82f70989 0x156c3c2808d0ab2 0x1f4c3e680a70206)) (q (w 0x40e0cc8b5e811b 0xd561aa826106c5 0x118c2308a2103a1 0x2f7c2cf82f505e6) (w 0x1c5440f87cf0e9a 0x1f2440786ed09e2 0x1f34046818d0eae 0x2f543b941d18fa6))) (q (q (w 0x6143e687f50e72 0x1f32179c785031e 0xbdc17f82fd013e 0x23428a82f305ce) (w 0x156c3c285590b02 0x1f443e980a703a2 0x27e1278b18811b 0xcc452083630312)) (q (w 0x203c38a813d0aba 0x1e1404685570f96 0xcf430f40a78fa6 0x1c5434c8845027a) (w 0x118c230849b0dce 0x267410c8bb3101e 0x1d340ce852d0b3e 0xb9c3e587610f9e))))) (q (q (q (q (w 0x1f4c17e82ff05ee 0x2342ab80a70f0a 0x29e046855f0f9a 0x1d843cf833b17cd) (w 0x964212413d8fa6 0xbce17e8a6e83a3 0x3cc0ce87010015 0x2f0455d8a9d01f6)) (q (w 0xbd62ab82990abe 0x1d843cf8a1f0f95 0xc6219ec7850aae 0xcf2212c33b0236) (w 0x1f3404680a705ea 0x29e046855f0fa6 0x1f3439c87f50e25 0x63c3e987cb0f5e))) (q (q (w 0x29c04685570aba 0x1e7c5cb87ca814f 0xcf6524836c85eb 0x1f44046855f014d) (w 0x11da053c553011b 0x1ad445c87bd0dea 0x161402886fb16fa 0x297c00589530c72)) (q (w 0x2cb413781df083e 0x103c1718b711762 0x1f2c25f80f90626 0x289224dc7c90a9e) (w 0xb9c4098a8908be 0x167c25f80a70936 0x153c3e487cf0f96 0x29e3e980f9011a)))) (q (q (q (w 0x9d42cf84bf1679 0x1f243e787cb1372 0x29c0c982ff1546 0x29e046854f0fa6) (w 0x162413a8a730ce9 0x267422f8459083e 0x35c5b882e70b3e 0x26e403988ef116a)) (q (w 0x1e143b987390f9e 0xd140c287d31296 0x5e2053c08d014e 0x126e17080d717d6) (w 0x1ebc22c80d707a9 0xb9c4ce855308be 0x161c20f82750936 0x12fc43c88ef0b0a))) (q (q (w 0x1f2c39489b90b3e 0x1e143b987c90f9e 0x153c05381890fa6 0x107c24540a7811a) (w 0x22fc544851f022a 0x193c31484bf03ee 0x124c26889b9128e 0x167c19d813d0e2e)) (q (w 0x1f4c3e487cf0ec2 0x4f63c281850f3e 0x173c3a684610d75 0x126c17382ff133a) (w 0x147c1e4827504fa 0x7dc2ed85330b0e 0x1f3c3e5859f097e 0x1e7c3e987c90ee6)))))) (q (q (q (q (q (w 0x1ca443c880f0e0a 0x1e144dc88ef128e 0x29c046813d0a9e 0x257c5f740a78fa2) (w 0x2342a880a6827b 0x122e32987bc814f 0x14dc4a28275024e 0x1d843e5833b03ee)) (q (w 0x1e14264879f0fa6 0x29c04682890a9e 0x131628b87bc8937 0x35c0bb84a3022a) (w 0x1cc39488b510f2 0x6143cf87730e72 0xa243c2849b031e 0x6ba053c08d014e))) (q (q (w 0x18d433686570002 0x87c15681cb0003 0x20f44ef831b0482 0x191c42c880903ee) (w 0x29a0d7c1310c86 0x40a053c08d0aa2 0x1554053410385fa 0x2a7457e408d811a)) (q (w 0x296c00540a7868e 0x3ec0798b370326 0xd8432f8bad01da 0x23405385bf068e) (w 0xa264f78b588397 0x29c2df81cb083a 0x31a0e5c08d068e 0x1564264821305ae)))) (q (q (q (w 0x2c9c526832b00a6 0x2341a381cb0532 0x67417b8b708397 0x126e1a3894b157e) (w 0x2c06380f506fd 0x166c02982130d7e 0xa6459384c90656 0xd1c0e5849b0a9e)) (q (w 0x91445b40f5811a 0x54a0e5c347167e 0xf4456082d91666 0xbf45988b8b1406) (w 0x15840e5841d13de 0x23407a855b068e 0x8044ea819c8397 0x2c9c2648a430492))) (q (q (w 0x15540e5855b0532 0x3d6046834701ea 0x9d408d81f71389 0x1d843cf87cb0ee6) (w 0x6640c78189139e 0x1e141b086330fda 0x168c29741cb81ea 0x118423185db09ae)) (q (w 0x200440384bf0b9e 0x1f443a687cb0432 0x6743e687cf0f92 0x1c244dc89470f3e) (w 0xbfc17e87250d8e 0x1e141b189ef05ce 0x278a0e5c1cb01ea 0x1f3c3e487cb1002))))) (q (q (q (q (w 0x1c940cf86c70f9a 0x3d40e5835d174a 0x1fb40c48b188397 0xdfe3c2824f06c2) (w 0x16fc1bf828906c5 0x23407a81cb0ab2 0x3e45d587728513 0x15642df85c101ae)) (q (w 0xd6407a87850396 0x72e046828906a6 0x18643b988d91389 0xac429880f904ea) (w 0x173c1e682e305be 0x1bb40cf81a30356 0x182402384170e12 0x20040fb864f0e4a))) (q (q (w 0x1f343e487d10f96 0x28444e740478f3e 0x2bbc2ce80468347 0x3d43c28363049e) (w 0x164448e4047811a 0x6141c8842f12d2 0xa262648a3f01f2 0x1ef41bfc27513bd)) (q (w 0x173c2ce83ff0b2a 0x193c39286290e12 0x1f443e587731002 0xa24264879f0f9a) (w 0x158c02382e705fe 0x2340e580f50f0a 0xb8c0ec8bdc808f 0x1dc2144c0f9030a)))) (q (q (q (w 0x1dd43a3872f0f06 0x27a1e6c7790efa 0x11c2ac83630512 0x27e0e580f50f0a) (w 0x2ae403b859d0209 0x1d340ce87391002 0x2fcc3e687d10f5e 0x35c1f541058312)) (q (w 0x192c5ae81790f7a 0x2ae42ce85cf0e1e 0x1dcc0ce88010102 0x1e7c3e687d10f5e) (w 0xa9c5a083cc8513 0xbf40828288879b 0x27c17382f705fe 0x3d43c280470ab2))) (q (q (w 0x4f2023c08d0396 0x46c4a2409f81f2 0x1f2c3b9876103ee 0x27e3c2809f0f3e) (w 0x1ebc39c88011799 0x15643f781890f9a 0xcc41ac835d013e 0x72c07a8785008e)) (q (w 0x24ac4304047811a 0xb9c4a6409f848e 0x4163e4819d100e 0xd4c17b809f13c9) (w 0x3d408181050336 0x1f3404680470fa2 0x1dca04fc0470ab6 0x3e43cf8761135e))))))) (q (q (q (q (q (q (w 0xd8c171835901ae 0x21e417e82630362 0x2bb43e881050e52 0x11c2ad809f0992) (w 0x27e3e6808d01ea 0xb8c1b7819f114d 0x41607682ff08b6 0x1ef408a84a50d05)) (q (w 0x26bc4d6885d0ec2 0x116c06b80f90ee6 0x23bc36384d506de 0x26e43928879128e) (w 0x20043e784bf0e52 0x117c3cf87c90f96 0x234023855b013e 0xe7c3de413d81ea))) (q (q (w 0x116c513842f06de 0x1ebc07c818908b2 0x1bd420383ee8397 0x1844217836f0c92) (w 0x37403d845908b6 0x26bc0bb80d701b2 0x1312144c7af0236 0x27dc08a813101ae)) (q (w 0x1d840c787390972 0x118c0e587730512 0x1b1c082874d08c2 0x1ca439288790d52) (w 0x156c3cf87cb0f5e 0x1f243e8856108be 0x27c02380f5027a 0x49c41940478f9a)))) (q (q (q (w 0x1dcc1ea8be8813f 0x2522082c0d701f2 0xbf44a582e10662 0x1e7c08280e90d42) (w 0x11c046854f0f96 0x11c2aa80f50f0a 0x2342ab80a6808f 0x163422e40a7808e)) (q (w 0xb5c06384e71636 0xcac02982130c7a 0xd1c0538299164e 0x29e04680470aae) (w 0x2fcc39c80771079 0x67c05c40c78312 0x12dc12080d70f7a 0x31c3b9808107aa))) (q (q (w 0x1ca4327887910e6 0x1e7c0fb855d0f5e 0x1bd410b40b98f0a 0x1ce4513842f00ee) (w 0x3e40c48bf3168e 0x31e2ae87af0f9a 0x3a604081af16b9 0xc6c18e83330001)) (q (w 0x94c0c787610236 0x202411e82570fea 0x1c9c321864710b2 0x10bc5a380d702f2) (w 0x1dcc04080e90f7a 0xbe42ae87af018e 0x1e7c0fb80b90b02 0x29c3c287cd1176))))) (q (q (q (q (w 0x23402384cf058e 0x11c2a880470abe 0xb7c12183288003 0x236100819c808f) (w 0x29e196834d16a5 0x29e053820516a5 0x123205cc42b0b2d 0xa6c4ee40c7894a)) (q (w 0xda42208a0081d3 0x275a07ac627086e 0x13c42041058192 0x1c1c2413d8e1a) (w 0x72e0a289bc835f 0x243205cc5b70171 0xedc24442438536 0x5c642d81708513))) (q (q (w 0x23e2144c2890755 0x2bc42b842d7897e 0xe1658e862285f3 0x1fca0e8c07703a1) (w 0x22fc3c3439f9236 0x25ca1f5c7910eb2 0x23a21f4c5b107d2 0x50c00543ef84f2)) (q (w 0x118e106800a88c3 0x25607b80950305 0x1faa24dc029101d 0x20ca251c60f0c16) (w 0x291c3e044c58d3e 0x7c00d845a89cf 0x182c30687e8803f 0xa409884788a2b)))) (q (q (q (w 0x168e20f86b88a5f 0x16fe4d686b10a5d 0xe0a2e0c69f0a5d 0x3e4420845b003e) (w 0xe0e04083da803f 0xa4093833b10ad 0x1dc10b46078752 0x18e601480008c67)) (q (w 0x12aa303c1f70c0d 0xcd2324c36706d2 0x1f2a19ac0290352 0x131601487af098a) (w 0x261c32fc18f0e71 0x20cc35b866d8c96 0x4c424987af0f96 0x19b432746838ee6))) (q (q (w 0xa7a336c0290262 0x30434a46bb8866 0x177426f85928d2b 0x18a41bf85948d7f) (w 0x20cc36d86b7097a 0x1aea1bfc1310752 0x17842c98595060e 0x1dc236dc9fd0d83)) (q (w 0x1afc22b45c18b82 0x128e25187f08df7 0x1dda380c91f0f99 0x614341470f946a) (w 0x1dca341c4af0f7a 0x153c3e6472f8cda 0x1ebc0c2872f0c1a 0x1a0e25786830f7a)))))) (q (q (q (q (q (w 0x1cbe3de8b5d0ee5 0x1f4a2d1c5a313d5 0x2ddc22d46838d06 0x7e00f80f902aa) (w 0x1d820aac6b90f95 0x49c3b0409f813e 0x26e444a809e8e8f 0x25d43b947578052)) (q (w 0x166a3acc7cb0dea 0x1dc622c83fb0182 0xa44dc88950eb1 0xa4297870e8fdb) (w 0x1fbe24987ec8e1f 0x5d234fc69f0e1d 0x2b0a3f8c02910d6 0x267c3b047f386ce))) (q (q (w 0x2c5c44848158052 0x1dca40bc31904ea 0x1f2c3de87af06fe 0xd4c14f801f06ff) (w 0x10cc2ca8a3f123a 0x1e142a884c90b26 0x124c34183130aaa 0x1d5c3d7401f8fe6)) (q (w 0x124c3de889f0f96 0x164a00fc01f0eaf 0x157c26486810d76 0xcf619e84c88d77) (w 0x207e1b483670b26 0x15543c2818506fd 0x1fba1bfc01f0926 0xdfc00f889f030a)))) (q (q (q (w 0x1fbc47b87c08fdf 0xa7c3c28595097a 0x2e3c44f80010d76 0x28dc40f843306fe) (w 0x7c1ac86010a56 0x7e01483130d06 0xa7e28889f50afd 0x1fcc2f6837f92a2)) (q (w 0x7c2dc88e70bee 0x5543de46bb8d06 0x1d5a3e0c41f0f5e 0xcf43b846bb8d76) (w 0x1d5e4158784867b 0x198444a852f0f79 0x2040d487570482 0x1dcc3e487af0f1a))) (q (q (w 0x1fbe2aa85510f0a 0x170601485c10f59 0x1ef4014889f0d3d 0x6143f7889f0b82) (w 0xc4c249833d083e 0x1a0c35d84a90b6e 0x9ac2bf433d803e 0x24ec1c7819d0b83)) (q (w 0x2b3a1c7c55108ae 0x1ef4014870f0262 0x1dcc040838f083e 0x1e1435080d701f2) (w 0x227c3d785551296 0x1aec51b833d0002 0x7c2fb88e70b72 0x7e01486830926))))) (q (q (q (q (w 0x107c3de889f1029 0x153c3f985571392 0x1dd219ec01f0926 0xe3e3be877913a6) (w 0x1ee43da89d30f61 0xe3c098817b0102 0x1ca439288790d8e 0x12f40c287bd0052)) (q (w 0x115c3b880d706de 0x227c189878508b2 0x156c19e85570a9e 0x14bc3b9438f803e) (w 0xa444f87290d6a 0xe3c20f81850f7a 0x7c249833d0a9e 0x172c2e48106867b))) (q (q (w 0xe3e2a7889e820f 0xa400f833d0002 0x20406f817a803f 0x1e343b9874d0262) (w 0x1b241b6417b8052 0x13241ef850309be 0x6741e08ab91086 0x17744c886db060e)) (q (w 0xc4c00f85b11102 0x27c3d7401f8d06 0x124c4dc88950f96 0x19e43c6409f8052) (w 0x165c06b80f904ea 0x204c20f859d166a 0x1ebc24987ed0d72 0x144219ec0290f96)))) (q (q (q (w 0x16b40e4819d04d6 0x247449c85b91282 0xcc419b83330d66 0xf7c09388571066) (w 0x1d843ab86f5078e 0x1ebc3e587f3095a 0x124c2aa87850fee 0x1a0c00f84470bce)) (q (w 0x1e32199c0290aca 0x1f44000833d05e2 0x1ac40bd433d8052 0x1e143d781850eb2) (w 0x150c2e0417b8aaa 0x252c576819c89bf 0x124c2a8817b0992 0x1fdc1cd84df06b2))) (q (q (w 0xccc254846706da 0x5ee341801f088e 0x27e0bd889f013d 0x12a4235833d0e99) (w 0x5ec44f809f146e 0x27e341801f08be 0x164c15984bd163d 0x167421e87050d8e)) (q (w 0x107c4d1880f0e4a 0x20543e48801078e 0x16042498557095a 0x1f44223845f0bce) (w 0x1ebc2a787cd113e 0xa4341801f013e 0x180429582f882f7 0x203c2ce82e70dce))))))))) (q (q (q (q (q (q (q (q (w 0x1f2440089a3100e 0x1f340bd83590aae 0x27c3e8854f113e 0xa4341801f08be) (w 0x205c3c2409f8f7a 0x215c35b81f70c52 0x1d8437a81271066 0x5ee01487af0f96)) (q (w 0x141a159c1270b51 0x124c0bd42f98a0a 0x16c4223891d0662 0x1ef400f809f0d06) (w 0x27c2348683146e 0xa4159417b803e 0x2ac01581608567 0x2fcc39c8a2700ee))) (q (q (w 0xcce3e687af0312 0x22540258a090a5d 0x1dcc397864310b2 0x49c3d787850666) (w 0x1d84159863b0c5e 0x1d340ce81c90ab6 0xd4c2d88ab9002e 0x24743de833108da)) (q (w 0x1a0c2d884470926 0x28dc0bd801f013e 0x1a0c00f809f08d2 0x12e09b89b8803f) (w 0x1ae44a3859d13d1 0x27e1d489b91766 0x4de4bf896b1039 0x128a04fc029013d)))) (q (q (q (w 0x14245b5417b8a2a 0x6a439842b39452 0xa5404643338e76 0x11ae34b8870867b) (w 0xcaa251c0290cc9 0x2e9a19ec32d067a 0x107c38545078052 0x1456014845908b6)) (q (w 0x14be0de80fb12fd 0x1f243c683830ee5 0x114421043838052 0x132439585a28843) (w 0x1eac3d4860b0aa2 0x7c249879b0f46 0x202441784788b2f 0xa9c4dc8609112a))) (q (q (w 0x93c13881850f0a 0x12ac1ec83df053e 0x27ac20f8649113a 0xd142a884c90e56) (w 0x12bc2aa84930b2e 0x20d4196429f8052 0x1dcc0b281a901be 0xd143e4878d0e9a)) (q (w 0x1e141538029031a 0x15443cf818f030a 0x11e6257801f0aaa 0xd1423c894b16d5) (w 0x155414f85510f3e 0xa7e3de84af003e 0x1eec3d98b810a35 0x165e38087d288f3))))) (q (q (q (q (w 0xa645a781b505bd 0xea451386328b47 0xa43e587cd0e72 0x1d4c06f8b648b53) (w 0x170601487930ef2 0x108614c8421132d 0x16a2188c18d0621 0x7bc2d4c7cd0fea)) (q (w 0xd140b2818f065a 0x157c2e4c7850f5e 0x12bc00f87bd0f3e 0x4d438345cb853e) (w 0x5ec0aa87ae8c5f 0x27ac20f829f0926 0x1ef42e584c90e56 0x1e94306809e82ab))) (q (q (w 0x124c3cd87a30f56 0x5ee104800a813f 0xd1458981650679 0x7c04f85c9067b) (w 0x27e0aa829f095e 0x27c3ce833d095d 0x172c2b18155003e 0x5562ad809f853e)) (q (w 0xa7e22184471391 0xe0a19ec54f013d 0x1ebc0c785c10fea 0xa439488790f0a) (w 0xcf40c2889d031a 0x554257809f0aae 0x110c22687e082ab 0x22740008154867b)))) (q (q (q (w 0x6a43c940018052 0x163431141558fae 0x7c3cf458d9392 0xe0c0c787f48b83) (w 0x1f4a1c1c7af0f9a 0x1e141c185c996c6 0x12bc2ad81850a9e 0x14a21c1c09f0aae)) (q (w 0x163456480fb08c6 0x59c4c14137826e 0x4dc2108527164e 0xf4c1ef8649095e) (w 0xcf4255854f0ab6 0x27c00085570706 0x1d2a000c01f0f3e 0xa4392409f95ce))) (q (q (w 0xa44358b64826f 0x19fc06b8a5882cf 0x107c3278b350b36 0xcf601484930d72) (w 0x1dca1c1c46b0b35 0xa43b087cb0096 0x59e06f81668097 0xcf63de833d0f95)) (q (w 0x10863b981670e99 0x59a231c64b0db9 0x1ddc3ea87510352 0x11cc3e089c88957) (w 0x2a257c187113e 0xf441958209029e 0x53e1a384330b22 0x11cc2a681110839)))))) (q (q (q (q (q (w 0x2474257814f1392 0x1554084829f0eca 0x17041a384930abe 0x7bc52841118002) (w 0x2d1c0c4817d0b52 0x1ef43e586b9083e 0x154444f87850926 0x218457789be829f)) (q (w 0x53c3d744af868e 0x44400085c1030e 0xf641ef837e829f 0xa7c2b18765095a) (w 0xdfe00083470992 0x227c3de804b0f5d 0x4441bf8551029e 0x1452025c5c10926))) (q (q (w 0xe8425584550752 0x67420e81e705ce 0x88c55385770af6 0x4462648765068e) (w 0x53e1a386e507a1 0x88a025c7f30095 0x149c29083d10b1e 0x2fcc3c1873883cf)) (q (w 0x6243e487cd0e9a 0x1ebc3db889f0fa2 0x61c2a7855b0312 0x10cc2c8814e86ff) (w 0x1d845858772829f 0x8f433388790f7a 0x1074127826d054e 0x53c4e48473060a)))) (q (q (q (w 0x7bc103819d06fe 0xf7c1e9859d0a52 0x28fc3f984ad123a 0x156c3c281e70eca) (w 0x17041a3804b0aae 0x258c276414f8002 0x2d1c23580fd0736 0x19bc195858f0b22)) (q (w 0xde41a384af02ca 0x28dc0c2818d0aa2 0x1e34088809e86f3 0x15ec20e82e70ee6) (w 0xe0c2c882230af2 0xa9c3d782750992 0x27e01485550f0a 0x1f243c681a90841))) (q (q (w 0x674137841d05ce 0x27c3fb839b09be 0x63c51b85550f0a 0x13243b281650656) (w 0x6141bc87af068e 0x124c00085c1029e 0xb9c19e878c813f 0x158c44f8245083a)) (q (w 0x59452887af013e 0x53c1bc84c90952 0x173204fc5c10002 0x11d432287091076) (w 0x35c1e6872716ca 0x164c59a845f0b3a 0x1ebc15381ef08d6 0x63c528832b043a))))) (q (q (q (q (w 0x79c3c2889f02ca 0x27c2ab855b0a9e 0x53c2548185031a 0xa400085c1068e) (w 0x4460f08ab2813f 0x1f3439c811d0ee5 0x4763de87610f96 0x247431184430df5)) (q (w 0x88c1ef8a750fe6 0x16c42e08017068e 0x2f620a7c001013e 0x2af44c783071406) (w 0x129c1a78aa1146e 0x27c2d8814f0952 0x2c9a04fc0010b82 0x12a029caa500a6))) (q (q (w 0x27c14c832b02ca 0x12e00085c1068e 0x82c2a785571499 0x1704025829907a2) (w 0x672025c09f0002 0x14c1a4834d0b46 0x1f84219852f0016 0x1c64440414f8b62)) (q (w 0x53c2648b79169e 0x16c40df82990fc2 0x404f804b0f3e 0xa7c4824001803e) (w 0x1ee200fc0011392 0xa40ba404b8ffa 0x53e0148178813f 0x5ca0bac02902ed)))) (q (q (q (w 0xa423d41738052 0x5e6014847682ef 0xfc20dfc02908fd 0xa41f941e18052) (w 0x87601483f483cf 0x22c2111c0291169 0xa44ce429f8052 0xd3e01489ae867b)) (q (w 0x193a1bcc0290cf1 0xa44dc437f8052 0xf3601487288707 0x27121f8c0290c11) (w 0xa442e43f38052 0x10860148a1487eb 0x2422235c02913f5 0xa440d44778052))) (q (q (w 0x11fe0148a8888f7 0x1c8a10bc029042d 0xa438b44a78052 0x13b601488568957) (w 0x1c4a28ac0290eb5 0xa401745278052 0x14be0148536805f 0x44a29bc02910cd)) (q (w 0xa420b41138052 0xf6e01483da882f 0x27da2c6c0291289 0xa45c8458f8052) (w 0x16a60148ae68b47 0x201a2e0c0291385 0xa45d945cb8052 0x188e0148bcc8c13))))))) (q (q (q (q (q (q (w 0x1d7a319c0290e4d 0xa439b463b8052 0x193e0148aa88c93 0x2d92332c02916d1) (w 0x2dbc1e640298052 0xc3457a88e48cf3 0x1a0e00b81990a12 0x238234bc2910339)) (q (w 0x49c276469f8352 0xc5c2f485da89db 0x20f43308859128e 0x1922f4c4bf03ee) (w 0x2a0a032c09f135a 0x1a8620e8347060e 0x23c435083070119 0x1d40a7408d883a))) (q (q (w 0x1ade0cf829e8d67 0x85a35dc76903cd 0x1aca364c3a903ee 0x24ac2f046db81ae) (w 0xd1c11646e585f6 0x192c36d82e2845b 0xb6c33486f1033e 0x124c4ae46db8102)) (q (w 0x1c2e23e850e8df7 0x53a387c11b02e9 0x1c5e03987139532 0x1c6617d892b1439) (w 0x10ee21d80b50d21 0x5cc348c64b06fd 0x1c8e514863882e7 0x352392c1431601)))) (q (q (q (w 0x5ac22582bb021e 0x24196832b0092 0xe7401940498272 0x43e0fb83f281ab) (w 0x2a120b5c2590ff1 0x2fc19742bb960e 0xcc437d40bf852e 0x1a8e35181e08df7)) (q (w 0x271a393c30305c1 0x1f8a394c4030ab2 0x1ac40df4737897e 0xefe1e983be8d63) (w 0x1dca3a5c23f0f09 0x6de39c87cb036e 0x332310c6211505 0x902066c1a90506))) (q (q (w 0x13223acc1e110a6 0x1dc10b44dd89ba 0x150429d83aa842f 0x78444c89868a77) (w 0x19d406281828eb7 0x3bc00480070136 0x19d6039817481df 0x19631d80650f39)) (q (w 0x18ee4ed8a950001 0x1d7e2c386f7026d 0x14da3b2c6ed07e1 0x104c1c14497892e) (w 0x14de1b78a768827 0xcb2315c62b07e1 0xafc57b4769868a 0x1dc61838b84857f))))) (q (q (q (q (w 0x26ea3c1c93907e1 0x1e4e296860d0936 0xa323cec0c90545 0x2c4c0ce47a985d2) (w 0x218415e8ad90f57 0x16f443047ad8402 0x1bbc30047c18336 0x2bcc5b643498692)) (q (w 0xea431547e1943a 0xcac35e83288c57 0x153c4188b930d7b 0x233a14ac2950336) (w 0x1fb611f8241172a 0x1a623adc0750eb5 0x129a203c409080e 0x53424644098b3e))) (q (q (w 0x2e641b1414d8912 0x11f428b8976894f 0x1fbe44f863888fb 0x9323fcc3430651) (w 0x147a3fec04d0a9a 0x4c43d247838f06 0x83451747c38f86 0x17f42a547258e4a)) (q (w 0x1b6444f454b8462 0xa0c1f945fd913a 0x8f40a78b4087e7 0x1092400c8730c96) (w 0x46c0b8480790b6 0x7dc20b4171884a 0x1a8e3518572901f 0x240a48a5f0de5)))) (q (q (q (w 0x204e06f86648293 0x19a2f1c20d0bc5 0x2a440c148158366 0x206e039829e902f) (w 0x207e24789070921 0x7ae0f589250159 0x4340c980850015 0xb8c00d83450302)) (q (w 0x1dca0c0cb4b03be 0x35c410c5c90446 0x294c0f2841d00d2 0x20ae51482d90532) (w 0x2944584837d0a25 0x2c8c04c809d009a 0x2ab456f840f044a 0xa644fe882b033a))) (q (q (w 0x27616c801b051e 0x2c8c04c804d1309 0x6745568adf044a 0xdf616c801b051e) (w 0x200c04c804d14a1 0x35c41088f11646 0x6c1be8a5300d2 0x10740c040998532)) (q (w 0xdf404c82631626 0xa3c14b8299013a 0xe6c502409985b2 0xa645a5850f06d2) (w 0x23c04c409d851e 0x1bdc49385de811f 0xdf614b800a8303 0x1baa289c31f0f89)))))) (q (q (q (q (q (w 0x144e289824d15be 0x1f22375ca5316d5 0x8a410947c59156 0x3ec1be4229815a) (w 0x5c3f086ea81f7 0xb642aa828f0532 0xb74147851286fb 0x1bae07c809905b2)) (q (w 0x1e12222c445086d 0x79404e46eb8dd6 0x2d2c047855f049a 0xb7416c828f0532) (w 0x23e07d820906fa 0x1223f0ca8f0ac5 0x1f8453a80498952 0x4e652d8139014e))) (q (q (w 0x29dc2b1820d1509 0xf4c1ef891d0baa 0x158a401c36b0942 0x18142ea853d14ee) (w 0x29d422988030c06 0x15143f0819c8bab 0xdf43758237051e 0x1f8459d85488fc3)) (q (w 0x1bac11b81390baa 0xa6416e80fb06fa 0x14f45c1819c8a93 0x1794302854914fe) (w 0x4e42ea85e10b76 0xdf43758237051e 0xb6414c82dd01f6 0x83610682ba8a93)))) (q (q (q (w 0x1dcc3e585070f79 0x141e04087728577 0x4540a587af0576 0x17dc1068493065a) (w 0x152416e85d50bc2 0xdf437582370272 0xa6407d80f905b2 0xc9459c80a68577)) (q (w 0x4e42ea85e50576 0xb6407d82dd0532 0x4e61be86eb046e 0x35c3d785c90fc9) (w 0xaee1be86eb01f2 0xd1c15d41398272 0x289c3e641398272 0xcfc11c881e8577))) (q (q (w 0x1dcc2e483f5115e 0x35c18f8321068a 0x26409c837d000a 0x8e614b80fb01f2) (w 0xd8c0f2855d0139 0xdf414c8b4b0472 0x8e614782d90272 0x4343f989190bc9)) (q (w 0x211c0a581930c0a 0x10740538b870696 0x1240c940a7868e 0x7945148bdb14ea) (w 0xd1c20e80a7032e 0x144c11c841d1646 0x3ec16e828f0132 0xb6409c80f906fa))))) (q (q (q (q (w 0x2661fa87728093 0x114c02c83dd0805 0x2d2a053ca750766 0x2a6a07dc3030a12) (w 0xc0c07d82e31686 0x1241478299033a 0x43634884b681f7 0x253a09cc52f0f95)) (q (w 0x206a088c1d90222 0x1e7a11cc7390fea 0x1dc11941398272 0xa5e3cf87390f96) (w 0x1d820dbc1b70f79 0x1f2c3e987af0c0e 0xc0e45c879f0f7a 0x79a1a5c7570f3d))) (q (q (w 0x23740ce437d8816 0x1fd40db41db83b6 0x1d8408d8098836f 0x63c0c487730f3e) (w 0xece07c87728133 0x1f343fa829f0ee5 0x26606b809887bb 0xd3a229c5b115dd)) (q (w 0x1c5c1d944b7900e 0x1f343fa87cb03ee 0x35c2ac879f0e72 0x203a04cc7850132) (w 0xb8c3fa83f7033e 0x1e7c31c83010132 0xfde0c487850f9a 0x4e2289c1d9173d)))) (q (q (q (w 0x144c1b183310ab2 0x264170827505c6 0x4e63c286390602 0x4e415e855d1189) (w 0xc0404c82e105c6 0x128c11f41398c72 0x4e439c87f500e6 0x67c3e683f70ee6)) (q (w 0x18e4180809905c6 0x26650c87af0f0a 0xb1422580bb01a5 0x2ee2de835315ba) (w 0x5440058087014d 0xfb40798451029a 0x8444628b9d1396 0x6740d881b503be))) (q (q (w 0x2ec4b6836306ae 0x15640c781910312 0xb8401087af0b92 0x29e04c8301122e) (w 0xe6c28785570f81 0xc0415c8a7d15ba 0x26444f80a70b92 0xd5c1348a6c8177)) (q (w 0x4e405d819c8273 0x2ee04c889f0b92 0x16743e787c50b0d 0xb8c2ae88c5173a) (w 0x21e437b834f01ae 0x46c18c86890d0a 0x1e7c3b087730ab2 0x9b41b183310f5e)))))))) (q (q (q (q (q (q (w 0x63c0c485c90176 0x227c18080a704ea 0x6dc3cf40a78132 0x1a411940bb8f0a) (w 0x2ec4fc879f0f96 0x1e141708275033e 0x15643d740bb85c6 0xa94062848d0176)) (q (w 0x2e7419889230bf6 0x7640da8363118a 0x29c17182e10362 0x28a05dc2fd0332) (w 0x77c1b189cb06b2 0x2ec17e80a703b2 0x10342828bc68147 0x28c4a787af02a3))) (q (q (w 0x28e17e81990176 0x6641718151129d 0x3cc06540bb85fa 0x9d446589028197) (w 0x1f9c25f80cb05c2 0x272c19883590b3a 0x1e141b188c5173a 0x7640da81df1072)) (q (w 0x1f7c05d81b10366 0x28c3da87a50ab2 0x28e17e80a7058e 0x227c05185c90131) (w 0x227c04c40a38132 0x10345d488808177 0xc045f1855d13fe 0x2ec05180a70f5e)))) (q (q (q (w 0x32e2de8b8e814f 0x156c180894d033a 0x28e05d80a3014e 0x238c3b888bd122d) (w 0x28c2e440a78522 0x227431c40998132 0x1ebc2a980988147 0xd440c784a68133)) (q (w 0x155c0d140bb85ee 0x279414782f7153a 0x16743e2875e81e7 0x68c57787cf04ea) (w 0x1ebc2ae8559155e 0xd1c31c830114da 0x1ca20a8ca190132 0x2e3400e8a0d072e))) (q (q (w 0x76401281c3045e 0x68c02482e3175a 0x29b418087af0aba 0x54444f8099068e) (w 0x2e8404e41519432 0xc0453689d1155e 0x231c5408722836f 0x3ec39382df03be)) (q (w 0x13240db8343033a 0x28c180855d153a 0x5443d785c90ab2 0x6c456d41df8132) (w 0x2b7c07d82df04d3 0x544051830103be 0x13944f040998132 0x245c02482e282a3))))) (q (q (q (q (w 0x2f0a147c30103bf 0xa461808a9b09c6 0x204ccbe90131 0x150c3028aa50906) (w 0x1dca152c997069a 0x89c548434d80e6 0x89c0ed434f817e 0x209c4cb41db9306)) (q (w 0x2405f80c3069e 0xb940ed8aa4817f 0x20720edc29905c2 0x76c208810909d2) (w 0xa6400380bf05ca 0x2b5446a83aa817f 0x16c42c941db90ea 0xa562aa8294844f))) (q (q (w 0xa2214cc4a115a9 0xed43ec4289914a 0xace5e482b285cb 0x193a1a7c60d0c11) (w 0x50c09e43518c1e 0xe5e0048724827b 0x1eb2106ca5b0419 0x11a423e420b8416)) (q (w 0xfb630785ca876b 0x2b8a1fbc60b0811 0x4fc1b242fb85f6 0x8362f1820c86cb) (w 0x1e120b1c46d02c5 0x141426444098102 0x147448082408897 0x129e4a5819c88fb)))) (q (q (q (w 0x1462271c5430bf2 0xcc41ac852b0e8e 0x256c30185ff0f3e 0x904269821c89cb) (w 0x1cbc0c4873900ee 0x1a9c49c88791496 0xc6c34386891012 0x1e7c1a58761024e)) (q (w 0x1814506833106b2 0x2bb437a84e509c6 0x155441887cb0f0a 0x28c04c83e50a9e) (w 0x134e3de85510f92 0x1d5c09389431495 0x6743cf87610206 0xcc41a9834706b2))) (q (q (w 0x68a272c7cb0132 0x27bc499826784ce 0x13944a5819d05ee 0x1b643e7854f0f8a) (w 0x154405187bd09a6 0xbdc13389ee89a7 0x180c29d84e30d1a 0x154404c83e50c0a)) (q (w 0x15e40ee83a084cf 0x142c515845108aa 0x76c21484cd174a 0x2641f282990756) (w 0x6741ae83470aa2 0x227c133835306ae 0xa2440a88fe83b7 0x3a4217814d091a)))))) (q (q (q (q (q (w 0xd1c2a884c903b6 0xd5c0ce835d06b2 0x153c44f826706a6 0x5360518639113e) (w 0x53431c84d3113d 0x1934335825e829b 0x17cc26482a483b7 0xd1c04c83e5157e)) (q (w 0x99e2a78a9c83bb 0x251c2ed852b17c1 0x8f43e78661097e 0x13241a587cb15da) (w 0x15443e483130a9e 0x93c1a982f70332 0x2794138873900ee 0x15543c280990146))) (q (q (w 0x99c3cf42998fde 0x99e3f785550532 0x28c1a381dd094d 0x77613387ef0aa2) (w 0x194c34682d90721 0x17f43958357154e 0x153c0a685510992 0x18e40ce8a7905fe)) (q (w 0x43f780a304ce 0x2641f2819d0bfa 0x99e31c8267029a 0xa663de86f509d9) (w 0x1d341d3810709ad 0x2e6c0f084bf0246 0x1aa406b87cf0636 0x216431b86c710f2)))) (q (q (q (w 0x198c33382e10b2a 0xa5c12082750cc2 0x7b439c819f00ee 0x15fc2028399082a) (w 0xa6424e88750a16 0xd642a585fb0ec2 0xbf44a5826f0662 0x13241a587cb04ce)) (q (w 0x1e140ee854f0f3e 0x28c2a887c90aaa 0x53424987ef0c72 0x28e04c83e50fa2) (w 0xb8416f80d70d6d 0x5361a98ae8820f 0x8fc4ff819f03bd 0xd8c3c2824f1566))) (q (q (w 0x28c1808357129a 0x4420eec1970336 0x4460cc80a30602 0x10740ec824704e5) (w 0x7b6051830103be 0x1e12133c2fb0339 0x67c0ce823f0362 0xa961f28a268533)) (q (w 0xc04282840d05e5 0xbce08882d98146 0x64a0a8c39302a1 0x3cc0ce42f78142) (w 0x107409c826d04ca 0xc0417b85c90e72 0x2124385426d8146 0x3b4427846d03b2))))) (q (q (q (q (w 0xc040ef85c9083a 0x210c1b240ed8146 0xd1c0f6822f171a 0x9b40c485c9083a) (w 0x28c18081df01da 0x13344ab87fa81db 0x66c4a6822f1086 0x3e4170809907ca)) (q (w 0x99a0f6c0a30602 0x7640f682730376 0x3e4171818906be 0x24a20f6c0a30602) (w 0x6cc0d88b9d01de 0x27941ab819d05b2 0x3e417181ed14da 0xc0404c83e50312))) (q (q (w 0xdcc47440ef8146 0x9f4143803709b2 0x1f3c005856d0436 0x2e74010819f0532) (w 0x2ca417082df0f92 0x67413a81c905b2 0xcc41ab83190636 0xc0404c8a6d13ca)) (q (w 0x7b63cf85c90146 0x446051811104cd 0x21ec3c282650325 0x6743e585bd107a) (w 0xc0408882d90aae 0x93c077879f0146 0x155c41e87ca8223 0x4444a681dd0f0a)))) (q (q (q (w 0x1b1c40481ed049e 0x190c322864710b2 0x3bc3b9870f0236 0x28c18085c90f3e) (w 0x1e12076c15701da 0x2644a681390f6e 0xb8a088c0a30602 0x6c408481dd941e)) (q (w 0x1dcc04087850206 0x28c180809901de 0x1dcc132840883db 0x155c51d80ef023a) (w 0xd4c4f285bd0132 0x2b7453e839b05f6 0xc0408881ed033a 0x3be30687d30146))) (q (q (w 0x2b5c0ce804701e5 0x10741a3811103b2 0x3b407781df0fa6 0x55c05183010c1a) (w 0x40c0d881dc808f 0x156c2af819d0992 0x3b60518301129a 0x158c50785210c75)) (q (w 0x253c440840d0736 0xc0404c83e505c6 0x1f32077c2d90146 0x9843a54047808e) (w 0x157849e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133605495619790),(1,17531416866987303042629638),(11,16980582641),(14,101167351849095),(15,8486497689285307252936),(17,14497235079),(18,1035937327380496551),(20,1288072927291629590),(23,4746623636261940145002764738748430),(24,2434173912501107104681488659439663),(26,616553988218233288327626342535),(34,8633913996085943459883),(35,131953677312029),(36,1121499123834839191),(37,9298276038911934242894),(41,1094478076094898315),(49,774704907479539853),(50,10552519497145680912406),(51,828762947891486858),(56,82209907568657337390530567),(65,126456051392551),(69,941365585442832528),(70,76473745659147929032982703),(71,76171513956544093009338519),(74,113810125045895),(75,986391134476787871),(76,1499214),(78,5111783786803820587637561634480296),(79,157232243359766),(81,2031799),(82,1080992568866095151),(83,9187573055373639606453),(92,139104530112690),(93,1080964528030990493),(95,133603213631635),(99,1139531116342124698),(101,1139547611030438069),(102,2353044271366085089298874074783786),(103,1950085030084952078),(104,120407194755214),(106,977373488317800582),(116,1094498968963309715),(118,1139512972588515503),(119,626470202290592349968926056614),(121,1139513522344337582),(122,73148498570856949995421830),(125,9298280512273448853676),(129,1089973376687399081),(130,116010826260627),(131,55617340012271044837761038),(132,1859759),(133,11437499272096421175334),(134,576510784042164238),(135,4722848400468722704410),(136,139100503253007),(137,316950431165883833704062992415),(139,1841989291971141638),(140,1058466323049701515),(142,72544183234975837208051791),(149,1824007878944710662),(151,1094478076094881962),(153,15975362285431414972430),(155,3440768),(156,1139547607204733073),(158,8080520683831348682891),(160,10067058759),(164,8634062628076712738963),(166,139104530170037),(167,157232243326990),(168,131957033328807),(169,1035943376841785487),(170,8855473083357954695207),(171,1360184405855092750),(175,15717511525130361974661126),(176,5760432126539666074735619711574022),(177,1121529912576123015),(179,23878351220449002249248793),(181,11142342353119804121105),(184,37781108803954885181751310),(185,576477796478664718),(186,157232243359758),(187,1558296054712582170),(188,1558296054712647754),(189,842269349062525062),(192,127248630037924704332562482),(202,222104838832168),(209,8486331036855090684078),(210,13651113095330943262770),(215,1089990970483851399),(219,623997044287575755876807925934),(223,1558295504352788506),(224,8670987649669068832938),(226,8929066404873044705419),(229,986402128519151755),(232,37783101309046414865981457),(235,8338914711901907861618),(237,4132304886632550826000),(239,1121499123901980838),(240,1504246261309063182),(243,1504246261309030414),(245,38718430767252305214373520923239219334),(253,102816216858778),(261,626470808745773039090908127403),(262,73148720008355277063020683),(263,1974374),(266,579413066993516285054074077322),(267,24181431311148993462222865),(270,1504245711217672206),(273,70370824732686),(275,1139547611231699154),(276,4746598883509989897574609851596936),(278,1121500223614935217),(281,32340979549720044529565710),(282,1630433370859986986),(284,52593586324462196417093654),(289,133605830877331),(296,136901546647657),(308,842273747377684647),(324,1053963273782313099),(326,34456525915544701768908806),(327,136901748514982),(328,623997044361407765418603765910),(330,133606837543093),(331,579412158749188159497031770150),(335,1771099121151404851214),(338,79172421165135),(339,927828394320977935),(345,9187564034977359650990),(349,131955220938833),(351,136904768463029),(363,35063092001903540909523014),(365,111225898279992691517685777),(370,76473229078273864857125019),(377,9335133467474465792169),(378,579418204928105504548642488367),(380,1121530463137398953),(381,76473745650164369345388712),(385,76170960693846115024601135),(386,12416549017),(388,1139547609419391129),(392,9150418326558640242845),(409,8486322008206566809616),(410,4722830383870988599310),(412,1751930493697449994),(414,563016481593032760),(415,986402131471908998),(420,1139540460647653546),(421,128655344123947),(422,86864572850191),(423,563013732679901276),(424,544997684231667760),(426,101166815223965),(444,576491542320398358),(445,11142189231282564939793),(446,12322933991431280402446),(447,3539072),(449,3408000),(450,623997044361407791259945992392),(453,131955422773392),(455,16644923521),(456,1117009269914534038),(459,73148682898672905106964619),(463,8966158071747785162956),(466,34759974995184208725999622),(469,8634067138824709456076),(471,98416425255046),(473,12282159134),(474,76171514100675225480020118),(476,986403230916870298),(479,995415378242396298),(480,16980091048),(486,3506304),(488,139100771729578),(490,576504186167091222),(493,4722830383871055749134),(494,594263812959955439800312578062),(499,842274297401966747),(500,1139547611231650008),(501,6369256027706776000641441565368346),(502,544997684231733304),(503,284742833647423240271369945094),(504,3473536),(505,4722884429266077171738),(506,70370824765462),(507,563016481593196636),(508,13356577678601401155658),(509,8966135548799832473746),(510,8080606234080112173199),(511,134156727894235),(515,1837530776011939919),(518,1139547611231748280),(519,132503702012077),(520,133605830647955),(521,576524531696025650),(522,132505379938449),(523,576487143736950822),(525,134705611301043),(526,139100771778736),(528,12322888955985366491143),(530,11585118260681968443421),(541,28110587807869520008265734),(543,7627107077052457967525339045756980),(546,1103514964244193426),(549,1121524965713928361),(553,76473745663680669208248497),(560,842260551895761030),(561,2973983),(563,14564294809),(565,100953275647418391828496463),(567,136903761952921),(568,7600896314770914394139),(570,9150620988537844391975),(571,563012083009781840),(572,896344759624742151614636867626),(573,4722884455657577693222),(574,32644945066118975328665614),(575,576524531696156754),(581,133605830836314),(587,8458366497383761163933457907425306),(589,3383424),(591,121510733349021),(593,2482304),(597,563016481593065532),(599,626472622282310626644030046360),(600,133605361385622),(602,4722776353870404902929),(603,4611951758295274070038),(604,576504185093308433),(605,1302544),(608,8195009592078595304595239553302568),(610,8634004038394227417114),(616,1974378),(622,15705383139),(623,1139543212446843053),(627,940906974040123966614305194044),(629,127007687237782),(636,13208413748962376736809),(637,2066283061724846407694),(643,86866720579599),(648,74962293209714411527602344),(650,10551803352778528759833),(651,133605360877718),(659,4612194984014454849553),(666,114852565094406983399596124),(667,1089998668675989575),(678,12081045679),(710,576493741612023834),(711,576504185093275665),(715,138554573144173),(721,1072128615400135867292757213198),(722,986391134678106271),(724,2066283061724846432270),(725,36272091640008663909163026),(726,37480832969660159670714408),(735,3394610782212584628246),(736,4722884429816101527578),(737,1135041812513587335),(740,16913399937),(744,990912328639283375),(745,1010267275345448851108805279782),(749,13355929156955920621615),(756,21436337017990776510984055863848067086),(757,133055739748507),(758,1139540462124204220),(776,213856219643910),(777,2941243),(778,216055242899462),(779,218254266155014),(780,213308745809960),(781,222652312666118),(782,224851335921670),(783,224853617901608),(784,8929070911222122463402),(785,4722875446807444709393),(786,1058466323049431179),(787,1035943376841785478),(788,3547451),(789,4722852930459380867114),(790,147885521977350),(791,842269348257308807),(792,3514641),(793,1734183115005848895502),(794,216057524879400),(798,9335151508261589835914),(799,3514653),(800,3547421),(804,86446239720610822038478870),(805,3547423),(806,218256548134952),(808,3187043),(809,133605831172274),(810,990912328437547147),(815,1286160),(818,576510784042164246),(820,316946806048744545341571121166),(822,5792854149930183778335),(823,1094478076094660755),(825,109412398870107956040917039),(826,1288055334031802385),(828,576510782163099662),(831,3547447),(832,134156727500975),(833,136905439977641),(837,87421510336535),(838,136355885244595),(839,218258695880776),(840,2351232),(841,222656742391880),(842,102266997989527),(843,1094475326778867880),(844,224306009833544),(846,1837511533753065478),(847,31131869222130632009891854),(848,76473745659147929032982698),(849,316946806196318514975489785870),(850,1974318),(851,3481935),(852,3514703),(854,3187027),(855,3383643),(856,1292583126337929242),(857,1288072926217814033),(858,3514715),(860,4722848418613416312911),(861,12323397862743259406350),(862,8633923006042299809964),(863,75264635376620353927921863),(864,75264635376617605148655798),(865,124259512238194),(866,9187573047675716051094),(867,3449191),(868,264946674421302480245042307086),(874,3383659),(875,133605361270938),(876,139104463233197),(877,250478230740642524210951840706574749523985),(881,103916131229862),(882,1121515066753458342),(884,8966153560996902494342),(886,3481969),(887,134702725243050),(889,8634062630277010899082),(890,119860592730187),(891,3449203),(893,14020520895449146466411),(896,131957099831405),(897,8633918497494601515146),(899,96217939001479),(900,3449209),(901,1080992019109970070),(902,986391685037899935),(903,1288061931101593614),(904,133606300934345),(905,1771099123350428106766),(907,1771099123350428106769),(908,9187564043223428407462),(909,133605831172277),(911,940910600227007776967636115516),(912,133605361328329),(916,8154397743114857177230),(917,133605831188693),(919,10552519481747350970415),(922,8855364976073895190575),(923,9150638968851158327395),(928,133606300934298),(930,708177872841365309530366246959),(931,85768014356507),(940,24181431311148443370831886),(941,2951834876848101343249),(946,3022976),(948,102815746990234),(949,103916399591592),(952,136905507012789),(957,1925166),(960,6715398548333900587023),(961,576519582752784426),(964,113252852031503),(969,563013732679901244),(970,2914801762269296582678),(974,1089987120515678387),(979,83566574952471),(980,2312338313090069833496874815930374),(981,1121499673389293740),(987,79170139185167),(992,9335174029561348718773),(993,8855419042361449373723),(994,128658296430691),(995,12685107368),(1010,711639115170701334),(1014,747788327911460538984306098190),(1016,2066283055127776673814),(1017,121510666248348),(1018,95667176218673),(1019,14832836817),(1020,102816283992234),(1022,6641616089939858120843),(1023,2941231),(1024,1072128615400135867293025615886),(1026,102260688543771),(1028,3481903),(1029,9298248963432396005392),(1030,8486484160886587252763),(1032,1139544862318100657),(1033,4722776342875020189721),(1035,6936818032266620067982),(1036,3481959),(1038,73450729886136376067539078),(1039,9298145413631751454874),(1041,133605428519114),(1042,119311240405195),(1044,116562259992721),(1046,11142297321521979711530),(1048,1974499),(1049,12765628834750780792858),(1051,136903292166328),(1054,11142315338119512449038),(1055,1094477525801844870),(1057,1139547611231781052),(1059,8855504605810728960144),(1061,837771247731761298),(1062,139104596893867),(1063,136904768422041),(1064,1139547611231568050),(1066,3449143),(1068,3416379),(1071,8486321992267675230262),(1073,87420771614766),(1074,1396217593001721878),(1076,128655343083563),(1078,2547999),(1079,17833685210871661313736710),(1081,3547439),(1082,139103053766856),(1083,3416445),(1084,3514655),(1085,136905573728409),(1086,95668182851633),(1087,222109000056931),(1089,102816686686381),(1090,139100771729562),(1091,102815008776326),(1092,788217356300238987),(1093,842269348257251467),(1094,2580791),(1095,18136064257745605194104854),(1096,1139547611231699122),(1097,3383631),(1098,3416411),(1099,1139547611231748312),(1101,2951834874649078087697),(1102,16913465473),(1103,16644964481),(1104,1139547610761617589),(1105,4422065477593258662771390460035211),(1107,13208413754460270542886),(1108,8633787858466026315806),(1110,18136064262251954405949466),(1111,119857236664347),(1113,8486340030308973068315),(1116,138553096110173),(1119,94905289007684416478355482),(1120,9150431837357253959832),(1121,103366039650362),(1122,9187577558973266985127),(1123,623997044361407791257462669479),(1124,1914089222441812010),(1126,1035929631336022183),(1127,8855274904080005603375),(1128,8486484158686758821927),(1131,1562779860714536998),(1133,103366643761203),(1134,102816753819802),(1135,16926990841658739207225358),(1137,136905506881717),(1138,136905372663977),(1140,1918659564040838266886),(1141,32340684347767820887670790),(1142,9298275992726473170974),(1143,3416435),(1145,11142315338119445266446),(1146,136350112620599),(1149,856689267197407851383156326406),(1150,13651153631026661179442),(1152,2973999),(1153,11585037196439035723823),(1154,599232500292505204447992463560),(1157,990912328639144095),(1159,851282596369686674),(1160,31131758528153741401669642),(1161,1121499123834814637),(1162,13208332681418425950255),(1163,136901480038566),(1165,127007821758663),(1166,9335151499467107565724),(1168,87421309042826),(1169,134704335896755),(1174,13873068499916429254744),(1175,1139531116342493384),(1176,1117027414004408500),(1177,139102986346675),(1178,111834973357749775526150194),(1179,990912328639144083),(1180,3481963),(1181,1049465171511754958),(1182,124258908258418),(1183,11585073225236054728730),(1187,3416427),(1190,139100570378413),(1191,8929061902373466046630),(1194,1666466566462398514),(1196,9298086821201158496334),(1197,139104597278907),(1198,14020088508102268911676),(1200,13577366650333239574576),(1201,14094229639),(1202,121510599164104),(1203,1135022565288525917),(1206,12081045649),(1207,14094508182),(1208,7600878300365559554063),(1209,1139547611231649980),(1212,8855473062466562695215),(1213,13872496542763753201720),(1214,13356465085861937504303),(1216,136905573728361),(1218,102815948423322),(1219,1288072926217846801),(1220,104576695564619044209549341),(1221,1139539913039519898),(1222,133605831123122),(1225,8154384215269987958920),(1226,120410617782426),(1228,891425031574052344718489354278),(1229,11437526291494759424041),(1232,4169319985712931749905),(1234,9335151511563212128460),(1235,986391685037965471),(1236,7505387856700126030729720984199195),(1237,13356005721448725102666),(1238,1288079525166702614),(1240,6288294709540321106910483858055195),(1241,134702792351920),(1242,8966176068551893532811),(1243,1035925232752582790),(1248,4706014259679983407852216439144582),(1252,1035946675645563080),(1254,9298276039463032750258),(1255,8486331036855090659496),(1260,87421509361679),(1261,1139547611231781084),(1263,94904624852840169098043423),(1265,13208386729564038815782),(1266,139100503318704),(1267,1058466873409683661),(1270,891425031574052344718489616454),(1272,986403780672577675),(1273,11811659833),(1279,599232499111769452597506064552),(1281,130304208887976),(1283,75264635363083714307678375),(1285,1094475876803010707),(1286,139104060407995),(1291,16711622828),(1292,1433678),(1294,1121530463808970936),(1297,9187564017384770920625),(1299,113259362263121),(1300,136904768684215),(1302,102816485294234),(1304,14497136723),(1305,139104060407965),(1308,114852675792886373922201692),(1309,1139544860841803964),(1310,1121523862846480534),(1311,139104530219221),(1314,127007687123079),(1319,1823983689688825871),(1320,139100771664026),(1322,1089975025887764626),(1323,8929066404872709161106),(1324,1396214294534086678),(1326,132501754986526),(1327,1053958323832209555),(1328,70729097265498520244568235),(1329,129205167038618),(1330,995382389470593168),(1331,950361788171845811),(1333,32038452888361113923944458),(1334,136901815623856),(1336,1121528810917257389),(1338,16711885004),(1340,139104395657389),(1341,136904768684185),(1342,1139547610493149365),(1343,1139539913106481325),(1345,8929070911221921120426),(1346,1090000867967975594),(1347,1139547609755246809),(1349,1135041812513849533),(1352,103366643605651),(1353,623997044361407791259610415304),(1354,9335174031210750632136),(1355,139104597016685),(1357,623997044361407791257462661287),(1359,1139547611231641817),(1365,1139543211641364653),(1368,6715326495144419672203),(1369,76473745663680668939780273),(1370,9335174029561080512725),(1371,9187564044322335940742),(1372,139104597401773),(1378,911199133549168778855748345964),(1379,121510599155912),(1381,1121529913046376658),(1382,136905506963669),(1384,1089990971155439762),(1385,1139531665762771132),(1388,626472622208523650349258932396),(1390,1139547609419415733),(1391,102816686661805),(1392,1139547610493157557),(1394,9335174031760506552529),(1397,1139544312226742453),(1399,9335151511563211866289),(1400,12617973809),(1405,116008611299462),(1409,87421510377614),(1410,1121529913046163637),(1412,1135041812513841332),(1414,9298249016208954138736),(1415,1695790),(1416,9150404784419448447030),(1417,136901815558313),(1418,936862535503716487),(1424,1121523865061097589),(1426,1103514961828012178),(1427,1094478076094898346),(1428,101167352135827),(1430,6899911046515666509959),(1431,1121531011484033174),(1432,9335169527061367193780),(1434,121510129402006),(1440,8855148803289835233310),(1442,9298280542513306984628),(1446,1135044011537260713),(1448,11437499272096421175318),(1450,133605361016971),(1451,1085495068377850032),(1453,8486430115490425069607),(1456,626472924366146531820909822121),(1459,8855419025868774957083),(1465,6863008500583537827867),(1466,1121528810715816089),(1469,128657491869771),(1471,1094478076094881946),(1475,98967926169768),(1476,108203104088588605979025455),(1479,1139544862251368629),(1485,1288113611369570321),(1489,9298240005716868702286),(1490,8929075414271926919334),(1495,986403780672282771),(1498,9298276039463033053394),(1499,75264635363109005356892328),(1501,133606837731506),(1502,9298140900131283918875),(1503,8966171588594048057495),(1505,9298280542513306984598),(1509,75264672256571311836741776),(1511,623997042295115722334905139356),(1512,5111783787408652625982233968566452),(1521,9335133465825064108176),(1522,1053939631262097546),(1524,1974350),(1525,132494305517583),(1528,131953073455153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc042de8a0717c5 0x18b402f41dd8146 0x2a40f083cb0072 0x37406c86310d52) (w 0x55c3c283dd0cce 0x7640ce821906aa 0x1dcc1b18075049e 0xd6439c8a270e9a)) (q (w 0x63c0ee818d030a 0x2641f285c90ec2 0x67c02380a30602 0x211c42140398f9a) (w 0x253409c894f06c6 0xc040cd819706ae 0x67202fc0a3051e 0x28c147805f01de))) (q (q (w 0x17c05d876080bf 0x11e01c85c9008e 0x28c0cc855f05f5 0x172402380bb81da) (w 0xe60518039051e 0x29ac32d827b0c2d 0xc6c18c804303fa 0x96c2968a6d0662)) (q (w 0xb6c2b7824f04ba 0x191c1b988590dda 0x261c4d0889b0c86 0x264311840b0146) (w 0x244c3b58a6c8087 0x25344ff40478146 0x2acc17982fb033a 0xdea06cc0a30602)))) (q (q (q (w 0x1c3a06ec7390fea 0x3740c487730102 0xfc41e6880910f2 0x67c3e687610f3e) (w 0xd6401c878500be 0xc0420e89e514da 0x107407680990146 0x3b6051830113ca)) (q (w 0x191c3768a971589 0x140c0c48a3b0e5e 0x16f453e835317c6 0x3b406c80a30602) (w 0x1e143cf87cd0132 0x1812077c0390176 0x1ef42778a29150e 0x289c08886c90cd2))) (q (q (w 0x4e411787cb033e 0x6742ab805f06ae 0x1e143e6879f01de 0xf9417980d90176) (w 0x93c01c80a30132 0x17ac275405f81da 0x29440ce822f141a 0xf440248347164e)) (q (w 0x76412380f3170e 0x28c076830103be 0x12141df404980be 0x1242b18a85041a) (w 0x2944593822f141a 0x91c0798b87033a 0x17c0ef834703b2 0xc0404c83e501da))))) (q (q (q (q (w 0xb7422e40498146 0x231c4e780250b22 0x2314024819b032e 0x2a6a02fc0a30602) (w 0x28c18089cf0d2e 0x19b41ad40bb8092 0x282c3b980bf0f3e 0x6cc4638a6d0016)) (q (w 0x17c05d819903b2 0x12405183010132 0x14945d7405f8072 0x41407482e10992) (w 0x6cc463800b0536 0x28c18080490332 0x274491845c8177 0x2ec4e7802505ba))) (q (q (w 0xc04462805f0f7a 0x1f92012c0490146 0x94171806701ae 0x1e1405183010132) (w 0x74432f40258072 0x5c43b085570f96 0x1e7c06b87730102 0xa3c171806704ea)) (q (w 0x28c1808099122e 0x1243c287d30f9a 0x54422e405f804a 0x12416e829b1786) (w 0x2ca40518301020a 0x9402f81bd0016 0x156c012c0a30602 0xaf45db86e480bf)))) (q (q (q (w 0x1241808bd10206 0xa3c48b80250abe 0x85453640678146 0xc0400e805f0a9a) (w 0x157c03380a7051e 0x30400580a3004a 0x28c180891705c6 0x6e4121800a803b)) (q (w 0x942af84c9003a 0x2a6c594800a80bf 0x157c180804900be 0x9400e81b90146) (w 0x231200ec0250ab6 0xb8417186271246 0xc0404c83e501f2 0x9600e80050146))) (q (q (w 0x2d5453a841b0381 0x28a41de8823020e 0x12d427787bd0bbe 0x156c3c287f50db6) (w 0x7401c80a30602 0x1d41f287cd144e 0x28f202fc0990e72 0x66411180d70e16)) (q (w 0xe4051830117a2 0x1d043de40678092 0x13bc02181150262 0xe43e680490fa6) (w 0x1bd4098875a8087 0x1ff204ec3e50f7a 0x194c313899505ba 0x29d404e842f16aa)))))) (q (q (q (q (q (w 0x7443c280431452 0x29c02f84c90f96 0x289c3b9807500ce 0x1f4c39c879f0f92) (w 0x1402480a30f9a 0x9404c83e5003a 0xf7406b881c804b 0x1e145e582a7118e)) (q (w 0x14024809907ca 0x77c462819f003a 0x10e0518301004a 0x77c0218adf04d1) (w 0x10e0518301004a 0x6c4193835f008d 0x1244458209011e 0x50c051830103be))) (q (q (w 0x26d42b1405f803a 0x50c02f8bcb118e 0x940ef88c50086 0x28c180809907ca) (w 0x1ef2012c01d0092 0x4540a58643092e 0x158c06b89b50052 0x1d8446380fb103a)) (q (w 0x65c19887d30ee6 0x1e140e181b70332 0x12401c809907ca 0xc040ef801d000a) (w 0x940518189031e 0x6c413280468087 0x28c18081df0086 0x208c4514043804a)))) (q (q (q (w 0x35405687f7104a 0x92403081eb1452 0xb0c5e8819d0b66 0x1402488c50362) (w 0x29b400e80850086 0x9940c8818f0312 0x17e01280a30602 0x1b8c126820306b5)) (q (w 0x214536818f00be 0x7402480a304ca 0x1d8202fc043004a 0x35c0c78773096e) (w 0x245c171818904ea 0x1863cf80a30602 0x6640cb818f179d 0x1f4c03081c3136e))) (q (q (w 0x28c012804300be 0x9600e80050092 0x10e051828f00c1 0x17e3fa855705e9) (w 0x1e143e687d30086 0x94024809907ca 0x942af80a3051e 0x2641f2805e80c3)) (q (w 0x6ec3c287d30f9a 0x17e024802500c2 0x16aa033c5570049 0x17bc08f84990b06) (w 0x22fc481867312ba 0xcec42c894710ee 0x90443e8506810b 0x7dc04286610476))))) (q (q (q (q (w 0x1d8403387010f96 0xb1c3cf805f031e 0x2640cf80a30b8e 0x6ec3c287d30f9a) (w 0x12401c802500c2 0x35c14882e080bf 0x67c18080990f2a 0x93c02481bb0f0a)) (q (w 0x6d4023822d00a6 0x74051802500c2 0x1dc351405380be 0x4f439c8a270dea) (w 0x1f3404c83e50312 0x155c3e587d30e02 0xe402481bb0f0a 0x6d4023822d049e))) (q (q (w 0x74051802500c2 0x14c3b9401d80be 0x2eec545401d803a 0x1dcc3ca824f14da) (w 0x177c22480f908a2 0x26411b82b3156e 0x35c0ef819f165a 0x5c53880fb05c2)) (q (w 0x960518301003a 0x1e1201cc5550039 0x72012c039004a 0x15445df40398a9e) (w 0x2adc51482bf168a 0x7400b82e10042 0x86051830114da 0x1dcc3cf80810465)))) (q (q (q (w 0x9d414b87cb0312 0xcc411b80990042 0x940cf80a314da 0x15440d140218072) (w 0x11e00e80a30602 0x13bc3e487c509ad 0xaf451e87cf143a 0xe402382dd0d2e)) (q (w 0x1dc11f86630d8e 0x26411b83010e72 0x674138824f033e 0x8400e826b04de) (w 0x9bc34b40218146 0xeca01cc01d04d6 0x240c34488790052 0x9d401c8a6d0662))) (q (q (w 0xc0417180d7122e 0x8405180250f3e 0x17a425140398132 0x1c6412787c9107a) (w 0x2e944a787cf06c6 0x245c13a83010072 0x1ce403b80250f3e 0x7400b87d30086)) (q (w 0x134404c80210146 0x7600e86a5003a 0x672010c5b30d7d 0x37c1bc40259266) (w 0x1dcc3a687d105e2 0x204c3cf40398f1a 0x1dcc3de878d0e9a 0x10cc14e859a8087))))))) (q (q (q (q (q (q (w 0x12602883c4808f 0xfd2028c69102e9 0x14e3c6874d01be 0x1ebc3e585970c55) (w 0xa3202fc5c90f7a 0xb5416980618556 0x25cc11889da80cf 0x23e51381e0810b)) (q (w 0x29ea04cc7890ee5 0x1a9c10e409d88de 0x29e1d481e08147 0x24fa05dc1f70b19) (w 0x190c42c8b5113e6 0x1e2a05fc64510aa 0x1c37440d596e6 0x7540e684d681b3))) (q (q (w 0x20c46b817681d3 0x4545bd878d0f7a 0xcb418140ed84ea 0x67411888b901da) (w 0xc341838a0305ce 0xc0c3fc819c81db 0xc341838a0301da 0xba407088e881db)) (q (w 0x9d43a682cf05aa 0x7cc3b9832f030e 0x454092812103de 0x20cc28e81c91312) (w 0x1d8433f86af0daa 0x1ebc04186f5033a 0x1c543c687cb0f7a 0x16742fa835b0e3a)))) (q (q (q (w 0x177c19882bf0462 0x14ac45c80ed06c6 0x8dc2b185770af6 0x3be42f879081db) (w 0x164c22184830959 0x7dc41640f38c06 0x40e36984fe81f7 0x2dfa082c65d03fd)) (q (w 0xd0409741078682 0x22c1ec84888223 0x22e390842f0832 0x1f22090c7650ae9) (w 0x49624d8705125a 0x1f343e587c507f1 0x4e65f28228825f 0x4f639f80730ef1))) (q (q (w 0x21fa0a8cbb50045 0x7dc41e882d149e 0x293c19a84c282af 0x95c30c81950ca2) (w 0x7dc339815704a6 0x102c03b80a682af 0x119421589c882e3 0x37c4d6417786d2)) (q (w 0x12403183e28347 0xdb401084568093 0x14dc0f3402194ea 0xae015807080c7) (w 0x932038c1ef0651 0x1d435d41b183de 0x1bec19641b38d66 0x146c1d181ef091e))))) (q (q (q (q (w 0x162a0dac52d1356 0x1844347827f0846 0x14e42d686df0dc2 0x4c11081d30ad2) (w 0x90420b8389007a 0x20641bf887313c6 0xf241c188ef07e2 0x25f20dbc4bf0f06)) (q (w 0x7dc08941b98a56 0x9dc14081568227 0x44c43989390506 0x85a0abc37f07e2) (w 0x1f343d787f50dea 0x1e1415d87cb0e72 0x8942d888c08377 0x6f61a3801d109a))) (q (q (w 0xd220e0c3070589 0x15ec0ce86bd064a 0x70e1a3826f0a9e 0x1e141a587170e71) (w 0x3cc26e889683a3 0x25cc1ef816514ea 0x1f0454185b11086 0x172444f834714a2)) (q (w 0x21a40f780f3803a 0xca41a2819283ab 0x5b40f785a904ea 0x3fc03980a110d2) (w 0xb5413a89cc83b3 0x4442a884c908ea 0x191442a81ef003a 0x7544348073029e)))) (q (q (q (w 0x1f6c25f899883bb 0x1f3c2a8801d08ea 0x1914363856503ba 0x7541788073029e) (w 0x7cc174861f0da6 0x7760ec82ed0f96 0x10741378a650049 0x7bc0ee83d114a2)) (q (w 0x103c07f80a102da 0x7640ea886905ce 0x1f243778a1c804b 0x9bc14f819d0352) (w 0x64c1a28363049e 0x764173840f004a 0x21a40b681d503de 0x9607f80730142))) (q (q (w 0xb4c0ecc5510105 0x2dd40ce41dd803a 0xc3c20781ef0222 0xaac31a41df83aa) (w 0x3a44cc82d50d9e 0x15443e487c50106 0x1d340ee81df0f9e 0x15943e581f3003a)) (q (w 0x7542e386c710aa 0x103c0e1841c83bb 0x9d427d82e703bf 0x77444e83d114a2) (w 0x1cc0a78645004a 0x21a40ea81ef046e 0x7761388738804b 0x7540f3c1a9041d)))))) (q (q (q (q (q (w 0xd040ee836283d7 0x1e543d741dd83aa 0x1934335855304be 0xaac0ee819d0392) (w 0x103c0f582d305aa 0x942b287cb03e6 0x9642a81d510d2 0xb9c1ae88db05a1)) (q (w 0x7bc4348855004a 0x19140148be8804b 0x1e32012c1d5004a 0xb5c3e741dd803a) (w 0x67420f836f160a 0x116c2ce84c90f92 0x1544277850908b2 0x213c236887b081e))) (q (q (w 0x7ae44e874d061e 0x5d20efc1df14a1 0x6a404082cf10da 0x15442a987c90f5e) (w 0x9d408a81df05ce 0x35c0f583d114a2 0x7540ee802501be 0x21a411b81ef0f96)) (q (w 0x75413581c2804b 0x7bc44e8a51046e 0x1a341c841c390d2 0x20c40008a3f12b6) (w 0x70c20e86210aa6 0xf44528870d02fa 0x1dcc44e8187068e 0x940ea81ef003a)))) (q (q (q (w 0xdbc05141c390d2 0x2c16780350cf6 0x50c1b182e7119a 0x74190817f02fa) (w 0x60a01ac2750312 0x71c4e040a382a6 0x11a42c880a301ee 0xd7428488e50bbe)) (q (w 0x744c2832d033a 0x4442a88189030e 0x2dec01a41538aa6 0x6a403b8153028e) (w 0xa742a987c90f5e 0x8dc0f781dd0aa2 0x1dcc0c4873910d2 0xd60e1802503aa))) (q (q (w 0x74190862106c5 0x28b44c2819c838f 0x7bc01a8683038e 0xd60ea81c310d2) (w 0x1f4c20280ed0afd 0x15440c2801d03c2 0x674284814716f6 0x1dc08883290686)) (q (w 0xd419785530f5e 0x62439c886903de 0x70c00b80250ee6 0x5843b040ed83aa) (w 0x3407686ab0c82 0x22e40e481eb0016 0x5f40a38143033a 0xcc41a18115027e))))) (q (q (q (q (w 0x7bc0888329065e 0x1ce40c288690f96 0x5c01287730312 0x9601a81d50386) (w 0x672076c9d905a9 0xd41b0826b1446 0x21a2088c1d50386 0x9bc088407180e2)) (q (w 0x1a0a01ac1d5006a 0x21a41af87c7004a 0x1c2012c1c303aa 0x2e22012c025006a) (w 0x260401ac82d0ffe 0x1f3c2be877080e3 0x28743e481dd00e2 0x22740ce8307057a))) (q (q (w 0x2044135826f049e 0x67415e80250f96 0x1724038c26f04d6 0x2c940048be48223) (w 0x7457787c11506 0x1f04150414388a6 0x7444f84530286 0x1c60888071046e)) (q (w 0x20403b84bb0ee5 0x20240a1c2410223 0x1ebc0d482cf0cf6 0x1e342a885530f92) (w 0xb9c13a8025003a 0x11620b0c07106c6 0x1a5442580c914ea 0x210c1ef8a0301e6)))) (q (q (q (w 0xc3400e82b712e6 0x2cbc42641c3913e 0x1e74350819d1522 0xc340e182a10546) (w 0xadc00e8161113e 0x16a20b0c07106c6 0x70e0ee85c917d6 0x1dc3d785530b91)) (q (w 0x70c3b981890e72 0xb9c44e830f0e9a 0x58413a807106c6 0x70c0f388de8387) (w 0xd8c17385c903ba 0x5840388275004a 0x1034225822680e3 0x70e5f5877282c3))) (q (q (w 0x1c41988517005d 0x304062879f04ea 0xd6448782a10ee6 0x1c415c801d068e) (w 0x79c119402f8386 0x7aa0e3c1dd0662 0x1f2434f80d701be 0x1f2c13a80250aa2)) (q (w 0x71c3cf41d583ba 0x70c017877303aa 0xbe3e5807104ea 0x71e26482f90339) (w 0xa8406485b1044e 0x17241a38357121e 0x75615c801d113e 0x6a4076c0ed0465)))))))) (q (q (q (q (q (q (q (w 0x1a1442a85510f92 0x1e343cf80c5062e 0x9d400e8347121e 0x223407641df8662) (w 0x243c3cf80c5062e 0x7741988275003a 0x9bc0a9868281db 0x3b418f83210f8e)) (q (w 0x7742a887c90352 0x75401781df113a 0x9411b80710f96 0x2dec0bc87bc805f) (w 0x198444a86531172 0x166c03b841f0482 0x61434187af0e72 0xbc01285530312))) (q (q (w 0x13240ee81a9113a 0x154c1814071899e 0x1324076c02f0ca6 0x1c43e38185099e) (w 0x8cc03b8be882a7 0x1ce40a987cf0506 0x6a419887cb0312 0x1c43e3879f03ba)) (q (w 0x1af43cf4153841e 0x177c0bcc59d019a 0x1f3c25f819b005e 0x15443e487cb0ee2) (w 0xc1c1b1824f046e 0x940ee8153113a 0x110405e80d283bf 0x16d447181c10b32)))) (q (q (q (w 0x77c27780350f9e 0x61c2a884c90f92 0xc1c0c28363049e 0x22743e5802f004a) (w 0x165205ec15303ba 0x36c1f741df805e 0xb3c035c06f00d6 0x21cc33f824105a6)) (q (w 0xd45c482550d96 0x175c3a681df0f9e 0xd8c39c818705ce 0x6a410c826b0312) (w 0x142426487c9033a 0x1f2c01284ef0a02 0x2f40a981dd113a 0x147c2a98b7a83bf))) (q (q (w 0x95403541e78f96 0x20b412082d3059e 0x79c36e88730cfe 0x1d34018879f134e) (w 0xd8c39c818705ce 0x9ac0c481a9097e 0x15440ce87c90432 0xbc01285810d06)) (q (w 0x171c0ee87cb0aca 0x1ae05e8153113a 0x2dec20280770eb1 0x280c2a9857f0f5e) (w 0xbc01289a70652 0x9ac0ee81a903be 0x1c40ce81890e72 0x6140768153017a))))) (q (q (q (q (w 0x1ac3e784cf0992 0x37c14f406b841e 0x70c31940718e9a 0x942a887c90352) (w 0x1dcc0ee874d01be 0x7ac3cf40bd80d6 0x19d43b080d70236 0x6440c687390c66)) (q (w 0x70c120866710f2 0x1f240d480bd01fe 0x77403587730aa2 0x29e2035c0250f96) (w 0x740cd81970622 0x184c18b40bd802e 0x1af2076c28313c6 0x1b6435e4153868e))) (q (q (w 0x77e2c08b308387 0x12b20ccc199002e 0x10543b981850116 0x1d342bf8b5702ce) (w 0xd8c173830b03d2 0x1f3c3028601089a 0x6a413783e50332 0x743c685510f92)) (q (w 0xe8c36b87bc8117 0xc6c0f080a7022a 0x198433388590d52 0x105439c80770482) (w 0x743c681a9080a 0x1d043a387bc814f 0x198442c831b022a 0x2634053857f0286)))) (q (q (q (w 0x6a4264826f005e 0x743c685510f92 0xd1c3cf83590662 0x945f487cb0116) (w 0x44411940a780d6 0x743c681a90506 0x50c05387ce8287 0x1e7c19885510f92)) (q (w 0x2fa43e5808b068e 0xea4245408b80d6 0x94088847d014f 0x14ac3e58be9005e) (w 0x743c681a90116 0x50e10784cf0992 0x12fc12089010a35 0x44410781678352))) (q (q (w 0x22c29581430f9e 0x1e343e58be9004a 0x1c843e7408b803a 0x11f405387ce8287) (w 0x13243e481a902ce 0x1f2c5f4802f004a 0x29e2a8801d0f1a 0x1f2425f81790c01)) (q (w 0x1f2c01782370aa2 0x94127801d0f1a 0x9ac0ce8aeb0f9e 0x2fa408880a70a56) (w 0x59e035808b0782 0x1b6430089b30339 0x20bcc5810782 0x1f3c30288310ca6)))))) (q (q (q (q (q (w 0x29c295816702f2 0xbc04583c10222 0x1ae5f483e500d6 0xd8c035830d113d) (w 0x86413b81da8117 0x1eba053c19d0f4a 0x1474437855d075a 0x15ac129879f0106)) (q (w 0x53c3218947014e 0x18cc38981a1034e 0x2843b980df0b52 0x1e343e580250326) (w 0x2863a6801d00d6 0x21bc18e8159062d 0xaec04783ad0152 0x69c041855d0f5e))) (q (q (w 0x1ac3c687cb0342 0x198442c8739003a 0x8f433386a90c62 0x29e01282370fea) (w 0x16c4428842f1239 0x29c08587cf0172 0x86411e866310aa 0x6743cf87610fea)) (q (w 0x1e340178025046e 0xc3c0508189003a 0x22c035889f0f82 0x1f32045c36305ce) (w 0x210a045c08b00d6 0xa0c3e788910372 0x74440088cf0dba 0x63c3b980df0b52)))) (q (q (q (w 0x9411b808b030a 0x1e343e582e7005e 0x227c187874d003a 0x3f2045c36300d6) (w 0x1164011817d1522 0x6f430285d90bd6 0x221435e822b109a 0x227c187808b07a2)) (q (w 0xbc11b801d06c6 0x29841e8408b80d6 0x100443a81ba8143 0x35c345845d106e) (w 0xcdc47440a7913e 0x1dcc0c287610246 0x6840d382b10e26 0x198c42a82d505a2))) (q (q (w 0xc5c18e801d0f1a 0x9411e866110b2 0x49c24687bc8173 0x6240c28761014e) (w 0x1d82053c11506c2 0x277c08d87bd018e 0x2d405c80a70ee6 0xc742c48115083e)) (q (w 0x114c3e7879f0506 0x743e5889f0f1a 0x21640358aef0b3a 0x93c11e866111de) (w 0xbc04580a1004a 0x22e03585c9046e 0x1dca053c06b0b91 0x1a2443c81870e1e))))) (q (q (q (q (w 0x2e6035889e816b 0x44644884dd0819 0xc5c14181238f9e 0x1e343cf8761016a) (w 0x9400e80b9061e 0xd641a38331005e 0x1cd205ac08b014e 0x157428282bb00c6)) (q (w 0x14543b9818912f2 0x20243538879047a 0x1a1c344819f0352 0x1f3c14183170466) (w 0x1d340ce830d0222 0x1f2c3c6879f0ec2 0x1ac0178025003a 0xd5c1ac83470662))) (q (q (w 0x2d404580a706a6 0x1cc39c40638172 0x46c461408b8ee6 0x1d8406f87f1022a) (w 0x6440c782e70e9a 0x29e00e878d06c6 0xa0c3a680df111d 0x1e7c3b081910236)) (q (w 0x29c198834706b2 0x132404188910f9e 0x1e3401780990aba 0x22c4b68773003a) (w 0x2e42e480cb00c6 0x5f40d7408b80d6 0x1e9444289a7110e 0x1f5c44887cf0062)))) (q (q (q (w 0x1dc3da855d0992 0x146a018c5c70e7e 0x1f1401a89470ace 0x224441687cf0cc2) (w 0x1ebc2ae84c90f92 0x8dc3fa873900ee 0x1f2c031802f004a 0x22c0c4801d0f1a)) (q (w 0x29e03580b90b92 0xbc1b182e70061 0x743c687cb00c6 0x1724053808b0312) (w 0x1a12018c06b0172 0x3b418b84ef0302 0xd1c1ae879f0506 0x1e3401280310662))) (q (q (w 0x1f3c25f801d02aa 0x1f2c01784c91122 0x1dc3da855d0fae 0x172404581890e7e) (w 0x29c03580630172 0x1e941a380a08063 0x100c572859d019a 0x136c1d1852b06de)) (q (w 0x251c363851f0a36 0xd4330866309de 0x12fc018824f0476 0x5543eb88910f9e) (w 0x1dc3da855d0992 0x22c0c480a70e7e 0x2e43e5878d0b92 0x8dc00e806300d2))))))) (q (q (q (q (q (q (w 0x96035802f004a 0x37c09880bf0345 0x22442d881c6805f 0x2e3a01ac7cf0063) (w 0x153c01240638b72 0x22e286819c80d7 0x180c1cd853d12c9 0xd4c2de85df0c02)) (q (w 0xa9c03840a1860e 0x1c401788ce814f 0x594153877314c6 0x7c3f98185031e) (w 0x2ae41b186050bb2 0x6a42ac87bd06ae 0x942e485570f92 0x3fc00e806b0f1a))) (q (q (w 0x5740af8738803f 0xba408086890c7e 0x22b418c80e101b6 0x49c0e48189111e) (w 0xbc3b0819d0ee6 0xcc41ac83530506 0x285c20e83630f3e 0x1f240d487bd003e)) (q (w 0x1e3401285c90aae 0x276a00fc01d00d6 0x22c48240718002 0xd8c49d8ab506ae) (w 0xc3c427846d0612 0x1c43e7801f0e9a 0x1ac2e485570ab2 0x17e42f0401f804a)))) (q (q (q (w 0x14f450b8a7506c6 0x1724012801f0a7e 0x7940ce401f80d6 0x29d405acadd0bca) (w 0x9429f853d142e 0x172205cc06b0b92 0xfba05aca17016a 0xe9447d85890166)) (q (w 0x23c016805b00ba 0xac03b80ab0152 0x1aa43e687af0e72 0x199c44a88ef0c62) (w 0x1d840f7823b0cc2 0x124c56384a90a52 0x177c2ce835f0c0a 0x1d340e481e50576))) (q (q (w 0x11b4234819d12da 0x285c05a8a750142 0x1e340d480250b92 0x2e4127801d00d6) (w 0x11141b08836805b 0xefc1e9800906da 0x89430285bb150a 0x132c01683571572)) (q (w 0x7c05c80710f9e 0x17242ac85570f92 0x7e03587bd004a 0x16c400e82070d41) (w 0x1894005402d9572 0x8c22c80f102fa 0x14542c48773083e 0x19f433b887911de))))) (q (q (q (q (w 0xb43cf82830216 0x18143e784a50ec2 0x14fc2ce85b10bb2 0xc3c50b874d1572) (w 0x6a42e4836305ce 0x7c01285570f92 0xb600e806b0f1a 0x2d8202dc2e51315)) (q (w 0x2a54265405d94ea 0x1741b3853d00b6 0xd5c1a98a17033a 0x942ab806b0b92) (w 0x29c3b9405b803e 0x26c005809d01a2 0x12041de80231276 0x11a405a8225150a))) (q (q (w 0x16f443a84a112da 0x2e430086051086 0x6a402d802d049e 0x7c2ab85590f92) (w 0x172400e878d046e 0x9200fc02500d6 0x227a00fc01f071e 0x9600f87850aaa)) (q (w 0x672016c01f0d49 0x984589805b8f82 0x9400b801f0f0a 0xbc046879e80d7) (w 0x1e3400f87850b02 0x2964428402f803a 0x16fc322841f10aa 0x124c079879f0346)))) (q (q (q (w 0x1f3c2d88973109a 0x1e343a680df005e 0x5c589801d033a 0xd8c187830705ce) (w 0x7c3c2806b004a 0x16c413a8680805f 0x2fc42a87cf05a2 0x1e7c28a811b0c8a)) (q (w 0x1d3406f82e704c2 0x32c0ce894d061e 0x1e3400f87851626 0x1ae00e8025002e) (w 0x7c3c2820101e5 0x162420f85d080e3 0xa0c5a8867711de 0x18143e7859d0a8a))) (q (q (w 0x1d8425280850c06 0x37c038879f00d6 0x2534173830f0e9a 0x1e343de80cb033a) (w 0x1e14589801d005e 0xbe0128017003e 0x9340bf846b10c5 0x2d4408580d7033e)) (q (w 0x1bf437c867f0d4e 0x7c3c2801d0f1a 0x12fc2af87c880d7 0x16742ec806b0b0e) (w 0x158415d894d05ce 0x62400f878504c2 0x7400b878d0506 0x119451d891c810b)))))) (q (q (q (q (q (w 0xb9c0c2806b08d2 0x9842b082bb129a 0x9400b801f0f0a 0x151453a406b8312) (w 0x162a046c0250c02 0x143c25f83931462 0x2342ee855f0f92 0x1f3c141808500d6)) (q (w 0x1dcc3cf87cb0f1a 0x745898017005e 0x1ae00f8785004a 0x1e1400e81090d81) (w 0x212a042c5b1003e 0x4243408593086a 0x25cc0428447123a 0x61400e806b0b62))) (q (q (w 0x2534012802f0ee6 0x1a2a035c01f0f0a 0x18a45a8831d022a 0x12fc2c386fd0cfe) (w 0x18f412587c90b3a 0x210c3e782830abe 0x1ac0f782031406 0x2c4c0cd894d05ce)) (q (w 0x743c6801f0f0a 0x1e7c01787730f96 0x1e14589805b004a 0xbe0128017003e) (w 0xbc06580710339 0x5c00f87851626 0x7c3bd402f804a 0x2b72017c02f00b7)))) (q (q (q (w 0x1d32035c53d14ea 0x1d32038c773030e 0x16ba042c51510f6 0x1a4c5a886ff05d2) (w 0x1ebc22e837101ae 0x13bc26a856106de 0x179c02e85df078e 0x215434388190b8e)) (q (w 0x1c42c5843d083e 0x1bdc2c3859d010a 0x1f2425f82830d0a 0x1a2443c87cb0abe) (w 0x75401887cf127e 0x7c3c2833100b6 0x67450b83590ec2 0xd4c1ab8025002e))) (q (q (w 0xedc0054031805e 0x12844ca848f0862 0x1ef43b9805d0e0e 0xc408a81270236) (w 0x285c3b0819d0abe 0x7c3c28025002e 0xbc1a9835906ae 0xbc1a3879f03ba)) (q (w 0x964e687ce803f 0x7e00f802d0b91 0xb637980c90b49 0x142017c0d90f9d) (w 0x482018c01f0102 0x25b41534051803e 0x1763db87ae80b7 0x16e02d80718312))))) (q (q (q (q (w 0x216199807716b5 0xc1c065806b1141 0x1740c4809880d7 0x23621787ce80bb) (w 0x1f3a04ec4c70f9d 0x160415140a1907e 0x2ae2c08436814f 0x1f3a05ac5b10f9d)) (q (w 0x7c2e640b98b6e 0x32600f85ce817f 0x1f3a065c42b0f9d 0x16443e740cd885a) (w 0x38600f857281b3 0x17ba076c01f0ae1 0x7c2f840f3803e 0x40600f822281ff))) (q (q (w 0x24c2088c6d70f9d 0x7c1bc41218b02 0x57651f87ce82b3 0xdfa0b2c01f0935) (w 0x7c09b4167803e 0x5e600f8382826f 0xfc20bec01f0799 0x7c35c4181803e)) (q (w 0x66639587ce8327 0x1f3a0d1c01f07e9 0x2a7c3e741a7959a 0x6ee38d87ce8373) (w 0x1f3a0dec5811525 0x160452b41c7960a 0x7162c081c48393 0x1f3a0e8c5811515)))) (q (q (q (w 0x16042f541d58d8a 0x79e00f847a83b7 0x11fa0f4c66f0f9d 0x22443e741eb803e) (w 0x7f634087ce83db 0x1f3a0ffc5811015 0x1604586420387fe 0x8362c085c2840f)) (q (w 0x2d32107c58115b1 0xfec3e742158b02 0x8765aa87ce842f 0x1f3a111c5170f9d) (w 0x25cc3e742278e22 0x8b600f843e8453 0x105a117c01f0971 0x7c1ed4231803e))) (q (q (w 0x8ee00f83d48467 0x1702121c01f0b1d 0x160436c4247803e 0x92e00f86648493) (w 0x3d20d7c581035d 0x10443e740f58b02 0x600087ce84ab 0x295212dc01f0669)) (q (w 0xe7c3e7425d8b02 0x9962c0838484bf 0x1a0a025c5810095 0x160454142678b02) (w 0x9b644b87ce84d3 0xfca137c5811611 0x7c3514271803e 0x9ee00f867884e7))))))))) (q (q (q (q (q (q (q (q (w 0x1f3a13ec01f0f05 0x1604105427f852a 0xa062c083968417 0x5ca143c01f1589) (w 0x16045684173803e 0x58e0b187ce851b 0x1112147c01f0825 0x2b2c3e742918b02)) (q (w 0x5360a687ce852b 0x28e2087c01f021d 0x7c01c4297803e 0x43600f810c8073) (w 0x14a021c01f0085 0x11c3e74053803e 0x41e08387ce808f 0x131205dc01f0175))) (q (q (w 0x843e74299803e 0xa6e1f487ce8043 0x49214ec4b10f9d 0x16043ce4125803e) (w 0x5460a887ce853f 0x6da0bbc1770f9d 0x7c08941b7803e 0x7e00f81568227)) (q (w 0x70a0abc1610f9d 0x18c3e741618b02 0xb5442a813680c7 0x6fc44a81788387) (w 0x4543de87cb0dea 0x158438382a1828e 0x258c151c41f0ab6 0x674100824c8563)))) (q (q (q (w 0xd1c0358b130a9a 0xd8c12286ee80d7 0x11942ec820d03a2 0x24c2aa82b100d6) (w 0xd8438585de80d7 0x7462af855504c6 0xc9419181c10f55 0x1ac0e8824d0402)) (q (w 0x11b423280d301ee 0x1c1c04982b1000e 0x15341f3406b8c5e 0x1ac0e3893d03aa) (w 0x3dc38382a30046 0xe7401340238212 0x9e1c88473089e 0x22e4035c2990f79))) (q (q (w 0x9c22484af01a7 0x107c1504027803a 0x18bc0c3802708b2 0x156c04980f7022a) (w 0x15541588707028e 0x282011c0230ac2 0xd1c44282090416 0x9e2aa802314a2)) (q (w 0x24e0f4817b0659 0x35c3c688f502b1 0x9413a80a11116 0x8c083855f0992) (w 0x706013855b003a 0x24e43e586f5025d 0x71401641c78302 0x156c00e80970392))))) (q (q (q (q (w 0x156c2b081c7005b 0x157c0e080270aaa 0x1bd42af812e812f 0xb40c089390f96) (w 0xb62aa80270ab6 0x2c1db84b31215 0x4be0118111011a 0xdb453a808b0bc9)) (q (w 0x7060b287148117 0x934462859d01fe 0x151c045804902f6 0xcc41a1835d06be) (w 0x41c1c580230126 0x4bc45c87d30002 0x6140bb84c9008e 0x25c0c4802d0abe))) (q (q (w 0x1584013855b0aaa 0x4fc0118460804f 0x2343794023804e 0x60425f88c8804f) (w 0x12627889e2805b 0x1e8c3d08b890f0d 0x24e141810e8117 0x25e29683a904e5)) (q (w 0x21d4113814309bd 0x85c12a848c81ff 0xb1c5558831011a 0x8ca07fc24901fe) (w 0x17b4288410780e6 0x150c0cb86050fe6 0x3fc1ab826b002e 0x4343b64017817a)))) (q (q (q (w 0x2a05ec7870f16 0x156400040ff81d6 0x4be0788920821b 0x1b0c12a80c10445) (w 0x1764090414383ae 0x5de0e0895c8243 0x2a083c259020d 0x20a4201417b8036)) (q (w 0x1cc08041c1810e 0x26b409886b0838f 0x1cec5c4873c83a3 0x66c05341d58e62) (w 0x75e0e487030426 0x7a63e680830471 0x1e120bdc0c302f5 0x1584414877303d2))) (q (q (w 0x35c2ae817b0806 0x11542148553003a 0x7ac590874282f7 0x75425f804909de) (w 0x4dc36381070e7a 0x4f40a740498352 0x6a4432804883ab 0x1cea024c1670cfe)) (q (w 0x1e0408041c7838e 0x1260ea81c70092 0x15740be88790ee6 0x5ec0e085610f0a) (w 0x7420f80d70aa6 0x234214845508a2 0x1243c2417b8ab2 0x21e4228841f01ae)))))) (q (q (q (q (q (w 0x2cc001404982fa 0x162c4d4803b055e 0x3408081a303d6 0x1bdc005879101de) (w 0x7560bc8947026e 0x15642ae85610091 0x1262a9808d003a 0x1d3c2f082f108e9)) (q (w 0x162417381a90b3a 0x22c1418b5105aa 0x6407583a109de 0x15840eb87850016) (w 0x75433f86c70dee 0x1244148167026e 0x1144061841f01ae 0xdb424383a308aa))) (q (q (w 0xeec2ae84290762 0x23400e855902f6 0x7bc0e4876e8093 0x251c2c5851f0506) (w 0x4dc0bc88a90dee 0x1243b687770eea 0x5ec1d184870aba 0x74061841f011a)) (q (w 0x62c03240498ab2 0x1e140be88790c92 0x1407e80658ac2 0x124061877301ae) (w 0x3ac021417b803a 0x124061817b0016 0x4540eb4043803a 0x30c06b85610346)))) (q (q (q (w 0x1564021801d0ee6 0x63445781a28087 0x35c021800501fa 0x1dcc024801d0186) (w 0x1f419980668087 0x15843c2878100e6 0x40433f8313006e 0x6442ae81670346)) (q (w 0x3f4021877301ae 0x5ee061801d000a 0x5f443c8649161d 0x5ec06b80648317) (w 0x1407e87730092 0x62a032c0c3003a 0x3f63b9804901ae 0x1cb416a87a905a5))) (q (q (w 0xec3c080730352 0x59c0d181010cfe 0x3ac2b08785038e 0x3f4189800b001a) (w 0x1dcc00e80c301ae 0x1ce02180650aba 0xb54169831500c1 0xec3c681a9105a)) (q (w 0x68c08088730cfe 0x27a006c00d02ce 0x1e840fd81150d62 0x93c00687bf03a2) (w 0xf0c3c283d7015a 0x2c542b081390746 0x107c06b80190036 0x1dcc2ac8049003a))))) (q (q (q (q (w 0x1cc41480650aba 0x30c00580430196 0x6607c800d80ca 0x3407b80c3067d) (w 0x10e097800c8037 0x1d843cf8127037d 0x5f435a832f0f7a 0x9d404182d48093)) (q (w 0x1e3409b88550092 0x6142ae85610f0a 0x35c021805500ae 0x6c1d18019083e) (w 0x96407d401b801a 0x1ce43e4879f0f9a 0x59c439878d0f96 0x15607b8afa8093))) (q (q (w 0x6d426d81b70a35 0x1f143e480830f9a 0x1b1c38a89470f96 0x4dc0b2817903de) (w 0x1564061808d0392 0x15742b087850aa6 0x70402440618032 0x64221801b08aa)) (q (w 0x154c3c2804300c2 0x123c2ac85610aba 0x51457d40438036 0x3407b800d0086) (w 0x165c43e80e08087 0x1860b286e70f9a 0x48c3e8887d06a1 0xb4c16a82e704ea)))) (q (q (q (w 0x1e343e480830f9a 0x18409b88550f0a 0x154c2ac8403080a 0x11542b0855d0122) (w 0x35c00680190036 0x18200cc00d00aa 0x15644d2800d0ac2 0x110c1b582910aa6)) (q (w 0x30c02180190156 0x100c048800a8033 0x6c22a8019080a 0x3600680c301ee) (w 0x8c40b38085019d 0x1e1400e81d88033 0x23cc2a980708037 0x21cc3c287cb0036))) (q (q (w 0x6e3cf855502ce 0x7b43e9833b0f25 0x7f42ce897b0fa2 0x1f2408482750506) (w 0x10c437a40438abe 0x5fc0d8831c80ab 0x1540474061822a 0x28c38380690016)) (q (w 0x35c030868b1112 0x1ebc1678159033e 0x1aa42b0855f0086 0x4dc42a870902fa) (w 0x1d843c681670c52 0x743cf81850312 0x10e3e5801b0f9a 0x1f2c021824f0a4d))))))) (q (q (q (q (q (q (w 0x15843d781890e72 0x1563e987cd0046 0x15602a80230035 0x57c30d806d0151) (w 0x36c29881cf032a 0xac5a880e10216 0x215437382a900c6 0x594028819d0c62)) (q (w 0x98c130817d026e 0x10c3e682bb049e 0x154011879f0036 0x1d3439c85610f5e) (w 0x6140c381890ec2 0xae00e878d0f96 0x1440ce84ef15c1 0xb9c4a6824f04c6))) (q (q (w 0xac00e878d11ea 0x6c3e68189054a 0x108430d40438046 0x7d42af81950f92) (w 0x91c18b803f023e 0xba402183630662 0xa943a6873905da 0x6143b081870312)) (q (w 0x5f4354802b05ce 0x6c3e681670c52 0x743c682830f96 0x55a021c0230f3e) (w 0x18c0ce803514ce 0x10c50c4035803a 0x253400d88f5006a 0xb9c00e878d0046)))) (q (q (q (w 0x94423b40358056 0xcec3e682bb0f26 0x8c3e5879f0036 0x62401a87d305ce) (w 0x1e3447a81850ec2 0x28641f2802b003a 0xae08d80528047 0x40201ac59d050d)) (q (w 0x1d4047404381be 0x1d82028c7af0e72 0x740c781910056 0x90c5cd87a68057) (w 0x5f443c802b0e72 0x15600e878d0f3e 0x743c680430e99 0x8c3b9873900ea))) (q (q (w 0x1f42021c5610f5e 0x11b434c81250b42 0x88c1d3837108be 0x45c028837d0366) (w 0x1aa406b80e5022a 0x5f4121822f10f2 0x10c0c68761023a 0x1e3439c82bb00ea)) (q (w 0x15543e680230ee6 0x1f242b087af0f96 0x2212021c01d0abe 0x107c3e9858b04ea) (w 0x7143e286f3036a 0x1dcc2b087af00aa 0x59438a81370dee 0x8c2af8179128e))))) (q (q (q (q (w 0x1f2c2aa87cd003a 0x88c558802680a3 0x4544578051008e 0x1ebc02a810900a6) (w 0x7401187730ac2 0x8e0218191031e 0xeaa021c8190301 0x37c0d140518966)) (q (w 0x60a029c74d0ee6 0x2fa02ac0f70112 0x18627b84d5070e 0x1f7a031c4c90285) (w 0x6343a94065897e 0x1c6073845880db 0x1ce2af823b0f09 0x72203ac2c10241))) (q (q (w 0xd1c0b04085803a 0x1a404387ec8113 0x1ca41ca8456810f 0x23e0ed887506ee) (w 0x15642b080490f09 0x12600e85530aba 0x246476816b040d 0x23b4048816b0fd1)) (q (w 0x2440ff87428123 0xee422784028123 0x1e1404883b5037a 0x123c22185530ac2) (w 0x59c439800d0396 0x22141dd84910aba 0x1f140f5858b04ea 0x1bdc02481c903de)))) (q (q (q (w 0x107c2ac8009026e 0xeec248801d0aba 0x361dd8491011a 0xeec24840498312) (w 0x264c0c880328123 0x1641088197044a 0x127c43a881f07c2 0x341dd80050caa)) (q (w 0x1f8a019c5590ac2 0x1663e981770956 0x1643f584ab0fd1 0xcac13a803880b3) (w 0x124c0c880590662 0x21d4201844f04ca 0xcc24783b90aba 0x741dd80490122))) (q (q (w 0xce2ac800d0aa6 0xcc1b483770381 0xeec088800d0776 0x7240418086801b) (w 0x21cc02780090aa6 0x742ae855902ce 0x44400685610f0a 0x24c399400d8776)) (q (w 0x5d433a87810e7a 0x50c3c2817d10f2 0x340a58115003a 0xce2b085590992) (w 0x340a5855900c5 0x23c3024049803a 0xc6c3cc852b0662 0x1141f587870bb6)))))) (q (q (q (q (q (w 0x4ec08a80ef0f22 0x251c0b38629009a 0x74006814b02f2 0x1162b087850ab2) (w 0x1874279869d03cd 0x1e943d0808b0352 0x6443a8404d8126 0x11407180df009a)) (q (w 0x21e43638175001e 0x1240be81370346 0x45401b83e50066 0x15642a985610f0a) (w 0x3e00e800d0296 0x1ddc3b780930285 0x156400784c90eda 0x4542b08785003a))) (q (q (w 0x157400681450296 0x3e046848c801b 0x229a019c0470285 0x278a01bc3ed0282) (w 0xbc43a440438086 0xc43c240458f72 0x12606f823a808f 0x92026c0e701fd)) (q (w 0x6a44bc40259062 0x21e527819480b3 0x1a6a045c0830385 0x35c169408f8c2a) (w 0xde0d480370123 0x59a054c0830461 0x2ae3e5879f0266 0x1172056c08301b9)))) (q (q (q (w 0xdb205fc45b051a 0x39c01740c392de 0x4400981e6805f 0xfc020827c8027) (w 0x9b428188748083 0x12943b040cb8536 0x3360668294819f 0x39e0d6861b0cb1)) (q (w 0x5ca07cc8050f79 0x195c30a807b025a 0x2d4416a82ef035a 0x1ee0b3867f0506) (w 0x19c207ec61d080d 0xab4057828b149e 0x426089878481ff 0x2a085c0e5029d))) (q (q (w 0x1fc08541178512 0x32e0dc80ca80ff 0xd9c1b4846904bd 0x39e0e680e68217) (w 0x1e1208ec46d0e99 0x5b4397811f8046 0x1ebc0be88790aae 0x6343ae41218f3e)) (q (w 0x8c08487ca8247 0x25bc24f846713ce 0x109420f876108b2 0x24d2084c28311fa) (w 0x33c0638359083e 0xc438781150ec2 0x1f4c2af87850102 0x1e7c14180d70212))))) (q (q (q (q (w 0xa4094807a818f 0x18a403f80c70346 0x59c01c88790dee 0x1e7c141817d026e) (w 0x133c0b6801d0fa2 0x10a448d40298242 0x130201cc45908b6 0x5d404981f1149e)) (q (w 0x1bdc0be887904e2 0xa0c09b88551336 0x1ec0c6847080f7 0x37c3a4855f0f0a) (w 0x1ee4267816d01c6 0x11203dc0290f36 0x68c0ac8471031a 0xa43cd828300f6))) (q (q (w 0x157c023402982da 0xa40908223022a 0x1ebc03987af01ae 0x21ec4aa84588053) (w 0xa0c022c30f08da 0x35c06f879f0e9a 0x11e01481370dee 0x2d4409480e705a9)) (q (w 0x11c039407b8506 0x37c0228748808f 0x1163cd828301ae 0x4403d818f054d) (w 0x68c16a803b08e2 0x1e6c14180450202 0x4dc42a86f7008e 0x4601484cf02da)))) (q (q (q (w 0x35c06f811d0539 0x40400880290242 0x1162af87850102 0x37c3a4846d0539) (w 0x118c23c404781ae 0x4542a881f7013e 0x12f404e89950f96 0x50c065810b0042)) (q (w 0x157c3c2801d011a 0x4402280470f36 0x15740ee81210052 0xa623380388023) (w 0x1cea01cc4a51465 0x6a43b1816b031e 0x24c4d8811b02aa 0x1f2c0fb81dd0506))) (q (q (w 0x59c439813710aa 0x123a022c011003a 0xe62528039046a 0x11e12b825310dd) (w 0x44264801d0285 0x2ea039c785008a 0x2f4125810f01fe 0x7406a878b02da)) (q (w 0x1cc3c280450f96 0x1f0c00f8bbc80f7 0x7dc0238230803f 0x39416680790f9a) (w 0x7c0d1810f02ea 0x11a00fc17d10f2 0x6a412d89b100fa 0x203409687c301f6)))))))) (q (q (q (q (q (w 0x21cc09b885503ee 0x74c437404782ce 0x1bfc10f87d1045a 0x1e452781ed0462) (w 0x9d413b82cd0592 0x2ec0ba80e301ca 0x179c02381a3021e 0x5f43828879003e)) (q (w 0x44264807b02ca 0x1e1402287cb03ee 0x7e2ad802300e6 0x1f34083802b0e71) (w 0x7c00887850f92 0x1f7200fc01d0f1a 0x6a445981130072 0x45409889b111a2))) (q (q (w 0x5b400e80930506 0x21cc09b885503ee 0x440bc894702ce 0xe62a989708057) (w 0x1f2c011802b0f09 0x7c2a7801d0f1a 0x3e400880628057 0x7c2a7801d0056)) (q (w 0x19d40c887388023 0x5f4029878510f2 0x743c6816d0046 0x1e7c00f854f0022) (w 0x38c04783748023 0x1f4033401f81ca 0x412015c03b0352 0x8cc01f821b0c36)))) (q (q (q (w 0x38c072816f04b6 0x27c015814e8077 0x1c2015c64b0cfe 0x25640d2403f8862) (w 0x2aa022c7b10f72 0x1e145f8873900ee 0x4400d8772808f 0x11e02387ae8037)) (q (w 0x1e143d788730159 0x155c2ad855902ce 0x1dcc0c487cd003a 0x157402340638022) (w 0x1e7c3e581f70152 0x443b9818917e2 0x7403180230f0a 0x442a7801a8023))) (q (q (w 0x6e11b809a8023 0x1fd2011c2370425 0x8dc52f4047846e 0x19e11b870280c7) (w 0x522038c2370d79 0x8dc5f24073846e 0x1fe11b80dc80f7 0x54a044c2370111)) (q (w 0x8dc5f8408f846e 0xfe236803e8127 0x2cd2032c0650fad 0xc4c008409b932a) (w 0x1f242cb802c813b 0xa4c00840a98f96 0x2b61a080108157 0x42050c0a10021))))) (q (q (q (q (w 0x51c00840bb8296 0x31e1928010817b 0x42067c1350021 0xcb400840d5827e) (w 0x39e195801081bb 0x4207cc32f0021 0xd1c00840fb864e 0x4161a1801081ff)) (q (w 0x42083c2050021 0x220c0084109910e 0x18e0318010821f 0x42089ca7f0021) (w 0x2834008411b926e 0x4964f880108243 0x42042c0850021 0x1c34008412794a2))) (q (q (w 0x4b620e80108253 0x42097c9850021 0x464008413191ba 0x19e03380108233) (w 0x42099c2690021 0xd24008413592b6 0x4ee3b480108273 0x42038c0710021)) (q (w 0x9fc008407380e6 0x5061408010827f 0x420a1c8170021 0x221400841458392) (w 0xe04e8002828f 0x42044c0890021 0x23c0084149945a 0xee04e803a8023)))) (w 0x162a015c09d0055 0x38c05780b101de 0x11f 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121510666289266),(1,1992482575180009390086),(6,14698537099),(7,120960977158258),(8,1139539360531972143),(9,517972787932028935),(11,139104395567159),(12,69520835506133846121111594),(13,7600707155339020124207),(14,183),(15,23576710133417695275835402),(16,9187518995683692052594),(17,1053936882281431087),(18,9298276038360434098290),(19,8634062628074497851506),(20,1040451924137287830),(21,130870426294833415283007510),(22,517973337956999210),(23,1035941174261735538),(24,43433863667738),(25,1017933924523991154),(26,111230362729872484297744492),(27,886458764343973439813024407599),(28,8892150385525228167183),(29,32040334496790677406572567),(31,136903895752851),(32,58830448975883),(33,517972787999858726),(34,7505115550092805134704699698167858),(35,79172420902959),(36,355814610286403609),(37,9298276019114752237646),(38,10268893322),(40,623992510040907897224212086940),(41,86871619592218),(42,87421510361223),(44,72544035327700243075948583),(45,927840491163475983),(46,13824811023),(47,9298240005717674803242),(48,113652235457531251960594505),(49,128657021624367),(50,8855491124144945102947),(51,1053940179675463727),(53,1053962173397303322),(54,131951932342296),(56,1053945678844493871),(57,1053962723153567791),(58,134704738541683),(61,1053939631060500527),(63,11142482000994619482150),(65,126456051392551),(66,93468824322163),(67,15717769847113483886411791),(68,9335137997462036176943),(69,8486321959278500765718),(70,14698569842),(71,916146359717950851494646571027),(72,1396198901371297830),(73,131951059410991),(74,113810125045895),(75,309519165923762285324668370958),(76,113260301246479),(77,995415928266244246),(79,157232243359766),(80,98415552807026),(81,8486448143088510779542),(82,1080992568866095151),(83,819754100241612915),(84,9298240005718479364138),(85,12148170899),(86,1548469),(90,139104933027954),(92,139104664330354),(93,14698111115),(94,14698143899),(95,981893580485443699),(97,116562327077014),(99,12013887643),(100,1693419988130267192),(101,1139547610426335346),(102,1121520566727778418),(103,10671595675),(104,120407194755214),(105,9298212975323011842074),(106,10671579283),(108,134704335839346),(110,12617859226),(112,1657386792527724592),(115,12617924762),(116,1612345298024603689),(118,1657386792527921200),(119,8634112154473641828406),(121,1711436585663037500),(122,69521278336081311319507059),(124,11946770586),(125,103366039781530),(126,34155253821952659124469766),(127,2072765),(128,2080555022),(129,15053083657681976754216),(130,1548461),(131,11611234443),(132,10671579270),(133,1121523315506749554),(134,129207449108594),(135,12349489325),(136,120410080493682),(137,139103993299117),(139,8634067138824708964486),(140,129207314825355),(141,120960977617043),(142,16711884824),(143,1916974),(144,16980476124),(145,113259965956124),(146,120410617757835),(147,16979935386),(148,120409141100703),(149,1824007878944710662),(150,16980050096),(151,11611226266),(152,12416622746),(153,846776797584769139),(154,16980541660),(155,420),(156,139104060088490),(157,11409793178),(158,8855148803294063091727),(159,16174719090),(160,8670789457197181001843),(161,846764151456030862),(162,819748601005752435),(163,16980000922),(164,12148097178),(166,139102986346610),(168,9298276030116109803634),(170,8855473083357954695207),(172,30790016974870),(174,139103389261938),(177,1121516714007257202),(178,413),(179,432),(181,11142342353119804121105),(184,100949475383917387656323089),(186,157232243359758),(187,563012083009683516),(190,428),(192,424),(201,481935743771099215),(202,222104838832168),(204,124259646742642),(209,2080587798),(211,136904366006386),(215,981898528287678579),(221,124259512262770),(238,54),(239,9335169523759611019379),(240,1504246261309063182),(243,517972787932479526),(257,134155586986098),(259,9298239943588489093232),(263,626472622134709627167352127603),(266,1135044010798555251),(270,120407999996018),(276,1139547609687883890),(280,26391433527334),(281,463901001410535438),(292,139104395567219),(301,463901001343385614),(302,851280397144834163),(307,136905372278899),(311,1135041810433212531),(317,50029859676174),(318,58830449360938),(324,1053963273782313099),(327,63779392602162),(331,14020088509751939129436),(334,120411019985010),(335,950359589014364275),(339,927828394320977935),(349,131955220938833),(386,12416549017),(409,8486322008206566809616),(412,1751930493697449994),(414,563016481593032760),(422,86864572850191),(423,563013732679901276),(446,12322933991431280402446),(453,131955422773392),(471,98416425255046),(507,563016481593196636),(510,8080606234080112173199),(541,28110587807869520008265734),(563,14564294809),(597,563016481593065532),(627,940906974040123966614305194044),(636,13208413748962376736809),(666,114852565094406983399596124),(715,138554573144173),(721,1072128615400135867292757213198),(745,1010267275345448851108805279782),(781,222652312666118),(782,224851335921670),(787,1035943376841785478),(798,9335151508261589835914),(805,3547423),(826,1288055334031802385),(831,3547447),(851,3481935),(852,3514703),(854,3187027),(865,124259512238194),(867,3449191),(886,3481969),(890,119860592730187),(891,3449203),(911,940910600227007776967636115516),(923,9150638968851158327395),(930,708177872841365309530366246959),(957,1925166),(1028,3481903),(1036,3481959),(1046,11142297321521979711530),(1066,3449143),(1081,3547439),(1082,139103053766856),(1084,3514655),(1097,3383631),(1108,8633787858466026315806),(1111,119857236664347),(1116,138553096110173),(1140,1918659564040838266886),(1141,32340684347767820887670790),(1142,9298275992726473170974),(1146,136350112620599),(1150,13651153631026661179442),(1160,31131758528153741401669642),(1162,13208332681418425950255),(1166,9335151499467107565724),(1175,1139531116342493384),(1182,124258908258418),(1198,14020088508102268911676),(1200,13577366650333239574576),(1203,1135022565288525917),(1207,14094508182),(1226,120410617782426),(1267,1058466873409683661),(1270,891425031574052344718489616454),(1314,127007687123079),(1326,132501754986526),(1341,136904768684185),(1385,1139531665762771132),(1400,12617973809),(1409,87421510377614),(1416,9150404784419448447030),(1440,8855148803289835233310),(1453,8486430115490425069607),(1459,8855419025868774957083),(1476,108203104088588605979025455),(1479,1139544862251368629),(1489,9298240005716868702286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573322 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x23401981510015 0x21d4569892e8067 0xa2204ec96f0186 0x23401985c50332) (w 0x1612057c1bb0406 0x2c607787991622 0x47a0a5c7370fb5 0x1b344f6411f8ef6)) (q (w 0xd8a0a7c339003e 0x54612e80a7056e 0x1eba0a9c30706c5 0x55e0be86a903c2) (w 0x2d040aa816b0665 0x202415380190482 0x1d409641558302 0x189c2ac807b0c7a))) (q (q (w 0x304003800908b2 0x51c07f80a7053e 0x1243a64075823e 0x14a024c78d0f5e) (w 0x1dca029c78d115e 0x5540c880498092 0x1ee0f7811f0ab2 0x2a204dc09b0235)) (q (w 0x1d603d807503de 0x1c14f80c10c4d 0x1ee0a280f90ab2 0x14a08dc71f0f95) (w 0x18c0c887730136 0x4f413d876680a7 0x1dcc4b3811b09ce 0x304029809b0e8a)))) (q (q (q (w 0x51407c833100c6 0x21e4093813b0266 0x1ec0b2871502fa 0xa5a029c11f00ea) (w 0x1f2c45c852d006a 0x8ac1074035861e 0xec0ba406383be 0x24011403b8202)) (q (w 0x51c12480a70a9e 0x14c08f8075824e 0x26e2a7805280f7 0xee0be88790075) (w 0x30613c82eb059d 0x12fc30d84f90329 0x23c07281f903e6 0x2064080825b0076))) (q (q (w 0x6a406086f70302 0x21a07cc13710aa 0x23ac01682310442 0x11425f828509f2) (w 0x1f404085530f66 0x60440c80c101f2 0x6a409b86f710aa 0x18742e94045823e)) (q (w 0x23c07281d303f2 0x1bdc080823304b6 0x20640d484d7026e 0x154c3dc40878302) (w 0x52c3f180870102 0x11608f8565008a 0x1b44356812b084d 0x10e41c684fd0d9a))))) (q (q (q (q (w 0xb3419e80c9051e 0x59438281a10596 0x32207cc0e50b3e 0x90447582ef03a6) (w 0x32607c80c1047e 0x4040ba808f01ca 0x594382817d10f2 0x1bdc42a81811012)) (q (w 0x3e62cf87d5026e 0x4ae04085530f61 0x1143ed87dd01f2 0x23a2022c565023e) (w 0x9f40098533007a 0x2972009c25b005a 0xa1400988eb06e6 0x13e448a85870182))) (q (q (w 0x1ddc3bf88a90352 0x1143ba88ed0efa 0x1bdc42a81811032 0x10ea016c11f026e) (w 0xab425580f3079e 0x79a001c0b70006 0x10400181ab002a 0x5f443c810102ea)) (q (w 0x4dc37b85870e2a 0x1c140c0881900c2 0x2c443c8803902ca 0x2c43cc80ef0f2e) (w 0x1bdc016878f0eda 0x14c08f809b026e 0x12fc043400380f6 0x23ac009402d8076)))) (q (q (q (w 0xb5405982ab01d2 0xe240a781a305a6 0x1eec25f8b8903ce 0x20403c85530f66) (w 0x15940d4802d00fa 0x21540c088190b8e 0x1782009c11f026e 0x11b422c826f061e)) (q (w 0x40406b80df0e9e 0x47c009812b0026 0xc03d809b0ee6 0x414073401380a6) (w 0x169c2c38275005b 0x4dc37b82191222 0x74c30e81028077 0x10c11f80150712))) (q (q (w 0x99c0ce401583ce 0x23c02080150076 0x171c2b2810102ea 0x20240be88790f32) (w 0x1e3c09b86f70302 0x153c01c879101de 0x1ec00180130eda 0x20b2001c053023e)) (q (w 0x1f240c0880915e2 0x52409881ef015a 0xe3c6811f0006 0x66c00882bd171d) (w 0x4e1c4801e8023 0x8f200ac1a90461 0x54a01cc1811012 0xf6127803b815a)))))) (q (q (q (q (q (w 0x10639d81910e9d 0x21e40ba855900b9 0x47c001811502fa 0x6443a440438ee6) (w 0x14e0348038808b 0x68c06f86750081 0x45408f817d10f2 0x79c279801e8083)) (q (w 0x4c26b401f9712 0x60440c8065122a 0x7c3e540618352 0x20642a980610352) (w 0x1e40d180310302 0x4540be887902ea 0x47c00180430082 0x2e2400981e6803f))) (q (q (w 0x1040d4801f0f66 0x68c01881811032 0x5f443c817500f2 0x47c00181150086) (w 0x15ec09c40038ee6 0x31406380a702a2 0xc3c640138112 0x9d408a81468007)) (q (w 0xb9c06f82d1013e 0x16c0c883630e92 0x44153864b0cfe 0x3fc2a8855d02ce) (w 0x7e001811f0102 0x18c14f811d08b1 0x3fc0088127028e 0x35c06f8175022a)))) (q (q (q (w 0x47c0b381010c96 0x1dcc001801f0aa2 0x7e00185570f1a 0x116a020c5570005) (w 0x1d542368a7b09c2 0x544016819c8087 0x7bc01c824f0076 0x46a016c073010a)) (q (w 0x1d340c680350662 0xd60b287150dce 0xb401a806d16cd 0x10c0ba8115042a) (w 0x35c06f817d10f2 0xc00f80410202 0xd608f8099023e 0x90416688fd0fa1))) (q (q (w 0x2144ca81ef083e 0x59c43980730052 0x35c08f81370dee 0x3f2014c0df0e9a) (w 0x14d40fc81e1092a 0x1f4402f86f50f7a 0x1c5435480290f96 0x40407280e302ca)) (q (w 0x5f443c8175022a 0x81c0644029823e 0x1f4c01487df0fd2 0x133c0b287050cfe) (w 0x394071816710e6 0x5f443c81750202 0x56c0914029823e 0x1ee43a483f701e6))))) (q (q (q (q (w 0xa43dd8ba30096 0x21e4080817501be 0xa60b2871502fa 0xa9c0ad818f0eb9) (w 0x37c022403b823e 0x3cc153803b0346 0xfdc0b287150096 0x2043dd87b91746)) (q (w 0x7c00180350052 0xc2a8811f0082 0x1e34001855d0ee6 0xe0405f4003803a) (w 0x50c0f78052803f 0x66c011402981ba 0x8e0338145014e 0x47c00d8b030015))) (q (q (w 0x6ba01ac0030282 0xff4068403b81ee 0x341d780668083 0x2f400f4043823e) (w 0xd200fc0f701aa 0xd600e80030312 0x7400880a7028d 0x1f4c04989608023)) (q (w 0xaec0b286e70f9a 0x443e580030312 0x1544022c11f006a 0x1f3403f87ae8097) (w 0x14e0b388730106 0x7408f805d0059 0x67401e8018805b 0x6600e81ef020e)))) (q (q (q (w 0x3ec13a808b0f19 0x64097819d015a 0xb407a80d70016 0xd4022818904ce) (w 0x47c001804b003a 0x20c47a80908033 0x2c02781830f1a 0x59c33f8003010a)) (q (w 0x12c00c811f003a 0x60c0c4801a8033 0x47c00c800901e2 0x24c01c40098006) (w 0x1a40a281ef00aa 0x47c00380f70306 0x153c00e80030012 0x1400e811f0046))) (q (q (w 0x424002c009000e 0x153c02940078006 0x74002801f023e 0x2600180070312) (w 0x34c00e80130149 0x45408f801f0012 0xc00280bd019e 0x1e2ac8005800e)) (q (w 0x1e32004c5530021 0x1a403a824100b2 0x240a180290156 0x49c0a381ef0312) (w 0x21cc002800301fe 0x2600e811f02ce 0x3402180410015 0xcc406e400d812a))))))) (q (q (q (q (q (q (w 0x2a43e6895d03de 0x22e40b287150fa6 0x1574004800d0f96 0xc0028185000e) (w 0x1c2a98004800f 0x2f401d8108800f 0xe0028003000e 0x5a409440058196)) (q (w 0x9c4ca805700a2 0x2f40468111001e 0x4a410e8026800f 0x35c0614009817a) (w 0x150413a80d902b2 0x574302860300e2 0x3e001811f002e 0xc11480050001))) (q (q (w 0x74024811e800b 0xac3e440118aba 0x59c001811f01be 0x1c2008c0110e9a) (w 0xb4c13a82e7021e 0x1dca009c11f05aa 0x4600e878d0022 0x42c04689950041)) (q (w 0x14a00bc0bd0006 0xda00cc01d0312 0x6e3a687d105e2 0x153c2ab85590031) (w 0x1200cc011023e 0x25a002c55d01fe 0xaec049873900ee 0x1f4c3d787bd0312)))) (q (q (q (w 0x47c3e68005002e 0x442ae85510f96 0x80c48e40058032 0x5e0d380ff016a) (w 0xc05e800d000d 0x35c13a808a800f 0x45420f80a3127a 0x1ebc3de806b0326)) (q (w 0x22e408f87cb003a 0x132400b81a7000e 0x440c28019000a 0x36c475400d8006) (w 0x3b4009806f09ea 0xad442a80150466 0x24c39c86e70662 0x5940bb834f026e))) (q (q (w 0x20c3e485970312 0x154c3e6874d0fa6 0x5c00388b9001a 0x440c2801d034e) (w 0x1324001811f0f96 0x1f4a002c019000a 0xcc407f896712ba 0x1f2c05e8009011a)) (q (w 0x5c439c40078f9a 0x1c3de87af0312 0x59438a8011030a 0x47c3e581810d4e) (w 0x1574003c0030f9a 0x3fc057400d8aa2 0x2600e80030012 0x3c2bd82e70259))))) (q (q (q (q (w 0xb3a007c0ff0242 0x1d3404187d105e2 0x4007802504ea 0x74003813f0012) (w 0x132408f813710aa 0x640028011001a 0x6c3e440078006 0x3400385530f9a)) (q (w 0x1409b86c710aa 0x160ee811f0032 0x23401f81190015 0x1e001800502c6) (w 0x464002804d0539 0x279a004c003011a 0x23400484670942 0x12ca006c0050006))) (q (q (w 0x28408b812507a6 0x58c046803f0d86 0x4600180cd000a 0xc05d821d024d) (w 0x4c522800a8027 0x1408f8073011a 0x38200ac0030aae 0x14ac0c086ed008e)) (q (w 0x1f3400a80010242 0x64408f85510576 0xcca00ac003000a 0x168c4498b5b06fa) (w 0x3841b786f10dce 0x78c08a824f0742 0xdb4093812d03ca 0x148c182819d08ce)))) (q (q (q (w 0x53405c852b0a7a 0x43409a81210226 0xaec1c587cd001a 0xa9c001801d0a9e) (w 0x540028191023e 0x27407580a0801b 0x1404680130d86 0x4e001815d01fe)) (q (w 0x4c000800f0f19 0x5400684c9014a 0x61c001801d023e 0x22bc33a4001800a) (w 0x47c0c687390ee6 0x59c32580050322 0x15642ae84c90026 0x600281870002))) (q (q (w 0x55a006c1910009 0x291400581250746 0x155c0398005011a 0x3415d811f054e) (w 0x2452007c0030aa2 0x4541b785a30d96 0x12f4075899508ba 0xcc00581a908ce)) (q (w 0xbc08c87c90012 0x14001878d011a 0x47c00682a70002 0x153c00e800f000e) (w 0x140c68010800f 0x1c00784c90002 0xc00784c9015e 0x600e8001000e)))))) (q (q (w 0x1dcc3d788af0061 0x14000811f031a 0x40c380048003 0x8fa001c55d0003) (w 0x21cc12c8083069a 0x343e681670e72 0x154c00e8003023e 0x281870002)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  intro h31 h48 h55 h59 h61 h80 h95 h96 h107 h111 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1051,(R u119 Z2003 119),(R (R Z3225 u125 125) u128 128)⟩,⟨Z320,Z1247,Z2307,Z3589⟩,⟨Z568,(R u96 Z1427 96),Z2678,Z3849⟩,⟨(R u80 Z755 80),(R u107 Z1792 107),Z2912,Z4017⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1089 18),Z2070,Z3331⟩,⟨Z353,(R Z1283 u81 81),Z2363,Z3665⟩,⟨Z625,Z1479,(R u119 Z2727 119),Z3881⟩,⟨Z922,Z1850,Z2968,Z4059⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1155 u31 31) u55 55),(R u98 Z2145 98),Z3458⟩,⟨(R u65 Z446 65),(R u82 Z1329 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3773⟩,⟨Z657,(R u96 Z1527 96),Z2793,Z3915⟩,⟨(R Z965 u81 81),(R Z1901 u97 97),(R Z3015 u114 114),Z4128⟩⟩,⟨⟨Z276,(R u96 Z1210 96),Z2239,Z3538⟩,⟨Z520,(R (R Z1390 u95 95) u123 123),(R u119 Z2626 119),Z3813⟩,⟨(R Z694 u16 16),(R u96 (R u80 Z1649 80) 96),(R u127 (R u119 Z2852 119) 127),(R (R Z3952 u48 48) u112 112)⟩,⟨(R u82 Z1007 82),(R u98 Z1949 98),(R (R Z3120 u123 123) u128 128),Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1063,Z2017,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z331,(R Z1256 u17 17),(R (R Z2323 u111 111) u125 125),Z3595⟩,⟨(R Z590 u16 16),Z1436,Z2691,Z3860⟩,⟨(R u96 (R u80 Z811 80) 96),(R u34 Z1802 34),(R (R Z2935 u59 59) u61 61),Z4038⟩⟩,⟨⟨Z141,(R u82 Z1108 82),(R u107 Z2091 107),Z3339⟩,⟨(R Z377 u16 16),Z1288,Z2375,Z3686⟩,⟨Z630,(R (R Z1495 u95 95) u125 125),(R Z2751 u125 125),Z3885⟩,⟨Z935,Z1866,Z2978,Z4063⟩⟩,⟨⟨(R u65 Z226 65),(R u119 Z1168 119),(R u98 Z2157 98),Z3465⟩,⟨(R u65 Z452 65),Z1344,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3789⟩,⟨Z663,Z1533,(R Z2802 u114 114),Z3928⟩,⟨Z970,(R u34 Z1911 34),Z3088,(R (R Z4135 u48 48) u112 112)⟩⟩,⟨⟨Z300,(R u96 Z1222 96),(R u107 Z2257 107),Z3543⟩,⟨(R u107 Z545 107),Z1397,(R u119 Z2633 119),Z3827⟩,⟨(R u80 Z713 80),(R u98 Z1736 98),Z2872,Z3959⟩,⟨(R u82 Z1011 82),Z1969,Z3192,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1071 u81 81),Z2043,Z3317⟩,⟨Z341,Z1265,(R (R Z2328 u111 111) u125 125),Z3632⟩,⟨(R u80 Z610 80),Z1444,(R Z2697 u114 114),Z3866⟩,⟨(R u96 (R u80 Z820 80) 96),(R u98 Z1827 98),Z2948,Z4045⟩⟩,⟨⟨(R Z189 u66 66),(R u82 Z1120 82),(R u107 Z2103 107),Z3397⟩,⟨(R u1 Z421 1),(R u18 Z1299 18),(R Z2379 u112 112),Z3735⟩,⟨Z634,Z1500,Z2757,Z3901⟩,⟨Z948,Z1880,Z2992,Z4108⟩⟩,⟨⟨(R u65 Z233 65),Z1185,(R u107 Z2200 107),Z3491⟩,⟨Z478,(R (R Z1364 u31 31) u59 59),Z2598,Z3799⟩,⟨Z667,(R u96 Z1538 96),(R u127 (R u119 Z2837 119) 127),Z3935⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),(R Z3094 u59 59),(R (R Z4139 u48 48) u112 112)⟩⟩,⟨⟨Z307,(R u96 Z1228 96),Z2269,Z3560⟩,⟨(R u107 Z551 107),Z1404,Z2652,Z3832⟩,⟨(R (R Z745 u16 16) u31 31),Z1752,(R Z2881 u55 55),Z3969⟩,⟨Z1025,(R Z1982 u55 55),(R Z3200 u61 61),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1076,(R Z2059 u112 112),Z3323⟩,⟨Z347,Z1274,Z2348,Z3641⟩,⟨Z620,(R (R Z1470 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3875⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),(R Z2962 u123 123),Z4049⟩⟩,⟨⟨(R u1 Z201 1),Z1130,(R u34 Z2119 34),Z3439⟩,⟨Z429,(R u82 Z1319 82),(R u63 Z2402 63),Z3756⟩,⟨Z652,Z1509,(R Z2779 u50 50),(R (R Z3909 u48 48) u112 112)⟩,⟨Z960,Z1892,Z2998,Z4112⟩⟩,⟨⟨Z244,Z1192,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3505⟩,⟨Z513,Z1370,(R (R Z2619 u55 55) u59 59),Z3805⟩,⟨Z679,(R u96 Z1542 96),(R u127 (R u119 Z2846 119) 127),Z3944⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),Z3113,Z4155⟩⟩,⟨⟨Z314,Z1239,(R Z2299 u61 61),Z3575⟩,⟨(R u107 Z557 107),Z1423,Z2656,Z3839⟩,⟨(R (R Z749 u16 16) u31 31),(R u107 Z1780 107),(R u119 Z2888 119),Z3977⟩,⟨Z1039,(R u119 Z1990 119),Z3221,Z1039⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1052,(R Z2006 u111 111),(R (R Z3226 u125 125) u128 128)⟩,⟨Z328,Z1248,Z2309,Z3591⟩,⟨Z575,Z1429,Z2681,Z3854⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1795 u97 97),Z2921,Z4022⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1095 18),Z2074,Z3333⟩,⟨Z356,(R Z1285 u81 81),Z2364,Z3680⟩,⟨Z626,Z1481,(R u119 Z2730 119),Z3882⟩,⟨Z924,Z1852,Z2969,Z4060⟩⟩,⟨⟨(R u1 Z213 1),Z1156,(R u98 Z2148 98),Z3462⟩,⟨(R u65 Z447 65),(R u82 Z1332 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3784⟩,⟨Z658,(R u96 Z1528 96),Z2794,Z3916⟩,⟨(R Z966 u81 81),(R Z1903 u97 97),(R Z3016 u114 114),Z4129⟩⟩,⟨⟨(R Z294 u66 66),(R u96 Z1213 96),Z2243,Z3539⟩,⟨Z524,(R (R Z1392 u95 95) u123 123),(R u119 Z2627 119),Z3817⟩,⟨(R Z695 u16 16),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u119 Z2855 119),Z3955⟩,⟨(R u82 Z1008 82),Z1955,(R Z3121 u123 123),Z4160⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1064,Z2021,(R u63 Z3265 63)⟩,⟨Z333,(R Z1259 u17 17),(R Z2324 u111 111),Z3596⟩,⟨(R Z591 u16 16),(R u96 Z1437 96),Z2692,Z3861⟩,⟨(R u80 Z814 80),(R u34 Z1810 34),(R (R Z2938 u59 59) u61 61),Z4040⟩⟩,⟨⟨Z146,(R u82 Z1109 82),(R u107 Z2093 107),Z3341⟩,⟨(R Z378 u16 16),(R u18 Z1290 18),(R Z2376 u112 112),Z3688⟩,⟨Z631,(R (R Z1496 u95 95) u125 125),Z2753,Z3886⟩,⟨Z936,Z1867,(R Z2989 u50 50),Z4064⟩⟩,⟨⟨(R u65 Z227 65),(R u119 Z1171 119),(R u98 Z2158 98),Z3467⟩,⟨Z460,Z1349,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3792⟩,⟨Z664,Z1534,(R Z2804 u114 114),Z3930⟩,⟨(R u18 Z971 18),(R u34 Z1912 34),Z3089,(R (R Z4136 u48 48) u112 112)⟩⟩,⟨⟨Z303,(R u96 Z1223 96),(R u107 Z2258 107),Z3547⟩,⟨(R u107 Z547 107),Z1398,(R u119 Z2639 119),Z3828⟩,⟨Z722,(R u98 Z1739 98),Z2874,Z3960⟩,⟨(R u82 Z1012 82),Z1973,Z3195,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1072 u81 81),Z2044,Z3318⟩,⟨Z343,Z1267,Z2329,Z3633⟩,⟨Z611,Z1447,(R Z2699 u114 114),Z3868⟩,⟨(R (R u80 Z825 80) u112 112),(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),Z4046⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1121 82),(R u107 Z2106 107),Z3399⟩,⟨(R u1 Z423 1),(R u18 Z1303 18),(R Z2381 u112 112),Z3738⟩,⟨Z646,Z1506,Z2762,Z3902⟩,⟨Z951,Z1882,Z2994,Z4109⟩⟩,⟨⟨(R u65 Z237 65),Z1186,(R u107 Z2205 107),Z3495⟩,⟨(R Z507 u66 66),(R (R Z1366 u31 31) u59 59),Z2610,Z3800⟩,⟨Z668,(R u96 Z1539 96),(R u127 (R u119 Z2840 119) 127),Z3936⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),(R Z3096 u59 59),(R (R Z4140 u48 48) u112 112)⟩⟩,⟨⟨Z308,Z1231,(R Z2275 u112 112),Z3561⟩,⟨(R u107 Z554 107),Z1410,Z2653,Z3833⟩,⟨(R Z746 u16 16),Z1765,(R Z2883 u55 55),(R (R Z3972 u48 48) u112 112)⟩,⟨Z1027,(R Z1983 u55 55),(R Z3201 u61 61),Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1077 18),(R Z2061 u112 112),Z3325⟩,⟨Z349,Z1277,Z2349,Z3644⟩,⟨Z621,(R (R Z1471 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z3877⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125),Z4053⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1151 u31 31) u55 55),(R u34 Z2122 34),Z3451⟩,⟨(R u65 Z434 65),(R u82 Z1322 82),(R (R Z2404 u43 43) u48 48),Z3757⟩,⟨Z653,Z1510,Z2781,Z3912⟩,⟨Z961,Z1893,Z3003,Z4113⟩⟩,⟨⟨Z249,Z1198,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3521⟩,⟨Z515,Z1375,(R (R Z2620 u55 55) u59 59),Z3806⟩,⟨Z681,Z1551,(R u127 (R u119 Z2847 119) 127),Z3945⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),Z3117,Z4156⟩⟩,⟨⟨Z315,Z1241,(R Z2300 u61 61),Z3577⟩,⟨(R u107 Z558 107),Z1424,Z2665,Z3840⟩,⟨(R Z750 u31 31),(R u107 Z1781 107),(R u119 Z2889 119),Z3978⟩,⟨Z1043,(R u119 Z1996 119),Z3222,Z1043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1057,Z2011,(R (R Z3227 u125 125) u128 128)⟩,⟨Z329,Z1251,Z2311,Z3593⟩,⟨Z585,(R u96 Z1432 96),Z2682,Z3858⟩,⟨(R u96 (R u80 Z806 80) 96),Z1799,(R (R Z2933 u59 59) u61 61),(R (R Z4025 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1103 82),Z2083,Z3335⟩,⟨Z360,(R Z1286 u81 81),Z2365,Z3682⟩,⟨Z627,Z1490,(R u119 Z2738 119),Z3883⟩,⟨Z926,Z1854,Z2971,Z4061⟩⟩,⟨⟨(R u65 Z221 65),(R u119 Z1159 119),(R u98 Z2151 98),Z3463⟩,⟨(R u65 Z449 65),Z1337,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3786⟩,⟨Z659,(R u96 Z1529 96),Z2799,Z3917⟩,⟨(R Z967 u81 81),(R Z1904 u97 97),(R Z3017 u114 114),Z4131⟩⟩,⟨⟨(R Z295 u66 66),(R u96 Z1216 96),(R u107 Z2252 107),Z3540⟩,⟨Z529,(R (R Z1393 u95 95) u123 123),Z2630,Z3823⟩,⟨(R u80 Z701 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2859,Z3956⟩,⟨(R u82 Z1009 82),Z1958,(R (R Z3122 u123 123) u128 128),Z4161⟩⟩⟩,⟨⟨⟨Z88,Z1069,Z2040,(R u63 Z3266 63)⟩,⟨Z335,(R Z1260 u17 17),(R (R Z2325 u111 111) u125 125),Z3613⟩,⟨(R u80 Z598 80),(R u96 Z1438 96),Z2693,Z3862⟩,⟨(R u96 (R u80 Z815 80) 96),(R u34 Z1813 34),Z2946,(R (R Z4041 u48 48) u112 112)⟩⟩,⟨⟨Z159,(R u82 Z1113 82),Z2096,Z3375⟩,⟨Z402,(R u18 Z1293 18),(R Z2377 u112 112),Z3697⟩,⟨Z632,(R (R Z1497 u95 95) u125 125),Z2755,Z3895⟩,⟨(R Z940 u17 17),Z1868,(R Z2990 u50 50),Z4104⟩⟩,⟨⟨(R u65 Z231 65),(R Z1176 u95 95),(R u98 Z2160 98),Z3488⟩,⟨Z471,Z1355,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3793⟩,⟨Z665,Z1535,(R Z2805 u114 114),(R (R Z3931 u48 48) u112 112)⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),(R Z3092 u59 59),(R (R Z4137 u48 48) u112 112)⟩⟩,⟨⟨Z304,(R u96 Z1225 96),(R u107 Z2259 107),Z3553⟩,⟨(R u107 Z548 107),Z1402,(R Z2644 u123 123),Z3829⟩,⟨Z724,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2877,Z3964⟩,⟨Z1021,Z1976,(R Z3198 u61 61),Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1074 u81 81),Z2053,Z3319⟩,⟨Z344,Z1268,Z2335,Z3635⟩,⟨Z618,Z1464,Z2700,Z3873⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1836 98),(R (R Z2960 u123 123) u125 125),Z4047⟩⟩,⟨⟨(R Z193 u66 66),Z1126,Z2109,Z3408⟩,⟨(R u1 Z424 1),(R u18 Z1306 18),(R u63 Z2396 63),Z3739⟩,⟨Z647,Z1507,Z2767,Z3906⟩,⟨Z952,Z1886,Z2995,Z4110⟩⟩,⟨⟨(R u65 Z238 65),Z1188,(R u107 Z2211 107),Z3496⟩,⟨(R Z509 u66 66),(R (R Z1367 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3801⟩,⟨Z669,(R u96 Z1540 96),(R u127 (R u119 Z2841 119) 127),Z3939⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),Z3111,Z4153⟩⟩,⟨⟨Z309,Z1235,Z2276,Z3572⟩,⟨Z555,Z1414,Z2654,Z3835⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z1768 u33 33) u43 43),(R Z2884 u55 55),Z3975⟩,⟨Z1032,(R Z1984 u55 55),(R Z3202 u61 61),Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1081 18),(R Z2062 u112 112),Z3327⟩,⟨Z350,Z1280,Z2361,Z3651⟩,⟨Z622,(R (R Z1473 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z3879⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1840 98),Z2965,Z4055⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1153 u31 31) u55 55),(R u34 Z2125 34),Z3452⟩,⟨(R u65 Z441 65),(R u82 Z1323 82),Z2488,Z3763⟩,⟨Z654,Z1519,Z2787,Z3913⟩,⟨Z963,Z1898,Z3004,(R (R Z4124 u48 48) u112 112)⟩⟩,⟨⟨Z261,Z1201,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3524⟩,⟨Z517,Z1381,(R u119 Z2621 119),Z3809⟩,⟨(R Z692 u16 16),(R u96 (R u80 Z1644 80) 96),(R u127 (R u119 Z2849 119) 127),Z3949⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),(R (R Z3118 u123 123) u128 128),Z4157⟩⟩,⟨⟨Z317,Z1242,(R Z2301 u61 61),Z3578⟩,⟨Z559,(R u96 Z1425 96),(R Z2670 u50 50),Z3841⟩,⟨(R u80 Z751 80),(R u107 Z1789 107),(R u119 Z2892 119),Z3979⟩,⟨(R Z1046 u17 17),Z1997,Z3223,(R Z1046 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1058,Z2014,(R u63 Z3235 63)⟩,⟨Z330,Z1254,Z2320,Z3594⟩,⟨(R Z588 u16 16),(R u96 Z1433 96),Z2683,Z3859⟩,⟨(R u96 (R u80 Z809 80) 96),(R u34 Z1801 34),(R (R Z2934 u59 59) u61 61),Z4034⟩⟩,⟨⟨Z139,(R u82 Z1107 82),(R (R Z2086 u33 33) u43 43),Z3337⟩,⟨Z363,(R Z1287 u81 81),Z2374,Z3684⟩,⟨Z628,(R Z1494 u95 95),(R u119 Z2739 119),Z3884⟩,⟨Z934,Z1855,Z2972,Z4062⟩⟩,⟨⟨(R u65 Z225 65),(R u119 Z1162 119),(R u98 Z2154 98),Z3464⟩,⟨(R u65 Z450 65),Z1341,Z2525,Z3787⟩,⟨Z660,(R u96 Z1530 96),(R Z2801 u114 114),Z3919⟩,⟨(R Z969 u81 81),Z1905,Z3071,Z4132⟩⟩,⟨⟨(R Z299 u66 66),(R u96 Z1217 96),(R u107 Z2253 107),Z3542⟩,⟨(R u107 Z542 107),Z1394,(R u119 Z2632 119),Z3826⟩,⟨Z707,(R u98 Z1735 98),Z2870,Z3957⟩,⟨(R u82 Z1010 82),Z1960,Z3177,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1070 u81 81),Z2041,(R u63 Z3269 63)⟩,⟨Z340,Z1262,(R (R Z2326 u111 111) u125 125),Z3620⟩,⟨(R u80 Z604 80),(R u96 Z1439 96),(R Z2696 u114 114),Z3864⟩,⟨(R u96 (R u80 Z817 80) 96),(R u98 Z1826 98),Z2947,Z4044⟩⟩,⟨⟨Z173,(R u82 Z1115 82),(R u107 Z2102 107),Z3392⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),(R Z2378 u112 112),Z3733⟩,⟨Z633,(R (R Z1499 u95 95) u125 125),Z2756,Z3897⟩,⟨(R Z941 u17 17),(R Z1874 u33 33),(R Z2991 u50 50),(R (R Z4105 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z232 65),Z1182,(R u107 Z2198 107),Z3489⟩,⟨Z472,(R (R Z1363 u31 31) u59 59),Z2594,Z3794⟩,⟨Z666,Z1536,(R u127 (R u119 Z2834 119) 127),Z3934⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R Z3093 u59 59),(R (R Z4138 u48 48) u112 112)⟩⟩,⟨⟨Z306,(R u96 Z1226 96),Z2265,Z3559⟩,⟨Z550,Z1403,Z2647,Z3830⟩,⟨Z735,Z1746,(R Z2880 u55 55),Z3965⟩,⟨Z1023,(R Z1979 u55 55),(R Z3199 u61 61),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1075 u81 81),Z2056,Z3321⟩,⟨Z346,Z1273,Z2339,Z3639⟩,⟨Z619,(R (R Z1469 u31 31) u61 61),Z2707,Z3874⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125),Z4048⟩⟩,⟨⟨Z194,Z1129,(R Z2115 u97 97),Z3434⟩,⟨(R u1 Z426 1),(R u82 Z1316 82),(R u63 Z2398 63),Z3741⟩,⟨Z648,Z1508,Z2768,Z3908⟩,⟨Z953,Z1887,Z2997,Z4111⟩⟩,⟨⟨(R u65 Z239 65),Z1189,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3500⟩,⟨Z512,Z1369,(R (R Z2616 u55 55) u59 59),Z3803⟩,⟨Z671,(R u96 Z1541 96),(R u127 (R u119 Z2843 119) 127),Z3940⟩,⟨(R u18 Z986 18),(R u98 Z1938 98),Z3112,Z4154⟩⟩,⟨⟨Z310,Z1236,(R Z2297 u61 61),Z3574⟩,⟨(R u107 Z556 107),(R u96 Z1421 96),Z2655,Z3837⟩,⟨(R (R Z748 u16 16) u31 31),(R u107 Z1777 107),(R u119 Z2886 119),Z3976⟩,⟨Z1038,(R u119 Z1987 119),Z3220,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1087 18),Z2064,Z3328⟩,⟨Z351,(R Z1282 u81 81),Z2362,Z3663⟩,⟨Z624,Z1478,(R (R Z2726 u55 55) u61 61),Z3880⟩,⟨Z917,(R u98 Z1841 98),Z2966,(R (R Z4056 u48 48) u112 112)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1154 u31 31) u55 55),(R u34 Z2131 34),Z3456⟩,⟨(R u65 Z443 65),(R u82 Z1325 82),Z2499,Z3765⟩,⟨Z656,Z1520,Z2788,Z3914⟩,⟨(R Z964 u81 81),(R Z1900 u97 97),(R Z3013 u114 114),Z4127⟩⟩,⟨⟨(R Z272 u2 2),(R Z1208 u32 32),Z2223,Z3536⟩,⟨Z518,(R (R Z1389 u95 95) u123 123),Z2623,Z3810⟩,⟨(R Z693 u16 16),(R u96 (R u80 Z1646 80) 96),(R u127 (R u119 Z2850 119) 127),Z3951⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128),Z4158⟩⟩,⟨⟨Z318,Z1245,(R Z2302 u61 61),Z3579⟩,⟨Z565,(R u96 Z1426 96),(R Z2673 u50 50),Z3848⟩,⟨(R u80 Z752 80),(R u107 Z1790 107),(R Z2911 u128 128),Z3980⟩,⟨(R Z1048 u17 17),(R u119 Z2000 119),(R (R Z3224 u125 125) u128 128),(R Z1048 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
