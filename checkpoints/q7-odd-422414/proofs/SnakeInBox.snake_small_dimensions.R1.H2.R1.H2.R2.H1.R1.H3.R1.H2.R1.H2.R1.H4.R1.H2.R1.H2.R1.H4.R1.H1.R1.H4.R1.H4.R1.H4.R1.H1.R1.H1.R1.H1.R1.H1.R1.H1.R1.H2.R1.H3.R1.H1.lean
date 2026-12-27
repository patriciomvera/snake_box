import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3359083) (lf 141838208024582) (lf 141838208024582)) (lf 1482925) (lf 14228750536) (lf 1612345848116297766)) (node (node (lf 1171471) (lf 102265050841116) (lf 1171471) (lf 1171471)) (lf 4094042157) (lf 5436432399) (lf 132506789224625)) (node (node (lf 99516339626131) (lf 136354475212896) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 6241820693) (lf 3195139)) (node (lf 120409073868939) (lf 66524816023605) (lf 9150562459341049888920) (lf 3391803))) (node (node (node (lf 10134560903) (lf 3178869) (lf 10134560903) (lf 10134560903)) (lf 100617059360903) (lf 5436416071) (lf 13282160193960348811304)) (node (node (lf 79174434898054) (lf 102266795671606) (lf 79174434898054) (lf 79174434898054)) (lf 1360113478899417126) (lf 7583965201) (lf 134706483716275)) (node (lf 47832446984211) (lf 102816485367955) (lf 48934106488855) (lf 3457297)) (node (lf 8117414157133615939724) (lf 103916399648939) (lf 53332555816989) (lf 3260741))) (node (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (lf 15637749927) (lf 14564270217) (lf 58830516477995)) (node (node (lf 114910844690577) (lf 131953878499386) (lf 114910844690577) (lf 114910844690577)) (lf 62125695688749) (lf 1080987069898621072) (lf 134706416484532)) (node (lf 963870386017198214) (lf 12685058227) (lf 1777753) (lf 3522847)) (node (lf 6509830173) (lf 11658630518499183001628) (lf 1008927827197329564) (lf 3359063))) (node (node (node (lf 7453250302387237781643) (lf 136349106503696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102816082665643) (lf 5436448843) (lf 132507057873101)) (node (node (lf 12013707411) (lf 128657222615126) (lf 12013707411) (lf 12013707411)) (lf 132503030849709) (lf 118211795902611) (lf 1990891)) (node (lf 3959660571) (lf 100617260679318) (lf 136903762043093) (lf 3457327)) (node (lf 123705863938201) (lf 35738221944865) (lf 123709823778976) (lf 3318163)))) (node (node (node (node (lf 9799024774) (lf 3244397) (lf 9799024774) (lf 9799024774)) (lf 56628003282983) (lf 4899528711) (lf 128108608643239)) (node (node (lf 3154255887) (lf 123155772080156) (lf 3154255887) (lf 3154255887)) (lf 12684992683) (lf 183623811153934) (lf 132506722107568)) (node (node (lf 810733705035423890) (lf 133056342933606) (lf 810733705035423890) (lf 810733705035423890)) (lf 63225878454323) (lf 16443416787) (lf 3293443)) (node (lf 981886983818403978) (lf 66524816023577) (lf 50033349713947) (lf 3522875))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (lf 819750800968704134) (lf 7047094345) (lf 132506789404873)) (node (node (lf 44531361898505) (lf 123157516910646) (lf 44531361898505) (lf 44531361898505)) (lf 97318524510375) (lf 62128917192721) (lf 16309182643)) (node (lf 47832446984199) (lf 133602945163411) (lf 1540279456911376406) (lf 3211543)) (node (lf 2214813711) (lf 12550824091) (lf 53332555702301) (lf 3244363))) (node (node (node (lf 2885902347) (lf 85771570872336) (lf 2885902347) (lf 2885902347)) (lf 1044931881915957384) (lf 7181279307) (lf 1630361895557480490)) (node (node (lf 1204243) (lf 117660629778496) (lf 1204243) (lf 1204243)) (lf 35737416622097) (lf 47834460741651) (lf 70926621024313)) (node (lf 84628054252200188107210772) (lf 16443220149) (lf 53332287348809) (lf 3260709)) (node (lf 4362346513) (lf 103916399665309) (lf 53332555800657) (lf 3490135))) (node (node (node (lf 42333143965709) (lf 102264782405656) (lf 42333143965709) (lf 42333143965709)) (lf 102816082649227) (lf 7315529805) (lf 130307833036972)) (node (node (lf 14161207443) (lf 1753174) (lf 14161207443) (lf 14161207443)) (lf 106114751783057) (lf 1089990970954121427) (lf 1925307)) (node (lf 6107127827) (lf 12282282134) (lf 123709622509721) (lf 3211569)) (node (lf 106113677861009) (lf 11806492703664571285536) (lf 63229100089443) (lf 3539297)))) (node (node (node (node (lf 1543626759) (lf 3457393) (lf 1543626759) (lf 1543626759)) (lf 56628003266567) (lf 6912794631) (lf 1044962122311188646)) (node (node (lf 122891) (lf 133051376877596) (lf 122891) (lf 122891)) (lf 15906250925) (lf 6510223437) (lf 1666395641519816786)) (node (node (lf 1237015) (lf 133056611369066) (lf 1237015) (lf 1237015)) (lf 63225610002451) (lf 14564368533) (lf 3449251)) (node (lf 85837127663781805736280084) (lf 33539064487979) (lf 1558295504352788506) (lf 3375425))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (lf 3288670247) (lf 14027399367) (lf 136905372803273)) (node (node (lf 82209907429036952849072140) (lf 136351656640566) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 96768768688294) (lf 132506252353737) (lf 66528306159669)) (node (lf 100615582834823) (lf 1089973376486105234) (lf 119311441649815) (lf 3522841)) (node (lf 157232310468630) (lf 35738222026805) (lf 123709890978005) (lf 3408207))) (node (node (node (lf 9597722763) (lf 105562780467216) (lf 9597722763) (lf 9597722763)) (lf 58827831877675) (lf 58829979607051) (lf 15772442827)) (node (node (lf 1812127763) (lf 128655746220096) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 50033618214931) (lf 13872528070710125068344)) (node (lf 720660063086346376) (lf 31339772796967) (lf 66526426882073) (lf 3211559)) (node (lf 35736342732825) (lf 864795044787683500) (lf 12987084341976316379168) (lf 3391835))) (node (node (node (lf 112710479093899) (lf 123155503644696) (lf 112710479093899) (lf 112710479093899)) (lf 1053944579064430763) (lf 15906480331) (lf 13577380161132188991568)) (node (node (lf 7748434236364146507923) (lf 131956025983066) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607917) (lf 1089990970954113170) (lf 8658034801)) (node (lf 50031738707979) (lf 66524279136309) (lf 123709622493337) (lf 3309875)) (node (lf 864779649611399312) (lf 12953551024) (lf 133606435250403) (lf 3408231)))) (node (node (node (node (lf 4764917767) (lf 3391859) (lf 4764917767) (lf 4764917767)) (lf 100617059377319) (lf 127008023044231) (lf 66528037642343)) (node (node (lf 3154239495) (lf 123156980039726) (lf 3154239495) (lf 3154239495)) (lf 26941189349415) (lf 7583965257) (lf 16443662563)) (node (node (lf 5838675991) (lf 1966192) (lf 5838675991) (lf 5838675991)) (lf 11289920815357093109778) (lf 9003002018649834406036) (lf 3383707)) (node (lf 121508719730837) (lf 1414163272303001642) (lf 990912328639266970) (lf 3547567))) (node (node (node (lf 84122371432583) (lf 3359103) (lf 84122371432583) (lf 84122371432583)) (lf 7046832169) (lf 14564335817) (lf 1117020816129196200)) (node (node (lf 97317584773263) (lf 119859250413626) (lf 97317584773263) (lf 97317584773263)) (lf 96218677297294) (lf 1080987069898653896) (lf 136905641320629)) (node (lf 118209782145159) (lf 7852171315) (lf 118761685926038) (lf 3408159)) (node (lf 1318945) (lf 33539064438813) (lf 121510733389981) (lf 3539279))) (node (node (node (lf 11476787339) (lf 126453501706256) (lf 11476787339) (lf 11476787339)) (lf 58827831861259) (lf 119860459298954) (lf 62129722712141)) (node (node (lf 5570256915) (lf 1572928) (lf 5570256915) (lf 5570256915)) (lf 91882494582086001678942224) (lf 12470512451469814947858) (lf 16712106216)) (node (lf 972865490711117960) (lf 1396146674501828630) (lf 53332287234073) (lf 3309867)) (node (lf 53330676293657) (lf 864795044384964764) (lf 123709890896033) (lf 3178845))) (node (node (node (lf 112711552868493) (lf 133051108442136) (lf 112711552868493) (lf 112711552868493)) (lf 3288703019) (lf 15906611405) (lf 13577380161131920359472)) (node (node (lf 10182981059645553156114) (lf 126458870415456) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132503030800529) (lf 7852433491) (lf 8657969217)) (node (lf 102814874558603) (lf 31339772715033) (lf 136904298930329) (lf 3473719)) (node (lf 368681) (lf 178126521466952) (lf 1892455) (lf 3539303))))) (node (node (node (node (node (lf 1138823) (lf 3391851) (lf 1138823) (lf 1138823)) (lf 12081004712) (lf 1630279) (lf 1612345848116068390)) (node (node (lf 1140973579) (lf 105563585773596) (lf 1140973579) (lf 1140973579)) (lf 7315267629) (lf 5436399631) (lf 132506990739664)) (node (node (lf 117110136283283) (lf 1835104) (lf 117110136283283) (lf 117110136283283)) (lf 32439284441139) (lf 7852433429) (lf 3227907)) (node (lf 837755303000948874) (lf 66524279119897) (lf 9150593986187708924056) (lf 3440955))) (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (lf 127005875364007) (lf 5973286983) (lf 13282196222757367775272)) (node (node (lf 95667176464522) (lf 105565330604086) (lf 95667176464522) (lf 95667176464522)) (lf 1360113478899417102) (lf 62128917192781) (lf 134706483585203)) (node (lf 3691175943) (lf 133602810945683) (lf 47834326425623) (lf 3424531)) (node (lf 8117414155484147122316) (lf 12685107379) (lf 51133398294557) (lf 3293509))) (node (node (node (lf 1812062219) (lf 3506559) (lf 1812062219) (lf 1812062219)) (lf 11879653513) (lf 15638012041) (lf 1630362445917470794)) (node (node (lf 7674638247921714299016) (lf 133053390143546) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622121) (lf 1728595) (lf 2039929)) (node (lf 963870385950048390) (lf 12148170901) (lf 53332287348821) (lf 3178789)) (node (lf 2214797329) (lf 106115557187765) (lf 1008927827197264028) (lf 3408215))) (node (node (node (lf 1155085) (lf 1179664) (lf 1155085) (lf 1155085)) (lf 96218878664843) (lf 6241755211) (lf 132507057873069)) (node (node (lf 14161191059) (lf 131955757547606) (lf 14161191059) (lf 14161191059)) (lf 106114751783081) (lf 133605361377491) (lf 1990875)) (node (lf 6107144219) (lf 12282380454) (lf 119311441764505) (lf 3506479)) (node (lf 106113677893777) (lf 35737953509409) (lf 123709555343520) (lf 3375457)))) (node (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (lf 56628540153895) (lf 56630687899719) (lf 128108608413863)) (node (node (lf 139279) (lf 126454307012636) (lf 139279) (lf 139279)) (lf 15906218155) (lf 183623811121166) (lf 1990771)) (node (node (lf 954848893111279762) (lf 136354877866086) (lf 954848893111279762) (lf 954848893111279762)) (lf 63225475784723) (lf 14295916693) (lf 3326211)) (node (lf 1286173) (lf 66524279021593) (lf 1558296054712647754) (lf 3277117))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (lf 1035923583082487942) (lf 5436416009) (lf 132506789404841)) (node (node (lf 44533509398543) (lf 126456051843126) (lf 44533509398543) (lf 44533509398543)) (lf 97318524510351) (lf 132506252353741) (lf 1099011914909499570)) (node (lf 84023517546404981246148614) (lf 837769598330101906) (lf 1540278906820018198) (lf 3375385)) (node (lf 2214780943) (lf 12550758555) (lf 12839366271999406669900) (lf 3293515))) (node (node (node (lf 5033385995) (lf 95667175669776) (lf 5033385995) (lf 5033385995)) (lf 1400875) (lf 7181393995) (lf 15906726115)) (node (node (lf 1812111379) (lf 119859653066816) (lf 1812111379) (lf 1812111379)) (lf 62126769446959) (lf 63228026200147) (lf 66527500640313)) (node (lf 84628054252200188107210760) (lf 16443154581) (lf 66526963769431) (lf 3309861)) (node (lf 6509830161) (lf 103916399599773) (lf 53332287299617) (lf 3539287))) (node (node (node (lf 86321394720907) (lf 105563317338136) (lf 86321394720907) (lf 86321394720907)) (lf 129205167055019) (lf 7315628109) (lf 1974385)) (node (node (lf 12013756563) (lf 123159932829786) (lf 12013756563) (lf 12013756563)) (lf 132504104607919) (lf 981902380739747986) (lf 1794235)) (node (lf 3959644171) (lf 100617260679318) (lf 136903762043081) (lf 3244337)) (node (lf 123705863905425) (lf 11806492703664302850080) (lf 194620672491619) (lf 3162467)))) (node (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (lf 10846928735012546469894) (lf 56630687883271) (lf 127558852591782)) (node (node (lf 3154239499) (lf 136349911810076) (lf 3154239499) (lf 3154239499)) (lf 15906349229) (lf 7583965261) (lf 1666395641519816754)) (node (node (lf 1677910035) (lf 136355146301546) (lf 1677910035) (lf 1677910035)) (lf 63225878437907) (lf 16443482325) (lf 3482023)) (node (lf 85837127663781805736280076) (lf 33539064487963) (lf 14832853203) (lf 3440961))) (node (node (node (lf 13745036271623) (lf 3187075) (lf 13745036271623) (lf 13745036271623)) (lf 3825541159) (lf 14564270279) (lf 136905372803241)) (node (node (lf 82209907429036952849072136) (lf 1490998) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 792729753094504590) (lf 123709085524113) (lf 1675403390463148084)) (node (lf 118207768879239) (lf 1482805) (lf 118211661586583) (lf 3244315)) (node (lf 157232310468622) (lf 35738222026797) (lf 123709890977997) (lf 3440975))) (node (node (node (lf 10403029131) (lf 117657408552976) (lf 10403029131) (lf 10403029131)) (lf 32438747488267) (lf 12175328519691929477130) (lf 15772442795)) (node (node (lf 3422740499) (lf 131954281152576) (lf 3422740499) (lf 3422740499)) (lf 35737416572945) (lf 63227757748243) (lf 13872528070709319761976)) (node (lf 972865490711134356) (lf 31339772796951) (lf 66526963769429) (lf 3309863)) (node (lf 53328528777241) (lf 864795044787683484) (lf 12987084341976047943712) (lf 3473755))) (node (node (node (lf 112711552835723) (lf 126454038577176) (lf 112711552835723) (lf 112711552835723)) (lf 1053937981860438154) (lf 14832771277) (lf 13577380161132188991536)) (node (node (lf 15944596496403) (lf 133055537627226) (lf 15944596496403) (lf 15944596496403)) (lf 132503030833297) (lf 1744981) (lf 8658034785)) (node (lf 85232590957988797898440714) (lf 35737953558569) (lf 136903762026649) (lf 3326259)) (node (lf 1008894837687255184) (lf 12953551008) (lf 15705358563) (lf 3424615)))) (node (node (node (node (lf 4765048839) (lf 3424627) (lf 4765048839) (lf 4765048839)) (lf 127005338443943) (lf 117661167575174) (lf 62129454243881)) (node (node (lf 385039) (lf 131953073193006) (lf 385039) (lf 385039)) (lf 26941189349391) (lf 5436416017) (lf 16443662547)) (node (node (lf 47832447000599) (lf 1982578) (lf 47832447000599) (lf 47832447000599)) (lf 102816619602099) (lf 1761367) (lf 3424519)) (node (lf 6936696433977169445004) (lf 1414163272303001626) (lf 1810525) (lf 3178821))) (node (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (lf 7046897705) (lf 15638077641) (lf 1117024664621220008)) (node (node (lf 114909770817679) (lf 123157785346106) (lf 114909770817679) (lf 114909770817679)) (lf 1450033) (lf 1008921229187940496) (lf 136905641074869)) (node (lf 819738705199775878) (lf 4094107701) (lf 972895731106496662) (lf 3440927)) (node (lf 2214830105) (lf 35738221977629) (lf 123709890928797) (lf 3162451))) (node (node (node (lf 13624270987) (lf 128652524994576) (lf 13624270987) (lf 13624270987)) (lf 10994520702001000833034) (lf 128656552321162) (lf 62129722712109)) (node (node (lf 82814444134824463330082835) (lf 119861129461846) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 91882494649641645356941328) (lf 12470512453668838203410) (lf 16712106200)) (node (lf 1269787) (lf 1396146674501730326) (lf 66526963769369) (lf 3359023)) (node (lf 53330676293649) (lf 1581121) (lf 123709622460577) (lf 3244381))) (node (node (node (lf 112711552966797) (lf 136349643374616) (lf 112711552966797) (lf 112711552966797)) (lf 4094009387) (lf 14832738445) (lf 132507057856721)) (node (node (lf 86321931657363) (lf 128657893703776) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607889) (lf 6241853525) (lf 8657838145)) (node (lf 120407060603019) (lf 66524279136297) (lf 136903761928345) (lf 3506487)) (node (lf 160532187676712) (lf 1679561) (lf 57731273252903) (lf 3178857))))) (node (node (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 5839069255) (lf 1612345298024710182)) (node (node (lf 1140973575) (lf 117658213859356) (lf 1140973575) (lf 1140973575)) (lf 7315365933) (lf 5033746447) (lf 132506990739632)) (node (node (lf 99516339658901) (lf 128658296356966) (lf 99516339658901) (lf 99516339658901)) (lf 63225610018867) (lf 14564368595) (lf 3260675)) (node (lf 981870491076804746) (lf 35737953443865) (lf 1794139) (lf 3473723))) (node (node (node (lf 13355786375) (lf 3309941) (lf 13355786375) (lf 13355786375)) (lf 127005338427527) (lf 7047028807) (lf 13282196226605859799080)) (node (node (lf 95667176464518) (lf 117659958689846) (lf 95667176464518) (lf 95667176464518)) (lf 1360113478899384334) (lf 62128917192777) (lf 16309313747)) (node (lf 5838659591) (lf 102816619585683) (lf 1540279456911474758) (lf 3178773)) (node (lf 8117414157133615890572) (lf 12685107371) (lf 51133398229021) (lf 3342661))) (node (node (node (lf 2885804043) (lf 3539327) (lf 2885804043) (lf 2885804043)) (lf 15637815465) (lf 1663051) (lf 1630362445917470762)) (node (node (lf 7674638256168252850316) (lf 136351925076026) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941189333009) (lf 50033618231379) (lf 66528306077785)) (node (lf 1253401) (lf 16443154611) (lf 66526426882133) (lf 3195173)) (node (lf 4362346521) (lf 106115557187757) (lf 995415378645057692) (lf 3424599))) (node (node (node (lf 15944059559947) (lf 85772107743256) (lf 15944059559947) (lf 15944059559947)) (lf 129204361732267) (lf 7315497035) (lf 132507057627309)) (node (node (lf 10403111059) (lf 133055269191766) (lf 10403111059) (lf 10403111059)) (lf 97318524493969) (lf 120410953375891) (lf 1990843)) (node (lf 50031738724379) (lf 12282380438) (lf 123709622509769) (lf 3522863)) (node (lf 123705863938193) (lf 11806492703664571351088) (lf 1013430876934635680) (lf 3490145)))) (node (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (lf 30239724199943) (lf 6912925767) (lf 127558852821190)) (node (node (lf 3154255887) (lf 128653330300956) (lf 3154255887) (lf 3154255887)) (lf 12685025453) (lf 183623408467982) (lf 64329148424243)) (node (node (lf 954862087250813074) (lf 1884262) (lf 954862087250813074) (lf 954862087250813074)) (lf 32439284424723) (lf 14832836821) (lf 3350935)) (node (lf 51131384569869) (lf 94300641436780481776877608) (lf 1558296054712647706) (lf 3309885))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (lf 1035927981128999046) (lf 7047159881) (lf 136904835915977)) (node (node (lf 44531361882121) (lf 128655075131446) (lf 44531361882121) (lf 44531361882121)) (lf 97318524477583) (lf 123709085556881) (lf 2007157)) (node (lf 100615582834835) (lf 1089973376620331187) (lf 119311441748167) (lf 3424537)) (node (lf 1812127759) (lf 846779546229620890) (lf 12839352759550854397980) (lf 3342667))) (node (node (node (lf 5033517067) (lf 100065222246416) (lf 5033517067) (lf 5033517067)) (lf 32438747504683) (lf 6107521035) (lf 15906726059)) (node (node (lf 3422724115) (lf 123158187999296) (lf 3422724115) (lf 3422724115)) (lf 62125695688721) (lf 63227623530515) (lf 13872528070710125199448)) (node (lf 119307280507029) (lf 1098981675319574676) (lf 53332287348761) (lf 3326245)) (node (lf 6510092321) (lf 106115557138589) (lf 12987084341976316444752) (lf 3211609))) (node (node (node (lf 112709673787531) (lf 117657945423896) (lf 112709673787531) (lf 112709673787531)) (lf 129204361715851) (lf 14027432139) (lf 62129722695729)) (node (node (lf 14161240211) (lf 126458467762266) (lf 14161240211) (lf 14161240211)) (lf 132503030849681) (lf 1089988771796639890) (lf 133056612221114)) (node (lf 6107127819) (lf 35737953558581) (lf 136903762043033) (lf 3162419)) (node (lf 123708011454617) (lf 106115557105825) (lf 194621209362531) (lf 3309923)))) (node (node (node (node (lf 4764852231) (lf 3506545) (lf 4764852231) (lf 4764852231)) (lf 10847144907794660253702) (lf 12027736550504451858438) (lf 127008761233574)) (node (node (lf 3154239495) (lf 1277980) (lf 3154239495) (lf 3154239495)) (lf 8707709976289488486540) (lf 5436448785) (lf 1666395641519685682)) (node (node (lf 1677910023) (lf 1917034) (lf 1677910023) (lf 1677910023)) (lf 11289668611578937106450) (lf 14832803989) (lf 3514795)) (node (lf 121506840682645) (lf 33539064422427) (lf 14832853147) (lf 3506497))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (lf 7046766631) (lf 15638012103) (lf 136904835670185)) (node (node (lf 88520417992841) (lf 105565599039546) (lf 88520417992841) (lf 88520417992841)) (lf 96768768688270) (lf 132505178546321) (lf 1675405039931916340)) (node (lf 118209782161559) (lf 3825639475) (lf 118761685926086) (lf 3391773)) (node (lf 157232310435854) (lf 35738222026781) (lf 123709890977949) (lf 3457359))) (node (node (node (lf 11476770955) (lf 119856431841296) (lf 11476770955) (lf 11476770955)) (lf 58827831894059) (lf 120410282221707) (lf 1062978719843958954)) (node (node (lf 5570224147) (lf 133053792796736) (lf 5570224147) (lf 5570224147)) (lf 62126769446953) (lf 63228026183699) (lf 136905641238745)) (node (lf 972861642219094152) (lf 30239992635415) (lf 53332287332377) (lf 3162411)) (node (lf 53328528777233) (lf 864795044787617948) (lf 123709890961617) (lf 3490139))) (node (node (node (lf 95118293082253) (lf 128653061865496) (lf 95118293082253) (lf 95118293082253)) (lf 1053944578930204810) (lf 15906513101) (lf 13577312604388730732592)) (node (node (lf 29139004497941) (lf 136354072559706) (lf 29139004497941) (lf 29139004497941)) (lf 106114751733905) (lf 5973385299) (lf 8658034753)) (node (lf 102814874558611) (lf 35737953558553) (lf 136904298930377) (lf 3408183)) (node (lf 1008911880453062808) (lf 106115489988768) (lf 16242229475) (lf 3457383)))) (node (node (node (node (lf 79187223900077411688054791) (lf 3473779) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 100616656707719) (lf 126457260597382) (lf 66527500755017)) (node (node (lf 96216999387275) (lf 136351119769646) (lf 96216999387275) (lf 96216999387275)) (lf 26941189316623) (lf 7584096337) (lf 16443662515)) (node (node (lf 3691175955) (lf 2031736) (lf 3691175955) (lf 3691175955)) (lf 100617462112403) (lf 48934106587207) (lf 3391755)) (node (lf 8117288054694580748428) (lf 1414163272302936090) (lf 53332555817045) (lf 3195205))) (node (node (node (lf 900812294115631238) (lf 3408255) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653543) (lf 14027399305) (lf 1925227)) (node (node (lf 97316510998665) (lf 126456320278586) (lf 97316510998665) (lf 97316510998665)) (lf 35737416622125) (lf 1080978823225868432) (lf 136355885498580)) (node (lf 963853893275631750) (lf 7852204085) (lf 118761685827734) (lf 3473695)) (node (lf 2214830097) (lf 11658630518499585720364) (lf 123709890863261) (lf 3277139))) (node (node (node (lf 11476885643) (lf 131951059927056) (lf 11476885643) (lf 11476885643)) (lf 10994736874783114616842) (lf 128657491845258) (lf 1639370194860736556)) (node (node (lf 10134659219) (lf 123159664394326) (lf 10134659219) (lf 10134659219)) (lf 106114751783085) (lf 120410953392339) (lf 16712007896)) (node (lf 1946378259) (lf 1396146124410372118) (lf 103972048106303450790821912) (lf 3408175)) (node (lf 88521223381137) (lf 35738222010417) (lf 123709823844560) (lf 3293533))) (node (node (node (lf 774704907479523466) (lf 1245208) (lf 774704907479523466) (lf 774704907479523466)) (lf 3020251149) (lf 8707854109071898132620) (lf 132507057856689)) (node (node (lf 99516071190675) (lf 131956428636256) (lf 99516071190675) (lf 99516071190675)) (lf 8855234388183685070992) (lf 7852466261) (lf 3162371)) (node (lf 120409073885339) (lf 66524279136281) (lf 9150593986187843240136) (lf 3522871)) (node (lf 1417385) (lf 1745097) (lf 56631493189671) (lf 3211625))))) (node (node (node (node (node (lf 1204363) (lf 3178861) (lf 1204363) (lf 1204363)) (lf 30239724216359) (lf 6912811079) (lf 128108608643271)) (node (node (lf 1140973575) (lf 119857237147676) (lf 1140973575) (lf 1140973575)) (lf 11879686315) (lf 183623811153990) (lf 132506990543024)) (node (node (lf 117108525703317) (lf 131956831289446) (lf 117108525703317) (lf 117108525703317)) (lf 32439150206995) (lf 14832804051) (lf 3285391)) (node (lf 981886983818403986) (lf 66524816023593) (lf 51133398212635) (lf 3506491))) (node (node (node (lf 10134610055) (lf 3342709) (lf 10134610055) (lf 10134610055)) (lf 127005875298439) (lf 5973352521) (lf 136905372803303)) (node (node (lf 1187857) (lf 119858981978166) (lf 1187857) (lf 1187857)) (lf 1360112928808026126) (lf 53331750363153) (lf 16309313715)) (node (lf 5838921751) (lf 133603213631667) (lf 1540279456911474710) (lf 3277077)) (node (lf 2214813719) (lf 12550824107) (lf 53332555767837) (lf 3211591))) (node (node (node (lf 5033287691) (lf 83572547584016) (lf 5033287691) (lf 5033287691)) (lf 15637749897) (lf 6107537483) (lf 1630362445917274154)) (node (node (lf 7674638256168252850312) (lf 1523770) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688745) (lf 63227757764691) (lf 70926621024345)) (node (lf 84628054144109948558278664) (lf 12685058197) (lf 48934106603545) (lf 3227941)) (node (lf 6509830169) (lf 106115557187741) (lf 1843297) (lf 3473751))) (node (node (node (lf 24740957921293) (lf 100065759117336) (lf 24740957921293) (lf 24740957921293)) (lf 129204227498123) (lf 6241787981) (lf 131957302050988)) (node (node (lf 12013723795) (lf 136353804124246) (lf 12013723795) (lf 12013723795)) (lf 132503030849705) (lf 133605092909203) (lf 1925339)) (node (lf 3959644179) (lf 100617260679318) (lf 136904298930391) (lf 3178801)) (node (lf 123708011454621) (lf 11806492703664571351072) (lf 1859683) (lf 3514795)))) (node (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (lf 56628540203047) (lf 5839052807) (lf 127558852821158)) (node (node (lf 3154239499) (lf 131951865233436) (lf 3154239499) (lf 3154239499)) (lf 11879686285) (lf 1712209) (lf 63228563054643)) (node (node (lf 954862087519248530) (lf 131957099724906) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225878470707) (lf 16443449557) (lf 3416479)) (node (lf 85835946946058649289785356) (lf 1531963) (lf 1558296054712582170) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 7047028745) (lf 136904835915945)) (node (node (lf 82208726765350394861289480) (lf 131953610063926) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 792729753094504590) (lf 132505178579089) (lf 66528306159701)) (node (lf 118207768879251) (lf 1089971177462849682) (lf 119311441748119) (lf 3490073)) (node (lf 1288047087359016974) (lf 1548349) (lf 12839366271999003951132) (lf 3359055))) (node (node (node (lf 80396297311661228071944203) (lf 102264245534736) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 58827026571307) (lf 7181262859) (lf 130307900137643)) (node (node (lf 5570207763) (lf 126456722931776) (lf 5570207763) (lf 5570207763)) (lf 35737416605713) (lf 63228026216531) (lf 13872528070710125199416)) (node (lf 119307817394327) (lf 1499191) (lf 66526426882121) (lf 3162407)) (node (lf 18143888220177) (lf 106115557073053) (lf 12987084341976316444704) (lf 3359067))) (node (node (node (lf 95118293049483) (lf 119856968712216) (lf 95118293049483) (lf 95118293049483)) (lf 837765199746654346) (lf 14832738507) (lf 62129454063665)) (node (node (lf 14161436819) (lf 128657491050586) (lf 14161436819) (lf 14161436819)) (lf 106114751766673) (lf 1089990970819895442) (lf 3129472)) (node (lf 6107389979) (lf 31339772813337) (lf 136904298930389) (lf 3277107)) (node (lf 123708011454609) (lf 106115489988768) (lf 194621209395299) (lf 3342691)))) (node (node (node (node (lf 2617434119) (lf 3539313) (lf 2617434119) (lf 2617434119)) (lf 10847144912192706764806) (lf 127008023060679) (lf 1908841)) (node (node (lf 122887) (lf 105564793733166) (lf 122887) (lf 122887)) (lf 1433647) (lf 6510223433) (lf 1666395090623021106)) (node (node (lf 3691192343) (lf 136355548954736) (lf 3691192343) (lf 3691192343)) (lf 11289920813158069854226) (lf 16443416725) (lf 3547567)) (node (lf 103914654638221) (lf 32439015923739) (lf 14698569931) (lf 3522881))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 40133852274697) (lf 40133852274697)) (lf 3825606697) (lf 13490512009) (lf 1080992019110232232)) (node (node (lf 114908697059465) (lf 117660227125306) (lf 114908697059465) (lf 114908697059465)) (lf 96768768655502) (lf 132506252353681) (lf 136905641320661)) (node (lf 118209782145171) (lf 4094074931) (lf 972895731106496662) (lf 3359007)) (node (lf 157231907782670) (lf 33539064504349) (lf 121510733455517) (lf 3490127))) (node (node (node (lf 10403045515) (lf 123154966773776) (lf 10403045515) (lf 10403045515)) (lf 58827026554891) (lf 129206375243915) (lf 1941613)) (node (node (lf 3422773267) (lf 136352327729216) (lf 3422773267) (lf 3422773267)) (lf 62126769446929) (lf 12470404365078758055954) (lf 136905574121688)) (node (lf 972865490711134344) (lf 1396146674501828646) (lf 66526963769417) (lf 3244331)) (node (lf 53328528744465) (lf 851282596235411612) (lf 123709890961569) (lf 3539291))) (node (node (node (lf 112710479126669) (lf 131951596797976) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 14027432077) (lf 13577380161132188794928)) (node (node (lf 46731190542357) (lf 1785946) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607913) (lf 6241820755) (lf 8657969249)) (node (lf 120407060603027) (lf 66524816023607) (lf 123709622395033) (lf 3424567)) (node (lf 1008911880453062800) (lf 12953452704) (lf 16242262243) (lf 3506535)))) (node (node (node (node (lf 9597689991) (lf 3539315) (lf 9597689991) (lf 9597689991)) (lf 127005875314855) (lf 1646665) (lf 66527500754985)) (node (node (lf 96216999387271) (lf 1425454) (lf 96216999387271) (lf 96216999387271)) (lf 25841409253391) (lf 6510223377) (lf 134706483716307)) (node (lf 5838659603) (lf 133602945179827) (lf 48934106587159) (lf 3375377)) (node (lf 8117414157133615939732) (lf 1414162721943142426) (lf 53332555817037) (lf 3227973))) (node (node (node (lf 900812294652502150) (lf 3441023) (lf 900812294652502150) (lf 900812294652502150)) (lf 11342766217) (lf 15638143177) (lf 59930564976683)) (node (node (lf 97317584773261) (lf 128655343566906) (lf 97317584773261) (lf 97317584773261)) (lf 26941189365777) (lf 1080987069898653840) (lf 136355885498548)) (node (lf 963870386017198226) (lf 7852236853) (lf 118211594469526) (lf 3490079)) (node (lf 4362346525) (lf 11658617006051033448476) (lf 1008927827197329612) (lf 3342675))) (node (node (node (lf 13624500363) (lf 133050571571216) (lf 13624500363) (lf 13624500363)) (lf 10994736881380184383498) (lf 1679437) (lf 1639371844329504812)) (node (node (lf 10403094675) (lf 126458199326806) (lf 10403094675) (lf 10403094675)) (lf 97318524526737) (lf 133605092925651) (lf 136905574121688)) (node (lf 1946378251) (lf 100617327796375) (lf 123709622509781) (lf 3440943)) (node (lf 106113677893785) (lf 35738222010401) (lf 123709823844512) (lf 3342685))) (node (node (node (lf 918828891648401546) (lf 100066027552796) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315234859) (lf 5436432455) (lf 132507057660081)) (node (node (lf 117108257235091) (lf 133055940280416) (lf 117108257235091) (lf 117108257235091)) (lf 8855301943827363070096) (lf 7852499029) (lf 3187075)) (node (lf 120409073868947) (lf 35737953542169) (lf 8265118743802991411352) (lf 3211577)) (node (lf 1482921) (lf 1745101) (lf 1612345848116297798) (lf 3342697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x226248fc4e30a69 0x225a44cc857059a 0x2142490c2cd05ae 0x212e490884b0596) (w 0x1002490c49d090d 0x20ec39b49238872 0x2496417875e8e6f 0x156c43949278fe6)) (q (w 0x24ae41d87909253 0x245c47e855b10ed 0x24be0b781b0925b 0x23e23cbc7170f2d) (w 0x1e52494c90b1252 0x24c639f83eb0e2a 0x1e4c416c82f1059 0x24ce0b788ba8f27))) (q (q (w 0x174a3adc83b0eb5 0x18643664935839a 0x23b40b788bc926f 0x24ee39b87e29273) (w 0x20e4377493d836a 0x20ec41c47198e32 0x250637787e3127f 0x1c4c3fa49438ba6)) (q (w 0x20aa4a3c605128b 0x2526377893f927e 0x248a4a5c2410c75 0x20ec407494d88da) (w 0x253e37786791072 0x20223a0c7170e81 0x19743a389519052 0x19744a8879e92a7)))) (q (q (q (w 0x83c150465d87f2 0x255642186ee92a3 0x21124abc73f0e2a 0x1cf24acc6ef0e2e) (w 0x223a4adc7611026 0x4441b2495d876a 0x25860b781b292bf 0x215a4b1c2550545)) (q (w 0x19e24b2c1cd0392 0x203c1f585d30d96 0x1db2365c7910fc6 0xddc1ab476d9066) (w 0x1a2423a868492cf 0x10c421c853c92d3 0x25b64ad81b292d7 0x25be0e381170369))) (q (q (w 0x1b724b8c2230c1d 0x15e436e49738ada 0x25de3f387e492eb 0x204c3da47958f2a) (w 0x1bbc245884112f3 0x25f61cb835c92f7 0x178a4bfc2f707ed 0x1f9c3db49818962)) (q (w 0x1dda4c1c7630f6f 0x24ec2e849858e22 0x262641d87ce930f 0x1c543c3498b8fc6) (w 0x263e41b8780931b 0x26343ea49918e72 0x5d40bc8008931b 0xfdc14683d69327))))) (q (q (q (q (w 0x1c343d2499587e6 0x1bba4cbc74d07f2 0x25643be483f907e 0x2666389876092b3) (w 0x61e0c48007030d 0x1f120c4c7150ef5 0x266e39d87c5905e 0x20ec3e0499d8a52)) (q (w 0x267e4c2873a8f83 0x268633c8717102d 0xc3c39f818906b9 0x1d8440988409347) (w 0x269e15289a58dde 0xa944d4c7170ec9 0x26b63e287b29357 0xfd24d7c2630569))) (q (q (w 0x88c1b549b185ba 0x1f063e087e29367 0x1b6a4dac7150e7d 0x91436c49b78ada) (w 0x23341bb89009373 0xb7410149bb9152 0x1d8a4dfc89f137b 0x1c5639f82a50e2a)) (q (w 0x1d2418c87070edd 0x2706171889e8e0f 0x1e6c1fc49bf937e 0x7ec386874c9387) (w 0x1d3617189bc8e1b 0x26f6152875b0fc5 0x14e24e2c79507d1 0xbac1f849c789ca)))) (q (q (q (w 0x254e4a981fa9393 0xe6c3bac98f0ee9 0x20ec3d749cb86ba 0x273624587e30f5f) (w 0x1f0c4e7c8370fa1 0x24624e9c58d13a3 0x275e48689d58c4e 0x24624ecc7f30c05)) (q (w 0x235a4edc89f05d6 0x1cf24eec6f10df2 0x278624589df92f2 0x1f1a388c71113b1) (w 0x24943bb49d9928a 0xd2412282028eef 0x249614686db0dba 0x24924f1c2f107e9))) (q (q (w 0x7b41f983f70af2 0x14540cc810e924b 0x1cf40da4199868e 0xd8a3b0c7610e26) (w 0x26740da49e58682 0x66606e819893cf 0x11bc2d9818700c1 0x27ae41787b293d3)) (q (w 0x27b611189e50e99 0xae24f7c2230c25 0xed444a49f18446 0xfa4495883893e7) (w 0x133c46a48398dde 0x186430149f59196 0x24c649881b493ef 0x43a4fcc5e911f5)))))) (q (q (q (q (q (w 0x58c475410f8686 0x9a415a49fb9112 0x27fe3b082a493fb 0x158c500c4e10a71) (w 0x1a1421d86388ac7 0x1a741984a038d0e 0xb8c15b4a05868a 0x5844454a078432)) (q (w 0x1f9c4214a09917a 0x6d239fc73f1087 0x10fc3444a0b92ae 0x1c4c4084a0d8872) (w 0x200641d88009023 0x206a41dc2c907d5 0x283e3c1881b905e 0x19a2508c6570d09))) (q (q (w 0x1a243428a1388ea 0x229c10788ec942b 0x28663bb82a6942f 0x1d0c50dc8330df9) (w 0x95c50ec1fb0002 0x1abc3684a1f849e 0x288e2ad86d09443 0xa9a512c8371031)) (q (w 0x20dc3f84a2784aa 0x110401e4a299032 0x28b618083609457 0x1bf637f86fd0001) (w 0xc3c1cc877506b9 0x1dd614382748dff 0x1e04517c8370eb9 0xdd41bb887a9463)))) (q (q (q (w 0x28d61eb83f09467 0x28de0fe81ff05ee 0x227646282551139 0x1e2251cc4030a6d) (w 0xdf451147178e2e 0x288e10786048f13 0x2062389c7130ef1 0x204c4024819945e)) (q (w 0xa2414682b4900b 0x1c4e38987f4945f 0x200a3fac30f0735 0x17a43244803906e) (w 0xebc3c0839c9477 0x1c5c1cc470f8e1e 0x28fe3148682947b 0x1eee3cd88330f75))) (q (q (w 0x226e44d82c910b9 0x226a520c2970596 0xdf446b489b9096 0x291641787f29487) (w 0x14fa523c5b30801 0x1002524c02d0062 0x80417f4a4b8a1a 0x1a1c1228638949b)) (q (w 0x15942004a4f8d06 0x1ddc1504a518abe 0x15d4200477786b6 0x2956219840094a7) (w 0x291a52bc5070801 0x17a44684a598b62 0x1c4c1ad4a5b919e 0x91436e47138c06))))) (q (q (q (q (w 0x297e13682b894bb 0xa8a530c8050c8d 0x29963c28a639332 0xfda3b2c9a10ec9) (w 0x286c3cd49a18576 0xcc3cdc3f90002 0x52c07b80f3006e 0xfca07bc1cf0292)) (q (w 0xc3450e4a1b8682 0x141c2ef4a678606 0x12c42004a698a72 0x178c23985de94d7) (w 0xfec1ff858114db 0x29c630b86d894df 0xfca4cbc99703f5 0x177a539c3f7051a))) (q (q (w 0x236253ac5e10872 0x10cc20d4a778df6 0x27164e285ce94f3 0x17062e083ff0b85) (w 0x20522e1c4a90ba5 0x1c1c0fd48158fce 0x29ee17482b48e0f 0xd9253ec1190361)) (q (w 0x20dc39c4a7f863a 0x7bc25685e09503 0x1bbc49f86d09507 0x24fe4a085ce8da3) (w 0x162c542c9cf1079 0xe2c0a54a878dde 0x11343cd438b806a 0x10c43094a89888e)))) (q (q (q (w 0x26441ce4a8b8876 0x2a3e0b08a7d151b 0x6d2548c5670a71 0x12f2549c359133e) (w 0xff42ee85df03ca 0x11e43344a9587fe 0x19241cb8696952f 0x2a6e17b86849533)) (q (w 0x2a760128437007d 0x174a54fc6270d11 0xfca550c5290f82 0x2a043e84aa383be) (w 0x5bc2c7892f0fa3 0x1344262879a9503 0x210642086ee954b 0x15c42004aa79026))) (q (q (w 0x185c3444aa98aee 0xfac36982bb1557 0x15bc5294aad8712 0x29ae2558a6a94a7) (w 0x2abe22581630b1d 0x1a243418291152d 0x100423a86549563 0x13ba559c439129a)) (q (w 0x174a55ac6e70dc2 0x127c0d9893b9276 0x5840d84ab78116 0x4642a6899c9573) (w 0x6f44324abb94fa 0x262c2e74abd908e 0x1cfc0d94abf8b1a 0x2b0604d873f8dde))))))) (q (q (q (q (q (q (w 0x17423f2c8150fc9 0x25641ac4815893a 0x6260c487c892b3 0x2a9c3da4ac386b2) (w 0x6c2562c48d154f 0x267c1ac4ac792ae 0x282a564c1b1133f 0x266c0da4acb8116)) (q (w 0x24ec0d84acd8a4e 0x2b3e24e86709277 0x183a4cec99d0361 0x174a568c21f0c56) (w 0x156c2e74ad3892e 0x2b5e17a83f695ab 0x1bba56cc23d0455 0x2b6e41b883d907a))) (q (q (w 0x210e37788430f91 0xf1c5514add8a52 0x1e963d283f895bf 0x1b5a570c12715b9) (w 0x1f9c3e44ae38cf6 0x2b960f585e28f93 0x1bbc1cf87171089 0x2ba620e853495cf)) (q (w 0x14e23bec7990ef9 0xfca575c535005e 0x1df41ae4aed83da 0x2ba65758ae895df) (w 0x2bc6018802f06d1 0x1772579c5670db5 0x252449b4af58ace 0xd94016822a926f)))) (q (q (q (w 0x262c2e84af786c6 0x2bee206852495f3 0x177257ec1270361 0x1b4a57fc47908ea) (w 0x18642ff49499292 0x18bc10f860e9603 0x1e7e3cf83f89607 0x183430780310835)) (q (w 0x18344a58614960b 0x1e0656d87809297 0x189c36b4adb873a 0x2c264a085cc960f) (w 0xe7a585c56715d1 0x90431b4b0d82de 0x163a588c6dd161f 0x1e8c1fc4b1382de))) (q (q (w 0x1976141865c8f47 0x17fc30282350c49 0x2c564a085d0846b 0x1ed4409873d0365) (w 0x2c5e045848b0f6b 0x1b6a3ddc7bb07f1 0x1f9c3ea4b198ae6 0x1f3e49587ce8fab)) (q (w 0xe6a495c12706b1 0x27ac3f947818f02 0x27ae1d783f08fe7 0x163258dcaa7090d) (w 0x178a542c6ef150a 0x121a58ec5e10a1a 0x10344904b1f881a 0x2c8631386829243))))) (q (q (q (q (w 0x6ca591c2050c01 0x3840874b258116 0x226e1ed889a821f 0x158a49ac6fb1269) (w 0x1bcc3c44563825e 0x170e37b85c28f13 0x27a254ac5bb1529 0x1bec4e249e98b7a)) (q (w 0x1b2e37a86ca938b 0x2593c1c3125d 0x1c2c00047098e12 0x1c0638080008e17) (w 0x2381c7030001 0x1c6c00e40018e0a 0x13e38e804e803b 0x7ea06dc72301b5))) (q (q (w 0x1d140fd47058e86 0x1c763a381fa8e37 0x7ea391c74903f5 0x1e741fc41fb8e96) (w 0xfe63d083f88e87 0x1cd2377c8450ddd 0x20dc0274735906e 0x1cb6417872c809f)) (q (w 0x36a00ec82f0039 0x204c39040db905e 0x1cbe3f3872e8e43 0x1faa398c7990e61) (w 0x20cc3a747459066 0x1d2641987548e8f 0x1c6a380c8350e01 0x20d43a1471b906a)))) (q (q (q (w 0x1c0e41487028e87 0x1e7a38ec8290e39 0x2034000474b9052 0x1c8e40687228003) (w 0x1eaa1fcc80d07f1 0x1f843ee474f8fc2 0x1c263f087088eab 0x1dca3ccc7e10f45)) (q (w 0x1e3c38547738f1e 0x11ee23d89e88e17 0x2ada3c7c1bb151d 0x71c55d479d8396) (w 0x1e864ec85fe8f3f 0x12323d1c34d0405 0x25e42c8852b035a 0x20fc42089cf0f8a))) (q (q (w 0x112c58f47ab907a 0x1f8642089790fbb 0x2c9a3f3c9cf0f61 0x16423f5c8170e82) (w 0x204e0b7880d8896 0x20f2414c3b507cd 0x112c543482f939e 0x20d623c86869067)) (q (w 0x265a41bc44b1501 0xd92422c61d0c3e 0x1c643c8499781d2 0x27a6297836493b3) (w 0x1232543c7090ee1 0x27442c84a8f8f6a 0x1a241488668956f 0x47c3854abb8d06)))))) (q (q (q (q (q (w 0x2c1a58fc1b5024a 0x10143cd4b298d6e 0x3a42754b2b881e 0x2cbe5538488965b) (w 0x12b4598c1e50bc1 0x27641f54b338b7a 0x25c24c8aa4966b 0x1c2c3df44998122)) (q (w 0x1ed63da8488966f 0x12843da4b398116 0x58c53e4b3b8116 0x2cfe0e18b3a967b) (w 0xd8a5a0c6271561 0x106429f4b43847a 0x2d1e2b78b28968b 0x2a225a4c1bd162d))) (q (q (w 0x1f543fb4b4b89aa 0x112c20685ff0b16 0x27641f34b4d8bd2 0x2d3e32b868693b3) (w 0x14f24cdc99b035d 0xa40044b518222 0x2d56180895e96a7 0x2a225abc7c90a4d)) (q (w 0x2d6e2078b59880a 0x179c5aec6ad0d21 0x4640e18acc96bf 0x58c39f4b618aa2) (w 0x1c6c3fe862096c7 0x190c40287c696cb 0x112c20685e90a4a 0x12f42ee4b67899e)))) (q (q (q (w 0x2dae26e8ae896d3 0x2c6a5b6c9571649 0x5845924b1b8896 0xfcc14682fc96df) (w 0xf141fa4b7187ee 0x1a041fb4b7385e2 0x25ee206897a96eb 0x2c125bbc1191415)) (q (w 0x130c29c4b798c4e 0x2df6331868496f7 0x265a5bfc6ad0db5 0x100c29f499781de) (w 0x2e0e015853e9703 0x13625c2c7a70829 0x127458447bb8f76 0x2e1e386880a9613))) (q (q (w 0x20f44e7844b1625 0x133c0b785909713 0x2e360ec83e69717 0x14f429a80e909dd) (w 0x2e46314860c971f 0x25c3854b93882e 0x2e5e17d83f4972b 0x1a0a5ccc4170c19)) (q (w 0x1a125cdc4350862 0x1a225cec6870876 0x442464b9f85f6 0x1aca5d0c40f0a52) (w 0x2e8e36686d3067a 0x121a5d2c1350a79 0x1c2a5d3c46708c6 0x122c24380470022))))) (q (q (q (q (w 0x2eae238845a9753 0x16b25d6c1e307e9 0x80a3edc74b0fb6 0xbec1fb4baf879a) (w 0x114a5d9c1e31763 0x2ed62458487008e 0x19725a2c1391689 0x1864338867908d6)) (q (w 0x2ede201853c8cbb 0x118c3214bb98bfe 0x1c343ff4bbb88d6 0x92601d8248977b) (w 0x183a5dfc10f02a9 0x6c25e0c615086a 0x106429e4bc38e82 0x2f1e1a0832e978b))) (q (q (w 0x5625e4ca6b0bc1 0x6661f981570332 0x2f2e5e4855f0bbd 0x2f361fe8431171d) (w 0x2f3e1fe8417171d 0x2f461fd86291575 0xd8a5e9c4c30d29 0x277c2444bd5864e)) (q (w 0x2f66125839897af 0x16de2dc85b70801 0x9722dcc6ad0db1 0x8a25edc71d0eae) (w 0x2f76307860d0062 0x2f7e20b856b0a79 0x2f86269811f0a55 0x10025f1c6310801)))) (q (q (q (w 0x2e625f2c56b0ac2 0x4e45e24b998c5a 0x18342198b0497cf 0x15ec2b9840097d3) (w 0x15ee2a0893e8ae7 0x248a5f5c6270db9 0x1b72491c50d08e6 0x19843414bed8c62)) (q (w 0x2fc636086da97df 0x1eb25f9c60b06d1 0x2ed404880970e16 0x2ed62068be10916) (w 0x2fd6382874904b5 0x2fde41f881b0d21 0x1832498c08b1261 0x130c29d4bf98c2e))) (q (q (w 0x2fee1a486c08a77 0x55a5fec62f0db9 0x7fc360403b8076 0x132c5a54bff8c6e) (w 0x2fce5f9853e9697 0x1a224c5c98b0b1d 0xbc53c4c01891e 0x30162678afa9807)) (q (w 0x30125f7ca6b17dd 0x123c34348439086 0x302635c86da980f 0x6c2605c43917a1) (w 0xf141f84c0d822e 0x30461938af6981f 0x10025ccc5f11731 0x2fec1f94c138cc2)))))))) (q (q (q (q (q (q (q (w 0x305e35d86da982b 0xb6616c871b0ed1 0x8aa3b4c5090801 0x1b7a60cc6330c4e) (w 0x3fc07846df8d5a 0xb4416a870c81ff 0x187c10586009837 0x307e09381b4983b)) (q (w 0x308627381370a71 0x15f2611c4710d05 0x24ba2bec3fb07fe 0xd041954c25824e) (w 0x308e6118aba984f 0x2092614c62b1535 0x152c2e94c2b8f32 0x30be28284ee985b))) (q (q (w 0xfaa618c56109dd 0x1e442e986d30cde 0x20fc38c8977105a 0x1f9433c466f92aa) (w 0x30ce26785268fcb 0x2b3261ac4cf0a49 0xe7261bc119099e 0xc041b1498d931a)) (q (w 0xc543b987a49873 0x30ee08b8a928ee7 0x1a0a61ec77d06b5 0x272a61fc40108f2) (w 0x189c30649cb861e 0xfcc2898bfa9883 0x14403e4c438db6 0x311628786c080fb)))) (q (q (q (w 0xd2436c4c478db2 0x312e24e86789893 0x1632626c34702a5 0x3a40044c4f82ca) (w 0x1d2412f4c51805a 0x15a429e47498e0a 0x31561c488b098a7 0x1c2a62bc44b0b1d)) (q (w 0x1c1262cc16702d6 0x1c2262dc2bd0586 0x100262ec16902da 0xf9a62fc5bd0b76) (w 0x7ea630c3b106fe 0xad2631c2bd0586 0x262c2e64c6585da 0xb8415a498b82de))) (q (q (w 0x31a628284ea98cf 0x274e61a84cf13a5 0xae2523c50d148d 0x279a3bac2b70eea) (w 0x2fbc5294c6b8232 0xbb415b4c6d8ade 0x31c610d860e98df 0x2cb2639c64d0d0d)) (q (w 0x112c3244b2d8a0a 0x133c55b8c0498eb 0x30ae6158ba2956f 0x2eba63bc3cd07e5) (w 0x37c0d24c79879e 0x90411640df8342 0x31f610d82b098f7 0x21c263fc1630365))))) (q (q (q (q (w 0x32061ba89bb0ada 0xa92641c2050571 0x2ffc36d4c85840a 0x28a43484bff8dba) (w 0x32164d48c84990f 0x314629a8c510a79 0x32260fe82e11405 0x14f23b2c7650549)) (q (w 0x39c0044c8b985e 0x323e219841c991b 0x1394648c53f0a72 0x325613d8a1c9927) (w 0xda264bc45b0b31 0x9041144c998446 0x22a264dc60d0c2a 0x106430a4c819902))) (q (q (w 0x28c65188398993b 0x8ac0ff833106c9 0x322c29f4c9f86d2 0x8441048a1c9943) (w 0x328e18786948413 0xa82652ca250d29 0xc3c1ab4ca79352 0x32ae1788c0e9953)) (q (w 0x32b621f84350a79 0x1a52657c2990731 0xac6474b7f96fe 0xa9a647c53f0a72) (w 0x15045db4a319462 0xa40158614976f 0x32ce12586549963 0xa841cc82051871)))) (q (q (q (w 0x23e261cc9a90e2e 0x189c3074cb5841e 0x2aae2478aaa996f 0x28b2609ca0d1825) (w 0xa541014cb9840a 0x1c043a88216852b 0x32f628986da9977 0x32fe03280671439)) (q (w 0x122a660c5e90d25 0x128433c4cc3881a 0x331e4d282a6998b 0x269a664c09b1415) (w 0x32d44544ccb841e 0x33362508856996b 0x2142667c1270a4d 0x223a668c8cd0396))) (q (q (w 0x3342669c8c102c2 0x1be448c496592ca 0x335624e848899a3 0x1eca567c6f7159d) (w 0x28f437747118e22 0x22ec49288c4947b 0x1d6266bc869116a 0x96e12d8cd98e12)) (q (w 0xac466dc28904e9 0x337e3f3848899bb 0xad4158805716a5 0xeb4372832e96a7) (w 0x338e1708b5299c3 0x3396110813106d5 0x106a673c3a50561 0x17c430a4ce99782)))))) (q (q (q (q (q (w 0x33b62f8860e99d7 0x2252677c50709d5 0x198c5014cf18b42 0xdac111841c99e7) (w 0x33de24e85d299eb 0x219225dc3ff0975 0x21ba67cc8930ab6 0x1a2267dc8f50ab6)) (q (w 0x16844404cfd94d6 0x112c2434cff9176 0x340e22584889a03 0x23da682c22106d5) (w 0x21144864cf199e2 0x1b946504d078d62 0x177c53685c49943 0x9ce37482729a13))) (q (q (w 0x342e1d680e719c1 0xfca686c5e91155 0x111c5524d0f8786 0xeac15c4d11889a) (w 0xf0c19083ac9a27 0xaac16e82e30406 0xfec1fe85c48557 0x345e67889029a2b)) (q (w 0x4ee29c8aeb0275 0x1ba437285f70c1d 0x12b425984009a33 0x9c01682b69a37) (w 0x195437085f49a3b 0x348621f8b0e9a3f 0x2c42691c6d90db6 0x348c360850f07fa)))) (q (q (q (w 0x12ee1fe84ba9623 0x12fe25f83fb0981 0x19ca260c2a906c5 0x29ac5e84d258c32) (w 0x189c3424d2787fa 0x2cbe2258b2e9a53 0x250a695ca6b0bb9 0x273c62b4d2d891e)) (q (w 0x12d42004d2f907a 0x177c2898d08896b 0x1fce3f985fe9a63 0x1072643cc870bfd) (w 0x34ce2778b8f000a 0x191269ac43f0c75 0x18bc3074d3784aa 0x260e4c182a49a73))) (q (q (w 0x31ea69dc80f1989 0x34f600280e906ca 0xf4e1e9820107a9 0xf5648186f31239) (w 0x210269fca771205 0x21a24a3c5e9128e 0x31426a0c8c50aa2 0xa4c5014d438062)) (q (w 0x152c2a888709a8b 0x21ec2a689009a8f 0x156c4364d479a8e 0xb8c1fb4d4991ba) (w 0x353607783309a97 0x180a351c3450d46 0x1a0415a4d4f881a 0x12f26a8c43b0c6e))))) (q (q (q (q (w 0x17746a9c3fd07fe 0x13bc1fe841c9aab 0x351c6a488e69aaf 0x351e225891491cf) (w 0xd926a4c34506c5 0x1b6c29c8d598d46 0x3576110813c9ab7 0x357e29a843515d1)) (q (w 0x358634382930405 0xcc26b1c0590561 0x35961b4836301ce 0xf26b3c41d0a79) (w 0x358c15b4d69887a 0xfec55489809ac7 0x1b642878c129ad7 0xd8a609c6dd142a))) (q (q (w 0xada6b6cd650746 0x28526b7c2450482 0x6ec6064d718c66 0x14d421a86dc981b) (w 0x150436e88e69ae7 0x35de1e383f29aeb 0x55c01884370079 0xbc410144378a7a)) (q (w 0x21fa6bdc2f71af3 0x26c0db4d7d82c2 0x360652885e29aff 0x6d26c1c10502b1) (w 0x26c0d94d858136 0x1e94047870a9b0f 0xfec1ff857e9b13 0x14be2978b2c9b17)))) (q (q (q (w 0x2b5a596c1df18ed 0x9946334c7783d2 0x341609c8d049b1b 0x2cf25e6c4391799) (w 0xf6c6404b3d8376 0x205637b88149903 0x35ca5c6c6fb1719 0x7f46794d738ad6)) (q (w 0x35c60fe8d7099e7 0x2c2249bc6f1126d 0x1abc6834b098dee 0x2ab637a8aac9a0f) (w 0x28e05180030149 0x29609f80050281 0x197209fc6eb1941 0x23424541418de2))) (q (q (w 0x225232ec40d093e 0x2e0a650c9030382 0x8841b44b83804e 0xc00281829b1f) (w 0x336e66d82ae8307 0x31ea6c8c5e90c01 0x218a6c9c0310c16 0x127c4244d95893e)) (q (w 0x358c14582749b2f 0x9c0504d998562 0x367609e83649b37 0xada6cfc3fb0cd1) (w 0x8aa6d0c081040a 0x35b46d1c331000a 0x10344864da58682 0x88c10c8a029b4f))))))) (q (q (q (q (q (q (w 0x358c05082b69b53 0x36b601383689b57 0x367c31c4daf9b56 0x36c61118d229b3f) (w 0x17da6d9c05d16a5 0x2f0431d4db58ca6 0x100c4f74db78c1e 0x186448e49ef8c2e)) (q (w 0x168442a4db9921a 0xffc2838b689b77 0x1d441094b6987fa 0xcc04380b29b7b) (w 0x2ef65de8622810f 0x35b26dfc5f70c19 0x8f46b24dc1847a 0x371631386d89b87))) (q (q (w 0xd926e3c40b1549 0x80a6e4c6d9068a 0x33a430a4dcb85c6 0xadc6b18d9a99d3) (w 0x373610c83629b37 0x27226e7c2650561 0x112c5eb4dd1875e 0x110c01f41af835e)) (q (w 0x374e1e1820297af 0x9cc1d64dd5878a 0xd92139c00701ca 0x8f45ea4dd7826a) (w 0xc6c1014c119822 0x376e16e8c0e9bb3 0x37526eec5090d81 0x9ec5fa4ddf8432)))) (q (q (q (w 0x378e391878a9bc3 0xfc2085c10b0699 0x144c5ff4de585c6 0x37a630c86ce9bcf) (w 0x37ae0af815d0e15 0x1e926f6c1150e15 0x12a42e84def8a8e 0xf2418d83ac9be3)) (q (w 0xbbc17a8dd89be7 0x8746ec83649beb 0x306c3d24df7805a 0x37ee37485f69bf3) (w 0x36b26fec5511865 0x10e436e4dad8052 0x15e409e4dff8876 0xc6c3604e018ace))) (q (q (w 0x88415c4e03864e 0x381e33286869c0b 0xd926f9c1791be5 0xc941d68e0981ca) (w 0x36f638d8dbc9c17 0xd926cfcd9f1429 0x88c1b14e0d826e 0xda410f8dd89c1f)) (q (w 0x123c2454e1186ca 0x311e62386dc9c27 0xb8c63e4e158c66 0x38660bf8b529c2f) (w 0x66270dc62f188d 0x7b41fb85df0486 0x387e0f683f69c3b 0x2582710c30f06b1))))) (q (q (q (q (w 0x38960458e2392ae 0x2584713c161110d 0x189c5ee4e298366 0x1a4c40c82a09c57) (w 0x38b62f488ec9033 0x389a717c44b11d5 0x295c5754e2782de 0x49c08b886c94af)) (q (w 0x1c4e107871290db 0x211a718c1110a71 0x250a0eac1d503a6 0xc6a14e338de6) (w 0xa413a82b49a87 0x22c2454e358006 0x38e60b188809c6f 0x22da71dce350459))) (q (q (w 0x229271ec8690232 0x229643688670232 0x215a71fcd031159 0x2582720c1c3038e) (w 0x27fa721c2a312b6 0x391e0448e45841e 0x21a442788bd022e 0x2996532839c9c93)) (q (w 0x1bba721c0891c85 0x83c4854ca7994e 0x10e448f4e4b9162 0x26c24644398862) (w 0xd6a726c40d123f 0x5846064e4f824e 0x394e16583e89ca3 0xf9a72ac09b0549)))) (q (q (q (w 0xd7272bc375038a 0xcf40fd4e59861a 0x4cc0044e5b8466 0x27fa72ec12f0267) (w 0x133c6514e5f8136 0x39860b087809947 0x2de21e80b70079 0xa5602c80510529)) (q (w 0x1224206844b1209 0x212c4694e638916 0x83c4824a419482 0x39961528963115a) (w 0xfd2733c3771669 0xbbc1fa4e6985d2 0x26364c6858e9cd7 0x6ca736c7370e55))) (q (q (w 0x39c60b78e6f8112 0x259a739c2551c85 0xe245c64e758efa 0x2b4e2ab8ad2971b) (w 0x2c1273bc68b1ac9 0x85273cc60d0862 0x35bc6db4e7b802e 0x9b415a4d6f8c1e)) (q (w 0x27f604e89fc9cfb 0x191273fc3af07dd 0x27bc2454e81900a 0x3a0e0b586fc93df) (w 0x250a742c5790db5 0x86c69c4e87893a 0x3a260888a0a9a73 0x2212745c6170c1d)))))) (q (q (q (q (q (w 0xa2c50a4e8d82c2 0x12dc3434e8f9a52 0x3a4e0e689d89d23 0x284274ac8450c01) (w 0x1f3c5894a118c2e 0x16ec68d47cf87ce 0x2aa474bc5e30bbe 0xb5c6624e999666)) (q (w 0x3a76102835c9d37 0x80a74fcb4714d5 0x77c1fb4ea1879e 0x3a9604082b69d47) (w 0x1d32753c34907ad 0xaba751cea3165a 0x79c1f94ea9840a 0xe744c881b69d57))) (q (q (w 0x3abe68d85e29d5b 0xaca758c1230df9 0xd044e442b38496 0x110c21e86889d67) (w 0x3ade68e80a09d6b 0x28aa6fcc4a31bf1 0xd1c0a981510046 0x28ae3e88aae8047)) (q (w 0x256275cc02918f5 0x13e435a4ebb8726 0x3af63a387048d6b 0x2f4a75fc7ef0bd5) (w 0x18c467e4bd38d5a 0x3b0e2b785de9d83 0x14440d24ec59792 0x17842b88d1a9d8f)))) (q (q (q (w 0xc3c3c04ec98bbe 0x37a63788de89d97 0x6d2766c7411649 0x26a472a4ecf8246) (w 0x10943124ed18dde 0x2c82769c6010c0a 0x100276ac661095e 0x1a1c5068ed788f2)) (q (w 0xa9c0d6835c9db3 0x3a0e0b38e829db7 0x4747584edd8e0a 0x28f612a8a3c9d63) (w 0x294a76fca531301 0x16f62f085e30b7a 0x3a4a770c3011479 0x1ad434b4e938df6))) (q (q (w 0x209c2f586b58d26 0x1d16382870d0e8a 0x28fa771c4ff0d65 0x1ac43494a3f9516) (w 0x2a2e3f681fb0bd6 0x1c22772c2bb0549 0xa82773c095011e 0x1bdc6254ee9849a)) (q (w 0x3bae02385909897 0x19dc33984290c45 0x2cc2311c281050a 0x143476c4673896e) (w 0x3bb604d8eac9db3 0x2382777c957036d 0x256c1514ef1947a 0x1d0c3e6855c9de7))))) (q (q (q (q (w 0x1a243328be28abb 0x12bc25a47438d0e 0xe623e6c743096b 0xc7c57b4be384aa) (w 0x358c68e8c8c9deb 0x3bde1118c9906c6 0x3be669183451621 0x2ab277dcb550735)) (q (w 0x9d41584d2d9a5a 0x1c643654efd9ac6 0x3bfe017841a8d97 0x180a780c20506cd) (w 0x13f43594f03840a 0x197a359c6cf0da6 0x119432f4b87970e 0x3a3674688b69e0b))) (q (q (w 0x197a783c2cb1071 0x200c3244f099016 0x1ffc7694f0b907a 0x2cc62da8b309e1b) (w 0x1d04787c09b12c1 0x3c4e10c8d649e23 0xda278aca530bbd 0x7ac7644f178222)) (q (w 0x16ec53585bc9d93 0x299612a8a649e33 0xd040ff802306c1 0x304e60986848047) (w 0x3c6e31382eb15ed 0xc6278ec37710fd 0x127c4a14a87950e 0x3c8649e85d29e3f)))) (q (q (q (w 0x282a791c4030c25 0x2d3c48b4f258102 0x1c0c3998172969f 0x6d44ad82a682e7) (w 0x256e15b889e8e67 0xaec0408205053a 0x2a1e06b8a869e4f 0xfaa794c26b1ae1)) (q (w 0x378c1df4f2b85a6 0x378e1b68704877f 0x3cb6048809702e5 0x3cbe149828d1a51) (w 0x10142a484971541 0x3cc6664889e9543 0x30b2799cdd51391 0xf2616c91d1b2a))) (q (q (w 0x127442e4f358886 0x127c42c4f37893e 0x150436e8f370c4e 0x122a79cc5d10b9e) (w 0x282c3db8f3b8a42 0x184a79ec9551286 0x144c7014f3f8c5e 0x143421f857e9e83)) (q (w 0x219a7a1c6db0db2 0x21aa62aca3318aa 0x3c8a519ca331486 0x146c4524a43840a) (w 0x1b742878e029e47 0x250a7a2c6271b8a 0x4646c24f479b2a 0xb9410c82b69e93))))))))) (q (q (q (q (q (q (q (q (w 0x1f5428f858c9e97 0x118404a8d888a3f 0x163c63f84d509ea 0x273c21387410b1a) (w 0x20f458a86ef127e 0x80a6c4c1630b42 0x22327a6c2f305f2 0x2b1a488c9111b12)) (q (w 0x147e49f89550a3e 0x3d3e43083771099 0x2eaa7a8c75b0545 0x3322327c05f0c9e) (w 0x1f9440a4bab8222 0x145c08747e5893a 0x223c0b188f09ea7 0x3d5e37e88069eab))) (q (q (w 0x3d662d08a2b18fd 0x169e2d485a70f49 0x147a2d4cc8506d1 0x5bc5634c8582de) (w 0x83c4c18cc29eb7 0x1fd45078ca29307 0x16a608885a8941f 0x2b9a7aeca0b0dde)) (q (w 0x87c6b24f5f84aa 0x3d8e12a8ada9ec3 0xe041c383b303f5 0x8141b44f658f32) (w 0x3da61ca82a29ecf 0x3dae46d8127114d 0x163a7b6c21f17a9 0x2c544e78f6f88c2)))) (q (q (q (w 0x2bda7b8c59f107a 0x140c24f739bb2 0x362447241858006 0x54a472c8db110a) (w 0x3d4c0ac41438286 0x3dde0b788a09eeb 0x244a7bcc03d02b1 0x18cc4b9489d913a)) (q (w 0x4ae394812a9ef7 0x54a394c31f1bad 0xb2c7334f7d820a 0x47c5634f7f8dea) (w 0x317604a8ee718ba 0x3c1a50cca1906b9 0x380c36d4f078df2 0x3e0e2068b009f03))) (q (q (w 0x16327c2c205194d 0x353a5a5c58f1696 0x1143844f87841e 0x3e2e1a486da9f13) (w 0x197a78ecf1d1125 0x125c4a14f8d9012 0x133c34b4f8f8a92 0x1ab46514f91861e)) (q (w 0x1a141498a149947 0xc3c6578ca89f27 0x3e5635c8dc4995f 0x2b3a5ecc3af17b1) (w 0x1b62567c40317f2 0x1f9c5894bf98d72 0x3e66263879a9f2f 0x6b43858f710f49))))) (q (q (q (q (w 0x3e6e04780950356 0x371e2938dc70a51 0x20943d2861d1745 0x24fc62e870b0b3a) (w 0x23c6e381ab023e 0x1c64415854b012a 0x3dba0d5c83f0f8a 0x167c49f85cd0352)) (q (w 0x20f43f189cf0356 0x220a0d5c54b0e32 0x95458645cd8382 0x14ee2a0853a8c3b) (w 0x1632412c2930d09 0x2c362678c33034e 0x2e8e0b684510b21 0x3cf262ec2870405))) (q (q (w 0x6e40f4809b1e6e 0x3cf61078d909b8f 0x7047b7c1610365 0x112c0b18b3a9f3b) (w 0x3e8604d8e649f3f 0x22fc446809b1f39 0x26c0e08e289f3b 0x21227d1c8b9110e)) (q (w 0x6ca7d2c1c10396 0x7a41fa4fa78e82 0x3eae63f8fa29f53 0x243a7d6c6f71231) (w 0x231a7d7c8c104aa 0x2efc6eb4fb192c2 0x80417e4bbf826a 0x7a45d84fb383fe)))) (q (q (q (w 0x28c612a8a309f6b 0x22027dbc9571c51 0x3ee67148fab9f56 0x22226becd7d1141) (w 0x5844244fbb837a 0x334c1668fbd909e 0x3f061e28e6a9f7f 0x147e6428e390a3d)) (q (w 0x33fc2d08e711091 0x33fe4aa851f136a 0x3f0e0e681c710d5 0x80a7e2c4a91285) (w 0x7044324fc785de 0x44472f4fc9838e 0x23127e5c365040a 0x23127e6c8f502de))) (q (q (w 0x36ec6cb4fcf8ab6 0x75c4244d97893e 0x24720eac1d510ca 0x3f4643e8dbb8ab6) (w 0x24fa7d5c09b1f55 0x3f3c4344fd39a2e 0x3f567a4887c9f9f 0x6d27ebcd950ba5)) (q (w 0x3c443f44fd98112 0x3f5e7e88fd69e23 0x214a7edc1191fb1 0x78c1fb4fdd9cde) (w 0x311a7f0c2f51fbf 0x7fc11e824517aa 0x3f567ea88e897ab 0x31fa7f1cef906d1)))))) (q (q (q (q (q (w 0x22527f2c8950136 0x2cf643e88e9167a 0x173c2e8849d1259 0x71c4234fe78b8e) (w 0x74c4474fe98396 0x35920e9cb0910ee 0x1f4462b4feb93ca 0x14540864fed8366)) (q (w 0x2eb2086c19b0342 0x78c7354bad879e 0x3fbe0e38cc89cd7 0x3cdc7904ff18232) (w 0x13fc6154f218136 0x3fce0448c369857 0x3fd617a82f71e41 0xda429f80311921))) (q (q (w 0xfc417a81f29fef 0x7f40ff83d707e6 0x1b642b586369ff3 0xa3c0d14ffb8db6) (w 0x7cc7fec3cf07e2 0x1cdc3f18fd69fff 0x78c04d81b32003 0x400e0d181a502b6)) (q (w 0x3c467d58f111f45 0x2472802c7e90e82 0x345c39b87e315aa 0x3ec447b50078b8e) (w 0x26c49e8fd69f63 0xaec63c83ee927b 0x81449e81e31cbe 0x40261b283630222)))) (q (q (q (w 0x3ec2735c3cf1cd5 0x26c7eb87e90e82 0x1b6a805c1c7028a 0x27a634d86a913d2) (w 0x403636c86090d55 0x403e29a86d50c19 0x14c4808c60b0db9 0xd8c8068699201e)) (q (w 0x1852807c9e906ca 0x1b645f9835f0a62 0x403c353869d0db6 0x26c7dc4bf393d2) (w 0x51480490071f73 0x401c0da5009838e 0x24f46db8bb30136 0x71c0a2811106be))) (q (q (w 0xbc441283f0a01f 0xf3c0379002904b 0x401c7888fe6a007 0x80c41290031a2e) (w 0x182c2c185110a1a 0x14fc29c8009082e 0x1aa45a2900f06d2 0x402418f83290d4e)) (q (w 0x23a40a285c717e6 0x14460e38ff10dc6 0x26c0da8bad200d 0x51449e820305de) (w 0x1f340f94b45838e 0x15841fb83f1079e 0x80c36d8ffb05e2 0xa5c57b831f0d3a))))) (q (q (q (q (w 0x3fc447481450b8e 0x4447fb4bad8a22 0x2bdc18f86a9168a 0x3fc437188e9052e) (w 0x24f2288cbad0a22 0x4445f98ff91fc2 0x2d162e3821f06d2 0x3fdc12086a30db1)) (q (w 0x35c25d6c36506d2 0x14d42a08f2105ee 0x1b844f48d73083a 0x3f845d681110272) (w 0x27a65a285c71ff2 0x2eb617a8fdf1ff1 0x4441b286a91fed 0x2d144f48bad127a))) (q (q (w 0x5142e388e90a22 0x23da288cff1038e 0xfca49ec8c702de 0x5bc42749e9975e) (w 0x6d40d8808910aa 0x3c4609c8008968b 0x1b942884fdf826e 0x3fe61e683f08a23)) (q (w 0x8045b882fd03e6 0x400e29886dc9ff7 0x3fba803c6271882 0x2245054fef8222) (w 0x403e24e8918a013 0x189c62350138ba6 0x405e1a08da5202b 0x37144748c311fed)))) (q (q (q (w 0x80c1a2831d0db6 0x1b9c80b83f105e2 0x1b02618c365052e 0x3ff429f8f430a26) (w 0x182c07580e101de 0x7cc62382030662 0xd9477c8b711ff6 0x2ad429f4f4386d2)) (q (w 0x1b6c30588e90ac2 0xda41a2831d1b92 0x14fc4744ab586ca 0x311c198860b01de) (w 0xda46188ef9156a 0x37246234ab586ca 0xfc415d8ed09863 0x306400283310682))) (q (q (w 0x11f27fdc205052e 0x199c1f883f30182 0x2403682010682 0x165c2c98be50662) (w 0xd9429f853d01de 0x89c30588e90dda 0x30c47fd8ef91e86 0xa5c1b28369156a)) (q (w 0xaec4d3406d8b8e 0xd941a080c187e2 0x165e04d8369040a 0x14fc30588250405) (w 0x23a400284e50456 0xa5c80585970662 0xd940a28ff100da 0x13962888fef06d2))))))) (q (q (q (q (q (q (w 0x8ac29f860b0d09 0xf5c00280ef0526 0xfc41a0833111d2 0xda427282fb1766) (w 0x14447f7829706ca 0x36ec80944e59fe2 0x3fc47f7806d1282 0x13942888145038e)) (q (w 0x20b46dc86d280db 0x95448a44e5907e 0x139448c4597918e 0x2ad6807894289cb) (w 0x7fc7b04dbb838e 0x1f8c60085d29e87 0x30060e381b50e6e 0x265c7fb8f1f10a5))) (q (q (w 0x26c6008111193e 0x3d0c7f881c7052e 0x171c0a282f7175a 0x7fc6b28241043a) (w 0x30066dd851100da 0x44464f89970a71 0x1b7443080891416 0x359410e82411aea)) (q (w 0x15047a181ff052e 0x1b4600855b175a 0x14440e381450b8e 0x10cc803857e80db) (w 0x31041b286dd0a1e 0x8767a286271b8a 0x1bac2e38bb31fa5 0x1fa415d89aa8867)))) (q (q (q (w 0x81404d8fd707e2 0xd941b484330746 0x171c37485f7043a 0x26ae4a08fd68867) (w 0x10ca600c09b1eb1 0x1b428881c71fde 0x32ac7b94433828a 0xa5c03684331aeb)) (q (w 0x37646fa8c0e8867 0x10ce2198dba9e3f 0x2fc27a2cfe315ed 0x311c31b83fd087e) (w 0x38525f8caf70636 0x1bac68b4f6183fe 0xfc41e385c7127e 0x1b42198dbb05ee))) (q (q (w 0x2ecc4d54433838e 0x71c04d8f5919f2 0x244c0a286eb19f6 0x17dc10e855b0dd2) (w 0x1b40a285c70dd2 0x1e6a10ec5110866 0x123424584610096 0x4540d9853d0806)) (q (w 0x332404d81110226 0x15642aa8541038e 0x1edc0a285c711ce 0x35d24d5c955136a) (w 0x8760368297043a 0xd8c35d860b171d 0x1b6c36e8dd90406 0x7cc0bc81a29b77))))) (q (q (q (q (w 0xbbc14785130a2e 0xf1460786c107e6 0x4dc0048dbb0402 0x171c37588e917ce) (w 0x3ffa147c5410db6 0x3d047018b710a2e 0xd947088f1f0752 0x171c14b86db051e)) (q (w 0x14440a28fd10a82 0x8747f8843300da 0xa3c5f889aa851f 0x1b42888297043a) (w 0x3d844d5421d8866 0xa3e10e84330a22 0x36ee2a08bfd1fa1 0x2f545888d6d07e1))) (q (q (w 0x36ec4d58f1f83fe 0x1b4219821d051e 0x22da036c1450a22 0x18747ce421d9de2) (w 0x26d438b8fab1f46 0x3fdc27189550dde 0x8761b28301043a 0xfc2147c6191291)) (q (w 0x10ce1b18af7047a 0xbdc271c62b1429 0x5bc1cd451183fa 0x128c2528c2a9357) (w 0x38cc49f89371056 0x35d2251c6190e32 0x2cb475049379ec2 0x4b43718c689857)))) (q (q (q (w 0x1ae44f28365201a 0x36ee3948c09063e 0x58404482cd14c9 0x3bc6463889510c6) (w 0x29e6017853114f1 0xd8c36c86a10c22 0x87c5fe862f06d2 0x3e9461588469eb3)) (q (w 0x3dce0dc83f30396 0x3e7610183cd1f91 0x3e746158dbb07ad 0x6e41f983f7051a) (w 0x1b443e4dbb9eb2 0x171c3718fd29eb3 0x30ac7e94fa39546 0x1b8c7ac8fa30b8e))) (q (q (w 0x77c7fa83f69f57 0x44443e8fa307ae 0x7fc0fe821f06d2 0x3e727d1c06d1f56) (w 0xa342e38847175a 0x2eb60dc83f307ee 0x3e947cecb2d0405 0xfdc1468f9c9f57)) (q (w 0x3e127e9c1b907e6 0x223444089e504aa 0x3b844274f8587ae 0x87c17a836310b6) (w 0xa345d68f851fa6 0xfcc1fb83af0576 0x3e8c0dc81c10396 0x26f2770c6e100da)))))) (q (q (q (q (q (w 0x170e04485c3059a 0xfba4decbab06c9 0x3a347ee4f8587ae 0x24642e188629f47) (w 0x2d140888369040a 0x345c2e787e90e82 0x171c14b8b7103be 0x2cb47508aa29fa7)) (q (w 0x3f760b188b89d43 0x3f8e0d98e291102 0x3a8468b90050b9d 0x1b9c43e8f430b8e) (w 0xfca7f7c06d1dc2 0x6e47d28fab079e 0x1b443e8fb51fde 0x26f27d5cee11e86))) (q (q (w 0xa3475083d70682 0x3f4c0f483f307ee 0x32824dec06d10fa 0xfcc1fb828d1f3a) (w 0x3eac43e89bd0372 0x3d0c03685c70dce 0x53c1f949bd9dc2 0x1b746238c310692)) (q (w 0x1cfa618c6271b8a 0x225443181610112 0x3a847da873f918e 0x21f47da8ea11f4a) (w 0x3eae7708f4300da 0xf5c4f283411f95 0x3f4e1fb82bb05de 0x359443182050b85)))) (q (q (q (w 0x170e14b8fb31232 0xebc48a8ef11231 0x21f475085c307e2 0x3f4c1f945c380da) (w 0x21f475085c303d2 0x3d0c4de806d1f56 0x21f47508ca11dc2 0x3b847a1806d0b8e)) (q (w 0x26f60968a7e8b87 0xaec39c870f07e1 0x9540e58e731ce2 0x300467c470f82de) (w 0x1c3c5d688471766 0x29fe434887510de 0x4d46eb86a90a71 0x152c67f88f4975b))) (q (q (w 0x1c3c45b4c018b8e 0x3004470885311b6 0x3ed47508fa5175a 0x1b84371851114fe) (w 0x170c2a08beb00da 0x29fe09a84368e1f 0x3e944aa89b51f71 0x21f47da8f431d42)) (q (w 0x2eb6387806d0dce 0x14e401e84dd177d 0x300609a8be71726 0x247467fc54b11d1) (w 0x3ed47508c011ce7 0x2eb42fb86ed1eb2 0x15045f5870f1e86 0x3d0c750470f8b86))))) (q (q (q (q (w 0x3ecc1a483f0975b 0xfcc1468ea69803 0x552753c1e907ee 0x3b86198803d0686) (w 0x14e40a9850b021d 0x23da087c1351bae 0x1b8c2e38d170a3e 0x15045fe887d1d42)) (q (w 0x23a40368dbb0b86 0x2eac0aa451f97e6 0x1b041138517007a 0xa5c7b98c011aca) (w 0x21f436e862d0db6 0x1c3c2e1854117fa 0x3a84753851f00da 0x1b45fe86db10fa))) (q (q (w 0x2efa28fc5c30a82 0x29fc20b81df007a 0xda429e84df043e 0x23a409a8be70a72) (w 0x150448e854b10fa 0x29fe17a82028e1f 0x7a45968bf387ee 0x43c7394dbb9cd6)) (q (w 0x3d640f48dbb1ce7 0x170c2a0806d0e1e 0x3bc770470f8a3e 0x2f9c29e8539082e) (w 0x152c47481351bae 0x3d0c2a0891d10fa 0x7a45d68e729d4f 0x147c3878ea710fa)))) (q (q (q (w 0x147e03685c30a82 0x1b9c43789571ce1 0x1b443488470396 0xd142bd86da8b87) (w 0x405c1f882f10406 0x3a8457b8f731a2e 0x171c37086e71ec2 0x8147df8e548af7)) (q (w 0x26a43a083690366 0x174c79087e90222 0x7f41228a348e1f 0x28d65888d6492af) (w 0x3d145b8814f0db5 0x1b8451a81ff1802 0x1b414b85c30af6 0xd0457b457b8a3e))) (q (q (w 0xbbc61583d7175b 0x7a41fb83f305ea 0x1b414b857b10fa 0xb3433c406d8a3e) (w 0x3a822bdc6190952 0x30ae0ef83f705ee 0xda401880ef193d 0x4d46eb853d0a72)) (q (w 0x15042a588e91cab 0x3e9468b891d127e 0xa5c37086e71856 0x147c03685c30b8e) (w 0x39c609a8ff69857 0x3e9404d8f370e1d 0x39ce018822a8e1f 0x3a9e5b88dc307ed)))))))) (q (q (q (q (q (q (q (w 0x1c3c770c1df165a 0x1b8414b8c2b0b86 0x3bc62a5891c8e1f 0x39547708fa51f46) (w 0x25544da870f0a82 0x170c14b8c2b0dc2 0x3dba036c51f00da 0x3bd41eb45c38112)) (q (w 0xfcc1fb8a7305ea 0x7f417a8f848e1f 0x36ec3874c2b83fe 0x3d640f4851f052e) (w 0x368c6b2470f80da 0x2cb456b8da395ee 0x286c6d14e5583d2 0x395450dcc2b15ee))) (q (q (w 0xa5c7ac81e90e1e 0x216a036c06d0a3e 0x3f62387c84f147a 0x25544da870f0396) (w 0xda41b181110602 0x2a8c1fb83af047a 0x80a551cea103be 0xa5c57b8e55863e)) (q (w 0x1b46dd8aa29d43 0x1a8c36d4aa39eb2 0x39c657b856d1ce2 0xfc41d7865d0e1d) (w 0x19764aa87b705e2 0x23a432e8dc716e1 0x3d6403682031ce2 0x2bdc180890d063e)))) (q (q (q (w 0x87232ec51f052e 0x2245058c2d0222 0xbc41f883af0e1e 0x1c643f1831f0406) (w 0xa5c57b83010cba 0x147c0368aa31f4a 0x24642bd886280db 0x247438c880f00da)) (q (w 0x1b628f890d0cba 0x282c10ec08910c5 0xfc411e83690222 0x1b40ff81fd07ae) (w 0x3a82036caa31f4a 0x7a41f983f7051a 0x2a8c03681e91856 0x1cfa036cf590a3e))) (q (q (w 0x286a2bdcaa31f4a 0x1b4551857b03d2 0x1b628f82971eb2 0x147e55c892f110d) (w 0x384443081112011 0x1b946558c311f6a 0xfdc1e18fc68af7 0x345c79c81e907e6)) (q (w 0x2b7c2fc85c70dd6 0x2ff403687190fc6 0x15ec48e8ab50a82 0x1b22bdc06d1eb2) (w 0x3c7c5f8465d8dca 0x24740368297126e 0x3f222bdc57b0cba 0x80a32ec1b91aee))))) (q (q (q (q (w 0xfdc1e183c517aa 0x2b7c449470f87e6 0x6e40e0865d0e1e 0x3d722bdc06d0af6) (w 0x7a4539465d8112 0xfc404d8ee48e7f 0x375c1b483a3040a 0x26a42a588e5026a)) (q (w 0x15ec37286ef127e 0x2b7c2e386eb1a2e 0x183a2bdc06d1eb2 0x23a250dc21f048a) (w 0x2a8e38c87e3185a 0x250a4b6c96d0545 0xfc25eaccff1e6e 0x2b7c7d24c2b8786))) (q (q (w 0x30b60368f590af6 0xfdc1e183c514fd 0x6e461683f314ff 0x286a036c06d0af6) (w 0x1534471457b8d4e 0x74c49f4c2d90ee 0x30c63538cb083a7 0x2f5a4f1c3cf13c5)) (q (w 0x7c05b4bd7848e 0x2de14b8a40803f 0x3a6a520c34f1e45 0x39c1394dc78df2) (w 0x386e0ff8e1a84e7 0x3492738c6331e35 0x14145b44d258de2 0x3a6e1fe8ec096d3)))) (q (q (q (w 0x3e7a74cc1dd1d31 0x7e43114ea1837a 0x188e3798ad283f3 0x1f92569c0ef1a79) (w 0x1bd473347e58dee 0x1f3617987cc9a7b 0x12226c4c1c11b11 0x12a44314e67893e)) (q (w 0x2dc41e18dc09d83 0x322a770c3f307ee 0x80a015cb830056 0x3ecc6e14b838516) (w 0xd946a68ff69917 0x370e03689029a9b 0x218c0448b7710f9 0x1bbc3a08fd496ef))) (q (q (w 0x3bd661b88f69dcb 0x6e46e181ed1dc9 0x3c7e04d8c6a9e37 0x80a790c1191571) (w 0x25fc5b98f399a1e 0x178c58e85809e8b 0x2dc22c0ca6f097a 0x59444a4b1d9916)) (q (w 0x3d6602d85989917 0xfca59ecb3d11ed 0x70c4374f5d9e36 0x70c4244f7390aa) (w 0x25544da8b3c9f0b 0x2240de8c7e967b 0x3e7e43188f7112a 0x2fcc78d82971dc1)))))) (q (q (q (q (q (w 0x3c6c1f983c3078a 0xf3414b8ea697e7 0x3d7478d8bf3167a 0x2b5c63c8b3c9d4f) (w 0x3a9e78d8f5d1d4e 0x3c6c1fb82971639 0x166c6274b1d97e6 0x133c46388951d92)) (q (w 0x20f44e78f9d11ee 0x240c58e8ad711d2 0x3c6c1f983f7051a 0x246c0368bf31d4e) (w 0x3a9e0dd8894963b 0x2dda770c1bb111d 0x23a4431887d0386 0x22547538ab896ef))) (q (q (w 0x80c08c83cd1f47 0xa34474887d118e 0xfcc1fb8955136a 0x3c6c5bb8ad717e6) (w 0x2fce0dd8ab896ef 0xa3417e8fb31b81 0x178a17ec3f307ee 0x16cc68d8dc19552)) (q (w 0xbf47d5cec90b62 0x2ddc58e82971b86 0x6ec7c242fd9e36 0x31e47728b1d957a) (w 0xbf417d8f1b12fe 0x3c6c1fb8f1b07e6 0x26d40de8ab896ef 0x8c4aa88890222)))) (q (q (q (w 0x215c10188bb079a 0xa347da897f1e8a 0x2f22772c3f307ee 0x2f227c2c5df0ae2) (w 0x5642b88f9f148e 0xd1c0118131007a 0x26d46b58fb507ae 0xfdc1468dd312aa)) (q (w 0xfcc0368ee512fe 0x3e7478d82fd16ee 0x2ddc1f983f7051a 0xbf678d82fd12fe) (w 0x2dde0ff8245188d 0xd041a48e710db1 0x30cc20688ec9f73 0x12846614fbf8a52))) (q (q (w 0xbf437288c69fa7 0x1bbc2cb8c389fab 0x1b9415d83af1faa 0xbf437082fd1eba) (w 0x35b217ecf1b07ee 0xfc40ff889f0432 0x266a78dc2fd1382 0x3adc1b0499b82c6)) (q (w 0x281c6b182b10742 0xc940044eb78432 0xd8c6ae83649ebb 0x13066ec84c11c16) (w 0x6e46aecbd51205 0x227c1f882e91fab 0x36da7ecc91d05fa 0x152c45d4fef8446))))) (q (q (q (q (w 0x6e45514ff1916e 0x130616e84c09547 0x3fd646f855110e5 0x227c78d84c107e1) (w 0x130617e8fd903da 0x22544748f2110f9 0x3fde4638955136a 0x3fda7fdc161158d)) (q (w 0x7b40f381b90982 0x34ec43144c19fb2 0x227a69dc6190e32 0x3c844634fd99fde) (w 0x3ffe474889510fa 0x6e47fb81e91ab9 0x357648e8dd518f2 0x401611189e51ad9))) (q (q (w 0x35762608f1b1ab9 0x2db27fbcdd51fed 0x3bdc44f500782c2 0x79c0f68ff6a013) (w 0x6e478d84c11aba 0x35764e4889e8983 0x24544868da7128d 0xbf46ae84c09e37)) (q (w 0xe847448360a017 0x86450382b10102 0x6e417e889f1baa 0x280a806d00b07da) (w 0x3d1c4814d9f9b3e 0x5846d3879ea01f 0x23a444a887d118e 0x281a3cfd00d1206)))) (q (q (q (w 0xf3c10182191b5e 0xfb43cf81e3079a 0x402c17e889f200a 0x3ad675a803c8f3f) (w 0x3bc64748ef11205 0x6e43cf81e9201e 0x272475b8dd48f3f 0x23a275bc2eb03de)) (q (w 0xada78dc91b1e36 0x22c6354daf9b5e 0x23a4431887d1b4e 0x23a443e8551201b) (w 0x2840038d9ca01f 0x36bc110864d056a 0xa4c1eb8d9f1d66 0x402c8028a371406))) (q (q (w 0x7bc44f82eb1d6e 0x13043cf81e703da 0x37541f944c185fa 0x130444f83f705c6) (w 0x7545ea479f85fa 0x756174891d1206 0x2ae26d7c9ed07e5 0x255444488bb136a)) (q (w 0x3eec42b4bd597aa 0x24745ea8eb79f4a 0xfcc1eb80230222 0xfdc17482dd03aa) (w 0xfdc16e82e313d2 0x130417e889f0f3e 0x34ec0dd888a83ab 0xba47fb8abd1dc2))))))) (q (q (q (q (q (q (w 0x227c6d783f305c6 0x2af626082bb05fa 0x21ec43081cf1fed 0xba41718abd1126) (w 0x130417e889f07e6 0xb7417183f3175e 0x2af626082fd113e 0x334c5eac1bd158d)) (q (w 0x34ee69d888f10ba 0x35a62f18d6902b1 0x222c42c8a0917a9 0xf5c01181111a76) (w 0xfcc16e82e90576 0x2f541e689be97ab 0xbf43cf889f1b5e 0x2f562608abd07e6))) (q (q (w 0x224c08881bd1ff5 0x80c43083cd0046 0x5141f98bd519ae 0xb8c17482dd157a) (w 0x7542e384c107b6 0x8e17e879f113e 0x26d40eac1bb1e41 0x130401183f68f3f)) (q (w 0x2af617583f68047 0x13040118bd5913e 0x24fc481402385fa 0x8c47386e31a2e) (w 0x21dc59388f08983 0x335e30c88631182 0x1b3466b8aa311f1 0x2554356882b136a)))) (q (q (q (w 0x1b8c080834d0e32 0xd941108111027a 0x13043a6831f06c6 0x1b9444f82e90372) (w 0x130647382fd0046 0x240448b8fc510c1 0xba40dc88e70982 0x2cf2260c2fd113e)) (q (w 0x13040f38aa38dc6 0x12a466644c18046 0x243443186190cf2 0xaec38c880f1232) (w 0x7b417e889f05d2 0xd8a254c91d0982 0x12a47f782230d4e 0xbf4011889f05c6))) (q (q (w 0x3c8444544a987da 0x130646f88bd10e6 0x6e459ec4a31205 0x2464486891d11ce) (w 0x79c7ff48e78d16 0x1b944aa89b511ce 0x240a473c0230372 0x7a47ea4cd799fe)) (q (w 0x3bdc473891d03da 0x12a617e889f0952 0x2eba473caa30045 0xfdc1f982e305ba) (w 0x12a417e889f11ce 0x26c61e789b091cf 0x88c1fa8d6319b9 0xff47bc4aa39b5e))))) (q (q (q (q (w 0x1aac37184eb18d2 0xc7c1a389bd19ca 0xba417183f30692 0x239c1fb89bf07ee) (w 0x1b842548aa30be6 0x8c17e86e5113e 0x13ae6a28d9e8953 0x239e17589c9146e)) (q (w 0x28546cf82411df9 0x33764da8fb09547 0x239c4f181b912aa 0x322414582b50102) (w 0x227c37182eb1546 0x12a437082fd0dca 0x30c41b54c898046 0xbac11182b71a3a))) (q (q (w 0xa241fa80bb0142 0x358c15b868704ea 0xbac1118d990562 0xbf464486e5113e) (w 0x8e01184a90dc2 0x272447383cf1545 0x1b84372889f05d6 0x12a632e886285fb)) (q (w 0x6e4036890303de 0x2c8e59183629863 0x322615d8c31113d 0xaec1018ad70951) (w 0x3396753887c8953 0xfcc1e283c30952 0x322444f8d771912 0x34ee16688628953)))) (q (q (q (w 0x24626a2ce8906c9 0x1b448181ef1a76 0x33144314c319862 0x35de38c880f1b72) (w 0x240c0f789191a76 0x227c25483f700da 0x34ee0dd88888953 0xaba0d7c163035d)) (q (w 0xfdc13481b91e4a 0x1d3408881390012 0xd8c1b483250636 0x36e42f48601040a) (w 0x246c48c8915121a 0x12a4011883f148a 0x2d462018b508953 0x12a637486e50951))) (q (q (w 0x30c61fb8c31113d 0x15a4770cdc3113d 0x2b7c6188c89021e 0x80a792c0230952) (w 0xc6c7928ddb0432 0x12a46eb813506d2 0x8f46d144a98046 0x7fc5d64f259aca)) (q (w 0x30c464483f31e4a 0xaec6bb89189863 0x30c62548c3105d2 0xd7c0778b810c05) (w 0xd046b28331040a 0x20fc5228b231703 0x24544868db90bd2 0x12a41f8891b1232)))))) (q (q (q (q (q (w 0x2fca591cc310046 0xf347554c318222 0x4447d1887c9913 0xfcc1b481ed03ce) (w 0x30e415083af040a 0x218a61cc7411352 0xb341fb8d7783de 0x165c4818c390576)) (q (w 0x30e6377806d118e 0x23dc43e8111164d 0x1b8c394886306ca 0x231c3a682e9063e) (w 0x375c1808e609d57 0x240c7e88b3c9cc3 0x2fcc0b08efa967b 0x1c5c3a08e6110fa))) (q (q (w 0x79c59e4e618dde 0xebc730889503be 0x3aac1fb83f10372 0x1bbc3a0868b118e) (w 0x12a40118c39113e 0x2c8e48c890d1646 0x218a59eccf91111 0x33e67d88c398116)) (q (w 0x3c92591cb231239 0x7f41eb4e619f66 0xfc45c08af703fe 0x12f42f14e619cc2) (w 0x334c592885c9d57 0x7bc4814efb83de 0x291444f8e6100da 0x37c2730c90d107e)))) (q (q (q (w 0x9726f8c9031a2e 0xc043c0839f0772 0x44c38483650eb2 0x2fcc04180850222) (w 0x37c40f68fb110fa 0x6e437787170e82 0x231c44a88f702ca 0x240c68b8ad482cb)) (q (w 0x218c0f481ef10fa 0x398414b86e702ca 0x1c643f1863d0372 0x30c443e41659232) (w 0xfcc5c08dd706ca 0x20fc3a08a4502ca 0x231c48688950dde 0x8c48c8db90dc2))) (q (q (w 0xad20b2cb230952 0x6e477d4ad584ca 0x30c60ff8f129703 0x37c61e782dd07e1) (w 0xfc415d8ec10cf1 0x30c46f88203079a 0x240c30c806d113e 0x1c6440781e703c6)) (q (w 0x3c92730c90d1232 0xfdc1e783cd1b96 0x5942548e6107e6 0x6ca0b2cb230dc2) (w 0x12a60b0809b0376 0x3020b2c1651239 0xd941b482050746 0x6e404d8cc90222))))) (q (q (q (q (w 0x1bac7aa40c1913e 0x3fbc50d8ef69647 0x59437485f70182 0x225480388629b97) (w 0x1b448181ef118e 0x39866e581b9113e 0x204760ce891931 0x3fbc2fb865313e2)) (q (w 0x372c7a181b91cc2 0x5841cd4dcb82ca 0x3bee044896c9cc3 0x5840f78863059a) (w 0x231c44a85971206 0x6e444f806d1232 0x3c4e6e586e50dc2 0x3bdc35382e31b6d))) (q (q (w 0x3c4c792c22306c6 0x3aaa6e5c1651b96 0x184420b853114da 0x2dc410f82451c22) (w 0xbd41f983f7051a 0x17dc44f8dc30406 0x8c0b286e90786 0x372c1f983f7051a)) (q (w 0x814768889e8c23 0xfdc15d86111fd6 0x23da308cdcb07e6 0x26c5324dc38dd6) (w 0x346c5288a6894cb 0x58477644ad895a 0x44446388950b2e 0xa341eb831f06ca)))) (q (q (q (w 0x1b841f983f7075e 0x3a8447b4a69913e 0x3aae48a889510c6 0x1b945344eed9232) (w 0xfda308cdcb0c22 0x5946e586111b5e 0xfcc0f38ee08c23 0x240a534c611078e)) (q (w 0x227c036861103ce 0xaec1028ed09b97 0x227c1f983f71fd6 0xd8a534cdcb14d2) (w 0xfdc5b8821f0af6 0x39ac4f4457b82ca 0x372c534857b15ae 0xb8c77b457b8c22))) (q (q (w 0x1f943d789ee94d3 0x27be7eb8f370fc6 0x22ec42b8e2511d5 0x24ea4f7c9ef1b97) (w 0x24b44788f3702de 0x166c4f788c111fa 0xd0c02b80510346 0xd8c6b281111fbe)) (q (w 0x6e40f381df1932 0xaec6d783ed05d2 0x1b9c4f882b10102 0x18442fb86530dd2) (w 0x8c1118a691fde 0x15ec792857b02ca 0x15a4087416582ca 0x18462a08b7a8af7)))))))))) (q (q (q (q (q (q (w 0x3d12496cd4306d5 0x218a060c1650182 0x7bc46388950b86 0x25544da8ee103ce) (w 0x170e06081b9113e 0x27a2254c4a91175 0x12a4444893b93c6 0x255477289b510e2)) (q (w 0x12a60b2897f00da 0x21f40b08ea71b0d 0x25544da88c7112a 0x30444f84a90af6) (w 0x3e7a011c0230b86 0x2252060c955136a 0x8a254c8c71ede 0x5942e1897f1276))) (q (q (w 0x23dc0b188948047 0x37541d18dcc8af7 0x170e0b280231392 0xad475980811a89) (w 0x239c679864d0406 0x8c1758a371406 0x239e0dc85c302ca 0x27be1758df11545)) (q (w 0x27bc3318ff90405 0x170c6188a0311ce 0x2f540b2802305d6 0xbf40b28023052e) (w 0x3bdc0b28023052e 0x8e0b2802305d6 0x11f20b2cb4315ed 0x17a47c1407380e6)))) (q (q (q (w 0x170e4cd8dfc85fb 0x2ee2473cff11189 0x21d455c85e90222 0x266e2a08b3d10f2) (w 0x100c34b8cb90c09 0x181629c853d0986 0x2e024f7c2050ee9 0x2ae44454b3d83ce)) (q (w 0x2dee1928e0c9687 0xd8c77b831b0e99 0x17a43024b818446 0x32e610c8d629773) (w 0x39f26a2c3291c19 0x4dc4e34d87813a 0x36be24e8cc2938f 0x31c061806b03e9))) (q (q (w 0x8ae11f822a83eb 0x31e06381970185 0x65e45a81d910d1 0x2ad26e6c32706c9) (w 0x2ad67e880231f86 0x8c46c81cd1d0d 0x4d45dc4dfd9232 0x39f60e688d89773)) (q (w 0x20fc52289f71219 0xda4102853d0806 0x152c47481350a82 0x2ad648c8dfd156a) (w 0x21e26fec59b1611 0x3b46432886f1b12 0x222c4768d891211 0x1b2e16586ca9b13))))) (q (q (q (q (w 0x15042a5853911d1 0x2b6411580c29dcb 0x3c4e07280088457 0x4d47e7892f19f5) (w 0x4445634f258222 0x3de60ee819a9e8b 0x233a2e6c1cd0b99 0x20344654f83839a)) (q (w 0x3e3c3d24fa391a2 0x3e3e008811f0e16 0x31844a483b31089 0x1c643c88389171a) (w 0x20e47b283ea971b 0x1c643c880ab094e 0x7ec0088f888157 0x2ad655a891c894f))) (q (q (w 0x1f5449f86110b19 0x1846563811112aa 0x1e023f3c7e71a01 0x68a680cac716aa) (w 0x14146b345178a2e 0x1e6a282c4ef07fa 0x30d4092811f0816 0x1f2448d840b9866)) (q (w 0x25dc2e7859f0b3a 0x10843cd4f6592aa 0x30cc61a8125023e 0x38cc3e48f651212) (w 0x25dc2e7859f0b3a 0x171c66b88e912aa 0x3d9647b86e50082 0x58c7688bb91121)))) (q (q (q (w 0x24fc30885410ab6 0x2444522881b19e2 0x244644f883f1b12 0x222c4488bb91119) (w 0x15042ad816310ca 0x206c678893f0c22 0x3d94374883f148a 0x1976164865c8c23)) (q (w 0x19243a5824f1f19 0x17a422586230c86 0x200c4aa89770cd6 0x245448d890d107a) (w 0x227c49f859d0b3e 0x17a45d586049b13 0x150441f881b148a 0x141c0d14605922a))) (q (q (w 0x3764277850b0796 0x7741b285390076 0x21e401dc06b026a 0x2162285c00710be) (w 0x142c30289290076 0x15042ad88d90cba 0x171c011889f1b12 0x18447b28007156a)) (q (w 0x142e04e8c648077 0x197613486059e8e 0x86442fc2e10405 0x282c04082b9056a) (w 0x355c29e4d898222 0x19742a08d890a72 0x37cc7b28007156a 0x1ba4308803b04d2)))))) (q (q (q (q (w 0x24fa01dc8f70dca 0x18462e38d1719fe 0x1dca32ecb7b0011 0x2fdc34b84210d62) (w 0x17a426785250192 0x23a448d890d0012 0x38cc2ce859f122a 0x206c4aa87c9127e)) (q (w 0x171c1a78cd7107e 0x1ba401d865d071e 0xfac14083e68077 0x1e442cf891b1a0e) (w 0x1c6449f89490da2 0x251c468477391b2 0xea46ac8cf11aa 0x30d201dc8f70dca))) (q (q (w 0x2dee3e4891b1b4e 0x2e1c142858715b5 0xe1c2f48d370c92 0x245446c890d0702) (w 0x231c2cb891b0ee6 0x24fc2cf883d1006 0x1dce7ad88b48b0f 0x1c64f81111e61)) (q (w 0x104c2108aa499ff 0x30cc48485290a4e 0x14162828c908827 0x3e3c4b049099e4a) (w 0x26d420588c31aaf 0x167c2ce89550f92 0x22f26c4c041127e 0x167c2098d891aae)))) (w 0x38cc4da87c90b3a 0x152c0208955127e 0x41391d2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(14,127242025229758921382625287),(15,114910240563337),(17,136352395354240),(21,73148055835457595490033799),(29,337598327712478110571808927765324395978784),(39,126033247002113479417102347),(54,869295341987176495),(57,71334740861516989502693515),(62,774704907479539853),(67,82209907429036953385967623),(81,11678122127),(82,117659959230615),(85,174244678404558470110189489157776651460623),(91,1080969473349263407),(96,981870490338459695),(99,62871116281940435107168392),(109,127242468005662085500534803),(111,8117414157133615882380),(123,5679292589441038684265956960772106),(127,64383048328715367900954771),(133,604178819176496170611382616210),(134,465519862336850895076083253388),(135,7969961814378463592601),(149,118477903405421912725274630),(153,968358042658816138),(157,7969961829223346929810),(159,968382784086392978),(160,7464226349789387355817909219360840),(161,534854781217969164310497345670),(178,1035928531555983534),(185,27202970889757340920266758),(193,102265051635847),(194,119857237680263),(195,119859250954395),(196,2810167),(203,7084387477404552478753),(204,8154433764212744593544),(213,2596448045215107201487086872289295),(215,32342123342418309883805710),(233,72541305245646266477281368),(234,1288077326143430681),(250,4543774792309250173201555955736712),(252,911232676960712175905661231149),(253,222104838832168),(260,31131758528153741401669642),(270,9664061455),(277,569515288634114005683500318854),(282,891425031574052344718489616454),(292,8560081976655523029137),(301,17531121683048928624328710),(313,6936818040514165268627),(327,4722911480553876947000),(330,71333560143779537324466315),(341,58337570675922776699854991),(345,792729752825872427),(364,33851841631294956146851856),(382,108203325485551235583762519),(453,693282995252667918627511648273),(479,2250764014361208225820),(489,105565801365660),(490,16644833409),(508,220457719136328),(517,6936868841791104481315904727646218),(521,40213812356597102033063889125247770656),(537,8486371572000851640494),(539,534855082932946762949941444752),(540,1094495120404390089),(573,68010231737543660301041803),(588,34155512103393492074070031),(593,316949224269467305101740408864),(595,15717659162145441464860687),(596,1288131758478589966),(598,8302003221998886633617),(602,132505379938449),(605,123159598211216),(607,131956429430928),(608,708171223601909577270332014624),(625,8892384612846214152361),(626,74962256289160680576843832),(629,74962293200719306162569384),(642,73148498570861897797746822),(645,1085463728873414795),(648,1085496168560468137),(651,74054823978158554413744268),(655,10552519480646496944150),(663,119861331779735),(669,968382781602865235),(686,36271058496239748084465688),(689,118211795427475),(697,136903761952921),(701,14631010331),(702,1117015867454570701),(704,614090803336724207551904940176),(707,22107821764909817532745652644532317856069591621664),(715,128655343083563),(723,1837521980522823709),(724,15975704552955713871886),(731,121510733349021),(732,16712007797),(734,1121520016233332893),(736,123160135155868),(737,2454456315757160032593616063086606),(742,105563586043937),(770,596739995712680488312477777952),(776,65894353078092756444520480),(782,11585037213481465954351),(785,1585333595798052896),(807,15906463915),(814,968376736503906438),(823,316949224232501751111798423584),(825,1085491220019650705),(849,134704335896755),(857,931043344366741608341088698420),(858,112443752355270242096021554),(869,316949224232501746713751838752),(872,576527280542253112),(879,136904768684149),(887,3539072),(894,213856219643910),(895,34758831188952051322503190),(896,216055242899462),(897,218254266155014),(898,213308745809960),(899,34456525915544702910005266),(900,222652312666118),(901,224851335921670),(902,224853617901608),(903,1121502422638190752),(904,1508763056686546982),(905,31435871654542306642878486),(906,1292559484488826894),(907,3547451),(908,3383424),(909,216057524879400),(910,218256548134952),(912,3481873),(913,220455571390504),(916,1094492919233421465),(918,3449113),(919,3514649),(920,3547417),(921,1734183115005916004366),(922,3416349),(923,3383583),(927,106114483167377),(928,3547423),(929,9187564032779745624237),(930,7504788693721075031186426613301288),(931,3186983),(932,32038674276311596202786826),(933,218258695880776),(934,106114953126063),(935,3318091),(938,3318109),(941,3383599),(944,166578159271950),(946,316946806048744545341571121166),(948,134704336044232),(950,3186995),(953,58035302106808404716814358),(954,8633913992245169733770),(955,16926990832651539952484374),(958,3547447),(960,576493741612089370),(964,13872496542762679066649),(967,3210003717241516040217),(969,3088705),(970,2892097),(971,3547457),(972,222656742391880),(973,3099395317538511470598),(974,576514084523163665),(975,1932092072857411609),(976,1544791853705740358),(977,9002857882568285814932),(978,224306009833544),(981,4722776358269995270214),(983,3383631),(986,360328654267564046),(987,3514703),(989,34457559077345613054541842),(992,2892119),(994,3449175),(996,3514711),(998,1121528812594897041),(999,2596376237740435131358517429469216),(1000,2842911),(1002,3514715),(1005,3431499767861029175324),(1006,12322906983029065572432),(1008,4722848424660730306640),(1010,4169432588352093552672),(1011,1562807900677210182),(1013,13614106986401010728977),(1017,1508763056686776390),(1018,11585073225236054728730),(1024,3383659),(1025,3416427),(1026,3481963),(1030,1558304301049856026),(1032,3481969),(1033,1558304301049856059),(1034,1585329197751697440),(1036,287236849347309189185243791398),(1037,3449203),(1042,132506721984685),(1044,96718788228419618752167965),(1046,3449209),(1047,2842752),(1049,576519582350270546),(1050,1085489020191482032),(1051,3948017612971300880406),(1052,576496490458251296),(1053,96718788228417968880746513),(1054,3408000),(1055,3440768),(1056,3473536),(1057,4722884453457749278807),(1058,36573880323514957748928556),(1061,864786795631353905),(1071,1085466478122492072),(1078,117657945169943),(1100,8264925050529462878257),(1101,1080959577744744497),(1102,9150639005139001606187),(1106,117659959230487),(1130,599233709660938544266187636774),(1138,4908882930624119978442833445380128),(1139,9150593984536695742522),(1156,26127107389126058366605329812521615769272333312032),(1160,22107821764914138112058021551229652354129426341920),(1167,183623408468015),(1168,12322934004627232448586),(1169,14832836817),(1170,136904298733721),(1171,2941231),(1172,9150621011629736509529),(1173,1396163716999209010),(1174,7969961814379671502983),(1175,1288079525166710806),(1176,38688024556625685391786001),(1177,1008908577555570715),(1178,1585320401054597185),(1179,616567288468572639522555617454),(1180,1035947773545725979),(1181,1085473624343969949),(1182,14631256091),(1183,576514084792107040),(1184,2891904),(1185,576514084523606048),(1186,3481959),(1187,4722884455657577693222),(1188,576527279736946744),(1189,9150666051479267770566),(1190,119311240405195),(1191,576522881690370096),(1192,11142297321521979711530),(1193,4021867631414115401768),(1194,3506304),(1195,8597052035343395922076),(1196,576491542320398358),(1197,96768164479022),(1198,8855139778499468304443),(1199,12282380311),(1200,1288079525166710798),(1201,11142315338119512449038),(1202,123158188392481),(1203,11437526296992653131814),(1204,132506722082992),(1205,118211527385238),(1206,1771099123350495248398),(1207,1288082823433101326),(1208,1044962122311065775),(1209,136904768675993),(1210,136904768757913),(1211,3514721),(1212,3481935),(1213,576517382991380494),(1214,93693927983656080322551830),(1215,132504104542368),(1216,1085491219751575712),(1217,31133049948863736691679246),(1218,3449143),(1219,10589007612394074669088),(1220,3383643),(1221,316941969902793790644191576123),(1222,27808651491857247890653210),(1223,3416379),(1224,2580767),(1225,102814874558598),(1226,869296994744795292),(1227,14161469587),(1228,3481903),(1229,2194747647783684571284806965398635257255196928074750099480),(1230,3247018808625516986390),(1231,1292563883072307222),(1232,12953321521),(1233,10588949044705714552854),(1234,2482304),(1235,576487143736918030),(1236,3547439),(1237,1414180314800414770),(1238,2810191),(1239,792729753295634571),(1240,869290946961080477),(1241,1040432131183337622),(1242,3514655),(1243,136905573982361),(1244,136905573671081),(1245,9150593972441799458873),(1246,100617461899411),(1247,106114953125934),(1248,106114751733806),(1249,213310893555784),(1250,29319845722916825407553568),(1251,986407080079843475),(1252,132504104698031),(1253,34758831188952051053969430),(1254,194069171585038),(1255,3416411),(1256,2842967),(1257,34760011924706101771681818),(1258,136904835915888),(1259,136904834941030),(1260,576496490458316832),(1261,106114751266862),(1262,136352327802993),(1263,2744607),(1264,157785287868430),(1265,1085473624679514269),(1266,103916131229862),(1267,3247018808625516953614),(1268,869289297358094493),(1269,12953452605),(1270,8523265060698026549423),(1271,8633913992243559088167),(1272,1040432130981970062),(1273,85766269542459),(1274,8929206021953145167936),(1275,13208413754460270542886),(1276,8634085096041432768608),(1277,1008926173768187931),(1278,842269899086766219),(1279,1771099121151471960078),(1280,972895731307430035),(1281,9150670557827942449320),(1282,134702658117778),(1283,869295345141883022),(1284,1035930179346415643),(1285,70370891841550),(1286,132505715417264),(1287,287236849089221411937397956634),(1288,132502963200105),(1289,130307833077932),(1290,1085496168627437740),(1291,8486484158686758821927),(1292,16624574905800796888285198),(1293,1040455771018895529),(1294,1918659564040838266886),(1295,32340684347767820887670790),(1296,113643749955256794804297784),(1297,13208332681418425950255),(1298,3416435),(1299,11142315338119445266446),(1300,3039591),(1301,1292591923102179357),(1302,100616455241779),(1303,103915594293390),(1304,32340979549720044529565710),(1305,1116998270905163831),(1306,75264561576132708438302900),(1307,1085473625552003228),(1308,972895731106103367),(1309,13355960682153647882282),(1310,4722848401019082522671),(1311,1085497268072161446),(1312,83568722632727),(1313,127558851551271),(1314,3449191),(1315,1013431426891849928),(1316,118211594215559),(1317,121510599164104),(1318,8855301946026721869968),(1319,9150670557827942711496),(1320,123709622509772),(1321,136904298930380),(1322,119311240364231),(1323,8154433776310325674119),(1324,123709890977992),(1325,8634112159971199967296),(1326,136903694622889),(1327,1058442130840731787),(1328,1914089222441615402),(1329,1914056233065988110),(1330,3947873480190300905498),(1331,17833685210871661313736710),(1332,1040437629077020841),(1333,132506252378321),(1334,123709555318944),(1335,9150598488137598763160),(1336,16712106089),(1337,12953428128),(1338,123709823721632),(1339,12885958753),(1340,14564253847),(1341,869290946759630990),(1342,1288077324331466777),(1343,869298644481998993),(1344,3394610777814538125334),(1345,1013430876196315281),(1346,576511335945879578),(1347,34456525915544701768908806),(1348,3357685765020355543046),(1349,8195009592078595304595239553302568),(1350,1292566082363932698),(1351,333304857480085518),(1352,1121520016703504534),(1353,2066283061724913516558),(1354,1080987620124303517),(1355,130307833176236),(1356,7505387856700126030729720984199195),(1357,1085497268139204777),(1358,109412682498185),(1359,1121528813870252208),(1360,4722803379867155169302),(1361,614091105900292554434501009580),(1362,27506272503542194532073478),(1363,2744448),(1364,123709622419609),(1365,132502963167313),(1366,7626978365443625745080110658355225),(1367,1558304301117038621),(1368,1085496168627806416),(1369,8670987647470515396778),(1370,9150666050926625685601),(1371,34760417753075723381850138),(1372,1288061931168702486),(1373,1085496168627699916),(1374,132504104591520),(1375,316941969902793790644325449754),(1376,70371898556442),(1377,1544765462205054998),(1378,70373710807054),(1379,70370891874326),(1380,2066283061724913549334),(1381,70370891841553),(1382,3247018815222586720270),(1383,111229698818183583327068231),(1384,1085494518957400233),(1385,1049465171175858323),(1386,1058442681200779406),(1387,106114214789265),(1388,1035925232752582790),(1389,576493741612023834),(1390,576509136654090262),(1391,106115422724249),(1392,576509136654090295),(1393,9187577559523492823249),(1394,1013428677374058641),(1395,576493191252230170),(1396,1035946675981140168),(1397,118761685926023),(1398,123708011675801),(1399,1950088878576943126),(1400,13356163207),(1401,136905574064343),(1402,1121520017039089872),(1403,1035928531555958952),(1404,12802616901239220863008),(1405,1540287703315832914),(1406,1288077325875019802),(1407,130307229155533),(1408,13208413754460270772294),(1409,1121523315976364201),(1410,1044962122311319752),(1411,1121530463808970968),(1412,62128917282904),(1413,9187514500331140169928),(1414,856757874586225719177231654945),(1415,1080992019110232231),(1416,9187568551774012211367),(1417,1558296054712582203),(1418,576514084792041504),(1419,360326455244308497),(1420,136905573965977),(1421,576519582283071558),(1422,85772108693537),(1423,15090724729618744590346),(1424,1121528814205984976),(1425,1080966725376016411),(1426,157232310468625),(1427,10551947470165225160721),(1428,9187573055923462799573),(1429,3210111812980367835146),(1430,106115020071065),(1431,576519582283071502),(1432,1013430326641533073),(1433,123708816728209),(1434,576496490189815840),(1435,186368428949510),(1436,360328654267564049),(1437,508947441970790417),(1438,86447051553017398090276976),(1439,508947441568129041),(1440,9187564044875917402320),(1441,86446682307337513307734038),(1442,86446239720610822038487062),(1443,9187573055923462873301),(1444,360326455042981905),(1445,104576326562183575138156550),(1446,284758551638698843234070356050),(1447,9150521906047507890285),(1448,118761684787223),(1449,792729753094414482),(1450,12281339927),(1451,1932092624492707862),(1452,27506272508045244336586758),(1453,3357699280767241740306),(1454,1666466560019808338),(1455,1666466567536140370),(1456,4464503924086947323918),(1457,576510782230208526),(1458,33853797224871843798024232),(1459,34760602292582301121052759),(1460,1080987619922960528),(1461,8486488680986473832648),(1462,70370891874321),(1463,1288061931168702481),(1464,8855306445777454497936),(1465,1085473625619144864),(1466,1085495617328259232),(1467,136905439453353),(1468,9187564043226314358984),(1469,15828396412802563768407),(1470,1085496718383251629),(1471,13651712129607257440306),(1472,1040437629345521839),(1473,130304208887976),(1474,14462706768234112671750),(1475,4132561606655254822952),(1476,576519582350270523),(1477,12765664862997775466555),(1478,174244678526285116289036313362284192989209),(1479,8929206035155875692742),(1480,1085494518957547718),(1481,1085494518957662409),(1482,224851335962634),(1483,1085473625686147217),(1484,9187573052624927908041),(1485,132506990485703),(1486,132506990485680),(1487,1085495067505336465),(1488,12619077197077225750535),(1489,1558304301049856011),(1490,972895730301067417),(1491,183624683593798),(1492,15090940898555117887506),(1493,83021718216736),(1494,8486353554853428838568),(1495,869298643475431581),(1496,132504104468625),(1497,132504104444049),(1498,6937411063155642406598053234081868),(1499,118207567044679),(1500,7505377983709173572521833456820327),(1501,1630361895557636173),(1502,36271648864101102147436584),(1503,65289927314005407328051336),(1504,127008761258150),(1505,238046415110166),(1506,1040450275608019079),(1507,1089975025887764626),(1508,1085491220020101280),(1509,1085491220020125856),(1510,1089990971021205705),(1511,8929264583050610270409),(1512,1085496168560591049),(1513,1666466566462398514),(1514,132504104468526),(1515,128103306305670),(1516,1414234198319259698),(1517,32038452888361113923944458),(1518,8560329705972183711912),(1519,1121523315238314134),(1520,1540294300318351379),(1521,11585037196439035723823),(1522,136903762043084),(1523,1040450275608289415),(1524,1044962122311344342),(1525,136905372786904),(1526,136905372664009),(1527,8892389116998885998797),(1528,616567288431679148076333121704),(1529,1288061930967343126),(1530,17531343052985563827470346),(1531,576524531696156754),(1532,136905507012789),(1533,134706416484541),(1534,136904701575337),(1535,75264561576132710451806408),(1536,9039985566143269421200),(1537,119311374540951),(1538,12618090917005437370455),(1539,132506990280785),(1540,136905506881717),(1541,1085496168560664777),(1542,1288059731944095769),(1543,106115422879917),(1544,8966153550553756868782),(1545,1121528813937098924),(1546,1103514963841392800),(1547,136903694917813),(1548,9187564044322335940742),(1549,1842034374364004401),(1550,13208413748962376736809),(1551,1288077325875019790),(1552,1094493471136735379),(1553,1085496168627699915),(1554,10551947485560669921312),(1555,851282596369686674),(1556,1085497268072095913),(1557,106115422920880),(1558,8855401009271242760281),(1559,1089990971155439762),(1560,1089973376687399081),(1561,12618090910408166268950),(1562,12618090910408166268998),(1563,34759975017706602023297038),(1564,1179663),(1565,2066283061724913541134),(1566,1950089428668301334),(1567,8892375600151817486536),(1568,1121528813870399686),(1569,9187568541327712329888),(1570,134706416525492),(1571,136905439903924),(1572,136904768463029),(1573,1657386792259428400),(1574,7969844719688640307350),(1575,12765561280206010277917),(1576,972895730300936330),(1577,1013428126947156118),(1578,1116992773347090489),(1579,1558304301117038618),(1580,224854087524358),(1581,1747432393037717551),(1582,98967926169768),(1583,123709890822301),(1584,96718788228419618550841369),(1585,1819489987075645487),(1586,1085463728873414798),(1587,1085463729074946190),(1588,981904030141407378),(1589,3247018808625516978190),(1590,9187564045425740357849),(1591,1085463728604979342),(1592,1044962122311000233),(1593,1085496716772638891),(1594,1630361895557619754),(1595,106114214731921),(1596,106115557032093),(1597,1049465169229701254),(1598,1040428282691272873),(1599,1288079523354746894),(1600,67707852753721205614714937),(1601,96218677100583),(1602,38689205310399632579715104),(1603,35063091988392191936053318),(1604,123708011618461),(1605,85768014356507),(1606,98416425255046),(1607,1035946125889290383),(1608,1035946125889290374),(1609,8486488680432355401862),(1610,18438037404183536125165574),(1611,70730278001252019729547402),(1612,127005875363990),(1613,8523413684433464967302),(1614,1040455773166289031),(1615,599232499111764944048062873734),(1616,15033663521),(1617,111834677736913307106238519),(1618,1878064824006098994),(1619,576487143736950822),(1620,11437499272096421175334),(1621,132504104689837),(1622,128107534688406),(1623,6369444173129812637842476311650351),(1624,127008760782983),(1625,1062978719843958827),(1626,8486511180284925698087),(1627,1121528813870399654),(1628,824255500577480843),(1629,30829600828698431366184966),(1630,136904030486741),(1631,15717511525130361974661126),(1632,13651113095330943262770),(1633,1504258906229702670),(1634,13577380161131920097297),(1635,576486593645559822),(1636,70371898556438),(1637,4722830383871055749134),(1638,1008885488952279121),(1639,1540279456911474743),(1640,16107184193),(1641,1080966175620202523),(1642,1504264404458881038),(1643,123159664599129),(1644,164378196393990),(1645,579413066993516285054074077322),(1646,1932164099391881230),(1647,190770636734478),(1648,56826413423925238221193362),(1649,8892118868581959295122),(1650,10470228001),(1651,851283145722814630),(1652,1040455773099180166),(1653,1094503917571063974),(1654,1094503917638443174),(1655,995415378779332754),(1656,119857237205085),(1657,9150670557278186635437),(1658,60453633609129395225804934),(1659,12987084350772745011232),(1660,1288149352678817824),(1661,9150566928848098377817),(1662,1085495068646342832),(1663,4908912632723578421635682942320672),(1664,6752084824719307833370),(1665,1504261105521393678),(1666,968374537145409671),(1667,69517699266891400625094700),(1668,8302016736649549185180),(1669,56826413423925238221193367),(1670,8486321992267675230262),(1671,106115422920864),(1672,3357699280217485934598),(1673,842269348727054478),(1674,121510666248348),(1675,123159933321309),(1676,127558852501670),(1677,123709286916241),(1678,96768768532615),(1679,1062978720112394410),(1680,1080992019110371495),(1681,1121530463741853863),(1682,13577348635934797389872),(1683,1085496168560730313),(1684,1121528814205984944),(1685,1085491220020134100),(1686,62480206769690003587344518972996583449),(1687,576519582350270490),(1688,9039918025895102906524),(1689,599232500292505206097327055048),(1690,1117024664621359272),(1691,13355929156955920621615),(1692,1121523315976298665),(1693,1008892084880678937),(1694,544971292731113504),(1695,15033958529),(1696,9150422813659485626426),(1697,118761685573767),(1698,133605092679827),(1699,15704219723),(1700,134702456807590),(1701,106114617516192),(1702,73148498557335158211903638),(1703,1612345848116207654),(1704,70428415436174596618125454),(1705,131955691233424),(1706,8855450586257519452304),(1708,1103497919666249878),(1709,9187451444436852465814),(1710,132504104697902),(1711,1049465171511795922),(1712,8892267496166426804392),(1713,96768768655499),(1714,1089973376687440038),(1715,8486475169636828758150),(1716,557138305871506982509401473158),(1717,1085491218744606873),(1718,1089975025954881702),(1719,74962256293718159898493070),(1720,1121528814071316649),(1721,136903627784393),(1722,72846267003352858871840936),(1723,123708011454480),(1724,1085473625149415592),(1725,132504104632497),(1726,837769596718465051),(1727,157233317101590),(1728,1013428127618662560),(1729,7969808679346547925128),(1730,157233317150742),(1731,1058442681200550027),(1733,1008925627905581208),(1734,1085496714558021774),(1735,100617059221639),(1736,13208386729564038815782),(1737,128106460790951),(1738,9664471121),(1739,8043483056850581823569),(1740,8744810635517526139046),(1741,792729752825946256),(1742,7896030720146233507974),(1743,74962293200719305290121384),(1744,96768767614991),(1745,73148498426729119549341864),(1746,599232499222458924238951006376),(1747,15435751495),(1748,74962293209700666021634215),(1749,792729752825888902),(1750,12282093703),(1751,12322934004627232448526),(1752,9187577558970112794791),(1753,792729752087707787),(1754,16242204843),(1755,9150666051479267508390),(1756,136354877808745),(1757,106113409425553),(1758,16322417233370934451429382),(1759,1089999768255258822),(1760,1013424279059169433),(1761,1531994),(1762,136905574195431),(1763,1657386792259166225),(1764,1121523862846480534),(1765,67707889516584075266883616),(1766,133603213631638),(1767,1058442681200779430),(1768,132504104591421),(1769,869298644482097320),(1770,106115557187752),(1771,118209782366361),(1772,842273747646120104),(1773,106115422871725),(1774,134706416476340),(1775,7121294495598079500455),(1776,18438258805648117498970122),(1777,14314966166514163875880),(1778,106115489980585),(1779,616568195199875894981376540872),(1780,13872496542763753201720),(1781,224852074258438),(1782,1841985993033531402),(1783,15052944032347686764569),(1784,106114617548957),(1785,6899906541816393212043),(1786,7121285486199533084817),(1787,842273747176317063),(1788,279803768429039432424491483185),(1789,16242204859),(1790,121503618965592),(1791,16711819465),(1792,9187491977930661314694),(1793,1103498469489172659),(1794,824254950485901447),(1795,1085481873164337325),(1796,100617260589203),(1797,846779546565165203),(1798,118209782366355),(1799,127005875388591),(1800,1040434330542112918),(1801,183632468164622),(1802,1121529364296925353),(1803,1040437628540108969),(1804,8080516174183870578843),(1805,136905439895721),(1806,1013428676367556761),(1807,123708011577497),(1808,11437499272096421175318),(1809,576510784042172430),(1810,576510784042172433),(1811,119857236893723),(1812,10552519480646496944142),(1813,75264524642109965081100456),(1814,8486484121854260568154),(1815,1008926170479853643),(1816,118761685925911),(1817,544988887132012576),(1818,70729023428980979902242951),(1819,183623811121169),(1820,837755298705260571),(1821,4746653355894328173782950527434919),(1822,963872585039691799),(1823,100953939833753197487767566),(1824,123154966257689),(1825,27505239328232134907527185),(1826,31131869213123432084062222),(1827,31131869213123432084062225),(1828,4665414768478992427858285438558240),(1829,9150620988537844391975),(1830,1504258906229653551),(1831,1396163716999208998),(1832,1288061932712206361),(1833,96718788444595699669393440),(1834,1094475326778867880),(1835,11806492703664571342873),(1836,11437247068317056942099),(1837,1819518574713471015),(1838,118207768879242),(1839,216198623187435542),(1840,1414163272303001629),(1841,100953940049925980071526414),(1842,747786514375139103323181146126),(1843,1504255606821888014),(1844,869298093920878737),(1845,106114483200145),(1846,2351385),(1847,1288055334098911249),(1848,75264524651099022461124785),(1849,1035937327380496551),(1850,15975425339125202829350),(1851,837770148085809267),(1852,1044962122311319761),(1853,10847144907794660253719),(1854,12885696545),(1855,106114684551229),(1856,1914089222441812010),(1857,213858971246598),(1858,136905574064281),(1859,576522881220673568),(1860,83021718093838),(1861,127008760971369),(1862,963872585308356635),(1863,75264524655624065786445995),(1864,1085497267669303441),(1865,53330676514872),(1866,7261402250730260869058943500255270),(1867,1013428674152865937),(1868,123705595469969),(1869,1121528813467541680),(1870,1396207697397170198),(1871,9187573055923462873297),(1872,508965587872096273),(1873,106114617417881),(1874,96768768655375),(1875,10469253145),(1876,792729753094307879),(1877,1053962170042286193),(1878,2213875024314650247182),(1879,1013428677642551441),(1880,213858702778378),(1881,1085473625216540847),(1882,8892123369431062618246),(1883,123155772473377),(1884,1049465169229701263),(1885,38687876996188294187540502),(1886,162181455118376),(1887,224307486441571),(1888,8523220017001479274510),(1889,1121520017039073440),(1890,1121528813467697312),(1891,66498926925102680015872140),(1892,123709823328401),(1893,4722884429816101527578),(1894,238046415110161),(1895,1288059732145324039),(1897,891425031574052344718489354278),(1898,9187564045425673085073),(1899,130306960687304),(1900,1085489020795486384),(1901,767614100285683728870908674075),(1902,2176950012070290743302),(1903,9187564039926302974112),(1904,1008912431685419136),(1905,1675403390463221812),(1906,945838393240854617),(1907,222654258888719),(1908,11142099159290017587238),(1909,12765556771654822125579),(1910,1080992568060379280),(1911,70370489188366),(1912,136354475982937),(1913,1292559484488859662),(1914,65890700316498841330458638),(1915,127005875372207),(1916,9187568551774012203175),(1917,1771099123350495248401),(1918,8633913992795529773222),(1919,117661167575191),(1920,100617260548135),(1921,1612380482799722566),(1922,1639371844329496620),(1923,508942496047685664),(1924,1837530227933806636),(1925,576519582752784426),(1926,1010267275345448851108805279782),(1927,1288079525166833696),(1928,968374535333232778),(1929,85222285721734),(1930,1121520017038999712),(1931,12282282007),(1932,9187564039927443488925),(1933,8929278100446427217958),(1934,9150404801458388541468),(1935,3247018808626523668505),(1936,10551929455767185498137),(1937,100065759387671),(1938,47524931426699291824819364668900057120),(1939,3288653839),(1940,75264524443924093216317609),(1941,96718788228417968478093329),(1942,3320675157441081655311),(1943,1121528813870096557),(1944,95666101813270),(1945,1085473625619161256),(1946,1049431081818857606),(1947,131951059804241),(1948,869297543963803808),(1949,12322825909438941159438),(1950,108203104088588605979025455),(1951,1121523314097201318),(1952,1103503417291497651),(1953,1089998115900416169),(1954,83021718093850),(1955,648588721595809824),(1956,1288077325338148889),(1957,824254950418817166),(1958,132503232192657),(1959,9150404794861318774800),(1960,1860013037537542158),(1961,134702188167317),(1962,1080983767806246939),(1963,200662080110598),(1964,8117553796209653702795),(1965,576510784042172438),(1966,842273747645841542),(1967,4722848400468722704410),(1968,136905439977641),(1969,4722848401019082498074),(1971,12282150951),(1972,91276150149420264703877134),(1973,981902378725490711),(1974,1094501715594895529),(1975,1288061931168702478),(1976,4722803382066446860314),(1977,981868291314892833),(1978,74054676251068184176828552),(1979,837769592356388891),(1980,56825306493165181198278796),(1981,1121528812796190873),(1982,7969808679346547925142),(1983,4464621008333423632416),(1984,9187451442787652133043),(1985,1035933474257379361),(1986,1085491220019675289),(1987,13208337187767973240879),(1989,136903694721205),(1992,111829881506892948957519927),(1993,1085496168627544240),(1994,1121529914053157045),(1995,1508756458811506747),(1996,284752506234715910802440798214),(1997,2596388617141196951560788761526287),(1998,869289297358069913),(1999,1288149350665551919),(2000,91282533493058972573630511),(2001,104580717454782197068726298),(2003,238046415110158),(2004,869298093987930257),(2005,1013430323420274833),(2006,16107184225),(2007,8855491099955487432747),(2008,1288149352677900302),(2010,132504104411281),(2011,8043483048051938164750),(2012,75264524470952838343073969),(2014,837755302261776400),(2015,103371644061172647422779414),(2016,869297544030847121),(2017,105563317608481),(2019,869293696008650897),(2020,85772108308513),(2021,6752310063523810369568),(2022,1117012566838542363),(2023,9150422813660022513722),(2024,136349643186265),(2025,12322934004626560786446),(2027,106394622395774244099989536),(2028,74962256293718160435380270),(2029,10551929449170115698705),(2030,981886977240703003),(2032,106114214764689),(2033,10552519497145680920590),(2034,1288115261442220064),(2035,871584749912845593437014818848),(2036,83572548182049),(2037,1089975026156232870),(2038,3948017612969488891918),(2039,74962256293718160435437736),(2041,284753715345052492021656395793),(2042,8486466127797655748697),(2046,8117436682278578372756),(2048,86749577827036520011014176),(2049,1121523864994111639),(2052,127005875372078),(2054,8486466127799199137824),(2055,8486466127799199408160),(2056,1121523315305406631),(2058,1121529364297343156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dcc7ad8aad10d1 0x20fc4168111026a 0x38cc24787190f22 0x1dce20980070a0a) (w 0x1dca6abc3871e55 0x1c4aa89b51212 0x8c55a803b0826 0x16742cf80aa8827)) (q (w 0x236446388631f62 0x255449f8e33136a 0x6ae0d58fb08157 0x23a44aa89b50d16) (w 0x24523b9c90d113e 0xd941808d898c3a 0x23645c6887d026a 0x24fc463859f0b3a))) (q (q (w 0xec44f86ef0e2e 0x1aa41b24ed18046 0x104c3b98f251dca 0x3cae01d8955136a) (w 0x1dcc7958ed11219 0x3e6a3b9c03b0826 0x36247d88f5b01a6 0x1bbc38b8955136a)) (q (w 0x3140ee887c9b13 0x274176806b171a 0x16742cf8d17091e 0x236449f8e330156) (w 0x1aca719c5c7121a 0x208c422870d070e 0xfe43d283b30762 0x5bc4168f711a02)))) (q (q (q (w 0x155c48688d9107e 0x8c4638e330aa6 0xec55a87730d16 0x104e20986e10826) (w 0x22359c2e71971 0x2dec4aa47739a8a 0x2116474882d8a96 0x353222cc46f08b1)) (q (w 0x23645c6887d137a 0x24fc2ce859f121a 0x2dee09b8023118e 0x341c38683870da5) (w 0x2dec0044cb98d62 0x2dee01d8413108a 0x2dec77280ef1c19 0x104c4228009026e))) (q (q (w 0x21f40968364908b 0x23642ce859f171a 0x24194893f121a 0x104c42288c70046) (w 0x1dcc474854b0076 0xac201dc413108a 0x23da096c2e70432 0x4d4282403b8076)) (q (w 0x21bc67d8d2c8827 0x1c643c8882b0826 0x104e01188cb156a 0x246c48a8bb91fa1) (w 0x1bac01d4845921a 0x165c51d891496f7 0x327a51dc90d1236 0x227c2cc89971756))))) (q (q (q (q (w 0x28ea4cbc93f0b36 0x20f44018997088a 0x2dec44f803b0dce 0x327c09a8fd0932f) (w 0x15042a588e9138e 0x265e5bd803b132e 0x1e9455182771971 0x13fc6ca849705da)) (q (w 0x17a42cc84c317ee 0x1c64415890d122a 0x3c2213bc4670b36 0x185c13f86cd1972) (w 0x111461186430c92 0x200c247846704ee 0x24fc4a185e91056 0x246c48a8719107a))) (q (q (w 0x236433586e7121a 0x2ad401d8b7b132e 0x206c42242778046 0x23a4373883f148a) (w 0xec13b85410a96 0x17a43628bf684ef 0x24a443c88751336 0x25544da85c71f9e)) (q (w 0x1b162ad883f148a 0xee01d86e304ed 0x152c4728f450a71 0x33c444f893f0a82) (w 0x184213bc15b02f2 0x184601d865d1326 0x9dc278891111ed 0xec308800702f2)))) (q (q (q (w 0x3b9479288e884ef 0x161c47b44f18a96 0x23a407689088b0f 0x26d42c3854b09e2) (w 0x8c13b889f12aa 0x9de01d8ab50cd6 0x3c6a278c05d0c09 0x15c15c8587840a)) (q (w 0x184601d805d04ee 0x4d47eb8bc30fd1 0x56c30885050222 0x17413b850b000e) (w 0x400213bcab50076 0x18462828f25026a 0x394075858706c1 0x383401d82770012))) (q (q (w 0x9dc01d800901d6 0x3c4c0768ee484ef 0x60400443618012 0x165c56d417f82fe) (w 0x161e46388d913e6 0x5ec2c38605113d 0x12a2302c15b00ba 0xaec12582b50102)) (q (w 0x23644f9883915b6 0x227c4aa88c7136a 0x181400481770b0e 0x43a302c17f02b6) (w 0x161c44f850b03ee 0x3d1477284c30d8a 0x152c474854102b6 0x5ec011805d0b8e)))))) (q (q (q (q (q (w 0x152c47489c70012 0x9dc0bf86050a82 0x43e01d8ab50046 0x20b447b417b8dd2) (w 0x5ec67f417f91d2 0x142c055841283ef 0x5ec011817f03ee 0xec55a805d000e)) (q (w 0x7dc285861082ff 0x1740bf854b11d2 0x5ec55a803b000e 0x102c2678eea82f7) (w 0x23dc2ce890d1236 0x1f243ea84670366 0x255449f8943136a 0x324401d88e902b6))) (q (q (w 0x5ec00480ed01ca 0xec0bd83610076 0x1b94087c10f0dce 0x1a2c0d5890c82f7) (w 0x227c47b86ef0e82 0x13c4004417f91d2 0x6ac0758e088357 0x2ad4474854b02fe)) (q (w 0x5fe0bd810f0076 0x3d14180822b06cd 0x231c2cb8ae70156 0x24247805300ae) (w 0x23dc44f815b1286 0x14e011803b02f6 0x227c47b8d89118d 0x14c2ab855302f6)))) (q (q (q (w 0x14c003877280a7 0x3f42029c17f021e 0x338c7a382030e52 0x2402e86b30a16) (w 0x43c029817f0076 0x3ac7064053956a 0x1b8c01d817f00a6 0xee08786e1021e)) (q (w 0x39f2029c50d15d1 0x31d201dc03b0046 0x134c7cc40ab8bd2 0xda40138774821f) (w 0x88400186eb0dce 0x5fe2fb861482f7 0x80a015c0050055 0x2bca0d5c74d135e))) (q (q (w 0x4dc64941f78d6e 0x9de1028d628457 0xd8615d82b51135 0x16621b3cdff0979) (w 0x325a205c77500ba 0x1662209c00701ca 0x17a464344f181ca 0x161e6f386da8a17)) (q (w 0x2fa2302c9f3118d 0x8f46b846118c4e 0x38ac313860f0cbb 0x1b362b485de8d8b) (w 0x159c59484df1615 0x141c28986aa8e53 0x20b621885348ee7 0x22e445f87e718ad))))) (q (q (q (q (w 0x21e651988a2908b 0x23da44dc6f11231 0x3142472c91518ae 0x2bfc52749099b26) (w 0x141c35285c50c2a 0x25b2352cd150a6a 0x244604d8e270b2e 0x1b84372889f0372)) (q (w 0x2bfc34388c70576 0x107430387730b8a 0x1a9468a802f191a 0x1b942ec8ab11212) (w 0x2f1400447738dc2 0x141c2e28aff149e 0x139e68a853909ce 0x2e4494cd990d0d))) (q (q (w 0xbc3b987750142 0x242437286a509ce 0x2e62ec86e11562 0x2d04574869b0db5) (w 0x345437080b909cf 0x1be441740b98bb2 0x1a9648c8e2711ca 0x1a9446c81ef1dd9)) (q (w 0x1f447d846a58dc2 0x1dce0408e2711ca 0x7ac3a08c0d10d1 0x3a84557884f0fae) (w 0x22fc44088c102c6 0x2e435288a11172 0x2e637286e10b36 0x1a1c14382eb04e1)))) (q (q (q (w 0x141c2e28aff08f6 0x1c2ec81ed0276 0x239437a882e88f7 0x11ec46c891d1c4e) (w 0x1dcc37286e10b36 0x1b840dc86e50b36 0x139e37084e688f7 0x3454273847b118d)) (q (w 0x2e605c86e50bb2 0x227a23dc4c30275 0x7ac43e44e78136 0x2a0443181170d4b) (w 0x225448c844b1d42 0x166c459891511ee 0x2e446381b90dc2 0x1aa449640b98dca))) (q (q (w 0x308478885390012 0x227c3548cf48ee7 0x4447f285390a7a 0x112c3eb8a810e82) (w 0x245447b8e2711ca 0x1b842cd87730006 0x231c05c81b91a2a 0x6fc42440b98dca)) (q (w 0x29ec44f47738392 0x389c3f388e49213 0x1b842cd891511ee 0x14d420185e3091e) (w 0x1f9e05c8d090a0e 0x22e444081631089 0x141c29a84030fce 0x2e42f18d09091e))))))) (q (q (q (q (q (q (w 0x2e637286e10b36 0x3d6c505808b10a9 0x21160b7858c8fcf 0x6e40f28b3b10c5) (w 0x346c61c8488925b 0x25e449685e3091e 0x112c0b7858f0fa6 0x24b648a88f71232)) (q (w 0xb5c08b83751261 0x79445a8869109e 0x24c60dc81e703c2 0x130c49787d11089) (w 0x32b447b85350222 0x2ac40dc8c5f086a 0x16ec2cd8a6b0bc6 0x16ec370859b125a))) (q (q (w 0x2e637288c70172 0x21c22ddc2f70405 0x3e74422cfe91c82 0x3e5c733492d85ee) (w 0x23dc431844b0116 0x1b842cd8903122a 0x73446849938172 0x232a4cdc8fb132f)) (q (w 0x21c24d7c8eb039a 0x28ce7e188cd038a 0x123c2df82ed1069 0x3c3c2e88507113e) (w 0x4443a087e30a72 0x2c4c54087d71312 0x23dc46c844b039a 0x2ecc69f8903122a)))) (q (q (q (w 0x1704370859b1326 0x3eb45c449938172 0x264c481891511ee 0x231c05c86e10b36) (w 0x1bd41f440b98dca 0x225446c891d076a 0x5bc62b87d70f2e 0x317c47b89150576)) (q (w 0x17542b385651db2 0x1b8405c89030b36 0x27cc1c487ce9327 0x247443e8c5f13ba) (w 0x166c225891911b2 0x15a42b2891511ee 0x240c05c86e10ace 0x6fc44347cf9326))) (q (q (w 0x220c0dd886a910f 0x27760e288649327 0x15a42b28c5f19c9 0x2e43e789f39206) (w 0xbac488889e8f9f 0x159476c8c5f0576 0x2e437286e10baa 0x3b343eb49118f9e)) (q (w 0x2ecc589816f10ae 0x170447588fb1c5e 0x1f3c370859b1222 0x45c01188b28faf) (w 0x247443e88371136 0x45c7ad483791ee 0x15a441b89149223 0x1f5c481859b0ace))))) (q (q (q (q (w 0x1f3e3e780b90dc2 0x3b6462f82fb1639 0x1f5e2ea85690aca 0x278c239892d1db1) (w 0x1f5c2e085bf1766 0x1f3a3ebc1b90a1a 0x21f23e7c0b913e6 0xe1448e88378ada)) (q (w 0xe543238b87070e 0x262440083eb11ca 0x1f8c1d983b10f2e 0x15042e789c50fd2) (w 0x236422581cd122a 0x3b6415d891511ee 0x117c370859b0cd6 0x14342e385bf08e6))) (q (q (w 0xe163e78a770172 0x2464225849d1315 0xe14400c91511ee 0x1504370859b14ee) (w 0x1d8a1c2c7cf0172 0xd3418f8e6519ba 0x2d0436a83f3032a 0x16ec1e68b2d0b06)) (q (w 0xbc4175889f0136 0x1f5c5588ed90576 0xfec2e086e50dc2 0x1f3c2e385bf08e6) (w 0x6561c280b90a1a 0x1f3c0ca8fad1001 0x2e42a086e10b36 0x16fa05cc6e5118e)))) (q (q (q (w 0x2c1a0cac3fb07fa 0x83c66343858d72 0x11ce23988348b07 0x24ea2dfcd2f11f5) (w 0x18cc36e45c192fe 0x1f5e25985e28f9f 0x21fa400c1e70b79 0x29741fb4835822e)) (q (w 0x73457c8b12925b 0x262644d891c9277 0x23c24c5c1bf13b9 0x352c10149c5893a) (w 0x2b924eecb2d1362 0x6fc44449f38966 0x1c122e6c5cd119a 0xb2c1f248898702))) (q (q (w 0x26464c8839e9477 0x3da3ebc1ef0fad 0x39a2363c6c90d8e 0x257446946c983c6) (w 0x293e62a83ea92bb 0x236241ac83510c9 0x3f9252ec91d0dea 0x28ae44a89151456)) (q (w 0x23624c5c98b1325 0x24524c9c895037e 0x303253bc895155e 0x18cc6ba4a7b82c6) (w 0x83c4264a818dba 0x7f42714aa390b2 0x28e62618a3889c7 0x2abe45a81cd1175)))))) (q (q (q (q (q (w 0x243a572c5690bc5 0x86c79f4af3893a 0x1064112861495f3 0x122c2258af28833) (w 0x45c6c24af3891a 0x2dee66888d89677 0x14a5c4c2690011 0x72459240538a0e)) (q (w 0x241c10788ae971b 0x2f0e7d689029773 0x213a610c5411611 0x7344804c238116) (w 0x324e3198682990f 0x34ca64bc52f06c9 0x32e605c8ae900a6 0xdac68281370011))) (q (q (w 0x33460138e04998f 0x32e24cec1191339 0x33965f58ce394b2 0x33d662f8ec314d5) (w 0x23467dc2b5113d 0x310c2ef4cff8102 0x34b60f685791a0f 0x149c3e587411b09)) (q (w 0x24343d085249a5f 0x2b0c29347a19b4e 0x80c1e2832a9587 0x1a1a195c3f10682) (w 0xfc42ed8d338526 0x1aaa6a2c2f107ee 0x351472a8c97992e 0x353637186d90c66)))) (q (q (q (w 0x1b8c4948b45113d 0x1e8a6c4c6e50dc2 0x6e46c482f107da 0x294c5e486331506) (w 0x38c36c8ad314d6 0x229429387cb0e82 0x17cc6a686ab18d2 0x23a42a085790dc2)) (q (w 0x227a3d1c5670dc6 0x2dd42f04a8385d6 0x1b943718b4498d3 0x3acc6b089c8968b) (w 0x2d1444f8d6185d6 0x229429387cb0e82 0x31a40dc85db03de 0x23a43d186d90c66))) (q (q (w 0x35342bc85670a82 0xf5a3d1c6e10be6 0xfc434383230526 0x2282191c6e50656) (w 0x26647d0432b9c92 0xaec195851f0e7a 0x22946b0889f0646 0x6e42ed81ef03ce)) (q (w 0x1aac36c863318d2 0x17cc6a687a30986 0x1b8437185790ace 0x2862191cdc50dca) (w 0x2a424647a3841e 0x25e4431814b0fba 0x1f2c3e382ed0e62 0xdd43898529113e))))) (q (q (q (q (w 0x4032054c44b0236 0x22cc64b831f1e9a 0x275c2f98da70152 0x19ac36c8dc50c2e) (w 0x23dc2b388e90a82 0x1b8448a81b90dc6 0x1f7646c857910fa 0x24a250cc31f192d)) (q (w 0xdd4389889f1c76 0x369c50c88b30236 0x189c4eb82030be6 0x1a246b887430c2e) (w 0x23a43ee88d90cd6 0x1b8453586e30ace 0xc8c5e4857910fa 0xdd43bb43238dca))) (q (q (w 0x2434459820f0236 0x183c1b188d904aa 0xb9c11e82f7113e 0x1a0c15d86650406) (w 0x231c5358a5319fa 0x159c48a88e910fa 0x1b9434e86990af2 0xc8c36a86b90dc2)) (q (w 0x1a666d38f1e8647 0x1232389c2f10e85 0x34aa3a1c40d0fe6 0x369c29543238646) (w 0x1f7635b86da8eef 0xc8e48d83230ade 0x20404d820512b5 0x25e44a28cc30c06)))) (q (q (q (w 0x3b5a3f9c40d091e 0x2d1636b86830d6e 0x123430180811905 0x165c4bc8945113e) (w 0x23944c687d30496 0x231c713844b076a 0x23642068915112a 0x2d145a08617121a)) (q (w 0x246c62f86e10dca 0x23a447b83230b36 0x18c43708ab0931b 0x2636191891b131a) (w 0x245450c80a91165 0xb8410186e10be6 0x103443e854111ee 0x227a054c8e9121a))) (q (q (w 0x22540e880a90d32 0x185c31986d511b2 0x11e45908ed90d06 0x15e45298c5f10fa) (w 0x23a44c685410aea 0x246c05c83231236 0x1fcc3e940a98646 0x185c34086e114ee)) (q (w 0x2d1c47486d7121a 0x29ac62f87290d6e 0x23dc05484b10baa 0x2a6191859b1236) (w 0x2a452c857517d9 0x1f3c10140a98646 0x171234cc91b1812 0xbc423983f703ce)))))))) (q (q (q (q (q (q (q (w 0x2a436d86b70d32 0x246c371891b0646 0x229458e8d2e8d33 0x26541a086ab0986) (w 0x227c47483f30a82 0xfdc17d82eb18be 0x2ac42f986d51a9a 0x2a437086e51682)) (q (w 0x175c2ba85671236 0xc8c34c85d50af2 0x35d46d28af68647 0x1a664ef81b48bab) (w 0x1fcc20687c70a55 0x241412a878e8d57 0x1ca6439888b117a 0x30523e9c0290459))) (q (q (w 0x1b7436c856f0bb6 0x1d8473247f38d02 0x6e419588a50136 0x159c2ba8a590bc2) (w 0x2fb452c85dc8657 0x34b437386eb0656 0x1a2c3f982fb0576 0x1a64661432b8646)) (q (w 0x2dac47488a5121a 0x17740dc848f0136 0x1a6652c85df1a56 0xebc394840d13cd) (w 0x79c1f8809b114a 0x291c53585e10372 0x15042b7856711d2 0x1b141958e9b0d32)))) (q (q (q (w 0x1b9c2fb8d2d0dd6 0xcae44f83230d16 0xfcc17d81b92019 0x150430885d507e2) (w 0x1b9c2fb8d2d1ec2 0x1a6619583230d16 0x1b6c57b83451b45 0x159c34c472997d6)) (q (w 0x3d84375832b0e52 0x3d62195c3230d16 0x142411080a100ae 0xfc436d8d65145e) (w 0x1a661168daa80af 0x229447486ab1219 0x142436b861709ba 0x60c22d85990986))) (q (q (w 0x80c02b86990006 0x79c0f783ff182e 0x29642ef8d2b0bba 0x34b47b086e70dd6) (w 0xbac74d83230d16 0x2b4c27840578656 0xd94334813d08e2 0x176c2eb83410d0e)) (q (w 0x3fac1018a151c6a 0x1bac1f88d4507ee 0xbac6968f610dce 0x176c1fb41838ace) (w 0x1c4a22dc2eb1252 0x116c1168e3514d6 0x1bac02b856f0306 0xc8c3458f610dce))))) (q (q (q (q (w 0x4ea02bc32b05d6 0x294c26e85390826 0x25a45828a5919fa 0x15c313860f0446) (w 0x17dc19582eb1d36 0xc8c34586e71a5a 0x4ee52986dc80af 0x189c694868908ea)) (q (w 0xcae13086ec8307 0xad41958f331c69 0x35c40c1822d0052 0xcac79982748827) (w 0x35c42098d630562 0x31cc2ed86da8657 0xfdc0f383d70692 0x15c195826b1392))) (q (q (w 0x8b2209c3230d16 0xac415a80291ec2 0xc8c34581830826 0xac475c82b48053) (w 0x198c13286850827 0x1a2c0c1832b0052 0x2382014c0570646 0x236a0c1c44b1cc6)) (q (w 0x229a195c8ed1986 0x116e47688db1f0e 0x1a2c7b08cab0405 0x22942a0872889e3) (w 0x1f2a34cc52b0a4a 0x231c0b786991f4e 0xa5c3458f61099e 0x23a404d8da711ee)))) (q (q (q (w 0xcc46ce44f189e2 0x28bc6d680a1000e 0x80c4e48ddb0052 0x6e4278889f05d6) (w 0x3d8402b81ef03da 0x198437644f18d16 0x15bc2ed84010d0e 0x272474d83490db6)) (q (w 0x1ca4278805705d6 0x28dc191868b17d6 0x31b437644f183ce 0x1aae02b88f68d33) (w 0x1a2c02b869909e1 0x38e2278c6270646 0x183234cc1b1125e 0x15042018b0716be))) (q (q (w 0x28943e28c330a56 0x229434c87390e76 0x7b428d862709e2 0xc8c26781b903ce) (w 0x1cec3e2877689e3 0xc8c26784f10d32 0x21f2278c1b903ce 0x7b435584f10232)) (q (w 0x1b6a355c8e909e3 0x32e469547139ab2 0x1b7436d86270a12 0x14e43b0c56717da) (w 0x1aae02b86ab0ace 0x1dde27785090db5 0x1a2c02b852f01d2 0x1072074c6ab0646)))))) (q (q (q (q (q (w 0x2bac29a8bed17d6 0x23a2297c4f111d2 0x3a4278852f0ace 0x2fb43b08b0a81d3) (w 0x2faa278c0570ace 0x13c6278852f8ace 0x80c1e189c904e5 0xd941b18df7027a)) (q (w 0x9ce6558f611bb2 0x1cec5228a2b08b5 0x150480646ab836a 0x1b7463685f68ec3) (w 0x1d823f9c6271c56 0x3d843f981ef0372 0x7b407484f104e6 0x1aaa3b0c3230d16))) (q (q (w 0x17742cd86e90136 0x1b7430b8681113e 0x79c0dc87f30ec2 0x7b413988a500ae) (w 0xc8c3458f6109e2 0x3d846e980e907e2 0x3a465583230d16 0x15c175802880af)) (q (w 0x1a2c07484f104e6 0xfc2014c1ed0646 0x386c58840579baa 0xac41f883c300ae) (w 0xe941f840e98052 0x22c0da40e981d2 0x3a637280e889e3 0x7bc0f38eab13b5)))) (q (q (q (w 0x3a414b86eb0dd2 0x19dc1428bbc81d3 0x9c01546778cf2 0x1aae5a8848a8057) (w 0x15562aa85590f49 0x189c374865d1a31 0xa94521848a8cbb 0x31b42fb86108ec3)) (q (w 0x1f3c54087288fe7 0x263615d90088e53 0x279e15d82cd2011 0x26361f48e531319) (w 0x1b6a50cc11109e1 0x3bfc64c4a2b9a92 0x290e5fe8af90aea 0xa1c6688dfb19d1))) (q (q (w 0x88c64c8ef71aca 0x1d0450c83689503 0x33143b28817040a 0x3b642f147658136) (w 0xc7618e8e0c9433 0x1da2500c1371401 0x1da636e86db0c62 0x1ca569c09b0915)) (q (w 0x167c2e840738cca 0x32b431b4af98922 0x2d16089870a9683 0x2245a8cef30369) (w 0x30566a48dc496bf 0x31a600180070279 0x320e27b80d90f35 0x32e28080cb0f35))))) (q (q (q (q (w 0x12400b82331929 0x6cc15282a301a2 0xcec3a089a9036a 0x87c31582488a03) (w 0x2c841488a9e8493 0x325611d8bbc8523 0xfa2656c76f062d 0x14063cb83eb0a02)) (q (w 0x7ec1b683b107c9 0x83412682530e12 0x26a415282a3040e 0x56c0db43e58f2e) (w 0x34be2bb87d69a5b 0x174a6a2c0071b65 0x3f4a4e6c49d139a 0x70c43549df93be))) (q (q (w 0x35364e785909a93 0xda41b282211eb9 0x330c4d68c049ab3 0x35861118614980b) (w 0x2b4a6bac4cf1509 0x133c2c84d898806 0x2d262508b489b33 0xe742c882591549)) (q (w 0x10142d2898f139e 0x2a3c7f68739081e 0x112c0b1808b164a 0x36962f489129b3b) (w 0x16426d5c2e7113d 0x189c3f947d18fa2 0x159c2a0900d0fe7 0x16f459981b90af2)))) (q (q (q (w 0x294c25580a90d16 0x36ce69f8b7b14ba 0x17a446386e91229 0x185c4e987a11c4e) (w 0x1a0c267890d1b4e 0x291c23c88f71642 0x15d42a080a90b36 0x294c255856711d2)) (q (w 0x36cc69f8b7b14ba 0x11f405f81f093a7 0x12ac2f085790d0e 0x34fc5bd8a5d14a6) (w 0x1fe43a08f20817f 0x21f40e886170bfe 0x1bac46385e90af2 0x198448a8b6711ee))) (q (q (w 0x195c5bd80a914a6 0x159c4748da7017e 0x274c4868d3f14ba 0x36cc44a88d90a82) (w 0x7440ad899c948f 0x15e443e8db3112a 0x29742b388e911b2 0x1a420e8c5411a7e)) (q (w 0x14943e18a250b72 0x291c0e885990986 0x24545b385e911ee 0x369c05f86570cc2) (w 0x23a42a080a9121a 0x294c4e98db30ace 0x1fcc69f8b7b14ba 0x159c5bd80a90d16))))))) (q (q (q (q (q (q (w 0x197a05fcd3f14ba 0x9fc02281d19eae 0x200c5d086430c92 0x1fdc3f887b70f92) (w 0x1e842ff874309a6 0x24542f486830c2e 0x117c2a0866b0152 0x2c846d3890d088a)) (q (w 0x294c25580bf08e2 0x29742b388e916f6 0x58c55b45259a7e 0x243429286e711ee) (w 0x2fc22284711642 0x15040548db3112a 0x294c255856711d2 0x2fe69f8b7b14ba))) (q (q (w 0x1634238ce27118d 0x49c29587c3139e 0x9bc1548a2b1166 0x1ba468f82870406) (w 0x166c57f84731926 0x133c05f85dd17d6 0x29745bd80a911ee 0x2fc36d42879a7e)) (q (w 0x1ba4463452594ba 0x100428985248b73 0x24342068459050e 0x2fc2ee8d1517d6) (w 0x34fc52e8b7b11d2 0x231c6518524850f 0x14ac3e18a250dd2 0x2a447b84cf024e)))) (q (q (q (w 0x116669f8a5d16f6 0xd1468f826d02c9 0x1b0457f847308de 0x22cc29285130802) (w 0x103468a828708b2 0x1a2c2ee8beb121a 0x2dec05f8d3f0152 0x2962143c8e914ba)) (q (w 0x34fc2ee828717da 0xa1e52e8b7b017e 0x17741438bed18bd 0x29745bd80bf1a7e) (w 0x133c5a68914850f 0x185c3188a5911ee 0x24342cd88e91562 0x34fc05485dd17d6))) (q (q (w 0xa1c52e8b7b017e 0x2fc36e8a5c850f 0x11be152889e88b3 0x22ca292c6e711ed) (w 0x14ac088812706d2 0x81437388f7099e 0x1ecc3e28a450c06 0x189c486840d1986)) (q (w 0x2a404084590c2e 0xa1c24788e914ba 0x2dfa22ccd3f16f6 0x14ac3e18649944a) (w 0x2dec0548127061e 0x1d0e05f8d3f14ba 0x368c3d0cd8d0405 0x1ba45f586db0d76))))) (q (q (q (q (w 0x1a2c3a188b30f9e 0x2fc22c828714d6 0x23dc26786e9118e 0x2dec05488e90dce) (w 0x243222ccd3f14ba 0x297422c840d17d6 0x11665bd88e9017e 0x100c2068c411219)) (q (w 0x1d0e4748a5d16f6 0x17fc3fb87b71c6d 0x24342f486dd0c2e 0x123c05f874316f2) (w 0xa1c25b88630962 0x2dec054868b0bee 0x116448a8d3f14ba 0x350c5c486ec850f))) (q (q (w 0x87444f82b719fe 0x218c054868b0102 0x1a0427084dd096e 0x34fc53585090dae) (w 0x2dec05f8a5d050e 0x1044104825a88b3 0x12413f80d70672 0x1a5c2ff86011532)) (q (w 0x164463a86430d22 0x273c4018a25148a 0x112c2f487b10f66 0x82422c84888413) (w 0x2434247863d0896 0x185c26e88f70986 0x2fb458585090dae 0x34fc5bd8a6b0152)))) (q (q (q (w 0x82605f8a5d050e 0x34fc5bd84b71871 0xe7c1898a8888b3 0x16442228d1f0496) (w 0x263c4e784070822 0x25840b78739162e 0x245437488c708b2 0x142447b8ae30412)) (q (w 0x243458584c309ba 0x2fc14380a917da 0x12dc431848f14ba 0x34fc5bd8a6b09e6) (w 0x278427840a98372 0x2fac05442098116 0x2a65bd8a5d017e 0x2a45e58beb00a5))) (q (q (w 0x34fc1438bed14d6 0x14e5bd8a5d017e 0x2fb40298ce50bb9 0x2dec52e80bf050e) (w 0xc3c46040539a7e 0x2fe15c889e8153 0xa1e107830f1031 0x2b0a22ccc5510f1)) (q (w 0x17c23e44f3861e 0x7147a4474380aa 0x149c68884888f63 0x103c20287c512f2) (w 0x6d4104873b0e7a 0x46410447b38116 0x1f0e6af86d68413 0x822143c5e9050d)))))) (q (q (q (q (q (w 0x1f444b047f1881a 0x123c24447d182de 0x1cf42cd89790bba 0x1fce22581b31fda) (w 0x22e23fbc4cf0a55 0x393a28fc51f0d32 0x15d431b469986ee 0x21e63e4852a9033)) (q (w 0x1edc0db85230919 0x26761658b348a47 0x20f20c1c1830911 0x358c05049d3994a) (w 0x21224f0ca070432 0x12142954a0789e2 0x2db2242c591036e 0x300c36e4a47837a))) (q (q (w 0x29844204a5d86d2 0x35ac62f8f8494c3 0x2ade02989549533 0x3612561c62b0d11) (w 0x1f4c1584ae38e6e 0x251442047d3856a 0x3bc1974b4d8c02 0x267637c899c96cf)) (q (w 0x1c1a2bbc57713e5 0x8e45b24707866e 0x2a660f08a9893e7 0x1b425b2c3511da5) (w 0x2342804b7b86fa 0x29862258a609743 0x300e1e583c90405 0x20324fac9f51f45)))) (q (q (q (w 0x203645388ad099e 0x79c4268b6f10fd 0x1e6a5b7c1b903de 0x2c4c06a84f5008e) (w 0x443ea8f71189e 0x2b1c4aa89b50366 0x2c5449f842702c2 0x441288a1c884f)) (q (w 0x2b1c0d9839d008a 0x20f44c78955136a 0x150c2a487a498ab 0x6c473681489927) (w 0x328e26c80d5019e 0x32963c8882b1559 0x30ca4e6c6f71399 0x1f062a685d30f82))) (q (q (w 0x672672c40d15b9 0x12c452c4cff88ee 0xb3c16988889a7f 0x14a167c3e907ce) (w 0x1b1c3014a7394e6 0xd941b18111040a 0x2bd42b38ce28d8f 0x3cdc2258b389a87)) (q (w 0x20a26c6c85d121e 0x6fc4474829837e 0x379e4c480229b67 0x232a6fdc0531079) (w 0x6fc4684887910e 0xddc45a4e05911a 0x8144d34e09918a 0x235c0df88929c67))))) (q (q (q (q (w 0x23c40b788c09c6f 0x38ee1498a969c73 0x2b9a577caef0ddd 0xb2c1504e41861e) (w 0x211c1be88608543 0x398e1738c7c9c93 0x7fc732c43f0c6d 0x7ea733ca350db2)) (q (w 0x3b740d94e698762 0x48c1b683730766 0x282c59a88390e82 0x39b61ed80530dde) (w 0x3ac41cd83b10e09 0x3a0c6f14eab835a 0x299c7558ac712b2 0xf6c02986ef0e2e))) (q (q (w 0x3aae04880971bc7 0xfac73683b306e6 0x14c38c879107d2 0x2a5425c4e6d87b6) (w 0x54c2208a4a8973 0x2d40a9444182a2 0x2244ff40b582aa 0x2a5666a89029497)) (q (w 0x11cc0388d450339 0x26f40a785730012 0x35164918ed8833b 0x365275cc6e3192d) (w 0x25042e9848f018e 0x339447440c78a82 0xd2406386da9283 0x14c14482190406)))) (q (q (q (w 0x2502063c38f07a6 0x14c2a0890d0ace 0x240c0ec80c69283 0x67443e8bd71282) (w 0x31241a3838f07a6 0x4441a486db1b62 0x864101834106ca 0x2d32063c8d90512)) (q (w 0x9ac48d89150bd2 0x14c06388c70dca 0x312430b8205121a 0x31e14482190406) (w 0x2409b878f11d1 0x1fe43a08bf2833b 0x3ae448d85e90c02 0x67413689150be6))) (q (q (w 0x231c44a814f10fa 0x31c6ea83cd07ee 0xd9436d86170222 0x80c1a083491892) (w 0x24341d782050432 0x13c2063c2890496 0x218c0dc8787136a 0xf447f083f70732)) (q (w 0xc041d088c707ae 0x80c1b483630222 0x92c14480c713ca 0x3a1409e40c7875e) (w 0x2f0c505419d8ace 0xf461d183f084db 0x28a1e9c6dd048a 0x80c6078ddb1bea))))))))) (q (q (q (q (q (q (q (q (w 0x2fc21e9c31b07a6 0x4f4374853102fe 0x32ac6fa8b71029e 0xc9c1018c0f1bb6) (w 0x9c1af831b064a 0x67413647f987a6 0xc6c3878c450372 0x1fe47b080810222)) (q (w 0xc9c192802707a6 0x311c1228d62804f 0x9b61af831b064e 0x204433c8f371999) (w 0x346430b81b50e7a 0x3bdc80a82bb1232 0x259402980810222 0x10fc7c043d3813a))) (q (q (w 0xc9c623863707fa 0x217c15847f98636 0x9b41e987f91283 0x9a41af831b064e) (w 0x4b44a04027804e 0x355470143d38636 0x2a042b386db1e82 0xc6c19382030ff2)) (q (w 0x9b41af826907a6 0xae2013c09d004e 0x14c664426d874e 0x28cc6fa83f69283) (w 0x23e2540c1b9108a 0x2a044a049f993f2 0x2d360888f5d0262 0xd7c5a6826d113d)))) (q (q (q (w 0xfc25a6cf5d1b5a 0xe863a682af0742 0x237447589fb1ae9 0xf1c0368d1711fe) (w 0x2f5e19383f11786 0x30dc39c85410c91 0x215c2678089036a 0x23fc46e887111d6)) (q (w 0x30b47f9885c8c93 0x1bdc43b88f111c6 0x37d4324806d1236 0x444180889f17ae) (w 0x4e419382730dd6 0x2d341d081311502 0xc6c1af8f5d1b5a 0x21f459f88628743))) (q (q (w 0x1ba40bf46499232 0x9cc1e88b770ff2 0x4e4098835f064e 0x3c520bfcf5d005e) (w 0x9ce62f8b3303ca 0x1fa1e8c40d0fed 0x4342de827308ee 0x7f431a81b91316)) (q (w 0x35b444f87f91282 0x311c13686150752 0xd7c088831b064a 0xe8401781311b5a) (w 0xc9c2fb8f5d02fe 0x33d42de410d8dd2 0x227c4a081b91316 0xc9c623863104da))))) (q (q (q (q (w 0x36b41af81110636 0x4347ae817f0262 0x9a41e9410d8742 0x2f942b9813c82ff) (w 0x56425b8eb484db 0x6e44c585cd0bca 0x14c17980c08743 0x23cc66088ee8183)) (q (w 0x2244660888c85e7 0x23b2179c2f302c6 0x2894179888b02c6 0xe840298dfb158e) (w 0x1ab47a08f530182 0xc08883010db6 0x311c31982030dd2 0xc6c80a8937113e))) (q (q (w 0xd7c086817f064e 0x173466440c18dd6 0xc940608c45033a 0x227c02980030222) (w 0x4340bf9015126e 0x30618d835f064e 0xffc3e689651991 0x44436d819d04da)) (q (w 0x380a179c0530006 0x1bc1798f410a2e 0x227c1d48d6d0182 0x405431989370406) (w 0xc6c1928327188e 0x1be1af810d02fe 0xae2060c7c91f7d 0x9c086826906be)))) (q (q (q (w 0x14242774027821a 0x9e013889e82ff 0x1ac13683670bc9 0x5e462f81a100e2) (w 0x15e47ba42f38006 0x91c179898b1d0a 0x177a1d0c1b90c6a 0x262c74285791e82)) (q (w 0xe843fc862d05e6 0xc6c1928327188e 0x6e41f9806f021a 0x41c0a68f8085e7) (w 0x25940bc806b0336 0xfcc1798a810b9a 0x3322083c10d0372 0x41c01381111786))) (q (q (w 0x31140ce414d80de 0x246416588d885e7 0x11de08889408743 0x37d409e836715e9) (w 0x3d04037892507e2 0xbcc36d8e0307fe 0xc6c0868003029a 0x9a037c327064a)) (q (w 0x9e037810708ee 0x1b6a037cc2f0eed 0xe8c0134107833a 0x3cdc66688fc804f) (w 0x53608c8870821b 0x38541b48e111df1 0x9c18d83270406 0x3cdc4c381b4833b)))))) (q (q (q (q (q (w 0x227a179ca5f0102 0x1adc6e2436785be 0x3a7c14844778f9a 0x18d6250848a8a2f) (w 0x30223bbc08b1099 0x1fde18f86b9192e 0x7bc448c2e907ed 0x2834535857e91e7)) (q (w 0x37145f58a9f0a1e 0x376c10c8dd891ff 0x3bf249bc36906ca 0x27fa4c3c2030432) (w 0x395244cc8fd1132 0xfcc1fb8feb051a 0x218a506c36315ae 0x356a540c59716be))) (q (q (w 0x221259fc0230ace 0x221642488651fb6 0x30245fc8d2106c5 0x27941f9431f863e) (w 0x2d346bc83f6969b 0x26d47b7888497af 0x8a442c2a50ec6 0x58477d4bf187aa)) (q (w 0x30de0348798985b 0x10cc6088b770ff1 0x904623443387e2 0xe8c1e1820306c6) (w 0x1fe63728bf1078a 0x1bc09e8d7317fd 0xaa43758e0b1c02 0xf0c1f8831f0d76)))) (q (q (q (w 0x36c411082230406 0x24dc01383630432 0x2c3a608c9251bb6 0x9c1b44b0f8c16) (w 0x3f2c1b1402786c6 0x80c1f8831b0576 0x173a64bccab1ba6 0x18cc3444cc18a96)) (q (w 0x3486045886099eb 0xfba6aac2cb1f5d 0x6f44284d5b85ea 0x2fba3b9c7731106) (w 0xa40294bef87fe 0x356e0f48d5a8053 0x394a115c0050455 0xbe41244d6d8df2))) (q (q (w 0x33de37b8cf68493 0x355a01dc6f30075 0x1c3c50646f38dea 0x28362b68bbe8deb) (w 0x1fc249dc6fb1275 0x2fac39447f18386 0x3a607480528e53 0x170a5dfcf3900a5)) (q (w 0x1be44c645c38232 0x12e61fe84b88df3 0x1752337c6fb0cdd 0x226c27245d59ec2) (w 0x1bee0de8d9c89cb 0xfa2442cb1d1109 0xea1f4c3db00a6 0x374c029403b8d86))))) (q (q (q (q (w 0xa3e378828e9137 0x4052378c05311a9 0x6ec2e148d58402 0x263637b8e868b87) (w 0x3cc225cc3ff0971 0xb8c4f04d5780a6 0x139636184e493c3 0x284a6b9c6271825)) (q (w 0x11de6948a9f08ee 0x14d2509c2bb1d49 0x79c2ef469f8d3e 0x1c743b582da9b3b) (w 0x3dbc0b08a8c8ed7 0x26526e9c1b90136 0x227c1d78dd3175a 0x262451b8bf11a4e))) (q (q (w 0x1b8c48d4bad8046 0x30b415d83f09ba7 0xfcc0dc81ef10c6 0x227c4638597175a) (w 0x16c420085b5112a 0x16c63758bf10b66 0x29645ce8e3b1391 0x8c4c485b105d6)) (q (w 0x7bc80745b197e2 0x16c25d6c1b903da 0x2dd458245b18dce 0x349c2d88bcb0bc2) (w 0x262437386e30bee 0xfc25bacbf10046 0x258c4ed4df58526 0x165c1ce4e038576)))) (q (q (q (w 0xfc477b83af113e 0x1cf44c789991c06 0x22c7b781610e72 0x79c0f7889510c6) (w 0x231c3358b750372 0x262437389150dd6 0x2eb25bacbf10046 0x34ac2ef83fd16d6)) (q (w 0x123c3f8887c87fb 0x2f242f088e90ae2 0x79c25445719796 0x12dc4314b6b8372) (w 0x15c62f085711793 0x157c3358e0319f9 0x28dc5d685650c72 0x5840d9873d1332))) (q (q (w 0x6e446381e7112a 0x15c40f788630116 0x26245ba890d07fa 0x2fc4011891d0b62) (w 0x33f45f7891499fb 0x28dc52885650c72 0x24342b881e7175a 0x262448e8b7507fa)) (q (w 0x1bac5f880230b62 0x26241788df487fb 0x301c0d745658046 0x23a448a808b0232) (w 0x23dc43e889510c6 0x7bc0f381ed0372 0x8c4c482f10aca 0x29422b2c3fd17e2))))))) (q (q (q (q (q (q (w 0x1fcc2ed85651c0e 0x218c48a81630116 0x6e41fe88f7112a 0xbc45f881ef03ce) (w 0x23a22b2c0231312 0x247443e88950b86 0x26c56a889e8ae3 0x18246b245b18102)) (q (w 0x231c3e884450caa 0x2428c82670986 0x2f9c5358a010212 0x176c2ec85b10ae2) (w 0x246c35f86870dd2 0x1b843318cf30d0a 0x6e410082f10aca 0x26245f881e703da))) (q (q (w 0x4261fe802311ee 0x99e2d285a30f31 0x16340c984cb186d 0xcc00e840904ce) (w 0x26ac0fd83130e12 0x24f446382c504a6 0x9e443e889510c6 0x1cec47b89ff0e66)) (q (w 0x1ce44e7898f0e6a 0x9f474a4409836a 0x64c265868f00d2 0x2a2424441938b1a) (w 0x1b1c24784070822 0x166c2d285a30bba 0x3ab44d583130326 0x218c49e88c7121a)))) (q (q (q (w 0x294448e887d112a 0x193415a80a10082 0x227c6d48ef70cc2 0x1cb452289790812) (w 0x1cf439a898f139e 0x4e40da87390e76 0x27941b282050222 0x6e41f883af0682)) (q (w 0xff447b81ef03da 0x79c51b82030666 0x8c4c4810917e2 0xd413381fa8327) (w 0x63405880af0936 0x126c0078b4a831b 0x18403180b1015e 0x240c6858f088a))) (q (q (w 0xda418081391356 0x2664152820506c6 0x9344c789cf0e42 0x25b439c873d0496) (w 0x218c49e88c716d6 0x7b40dc887d112a 0xccc1fe818711ee 0x79c51b8203063a)) (q (w 0x28c44f82bb0212 0x7bc011898905d6 0x64c37640a397e2 0x28e34583fd0146) (w 0x14445c08c97113d 0x10437e8411121a 0x14fc09c81370012 0x16444e184c309aa))))) (q (q (q (q (w 0x168c4e7849b0806 0x1ce459c8a8f0b4a 0x58c63f844b1fda 0x1ba444a8863122a) (w 0x7bc0f381b90146 0x8c47b898917e2 0xee446340a387fa 0x2b40fd818f0dca)) (q (w 0x328c1c581470706 0x1eec3de8113019e 0x126c2c883f904ce 0x150439a89cf0e5a) (w 0x1cec59c85a50b46 0x112c7f687f30e72 0x218c48a816318fe 0x1b8448e887d112a))) (q (q (w 0x7b40dc80a31236 0x23dc5f881ef03ce 0x13a051c51b07fa 0x231c552806504b2) (w 0x126c23f840f122a 0x31ac37086e5092a 0x2d8448d87390f66 0x58c63f85510232)) (q (w 0x21f444a88e90ae2 0x218c04580a3123a 0x7b40dc83fd11ee 0x13e5f881ef03ce) (w 0x6d2051c1830655 0x14e43a080ad8222 0x227c16689fe815f 0x46443740cf8222)))) (q (q (q (w 0x51e5ea89888213 0xfd20c1c04f0136 0x8a0c3c2dd145e 0x337c2c741838306) (w 0x2dcc1008994831b 0x99e027819393c6 0x4441028715036d 0xaec0c18b4d06ca)) (q (w 0xd045ea804f07ee 0x231c713820307e6 0x99c027897f177e 0x80a011c3fd0046) (w 0x25fc5f880231912 0x8e6f38267009e 0x21544788fd311d9 0x389c7ee404f91b6))) (q (q (w 0x218c25087f08307 0x240c49281ef10fa 0x2d32133c6f70046 0xfcc4ca83491a46) (w 0x8c2fc82670e1e 0x1e7c3b142678316 0x2d3444f8205054a 0x231c4ca82bb13da)) (q (w 0x8c38783f307ee 0x151c0a4427d8316 0x3cc3bf8799071a 0x1a465f871b03f6) (w 0x2a0444f406780ce 0x18bc10f8f6d19da 0xccc1018e1b1486 0x2cc058803500ce)))))) (q (q (q (q (q (w 0x1cb4390840f080a 0x279c39d873d0412 0x218c08c81b50942 0x21f413e81b903de) (w 0xd3c481890d124a 0x1bdc01186c307b6 0x227a13ec2670a36 0x37bc0a4432b8432)) (q (w 0xe6c18383350e16 0x3d408c8161076e 0x2e04102846e81eb 0x19c07a88c7004e) (w 0x2c401a806900ca 0x1cb439089990166 0x1cf42078405131e 0x6d410487390e76))) (q (q (w 0x218c08c84a113ce 0x243449281ef10fa 0x9f453981b91206 0x1b0c1ed834f04ce) (w 0x14f201ac6f70046 0x8142b38c11019e 0x2c3a032c023004e 0x1b740328067886a)) (q (w 0x29c0f988e90ace 0x19601180270372 0x1960328d771785 0x19401189251785) (w 0x33e34d8bfa80cb 0x18457a8595171d 0xaa41568d511812 0x227c4df80630446)))) (q (q (q (w 0xfc415d82a50162 0xd8c1028241019e 0x4e45b486a30012 0x100c29e8535026e) (w 0x2c5c3908999088a 0x1cf436d86dd0c92 0x2dac2b381610942 0x7bc4748863118e)) (q (w 0x6e40328bc3124a 0x18601a818b0046 0x23a44ca85671f15 0x8c1f9870f1206) (w 0x1bdc0c5803500c2 0x240c0f78c38806b 0xd246d884e680c3 0xfcc4ca8063969a))) (q (q (w 0x19637b802300c2 0xd403280610e1d 0xd60c580230dee 0x6e459e8b230365) (w 0x1860f7885d0116 0x225201ac0351231 0x8f41018bc31912 0x19601a83f714e6)) (q (w 0x19401a81e71129 0x26b429440659786 0x24340468da71fa6 0x2464058c86311d2) (w 0x15042b386a11606 0x352c49686d9113e 0xda40888363048a 0x35940f386f507ee))))) (q (q (q (q (w 0x2f0c01a88951912 0x1960118065004e 0x32240328a730405 0xd45e1889503ce) (w 0xa340318202806b 0x269c01183f307ee 0x8141a48db1113e 0xfcc1468203169a)) (q (w 0xd401183f70576 0x1504672890c80c7 0x1b643508b0311d2 0x4445bb8363048a) (w 0x159c1fb823d06d2 0xd40118063125a 0x196565885280c7 0x222c42c8a09148d))) (q (q (w 0x6e401a806519ca 0x159c2a081e703de 0x348a032c0630046 0xd941b48ef90d3a) (w 0x19601180650222 0x2ffc31b831f12ad 0x8c36e8d530876 0x18dc3718d14819f)) (q (w 0x8c36e831f12ae 0x7bc0f380cf0bba 0x2d0a067c06500c6 0x26d44a281111a9e) (w 0x25544208365040a 0xd451a83451456 0x8c36e86170db6 0x18c0f381b9019e)))) (q (q (q (w 0x3a2459f406580ca 0x79c0dc8e8d019f 0x218c0dc808b16da 0xd403181ef00ca) (w 0x6e401a80ce80cb 0x277c27840cf80c6 0x22c0678e3d116e 0x2494032884f117a)) (q (w 0x18c0f781b90046 0x1d0427840659232 0x44430b8cc5102e 0x159c59f86dd13ce) (w 0x18c0dc80350046 0x184a067c91900ca 0x221430b820514ba 0x3b0444f82cd0eca))) (q (q (w 0x249401a80cf0116 0x79c0f781b90046 0x2464250806500c6 0x194c3ba4065918e) (w 0x218a067ccd10c2a 0x19603181ef00ca 0x311207acd7700c5 0x1b6436e8c010dca)) (q (w 0x82601180270446 0x26d44078cc500c1 0xd415287630eb6 0x185c07a820503ce) (w 0x88c44f809b0412 0x7bc0118065004e 0x87c02b82bb00c6 0x1860118065004e)))))))) (q (q (q (q (q (q (w 0x1940118c110865 0x1b94588406380c2 0x9c03080630786 0x3b84030c02300ca) (w 0xbc0674063806a 0x32640138c8d1b5a 0x19601182231c1e 0x1d345028e671455)) (q (w 0x18c03286e11a3a 0xd8c1b480e7004e 0x399436c40cf8046 0x28d461883451456) (w 0x9c1b1806300ca 0x336c1f840f58046 0x9c6d680cf0e9a 0x18c03280f5063e))) (q (q (w 0xda407380090046 0x1ebc05140cf86c6 0x240c40a849d0fc6 0xd940048919026e) (w 0x37c434e86e31a2e 0xd240dc89871622 0xab41f883f700ae 0x348c11082190102)) (q (w 0x18c0308065019e 0x28bc1f840f58046 0x8c18f820305ba 0x18c03280cf0432) (w 0x2b2c43140f581ea 0xfc408881b905d2 0x3be41a4836507e6 0x348c01a80f51622)))) (q (q (q (w 0x18c067802300ca 0x8260dc8dca81eb 0x230c45b87c11171 0x38344de87e710d2) (w 0x82479b81b90222 0x1b9c77c836507e6 0xd241f882e9006a 0x3d437086e9146a)) (q (w 0x18403280cf1a46 0x88400480630046 0x3f4a032c063019e 0x2d046e440cf954e) (w 0x28d40ff8a0b0222 0x2ce207ac0350046 0x1b8c4758e2f02de 0x237407a86e111f6))) (q (q (w 0x23e4666808b019e 0xd447e88571176 0x1b8c07a420980c2 0x21ca133c08b043f) (w 0x28d45968a0b0232 0x9f646f80350046 0x99c48680cf11d1 0x23a2133c08b006a)) (q (w 0x25e413e83079986 0xd407a88411f6e 0x28a13ec2091e6e 0x1c4c648431f954e) (w 0x13c467b81110a82 0x1ee43d787410fc6 0x112c47b43838046 0xe0c66a838b922a))))) (q (q (q (q (w 0x99c13e86e1063e 0x82479b80650006 0x3632133c08b006a 0x9f44788e390dc2) (w 0x9f6133808b0412 0x87c483897b11c5 0x3cdc045826704fa 0x87e43180350412)) (q (w 0x335445f844b1171 0x3d41c186e10dc6 0x19400180cf116e 0x22f446080350412) (w 0x3d610f884f0116 0x2c4444c81111b99 0x227c600806d0136 0x348c1028061006a))) (q (q (w 0x82601180f5004e 0x1b7430b87e51205 0x1bac0f98d17029e 0x80c02b8df30576) (w 0x246449b8ddb0432 0x1c3c032820904d2 0x8c07a802700c2 0x1843fc843281eb)) (q (w 0xba402b42098046 0x8c01382090432 0xd240d5420981ea 0x27469182190357) (w 0x8c17483f100ca 0x98c1eb421f81ea 0x78c10f89e5055e 0xba404e83f107ee)))) (q (q (q (w 0x3b8410480f500ca 0x6aa07ac061006a 0x348c56c82ad047a 0x15b446e41ab8006) (w 0x23e404680cf108a 0x24b403688fd10ae 0x2d343a68203113e 0xfdc14681ab0dea)) (q (w 0x8c07a81b907e6 0x1b60328061006a 0x21c447587eb1989 0xbcc47e88bb10ae) (w 0x9b4028847d0b36 0x192c32886e714be 0x29e430b86150bee 0x28ac36c81b9029e))) (q (q (w 0x281472a83f3097e 0xb744f682e90e9a 0x18c77b8a690576 0xd8c01383690222) (w 0xc03080350046 0x1460368065000e 0x1b402882231dc1 0x285201ac03500c2)) (q (w 0xa5c60c8e5f0576 0x9c10286e91bee 0xd94088870f0372 0x8c01a8cab033a) (w 0xd46ef89c880a3 0x227a030c023004e 0x35ca028c06100a2 0x1b842ea80639e5e)))))) (q (q (w 0x19601183f1006a 0x165c5188b550e65 0x231c04d8065122a 0xfc41d7829700a2) (w 0x1b610283f70372 0x2fac7ca8a791b7d 0x8c1b281651ce2 0xd417882f70406)) (w 0x19f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(14,127242025229758921382625287),(15,114910240563337),(17,16644579511),(19,136901748514982),(20,1121528813467213953),(21,1089990971020664967),(26,16107708599),(29,1035928528602734689),(39,827016490278295077665666449422),(40,12953542839),(41,1572993),(43,106115422879912),(48,106115422937263),(49,1121528813870096560),(50,1058452027586511022),(51,131957033328807),(54,869295345208975407),(55,1121529362753675410),(57,72845898136035275971076235),(62,774704907479539853),(67,82209907429036953385967623),(81,100953940049995807582715918),(82,117659959230615),(84,8855274888140710928435),(85,13355960682153648021546),(86,157240296472590),(87,15975853263563576836110),(88,69521130482885199887982614),(90,7969682573058819367055),(91,1080969473349263407),(92,133605495619799),(95,93469629595694),(96,129665780637790831972638742),(99,5050889500855834488341278529536134),(101,28110329535413350150782982),(103,8633945521841413431470),(109,127242468005662085500534803),(111,8117414157133615882380),(116,9187491961439597633665),(123,5679292589441038684265956960772106),(127,64383048328715367900954771),(131,9187577550721627865222),(132,981868287690989591),(133,604178819176496170611382616210),(134,131956428898385),(135,34759827421229969580310534),(149,118477903405421912725274630),(150,1085468127255675049),(153,968358042658816138),(157,136904768757964),(159,968382784086392978),(160,7464226349789387355817909219360840),(161,534854781217969164310497345670),(163,1116998821198438446),(166,1008889885857865751),(185,27202970889757340920266758),(189,120408805597319),(191,1103514964244193426),(193,981886983817371675),(194,119857237680263),(195,869290946961080462),(196,2810167),(198,3394610781114079592462),(201,132504104575136),(202,123160135155913),(203,7084387477404552478753),(204,8154433764212744593544),(206,1121499123834839212),(215,32342123342418309883805710),(232,33853944681715447718035462),(233,72541305245646266477281368),(234,1288077326143430681),(250,4543774792309250173201555955736712),(251,1121529912979284181),(252,911232676960712175905661231149),(253,222104838832168),(270,9664061455),(277,1035948325248360595),(282,891425031574052344718489616454),(292,8892371075658583056529),(301,17531121683048928624328710),(313,1121520015696437393),(315,96768768434215),(323,2353044272575195376354240345006122),(327,544997684231733304),(328,1121528813870252205),(330,71333560143779537324466315),(336,11142342363015744405542),(341,58337570675922776699854991),(345,792729752825872427),(359,960738189273935717818408632337),(364,33851841631294956146851856),(382,108203325485551235583762519),(387,1504319930198786062),(398,118209782390931),(399,70730646931632088215584782),(401,136905372737650),(405,100616656707630),(432,8855202846491604951089),(435,97318390079534),(450,9187573055923462799541),(453,15705260107),(464,131954280636463),(479,2250764014361208225820),(488,12618090917005437362198),(489,72844680538322124993282214),(490,16644833409),(498,8782600290678451883182326737420302),(500,1441187618913386528),(508,220457719136328),(517,38884381549102805915778324874065657998),(521,8597218666330316988586),(524,1040455773166362759),(531,38689205310399630700445725),(539,534855082932946762949941444752),(540,1094495120404390089),(544,8154379702874804502676),(556,1116998272919207993),(557,886434589406704404525478527023),(567,1360182748199043086),(568,119859250954267),(569,132505983885488),(571,75264598474126657527873681),(573,7969961813828170825811),(578,856757880895007686586844528662),(588,34155512103393492074070031),(593,316949224269467305101740408864),(595,15717659162145441464860687),(596,1288131758478589966),(598,8302003221998886633617),(602,132505379938449),(604,1080982672120619165),(605,123159598211216),(608,708171223601909577270332014624),(625,1085496168560328873),(626,1080990362527006776),(627,1425423),(629,74962293200719306162569384),(632,157232310435857),(633,284752808613771781502900035606),(640,130870942632526845019684878),(642,73148498570861897797746822),(645,35063092001903540909523014),(648,1085496168560468137),(651,9187573055923462873261),(655,10552519497145680920598),(657,129667846083137943130816526),(658,1925210),(663,1121528813870391511),(669,968382781602865235),(682,1837521980254421017),(686,36271058496239748084465688),(689,118211795427475),(697,136903761952921),(699,123708548259985),(701,14631010331),(702,1117015867454570701),(704,614090803336724207551904940176),(705,4722830383870988599310),(707,75264561576132710787383496),(715,128655343083563),(723,1837521980522823709),(724,15975704552955713871886),(731,121510733349021),(732,1925178),(733,1085473625149415596),(734,1121520016233332893),(735,70730425165314363635752986),(736,132504104468637),(742,123158188490785),(770,102265050898493),(776,9187564043226314383574),(782,11585037213481465954351),(785,1585333595798052896),(794,1504264402646474766),(804,1080947483116912666),(807,15906463915),(814,1121528813870080169),(823,36574175444400737622622240),(825,1085491220019650705),(827,500916914189722934589693033385873897816104),(844,11437526309087952166950),(847,9039999095636198351046),(849,134704335896755),(850,123705863839768),(853,12323397936960361390094),(857,1085468127255666827),(858,112443752355270242096021554),(866,75264524655623515695136942),(868,869298093920854161),(869,316949224232501746713751838752),(870,1013430876867133593),(872,576527280542253112),(879,136904768684149),(887,3539072),(888,73148646198845033249505318),(889,11806461178465904492561),(892,96722588789153246367678496),(893,32342123373958902451511313),(894,213856219643910),(895,34758831188952051322503190),(896,216055242899462),(897,218254266155014),(898,213308745809960),(899,34456636623030742931537938),(900,222652312666118),(901,224851335921670),(902,224853617901608),(904,1508763056686546982),(907,3547451),(908,3383424),(909,216057524879400),(910,218256548134952),(913,220455571390504),(916,75264561580628611954041006),(919,3514649),(920,3547417),(921,1734183115005916004366),(922,3416349),(923,3383583),(927,106114483167377),(928,3547423),(929,8707854109071897878667),(930,7504788693721075031186426613301288),(931,3186983),(932,32038674276311596202786826),(933,218258695880776),(934,106114953126063),(935,3318091),(938,3318109),(944,827035228702344553834146553870),(948,1121528812863643852),(949,33852284366665173325643792),(950,3186995),(953,105563586428961),(954,8633913992245169733770),(955,100065222246415),(958,3547447),(960,576493741612089370),(964,13872496542762679066649),(967,3210003717241516040217),(969,3088705),(970,2892097),(971,3547457),(972,222656742391880),(973,3099395317538511470598),(974,576514084523163665),(976,8892389088408227872910),(977,31131869222130632009891854),(978,224306009833544),(981,4722776358269995270214),(984,1288077326546231321),(986,360328654267564046),(987,3514703),(989,34457559077345613054541842),(993,9187577553474769576146),(994,3449175),(996,3514711),(998,1121528812594897041),(999,136905372663977),(1001,8486322025807343861928),(1002,3514715),(1003,1013428676904624273),(1005,3431499767861029175324),(1006,136905506881749),(1008,4722848424660730306640),(1011,8043429004856409718806),(1018,11585073225236054728730),(1019,9187573047676252905653),(1024,1121520016233603229),(1025,3416427),(1026,3481963),(1030,856725237389530740534217719834),(1032,3481969),(1033,1558304301049856059),(1034,1585329197751697440),(1036,75264487757631218826027176),(1037,3449203),(1042,132506721984685),(1044,11806492703664504242205),(1046,972895731106586825),(1047,2842752),(1049,576519582350270546),(1050,819740904289173527),(1051,136903762042904),(1052,576496490458251296),(1053,96718788228417968880746513),(1054,3408000),(1055,3440768),(1056,3473536),(1057,4722884453457749278807),(1058,123155504037921),(1061,864786795631353905),(1071,1085466478122492072),(1078,117657945169943),(1084,1932092074401251350),(1091,981890282352754721),(1092,14315218372491477352488),(1096,106114617442449),(1101,851283145454321793),(1102,9150639005139001606187),(1106,117659959230487),(1130,1121529364297343149),(1138,1558374128561127450),(1139,9150593984536695742522),(1145,123708011569297),(1151,9187564043225508741272),(1156,869288196302815278),(1160,4722776342875020197913),(1167,183623408468015),(1168,12322934004627232448586),(1169,14832836817),(1170,136904298733721),(1171,2941231),(1172,72846414644858892733243558),(1173,1396163716999209010),(1174,1121515067424448672),(1175,1288079525166710806),(1176,557129238669591931213530480695),(1177,1008908577555570715),(1178,1585320401054597185),(1180,1035947773545725979),(1181,29319845736435871566536763),(1182,14631256091),(1183,576514084792107040),(1184,105556270645270),(1185,576514084523606048),(1186,3481959),(1187,4722884455657577693222),(1188,576527279736946744),(1189,9150666051479267770566),(1190,119311240405195),(1191,576522881690370096),(1192,11142297321521979711530),(1193,4021867631414115401768),(1194,3506304),(1196,576491542320398358),(1197,96768164479022),(1198,8855301932278463569979),(1199,12282380311),(1200,1288079525166710798),(1201,11142315338119512449038),(1202,123158188392481),(1203,11437526296992653131814),(1204,132506722082992),(1205,118211527385238),(1207,1288082823433101326),(1208,1044962122311065775),(1209,136904768675993),(1210,136904768757913),(1211,3514721),(1212,3481935),(1213,576517382991380494),(1214,93693927983656080322551830),(1215,132504104542368),(1216,1085491219751575712),(1217,31133049948863736691679246),(1218,3449143),(1220,16644964481),(1221,105563586494497),(1222,62128917250080),(1223,3416379),(1224,1292565532004139034),(1225,12886179873),(1226,869296994744795292),(1227,1053947873035296801),(1228,3481903),(1229,1053965470992777249),(1230,508942495779250208),(1231,1292563883072307222),(1232,12953321521),(1233,10588949044705714552854),(1234,2482304),(1236,3547439),(1238,2810191),(1239,1008926176184057889),(1240,869290946961080477),(1241,1040432131183337622),(1242,3514655),(1243,136905573982361),(1244,136905573671081),(1245,9150593972441799458873),(1247,106114953125934),(1248,106114751733806),(1249,213310893555784),(1250,1080983763846643793),(1251,986407080079843475),(1252,132504104698031),(1253,34758831188952051053969430),(1254,4169401058205423108110),(1255,3416411),(1256,2842967),(1257,576524531696025650),(1258,136904835915888),(1259,136904834941030),(1260,576496490458316832),(1261,106114751266862),(1262,869290946088640665),(1264,7121267467402305732742),(1266,103916131229862),(1268,869289297358094493),(1269,12953452605),(1271,8633913992243559088167),(1272,1040432130981970062),(1273,33853797224871843798065196),(1274,856727655831627952069055873050),(1275,13208413754460270542886),(1276,8634112177563386011744),(1277,1008926173768187931),(1278,842269899086766219),(1279,1771099121151471960078),(1280,972895731307700371),(1281,9150670557827942449320),(1282,134702658117778),(1283,10552240250870718234646),(1284,1035930179346415643),(1285,70370891841550),(1286,75263565325826098019377288),(1287,287236849089221411937397956634),(1288,132502963200105),(1289,96218407903247),(1290,1085496168627437740),(1291,8486484158686758821927),(1292,8892344074954157195424),(1293,1040455771018895529),(1294,1918659564040838266886),(1295,32340684347767820887670790),(1296,113643749955256794804297784),(1297,13208332681418425950255),(1298,3416435),(1299,11142315338119445266446),(1300,3039591),(1301,1121515066753458342),(1302,100616455241779),(1303,103915594293390),(1304,32340979549720044529565710),(1305,123158188458017),(1307,1085473625552003228),(1308,972895727079022663),(1309,96718788444595699669467183),(1310,4722848401019082522671),(1311,1085497268072161446),(1312,83568722632727),(1314,3449191),(1316,118211594215559),(1317,1771099121151471960081),(1318,8855301946026721869968),(1319,792356585258758943291015036960),(1320,123709622509772),(1321,136904298930380),(1322,119311240364231),(1323,8154433776310325674119),(1324,123709890977992),(1325,8634112159971199967296),(1328,576520133112717354),(1329,1914056233065988110),(1330,3947873480190300905498),(1331,17833685210871661313736710),(1333,132506252378321),(1334,123709555318944),(1335,9150598488137598763160),(1336,16712106089),(1337,11611144321),(1338,123709823721632),(1339,1558374124400377947),(1340,14564253847),(1341,1288079524898250777),(1342,1288077324331466777),(1343,869298644481998993),(1344,70729023284795964448309270),(1345,132504104607790),(1346,576511335945879578),(1347,34456525915544701768908806),(1348,3357685765020355543046),(1349,8195009592078595304595239553302568),(1350,1292566082363932698),(1352,1121520016703504534),(1353,2066283061724913516558),(1354,1504325428427964430),(1355,130307833176236),(1356,132506251927705),(1357,1085497268139204777),(1358,109412682498185),(1359,1121528813870252208),(1360,4722803379867155169302),(1361,8486322008206566809616),(1363,2744448),(1364,123709622419609),(1365,132502963167313),(1366,7626978365443625745080110658355225),(1367,1008911882129981473),(1368,1085496168627806416),(1369,8670987647470515396778),(1370,9150666050926625685601),(1371,3506368),(1372,1288061931168702486),(1373,1085496168627699916),(1374,132504104591520),(1375,316941969902793790644325449754),(1376,70371898556442),(1377,1085494517749383337),(1378,70373710807054),(1379,70370891874326),(1380,2066283061724913549334),(1381,70370891841553),(1382,3247018815222586720270),(1383,111229698818183583327068231),(1384,1085494518957400233),(1385,183623811121199),(1387,106114214789265),(1389,576493741612023834),(1390,576509136654090262),(1391,106115422724249),(1392,576509136654090295),(1393,227052305514518),(1394,1013428127618302105),(1395,576493191252230170),(1396,1035946675981140168),(1397,118761685926023),(1398,123708011675801),(1399,576490992228941846),(1400,13356163207),(1401,100954161428872561898864654),(1402,1121520017039089872),(1403,1035928531555958952),(1404,12987084341976249245728),(1405,1540287703315832914),(1406,1288077325875019802),(1407,130307229155533),(1408,13208413754460270772294),(1410,1044962122311319752),(1411,1121530463808970968),(1412,62128917282904),(1413,9187514500331140169928),(1414,856757874586225719177231654945),(1416,9187568551774012211367),(1417,1558296054712582203),(1418,576514084792041504),(1420,136905573965977),(1421,576519582283071558),(1422,85772108693537),(1423,15090724729618744590346),(1424,1121528814205984976),(1426,157232310468625),(1427,10551947470165225160721),(1428,9187573055923462799573),(1429,3210111812980367835146),(1430,106115020071065),(1431,576519582283071502),(1432,1013430326641533073),(1433,123708816728209),(1434,576496490189815840),(1435,186368428949510),(1436,360328654267564049),(1437,1288059733152104473),(1440,8855486620552029077654),(1442,1841985993033465862),(1443,9187573055923462873301),(1444,508945242746208273),(1447,9150521906047507890285),(1448,1771099123350495215630),(1449,792729753094414482),(1451,1932092624492707862),(1452,27506272508045244336586758),(1453,3357699280767241740306),(1454,1666466560019808338),(1455,1771099123350495215633),(1457,576510782230208526),(1458,59822521210098784730594229708680224808),(1459,1089987120515678387),(1460,1080987619922960528),(1462,70370891874321),(1463,86446498006573949735362614),(1464,8855306445777454497936),(1465,1085473625619144864),(1468,9187564043226314358984),(1469,4722911482202137485337),(1470,1085496718383251629),(1471,13651712129607257440306),(1473,130304208887976),(1474,14462706768234112671750),(1475,4132561606655254822952),(1476,842269349062525062),(1477,12765664862997775466555),(1478,157234525061137),(1479,8929206035155875692742),(1480,1085494518957547718),(1481,1085494518957662409),(1482,224851335962634),(1483,1085473625686147217),(1484,9187573052624927908041),(1485,132506990485703),(1486,132506990485680),(1487,1085495067505336465),(1488,130870942632526845019684881),(1489,1558304301049856011),(1490,972895730301067417),(1491,183624683593798),(1492,15090940898555117887506),(1493,83021718216736),(1495,869298643475431581),(1496,132504104468625),(1497,132504104444049),(1498,6937411063155642406598053234081868),(1499,118207567044679),(1500,8855473083357954695207),(1501,1630361895557636173),(1502,36271648864101102147436584),(1503,842267699593871489),(1504,127008761258150),(1505,16107962497),(1506,1040450275608019079),(1507,1089975025887764626),(1508,132506252353552),(1509,1085491220020125856),(1510,1089990971021205705),(1511,8929264583050610270409),(1512,1085496168560591049),(1513,1666466566462398514),(1514,132504104468526),(1515,8892199938872675975328),(1516,1414234198319259698),(1517,32038452888361113923944458),(1518,8560329705972183711912),(1519,1121523315238314134),(1520,1540294300318351379),(1521,11585037196439035723823),(1522,136903762043084),(1524,1044962122311344342),(1525,136905372786904),(1526,136905372664009),(1527,1085496718383653069),(1529,1288061930967343126),(1530,17531343052985563827470346),(1531,576524531696156754),(1532,136905507012789),(1533,134706416484541),(1534,136904701575337),(1537,103916399558813),(1538,34760417753075723381899278),(1540,136905506881717),(1541,1085496168560664777),(1542,1288059731944095769),(1543,106115422879917),(1545,1121528813937098924),(1546,9187564043223428407462),(1547,136903694917813),(1548,9187564044322335940742),(1549,1842034374364004401),(1550,13208413748962376736809),(1551,1288077325875019790),(1552,119304595710044),(1553,102264245534735),(1554,10551947485560669921312),(1555,851282596369686674),(1556,1085497268072095913),(1557,106115422920880),(1558,17833426938439130822189073),(1559,1089990971155439762),(1560,1089973376687399081),(1561,12618090910408166268950),(1562,12618090910408166268998),(1564,1179663),(1565,2066283061724913541134),(1566,1950089428668301334),(1567,8892375600151817486536),(1568,1121528813870399686),(1569,9187568541327712329888),(1571,136905439903924),(1572,136904768463029),(1573,1657386792259428400),(1574,7969844719688640307350),(1575,12765561280206010277917),(1576,972895730300936330),(1577,1013428126947156118),(1578,2596413366571885129873384928395282),(1579,1558304301117038618),(1580,224854087524358),(1581,1747432393037717551),(1582,98967926169768),(1583,123709890822301),(1584,96718788228419618550841369),(1585,1819489987075645487),(1586,1085463728873414798),(1587,1085463729074946190),(1588,117657945956491),(1589,3247018808625516978190),(1590,9187564045425740357849),(1591,1085463728604979342),(1592,1044962122311000233),(1593,1085496716772638891),(1594,1630361895557619754),(1595,106114214731921),(1596,106115557032093),(1597,1049465169229701254),(1598,1040428282691272873),(1600,67707852753721205614714937),(1601,28110587807869520008265734),(1602,38689205310399632579715104),(1603,1117015860943790113),(1604,123708011618461),(1605,85768014356507),(1606,98416425255046),(1607,1035946125889290383),(1609,1837521980254511180),(1610,36271648864101102483046444),(1612,127005875363990),(1613,8523413684433464967302),(1614,1040455773166289031),(1615,599232499111764944048062873734),(1616,15033663521),(1618,1020135437826175646525613670425),(1619,576487143736950822),(1620,11437499272096421175334),(1621,132504104689837),(1622,14757908699015465558034),(1623,6369444173129812637842476311650351),(1624,127008760782983),(1625,1062978719843958827),(1626,8486511180284925698087),(1627,1121528813870399654),(1628,8486497689285307326664),(1629,30829600828698431366184966),(1630,136904030486741),(1632,106390195037559124419862560),(1633,1504258906229702670),(1634,13577380161131920097297),(1635,7932924208295196278922),(1636,70371898556438),(1637,4722830383871055749134),(1639,1540279456911474743),(1641,1080966175620202523),(1642,1504264404458881038),(1643,123159664599129),(1644,164378196393990),(1646,1932164099391881230),(1648,56826413423925238221193362),(1649,8486515705333084250312),(1650,576517383058546710),(1651,851283145722814630),(1652,1040455773099180166),(1653,1094503917571063974),(1655,995415378779332754),(1656,119857237205085),(1658,1121528812326486185),(1659,1585329197751664672),(1660,1288149352678817824),(1661,96768432914478),(1663,66498631741153310279942292),(1664,6752084824719307833370),(1665,1504261105521393678),(1666,968374537145409671),(1667,9187568543526735585440),(1668,8302016736649549185180),(1669,56826413423925238221193367),(1670,8486321992267675230262),(1671,106115422920864),(1672,3357699280217485934598),(1673,842269348727054478),(1675,123159933321309),(1676,127558852501670),(1677,123709286916241),(1679,1062978720112394410),(1680,136349106503695),(1681,1121530463741853863),(1682,13577348635934797389872),(1683,1085496168560730313),(1684,1121528814205984944),(1685,1085491220020134100),(1686,157240564826126),(1687,1013420430030217361),(1688,9039918025895102906524),(1689,1085481872090595501),(1690,1117024664621359272),(1691,13355929156955920621615),(1692,1121523315976298665),(1693,1008892084880678937),(1694,544971292731113504),(1695,1085491220087267537),(1696,9150422813659485626426),(1697,9187514500331140153544),(1698,132505983983792),(1699,15704219723),(1700,864774695634083857),(1701,106114617516192),(1702,1878051077896093722),(1703,1612345848116207654),(1705,131955691233424),(1706,72544183090809514660061227),(1707,105564793470998),(1708,842273747377504394),(1709,869298093518168209),(1710,132504104697902),(1711,1049465171511795922),(1712,1040455772025577647),(1713,96768768655499),(1715,8486475169636828758150),(1716,557138305871506982509401473158),(1717,1085491218744606873),(1718,11806425149670160719904),(1719,74962256293718159898493070),(1720,1121528814071316649),(1722,4722884447410435317786),(1723,123708011454480),(1724,1085473625149415592),(1725,132504104632497),(1726,837769596718465051),(1727,157233317101590),(1728,1013428127618662560),(1729,7969808679346547925128),(1730,157233317150742),(1731,1058442681200550027),(1732,183631797157935),(1733,1008925627905581208),(1735,100617059221639),(1736,13208386729564038815782),(1737,128106460790951),(1738,9664471121),(1739,8043483056850581823569),(1740,12765664862997775466522),(1741,792729752825946256),(1742,1013430876934512797),(1743,74962293200719305290121384),(1744,96768767614991),(1745,73148498426729119549341864),(1746,9150638968851158327395),(1747,15435751495),(1748,74962293209700666021634215),(1749,132503030800430),(1750,12282093703),(1751,12322934004627232448526),(1753,1080949679992610849),(1754,16242204843),(1755,9150666051479267508390),(1756,136354877808745),(1757,106113409425553),(1758,16322417233370934451429382),(1760,1013424279059169433),(1761,1531994),(1762,136905574195431),(1763,1657386792259166225),(1764,1121523862846480534),(1767,1058442681200779430),(1768,132504104591421),(1769,1794162),(1770,106115557187752),(1771,118209782366361),(1772,842273747646120104),(1773,106115422871725),(1774,134706416476340),(1776,18438258805648117498970122),(1777,1318502717786347765770225310580742),(1778,106115489980585),(1780,13872496542763753201720),(1781,224852074258438),(1782,1841985993033531402),(1784,106114617548957),(1787,842273747176317063),(1788,279803768429039432424491483185),(1789,3408064),(1790,121503618965592),(1791,16711819465),(1792,9187491977930661314694),(1794,1053947876390813729),(1796,9150449853946866901047),(1798,118209782366355),(1799,127005875388591),(1801,183632468164622),(1803,1040437628540108969),(1804,8080516174183870578843),(1805,136905439895721),(1806,1013428676367556761),(1807,123708011577497),(1808,11437499272096421175318),(1809,576510784042172430),(1810,576510784042172433),(1811,119857236893723),(1812,10552519480646496944142),(1813,75264524642109965081100456),(1814,8486484121854260568154),(1815,1008926170479853643),(1816,118761685925911),(1817,752171509736661006),(1818,70729023428980979902242951),(1819,1116998271174115361),(1820,1080983769819512859),(1822,963872585039691799),(1823,100953939833753197487767566),(1824,4722884429266077171738),(1825,27505239328232134907527185),(1826,31131869213123432084062222),(1827,31131869213123432084062225),(1828,9150269686871960772624),(1829,9150620988537844391975),(1830,1504258906229653551),(1831,1396163716999208998),(1832,1288061932712206361),(1834,1094475326778867880),(1835,11806492703664571342873),(1836,11437247068317056942099),(1837,1819518574713471015),(1838,118207768879242),(1840,1414163272303001629),(1841,1085494515534741673),(1844,14905261979072161218600),(1845,106114483200145),(1846,292766415063482400),(1847,1288055334098911249),(1849,1035937327380496551),(1850,15975425339125202829350),(1851,837770148085809267),(1852,1044962122311319761),(1853,10847144907794660253719),(1854,12885696545),(1855,106114684551229),(1856,1914089222441812010),(1857,213858971246598),(1858,136905574064281),(1861,127008760971369),(1863,75264524655624065786445995),(1864,1085497267669303441),(1865,53330676514872),(1867,1013428674152865937),(1868,123705595469969),(1869,1121528813467541680),(1870,1396207697397170198),(1872,508965587872096273),(1873,106114617417881),(1875,10469253145),(1876,792729753094307879),(1877,19647221532260593261871119),(1878,2213875024314650247182),(1879,1013428677642551441),(1880,213858702778378),(1881,1085473625216540847),(1883,123155772473377),(1885,38687876996188294187540502),(1886,162181455118376),(1887,224307486441571),(1890,1121528813467697312),(1891,66498926925102680015872140),(1892,123709823328401),(1893,4722884429816101527578),(1895,1288059732145324039),(1897,891425031574052344718489354278),(1898,9187564045425673085073),(1901,767614100285683728870908674075),(1902,2176950012070290743302),(1903,9187564039926302974112),(1905,1675403390463221812),(1907,222654258888719),(1908,11142099159290017587238),(1911,70370489188366),(1912,136354475982937),(1914,65890700316498841330458638),(1915,127005875372207),(1916,9187568551774012203175),(1918,8633913992795529773222),(1920,100617260548135),(1921,1612380482799722566),(1922,1639371844329496620),(1923,508942496047685664),(1925,576519582752784426),(1926,1010267275345448851108805279782),(1927,1288079525166833696),(1931,12282282007),(1932,9187564039927443488925),(1934,9150404801458388541468),(1937,100065759387671),(1939,3288653839),(1940,75264524443924093216317609),(1942,3320675157441081655311),(1943,1121528813870096557),(1945,1085473625619161256),(1946,1049431081818857606),(1949,12322825909438941159438),(1950,108203104088588605979025455),(1953,1089998115900416169),(1956,1288077325338148889),(1957,824254950418817166),(1958,132503232192657),(1959,9150404794861318774800),(1960,1860013037537542158),(1962,1080983767806246939),(1965,576510784042172438),(1966,842273747645841542),(1967,4722848400468722704410),(1968,136905439977641),(1969,4722848401019082498074),(1971,12282150951),(1972,91276150149420264703877134),(1973,981902378725490711),(1975,1288061931168702478),(1976,4722803382066446860314),(1977,981868291314892833),(1979,837769592356388891),(1980,56825306493165181198278796),(1981,1121528812796190873),(1982,7969808679346547925142),(1983,4464621008333423632416),(1985,1035933474257379361),(1986,1085491220019675289),(1987,13208337187767973240879),(1989,136903694721205),(1992,111829881506892948957519927),(1993,1085496168627544240),(1994,1121529914053157045),(1999,1288149350665551919),(2001,104580717454782197068726298),(2004,869298093987930257),(2005,1013430323420274833),(2008,1288149352677900302),(2010,132504104411281),(2012,75264524470952838343073969),(2014,837755302261776400),(2015,103371644061172647422779414),(2016,869297544030847121),(2019,869293696008650897),(2020,85772108308513),(2022,1117012566838542363),(2024,136349643186265),(2025,12322934004626560786446),(2027,106394622395774244099989536),(2028,74962256293718160435380270),(2032,106114214764689),(2033,10552519497145680920590),(2035,871584749912845593437014818848),(2037,1089975026156232870),(2039,74962256293718160435437736),(2042,8486466127797655748697),(2046,8117436682278578372756),(2049,1121523864994111639),(2052,127005875372078),(2054,8486466127799199137824),(2056,1121523315305406631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246c30b8d9113ad 0x33c1af8e551b92 0x291414b866b122a 0x80c04d82a50ebe) (w 0x8c01a82f105ee 0x3ec2067c2050576 0x1d8c4da80cf0dce 0xfcc0dc809b054a)) (q (w 0xbc417b82031f72 0x8c102806d0576 0x390a036c051006a 0x2f9464684571966) (w 0x26c60288e90272 0x24342fa867d0372 0x15045eb88631b2a 0xbec47b8dc50db2))) (q (q (w 0x1ca47b0891b0576 0x1b8403286e7140a 0xd8c1b480e7052e 0xd402888c700da) (w 0xbec54040658046 0x2f5c1f881b90576 0xda40888f611fd6 0x3952067c023006a)) (q (w 0x3d601a82f105ee 0x2f8c3c389b51b09 0xfc41fb83af0372 0x19448a80cf01ea) (w 0xd8c1808051118e 0x240c03683690222 0x10343888cc280cb 0x7cc506890d11d2)))) (q (q (q (w 0x123c05d801f0976 0xac43438617040a 0xa2414988250102 0x27240fe8df1145e) (w 0x227c1758ef707ee 0x7e01a802300ca 0x36b40048e0d11d1 0x21f477a891a80db)) (q (w 0xffc33486e10dce 0x1a1c036851b0afe 0x53c0f9809d0176 0xd9431886db0a82) (w 0xf5c7598c490692 0xbac1fb81b91392 0x8c0288065113e 0x146040801f006a))) (q (q (w 0x2ecc1e689e10405 0x227c4e48dad00a2 0x7e00f803500ca 0xadc15a8221018d) (w 0xbac77b89c9003e 0x8c01a8065113e 0x176c3ee8a6a803f 0xcc410182930d0e)) (q (w 0x1844e4801f1d66 0x8c01a82eb07ee 0x2c2c255876880a3 0xd94700813d1a86) (w 0x2784050800700a2 0xbac4798e9b1dee 0x36b400f8925006a 0x7bc5d840518046))))) (q (q (q (q (w 0xa347dc820280c3 0x8c1f9897f07ee 0x6e45d54065806a 0xbac44f80230052) (w 0x1b601a801f00ca 0x26c0368e3306d1 0xa415d82eb113e 0xd400f80650046)) (q (w 0xd40288c6680db 0x31e03683f10512 0x8c01a8cab0339 0x33c69983d6819f) (w 0x1b41f8834103ce 0x3d601a801f00ca 0x3d42ed8a050db5 0x31c51b8da30652))) (q (q (w 0xd040f380cf07ae 0x194036802307e2 0xf5c7978035003e 0x79c01a8341019e) (w 0x1b41f8801f00ca 0x176c34440cf8046 0x7c03280350dba 0x9d207ac02300da)) (q (w 0x41c2ed800718e6 0x1441a482b50db6 0x18cc60c80570406 0x7c032803501ea) (w 0xd8c016806d07e2 0x7e01180cf06ca 0x7c0fe80c715ed 0x1b41f880cf00c6)))) (q (q (q (w 0x22ea00fc023006a 0x34ec4384023832e 0x45c45340359f92 0x29dc47b405190de) (w 0x19649e88e480af 0x5540a981e90079 0x8a411e84e2807b 0x31c41228c7c80db)) (q (w 0x33e1be88f4818f 0x1cca07ac2650fa5 0x16c22e4107822e 0x1400380a080b7) (w 0x53e71f88a6827b 0x55648c838b1529 0x5960dc81a10b99 0x22820cbcc8711ad))) (q (q (w 0xddc48b419d9c12 0x109a0d5c8af11a6 0x389445a42098b42 0x87e02988cb10a2) (w 0x8f643e8ca51231 0x3ada131c2e710bd 0x2a72132c845165a 0x30e06280c303ba)) (q (w 0x3161ae81890a55 0x17d434b83011365 0x246a0c4c68b0bce 0x1b72133c39f061e) (w 0x248c61f426d8ae6 0x204246427d8a1a 0xbce2868cbc855b 0x2302198c0970369)))))) (q (q (q (q (q (w 0xb9c67a4383893a 0xe3630b8f0285cf 0x1241dbc27917b5 0x9ca1fec39b0732) (w 0x12e2203c5bd0966 0x36045288d1b096e 0x2e437644099666 0x189c13e8bea884f)) (q (w 0x234166898284fb 0x10ec34086368867 0x213475088ac886b 0xfaa21dc8af10fe) (w 0x6f44464457837e 0x20bc4fa447f90b6 0x26d4291449580a6 0x12ce63e889e8957))) (q (q (w 0x263c25cc9eb0fe9 0x268c5f944bb8e72 0x232c0e48854897f 0x148e7bb88a68a33) (w 0x2dc42e81c90a01 0x6ba2a3c8d300a6 0x3d2443541af8116 0xf9c6b681aa8acb)) (q (w 0x12ac6a6457180a6 0x26c2258dfb156e 0x236c17e88ec8957 0x220a2cac8f511de) (w 0xdf41c4887f003e 0x24d42a485a68b47 0x274462745a58ba2 0x250a2d3c4cf1866)))) (q (q (q (w 0x21922d8c93f1b2e 0x3ba438245a38b46 0x170e1b6837318b6 0x190a090c1211cb1) (w 0x18022eac46108d2 0x2a7a2ecc23b0466 0x35e22facd2908ea 0x17a445e46098a22)) (q (w 0x34344564651917e 0x1a3e2a589428ca7 0x32a34ec25512a1 0x1ffc31246a18856) (w 0x1afe3ac825e8c4b 0x3cf2363c57714b1 0x91c79a46f58c32 0x234c0e4885c8def))) (q (q (w 0x214454c8d488e1f 0x72454c88468e23 0xada388c711038a 0x75c4a147139b52) (w 0xb245d041d7893e 0x1c860e2887a8e2b 0x29f238ac7150ddd 0x1362394c87d127a)) (q (w 0x31ec6b1472d89ee 0xa2413a8c130006 0x27241758d710fa6 0x1d6e739853c8eb3) (w 0x88413082e10561 0x1da60ff8a4c8ecb 0x1dfe65882251add 0x91e22182470c75))))) (q (q (q (q (w 0x432221c4cf09e5 0x2e4a279c48f15ea 0x2aec20084310d3e 0x2ca458384011732) (w 0x18ee31385f517ca 0x2ba234fc5670bc5 0x159c53584b109be 0x1e7e4168ae88963)) (q (w 0x16e02d807d08f9 0x177c68485130dad 0x6c40428e8280fb 0x7942044085836a) (w 0x1b5e0458d028813 0x3b723d7c2b1113d 0x7245b647b398c2 0x1f4608b8b5e8f83))) (q (q (w 0x45c606837d133d 0x1f961d783f28fbb 0x1fae6b58a591f09 0x3b142d98edf14b1) (w 0x167424b87a48fe3 0x2be42aa893f1286 0x17823f9c95512ee 0x3542c847f99432)) (q (w 0x25543ea8169158e 0x11a62348952904b 0x45c563839306b1 0x28521c9c6ef0efa) (w 0x47c242482d8552 0x2d142aa448589a2 0x214e3138e8e905f 0x215e11082230075)))) (q (q (q (w 0x393a42ec5671a69 0x3aec4ec485f840a 0x21ee1ed8053158e 0xa3a442c1ed1b81) (w 0x16d42ef428f86fa 0x22de00f88d89133 0x6da461c1c309e1 0x133434b48dd82de)) (q (w 0x202437e874b0616 0x19b432f8b87100e 0x11c00a82830472 0x36441538ca7084a) (w 0x21044a286ef1352 0x3c2c232883d144a 0x79c1fb42838bd2 0x1336372891a8617))) (q (q (w 0x1d2e1758f9307e1 0x1e7a404c2c9108d 0x137e2ee8d2b09be 0x10e605c843914b1) (w 0x13c2471c2231ac5 0x121a355c08b0d56 0x14ac2a485cb1a22 0x1f243db840d19ca)) (q (w 0x35c34b45cb92aa 0x16742cf89c281af 0x24de0e688709247 0x23d24a9c6e11235) (w 0x14ac267886f0aa2 0xc67449578a52 0x260e05c8bca92db 0x1a1c17b889b07e5))))))) (q (q (q (q (q (q (w 0x29445358bcb08f2 0x159c2af898916e6 0x10fc558447980a6 0x157e6878052887f) (w 0x7c4748f230161 0x149a058c91900a6 0x18fc2648489135a 0x7ec50f86750f32)) (q (w 0x3dc01b836f192a 0x1cac40780870166 0x73c22f8ae30e3e 0x4ec08d808d0942) (w 0x7c459887d10c6 0x1b0c12b824f00a6 0x2c42fc8919006f 0x2254117824505ea))) (q (q (w 0x14c47485410406 0x24546bd85790576 0xfdc53984790abe 0x21e02983f3078e) (w 0x29cc04385bb1311 0x21e029855f07ee 0x2efa058c97f00a5 0x14a059c05316e6)) (q (w 0x2c405940f79886 0x177c21c8c428163 0x262402988e90bc6 0x73e07b89888167) (w 0x11e61888305143d 0xd6c1ac8207041a 0x18fe00f88b28abf 0x73c2ef467580a6)))) (q (q (q (w 0x165c04380b10dca 0x165c0588bc2810f 0x157c2664087810e 0x6d439d8985039f) (w 0x64403485aa8e3f 0xef40c784d10992 0x1e2c079815d01b6 0x7ec3918a1f0eaa)) (q (w 0xf6c38f836f06a2 0x1cec127825500a6 0x1ce439a820d040e 0x1a60448117036a) (w 0x3cc0ae847b01b5 0xdbc1a88a1f0192 0x73c1068207022e 0x1cec4c2806911d2))) (q (q (w 0x45c04481b513fe 0x7c48c887d059a 0x218c33a85c700a6 0x27fc034887c831f) (w 0x171c04483f10576 0x14c2b388e90cea 0x7c0c78567114a 0x21f2034c86300a6)) (q (w 0xb34722418f822e 0x2ff40c8c919121a 0x2240dc86750ace 0x21c02981ef10c6) (w 0x6460448190877b 0x19d40c7886317fa 0x1a41e183c50406 0x7b40f381ef112a))))) (q (q (q (q (w 0x21c5e189150372 0x18bc01b447b80a6 0x246416681910bf2 0xef4474847b0a82) (w 0xf0c101822f031e 0x22544318069078a 0x7b40dc89150cea 0x14c5e181ef03ce)) (q (w 0xde2cb8989010e 0x26142cb81cf1229 0x6e404481b50e76 0x1b942cb4069810e) (w 0x242c2f48ed2839f 0x8be029801f1c96 0x57406d84d51b85 0x8341a88a1f01e6))) (q (q (w 0x226c1f882bb13fe 0x73c48d822f0a22 0x19ac1ea81e71126 0x2240da873b148a) (w 0x32ac1be80870372 0x1ffc02980370b2e 0x2454127836f0e1a 0x3462034c06906f2)) (q (w 0x814107890d0c4e 0xf1c1f882bb13fe 0x6e4034802903e6 0x14c2cb8037010e) (w 0x1a60a28089014e 0x3b4c3fe83350e35 0x3cf42f4835d0476 0x157c362890d041e)))) (q (q (q (w 0xa5c00f891b0bee 0x1b0c3358915049e 0x26143728053006e 0x7b443e40db948a) (w 0x57602983d501e7 0x6d439d806901b6 0x165c04381b90112 0x165c06d83d480d3)) (q (w 0x36c39d8d8481b7 0x1a46bb80870372 0x246a034c08700a6 0x130c20186e50a16) (w 0x275c29c853d0d5a 0x25cc2b689b70c2e 0x36e1ea866b10fa 0x23a408b811101e6))) (q (q (w 0xdc33a8069024e 0x165c0298915010e 0x1a63fd8ed2806f 0x3cf2043cdd500a5) (w 0x73e5388951124e 0x14fa0f9c1270ce9 0x100c0f988e90d52 0x246c5fc86170c06)) (q (w 0x29141ae8111039e 0x2544107875f130a 0xd146e2890d0cea 0xaec18083d50406) (w 0x245402982f105ee 0x45c45941cf806e 0xa40ae886316be 0x8be029801f0372)))))) (q (q (q (q (q (w 0xbec0e783bd87e6 0x73e15d803700a6 0x1d7c4c2818f06b1 0x14a23dc0890546) (w 0x63c5af44c987e6 0x13240dc81ef10c6 0x14c5e1867515da 0x73e0e782bb006e)) (q (w 0x21da264c1bd1859 0x11ec04482cd1876 0x22461d88b288f7 0x6e400f886302ba) (w 0x218a268c05303de 0x1344014867508f6 0x6e402981ed03de 0x142e1f8805288f7))) (q (q (w 0x1a8c29c41cf839e 0x2d4416689188abf 0x7b40f78863031e 0x16ae33a80530372) (w 0x37fc62f8cff0801 0x7bc1fb462f8b7a 0x16ac1fb46a380a6 0x14c35188630112)) (q (w 0xffc09d46a9806e 0x265407580e10c5e 0xd04029801f184e 0x6f44528b508c5f) (w 0x15e4029801f0112 0x2624029892d0ace 0x18bc1e3889510c6 0x262410182f5048a)))) (q (q (q (w 0x1aa415d83ed051a 0x73c1a0803700a6 0x1a2c1d1832c8c5f 0xd04029801f0646) (w 0x326a354c62f039e 0x123c56984030d4e 0x1e144bc8a030d0e 0xcb446380050732)) (q (w 0x80c1e28293184e 0xdc14b8053003e 0x73c1a083af0602 0x1cca149c6a90c5e) (w 0x45c1be80891c96 0x11ec0ae867510c6 0x14c00f81b903de 0xc0401b805307ee))) (q (q (w 0x18bc02982930a22 0xa342dd42938d52 0x73c1a080530526 0x3cbc48642938c5e) (w 0xe3c51883d7041e 0xcb633a83d5075e 0x49c23dc0db11d1 0x24343d18111022e)) (q (w 0xdc02980870a22 0x19d448a81cf0602 0x144410145bb8526 0xcb410783cf121a) (w 0x19d42dd88c71462 0xebc18080530136 0xa4c48a81cf0682 0x17da0e7c2931786))))) (q (q (q (q (w 0x7c31386c517f2 0x44408b847a8527 0x14c13289ff183e 0x218c0448675122a) (w 0x211408b89fe865b 0xa1c48d434190fa 0x4141a686ad0d72 0x231c26488950682)) (q (w 0x1d8c04489b5065a 0xbc44a888630406 0x142c15d82f705f6 0x73c01b8053041e) (w 0x73e33a83d5122a 0x17d431d826d11fd 0x1b1414986090bee 0x9b6029801f0c4e))) (q (q (w 0x1ccc0dc85c10069 0x243410780530136 0xa5c01b83d504da 0xd633a887d022e) (w 0x22540b08a8d1ca1 0x14c1e183cd118e 0x2252143c3af0cea 0x218c46383cd0992)) (q (w 0xbdc17d80b10406 0x14c15d83ed051a 0x58406d88c68163 0x39bc44a811111d2) (w 0x77c4318733183e 0x26d41fb8fb50372 0x2c404d82a70ec6 0x83c0e78035028a)))) (q (q (q (w 0xf5433a826d121a 0xdc14b8053122a 0x83c0448106806b 0xa40ae867510c6) (w 0xfdc02940b18372 0xdc01a80b101b7 0x226c288890c8163 0x2432083c053078a)) (q (w 0xc8c34585f70d8a 0xd40588053003e 0x45c7564145852e 0x57444a808902c2) (w 0x36c33a805303ce 0x41c0a28863118e 0xebc01a80370162 0x2c628580350d46))) (q (q (w 0xef2083c98311d1 0xd401b82fb0576 0x2c417882f71136 0x41c48d414580a6) (w 0x31d424685e9081a 0xc1a083c5850896 0x5762f08bcb091e 0x34fc52c843f0bc5)) (q (w 0x23408388f702ba 0x1d743b188030f6e 0xaec117890d12a2 0x218c33a8037006a) (w 0x245402980b105f6 0x23dc7138c56820f 0x5762cd8a5918be 0x19d40b78127036d)))))))) (q (q (q (q (q (q (q (w 0x1b8c2fb8bdc839f 0x73c47b85e10d02 0x26d40ae8bcb11d2 0xa8c3ae8763139e) (w 0xbdc14b801f011a 0x218c01b82bb045e 0x245402980b105f6 0x41c6938145118e)) (q (w 0x7bc5cb4035806a 0x7bc53f40b180a6 0x19d2083cbc300a6 0x5844c841459482) (w 0x87401b85aa82bb 0x14c01a8bc303de 0x2992117c0db039f 0x14c0b083f3075e))) (q (q (w 0x8bc15d81cf122a 0x14c08383f284db 0x49c2bc80b2820f 0x6f43e88b5110fa) (w 0x231c0838863043a 0x19d44c4803704da 0xaec0e780351786 0x70c3e840b3845e)) (q (w 0x15e44968b70820f 0x3f8417789e884db 0x21f2183c0530527 0xc1c431810704da) (w 0x8bc15d80b3112a 0x262401b829700a6 0x73c01a8bc30cea 0x81c1bc835a806b)))) (q (q (q (w 0x103426780c4806f 0x150403e40b38236 0x3c6422d85290c2e 0x1dec76289450f92) (w 0x1034059835d0ef2 0x1b8448d86e7041e 0x7c474811b006a 0x246c187890d00a6)) (q (w 0x7c45980350dc2 0xd437488c700a6 0x189c6368bea80fb 0x1f4062c0350167) (w 0x260465c85de80fb 0x1b9c062807d0ace 0x159c683407d806a 0x341c02940c580a6))) (q (q (w 0xebc645839a820f 0x2dc41f98717080e 0xc3c0298c330f96 0x1b044dc41cf8cea) (w 0x15bc0e781ff07ee 0x51447b81070a82 0x1f446380c511d2 0x1ba437386e11236)) (q (w 0x1f601a829700a6 0x21f2062c4a11231 0xee43a2407d80fa 0xc3c71087f506de) (w 0x1b9c48d88c70306 0x1b0c31e86e10dd2 0xdc08b88950bf2 0x1cec4c78a25130a))))) (q (q (q (q (w 0x87408b81b50e72 0x79c0f781b9006a 0xde43e807d00a6 0x21f443181170321) (w 0x14c0f78029006e 0xa633a807d0372 0x330c7c382bb1555 0x26a44bc8945054a)) (q (w 0xde10787cb0f8e 0x1f608b81c31495 0x2624083c2fb10c6 0x21f402983f70576) (w 0x41a0c1c0290cea 0x19d44c480530576 0x97c1878952820f 0x18f42478489009a))) (q (q (w 0x6d439e89790cea 0x30ac029404d8372 0x24342018cea8323 0xcc3008229003a) (w 0x299c48d85ef0016 0x6444638253061e 0x1fbc02686890c2e 0xd7438e870d0eae)) (q (w 0x1ccc39d8985148a 0x41c0da82c5057e 0x218c03e8089022e 0x21f40c181b903de) (w 0x14c00f89890cea 0xa401a863d052e 0x1f7444a401d8666 0x246c62f8e27061e)))) (q (q (q (w 0x1b9c3708a3f118e 0x21f433a80350dd2 0x13618785b88067 0xdf401a81c31876) (w 0x2c4431887d0cea 0x1f601a86e11236 0x150408d84430a49 0xdf45e585df11d2)) (q (w 0xbec74840b18cea 0xcc058410780a6 0xf0c463830f09a2 0x21f41be820500fa) (w 0x83c48686e11236 0xd402980290cea 0xce0838863011a 0x1f617d84b70ff1))) (q (q (w 0x254c33a804d0069 0x1fe2026c03509a2 0x2f72058c67b0cfa 0x2c43258053003e) (w 0xa5c1be8033009a 0x83c486887d006a 0x76014801d0cea 0x262400e80291239)) (q (w 0xdf448e401d8052 0xc3c53984d10067 0x32ac46386e11236 0x262433a887d0406) (w 0xa401a8053003a 0x79c3748a36803b 0x7402982f707ee 0x7601480351312)))))) (q (q (q (q (q (w 0x3e12014c12711d1 0x74029804d83da 0x226c57641839312 0x73e02981ed16e6) (w 0x23a42b48aeb1ad1 0x1f542c684c3099e 0x1b8448d87f50f0e 0x2cb41d783471c4e)) (q (w 0x231c083867515da 0x1fac47b8c29039e 0x166c01a898903da 0x80c00e80530306) (w 0x8764c480531852 0x206c29a8f9111d1 0x19543c185e70c0e 0x142c1d782890fea))) (q (q (w 0x2340c6891b088a 0x317c37085071c4e 0x2e746a2848f14d6 0x87417886870d0a) (w 0x1fac47b81830b36 0x41c431867503da 0x30a40e788c7006a 0x60e00e898900a6)) (q (w 0x2c470e864b17b9 0x14c0f68297003e 0x26240c186611552 0xfda058c035003a) (w 0x14c0f688850cfe 0x63617b8e1e8307 0x54c0ac80211ad1 0x41c28a805303da)))) (q (q (q (w 0x60c0268aa90802 0x14c0f68d6b031a 0x7b46b5863917de 0x26240c680b1006a) (w 0x744928053003a 0x2fb4200401d80a6 0x184a026cc170043 0x83c4868beb14aa)) (q (w 0x292a058c675040a 0x14c1a483f30372 0x10042848ae8820f 0xbc43318b9d1a52) (w 0x2f943e7804d0406 0x283a0c1c053006a 0xf3c37388f71c4e 0x246c1f888c7075e))) (q (q (w 0x80c35b82f11956 0x18c4319804d0802 0x23a43568675006a 0x2df2026c0530306) (w 0x1b720e7c05305e2 0x2c4083404d809a 0xbdc08d88630406 0x304c43e82bb05f6)) (q (w 0x143c36a8573039e 0xd40c188e9009a 0x23da026c0530cea 0x225468b88c70b4e) (w 0x15fc59686e70dd2 0xffc1fd801d0a82 0x1ae448d8035009a 0x2432058c05311d2))))) (q (q (q (q (w 0x19d45f581079c8e 0xfcc0dc82fb10c6 0x23a40f983f10576 0x23a40f980b100a6) (w 0x25e43b040b18692 0x1a4c40f881d1352 0xd45598d1f0bce 0x24320c1c94d091e)) (q (w 0x92c6da87a31c56 0x1ba4463830f0306 0x7c34186dd011a 0xffc3568675052e) (w 0x246c01a804d0cc2 0xbec43182bb0d72 0x14c101834907e2 0x73c3138106839f))) (q (q (w 0xfcc0dc82bb0cea 0xd241f882fb10c6 0x1a52083c0530406 0x100c26186031452) (w 0x73e48d8b8f0a72 0x1ba40e7830f118d 0x189c486820f0dce 0x19d401a86170daa)) (q (w 0x246c02683ff0d5a 0xc0038504839f 0x60c6da826f1c56 0x1ba437388c7061e) (w 0x73c34186dd011a 0x218c05881070222 0x246c1f882bb05f6 0x7c10186b90692)))) (q (q (q (w 0x1ab40298675052e 0xd4026866107fe 0x80437086c08163 0x18cc54d410787fe) (w 0x13433081070162 0x1b64026c053006a 0x41e04d88dc8163 0xd743bd89b511ee)) (q (w 0x231c33a820f061e 0x371448686e70dd2 0xd44a98035009a 0x218c04680368307) (w 0x15fc2678fb515f6 0x1504486867511d2 0x1b8437388f71236 0x3714058863107fe))) (q (q (w 0x740298035009a 0xd44db818e806b 0xd60c1804d0cea 0xd45f2857310d9) (w 0x12ea01ac6750306 0xd436d403782c2 0xf5400e8bc3009a 0x30cc474401d803a)) (q (w 0x394201ac5410ace 0x22c7e94037806e 0xf540f38a36809b 0x51a046c0531312) (w 0x234058c053003a 0x2624374874a811b 0x14c046801d113e 0x27241208ce6828f))))))) (q (q (q (q (q (q (w 0x51c029898905d6 0x236046801d113e 0xac4102803306b5 0x7444f898905d6) (w 0x6d439d898510fa 0x14c0f788630116 0x6e433a83d5031e 0x58444a40338162)) (q (w 0x22c0f38ead028f 0x63c02981ef10c6 0x2c6058867507aa 0x227c4c4808d1e65) (w 0x142a046c053003a 0x23446380b1075e 0x227c4c482eb0496 0x387c0198053003a))) (q (q (w 0x262402982eb07aa 0x218a019c01d113e 0x227c17582e9018a 0x304a046c053003a) (w 0x7c20987d303fa 0x7444f82eb0066 0x18c1f840b180a6 0x227c17580330162)) (q (w 0xf5a031c053003a 0x7fc0fe80b181d2 0x227c00f83f10fa6 0x36c0f38033003a) (w 0x3160318bc300a6 0x1b7434d8d930a69 0xcc00f85670db6 0x1bec48a418380a6)))) (q (q (q (w 0x218c0f388950dc2 0x1b8c47b83af03de 0xc3c48d818311d2 0xd7463e8dd5118e) (w 0x6d439d898507e2 0x8140dc82b50102 0x36c33a81ed031e 0x31415880631786)) (q (w 0x316029801d113e 0x3a444a84bf118d 0x21f40c780db83ce 0x7406d889e8307) (w 0x7c2b388a50cea 0x2f0c2bc887d00a6 0x272a06dc0630066 0xf0c44a88c702c2))) (q (q (w 0x36c1f983af079a 0xb8c16e82030cea 0x229400e889f018a 0x18c5e185790ace) (w 0x36e029801f0066 0x1cf44bc808d0dad 0x23dc4638915164e 0x246c37186e50dc2)) (q (w 0x15e4452887d01b6 0xba44318bc30ace 0x31400e889f00c6 0xcc1028053003e) (w 0x73e25f867481b7 0xfca0f9c0e9118d 0x246c5fd8aed0306 0x36c60486db182e))))) (q (q (q (q (w 0x80c33a8bc3040a 0x314171806305ba 0xcc00e889f00a6 0xf0c07483f281b7) (w 0xb741018bc30307 0x14c06282e300c6 0x876019801d113e 0x209c35a86410c91)) (q (w 0xe7c1dc870d0e8a 0xcc36181610fea 0xb8c16e82030666 0x874463830f0bf2) (w 0x31417486751236 0x18c00e889f00a6 0x80c6448bc28453 0x314171806305ba))) (q (q (w 0x8be00e889f00a6 0x2a4c1ae82330451 0x1cec4c28a25061e 0x263c3fa83af15da) (w 0xae40408f6f0e72 0xba443181bd01b6 0x22540b08675018a 0x246c10e88c7045e)) (q (w 0x7444f80631786 0xebc576818f00a6 0x58439c898f0fea 0x246c10e88c71ede) (w 0x22540de86751786 0x3141748863045e 0x36c15c808100c6 0x87600e889f00a6)))) (q (q (q (w 0xfcc2eb85db00b5 0x100c675866714a6 0x1b8c0de887d18d6 0x8bc44a82e910c6) (w 0x3a1406d82b90102 0x159c47485410d72 0x80c0198bc31812 0x14c06282e305ba)) (q (w 0x18c10e801d113e 0x16c1d786fa80b7 0x33ac48a86e5118e 0x21f44748c6b0806) (w 0x23dc74285410ace 0x87437186b91812 0xcc06d82b90102 0xb8c16e82031786))) (q (q (w 0x218c1178895037a 0x227c02980c505d2 0x302202dc063003a 0x2f0c0198bf91032) (w 0xb8c03182dd0406 0x7444f8053018a 0x15e480640db80b6 0x2f0c01985410ace)) (q (w 0x218c1178895037a 0x227c02980c505d2 0x87602d8063003a 0x8a610e86dd0065) (w 0x209c35a85fd1691 0x28943fa83b90e1a 0x1ce410589db131e 0xc3c5f98161039e)))))) (q (q (q (q (q (w 0xba443180330d86 0x8bc44a82030666 0xb8c06d891b121a 0x227c06282dd00b6) (w 0x63c43e8053003a 0x2bb41f981f30cea 0x227c0298bc30066 0x17920e7c063003a)) (q (w 0x10d40e783ed01ee 0x16c06d821d0452 0x18c5e180c505c6 0xcc029801d113e) (w 0xb8c7c58c5c80b7 0x14c00e889f07ee 0x246a031c05b0066 0x64460488c7006e))) (q (q (w 0x2c433a803300a6 0x7b40f3889510fa 0xa24019806307da 0x7444f8bc300b6) (w 0x5745f9403780a6 0x18e02d824b061e 0x1bac47b808d035d 0x24540f788630372)) (q (w 0x246c03188c704d6 0x37941f88c5d1812 0x21f40f38895031e 0xfcc5e1867515da) (w 0x227c02d8033006e 0x14a01bc053003a 0x23600e889f157a 0x227c02d82891391)))) (q (q (q (w 0xdc058c053003a 0x1f3c1a48202818b 0xbac01983f10db6 0x14c00e889f006e) (w 0x307c6d086fe806f 0xc3c1cc8787136a 0x14c175805b0496 0x49c0dc801d113e)) (q (w 0x21a06dc08d0cea 0x31401b40879e52 0xbac043805a806f 0xcc00e889f00a6) (w 0x21c3708758810f 0x227c00f83f111fe 0x3160198053003a 0x3de44a878f118d))) (q (q (w 0xfdc1d781e701d2 0x92c00e889f07e2 0x21f402988e900b6 0xcc01b8bc30af2) (w 0x5845468ab882bb 0x22541d78087118e 0x19d40ef812707e2 0x57404680c50372)) (q (w 0x14c474805b0496 0xf341e180f6811b 0x23a402d824b075e 0x2f0c2bc887d00a6) (w 0x1d0a062c033006e 0x3a437082750cce 0x3141f985d70bb6 0xb745e1820314a6))))) (q (q (q (q (w 0x7444f82eb05c6 0xdc02d803300a6 0x1b943ac408d811a 0x2f0c37082eb0c76) (w 0x227c00f808d0ace 0xdc0198053003a 0x21f41438202811b 0x23401b856d1ec2)) (q (w 0x2c41f8805b0496 0x23a202dc03300a6 0x21c463805b01b6 0x246c02983f1075e) (w 0x159c0ae405b811a 0xdc019805b1786 0x79c031889480b7 0x21f433a808d1236))) (q (q (w 0x159c4748579028a 0xbac01980371786 0x14c00e889f00b6 0x18c06283f280c7) (w 0xb741718203118e 0xcc01b8bc30ace 0x7444f805b05d6 0x2f0c101818300a6)) (q (w 0x16c17582e305ba 0x14c00e889f0066 0x10ca019cce5003b 0xba443040378942) (w 0x244c59788f480a7 0x12845a7405b803a 0x23d402d8a61091e 0x63a02dc01d1226)))) (q (q (q (w 0x36cc41c40639532 0x7446088d312ba 0x1dcc0dc8faa810f 0xe14101408d9316) (w 0x91c0ac40b18522 0x36e00e8ac0818b 0x80a074c93710d5 0x227a07bc2df05ca)) (q (w 0x7451d4145813a 0x60e00e894e82bb 0x25520c8c43b114d 0x7456541af803a) (w 0x7240e28846839f 0x8766b0889e83e7 0x218c49e87c111b1 0x745b64229803a))) (q (q (w 0x91e00e897a845f 0x97e0b6844d0b21 0x1222136c1690909 0xdb41fe426f96b6) (w 0x373a143c237061e 0xa7c577428985c2 0xa7e00e8e41061e 0x246a15fc6b91235)) (q (w 0x1a2c35e42c58be2 0xbc634586c085bf 0xfaa17bc68b0bed 0x1a2c1974307803a) (w 0xcb634584ee8647 0x173a197c01d0ba5 0x743694341803a 0xde600e86ce86df))))))))) (q (q (q (q (q (q (q (q (w 0x13b21c2c68b09d1 0x74338439f8d16 0xef600e85d08773 0x246a1eac68b0dd9) (w 0x1adc48d4327864e 0xca6194891a87af 0x19e21f3c01d07cd 0x7450543eb803a)) (q (w 0xfee00e8a2087db 0x1e721fec01d127d 0x744ac4433803a 0x10ee00e8abe886b) (w 0x2e3a21fc01d15c1 0x2ca448d44438d16 0x116e5a3891a889b 0x1c6223dc01d0f55))) (q (q (w 0x743684485803a 0x12fe00e86ee8977 0x20f2264c01d107d 0x7442044d1803a) (w 0x13b600e883289d3 0x2b1a277c01d15cd 0x1a2c5e74509803a 0x143e3458bcc8a17)) (q (w 0x3182292c01d1085 0x1a2c64f4529803a 0x15be00e89428a6b 0x2c422bfc01d128d) (w 0x745fb458d8d16 0x16ae00e8cc48b4f 0x386a2dcc01d1629 0x743c045bb8d16)))) (q (q (q (w 0x173e00e8e568b83 0x28f22e8c01d1589 0x7441c45d3803a 0x17963458ef88baf) (w 0x329a0fcc01d03f1 0x7464245f1803a 0x17f600e883a8bef 0x3322303c01d1995)) (q (w 0x747b84609803a 0x18c600e8ada8c5f 0x3f9a319c01d1541 0x747654639803a) (w 0x128e00e84a28c77 0x2522320c01d1fad 0x740e94649803a 0x192e3458c3083a7))) (q (q (w 0x246a32ac68b0de1 0x7455a41f783ee 0x198e00e8f5a8cc3 0x1412015c68b0055) (w 0x1a2c7a145058d16 0x2e605c891a8ce3 0x293a2c1c01d0b05 0x1a2c5e34675803a)) (q (w 0x19fe00e8a848cf3 0x161a341c01d0fcd 0x7449845878d16 0x1a6e34588d48d0b) (w 0x1402351c01d15f1 0x746ba4501803a 0x19de00e86768d4f 0xf92354c01d1669))))) (q (q (q (q (w 0x302448d43e5803a 0x1ae63458ddc8d6f 0x269235ec01d1051 0x7472046c1803a) (w 0x1b4600e8c548d9f 0xb3a369c01d1221 0x745b142cf803a 0x1b865fc891a8daf)) (q (w 0x2982371c01d1e15 0x7410446e5803a 0x1bb600e87e08413 0x3bba377c01d1981) (w 0x7456e46f1803a 0x1bfe7ca891a8df7 0x311a23bc4771235 0x1a2c03747198d16))) (q (q (w 0x1c7600e8d0080df 0x30ba28bc5171235 0x744e9471f8d16 0x5fe345817e8e67) (w 0xc7a39ac7f71235 0x742d8431f803a 0x125634584948b63 0x276222bc01d08ad)) (q (w 0x747af4739803a 0x1cf600e8b7a8e77 0x388a133c68b04cd 0x742d24743803a) (w 0x1c5600e87148b4b 0x16fa3a5c01d1ec5 0x7436545bf803a 0x1d5600e87f28d97)))) (q (q (q (w 0x1eca258c4b11235 0x1a2c5b34757803a 0x75e00e81d68d17 0x20921c9c01d0725) (w 0x743474759803a 0xa0e00e82828d1f 0x2c6a26fc4df1235 0x10e448d475d803a)) (q (w 0x172e00e85ca8873 0x246a00ec01d154d 0x212c23740b18162 0x1d7e7a7885088df) (w 0x2302363c6c71d91 0x15b42af476192ba 0x157e4db8dd7026a 0xcb23b1c9850991))) (q (q (w 0x3f44481477996d2 0x1e0e4e784d08f03 0x10d23c2c3750e71 0x17a4740478b861e) (w 0x38b4322478f89d2 0x1e6627488050dca 0x19143cec5e91219 0x92c32b84e9100a)) (q (w 0xe7a3d1c64d122a 0x2a5c334859907fe 0x174003828b0c9a 0x19f45158fee873f) (w 0xadc1b485311706 0x88c4b88d610ce2 0xa2c138805905ee 0x1b0415345318c9a)))))) (q (q (q (q (q (w 0x24523d5c2050136 0x4040d147b38c9a 0x1c5c6e883988f83 0x32dc15488528f8f) (w 0x1f46416860e8f97 0x24741878e75097d 0x12fa3eec8c71166 0x22cc46c830f0f8e)) (q (w 0x358c10287dd118e 0x14c43e587d10cfa 0x92c1ea8667073e 0x9c43d182f70c9e) (w 0xd72138c64d0516 0x14c6187839f824e 0xff2327c5690bb9 0x355a3e3c54102ca))) (q (q (w 0x1f1c29c811102ca 0x42a0b2cd171c5e 0xb7c19681650c9e 0x192402d88608217) (w 0x190471785dd0a82 0x30c04d81b908b2 0x42c0d081a3020a 0x191c0d789770dd6)) (q (w 0xfc444f84e9100a 0x185c315867d1706 0x1b464d860f19d2 0xbdc12586570d8a) (w 0x1c00187b30f46 0xe9402c805500ba 0xffc54b8269074e 0x9c4333866908ea)))) (q (q (q (w 0x227a02ac28b0c9a 0x9a402a83630f56 0x1561258271074e 0x6bc3ea8d1700ad) (w 0x191c375838a80af 0x92c32b84e9100a 0x193402a82750f66 0x1b9448a40558516)) (q (w 0x23dc326824b0cae 0x1cd202ac0551ba6 0x7b40c740598be6 0x1b60f4889080b7) (w 0x6ba061c6191b21 0x12946fc410b8f92 0x234479e88a282cb 0x70444641a1919e))) (q (q (w 0x9d6187873a84e3 0x1d0a145c097036d 0x42c61944758eee 0x17ce3a084be894b) (w 0x1ada315c09b0de1 0x79474b464d8af2 0x199e2da80b88c9f 0x13a2334c1e10d99)) (q (w 0x2e6c5c8467d928a 0xc3c1bb84348dcb 0x22604486068e6b 0x1ad23d1c20f0be1) (w 0x1c3441187ff16ca 0x1c8e1b683730e46 0x1eae0fe82610fa5 0xddc1bc879307cd))))) (q (q (q (q (w 0x1e4e1bb873886f3 0xd5a3d9c51502a5 0x229a3e3c3591cf6 0x25923e8c8a10e86) (w 0xe40ac426584ca 0x56614f86f08073 0x1a4a14fc3e1195d 0x233a3e9c5eb1cb6)) (q (w 0x11bc31a85fb0c26 0x60c4d487b70c2e 0x19ac05b84bf035e 0x11be42884a1112e) (w 0x13fe26384ff0b4d 0x1b3a2d3c4030c69 0x206c264417182e2 0x184e1d987448bf7))) (q (q (w 0xf9a3a2c5410949 0xffc16f47dd86ee 0x2de43088bec8fc3 0x181630288d88c23) (w 0x227a3f3c0b90bbd 0x4e46c747f38c12 0x5960b285b88273 0xfd2044c2cd0111)) (q (w 0x79444c42cd878e 0x2040888d2c87eb 0x149e08585268fef 0x1ff6460899d1169) (w 0x215240cc879035d 0x24f4284481d8396 0xcb619680b8903f 0x1bc2411c62b113d)))) (q (q (q (w 0x3bc41b748258222 0x20b60f38a6c9053 0x8b20cdc1050335 0x20ce00f8d7110a6) (w 0x13d406c8b3709b5 0x25c20680331032 0x3661f685090086 0x119c0a486a10295)) (q (w 0x9be137848a89b7 0x1d22350cdf7004d 0xed4730474984f6 0xc1c50981b49073) (w 0x6ca41dc7970e82 0x37b241ec09102da 0x5a45ca483f8226 0x20f441f81b107da))) (q (q (w 0x21ac51988418eaa 0x210e25f8741119a 0x212e26686e905ed 0x1a1a429cd1b15e9) (w 0x12544644861896a 0xb5c0e486a8892b 0x17fc51c869690db 0x262c20481f290f3)) (q (w 0x138407f48859466 0x3d60fe80f481ff 0x21420fec83b113d 0x7ce0f9886b0386) (w 0xefc2d083e102c9 0x218a0b2c2d105aa 0x71c0e189030812 0x1e442b843e19d4e))))))) (q (q (q (q (q (q (w 0x26c28044e1890a 0x16861658571897e 0x24e04c80930df9 0x26606d80491d61) (w 0xcdc62d8093054e 0xd6c1ab8d3d01a6 0x22bc5dc89170356 0x266426489850b42)) (q (w 0x13861ed84e109d2 0x16440218ba70f35 0x151454485d10b16 0x248a2a7c4cf0a9e) (w 0x125c41dc83d1d62 0x6bc2b783fd136a 0x248c211875c912f 0x125c5c245c98b92))) (q (q (w 0x48c244848d0e02 0x22660d783ed0f6e 0x2ada44dc24b09dd 0x54a464cad30f6e) (w 0x235607d856903c2 0x237646987610e71 0x18c44da829b1edd 0x223c46081af010e)) (q (w 0x23fe4698db30ec2 0x9e411b84a71edd 0x237404389b50612 0x6bc28485c10c62) (w 0x36cc3b0888f1182 0x36c44f408791a6 0x1de03b8f788613 0x129e37d84830add)))) (q (q (q (w 0x258a043ccd3010d 0x17a448746c18d82 0x223e37382f68ec3 0x12442068ba70b71) (w 0x1c2c3a98c93042a 0x5ac04b84a70e12 0x1edc304850907da 0xebc1cc48dd835e)) (q (w 0xac45ec83ee9223 0xa7e1f1829e8563 0x246e0d787b704dd 0xfb2492c5690a71) (w 0x188c41d49278222 0x2ee461e84be9077 0x33ba498c8af113e 0x7c5b7432d865a))) (q (q (w 0x24fe78c8ec4926f 0x8224a1ce351df9 0x17cc7b742098382 0x21224a3c8b51106) (w 0x3da41f449498e2a 0x1e5c4d481b3129b 0x253e55b84bf136a 0x2594388c7110ee5)) (q (w 0x25668018dc892ab 0xd724aec1610c61 0x1b4448a497b8622 0x15242a187da8da3) (w 0x25e42dc8935174e 0x24d624287e309d2 0x27ca056c0810159 0x1aa424b833f0502))))) (q (q (q (q (w 0x1a3c25d86491d26 0x263448c44bb839a 0xfec188879a92ff 0x740aa43fb86b2) (w 0x5565db848a803b 0x260643e8dbb1941 0x96a4c1c34b0d71 0x112c63a864304fe)) (q (w 0x9fe1118c1484b7 0x36a33ec67d1b21 0x140425f498782b6 0x29c61c82469313) (w 0x19da123c8e9093e 0x175c407823b0762 0x60e24281830d52 0x10d40d7868d16ad))) (q (q (w 0x46e1be811b0e7a 0x25c7418deb1e59 0x270c2f981b50362 0x117c0e686330f4a) (w 0x131c2bc85731206 0x2caa11dc4cf09a6 0x117c1f686fb0122 0xdf626984c70a82)) (q (w 0x1504263c4a707d9 0xdf429344d3838a 0x714269890314a6 0x2b321bec54110fa) (w 0x8ec48181cd094e 0x8ee2a0837d0af2 0x30e41bec74311ed 0x29c26688c7094f)))) (q (q (q (w 0x134e00f88d90392 0x159c0dc823d1239 0x2f2c2a085db0ad2 0x8f633580b909be) (w 0x180c11e8da711d1 0x24a434482050c2e 0x13a425b82ed128a 0x13342698863090a)) (q (w 0x254c486801f11b2 0x2f2c25588e8847b 0x2c4c1be859b0372 0x7c1c5809b0f06) (w 0x227c48a88f7118e 0x133449e8953047a 0x234c0268850847b 0x198c47a437d919e))) (q (q (w 0x137e3d8886889a7 0x149e43e85f30f61 0x211a2f9c09f18dd 0x38f41e846338232) (w 0xe6a33bc8b9117a 0x2f84796473d945a 0x23fa3c1c3d1081a 0x3ac438247b199a6)) (q (w 0xe64024839a91ff 0x23f474c8876931f 0x36cc38781cd038a 0xd4c284470f91a6) (w 0x1145ed43538b82 0x170436787430766 0x21de1b68373061e 0x10ac006859f0195)))))) (q (q (q (q (q (w 0x52c0a48341065e 0x10c3bd872f12ee 0x71c61d83591592 0x5b426d40cb822e) (w 0x25bc1a0832f001a 0x26d44bb814b0362 0x3608b81c70e5e 0x5b42cf868d0875)) (q (w 0x1db437e83f90632 0x140c07c87250e4e 0x524217800f019a 0x3e19c81c70296) (w 0x167c21483fb150d 0xd04197816d0026 0x1cdc3f481b112de 0xce4007872b0e62))) (q (q (w 0x1dec3c4836f06b6 0x45c065800d1062 0x22ca006c55b038e 0xa0c3c7400f8c76) (w 0x15242a18a888197 0x1494267826d08f6 0x1f543e489b5081a 0x10342e840cd835e)) (q (w 0x2a605488ae81f3 0x33dc19d842d1929 0x1e443f183e9060e 0x17d45f28b068293) (w 0x189c34d8c128297 0x26d44bb883a8363 0xcbe3c384b88633 0x13543d284510e15)))) (q (q (q (w 0x19fc317858f0022 0x1f540b186d70a12 0x26d44204339835e 0x118c2dc433b835e) (w 0x6bc3db84910912 0xbe617c8ac286b3 0xc541bf833707cd 0x25c208848c862b)) (q (w 0x2bcc4e2848a86df 0x232c0b788b486ff 0xfee37e892287f3 0x25c095c7010255) (w 0x10a641e8961125e 0x10ae4e1855307f9 0x3ac444b85531385 0x10b60d789b5107a))) (q (q (w 0xec41d9823105b1 0x10be3ee8d3d12ce 0x1822113c2271939 0x345c0e9443b822e) (w 0x11463f2863a83a7 0x12e612682531439 0x199c2da850f18bd 0xf8443e44d58bc6)) (q (w 0x136e38087a687c3 0x140e62f850f0ccd 0x13562b484d50bbd 0x135444a81bd10c5) (w 0x27f2287c1b907c2 0x212c5ee800905d2 0x361c099455b803e 0x15a42f184ad05d2))))) (q (q (q (q (w 0x11c4315889f084e 0x338c3638e1d0ab6 0x4442b18a6d14ae 0x144c74280c5095a) (w 0x12dc2ef8d1b0a2a 0x31669785690bc6 0x3a640dc83e10a1e 0x2b5a099c3e10a1e)) (q (w 0x3ea41f044278372 0xa4a213c42718f2 0x3282149c4270372 0x216a149c2930266) (w 0x72c43144278396 0x9437b41cb9206 0x22ea012c1570a7a 0x72a256c8fb0d82))) (q (q (w 0x7ca099c1330526 0x3e0c47c42938812 0x145604d86068a1f 0x4cc2adce7d1205) (w 0x16d40dc86cc8ccf 0x199c09982930cce 0xa4c099808c8527 0x140c2ef42938cce)) (q (w 0x389c31d450394a2 0x1a6e0df88808d1b 0x1b0609984091325 0x2352366c1331325) (w 0x29b425e412f825e 0x25ac2b481b90def 0x18ec1ef878a8e4b 0x1c9408887e70e4f)))) (q (q (q (w 0x6e40e4884f02de 0x2a642b482930a32 0x4cc36081f30ee6 0x10c441285368e4b) (w 0x29b42ef84bd065a 0xfe4428808b1aa6 0x15a414981b90e4a 0x7cc3b9812f1532)) (q (w 0x1bda097c1330d82 0x4bc459813512d6 0x7cc3b985691532 0x156c09981b90d82) (w 0xabc44f412f8266 0x4bc0dc8ae48527 0x4be099855b07c2 0x2e9436e806706d1))) (q (q (w 0xbb444f4067826a 0xcb609988d8855f 0x29b436686eb0a05 0x6e444285690bc6) (w 0xcb4333812f0266 0x4ce0e4875e825f 0x2622196c5031b01 0x31dc10143e18596)) (q (w 0x9341a883988863 0xf9404987050b86 0xf8c1b9836d07be 0xf3421840939352) (w 0x37f21a8c997079e 0x56c6bf43cd8a82 0x4444da83cd033e 0x243c6c18151035e)))))))) (q (q (q (q (q (q (w 0xba417d80bd113e 0x1d4101810507de 0x265c1a88d5b0372 0x7c01c8142817b) (w 0x243c0d2859b1842 0xfbc10182fb020a 0x356c09781b91cd6 0xe605e899706a2)) (q (w 0x15f41a684a5057d 0x11040a982030a82 0x39447781271cd6 0x37c7bc817701d6) (w 0x356c05e803901f6 0x23a40dc85c706a2 0x265c00f88ad025e 0xe40e388748073))) (q (q (w 0x114a01cc271084e 0x10b205ec7030f52 0x12143f186630d46 0x3ae3858c9281bf) (w 0xd7207dc09718b1 0xfb43be808113de 0x2aac3244105897e 0x5a428441438ade)) (q (w 0x12402586e282ef 0x47c2908ba8833f 0x9c6170889e834b 0x227a130c261113d) (w 0x46426942fb8eca 0xecc1f443518aa2 0xf3e3bf889e879b 0x3b1a1f2c7950df1)))) (q (q (q (w 0x1f34797844d0a1a 0xb7407a407580ea 0xb9c44f40f5803e 0x6cc02580f887d3) (w 0x125c57d810f0122 0x1d043e28979174e 0x13a41fe856f024a 0x103401984bf0992)) (q (w 0x10c63848752884f 0x8144b64441842a 0x24cc475444d820a 0xa1e1ee828689a7) (w 0x5ac37845039c42 0x8543a887010122 0xc3c710835d06f6 0x213a286c4bf0efa))) (q (q (w 0x19c47f7452189e2 0x10345d38bb48a6f 0x39b22a8c815093a 0x1c2a2bec1270a06) (w 0xb843d545c7824a 0x199e4c6890685c3 0x113c66180970f35 0x12742a88ba717c2)) (q (w 0x154640a840d1242 0x8143c78a110cf9 0x169c23746c18496 0x1edc2a3850110a2) (w 0x2dc1528205035e 0x2de25f89a9113e 0x23dc4598c25118d 0x169e57e880c88df))))) (q (q (q (q (w 0x324a366cebd0f8d 0x1fba0d2c7b7034a 0xa9237bc5ef0e16 0x22f2381c2a71aaa) (w 0x229a392c8ed020e 0x1cae450887f0412 0x12062dc84810b1d 0x32622c7c72b1151)) (q (w 0x231a395c5090222 0x1cbe47b872b02de 0x231445086230859 0x10b60d789770d46) (w 0x172644b8eb10b91 0x22ca217c30f085d 0x1424240891d0632 0xc660d789b50366))) (q (q (w 0x37ec4e7893d1206 0x1504355472f8e5e 0x1cde00c85d08e63 0x227c04d8cdd035d) (w 0xec41bc82168ea7 0x316c3a886210d5e 0x1bf438087ff0f4a 0xde616180170e16)) (q (w 0x1c242298019123d 0xa9c1cb8a8b0e9e 0x10b621688ba8c43 0x23dc2ad872f0ea5) (w 0x18e03188b28e5f 0x18c302868d1165 0x44444f8c990cc6 0x231c0b7866301b6)))) (q (q (q (w 0x150458640638e5e 0x178c4e787c90b36 0x12dc6fd81af0bc2 0x6e409788e912aa) (w 0x1362031c72f00c6 0x13dc00087bd08de 0x112c4098c570eb2 0x25c44f8c99122a)) (q (w 0x198c3a18f0f0222 0x26d441e88c702de 0x254c6fd81af139e 0x302c62f474f80c6) (w 0x264c25b85e10bc6 0x254c3a781b912aa 0x1fe2031c72f00c6 0x21ba397c4b703ca))) (q (q (w 0x232c44381c51532 0x18e03188f68e9f 0x26ba3afc2ed1ded 0xecc73447658e9e) (w 0x1bf438482cf0de6 0xc5c7738770859f 0x227a18bc33701a6 0x5bc06d43378e56)) (q (w 0x1db606d83368de7 0x1bcc44f816f0e55 0x11416a88fe8ee3 0x1d0c33183b30762) (w 0xc3c2e084ef1cda 0x1dee0b788b1122e 0x37e06f8557112d 0x231a3bfc2d51bc5)))))) (q (q (q (q (q (w 0x18c48c47718ee2 0x22cc3bf8d3c8f0f 0x24404b800f0766 0x5bc3bd87870e86) (w 0x23dc0318771118e 0x3c031870e801f 0xa940888f008ef7 0x383c44f809b1afe)) (q (w 0xf7c1f185c10602 0xf7e25f87411352 0x13fc0888b2b1031 0x23a429b85e70312) (w 0x3afc34b4189825e 0xa8c09283910e16 0x26c1658d7f02ba 0x17e41ef8189113e))) (q (q (w 0x1d044d4879711d2 0x1c9a0aec12f097e 0x57445983df824e 0x1644409825f088e) (w 0x1f243ea8a2504da 0x6bc6fd86a70e82 0x26bc26984cf097e 0x7344748063155e)) (q (w 0x5763bd800f025e 0x1fbc2f584ff0b5d 0x49437e870b0fb2 0x97c0c4889f020e) (w 0x1d042fc826d1026 0x37ec51287c9097e 0x6bc3ea859108c6 0x4bc47486a7099e)))) (q (q (q (w 0x6fc0e6806302de 0x21ba031c00f118e 0x221c083c5191d32 0x57400781c500c6) (w 0x231c0b7872680c7 0x57609788e9024e 0x57445c873511e9 0x23a403188b3024e)) (q (w 0x3e46c800f025e 0xfaa031c0df0cc5 0x23da06fc49d0292 0x48c21841498ee2) (w 0x1d6438384350f8e 0x3dfc22582d105aa 0x67445f8d3d0fba 0x1df43cb88c51142))) (q (q (w 0x57625f8741107a 0x1efc26c81271165 0x315c3ac84f70e16 0x25c48a844b1026) (w 0x5740b787430cc6 0x1f5425f8741107a 0x254c0a488f7035e 0x57600785f90f0e)) (q (w 0x1cb20c4c3f90ed9 0x1c2c7d18c570f7e 0x254c08e8127122a 0x198c3ea80970122) (w 0x62445181af0e86 0x22d41fc88cb001e 0x3a64434415d82ba 0x7244c98aaf109e))))) (q (q (q (q (w 0x66a0c4c15d038a 0x1740358c6913ca 0x1dd44f88c9901ee 0xdaa02ec223056e) (w 0x6dc00481110652 0x174040809d013e 0x4bc0dc82230452 0x5bc4a984bf0e82)) (q (w 0x57400789930312 0x227c255891480bb 0x6240b7895300ba 0x574007812f11d2) (w 0x1ae08389ae80bb 0x5740e2899300ba 0x276007895280bb 0x1f7c2d785ed1775))) (q (q (w 0x1c2438584f70fda 0x1bc414588130122 0x134c4cd85bf04da 0x49c4c9818b155e) (w 0x12fc3a088e91166 0x200c0d787d50f92 0x21f204fc12f1bf6 0x17e404f82291d32)) (q (w 0x2740e2800f1326 0x1ac0ae81cd00ba 0x23640ae81c51326 0x59c1bc8620801f) (w 0xfb40d787b702d6 0xaf416184bf1352 0x1f8c311835901b6 0x26a43cb894d090a)))) (q (q (q (w 0x17604d8903097e 0x972035cd3d1165 0x1edc398409d99b2 0x12fc0d7856f0e82) (w 0x37ec512805c813f 0x203c06f405d81b6 0x3de24e86ca81bf 0x1b32083c6e7001d)) (q (w 0x5761d983b105aa 0xaf425d8e831111 0x36c4a781250586 0x26342a5809b098e) (w 0xb5475541898a96 0x66e73683ed05a2 0x37e3c883cd01bd 0x6765ed80911edd))) (q (w 0x1e2a0dbc3111e59 0x8a645989bb024e 0x6e44aa84b70bc1 0x4cc3c5884e84bb) (w 0x26c25441339166 0x26d415d8ef7113e 0xca630281af0bae 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(6,299610809315756342266617364505),(7,1117019715812196538),(14,1080992568463540238),(15,1581239),(16,1121528812863652044),(17,8265006138415116664865),(18,70427898954353883036696720),(19,136901748514982),(20,14361747479),(21,981902925864427635),(25,56630755123222),(26,103372345069028722682322966),(27,4169428079252425007121),(28,128649974784033),(29,1035928528602734689),(30,534850550383464911527149207686),(38,1504264404861640721),(39,827016490278295077665666449422),(40,981884784526180375),(41,9150454352606544199696),(42,1941675),(43,128657894621340),(44,75264266383184935540662386),(45,1013416029835419671),(46,2497944819200131263273821935690079799127433248),(48,132506252222609),(49,4464548965033305366560),(50,1558374128561897564),(51,9187559531379611328665),(52,960749673774033640112840310822),(53,819721656997380128),(54,106114617385105),(55,1121516168143847539),(57,72845898136035275971076235),(58,616566985867926131068355354738),(59,61964384938171274156474513),(62,1085491218207735953),(66,14352854951277199802385),(67,72542633564357355266506770),(68,508963386433069073),(70,1013430325567782945),(73,8783060804373066053655636757192722),(76,14351814613166945730583),(78,32038231518424478720802822),(79,968327251567575057),(81,100953940049995807582715918),(82,117659959230615),(84,8855274924974552252467),(85,13355960682153648021546),(86,157240297381920),(87,15975853263563576836110),(88,75264524642104469267742834),(89,1121528814138876129),(90,7969682573058819367055),(91,8855301942176215465998),(92,121510666362994),(94,32039854976035745423245318),(95,93469629595694),(96,129665780637790831972638742),(97,108203325485551235583762470),(98,68010010322557285667381393),(99,1040455770481967273),(101,34760565381062160053256230),(102,4243215061047237599238),(103,9150566894760553275417),(107,13651108582383788711955),(108,4206321569051258912790),(109,3154378778),(111,8356649896469834682721456196288544),(116,1008911879848075288),(117,29319735037954828017942534),(121,123708011454488),(122,1058472369222705325),(123,4464621025926280765472),(124,56630687907854),(125,224854087524367),(127,64987621918987124745617555),(130,579412159893152001696259637270),(131,1117021915707867322),(132,981868287690989591),(133,343),(134,131956428898385),(135,34759827421229969580310534),(141,4464630028179209642009),(144,11437373171306787553299),(149,25993897478173524536410118),(150,1085468127255675049),(151,1761313),(153,41209962552544999232873587552702087184),(156,118209782341767),(157,136904768757964),(158,9866182799),(159,968382784086392978),(160,7464226349789387355817909219360840),(161,72844274430684240670031904),(162,79724190720046),(163,10469466139),(164,1040451373173760032),(165,9187577559523090161840),(166,1008889885857865751),(167,100953939995932811852169230),(170,12323393397627210563598),(172,4243016879570935824406),(174,421968912396370886847162479324087259111470),(178,2292152473086421863684081531125809),(184,4243160996958571937803),(185,27202970889757340920266758),(187,50029926727699),(189,120408805597319),(191,1103501769634365555),(193,2434168957717639150335546098057248),(194,119857237680263),(195,869290946961080462),(196,3894522256221815243796647111942176),(198,1085491218207809689),(199,10200997911),(200,72544183234989031347585078),(201,132504104575136),(202,123160135155913),(203,1117015865776078881),(204,8154433764212744593544),(205,4169256927073422016534),(206,47522050930821371902004540238094139421),(207,58830448975883),(208,7261682063566002567025611843829807),(210,129660873222887479601365015),(213,9150666030035837517881),(215,428),(216,1121528813869990003),(219,284753412006648830952468602895),(229,15033565217),(231,2147663889),(232,33853944681715447718035462),(233,72543814300093263236571224),(234,1288077326143430681),(235,53332219731985),(249,105563317993505),(250,4543774792309250173201555955736712),(251,1121520016703529074),(252,111234457600773039487164461),(253,222104838832168),(254,130872344585080844925009942),(260,53332421337117),(270,1040455772025577518),(271,8043645209530065223712),(275,1040455773166428295),(276,614085966415816478248760172603),(277,1035948325248360595),(279,2147696657),(282,891425031574052344718489616454),(285,9187455893054253703190),(286,8892366595151988449394),(291,117654657179665),(292,8892371075658583056529),(301,7342497225312351914061631659786246),(302,1085491220019937313),(303,190221619183627),(304,102815948431406),(305,132503232192687),(306,123157450194977),(307,11585073224686030372890),(310,12766687287315840819219),(311,100948663637102303664816142),(312,132503030833198),(313,1121520015696437393),(314,4243233054552609906714),(315,96768768434215),(318,1121528813870358728),(319,9187564043223428407471),(321,284759156212289103443089768486),(323,6368961373794592712843636861444142),(324,1085496714558021798),(325,157231907782663),(327,4464621029226359218201),(328,1121528813870252205),(329,792727004046802990),(330,71333560143779537324466315),(335,6369444173129997105282663248683041),(336,11142342363015744405542),(341,58337570675922776699854991),(342,183628039012422),(343,132503030603822),(344,777484681836057353645084598322),(345,792729752825872427),(351,136905640812658),(354,129208120270962),(358,869297544232173725),(359,6490670674305263026353152637091846),(364,33851841631294956146851856),(367,136355885252723),(368,8892366574258851537069),(371,1121528812326477993),(376,134704402956403),(377,16711917781),(379,15705333875),(380,1085494517749325969),(381,8892172917275247042606),(382,108203325485551235583762519),(387,1441187618644951072),(388,11677204506),(389,123708011577501),(394,6491128712119761822664052644716562),(395,34456636605016344623243279),(396,104581233801434448152231962),(398,118209782390931),(399,8634112174271494750222),(401,819754100241612915),(403,102816619585650),(404,69822550470239285781471264),(405,100616656707630),(406,8302016736099256500381),(407,129362183934674533876162586),(408,157232310435847),(411,1040432122323795994),(412,2332742052908194906570832765779997),(413,53332421115929),(416,1585320401323098144),(424,74961443997391345747755033),(425,2213875032562933694490),(428,53331481591822),(432,8855202846491604951089),(435,97318390079534),(439,183625354657799),(444,741813905227145153788513197739785239053280512398101463050),(446,100954161410910393748611136),(447,100954161428939082754998286),(449,1080966171660525626),(450,981902380739747955),(453,15705260107),(454,1612416770911297606),(457,2250768520160596983833),(463,1396163716932059174),(464,131954280636463),(475,32038452901873012317683722),(476,1657386792527921232),(478,1585320401323032608),(479,2250764014361208225820),(487,9150666051479267237934),(488,12618090917005437362198),(489,72844680538322124993282214),(490,128657491705971),(491,136905641074802),(495,34759827340155829298143258),(496,508942495175147534),(498,106696226800973937059004448),(499,1441187618913452064),(500,1121528812326428718),(501,1657386792259289136),(502,2147663886),(506,1013430327178403985),(508,981890284365807643),(509,29319882629919617180581894),(510,53332488683552),(515,1121520013012082833),(516,123709487816849),(517,38884381549102805915778324874065657998),(521,8597218666330316988586),(524,1040455773166362759),(531,4243215061047036272672),(532,708129208706739472801042989074),(533,117270269051584614148669472),(534,614085966194455536167555432471),(535,435612939698094220826403570478910183571472),(537,53332219740177),(538,30790016974870),(539,534855082932946762949941444752),(540,1013431426623348850),(541,30239724142617),(543,48384350666807),(544,30829305680793252013359110),(545,8043753311868605218931),(550,318542681480731156231147608786261137162262),(552,7121163851618144673818),(555,1441187618644951069),(556,1116998272919207993),(557,9187564043226247241842),(564,4021867634162894471208),(567,10552519497147426201632),(568,119859250954267),(569,132505983885488),(570,6715263411208357068832),(571,75264524655623512339390578),(572,284758549830683712087677796358),(573,409875400350056518),(575,1053928084376207393),(576,104575662479396918909943823),(578,413),(586,70730204191747825176412186),(588,34155512103393492074070031),(593,36574212409954727564607520),(594,517963990832963606),(595,119856431587360),(596,1288131758478589966),(598,70730425426523139070091278),(600,75264524637605817912795250),(601,1040428282355720238),(602,132505379938449),(604,17833574512392270791196678),(605,299615343193583924727433928760),(607,432),(608,708171223601909577270332014624),(611,436897548205293590),(612,420),(614,1532018),(616,416),(617,1008926175781453851),(618,1013428124397052057),(621,179771359182854),(623,86445058975836382423367727),(624,74962256289190363632361504),(625,1085496168560328873),(626,1080990362527006776),(627,1425423),(628,424),(629,74962293200719306162569384),(630,58830046847058),(631,32438948806682),(632,157232310435857),(633,9187559533578634264657),(640,15975173128199684227086),(641,52178486666293327997505573863945519126),(642,69521278376613707965841523),(644,2147696662),(645,8523377665534265466995),(646,2454456319080673122457855635636230),(647,1035951072483262497),(648,1085496168560468137),(650,56628540211247),(651,9187564043226246914162),(655,10552519497145680920598),(656,10552375358861284212758),(657,981886985562406939),(658,517970588104065111),(659,83568722714671),(660,11806208973589042167833),(663,1121528813870391511),(664,11437499287489785290790),(666,569508639874179046496250413171),(667,614090803558139171936910303347),(669,968382781602865235),(675,130875075275209289555632142),(679,57495885442121480643095490468843241478),(680,3925396716716939097658544245706517913528762400),(682,1837521980254421017),(685,15033958433),(686,36271058496239748084465688),(687,1121514517198987417),(689,118211795427475),(690,86445280336765266870788128),(695,53332220182560),(696,35737349513248),(697,136903761952921),(699,123708548259985),(701,14631010331),(702,52178486666293328809189336904355921952),(703,517972787932479526),(704,614090803336724207551904940176),(705,463901001343385614),(707,75264487744115471537471603),(710,9187559539073843781747),(711,8265123232007442366518),(714,7261716727097430492021553269448794),(715,128655343083563),(720,62126769430560),(721,702645112874147868),(722,1010265461108056599137121206301),(723,7018421895296153251793295267594266),(724,15975704552955713871886),(725,1657386792259026961),(728,8043483056850581782560),(731,121510733349021),(732,53332488618016),(733,136904701190259),(734,1121520016233332893),(735,8634085085595334041626),(736,32989308665882),(737,960732746783178471124440047654),(739,1842020077893992458),(740,264948488289701289100683960330),(741,31133418933302397962993670),(742,123158188490785),(743,1441187618913443865),(744,4966629390),(745,481918149437308975),(746,1630361895557537869),(747,35738154827808),(748,1612345298024603689),(754,9187559539073776672883),(760,26391433527334),(761,1085463728604979335),(762,1121528813870227632),(763,3579082731498989117472),(765,371),(766,11806208971939372072977),(770,105565599793213),(771,463901001410535438),(772,3154378774),(776,1121528813870399702),(777,503637843795665278202165327131776219758632),(782,11585037213481465954351),(785,1585333595798052896),(786,15053083657681976754216),(789,3154329622),(791,436899196801646618),(792,32989308600346),(793,684626314036174864),(794,1504264402646474766),(796,106394622792095407274688544),(797,517946946456313882),(799,1581110),(800,12987624804171660402720),(804,66527433523256),(805,837770147750289523),(806,1121520014421336178),(807,123709554925713),(808,8634112156672665083962),(809,8634112154473641828406),(810,70730646814484068185931814),(814,1121528813870080169),(816,1117024664419754081),(817,50031738748950),(819,8855473039376483287072),(820,1013430876867109017),(823,36574175444400737622622240),(824,1040433780786274419),(825,1085491220019650705),(826,96723215973969593341706272),(827,6937153602761295773130352539394106),(828,851280397144834163),(830,517972787999858726),(831,50583642456090),(833,981863887563653142),(834,68008940267284170283630647),(837,950359589014364275),(838,8043483040905179914295),(839,544988887064903712),(844,11437526309087952166950),(845,837755296960430113),(846,91277847448039477437923375),(847,1121520016703488160),(848,1121499123834781831),(849,1585320401255899168),(850,123705863839768),(851,517964540790104090),(852,35737886392352),(853,100955858448327420332474385),(857,1085468127255666827),(858,112443752355270242096021554),(859,136903694655602),(860,134704335847539),(862,1441187618846343197),(863,14905446625006609326090),(864,72844274655902706757886055),(866,75264524655623515695136942),(867,123709756219537),(868,869298093920854161),(870,6287799533827022899667315317899304),(871,517946396431958042),(872,579374074449802197961141338130),(873,409860005374984217),(875,50029926785038),(879,136904768684149),(880,136904768397426),(881,58830449360938),(882,1085497268072366281),(886,481941791085092944),(887,12987052816778924843040),(888,1745010702),(889,50031738871840),(890,886401642377635721902182293551),(891,4206335084793312657414),(892,96722588789153246367678496),(893,48384350666774),(894,213856219643910),(895,1121528813870030962),(896,216055242899462),(897,747788327911460495553596801038),(898,213308745809960),(900,222652312666118),(901,224851335921670),(902,224853617901608),(903,131954281152545),(904,1085491218140495905),(905,74962293209700666021634190),(906,35737282281489),(907,3547451),(908,136904768389235),(909,216057524879400),(910,824191721117319194),(911,981904029939548275),(912,1116976278525190177),(913,503677388429974213412066372579163946541100),(914,86446682586606872578875414),(916,10552519497145412935712),(917,1040432130980839450),(919,1085491217066860689),(921,63779392602162),(923,40683473846279),(924,35738154893344),(925,481917599077490714),(926,94907429095759373452927002),(927,106114483167377),(928,3547423),(929,50031738748942),(930,977344347165614102),(931,3186983),(932,32038784983802034270830602),(933,481918149437284378),(934,106114953126063),(935,8892344073303815307297),(937,119859251101728),(938,1837521980388278297),(939,6490532023206920968054703158140934),(940,50032745381907),(941,69521204589650608743833750),(942,58829979648070),(943,1085494516071653521),(944,8855491060922825105507),(945,311),(946,1085487369849356321),(948,1080969475833340048),(949,33852284366665173325643792),(950,127005874192410),(953,105563586428961),(954,8633913992245169733770),(955,100065222246415),(956,72543851193611646823170163),(958,3547447),(960,136354475475033),(961,6936868841790956772222886811451407),(962,292766964819165209),(965,517946396499173398),(967,517973337956999210),(969,544971293066715168),(971,3547457),(972,8486484121854327742506),(974,126451555590243),(975,1035946675981140177),(976,8892389088408227872910),(977,463901001410535466),(978,224306009833544),(983,96768433111086),(984,8855301948774091194415),(985,8154433775207860871318),(986,360328654267564046),(987,3514703),(989,34457559077345613054541842),(992,66497856869814173953056908),(993,9187577553474769576146),(995,767611684168065468537604784168),(996,3514711),(997,75264524655623515695079595),(998,1121528812594897041),(999,136905372663977),(1000,8043618185727237685262),(1001,67133519155187911042231414372339908647),(1002,3514715),(1003,1013428676904624273),(1005,3431499767861029175324),(1006,11806461178467179749408),(1008,136355885195379),(1013,1085491219952566425),(1016,1121528813467689120),(1017,11677204502),(1018,11585073225236054728730),(1019,157240565883023),(1020,1085491219214500000),(1022,72542633564303475236790304),(1024,1121520016233603229),(1025,3416427),(1026,3481963),(1028,5608458752491461664792),(1032,3481969),(1033,1558304301049856059),(1034,1585329197751697440),(1036,47834259308566),(1037,3449203),(1038,981863890114265121),(1039,119859249938454),(1041,11677155350),(1044,113648177637759674756169784),(1046,1013428677173059741),(1047,29319734988387194905903110),(1049,616566985978696676300192800902),(1050,819740904289173527),(1051,136903762042904),(1052,1414166021082071069),(1054,157236269940747),(1055,224851805790218),(1057,1008911879848550464),(1058,123155504037921),(1061,1859771),(1065,9187491979584224264337),(1067,824254950284402785),(1070,8855486617803384610984),(1071,1396207699544703031),(1072,1085497266796888209),(1078,62126769504273),(1083,19109802600150887121537648772040097818),(1084,61484056442545548688442607980019204146),(1085,2398342472750273396758),(1091,981890282352754721),(1095,15235506291),(1096,106114617442449),(1099,3579078226247946600471),(1100,2069045965934727234568959230590986),(1101,94012204007450),(1102,9150639005139001606187),(1106,117659959230487),(1115,1499200),(1121,157231840673809),(1124,105558485549103),(1134,240186663934836357640426274834),(1137,1040432131049119883),(1138,1558374128561127450),(1139,9150593984536695742522),(1145,123708011569297),(1151,2029376059480614297610),(1156,869288196302815278),(1160,1414234190802993194),(1165,3357699280767576850446),(1167,183623408468015),(1169,1747449987975569480),(1170,1013428127752462486),(1171,10133700622),(1172,72846414644858892733243558),(1173,1396163716999209010),(1174,1121515067424448672),(1175,1288079525166710806),(1176,72544035498902454085812246),(1178,240187571662398897769781919772),(1179,10552551026191698976822),(1180,1035947773545725979),(1181,29319845736435871566536763),(1182,14631256091),(1183,1121528813467205789),(1184,105556270645270),(1185,8633913992795529773191),(1186,3481959),(1187,7084387479601360928782),(1188,5756032705081003737116),(1189,9150666051479267770566),(1190,6491118808599484406086204083363854),(1191,58030837683970552075911182),(1192,11142297321521979711530),(1193,1925234),(1194,132504037228577),(1195,846825948315481241548315213846),(1196,9187523502031762809013),(1197,96768164479022),(1198,32989308600349),(1199,12282380311),(1200,1288079525166710798),(1201,11142315338119512449038),(1202,123158188392481),(1203,11437526296992653131814),(1204,132506722082992),(1208,1044962122311065775),(1209,136904768675993),(1210,136904768757913),(1211,3514721),(1212,3481935),(1213,11437499269896189689875),(1214,93693927983656080322551830),(1215,131947905613856),(1216,1008912429134127128),(1217,134704335593587),(1218,3449143),(1219,10402258976),(1221,105563586494497),(1222,62128917250080),(1223,1414163272303001611),(1225,12886179873),(1228,3481903),(1229,1053965470992777249),(1230,508942495779250208),(1232,12953321521),(1236,3547439),(1239,1008926176184057889),(1240,869290946961080477),(1242,3514655),(1243,136905573982361),(1245,9150593972441799458873),(1247,106114953125934),(1248,106114751733806),(1249,213310893555784),(1251,986407080079843475),(1252,132504104698031),(1254,4169401058205423108110),(1258,136904835915888),(1262,869290946088640665),(1272,1040432130981970062),(1275,13208413754460270542886),(1276,8634112177563386011744),(1277,1008926173768187931),(1278,842269899086766219),(1280,972895731307700371),(1283,10552240250870718234646),(1284,1035930179346415643),(1290,1085496168627437740),(1291,8486484158686758821927),(1293,1040455771018895529),(1294,1918659564040838266886),(1295,32340684347767820887670790),(1297,13208332681418425950255),(1298,3416435),(1299,11142315338119445266446),(1303,103915594293390),(1305,123158188458017),(1314,3449191),(1316,118211594215559),(1320,123709622509772),(1321,136904298930380),(1324,123709890977992),(1325,8634112159971199967296),(1329,1914056233065988110),(1331,17833685210871661313736710),(1333,132506252378321),(1334,123709555318944),(1335,9150598488137598763160),(1338,123709823721632),(1340,14564253847),(1341,1288079524898250777),(1345,132504104607790),(1348,3357685765020355543046),(1352,1121520016703504534),(1356,132506251927705),(1359,1121528813870252208),(1361,8486322008206566809616),(1364,123709622419609),(1366,7626978365443625745080110658355225),(1367,1008911882129981473),(1371,3506368),(1372,1288061931168702486),(1374,132504104591520),(1383,111229698818183583327068231),(1384,1085494518957400233),(1385,183623811121199),(1391,106115422724249),(1396,1035946675981140168),(1398,123708011675801),(1400,13356163207),(1401,100954161428872561898864654),(1402,1121520017039089872),(1405,1540287703315832914),(1406,1288077325875019802),(1407,130307229155533),(1408,13208413754460270772294),(1410,1044962122311319752),(1411,1121530463808970968),(1412,62128917282904),(1417,1558296054712582203),(1420,136905573965977),(1422,85772108693537),(1423,15090724729618744590346),(1424,1121528814205984976),(1426,157232310468625),(1429,3210111812980367835146),(1432,1013430326641533073),(1435,186368428949510),(1436,360328654267564049),(1437,1288059733152104473),(1440,8855486620552029077654),(1449,792729753094414482),(1452,27506272508045244336586758),(1454,1666466560019808338),(1464,8855306445777454497936),(1468,9187564043226314358984),(1471,13651712129607257440306),(1475,4132561606655254822952),(1476,842269349062525062),(1477,12765664862997775466555),(1478,157234525061137),(1481,1085494518957662409),(1487,1085495067505336465),(1489,1558304301049856011),(1490,972895730301067417),(1491,183624683593798),(1495,869298643475431581),(1496,132504104468625),(1497,132504104444049),(1500,8855473083357954695207),(1501,1630361895557636173),(1502,36271648864101102147436584),(1504,127008761258150),(1506,1040450275608019079),(1508,132506252353552),(1509,1085491220020125856),(1512,1085496168560591049),(1513,1666466566462398514),(1514,132504104468526),(1519,1121523315238314134),(1520,1540294300318351379),(1521,11585037196439035723823),(1522,136903762043084),(1524,1044962122311344342),(1525,136905372786904),(1526,136905372664009),(1530,17531343052985563827470346),(1534,136904701575337),(1537,103916399558813),(1541,1085496168560664777),(1543,106115422879917),(1549,1842034374364004401),(1550,13208413748962376736809),(1551,1288077325875019790),(1553,102264245534735),(1554,10551947485560669921312),(1562,12618090910408166268998),(1564,1179663),(1568,1121528813870399686),(1572,136904768463029),(1573,1657386792259428400),(1574,7969844719688640307350),(1576,972895730300936330),(1577,1013428126947156118),(1579,1558304301117038618),(1580,224854087524358),(1581,1747432393037717551),(1583,123709890822301),(1585,1819489987075645487),(1586,1085463728873414798),(1591,1085463728604979342),(1595,106114214731921),(1596,106115557032093),(1600,67707852753721205614714937),(1601,28110587807869520008265734),(1603,1117015860943790113),(1607,1035946125889290383),(1609,1837521980254511180),(1612,127005875363990),(1620,11437499272096421175334),(1622,14757908699015465558034),(1624,127008760782983),(1626,8486511180284925698087),(1629,30829600828698431366184966),(1630,136904030486741),(1633,1504258906229702670),(1635,7932924208295196278922),(1639,1540279456911474743),(1641,1080966175620202523),(1642,1504264404458881038),(1643,123159664599129),(1648,56826413423925238221193362),(1649,8486515705333084250312),(1652,1040455773099180166),(1656,119857237205085),(1659,1585329197751664672),(1660,1288149352678817824),(1661,96768432914478),(1666,968374537145409671),(1668,8302016736649549185180),(1669,56826413423925238221193367),(1671,106115422920864),(1673,842269348727054478),(1675,123159933321309),(1676,127558852501670),(1680,136349106503695),(1681,1121530463741853863),(1682,13577348635934797389872),(1683,1085496168560730313),(1685,1085491220020134100),(1688,9039918025895102906524),(1691,13355929156955920621615),(1692,1121523315976298665),(1694,544971292731113504),(1696,9150422813659485626426),(1697,9187514500331140153544),(1699,15704219723),(1701,106114617516192),(1703,1612345848116207654),(1705,131955691233424),(1708,842273747377504394),(1710,132504104697902),(1711,1049465171511795922),(1712,1040455772025577647),(1715,8486475169636828758150),(1716,557138305871506982509401473158),(1719,74962256293718159898493070),(1720,1121528814071316649),(1725,132504104632497),(1726,837769596718465051),(1727,157233317101590),(1730,157233317150742),(1732,183631797157935),(1733,1008925627905581208),(1735,100617059221639),(1740,12765664862997775466522),(1741,792729752825946256),(1742,1013430876934512797),(1743,74962293200719305290121384),(1744,96768767614991),(1746,9150638968851158327395),(1747,15435751495),(1749,132503030800430),(1751,12322934004627232448526),(1755,9150666051479267508390),(1756,136354877808745),(1758,16322417233370934451429382),(1762,136905574195431),(1763,1657386792259166225),(1764,1121523862846480534),(1768,132504104591421),(1769,1794162),(1770,106115557187752),(1771,118209782366361),(1772,842273747646120104),(1773,106115422871725),(1776,18438258805648117498970122),(1777,1318502717786347765770225310580742),(1780,13872496542763753201720),(1789,3408064),(1791,16711819465),(1794,1053947876390813729),(1799,127005875388591),(1801,183632468164622),(1803,1040437628540108969),(1804,8080516174183870578843),(1807,123708011577497),(1808,11437499272096421175318),(1811,119857236893723),(1812,10552519480646496944142),(1815,1008926170479853643),(1816,118761685925911),(1819,1116998271174115361),(1820,1080983769819512859),(1822,963872585039691799),(1828,9150269686871960772624),(1830,1504258906229653551),(1831,1396163716999208998),(1837,1819518574713471015),(1838,118207768879242),(1841,1085494515534741673),(1846,292766415063482400),(1851,837770148085809267),(1852,1044962122311319761),(1855,106114684551229),(1857,213858971246598),(1858,136905574064281),(1861,127008760971369),(1864,1085497267669303441),(1868,123705595469969),(1869,1121528813467541680),(1870,1396207697397170198),(1873,106114617417881),(1876,792729753094307879),(1879,1013428677642551441),(1880,213858702778378),(1883,123155772473377),(1890,1121528813467697312),(1892,123709823328401),(1895,1288059732145324039),(1897,891425031574052344718489354278),(1898,9187564045425673085073),(1901,767614100285683728870908674075),(1902,2176950012070290743302),(1905,1675403390463221812),(1907,222654258888719),(1912,136354475982937),(1922,1639371844329496620),(1923,508942496047685664),(1926,1010267275345448851108805279782),(1927,1288079525166833696),(1931,12282282007),(1934,9150404801458388541468),(1939,3288653839),(1943,1121528813870096557),(1949,12322825909438941159438),(1950,108203104088588605979025455),(1956,1288077325338148889),(1957,824254950418817166),(1958,132503232192657),(1960,1860013037537542158),(1962,1080983767806246939),(1966,842273747645841542),(1971,12282150951),(1972,91276150149420264703877134),(1973,981902378725490711),(1975,1288061931168702478),(1977,981868291314892833),(1981,1121528812796190873),(1982,7969808679346547925142),(1983,4464621008333423632416),(1992,111829881506892948957519927),(1999,1288149350665551919),(2001,104580717454782197068726298),(2008,1288149352677900302),(2010,132504104411281),(2014,837755302261776400),(2015,103371644061172647422779414),(2016,869297544030847121),(2019,869293696008650897),(2022,1117012566838542363),(2028,74962256293718160435380270),(2032,106114214764689),(2033,10552519497145680920590),(2042,8486466127797655748697),(2046,8117436682278578372756),(2052,127005875372078),(2056,1121523315305406631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c740b087f51165 0x181425f87390e2e 0x10c619483cd918e 0x1f8c48e86ef1205) (w 0xbdc5c988e9090a 0x20544814447820e 0x111c24287e31232 0x166c00784310b6e)) (q (w 0x10c40e689028863 0x111e29983688863 0x17e4f8805f0ee9 0x258c11880171975) (w 0x1824513816b02ce 0x17e402e876d0136 0x5e25f89a9069e 0x166422282ad00bd))) (q (q (w 0x88c0ad8403088e 0x5c44f872b1ac2 0xbdc3358585123a 0x6bc3db800f0862) (w 0x2bc420d405d820e 0x247400b889f1ac2 0xbdc335858500ba 0x5e0078107118e)) (q (w 0x2e4c3148e7917a1 0x5e08382f7002e 0x22c4449830f1071 0x1f74459405d918a) (w 0x27e24f809e855b 0xde220dc42f1165 0x36c1ac816b02ce 0x106c04d8609144e)))) (q (q (q (w 0x1f8c3c88623013e 0x26a42648985090a 0x231c481806b097e 0x19ac2fc8915123a) (w 0x106a217c107002e 0x1e440c4868f093e 0x240c2648985090a 0x10bc474891d118e)) (q (w 0x5e2fc866b002e 0x26c1658f5101bd 0x23144808917113a 0x3dc4604189913e) (w 0xde451340f79176 0x5ac0b382cb121e 0x1824311894f06b2 0x26a42fc809b0eda))) (q (q (w 0xde624287e3097e 0x3dc1bc85a111f9 0x17e429b889f0312 0x3de00b810705ee) (w 0x1d1c74180db0f8d 0xec409182310e0a 0x1f7443d8ca90766 0x22bc0d580a91a7a)) (q (w 0x13244c284850f22 0x11ac5678ba68153 0xf340c587da8313 0x20544c684fb0312) (w 0xbdc00785850c46 0x1edc242880f0fc6 0x17e408380a9035e 0x5760ae87dc8313))))) (q (q (q (q (w 0x26ec7bf8d3d061e 0x231c05481891152 0x13243c88985123a 0x17e400b80f7090a) (w 0x8147458828802f 0x26c2568a2707c6 0x73417b875f113e 0x12fc4d484851056)) (q (w 0x8a447440a9825e 0x12b207bc12f155e 0x14dc44f809b0596 0x73407b80a911fa) (w 0x2abc0cb89651336 0x236408382f7002e 0x2a61288398802f 0x5e00780171ba5))) (q (q (w 0x5841da83530d79 0x142207bc4850f22 0xca207dc3ed01f6 0x62600780170b6a) (w 0x177429c84dd14d5 0x227a0cbc569026a 0x6d404d800911c6 0x34ac26e85390222)) (q (w 0x176c5564229938e 0xaec5e582290a82 0x65c43e83890d52 0x20ac3c882f7044e) (w 0x65e0d789b5090a 0x20404d8713113d 0x89c79d83ec844f 0x1774247867b0d02)))) (q (q (q (w 0x89e0d787b70a82 0x21f43b68a99028d 0x89c3248389118e 0x65c4748b050c2e) (w 0xbdc48e8d270312 0x51e0078107002e 0x25320c4c5a11181 0x62404d81b30742)) (q (w 0x26a40a38537113e 0x6bc25f8791136a 0x22dc08382f7090a 0x29620a3c00f1ba6) (w 0x1c0a0cbc25d1a4e 0x89e25f89a90136 0x8a610286711b6d 0xbdc29b889f044e))) (q (q (w 0x23441148a26844f 0x26a4113809b116a 0x65c29b84bf113e 0x5c083800f05ee) (w 0x51e0078dd3028e 0x10d41f681b70a11 0x1720cbc18b0f16 0x23a202ec605055a)) (q (w 0x65c093818f0cd2 0x16d4459891d06ee 0x12fc3c8871700ba 0x5c0078585090a) (w 0x23640078dd3028e 0x6de1bb891c80bb 0x4cc3c586c710d1 0x7240e288b3036e)))))) (q (q (q (q (q (w 0x22cc09788e9024e 0x3c00b805d028e 0x3e0078dd311b2 0xea00bc5bf11d5) (w 0xed44ae405d8272 0x204159889e8267 0x5bc3a1861d0d9e 0x51e25f8717061e)) (q (w 0x205431185530281 0x5720a0c49d131a 0xc3c69e83771efe 0x12143c889071156) (w 0xada0aec4c9130a 0x30e444f82ed10ae 0x26d43a18f0f0102 0x231c48e88f7035e))) (q (q (w 0x1f540b78318844f 0x89c114c8f7035e 0x218a113c903118e 0x215c02e85f3048e) (w 0x1b9c113405d8076 0x1f8c4078140844f 0x243448e8919090a 0x240c113800f0c7a)) (q (w 0x17602e890c8283 0x253c40382bd0cbd 0x119406d809b1d06 0x227c2cb8d370dc6) (w 0x19ac01d800b00ba 0x200c48689150bd2 0x1efc26b405d9bf6 0x47427c870d028e)))) (q (q (q (w 0x1a4c1d883b3040a 0xaec21a892b0d2e 0xddc3ee8ca9183a 0x174459806b061e) (w 0x1e5c3be8a451036 0x245425f85e90992 0x504463890d123a 0x2e943c0405d801e)) (q (w 0x51e4c685411de2 0x19bc41481110a75 0xc3c1bb84350d2e 0x2c0420181471166) (w 0x245448c85e91b72 0x1214415890d123a 0x174264881b148a 0x240c0a0800f118e))) (q (q (w 0x191478286e280bb 0x202c41386b50722 0x206c1d883b30e1a 0x8c433e41418992) (w 0x1ce435481410472 0x20c0d941478bd2 0x45408987570e12 0x7ec38282d9010a)) (q (w 0x218c2a0864e810b 0x187c16986490227 0x1c543978862822b 0x1aa415d8115010a) (w 0xecc54c887d0712 0x231c33586050762 0x6bc4da84850f22 0xa6c02283b6810b))))) (q (q (q (q (w 0x2a6444a84a90266 0xe041c4838710fa 0x26d404287390bae 0x388208ac8c7035e) (w 0x4544864227831e 0x17448e800f0c7a 0x20e418986d0822b 0x21f454c889502c2)) (q (w 0x1ce41c08389070e 0x243425f8717010a 0x1740078115118e 0xa142344085923a) (w 0xe1c1ee8d2507d6 0x4ca08ac6190702 0x6760d789b5033a 0x11400883130139))) (q (q (w 0x3dbc41c829b04f2 0x6bc4da81331572 0x44a123c4bf0e2e 0x181408a84e510da) (w 0x24644868485101e 0x3a6444a41138c7a 0xb5c123887d10c6 0x44c39c85d70712)) (q (w 0x3c48e805d0c7a 0x1760428919118e 0x1d4474180db0425 0xddc1c3871b0e0a) (w 0x231c1d983b10036 0x175432c83b88227 0x13f421187a4822b 0x1aa42728de91836)))) (q (q (q (w 0x121441583b10226 0x17a458080c3118e 0x1324522890d122a 0xb446de41139232) (w 0x1f747838381070e 0x45408987390bae 0x17a40618b010036 0x24646dc805d122a)) (q (w 0x203c5228803121a 0x12142648dfb0f22 0x176042891d001e 0x2362042c56911d1) (w 0x215c1b4405d80ba 0x1746e9893c8227 0xb541688de2822b 0xb3a123ce6d0122))) (q (q (w 0x84c4fb40838106 0x84e6f4840d070e 0x142408881130611 0x1362089c23d1206) (w 0x204c3ac84f7166e 0x254c48a80650716 0x23dc3a180110122 0x146c28481af0faa)) (q (w 0x8f602e8115118e 0x84c1d88ee318ad 0x209c3a8873d0bde 0x1c2c38082050fde) (w 0x369c04889f71602 0xd3c48688f701b6 0x246411e88e9023e 0x1d0c008805d0226))))))) (q (q (q (q (q (q (w 0x121441588c711ee 0x132452281af0faa 0x142408884bf0e2e 0x44e08a891d001e) (w 0x91c4818bcb1231 0x23dc3a180b900c6 0x20c43e886303ba 0x47408b88e9112a)) (q (w 0x44c459846f01ee 0x14240088791136a 0x23dc3a18485035e 0x231c08a805d123a) (w 0x374a031c05d1ba6 0x1744a9408380ba 0x118402580bc8227 0x120205eccc3091a))) (q (q (w 0x4563a181af0faa 0x24431180d507f5 0x1d0c0088fa3022a 0x12143f188cb0cc6) (w 0x3ac208ac1af0faa 0x45446b42139746 0x18c08988b507f2 0x464764886a822b)) (q (w 0x166c38587bf09b2 0x315c04880d509ee 0x23441fc821f1f46 0x232c33187430022) (w 0x8f60d787d5116a 0x1740898115119a 0x153a02ec08300c6 0x103413683d1024a)))) (q (q (q (w 0x1f243db89b50a4a 0xee2031c1af0faa 0x172041c65908ce 0x126424341138ab6) (w 0x456206859101f2 0x103407c85890a55 0x20e04187a481f3 0x218c43e8e991325)) (q (w 0x44c02e81c50392 0x24f4219405d91b2 0x1b742a0890310c6 0x1d4a089c05d0c4e) (w 0x2faa12eca9f05da 0xa1602e84b50ac2 0x1a4414dc4cf11ed 0x132440d8b070d5a))) (q (q (w 0x207c2b7814c8567 0x179c15985410ae6 0x12bc14288e91cf2 0x189c089825d091e) (w 0x1f3c058414d80ba 0xbe437082028163 0x1740a686270522 0xf5c36c425d8226)) (q (w 0x534089825d096a 0x91a089c05d0c4e 0x16b20a6c7430022 0xc1a12ec7df06b2) (w 0x20fc198428585aa 0x1422159c16b18b2 0x23dc459893d029a 0x44c0a48919118e))))) (q (q (q (q (w 0x5261b982848227 0x14120a6c0971d9d 0x3d2c1ea87a1063a 0x227c0668d8f11d2) (w 0x4440408c39012e 0x2434331874301b6 0x80a066c8c702de 0x13ba142c2e70f9a)) (q (w 0xec41258001195a 0xe2c38e82b50eb2 0x30e444f895305da 0x36c00880810122) (w 0x5bc1a786630e86 0x23dc08980cd118e 0x157420f841c819b 0x444008882f0a7a))) (q (q (w 0x18bc41e85410b3a 0x15bc2dc86630e86 0x24640d7849d136a 0x5bc28d86c30272) (w 0x44c46386f3113e 0x30d2167c0cd00ba 0x47c595870b1926 0x18bc2ce80470022)) (q (w 0x17dc5c586630e86 0x1f543e488c702de 0x11e16788e9035e 0xb3e47485490aa1) (w 0x2632023c04711ed 0x12740d78663034a 0x6962fb859f1232 0x10a2023c04712a5)))) (q (q (q (w 0x26343ac89b5105e 0x24404b81af0cc6 0x127449d87b50b3e 0x146c0b7838b1232) (w 0x23a2169c8c7069e 0x11c46382d3034a 0x11e48188f7019a 0xd5c15d824b1d51)) (q (w 0xc3c43b8e6d04ce 0x20406d88b3113e 0x13244c2874302de 0x231c47b84bf0e2e) (w 0x3364a980470c7a 0x22cc032883d0b91 0x198c4da87d5122a 0x33447b88c7035e))) (q (q (w 0x14e2023c903008e 0x17d40a58be50d72 0x3364ac871880cb 0x52e31382f70c1a) (w 0x52a0d2c6e7008d 0x223c308414b8dce 0x52e02e80470296 0x16dc40a860507c9)) (q (w 0x140440b42678b36 0xb4e04d82cb07d6 0x122c2a080af0f71 0x102a057c49d139a) (w 0x2bc04089f100be 0x100c22389d504ce 0x18b417b82231ac2 0x275402e405f80ba)))))) (q (q (q (q (q (w 0x2bc24e82d2815f 0x11c30b805f113e 0x150436e405f834a 0x14043f48cf7015f) (w 0x227c04d89190596 0x69402f82f712e2 0x191a02fc14b00ba 0x1f6c48a844908d6)) (q (w 0x20542a18549072a 0x161448c898d0df2 0x58424287e30f22 0x200c0d288e90eda) (w 0x231c023805f1bf6 0x17e0238dd30296 0xff42a08bed15d1 0x2ba20a5c59b0b26))) (q (q (w 0x2fb2133c4dd0ac2 0x19f448a42d38ad6 0x1cc1018dc90c2e 0x11542a0856f091e) (w 0x2429e82050432 0x4e41f6811106d2 0xbb40fa40738dce 0xfc43181f5896a)) (q (w 0x1cc04080090d66 0x52c20e890d013e 0x100411581390abe 0x11c02f82d304ce) (w 0x1d5c095407380ba 0xb0c15e85350016 0x1e440b581670222 0x121406d8609129e)))) (q (q (q (w 0x8ac039889f0136 0x17c463834f0a36 0x324c1fe4073808e 0x2f47b3857e8297) (w 0x47c092890d081a 0x16141f681b30222 0x2f60d787b7136a 0x120c0a58be10e15)) (q (w 0x6bc3e485b90922 0x109a08fc091012e 0x2f84385814b9926 0x47c486840d174e) (w 0x1edc05e80970122 0x1cc47481af0f92 0x1c2a039c05f008e 0x142404b8c8301ae))) (q (q (w 0x2eec2aa883f036a 0x1b9c2ac88bf0ca2 0x19c00488690082 0x15042dc822b0272) (w 0x6bc4da83830ade 0x200c16784c91036 0x13ec3f187b70f92 0x12140d78dfb113e)) (q (w 0xe0c0c485b90ade 0x161402e88bd1182 0x306c5de80828083 0x1b9c2948559120a) (w 0xb54168806710e6 0x37c40a854109f6 0x1e4436189070cce 0x20e242880f0fc6))))) (q (q (q (q (w 0x246424e81551319 0x6bc3db83ed0222 0x1f8c40a8918817b 0x3ec2aa40d7890a) (w 0x17a45dd887d105e 0x26342a08067122a 0x24437380d71232 0x37ec40180bd012e)) (q (w 0x17c03980410106 0x52a033c05d008e 0xfb40d9812518b2 0x20e0d789b506b2) (w 0x52c0c584911269 0x1f242068be1010e 0x169449a4087835e 0x12143f18087093a))) (q (q (w 0x25c048870b081a 0x1f242068be10106 0x19c474890d035e 0x11c2c280730082) (w 0x240c0238dd300be 0x218c17681b08083 0xbdc362405f813e 0x17e02e805f0dce)) (q (w 0x49c7368d850a05 0x184417b88b30c7a 0x12fc4da89850e2e 0x17c47481af0992) (w 0x169202fc05d118e 0x1e0c385810f0922 0x15245f088190122 0x49c60f8afd029a)))) (q (q (q (w 0x22f44508427081a 0x1f244da84850fc6 0x8cc46e4067835e 0x2bf4298892b02ce) (w 0x6bc4da830f024e 0x175a039c4c9130a 0x82c6f08bf504f2 0x1e3c321867d089e)) (q (w 0x80c32b86170666 0xb9c43087cd0d12 0x20e25a829705da 0x1824161809900d1) (w 0x26c10785830ae2 0x22fc3288083113e 0x228404f86e7109e 0x291433586c3117a))) (q (q (w 0x1c8a034c2670992 0x1e3c2f4814704a2 0x132440d8a45121a 0xbb44308657122a) (w 0x1b0c37388b310c6 0x160c48640838cd6 0x22cc48a8255010f 0x27c041889f0136)) (q (w 0xb4c13386e700d2 0x19c03988b280d3 0x37ec401806911d2 0x104023805d00be) (w 0x91c62c81b280bf 0x19e0d789b5029a 0x5ac04a83b31bc5 0x52413a83e11e0e)))))))) (q (q (q (q (q (q (q (w 0x2d72034c4850f22 0x1ce57486db0986 0x3a0c5dc85c31951 0x26142b880db0596) (w 0x53425f89a90992 0x972041c1af136a 0x2054123806709f6 0x3dc24287e3131a)) (q (w 0x19e0d789b5029a 0x2462020c0411165 0x19e2c288c700ce 0x106023805f0082) (w 0x11a033c0671165 0x2f602080999ba6 0x21f411386d3019d 0x35e26489850ad2))) (q (q (w 0x177c6ce805b0a3d 0xcb428385c481f7 0x16c29c85df14da 0x20b4196410f8222) (w 0x47e087851f03ce 0x26d408f80d7118d 0x23cc34140d7835e 0x213c3a2864e82ab)) (q (w 0x227c27881551172 0x23a40938d850a3e 0x22cc0d789b501ae 0x102434140d7803e) (w 0x624448884e8313 0x230c28f889f03ce 0x15a443e818f1676 0x2e40d789b501f6)))) (q (q (q (w 0x1a0c42740d781ae 0x79c278889f1122 0x14244da84711b0a 0x35c4748127035e) (w 0x296206bc01f1166 0x63c62985df082e 0x11020c4c11100b6 0x2440b381b18466)) (q (w 0xfb42848e2106ba 0xc3c2fc81890c12 0x26d40a684c9130a 0x23cc724420b835e) (w 0x89c21d88c3113e 0x82c2b4887d031e 0x26140d789b501ae 0x23cc42742198992))) (q (q (w 0xfb444f808b044f 0x35c0c482478c12 0x63c123425d8432 0x86610c825d0ad2) (w 0x1c043a886090429 0x59c29880130466 0xfb428489850086 0x49c18784350992)) (q (w 0x21a46a0811a842b 0xfb4045884f0d8e 0x23a410a88c5024e 0x46e06b85f90432) (w 0x8562ef87d714b1 0x374c00f811b1165 0x7bc10a40d781ae 0x47e2b3811e8237))))) (q (q (q (q (w 0x55410ac407109d 0x36140f3889f09e2 0x47c47481270a3e 0x18fc06b81af136a) (w 0x91a10ccdd3023f 0x35c2b381890416 0x14c206bc219023e 0x13244c2830f089a)) (q (w 0x62617b88e9024e 0x624105c4f1044d 0x49c304889f0dce 0x6bc4da80d711d2) (w 0x7c4598219023e 0x1b247f08c7881af 0x227c497851f10aa 0x26d43418d85014e))) (q (q (w 0x1cfc431411f835e 0x23ac0288203013e 0x2ff429c84c31026 0x6bc3ea801f0d6e) (w 0x45c48a88370222 0x35c463811f12a6 0x5dc35180ea8313 0x26d445c84c7029a)) (q (w 0x47c26980430fc6 0xfb42848485035e 0x35c0c488e9024e 0x7c114890281d7) (w 0x866075818981ae 0x207c10c842d1171 0x3ae07580d7003e 0x1ddc10cc06d113d)))) (q (q (q (w 0xcec3a180db10ce 0x22a445385231142 0x3ae06b801f01d6 0x20dc29c84c316fd) (w 0x45c08884c91036 0x47c09388e9061e 0x1b4434411f81d6 0x227c385884f0eaa)) (q (w 0x20f4304817709e2 0x1ba114c1af136a 0x14e45e2803d01c6 0x21a42a08bdf17fa) (w 0x49c08b889711d2 0x22e40a682290222 0x26d406b811f1176 0x624037c0eb035e))) (q (q (w 0x1bf4491842a81d7 0x53441e842d02ee 0x22ec45c86230d46 0x26d403780eb118a) (w 0x7c24281af0fc6 0x1be00f88b301ae 0x30e2075c0d71205 0x92c04082b505d2)) (q (w 0x6bc4da86cf0366 0x1abc48e411f913e 0x3a0c24b89c302ef 0x130c20186950916) (w 0x6bc3db85390a7a 0x1a520c4c4c91036 0x316464187a502ee 0x15042b783fd092e)))))) (q (q (q (q (q (w 0x5ac0d683590312 0xc3c0918111023e 0x16b208fc4c91036 0xb6c4c6881509f6) (w 0x289c4b182070502 0x1d9c44c84530ba6 0x3a0c0b587ad0fbe 0x36c1ac8f6f18b2)) (q (w 0x26a408f81778136 0x12fc04f87e3136a 0xf6c1878485035e 0x47409385850bf2) (w 0x49c47488c70246 0x14a075c06f01d6 0xd7410282b70a1a 0x22c04b8167113e))) (q (q (w 0x142430489850102 0x17e418784c907da 0x1ba029c0eb118e 0x14e02980eb9ba6) (w 0x15b44db8bd30a71 0x47e45d8871061e 0x26dc29c89830079 0xbdc20c887d0ada)) (q (w 0xf65ef86e70b76 0xc3c01e8177113d 0x1f8c2c285f907b6 0x53425f89a9090a) (w 0x23a404f81af136a 0x227c1c18d88807b 0x15b40368beb0a7a 0x27c01e8869109e)))) (q (q (q (w 0x47408b88e9023e 0x1bc06b8111024e 0x132440d81af0f6e 0x6c41ae403d80a6) (w 0x14e1878e2102ce 0x14243048091118e 0x17e40a6803d07da 0x13244c281af136a)) (q (w 0x2c6201ec63f01d6 0x7b43f5406f87ae 0x3ae751847081af 0x43e0878569031d) (w 0xba416e82650405 0x47e0dc83f705c6 0x12fc4d484b90545 0xa6448883ee82ef))) (q (q (w 0xcf434941898576 0x6244b181770bd6 0x8341038c590fde 0x206c4d487170a62) (w 0x10d40d48167130a 0xc3c31584c9097e 0x22cc09381b90bf2 0xf409788e9003e)) (q (w 0x333c2318c8282ef 0x10fc5848405081e 0x6c602581af0f92 0x1b6c18886ad0e65) (w 0x239c28e840f02e6 0x12c0d88ad30a82 0x18ac0d787b719aa 0x26c45d849d0382))))) (q (q (q (q (w 0x22cc09381771182 0xf409788e9003e 0x6c608f803c82e7 0x12940b485431235) (w 0x18ac04d88bb0706 0x22cc093817702e6 0xf409788e9003e 0x5cc0d8889e82e7)) (q (w 0x5de0bb88c682e7 0x1bec2a08e130bc5 0x5ac29880530036 0x11443db89850352) (w 0x49c0dc81af0992 0x7c459812f11d2 0x178453a84bc8037 0xf42fc801a83db))) (q (q (w 0x220200dc17702e6 0x70c0de886913ba 0x6c11382298372 0xf40b98177113e) (w 0x1c243f787d28037 0xe640b38c59049a 0xc3c31d8be3131e 0x12fc38b84c91036)) (q (w 0x6a47b44173841a 0x6240b9815902ef 0x12fc38b89a90372 0x14c41878127086a) (w 0x4bc47484c9130a 0xac20acc01f1166 0x8140ac889f05d6 0x12fc4c287170a62)))) (q (q (q (w 0x4bc47481b90992 0x17e400f88b3061e 0x2cc200dc01b007a 0x6ec4278881096e) (w 0x5ce06b88690386 0x23ea00dc01b118d 0x207426940398072 0x6c6e9418982de)) (q (w 0x6ec49e8d7e8377 0x22cc09381af136a 0xf409788e9003e 0x81415841bb913e) (w 0x1c5c264898506ba 0x39fc1ce41c3897e 0x1bc404082b50496 0x12fc38b81270372))) (q (q (w 0x7c459812f11d2 0x6c60d881ba841b 0x8ce0dc89b1175d 0x150421f801514cd) (w 0x8941ad8d6906f6 0x96412882b9040a 0xd1c1ce85c10496 0x2bb423f8d21075e)) (q (w 0x61c10188910c9a 0x277423886f10102 0x374c09381b91a96 0x1c5c26489850036) (w 0x22cc09788e9097e 0x560d8801f007a 0xc2c171823307e5 0x61e01e81b10372))))))) (q (q (q (q (q (q (w 0x540c388911639 0x254c01e81b90376 0x243200ac8c70036 0xc3c13a8edb041e) (w 0x261412a88b30037 0x245425f89a90992 0x14c201ec01f002a 0x22cc0ac8187841e)) (q (w 0x56600f812f11d2 0x6c616382c114cd 0x6ee44f803d1ba5 0x8ce34e82bb07dd) (w 0x198c39d83170e95 0x7c29188a70fa2 0x6ec44f803d122a 0x9540d885f0848f))) (q (q (w 0x48c1aa808f1232 0x24f4284873b0366 0x245412381af136a 0xf02047c1bb113e) (w 0x17b40e08d370cb6 0x1fb43c688f9120e 0x26a44018ee70466 0x1bc4181830d075e)) (q (w 0x1cec3a584bf09a2 0x23a4459893d024e 0x6ec04781b9025e 0x7c1ed889f007a) (w 0x287201ec915002a 0x21e406a833f0c36 0x29141cd86970d26 0x12fc38b84c91036)))) (q (q (q (w 0x3a8c439408f8222 0x135a0ddc0151412 0x8ce34b869309f2 0x31643df81bb0bd2) (w 0x6ee0938123022e 0x59c0b784c91036 0x9443c74247861e 0x17a43498e5b0cb6)) (q (w 0xd74009870900a6 0xa5c12383ed1c42 0x5ac264881b130a 0x374c48c830f02ce) (w 0x24f431f803d122a 0x1ef43ce8232848f 0xc3c36782590002 0x132440d85851ba6))) (q (q (w 0x20dc60e891c84a3 0x3ac419f808f0e0a 0x17a413d82590d26 0x291431d830f0d9e) (w 0x45c09184c91036 0x9436e408f8a12 0x96088883700da 0x154c3dd82131385)) (q (w 0x9448e84a30aae 0x18bc104889503be 0x245404788f710fa 0x26d457e87d51206) (w 0x142408b811d035e 0x48c128890d1232 0x2bf428488e9023a 0x26d401e8915048e))))) (q (q (q (q (w 0x9600a863f035e 0x240c0e389810395 0xf63738025804a 0x1b9c291406d927a) (w 0x11413d809c811f 0x4431d86cf023a 0x26d40d988b3013b 0x18f414b8509035e)) (q (w 0x254c0368025003e 0x2684303406d804a 0x21540d6805103d2 0x38e450b808906ba) (w 0x227c00f816f1272 0xc3c00a84c9130a 0x227c01e80db0113 0x6c44a841c780da))) (q (q (w 0x185c4b941b1872e 0x17bc1b886011f9a 0xb1c3f783571dba 0x181c62c8397049a) (w 0x48c7b580510b06 0x13245228985035a 0x7c00a8a171272 0x2540d841cb82de)) (q (w 0x285c0e583ed06ba 0x5bc0b589391c72 0x26a42648985003e 0x374c06d8015097e) (w 0x227c012863d038e 0x23c06d41b180da 0x71e00f808f913e 0x71a0e5cdd30a45)))) (q (q (q (w 0x1b60d8802500da 0x5620d8c15b08a1 0x160a0e3c89f0ec6 0x18aa0f4c20f12fa) (w 0x6a40f44209824e 0x84e09788e9024e 0x11440e182e90311 0x6e41878159113e)) (q (w 0xf445988e9024e 0x1b409784c9130a 0x39fc318403d803e 0x254a036c2b50496) (w 0x6ea012c025007a 0xf60b3816f061e 0xf4082827706b9 0xbac26489851036))) (q (q (w 0x9448a803d861e 0x20444d82b4820b 0x41419789b50366 0x41601282eb061e) (w 0xd640eb82b30aa9 0x6bc4da884d0eee 0x58443f8ea310ce 0x6bc4da8b25003e)) (q (w 0x41600f8105109a 0x374c474809f10a9 0x374c3414189824e 0x6260b781050312) (w 0x374c075c0eb00a1 0x374431841bb803e 0x6cc04082b50496 0x75e17581af136a)))))) (q (q (q (q (q (w 0x72a0c4c0250312 0x624426822f003e 0x3192082c01f020a 0x26d40d980811136) (w 0xbac187803d065e 0x31bc3608c64807b 0x2ecc43f8f6f0102 0xf445581af136a)) (q (w 0xf61758015003e 0x168c4a188331125 0x27245d98fb5145e 0x31bc632820506b6) (w 0x13241f689850102 0x5840b781bb05d6 0x374c2c7418983ae 0xf40c48bb3003e))) (q (q (w 0xf648a8025020a 0x13244c282550035 0x6e00a84bf1352 0x6b46e9858311d9) (w 0x6c0b78609020b 0x227c06d801504aa 0x6e48a803d0c7e 0x6c00f86e701d5)) (q (w 0x36841ae403d82de 0x3ae264898507da 0x94175830f007a 0x940eb801b12a6) (w 0x13dc1fe403d8c7e 0x1ccc26b84f50313 0x93411b81fb067a 0x83c2c186071952)))) (q (q (q (w 0x1fbc3df82330bd6 0x48c0d68c590e12 0x59c0b5816f061e 0x49c264881b130a) (w 0x59e44f863d0fe6 0x6c01e889f01b6 0x7ec1b88ed28377 0x261452283570bb2)) (q (w 0xe5c12687fb0992 0x41475887090dee 0x5ac6e98a1711da 0xc24091811d02de) (w 0x18f43358015003e 0xf40dd87f3113e 0xf404780250036 0x6e481801b003e))) (q (q (w 0x49c0dc82eb0385 0x7c459812f11d2 0x7c459830f038e 0x22cc109890c804b) (w 0x5400f84c9130a 0x227c0d789b51afe 0x4bc4748127023e 0x6e00d801f1166)) (q (w 0x22cc097820911d1 0x6e00d88c6807b 0xfb41ae809508f1 0x1afa047c4c9130a) (w 0x181c02482790e12 0x47409181ad0b06 0x6cc0258cd48093 0x12406d404b8122))))) (q (q (q (q (w 0x31345764091913e 0x546a580f50406 0x23a42b4805b0222 0x7c450818f024e) (w 0x22f431e80910036 0x24600f88a1002a 0x18242788227113d 0x6c0d789b50122)) (q (w 0x21bc1a8828e8123 0x198c71c89391f9a 0x10f40ab40f58a12 0x15a42f18a6d097a) (w 0x63c02d88e90d8e 0x416088801b024e 0x55e093810f11d1 0x7c45986e70036))) (q (q (w 0xfcc0f38a06835b 0xae41258399075e 0x3ac1ae82e9040a 0x26140d789b5061e) (w 0x58425f87170992 0x3ae1f680810a12 0x142429181550111 0x6b4373801b003e)) (q (w 0x36447440898122 0x1a0c23889390812 0x6c00a85090cc6 0x2440d686e70112) (w 0x6c07587f28113 0x1a0a06cc01b021e 0x364474812700c2 0x7c04888b30036)))) (q (q (q (w 0x1864a980890dce 0x1342a0811b109d 0x6c45e88c10066 0x1edc45988e9024e) (w 0x5400f812f035e 0x22f41e888b88113 0x6a40b7804e8123 0x56444f845111e6)) (q (w 0x1f243be86e70122 0x6c0d784bf0f6e 0x23a409380150372 0x7c03088b3025e) (w 0x3660858090809f 0x5402786e7004a 0x22cc09788e9024e 0x2c72027c01f00c2))) (q (q (w 0x12f42da843d0332 0x6e42f185df14da 0x13e027895280c3 0x2a22085c229109d) (w 0xa2c33f8b13098a 0x5bc136841f0b36 0x29bc7b9858103da 0x4bc47481270372)) (q (w 0x6bc3ea87c9136a 0x150401987248237 0x6bc4da81270c9e 0x22f401b884e82ab) (w 0x2284082820a806f 0x6c00f81af136a 0x4140758dd28333 0x66400f801b1166))))))))) (q (q (q (q (q (q (q (q (w 0x16640d88dd281d7 0x130c47981ed08da 0x177c2f08541199e 0x1820ccc1af0f92) (w 0x16d44488b1d1552 0x22cc04481990b66 0x3ac0dc812f11d2 0x1822030c01f0036)) (q (w 0x22cc030889f020a 0x5646e940eb803e 0x18444f80eb0112 0x3922030c4bf0efa) (w 0x5ca044c197039e 0x19cc6e98089004a 0x79c2da893f031e 0x35c00f85851166))) (q (q (w 0x6ca012c01b00c2 0x182404d818f1afa 0x18406b8abd113e 0x6c00f81af136a) (w 0x13c47de4089804a 0x3ae0d789b50a12 0x3ac02d89371141 0x6bc4da808903de)) (q (w 0x226012801b003e 0x2240dc8bb11639 0x6c03080d7004a 0x21a414788c4804b) (w 0x212030c8bd1182 0x182042c18f024e 0x23a4452854101ea 0x102474c84070c9e)))) (q (q (q (w 0x7c45981e7004a 0x23a2044c0150036 0x22cc0c7812709aa 0x35e00d81e7003e) (w 0x22406b86830a41 0x2260d789b5004a 0x18417489390419 0x5542a0889f0066)) (q (w 0x9474c84070c9e 0x23a4093801503ce 0x7c4598089025e 0xdc44f40618036) (w 0x23a400a88c10216 0x7a449c4037825e 0x1df444f88230136 0x1adc10140d7897e))) (q (q (w 0x18dc37040f5925a 0x15d403682e30e9a 0x1bc4228808101ea 0x3a8c7b9811b02de) (w 0x18401b80d71362 0x22409788e9024e 0x6c00f88b303ce 0x23a201bc015004a)) (q (w 0x14240c78127018a 0x9401b84710036 0x1712030c01f1166 0x3ec2f18a6d1aa6) (w 0x6bc28489b5010a 0x9401b84710036 0x7c030819100c2 0x18601b8025009e))))) (q (q (q (q (w 0x22600d805b0a11 0x7c03081ef0322 0xdc238804f0036 0x23cc273404f804a) (w 0x11c447481270de2 0x6c00f88b3025e 0x30e40278025006e 0x23a445981270de2)) (q (w 0xdc238804f025e 0x2ec201bc025003e 0x1a0c611404f83ce 0x3e449c406187da) (w 0x31609788e90352 0x227c175806d0215 0x1bc4040806d8136 0x1f240308f73018a))) (q (q (w 0x2a640c7804f035e 0x7c00a88b303ce 0x5601b80250036 0x13e01b807d0035) (w 0x26d407d87b31a11 0x6bc0888085031e 0x9400a84710a12 0x11d445340618036)) (q (w 0x13c03080859142 0x1b2027c025003e 0x49c378808100fa 0x13c09788e91166) (w 0x11c401b801b003e 0x21201bc025002a 0xdc0dc81ef0112 0x7c012801508e2)))) (q (q (q (w 0xa0c51140158036 0x24742a5897e8037 0x6e00d8d36804b 0x1d7201bc2e9113d) (w 0x218c6d388f70942 0x9ac44f404f9232 0x1b6110889e80c3 0x227a042c225113d)) (q (w 0x88c44f408984d2 0x35e10d889e818b 0x227a07ac2e5113d 0xb7444f40f98552) (w 0x416517889e81f7 0x227a085c29716e1 0x2d4c44f411b9a26 0x566682889e82ab))) (q (q (w 0x227a0b7c2ab113d 0x319444f41739bb6 0x65e4b8889e8323 0x227a0ccce19113d) (w 0x5ec44f412d825a 0x6b614b86c482f7 0x227a0d8c929113d 0x106444f41bb9a72)) (q (w 0x71e663889e8387 0x227a0e5c413113d 0x398c44f41d79ab2 0x7b6707889e83d3) (w 0x227a0f7c3d3113d 0x98c44f420993fa 0x31e063889e8417 0x227a106c2970eb5)))))) (q (q (q (q (q (w 0x215c44f42138512 0x8865c4889e8437 0x227a111cd6f113d 0x1f2c44f422585c2) (w 0x8a614b8930844f 0x2da117c27f113d 0x385c44f40b7852e 0x91e2f9889e8467)) (q (w 0x227a0b3c29702cd 0x326444f41f583ea 0x946142889e849b 0x227a12cc64b113d) (w 0x47c44f425d9b36 0x4e609c889e823f 0x23a2131cd4b113d 0x3e441624269825e))) (q (q (w 0x484049426b8bce 0x17600a805c8127 0x1b7436d8bd31abd 0x2544022874884ef) (w 0x9da022c8bd0c0e 0x24c654427b8ada 0x9de2b382768127 0x3c1c0a4836d0089)) (q (w 0x22d446087fd0596 0x26a42428791002a 0x185c36f4045897e 0x100c26186030e66) (w 0xd74088853d0a72 0x132452284bf0efa 0xa0e00a88d884ff 0x5414180411205)))) (q (q (q (w 0x59e0b380da8083 0x156a13fc56d04fd 0x1060208285802a 0x161a0f2c1e5080d) (w 0x1a7c2ef82899bfe 0x7ac427428b8ace 0x1e142eb886905ae 0xa3e00a86850c0a)) (q (w 0x23a409386e701b1 0x104460828f0516 0x142206cc28300ba 0x1d047d8893d013a) (w 0x193c431409d897e 0x364373809c8517 0x72410a40d98c7a 0xf7a10ac1b90d36))) (q (q (w 0x1b9c147c269127a 0xa0c02e8041042a 0xa0a06cc0d90083 0x364022834f0106) (w 0x85445a40458c7a 0x61c4674083802a 0x254c020804481b3 0x49c04b85ca808b)) (q (w 0x9a446688d31b5e 0x7f20c3c1af0f6e 0x5c20fec375022e 0x48409486fd04a6) (w 0xdd443e827f11d2 0x83c654835d0b86 0x1df44d4890d11ee 0x82090c30f097e))))) (q (q (q (q (w 0x2362010c57300de 0x17c45a41218242 0x100202fc0151176 0x4a65f28bed04ce) (w 0x1b9c31e809d00bd 0x254c00a855b008a 0xdd41c985ce82e3 0x856242879110fa)) (q (w 0x5c400a81671199 0x540d2804500be 0x5406c88b482cf 0x36613484bf0efa) (w 0x6960b38171039a 0x69445d8cb50125 0xd3c0b3826901b2 0x5c425f87170efa))) (q (q (w 0x99c10f409392a6 0x338c6a18d2b096e 0x24c022856705a6 0x232a06cc05d002a) (w 0x36447486e7184a 0x5445a84bf0e82 0x12dc355884e81b3 0x159c1698d43091e)) (q (w 0x206c13d821482cf 0x15f20b8c30f0992 0x23a425f87170efa 0x17431e88c702e2) (w 0x1b9c09040d981b2 0x17400a80d9118e 0x20c02e40d992a6 0x1a32041c0d90126)))) (q (q (q (w 0x5437380830c0a 0x24c06c81b9127e 0x1164a9804500ba 0xecc1d882310d99) (w 0x1df439c86a91952 0x41a041c30f097e 0x232a049c045002a 0x11400a88b504d6)) (q (w 0x240c06f891881b3 0x12fc0418717050e 0x5446388d9090a 0x1b0c02285f90c7a) (w 0x184a06fc2850126 0x2674783814906da 0x2364083c30f1232 0x17e431e8015118e))) (q (q (w 0x12143c886c3008a 0xa1404984c91036 0x15cc5f540df81be 0x5408988d88243) (w 0x362089c6e7008a 0x3b5442740d98bf6 0x22ec01181db0242 0x17ec1354023802a)) (q (w 0x36401181cd11d6 0x44c09782690c22 0x24c02286e701be 0x18f404e88c68047) (w 0x41c463409d8dce 0x121426487911036 0x17e431e8283013a 0x27604986c3008a))))))) (q (q (q (q (q (q (w 0x27404980b30089 0xa3c14140238046 0x254c0208022808b 0x20842f486b48047) (w 0x3a0c0b5805306da 0x1d040938afd1256 0x206c18784bf0efa 0x19c48140418992)) (q (w 0x19e00a88d9069e 0x5403380470505 0x242a023c0150ab6 0x1d84483406782ba) (w 0x66c13b80288127 0xd3c04985e900ce 0xa6264881b061e 0x307c29880130081))) (q (q (w 0x8542bc87c311d2 0x130c25f877d0e82 0xa434986ad0d2e 0x132440d88d9122a) (w 0x5402e86c3061e 0xa646380470046 0x38140e4840710b5 0x8ec14540418372)) (q (w 0x9a40e48127011a 0xa4023805d11b2 0x1144634047802a 0x34da014c029008e) (w 0x296c0d0869d0cda 0xd3c46788d311a2 0x1a741ee8ca8808b 0x11e18785d3041e)))) (q (q (q (w 0x26a400a80451169 0x200c2648a45097e 0x116014802309a2 0x11e48a80471219) (w 0x1df40148045118e 0xa601184bf1352 0x14a022c015001e 0x2bf4009c16b0026)) (q (w 0x23a42988127183e 0x3e00a800e80a7 0x19e00a80bd1205 0x4c284409d8506) (w 0x1df4187835d07da 0x130c5488111097e 0x21f474286ad0e66 0x14c0418375061e))) (q (q (w 0x231c141800f013a 0x1df43a080290bf2 0x4e142800f897e 0x264c0e4840710c5) (w 0xa0c02280298372 0x3e00780150026 0x231c48c80691229 0x4e1418023001e)) (q (w 0x174a022c0231229 0x4c022827502ee 0x231c18784bf1352 0xa0c463829f001e) (w 0x12fc3be87170026 0x1384469400f801e 0x11600a80988027 0x23a2029c2850139))))) (q (q (q (q (w 0x177c21c85b508de 0x22542bc81e10b7a 0x231c007834f01ee 0x1d0402e828300a6) (w 0x231c1418215097e 0x218c1c58b38801f 0x236204cc93d00d3 0x5402e80b38052)) (q (w 0xefa007c00f00a6 0xd5c14082c3060a 0x12fc3be87390d52 0x93c15e8950817b) (w 0x504054872281b3 0x291425f87170bd2 0x206c18784d11006 0x6a054c3730992))) (q (q (w 0x233c52d8255041e 0x13444018a4511a2 0x17c007401b8992 0x2a6054890c80bf) (w 0x134440181470105 0xa0c48a80a98152 0x8c007866b00be 0x6a02fc05d0d86)) (q (w 0x17c00dc8c7008e 0x5425f89a90efa 0x2a2023c2850046 0x3c335805d0d86) (w 0x8c4638283122a 0x54014805c80bf 0x11e02f8283008e 0x1df44d480150035)))) (q (q (q (w 0x6e0238023097e 0x8f2022c283008a 0x6c01180151ba6 0x85454c88948037) (w 0x231c00d800f01ee 0x374c4d7401b808a 0x11e142801a808b 0x544c9893f00b9)) (q (w 0x3c023801b0372 0x12dc15787f88037 0xb245e487f8808f 0x25cc308405f8576) (w 0x231c041837510fa 0xbdc14186270bf2 0x17400d800f0046 0x20c09786108107))) (q (q (w 0x17400d802305ee 0x82c2fa4083801e 0x302c1eb82bf0802 0x1740118beb1b8a) (w 0x20e041801b001e 0x17f415d847710c5 0x1e440d682f70d52 0x2e1c69b40a9890a)) (q (w 0xaec2eb89150766 0xf5c200845f0bea 0xdcc5f58dc51816 0x200c46380a906da) (w 0x179c141866b09a2 0x3c04181ad05ee 0x8c02e834f0036 0x213c7a684768153)))))) (q (q (q (q (q (w 0x189c45d81db0dc2 0x20c0d682f70506 0x1741a7801b001e 0x3a206fc0a90046) (w 0x25940ec84af0242 0x34dc32b8b211206 0xe4268880301be 0x20c0d685e70152)) (q (w 0x8c007834f002a 0x20e141805d0036 0x2a40dc827d1d89 0x8c02e80831a4e) (w 0x1842007c00f0036 0x67200dc2f70a5e 0x1ce413c82d5066a 0xed409985d70b82))) (q (q (w 0x175c46c402382c2 0x6d44b081088107 0x2f9450084008153 0x38f41f640df85a6) (w 0x3de7b7886481d3 0x41e274894505f9 0x1b72084c00f1165 0x4862b381139682)) (q (w 0x2252011c0231119 0x12fc3a084091572 0x51e278885a8283 0x159c0398dff0bb9) (w 0x3aa039c4c91036 0x51c2f480730b6a 0x12fc3a088c70282 0x1b9c12c81210222)))) (q (q (q (w 0x1ce02e809d0212 0x73c504840910b1 0x444039809d0a12 0x17408482590242) (w 0x9640894073813a 0x27402e81090ace 0x1de46af86dc81d7 0x2742b3851f0812)) (q (w 0x1d040758111026e 0x1cc02e8109097e 0x220c2a083f480e7 0x21ac08c81d50066) (w 0x5445a837d0d8e 0x444057803281d7 0x17fc102861706d2 0x8c2f4840d0afe))) (q (q (w 0x1b9c274894503ca 0x13443140238212 0x231c01184e912f2 0x13a44bc88e901d6) (w 0x17403984bf0e82 0x1b1c2604023813a 0x10940c1403383ca 0x22c2508dc70c6a)) (q (w 0x22f4019885905ae 0x27400a8023119e 0x13a44bc88110d86 0x17403984bf0e82) (w 0xd942f283688047 0x1f2447480910222 0x181438e404d835e 0x794057ce270123))))) (q (q (q (q (w 0x424075c09d002a 0x134253802300ba 0x8c02e80730212 0x1366e980239232) (w 0x1ce0fb80b910a5 0x2e403984f30131 0x134011809d12a6 0x11c4249811480e7)) (q (w 0x22fc0f2844b0dda 0x1f5427489791172 0x1340754099835e 0x1cc47480990212) (w 0x8c026805d12a6 0x13c48a4099813a 0x13403988e90132 0x2464011805d12a6))) (q (q (w 0x26c05b4023921a 0x2740f280150046 0x3dbc441404d80ba 0x13e00a88b50136) (w 0x26d402687b10b42 0x8e0118015035e 0x27400a81e50c09 0x9743b48e76809b)) (q (w 0x4240628015049a 0x374c67c40738046 0x1e4437c804d00e6 0x22dc0d78485136a) (w 0x136011805d0212 0x334c6e981e500e5 0x27401183371c72 0x8e026805d0212)))) (q (q (q (w 0x26c02781e5016d 0x5455b89b5013a 0x8c2d0802300ba 0x1ec40f28546809b) (w 0x13425f80150136 0x8e04e802300ba 0x1367a4809b01ed 0x13e098806d06d1)) (q (w 0x1ce00a855b0045 0x3a1476485131d5d 0x1cc203898b0af2 0x8c02e81b9002a) (w 0x37fc536840080e7 0x7cc2de85791aa6 0x6e400a89650ee6 0x8e039802300ba))) (q (q (w 0x1ce01d821b048d 0x228c44181610121 0x2a640078015116a 0x2c9416c40918046) (w 0x1d0413c8237066a 0x4cc39c85d70b82 0x21fc0b083b5097e 0x8c335800f1142)) (q (w 0x3c9c49383688133 0x353c45e40b7840a 0x1c746a78a088173 0x175c4a280b70172) (w 0x185c30288e909d2 0x5404c89750abe 0x27404880231532 0x8341b4409180ba)))))))) (q (q (q (q (q (w 0x2bea04cc56d1ef6 0x125c64987a50312 0x2644748cc3163e 0x1d044bc87c902d6) (w 0x6bc06d83590222 0x8c30484bf09d2 0x228c466809b119e 0x3c00a8067116a)) (q (w 0x5404d89468133 0x213c3638fe2816f 0x2e60118a990136 0x3dbc71486c71291) (w 0x1d0416480b90136 0x2dc30284bf0bae 0x17404880991532 0x7d2048c0150046))) (q (q (w 0x241ff803f028a 0x8ac09482d310a2 0x9640bd88cd013e 0x24442188cb1ba6) (w 0x3c00a88a30046 0x1534213403f80ba 0x232c6e9803f11d2 0x24443588cd1086)) (q (w 0xfe0338015119e 0x16d4355848f15e9 0x1d040f2821f10a2 0x542748979097e) (w 0x350a033c05d0ace 0x214415784b71d36 0x19c4418161164a 0x1d0445a803f0046)))) (q (q (q (w 0x19e02e8015097e 0x13c444181e510a1 0x19c474811903aa 0xfc02e84bf0e82) (w 0x54048886b116a 0x8c5f68d4280cf 0x44428240998ace 0x280409c884f0d06)) (q (w 0x12c43cf86ab09ba 0x79404c848f14d6 0x12fc3a085670046 0x8a05bc4e912f2) (w 0x2e601f805d02ce 0x4a41578aff1d21 0x8c00a87f103e2 0x2e4057805d0ace))) (q (q (w 0x13a44bc84bf0e82 0x4240488015016e 0x3a2057c05d007e 0x126c11a40b79846) (w 0x330c20687ff0bd2 0x4644398b1f10ea 0x22c5c684f102d6 0x8c33580b710c6)) (q (w 0x25144bc84bf0e82 0x6c205bc8e909d2 0x12dc344840d071a 0x1b9c05b82af0066) (w 0x12fc3a084e9128a 0xce361802311d2 0x1a0a05bc67711d1 0x15474840b98c66))))) (q (q (w 0x22c05c8191055e 0xcc05b80a90102 0x12fc3a081af0f92 0x1ca2019c02311d2) (w 0x12fc3a080331ba6 0x19c01f809100ba 0x262019c0af11d2 0x100c00a88c9091e)) (w 0xcc30481110a7a 0xfe02e809d0ace 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220453289410566),(6,299610809315756342266617364505),(7,1523767),(9,614090803521092559198371569696),(10,1581242),(11,8634085152665811779610),(13,9187564044875917434995),(14,1080992568463540238),(15,1581239),(16,1121528812057862258),(17,1966266),(18,1117024655493488672),(19,136901748514982),(20,1121520015158812705),(21,981902925864427635),(25,126456319819808),(26,103372345069028722682322966),(27,106114751537198),(28,128657893703713),(29,1035928528602734689),(30,100058712514586),(31,126458267123744),(32,75264266360652638584315937),(34,1008911877298405409),(35,1085491215993020462),(36,32040334510305875408936983),(37,12323713132860325232651),(38,86443952171191959447527456),(39,100615582703662),(40,981884784526180375),(41,1835194),(42,1941675),(43,128657894621340),(44,75264266383184935540662386),(45,1013416029835419671),(46,2031802),(47,8892344041409454940207),(48,129205167022126),(49,544998783743385687),(50,616566985868115293249096302707),(52,8634058090385043095578),(53,819721656997380128),(54,100616522227758),(55,136903493099634),(57,72846266958293768692572206),(58,616566985867926131068355354738),(59,61964384938171274156474513),(62,1085491218207735953),(65,105557143191584),(66,127004801294382),(67,1035858154019438606),(68,102815813951534),(70,1013430325567782945),(71,2332742040212813377453618920423446),(72,126456320696352),(73,8855491124144945102947),(78,15033909280),(79,118204009807889),(81,100953940049995807582715918),(82,117659959230615),(85,13355960682153648021546),(86,157240297381920),(88,9187564043225643221106),(89,136904298725409),(90,7969682573058819367055),(94,2332638054156539865661869866090524),(95,93469629595694),(96,129665780637790831972638742),(97,108203325485551235583762470),(98,127005875298350),(99,1040455770146414638),(101,34760565381062160053256230),(102,9187523502031762808947),(103,9150566894760553275417),(107,127004935774254),(108,91277847448042775972798509),(109,3154378778),(111,9187564034428744687763),(121,123708011454488),(122,97318121644078),(124,97318256042030),(125,106114751766574),(127,64987621918987124745617555),(130,103915459821614),(131,4464630041924447559767),(133,8855306442478382612527),(134,131956428898385),(135,8302016736098517442583),(141,842264400186425390),(143,123158254698529),(149,25993897478173524536410118),(150,1085468126920122414),(151,1761313),(157,136904768757964),(158,9866182799),(159,968382784086392978),(161,72844274430684240670031904),(162,79724190720046),(164,11806425149669825126432),(165,123314676815753222789103648),(166,157233854021639),(167,100953939995932811852169230),(170,792727003308638254),(171,1013429775878250519),(172,968374537145081902),(178,2292152473086421863684081531125809),(183,58337570675911231357968430),(185,106115422855214),(191,1103501769634365555),(194,119857237680263),(195,594278925786894596283524636705),(198,1085491218207809689),(199,10200997911),(200,1085460978416599086),(201,132504104575136),(202,123160135155913),(203,1044962122311065646),(204,8080516174183534911534),(207,58830448975883),(208,7261682063566002567025611843829807),(213,9150666030035837517881),(215,428),(219,136343804387383),(221,1121523315976249390),(225,1040455773166034990),(227,7932924208294592069678),(229,8597218666330316947502),(232,33853944681715447718035462),(233,72543814300093263236571224),(235,842273745699684398),(242,136904298438801),(244,1085494515199189038),(246,127005875388462),(247,72844680538322124657705006),(249,105563317993505),(252,111234457600773039487164461),(253,222104838832168),(254,130872344585080295169196057),(260,842269897073451054),(261,132503232192558),(265,1085496714423746606),(268,106113140924462),(270,1040455772025577518),(272,842267148361449518),(273,74962256293718159294316590),(274,8892366574258851520558),(275,75264524655623515695046702),(276,72544035498868365467181078),(279,9187564043223428407342),(281,1040437628204556334),(292,8892371075658583056529),(296,75264524556531676421955630),(300,837770147347193902),(301,7342497225312351914061631659786246),(303,190221619183627),(304,102815948431406),(305,106114214789166),(306,123157450194977),(308,704545),(310,12766687287315840819219),(311,100948663637102303664816142),(312,132503030833198),(313,1121520015696437393),(324,75264487744115471537545331),(328,1121528813870252205),(329,792727004046802990),(330,71333560143779537324466315),(333,119854485659731),(336,11142342363015744405542),(342,11806735928831110512672),(343,132503030603822),(358,869297544232173725),(367,136355885252723),(376,134704402956403),(377,16711917781),(379,15705333875),(381,8892172917275247042606),(387,1441187618644951072),(389,123708011577501),(394,6491128712119761822664052644716562),(398,118209782390931),(399,8634112174271494750222),(401,819754100241612915),(403,102816619585650),(405,100616656707630),(408,157232310435847),(412,2332742052908194906570832765779997),(416,1585320401323098144),(432,8855202846491604951089),(435,97318390079534),(439,183625354657799),(447,100954161428939082754998286),(450,981902380739747955),(453,15705260107),(463,1396163716932059174),(478,1585320401323032608),(487,9150666051479267237934),(488,12618090917005437362198),(499,1441187618913452064),(500,1121528812326428718),(501,1657386792259289136),(502,2147663886),(510,53332488683552),(516,123709487816849),(539,534855082932946762949941444752),(545,8043753311868605218931),(555,1441187618644951069),(556,1116998272919207993),(557,9187564043226247241842),(568,119859250954267),(569,132505983885488),(573,409875400350056518),(578,413),(586,70730204191747825176412186),(594,517963990832963606),(601,1040428282355720238),(602,132505379938449),(605,299615343193583924727433928760),(607,432),(612,420),(614,1532018),(621,179771359182854),(623,86445058975836382423367727),(624,74962256289190363632361504),(625,1085496168560328873),(628,424),(629,74962293200719306162569384),(630,58830046847058),(640,15975173128199684227086),(642,69521278376613707965841523),(644,2147696662),(645,8523377665534265466995),(647,1035951072483262497),(648,1085496168560468137),(650,56628540211247),(651,9187564043226246914162),(659,83568722714671),(663,1121528813870391511),(685,15033958433),(689,118211795427475),(690,86445280336765266870788128),(695,53332220182560),(699,123708548259985),(701,14631010331),(703,517972787932479526),(705,463901001343385614),(710,9187559539073843781747),(714,7261716727097430492021553269448794),(720,62126769430560),(723,7018421895296153251793295267594266),(724,15975704552955713871886),(725,1657386792259026961),(728,8043483056850581782560),(733,136904701190259),(735,8634085085595334041626),(739,1842020077893992458),(742,123158188490785),(744,4966629390),(747,35738154827808),(754,9187559539073776672883),(771,463901001410535438),(772,3154378774),(776,1121528813870399702),(785,1585333595798052896),(786,15053083657681976754216),(796,106394622792095407274688544),(800,12987624804171660402720),(809,8634112154473641828406),(810,70730646814484068185931814),(814,1121528813870080169),(816,1117024664419754081),(823,36574175444400737622622240),(826,96723215973969593341706272),(828,851280397144834163),(830,517972787999858726),(837,950359589014364275),(839,544988887064903712),(844,11437526309087952166950),(847,1121520016703488160),(848,1121499123834781831),(849,1585320401255899168),(850,123705863839768),(851,517964540790104090),(852,35737886392352),(875,50029926785038),(881,58830449360938),(882,1085497268072366281),(888,1745010702),(890,886401642377635721902182293551),(894,213856219643910),(895,1121528813870030962),(900,222652312666118),(901,224851335921670),(903,131954281152545),(904,1085491218140495905),(906,35737282281489),(908,136904768389235),(911,981904029939548275),(912,1116976278525190177),(913,503677388429974213412066372579163946541100),(923,40683473846279),(924,35738154893344),(928,3547423),(931,3186983),(935,8892344073303815307297),(940,50032745381907),(942,58829979648070),(946,1085487369849356321),(948,1080969475833340048),(949,33852284366665173325643792),(955,100065222246415),(956,72543851193611646823170163),(958,3547447),(967,517973337956999210),(969,544971293066715168),(971,3547457),(972,8486484121854327742506),(977,463901001410535466),(978,224306009833544),(983,96768433111086),(987,3514703),(992,66497856869814173953056908),(996,3514711),(1002,3514715),(1006,11806461178467179749408),(1008,136355885195379),(1016,1121528813467689120),(1019,157240565883023),(1024,1121520016233603229),(1026,3481963),(1028,5608458752491461664792),(1036,47834259308566),(1037,3449203),(1050,819740904289173527),(1054,157236269940747),(1058,123155504037921),(1061,1859771),(1070,8855486617803384610984),(1071,1396207699544703031),(1078,62126769504273),(1091,981890282352754721),(1106,117659959230487),(1115,1499200),(1138,1558374128561127450),(1151,2029376059480614297610),(1156,869288196302815278),(1165,3357699280767576850446),(1167,183623408468015),(1169,1747449987975569480),(1170,1013428127752462486),(1183,1121528813467205789),(1184,105556270645270),(1186,3481959),(1189,9150666051479267770566),(1191,58030837683970552075911182),(1193,1925234),(1194,132504037228577),(1195,846825948315481241548315213846),(1197,96768164479022),(1199,12282380311),(1202,123158188392481),(1203,11437526296992653131814),(1204,132506722082992),(1210,136904768757913),(1211,3514721),(1212,3481935),(1213,11437499269896189689875),(1218,3449143),(1219,10402258976),(1221,105563586494497),(1222,62128917250080),(1225,12886179873),(1228,3481903),(1229,1053965470992777249),(1236,3547439),(1239,1008926176184057889),(1242,3514655),(1243,136905573982361),(1245,9150593972441799458873),(1247,106114953125934),(1248,106114751733806),(1276,8634112177563386011744),(1277,1008926173768187931),(1290,1085496168627437740),(1293,1040455771018895529),(1295,32340684347767820887670790),(1298,3416435),(1305,123158188458017),(1316,118211594215559),(1320,123709622509772),(1321,136904298930380),(1325,8634112159971199967296),(1329,1914056233065988110),(1333,132506252378321),(1334,123709555318944),(1340,14564253847),(1341,1288079524898250777),(1345,132504104607790),(1352,1121520016703504534),(1356,132506251927705),(1361,8486322008206566809616),(1371,3506368),(1384,1085494518957400233),(1391,106115422724249),(1398,123708011675801),(1401,100954161428872561898864654),(1406,1288077325875019802),(1422,85772108693537),(1429,3210111812980367835146),(1452,27506272508045244336586758),(1468,9187564043226314358984),(1487,1085495067505336465),(1496,132504104468625),(1497,132504104444049),(1500,8855473083357954695207),(1504,127008761258150),(1514,132504104468526),(1522,136903762043084),(1524,1044962122311344342),(1525,136905372786904),(1537,103916399558813),(1543,106115422879917),(1550,13208413748962376736809),(1551,1288077325875019790),(1564,1179663),(1568,1121528813870399686),(1572,136904768463029),(1573,1657386792259428400),(1576,972895730300936330),(1581,1747432393037717551),(1583,123709890822301),(1585,1819489987075645487),(1595,106114214731921),(1600,67707852753721205614714937),(1603,1117015860943790113),(1607,1035946125889290383),(1624,127008760782983),(1626,8486511180284925698087),(1630,136904030486741),(1643,123159664599129),(1648,56826413423925238221193362),(1652,1040455773099180166),(1656,119857237205085),(1661,96768432914478),(1669,56826413423925238221193367),(1671,106115422920864),(1675,123159933321309),(1676,127558852501670),(1680,136349106503695),(1681,1121530463741853863),(1688,9039918025895102906524),(1694,544971292731113504),(1699,15704219723),(1710,132504104697902),(1715,8486475169636828758150),(1720,1121528814071316649),(1725,132504104632497),(1727,157233317101590),(1733,1008925627905581208),(1740,12765664862997775466522),(1742,1013430876934512797),(1743,74962293200719305290121384),(1746,9150638968851158327395),(1747,15435751495),(1749,132503030800430),(1755,9150666051479267508390),(1756,136354877808745),(1762,136905574195431),(1769,1794162),(1770,106115557187752),(1771,118209782366361),(1772,842273747646120104),(1789,3408064),(1791,16711819465),(1807,123708011577497),(1815,1008926170479853643),(1816,118761685925911),(1819,1116998271174115361),(1830,1504258906229653551),(1831,1396163716999208998),(1838,118207768879242),(1858,136905574064281),(1864,1085497267669303441),(1868,123705595469969),(1869,1121528813467541680),(1870,1396207697397170198),(1880,213858702778378),(1883,123155772473377),(1890,1121528813467697312),(1907,222654258888719),(1926,1010267275345448851108805279782),(1931,12282282007),(1939,3288653839),(1943,1121528813870096557),(1950,108203104088588605979025455),(1956,1288077325338148889),(1962,1080983767806246939),(1966,842273747645841542),(1977,981868291314892833),(1982,7969808679346547925142),(1999,1288149350665551919),(2015,103371644061172647422779414),(2016,869297544030847121),(2019,869293696008650897),(2028,74962256293718160435380270),(2042,8486466127797655748697),(2046,8117436682278578372756),(2052,127005875372078),(2056,1121523315305406631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2526713 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2022033c0150ac9 0x1347a4894f03ca 0x137c55b89b50136 0x5455b89b500ce) (w 0xcc048804d80ba 0xce01f88e9013a 0x80a01fc9690275 0x31412c82f70426)) (q (w 0x3c4598197045e 0x272033c0230c4e 0x8c02e80330a5e 0x24402688e88123) (w 0x174313806712ea 0x19e04e80230066 0x145c1f486ff0405 0x174011845b14d6))) (q (q (w 0x159c2bc88e9009a 0x19c22d8a6b0162 0x8c019805d013a 0x11c4353874e8067) (w 0x3b140f287f10b36 0x8c00a895500a6 0xcc13481b900ba 0x8c00a8954809b)) (q (w 0x374c02c825080a7 0x112c022405992a6 0x16472689531336 0x9a428784e912f2) (w 0x28cc01084af00de 0x540dc8993127e 0x8c026800f1166 0x8602e803300a6)))) (q (q (q (w 0x1bfc03a82490405 0x264c49f8a330042 0x6e44598053009a 0x3c00a805d0066) (w 0x127c347400f8046 0x86489885b002b 0x255c7df840d1fe9 0xce06081ae8047)) (q (w 0x243448a8da70afd 0x1361c7800e808b 0x2362029c6eb001d 0xc6c0074059855a) (w 0x19e190800e80bb 0x3a037c3c3001d 0x1ba400740758792 0x186030800e8123))) (q (q (w 0x3a04cc3a9001d 0x5f4007409d8302 0x2be0bc800e8153 0x3a058c3ab001d) (w 0x5d400740b7878e 0x3061d6800e8173 0x3a074c4cd001d 0xc9c00740eb874a)) (q (w 0x426130800e81ef 0x3a044c089001d 0xe9c0074113878a 0x466192800e822b) (w 0x3a090c3a3001d 0x303c00741298796 0x46e08d800e8263 0x3a099c13f001d))))) (q (q (q (q (w 0x338400741379a16 0x4ee68c800e8273 0x3a09fc16f001d 0x3764007414182e6) (w 0x57656f800e828f 0x3a0b0cdd5001d 0x66400741679096 0x5be7e0800e82d7)) (q (w 0x3a0b8c1d7001d 0x300c00741738cba 0x9e013800e82eb 0x3a0bbc1ef001d) (w 0xbec00741798412 0x5f6687800e82f7 0x3a0c0c221001d 0xb340074183844a))) (q (q (w 0x65e7ae800e8313 0x592007c6a1001d 0x13412d4165809a 0x66e02683148333) (w 0x122006c04d0019 0x13405e4049809a 0x3543298696809b 0x9a05ec11d01a6)) (q (w 0x179401340d38656 0x6766d2890a81ab 0xc4628871f1491 0x696002802b12b6) (w 0x23dc2ab85530671 0x6b6678889507fa 0x30e06189671155 0x1902055c0ab1219)))) (q (q (q (w 0x23da0d8c1df03c6 0x1654478416582ca 0x7563ac8198839f 0xe2c2f4804b029a) (w 0x246447b890d122a 0x1edc25f87410122 0x22cc2748805035e 0x26ba025c05301d2)) (q (w 0x47c0e6850f030e 0x240c029804b1166 0x2dc0d6891c8097 0x60c0e58a14830f) (w 0x6b60b08d5c8307 0x7520e5ca831ae2 0x243448a838b0bd2 0x1d0441e84e9100a))) (q (q (w 0x1d040a681d5897e 0x22cc47b80e9097e 0x3a20ebc09100a6 0x6bc09387c907a2) (w 0x22cc5ea850f135e 0x12c0eb81b904d2 0x84470404b80a6 0x215400a88da8043)) (q (w 0x248c26584ec802b 0x1d6438586fd0f4a 0x112c351883d0c46 0x12fc3a08021002a) (w 0x51a00ac4850fc6 0xc0ac81a51b56 0x2c00a800382f6 0x22005c03b00e6)))))) (q (q (q (q (q (w 0x2a00ac0af0172 0x198448e807312ca 0x244025801f00a6 0x25c20885d08017) (w 0x9a43ac883d0332 0x24044fc8e2f00c6 0x2c47c88eb11f6 0x12fc2748741100a)) (q (w 0x2e07480530122 0x3e084800f0301 0x12743ae841103a9 0x2464486891511ee) (w 0x11f2010c09100a6 0x12bc332807908e6 0x2418e80df0406 0x2154157817908ba))) (q (q (w 0xee00180d3013e 0x112c2f4836f0331 0x112c3ac890d00e7 0xec41e891500f3) (w 0x6bc3db84bf0e82 0xee04884e9100a 0xf4413685c70295 0x1e441e890511c2)) (q (w 0xec47b883d0d46 0x1edc3e487d5100a 0x6bc27487410fc6 0x8404884bf090a) (w 0x2e025800b00a6 0x1034267844b08f5 0x9a401c850f135e 0xe641e80728043)))) (q (q (q (w 0x13a44da87b7100a 0x23ec71781af0eb2 0x8400588f911d6 0x12c00f80530122) (w 0x33c1ad400b81d2 0x142010c05b14f6 0x6bc4da81b50dae 0x12e04086d68077)) (q (w 0x26fc02dc06f15d9 0x23dc055891480f3 0x24427488050496 0x9044ad40ab80a6) (w 0xb7a067ca151b3e 0xebc033834d01fe 0x175c1018e5d01fa 0x42415d8dab0cea))) (q (q (w 0x37e24287910112 0x20d207fc67907e1 0x6bc4da81b50076 0x270411680be8077) (w 0xc2c01d414b99f6 0x16c45241599c3e 0xdc3bc8c8f0406 0x56409f80fb1382)) (q (w 0x52c04081b50222 0x8a07dc1af136a 0x1e409988e9114a 0x2fc67d802d0062) (w 0x1e44524023800a 0x20401581b502b2 0x2ac48e80fb0046 0x2c0d787c9136a))))) (q (q (q (q (w 0xaec035402380a6 0x246406182050f5e 0x1641d780c10602 0x251401188d9122a) (w 0x12fc27487910efa 0x2ac48e8091090a 0xae54181828047 0x22cc016cd3d11b1)) (q (w 0x8c01581830576 0x8e04880ab123a 0x26d44748c1f1165 0x8c074402b835e) (w 0xc6076817e8047 0x10242bb81851acd 0x2c401140598ad2 0x23641b0802c80d7))) (q (q (w 0x20402c8d21021e 0x6cc4748111031e 0x2c2d388b30a12 0x26d4035802302b6) (w 0x14c04881af0faa 0x8b454c8184805b 0x33ec3bb8dab031e 0x6cc0408191017e)) (q (w 0x26d40ad800b0a12 0x1ac029802d035e 0x8fc3d740238046 0x8c074402d8486) (w 0x26d457e88b28047 0x1a9a02cc8e9035e 0x246405185950352 0x177c2f1859b091e)))) (q (q (q (w 0x49c02980330a82 0x9a40dc800b17aa 0x1edc011812f1166 0x2442748945035e) (w 0x1c3c083890c80d7 0x1c42051c269122a 0x28a023c1b9008e 0x1ac023891d0122)) (q (w 0x232011c00b0046 0x8c074406b8152 0x1e603c8b1c8047 0x4240be82630405) (w 0x1ddc74e8292811b 0x12fc3be83ed0102 0x2a6459818f0147 0x2ae47b83d11219))) (q (q (w 0x6e42ef82890bc5 0x30c0e580468187 0x2c01181d70122 0x15e4452803281f7) (w 0x8c07d80530a82 0x75c09782690016 0x351c6cc402381d2 0xe246eb887c8067)) (q (w 0x3041d788d90e72 0xe2c2c840fb803e 0x9a405584cf034e 0x23dc0d787d50f92) (w 0x22c250831e820f 0x2440ea80e88117 0x26d40b881110662 0x22099c023035e))))))) (q (q (q (q (q (q (w 0x224099413f80da 0x14c074810711ee 0x4d428241078122 0x13e1c4887d009e) (w 0x1ebc036835f0a09 0x46402786a90576 0x236448e812f01f6 0x2252027c01f01d2)) (q (w 0xaec0ba8cfb0096 0xebc1b185d70656 0x80c19583628097 0x6fc44a80750252) (w 0x7c46c80c10096 0x3ee02288e88097 0x4ce07a8367028d 0x5e43d7806d032d))) (q (q (w 0x12c04588630266 0x13a44a2804f039e 0x244029810701d2 0x237a025c0231232) (w 0x23dc13488e10072 0x1edc3e488050156 0x13a40888053136a 0x3a418e8365035e)) (q (w 0x3c10181470192 0x8c06980910212 0x348c1a4858c8073 0x9cc432404f86c6) (w 0x7242ba8579108e 0x2c06181c5037e 0x3a402780c08117 0x12c01c80e901aa)))) (q (q (q (w 0x3e46cf40398046 0x2382025c1090656 0x1e6448288ef00c6 0xc7c24786870cae) (w 0x33c0018081123a 0xd8c02e820b032e 0x42404480530096 0x8c01c80e90496)) (q (w 0x1d6403940038122 0x2344465844b107a 0x6bc3db89b5119e 0x13aa025c4e9100a) (w 0x13e1d785d70576 0x1b41af850501f5 0x30408c8177040a 0x4b4029804b009e))) (q (q (w 0x7c02380910006 0x8c005803901d2 0xd3435d8a6a8007 0xd9407c80dd0d0e) (w 0x15408a80eb004e 0x2c084800f0406 0xd92007c02301a6 0x175c15d8cfb015a)) (q (w 0xebc0d7804b136a 0x7c02380910182 0x8c005805301d2 0x12e01c8003001e) (w 0x294c2008cbd0bb9 0x2414a86650cf6 0x1b474d8cfb007e 0x5dc10581470242))))) (q (q (q (q (w 0x3c025805d0232 0x2c01c800301a6 0x4428440038046 0x3e0d789b50366) (w 0x461b587f70235 0xe60ad895f0a11 0x12e011803f8006 0x2e4057813f0021)) (q (w 0x236402581bf112a 0x6bc4da8003003e 0x3c5c28440118046 0x7540e7404f80da) (w 0x13c0cb809d0a0a 0x56c284800f0222 0xc08c84e9128a 0x3e01180910022))) (q (q (w 0x1ac0e7838b1b31 0x2514007812f04d2 0x2c0d784e90faa 0xc0ad8023003e) (w 0xfa007c0e90122 0x8c00f800f008e 0x82c0aa40118016 0x3c008805d0232)) (q (w 0x3e0018023020e 0x4bc029808b0929 0x244011801f0096 0x3a4007800302b6) (w 0x4406a80f68023 0xe2007c023001e 0xc00780470132 0xe011801f0016)))) (q (q (q (w 0xbdc00183cf0301 0x14c0c3400b8122 0xfca007c9151206 0x86408640118362) (w 0x446788639077a 0x25dc481800f00a6 0xfc2007c091035e 0xfb4040822301f2)) (q (w 0x3ac02988b302ae 0xc04882f7001e 0x6e407583f2801f 0x1f7448e400f801e) (w 0x8e25f87970023 0x2041bf40399166 0xfe02980030446 0x35c101833302c9))) (q (q (w 0x142c4a58403007e 0xc33785410aa6 0x14c0d787b705ee 0x246401fcd3d06ee) (w 0x22cc4748039123a 0x42446c8903004a 0x2362012c00f0122 0x4625f87970022)) (q (w 0x23dc0fd883d0e11 0x102444a83bb029a 0x34f4436828110c6 0x5240d789b506ee) (w 0xe625f879711b2 0xe4474885f19d1 0x4446c891d06ee 0x9448c80531166)))))) (q (q (q (q (q (w 0x12fc3be82f70006 0x2c06480050122 0x81434c4011801e 0x22cc67488d9123a) (w 0x3c008812f04d2 0x12fc3be800b000a 0x3a4048800305ee 0x2e0df8894800b)) (q (w 0x58446c802302ea 0x59c1d780c71166 0x3e00180050182 0x345a008c15103e5) (w 0x240c08683bd0362 0x3cc01088b28047 0xfcc01181e7112a 0x25dc4da80ff006e))) (q (q (w 0x8625f877d035e 0x8403381410405 0x814007812100a6 0x8cc04882f71b6e) (w 0xfca010c0050006 0x3c09080210372 0x9607a813c8043 0x6ac459803f1239)) (q (w 0x1e5c2eb83071376 0x53a01cc8d9097e 0x20448e810d12ce 0xe415d8cfb02f2) (w 0x1df40d787b711b2 0xc6db8205097e 0x15a40a9403985ee 0xd7422c811103d6)))) (q (q (q (w 0x249201fc8b306ae 0x28c3bc80a90222 0xd0c01c803f0ed2 0xc0400483230402) (w 0x8141e784bf0efa 0xe617b80031b6e 0x11642b4898d1375 0x1504459891906ae)) (q (w 0xe407780e70a72 0x81425f877d0602 0xe617b80031b6e 0x23a401fc39f1165) (w 0xc6db82050072 0xbdc010800f0602 0x12fc3be800500a6 0x9405f40398122))) (q (q (w 0x7fc06b84b30646 0x1400780030072 0x36dc102839e804b 0x24417b84bf0efa) (w 0x9a400783010006 0x4201cc0251166 0xc8c07a80e101ce 0xe40ff84b3005a)) (q (w 0xc01080250372 0x160748005001e 0x1400185110359 0x36ac271400f80c2) (w 0x863c988d88023 0x1f041a687e100fd 0x96080840918be 0x12d2010c0211165))))) (q (q (q (q (w 0x21f443186870ac6 0x240c006809f01be 0xc0e1818111ee 0x62c1bb806105ee) (w 0x154372802511b2 0x44101808901d6 0x14c0e181810212 0x3c001800505ee)) (q (w 0x36459891d00c2 0x46030805300ae 0x123c034816311ed 0x37c3438e91112a) (w 0x23640e1818100aa 0x1417b8053001a 0x44030800f0006 0x393c793802a801b))) (q (q (w 0xddc25f8d3d0efa 0x23a448e88d91166 0x3608a800f001a 0x6e45ea80470ab5) (w 0x36002800d001f 0x58448e83af0041 0x14060800303d2 0x7a40d64011801a)) (q (w 0x860068003000a 0xaec1ab82050f5d 0xddc25f8d3d0efa 0xc0446c88b3123a) (w 0x3c00680110042 0x2c4002c0e9000a 0x23640fe88b2801b 0x3b429f400f897e)))) (q (q (q (w 0x150421b401181ca 0x8c08686410ade 0xdc3bb810f1206 0x8608881af12ee) (w 0x225446c81b708ad 0xaec01080151166 0x70c05f8cfb018e 0x169c0d988e90102)) (q (w 0x140ad80030a12 0x26d402982f7001a 0x12fc3cb81af0faa 0x2ec5cf40218122) (w 0x2944481402397aa 0x23641bb89690286 0x14e430585410046 0x39467d87af0022))) (q (q (w 0x164001815501da 0x55448e813d1166 0x34002815b19f6 0x34f448e40118042) (w 0xaec54188b311b2 0x52008c0210022 0x2422010c003079e 0xcc37888550102)) (q (w 0x9a40ad8127037a 0x8e0d787d51166 0x8c0b5803700f1 0x8444a81c11206) (w 0x24400882f7001a 0x544c94021800a 0x24417b8021079e 0x8600880050006)))))))) (q (q (q (q (q (q (q (w 0x552011c04712c9 0x8c2e682af0172 0x6e40108bd5008e 0x3a400680050022) (w 0x3f6450d9008800b 0x36001800502ce 0xda401781c719d1 0xbdc568821d028e)) (q (w 0x31403081090112 0x460018005001a 0x314008817703d9 0x3a40018005001a) (w 0x3c435d8384800b 0xd32006c067069a 0x14f429f86d501c6 0xd447b401180ce))) (q (q (w 0x229436d87c91b16 0x3f41a581af0802 0x18b4008800d0206 0xbdc0dd82030c1a) (w 0x3ac029810900c2 0x3c2006c003000a 0x1b741a58be90a5a 0x19c006860b0db2)) (q (w 0x18417b81bb0406 0x360848003000a 0x20a008c0771871 0x1ffc0fd81f905a2) (w 0x3d5404b870b0e12 0x10c1ad83730022 0x14241f6877d101e 0x236425f84851166)))) (q (q (q (w 0x1b542008443014a 0x1b0c2fc860d0c5a 0xfc402980c90666 0x1aec06e811101d6) (w 0x18417b81bb0406 0x4600281090006 0x443058a790db9 0x19c00680dd069a)) (q (w 0xbdc0dd820301d6 0x18400281090006 0x2bcc028400d840a 0x6bc48183ed0f6e) (w 0x140f2801180c2 0xd2c05a80218076 0xbdc0dd82030db6 0x14029810900c2))) (q (q (w 0x42011c0810006 0x82008c56d10ba 0x14c04480231cba 0x20405080110102) (w 0x18544ad8ce90806 0x224029800d0c1e 0x18417b81bb0302 0x2462006c003000a)) (q (w 0x1214481880f1896 0x367417f40118576 0x2152010c40918be 0xdc079884914f6) (w 0x1da400786a48047 0x123c34f85ab0046 0x22cc4da880f07d6 0x8415d81af090a))))) (q (q (q (q (w 0x14c00889190ace 0x183c5e0861719d2 0x6ec101800d01f2 0xc002806105ee) (w 0xa6c40c400d8212 0x23a420188b3024e 0x2140e1861500a6 0x3e03082f70006)) (q (w 0x734008c0291205 0x340dc808d11b2 0x360588005001e 0x3e67d80810055) (w 0x240a010c1750271 0x8e0d1859b07fa 0x2f942b3854100f6 0x9609480050a72))) (q (q (w 0x81425f877d007d 0x38401288e919d2 0x30409b83010d16 0x31c01082030252) (w 0x34001809105ee 0x414040801c8043 0x27ec00b401d8406 0x14e42a08341002f)) (q (w 0x7406081370d16 0xbdc06380211a2e 0x6bc4bb800d0006 0xfb200ec0530122) (w 0x51404087791c62 0x5841ec8009020a 0x3142012c0050ace 0x80c14687af2022)))) (q (q (q (w 0xbdc0638025000e 0x1e00285670006 0x30409b868b1521 0x34002801d000e) (w 0x1e048802100a6 0x80c060828d001d 0x24417b80c7000e 0xfa007c00d0006)) (q (w 0x814007801d8602 0x1c3be88e919d2 0xc04882f7097e 0x159c0388022800f) (w 0x1b6c2a0800917ca 0x81401f4009800a 0x1df400488e919d2 0x19c1a18345097e))) (q (q (w 0xc03a80c10602 0x26006800702ce 0x26dc2b381d31901 0x307c474400f8a82) (w 0xaec67d8081001e 0x236436d85d707ce 0x22cc1d7806f0692 0x12fc3cb81af136a)) (q (w 0x345c1fe8016801f 0x33a44528e9c802f 0x150400b85671d0a 0x30418083450db6) (w 0x22cc25f877d001e 0x1c004809102ce 0x34001800500a6 0x1f5468b88e4800f)))))) (q (q (q (q (q (w 0xc44db4009835e 0x45c0048a9110fa 0x23a40ad85090222 0x22cc0d789b515fa) (w 0x14c00a809102b6 0x32c2003c005000e 0x2604280bf02ce 0x5d4007c01d0181)) (q (w 0x9a425f877d040a 0x7608f85cc802f 0x5bc0b08aed1639 0x7405980218372) (w 0x31c6748203002e 0x1c097809105ee 0xc002800d0012 0xcc0108886802f))) (q (q (w 0x80c3ea8015003a 0x24417b80c7035e 0x9a400b815b00a6 0xc0068009000e) (w 0x9a403a800e802f 0xbdc0978ce9040a 0xa400e400f8006 0x236425f877d001e)) (q (w 0x1c0dc801702fa 0x14001800d0012 0x34c4742400f8122 0x5400e898b0af2) (w 0x5c0be800f00a6 0x3400480070372 0x1e0748003000a 0x19409b80e502a9)))) (q (q (q (w 0x3cbc1388dff16f2 0x89c0b982030522 0xc04880e905ee 0x361a28dc48013) (w 0x99468b85b10b7d 0x56c00a801b11ee 0xabc2a0800d0182 0x8046248a1517d6)) (q (w 0x4ec11380850012 0x189c04882f700a6 0xc002800701d2 0x1c0628026800f) (w 0x21a001c003000a 0x92c00188b30136 0x24546dc8f3c800b 0x22cc48c8007921a))) (q (q (w 0x1e00388b28013 0x24427489450011 0x29ec43e40098006 0x31dc45988f7112a) (w 0x3608980b70406 0x4c2007c2f507e1 0x34007820305de 0x3602981af136a)) (q (w 0x6bc4da80b71f3d 0xfc41228718801f 0x18dc17886d8802b 0x3ff40f3819505e6) (w 0x541018f9f0216 0x3c060813901c2 0x6bc4da8053001a 0x1600180050012))))) (q (q (q (q (w 0x265dc81ab1c9d 0x228c006c0490365 0x13844a0809b119e 0xc55b89b50c7a) (w 0x3600683ec801f 0x1bd446840158136 0x3c46788d71146 0x138400184e9128a)) (q (w 0x1400980050006 0x244003400f8006 0x3c13488b30012 0x13a42648945130a) (w 0x52003c0050006 0x233c55b89b50c7a 0x2600180051146 0x21ac474856d0a79))) (q (q (w 0x23c0888117024e 0x195430d84030196 0x83c00488d10342 0x1c00288cf1146) (w 0x168400184e9128a 0x26d400a40098006 0xc48388af156e 0x3e31e80050012)) (q (w 0x2f409183bb143d 0x1aa411487390586 0x32c06c8723009a 0x15fc5128999128a) (w 0x24c4878dfb09d2 0x241c5dc88d3001e 0x140018009115e 0xd5a004c0070d86)))) (q (q (q (w 0x222a007c30506da 0x83c5518cb503ca 0x1044cd40138006 0xdcc1888095143e) (w 0x3c150835d054a 0x6fc0e480131c9e 0x49c46c82cb039a 0x266445982690006)) (q (w 0x244264898509d2 0x1c00280090e1e 0x1dbc0cd8692800b 0x287c000812b0d62) (w 0x84423281d08003 0x2664153878f0dc6 0x26d4006400789d2 0xdc41ab4009835e))) (q (q (w 0x30740fd400d860a 0x95c12785e90e12 0x160c00480bd0246 0x206c274894507da) (w 0x13244c2820f001a 0x3c32006c0030136 0x48c11c82570e16 0xfb43038583017a)) (q (w 0x83c30084c91036 0x26c007c4e9128a 0x19ac006819d1226 0x22cc006c90d0006) (w 0x3a009c0050122 0x19ac04d80090bd2 0x243400180098d86 0x3e00280130122))))))) (q (q (q (q (q (q (w 0x109411c870b0c49 0x15fc33e82a50032 0x3e00788b28027 0xf8c11b82790ed5) (w 0x255405386070b06 0x19ac30382bb07ee 0xd74182809b0372 0x22cc093820f06b6)) (q (w 0xc264898504d2 0x160078005121a 0x1bc1f882bb0a29 0x168446c400f921a) (w 0xc459800f1232 0x298c274400f800a 0x5e08e897a802b 0x23fa00cc06f07e1))) (q (q (w 0xfb41278257040e 0x13a44cc8015054a 0x5619980030136 0x15b444581dd1ef9) (w 0x3ac4474887302be 0x307c0d98111022e 0x6e0d789b507da 0x6c14e80171dcd)) (q (w 0x1c546318c5b10b2 0x5415d8019119e 0x3c0028333001a 0x241400184c9130a) (w 0x2400640158122 0xc00a8091001e 0xf8c46c40099166 0x287c48a400d9c9e)))) (q (q (q (w 0x5c04a88d906e6 0x13244c283331c9e 0x140dc826902fa 0x243430387a3041e) (w 0xc04880091166 0x22cc0068268801f 0x83c00784c9130a 0x6e4002817d121a)) (q (w 0x1600180091166 0x1052004c003130e 0x122441e842109b6 0x361c588f7123e) (w 0x307c3db85f900a6 0xfb4091811d0006 0xa9a007c1af136a 0x26c0074015943e))) (q (q (w 0x22cc04880030012 0x12fc2d486088013 0x22dc004400f8136 0x242d088b6802f) (w 0x184200cc9190006 0xbdc3138c41019a 0x6e00c80090122 0x67c0098205004d)) (q (w 0x182406d89a901a2 0x23444678a5b097e 0x76361801f0136 0x67c00382990025) (w 0x12fc4d480d10bd2 0x1b0c15e89150027 0x26c00780db0c12 0x86048866b121a))))) (q (q (q (q (w 0x316c3a382170029 0x8400e40158586 0xc00d80910cd6 0x3200dc0190012) (w 0x3604d838b0e6e 0x1edc4da85f900a6 0x182406d80d1035e 0x76048851b0006)) (q (w 0x12ec09283810029 0x247448a88e919ae 0x26c25f89a91206 0x34445b800f003a) (w 0xd3c048860901b6 0x642fc801b0cd6 0x149a00ac0030012 0x218c02f800d03d6))) (q (q (w 0x6bc3db89b50bf2 0xb2430480db01a2 0x2440298017001e 0x2400c8003002a) (w 0x140415e8012801b 0x36c30489131216 0x2007c4bf0136 0xa642bf80450822)) (q (w 0xaf4161819f000e 0x243448a85010bd2 0x182406d80d1001e 0x1e5c335834f0136) (w 0xc264881b097e 0x3400c80090122 0x246a000c0170036 0x97c2a28b2b0926)))) (q (q (q (w 0x1294136809b1032 0x23dc48c891d099e 0x6bc3ea87c9136a 0x1e13488b3024e) (w 0x6e475b816f0405 0x6247e388448013 0x6e40be800902ba 0x26d42bd8d7e8013)) (q (w 0xd4536400d835e 0x7946ff8f73097a 0x24006880102ba 0x49c0dc88d90b76) (w 0x9a40d787c91166 0x1c02980030002 0x26001800100a6 0x40e683db0021))) (q (q (w 0xc0048053000e 0x2ec475b40078002 0x9946bd40098372 0x6e40048bb30312) (w 0x63402d82028013 0x360dc8193163a 0x1f400680b707e5 0x40dc88d90012)) (q (w 0x119c2c54009800e 0x103c5958b5904de 0x1c8454c8e36801b 0x2fac0068545190e) (w 0x5a40b688190a82 0x133c25287b70faa 0x14c3b281af0de2 0x1c00483db0136)))))) (q (q (w 0x9a445981270006 0xf400140078002 0x4003800502b6 0x156a003c8b7000b) (w 0x2c0004009803e 0x149c74c88628017 0x2400581c904d2 0x40028003000e)) (w 0x1d2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h39 h55 h59 h61 h62 h79 h92 h95 h123 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3801,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z910 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z300,Z3945,Z300,Z300⟩,(R u18 Z1087 18),(R u39 Z1962 39),Z2904⟩,⟨⟨Z491,Z4139,Z491,Z491⟩,Z1235,(R u34 Z2135 34),Z3319⟩,⟨Z664,Z1407,Z2273,Z3591⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,(R u65 Z116 65),(R u65 Z116 65)⟩,Z960,(R u34 Z1800 34),(R Z2670 u50 50)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4034,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R (R Z1151 u31 31) u55 55),(R u39 Z2021 39),Z2947⟩,⟨Z528,Z1267,Z2179,Z3395⟩,⟨Z721,Z1478,Z2333,Z3637⟩⟩,⟨⟨⟨Z194,Z3884,Z194,Z194⟩,(R u82 Z1000 82),(R u98 Z1840 98),Z2719⟩,⟨⟨Z399,Z4061,Z399,Z399⟩,Z1186,(R Z2062 u103 103),(R (R Z3016 u114 114) u126 126)⟩,⟨(R Z563 u79 79),(R u82 Z1319 82),Z2223,Z3467⟩,⟨(R u15 Z781 15),(R Z1526 u62 62),(R Z2378 u126 126),Z3716⟩⟩,⟨⟨⟨Z244,Z3916,Z244,Z244⟩,Z1051,(R u34 Z1906 34),Z2782⟩,⟨⟨(R u65 Z440 65),Z4119,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1212,Z2094,(R u127 (R u125 Z3161 125) 127)⟩,⟨(R u15 Z621 15),(R (R Z1388 u92 92) u95 95),Z2252,Z3540⟩,⟨Z816,Z1620,(R (R Z2485 u111 111) u128 128),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3813,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z924,(R u39 Z1753 39),Z2624⟩,⟨⟨(R u15 Z308 15),Z3952,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u82 Z1107 82),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z506 u66 66),Z4155,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1242,(R u98 Z2151 98),Z3325⟩,⟨(R Z668 u79 79),Z1413,Z2294,Z3596⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z964 u81 81),(R u34 Z1811 34),Z2679⟩,⟨⟨Z360,Z4041,Z360,Z360⟩,Z1156,Z2031,(R u125 Z2957 125)⟩,⟨Z532,Z1277,(R (R Z2195 u47 47) u59 59),Z3424⟩,⟨(R u15 Z726 15),(R u125 Z1492 125),Z2344,Z3665⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3896,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1021 u92 92),(R u39 Z1855 39),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z406,Z4068,Z406,Z406⟩,Z1190,Z2068,Z3089⟩,⟨Z588,(R u82 Z1332 82),Z2228,Z3493⟩,⟨(R u15 Z785 15),Z1532,Z2446,Z3722⟩⟩,⟨⟨⟨Z262,Z3924,Z262,Z262⟩,Z1063,(R u34 Z1917 34),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u65 Z447 65),(R (R Z4123 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1216,(R Z2111 u97 97),(R u127 (R u125 Z3165 125) 127)⟩,⟨(R u15 Z631 15),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2256,Z3546⟩,⟨Z820,(R Z1630 u31 31),Z2499,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3829,(R u1 Z99 1),(R u1 Z99 1)⟩,Z936,(R u39 Z1765 39),(R Z2644 u123 123)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3958,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,(R u82 Z1115 82),(R u39 Z2013 39),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z512,Z4159,Z512,Z512⟩,Z1251,(R u98 Z2158 98),Z3333⟩,⟨Z694,Z1452,(R (R Z2302 u47 47) u61 61),Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z971 18),(R u98 Z1826 98),Z2690⟩,⟨⟨Z377,Z4048,Z377,Z377⟩,(R (R Z1177 u95 95) u119 119),Z2054,Z2969⟩,⟨Z546,(R Z1286 u81 81),Z2205,Z3439⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1501,Z2356,Z3682⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3903,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1032,Z1872,(R u125 Z2743 125)⟩,⟨⟨(R u1 Z417 1),Z4074,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1197,Z2077,(R Z3094 u59 59)⟩,⟨(R Z612 u92 92),Z1343,Z2233,Z3500⟩,⟨Z789,(R Z1548 u126 126),(R Z2459 u47 47),Z3735⟩⟩,⟨⟨⟨Z282,Z3931,Z282,Z282⟩,(R Z1071 u81 81),(R u98 Z1937 98),(R Z2880 u55 55)⟩,⟨⟨Z455,Z4129,Z455,Z455⟩,Z1223,(R Z2116 u97 97),(R u63 Z3269 63)⟩,⟨Z638,Z1398,Z2262,Z3560⟩,⟨(R Z824 u79 79),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2525,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3835,(R u1 Z103 1),(R u1 Z103 1)⟩,Z948,Z1792,Z2652⟩,⟨⟨(R u39 Z319 39),Z4025,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1130,(R u39 Z2017 39),(R u125 Z2943 125)⟩,⟨⟨(R u15 Z519 15),(R (R Z4164 u62 62) u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1260 u17 17),Z2166,Z3341⟩,⟨Z716,(R (R Z1469 u31 31) u61 61),(R Z2324 u111 111),Z3620⟩⟩,⟨⟨⟨Z172,Z3880,Z172,Z172⟩,(R u18 Z983 18),(R u98 Z1836 98),(R Z2697 u114 114)⟩,⟨⟨Z387,Z4055,Z387,Z387⟩,(R (R Z1181 u95 95) u119 119),(R Z2058 u103 103),Z2995⟩,⟨Z558,(R u18 Z1297 18),(R (R Z2219 u111 111) u123 123),Z3462⟩,⟨Z777,Z1508,Z2364,Z3688⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3912,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1043,(R (R Z1900 u97 97) u103 103),Z2756⟩,⟨⟨(R u1 Z424 1),(R (R Z4078 u62 62) u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1205,(R Z2088 u33 33),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R Z617 u92 92),(R (R Z1364 u31 31) u59 59),Z2241,Z3524⟩,⟨Z796,(R Z1552 u126 126),Z2476,Z3742⟩⟩,⟨⟨⟨Z289,Z3937,Z289,Z289⟩,(R u18 Z1077 18),(R u98 Z1948 98),(R Z2884 u55 55)⟩,⟨⟨(R Z484 u2 2),Z4135,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1227,(R u34 Z2125 34),(R u63 Z3273 63)⟩,⟨Z652,Z1402,Z2268,Z3577⟩,⟨(R u18 Z890 18),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2594,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3803,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1746,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨(R u15 Z302 15),Z3946,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u18 Z1089 18),(R u39 Z1965 39),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z495,(R (R Z4140 u62 62) u126 126),Z495,Z495⟩,Z1236,(R u34 Z2137 34),Z3321⟩,⟨(R Z665 u79 79),Z1410,Z2275,Z3593⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,Z961,(R u34 Z1801 34),(R Z2671 u50 50)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4035,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R (R Z1153 u31 31) u55 55),Z2025,Z2948⟩,⟨(R u15 Z529 15),Z1271,Z2185,Z3405⟩,⟨Z722,(R u125 Z1480 125),Z2336,Z3639⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3885,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1008 82),(R u98 Z1841 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z402,Z4062,Z402,Z402⟩,Z1187,Z2064,Z3071⟩,⟨(R Z564 u79 79),(R u82 Z1322 82),Z2224,Z3488⟩,⟨(R u15 Z782 15),Z1527,(R Z2379 u126 126),Z3718⟩⟩,⟨⟨⟨Z247,(R (R Z3917 u62 62) u126 126),Z247,Z247⟩,Z1052,(R u34 Z1910 34),Z2783⟩,⟨⟨(R u65 Z441 65),Z4120,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1213,Z2102,(R u127 (R u125 Z3162 125) 127)⟩,⟨(R u15 Z622 15),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2253,Z3542⟩,⟨Z817,Z1623,(R (R Z2486 u111 111) u128 128),Z3758⟩⟩⟩,⟨⟨⟨⟨Z88,Z3817,Z88,Z88⟩,Z926,Z1754,Z2630⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3955,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,(R u82 Z1109 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z2912⟩,⟨⟨(R Z507 u66 66),Z4156,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1245,(R u98 Z2152 98),Z3327⟩,⟨Z671,Z1414,(R (R Z2297 u47 47) u61 61),Z3602⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z966 u81 81),(R u34 Z1812 34),Z2680⟩,⟨⟨Z363,Z4044,Z363,Z363⟩,Z1158,Z2051,(R Z2962 u123 123)⟩,⟨Z536,(R Z1282 u81 81),(R (R Z2196 u47 47) u59 59),Z3432⟩,⟨(R u15 Z729 15),(R u125 Z1493 125),(R Z2350 u62 62),Z3668⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3900,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1023,(R u39 Z1866 39),(R u125 Z2731 125)⟩,⟨⟨(R u1 Z411 1),Z4069,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1191,Z2070,Z3091⟩,⟨Z590,(R u82 Z1334 82),Z2229,Z3495⟩,⟨(R u15 Z786 15),Z1534,Z2453,Z3724⟩⟩,⟨⟨⟨Z275,Z3925,Z275,Z275⟩,Z1064,(R u34 Z1922 34),Z2859⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1217,(R Z2112 u97 97),(R u127 (R u125 Z3166 125) 127)⟩,⟨(R u15 Z632 15),(R (R Z1393 u95 95) u123 123),Z2257,Z3547⟩,⟨Z821,(R Z1631 u31 31),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z938 u17 17),Z1766,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u39 Z316 39),Z3959,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u82 Z1120 82),(R u39 Z2014 39),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u15 Z513 15),Z4160,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1254,(R u98 Z2160 98),Z3335⟩,⟨Z695,Z1453,(R u125 Z2308 125),Z3616⟩⟩,⟨⟨⟨Z146,Z3866,Z146,Z146⟩,(R u18 Z972 18),(R u98 Z1827 98),Z2691⟩,⟨⟨Z378,(R (R Z4049 u62 62) u126 126),Z378,Z378⟩,(R Z1178 u119 119),Z2055,(R (R Z2990 u50 50) u62 62)⟩,⟨Z547,Z1288,Z2211,Z3445⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1502,Z2357,Z3683⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3907,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1037,(R Z1877 u33 33),(R u125 Z2744 125)⟩,⟨⟨(R u1 Z420 1),Z4075,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1199,Z2080,(R Z3096 u59 59)⟩,⟨(R Z614 u92 92),Z1344,Z2235,Z3505⟩,⟨Z790,(R Z1549 u126 126),(R Z2460 u47 47),Z3738⟩⟩,⟨⟨⟨Z283,Z3934,Z283,Z283⟩,(R Z1072 u81 81),(R u98 Z1942 98),(R Z2881 u55 55)⟩,⟨⟨Z460,Z4130,Z460,Z460⟩,Z1224,Z2117,(R u63 Z3270 63)⟩,⟨Z643,Z1399,Z2265,Z3561⟩,⟨(R Z825 u79 79),(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3837,(R u1 Z104 1),(R u1 Z104 1)⟩,Z950,(R (R Z1794 u97 97) u103 103),Z2654⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4030,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1132,(R u39 Z2018 39),(R u125 Z2944 125)⟩,⟨⟨Z522,(R (R Z4166 u62 62) u126 126),Z522,Z522⟩,Z1262,Z2170,Z3343⟩,⟨Z718,(R (R Z1470 u31 31) u61 61),Z2329,Z3632⟩⟩,⟨⟨⟨Z184,Z3881,Z184,Z184⟩,(R u18 Z985 18),(R u98 Z1837 98),(R Z2699 u114 114)⟩,⟨⟨Z388,Z4056,Z388,Z388⟩,Z1182,(R Z2059 u103 103),Z3007⟩,⟨(R Z559 u79 79),(R u18 Z1299 18),(R Z2220 u123 123),Z3463⟩,⟨(R u15 Z778 15),Z1512,Z2368,Z3697⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3913,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1044 u17 17),(R (R Z1901 u97 97) u103 103),Z2757⟩,⟨⟨Z429,Z4114,Z429,Z429⟩,Z1208,(R Z2089 u33 33),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z618,(R (R Z1366 u31 31) u59 59),Z2242,Z3536⟩,⟨Z797,Z1606,Z2479,Z3745⟩⟩,⟨⟨⟨Z293,Z3938,Z293,Z293⟩,(R u18 Z1081 18),(R u98 Z1949 98),Z2897⟩,⟨⟨Z486,Z4136,Z486,Z486⟩,Z1228,(R u34 Z2128 34),(R u63 Z3274 63)⟩,⟨Z653,Z1403,Z2269,Z3578⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1735 98),Z2604,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R u39 Z1751 39),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨(R u15 Z305 15),Z3950,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u18 Z1094 18),(R u39 Z1971 39),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z497,Z4153,Z497,Z497⟩,Z1239,(R u98 Z2145 98),Z3323⟩,⟨(R Z666 u79 79),Z1411,Z2276,Z3594⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R u65 Z118 65),(R u65 Z118 65)⟩,Z962,(R u34 Z1802 34),(R Z2673 u50 50)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4039,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R (R Z1154 u31 31) u55 55),Z2028,(R u125 Z2955 125)⟩,⟨(R u15 Z530 15),Z1273,(R (R Z2191 u47 47) u59 59),Z3412⟩,⟨Z723,(R u125 Z1482 125),Z2338,Z3641⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3886,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1009 82),Z1852,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z403,Z4063,Z403,Z403⟩,Z1188,Z2065,Z3085⟩,⟨Z565,(R u82 Z1323 82),Z2226,Z3489⟩,⟨(R u15 Z783 15),Z1528,(R Z2380 u126 126),Z3719⟩⟩,⟨⟨⟨Z249,Z3918,Z249,Z249⟩,Z1053,(R u34 Z1911 34),Z2795⟩,⟨⟨(R u65 Z443 65),Z4121,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1214,Z2103,(R u127 (R u125 Z3163 125) 127)⟩,⟨Z628,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2254,Z3543⟩,⟨Z818,(R Z1628 u31 31),(R Z2487 u128 128),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,Z934,(R u39 Z1763 39),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R u39 Z310 39),Z3956,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u82 Z1113 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2922⟩,⟨⟨(R Z509 u66 66),(R (R Z4157 u62 62) u126 126),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1247,(R u98 Z2154 98),Z3328⟩,⟨Z691,Z1416,(R (R Z2299 u47 47) u61 61),Z3603⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z967 u81 81),(R u34 Z1813 34),Z2681⟩,⟨⟨Z366,Z4045,Z366,Z366⟩,Z1161,Z2052,Z2965⟩,⟨Z541,(R Z1283 u81 81),Z2198,Z3434⟩,⟨(R u15 Z735 15),(R Z1494 u95 95),(R Z2354 u62 62),Z3670⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3901,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1025,(R u39 Z1867 39),(R u125 Z2735 125)⟩,⟨⟨(R u1 Z414 1),Z4070,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1192,Z2074,(R Z3092 u59 59)⟩,⟨Z595,(R Z1337 u92 92),Z2230,Z3496⟩,⟨(R u15 Z787 15),Z1538,(R Z2456 u47 47),Z3726⟩⟩,⟨⟨⟨Z277,Z3929,Z277,Z277⟩,Z1065,(R u98 Z1932 98),Z2872⟩,⟨⟨(R u65 Z450 65),Z4127,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1218,(R Z2114 u97 97),(R (R u125 Z3175 125) u126 126)⟩,⟨(R u15 Z633 15),Z1395,Z2259,Z3553⟩,⟨Z822,Z1646,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3831,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z940 u17 17),(R Z1770 u33 33),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u15 Z317 15),(R (R Z3960 u62 62) u126 126),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1126,(R u39 Z2015 39),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u15 Z517 15),(R (R Z4161 u62 62) u126 126),(R u15 Z517 15),(R u15 Z517 15)⟩,(R Z1256 u17 17),(R u98 Z2161 98),Z3337⟩,⟨Z710,Z1455,(R u125 Z2312 125),Z3618⟩⟩,⟨⟨⟨Z158,Z3868,Z158,Z158⟩,(R u18 Z974 18),(R u98 Z1828 98),Z2693⟩,⟨⟨Z384,Z4050,Z384,Z384⟩,(R (R Z1179 u95 95) u119 119),Z2056,(R (R Z2991 u50 50) u62 62)⟩,⟨Z548,(R u18 Z1290 18),(R (R Z2217 u111 111) u123 123),Z3452⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1503,Z2359,Z3684⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3908,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1038,Z1887,(R Z2749 u119 119)⟩,⟨⟨(R u1 Z421 1),Z4076,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1200,Z2083,Z3111⟩,⟨(R Z615 u92 92),Z1355,Z2236,Z3517⟩,⟨Z792,(R Z1550 u126 126),Z2472,Z3739⟩⟩,⟨⟨⟨Z287,Z3935,Z287,Z287⟩,(R Z1074 u81 81),(R u98 Z1943 98),(R Z2882 u55 55)⟩,⟨⟨Z471,Z4131,Z471,Z471⟩,Z1225,(R u34 Z2119 34),(R u63 Z3271 63)⟩,⟨Z650,Z1400,Z2266,Z3574⟩,⟨(R Z826 u79 79),(R (R Z1656 u95 95) u128 128),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3789⟩⟩⟩,⟨⟨⟨⟨Z113,Z3839,Z113,Z113⟩,Z951,(R (R Z1795 u97 97) u103 103),Z2655⟩,⟨⟨Z329,Z4032,Z329,Z329⟩,Z1135,(R u39 Z2019 39),(R u125 Z2945 125)⟩,⟨⟨(R u15 Z524 15),(R (R Z4167 u62 62) u126 126),(R u15 Z524 15),(R u15 Z524 15)⟩,Z1264,Z2172,Z3363⟩,⟨Z719,(R (R Z1471 u31 31) u61 61),Z2330,Z3633⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3882,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z997 82),(R u98 Z1838 98),Z2700⟩,⟨⟨Z391,Z4059,Z391,Z391⟩,Z1184,(R Z2060 u103 103),(R (R Z3012 u114 114) u126 126)⟩,⟨(R Z560 u79 79),(R u18 Z1303 18),(R (R Z2221 u111 111) u123 123),Z3464⟩,⟨(R u15 Z779 15),(R Z1522 u62 62),Z2370,Z3703⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3914,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1046 u17 17),(R (R Z1904 u97 97) u103 103),(R (R Z2778 u50 50) u62 62)⟩,⟨⟨(R u65 Z434 65),Z4115,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1210,Z2091,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R u15 Z619 15),(R (R Z1367 u31 31) u59 59),Z2247,Z3538⟩,⟨Z814,Z1617,(R (R Z2482 u111 111) u128 128),Z3747⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z3939 u62 62) u126 126),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z1082 18),Z1955,Z2898⟩,⟨⟨Z488,Z4137,Z488,Z488⟩,Z1231,(R u34 Z2131 34),Z3317⟩,⟨Z654,Z1404,Z2270,Z3579⟩,⟨(R u82 Z906 82),(R u98 Z1736 98),Z2610,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R u65 Z28 65),(R u65 Z28 65)⟩,Z922,(R u39 Z1752 39),Z2623⟩,⟨⟨(R u39 Z307 39),Z3951,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1103 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z498,Z4154,Z498,Z498⟩,Z1241,(R u98 Z2148 98),Z3324⟩,⟨(R Z667 u79 79),Z1412,Z2285,Z3595⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3849,(R u65 Z125 65),(R u65 Z125 65)⟩,Z963,(R u34 Z1810 34),Z2678⟩,⟨⟨Z353,Z4040,Z353,Z353⟩,(R (R Z1155 u31 31) u55 55),Z2029,(R u125 Z2956 125)⟩,⟨(R u15 Z531 15),Z1274,(R (R Z2193 u47 47) u59 59),Z3417⟩,⟨(R u15 Z725 15),(R u125 Z1491 125),Z2342,Z3644⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3895,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1012 82),(R u39 Z1854 39),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z404,(R (R Z4064 u62 62) u126 126),Z404,Z404⟩,Z1189,Z2067,Z3088⟩,⟨Z587,(R u82 Z1331 82),Z2227,Z3491⟩,⟨(R u15 Z784 15),Z1529,Z2435,Z3721⟩⟩,⟨⟨⟨Z261,Z3923,Z261,Z261⟩,Z1059,(R u34 Z1916 34),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u65 Z446 65),Z4122,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1215,Z2106,(R u127 (R u125 Z3164 125) 127)⟩,⟨(R u15 Z630 15),(R (R Z1391 u92 92) u123 123),Z2255,Z3545⟩,⟨Z819,(R Z1629 u31 31),Z2488,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,Z935,(R u39 Z1764 39),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R u15 Z314 15),Z3957,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u82 Z1114 82),Z2011,Z2932⟩,⟨⟨(R Z510 u66 66),Z4158,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1248,(R u98 Z2157 98),Z3331⟩,⟨Z692,Z1447,(R (R Z2300 u47 47) u61 61),Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,Z970,(R u34 Z1815 34),Z2682⟩,⟨⟨Z374,Z4046,Z374,Z374⟩,(R Z1176 u95 95),Z2053,Z2968⟩,⟨Z542,(R Z1285 u81 81),Z2200,Z3437⟩,⟨(R (R u15 Z746 15) u47 47),Z1500,(R Z2355 u62 62),Z3680⟩⟩,⟨⟨⟨Z218,Z3902,Z218,Z218⟩,Z1027,(R u39 Z1868 39),Z2736⟩,⟨⟨(R u1 Z415 1),Z4073,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1196,Z2076,(R Z3093 u59 59)⟩,⟨Z598,Z1341,Z2231,Z3498⟩,⟨Z788,Z1540,(R Z2458 u47 47),Z3733⟩⟩,⟨⟨⟨Z281,Z3930,Z281,Z281⟩,(R Z1070 u81 81),(R u98 Z1936 98),Z2878⟩,⟨⟨(R u65 Z452 65),Z4128,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1222,(R Z2115 u97 97),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u15 Z634 15),Z1397,Z2261,Z3559⟩,⟨Z823,(R (R Z1653 u92 92) u95 95),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3832,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z941 u17 17),Z1780,Z2647⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4019,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1129,(R u39 Z2016 39),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u15 Z518 15),Z4163,(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1259 u17 17),(R u98 Z2163 98),Z3339⟩,⟨Z711,Z1464,(R u125 Z2319 125),Z3619⟩⟩,⟨⟨⟨Z159,Z3875,Z159,Z159⟩,(R u18 Z981 18),(R u98 Z1829 98),(R Z2696 u114 114)⟩,⟨⟨Z386,Z4054,Z386,Z386⟩,(R (R Z1180 u95 95) u119 119),Z2057,Z2994⟩,⟨Z554,(R u18 Z1293 18),(R Z2218 u111 111),Z3460⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1506,Z2362,Z3686⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3909,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1039,Z1888,Z2753⟩,⟨⟨(R u1 Z423 1),Z4077,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1202,(R Z2086 u33 33),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z616 u92 92),(R (R Z1363 u31 31) u59 59),Z2240,Z3521⟩,⟨Z795,(R Z1551 u126 126),Z2474,Z3741⟩⟩,⟨⟨⟨Z288,Z3936,Z288,Z288⟩,Z1076,(R u98 Z1944 98),(R Z2883 u55 55)⟩,⟨⟨Z472,(R (R Z4132 u62 62) u126 126),Z472,Z472⟩,Z1226,(R u34 Z2122 34),(R u63 Z3272 63)⟩,⟨Z651,Z1401,Z2267,Z3575⟩,⟨(R Z827 u79 79),(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3841,(R u65 Z115 65),(R u65 Z115 65)⟩,Z952,Z1799,Z2656⟩,⟨⟨Z332,(R (R Z4033 u62 62) u126 126),Z332,Z332⟩,Z1141,(R u39 Z2020 39),Z2946⟩,⟨(R u15 Z525 15),Z1265,Z2174,Z3392⟩,⟨Z720,(R (R Z1473 u31 31) u61 61),Z2331,Z3635⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3883,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z999 82),(R u98 Z1839 98),Z2710⟩,⟨⟨Z393,Z4060,Z393,Z393⟩,Z1185,(R Z2061 u103 103),(R (R Z3013 u114 114) u126 126)⟩,⟨(R Z561 u79 79),(R u18 Z1306 18),(R (R Z2222 u111 111) u123 123),Z3465⟩,⟨(R u15 Z780 15),(R Z1525 u62 62),(R Z2376 u126 126),Z3706⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3915,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1048 u17 17),Z1905,(R (R Z2779 u50 50) u62 62)⟩,⟨⟨(R u65 Z437 65),Z4118,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1211,Z2093,(R (R Z3123 u92 92) u128 128)⟩,⟨(R u15 Z620 15),Z1381,Z2250,Z3539⟩,⟨Z815,Z1618,(R (R Z2484 u111 111) u128 128),Z3749⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3944,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1083 18),(R u39 Z1959 39),Z2901⟩,⟨⟨Z489,Z4138,Z489,Z489⟩,Z1234,(R u34 Z2134 34),Z3318⟩,⟨Z663,Z1406,Z2271,Z3582⟩,⟨(R u82 Z907 82),(R u98 Z1739 98),(R (R Z2615 u55 55) u59 59),Z3800⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
