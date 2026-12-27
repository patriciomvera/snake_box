import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2577046 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16443154611) (lf 9298167940976811344076) (lf 3473755)) (node (lf 3422740499) (lf 127008023060679) (lf 136905372803273) (lf 16107307024)) (node (lf 120409073885339) (lf 132506252353737) (lf 133605831098546) (lf 16912769148)) (node (lf 58827026554891) (lf 123709622509781) (lf 3490059) (lf 128657222615126))) (node (node (lf 9597689991) (lf 2039989) (lf 53332287299617) (lf 3506535)) (node (lf 117108525703317) (lf 13490512009) (lf 15772442795) (lf 126454038577176)) (node (lf 10403111055) (lf 133605361361107) (lf 9298276040563618513076) (lf 102266795671606)) (node (lf 1417357) (lf 9150593986187843240136) (lf 3440943) (lf 126458870415456))) (node (node (lf 5033517067) (lf 68723570860085) (lf 133606435250403) (lf 3252619)) (node (lf 118207768879239) (lf 981896882577490058) (lf 139104127393965) (lf 10469810204)) (node (lf 417827) (lf 14832836821) (lf 70926889558125) (lf 119859250413626)) (node (lf 11745468561) (lf 120960977617050) (lf 3506491) (lf 16913309820))) (node (node (lf 1171471) (lf 1679555) (lf 1612345298024710182) (lf 3539327)) (node (lf 972861642219094152) (lf 8707854109071898132620) (lf 1990771) (lf 14362001443)) (node (lf 56628540153895) (lf 972895731106496662) (lf 778303) (lf 1597541)) (node (lf 92487031301390908245950482) (lf 123709890978005) (lf 3457359) (lf 92487031301390908245950482)))) (node (node (node (lf 1597575) (lf 30239992635415) (lf 9298154428528259072156) (lf 3318163)) (node (lf 5570453523) (lf 1646665) (lf 59930564976683) (lf 85772107743256)) (node (lf 14698111115) (lf 1728595) (lf 68727597867093) (lf 13087653934)) (node (lf 129205167038635) (lf 136904298930391) (lf 3375385) (lf 138552827412566))) (node (node (lf 13355835527) (lf 33539064487979) (lf 106390194929471084095471648) (lf 3391851)) (node (lf 30238247673875) (lf 15638143177) (lf 1941613) (lf 136349643374616)) (node (lf 1261710) (lf 133605361344659) (lf 2039929) (lf 119858981978166)) (node (lf 1360121175480811558) (lf 9150593986187843141784) (lf 3162419) (lf 136354475212896))) (node (node (lf 10403045515) (lf 4228341807) (lf 827491) (lf 3506553)) (node (lf 118209782145171) (lf 6241755211) (lf 1974503) (lf 16107405340)) (node (lf 1466531) (lf 14832803989) (lf 68726792364093) (lf 126456320278586)) (node (lf 1974445) (lf 53332555817045) (lf 3178821) (lf 136354877866086))) (node (node (lf 9731956875) (lf 1876169) (lf 15504007367) (lf 95667175669776)) (node (lf 32437539397643) (lf 1504253957957566534) (lf 1666395641519816754) (lf 15033172003)) (node (lf 56628540137479) (lf 53332287348821) (lf 8658034785) (lf 15705071722)) (node (lf 133603213615283) (lf 139103053766869) (lf 3277139) (lf 133603213615283)))) (node (node (node (lf 1335443) (lf 11437260579116744491030) (lf 794719) (lf 3514795)) (node (lf 14161207443) (lf 5973352521) (lf 1630362445917274154) (lf 100065759117336)) (node (lf 8043618171440365453450) (lf 63228026216531) (lf 139104933028083) (lf 11677769774)) (node (lf 6862972516324592599178) (lf 136903762043033) (lf 3244321) (lf 126458467762266))) (node (node (lf 13745036271623) (lf 11584834534455803985946) (lf 15101296856) (lf 3285391)) (node (lf 47832447000599) (lf 7181279307) (lf 13429788191944442740780) (lf 95667980976156)) (node (lf 53328528777241) (lf 1744981) (lf 1693423836756607080) (lf 126456051843126)) (node (lf 11745452175) (lf 12765570287955625000986) (lf 3424567) (lf 15704342629))) (node (node (lf 13624369291) (lf 680003) (lf 1876195) (lf 3391869)) (node (lf 118209782145159) (lf 14027432139) (lf 1892527) (lf 11677319203)) (node (lf 1482915) (lf 12617996333166656897094) (lf 139104664527069) (lf 136351925076026)) (node (lf 1466419) (lf 51133398294557) (lf 3293509) (lf 136355146301546))) (node (node (lf 11745222791) (lf 1026937276964864194) (lf 1044962122311188646) (lf 13087408144)) (node (lf 50031738707979) (lf 1712209) (lf 134706483716275) (lf 15435874339)) (node (lf 7046766631) (lf 53332287348761) (lf 3326211) (lf 16241942642)) (node (lf 6863008549520194945170) (lf 139103053766813) (lf 3424599) (lf 6863008549520194945170)))) (node (node (node (lf 1543626759) (lf 1499317) (lf 1843297) (lf 3309923)) (node (lf 15944596496403) (lf 99135754527527676485877768) (lf 15906726059) (lf 119856968712216)) (node (lf 990878240020267148) (lf 102158438002440724053245970) (lf 139104664576181) (lf 16107552814)) (node (lf 4094009357) (lf 136904298930377) (lf 3309861) (lf 136354072559706))) (node (node (lf 1138699) (lf 12550815914) (lf 63229100089443) (lf 3424627)) (node (lf 118207768879251) (lf 99740291233316286277107722) (lf 139104127639725) (lf 13087506460)) (node (lf 1297089471455658000) (lf 7852499029) (lf 16712114393) (lf 136351656640566)) (node (lf 1433743) (lf 121510733439131) (lf 3359035) (lf 16241279077))) (node (node (lf 112710479126669) (lf 1728707) (lf 1892455) (lf 3408255)) (node (lf 10330573015638421454868) (lf 15906513101) (lf 16175145169) (lf 12482723875)) (node (lf 125356406571170) (lf 119311441748119) (lf 16980476124) (lf 14630469699)) (node (lf 32439284424723) (lf 68725987057741) (lf 3244363) (lf 16913399932))) (node (node (lf 14026940559) (lf 6912925767) (lf 13282128667113555558440) (lf 9664503824)) (node (lf 14698127515) (lf 5436416017) (lf 134156727894194) (lf 1966115)) (node (lf 58827026571307) (lf 66526963769417) (lf 3482023) (lf 123159664394326)) (node (lf 1482805) (lf 123709890863261) (lf 3178841) (lf 1482805))))) (node (node (node (node (lf 1138823) (lf 1482901) (lf 8265136760400524181660) (lf 3490139)) (node (lf 5570224147) (lf 127008023044231) (lf 1080992019110461640) (lf 133050571571216)) (node (lf 12550627475) (lf 123709085524113) (lf 2007157) (lf 100067235512366)) (node (lf 58827831861259) (lf 136903762043093) (lf 3326221) (lf 16107880534))) (node (node (lf 13355786375) (lf 2039961) (lf 106390194929471084095537232) (lf 3211625)) (node (lf 954862087250813074) (lf 14564335817) (lf 15772246187) (lf 128653061865496)) (node (lf 10335993998) (lf 133605361377491) (lf 9150688575524852891828) (lf 12214362166)) (node (lf 1941677) (lf 8265118743802991411352) (lf 3457327) (lf 128657893703776))) (node (node (lf 80396297311661228071944203) (lf 68723570860077) (lf 8634112179769926238370) (lf 3375481)) (node (lf 118209782161559) (lf 1053954476615417994) (lf 8855504637150434525356) (lf 15369207836)) (node (lf 811043) (lf 16443449557) (lf 70926889492573) (lf 123157785346106)) (node (lf 1433745) (lf 120960977551514) (lf 3522875) (lf 128658296356966))) (node (node (lf 3154255887) (lf 1745091) (lf 15638257891) (lf 83572547584016)) (node (lf 1269787) (lf 5436432455) (lf 64329148424243) (lf 14362632278)) (node (lf 30239724199943) (lf 118761685827734) (lf 210015311609918) (lf 1876163)) (node (lf 92487031319405306755432466) (lf 123709890977997) (lf 3490127) (lf 92487031319405306755432466)))) (node (node (node (lf 1204363) (lf 1396149973036711974) (lf 9298167940976408625308) (lf 3375457)) (node (lf 10403094675) (lf 5436416071) (lf 58830516477995) (lf 10200834072)) (node (lf 14698373275) (lf 50033618231379) (lf 68727597867061) (lf 117659421818926)) (node (lf 102816082649227) (lf 123709622509721) (lf 3490073) (lf 123159932829786))) (node (node (lf 11208417415) (lf 32439015923739) (lf 106390194929471083827036192) (lf 3457387)) (node (lf 47830433718291) (lf 14564270217) (lf 68726792478797) (lf 138548666662936)) (node (lf 1228942) (lf 8043744303020015894674) (lf 70926621122665) (lf 123157516910646)) (node (lf 1360121175480811534) (lf 9150593986187708924056) (lf 3309875) (lf 138553498501216))) (node (node (lf 11476787339) (lf 4228309039) (lf 860261) (lf 3187075)) (node (lf 12282159239) (lf 6241787981) (lf 1974447) (lf 133051376877596)) (node (lf 1859747) (lf 16443416725) (lf 14020102025498824900700) (lf 128655343566906)) (node (lf 16174653585) (lf 53332555817037) (lf 3195205) (lf 138553901154406))) (node (node (lf 9731956871) (lf 1745101) (lf 15504007335) (lf 100065222246416)) (node (lf 50029725442059) (lf 1504253957957566478) (lf 1666395641519685682) (lf 15033720928)) (node (lf 127005875298439) (lf 66526426882133) (lf 3162371) (lf 1966147)) (node (lf 133603213631667) (lf 121510733455517) (lf 3342675) (lf 133603213631667)))) (node (node (node (lf 1597587) (lf 12282388631) (lf 6376087639) (lf 3539297)) (node (lf 12013756563) (lf 7047094345) (lf 1630361895557480490) (lf 102264782405656)) (node (lf 1286173) (lf 50033618214931) (lf 136905641320661) (lf 15369355310)) (node (lf 8633859947400709554314) (lf 136904298930389) (lf 3178789) (lf 128657491050586))) (node (node (lf 40133852274697) (lf 11584834533905444192282) (lf 15101296848) (lf 3482023)) (node (lf 47832446984211) (lf 7181393995) (lf 139104396091627) (lf 100066027552796)) (node (lf 53328528777233) (lf 5973385299) (lf 1693423836756607064) (lf 128655075131446)) (node (lf 1433771) (lf 12765570287955624935450) (lf 3473719) (lf 15705350250))) (node (node (lf 13624500363) (lf 811075) (lf 1908965) (lf 3416479)) (node (lf 7896026202252887867526) (lf 14832738507) (lf 131957100691630) (lf 11678277678)) (node (lf 1482925) (lf 12617996333166656897046) (lf 139104597410012) (lf 138550948364346)) (node (lf 32439284441139) (lf 68725718605853) (lf 3342661) (lf 138554169589866))) (node (node (lf 783705509597364358) (lf 1630279) (lf 1908841) (lf 117657408552976)) (node (lf 10537361555) (lf 6510223437) (lf 134706483585203) (lf 15436374118)) (node (lf 7046766601) (lf 66526426882073) (lf 3350935) (lf 16644595832)) (node (lf 8929061901273753084066) (lf 139103322218709) (lf 3473751) (lf 8929061901273753084066)))) (node (node (node (lf 2617368583) (lf 1499289) (lf 53332555800657) (lf 3342691)) (node (lf 46731190542357) (lf 14027399367) (lf 130307900334283) (lf 123155503644696)) (node (lf 120956816408724) (lf 102158438020455122562727954) (lf 139104933028053) (lf 133052584837166)) (node (lf 7315365933) (lf 123709622395033) (lf 3326245) (lf 138553095848026))) (node (node (lf 1812062219) (lf 12550815898) (lf 106993846205060452603936802) (lf 3506547)) (node (lf 10268893319) (lf 129207314784459) (lf 130307900154029) (lf 117658213859356)) (node (lf 1335331) (lf 14564368595) (lf 16712016089) (lf 138550679928886)) (node (lf 11745452175) (lf 121510733373595) (lf 3391803) (lf 16242221170))) (node (node (lf 112711552966797) (lf 1859779) (lf 1612345848116297798) (lf 3441023)) (node (lf 10330573015638421454856) (lf 14027432077) (lf 1974505) (lf 12483584058)) (node (lf 1368103) (lf 118761685926086) (lf 139104597410012) (lf 14631329882)) (node (lf 63225878470707) (lf 53332555702301) (lf 3359055) (lf 136355683172466))) (node (node (lf 936828446616682632) (lf 5839052807) (lf 13282196222757233557544) (lf 15369109520)) (node (lf 102814874558611) (lf 6510223377) (lf 134156727763122) (lf 1966243)) (node (lf 58827831877675) (lf 53332287234073) (lf 3514795) (lf 14362124374)) (node (lf 4094074931) (lf 139103322218653) (lf 3359067) (lf 4094074931))))) (node (node (node (node (lf 1204359) (lf 2007221) (lf 9298167940976811344028) (lf 3539291)) (node (lf 3422773267) (lf 963880284776317062) (lf 1117024664621449416) (lf 136349106503696)) (node (lf 14698111123) (lf 132506252353681) (lf 68727597867123) (lf 102266258800686)) (node (lf 102816082665643) (lf 119311441764505) (lf 3178773) (lf 133055269191766))) (node (node (lf 10134610055) (lf 136351657132184) (lf 106389051217826615441096736) (lf 3228009)) (node (lf 954862087519248530) (lf 15638077641) (lf 129207851638955) (lf 16107372568)) (node (lf 10335993998) (lf 120410953375891) (lf 9298262528114529304756) (lf 13087719478)) (node (lf 1433647) (lf 9150593986187843240088) (lf 3506479) (lf 16107962464))) (node (node (lf 9597722763) (lf 68723570860061) (lf 8929260084949279064226) (lf 3424633)) (node (lf 12282159251) (lf 1679437) (lf 9298240007367613317292) (lf 126454307012636)) (node (lf 1368227) (lf 14564368533) (lf 68727329366109) (lf 12483076154)) (node (lf 1974447) (lf 120410617757850) (lf 3350935) (lf 16108011622))) (node (node (lf 3154239499) (lf 1679561) (lf 128108608643271) (lf 85771570872336)) (node (lf 32437539397651) (lf 5436432399) (lf 63228563054643) (lf 14630469667)) (node (lf 56628540203047) (lf 118211594469526) (lf 8658067577) (lf 15435874371)) (node (lf 102816619602099) (lf 139103322218715) (lf 3539279) (lf 102816619602099)))) (node (node (node (lf 1335435) (lf 1396149973036711958) (lf 6510338139) (lf 3440993)) (node (lf 10403111059) (lf 5973286983) (lf 1630362445917470794) (lf 10939990040)) (node (lf 120409073868947) (lf 63227757764691) (lf 112434528969722038816768052) (lf 119858445107246)) (node (lf 129205167055019) (lf 136903762043081) (lf 3522841) (lf 14630559834))) (node (node (lf 13355901063) (lf 11584834534455804051498) (lf 123709890961617) (lf 3244397)) (node (lf 30238247673863) (lf 1663051) (lf 68726792478765) (lf 10469269532)) (node (lf 10335993998) (lf 8929188018558074372242) (lf 66528306077785) (lf 12214640694)) (node (lf 1360121175480778766) (lf 1794139) (lf 3359031) (lf 15435874405))) (node (node (lf 13624270987) (lf 581699) (lf 893029) (lf 3219847)) (node (lf 14429642887) (lf 7315529805) (lf 1925351) (lf 136349911810076)) (node (lf 10773348927599370633250) (lf 1761367) (lf 14020102025498824769596) (lf 16107651130)) (node (lf 1974417) (lf 68725987057755) (lf 3227973) (lf 16108044394))) (node (node (lf 11745239183) (lf 1876173) (lf 127008828350631) (lf 102264245534736)) (node (lf 50031738724379) (lf 1504253957957533710) (lf 1666395090623021106) (lf 1335397)) (node (lf 819750800901554310) (lf 48934106603545) (lf 3187075) (lf 1966275)) (node (lf 133602945163411) (lf 139103053766861) (lf 3359063) (lf 133602945163411)))) (node (node (node (lf 873787397950750854) (lf 12282290327) (lf 778331) (lf 3162467)) (node (lf 14161240211) (lf 5436416009) (lf 15906726115) (lf 13087473688)) (node (lf 121506572230805) (lf 63228026183699) (lf 136905641320629) (lf 126455514972206)) (node (lf 1417261) (lf 123709622493337) (lf 3195173) (lf 16107913306))) (node (node (lf 110511187370119) (lf 102816351084699) (lf 15101264080) (lf 3359091)) (node (lf 47832446984199) (lf 6107521035) (lf 132507057873101) (lf 102265050841116)) (node (lf 53328528744465) (lf 6241820755) (lf 1693423836756508760) (lf 16107618358)) (node (lf 11745419407) (lf 12765570287405265141786) (lf 3506487) (lf 1966181))) (node (node (lf 9887797121271134814221) (lf 1630403) (lf 1941733) (lf 3359103)) (node (lf 1253401) (lf 15906480331) (lf 16175177937) (lf 12214255651)) (node (lf 1876141) (lf 12617996333166656798742) (lf 16980541676) (lf 14362001475)) (node (lf 63225610018867) (lf 68725987057749) (lf 3211591) (lf 16242311282))) (node (node (lf 1187857) (lf 5839069255) (lf 66527500755017) (lf 119856431841296)) (node (lf 10537361547) (lf 5436448785) (lf 133605898215603) (lf 15704342563)) (node (lf 1400875) (lf 66526963769429) (lf 3416479) (lf 16913031292)) (node (lf 8929043885775664726162) (lf 123709890928797) (lf 3490135) (lf 8929043885775664726162)))) (node (node (node (lf 4764852231) (lf 2039991) (lf 53332555800609) (lf 3424615)) (node (lf 10182981059645553156114) (lf 14564270279) (lf 130307900334251) (lf 10201374744)) (node (lf 120956816408716) (lf 120410953392339) (lf 139104933028021) (lf 136351119769646)) (node (lf 1417387) (lf 136904298930329) (lf 3359023) (lf 15033213024))) (node (node (lf 5033287691) (lf 12550750362) (lf 106994141352965631956762658) (lf 3277173)) (node (lf 12282175639) (lf 120410282221707) (lf 139104396091597) (lf 119857237147676)) (node (lf 319523) (lf 14832804051) (lf 136905574121688) (lf 13087752250)) (node (lf 11745419407) (lf 120960977617098) (lf 3440955) (lf 16643981413))) (node (node (lf 918828891648401546) (lf 11953940565911115726914) (lf 1612345848116297766) (lf 3473791)) (node (lf 14563877015) (lf 15906611405) (lf 1974481) (lf 1597475)) (node (lf 30239724216359) (lf 972895731106496662) (lf 1056863) (lf 15033172035)) (node (lf 63225610002451) (lf 68725987057693) (lf 3408207) (lf 138554706460786))) (node (node (lf 1204243) (lf 6912794631) (lf 136905372803303) (lf 126453501706256)) (node (lf 102814874558603) (lf 132506252353741) (lf 1099011914909499570) (lf 16241680498)) (node (lf 32438747488267) (lf 66526963769369) (lf 3547567) (lf 15369683030)) (node (lf 7852171315) (lf 139103053717661) (lf 3391835) (lf 7852171315))))) (node (node (node (node (lf 1335431) (lf 1499191) (lf 9298167940976811278492) (lf 3244381)) (node (lf 5570256915) (lf 1035937878814244998) (lf 1925227) (lf 138548129792016)) (node (lf 12550627467) (lf 1080978823225868432) (lf 66528306159669) (lf 11677491246)) (node (lf 102815948431499) (lf 123709622509769) (lf 3277077) (lf 136353804124246))) (node (node (lf 11208351879) (lf 1531963) (lf 106390194929471084095537184) (lf 3309929)) (node (lf 1237015) (lf 14027399305) (lf 1062978719843958954) (lf 133051108442136)) (node (lf 1261718) (lf 133605092909203) (lf 9298276040562678857908) (lf 117659958689846)) (node (lf 25841409253391) (lf 9150562459341049888920) (lf 3522863) (lf 133055940280416))) (node (node (lf 10403029131) (lf 4228341815) (lf 8929278099347788546210) (lf 3449251)) (node (lf 14429642899) (lf 5436448843) (lf 1974507) (lf 128653330300956)) (node (lf 1400995) (lf 16443482325) (lf 68727329235005) (lf 15369453626)) (node (lf 1417361) (lf 1810525) (lf 3547567) (lf 133056342933606))) (node (node (lf 3154239495) (lf 1745097) (lf 15638257863) (lf 10939924496)) (node (lf 50029725442067) (lf 5436399631) (lf 1666395641519816786) (lf 14631067738)) (node (lf 56628003266567) (lf 1777753) (lf 8658067553) (lf 15436636262)) (node (lf 133602945179827) (lf 123709890977949) (lf 3162451) (lf 133602945179827)))) (node (node (node (lf 1597579) (lf 1396149973036613654) (lf 6510338135) (lf 3490145)) (node (lf 12013723795) (lf 4899528713) (lf 1630362445917470762) (lf 95667712540696)) (node (lf 120409073868939) (lf 63228026200147) (lf 112434676543674628493180980) (lf 123156980039726)) (node (lf 129205167022219) (lf 119311441666201) (lf 3178785) (lf 15369715802))) (node (node (lf 13356032135) (lf 11584834534455804051482) (lf 123709823844560) (lf 3309933)) (node (lf 47830433718279) (lf 6107537483) (lf 59930564993069) (lf 10940022812)) (node (lf 18143888220177) (lf 8929206032956583854226) (lf 13872528070710125199448) (lf 15369420854)) (node (lf 11142112669538808283150) (lf 12765570287955625001034) (lf 3408183) (lf 15436914790))) (node (node (lf 11476885643) (lf 614467) (lf 958565) (lf 3375485)) (node (lf 14429905047) (lf 7315628109) (lf 1925295) (lf 138548935098396)) (node (lf 1417379) (lf 48934106587159) (lf 14020102025498287898684) (lf 133053390143546)) (node (lf 131953073684624) (lf 53332555816989) (lf 3260741) (lf 133056611369066))) (node (node (lf 11745222795) (lf 1876181) (lf 15503777959) (lf 9664225296)) (node (lf 50031738707987) (lf 1504253957554880526) (lf 134706483716307) (lf 1876131)) (node (lf 1035923583015338118) (lf 66526963769431) (lf 3293443) (lf 16241279043)) (node (lf 133603213598867) (lf 121510733389981) (lf 3408215) (lf 133603213598867)))) (node (node (node (lf 1105927) (lf 100617260679318) (lf 778327) (lf 3260771)) (node (lf 14161436819) (lf 7047028745) (lf 15906726091) (lf 117657945423896)) (node (lf 86321998758028) (lf 102157552558725185994768402) (lf 139104664576213) (lf 128654538260526)) (node (lf 7315234859) (lf 136903762026649) (lf 3227941) (lf 133055537627226))) (node (node (lf 109961364447366) (lf 102816283967642) (lf 1859683) (lf 3391859)) (node (lf 10268893331) (lf 7181262859) (lf 139104127639757) (lf 10469531676)) (node (lf 1297054836503805968) (lf 6241853525) (lf 16712114409) (lf 133053121708086)) (node (lf 1433767) (lf 121510733439179) (lf 3522871) (lf 1966309))) (node (node (lf 95118293049483) (lf 1663171) (lf 2007269) (lf 3383707)) (node (lf 48930482233367) (lf 14832771277) (lf 1974509) (lf 12215148598)) (node (lf 1876149) (lf 12617996332616565440534) (lf 16980541660) (lf 14362894422)) (node (lf 63225878454323) (lf 53332555767837) (lf 3375433) (lf 16644964472))) (node (node (lf 9731956877) (lf 6912811079) (lf 66527500754985) (lf 123154966773776)) (node (lf 12550643867) (lf 6510223433) (lf 134156727894226) (lf 15704809578)) (node (lf 32438747504683) (lf 53332287332377) (lf 3449251) (lf 119861129461846)) (node (lf 8929061900174174208146) (lf 139103322218701) (lf 3539287) (lf 8929061900174174208146)))) (node (node (node (lf 4764917767) (lf 1482905) (lf 53332555735073) (lf 3457383)) (node (lf 99516339626131) (lf 15638012103) (lf 15772442827) (lf 15369175064)) (node (lf 120956816359564) (lf 133605092925651) (lf 139104664330421) (lf 138550143057966)) (node (lf 15906218155) (lf 136903761928345) (lf 3408175) (lf 15369764960))) (node (node (lf 2885902347) (lf 102816283967642) (lf 106994141370980030466244642) (lf 3309941)) (node (lf 14429659287) (lf 129207314768011) (lf 139104396091565) (lf 123155772080156)) (node (lf 352291) (lf 16443416787) (lf 2072701) (lf 117660227125306)) (node (lf 1433773) (lf 990912328639266970) (lf 3473723) (lf 16644874360))) (node (node (lf 918828892453707914) (lf 1646787) (lf 1612345848116068390) (lf 3506559)) (node (lf 14563877013) (lf 14832738445) (lf 16175177937) (lf 1597603)) (node (lf 56628003282983) (lf 118761685926038) (lf 1056831) (lf 15033983072)) (node (lf 63225878437907) (lf 105181121517887267174711324) (lf 3440975) (lf 138555109113976))) (node (node (lf 1812127763) (lf 98531217821732469624815622) (lf 136904835915977) (lf 128652524994576)) (node (lf 120407060603019) (lf 123709085556881) (lf 1099011914909499570) (lf 16644333688)) (node (lf 58827831894059) (lf 103972048137830297449857048) (lf 3383707) (lf 126458199326806)) (node (lf 1482931) (lf 139103053652125) (lf 3440987) (lf 1482931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c23f0c32306b5 0x191c2d047e38546 0x1e941be86a48fcb 0x191c32247e78fae) (w 0x1fae1c782708fd3 0x19143f6c6470c19 0x15fc32a85628c8b 0x1fc632b860a8fdf)) (q (w 0x182c3f9c6570ca9 0x1fde21587f58ac6 0x187a2dcc6570b71 0x1fe6230861f8af2) (w 0x1f8a3f9c7f30c85 0x5940d447fb85a2 0x1e541e786c88ffb 0x200632f85628fff))) (q (q (w 0x200e2b1857d0cc1 0x6aa402c0c106c5 0x7bc00a480782fe 0x192c2d448098292) (w 0x7860a681e10b26 0xd8a2d4c2050a4d 0x7c2405c29b0546 0x67c2aa480d83fe)) (q (w 0x10cc19d87fa901f 0x20461e183c10862 0x562409c51109f5 0xe6c21a4815843e) (w 0x206605f812a902f 0x1c2c40dc0bf024d 0x2f405f8726903b 0x1b8c00a481f824e)))) (q (q (q (w 0x15fc32748218eae 0x1df437181589047 0x183e308860e904b 0x10d2413c6330bc1) (w 0x18442f148298602 0x16c2415c5a50bc7 0x195c2fd45778aee 0x1702416c60b0bf7)) (q (w 0x194c2dd45c18af6 0x17062e08602905f 0x1b9e3ad86e70029 0x20c638087750029) (w 0x20ce375875f0029 0x20d639e86db0029 0x174a41bc0f301ea 0x20e62cd825d0ae6))) (q (q (w 0x16da32dc65b0ac5 0xfcc13848039006 0x68c2ac483b87ee 0x1fae1c287ea907b) (w 0x20fe20a84170eed 0x1de22bcc5790b45 0x52420c411082e 0x211613888438dde)) (q (w 0x211e08281090029 0x105c3ab86e30eee 0x9641de4849882a 0x195c2d6484b84ae) (w 0x15ee2bd85b4909b 0x213e22a84570aa5 0x17b2428c6470be1 0x15f42fb45ed8cae))))) (q (q (q (q (w 0x1c9436b801490a7 0x168c319865c8daf 0x21560d685a38ac6 0x6b42d3c57d0b4d) (w 0xfb413848578bee 0x216e329865090b3 0x1c1242ec1bf02b1 0x1c8440a824b037e)) (q (w 0x97242fc6db0e8e 0x52411c48618b92 0x115c2aa4863828e 0x2054433c45510cb) (w 0x1c040ac481590c6 0x87c40a87018f82 0x5342b9859a90c7 0x166e03781288ae7))) (q (q (w 0x40c434c0b7024d 0x4a4025823e90d7 0x21be085812c90db 0x21c60a28149042d) (w 0x42c08381030dcd 0x41c037812c90e7 0x95412c836490eb 0x41c081801490ef)) (q (w 0x21ee41785ae90f3 0x13e243ec211045e 0x414093487f8a22 0x176e32b85da9103) (w 0x194c2fe48838c16 0xec4443c5ef110b 0x222e288853c9113 0x22362b385650f51)))) (q (q (q (w 0x214e2db885306a9 0x223e39585690e71 0x1bac3cf885d0e1d 0x16c63f285b08dd7) (w 0xc443c847e5835a 0x1b4c384801490bb 0x21dc43880149123 0xd2408a80a490e3)) (q (w 0x10e43d148938116 0x1e842b487c8912b 0x114422b84f6912f 0x5be0a2816e9133) (w 0x1f5a32fc6110cbd 0x8e244dc7a50ad2 0xdbc38e489d83ca 0xf4c3c5489f8e16))) (q (q (w 0x1312450c6bf0f56 0x8c2451c45505b2 0x892452c24502fe 0x191c31c48a782a6) (w 0x22a620a878a8c73 0x22ae39481650f21 0x18dc456c6530b5d 0x15344118634915f)) (q (w 0x208e32185348c6b 0x52458c5b90c85 0x8ea459c0cd018e 0x192c2b548b583fe) (w 0x5340008593116f 0x5e60bc81811173 0x14ca45dc4110f45 0x194c31b48bd86fa)))))) (q (q (q (q (q (w 0x22be457820c8c6f 0x245fc56109d2 0x13aa2b5c56d0ad6 0x414419456d8a0a) (w 0x230e329859e9183 0x5fc38e48c58b76 0x10443d348c78ea2 0x232e208872a9193)) (q (w 0xf02466c4110f55 0x104445448cf8216 0x15840ed82329153 0x234e0b281ae91a3) (w 0x4b22bec57d0b85 0x59423045c3814e 0x52c228844491ab 0x235e2dc864e888b))) (q (q (w 0x7440ed823f0e85 0x236e281855291b3 0x82a46ec5030aad 0x12c09448df90f6) (w 0xfa442c48e1809e 0x238e2b088d290b3 0x148a472c091024d 0x12a446d48e78686)) (q (w 0xee411e48db89ce 0x23ae1e388dc91d3 0x18aa476c10d0781 0x76c117462b8c66) (w 0x23c60bf849091df 0x16bc479c6530c51 0x23d620888328b5f 0x8b226fc4df0985)))) (q (q (q (w 0x230c31448f78afa 0x230e20887a08c53 0x156247cc1650415 0x9641e248fb868e) (w 0x192c2f348fd84ae 0xf1247fc5c90bcf 0x191c30e49018646 0x191e1f182708c3b)) (q (w 0x240e015802f06c9 0xd7a482c34104e1 0xb4c1e04907853a 0x242e082812c9213) (w 0x24361c0838704e1 0x9c2487c5b10351 0x22b42fe49118732 0x244e0e88216915b))) (q (q (w 0x9c248ac90d06c5 0x8142924917867a 0xf8432345258a7a 0x246e1b985329233) (w 0x13aa48ec1d1047d 0x15740ed82450c6a 0x21ee43d820c8c6b 0x14f246dc8db0919)) (q (w 0x18ac24844838906 0x228e0d188a2923f 0x24c490c16f042d 0x52491c0c5024e) (w 0x1b9a346c6950d1a 0x249e0638925882a 0x1e52494c4150f1d 0x76c43d492b882a))))) (q (q (q (q (w 0x73a43dc56111a2 0xbf4495492d82a6 0x3c1c0892904e2 0x1ea495c387124e) (w 0x24c6034892f806e 0x238c2d8c5b1041d 0x1e44031817f02ca 0x131c264870d0f26)) (q (w 0x10542b087950996 0x445b85c891c7 0xcc01885c984ba 0x36406d809b0132) (w 0x16b42bf85890063 0x12c11f81d1041a 0x238c3a088730252 0x1a6435e8675025e))) (q (q (w 0x1d643c686e50e52 0x26601c8561082a 0x262018c12f0061 0x10cc1fc82df1262) (w 0xe1c13882c51256 0x33c05383670702 0x249c494800f017e 0x1d040bf887a8133)) (q (w 0x1ca43c9870d0f2e 0x4a40718879082a 0xd1c18384f700d2 0x133426884c908d2) (w 0xa6c16b828704e2 0x26421a843106b6 0x3c00680cf014e 0x110a04cc9271252)))) (q (q (q (w 0x22e204dc4d1099e 0x5622d6c1d303b2 0x45a43cc8a7040a 0x56445bc0f500ae) (w 0x144428a84090146 0x1e62471c00d0a7a 0x26c27c492b882a 0x229c11281cf03fe)) (q (w 0xc0447188791267 0xcbc1388303054a 0x10d4218833d05ae 0x3c494809906b2) (w 0x2fc0638927001a 0xcf42184099819e 0x9c4493c35f11c7 0x1ca49ac877121a))) (q (q (w 0x24d417f89378372 0x24e6024880b1252 0x9142a688d70459 0x1af428281db02fe) (w 0x1c343a087930f36 0x15842ae87290f2e 0x13ec14384cd082a 0x40c049887906ca)) (q (w 0x6e44928011012a 0x24ac49a883b07f2 0xf1c02488771252 0x10d41c3838b0866) (w 0x26409581271272 0x11bc0de816e9257 0x2540498365042e 0x4ac093804910e2))))))) (q (q (q (q (q (q (w 0xd7c04a8924837b 0x1240de892b0712 0x26604c812b024e 0xd6417f89370255) (w 0x1bbc2198431121a 0x96408488470772 0x8fc31a86da924b 0x1bf435786ff0a0a)) (q (w 0x1b5c41881470292 0xc041384635802a 0x24ae0ab892d0db7 0x18d40378069044a) (w 0x115c29246358252 0xa9413849358a7a 0xf8c31a893508a6 0x10c41e383e707ca))) (q (q (w 0x33c05f8359086a 0xc741928925024e 0x26412c83090646 0x119c22b853c8c6b) (w 0xf8c12a828704e2 0x10c41ad829b07c2 0x4a2233c389086a 0x424183892580d2)) (q (w 0xa6c14388450992 0xd7c21a835b018e 0x22ca49cc3e307c2 0xf140938129009a) (w 0x24e448686ef108e 0x22c411746ef87c6 0x1dc428281db0a66 0x1cf440684fb048a)))) (q (q (q (w 0x38c085872510f2 0xf1406780bf06ce 0x1dcc35c877506b6 0x95412b876310ee) (w 0xf9437780130dbe 0x119c2b0855d07ce 0x2112233c0990c6a 0x14408282a30702)) (q (w 0xf04219843105a2 0x18d4233884b077a 0x7dc10b40998132 0xe244958467844a) (w 0x24b423346358716 0xee4219863505fa 0xcec093810b0646 0x442233c38b0712))) (q (q (w 0x18d610b81eb023e 0x892377c4150e51 0xbf449680a30c6a 0x49c001843305b6) (w 0x243419d832f0712 0x1ac1b284671252 0x1c0048071004e 0xa41b1838b000a)) (q (w 0x18d604c80cd0256 0x211610389291265 0x110c27c81e90449 0x21e442284c70992) (w 0x85a422c929040e 0x211437788b183d6 0x243431a83f90222 0xe2c2338929065e))))) (q (q (q (q (w 0xd941b1833b0712 0x1c4013806b0052 0x24066812b024e 0x2640018005000e) (w 0x10d416b84308133 0x99413583a708cf 0x4a4046812a8c6b 0x211604c883e8ddf)) (q (w 0x1e0a494c4170ef9 0xb0c263892b882e 0x2441e283c105a6 0x2c0098105024e) (w 0x10c2499c8450132 0x97c49cc4330ff6 0x105c410493b84ce 0x24ec1dd8127004a))) (q (q (w 0x24a44998845009a 0xc043c143bb8132 0x24ee04c839b086a 0x1dfa41cc8390299) (w 0x1324221493d899a 0x84c27c8783098e 0x1b8c133825f0a4e 0x24ec069821d0432)) (q (w 0x941f2832d082e 0x21140938811078a 0x97c04c89291266 0x1e0a1ddc3bb04ce) (w 0x167c0d5493b8992 0x5fc11885bb0aea 0x1e0c2b084c70f02 0x1cfc03882450e16)))) (q (q (q (w 0x26441086bb0f12 0x42407180611266 0x21141dd80f90216 0xa8c21843bb882e) (w 0xeec1f285758866 0xd0c2a943bb908a 0xbf426a8271127f 0xb0c19d83bc89ab)) (q (w 0x212c17e84c704e2 0x212c40881090f06 0x24a41dd84330862 0x250620b88450132) (w 0xf8c13884170ead 0x24a41dd894107c2 0x19ca1ddc8450132 0x16c40d64941882e))) (q (q (w 0x24ec393877f02ca 0x105c42480630196 0x16c64a080a70ac2 0x13e24a1c4170e15) (w 0x26c40686350a72 0x212437180cb0176 0x4a4085812b082e 0x9c4499832d0776)) (q (w 0xa8c422884b0676 0x26449484330862 0x251e2888552928b 0xef44a285b11285) (w 0x211421982ff05a2 0x2641dd81290256 0x76c0b2887c8b63 0x1e1406582450e4e)))))) (q (q (q (q (q (w 0x1aec3c4873f0efe 0x38c2b084171092 0x13dc2a98945814e 0x133c24f84971286) (w 0xd0c1de82c3099a 0xa8c2d882710676 0x4ac42584330862 0x4a407c810b0212)) (q (w 0x26449488450776 0xaa415284348b63 0x1334138844708e2 0x1b8c3ab802b005a) (w 0x4ac20b8849128a 0xeec09480f90216 0xf941f080991252 0x251642285b107c6))) (q (q (w 0x24ec0d681650efd 0xc0c2ce894100c6 0xe6432784350afe 0x13ec28188790a9a) (w 0x9c41228727101a 0x1e2439f80cb0176 0x212437187570d76 0x24cc2b0855d082e)) (q (w 0x24a407c810b0256 0xf941f083c70132 0x21142d883b907c6 0xeee4a283bb0252) (w 0xeec4a184cb1255 0x104c38640998132 0x114422143bb8e16 0x101413584068887)))) (q (q (q (w 0x101e15d83c2880b 0x13da2aec7eb1009 0xc841e0857f868e 0x16c61f285568b3b) (w 0x1c7a371c90706c9 0x24241e248458aae 0x21e60f585009093 0x14ca483c2ff0865)) (q (w 0x14143f9c5630fe6 0x24ae3fa84269213 0xebc499c8850cb1 0x159c1e689418ac6) (w 0x22b41064945881a 0x91c18881db0762 0xabc15a85c8915b 0x252e1c4835e9293))) (q (q (w 0xf041de80510585 0x253e085823a929b 0xf14252c4a5047d 0xa8401b49518216) (w 0xc2c2e440238046 0xe5413840378626 0xe4c48849538736 0x1b6e17e86da9223)) (q (w 0x109a4aac3cd0765 0x18ea416c3b1105a 0x18ee30184e70c22 0x8324abc0f90251) (w 0x15ec2fa48039006 0x19742b1457b841a 0x17862f086330cbb 0x109a319c0610245))))) (q (q (q (q (w 0x10aa2f8c5f10fda 0x197c2fa47ed85ee 0x19642b1465f8ac6 0x256e1ee892a92b3) (w 0x19624aec3cd1255 0x19462b186510ca6 0x174c12e495f8a96 0x19543f884228ba7)) (q (w 0x17d630885f48fe3 0xd0c4b0c3470861 0x259617882e892c7 0x158c119857d0cc1) (w 0x25a6143835a92cf 0x211e3698709108d 0x200a2dbc5c70b6d 0xb41af496b8162))) (q (q (w 0x914117496d86b6 0x4ac01080e092df 0x8e438249718176 0xbc42194973848a) (w 0x25de2db821092eb 0x120a4b4c96d12d1 0xe2421749798712 0x25f613c835092f7)) (q (w 0x10ca4bfc10b0e09 0x131c38c498185b2 0x1744304863e9307 0xd4a287c25d0a1e) (w 0x97231fc60d10a2 0x88c34745cd8b9a 0x25624c3c371130b 0x8c42ddc5bb0ca6)))) (q (q (q (w 0x262e23e853c9313 0x15524c6c33f0a79 0x1b4c459498f8a22 0x91c4bf46d38e12) (w 0x25fe1c489689167 0xef24c8c0a70255 0x9724c9c2bb07c6 0x80429345d18ba2)) (q (w 0x11ea4cac4f70a02 0x5c622d846102e2 0xdf41af80b90d1d 0x1fc42b1447b86ce) (w 0xbac44184288fe3 0x26660e68668932f 0x180a47fc8ff04b9 0x43c1e246038c22))) (q (q (w 0x267612387049337 0x49a4cfc38112d1 0x16ec11749a18126 0x268e1a189688b77) (w 0xf1c1e685530e3d 0x1fd63fa8428934b 0x24ce2b189330761 0x10cc4d3c3410869)) (q (w 0x26ae07b823a9353 0x238a4d6c27905d1 0x38c09348e38676 0x194c2fe83b1135f) (w 0x4aa2fec5630cb2 0x208a329c1270092 0x19562b186550cae 0x47a32bc46704e1)))))))) (q (q (q (q (q (q (q (w 0x197c1a8465985b6 0x111612d84449047 0x7da221c14b0885 0x5140b641f78292) (w 0x5b612c832a828b 0x111a195c4570a45 0x95414244478296 0x7d60a481f4850b)) (q (w 0x642197c259065d 0x51c0c94191828e 0xb0612b82c08327 0xa1a196c2590659) (w 0x115c290428784aa 0x7ce0a481f28a43 0x16a20f8c14903e1 0x115c293452388ae))) (q (q (w 0x130e22a84c28a4f 0x1fea161c2570585 0x114c24245a984ae 0x131622a84c4890b) (w 0x239a3fdc1491019 0x52c04d480d88ae 0x22ce12588b28137 0x9fa23cc44b08f1)) (q (w 0x93c15c427f849a 0x1436227850c8573 0x12c20f1c14103c5 0x94418d44b1889a) (w 0xc5e12883168637 0x10f218cc2510631 0x50c21d443d8286 0x10fe0a1843e8877)))) (q (q (q (w 0x137a45ec5691179 0x10344aa44df88aa 0x217e10d885e91cf 0x78249cc2571271) (w 0x91c43e41e18282 0x5e609f817890fb 0x13524a4c24f1291 0x10344ae44d5885a)) (q (w 0xde128803692ab 0x2416c40d1059 0x15c4000456f8ade 0x10e2c080428003) (w 0x5322b8c5930299 0x165c0a645818b2a 0x5362cc814c8b27 0x9722cac5cb04b9))) (q (q (w 0x175c14c425d8b9e 0x158e33085628533 0x10a2c5c6110b15 0x171c2c640438c22) (w 0x165e32586148b1b 0x16522c0c64d0b01 0x190431245958c9a 0x164e32085928b33)) (q (w 0x185a2e3c6410b99 0x18c412e45cb8c62 0x15be304856e84bb 0x160a2e6c6090ba1) (w 0x171400045838b8a 0x5460a880148003 0x520a5c14b0029 0x51c00a413b8276))))) (q (q (q (q (w 0x5260a48014828f 0x520a7c14f0029 0x1bcc00a45c58dda 0x174637e80148b9f) (w 0x522ebc6fb0029 0x1bfc00a46098d5e 0x185637b80148c23 0x56200ac6670029)) (q (w 0x340ac4007800e 0x460088158801b 0x10f20acc6df02b1 0x94c21d443d84a6) (w 0x10fe129843e8877 0x10ea21ec4490879 0x112421f443b8892 0x185e3b18842887f))) (q (q (w 0x111a312c25b0885 0x114404d444788a2 0x52e12d814a8137 0x171209dc6dd0275) (w 0x1d8c0ac45c58ec2 0x137e16c84de82b3 0x17422e7c7670b9d 0x1db42eb45d18ee2)) (q (w 0x182635c86088baf 0x1852308c7730c21 0x19c400a46158ed2 0x18c612488a4802b) (w 0x255226ac30109a9 0x104c45646418ace 0x193615989ac8c97 0x1c24221896309ed)))) (q (q (q (w 0x1c4c13888e31306 0x22142ee46618e12 0x199e178864c8bbb 0x1fea357c0ed12dd) (w 0x110c27b46df8426 0x13e2376c9830e12 0x7ac11246f3812e 0x10cc1fc811103d2)) (q (w 0x194c09384d305fa 0x119c1ac838b09f2 0x1c2422186f302da 0x9c10b46f784d6) (w 0x198437b86ec8df7 0x1c0a446ed9306 0x1bcc0b646f7801a 0x1bb41c486f389ee))) (q (q (w 0x260c384844308ce 0x10ca376c66104d6 0x105438646fd878e 0x210e15983b48dff) (w 0x2502452c88512b1 0x119c33048ad8566 0x250617e84d291c7 0x11dc41c49558866)) (q (w 0x94069495d88ea 0x64a4b1c129024e 0x20ec29149ad809e 0x14e421987130e12) (w 0x9ac4c1894111c6 0x10ca376c6ed0cc2 0x260c4aa48e385a2 0x1986376866107c6)))))) (q (q (q (q (q (w 0x15fa376c2fd0e31 0xcfc280457f867a 0x38c094494189f2 0x1c624d8c06112ab) (w 0x26d633089b38992 0x17224dbc5131315 0x4624dcc27b04ea 0x26ee07a8129008a)) (q (w 0x186a4dec09102d9 0xfe448349bf8002 0x270e02581929383 0x22424e2c0010bd5) (w 0x271e0068011000e 0x2726389821f0392 0xda4e5c30909f5 0xb642ac49cd84ea))) (q (q (w 0x27461fb8433139f 0x8ec11c84c11359 0x2756002811093a7 0x4ac093865300e6) (w 0x2766030812a93af 0xd4a4edc8a50765 0xb441de49dd8612 0x277e1f1897b0646)) (q (w 0x177a4f0c28306c9 0x199c4f1c4e70c72 0xc4426387170872 0x1c6c38489690e16) (w 0xd0420a8715136a 0x26d438d8505067a 0x1c7438c83f30e3e 0x1c4c13883e10e1a)))) (q (q (q (w 0x269c13849e58e12 0xd4a4d3c7090e26 0x269a4f3c3b1110e 0x18824d3c9b313ca) (w 0x9e422d83af0c06 0x1c5c21c89e58566 0x1c2a4f4c311098e 0x14f423989e912fe)) (q (w 0xcf41e389b50e36 0x262c38a83e10e1a 0x9c41a383410e32 0x27a64d387090e26) (w 0x27ae3898221138d 0x262c4f4897f0775 0xcf41a089a70e32 0x1c4c13883e1068e))) (q (q (w 0x209c17743bb8e12 0x1abc27183b09317 0xeec21849a78a9a 0x27b6058835293d3) (w 0x9ec4f7c2751291 0x10e428289e293e3 0x1c5c38a871f0cce 0x10cc26384c909aa)) (q (w 0x1c2c18887130e12 0x27a41c089b50e36 0xeec384871304e2 0x11e2333c7190e3a) (w 0x17ca23cc5810c46 0x10e41a8848d0c56 0x160618882b304f2 0x4aa311c307085d))))) (q (q (q (q (w 0x42c1e149e380d6 0x25b4046889093e7 0xf0402889f586be 0x27e618e89f7877a) (w 0x1c244fdc4c71299 0x1c344f4833b0e32 0x1c2438982710cce 0x27e44a146678776)) (q (w 0x32c09546ff8dfe 0x1bfc1c0894293f3 0x1c2438982710cce 0x2ac4a443bb8776) (w 0x29c093466784ea 0x27a24a1c0e30dff 0x1c4c13883bb0726 0xc241af43bb8e12))) (q (q (w 0xf4c07689a693d3 0x27f631c85fe934f 0x25ca31dc63b075d 0x13a42a6817503a2) (w 0x18ac31c864f0926 0x25ce30085ff0bf6 0x22444ffc04b0479 0x4a438280cd018e)) (q (w 0xecc07180ed024e 0x18ec188870b12e6 0x1c5438b84390566 0x1ac438c84c9098e) (w 0x1c6c28283c707f2 0x1bb421949738e3a 0x47404580a28ddb 0x25cc376408b823e)))) (q (q (q (w 0x1bb64da83bb0e1a 0xeec37689d10e3d 0x25ce01483648ddb 0x15641dd83f71301) (w 0x2746184835a9303 0x1c72500c3c70ab1 0x131c38b4a038fe6 0x281e25e8558940b)) (q (w 0x155a4e3c713138d 0x23fc18c4a098a2e 0xebc17184228633 0x2144442860f06a2) (w 0x282e32d89591002 0x1c5200ec01d04fd 0x2fc1af427f8992 0x9c2507c309141b))) (q (q (w 0x18ca508c3fd07fe 0x283c456463381c6 0x24fe1a0893e9427 0x7250ac1cb138d) (w 0x165417582e90baa 0xcba00ec3790836 0x16561b1835b0122 0x175607183090761)) (q (w 0x1c5250bc1351331 0x2fc1b14a19899a 0x287610f89c69437 0xdf43478a131409) (w 0x1c7444f871906ce 0x284e171845a940b 0x2662402c2831009 0x183c2118a1f85f6))))))) (q (q (q (q (q (q (w 0x281638c8a051002 0x9ec1aa801905dd 0x124c13c843c9443 0x2fc0924a2385de) (w 0x18450783b501c6 0x200444285e305d6 0x12cc38b82b312b2 0xd9c1e6871f0e32)) (q (w 0x15641be868f0836 0x227c1e6871f078e 0x13da092ca050e3a 0x1fca512c517063e) (w 0x289e1e3871f11ba 0x494502871d079a 0x281613f8718824b 0x2532514c51909f1))) (q (q (w 0x28ae38484b3097a 0x1c4412e84750a69 0xc6a516c7e90e0e 0xf6451685e91212) (w 0xf1c3868a2b0e3e 0xd5404183350612 0x9e432d885106a2 0xb2c16482e8945f)) (q (w 0xf400c80009463 0x287c00cc2ed05d2 0x227c1aa83510106 0x1c1c368870b04f2) (w 0x141429784750ba6 0x17a418d85590e3e 0x20c5178a31145a 0x178c1a88355066a)))) (q (q (q (w 0x196c40088510fd2 0x1c74383871104f2 0x227c38583c7024a 0xd54041831a943f) (w 0x4cc4cc4a2d86a2 0xc6c00c85ea945f 0x661a883550106 0x28b218dca1f04fd)) (q (w 0x3e41e045eb91fe 0x1ac048889091ff 0xf041e18127009a 0x181c1ef4a1f8252) (w 0xc2427b43df8b8e 0xc6e18d87188c0f 0x13a42738089062d 0xaec3f589f4862f))) (q (q (w 0x1c241de83c1057e 0x3fc44849f58e26 0x28c61de83c3064a 0xbb4174803d0571) (w 0xf1c19188fe8573 0x1c72519c3dd0d62 0xc6c519871b1212 0x1a3a51ac1250e1a)) (q (w 0x1c7250ec131143a 0x1c62513ca35144e 0x27824ccc2fb1332 0x201451849e181a2) (w 0x1c4438a801d055a 0x1a3c1ba834d0e0e 0x761e3836706fa 0x27d42ae83251121))))) (q (q (q (q (w 0xafc15d87130e12 0x20140608a30900b 0x1c5c15c827306c6 0x176420d801d0872) (w 0xdd438387110b8e 0xd9c1be868f06f2 0x1ac41ec870d078e 0x18e42f1831707ba)) (q (w 0x21842f3865b1002 0x1c1c38883d90a0a 0x761ba8379069a 0x2fc22d827306c5) (w 0x253418484e70a5a 0x1c743848559097a 0xae638b843906ce 0xb3e16782c90919))) (q (q (w 0x18e430e82b90e19 0x28144c187190cb6 0xc6c1e3801d0e3e 0x289c1be868f024a) (w 0xc8c4fb401d8e3a 0xae400e871a8573 0xf1c18d8a2706ce 0x18b200ec1250e1a)) (q (w 0x9e413f431b8b32 0x253418483510b33 0x1c7c2ac84b3097a 0x1c2432d88511212) (w 0x1c2c092870d0e3a 0x28bc35845c78e32 0x242438f85d987e2 0x1c3438e85c71256)))) (q (q (q (w 0x171e00e8719024a 0x9e43f985090bd5 0x1c743838711140a 0x21442e3870b024a) (w 0x108c17982f70cb6 0x171e00e88010c1e 0x1fcc2818a2b0aa5 0x281413c83510612)) (q (w 0x1c6438f865b10a2 0x24ac2e3871f0bb2 0x1c3438e870b0e32 0x110a2e3c01d024a) (w 0xc8c27b84c9098e 0x1fcc28185050e36 0x12fc2aa462d8e12 0x140c2ec8556900b))) (q (q (w 0xa041ad45d99406 0x18b42ec871e93eb 0x7438e87191256 0x76092870d0b8e) (w 0x13a418b80891389 0xe4296816909ce 0x2244381845b08c2 0xd6c4b680c304e6)) (q (w 0x1b44383847b06be 0x1a3c1ba836f06ce 0x12bc246408986fa 0x15ac2e985710562) (w 0x7740b080390002 0x30c06087031122 0x1174139827d06c6 0x13b4296850708b6)))))) (q (q (q (q (q (w 0x224184832509ce 0xd9c36887070e22 0x1a3c386837506f2 0x132438a843906fa) (w 0x256430e863911e6 0x1c6c26387170cb6 0x49438e801d113e 0x2241918a0c8113)) (q (w 0x494386889f06ce 0x1c7400e837d0d1e 0xafc1e1401d8e32 0x30631f84268113) (w 0xcb2061c28306c5 0x264c092c3c3012a 0x58613583e30576 0x9ac158c6db0865))) (q (q (w 0xdd61dd87130e12 0xf8c38683111159 0x131c38b8375078e 0x1c2c00e870f0776) (w 0xd9c3f943758e36 0x1c7438d8505086a 0xdd400e870f0602 0xc241a843758e3e)) (q (w 0x110c13c899508f7 0x1c241b384c90e2a 0x10d4133870b0e26 0xc04263865b10a2) (w 0x743878375136a 0x9e41aa43758e32 0x8ec0ce89ac895f 0xe0421845c78472)))) (q (q (q (w 0xa6c2ca45d98562 0x20a231fc2670c5b 0x1bb6376889f870e 0x271613382810b29) (w 0xdd24fbc63f0869 0x1c3c38487130bb2 0xf8c3764a03803a 0x1c3c1ba83bb1406)) (q (w 0x1c3c1ba889f003a 0x1c621bac719003a 0x15d44c0489f9052 0xdac13d89489303) (w 0x49c053835306ae 0xec41d780e301ce 0x196c4ac8851110a 0x1c7436887110622))) (q (q (w 0xe1c4fb436b8512 0x1ac4386836b0e16 0xf1c41d83fb07ca 0xdd438987091302) (w 0xdae38d801d0e1e 0x2544c0c2c30785 0x27de4a6832d0016 0x1c54501c0a7095d)) (q (w 0xecc07184c9024e 0x196c4ac8851110a 0xd9c38587170566 0xf1c41486ed098e) (w 0x26d42ba83e50e1a 0xdd400e870f06d6 0x3ae0758036803b 0x9c200ec01d0e31))))) (q (q (q (q (w 0x26121b5c3ef07d6 0x33406143758262 0x1a409a866887df 0x207409486d30d1e) (w 0x49a369c70b024e 0x151424646ed81f2 0x207607c8a1e8a8b 0xc24156854509cd)) (q (w 0x1ac407c83c10786 0x2664214498587ba 0x23cc30789851333 0x196c4ac88010c72) (w 0x1c344d987150872 0x1c2a502c71f0e2e 0x1a413c8891018e 0x49c0948171004a))) (q (q (w 0x1c441ea85cd0c4e 0x19a417982f70e0e 0xdc43474a1f85f6 0x224406380b70e16) (w 0x49c094802500d2 0x14a450f892b144f 0x196c30e871f003a 0x47250fc2fb0cd2)) (q (w 0x289c0128073008a 0x289e07c81270252 0x260c3878a050e35 0xdd440e86b0940b) (w 0x207600e82fb0cd2 0x108c51383750d61 0x18e4479860f130a 0x10e432d89591002)))) (q (q (q (w 0x7440e89b30e2a 0xbb240ec71f0e2e 0x184094498580c2 0x1c6c40e8a04944f) (w 0x20764c1870f0e1a 0x140c4a684bd0aa5 0x281627684e90612 0xf0c18482ad11b5)) (q (w 0x27e438148db8782 0x211c382806b03b6 0x23cc50288db0216 0x10e432d89590c72) (w 0x1c6433484c90e2a 0x27e638b870905f6 0x7de10b81ff03ed 0x1c2a502c0cb02d6))) (q (q (w 0xbc230836304f2 0x1c0c065821702b6 0x13a2017c1d103b6 0xd9c382802f11ba) (w 0x236c215810b108e 0x187431c88f30c1e 0x10e432d89591002 0x1c6c4fc89b30e2a)) (q (w 0x28724fcc70d0e2e 0x236c07c86b1107a 0x196c4ac863911e6 0x27e44d987150872) (w 0x1c34387871b103a 0x25ba40ec9830e2e 0x3e438286b1005e 0xbe071810b108e))))))))) (q (q (q (q (q (q (q (q (w 0x10a44958a1f06ce 0x20bc32d861d0e3e 0x211e400860f12b2 0x3e43698a03024d) (w 0x108621083750d62 0x1b4c09482791309 0x10842118367005e 0x20bc413860f108e)) (q (w 0x197440088510c3a 0x1c5421c865b12b2 0x1c5c00e871f1366 0xf1c4cc402f878e) (w 0x1ac41ba88010c1e 0x260c40e802f07e2 0x1c34387871b003a 0xe341c18270805f))) (q (q (w 0xf541b4842286eb 0xe7c1cb827086d3 0x20761a38524872f 0x1f8e1a082d70fc5) (w 0x120613384810a49 0xc5a092c1250779 0x5c413c82e30a8a 0xac10a81448a8b)) (q (w 0x1562015c36308e2 0x14742ab42158972 0x236e25b8558908f 0x8e411e809303e9) (w 0x2616266844492df 0x266613382a50a49 0x10d24fcc431005d 0xf8c1dd87131332)))) (q (q (q (w 0x74017870d13f2 0x280e1f2843093f3 0x27e6017870d13f2 0x287632d863909cd) (w 0x287e09285a90865 0x1c4c48883e30726 0x27e41c4870d0e12 0xeea017c02f003a)) (q (w 0x10d24fcc26704d6 0x12ac2e44a2b85e2 0x123413e8277007e 0x1c5421c845b0926) (w 0x23cc473871908fa 0xc3c18a86030c3a 0x22b4400865b12b2 0x7436887070e22))) (q (q (w 0xf3438b82b30e36 0x25a213bc473005e 0x149413387190992 0x22b418483110e16) (w 0x1c6c00e87130e12 0x9dc01783cd0e2e 0x9de4c1870f0e3e 0x7423ec47d0e31)) (q (w 0x12342548a00945f 0x28044e888ac9403 0x116c13982790e16 0x23cc51787150872) (w 0x1c6c32d89590c3a 0xbc4c187170566 0x28024e8c47304ee 0x23cc4d987150872))))) (q (q (q (q (w 0x1c5c159871b12b2 0x9de13b802f1306 0x744115823f0e09 0x5d429e850309d2) (w 0x23cc1d9849301c6 0x196c4ac86030c72 0x26cc38a84391002 0x1c6c00e89d104ee)) (q (w 0xbc4c187170566 0x1c4c23e852484ef 0x11f613b89f9003a 0x9cc13c85950e15) (w 0x116c23989348a4b 0x10e432d861d0a4a 0x1c6c1d6847d0e2a 0x7401789830e2e))) (q (q (w 0x10c223ec27713f2 0x1c4c23e89d19076 0x7423f82770e12 0x22b41e38430945f) (w 0xbc13b871b0622 0x25ea518c9830e2e 0xac41d827312ca 0x178c518870b138a)) (q (w 0x111c1d687131002 0x260c38b82b30e12 0x9dc517847d005e 0xc6c2584965803a) (w 0xa4c166819702e2 0xba422d848d0926 0x25642f1861d11e6 0x10e429288010cb6)))) (q (q (q (w 0x11f429f89650e2a 0x1c5c159827713f2 0x7429487111306 0x9de38d802f075a) (w 0xc6e1a989430769 0x11f613a80b31291 0x109c292ca170e31 0x25ee188897c92cb)) (q (w 0x1c3c38c8a170c81 0x25ec38583910d1e 0x741b388010bea 0x26cc38a871b04ee) (w 0x2594387497d805e 0xe4434787ef0c16 0x20042fa897b0e16 0xbc1b389b30e2a))) (q (q (w 0x280400e82770e36 0xacc21c897d0e3e 0x256447989830e2e 0x1c6c01789b30e2a) (w 0x197e32f897a92cb 0x28624bec6390cb5 0x25941c4870b0cbe 0x1c6c017827706ce)) (q (w 0x180c18d49c5803a 0x1c5c15988010bea 0xe243858311138a 0xbc13b836712ca) (w 0x8e2017c01d0e36 0x134a13bc1eb0312 0x7218dc9a5097a 0xb541de4965843a)))))) (q (q (q (q (q (w 0xfb44a342d585ba 0x27160d0811e934b 0xb5619182d506e9 0x180c47380e30da5) (w 0x1c5c15988010c82 0x1c3c38c834d098e 0x186451146d386ce 0xdc2e6803f0076)) (q (w 0x288447382f705e6 0x17d430188f30846 0x20044ac860b0bc6 0x260c38b82b30fde) (w 0x1b4c3858a0b0616 0x1b443838711079a 0xd9c387802f09c2 0x28cc292892a8da7))) (q (q (w 0x1c3c00e83910d1e 0xbc369870d06ce 0x9e423d84f68a4b 0x6223dc7150886) (w 0x1084495401986d2 0x7440085f50e1e 0xda41ea85ea86d3 0x9e400c82f705e6)) (q (w 0x178c2fa871904fe 0x1c2c3f788010c16 0x1c7c369870d0a4a 0x138436887070e22) (w 0x9fe1b3870f005e 0x13dc184831b1159 0x1c241ba89b30886 0x74288870f0e26)))) (q (q (q (w 0x260c38b802f04fe 0x1c2c4d9847a8637 0x1c2440085f50636 0x9fc00e851106ce) (w 0x269218dc983005e 0x208a16ac37505aa 0x110c13c84f70612 0xb5438589b30e2a)) (q (w 0x14444c1831b0e1a 0x1c4c384836704fe 0x22b213fc01d005e 0xb5638b84430c0e) (w 0xc6e10988030e05 0x1c2438c84c705a9 0x26cc38783cd005e 0xb5600e85370e3e))) (q (q (w 0xba4199828d0631 0x2854334428d8846 0x21c146836985f6 0xacc45684ab11ce) (w 0x152c38c84c70e2e 0xb5429e85030a2a 0x182c32785e30c06 0x1c1c38887ef1002)) (q (w 0x9fc00e802f09c2 0xa36387871f079a 0xbcc01d801b0b91 0xbbc185831305ee) (w 0xacc456864d11ce 0x200430185e3079a 0x744105401b84f2 0x1c54221801b0a02))))) (q (q (q (q (w 0x1c644b287030992 0x260c38b88ad0612 0x1c44384865b0aee 0xf3401786d10e0e) (w 0x6e38f828d0e1e 0x110c28081d10635 0x29c4c187190992 0x9fc384832306be)) (q (w 0xa36017801b0e1a 0x108a16ac4db0e31 0x14f428a8369130e 0xa3438582d50e32) (w 0x7401787ef0c16 0x62146c27f0e1e 0x138436887070b32 0x1c643f7860b130e))) (q (q (w 0x1c7c1e382b90e16 0xa3440085e30bea 0x6c00e827f0e1a 0x28b200cc02f0e1e) (w 0x106c12e85e90b32 0x1c2c38c801905ee 0xf1c1ea83d90572 0x1c44400828d0bea)) (q (w 0x1c7c38784e10e0e 0xbc13f801b0e1a 0x1c6440289ea8033 0x7401780190a22) (w 0x6e21b84a68033 0x227a13fc29b0869 0x6401789b50732 0x9144d34019803a)))) (q (q (q (w 0xbe25c8554803b 0xf0a146c37113d9 0x236c13842b986d6 0xc6e282854c85ab) (w 0x100a1b4c645084d 0xb4c482436b84ce 0x10860e388628837 0xd7a23dc0a713b9)) (q (w 0x13da26dc3270192 0x152e18f85258a26 0x436194810d0789 0xe822ccc32706bd) (w 0x4a22f5c26504d6 0xb4c48b460780a2 0x19a623f853c8c8b 0xcba369c36f0855))) (q (q (w 0x9ac26148238676 0x245e1888352913f 0xd424b2c7eb1435 0x31409349838622) (w 0x17062e08230930f 0x24441c483e30249 0xb5641d82d4934b 0x269e38c81c913d5)) (q (w 0x1c3c4d9c5690e3a 0x2c4076864a93bb 0xe4c4b0853c8c97 0x10cc1cc883a92c3) (w 0x14642ab49ed886a 0x282e28c85549403 0x10e42a085430c75 0x1c2c38d83110b02))))))) (q (q (q (q (q (q (w 0xd9c1cc8389136a 0x10d415985650e3a 0x132426387150e2e 0x27b22a0c0190e32) (w 0x150438f87130e12 0x2794295863a8a87 0x14ae15984390622 0x1bcc28c81c9138d)) (q (w 0xe1c385852b0e36 0x10cc1e383f31076 0x131c38a87170886 0x150c38e87190992) (w 0x150438f87130e12 0x10d4386801913ba 0x2582221c01913ba 0x1c6438e86db09b2))) (q (q (w 0x6438987090aca 0x1c2426a87188a57 0x1356295871f0e26 0x1c6436d83f30861) (w 0x110c295871f09aa 0x64389870913ba 0x135619d894c8887 0x156425e84b304e2)) (q (w 0x15064d980188a57 0x24441c983e30561 0x1c242b287190e3a 0x1c2429545438e26) (w 0x10ca295c3e50e26 0x150c38f858187ca 0x110c00c85410e1e 0xa8c29587188c77)))) (q (q (q (w 0x1c3c2a1871f0c76 0x14ae22180190a82 0x110c2b28a030e3d 0x1c742b4870f0a56) (w 0x155200cc019134e 0x8142aa44438346 0x116e21f845a8a83 0x1b5a2a1c0ed0761)) (q (w 0x694039463b81e6 0x1c5e122854e8e13 0x10a24b0c2b30765 0x3d431d49a785f6) (w 0x63e0c7823e8c77 0x9c24d9c37d1255 0xf124eec3f907ea 0x3436b49e58216))) (q (q (w 0x1562501c72f0022 0xbec3354a1587e6 0x406080823c942f 0x51601381b50289) (w 0x13da0dac0071405 0x5b2501c3430676 0xc444444a198676 0xd043234a1b9306)) (q (w 0x288607b81288c8f 0x124a4dec33b1379 0x155c39d4a238566 0x1b5a516c3c707a6) (w 0xea2517c1070206 0x6d21d2c3a504ce 0x7bc11d41b58e5e 0x8e011807a8753))))) (q (q (q (q (w 0x28c60f4851509f1 0x4ac519c02906c5 0x8e40838192946b 0x24c11c4a378476) (w 0x1b450b4a39847a 0x13343994a178e06 0x28f610f81b49477 0x13a240ec81d0a79)) (q (w 0x8040fa4a3f83b6 0x23c01281489483 0x29162d381aa9487 0xd8a485c0c71215) (w 0x3344194a479046 0x292e04781489493 0x140427b820103e1 0x33408488f4949b))) (q (q (w 0x22a4485812b0252 0x31c4404a4f9082 0x1bc03888f514a3 0x294e42088a9149e) (w 0xd7c52ac29d050d 0xc8c2804a5786ca 0x13dc100850094b3 0x7c428042018646)) (q (w 0x23d252dc3230402 0x29764548109020a 0x297e06680c70dcd 0x2302530c0cd0255) (w 0x10dc24948c18212 0x237e46f822e94c7 0x1e92532c2171195 0x23141164a67898e)))) (q (q (q (w 0x15dc10648c58356 0x5fc0d58a698b42 0x294c38785611176 0x1d0c46488d9014e) (w 0x1340258901047a 0x232c06680c711ea 0x1844208127019e 0x22ee53388a9149e)) (q (w 0x8cc46881d114c9 0x5fc0d5859f105e 0x184529870f0ac2 0x9c085874301c6) (w 0xa41b283231192 0x293c45d812114ba 0x73a468c8411152 0x914466883d098e))) (q (q (w 0x5940d648cd94a6 0x1c3c2b084cd1186 0x8bc2df857914a6 0x7dc46581db119a) (w 0xc8c46488d10f46 0x9c01483650772 0x4843a186bf00d6 0x42c07c810514ba)) (q (w 0x293c03088bb01c6 0x16fe45485611082 0x49a420c6290921 0x10442df48a9818e) (w 0x1a5c063868c8b7f 0x230e14082709177 0x22e20b7c16f03ed 0x100a464c16702be)))))) (q (q (q (q (q (w 0x232e2ab855505ba 0x2472466c1db09d5 0x23460d4821102ea 0x6a2275c63709d5) (w 0x76c10548d98b4e 0x94c22488b891eb 0xaa414f83629173 0x294e03181ac949f)) (q (w 0xd941af802914a9 0x5bc01381f694ab 0x23162b088c482df 0x297608280910259) (w 0x299607c83f10785 0x29ae06580c51041 0x266c196833d0785 0xc00580d294db))) (q (q (w 0x29c619e832c94df 0x20ca539c1650f41 0x9041164a758176 0x1b9a53bc24703a6) (w 0xc253cc0b70176 0x13042ac4a7b8b16 0x29fe21c84e894fb 0x155a540c4b70aa9)) (q (w 0x1fec2aa849911d2 0x2a0412c83750de6 0x144427c84f7012e 0x11542aa48e99406) (w 0x1bda474c51111d2 0x14f40ff8453005e 0x13dc12c809711d2 0xbb2474c51109f2)))) (q (q (q (w 0x168c0d74a8184f2 0x21560b288548b47 0x2442539ca730e55 0x24a40858647080e) (w 0x16fc1cc83890de6 0x101e50184f704b2 0x24a615d83e30785 0x9e405888530421)) (q (w 0x1a7c3be824b02ca 0x24a2429c72f0f5e 0x198442989110216 0x7441cc839d099e) (w 0x1fec203836704b2 0x13dc19184f9012e 0x12ec0c484a68cc3 0x7fc13682bb0dee))) (q (q (w 0x12ec3db82708977 0x12ee12c80970ff6 0x92c058857b0519 0x1e8438a87310d42) (w 0x23e429548538efe 0x23e612587188a57 0x16dc39a89298a56 0xd9c13c83510bee)) (q (w 0xe7c26788530f06 0x74419186610976 0x1fec2038a030612 0xe7e27c84f7012e) (w 0x196a25dc0f7024d 0x1c643ec824b0ace 0x1f1449485770f4a 0x1bcc1c484cf0e6a))))) (q (q (q (q (w 0x23a43fd8407073e 0x13e427b809703a2 0xf74213439f9406 0x131c266839e880f) (w 0x8f402882c0873f 0xc8c0c481a3094e 0x131c266848304ca 0x25c0ff86f70ff6)) (q (w 0x114c27c84f704b2 0xbba330c39f0a7a 0x8f2429c7c504f2 0x198437989298216) (w 0x131c266848304ce 0x7fc22986f70312 0x9641cf853d0ff6 0xe7e27c84f7012e))) (q (q (w 0x1742330c8f70ac5 0x23de3dd800d000e 0x20d2501c1bf000d 0x2a0e3a3800d000e) (w 0x4aa542c10b047d 0x2a2605d8a8780e2 0x2672545c10510d1 0x1774175499d8496)) (q (w 0x20b61b7882c951b 0x1c0a547c0111505 0x91c1248a3d037e 0x6c451c4a918436) (w 0x2a4e05b81030246 0x1bc54ac149046d 0x2a240d8c1290362 0x8e254bca9302b2)))) (q (q (q (w 0x41c0a38a998292 0x5645498a971512 0x2a4442f821f037e 0x27264e4871890bf) (w 0x28f4548c1c90e69 0x217c4e4824b1527 0x41c11e485f8436 0xee419e832e9393)) (q (w 0x15541a3832a952f 0x13e44a085229537 0x2a7e013812a953b 0x2a86037807102a1) (w 0x14ca551c093042d 0xacc4cb436986d2 0x265e2b0855f05f6 0x852552c09509f5))) (q (q (w 0x20b254dc4b91536 0x8e2416c55f0622 0xcf40b64aa783ea 0xf1442482c29553) (w 0x23ee47d832a8587 0x8e2407c80f033e 0x23ec2904aab83fe 0xf341e786ce8a43)) (q (w 0x41c081883291f7 0x278452a4aad8e86 0x40c3a38010955f 0x2ace19181109563) (w 0x2ad635881310d1d 0x2ade34981310d69 0x1a2255cc09b09f1 0x1a6255dc6cd06fa)))))))) (q (q (q (q (q (q (q (w 0x6f255ec79906fa 0x132424241bd819e 0x85c27a8471149e 0x28140b589e10506) (w 0x47a527c005019e 0x2a0c48681a107f2 0xe1c4da82490e8e 0x72425384d2957f)) (q (w 0xb04003819d0346 0x2afc1d5826504d2 0xc8c18f81110146 0xa4557836309ea) (w 0x7dc095812700e2 0xc43b885f042e 0x6f410c8a4f000a 0x6f40678a9f019e))) (q (q (w 0x91c0da41bd843a 0x91c3a34a4f9506 0x1cd2541c011036a 0x2a7e1248703038a) (w 0xbaa55fc247037a 0x186c21e4ac18bb6 0xacc1744ac38ae6 0x2b1e15982ea958b)) (q (w 0x10ca564c0f31151 0x295a32cc3f90cb2 0x132c3a64acb864e 0x1c84567c99d159b) (w 0x22a20dec1bd157e 0xf344cb48a98206 0x262e4c58600932f 0x1a55fc0cf10e1)))) (q (q (q (w 0xbec2154ad18442 0x2b56525823895a7 0x6fc56a8aab02b1 0x4ac09480cd020e) (w 0x2b560dc81bd0366 0x33c034806b10e1 0xa45238aae95af 0x2b66083810b10e2)) (q (w 0x8740da824b13d5 0x11c42694adb8442 0xcbc11c84f5073e 0xd8c19d85390a76) (w 0x4ac0a2802906ca 0x2b7649488a9019a 0x2b74517824b1121 0x22a40ce823d020e))) (q (q (w 0x2b5456d821d0392 0x92c3944adb837a 0x92c36b470d8e1a 0x92c3954add9122) (w 0x12843124adf8e1e 0x22c411c8a9d02d6 0xf743cd4ae183d6 0x1a0a47dc8fb0d7a)) (q (w 0xda2571c6870a0a 0x1552572c5610abe 0x73c1028ae789ae 0xcbc45888a7044a) (w 0x42c1b283630676 0x49c0358029004e 0x229e45480cd0256 0x4a256ecabf15b9))))) (q (q (q (q (w 0x2b72574c10713fe 0x2b5442f8ae9114e 0x229e0de88a915b6 0xd941b18ae11045) (w 0x2b6c42f8aab044a 0x4ac01488a71152 0x6f406681270216 0x73c2638192914f)) (q (w 0xc56a88a7033a 0x229e066812b00d6 0x2b6e26384c90c49 0x10c4570c4670811) (w 0x2bb6263873495d7 0x2b544538ae915b9 0x8da0dec1bd1152 0x15844f348a783fe))) (q (q (w 0x1c6c125873693cf 0x2b76184831109fe 0x1c2a47cc8f90e69 0x1c6a577c7270496) (w 0x2bbc184831109f6 0xf4c4224af18e1a 0xdcc57889e7078e 0x2bbc34786b10e3a)) (q (w 0x128456e48458e1a 0x1ce41b98a2d13ce 0x211412586910d66 0x29bc0538aef0326) (w 0x42c38680f701c6 0x81411088b50472 0x6f442f815303fe 0x4a4521823a908b)))) (q (q (q (w 0x271c0e487189487 0x23e2578c84515bb 0x2bc412581b50392 0x17c448b4845908a) (w 0x23e621c87308be3 0xa62578c2790e61 0xcc23a82ed0bb6 0xeca019c56105f2)) (q (w 0xd4214cc5611316 0xad415780371112 0x28b41b980330532 0x1c56882050e72) (w 0x1a442b082791522 0x1cb436a872f10be 0x132439a4033802e 0x8840ce8aa68533))) (q (q (w 0xa64398488995a2 0x38c0de8aef0066 0x1ca407b86b3145e 0x184035866b0216) (w 0xce51788450256 0xcc4c5c845024d 0xecc14789488067 0x17b42fd80db06aa)) (q (w 0xc2c309860b0b1a 0x2ad44f384270626 0x1c442b0855f06e2 0x217c34780b10da2) (w 0x3dc07181bd15de 0x224400b88b30e1a 0x40c019824b020e 0x15542598192851f)))))) (q (q (q (q (q (w 0x54c1028aab039e 0x2114095806b15ba 0x26d413285750812 0x40c083889101ee) (w 0xcc12589f91166 0xdcc444871c8c27 0x184c38d831113ce 0x217c34780b10e26)) (q (w 0x224407181bd15de 0x1c34081824b020e 0xa3c56f80331166 0x27ac102880c851f) (w 0x20f42ab84310c26 0xf4c1e7871f15be 0x1c34358828f078e 0xcc12588b301ee))) (q (q (w 0x2ba452140339316 0x184e13d89cc851f 0xda368c0630cd5 0x2aaa386c2b5055e) (w 0x2a2434f8a030366 0xb7426147118066 0x155c2aa818d0987 0x1c7e1028aab0e3b)) (q (w 0x8fa422c1070251 0x49a444c1030376 0x40c44488919496 0x1a54019806f0d1a) (w 0x4a2444c71110be 0x211434648b38206 0x22cc444871110be 0xb7c02e47119112)))) (q (q (q (w 0x34a422c1170236 0xcc038812715aa 0x2226094871101aa 0x272a4c5caab1405) (w 0x1bcc55349cb8a06 0x262c0ab845704de 0x26c09580cd0366 0x42c019800900e2)) (q (w 0x6f406941b39112 0x35401981b90256 0x22cc0d9c1b30e22 0x2c47282c28e23) (w 0x99413384089113 0x228647d88a09167 0x1c42472c8b30ae9 0x49a019c0330376))) (q (q (w 0x40c019823f011e 0x2a941d440338366 0x155426185568367 0x1c461dc8aa88987) (w 0x262e17f830304e1 0x10ba0b8c27902e1 0x22144b049cd8db6 0xaa424249e792b2)) (q (w 0x123a29dc53b13d7 0x20ac0d649f982fe 0x28b623f82709407 0x22343d585690fbd) (w 0x10e43fc865c945f 0x92407689da8ff3 0x1d441b9869293b7 0x1ce41b986909487))))) (q (q (q (q (w 0x2a9615284849523 0x2a9e34683730c21 0x2b561b783730d35 0x2b5435483710f51) (w 0x1de41be869695ab 0x314551898695bb 0x117e13c845e95bf 0x2bce133826b060d)) (q (w 0x2b5656a8add0f0d 0x208256ec2b30fa5 0xa7c4b44af590e2 0xdc43514af786b6) (w 0xdc43d34af98f46 0xa1c1b04afb8d4e 0x9944a98828850f 0x34008861495fb))) (q (q (w 0x2bfe11087b315a2 0x6d2580c1c90369 0xf9c4084b03838e 0x2c1e4868434960b) (w 0x1b6c584c98b039d 0x2c361c386469617 0x2c3e05b80bb0dad 0x26a223c25b088d)) (q (w 0x68c26f409b84b6 0x26604c85be89bf 0x2a5a4dec3591379 0x33c5354a97812a) (w 0x28f610d8a3c94d7 0x191220dc2570835 0x2f4587464584b2 0x1bde00886f6961f)))) (q (q (q (w 0x245a18dc5650635 0x2ec4f149178826 0x293e5418a4e9623 0x18fa326c4150c99) (w 0x10544bd463f8546 0x1206134848092f7 0x2a6a45cc1431171 0x242ae4a8382a6)) (q (w 0x2536425894c8abb 0xc624cac8991329 0x14502431984a2 0x197e20a865e940b) (w 0x2aba38fc1530e3d 0x4144444a9b804a 0x24c600189309113 0x2322484c5651211))) (q (q (w 0x112c4ae48c9827a 0x27de42589f692bb 0x1bda4d2c3931349 0x103c14646f782b2) (w 0x260e2098982851b 0x236a0d9c1ef0365 0x10544564aaf87da 0x104e2098a1a915b)) (q (w 0x12be26884af0e61 0x9e417d806305d9 0x1d1c5474a1b881e 0x250429384f8951f) (w 0x25ce01289729627 0x2112123c247153d 0x27e005809f01e6 0x1172422c3c70781))))))) (q (q (q (q (q (q (w 0xc4ea445d8872 0x1a1a54fc12d13ab 0xbec3324b1585f6 0x2c6610c89c6962f) (w 0x261a58dc2790f95 0x2542804b1d81e6 0x2c860628146963f 0x4ac32980710bad)) (q (w 0x25d61e389749647 0x1bc592c0f50251 0x2ca6036812a964f 0x99c135833d0c45) (w 0x2cae19585548c47 0x92412381c91631 0x1842124c2490e32 0x1efc003800d0022))) (q (q (w 0x6dc551812c965b 0x4a20dbc0c50372 0x2cbe0378aa38212 0x244108a6b10ed) (w 0x1e1428287889663 0x2cd613c87c69667 0x32c2eb82190019 0x6fc12387b7036e)) (q (w 0x6dc59182490996 0x6de12482470996 0x8ea123c33f06bd 0x9260a9889d135a) (w 0x139a19fc1eb1539 0x148440244e78622 0xf745724805897e 0xfe4486489d86fa)))) (q (q (q (w 0x1eec28287c0966f 0x141447b4b398f7e 0x3400886111062 0x52a59ccb39000e) (w 0x1144003800d0022 0x2cf60f286f69677 0x2cfe3ec85050fa9 0x13da548ca910e4d)) (q (w 0xafc4cd4b418646 0x26164c284a69337 0x7ac11c4b43855a 0x14862908554968b) (w 0xd9443b829d1209 0x2d14541490586be 0xdcc48b4b478312 0x148444f832a9693))) (q (q (w 0x68c290489f8986 0xc24422489f913e 0x1594328831a908b 0xec44e5854c8ca3) (w 0x20043f786030c9e 0x11825a5c4151397 0x76c1064b4d84f2 0x13c0298900969f)) (q (w 0x6dc019869280a7 0xd3406688ba96a3 0x34008868c9177 0x2d4e34f80070d3e) (w 0x4400680070c29 0x1c0a34b558f66 0x2cec5894b578022 0x18c3364b59843a))))) (q (q (q (q (w 0x640db870496b7 0x5fc42088068e0b 0x169c4034841836e 0x1096441842496bb) (w 0x2d7e0db824b0e41 0x5944fc85af0415 0x271e26589c68b5f 0x16ba5b0c221097e)) (q (w 0x16be0ed824b0872 0x173c2d78239151d 0x17440a38b610992 0x440038b5510fe) (w 0x2cec0ac800d0dee 0x12a425984bf036a 0x16be10e822108aa 0x16cc2bc817f0351))) (q (q (w 0x92c0b281db0416 0x2d842638afe96c3 0x21fc47b8239151e 0x6d40a481470b9e) (w 0x8840ac8b3b043a 0x2d84432800696c3 0x325b0c5af0442 0x8842d78b6110ca)) (q (w 0x2d84432801096c3 0x271c26482210b5e 0x1cca2d7c1c90442 0x26ca432c72102fe) (w 0x16fc3a186930ad2 0x20cc1e786e69367 0x1c41949c78c12 0x525b0c00d0022)))) (q (q (q (w 0x198a5b1c6090266 0x1725b2c1330262 0x17608f811b008e 0x23d25b3c5690fed) (w 0x105456248f5836e 0x210e20a8842958b 0x52563cac70e65 0x1e7c5b04b69801a)) (q (w 0x177e2bb85de96c3 0x3400880070b9d 0x4447b4b6b8f5e 0x6ac41582ea91ef) (w 0x2db646c85629057 0x2dbe39c81650f91 0x13b25aecb5d0ac5 0x24141e04b71810e))) (q (q (w 0x1f825b9c3231092 0x1f8214fc29f0552 0x2bda154c29b0546 0x106c2bf87e108ca) (w 0x23f4480829f04e2 0xa7e19183c11092 0x82a2ddc1b70b75 0x7a4514490f921e)) (q (w 0x2dd61a1852295ef 0x243a5bbc025024d 0x764108490f82ca 0x233618888cc83b3) (w 0x2de622b84530a79 0x1ccc5bdc1650f85 0x26525bec1ad100e 0x2dfe12d825904c6)))))) (q (q (q (q (q (w 0xe9a0c3c1871689 0x17041d94b818686 0x1c405d81228b83 0x2e161ea85cc9707) (w 0x3dc147c28f024d 0x1fb61bc87ec970f 0x20821ecc3d91709 0x3cc43440fb81f6)) (q (w 0x1e145998a3e970b 0x2e260368128947f 0x24925c5c62b091d 0x179c18b4b8d81ea) (w 0x2e3e0db87ee8bcf 0x2e4621883f51315 0x27044a98b93886a 0x2dc0798122972b))) (q (q (w 0x14044a0816c972f 0xf7417d87f49733 0x12241d94b9b8d76 0x7143c144898a9e) (w 0x2e7e0538802973b 0x158a5d0cad51255 0x1c40694ba3907e 0x2e9e0d08116974b)) (q (w 0x10c25d4c3cf0a85 0x47a5d5c2b10726 0x6dc4774bad868a 0x10cc1ca898a91df) (w 0x14442ab4baf8862 0x2ece0ed85ba9763 0x155a5daca6f0221 0x8844124bb7840a)))) (q (q (q (w 0x6dc1e787f49773 0x186c0be80009777 0x10ec116816300fe 0x76c47a8b4f11de) (w 0x1b843aa8785147e 0x10f44fc407f836e 0x5741054bbd895a 0x2f060e48824977f)) (q (w 0x5f40b1815d0b59 0x6dc0d54bc382ee 0x239c01e85ac978b 0x6a43bb816302ba) (w 0x91412186bb12ae 0x1844d882330462 0x1b843bd8755178a 0x256441788010c06))) (q (q (w 0x159c2df85630b4e 0x8425e2c1b70ef2 0x49c3bf80a702ca 0x59449e4bc7899a) (w 0x158c2d38727035a 0x1e243bc85670b7e 0x1cfc0bf8781036e 0x83a49ecb9d0e16)) (q (w 0x69c5e4c12b014e 0x16dc5e2893d00c2 0x1c2c39381b70ac6 0x159c2df873f173a) (w 0x2ee249ec7890ef2 0x13243bf4bb98392 0x24ee49d877e978b 0x19860db817f0cc1))))) (q (q (q (w 0x2f1c3bf822b11a5 0x169c07181b7099a 0x186c5de48d38b6e 0x58c0ae80010b5a) (w 0x5fc33081af02ca 0x23cc2d388d30f02 0x1dec3aa89590ac6 0x3c427081b70dc2)) (q (w 0x15943bb883f01de 0x38c09480610f0e 0x6bc0b1856a977b 0x12ac284817f10c2) (w 0x234c2a7854d0f02 0x25642b1885b0b4e 0x6dc370877b0eaa 0x39414480990aca))) (w 0xf8435d827101d2 0x20441e383e307ce 0x38c0948061177a 0x3a63c387570efa)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(12,95663820357678),(13,1062978718233084003),(14,517286693199637728055689100903967705489437),(17,7674741834561635860620),(21,70126220951342823417364654),(23,139104597401773),(24,381132868086438622483239765877504878977034),(25,12550848575),(27,2028466291749516060052333485178886),(33,129660024460957366941220875),(41,1094495120404078731),(46,8117486221324723585168),(63,276895555602557418405866302696238543778503942386147375),(68,1058466873409224843),(69,8117522254519789093004),(76,95),(77,1859759),(79,815246101091344528),(96,2596388618048186536256528225402902),(97,1040450275608019079),(116,337600487850014959515852025043815124819995),(117,16617195862012035563948715911860674566),(125,64684431138816591129526358),(128,120409073991837),(134,1094495119531794579),(146,8929215044004330766538),(157,80273610948643),(162,12215181455),(163,873792345753075846),(164,873796743799586950),(165,124804368777350),(166,14905419600110310195234),(167,873793445264703622),(168,873797843311214726),(172,13087703212),(176,8929282601297611768013),(182,981902380739747986),(183,599232499111764944048062873743),(184,891425031574011810672575963208),(188,2170465435547780508135207559380998),(195,1094477526070567051),(199,1058448728715903115),(200,837765199746654346),(201,1053937981860438154),(216,7158178969947227701382),(217,134156727574675),(218,100067639132214),(219,516155),(222,1761343),(236,93694038682141518159069203),(240,282280554095039643588122443794),(241,11289920815357093109778),(248,837769598330101906),(249,1089973376620331187),(250,1089971177462849682),(251,8929061901822569136274),(256,1094498968963571893),(266,139103993299117),(291,1103500670391722134),(292,8633918500243850543278),(302,14794739153262386675778),(315,1094503914618151085),(319,123709555286215),(322,117661167575174),(323,69521204589670402100478086),(326,12618009843415447429145),(327,13020651674),(332,15503638582),(335,8966167083895043580058),(340,1094495120404390089),(344,8892357587952868163778),(348,68916852301775236653883546),(352,119860459298954),(353,1053962723422060682),(359,1630361895557636173),(362,76473229087284363116740802),(395,916177787583101432530488442964),(396,282280555275775397087943393298),(397,14020088512500852293692),(405,1117027414004367540),(406,1089988771796639890),(407,1089990970819895442),(415,9298276039463032807607),(436,316949224343182218854402818080),(437,8265136760399987286172),(442,9187505488733838868674),(459,9187505488733100589209),(463,9187577560622870315190),(466,1117015867454570648),(468,133603213394067),(477,1013422079767593006),(492,122408351372412926619615298),(495,2515266406971510306941989988876316),(503,127008090284167),(514,1135030266232520860),(515,871548477895258300936769241117),(521,34760011924706101771681818),(525,1026942225639629000),(528,102814606041212),(530,101251116484464441448595488),(541,194620672491619),(542,194621209362531),(543,194621209395299),(545,16980541613),(546,16242229475),(547,16242262243),(557,108211921663782136115421254),(558,13208386729564038815782),(559,1612345848116207654),(563,15101264077),(572,259998239548003133278107533346),(573,12618523288958145331287),(574,16617195862012337758505639367315480582),(576,9298280542513911234761),(577,75264635363109006095352008),(578,136355549880520),(580,517286689427102108695301729244003095109658),(594,8670992143371883397274),(599,846805999452776386206116528150),(600,1639378441399271468),(605,12550643862),(609,1139544862251368620),(610,1135039063399170220),(618,70730278001255868624634050),(621,1094493471136735379),(623,15906717905),(627,13651113095330339184727),(629,1878064824006098994),(646,13724918087124272185396),(647,2515308503280075497729613917339700),(656,1139547061408858292),(657,138555110105300),(658,1121529913046376658),(659,1135043461982617780),(661,767588415002580724163935658034),(669,16108036313),(672,16980476085),(673,104575551798932480008347677),(674,152227352245898735853438927594917568786319055415146388936003821640),(677,1121529913046393045),(686,8412683683694915035271),(689,237503102304318),(693,14351864145614343323654),(694,13651153631026661179442),(695,14942159955973048975366),(696,14315123789751604543522),(697,15089887040847405711394),(698,15101296841),(699,3449143),(700,3481903),(701,1544768760739938326),(702,3547451),(703,133605831188693),(704,139103322202320),(705,3350797),(709,3514649),(710,3547417),(713,14647165183078376472610),(714,8929206035155875692742),(715,3187043),(716,1094493471136465043),(717,11745312907),(718,1094498968963555482),(721,38689094494803009225408526),(723,3547439),(724,1026940026280878283),(726,16616688732438838669006218255830958086),(727,16980582641),(728,139104597319899),(731,3547447),(732,3383611),(733,4722789854223926706202),(735,1835103),(736,1906774311216278323433512003518490),(737,10335928343),(738,80273610948709),(739,128655411265710),(740,2028448957264014187361744988487686),(741,3285347),(742,14942313105852063088706),(743,1035908187906162790),(744,1089951383434608754),(745,15052993570294320398402),(746,12766097243746845032539),(747,131951194357894),(748,8892357587952868188354),(749,3383631),(750,2842959),(751,2744631),(752,184176788357182),(753,3514703),(755,963229180482502800010052812884),(757,1117015867454570701),(758,3383639),(760,21269980649851854681295169527417667606),(762,3514711),(765,3383643),(766,45339441025420412311978046),(769,3514715),(771,13624262795),(772,702641815480746012),(775,3514721),(776,1116972981198831736),(777,247615514129579597174290006026),(778,1053922586415644778),(779,125903880405126),(782,3449191),(783,3481959),(785,8855450584058294853776),(786,15705358563),(788,2973999),(789,3481963),(790,73148055839996933675032777),(792,94905289007684416478355482),(793,10066550799),(794,1117016417008984216),(795,3416435),(796,3449203),(797,819741454247182390),(799,1089990971021205705),(800,4612122917624927993888),(802,1026942225236975816),(803,68917073748282960992862402),(805,284754017687187866719820685337),(806,12322906983029065572432),(808,37783396492988639789695036),(809,1228939),(810,4722911475605470642238),(811,8412728726289198416066),(812,123708816728212),(813,230906032537662),(814,233105055793214),(815,38689869442725882091987006),(816,38689574254271261716135983),(819,16617195862012337758505627821839409158),(820,1121530463137759433),(838,684627416971264024),(855,94905288935628472513347613),(872,819734300642893839),(873,871548477747684348347026112544),(875,819735405792378934),(877,8892357587952331268290),(879,102266595106962),(881,118211594494102),(883,981864992377716826),(885,123157382692910),(886,14698127510),(887,1204366),(889,9003105606939157643476),(891,125356406628524),(893,824256598411174023),(894,15101198429),(895,1261591),(896,138550546104444),(898,102266259095598),(900,648596970684858415),(902,247615514129579596624601300998),(904,995413179554291858),(907,114852675792881974466011165),(910,76473561182699992212930731),(911,1139542659670909103),(1008,1094495120471548102),(1009,1026942225639678146),(1010,1400653572127113230),(1011,1117024664016846937),(1012,3449209),(1013,8412692696941886718105),(1014,106390195037559124553965600),(1015,227057741840446),(1016,38689205319407381657550910),(1017,4722911482202540408894),(1018,38689205319407381120532512),(1019,38689205319405182097276960),(1020,316947410622438425180156444710),(1021,102266796662930),(1022,11142297325370740170794),(1023,1080983767806124125),(1024,235304079048766),(1025,4722789855323169898518),(1026,9335169527061702672557),(1027,11142315339769518088206),(1028,8965991420966902775942),(1029,118211527385238),(1030,1117027414004408500),(1031,9335169527057608974507),(1032,8412728728488691384474),(1033,1139547611231568050),(1034,139100771680409),(1035,123709018415257),(1036,14429659278),(1037,14429667481),(1038,76171514204269013838307544),(1039,84672663699510),(1040,963850593868234838),(1041,1089990971155439762),(1042,117659825176662),(1043,3481935),(1044,132506252411081),(1045,28412708573296039574192142),(1046,2454456317570733495200563322945562),(1047,3416379),(1048,1134987379708313724),(1049,1008886590141939808),(1050,837749804301860922),(1051,837755852756664378),(1052,2028448957264014187371642338213922),(1053,9335079445721964413122),(1054,16980345005),(1055,14631485535),(1056,3984978645767281827854),(1057,1558304301049856026),(1058,120406858768467),(1059,139104932823221),(1060,120410617782426),(1061,14765744323),(1062,3383607),(1063,16980418780),(1064,3449175),(1065,100954161410856513853538318),(1066,38689426680319771282890766),(1067,1544768760202969102),(1068,9335079443522806939842),(1069,3416445),(1070,8486484121853924925523),(1071,1253439),(1072,14315123807345938333762),(1073,102815881175164),(1074,8633913996085943459883),(1075,2072805),(1076,10336018579),(1077,12550611091),(1078,102816283836555),(1079,120409073827982),(1080,7932924192900087103622),(1081,102814740168794),(1082,102816082477195),(1083,14430003350),(1084,1094498968359362743),(1085,34760122461037210991018006),(1086,18136064257745605194104854),(1087,1139547611231699122),(1088,14698070163),(1089,2892111),(1090,3416411),(1091,2842967),(1092,15705268371),(1093,1139547611231748312),(1094,136354475286653),(1095,1117015865105063990),(1096,873796744336457862),(1097,121508115734677),(1098,8634085096041432768608),(1099,1117019166458519654),(1100,16309330130),(1101,136355549806721),(1102,309521584107469920158550827033),(1103,9335169527061636006068),(1104,1135030266030686301),(1105,138554573168849),(1106,190773858123838),(1107,102816485294234),(1108,14429937811),(1109,8486484158686758821927),(1110,4722848418613416312894),(1111,1670869550306312214),(1112,1094477526070509718),(1113,1135028616763613340),(1114,12550840474),(1115,95118293106827),(1116,29922832695026112912244742),(1117,968357492902936600),(1118,1693419988130209817),(1119,35063091961366193239375894),(1120,1008926723457204320),(1121,69823878766432928203858114),(1122,28714202090876157005479950),(1123,9150422825756194070571),(1124,2089335797133173826439968242941962),(1125,9335151502766045298844),(1126,111829918476942290041921591),(1127,120960977617083),(1128,6288294749438710144521720050270230),(1130,13208332681418425950255),(1131,3121467),(1132,1950092726666346534),(1133,139103993299149),(1134,16980344949),(1135,18740564079058215294517274),(1136,1400971),(1137,123709823754443),(1138,1135030815786868892),(1139,12765709902292852490266),(1140,9335174031210683580598),(1141,16979501149),(1142,990912328639144083),(1143,11585073225236054728730),(1144,13355929156954310008879),(1145,3416427),(1146,1396179110363324454),(1147,1089996466230231154),(1148,8486321992267675230262),(1149,1135026963334570077),(1150,14698438810),(1151,120960977617053),(1152,1094495120404332698),(1153,118211594215559),(1154,8412710711340798935190),(1155,123709823754385),(1156,4612231017210527285310),(1157,120410952851598),(1158,8412728726839155589314),(1159,3800308532600990195754),(1160,9187505493132019597506),(1161,100616455241779),(1162,68917073721253115616313494),(1163,12618090910408166268950),(1164,8412728729038447247554),(1165,13872528070710125060121),(1166,102815746965555),(1167,1914089222441615402),(1168,8486326530506415587462),(1169,1035928531287302278),(1170,10335953035),(1171,1013428677844312214),(1172,14698373290),(1173,38689205319407381657403424),(1174,131953543463056),(1175,62871522002217068389302406),(1176,7674746338161263214731),(1177,38689094629935189986885658),(1178,9298280542513307254996),(1179,79174434898054),(1180,1026944424864284875),(1181,14362132566),(1182,9298167937126372917334),(1183,139104060383445),(1184,133605831123122),(1185,221207),(1186,4612122917624525439038),(1187,1139547611231781084),(1188,247615514018863101733507317766),(1189,1121520016703504534),(1190,1053963273782313164),(1191,14698373298),(1192,8670992152169519997106),(1193,8412728726838417309849),(1194,1163291),(1195,14698127502),(1196,228707009282110),(1197,316950432568012044583183843357),(1198,2454431560583041301546289728946210),(1199,38690238436163497690366014),(1200,12765628835850359627802),(1201,963870386151424146),(1202,8412683683694915371161),(1203,38689094494809606832078874),(1204,8486475169637500256450),(1205,38689094607401247119392793),(1206,118761685926023),(1207,1089973926376145066),(1208,118757524668551),(1209,118211594018951),(1210,15100256337),(1211,15975159621249294188566),(1212,616567892894588977933727752392),(1213,12618090917005437370455),(1214,203967997657150),(1215,75264118786712700272050370),(1216,8634067138824306376842),(1217,12618090910408166268998),(1218,1090000867967975594),(1219,12282183827),(1220,38689094494810157191872538),(1221,8412728724089973784721),(1222,1121523865061335251),(1223,139104933011692),(1224,1163287),(1225,1058469622188753101),(1226,9298276039463033012434),(1227,309517352166097972557712072718),(1228,76171514204266814009647305),(1229,1058466323049701515),(1230,102266258841655),(1231,69521536631065378811347138),(1232,12013715603),(1233,74055192922060975312011458),(1234,616567287988934789903635005634),(1235,106390194929471084095078417),(1236,15101239504),(1237,12550815901),(1238,1053937981860438171),(1239,1228827),(1240,221199),(1241,554653358258817627955743113248),(1242,1094498417932353582),(1243,9187573055923462799573),(1244,2028456387322249135360833805762570),(1245,120956816359563),(1246,119861331779735),(1247,13097485548602093813766),(1248,123708816728209),(1249,1053937981860438159),(1250,120957890175124),(1251,67707889381477186628796509),(1252,12550750347),(1253,40378910957826702094111176657683841050),(1254,72846193360509896266252482),(1255,139102986576077),(1256,9335079445721628868802),(1257,76473302901271258924990638),(1258,981886983818403975),(1259,8043618181336037245072),(1260,1228815),(1261,316941063208429071974319644701),(1262,8412728729037172129949),(1263,9187573047126564462797),(1264,1040449725516931207),(1265,10067517575),(1266,120410617757883),(1267,38689574254288856049762330),(1268,118761685434451),(1269,136355549880537),(1270,9335174022963675136194),(1271,2028466291749552949036331521163270),(1272,247615514129584100224161562642),(1273,120960977551547),(1274,1040450275608510665),(1275,73148646153823890047664332),(1276,13355929156955920621615),(1277,8892321555856643162306),(1278,3039579),(1279,102814673133707),(1280,139104530170037),(1281,1508739963184005134),(1282,1089998115900416135),(1283,139104395952333),(1284,139104530170069),(1285,139104530301109),(1286,118761685926041),(1287,118761685459027),(1288,9335079443521531822237),(1289,13208337187768711651403),(1290,139104060448981),(1291,6715258910908740976686),(1292,981904030141407378),(1293,12322888965331752443921),(1294,38689906390261073732845630),(1295,599231896087867832412541731028),(1296,12550643854),(1297,1630361895557619754),(1298,1139544311555875029),(1299,1261583),(1300,1139544311555596466),(1301,15101263953),(1302,75264229494205887253414082),(1303,138555109933185),(1304,1121529913046163637),(1305,972895727079514247),(1306,118761685434503),(1307,1053945129088696492),(1308,12550750355),(1309,127005807689782),(1310,11543978038),(1311,7505115548278825726657081645686839),(1312,1103514961828012178),(1313,9150422813659485626426),(1314,1950092726666346510),(1315,73148055835491134084399250),(1316,8265109701964690702432),(1317,873796744135131270),(1318,8966135548799832473746),(1319,837769598330044479),(1320,14698602643),(1321,1360121175480778769),(1322,1035946125889290383),(1323,1035946125889290374),(1324,1094498968963571890),(1325,73450582456316567458594962),(1326,120410684416142),(1327,981902926401323098),(1328,14429569159),(1329,1630427866859126826),(1330,139102919409821),(1331,15772418144),(1332,1364624775645118486),(1333,100615448510550),(1334,599229175598864247485581377675),(1335,963870386017198219),(1336,1089992620221554834),(1337,8486511180284925698087),(1338,8264830478787793731680),(1339,11585118260682304167978),(1340,981868841540862042),(1341,583941158771317946707411031906838733004810),(1342,139102986543277),(1343,13651113095330943262770),(1344,12322888963682485272590),(1345,1139547061408850093),(1346,120409074057386),(1347,11745280135),(1348,11745304711),(1349,14698094739),(1350,1562800753113382926),(1351,102266662387770),(1352,9150548930945954291766),(1353,12215066678),(1354,58639802099289691192901766),(1355,133055739748507),(1356,7158178967197911695494),(1357,968389380887666823),(1358,1135043461848514738),(1359,8043618171440029876359),(1360,873797845257437327),(1361,14698004619),(1362,136355549880529),(1363,74959009283906837427200087),(1364,995415378779332754),(1365,12550840490),(1366,1008891537675518010),(1367,139103993290957),(1368,810742501329756218),(1369,601703846640862854327546560650),(1370,6420169582762187407393),(1371,6862891440531216744481),(1372,1099011912761753775),(1373,9150287705671201398812),(1374,9150566928848098377817),(1375,968374534997622918),(1376,1860038328519835662),(1377,282281160255261575416230772770),(1378,1504261105521393734),(1379,827014675118119710667733123086),(1380,14429692051),(1381,8966153565944704819334),(1382,12483682362),(1383,102258809716791),(1384,136904499888263),(1385,106390194929471083826642961),(1386,1117015867252736089),(1387,968374534997680271),(1388,599227965676834866890716364943),(1389,1974499),(1390,1135035757280059467),(1391,12282282131),(1392,76170628665970186218274972),(1393,9298248963432396005392),(1394,36574286124867380446748704),(1395,16980541681),(1396,1532043),(1397,9298172442927037055132),(1398,15772074038),(1399,963870387493060671),(1400,1035927975692394550),(1401,131955691233424),(1402,6752183951195412414550),(1403,1139544311555645621),(1404,8634085116382599127127),(1405,8929233021562488823895),(1406,8892357587951592947865),(1407,136904902541418),(1408,132503366434870),(1409,100067638911030),(1410,8412728727937257545882),(1411,8412728725739174199490),(1412,594280135930690277016824299692),(1413,68917073707745065244672172),(1414,68917073748282960992985282),(1415,84122774093878),(1416,10268844167),(1417,9298276039463032750258),(1418,1134986279256858705),(1419,702640713217220636),(1420,100616992292910),(1421,1135033558256771143),(1422,12282208403),(1423,1094498966211616915),(1424,7158160953349493571718),(1425,131953140613266),(1426,10537255051),(1427,11745337483),(1428,11745280145),(1429,9335169527061367390388),(1430,136351522848888),(1431,14698274955),(1432,878302542450212950),(1433,9298249001915302977622),(1434,1089997561311977543),(1435,68917073748281861346967709),(1436,9298276038910189863029),(1437,15235186860),(1438,1026923531660058796),(1439,1135040163111444597),(1440,1099011914909573335),(1441,1090000867967713355),(1442,133603213631658),(1443,9335169523209788121261),(1444,103367622207080622914215958),(1445,4929066279031579836464804787617818),(1446,1612345298024849446),(1447,11437499273745889943574),(1448,100065759191064),(1449,98967590469656),(1450,128654941454442),(1451,8412589094906856038538),(1452,9298253488476460040364),(1453,837748699420811279),(1454,38689574254272361227739150),(1455,102266795712559),(1456,123157383315552),(1457,47153494062834282639663137),(1458,684626314707345437),(1459,36573585135079581041541152),(1460,68915413320599808318160912),(1461,126455918198886),(1462,4722789855322632962086),(1463,9150620988537844391975),(1464,13651108582381641228307),(1465,8966144560948835467414),(1466,138555110105305),(1467,10335936647),(1468,16711983320),(1469,8634112112688173015079),(1470,747786514375139104973186785294),(1471,138555110088899),(1472,9150688561780017922200),(1473,96217603448967),(1474,10537345171),(1475,13020651677),(1476,11745312913),(1477,1914089222441812010),(1478,10537279627),(1479,227057741840443),(1480,68917073725759463754014865),(1481,8412728726287990104209),(1482,8412728714190879137937),(1483,86321931640974),(1484,8966135553199758000274),(1485,35560013260095101828775018117372051473),(1486,14362730582),(1487,5571493222693795717170),(1488,41210611658967890752284480335163932704),(1489,1945674900153827390),(1490,64684246752438998931751055),(1491,95118293155988),(1492,104575662488404121520398365),(1493,9187564041576979857602),(1494,990911229328597132),(1495,8412728728487013326993),(1496,139104933011676),(1497,38689869402176441069002778),(1498,4422095188154644224748008728879250),(1499,16980345013),(1500,136905372647510),(1501,316941969976580762539573641245),(1503,11437260579116744564777),(1504,132505513918550),(1505,2028404386284037923464322595741730),(1506,132505513279574),(1508,1396193953971626022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577046,get4 s2577046 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577046 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ae09480610359 0x2f222a7c43f08c1 0x2f0c0d681b700c2 0x20bc2d385b70462) (w 0x1d544ac85630b76 0x15940db86e10ef6 0x1e2449e80e90f0e 0x1cfc3938b9d0e16)) (q (w 0x234e0db88de81d3 0x20fa074c09901d1 0x29c46fc12701f2 0x15e42bb865d041e) (w 0x16dc5d14bbd8b42 0x8a4030820b12ae 0x5945de81a9035a 0x1c2c0db84cd0efe))) (q (q (w 0xf424942298e4e 0x165c106843d0b5a 0x5740958571014e 0x6a4030816502c6) (w 0x23cc2d385b7100e 0x5fc0db89590ac6 0x1aec11487810132 0x3a412282430482)) (q (w 0x1dec3aa87870aca 0x1cfc3c487270dc2 0xf65ce870b09c2 0x1e0a074c4c70f05) (w 0x6dc0d442299772 0x244421a4ba382fe 0x10d41fc8910978f 0x8a401e4bc98866)))) (q (q (q (w 0x12ae07184aa807b 0x2640b281b70b76 0x23bc4a182109797 0x167c2d0882f0aee) (w 0x6dc0b28bcb179b 0x2f2e393878503b6 0x76c0db84ab11a5 0x16dc03f44ab8f0a)) (q (w 0x25642b1882f0c6e 0x1e140ed81b70cc2 0x1dda03fc7890aca 0x39407786bb160a) (w 0x39607187570efa 0x15bc30c843b117d 0x29c462817d01ca 0x38c094812700c2))) (q (q (w 0x3960ed86e10eaa 0xf1c21883670a65 0x16e43f4864f0636 0x39447785b98b7a) (w 0x8b2072c5650f0a 0x76c0db817f0b72 0x2f34255422d8aca 0x12ae3c281db036e)) (q (w 0x12ac0b180e500fd 0x1c9c3c28bcb045a 0x1e1c59987890aca 0x158c4ab883e80ff) (w 0x23d40d685b700c2 0x3960db8165177a 0x10d41fa86db0f05 0x190c29983670862))))) (q (q (q (q (w 0x1d5c3be88f5109a 0x159459982450d76 0x259a116c7890f0a 0x10ec0bf88031286) (w 0x76c0db897d147e 0x12ae3c485650f0a 0x5fc40389b110f5 0x22fc2d9843b0af2)) (q (w 0x12ac46f80a7041a 0x8b40ae85730c36 0x90c12086bb01ca 0x1594599807f048a) (w 0x6dc370877b0f0e 0x1c9c3c281db0f12 0x2e8c074878080ff 0xf4114807e81cb))) (q (q (w 0x2e74385873f127a 0x158c2d380e4807b 0x15a449d81b702ca 0x2e7438587270e7e) (w 0x1fe3bc87870b7e 0x1e0a072c0970ff5 0x1fe01e807f0b5e 0x1fba114c3050865)) (q (w 0x2642b1422d8132 0x10ee0e487828487 0x2f02255c8d90485 0x28a411245b9843e) (w 0x1e0c2dc84c90c4a 0x76c3c281d101d2 0x26432e40e98e4e 0xf4074873e8b73)))) (q (q (q (w 0x16fe2db824281d3 0x5fc264890f0efd 0x6dc3c184c70f02 0x2e74385873f0e4e) (w 0x19a431240e981d2 0x20ec1f986f31222 0x2ec42d884b90982 0x1df41108825131e)) (q (w 0x1fc01e85110eae 0x14e4218466981d2 0x11c23bcc5570dc3 0x23d241fc4cd088e) (w 0x1dfa3f2c1b70fca 0x1f940ad8165107e 0xa9414d867300c6 0x1de4412883b038e))) (q (q (w 0x1d5c3be89ed0442 0x3a433487850e4e 0xf45ce870b0e7e 0x10e4276403d80fe) (w 0x3a603182ea80ff 0xcaa0f3c1e71451 0x8ca1a5c11f0696 0x56c09180e31226)) (q (w 0x6dc40381a900c2 0x48e2d3857d02fe 0x2e42334c2b311e1 0x1de64e08bc91222) (w 0x10cc17f89110861 0x1f94181883a8fcb 0x1b6c5e4487b93da 0xc0c40b48bf87ea)))))) (q (q (q (q (q (w 0x8640e38824918b 0x18c0d548d3807a 0x1f7c1e6879891b3 0x934128835691bf) (w 0x17342d581e284a3 0x16ae13c88d483c7 0x13d41cf48ef8c3a 0xdbc34248f189e6)) (q (w 0x1b4a489c9a7084e 0x1b4a49dc6cd162e 0x24ec1ee87df162a 0xbec34046d39226) (w 0x5640068b569227 0x284450382709277 0x72e0e586f6927b 0x25f60b282790ff1))) (q (q (w 0x1a0a47bc7bb11ed 0xf3433a49a780c6 0x280c5404a3f8d0e 0x7442dd4a0382ca) (w 0x113c225852e9667 0x3ee07e80fa8a5f 0x3f6003801116d1 0x2861f580a10231)) (q (w 0x1f2208cc8c70fa1 0x59422f43eb9436 0x231e0f4823a88bf 0x3400380110c11) (w 0x1c00885d696af 0x1d6441c4b69801a 0x20e2372c78d0dca 0x1d6637c87b50ed6)))) (q (q (q (w 0x13e223cc15d08f1 0x15ba072c4f701ca 0x24ea077c0ef01e2 0x59422e4839833a) (w 0x2e8e43386f688bb 0x2e6e3398b9b0f11 0x1f4c3e685af0fa1 0x1bdc0088b98977b)) (q (w 0x2f2e1b787f29783 0x2f363e18a1b0cfd 0x2f3e3a48a1b0cd9 0x2e625e8c1c91659) (w 0xc244564bd38dee 0x2c544ad8b1697ab 0x159c3ec4bd78fee 0x1d340bf87cc97b3))) (q (q (w 0xcc5af870497b7 0x2f7e21c89f897bb 0x2f4e0088b3b17a5 0x4400680070dcd) (w 0x2da63db8b6897c3 0x2f825f1c2790f89 0xdf43a84be18f1e 0x1a141be866297cb)) (q (w 0x2f9e213842905f6 0x2cf45f4c93b0471 0x4d43394beb90ce 0x19ec07e4bed8d2e) (w 0x1a2409a866481fb 0x4c45ab4b6596ca 0xdf43ef4bef96a6 0x2f943494bf18d56))))) (q (q (q (q (w 0x109c1e68b1497cb 0xf743644bf38856 0xf345f84bf58fb2 0xdc43c44bf797ce) (w 0x7345b44bf98d56 0x2fdc5f94bfb838e 0x10643f3842697e7 0x2ff61b886a097ef)) (q (w 0x6b45ffc0630ce9 0x1a641e686aa9803 0x1fc4601ca3f026a 0x301620c8ad51226) (w 0x1b22603c90911ed 0x8f2604c6a50262 0x4c43614c0b81ee 0x1e1a5f7cbef16a6))) (q (q (w 0x28a1f5c68507d6 0xd2608b811d0692 0x2012606c6f710fd 0x2b6c19f480582a6) (w 0x11be2378364981f 0x2d0429182671345 0x2af456949a38646 0x2af65f38bf3147e)) (q (w 0x2b4e10c86f716b1 0xeaa5f9c34309f9 0x8645ac4c1184d6 0xcfc235862496b3) (w 0x2cb2235c8b1043a 0xefa603c701180e 0xbec3414c1381fe 0x1f6448487d4982b)))) (q (q (q (w 0x1d4c0bf87d2982f 0x7dc0b58af49833 0x7960f2824883ef 0x2b02124cc170fad) (w 0x2482560c60b05f6 0x72460bc6f7000e 0x306e2648adb03ce 0xa742348a250755)) (q (w 0x130a60ec35f06ca 0xa741d544438886 0xcaa14ec35f06ca 0x24ea123c80d048e) (w 0x134c13b84a103ce 0xcfa60fcb4510ce 0x308e13b8c218c4a 0x29fa612c1a3039d))) (q (q (w 0x29fe3ea87cd167e 0x1fbc30586d31735 0x2d5e3618b569737 0x2e8620c88a11741) (w 0x2c5a5e7cbcf0e7d 0x2aea613cb1507ba 0x2f5c5f38bf107ba 0x2f5e3f7860b16ca)) (q (w 0x30a635283710f05 0x1fda57ccaf90f01 0x1cfa602c913180a 0x1b22615c69306e2) (w 0x1aea616c7d912b6 0x642617c68906e2 0x30245d0419191c2 0x2a8e0348aa291c3))))))) (q (q (q (q (q (q (w 0x278a303c0690c0d 0x33c0954ba18196 0x24aa619cad71863 0x84c54e4c359812) (w 0x19043734c378296 0x6dc61b812701f2 0x20d4418837d026a 0x86c3468611002a)) (q (w 0xd2261bcb1d043a 0x30ee0948c39808a 0x86c10c8c3d81ea 0x2f345f64c3f963a) (w 0x2f3c1198abd02fe 0x1fbc413857d0c16 0x265a5e6c65d0ac6 0x19b43a0874b026a))) (q (q (w 0x2f340db86930ea6 0x87410d84c70992 0x18409380f901c6 0x4ac013821703a2) (w 0x265e61f8c370196 0x30145e6c1b70e99 0x86c20c8ad5132e 0x32c09380f9043a)) (q (w 0x1a4cbcc3f186e 0x9941348401138a 0x25cc18f83ab0146 0x86420c899706c6) (w 0x3e458e821d0436 0x32c0958029024e 0x30b24cbcc3f186e 0x265c5b2874d036e)))) (q (q (q (w 0x87410d841915aa 0xa742368bf2938b 0x19a43634bed86ca 0x18944d14bf38d7a) (w 0x26cc3a849a3898e 0x42444c8b729367 0x2b546164c378646 0x11c261fcb650832)) (q (w 0x220c36944f589ea 0x2e6c0db873f179e 0x271626489c49107 0x27825cdc04900e5) (w 0x1245cd80051566 0x271406781270256 0x220a4e2c997034a 0x14491488396ca))) (q (q (w 0x278602481109247 0x268c5e7c1270256 0x86c44180cf10ee 0x27144918997043a) (w 0xc8c4b94883834a 0x12408888711347 0x30fc06781270256 0x248c441874d036e)) (q (w 0x86c0d28997138a 0x53c5694883843a 0x265e30b821d16fe 0x27165d08b1d171a) (w 0x265c569c105130d 0x2b92620cba11546 0x1a4c3a886b50262 0x13ec28188e1036e))))) (q (q (q (q (w 0x265c0f68987012a 0x271462088a11742 0x106456a84c91106 0x2d62470c21d0436) (w 0x1a40958213038e 0x2b7a470c88311c2 0x7b419384db17da 0x106447080cf1866)) (q (w 0x2386441821d0436 0x2a744cb82130ca5 0x2e8410e84c70c4a 0x220c0d288e11246) (w 0x2f840db8640938b 0x71c547870117de 0x2b544e285d7171a 0x310447089231866))) (q (q (w 0x10640d288831742 0x220e10e821b0432 0x20d441881b71211 0x2272470c5d10c22) (w 0x1d3c3a886b50a0a 0x22760db86930ea6 0x27160938b9b0255 0x30f44704ae5819e)) (q (w 0x227461648e1963a 0x2b5426488e116ca 0x10640d28a0515ca 0x220c10e821b0432) (w 0x6dc1be87f297db 0x2d4c5478b2d1672 0x220c10d82190392 0x5bc0954c2d843a)))) (q (q (q (w 0x30120b7c0cf1246 0x2384065812701f2 0x30b43a681b7187e 0x6945f6816f15aa) (w 0x87410d82190832 0x2adc44e4bed9106 0x30cc56a489d836e 0x23865d08b1d11c2)) (q (w 0x227456a81c7180d 0x106410c8bed11c2 0x301610d821d1106 0x2541af83670491) (w 0x30140678c33024e 0x2fb461688e1113a 0x86410d821d1106 0x87458948838832))) (q (q (w 0x7ac26381e515b6 0x29ac2f886e6913b 0x31606280a70ba2 0xa7a2f8c0bf1175) (w 0x6dc117429f88a6 0x8c60db8230845f 0x1aba119c1b70465 0x3c5984453836e)) (q (w 0x201e0db88068d5f 0x2ea245dc4171501 0x16bc402440d881a 0x27e0a9809e91c3) (w 0x1fb2535c25f15f9 0x9a44cc44118822 0x26662658b228fdb 0x1702311c33b0c45)))))) (q (q (q (q (q (w 0x5045e145c1836e 0x215612588549503 0x259a15cc8fd0571 0x6dc5be4967836e) (w 0x16b60a085ac95fb 0x25f24c4c1b71311 0x6dc00e4417882e 0x103e20786d2803b)) (q (w 0x1aba2b0c56117b9 0x9a453546af8026 0x25f60db8b4e8da7 0x2efa208c5690821) (w 0x10544b04a6b8496 0x1fb615187ec882b 0x280a20bc24b082d 0xbec17549618496))) (q (q (w 0x29b60268a6c9407 0x2c8e5ab8bef080d 0x84c0228147046d 0x4a40938349004a) (w 0x183c59180f7163a 0x2ce456a85330c92 0x28f40ac8701165a 0x227410e82070432)) (q (w 0x220c0e481a50832 0x49c56c812a8c93 0x19240678ad99152 0x192644181a5113a) (w 0x1f12065c0cb1641 0x260244ec7d714fe 0xb0c196833d04d6 0x1e0c59f891a9303)))) (q (q (q (w 0x31253fc6a50fae 0x49c03480bd15aa 0x3165d084190252 0x2c8608381030bad) (w 0x9453680cb1529 0x23f40948127130e 0x20b449540cb8216 0x184441085d106de)) (q (w 0x38c083810310e6 0x73a062cba1018a 0x3dc58e83490342 0x1a32416c21b0432) (w 0xd224c3c6090262 0x29b6094807780ee 0x109c30687e914fd 0x6944168b651142))) (q (q (w 0x106410d8ad50c92 0x192644180cb043a 0x228406281c717dd 0x86c10e82190832) (w 0x31632488830196 0x3dc4d58213024d 0x2d12062c883018a 0x19260f58b59033a)) (q (w 0x291a062c883018a 0x220a523c9730052 0x2a5606280cf15b2 0x8ec0b58103132d) (w 0x2d6410e81871846 0x33c54a81eb1162 0x8e2062c883018a 0x14840d181931746))))) (q (q (q (q (w 0x67c49d488383ca 0x2a5637b8be8833f 0x8744418219168e 0x3140d2886715d2) (w 0x2b6641e8b689107 0x2b621a5c34b0ab5 0x2c8e5e6892b078e 0x2c8a598c1c716d1)) (q (w 0x1a4a59fc41915aa 0x108a5a3c66d026a 0x182c1a583c71226 0x6845a381b70fde) (w 0xd2e5b281cf184a 0x6dc5e585030985 0x234c0e38a8f165a 0x86c56a8b3f0696))) (q (q (w 0x31420c81a50432 0x8645b4434b9106 0x3141a58a8311a7 0x38c51388068697) (w 0x12a45ef85ce944f 0x154c008800d000e 0x23cc1e384c9109e 0x2f2c4ac892b0a06)) (q (w 0x209447b8b55036e 0x2b5410c8a8f165a 0x220c1a584c70436 0x2f7a59fc419018a) (w 0x15540e6867d0952 0x140c47981350992 0x6dc5e58959167e 0x209447b8b5516a6)))) (q (q (q (w 0x86c0e48a8f165a 0x3141a584c70432 0x134a1a5c21d1106 0x18c5014883834a) (w 0x12543124b3f8cda 0x2df60ce8192969f 0x2c8a5d0cb4515d2 0x3141a58ba1125a)) (q (w 0x86c56a4b23834a 0x2ea610d8b469747 0x20f41e389130fe1 0x2c8c5d481b7039e) (w 0xd2c5d084191746 0x2b9a3f8c1a5018a 0x2cb40db8bcb0a06 0x1fc40e48825151e))) (q (q (w 0x3141a58ba10432 0xd2e10c8bfb034a 0x176c3f4853307d5 0x140c211860b0c1a) (w 0x73c10a802f078e 0x131c5d184cd1226 0x69420c80c50696 0x8641a584c71662)) (q (w 0x2a7c52b434b843a 0x219c60b43eb94aa 0x183460d88048c1b 0x131c43381e50992) (w 0x68c56b81ce8c1b 0x1fc610c85211152 0x86c14e826f0021 0x7dc5cd8095038e)))))))) (q (q (q (q (q (q (q (w 0xd343f8816f140a 0x49c09580490432 0x30942aa41f7819e 0x25cc013821709e6) (w 0x4ac0248ad710e2 0x248a14ec0cf024e 0x7dc14e8327183a 0x5ba0fbc21b019e)) (q (w 0x219c60d47f18992 0x33c0fb860d0fe2 0x3141a5821d03ef 0x201a1a5c1a50832) (w 0xf94379460d80c6 0x21c641388ba8fe3 0x1e9254fc25909ed 0x2e344194b238696))) (q (q (w 0x72410c8b609743 0xe9a591cb230696 0xc1c5d1c4351352 0x32c41688e51753) (w 0x2c8c0d2821b0c6a 0x2c8e31a8ba8905b 0x1d3453f8b8f0c85 0x2e3e160898494ff)) (q (w 0x29fa5d4ca430e7d 0x2292416c82d0436 0x71c4694a7f836e 0x1b3a416c82d177f) (w 0x29fc2a14bc381da 0x6dc1b987f294ff 0x2d4c59c8b2d104a 0xf4c5ab4bcb951e)))) (q (q (q (w 0x49c07180f70762 0x17b42fd8b49014e 0x209448d83110c86 0x2d4c59c8b2d17c2) (w 0x32c10c88f70e02 0x2f2a065c21b0392 0x32c10d82190392 0x26143e740cb905a)) (q (w 0xefe02683be8bf7 0x20b61fa8bad0861 0xac259cc9530869 0x2f2e2188bad872a) (w 0x1e42065c21d0195 0x2f761aa891704f2 0xf1c09580790865 0xc445a48543014e))) (q (q (w 0x67c59e823897bf 0x219c290889f0972 0x155c1fd8b56833f 0x17d4301850317be) (w 0xdcc0db88010fe6 0x20945a98a8f17c2 0x2cf659681cf11ee 0x2f7e218880d0aad)) (q (w 0x2a0c1f9832b0885 0x2f7c1f281a5167a 0x8640cf834b0f4a 0x2a3a59ec21b0196) (w 0x2d5c1888beb14fe 0xf1c1f283fb17c2 0x23dc1a58b6117be 0x72441282190392))))) (q (q (q (q (w 0x8740658219167a 0x1a0430687cc8197 0x29fe32e85790e9a 0x142445d82f50eb1) (w 0x1fcc41384770a16 0xdcc031865d0caa 0x1e0c35286810f8a 0x2c8c14487d70fb2)) (q (w 0x71c5e68a7f099a 0x19243d288d3032a 0x19261a580cb0436 0x11ee27e847b042d) (w 0x18423d82130255 0x21442bc815b100e 0x196c32e8b6d0a06 0xdcc0db817f0fe6))) (q (q (w 0x2cec4128a8f16aa 0x86c0e48b53165a 0x19242638c0f0432 0x9443aa42138196) (w 0x1e041b986a284a3 0x2d140ce8bea88f7 0x32c3a686498432 0x2a9c3f947558426)) (q (w 0x2094003800d0022 0xc4c0f04759965a 0x38c20a41e183f6 0x201c0308bff0252) (w 0x19742bc8959110a 0x11ec3f941fb836e 0xf1c1f281fb0fa2 0x6dc3ac81c7107a)))) (q (q (q (w 0x8641a587a50eaa 0x110c22b85030436 0x3b43c841fb8426 0x246c352447b8d8a) (w 0x1fbc32187830fae 0x6940e7802f0a06 0xfcc379465d836e 0x2e623aac5570b62)) (q (w 0x1bdc0088b0b0b02 0x5643aa84570a2e 0x1d3432e81c71676 0x8641a5821b0f4a) (w 0x32c0fd84cd183e 0x213a0fdc1a50426 0x9be22b826f0fe2 0x25045cc83e50561))) (q (q (w 0x56413786f70022 0x7ec0e48adb16c2 0x32c1a582130432 0x1cfc1b787428197) (w 0x1dfc1b986a083f7 0x9be0df8b688427 0x32c38c865d8432 0x1d562658b188e7f)) (q (w 0x1cfe065873f0392 0x25a23acc4c71841 0x188c19747f1867a 0x22a456b8a550216) (w 0x33c3d2812b024e 0x1c641a588d38e7e 0x18940f28b129283 0x9dc5ac4a7f83d6)))))) (q (q (q (q (q (w 0x9de4a081eb14fe 0x30cc07b8bd711a5 0x33c0de88a9024e 0x133c312833f0e7e) (w 0x1afa13bc21b04ee 0x184618433f9576 0x169c0df8705100e 0x1d345b481b70ac6)) (q (w 0x9dc39f82190f9a 0x2506076841491a7 0x9dc39f84cf02dd 0xaa421a4a7f91a6) (w 0x25a256bc38711ca 0x2c661918993121a 0x3b44e581d108a5 0x2b5c58c879507a6))) (q (q (w 0x1e9412285630afa 0x6f43db874d0d92 0x1c141a5873f16fe 0x9dc4698a7f099e) (w 0x196448a4b3d8fb2 0x4ac4e280a30052 0x68441680cf163a 0x1e943db8b69038e)) (q (w 0x2dfc59e82190436 0x133c382834b0e7e 0x9de13b88d314fe 0x2c4c59d8187132d) (w 0x11ac0f280d10192 0x32626681eb09a2 0xd92068c3230779 0x208c061418788d2)))) (q (q (q (w 0x30cc0858b9b1536 0x33c45481270256 0x11ba0f2c73f04ee 0x2b946198adf012a) (w 0xd2e50280cf024e 0x21dc4c5890d124d 0xd2c13b446b85fe 0x25ca0f2c1e50e7e)) (q (w 0xd2e02480051566 0xd942368b7509f9 0xc9c56f84db03da 0x4ac024834b15ea) (w 0x3241a680cf024e 0x134413b873f03ca 0x169c403434b84ee 0x14ec27a821688db))) (q (q (w 0x25cc061816b0506 0x49c07a812b15ea 0x30e1a680cf163a 0x7920b5c9f504e1) (w 0xd2c13b873f0186 0x2b92061c27709a2 0xd9c4f441e5940a 0x2bd41b38a32842f)) (q (w 0x8640de8107180e 0x33c45481270256 0x30c39f81c9069a 0x30c264873f02de) (w 0xd2e2bf899484ef 0x6dc2b180cf0245 0x864547812396aa 0x1d6438284fd8392))))) (q (q (q (q (w 0x30c39f8277098e 0x105213bc0c30992 0x132c13b453b8c06 0x8640cf40c38186) (w 0x67e0618c1f0186 0x1924402821917d5 0x227a0cfc0c3033e 0x30c0cf84cf0432)) (q (w 0x28a40c28bea84ef 0x133c0f58b450c4a 0x30c0cf84cb04ee 0x1c140b780ca833f) (w 0x1bdc27c416f833e 0xbc2aa8b3b08aa 0x5bc491829c84ef 0x67c06187050196))) (q (q (w 0x2cb41b78b6082df 0xdbc3d2473f904a 0x1d423acc7d70f06 0x19740b741fb83f6) (w 0x32c26384fc82df 0x132c0b7819f0e0a 0x192444f416f82de 0x71c5b0419f8432)) (q (w 0x71c0918ab089fb 0x33c0f281271866 0x133438280cb0432 0x5bc266819f02de) (w 0x11bc56f41238186 0x796067829d064e 0xfec21984df0ab1 0x32c0f2812288df)))) (q (q (q (w 0x5bc266819f0e0a 0x13240b784d10186 0x3fc1a440cb82de 0x166a02bc14f00ae) (w 0x3dc30440ff820e 0x302091c1070206 0xf141e18309078e 0x5be18f84fa8183)) (q (w 0x13b20f2cb8d0c21 0x1fa0a0c1410286 0x2cd41aa407f8622 0xb4c16044ed922e) (w 0x19760498b1e8583 0x25a2402c09514ad 0x14523482d8682 0x5be28b816e913f))) (q (q (w 0xe241c089bd1329 0x2456289897891a7 0xd6a15ec2bd0779 0xc1a12ac25904aa) (w 0xc9447649278fda 0xaf615e894c864b 0x25f2476c9cf1219 0x1dcc1384979814e)) (q (w 0x265e1c483870f7e 0x53a4f4c38904a9 0x42c147490b9216 0x278e06689e293eb) (w 0x28161c0884f05a9 0x28ce13583211299 0x2222ccc0c70b31 0x68402f40898212))))))) (q (q (q (q (q (q (w 0x954461405f80f6 0x18c439048c38fc2 0x25fa523c7330d66 0x25fe1c489b7063e) (w 0x26de37780d30255 0xd6a51ac0cd1469 0x1db41384a7f8536 0x4c5264a9b8f6e)) (q (w 0x292558c25b04b2 0x1f62559c0e10406 0x10543cd4adf8aca 0x2f0c3cd4ae58fa6) (w 0xa4012836295eb 0x2cd62b287d6963f 0x1fd259ec1b71159 0x19fc35182fb026a))) (q (q (w 0x2d725acc0990f46 0x6dc5ac8b3d17fe 0x2644524b3d8132 0x3b412285c096b3) (w 0x195436645c18132 0xacc2e04b5d8132 0x143631e850c96db 0x277231ec0cd1495)) (q (w 0x1fc42044b759052 0x1fc645984670992 0x2640db8b331395 0x23cc5318a4c9397) (w 0x2db2531c9590612 0x137421a4b3382fe 0x994133840089bb 0x2f0e58f80729737)))) (q (q (q (w 0xbec0318ac10851 0x298c4a24ac18132 0x251604c8227036e 0x49c09580f51785) (w 0x28bc59e4a63817e 0x2cf604c82270e0a 0xacc2b381351581 0x2f845aa8b61002a)) (q (w 0x884003800d16a6 0x7242cc8a63167a 0x131c11384cb0e0a 0x100413681cd0132) (w 0x18944b4857f0612 0x10141e384c9098e 0x1a1a59ec4dd1736 0x3a604c8b1501d2))) (q (q (w 0xebc3008827039a 0x25a43e983090566 0x132c26484c70e0a 0xf1c59e87ab0f36) (w 0x26426e8b9b044e 0x2640b285a289bb 0x279e4f387a28b47 0x279a59ec1cd0cd5)) (q (w 0x3143aa49e78132 0x8845b04bc38132 0x23c1434bcd8392 0x13ec10e87fb000a) (w 0x2a6a143c33d068e 0x22640b54bd78606 0x91407689ca82d7 0x18411581aa9397))))) (q (q (q (q (w 0x166c59288030e0a 0xec4399861501c6 0x3341ad8309115a 0xc1c405829b014e) (w 0x1664233843517ae 0x158c2d380cb044e 0x6dc59a8959110a 0x272c36483f50132)) (q (w 0x2f5e26e8b35078e 0x25141af822b173d 0x10543d287350612 0x256444282b3115a) (w 0x2642cc81b7166a 0x26459a80cb0f9a 0x1e5426e83c717ae 0xc0c21a422b89ba))) (q (q (w 0x25a419e8ae08607 0x251611588b3099a 0x2b860ab84511625 0x262c4968a630449) (w 0x16643fd84cf15c2 0x10d41fa8b350196 0xc9c0f84a638132 0x89c5318944973f)) (q (w 0x24b24a2c4dd0456 0x2a840a88a63971a 0x49c01280bf0692 0xc241d880e30252) (w 0x2cd44ac888512d2 0x100416f8099036e 0xf1c4b48327067a 0x25142668b9b080a)))) (q (q (q (w 0x1e52115c4dd0456 0x14f2115c22b09ba 0xfd41fc8b79145a 0x1b245ed8b6c928b) (w 0x1852516c2270f9a 0x23c36f4bd7971a 0x120e5bc84828dbf 0xd1c2bf84630a79)) (q (w 0xa04277802a88c7 0x9c40b5894508fe 0x2de426884630812 0x22cc1438aea8057) (w 0x251613784d28503 0x133c58588b7029d 0x88c06680a3128a 0xfd411089dd1016))) (q (q (w 0x119c21a802b0502 0x16645bc84dd044e 0xfbc2eb402b8456 0xb7c111834901ea) (w 0x8842cc84630802 0x20e42534281880a 0x13bc32282dd128a 0x120c14389690802)) (q (w 0xac5cd82210502 0x8ac5bc84dd044e 0x14f423284f68057 0x13e41108b9e8457) (w 0xd6a140c21d09ee 0xa1e19e83470456 0xae01584dd0fb1 0xfbe4b4833d0cad)))))) (q (q (q (q (q (w 0x1fd2231cadf0fbd 0x272c36444838132 0x1e5226ec4c9166a 0xe241e384dd0992) (w 0x32c0f844dd8056 0x1efc57083270aca 0x13be04c81571132 0x1c1436384ad17e5)) (q (w 0x142426584c712ba 0x190c29986c90a16 0x1ab435b8b5d11e6 0x25643f786cd0d8a) (w 0x26411381b71396 0x1b345b687d08c8b 0x159426584c70232 0x19161138645166a))) (q (q (w 0x1b9426384ad0f25 0x142423b84750f2a 0x1c5c2a685350a16 0x25643f7885b0c86) (w 0x1af43c88565048a 0x137416286450f32 0xe242778b37121a 0xd9c11381b7078e)) (q (w 0x105223bc0990056 0x49c4ac80e3110a 0x137604c83ab017e 0x1374277cbcd0f49) (w 0xd041e387a3036e 0x1374277888c89bb 0x25ca26ecb9b0f16 0x10541d886150612)))) (q (q (q (w 0x26445286458132 0x19d417d84228caf 0x1b9c400806b0c1e 0x38c07a80f30cae) (w 0x26440c80bf024e 0x6dc1e383ab0caf 0xd045cd840506ce 0xac23b84dd0ace)) (q (w 0x1b9603180148d5b 0x1c0bf81b50b46 0x1c145e18b6b16aa 0x132c0e48011001a) (w 0x89c0db84c9039a 0x244a38bc09904da 0x2004307842317f6 0x88438b87ef8132))) (q (q (w 0xd9c2b381b7078e 0x1ab426e83410802 0x49a26ec02b08ee 0x206405f8a550baa) (w 0x256444285d58132 0x22142ea87948d5b 0x28bc04c84c712b2 0x13bc2eac1b70756)) (q (w 0x11dc5cd84dd099a 0x13be1e3802b0682 0x1fbe11084c70fdd 0x13bc2b38367036e) (w 0x11dc5cd84cd0baa 0x13741e3802b0682 0x10dc0e88a9c88ef 0x1c1460c84930466))))) (q (q (q (q (w 0x1f4c57a82270996 0x2b7c4ac44dd8132 0x22142be862b09ba 0x2b9415986050c02) (w 0x1f7c3cd81b70fa6 0x1f6226ec09915ea 0x2cdc26e84ef898e 0x1f0401583c70712)) (q (w 0x6dc32b44dd88ee 0xf1c1d58a2f09de 0x1eac5cd840506ce 0xac1a084dd08ee) (w 0x88438b87d889df 0x4d421280e88bab 0x132c58a86870e0a 0xf1c2ea8bd9039a))) (q (q (w 0x1e6c3e982b3044e 0xe4435583670132 0xf1c3f787aa884b 0x2f622eac367036e) (w 0x10943d585d5098e 0x13743d5840109de 0xae015834108ee 0x2592212c6db0869)) (q (w 0x1afa23bc8170536 0x140226ec7a31282 0x13be1af8a4d011e 0x1b221b5c26506d5) (w 0x6dc40086030a86 0xfcc54d45d58132 0x5ac312465787ee 0x110c573802a82d7)))) (q (q (q (w 0x15a459647178056 0x33c60d47ef96c2 0x2f3c05f82248feb 0x16645e780cf1017) (w 0xac38b8519044e 0x5ae0b584ee90b7 0x49c150811501c1 0xffc11280bf12ca)) (q (w 0x15a43d141159422 0x89c382817f0232 0x15a43c542a18132 0x146408a488d8f32) (w 0x1c5c22b802b10b6 0x226c26587f4914b 0x216c1fd88a50196 0x264015871708ae))) (q (q (w 0x262c496880a8e2f 0xfcc2cc84cf086a 0x1c5c263865704d2 0x1752134c2270056) (w 0x24c452f45d59136 0x1e523facbcf017e 0x13344b483090baa 0xf1c263826906d6)) (q (w 0x115c13b42698e2e 0x298c0a545d582ae 0x25b42778599022a 0x9a42ea84c7044e) (w 0x13be38b802b099e 0x1fec2a084951451 0x13bc19385d5022a 0x89c015871704d2))))))))) (q (q (q (q (q (q (q (q (w 0x136c263829c822b 0xac38b84cf022a 0x9c419e835a822b 0x189416e847f08ca) (w 0x88459d802f131e 0x14445bc853d0502 0x4560158227022a 0x1eca134c3871075)) (q (w 0x1372140c89917aa 0xa044ac8269110a 0xa0604c81b7078e 0x33c0e888030e55) (w 0x140c48284fb014e 0xf1c45687f30612 0x2643d1879f036e 0x14640e48b60853b))) (q (q (w 0xd0443382691196 0x1ea2232c02b022a 0x1504112429d853a 0x79c5b044db89ae) (w 0xfec26484db0c4a 0xffc3cf87eb0392 0xac08a846507f6 0x11961c3865683cf)) (q (w 0x79c232889b0501 0xa72140c02b022a 0x119444d828107fe 0xac08a836703ce) (w 0x299c263846483cf 0x79e015811503ce 0xeac0db83c70d59 0x4541a0836b0992)))) (q (q (q (w 0xa0604c81e70832 0x15a4465851917a1 0x4541a0802b0502 0x1972140c1e70832) (w 0x2f3c0938327030e 0x1ab41138187817e 0x26420c889b036e 0xf1c1b583ab0502)) (q (w 0x79c20c81150682 0x132c0fb84da8503 0xac0f3841903ef 0xac43383ff0fd6) (w 0x110a14ec1150502 0x137611284658a32 0x1fac14e889b0196 0x45414083ff10ce))) (q (q (w 0x2640f384190056 0x7fc24a84f8853b 0x32c11285190a82 0x1fac04c84191136) (w 0xa041ff84c70baa 0x45401581e7053a 0x2fc19383ea83cf 0x1e5433a84c90fea)) (q (w 0x6dc1e3892b0266 0x1e2c2b487e306ce 0xeac35e82270f32 0xd0420182df06d6) (w 0x4540f3878f04d2 0x1e52140c0990056 0xa041ff87eb03ee 0xac08a878f04d2))))) (q (q (q (q (w 0xd0446541e783ce 0x79c1c4802b0a22 0x219c50841f7822a 0x79c1c6802b03ee) (w 0x27a4200402b822a 0x456130826316fe 0x89c01586af1561 0x38c322402b869a)) (q (w 0x21d4093812b110a 0x2bac01988d312b2 0x79e04c8995064e 0x234a0fbc33d133d) (w 0x1fc409384c90c4a 0x2564442841501c6 0x1d041e384cb133a 0x264202802b0e96))) (q (q (w 0x159406187210e9a 0x26401587530ea2 0xa7604c85fc8503 0x27144e18aab000d) (w 0x2bac4de81cd0256 0x10244ca826d0392 0x132c2648adb03ee 0xb7e20282811166)) (q (w 0xd2e1ad84690695 0xd940668ae90295 0xfae454899508d2 0xfac18489bd0539) (w 0x32401983c715d6 0xe041a540c9880a 0x32620280c9067a 0x32414ecb3508c5)))) (q (q (q (w 0x26406181e68193 0x32431281f709a6 0x22cc1e382df053a 0x1e52064c4050502) (w 0x78a064c0c905be 0x11d40fe80810a12 0x195429587f3041e 0x1dac3e2873502ca)) (q (w 0x16dc1b387d70f6a 0x133c27080990ac6 0xb1401587d90066 0x22cc20484cf136a) (w 0x264202829d0186 0xac263874d15d6 0x101406484cd03ee 0x25fc57540819166))) (q (q (w 0x20420288b30712 0x2de414389148187 0x22cc0618aeb0712 0x20620280810712) (w 0x30e33e81650cd5 0x24ac4568367141d 0x2643a1874b1366 0x78e404823a8193)) (q (w 0x22b20f3c0f71035 0x15fc4ca8309037a 0x1d442b284c90c4a 0xac1e3874b0ea6) (w 0x10920fbc081170e 0x178459f41fd8712 0x159c06281cd16be 0x1c1415981fd0e86)))))) (q (q (q (q (q (w 0x2643a3874b0ea6 0x1324312857f170e 0x2040fb802b0996 0x3145c38740818b) (w 0x1f32062c0810056 0x7de04c82ef0566 0xac0628b870e99 0x62c0a340c58102)) (q (w 0xac263874c83fb 0x20b2062c0c50503 0x59439a4287867a 0x2f643d242df8f8a) (w 0x2045c380c48697 0x18c51582ea8103 0x2b3404c866d0e0a 0xebc30088270606))) (q (q (w 0x5ac3a583090566 0xfcc1fb8741078e 0x2643a382691076 0x31601580810502) (w 0x32409881870d25 0x1c843a084d1133a 0x1ad43a187510ad2 0x1405c8a568193)) (q (w 0x2e64b48a4d0756 0x2e41848acf1159 0xf1c0648625050e 0x15a439087410e96) (w 0xdac01587430ea2 0x136c3a640b9818a 0x22b4184816b0fd6 0x1d442b4874b0e8e)))) (q (q (q (w 0x2e41ff83fd037a 0x1d040628743078e 0x1d3205cc0810056 0xac04080b90b5e) (w 0x88413b40b98502 0x26432d40c58a22 0x8940dc88188193 0x20405c809b15ee)) (q (w 0x61e116860a82d7 0x8e2140c4c909b9 0x1214141897309ea 0x51440a814f033a) (w 0xa0440c886b15d2 0x51604080b90992 0x134c57b81c91529 0x51404088670c4a))) (q (q (w 0x8920a2c0b902d6 0x99423b816b925a 0xc0c26884c90503 0xfae4338265121a) (w 0x2bdc13284770449 0x5141b583eb0c4a 0x51604080b910ce 0x125411c84f10aa9)) (q (w 0x26449943eb8942 0x9a418182808803 0x131c26788671076 0x892140c081028a) (w 0x129c0c4853f10c6 0x289420182dd05a6 0x5141f58af70502 0x2e45c380810172))))) (q (q (q (q (w 0x51659d8c0c8173 0x16bc11082770885 0x2e604080b90a22 0x2641598a8d075d) (w 0x20ec134882884ef 0x32c2b487430e9a 0x20404c87510e8e 0x2e2140c02b0172)) (q (w 0x20604082810c92 0x63426384cd183d 0x2020c6c1eb0472 0x892040c0b9043a) (w 0x3741d540b98716 0x97c12a88770172 0x21e427b851104c6 0x96439e811515ee))) (q (q (w 0xae015808104b6 0x20611788d70635 0xd4205cc09906d1 0x26421540dd8132) (w 0x7ae04c8426822b 0xec2117c0990765 0x26421442818132 0xd4604c84228637)) (q (w 0xd5a1aac09906a9 0x2641a943578132 0xda604c83b486a7 0xbb2175c09905d5) (w 0x26417442ed8132 0xbbe04c82ee85d3 0x24221d5c0991255 0x26440143af8132)))) (q (q (q (w 0xece04c896a8763 0x25621dac0990fe5 0x26440043eb8132 0x109604c89668847) (w 0x6200ec0990039 0x26442940198132 0x10a604c87f6884f 0x150a215c09913b5)) (q (w 0x2643fc44638132 0x11de04c8a1c88d3 0x2b1a242c099095d 0x26441544958132) (w 0x12be04c895e8943 0x194226dc0990e09 0x2642dd44dd8132 0x13d604c8b6689df))) (q (q (w 0x1982244c0990911 0x2645dd45098132 0x150e04c88548a57 0x26222b1c09912c1) (w 0x2645f345bb8132 0x178604c8bf68bab 0x9222fec0991765 0x2645ee42498132)) (q (w 0x192604c8a028c8b 0x2af2203c099080d 0x2644ad46518132 0x195e04c8c348cab) (w 0x32a128c09904a1 0x26427640cb8132 0x26604c80c089db 0x159c3ea85af0fb9))))))) (q (q (q (q (q (q (w 0x196e442822e8183 0x724330c22111ed 0x1abe12d8a9e8d5b 0x1884382c5f506a9) (w 0x8342ef82ec8c43 0x1cbc03182790162 0x19ec3d7877d0d3e 0x157c17883050db6)) (q (w 0xe240e8839d0866 0x157c2bd83528bbf 0x26d410e85de8af7 0x2b6c27c84c90996) (w 0x17022efc3990d5e 0x215c1aa45c187a6 0x1c5e2af80b102ca 0x2f022efc5390bbd))) (q (q (w 0x10c23f8c6f30a2a 0xe4c21745df8bbe 0x136429e47f38bbe 0x177c1c985130fe6) (w 0xe6441445df8d5a 0x7240ac47f39232 0x1fd61108b791232 0x1fd401581c90fe1)) (q (w 0x2de44148adb0afe 0x1bca2bfc6ad0bbe 0xe4c3568adb0a72 0x1aba379c57f0712) (w 0x1fc61cc86470a72 0x74458080b10af5 0x1a7c27c821d0612 0x55c22b88990efa)))) (q (q (q (w 0xe743798adb0fe2 0x177c2bf83670712 0x18c33d44578d5a 0x9e439781cd0e2e) (w 0x1ebc3be869f043a 0x72411081588af7 0xe642bd86470aff 0x88c26483670712)) (q (w 0x15ee2af84cb0032 0x2de440e84d90869 0x115c27085af0af6 0x13644c6894c8af7) (w 0x2de44e6842f04d6 0x287a26cc84b098e 0xe4c1c489f704da 0x1384263857b09b2))) (q (q (w 0x18842d5426d88ae 0x221414044d984f2 0x177e1108b688af7 0x18fa310c025113d) (w 0xdec2e9464787ca 0x5fc250437b86ee 0x269c0d644a18566 0xbcc1e5831a8de7)) (q (w 0x1ac03485d08fe3 0x61e0c383508feb 0x61a050c0a10659 0x1f6a0c3c56906de) (w 0x1fde0c3832d8446 0x1e143fb83c70239 0x1a9c05e80bf0ac2 0x1bc0228135182a))))) (q (q (q (q (w 0x2e3459280f50d06 0x2ec05b85d0817b 0x1fe60e687d48fef 0x1a9c09a88018d06) (w 0x23da05ec0bd0fee 0x200e0e387f7843e 0x4cc353880b8d06 0x2f605e86cb0262)) (q (w 0x13343e7481d824e 0x169c2a188070f8e 0x1cdc3ed85690486 0x6dc38d821b0446) (w 0x3dc2e8874f00e2 0x4ac024806101e6 0x1b2c099880a9057 0x202e05e881d1056))) (q (q (w 0x49c07987f50255 0x4d409886830d96 0x2f605e880b0d4e 0x172341ca81041d) (w 0x17641588635068a 0x1ab40e487710f76 0x1fe405e87a70faa 0x108c2fa84ec9017)) (q (w 0x71438d824b0992 0x159406587370162 0xf9c3c287dd0f2e 0x1f6c4058b3707f6) (w 0x1eec1b387d50d5a 0x1a9c05e87a70ee2 0x10c45ba87d489db 0x1e9c3b887bb09da)))) (q (q (q (w 0xcc3a740bd817a 0x4bc40044ed836e 0x2f635380bd0d96 0x2f605e81c90fed) (w 0x1ab6218889301c1 0x63a05ec0bd0fa9 0xb644c2418f820e 0x20060bf842485b3)) (q (w 0x3062b480c10fb5 0xbaa37dc6fb1241 0x10f451145dd8bba 0x207618884009017) (w 0xa02415c31106d1 0x25ba416c88501c6 0x76c3a648539556 0x66c0cb823090ab))) (q (q (w 0x215e1f289f6832f 0x38242dc30313a1 0x9543ab40a5814a 0x227e41489d081c3) (w 0x5201dc03b0ad5 0x1c82452c00f0026 0x22de57e87490a86 0xd5a469c3110501)) (q (w 0xf4c4e548d78622 0x24562fa83569213 0x16e2275c4eb07d5 0x87c34b492b904e) (w 0x7343c14933825e 0x247e48f85b8928b 0x87c4acc43b1049 0x3dc5bb8a2092b7)))))) (q (q (q (q (q (w 0x256610c895892bf 0x4bc35d895f007a 0x2514339895b0d2e 0x4bc60586ba92b7) (w 0x88c11086971072 0xf44a286730efa 0x2724410469792b2 0x20e401e895b10d6)) (q (w 0x1a5c4ac877d044a 0x49c04f80d28d2f 0x87c49986bb01f6 0x256c4a286730d2e) (w 0x2f2a07dc959007a 0x7aa34bc6d313ba 0xa8c052477d879a 0x18ac2dc40a584ce))) (q (q (w 0x208628884428547 0x2342499c1e90471 0x20ea468c5a70b6e 0x214a4a2cbaf118a) (w 0x263c429480f901e 0x214a4acc19d0346 0xf3c117495b9072 0x28cc2ba827092c3)) (q (w 0x14742614965920e 0x150c5e2496782a6 0x1c9c0e6867300c6 0x19ce5ce870b0f06) (w 0x25ba4b5c0e3045d 0x2ee43c3497f82a6 0x12cc4d647878aca 0x12ce2a08aab116a)))) (q (q (q (w 0x1e1c3c488e1173a 0x20943398783007a 0x19cc3c3878911c2 0x6cc38846738f06) (w 0x6ce11d855709f6 0x10ec41281e90a32 0x247a21dc03d0ce6 0x2540b647118566)) (q (w 0x12aa0b6c33d0772 0x8e40ba8bc502ca 0x1c9c0e4882503d2 0x10ec3c487870ce6) (w 0x1c2c577803d0f06 0xf34241403d973a 0xee62638a36867b 0x210a21dc1e902a6))) (q (q (w 0x1ca439986738622 0x9c448c84d48e17 0x1c9e48c843089ab 0x1e1e0db80330e41) (w 0xd52326c92b0c99 0x3b4117478984f2 0x159c1ee8482904b 0x247e07689609087)) (q (w 0x1c1613c87050845 0x12ba4b0c07114c1 0xc0448c49898a0a 0xde01b80dc8603) (w 0x1e0c2ff885106a9 0xa743ca8389045e 0x1edc3b6883b1232 0x1e524c6c367078e))))) (q (q (q (q (w 0xd541f285ef0cb6 0xe1c1cc8783053a 0xd9c17382e5131a 0x10d405380e3078e) (w 0xbc409581290866 0x59c230465b80c2 0x1f1438c843f133f 0x218426684cf0b2e)) (q (w 0xb1c185870d0f9a 0x22141778281082a 0x17cc2f788270c3e 0x1be43b583550826) (w 0x60451149ad8f6a 0x26ce2cb856b087a 0x124421e8181137d 0x26cc43082cd091a))) (q (q (w 0xd4c48b830b0626 0x1f3438c862b10a2 0x133426886010bfe 0x9e417187c5045e) (w 0xf943ca89ad04f6 0xe1c1cc8783053a 0x1ed437c876b0512 0x26b61b383c70cb6)) (q (w 0xc2c18989b310c1 0x18ac4288353122e 0x18042ff87cd0e32 0x1f1411784cd09a2) (w 0x9ec145827905c6 0x26ce3da86f90ed6 0x15bc149861908b5 0xc4c15982b50e1a)))) (q (q (q (w 0x1184027801a8527 0xa4c00b81670bae 0x133c14087c50e32 0x1f3430f8885099a) (w 0x104c15985f30bde 0x1e0c4d9898d06aa 0x1e5416282dd0712 0x246420d8271053a)) (q (w 0x29c07189ad1076 0x1dac377812b0252 0x1edc3b687b50df2 0xa7200dc367078e) (w 0x1edc3b683fb1792 0xe6414e404f8866 0x1edc3b683e51232 0xe24134829c82cf))) (q (q (w 0x266222dc7b70eda 0x49c26986250cba 0x1bec0f681108adf 0x1f542b784cf031a) (w 0x1e5422c82790826 0x1ca0c6c1270ca6 0x67c4ea8b69038e 0x6343e284cd09a2)) (q (w 0x194c09387350432 0xf1c4d680a70162 0x116c3c1816706ce 0x27b44d4804f0036) (w 0x10cc41d839b0d4a 0xbc421a87b70eda 0x3b4147874c831b 0x1b243b6818d01c6)))))))) (q (q (q (q (q (q (q (w 0x10d40b38795009e 0xa3a0c6c2f10866 0x10dc4cf419f8eda 0x1f1438c84a70526) (w 0xa0426684cf02ea 0x187c44287cd0462 0x17cc2f782b30afa 0x104c1aa898d0bee)) (q (w 0x1d3407682451366 0x1dac09380a7033e 0xd9c1e387b50df2 0x116c3c187950d92) (w 0x1edc459841b0fb2 0x26a420482dd058a 0x634219804f02ce 0x1cd20cfc2f1086a))) (q (q (w 0x248438c82790e2e 0xd9c26684cf0f8a 0x1a94219845b0f06 0x109a0f6c435073a) (w 0x1c6430084d1104e 0x1f3451682b3082a 0x1e5402783c703da 0x10d422d878302ce)) (q (w 0x4444ea80930866 0x10cc0b3804f0e9a 0x7b602480e3086a 0x209c05889b305dd) (w 0x105410e86010e6a 0xa4e32d87cd0566 0x26342f7870d0af5 0x22c439a80b106aa)))) (q (q (q (w 0x1f1413c84130faa 0x1a0417c8293099a 0x2c8400b806b004e 0x67c071812103da) (w 0xf1c32d87b50df2 0x116c3c1879506ce 0xb1445987d90036 0x13c0b389a90812)) (q (w 0xa741ce86a50866 0x1e941788435031a 0x13e1c38a048037 0x90a0b3c2a30925) (w 0x187c2d5418d92ee 0x7b60ed8424833f 0x15943ea84570fb5 0xa8e10288f68527))) (q (q (w 0x3dc11e88b51071 0x10261fd843285bb 0x20e2209c3f31611 0xe6c16a441b83fe) (w 0x2914121445b872a 0x15ee44a87a08adf 0xd4a32dc3710cc5 0x32442883ab108a)) (q (w 0x1c5e13c88d68df7 0xb6238cc3f714f9 0x30a43d242d185a2 0x21162fa864485b3) (w 0x1c3a44ac9130f49 0x15a405c48b1956a 0x1eac59986be8173 0x22843a1878b0f46))))) (q (q (q (q (w 0xa842b48742916b 0x2c41aa42a18232 0x1c02490c37111af 0x1f724bbcb2d0aca) (w 0x28bc06542938526 0x19dc2b48684931b 0x72410c87ee9333 0xc2406e499f8b5e)) (q (w 0x52c12c88789353 0xdbc0f54879828e 0x26a613c89a8935b 0x16041a188ed143d) (w 0x2a8c30a49b38862 0x265a4daca8b1622 0x144427b49978702 0x10ee265843a89ef))) (q (q (w 0x1ff2203c567080d 0x159c3be47fd8496 0x26f61e98b6c8efb 0xa1a4b4c25512d1) (w 0x6dc250428784ce 0x12ce0a984b28943 0x1952052c2a70149 0x54c02b42a78ace)) (q (w 0xfbe12a83ee80af 0x168a4dfc5df0539 0x98c14345a38496 0x26262b28988850f) (w 0x203a476c42d11d9 0x14a4124480f82a6 0x272610f80069387 0xd9408282830295)))) (q (q (q (w 0x272e1918c3716e6 0x6ba4e6c21f1071 0x1afa248c4910c52 0x267c44d49d181da) (w 0x25da4c6c98d0196 0xa7410c899f8392 0x276e4c680cb07ca 0x15d421884c709a9)) (q (w 0x32c14e82b104d6 0x26343b987bf13b6 0x18d426a84308f7f 0x1f043ba85d90436) (w 0x276c2ba87bf0aca 0x131c4c680cb053a 0x204226ac0cb053a 0xcec4fd47bf8216))) (q (q (w 0x212c42782b105fa 0x8645b4884f8b02 0x263426a883d0862 0x15943cd44d593b6) (w 0x159434249db8f32 0x7345df49e98d0e 0x18c10c80fc93f7 0x280e0e489fb0eaa)) (q (w 0x18c10c826f0031 0x157c4fd8a030d02 0x15943a949fb8196 0x17741174a038ea2) (w 0x32c10c89768bbb 0x1bf420a4a058392 0x201c178859f110a 0x3b45aa86fd8942)))))) (q (q (q (q (q (w 0x2a52507ca8f098e 0x2d5c5078a1190ce 0x2634502821917c2 0x7243aa89fb09aa) (w 0x1d544fd86fc940b 0x13544c6821917c2 0x30e40394a0f8392 0x2c740948127004a)) (q (w 0x2d5450780e30436 0x6940e68a8f098e 0x72450282190eaa 0x28444bb80ca8eab) (w 0x1d560e482190eaa 0xa740654a0596d2 0x20e45a281a30a42 0x281410c875502aa))) (q (q (w 0xfec56c45218432 0x32c14e8219131a 0x29c0184a058eaa 0x1794491858d179e) (w 0x1a943c183731176 0x1a043eb87b50df2 0xabc3e286c9177e 0xac2ee824f056a)) (q (w 0x13345418559078e 0x136c61284a10f9a 0x3b45b481bf0436 0x864502874d0d92) (w 0x2efc3ca829d0036 0x27ec3aa85210196 0x8744c6841909aa 0x86603186808197)))) (q (q (q (w 0x56210dca530ced 0x242435f421d837e 0x13563d587430f16 0x10a45fc8843185d) (w 0x10a461383aa8a43 0x1d5636f84fa8b1b 0xdc45fc83cd0d31 0x248e1a681150636)) (q (w 0x1e6a115c5130455 0xccc18c498d95ba 0x149a043c08713f7 0x9e406e45278686) (w 0xf0c53883c4940b 0x182c2ed82e88787 0x176e065803c85d3 0xd4c39880b10d41))) (q (q (w 0x52c2804a0f940a 0xd7c1e08a4b011a 0x344191896d057e 0x1e262fa8788943b) (w 0x204e04a80931025 0xec250fc5630f89 0x24345c84a29814e 0xfba515c9c1160e)) (q (w 0x18fc5834a2d8712 0x20ec1f283f70056 0x18c2b14a3382aa 0x1b86370855a94a7) (w 0xf1c23d8b430bb9 0x12843e183fb0f22 0x1d2437083e50f22 0x1c544c7897f00c6))))) (q (q (q (q (w 0x32c0df81a3033a 0x1ebc3b389ed05e2 0x1ebe06580328e2b 0x14de0d185370aa9) (w 0x17ee15682b30bf5 0x6dc0b281c70de5 0x1bcc0df80188de7 0x17ec11786050b4e)) (q (w 0x3b40db819d0346 0x17ec06587368bf7 0x1b2c1f28797078e 0x263c3e3883d07f6) (w 0x32c4bf45fb8346 0x263c0ce85fb0e9e 0x13243ea45fb8346 0x17ee0d1898f0bf6))) (q (q (w 0x2c40ed88af1199 0x6dc34486bd0d66 0x18e446687348de7 0x1e5418884630bfe) (w 0x1c9432586948bff 0x17fc37947c78eb6 0xf1c111853d0a06 0x14dc41e83e507f6)) (q (w 0x14de2fd85af0196 0x9dc38a84cd0e95 0x10d4178806314a6 0x19b426d87210622) (w 0x25641e381c7037e 0x1d0213bc0cb107a 0x14dc065827712fe 0x68c4c7819d0bf6)))) (q (q (q (w 0x9de2ed883d07ca 0x3842ca827f1075 0x5544c78277069a 0x20f41f283f30346) (w 0x20f41f98b2b04ef 0xf9401581530346 0xacc175427f907a 0x14f65ac822e8a6f)) (q (w 0xfec36186b91075 0x1d1c39e883a8b2b 0x54c13b82248bf7 0x11fc41d45ff8196) (w 0x1c560bf85ba8de7 0x1d343e6801b0941 0x2c0c33544a18f2a 0x23360658224915f))) (q (q (w 0x1e543e6807f0f89 0x10d252fc7830faa 0x118a4f5c9eb154a 0x221e1888917110e) (w 0x2b2a531c9010055 0x13842404a67800a 0x8f40f488388903 0x1942d14a718476)) (q (w 0x2cc0ec4a7d82fa 0xb1c166848c83b3 0xb36220865c858f 0xe1618f838506bd) (w 0x12ba220c3fd1411 0x10e43a444af8ace 0x23e43994a098e96 0x2a361b7842891f3))))))) (q (q (q (q (w 0xbba54ac17f0ff9 0x122c4774a9f8bc6 0x24ac17785a30192 0x231448c448b84f2) (w 0xfc13e85c891df 0xa2c18a830f1446 0x10e420a82ef058e 0x209c1598537115a)) (q (w 0x108c30185b90c56 0x13bc54085ba807f 0x6cc49986f684fb 0xf340c341b38a22) (w 0xbec09a84288517 0x3e45bb8956858f 0x1ee4273877a861f 0xc5622784490f1a))) (q (q (w 0x2ef2273c5f506a5 0x1c9a277c5690ace 0x2a8c30445c9918a 0x1dee1b383ae8e4f) (w 0x20ec1f9802b0c59 0x1ae436184350862 0x9a42ec86c88c5b 0x18b635c86c30c5a)) (q (w 0xac41a1c3430aad 0x1b123c6c6b90d86 0x17d41aa82790992 0x59426586b0918b) (w 0x32c35984c90d8a 0x157c46285b5041e 0x1ac61b380cb0d66 0x244428883f70aad)))) (q (q (w 0x1b4c2ca878c918b 0x1a2405886b08f1b 0x32c35986c90f1a 0x1ac431686ba8d63) (w 0x18b41f2884e8c5b 0x42c52d462d8d92 0x1ac65b989cb020a 0x1e36191823d1499)) (q (w 0x52552c0e31035 0x31c06685f1026a 0x2ad61c484348be3 0xc7c289875506bd) (w 0x1d5653f89688a27 0x47a53fc0630cfd 0x5b80b6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(12,11677450286),(13,131950053163089),(14,7708172398800220013494626989596701),(17,7674741834561635860620),(21,133605495619799),(23,139104597401773),(24,381132868086438622483239765877504878977034),(25,12550848575),(27,465522895143708307142464802077541291606022),(29,117570471080877648846643206),(30,14362787926),(31,174243681686432774924282416069688022024206),(33,129660024460957366941220875),(39,76473229073770815791227074),(41,1094495120404078731),(43,66195846739810604020809862),(45,990904629574475924),(46,8117486221324723585168),(47,62871669594184056575180936),(59,54407454853935372958834831),(63,111829881547431942942285874),(64,309521584070553912365539541018),(67,282280555386464868729455443995),(68,129207382007947),(69,8117522254519789093004),(76,4442347877523953975019148354519062),(77,1859759),(79,99516339609744),(80,4908885406506227821687221066547340),(82,63173790476715710720688274),(92,4464634536726975152160),(94,16241279009),(96,133049564938337),(97,8486322008206566809616),(98,139104933011691),(100,28186771518),(101,183),(104,1094495670428688586),(110,1540279456911474758),(112,14497112150),(114,1099011914909302966),(116,100954603745421208274419759),(117,16617195862012035563948715911860674566),(119,122407096840672632358789126),(125,14362001441),(126,98967590404112),(127,12550791307),(128,120409073991837),(134,1094495119531794579),(138,12987084341976047943712),(140,9150639005139001606187),(145,102814740168732),(146,8929215044004330766538),(157,80273610948643),(160,203417369329699),(162,9335174031210213441708),(163,873792345753075846),(164,873796743799586950),(165,124804368777350),(166,14905419600110310195234),(167,873793445264703622),(168,873797843311214726),(172,13087703212),(176,8929282601297611768013),(179,4722848421910810181674),(181,9150666024537742835856),(182,121510397894811),(183,1139544310817661106),(184,891425031574011810672575963208),(188,2170465435547780508135207559380998),(195,4464548965584940433470),(198,4722645736286467702806),(199,129205167079563),(200,102266259734699),(201,1053937981860438154),(203,1414190210337841178),(207,15680196387296646717487),(216,7158178969947227701382),(217,626472924476817987963259814058),(218,100067639132214),(219,516155),(222,1761343),(229,1085492866602918033),(236,93694961032858202682998803),(240,18943527406226800704871739053606010920),(241,8965991420965225054342),(242,9150292205975515480184),(243,118210050629785),(245,12987084341976316444704),(246,4722884429266077171738),(248,837769598330101906),(249,1089973376620331187),(250,1089971177462849682),(251,12323506033797517328398),(253,9150593984536695742522),(254,7158178969948368552070),(256,1094498968963571893),(265,8486466127797655748697),(266,139103993299117),(267,118207567044691),(268,131951059394575),(269,91282164170820651630059558),(270,13087703215),(276,132506252443793),(277,75264598429080764441837767),(278,27717009470),(279,1558296054712582170),(280,1414163272302936090),(281,1414162721943142426),(289,28992077886),(291,9150688575523980214422),(292,9298276038914215706686),(296,188030850195478),(298,14497276099),(302,14794739153262386675778),(308,76472970819354333613318338),(310,1121528813467689089),(311,16107602095),(315,1139547610023657645),(318,2596396037224760788993072257359898),(319,1139534415280136365),(320,1558296054712647706),(322,117661167575174),(323,126458670014677),(325,37783396411922196894187582),(326,12618009843415447429145),(327,13020651674),(329,1135040162104877170),(332,15503638582),(334,138555110064257),(335,1094502817254269082),(336,74962034901242087692312619),(337,134706416156786),(339,4612122915973915475997),(340,1094495120404390089),(344,8892357587952868163778),(348,8412701696994047139994),(350,1053963273782313099),(352,121510666264714),(353,1053962723422060682),(355,4722803380416172728337),(358,1094503917570711699),(359,1630361895557636173),(360,1090000316467355818),(362,76473229087284363116740802),(364,1080987070233772121),(366,15302353053),(367,1080990366620311591),(372,194069171617862),(373,183623811153934),(374,183623811121166),(375,183623408467982),(384,72846193360510446223368386),(385,123709555286161),(391,14698127495),(394,1666464917665529957),(395,916177787583101432530488442964),(396,282280555275775397087943393298),(397,12987084341976316379168),(402,990912328974688403),(405,1117027414004367540),(406,133051175600242),(407,1089990970819895442),(414,38690238350585757981720608),(415,9150593952648576835612),(417,139102986641621),(420,6641535016349532831884),(421,138554573062273),(424,12987084341976316444752),(425,1540279456911474710),(426,1540279456911376406),(427,1540278906820018198),(436,1558295504352788506),(437,1008927827197239452),(442,9187505488733838868674),(445,123314123386405014953541657),(450,1094492921246458006),(459,9187505488733100589209),(463,9187577560622870315190),(466,1117015867454570648),(468,133603213394067),(469,4722803382616941117472),(471,563016481593032766),(472,576494840855281686),(473,4722758330125778305049),(474,576527280542253118),(476,1085470326480289964),(477,1013422079767593006),(479,8117553796209653702795),(481,8929210537655118545042),(492,122408351372412926619615298),(495,2515266406971510306941989988876316),(501,27918336062),(503,69521647356570215791648968),(512,4722780864068645797914),(514,1135030266232520860),(515,12987070831177165439005),(516,139103322112157),(518,12765583798204147130397),(519,7140032177224344669734709418975264),(520,1585333595798052896),(521,5132043909859803348068068045996204),(522,1558304301117038618),(523,38689869460746877603864623),(525,15302287531),(528,102814606041212),(529,28723642430),(530,576493191252230170),(531,12323506031598225670158),(532,4722803380417380991008),(533,38689020838445948128845853),(541,133606837543093),(542,194621209362531),(543,194621209395299),(544,139104530112669),(545,139104597442794),(546,16242229475),(547,16242262243),(553,11585118278274758623261),(555,1121528813466951794),(557,76473229087284363452235929),(558,108203104088588605979025455),(559,13208337187767973240879),(561,12765561280206010277917),(562,1139544312495554741),(563,15101264077),(564,38689869460746876463071270),(565,8412728725739240865937),(566,1950117466483318798),(567,139103926231197),(571,4722888963654916128830),(572,17448186498066363853450889720930557986),(573,8486484144393913065499),(574,16617195862012337758505639367315480582),(576,9298280541962477576307),(577,4722803382616404246560),(578,103369872980071943854538774),(580,63145347830456800377835441619514777626),(581,316944992623153168144899891214),(584,267427389981714202635886968846),(586,100953939833753197487767566),(592,594281949061048144351298183182),(594,8670992143371883397274),(597,576494840318345254),(599,4612208495364301094974),(600,1639378441399271468),(601,1139543209426722990),(605,12550643862),(609,1139544862251368620),(610,1135039063399170220),(618,623995230308496479277219315808),(620,31133455813279747976585238),(621,12483674158),(622,4612231017210392854588),(623,15906717905),(627,1932092624492707862),(629,4722888963653842223154),(630,133053121708095),(631,128651518361697),(634,4464548963385447268384),(635,1139547611231699154),(638,123157383094368),(644,4722848401019082522671),(646,14757935755252007075892),(647,2515308503280075497729613917339700),(649,9187573042178493685946),(656,5111697105610750441275393653063712),(657,138555110105300),(658,1121529913046376658),(659,1135043461982658740),(661,38689205305889983759122461),(663,1693423836756484184),(667,1504261105521393678),(669,1932103070188789786),(670,4722780864068108927002),(672,16980476085),(673,576517380843626510),(674,152227352245898735853438927594917568786319055415146388936003821640),(677,1121529913046393045),(679,108211921663782136048042022),(686,8412683683694915035271),(688,12215238719),(689,3800421136335905349646),(693,14351864145614343323654),(694,13651153631026661179442),(695,576494840318345230),(696,14315123789751604543522),(697,15089887040847405711394),(698,15101296841),(699,3449143),(700,3481903),(701,8634112177563386011744),(702,3547451),(703,16712081603),(704,139103322202320),(705,3350797),(709,3514649),(710,623968933220035436399846473760),(713,14647165183078376472610),(714,1139534415615557660),(715,3187043),(716,133605160050835),(717,11745312907),(718,1094498968963555482),(721,4722830383870988599310),(723,3547439),(724,1026940026280878283),(725,13208332681419566800943),(726,2028404386284037923462673126735878),(727,16980582641),(728,139104597319899),(731,3547447),(732,28455206974),(733,576493741612023834),(735,20871905342),(736,4612095886679368613917),(737,10335928343),(738,80273610948709),(739,128655411265710),(740,68917073739274110926790801),(741,3285347),(742,14942313105852063088706),(743,1035908187906162790),(744,1089951383434608754),(745,15052993570294320398402),(746,871584746666182607667114770464),(747,131951194357894),(748,8892357587952868188354),(749,1753174),(750,3394610781114079592462),(751,16712073388),(752,871584749912845593437014818848),(753,3514703),(755,963229180482502800010052812884),(757,1117015867454570701),(758,3383639),(760,7932780074412939157537),(762,3514711),(765,9335065932722649645114),(766,4722884429816101527578),(767,1139534415279792280),(769,3514715),(771,13624287371),(772,702641815480746012),(774,1360145915297783825),(775,3514721),(776,1116972981198831736),(777,247615514129579597174290006026),(778,1053922586415644778),(779,125903880405126),(782,3449191),(783,3481959),(784,1089990971020664967),(785,1080987619922960528),(786,15705358563),(788,2973999),(789,3481963),(790,9335065930520673132572),(792,94905289007684416478355482),(793,10066550799),(794,1117016417008984216),(795,3416435),(796,3449203),(797,819741454247182390),(798,968380584526274698),(799,1089990971021205705),(800,4612122917624927993888),(802,103371644061172647422779414),(803,76473487328188397346496713),(804,1504255606821888014),(805,284754017687187866719820685337),(806,38689574294820702671994942),(808,7140032177226632102037444595818528),(809,1228939),(810,38690238350584107506073629),(811,594258372572334214981888966718),(812,123708816728212),(813,5608458770086332391440),(814,133605830647955),(815,38689869442725882091987006),(816,136905439412338),(819,16617195862012337758505627821839409158),(820,13355929156955450859567),(825,12765664871794137030682),(833,51509613241052680954902668067817742358),(838,684627416971264024),(843,8892357587951122882713),(854,68010047157495888950247560),(855,16376553667),(856,73450766964291902169858198),(872,819734300642893839),(873,132506252288153),(875,819735405792378934),(877,8892357587952331268290),(879,12483715223),(880,1139547610761928924),(881,118211594494102),(882,5387097863744825712655),(883,981864992377716826),(885,123157382692910),(886,14698127510),(887,1204366),(889,626472924107896624987082825922),(891,125356406628524),(893,4442229027421021012352150330933270),(894,68006025366414669759332366),(895,1261591),(896,138550546104444),(898,4722830402015614976022),(900,648596970684858415),(901,856725237389530740534217719834),(902,247615514129579596624601300998),(904,4722852930459380727850),(906,4722848401019082498074),(907,12618090917005437362198),(908,139103322087597),(910,76473561182699992212930731),(911,1139542659670909103),(915,8080376546100734115868),(927,9150593984536293769305),(938,1035946675981140177),(940,1117024664017354841),(956,9187505493130475708561),(957,977349846737248318),(958,12987070831177367224352),(963,12214329398),(964,1932100870897066006),(966,601707171482145318420981432466),(983,1531967),(991,8412728728488691384507),(995,4422048145223118571356287113060381),(1008,1094495120471548102),(1009,1026942225639678146),(1010,9187505493132220842129),(1011,1117024664016846937),(1012,3449209),(1013,8412692696941886718105),(1014,1135044011537080521),(1015,1117015864971198593),(1016,12987084341976249245728),(1017,75264524628598619060789442),(1018,1089951383904444530),(1019,133052450938994),(1020,16241533042),(1021,102266796662930),(1022,1360143716006092842),(1023,1080983767806124125),(1024,4722848400468722704410),(1025,133051175805042),(1026,8486470633048497086598),(1027,1360145915297783822),(1028,8965991420966902775942),(1029,109420847483397314911625258),(1030,1117027414004408500),(1031,9335169527058078810285),(1032,8412728728488691384474),(1033,1139547611231117459),(1034,139100771680409),(1035,123709018415257),(1036,14429659278),(1037,14429667481),(1038,38689869393186286123597850),(1039,84672663699510),(1040,1139547611231813866),(1041,1089990971155439762),(1042,12765561280205473407005),(1043,3481935),(1044,132506252411081),(1045,12765664862997775466522),(1046,1878086262939410514),(1047,3416379),(1048,1134987379708313724),(1049,1008886590141939808),(1050,837749804301860922),(1051,837755852756664378),(1052,15302295723),(1053,9335079445721964413122),(1054,16980345005),(1055,1089998668676251814),(1056,3984978645767281827854),(1057,4612122911575868964893),(1058,129665780637790831972638742),(1059,139104932823221),(1060,120410617782426),(1061,14765744323),(1062,3383607),(1063,9335137992517053276377),(1064,3449175),(1065,133053457809578),(1066,1080966172868272179),(1067,626470808524578760987141374156),(1068,9335079443522806939842),(1069,9335079445721628819601),(1070,8486484121853924925523),(1071,1253439),(1072,14315123807345938333762),(1073,102815881175164),(1074,8633913996085943459883),(1075,2072805),(1076,10336018579),(1077,12550611091),(1078,102816283836555),(1079,120409073827982),(1080,1914086472320417806),(1081,102814740168794),(1082,102816082477195),(1083,14430003350),(1084,73449143448125039587704966),(1085,9335174022963675021457),(1086,18136064257745605194104854),(1087,1139547611231699122),(1088,14698070163),(1089,131957100691503),(1090,3416411),(1091,284754017687192385712879280150),(1092,15705268371),(1093,1139547611231748312),(1094,1117015867520983130),(1095,1117015865105063990),(1096,873796744336457862),(1097,121508115734677),(1098,131956428898385),(1099,1117019166458519654),(1100,16309330130),(1101,136355549806721),(1102,916151800548492188690220367922),(1103,9335137994166656237762),(1104,1135030266030686301),(1105,138554573168849),(1106,107212048482320),(1107,102816485294234),(1108,14429937811),(1109,8486484158686758821927),(1110,4722848418613416312894),(1111,100067638165520),(1112,8264925057129149480993),(1113,1135028616763613340),(1114,623992510225402346361575964719),(1115,747786514375157185347024445454),(1116,29922832695026112912244742),(1117,1504258906229702670),(1118,1693419988130209817),(1119,75264524628598619060584605),(1120,1008926723457204320),(1121,601708682971479263127449272524),(1122,76473745663674071534739650),(1123,133603213615258),(1124,2089335797133173826439968242941962),(1125,9335151502766045298844),(1126,16644472984),(1127,120960977617083),(1128,1072112596985082730095722151958),(1129,12765664863547799822362),(1130,13208332681418425950255),(1131,12617969311017995788313),(1132,1360121175480811537),(1133,139103993299149),(1134,16980344949),(1135,9298276025712023183453),(1136,139104463233197),(1137,123709823754443),(1138,1135030815786868892),(1139,12765709902292852490266),(1140,9335174031210683580598),(1141,16979501149),(1142,76472970819352134455795906),(1143,68917073748282959448973457),(1144,9187573052623585460403),(1145,3416427),(1146,1396179110363324454),(1147,133052987965554),(1148,8634112154473641828406),(1149,1135026963334570077),(1150,14698438810),(1151,120960977617053),(1152,1094495120404332698),(1153,118211594215559),(1154,8412710711340798935190),(1155,123709823754385),(1156,8965694149300729634845),(1157,66196621597646087418626182),(1158,8412728726839155589314),(1159,3800308532600990195754),(1160,9187505493132019597506),(1161,131951059804241),(1162,1932092074401251350),(1163,12618090910408166268950),(1164,8412728729038447247554),(1165,13872528070710125060121),(1166,102815746965555),(1167,12765583798203610259485),(1168,12618009843414642122777),(1169,7140032168157253376597763792961568),(1170,10335953035),(1171,76171514204273410609610896),(1172,14698373290),(1173,22482518078),(1174,131953543463056),(1175,62871522002217068389302406),(1176,7674746338161263214731),(1177,133603213615274),(1178,9298280542513307254996),(1179,79174434898054),(1180,1026944424864284875),(1181,125356406571179),(1182,76473450448206100000424093),(1183,139104060383445),(1184,12765628834750780629021),(1185,221207),(1186,9335079445720152088721),(1187,1139547611231781084),(1188,247615514018863101733507317766),(1189,1121520016703504534),(1190,1053963273782313164),(1191,14698373298),(1192,8670992152169519997106),(1193,8412728726838417309849),(1194,1163291),(1195,14698127502),(1196,1139547607473242285),(1197,1089996466700075188),(1198,2454431560583041301546289728946210),(1199,12550643847),(1200,14429839495),(1201,963870386151424146),(1202,601709589665870997896386068625),(1203,1139547611030438069),(1204,1035946675981140168),(1205,1558330689396105290),(1206,118761685926023),(1207,1089973926376145066),(1208,118757524668551),(1209,118211594018951),(1210,15100256337),(1211,1135043457620213889),(1212,1396198905330753591),(1213,12618090917005437370455),(1214,1396179110363324438),(1215,1089973926376087722),(1216,73148646149317537614151818),(1217,12618090910408166268998),(1218,1090000867967975594),(1219,47153715432770366409023521),(1220,4612231017211466842174),(1221,8412728724089973784721),(1222,1135035763588563019),(1223,139104933011692),(1224,1163287),(1225,1058469622188753101),(1226,9298276039463033012434),(1227,1013429227600052344),(1228,1117015862554927120),(1229,1058466323049701515),(1230,102266258841655),(1231,1135043461713920129),(1232,12013715603),(1233,1094495120403849351),(1234,616567287988934789903635005634),(1235,1089950282311655439),(1236,1540347077950373975),(1237,12550815901),(1238,106390195037559124419862560),(1239,1228827),(1240,221199),(1241,626471715514104891236194934978),(1242,1053962719596781674),(1243,963870386017124486),(1244,2028456387322249135360833805762570),(1245,120956816359563),(1246,4612167953619255377949),(1247,138554572636289),(1248,123708816728209),(1249,9298249016208953901118),(1250,95667579125894),(1251,67707889381477186628796509),(1252,125355869544583),(1253,73450766964296300485075094),(1254,15302221977),(1255,139102986576077),(1256,8264843959346414444571),(1257,76473302901271258924990638),(1258,981886983818403975),(1259,8043618181336037245072),(1260,1228815),(1261,1135043460169998426),(1262,8412728729037172129949),(1263,9187573047126564462797),(1264,8043618171440365453455),(1265,14429593735),(1266,120410617757883),(1267,579423642954255266904088756250),(1268,1135043455203942416),(1269,136355549880545),(1270,9335174022963675136194),(1271,2028466291749552949036331521163270),(1272,247615514129584100224161562642),(1273,120960977551547),(1274,14698430651),(1275,73148646153823890047664332),(1276,13355929156955920621615),(1277,282280555386464868729455443986),(1278,3039579),(1279,102814673133707),(1280,139104530170037),(1281,1135043458022514746),(1282,1540287703315832914),(1283,139104395952333),(1284,8634112156672665083962),(1285,139104530301109),(1286,118761685926041),(1287,103371643899063401802555474),(1288,139100771745964),(1289,13208337187768711651403),(1290,139104060448981),(1291,6715258910908740976686),(1292,981904030141407378),(1293,12322888965331752443921),(1294,73450914502215694894686402),(1295,72544035071008808613830670),(1296,12550643854),(1297,1630361895557619754),(1298,1139544311555875029),(1299,1360145915297783835),(1300,680113916638322738),(1301,8412728725738234290321),(1302,75264118800228997450621128),(1303,138555109933185),(1304,1121529913046163637),(1305,9335065932723656343725),(1306,14497276039),(1307,1053945129088696492),(1308,12550750355),(1309,127005807689782),(1310,11543978038),(1311,9298140877039728304144),(1312,1103514961828012178),(1313,9150422813659485626426),(1314,1950092726666346510),(1315,6369256027706776000641441565368346),(1316,8265109701964690702432),(1317,873796744135131270),(1318,8966135548799832473746),(1319,837769598330044479),(1320,14698602643),(1321,3800421136335905349649),(1322,1035946125889290383),(1323,1035946125889290374),(1324,1094498968963571890),(1325,73450582456316567458594962),(1326,120410684416142),(1327,916148777938759212642279800882),(1328,14429569159),(1329,1094496219915960474),(1330,139102919409821),(1331,1094501167717859475),(1332,1364624775645118486),(1333,1396146124410445865),(1334,6641535016349532831889),(1335,963870386017198219),(1336,133605965127834),(1337,8486511180284925698087),(1338,8264830478787793731680),(1339,11585118260682304167978),(1340,981868841540862042),(1341,583941158771317946707411031906838733004810),(1342,4722830386070548766731),(1343,1053921484755820559),(1344,247607957310063223079140941863),(1345,1139547061408850093),(1346,120409074057386),(1347,11745280135),(1348,11745304711),(1349,14698094739),(1350,38690090776630969282052128),(1351,102266662387770),(1352,9150548930945954291766),(1353,12215066678),(1354,11142315362309506523183),(1355,133055739748507),(1356,7158178967197911695494),(1357,131955624083656),(1358,1135043461848514738),(1359,235850210787342),(1360,873797845257437327),(1361,14698029195),(1362,14429659163),(1363,74959009283906837427200087),(1364,995415378779332754),(1365,12550840490),(1366,1008891537675518010),(1367,139103993290957),(1368,133603750527158),(1369,65289816381322892860866696),(1370,136904298914000),(1371,6862891440531216744481),(1372,1099011912761753775),(1373,9150287705671201398812),(1375,968374534997622918),(1376,38689205310390284046303249),(1377,282281160255261575416230772770),(1378,1504261105521393734),(1380,14429692051),(1382,12483682362),(1384,136904499888263),(1385,14698340499),(1386,1117015867252736089),(1387,9298253511568553222300),(1389,1974499),(1393,9298248963432396005392),(1394,104581381609640741120475162),(1396,1532043),(1397,9298172442927037055132),(1398,15772074038),(1400,1035927975692394550),(1401,131955691233424),(1404,8634085150470546735193),(1405,8929233021562488823895),(1407,136904902541418),(1408,132503366434870),(1409,100067638911030),(1410,8412728727937257545882),(1411,8412728725739174199490),(1413,68917073707745065244672172),(1414,68917073748282960992985282),(1415,84122774093878),(1416,10268844167),(1417,9298276039463032750258),(1419,702640713217220636),(1420,4929207435027467398317500863676610),(1421,1135033558256771143),(1423,118761685377159),(1424,131953945960582),(1425,74962256266689966742110352),(1426,10537255051),(1427,11745337483),(1428,11745280145),(1430,136351522848888),(1431,14698274955),(1432,16107602065),(1435,68917073748281861346967709),(1436,8412728721890614984857),(1437,15235186860),(1438,132503365402640),(1440,1099011914909573335),(1443,6862873421734660751393),(1444,103367622207080622914215958),(1445,4929066279031579836464804787617818),(1446,1612345298024849446),(1447,15906685155),(1448,100065759191064),(1449,98967590469656),(1450,128654941454442),(1451,98967590502428),(1453,837748699420811279),(1456,123157383315552),(1457,47153494062834282639663137),(1458,702645114417979425),(1460,16107602092),(1461,126455918198886),(1463,9150620988537844391975),(1464,13651108582381641228307),(1465,8966144560948835467414),(1468,16711983320),(1469,8634112112688173015079),(1470,128654538793098),(1471,138555110088899),(1472,9150688561780017922200),(1473,96217603448967),(1474,10537345171),(1475,13020651677),(1476,11745312913),(1477,1914089222441812010),(1478,10537279627),(1479,73148720008353628869181578),(1481,8412728726287990104209),(1482,8412728714190879137937),(1483,86321931640974),(1484,8966135553199758000274),(1488,8264848490437457002592),(1489,9150598488137800417432),(1490,64684246752438998931751055),(1491,95118293155988),(1492,9150548933144977547322),(1493,9187564041576979857602),(1494,72846193360509896333213849),(1495,8412728728487013326993),(1496,139104933011676),(1498,4422095188154644224748008728879250),(1499,16980345013),(1502,128651182932074),(1507,9187505493131415617730),(1508,9187505493131415535773),(1509,8892357587952868016281),(1513,8966144560399012757676),(1515,8633783371911648034922),(1516,138554572284001),(1517,1080992565912002603),(1520,119858848432218),(1521,131956831084615),(1522,9150422813660022513722),(1527,6641602571443454615585),(1528,9298275989428407902297),(1530,1135039057962475613),(1533,1474705),(1534,8486186877131357364311),(1535,981863889644150799),(1536,91281942809888468580556838),(1537,76170370100764090078830625),(1540,1080949682677227553),(1541,12550750365),(1544,9150593986187239162008),(1545,8117553796212875042955),(1546,1089950282312065105),(1548,9298212957725321977899),(1550,5132063721434125112150308842307734),(1554,131957301559440),(1556,1080981568514433113),(1557,7896044216647773003834),(1561,118209782104209),(1565,6641535016349532831883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577046 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33406381090295 0x114419186b11092 0x9c4115835a88a3 0x2ff43d0422b86ea) (w 0x166c03888348d63 0x26743c34abd8252 0x2b1e0658560933b 0xcc56381b71599)) (q (w 0x159c19e40338196 0x17641808b06867b 0x2b3631085d09597 0x17422b7c9a70add) (w 0x17464f18b8d1592 0x49a276c0cb09d9 0x32c0fa808f0206 0xdbc2034acf83fe))) (q (q (w 0x19562b28654880f 0x20e211bc9cd046d 0x2b6611c89cd8442 0x45a151c2a30aad) (w 0x5d442941178406 0x73427680cb0ade 0xee256ec7d50e36 0x3043d3829311c2)) (q (w 0xee656787d515ba 0x2b3e0e483fb0545 0x3b40e689a70df9 0x1e9c1498acf0d96) (w 0x1bf63cb874f0182 0x1c6c37e84c70f9d 0x1f5237ec7d50772 0x1eec05886a70d2e)))) (q (q (q (w 0x2b3e06587370ee2 0x6ac0d68a810761 0x2b3256ec2430b4e 0x4ac3c280f301ea) (w 0x2b740538acf024e 0x32c39b87b90ede 0x1bf43a789a709da 0x275a566c71b0772)) (q (w 0x2b344d38add014e 0x1cdc27687b90ede 0xee437e874f0196 0xcb24ebc7f90e36) (w 0xbdc4fd432d86de 0xf3c295840d0756 0x183c3f886030f72 0xa8a4fdc4ed0846))) (q (q (w 0xf343e787dd042a 0x269c2418537078e 0x108c2f185d1182a 0x2b72151c0bd09da) (w 0x10344fd82e50106 0x1b2c1e7842b0a56 0x1ee43b780bd0546 0x108c30180cb0e6e)) (q (w 0x2b72041c78509da 0x2c4490842905ce 0x1ee43b786a715f6 0x108c2fa80cb0e6e) (w 0xa8e3d3808309da 0x10a2172c8031829 0x2f415182e5065a 0x1bf44eb87a70106))))) (q (q (q (q (w 0x1d3c38d84ed0f2e 0x20f43fb40838772 0x1140508c128547 0x1fd4039881b009a) (w 0x1b2c4ab80f9061e 0x2a2c15187dd07ba 0x23da050c3c70106 0x1dc4187822100ae)) (q (w 0x1f7441e866080af 0x294402b86cb1086 0x2bec1be87850fb6 0x10a41e380a10d4e) (w 0x20c05e84190906 0x305202bc4ed0182 0x2f2a02bc0570ff2 0x1f54050c6d31232))) (q (q (w 0x16c205ec7bb0ee2 0x1dc43dd83e51366 0xecc341856e8183 0x2b2c3c281cd0162) (w 0x16dc3dc876f07c6 0x1d3c06082930486 0x1cdc3dd877109da 0x2b72151c6a70196)) (q (w 0x8a43c289a70162 0x1dbc3ea82a30bb2 0x1d3c06082930f72 0x15c3d380bd0d4e) (w 0x1eec3b883b90106 0x13b438d80cb0e6e 0x20e3f98baa80af 0x10a41e482f70ba5)))) (q (q (q (w 0x183c3f8837b0756 0xdbc1aa40bd8846 0xdcc46b40c184f2 0x15c0e287d48527) (w 0xa8e26386a480af 0x1372172c4c90d49 0x1ebc349432d848a 0x20ec503437b836e)) (q (w 0xee41d786aa8773 0x1aa434a869f00ae 0xd9c1da44ed836e 0x1aa434981b70aca) (w 0xac2ec452b8712 0x140c2e8cb410adf 0x13b431286ab0a56 0xa8c17286a50d26))) (q (q (w 0xe1c34f8695121a 0x1762276c3670712 0x1a941c384ed1076 0xee2276c69f0d2a) (w 0x1a941dcc90d070e 0xed2295c69f0d2a 0x159427683670f5e 0xe24354852b0d56)) (q (w 0x14142e8805689db 0x14ac35584ed0a06 0xa8c17286250d4a 0x1a5434f83890d52) (w 0x13b641483ee85cb 0x1a7c27682e50861 0x2b12172c4c905ca 0x131c35144ed9256)))))) (q (q (q (q (q (w 0x2ec4379888a8a57 0xac15489188ba3 0x19865558a108ba7 0xc1a2ffc9cd0bfe) (w 0x191e16b89270c8e 0x514072802f0c49 0x88406585d10a22 0xb9617286a481cb)) (q (w 0x83a2e8c4a90cd1 0x17442aa45bf8b7e 0x174620a86010c56 0x278c5c68ac90d19) (w 0xf2c17983508c03 0x1a9e1f8811c8d07 0x1a92365ca5900ad 0x1bce2b486a90b5e))) (q (q (w 0xc2423f856d0d51 0x1a8441f83c50572 0xbb40ad816504e6 0x16dc2f186390422) (w 0x90c21180c903b6 0x15c11e85670d26 0x1a9c48082fb0d56 0x11402680a70d1e)) (q (w 0x18402581270b36 0x29444ab80f90d1a 0x1a7c3008663061e 0x32c5a886910d36) (w 0x278c528868c8573 0x1a6c15c8b651546 0x11fe37986aa8573 0x22142be83eb08a6)))) (q (q (q (w 0xa8c35184150c0a 0x32c34881db079e 0x41c34980e316a2 0x1a409480cb00ae) (w 0x159c23f46058d36 0x293456d86a488ff 0x32c5a884010612 0x1a34094810701c6)) (q (w 0x1a641e7847f0c0a 0x278c34680690d36 0x10ac159852a8c0b 0x4ac036868f0d4a) (w 0x181445480c70d26 0x1a6c23f8689079e 0x1c72215c2b90d32 0x6fc50889330a32))) (q (q (w 0x1c7c508447f838a 0x6144bf452b838a 0x616065847f0a56 0x219c065883912fd) (w 0x2564112447f82a6 0x292295c1530196 0x202441d80a58176 0x2a6a302c1030eda)) (q (w 0xfcc11c8605102e 0x2ba453888390a56 0x1c6416e883d0392 0x181623f815310ce) (w 0x100c13089711011 0x15541b585170742 0x68c449810b0472 0x2ba453888390446))))) (q (q (q (q (w 0x54c43382dd107a 0xe86295860508fe 0x130c474849d0365 0x219c0658511131e) (w 0x2b620d9c5af0742 0x32c4ad447f90ce 0x6cc23f81ff10ce 0x1e8444a8a528367)) (q (w 0x5aa23fc72b0cee 0x6cc0c2816b8196 0x12742598224893b 0x12760d981850196) (w 0x150455584990985 0x12740e68225040a 0x6ce0d983a10196 0x126635280b10e69))) (q (q (w 0x127610787890b69 0x1e62259c5690229 0xd5c188869906e6 0x20540d9451786aa) (w 0x16bc5ed41b38742 0xf2150c4db0542 0x914516887d0162 0x22fc36388e501da)) (q (w 0x1a8c3e181651756 0x20c11187930992 0x16bc22b8bbd03b6 0x1da406587330a52) (w 0x1f3427787a30f66 0xee61dc889e8743 0x15a61f2884f113d 0x13243e181650939)))) (q (q (q (w 0xee41b3803d0162 0x32c399855f113e 0x13bc3d187b30ed2 0x227c41d8bac893b) (w 0x306424e86a30da6 0x1d2c1d081190aca 0x1e8c3d98769034a 0x6ca08cc7cd09de)) (q (w 0x1e8c3d987690772 0x2bfa1d0c7cd09de 0x1f4c2b287d10392 0x4663e681190742) (w 0xa843a185671831 0xa8608c817f034a 0x83c0b284c90e91 0x2c429b85e50b6e))) (q (q (w 0xe54336869300c6 0x10cc15882f1060a 0xee401e889f0abe 0x1d1c2b487410196) (w 0x9403943a18e7a 0x32c093812914de 0x271404680d2893b 0x1796065849d13aa)) (q (w 0xfdc1fd8953039a 0xee42b4889f0742 0x32c43281a50e9a 0x4640bf87470e7a) (w 0x9fe1c5827e8743 0x214c0f48a110a56 0x32c1d081b30472 0x15943b941e982ea))))))) (q (q (q (q (q (q (w 0x55c4bb43a18eea 0x72455589768c0b 0xe24353c29d0d1f 0x2342369c1e902ea) (w 0x245c2fb85ef105a 0x5941368be10622 0x13245a98b6b0162 0x32c2af84571602)) (q (w 0x38c2ee45ef878e 0x6941598063093a 0x132400d87950d02 0xf1c20c811917f6) (w 0x7a436986a7073a 0x21342c445dd82ea 0xb7c3648031041e 0x1cd435286810932))) (q (q (w 0x32c2af87b50ed6 0x17be0e485ee8063 0x4fc16283f90062 0xf41b381190302) (w 0x1b4c353839d0196 0xc65fd817503d2 0xd9c01885ef1535 0xe741a080cb007a)) (q (w 0x7a436986a70732 0x2462018c5dd02ea 0x8f4357816d1132 0xe64065803110a6) (w 0x7a436986a70a72 0x5d4353822102ea 0x267c14e403183d2 0x83c0cf85b28683)))) (q (q (q (w 0x2dac0b28439033f 0x2d4c0da84c90162 0x32c2af84570392 0x18c50f43f9873a) (w 0x1b222d9c7350d02 0x83408f85b514f6 0x8e451c81d10146 0x1a943408499058a)) (q (w 0x2a6c3da876b0e6a 0x71c0d080cb0abe 0xe641c983f916d2 0x60409f8341073a) (w 0xc455583670232 0x7a406586d3007a 0x2c40cf403182ea 0x2d4c21c8165023f))) (q (q (w 0x88411181b516d6 0x115c0e480cb0abe 0x4640ba868f0992 0x13241f7418183d2) (w 0x67a1a0cb79033f 0x10c441483410c0a 0x32c0e48181007a 0x26fa0c0c03103d2)) (q (w 0x2de42e98927038e 0x38421a84670862 0x38614e80cb007a 0x10d20cfc0cb0e69) (w 0x2e1c4fa8aeb15e6 0x8845b481c70eda 0x7a40188181053a 0x5942af811e8063))))) (q (q (q (q (w 0x47c1118692823f 0x47e0bf87491406 0xe242ec88290681 0x1324504811f007a) (w 0x1d1c501874d08ae 0x7a401888650e7a 0xc608c817f0196 0x4665b085670e01)) (q (w 0x47e0e485af0442 0x72408f8661145d 0x259c410896e823f 0xa8408f834b1136) (w 0xc60ba80cb0062 0x1e8a08fca550259 0x243c5b5418189de 0x157c0ff8b010992))) (q (q (w 0x7240e880310196 0x1cec2b2873883d3 0xd341c480e08543 0x1fea070c29d0696) (w 0xe7606586df1342 0x16842bb84990419 0xf42af80630356 0x71c34080cb01c2)) (q (w 0x67c14e8223137e 0x3860f4803103a2 0x32c112827f1029 0xe242ff427f8366) (w 0x9fc0d988670446 0x9fe07081ff073a 0x25bc520800b16f9 0x2084065844312ce)))) (q (q (q (w 0xfe411081f287f3 0x32c13f889b1042 0x38607081e9034a 0xf020f4c0cb0541) (w 0x88451741f387ca 0x9fc0e4811884ff 0x9fe54e80568233 0x1f22150c9bd0e51)) (q (w 0xf21fcc7cb0aca 0x8845b544ef8ade 0x13242b7c1c90acf 0x5941108b008bbb) (w 0x2f822eec0cb0bba 0x10e413682211446 0x6a42cf88f308ae 0x177457f85670abe))) (q (q (w 0xc408c81c90992 0x1f4c2b287d08353 0x9e4277805684db 0xacc51182ef0872) (w 0xf222bc0cb075a 0x176417884ef9176 0x15a2b2c0cb0866 0xc2421c85018a02)) (q (w 0xd9c01e8a050b56 0xc041f18435160e 0x18c22b89db0aca 0x23cc428861d0bc6) (w 0x1ff42cf85a10b4a 0x384065862507f2 0x7a41d080310232 0x7344f481c90c0a)))))) (q (q (q (q (q (w 0x46626481a904da 0x123a0d4c8e1146d 0x59421c81af0c52 0x87c56a41e98abe) (w 0x146427f8309140a 0x296401e81c90fde 0x16841598851111a 0x7a40d7849100ae)) (q (w 0x157c312889702ca 0x223c0c080e10062 0x132408c85af0196 0x18c0e689988303) (w 0x7242a087ee83d3 0x7a40c084a90b5e 0x4a20c0c1190b5e 0x3403981e98222))) (q (q (w 0x7340e48011000e 0xf941fd802b0366 0x219c0d285591416 0xacc2b48be084db) (w 0x3f454780631082 0x9b2180cb5502b2 0x9b608c818109ae 0x8e439e80ed0ba1)) (q (w 0x1da43ad86b90326 0x46407081a5001e 0x17941e385510772 0x137c204821f0866) (w 0x6940708a370602 0x73422a84a9097e 0x215a1d0c1190302 0x16c4217890d0a3e)))) (q (q (q (w 0xc041d083e51096 0x12f40e684df146e 0x69422a84a9097e 0x9b40c0811901c2) (w 0x15542a0832a8603 0x4640c085af142a 0x212a08cc30104da 0x29a439a418187ca)) (q (w 0x157c0d580cb0232 0x76c11989430062 0x1cd441080570e9a 0x20bc08c80cb1136) (w 0xc42af81ab0b3e 0x9b60d280e10b8e 0x1282180c82100ad 0x4645b4883d07ca))) (q (q (w 0x171c13682050832 0x46407081a50886 0xe8608c89be84db 0x83c106815d0b59) (w 0x32c2af849904f6 0x10c43f08646841b 0x83401e8389086a 0x6c3ca82ed04e6)) (q (w 0x93c15980cb0e9a 0xd2c3da819f053a 0x83608c87cd17b2 0x832127c01b05d5) (w 0x1f345ec824f056e 0x6740e382390232 0x15dc2f183a1032a 0x157c0d585a10b4a))))) (q (q (q (q (w 0xa7411180e10062 0x1402106c11904da 0x93e184843709ca 0x862136c0cb0931) (w 0xe8608c820d038e 0xe84261820516d1 0x25f21fcc119053a 0x76c11985bd0aee)) (q (w 0x6d459d887f00ae 0x26fc4b38a11151e 0x4a409580e3014e 0x46407080310196) (w 0xe841fc820d00c2 0xf43e385fa8063 0xe241cc862d1222 0xf1c1fb83e507f6))) (q (q (w 0x73c370815504ee 0x2da2070c0cb184a 0x7a208cc15702aa 0x131c3b641e98dde) (w 0x25a2119c031041b 0x9de12c825f0712 0x13343e2801b0ac5 0xc40e3868100c6)) (q (w 0xe8620c89bf033e 0xfbc2e982a51269 0x13342188435050e 0xe8401e42878712) (w 0xc40658119050e 0x64416842a58466 0x6941c489110366 0xa944f68031018a)))) (q (q (q (w 0x24ec5c742d18466 0x3141688467001a 0x8cc43d892d0062 0x10c2168c1a5054a) (w 0xb4425b89110826 0xa944f68031034a 0x14ac07042d18466 0x31402b81a505a2)) (q (w 0xa94119887b0062 0x2692070c2a510ce 0x21ec2188af30b52 0x46406283e50b02) (w 0x18c43885f2818b 0xbc413c868106aa 0x10c421987e506ce 0x1a041788a52854b))) (q (q (w 0xf8c1cc8303178e 0xf413682a51232 0x3140cf87c5050e 0x32c07084cd0232) (w 0xc426382330062 0x8ce263803081c3 0xc2136c0e1053a 0xc2427342878546)) (q (w 0x83c27f85b50547 0x32c01e855f03fe 0xa9421b84d8854b 0x15c28c84cd0f8a) (w 0x6cc058874d110e 0xc0c5838367007a 0x20ec3ca8b0b0d92 0xfdc1f283f307f6)))))))) (q (q (q (q (q (q (q (w 0x55c0a980cb078e 0x24b40cf82870062 0xa1e13681a50466 0x15d42ab890d1701) (w 0x3841438431120e 0x694119892d02ae 0x9b6119876d04da 0x594143c4cd0f89)) (q (w 0x8cc018826d033e 0x38607080cb044a 0x158c2ac8a330079 0x69406581cf184a) (w 0x1a04031819f0f8a 0x46414e89450036 0x1064018820d01c2 0x88c1198031099a))) (q (q (w 0xac4a3401b81c2 0xc425c85de81c3 0x46600d82330696 0x2e9a0e7c2330bbd) (w 0x14420182230146 0x261416082d30016 0xbc0ce85590a36 0x46407081cf02a6)) (q (w 0x8cc00d80310696 0x25b4039890a80a3 0x6744c283b7057e 0x2164598838d0bbe) (w 0x15542ac898f0a3a 0x69402888670232 0x6c119834b0eda 0x22542d940518062)))) (q (q (q (w 0xf4119801b038e 0xc426680cb00a2 0x226a028c2330bbe 0xc400d8051098e) (w 0x133c10284428037 0x640e281bf16d2 0x124a018c55f0036 0x15a028c183056e)) (q (w 0x13e402b40e19626 0x7140df89be8233 0xc42af801b0032 0x1b42018c3b30037) (w 0x1c120cec0cb1606 0x132c3eb41cf8036 0x8ce5338056841b 0xe2c2e4802b175d))) (q (q (w 0xa7609a868c84db 0x22a152c01b0845 0x27c4175408b8342 0x1bc43d68948856f) (w 0x2f840e38bfe8583 0x2a3c0e38b5a85a3 0xd2e0d285c705a7 0x4a40d9865d1499)) (q (w 0xd2c40c84f109e6 0xd2e03080cb044a 0x24a44b7802b0429 0x6cc06588391422) (w 0x25641a58442842b 0x20e44298a110392 0x32c43382d3042a 0x6c4c883b0842b))))) (q (q (q (q (w 0xd2e00d8a2885a7 0x18411c81d105a5 0xf4c29e42d38496 0x67441c82d28743) (w 0x3dc1d08b5685a7 0xacc3e0815501c6 0x27d416881290036 0x18416987630f66)) (q (w 0x632168c19d0496 0x92c0f681db034e 0x854168418d8036 0x18c0614215844e) (w 0x8560a9821485a3 0x5742d689551001 0x854336817f0956 0x19c33c866f0cfe))) (q (q (w 0x654030806300ca 0x54c0ce824b038e 0x29c2df41958036 0x18426682d10256) (w 0x54c0ce81950496 0x65600d80cb038e 0xdf41da88eb0755 0xc8c02b419d8036)) (q (w 0xb4e28a8056842b 0x15a191c51900ad 0x13fc02b43a189f6 0xcae270832a8767) (w 0x111a1dbc80900ad 0x13840fa43ef89c2 0xcbe270832e83eb 0x7aa08ac01b0229)))) (q (q (q (w 0x144402b41eb8036 0x100e00d853287f3 0x14c2204c01b0a69 0xc7c02b44138036) (w 0xc861908056863f 0x15a194c32900ad 0x13cc02b4327864e 0xc6e00d831a8847)) (q (w 0x15321a8c01b06a1 0x7bc02b442f8036 0x111e480805683df 0x2032222c4e10889) (w 0x138449a445589c2 0xeae00d83aa88af 0x15a248c59d00ad 0x6c1d844a1932a))) (q (q (w 0x12fe4ef80568763 0x8b2261ca2500ad 0x6c1da422d8036 0x90e00d8242876b) (w 0xfaa064c01b0191 0x6c2dc43eb8036 0x136600d88ac89af 0x72212c01b0849)) (q (w 0x152c02b401d8036 0x13963f0805689bf 0x492278c4e113ed 0x13843f6412589c2) (w 0x13e6270863e89e7 0x582086c10d00ad 0x6c32f416189c2 0x13fe52d805689f7)))))) (q (q (q (q (q (w 0x15a100c20100ad 0x6c214439f873e 0x144651880568853 0x11a228ac4e1152d) (w 0xea402b44698036 0x11de00d84768753 0x15a28cc87f00ad 0x1384571451b9572)) (q (w 0x147e5a080568a3b 0x15a241c01b0905 0x2dfc02b452b931e 0x14ce00d891a8a63) (w 0x15a29aca4d00ad 0x2d2c02b405380a6 0xa7c02b453d8036 0xaa61548056853f))) (q (q (w 0x26122a0cb7300ad 0x6c244454b89c2 0x142600d85088913 0x15a2a6cbb100ad) (w 0x6c25545519732 0x14be00d852e8957 0x16ea2a1c01b0a85 0x6c20745558036)) (q (w 0x105e00d8416881f 0x17822afc01b0ba9 0x13844b745638036 0x159e00d85fc8acb) (w 0x9222cec4e11385 0x1384123424989c2 0x167e2708a82848f 0x15a2d0cb1900ad)))) (q (q (q (w 0x6c32845a595ae 0x16d6270889c8b67 0x195a2dccc1d00ad 0x5bc02b45bb8036) (w 0x26600d809882df 0x15a2dec4e10c41 0x6c56045bf8cba 0xae01580568b8f)) (q (w 0x15a2d1c01b0b45 0x230c02b40d181a2 0x100600d84008b93 0x15a2e8cab100ad) (w 0x6c48445998b32 0x23c402b45d580ae 0x78e0f180568bbb 0x26022efc01b1039))) (q (q (w 0x2f4c02b45e189c2 0x17be00d88b68bcb 0x15a27bc4f700ad 0x6c0f645f392ca) (w 0x17de270880e83db 0x1c420b3c01b02cd 0x10ec02b45fd8036 0x181600d864c8877)) (q (w 0x1bea310c01b1359 0x6c49146298036 0x148600d85208c5b 0x208a31fc87900ad) (w 0x13844d9464d89c2 0x195e4e580568ca3 0x135600d84d500ad 0x13aa2c6c01b0b19))))) (q (q (q (q (w 0x149402b44eb8036 0xf0e27083c28a4b 0x15a32ec4e114bd 0x51402b465f9026) (w 0x198650e8056828b 0x15a337ca6300ad 0x29c402b46799402 0x1a9e00d88008d1f)) (q (w 0x15a357c01b14f9 0x231c02b44418882 0x1b4e49980568da3 0x9f236fc01b0e29) (w 0xb3402b427d8036 0x1b8600d89e6859b 0x15a01fc01b007d 0x6c245422b8456))) (q (q (w 0xc5627083148917 0x15a05ec01b0179 0xe1402b45138a26 0x1bbe00d8adc870b) (w 0x15a163c01b058d 0x1e3402b445188a2 0x1bee46280568de7 0x2a3237ec9a300ad)) (q (w 0x6c27647058036 0x174e2e9805689db 0x15a323c4e10c8d 0x6c49540e581ca) (w 0x6e00d86828e23 0x15a0d4c4e10351 0x9b402b446588ca 0x9b64778bae80af)))) (q (q (q (w 0x844270c5770191 0x188e311832e8d07 0x175a0d8c3a90361 0x2584094806f1152) (w 0x8b432747158996 0xa9238cc503085e 0x14ee01983d30a76 0x185c06588390ac9)) (q (w 0x1c6c0e2871e8e37 0x48c071853b1062 0x41c267861510e6 0x1c6e38a810312c2) (w 0x1194288853102a1 0x1c6c265821d0296 0x133c38a8103020e 0x7f454c421d92c2))) (q (q (w 0x1c540818107043a 0x854161421d92c2 0x1c6e55f86d68e2b 0xf4c12284890461) (w 0x9142b3423181da 0x1c760ed83b08913 0x1c7e26b84391715 0x1cde3c5836f0f31)) (q (w 0x1c822fec5fd0e65 0x11763a5874908ba 0x2e823a3c3c70755 0x76c353474f93c6) (w 0x18ec4f1866a8ec7 0x1cac3c3836b058e 0x1dbe09883aa86d7 0x1a441b580f90d66))))))) (q (q (q (q (q (q (w 0x1e1c1c3838f0e56 0x1a421b5c367078e 0x137439c83910ede 0x1acc390872b048a) (w 0x3e408589190e76 0xf1c392872f10b2 0x131c399438786ce 0x1dc639a8415071f)) (q (w 0xf1c07182a50c06 0x1cea1c3c3870e52 0x1e1639c8773875e 0x14541af8787070d) (w 0xdae28a835f06d6 0x4cc1c3cb3d0e69 0x1cac3c6c3ab0f13 0x1acc1b383c70f0e))) (q (q (w 0x1c84196873b0b02 0x1ca407c810b0d66 0x1e1c1b5803d0bbe 0x1c943f183c701c6) (w 0x1e321b5c7390e5e 0x2ed23c6c3670f0e 0xf941fb826912a6 0xdac046878d0e56)) (q (w 0xf1c39787250d66 0x1acc390832d0e76 0x2363c383c70e72 0x1a421b5c0ed0bbd) (w 0x1cac1d58131103e 0x234196873b04d2 0xf1c392872f0e72 0x1acc3c3834d06ce)))) (q (q (q (w 0x1dbc395408d8e42 0x1dbe1c883890d22 0x1e1c1b383c7011a 0xa9c39d408d8d66) (w 0xd9c1e3876e8f1b 0xd9c3a3476f8d66 0x1c9439782690e56 0x1a44210866a8e8f)) (q (w 0x1cac3a381310266 0x1c94397853f04d2 0x1e5e09882a68e8f 0x1dbc39c87470ee5) (w 0x15623a3c6b306ce 0xc9455781f513a6 0x1cbc3928375108e 0x1ca41e783aa864b))) (q (q (w 0x8743a38367064a 0xe2439581310f0e 0x1e3435983910d22 0xe24348872b0262) (w 0x1e1c35983670722 0x3342de812a864b 0x1dce15887348edf 0x1d1c392872f0702)) (q (w 0x1e2432a478d8f0e 0x1ce43c386b306ce 0x155c10284548cab 0x1e3439586550e76) (w 0xc963c38747064a 0x1e1c3bd408d811a 0x23b439d44558e72 0x2341c4843308aa))))) (q (q (q (q (w 0x304232ac7250e5e 0x2574509474784ca 0xc5c246817b0a0e 0x1b5439888f90e3e) (w 0x18ac06486390c3a 0x1cb412e85e909ae 0xd3414c84870e46 0xc5e14483670852)) (q (w 0xc5c246caed0e65 0xd0e1a18270862f 0x15642548747062e 0xf1c1e783db07ae) (w 0x1ce43cb83ab0e76 0x1e1c1b387250e5e 0x4c406a83250e42 0xc5e35986550e56))) (q (q (w 0x1e5c39d85af0e69 0x1954395878706ce 0xcb218bc3170d66 0x130451e44a987ba) (w 0x12a439d808d0ab2 0x1a443f583910e72 0x1c8432a872b062e 0x1acc392872f064a)) (q (w 0xcec278408d8f0e 0x2342f584c7129a 0xf3c39483c70832 0x23e40b843178d66) (w 0x32430e84c90e62 0x23401e87870e5a 0x173431385290e6a 0xf6c391872d05ee)))) (q (q (q (w 0x1cd418b84c707ae 0x4563598367022a 0x1e1c08a822d0c15 0x2a2c55186d6822b) (w 0x4cc348866b1622 0x45418bc13102e3 0x45635983cf0e52 0x1acc1b383170755)) (q (w 0x1c82192c1150f0e 0xc94394836b0366 0xf43c386b3022a 0x199c3484115811a) (w 0xf400f86d50e5a 0xc9422d870a864b 0xdac07683d11056 0x245c4c181b30e42))) (q (q (w 0x1ca415285f50c06 0x1acc1b387250e5e 0x1cac046803d0f0e 0xcec0924325822a) (w 0x19442d84125877a 0xc941f287250e5e 0x49208ac1150e56 0x1c9448883e311c6)) (q (w 0x17d448b87290e5e 0xf41b38787054a 0x5c41534325811a 0x1ca4192872b0f2e) (w 0x17d43598367122e 0xf408a873b054a 0x1cd20b8c787011a 0x1e241534325839a)))))) (q (q (q (q (q (w 0x1cec35983670e56 0x1b5c038801887af 0x1240718105148e 0x1cbc09581270f7e) (w 0x15f41f181610e4a 0x26bc2ef43db8486 0x24441ed872907a6 0x1cbc0b880a707ae)) (q (w 0x45439d86b30e4a 0x2363c3808d007a 0x1cec04683af0e71 0x2361b38787022a) (w 0x23408ac6970e69 0x4720b8c72f0e4a 0x46a16dc27105b6 0x15d421982db068a))) (q (q (w 0x20aa1ebc0f907ce 0x2ac08d80e313de 0x180c06e8353003e 0xf415283110bea) (w 0x1cb41988381068a 0x1a443c383670daa 0x1c940b883d70e52 0x32200fc08d0e5e)) (q (w 0x1dca055c91710a2 0x7e3978725003e 0x1f8c1fd8bc90f09 0xd9c392872f003e) (w 0xed200fc08d0f0e 0xe1a06ec36711ba 0x4bc1c3411b826a 0x46c39583fb0d66)))) (q (q (q (w 0x2c0a0b8ca930d22 0x23321a2c171176e 0x196429c820501be 0x28f21c3c4310aae) (w 0x1caa1edc691107a 0x5c41ed8135070e 0x10c21c3c3450cd6 0xf6a1a1c5750686)) (q (w 0xe1c1a1872b026a 0x19ac0b887250e5e 0x4bc1ed4343868a 0xd1433583430d66) (w 0x1cbc3b9417182e2 0x1a421a1c26b0e4a 0x71c3958131147a 0x1cac099866b068b))) (q (q (w 0xd421a1c6b30686 0xd1435943878c16 0xd16392872f175e 0x4c439582290e69) (w 0xd1635983450d22 0x1a4439589530861 0xd14335812f0266 0xd0c35987250e5e)) (q (w 0x1cac18b84048687 0xc5e359834302e2 0xb5c183853b071d 0x22cc394873b01c6) (w 0x1a440958b0f0212 0x4a4192866b025e 0xb5e359834302e2 0x73c29d8a3b0e61))))) (q (q (q (q (w 0x1ca416b843506ce 0x29c58780e30212 0x20640958129007a 0x1a440b8873b0f0e) (w 0xc5c192866b025e 0x184c1aa42d78d66 0x1bc4e280a706a6 0x1b5439680030072)) (q (w 0x38c1e387708073 0x180c01c8b0f024e 0x1ca401e82a50bea 0xb141f183670716) (w 0x1c943978b39086a 0x19ac09786910f0e 0x1acc1a18317064a 0x724579403985ae))) (q (q (w 0x28f40b883ad15d6 0x1cbc39280390fc6 0xc94335812f0d22 0xe63598343062e) (w 0xe439480a10e69 0x1a443978725062e 0x1acc192866b025e 0x1be0e883a08073)) (q (w 0x6d216bca930449 0xe641c989dd0116 0xe4392872f05ae 0x22fc39a41b59526) (w 0x1c9439782d78862 0x2a4c11281b50072 0x1cac09a88ae836b 0x6d65498691036a)))) (q (q (q (w 0xf9c27c8a91075d 0x1cbc218843513ba 0x5c439d87870e4a 0xe411087391526) (w 0xeba18bc01f036a 0x1ce418b872b06fa 0x5c439d87870442 0xc5e0da8a930d22)) (q (w 0x1cac549811b0d21 0xc5c392851a8237 0xd0e0da820503fe 0x2c2c5838aa90741) (w 0x27c02e83f50686 0x8141018659064a 0xe4392872f03fe 0x46c18b81b502a6))) (q (q (w 0x27e07c8b0480bb 0xe4392872f00ba 0xc1439a40398236 0xbbc319822e80bb) (w 0xc4c05380af1292 0x283c13c81cf0616 0x178c34886d50e5a 0x1e1c15286030bea)) (q (w 0xf454882990e62 0x2e8c14483e70e52 0x1de402e8433078e 0x1cbc3928b951456) (w 0xe9c2ec873480bb 0x46e392872f04d6 0x46c178890d09dd 0x1c9439785750866))))))))) (q (q (q (q (q (q (q (q (w 0x1c34177411b8e62 0x17d40958a0500c2 0xa9405380af0bc6 0xa2401e8279039e) (w 0x1cb44ee8b370066 0x1a44392872f0daa 0x1c42057c72906ce 0x1cc4057811b0f0e)) (q (w 0x133c38140af899a 0x17433580af00c6 0x1324578803c815f 0xbc42198735166e) (w 0xa942f1849505de 0x2bc3c387330566 0xf5c392872f0e52 0x1212057c7250e5e))) (q (q (w 0x334152803d0bea 0x4a43c380a70c76 0x18403187030256 0x1743358367015e) (w 0x2be5cb86d680bb 0x10d41fa86db0e69 0x46e392872f0862 0x1cbc08d811500b9)) (q (w 0xbf439a405d8e4a 0x1c9402e8bc91222 0x1c9402e82d70e5e 0xf9c015405d8e5e) (w 0x156425b8952822b 0xfec218846f044a 0x6d630f84d68237 0x1e82101c0630a85)))) (q (q (q (w 0x27443c54289952a 0xbf610f800c85af 0x1a642ef89430761 0x1a4c0ed80cb16a2) (w 0x1a7c16e80cb02e2 0x2ac0ed8740862f 0x2d1c3a143258762 0x32c0db85610386)) (q (w 0x25f41b887428687 0xd0c12185b7064a 0x32c0d981710162 0xfec1f880fb062e) (w 0xaac1ad4317878e 0x2412011c07b0046 0x20d40ed83b1014e 0x2e344f1861705ba))) (q (q (w 0xff4564832f07fe 0x20ca03dc1bd07e2 0x298409581bd8be2 0x24144b981bc8687) (w 0xcbc1ff83fb0686 0x1ec1f883fd1592 0x6f618b80cb02e2 0x1e7c34f81350cf5)) (q (w 0x11408b8c3a868b 0xd140de80f5164a 0xc5c1fd8ac900f6 0x292203dc0cb02e2) (w 0x29bc02f41bd818e 0x2aa18bcb2900da 0x3ec2b085df1286 0xaac1b3890d062e))))) (q (q (q (q (w 0xf1c41d885b1316 0xfdc1f980cb00f6 0x15841a58876868b 0x2e2410e811086b7) (w 0xd6e009800f06b6 0x3ec0d9864b0bf5 0xe3e0658171078e 0x5d42d387fd0b9d)) (q (w 0x8e412183bb099a 0x17ec3d7821d146e 0x32c1ad81d103b6 0x240e383e507ee) (w 0xe3c009800f04be 0xd1412f86b90d2a 0x32c0b8807b10ce 0x15840588324868b))) (q (q (w 0x243418b80fb0366 0x216c4c582ab06ce 0x1e3c3ad86991076 0x32c0b8807b068a) (w 0xc5e1fb83e507e6 0x19d435e812f0d31 0x6cc325866c864b 0x4bc065817101f6)) (q (w 0xd6e27c8b06868b 0x19ec338883b068a 0xc941fb83c7025e 0xd6a1a2c07b07ca) (w 0x1ae436183e507ee 0xd6e1a2859500f6 0x1ad40db81db0061 0xd6c1c7c0fb0366)))) (q (q (q (w 0xc5c0658171068a 0xdac349434580f6 0xb9434480fb0366 0xc5c192834506f6) (w 0xc5e1f2807b078e 0x76c06583b102e1 0x16ea192c6b5036e 0x22c437780d7039a)) (q (w 0x4ac0db806100da 0x1b0445480c70d6a 0xc921a2c1310d6e 0x4a40958107014e) (w 0x278c1a2860900d2 0xe3c09880cb02e2 0x32c0b883c70262 0x1c72192c07b062e))) (q (q (w 0x2c43a18345836e 0x32c0b880fb0366 0x20ca1adc317064a 0xdee4f18aa314a2) (w 0x1b841c7c4cd14ad 0x38c04a8aad036e 0x278c0de8833024e 0x1bba1d3c37b0f16)) (q (w 0x32c0b888b1031a 0x6360db875d0f3a 0x38c55680a70386 0xe9c03481290256) (w 0xf1c192835b13c6 0x16ea192c07b062e 0x7345a9822115aa 0x10ac0658b510d36)))))) (q (q (q (q (q (w 0xc5c1e381c7064a 0x4bc35f432580f6 0xd6e5b286770d36 0x1ee03d8317064a) (w 0x49c094804d14e9 0xb5c18bca8b0786 0xc960d9874301c6 0xe5c3d1859f1391)) (q (w 0xd43878ab30ec6 0xc5c4608a890176 0xfa442c83ed1516 0x6cc3a1879f0ebe) (w 0xdac3c54035864a 0x6cc3a181b7006a 0x5c403d83c701f6 0x2ab201ac6bf0196))) (q (q (w 0x2fc093881912e6 0x167c3b187a2862f 0x88c10f8b610dd6 0x49c0718515062e) (w 0x5c403d8035017e 0x4cc5ab40358196 0x58c0bc431781fa 0x7743a2874b02ba)) (q (w 0x83c12881ab03aa 0x2fc03083b112fa 0x169c0938129014e 0xa942fa82430b6e) (w 0x1ad4099866c82f3 0x1b1c099867e83ab 0x38c0ea81db0d4e 0x167c2fb84db02f2)))) (q (q (q (w 0x87c42f8317037e 0x32c0b880350446 0x167c221403580f6 0xe2c50641718392) (w 0x100407d830902f3 0x2a3c52780ed06d6 0x5c41e38be116ae 0x32c1f9821f0656)) (q (w 0x1ec01a83e50446 0x87c195817110c6 0xfcc03d853f0446 0x14fc2104035806a) (w 0x16fc047854082e3 0x1caa0eec4ff0d96 0xdd448687390172 0x140c392803906ce))) (q (q (w 0x2124312872f0a3e 0x2e610a83c1078e 0xbec39a81cb0cd5 0xba418d41cb8e5e) (w 0x12820e5c0390396 0x72c39583e5178e 0xaa405c84e504e6 0x212413883c7055a)) (q (w 0x1c9424883c1088e 0x18943658201042a 0x42c0ee40b98e5e 0x2bb405c41cb8e5e) (w 0xa7c481802d08e2 0xb610a872f0a82 0xb436b80530de5 0x1cbc0ee86cb03de))))) (q (q (q (q (w 0x140c037402d8396 0xb456d873480a7 0x283c18488fe805b 0x190439487350992) (w 0xe41d583c7011a 0x214400f872b06ce 0xe5c1ba803d0192 0xf7a037c7250e5e)) (q (w 0x1cc4507897b061a 0x1cd426487230e5a 0x234089836705ee 0xe5c165801f0e56) (w 0x1cbc3928375007a 0xc3419c84768173 0xeac03780b88397 0x1cac1b380390852))) (q (q (w 0x1be0648851003e 0x1ce41d583c701b9 0x1e1c320873b00de 0xd9c394801f0e56) (w 0x26a41e040b98072 0x1fac01e82990e62 0xeac1e3872f0e4a 0xe41b3801f0e56)) (q (w 0x23407c80c910a2 0xefc38d40dd8172 0x255c093830f06b2 0x3e406e83a51592) (w 0xd9c1d5806f078e 0x7c395808d0072 0x1cd2037c7870172 0x1cbc392873b127a)))) (q (q (q (w 0x1bc1358265011a 0x23e206ec4550173 0x80639a84c70532 0x1ccc14c85450e61) (w 0x18e430e80dd0a52 0x8041f588f30192 0x9742f483d90c4e 0x1cb4214864105ee)) (q (w 0xe41b383ab07aa 0xb1405c801f0e56 0xb8206ec72300de 0x16406e82bb096a) (w 0xbc439a82fb0cd6 0xeac2148729078e 0x23401c83670c82 0x2e4037801f0e56))) (q (q (w 0x1645c3899c80b3 0x10a202cc08d0e4a 0x258402c40b985f6 0x2c9c564871a81bb) (w 0x37602c808d01ba 0x2c9c5448a17015d 0xd9c06e83a30852 0x7c395808d0072)) (q (w 0x694037826b04ca 0x1e6200fc0590f0e 0x2c4055879b075e 0x1be1e3855e80b3) (w 0x1ea2057c65b0ced 0x2b1c00c40dd91be 0x41408488348403 0xa7e1e988d284a3))))))) (q (q (q (q (q (q (w 0x159c2ef854709d5 0x2492154c1db0622 0x80c33d42e1820e 0x13245b580cb0e5e) (w 0x132c389815702aa 0x5563db81cd0f6e 0x1a3a0abc9150549 0x76c2b642e982aa)) (q (w 0xc96197802a861b 0x2912195c1551455 0xb46255824305a2 0x16a2138c15504e1) (w 0x55441d432f82aa 0xe8e0aa8810872f 0x24321d2c1550ab9 0x55436d43a782aa))) (q (q (w 0xefe0aa89388777 0x421eac15512a5 0x554006401182aa 0x1e0aa8006801b) (w 0x17621bac15506e9 0x55415843d782aa 0xb560aa82d48563 0x2b421edc1550ded)) (q (w 0x55448243e982aa 0xfce0aa854087e3 0x2e521fec1551791 0x55449d440582aa) (w 0x11560aa846a8887 0x23b222dc1550b41 0x554134446b82aa 0x11be0aa85c884d3)))) (q (q (q (w 0x2cda23bc1551231 0x5544ee448582aa 0x12a60aa85e4892b 0x2e4a25ac15510b5) (w 0x55444f44c182aa 0xb760aa82dc89b7 0x2c1a272c1550d2d 0x5542f944eb82aa)) (q (w 0x13c60aa883889df 0x194227fc1551289 0x55432b450782aa 0x14fe0aa89c88a37) (w 0x28b20a2c1550289 0x5543bc454182aa 0x8ae0aa822a8a8b 0x28211bc155046d))) (q (q (w 0x55420d40a182aa 0x20e0aa80828837 0x1bea2aec1551595 0x5544e6456182aa) (w 0x16a60aa87e48b43 0x3922d8c1551755 0x5541dc40e582aa 0x16fe0aa887a8773)) (q (w 0x17fa136c15504d9 0x55402b45c982aa 0x15a60aa856880af 0x174a2ecc155178d) (w 0x55445f45d382aa 0x17a60aa8b388bcb 0x27a16dc15505b5 0x55408d409f82aa))))) (q (q (q (q (w 0xbf60aa82fc8237 0x2c320eec15503b9 0x7fc13f415582aa 0x1254158427f95b6) (w 0x9ae130826b04ca 0x5fc12185a711b1 0x7140e680190cee 0x6de3a181b70f46)) (q (w 0x1e92158c0b1041d 0x132c3d245eb836e 0xb8c05a83548be7 0xbdc200822f0e1a) (w 0xa9430185f5083e 0xade15b82ec85c7 0x92c0b281b508c1 0x13243b284cb0e0e))) (q (q (w 0x6d63b58253049a 0x6d60da80cb0e45 0x2532125c06112ad 0xaac02f424d8816) (w 0x2b244f181e480bf 0x94e5648c3283cb 0x143a155c37d0755 0xf260da83cb0792)) (q (w 0xe9a1e5c907074d 0x107e10a86611326 0x11861d583cf0f29 0x6d403380650ad5) (w 0x143e235843080cb 0x17e22fbcc2b0e85 0xdfc17783690076 0x138201dc1b51292)))) (q (q (q (w 0x2d3437842ef8066 0x1dfa1b4c13d0286 0xbec057437f8d62 0x2be01985210b1a) (w 0x90a270c0330549 0xcc11642438066 0x10a601984288a43 0x10c22fcc1b51371)) (q (w 0x5c43ec45fb8716 0x1e9427a8641112a 0x2c4459044f58066 0x1b222ffc0bf024e) (w 0x17fc340813303ce 0xd9c3d2879509ea 0xfca27ac3910fae 0xe822ffc105018e))) (q (q (w 0x1f641228719073a 0xf1c1f381f30d92 0x1d3419481050782 0x2fec49b41f38066) (w 0xfe4169840b12ae 0x21240058005068e 0xd1e19481050782 0x141a388910741)) (q (w 0x414194800b0026 0x73c14341f383e6 0x41400580330586 0x2a2c35283730652) (w 0x49c05387d70f06 0x7ce0f985ff020a 0x141db84a50a01 0xca41e281f30026)))))) (q (q (q (q (q (w 0x2c161800b020a 0xec20f9c329020a 0x292c44042878066 0xd1e002800b0026) (w 0xcc234820906ad 0x4141a3823a8413 0x1e9416c82c68477 0x87c5b443478d4a)) (q (w 0x4141a58126873b 0x1d34569873503b6 0x8ee01981f30476 0x83a1d8c0730251) (w 0x1cd4064857705be 0x14dc3e644a58066 0xa942f182b68bff 0x1e0c4ec86138066))) (q (q (w 0x10c4219838b05e2 0xf1c3ff83d10f4a 0x1e543da86f900fa 0x3cc364823b016e) (w 0x140c1d943d190d2 0x16ac122842f086e 0x2ca427f80190fb2 0x5a42a746178066)) (q (w 0xbe4430870d0b2e 0x185c34089d91176 0x1f342fc82cd0f8a 0x8bc20a82b5055e) (w 0x193c2f186030c3e 0x8b415284d70616 0x5e43c1836b0802 0x1ed437c807d0026)))) (q (q (q (w 0x24c07180b70f2a 0x14590874d012a 0x21a407986c90476 0x6d41e880cb0e6a) (w 0x88c3ac41698066 0xdae01985de855f 0x118411682e3070d 0x1ed437c834d055e)) (q (w 0x1e9436480e30f2a 0x178c0fb42af8066 0xd9416682a504e6 0x8ec04a87950466) (w 0x68c1ce41f78066 0x105415687cd0a96 0x7b43018175123e 0x1e0c0fb8033054a))) (q (q (w 0x1e540958061055e 0x2c843a680e3016e 0x3cc364823b000a 0xf44065873510d2) (w 0x7aa0b4c1690f4a 0xb640fbc7ff1812 0x66c25842ad8f4a 0x19a431788e70aaa)) (q (w 0x2f6c2e6894901e2 0x9d413d85f90f9a 0x248400d84cd0616 0x1e9416c84a5051a) (w 0x89c35287b50df2 0x180c2fa822d0c16 0x126426b862b054a 0xcc0da82070f06))))) (q (q (q (q (w 0x14cc28183a08037 0x6c2a287d71692 0x2e24048808f0032 0x1a9403e8013024e) (w 0x17d4116864301e6 0x126411d8795054a 0x81c0b48ac90f06 0xcc1a3401b8066)) (q (w 0x60c2cb880a811f 0x1f3417a85f910c2 0x2f8c18584cd0c26 0xd541a981cf04ea) (w 0x17d43da86f9122e 0x1e5426b862b054a 0xff2078c033036a 0xdb43eb861305e2))) (q (q (w 0x4a403080f106e6 0x126400d8681011e 0x1f40098ac90f06 0x5a435287b50df2) (w 0x81c079823b0f2a 0x85c206401b833e 0x1e543d282ad03ee 0xfdc124408f8d92)) (q (w 0xbb417884330056 0x252c1b383a704e6 0x184019835f06ca 0x178c09381e9012a) (w 0x2c00980c7054a 0xcc11d801b044e 0x10d4178861281e7 0x1a04078836706da)))) (q (q (q (w 0x184377801900da 0x3cc3c1849903d2 0x1ed437c807d0016 0x6c11381690d4a) (w 0x32c39a823b0f2a 0x118200cc1b50066 0x3c601987a505b2 0xa943058603011d)) (q (w 0x3c40638033045a 0x1b2400c87a51812 0x660b4823b0036 0x6e00c88a90e99) (w 0x32c24c80ab03c5 0x1400d878305b2 0x8ec3ca800b0026 0x643a6810302d2))) (q (q (w 0x594158401b8066 0x40c1d4408f8066 0xada078c0190e9a 0xd9c1b6843505e2) (w 0x178c2fa80f1122e 0x22a40538783054a 0x1f4094812700c2 0x8ec3ca87b50df2)) (q (w 0x1d3408181690d4a 0x66019801b0032 0x10ca00dc5d30861 0x6b2078c4eb07ee) (w 0xcc0d540f38066 0x60e01981ae82d3 0x82a0d5c033041d 0xcc10841ad8066)))))))) (q (q (q (q (q (q (w 0x7de01983aa835f 0x1902103c033075d 0xcc018420b8066 0x83e01983b48063) (w 0xfaa064c0330191 0xcc26b42118066 0x8b601984d8842f 0xf7a000c1b50001)) (q (w 0x6d412e4249836a 0x9ee0da886084bb 0x13ea152c1b50ad5 0x6d446442ad8066) (w 0xb360198468855f 0xf62171c0330905 0xcc26e42f5836a 0xdb6019853c868f))) (q (q (w 0x2a021c3c1b50b59 0xcc25543a9836a 0xebe0198c008757 0x1672077c1b501dd) (w 0xcc15343b58066 0xf4601985ba854f 0x61a1ecc0330801 0xcc4c441878066)) (q (w 0x73e01981ce87bf 0x18120b3c03302cd 0xcc31443eb8066 0x86e019821a87ef) (w 0x762200c0330b19 0x6d413e41d98066 0x118601986e084fb 0xfe01981b5007d)))) (q (q (q (w 0x122a234c033095d 0xcc05e44838066 0xcc14540bd836a 0x6d401986ee8517) (w 0xb1e01982c6836b 0x13b21a5c0330695 0xcc382448b8066 0x676019819c8957)) (q (w 0x2e2168c03305a1 0xcc19640b98066 0x55e0198156865b 0xcf2055c0330155) (w 0xcc341433d8066 0x12c601985fc895f 0xaa202cc03300b1 0xcc0e542a98066))) (q (q (w 0xac601982b08397 0x7da019c0330555 0x82c3ec854d078e 0x1a041108bfa8557) (w 0xba226bc6c90266 0x4aa26bc4d701ee 0x7445908b1f0696 0x13c4614823d0472)) (q (w 0x88406587350446 0x158c26b82ab06ce 0x8f2155c7ff1812 0x21b40018b210836) (w 0xd2e00c85d71642 0x106e1c5801b0869 0x5aa155c2ab0f29 0x4ac58f806b0712))))) (q (q (q (q (w 0x2e1c06682ab0f4a 0x874270860f0eda 0x2c7a155c34b0216 0xaac40c841b09ea) (w 0xaae1a5876d0216 0x49a26bc1d1050d 0xaac1a584d9819a 0xd2e01584308557)) (q (w 0x14e1078053050d 0x1376053836706b2 0x15a2276c0cb1601 0x32c3fd44f58302) (w 0xc961928aa889f7 0x22a027c155009d 0x32c4db408b82a6 0x14f62f285b08a67))) (q (q (w 0x19f22a5c00b1875 0xb3633f80c3059a 0x9ea1e0c2150781 0x138c273454f854a) (w 0x2c4107828709c2 0x19f409a86a089c7 0xc0425c814489cf 0x51611085af0a56)) (q (w 0x61a14ec29d0029 0x73433144b985f6 0x1384307835105f6 0x1aac34c83cd0d4a) (w 0x15ae4f2875a8ad3 0x6ba2c6c4c90bad 0x168c0b280610b86 0x175a2cec0c90aee)))) (q (q (q (w 0x167410085ad8996 0x1b5c28081d1046a 0x5d42c685cf0c7e 0x8d60a3814b04b2) (w 0x173c0ba81650755 0x15aa2ddc2010b1a 0x32c392456b8566 0x59a2ddc1470b76)) (q (w 0x133c30a84390ad6 0x9640ba82350b76 0x16342e7814704ae 0x8d606585d082cf) (w 0x76c0f680e30b39 0x80411a80cb0dae 0x5d40b388350b5a 0x59e2c685cf028e))) (q (q (w 0x3e42aa82450c11 0x60441888fd01c6 0x9644f2883502ea 0x13c211ac14704ae) (w 0x1b5c0f683b30646 0x102c21281d10196 0x23f442580e301f2 0x5d44f28835046a)) (q (w 0x95c13182590296 0x138211ac14704c2 0xda212c279153e 0x2f8c1494037816a) (w 0xf9433c44398d4a 0x163642a87348ad7 0xbcc17582c905c5 0xf7a164c4e10bc6)))))) (q (q (q (q (q (w 0x2b6c07042eb879a 0x9fe13f88cc87bf 0x106455d88a107a1 0x2e344f185d68b3b) (w 0x16b656483511226 0x278c41883cd0dcd 0x16ee5648a3f171a 0x16b41be81e50d09)) (q (w 0x4d413f859d0b76 0x9fe290860b0262 0xf140ee804d0295 0x3e44ab830f170e) (w 0xf1652882150196 0xf145b289e30e4d 0x4c413f8a510a62 0x278c528872684ff))) (q (q (w 0xac33c8bee8a63 0x4c45b281c70a62 0xf14192453184fe 0x11041918bb70742) (w 0xb7446684fb0ba2 0x32c13f85311592 0xc965db88cc84ff 0xdf4107444180f6)) (q (w 0x81a28ec6850a3a 0x2e340f2883106fa 0x2b24220851d13c6 0x155a0f2c27f026a) (w 0x83c367850300f6 0x79455d86cd040e 0x144a03dc13104fe 0x8845f741e58706)))) (q (q (q (w 0x302c547427f838e 0x9fc11081c70886 0x884536427f80f6 0x7342d644439592) (w 0xc24280834501ae 0x182c065803907b2 0x16bc5b440d78a42 0x3e437380d70b76)) (q (w 0xf6c59d844301c6 0x88456481c7171a 0x1ec13f89e3026a 0x8840e38b5681af) (w 0x35e06b813100f6 0x9fe0958b250be1 0xc7c1c1812106bd 0x3f40d0808b0692))) (q (q (w 0x22e0158ac90442 0x3f614e80490a95 0x88404581a18b7a 0x35c5b2827f1592) (w 0xa72045c13500f6 0x22c07c830f0a96 0x35c5b282211592 0x59447a407b80f6)) (q (w 0xf6206bc5b70117 0x7fc1d0431f8612 0x10ac5b24205840a 0x150c23c43498832) (w 0x104c100837901e6 0x23340e281f9040e 0xd1c175819b0d4a 0x11043558c030a0a))))) (q (q (q (q (w 0x1a64345869d0d52 0x90c2d385210c86 0x6820cdc0cb0072 0x106415c819b0442) (w 0x180413f80611592 0x3f20cdc07b0692 0x180413f8ac9163e 0x3f603d83490442)) (q (w 0x26ec02d83e90539 0x3f41c183750146 0x66c01586950442 0x180456484190572) (w 0x472051c07b0692 0x2c7c14e80450092 0x28c192856906ce 0x180413f819b0056))) (q (q (w 0x1ec15c83491592 0xb9434d407b8832 0x3f6564874e8147 0x6f402281170a95) (w 0xc9208bc1270252 0x150c3d0419b8056 0x18410085eb099a 0x3d4419834300e2)) (q (w 0x2b24065803901ee 0x1ec08b807b01fa 0x2ab44928832822f 0x6864f182271152) (w 0x9141e9856706d9 0x1d0c16b878b0d7e 0x5bc19188ca844f 0xe411387ab031a)))) (q (q (q (w 0x1ec3a182d70196 0x4bc33b81c309f6 0x13f403d80a30d7e 0x29c00581a106f6) (w 0x4bc33b80690256 0x1ec05181170d7e 0x22d432f85b882df 0x63604a8233099a)) (q (w 0x6343b1838f0f45 0x49c03680950402 0x5bc0de88330256 0xdec0d0874305ae) (w 0x1afc097867713c6 0x28c0658039022e 0x9a41e5411780f6 0x113c2b8416f896a))) (q (q (w 0x5dc0be84e9054a 0x1d4a0c6c13f03b6 0x89e3a881bd840e 0x5dc0be88b90319) (w 0x3cc0b1815d044e 0xd9c2d3863902d2 0x90c06481f90056 0x1e40088433086a)) (w 0x2544a5816f038e 0x184090801300fa 0x3cc1e90222 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1841990940500246534),(3,12081004679),(6,12081004683),(8,12081004691),(10,657604719695413264),(12,1966227),(13,8302007728900337582194),(14,940939013525403965817992208413),(15,119309226369078),(17,532377693172994127999186092172),(21,121510666362994),(22,986406528108871734),(23,139104597401773),(24,47832447205401),(25,544988887400054809),(26,9335047882586253582369),(27,3813563557017258452111071658619229807319375882),(28,12214255649),(29,2121223767992764310939437550431490912765405526086788464646),(30,14362787926),(31,284758551601791844287768707086),(33,129660024460957366941220875),(39,76473229073770266035413186),(40,1630361895557357579),(41,7748177509190992322582),(43,8302003213752079622258),(44,623996741243946144036853047321),(45,990904629574475924),(46,123707273224246),(47,537328848719651891393542078602),(50,1751926095852224527),(55,106394622706527017508806688),(59,54407454853935372958834831),(60,37388959479114792688979881197889314863),(61,118207701327905),(63,111829881547431942942285874),(64,309521584070553912365539541018),(65,1121528813467689154),(67,282280555386464868729455443995),(68,129207382007947),(69,11437499296285878313007),(70,977381185167450166),(71,11437445244293988343833),(76,542278793642921171429886263318),(77,1859759),(79,123709756555421),(80,1085491219952844953),(81,118207701319704),(82,63173790476715710720655495),(85,517963990832963606),(87,5111721881941108215357835066400800),(92,53332219789329),(94,15052993577442152284185),(96,12618117938603604238358),(97,8486322008206566809616),(98,76473745650167120943341762),(100,420),(101,183),(104,990912328974811250),(107,15975398338418428010543),(110,9298276029017134923869),(112,9298276030114096889970),(114,76473745582602679091675250),(116,100954603745421208274419759),(117,16617195862012035563948715911860674566),(119,14942272559708702466054),(120,1139534415212970178),(121,166029410222094),(125,14362001441),(126,1008924524568256608),(127,12550791307),(128,120409073991837),(134,986399381619105906),(138,1013431426622922866),(139,123159731961889),(140,134155586650226),(141,76473708689102436239311005),(143,1035946125889323158),(145,102814740168732),(146,8117553800061971415155),(157,80273610948643),(160,203417369329699),(162,16980582514),(163,873792345753075846),(164,873796743799586950),(165,124804368777350),(166,14905419600110310195234),(167,873793445264703622),(168,873797843311214726),(170,8302030249098034733250),(171,47834259308566),(172,13087703212),(176,8670983144970533838963),(179,94018043199622),(180,166029410254862),(181,1117024660661403792),(182,121510397894811),(183,1139534415212855441),(184,139100771524753),(188,123709488251033),(192,139103322202307),(193,1360112928808026126),(194,16980074671),(195,544988887400505424),(199,129205167079563),(200,102266259734699),(201,1053937981860438154),(202,11610218511),(203,1414190210337841178),(205,9335169513865818079346),(206,1139477232688037913),(207,1966134),(208,1008924526581522528),(212,76473450475213952392740979),(213,170427993604118),(214,170427993702438),(215,1396146124410372118),(216,7158178969947227603058),(217,16980295867),(218,3689614557359649243150),(219,1085496168090648672),(222,9297996749208476647482),(229,517967839459205205),(231,56630755123222),(234,6862891436133170233377),(236,11437373171306787553299),(238,8338914727845095194738),(240,18943527406226800704871739053606010920),(241,7158178958401281769586),(242,1121514519010951282),(243,118210050629785),(244,981886983818297482),(245,1585320401323098144),(246,517946396431958042),(247,102816350888050),(248,837769598330101906),(249,131956093378674),(250,819754100241612915),(251,53332488683552),(253,9150593984536695742522),(254,7158178969948368552070),(256,1425454),(257,56628540203025),(258,14094344306),(259,68727597850712),(260,6936868843000473018281953585455155),(261,563003285842886688),(262,16644431992),(263,8121122904),(264,416),(265,8486466127797655748697),(266,120410953375858),(267,424),(268,131951059394575),(269,11142842306008380203046),(270,14429937839),(276,132506252443793),(277,616563962963247941515067539570),(278,58830046847058),(279,1558296054712582170),(280,940939013525403961419945697309),(282,986382336437338246),(283,102816283836569),(285,16107921555),(289,432),(291,9150688560678224183411),(292,307039356319764441765379637276),(293,14698127375),(294,623992510225406864258479259804),(295,97863179329587),(296,986390583378493498),(297,118209782194321),(298,14497276099),(302,1805998431794724936),(309,132506252320925),(310,1013430325701976209),(311,16107602095),(312,116561924391106),(315,1121522766153703619),(317,1747451636638908488),(318,30225359365397192252907546),(320,1558296054712647706),(322,117661167575174),(323,3691397142),(324,747785305227620810179142410287),(325,4612231007314721300560),(326,12618009843415447429145),(327,13020651674),(329,12618117929805699014681),(332,15503638582),(335,104576695600647841765367834),(336,539796867865386201510201081885),(337,1932160244524965910),(338,1751918947952836614),(339,563003285641101341),(340,37783175023969513712836634),(341,131955825270898),(342,517970588104065111),(343,255045873156951779398740230154),(344,1396163716931960857),(347,6774572423133787505701352387002382),(350,1053963273782313099),(352,569483249037360864517907693574),(353,1053962723422060682),(355,53332219731985),(356,53331481591822),(358,579425458335449234233570484240),(359,1630361895557636173),(360,1035927979517403178),(361,136905640812658),(362,9335110970918752026818),(364,1080987070233772121),(365,66498742439654143762342042),(366,1532061),(367,1080990366620311591),(368,12550545547),(369,53332488618016),(372,12550619250),(374,183623811121166),(375,311),(378,14942425704640249831496),(382,11543978123),(384,1139547611030438002),(385,123709555286161),(390,111830250545370408382062647),(391,14698127495),(394,1666451723256750181),(395,6641602571442917744673),(396,282280555275775397087943393298),(397,1585320401323032608),(399,116004651491354),(400,120410819158130),(401,139104664068210),(402,139104865714328),(403,118211661160562),(404,120410684416114),(405,1013428126678753425),(406,4612231017210392829981),(407,119311240405195),(414,563003285842821152),(415,9150593952648576835612),(416,75264524615085620819845320),(418,63225878470678),(421,1013429777423065202),(424,1585320401323098192),(425,1540279456911474710),(426,1540279456911376406),(427,1540278906820018198),(429,1008892088639684641),(436,196828017123363),(437,517964540790104090),(442,1121515618656944322),(445,1008926727483826272),(447,8486511197880870289497),(450,968391028141899890),(451,247605841542286926641138581510),(459,1139534415615557826),(462,16107536537),(463,9187577556224219463794),(464,134154512908402),(465,1013430877135847578),(466,968386083359498375),(467,1013429227600052418),(468,30225322453892447301099559),(469,3154460710),(471,11142815284410213326886),(472,783711007222612102),(473,1099002567986659442),(474,1135039055613812824),(475,7158178972145177116786),(476,1139543211977138370),(477,1085491219483205826),(479,123709823811787),(480,990912328974418034),(481,8080637785666051260531),(482,986406528914530418),(484,2515308503280075556285756197109812),(485,8302025744398761345169),(488,8855139800491848597592),(490,1013429226861772953),(491,1085491220020125890),(492,50583642456090),(493,12081062060),(495,9298276038360434098290),(500,16711516295),(501,481941791085092944),(503,15705333875),(504,995413729243398294),(505,986406526230118514),(507,66194370657973198062354454),(508,139104933027954),(510,1121520016233611421),(512,9297861653862831292448),(513,206716307144792),(514,1013416579323601041),(515,106390084357094681826557981),(516,206716307046488),(518,12765583798204147130397),(519,871585959133831136440144814112),(520,1585333595798052896),(522,1558304301117038618),(523,4243233078744013266991),(525,1013428126678720626),(527,71032693928104962286960754),(528,102814606041212),(529,134704335839346),(530,56630687907854),(531,12323506031598225670158),(532,53332220182560),(535,1711436585662906428),(540,103372013050117660321964087),(541,132503701987442),(542,194621209362531),(543,194621209395299),(544,1139547055368069153),(545,9187446908949240152209),(546,15436898419),(547,986406529451376754),(552,69823841890960828628648050),(553,11585118278274758623261),(554,1013428127685329041),(555,9298280537014675341427),(557,581901340000777810078749704306),(558,7261682063565781206096727329161263),(559,13208337187767973240879),(560,8634085085595334041626),(561,12765561280206010277917),(562,1139542662825025650),(563,15101264077),(564,563013732344275036),(565,9335065930524633211074),(566,1950117466483318798),(567,69823546729544850863652978),(571,1013431426891710658),(573,8486484144393913065499),(574,16617195862012337758505639367315480582),(575,594280740356571452454466150447),(576,9298280541962477576307),(577,3948067150367910387726),(578,8302030247998388715677),(580,4612203964823819755546),(581,58829979648070),(582,12214681654),(584,1017933926604423282),(586,1013431425616593053),(588,1080963976328306711),(590,963865988104913040),(592,9298276030116244635762),(594,1080990366620311574),(596,981902378591944818),(597,544988887064903712),(599,30239925518358),(600,8633895941007986835498),(601,12987052816778656350240),(604,544988887400505361),(605,12550643862),(607,9187491979034468393074),(608,1013428676434567313),(609,1139534964968824946),(610,1135039063399170220),(618,76170591758953643703681120),(619,12012937238),(620,14429667463),(621,1139543211977146562),(622,8006855284931079061559),(623,1121520566459342962),(624,428),(625,4464630028179209642009),(626,1085491218274820249),(627,8486186900221437157409),(629,1013428127618662594),(630,16174710838),(631,70730462473201303583596658),(632,1474731),(633,1135044009322422387),(634,139104395993307),(635,1139547610090717298),(636,981902930294153331),(637,12483715218),(638,123157383094368),(639,1139534413803233425),(640,124258908258418),(643,76473598008652290116305011),(644,481918149437308975),(646,14757935755252007075892),(647,9335065932173900652738),(648,1121520564580032626),(650,121510196109427),(651,846825948315481241548315213846),(652,1139547610090455154),(653,8523418199580178825330),(655,1099002568590942322),(656,413),(657,138555110105300),(658,1121520566325100658),(659,1135043461982658740),(661,139104932954226),(663,206716307021912),(665,117657945882758),(666,8338874179505261527154),(667,1504261105521393678),(669,563008783400542234),(670,1121528813467484317),(671,11543978119),(672,9187514500331542864072),(673,56628540203022),(674,1121520015293784209),(677,810734254925480075),(678,139104932823154),(679,247613398103517339262421909510),(680,8338910223695174844530),(682,32989308600346),(686,8892344073855115559106),(687,106394622395774242019573792),(688,9335174021313870708850),(689,106394622792095407274688544),(690,842273197957398643),(691,517946946456313882),(692,9298140881437774774296),(693,1139534415481184370),(694,13651153631026661179442),(695,136905372778598),(696,14315123789751604543522),(697,15089887040847405711394),(698,15101296841),(699,3449143),(700,3481903),(701,8634112177563386011744),(702,3547451),(703,16712081603),(704,139103322202320),(705,3350797),(709,3514649),(710,1080966177365057587),(713,14647165183078376472610),(714,1139534415615557660),(715,3187043),(716,118761685409906),(717,11745312907),(719,1139547060938580083),(720,2039979),(721,463901001343385614),(722,9298172441276762521714),(723,3547439),(724,1121520017038917777),(725,13208332681419566800943),(727,16980582641),(728,1121528813467697346),(729,871585959134110364018242494496),(730,916151800548483178192161366066),(731,3547447),(733,76170370384498013428752400),(734,981902925864427635),(735,1139547610023477393),(736,4612095886679368613917),(738,80273610948709),(739,3579082722150455705617),(740,9335174021313803542680),(741,3285347),(743,1035908187906162790),(744,107214867447922),(746,563012631691485213),(747,131951194357894),(748,1121520016233693378),(749,1753174),(750,9187537010630480781426),(752,70730241085215083955568755),(753,3514703),(755,963229180482502800010052812884),(756,1013424279059447961),(758,3383639),(759,91282533493061179851268110),(761,15033819232),(762,3514711),(763,8265105217606919069754),(765,123709823836313),(767,12323506033797517410318),(768,968360241749172248),(769,3514715),(771,13624287371),(772,702641815480746012),(774,1360145915297783825),(775,3514721),(776,1116972981198831736),(778,1053922586415644778),(782,3449191),(784,12987052816778924843040),(785,72543851193611646823170163),(786,15705358563),(790,871585958027008451779867836448),(792,94905289007684416478355482),(794,1117016417008984216),(795,3416435),(796,3449203),(798,968380584526274698),(802,103371644061172647422779414),(803,616566683415326501548720259187),(804,1504255606821888014),(806,981904029939548275),(809,1228939),(814,916148173254470455447329333298),(820,13355929156955450859567),(823,995413728706117746),(825,12765664871794137030682),(828,139102986346610),(838,684627416971264024),(851,481917599077490714),(854,68010047157495888950247560),(855,463903200903553035),(856,8486511163792654278743),(869,1017933926738837618),(872,102816485163122),(873,102816485294194),(875,819735405792378934),(879,481918149437284378),(881,118211594494102),(882,5387097863744825712655),(883,981864992377716826),(885,123157382692910),(886,14698127510),(894,986406525491798130),(895,1261591),(896,138550546104444),(900,648596970684858415),(906,8634062633022300176498),(907,12618090917005437362198),(909,968354193495605302),(923,9150593986729276547159),(927,9150593984536293769305),(938,1035946675981140177),(940,1117024664017354841),(945,4243233054552609906714),(951,119861196939379),(958,12987070831177367224352),(1011,1117024664016846937),(1012,3449209),(1026,8486470633048497086598),(1027,1360145915297783822),(1034,139100771680409),(1036,14429659278),(1037,14429667481),(1042,12765561280205473407005),(1043,3481935),(1045,12765664862997775466522),(1048,1134987379708313724),(1049,1008886590141939808),(1050,837749804301860922),(1051,837755852756664378),(1054,16980345005),(1058,129665780637790831972638742),(1060,120410617782426),(1064,3449175),(1070,8486484121853924925523),(1074,8633913996085943459883),(1077,12550611091),(1079,120409073827982),(1081,102814740168794),(1082,102816082477195),(1083,14430003350),(1089,131957100691503),(1090,3416411),(1092,15705268371),(1098,131956428898385),(1104,1135030266030686301),(1105,138554573168849),(1106,107212048482320),(1107,102816485294234),(1108,14429937811),(1109,8486484158686758821927),(1113,1135028616763613340),(1117,1504258906229702670),(1118,1693419988130209817),(1125,9335151502766045298844),(1126,16644472984),(1127,120960977617083),(1129,12765664863547799822362),(1130,13208332681418425950255),(1133,139103993299149),(1138,1135030815786868892),(1139,12765709902292852490266),(1145,3416427),(1146,1396179110363324454),(1148,8634112154473641828406),(1149,1135026963334570077),(1150,14698438810),(1166,102815746965555),(1167,12765583798203610259485),(1168,12618009843414642122777),(1170,10335953035),(1174,131953543463056),(1175,62871522002217068389302406),(1176,7674746338161263214731),(1183,139104060383445),(1184,12765628834750780629021),(1188,247615514018863101733507317766),(1190,1053963273782313164),(1191,14698373298),(1192,8670992152169519997106),(1195,14698127502),(1199,12550643847),(1200,14429839495),(1201,963870386151424146),(1204,1035946675981140168),(1205,1558330689396105290),(1209,118211594018951),(1210,15100256337),(1212,1396198905330753591),(1214,1396179110363324438),(1217,12618090910408166268998),(1219,47153715432770366409023521),(1222,1135035763588563019),(1225,1058469622188753101),(1227,1013429227600052344),(1229,1058466323049701515),(1237,12550815901),(1240,221199),(1242,1053962719596781674),(1248,123708816728209),(1250,95667579125894),(1251,67707889381477186628796509),(1255,139102986576077),(1258,981886983818403975),(1260,1228815),(1264,8043618171440365453455),(1265,14429593735),(1266,120410617757883),(1269,136355549880545),(1273,120960977551547),(1274,14698430651),(1276,13355929156955920621615),(1278,3039579),(1279,102814673133707),(1282,1540287703315832914),(1284,8634112156672665083962),(1286,118761685926041),(1287,103371643899063401802555474),(1292,981904030141407378),(1293,12322888965331752443921),(1296,12550643854),(1297,1630361895557619754),(1299,1360145915297783835),(1306,14497276039),(1307,1053945129088696492),(1310,11543978038),(1313,9150422813659485626426),(1315,6369256027706776000641441565368346),(1317,873796744135131270),(1320,14698602643),(1326,120410684416142),(1328,14429569159),(1330,139102919409821),(1333,1396146124410445865),(1335,963870386017198219),(1337,8486511180284925698087),(1339,11585118260682304167978),(1340,981868841540862042),(1343,1053921484755820559),(1346,120409074057386),(1347,11745280135),(1348,11745304711),(1349,14698094739),(1351,102266662387770),(1352,9150548930945954291766),(1360,873797845257437327),(1361,14698029195),(1362,14429659163),(1363,74959009283906837427200087),(1364,995415378779332754),(1367,139103993290957),(1370,136904298914000),(1371,6862891440531216744481),(1374,837765748294303802),(1377,282281160255261575416230772770),(1380,14429692051),(1386,1117015867252736089),(1394,104581381609640741120475162),(1398,15772074038),(1401,131955691233424),(1404,8634085150470546735193),(1409,100067638911030),(1416,10268844167),(1419,702640713217220636),(1421,1135033558256771143),(1423,118761685377159),(1425,74962256266689966742110352),(1427,11745337483),(1428,11745280145),(1430,136351522848888),(1431,14698274955),(1432,16107602065),(1437,15235186860),(1438,132503365402640),(1444,103367622207080622914215958),(1447,15906685155),(1450,128654941454442),(1456,123157383315552),(1457,47153494062834282639663137),(1458,702645114417979425),(1461,126455918198886),(1463,9150620988537844391975),(1464,13651108582381641228307),(1469,8634112112688173015079),(1472,9150688561780017922200),(1473,96217603448967),(1474,10537345171),(1476,11745312913),(1478,10537279627),(1489,9150598488137800417432),(1490,64684246752438998931751055),(1492,9150548933144977547322),(1515,8633783371911648034922),(1520,119858848432218),(1521,131956831084615),(1522,9150422813660022513722),(1527,6641602571443454615585),(1528,9298275989428407902297),(1530,1135039057962475613),(1533,1474705),(1535,981863889644150799),(1537,76170370100764090078830625),(1540,1080949682677227553),(1554,131957301559440),(1556,1080981568514433113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577046 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13342e780d70485 0x52c0ee87630c2a 0x38c01c8a5104a2 0x2b405482a481af) (w 0x6360f6834502fa 0x140c1b3820f132d 0x63408a83b30862 0x52c27d82590b1e)) (q (w 0x270441b81390276 0x1e40898ac90656 0x32c01c80e301ae 0x1d408b807b0146) (w 0xd64280407993c6 0x29c1a2802b0862 0x13ec4f188350296 0xd140ee40d7818e))) (q (q (w 0x31c0a5883501ae 0xe403c8127014e 0x1e64f181170196 0x49c06bc8fd0c79) (w 0x8e209cc10b150a 0x6364f188a902ce 0x71c0c681ff07b5 0xd143a6407980f2)) (q (w 0xbfc1d384310056 0x23940538931060a 0x5bc0958107008e 0x1a45c68aa3124a) (w 0x32c01c8079001e 0x4bc35a4079822e 0x18c0da418d8cda 0x29c360866503db)))) (q (q (q (w 0x14c34242278256 0x10c41b383590712 0xac119c0a7068a 0x6341a28227025e) (w 0x124084812b014e 0x28c065803901ea 0x89e08b807900f6 0x32c01c866f0465)) (q (w 0x4a40268117024e 0x44c0c6812f044e 0xd1403d80a300f2 0x32c01c8113031a) (w 0x29c03c807b0146 0x1b32119c227024e 0xe041c482db09ba 0x19bc21885750866))) (q (q (w 0x1341198127001e 0xe408b82270252 0xd140c642338196 0x4720c6c0cb0072) (w 0x13e424a411d890a 0x10c421a826987ce 0x28c119818d023a 0x29c007807900f6)) (q (w 0x4a40228117024e 0x4bc3644045844e 0x140c107411d8d02 0xac2de8072831b) (w 0x1362113c15503d2 0x15740f4807313aa 0x4741eb822708ce 0x69408b807b0146))))) (q (q (q (q (w 0x1ae2022c04500f2 0x1140f4c671025e 0x11603c807b0146 0x14d422082070ee9) (w 0x9541b38389132e 0x32c12d825904c2 0x5aa113c1171592 0x6941c483a704d6)) (q (w 0xeec323816a8467 0x10c421a83f5022a 0x45c02282270466 0x1b3a022c079034a) (w 0x5aa119c687025e 0x95603c81a50a52 0x42c26c81670271 0x22a4085812913fe))) (q (q (w 0x12c48e82868273 0x41c4e28129014e 0x32c01c81a50006 0x9fe26c83b084d7) (w 0xd74103c367040d 0x69403981210052 0x5409781228243 0x8cc090812b019a)) (q (w 0x69413f80f70a2a 0xee41eb802b1152 0x9ac13f80f703d2 0x69403d80a304aa) (w 0x45c022813900f2 0x1b340978684802b 0x22cc1a083068243 0x10c423384350b92)))) (q (q (q (w 0x1ec05181210712 0x45c022813900f2 0x229c2a54015802a 0x3dc4af80730096) (w 0x1e40d280151442 0x89c0f44015808a 0x87403d80a30386 0x892022c0150402)) (q (w 0xe244b0804b82a2 0x1e65938ac90196 0x10c421a82690229 0x71408e407980f2) (w 0x54100804500f2 0x70c08b807b0146 0x12ba00ac0150402 0xf2c218404594e6))) (q (q (w 0x28e17a814c80f7 0x1d0c08ac46d0485 0x1bf401541178f46 0x26c0ee411d80e6) (w 0x32c015811d0216 0x5440d88190092 0x48629f80728137 0x12404d883d0372)) (q (w 0x26e00a881b1032 0x206c40c80490241 0x91c612855a8243 0x2fc09081c90446) (w 0xd41ff83f08243 0x2fc40d81210a2a 0x6e404d8015043e 0x173a01ac0151032)))))) (q (q (q (q (q (w 0x1a9c30a84cd0a86 0x1074201409b83b6 0x2d8429083d90c86 0x2f841848503165a) (w 0x140408c851902de 0x7c404d85d10d96 0x804008814b106a 0x2ca44f18171038e)) (q (w 0x32c01c821f006a 0x20640248061017e 0xd600a881b01c6 0x52c1ec83090a01) (w 0x1b2c5f083cd0137 0x52c41881491066 0x206c07180490022 0x206443b805713c6))) (q (q (w 0x382097c1c7017e 0xeba070c14b0292 0xd443c541399156 0x37c02d88a107b2) (w 0x14843058367112a 0x21dc20d80e30392 0x47401483a50dfa 0x2fc40d8049025e)) (q (w 0x2c7c4b9830900e2 0xeca02dc53f1032 0xf341118523063e 0x52441986cb17c2) (w 0x124008814b1062 0xe1440d80e31032 0x16c05f88770836 0xe8206fc015006a)))) (q (q (q (w 0x24c2cc83910a4e 0x16c06f814f064e 0xd440d88190092 0x37e00a80bf10ee) (w 0x37c08ec21f0029 0x71c0df807281bf 0x206c40c80490022 0x442008c015023a)) (q (w 0x20ca088c1670aca 0x2041e383dd0bf6 0x42c12881db048a 0x20607186090222) (w 0xcac0bc84e50c45 0x44605f86ed10ee 0x4be14089fd0ad9 0x4bc184820706bd))) (q (q (w 0x76c0888833079a 0x1bb40f386e7106a 0x184441880e30102 0xd406f811d0446) (w 0x12400880cb0072 0x5405f881b1032 0x2061038b1e8023 0x2043a884890d99)) (q (w 0xe2c356408181c6 0x1b3c37685bc8223 0x37c34387ab0266 0x8408889e3006a) (w 0x2fc08e88190022 0x206201ac0151036 0x88c04041118b7a 0x206440d810b01f2))))) (q (q (q (q (w 0x37c00880350222 0x460658039002a 0x561b1864d06c9 0xd643b86e304e1) (w 0x11541d380cf0ba1 0x206219843105fe 0x1da067c0d71509 0x2e340948167114e)) (q (w 0x22a40f380f7019a 0x13ec04d40778976 0x2b2407c86e701c6 0x26e2dd89e3171a) (w 0xc9406bc15101c1 0xd140ee802b0ba2 0x37e0a588350dae 0x3e41a281450135))) (q (q (w 0x29c03a80df0886 0x20d412986d7017e 0x26e5c689e31592 0x15206fc1c30401) (w 0xad402185550332 0x2a42c1800102fa 0x138416480bd015a 0x180410f8bfa8087)) (q (w 0x44c00881b50086 0x171412986d700ea 0x278c5648b8d0276 0x18403686e70402) (w 0x49c09580e301f2 0x2b245c688350136 0x1dc07e804393c6 0x8e011892e80ab)))) (q (q (q (w 0x87c036c1c716a9 0x1f0c26487cc80eb 0x2c420c8af9039e 0x32c399801101f6) (w 0x28a03ac0750d46 0x7243e640778a16 0x1a8c10f809b96aa 0x1d603a867f026a)) (q (w 0xb8a051c1c705f9 0x2a63c983cf00ea 0x2c4443582e10c29 0x283405a8780815b) (w 0x1841008949036a 0x1f405b812b1652 0xc2419980a30c2a 0x1384301891f081a))) (q (q (w 0x1ec437a80a90522 0xd9c58880cb0e66 0x26d43c980ad0e96 0x2e145eb40a38d8e) (w 0x7dc05180a99622 0x1e4c05486c7079e 0x2d52051c075136a 0x2e2054c21f0392)) (q (w 0x28e051867f00ea 0x2c7c02480950c29 0x1e0440c8a0d1036 0xd9c11187d106de) (w 0x132c3e640498146 0x8ac133846e812b 0x3d42a540a386ea 0x26e110809a815b))))))) (q (q (q (q (q (q (w 0x155205cc049119a 0x5dc04e8287010a 0x97403b85470b0e 0xb2c19c81730492) (w 0x7ac45e8409052a 0x190c06c80db0966 0x14841be85890c16 0x1d43d886f5075a)) (q (w 0x26c3e880950402 0x32c39980490d46 0xf2203bc0b903f2 0x22f42048297068a) (w 0x190c06d877d03d6 0x1e4c29085890c16 0x1ccc03a87b100ee 0x26c3e8837d0196))) (q (q (w 0x2e40fc80490d46 0x1d2c16e86c680ef 0xb1c33f407780ee 0x1dc058878100aa) (w 0x32c39984190d8e 0x1a8c04d87d106fa 0x6743e940778092 0x1f441be8075054e)) (q (w 0x12435180770136 0x1de13c837e8093 0x16ac0d781d1049d 0xab4398408582ca) (w 0xa8c02940958e52 0x80204dc0b109c2 0xc8429240b9899e 0x36e05881ce817b)))) (q (q (q (w 0x32405888510c89 0x73c3624095812a 0x62c087823c81c3 0x163432e40f58c22) (w 0x60a088c2110c6e 0x7da08ec13f027a 0x430d412f9142 0x14bc3de4001887e)) (q (w 0x4ee31087d6826b 0x11ba09fc4d10401 0x5161f083e302aa 0xf940c085070aad) (w 0x556230878a829b 0x5c60bd84ad091d 0x1f120b9c4cb0401 0x122c5f041778182))) (q (q (w 0xcf43a9417996aa 0xe34237417b8e82 0x25a20bec26504ce 0x12020c1c31d0706) (w 0xc0c23b418b871a 0x12fc05141998862 0x1df43ca40a3842a 0x79e2f98200833b)) (q (w 0x7a64038075022d 0x11da0fcc4e30d25 0x81e0cc85a90732 0x8962198575060d) (w 0x14a03ac0750f45 0x1243d140538612 0x60a180008093 0x50e0eb82410a11))))) (q (q (q (q (w 0x46a0ebc49b0765 0x46e06583fb0cf2 0x17e1f1805f08ed 0x1a62113c3c705c5) (w 0x8ce4558a790562 0x49a120c2890e85 0x91e3b180e312f2 0x146427b809709f5)) (q (w 0x9061208048812f 0x2a3a124c56f0f89 0xeaa127c2210392 0x289c0cb425382fe) (w 0x175c54486a484ab 0xb7c100423b8476 0x16dc3a688f5099e 0x20d212ec0cb0486))) (q (q (w 0x2c7a132c5cf0116 0x278c095840106ce 0x89a133c30f019a 0x2265518089112a) (w 0x49a113c4c704b9 0x1dbc13280c7100a 0x642063c2430b6e 0x1b9a0a9c4f102a6)) (q (w 0x2b2417d8831067a 0x8020c8c8fb0b76 0x22ac47a40c7818e 0x90c2db80cb0e82) (w 0x49c543825084bb 0x9ae0e6840e84d3 0xafc1e1427f861e 0x89a005c00b0212)))) (q (q (q (w 0x6743ec4109899a 0x37609d80dd06de 0xd1405381b90255 0x676084874d09a6) (w 0x4fa113cb2f0475 0x90c2db823b848e 0x424024819d0e9a 0x2af44b08250833b)) (q (w 0x179c13d428194a2 0xb8c19b852d059e 0x23cc06486390852 0x734336427b8422) (w 0x80422e827b05f6 0x187406583ad0502 0x104450487450192 0x9ee1a684e10c1e))) (q (q (w 0xf1c0e6821f0241 0x10a4171817b17ca 0xb9c2f74121836e 0x132c10088d50242) (w 0x169c02480cb04f6 0x6dc064861d0486 0x4863a88a090e92 0x80405382690e81)) (q (w 0x7ec20b80c1055a 0x1d243a881210bb6 0x6dc27085f50092 0x30412381728183) (w 0x30612185b70092 0xd9c34982c70cd9 0x20d422b881b1546 0x99c528818304a2)))))) (q (q (q (q (q (w 0xf34173803e8243 0x62c090874102f6 0x117446a85db08e6 0x1d245048753082e) (w 0x187406587450db2 0x32426582010b5e 0x6dc2658201048e 0x12412185b70182)) (q (w 0x3060ce81090992 0x7cc2eb86fd14c1 0xe7419240898112 0x224084c02b107a) (w 0xcd4357854e8243 0x1d3417980b3016a 0xda43e28135140a 0xdbc255813b02ee))) (q (q (w 0x187429086430bea 0x138430784110192 0x225402186c882ef 0x1e543ec833d0baa) (w 0x224090817b8e9a 0x133c10081770bb6 0x1baa090c7d70182 0x5de149869b043e)) (q (w 0x2332090c1210f49 0xfb41f88323017e 0x127c27d80d10742 0x32c0ee821514a2) (w 0x25c5a7852a81a3 0x2944133814a812f 0x2484352418383ba 0x1f1427085f504f2)))) (q (q (q (w 0x48404485db0446 0x2140ab40898182 0x1abc0ec8001016a 0x121c0b282790b56) (w 0x32430e82430b6e 0x5ec2ed87c5010b 0x133c10080890e9a 0x2260608121012e)) (q (w 0x176c07e837b09a9 0x1e8453980850436 0x80404b80890e86 0x48412184cf0b4e) (w 0x131c26680c10196 0x25341e385628113 0x189428d8451017e 0x175a04bc1dd042a))) (q (q (w 0x225458880fd9546 0x48439f84288243 0x183c09d83c7107a 0x25c2ed88cd09c2) (w 0x119406584e10c1e 0x30404483011112 0xf1c41e84a8812f 0x183c08485db0276)) (q (w 0xc0404b846509c2 0x45a04bc0c10112 0x804084c67700c6 0x119404b85f309fa) (w 0x1ba04bc0890182 0x146c15e8aa3017e 0x77410a81830c4a 0x10a208bc4e10c1e))))) (q (q (q (q (w 0xc3c2eb41218eb2 0x48444a8aa317ea 0x222408b85db0276 0x25c06584e10c1e) (w 0x93208bc0c10112 0x77410a862508a2 0x48606581e5078a 0x6e43a688070401)) (q (w 0x90c2d3895700c2 0x1f6415386c882f7 0x1240bd822305b2 0x25c06081170242) (w 0x2a9447341178112 0x1e5410582b30fce 0x183c06e85db0fb2 0x48602484e10c06))) (q (q (w 0x88c0568a350321 0x225421482e306ce 0x1b22056c2210086 0x1e540bdc7d90462) (w 0x15f427086030e9a 0x60e290864f0486 0x88c3168b311129 0x60c11080ad0bb6)) (q (w 0x48402484e10c1e 0x25e04b8089022e 0x4a42be80e30c61 0xc3c03582430d7e) (w 0x1d0c4448aa31066 0x25e04b87a4815b 0x80408bc16504a5 0x87c2658a8f16d6)))) (q (q (q (w 0xc2429a41218392 0x17d40908ad5141e 0x7742ed888909c2 0x18942d780490196) (w 0x19e446641838992 0x4842d7819a8317 0xf1c0c541918992 0x4840c88ad503ee)) (q (w 0x13242d780490306 0xfdc10f873e8307 0x3e409380a701a6 0x9fc13580cb0392) (w 0x184241418b8bb6 0x6460e4895716d6 0x64411181cd015d 0x132c08c820105a6))) (q (q (w 0x1b2c30785db0316 0x132427d862509c2 0x6dc0c180491112 0x6460608089012e) (w 0x16c265800d00e5 0x10c2d98819043e 0x278440c40438392 0x7342d9405b9036)) (q (w 0xd9c2cc805b00e7 0x183c02188fb03ee 0x82c5f0404389c2 0x72410f873f0e02) (w 0x6dc270860f00e6 0x10e0db81830086 0x93c12981650491 0x10c26484cb0402)))))))) (q (q (q (q (q (q (q (w 0x22402480970322 0x2142ed405b8182 0x32c02d873480e7 0x2cf2044c4c7010b) (w 0xb1a04bc0cb05f6 0x734348866b06fa 0x16bc0e48739147a 0x32c02d872b033e)) (q (w 0x77c5b886a68323 0x1441298143055e 0x1cc447c820102e2 0x32c39684c90996) (w 0x84447980c90c72 0x1c840c8873b010a 0x32c02d80890092 0x7340378324810b))) (q (q (w 0x724270860f147a 0x67c065872b0b5e 0x46416984ec80df 0x132427d818b0c4a) (w 0x67c395802d1112 0x1384307808500de 0x216065805b0112 0x21439480970679)) (q (w 0x1bc39d819f0e56 0x1db402dc0cb00b6 0xb0c07c824c80df 0x2142bf8042810b) (w 0x1bc06084c70306 0x98c00782610ebe 0x3ca021c05b04b2 0x1994362806302ca)))) (q (q (q (w 0x1994118867480df 0xcfc16340858d0e 0x157a044c6890cca 0x10040448bf107ba) (w 0x25e0bf81728113 0x226270860f0111 0x1d3447a816516d5 0x90c2db84cf0402)) (q (w 0x10c2060c59f043e 0x13e0c083e5009e 0xd8207cc3fb0649 0x11ac05382d50536) (w 0x3c4311897d15e6 0x1db400c874d02de 0x13e02782430b6e 0x141c2a984970249))) (q (q (w 0x50e0c083e50862 0x59447a8a43141d 0x17d412e83110196 0x5c612185b709c2) (w 0x1f240c1c37309c5 0x8040a181710d42 0x30402785db099e 0x1ec1c5816a809f)) (q (w 0xac26785d10862 0x30602780cb01a2 0x24fc19d81d70779 0x7c41ea82711702) (w 0x15d41d18105155e 0x6041f2856b0862 0xd3c10740d18196 0x118c01785030356))))) (q (q (q (q (w 0x87c21883c70952 0x90c2db84e10c06 0x10dc5f188d4805f 0xe5c1df84b7094e) (w 0xbc1cd839507aa 0x1d340b2806f075e 0x176c267820102a6 0x187412185a709fe)) (q (w 0x30406887d70192 0xbe3e2804f0236 0x10c02780cb0ba2 0x19e03381b4820b) (w 0x1abc0ec80b10002 0x112c21c87510d52 0x8040b2845f0b56 0x17d42db861d099e))) (q (q (w 0x121c27082430192 0x4143e281438bb6 0x306021804f0182 0x16dc1238b7b11e9) (w 0x13e41cb41058486 0x3c20b8c0f1029a 0x10543e140f18a1e 0x3c20c5c79108f6)) (q (w 0x4143a640f182e2 0xf1c412859482e3 0x1da40e182250566 0x97c130873d0eb6) (w 0x64407881108323 0x180c0a681710402 0x3ca078c0cb09c2 0x90c2d3825314fe)))) (q (q (q (w 0x30c30687c2833b 0x8043a6819d02ca 0x32c12185a704de 0x71c0ac84fe8187) (w 0x3c423288cd0186 0x30602180c10187 0x312078c56101c9 0x191c07240c58302)) (q (w 0x2ad41c4816f0862 0x236c11240e584ee 0x6de071836a82b3 0x133c100849d04ba) (w 0x176c0628159078e 0x3c42df822301ca 0x3c613280b8818b 0x2400780130ba2))) (q (q (w 0x32c12185b7018a 0x5660658110818b 0x3140728301029a 0x30602180c1018b) (w 0x107c22d83e70b49 0xe9c3aa84ea81cb 0x1f2c2b683091326 0x133c100816516de)) (q (w 0x32c3a681db11ea 0x32431c82430b6e 0xc1c18780a48373 0x9b42f48265125a) (w 0x59401886a11516 0x8043a681db11ea 0x176c0058161099e 0x2e12185b70372)))))) (q (q (q (q (q (w 0x24007801301e1 0x2e12185b70016 0x2052c2190a85 0x1abc2d581cf016a) (w 0x764052819906ce 0x121c267820102ca 0x187412185b70bb6 0x2c072874d0192)) (q (w 0x10c06080f18f8a 0x148c27d811882c3 0x58412d82630026 0x2e02180c10016) (w 0xc1a0b0c08f0d49 0x119c21a83630536 0x1e620dcc0bf0716 0x75e3a887df003a))) (q (q (w 0x11c01188a3094d 0x249403486070a2a 0x194c05f800300f6 0x54c32980bf02d6) (w 0x8e22284cf018e 0x1f2442e830d0f95 0x22c3a640478e92 0x11c034c4cf0402)) (q (w 0x90c2db80230bb6 0x5aa011c0c90c72 0xac26780810836 0x17543ec40818046) (w 0x29420287950d92 0x1f14100874d0046 0x304005808b899e 0x1940da40bf8086)))) (q (q (q (w 0xb042e0809d0b0a 0xea406c816304ea 0xa4c189830b0a16 0x83c05880310562) (w 0x1f2c10986a1141e 0x50c3d687c90f22 0x8043a680bf06d2 0x8c04085db099e)) (q (w 0x162c2fa85b70c3a 0x32c27082430192 0x2e060800b0086 0x59c25381a30989) (w 0x3c009825704c2 0x2c032c25b0012 0x94c3e6400b8182 0x354113408182ca))) (q (q (w 0x2fe0b2819c813b 0x27604e82010e9a 0x16d2063c26d0f8a 0x18940ee874d03b6) (w 0x35606580c90c72 0x176c06cc4390fad 0x31c27085f501aa 0x15c28a8a0c818f)) (q (w 0x6e41c5881b00f6 0x8c459386c881ab 0x1d343ca87d90bae 0x54e3e680198032) (w 0x15f427086031512 0x59e290864f0486 0x59c10080810e99 0x10d2040c7c5018e))))) (q (q (q (q (w 0xd9c0b3c467060e 0x239436481d7076a 0x138430181c300f2 0x148432782430afa) (w 0x31c0b8820102b2 0x25840a940798102 0x90c2be84e10c06 0x54e06385210c9e)) (q (w 0x1ec0a980bf0401 0x31c03c802b0e9a 0x20406c40798f8a 0x13842fa80790bb6) (w 0x10c005876d00f3 0x80c336400b8182 0x8040b288f50103 0x81c12185b7099e))) (q (q (w 0x59424c81aa818f 0x39426785db0402 0x90c2db80cb018e 0x7b2063c7c50446) (w 0x10c206cc2010162 0x3961c48ab50c8e 0x1a612185b700d1 0x8840a9c1c70951)) (q (w 0x68e2d4802b02e3 0x1cc0dcc3890695 0x133c10081a30102 0xaa2034c0c700d2) (w 0x3942ed849d01c6 0x7436285450446 0x15f42708603099e 0x1d24290864f0486)))) (q (q (q (w 0x1a43e580c70f22 0x176c06c867c803b 0x6e40d184cf0d42 0x1d243d6801d0446) (w 0x7603280c700d2 0x10cc1c9832f0249 0x13cc2ec40658862 0x394032847707c6)) (q (w 0x2e940944065840e 0x14e4218816d024e 0x222427d85350232 0x189406581dd09a6) (w 0x19600e822300ca 0x594129822100d9 0x743a681c30402 0x6fc178817880d3))) (q (q (w 0x1e4a036c22107fa 0x1ce3e986c708a6 0x1a406580e50221 0x1b2040c01d00ca) (w 0x2754299406d84f2 0x1c400c40c78252 0x80403687cd018e 0x2040dc85db017e)) (q (w 0x180c03482230e9a 0x193c121857d09c2 0x1f14032801d0a42 0x304005876d0033) (w 0x2c4349400b8086 0x1963a581cf0242 0x45c054808f0d45 0x80412185b700ca))))))) (q (q (q (q (q (q (w 0x131c00540658996 0x4ac05381aa80d3 0xb442f78061034e 0x169c0e28201039a) (w 0x1b606582430b6e 0x1d2c20a89b10905 0x1a403640818e82 0x2043a4400b8016)) (q (w 0x10bc185850c80d3 0x91423181d30b96 0x1b1c3c98073087e 0x45c08285ab0fa6) (w 0x193c30e80690316 0x180c10085db0afa 0x150412185210192 0xf1c45984e10996))) (q (q (w 0x131c29e85b10106 0x1d42034c5af0a52 0x1ce2ed8ba903f2 0x64a038c0710401) (w 0x6ec1004081834a 0x2fe0df82008153 0x802060c1a51259 0x2a8410040d99512)) (q (w 0x4465948200820b 0x802092c59b0401 0x2e24100416d90ea 0x62e0d28a3682f3) (w 0x5aa0c9cb830401 0x6940d4416b834a 0x69e10682008347 0x8020d2c1a50939)))) (q (q (q (w 0x6c410041a983fa 0x6c610e82008357 0x80207fc0ff0401 0x7041004185830a) (w 0x6fe54382008377 0x80207ac0f50401 0x64410041c1965e 0x70e13782008323)) (q (w 0x11a07dc01101f5 0x175a023c8f502ca 0x71c1ce41c59622 0x90c2db816083af) (w 0x5840eb80a482c3 0x2e43e2804301f6 0x405a8066814b 0x187435785ab0892))) (q (q (w 0x16dc0b281d90192 0x90c2db80470486 0x292000c0c90c72 0xa2c4184047898e) (w 0x61c4508b850dce 0x22ec1258b6480cf 0x3ec27085e3013a 0x139c06c85ce813b)) (q (w 0x222406f8895013a 0x70402381e702e6 0x3645b1409d8086 0x11940e140a596ca) (w 0x5cc04e801102b2 0x1e520acc0470086 0x37c3ec88950516 0x3ec04e81e70fae))))) (q (q (q (q (w 0x276021815902e6 0x70a0acc1c707d1 0x2760b9809d0442 0x19b20b0c17f05a1) (w 0x13842f18a1b022e 0x2740e6888282cb 0x5843a441d9808e 0x90407d80cb02ca)) (q (w 0x10c12185a703b2 0x11e0238049013a 0x4fc023409d899a 0x27e42a484b882c3) (w 0x16442cb8137087a 0xc453585930ae2 0x84447985b70a12 0x3ec121857d14ee))) (q (q (w 0xf3c20a413782fe 0x766588883482cb 0x20d202cc37100b1 0x29944ab830f009a) (w 0x75455181d883bb 0x19ca0eaca8b03ba 0x2ac053812701c6 0x6f20ecc0fb0e82)) (q (w 0x1d4403981d903aa 0x221412381fb0e86 0x4412182110b6e 0x10c0b0809d0092) (w 0x7740ea8ab680e7 0x63408c41bd8e86 0x44596873f1676 0x8644034119838e)))) (q (q (q (w 0x169c0de8119031b 0x12444481f10486 0x1194065804302c2 0x1cc04e80470992) (w 0x12a40ca88068233 0x90c2d3874d0022 0x12426484650232 0x1cc0218161013a)) (q (w 0x13243a64119808e 0x1840f44195808e 0x58412185a712ae 0x7560ca809d0086) (w 0x2a8c06b8b111811 0x4640ea80cb0ba2 0x1cc02388890992 0x169c0c6809d0086))) (q (q (w 0x65402384c90486 0x1e940b0809d0092 0x7120eec0470992 0x258a0e2cb8d170a) (w 0x81446641df8022 0x2b542b4828d0612 0x21440398011038a 0x46407d81dd0192)) (q (w 0xe1c09b41c58086 0x124c2268255131a 0x169c3eb89f900a2 0x84447982430afa) (w 0x13ec2a8405182fe 0x300c1a84137970a 0x14421b813715aa 0x116400881c5112a)))))) (q (q (q (q (q (w 0x14843058073008e 0x5740b1813d03ba 0x12408c819504a6 0x44c0b08043013a) (w 0x14602384c90f4a 0x1e5420a80ed0d91 0x1240ca8211110a 0x46402888a1013a)) (q (w 0x14602384c903ba 0xc0412388890379 0x16dc02384c90092 0x58404e80510486) (w 0x5644c340738086 0x169c0c68aa30446 0x2b408441138486 0x1d3444481130f56))) (q (q (w 0x132402481d500e6 0x58404e8051008e 0x88c2fb40738086 0x44180824703b2) (w 0x16dc02384c90092 0x14410888850486 0x1cc0218161013a 0x300c6148350815b)) (q (w 0x1e940a988950446 0x884056874d048e 0x11c26480490022 0x90c2db85210c16) (w 0x10c0b0809d00a2 0x2b541e8404380e6 0x1c9401c805a808f 0xbc021c0cb0086)))) (q (q (q (w 0x18405881b4805f 0x31c3d686a100a3 0x3ec3a6802f0286 0x4402780d10236) (w 0xbe05c80430016 0x13e01780f10085 0xbc027808b0085 0x283c058805280b7)) (q (w 0x43e482130d42 0x8c3a6805b0172 0x32c27085f5009e 0x3ec0088043090e) (w 0x1334263802f0016 0x1a4062801c8003 0x1db400084cd0086 0x10c0618001898e))) (q (q (w 0x1a8402880c6803b 0x1d243e1812101f2 0xd9c09a806502e6 0x190c00e84f509b6) (w 0x4402180010a42 0x642005c00b01f6 0x1d9c0c0811702e6 0x180c005873d0ed2)) (q (w 0x2e021800109c2 0x10c000806d00f1 0x5cc3b6400b8016 0x1cf43b48767022e) (w 0x4fc005c0010016 0x13bc4e78224803b 0x40a683e50b02 0x91c3e640238086))))) (q (q (q (q (w 0x412185b7003a 0x2ffc403402f8e9a 0x65c0e98572809f 0x186430d80ef0d4e) (w 0x19a4511844d087a 0x5743e6817f009e 0x13fc0ce813d02c6 0x23cc121857d0b4e)) (q (w 0x8c3a684590422 0x4005802f027e 0xbc23288cd0086 0x132400540238002) (w 0x91c00e40238046 0x4c39e87690a6a 0x16dc011825b04b2 0x8e06580010486))) (q (q (w 0x632028c0010f99 0x14412185a704da 0x10c005813f0e9a 0x184216805e80a7) (w 0x5a40cc84ef1546 0x5fc02988cd0182 0x169c04f813f00a2 0x10c000800b0486)) (q (w 0x288a029c02f0e9a 0x101409b804f086e 0x16e02180d502fe 0x11c421b8a230f29) (w 0x5fc588828513d6 0x56c02d88e501aa 0xbc00e805104a6 0x169c479800b0e9a)))) (q (q (q (w 0x8c02182110486 0x5ec027405f80a6 0x1484327805b00be 0x15f42d384e10c06) (w 0x8c10888f30486 0x740288053005e 0x12b4561404f8e9a 0x29dc3ca86691446)) (q (w 0x13041b381350fb2 0x90c2be85210c86 0x5ac0bf821111e6 0x16e129815d027a) (w 0x31c042802b00f5 0x16c403806100c6 0x14c00e8051009e 0x1484327874d005e))) (q (q (w 0x15f42d384e10c06 0x2c22c80430486 0xac1eb401d8046 0x2c264801c8047) (w 0x74264876c803b 0xc4351400b8016 0x16dc3a681db0476 0xc040728243007a)) (q (w 0x42df80c50446 0x7600580430196 0x159c07181a5027d 0x672017c22301ca) (w 0x28c0d280e304fa 0x1b1c122802f027e 0x6400087b10fa6 0x88c04f874d003a))))))))) (q (q (q (q (q (q (q (q (w 0xbe021800b040e 0x4fc12185a70319 0x64103802f0063 0x1d34021800b003a) (w 0x90c2db8246805f 0x31c0308114809f 0x4fc02782230372 0x2c00e80190a8a)) (q (w 0x144017874d0086 0x643a680510062 0x660058043003a 0x10c00c84c900d1) (w 0x663b6800b8016 0x13243b3811702e5 0x2c39e87690032 0x32c39a80018002))) (q (q (w 0x1ca200cc4c70017 0xcb439d814d1282 0x1acc0468431078e 0x76065873300ba) (w 0x1a9c36f819703c1 0x57c07684b1140a 0x1ca41b3886504a6 0x13d426d8173007a)) (q (w 0x1c9439687210772 0x1ccc021805d0d66 0x90c2be84e10bea 0x692017c0010196) (w 0x38c050802d039a 0x5cc1188a470e52 0x74005802f0e76 0x90c32786030afa)))) (q (q (q (w 0x64399852109c2 0x1acc39287210e72 0x4398804300ba 0x25c150401d8196) (w 0x2c2d780830e76 0x1c8400e80190e66 0x402e86b30e4a 0x2a000c0430196)) (q (w 0x6da000c0010992 0x58c0d7400b878e 0x8642ff4019816a 0xbe188822c803b) (w 0x153200ec01d0f29 0x1bfc1fb40319552 0x191413c82128087 0x1c5c350404f8a2e))) (q (q (w 0x211427040518d32 0xc601884f680a7 0x202dc1010001 0x624000405d847a) (w 0x1961db800080bf 0x2034c10f0001 0x41c000406d8216 0x1e607b800080e7)) (q (w 0x2041c1030001 0x8fc00040858472 0x2360f780008117 0x204bc86b0001) (w 0x21cc000409d902a 0x2864a88000813f 0x2051c9ab0001 0x144400040ad821a))))) (q (q (q (q (w 0x30e14780008183 0x2062c8a90001 0x5b400040c79336 0x3b6091800081a3) (w 0x2077c2dd0001 0x159400040f183c6 0x3e60c7800081ef 0x2080c8cf0001)) (q (w 0x27d4000410393e6 0x4262108000820f 0x2085c18b0001 0x2794000410d8876) (w 0x44e4a78000821f 0x208ac2e90001 0x1b4c00041178da2 0x46e11b80008233))) (q (q (w 0x2090c1b30001 0x2a1400041238346 0x4f60d48000826f 0x20a1c1ab0001) (w 0x3fc000414d8362 0x54e0c2800081ff 0x20adc86f0001 0x3d4000415d8556)) (q (w 0x33e067800081eb 0x1aca000c1a10001 0x57e39c873b080e 0x586227844d08d1) (w 0x1784054c0a914b9 0x3fc03682c300ba 0x3720b1c14d0172 0x182c01e815302e6)))) (q (q (q (w 0x5a60a680dd8a42 0x9e403f83110411 0x1e843c587a300ff 0x214431c81690e56) (w 0x58c05c803d0192 0x1e45b14169829a 0x36404b80d1024e 0x14c2b480a70222)) (q (w 0x53401e803900b2 0x1cdc20e802e80a7 0x1d401e815300a6 0x58c0a680b902d2) (w 0x1e8403f878a805f 0x3244288639005e 0x2e40b480750072 0xbe0a6803d02c6))) (q (q (w 0xdbc56a819301e9 0x35a029c06d029a 0x29c0ad80d100e2 0x1284194805307ee) (w 0x53401e849102a6 0xbc03680b90c4a 0x16c18b405383ce 0x41411a8833029e)) (q (w 0x4a402cc88900e2 0x2e402981c102f2 0x2dc09e405380da 0x53402980dc80b7) (w 0x19c5b2407f83ce 0x1940b980a3112a 0x4a409281a700e2 0xbc0a6803d02f2)))))) (q (q (q (q (q (w 0xbe03f815300a6 0x38c076853b013d 0x3640b9804680cf 0x13843018ae500ce) (w 0x1e445080e3029a 0x14c01780b900ea 0x5da017c07f02a6 0x1ea427082790bea)) (q (w 0x1fc01c802f0f42 0xbe065814d007a 0x1e043bb81650d75 0x4f405482c280a7) (w 0x2e4036805d01fe 0x55c03b83f680bb 0x56c18480a7007a 0xc03881930586))) (q (q (w 0x1b40a680b900ba 0xdc404a400383ce 0x14402d808a80bb 0x3fc09380a71496) (w 0xc02e84e10bea 0x16e0a1814d007a 0x2252028c05d00a1 0x5cc018862d02f2)) (q (w 0x64c09680a700a2 0x182c2fa800500e2 0x189429084e100b6 0x53401e802f0172) (w 0x271c46940058006 0x1cc03c80e3013e 0x2ec028405b8106 0x17d403bc1bf014e)))) (q (q (q (w 0x14270860300b6 0x1fe0a6803d0006 0xbec34c8b110ce9 0x225458882d8812b) (w 0x228403282e303ee 0x1fc0b980310aa2 0x53401780b90c4a 0x20c03980790006)) (q (w 0x72c01d4003800a 0x2d405880b30522 0x122c11685e30c06 0x1e8c270857b02ae) (w 0x1cac05c8311055a 0x9e43c586e90f3a 0xc0f340058f42 0x4a405c80588007))) (q (q (w 0xc03681c102f2 0x29c11180508063 0x14a401e8005024e 0xee0a684e10bea) (w 0x180c01d807700b5 0x14a400284e10bea 0x2fba002c14d007a 0x154403280d90376)) (q (w 0x29405c86250182 0xc0188005029a 0x20c0398079005e 0x14ec03a40058186) (w 0x1afc3c587ab0172 0x30c0718079000a 0x32c00181530062 0x46c10f83da8007))))) (q (q (q (q (w 0x29c0d3804f017e 0x10c4005814d024e 0x19c0418614800b 0x29c58d8127037e) (w 0x141b383531306 0x54c07f87950622 0x2e427085f5007a 0x5cc0b18003029a)) (q (w 0x222403885d6800b 0x2e403681c10252 0x4f4045400b82e6 0x1c45918065012e) (w 0x3fc09480ef11ca 0xc0bc814d02a6 0x160b9800b000a 0x173c20a897507d5))) (q (q (w 0xc06c809f0c2a 0x1cc071814d007a 0x37c591402f8106 0xc60a6815311ca) (w 0x1a3455380db0b9d 0x180c01780308077 0x2e4005800309c2 0xe0b9800500f2)) (q (w 0xc11081730385 0x1caa001c13f0196 0x2fd409d400582be 0x24c0ff81f48017) (w 0x2d24355402f8246 0x1c22018c79b0fbe 0x13e0948127004a 0xb42028c2830029)))) (q (q (q (w 0x1ac094405982ea 0x20c036805080b7 0xdc404a4051819a 0xc6c0f5805306d6) (w 0x1384307860302aa 0xb8c16f821a80a7 0x225412185a71142 0x5240a3808480e3)) (q (w 0x1d6061808300e6 0x1de3ca83cf05c5 0x19dc539806301e5 0x225439a806f00ee) (w 0x90c2d38079098e 0x30c028806d0006 0x1be03a89e30196 0xbe065802f1105))) (q (q (w 0x5413982fb0599 0xbc450815505c6 0x14406689e300de 0x1e407180cb0006) (w 0x1d4061806d0106 0xdac171878a802b 0x72429f402f912a 0x1a62017cb11005e)) (q (w 0x1461b5878b00ba 0xbc02884cd00a5 0x54090803d1142 0x38c036807900ea) (w 0x19d200ac0cb0186 0x3ec1b586bd0266 0x4c45888698805f 0x27c3c586bd005e))))))) (q (q (q (q (q (q (w 0x1b403c88a106d6 0x3ec09080c301c6 0x1e6200ac0150022 0xbe39486990306) (w 0x1cc30a80671061 0x3940b540518106 0xc090816f0772 0x168407b4053802a)) (q (w 0x3da02ec0cb0442 0x20c039814702a2 0xc2037c0cb0186 0xbc2fa8603053e) (w 0x29c18286c909c2 0x278c095803d1746 0x32c071806f00d6 0x1b400a805311ca))) (q (q (w 0xc602e80c300f2 0x30c04180730095 0x2c8a025c05d0196 0x260a03ac06d0ede) (w 0xd9c00f80ab08fa 0xdac0a083c70862 0xc5401783111056 0x3242fa86030c72)) (q (w 0xcc4065803d09c2 0x1d2017c63504e2 0x2394018804b098e 0x1e4036801500a6) (w 0xba018c05d0186 0x1e400a88e501c6 0xc4028801700ba 0x1dbc061806d00a6)))) (q (q (q (w 0x1b4029803100a2 0xee406a40178186 0xbe00b80150242 0x1bc29f805f01ed) (w 0xc600b821f0196 0x27ac2a184710f89 0x1ab400f853f0392 0x1840148021004e)) (q (w 0x14405d812b0446 0x87c017803107de 0x5400180cb002e 0x8d406740158186) (w 0x3141f980c7019a 0x4a200bc06d042a 0x1b42238715009a 0xa1c0538034803f))) (q (q (w 0x42c25e81d10846 0x72426185590aae 0x49a010c0150006 0xf02013c05b01a6) (w 0x1e52014c015028a 0xb643d287d90416 0xc6177808e805f 0x1b4089808d03bd)) (q (w 0x854424822a806b 0x402025c01502fa 0xe7c20581370846 0x127c15d84a3017a) (w 0xd5c13c86b0809b 0x182c2f684990132 0x16c44a847f0636 0x177407c8137028e))))) (q (q (q (q (w 0x43c05683c70612 0xc036804d0206 0x48400a84c701de 0x66a026c0cb007a) (w 0x6e2029c015002e 0x131c0ae405b802e 0x884254405d802a 0x1340b8807080bf)) (q (w 0x1334263805d0242 0x5407780cb0006 0x158c0008070809b 0x148430588a10196) (w 0x5c02984c7099a 0x13400a80ef0006 0x1a6c01887a08003 0x32c021803c8063))) (q (q (w 0x10e018812f00da 0x48401e8ad5099a 0x32c001804d0002 0x1b4025400181de) (w 0x1364c680e88097 0x14e00a84c902b9 0x484057815901f9 0x22243d280cb007a)) (q (w 0x402984c901de 0x13240298121005e 0xfe428f88ca805f 0x5400f405d89be) (w 0xddc0738318803f 0x19d4331822d0a76 0x58414882fb05e6 0x209c0e6804d162e)))) (q (q (q (w 0x12410b82e303ee 0x17400f88a1069a 0x5444180ef0c4a 0x1360008003005e) (w 0x140405381d10089 0x8b40718309023e 0x32c026878b02aa 0x7c45080030092)) (q (w 0x4017862500ba 0x120a022c01501de 0x2bc33b87a100c6 0x14400680f0809b) (w 0xc0268159038e 0x1894060804901de 0xf409080150002 0xbe01780cb008a))) (q (q (w 0x6b2022c01502b9 0x734044404d94e6 0x841ef81d1009a 0x114086801f0056) (w 0x3242bb80ef0196 0xbc02986250006 0x1a6a000c0150002 0x182c3eb800b0136)) (q (w 0x5407784c90a42 0x2b54065803d0242 0x2b54021802f0002 0xbc0008121007a) (w 0x607780cb0006 0x1684005c4d70109 0x131c02d803d0932 0x6e2010c0150196)))))) (q (q (q (q (q (w 0x3c2017c0150096 0x49c0948a6f004a 0x1a62012c0cb002a 0x10e35586890a76) (w 0x541c4801b1569 0x2c402186a28037 0x38c03685a10016 0x6c090803d004a)) (q (w 0x2e07780cb0042 0x5aa00dc06d0051 0x6c010c02b00f6 0x2c00a80030992) (w 0x131c00b80208037 0x5e00580150006 0xc441801f0045 0x5e00d8017002a))) (q (q (w 0x71c04081190951 0x1cc03688e51646 0xc26484cd004a 0x6e090801501de) (w 0x1f415b88bb0f59 0x8cc0308027023a 0x49c09481a514de 0x7e17880cb007a)) (q (w 0x1ac09580a70949 0x6c00180cb1646 0x462013c00b002e 0x5400188cd00b2) (w 0xec01383050196 0x209c00f80730106 0x32410b85770af2 0x6c065803d0006)))) (q (q (q (w 0x239413883311746 0x18d409080ef020e 0x4005c00b002e 0x5e06582988003) (w 0x6e065800115d9 0x171a00fc0cb1605 0x30400f866b0566 0xb439483cf0006)) (q (w 0x5407786b30e56 0xcc39c40278196 0x6c0248625004e 0xb439483cf002e) (w 0x5407786b30d22 0x5e00080cb0e56 0xf439d8371054d 0x1a4439580170242))) (q (q (w 0x32c07780010d66 0xb40178020802f 0x5400b84c90006 0x1ca200dc0010196) (w 0x1cec071806d0a76 0x1ccc00d8121004a 0x3bc00086b3099a 0x8c39a401b8196)) (q (w 0x5c00a8001005a 0xacc24640218196 0x18c03684250e52 0x88400f866b034a) (w 0xf400d87310006 0x7e00080cb0042 0x209c05389d905d9 0x2e8c10b81cf05e2))))) (q (q (q (q (w 0xf413c812111ca 0x7c08380cb1522 0x4398801701de 0x600d80cb0042) (w 0x23404880a10a01 0x5e03681df024e 0x131c0b88b6508fd 0x3bc07d80110006)) (q (w 0x540658001002e 0x2284023401b899a 0x4409087a50022 0x32c000801701de) (w 0x2c263801b002a 0x5e06580010072 0x406580150069 0x10c1b883d08037))) (q (q (w 0x12408a80e302aa 0x5407784c91142 0x5c00d80110242 0x38200bc00101f6) (w 0xc42b480b10262 0x484001817115aa 0x32c01c80fb0022 0x3bc1ad80170036)) (q (w 0xe40058001002a 0x1542000c0cb0002 0x1cc03680650296 0x20f404e400b802a) (w 0x54083802b0002 0x45c00640178242 0x4da00dc01500d2 0x25c00a814700ca)))) (q (q (q (w 0x403681270176 0x8600a8170803f 0x1e92011c1d70001 0x5c08388a105c6) (w 0x8e011889501de 0x84005892501ad 0x404b80151622 0x178c00e40118022)) (q (w 0x225400184cd09c2 0x5c01181070022 0x9611180008043 0x11fc01281870fad) (w 0x228400888950042 0xc01180fb020e 0x4607780170196 0x3c200dc01b003d))) (q (q (w 0xbf4084804900ce 0x72400a8b11098e 0x1c2200fc0010022 0x2064039810d000e) (w 0x72400a80031036 0x5402f40218002 0x168c0ba81188047 0x19dc3d08b6100c6)) (q (w 0x13843078005081e 0xf400180ef002e 0x8c00a84c90196 0x72400d801f0042) (w 0x87c00040058022 0x5c18b8b60802f 0x440e4801f000a 0x15c254400581de)))))))) (q (q (q (q (q (w 0x4002821f038e 0x1a04008c107002a 0x1054075822c802f 0x1b243e682f907a6) (w 0x1be43ca87d9003a 0x74400b819f0032 0x178c01e84cd0742 0x90c2db84e10c06)) (q (w 0x25c50c821f0a4e 0x3243f48367026a 0xb1411180cb0006 0x484472816707aa) (w 0x3bc08380110836 0x660028001002a 0xd540208475006d 0x2f8c213845f0b46))) (q (q (w 0x17d42f1811d0f8a 0xd9c09a861d09c2 0xf5416280c90fd2 0x3bc09088e502ce) (w 0x90c2d381070272 0x5420d803d0fae 0x4411180190196 0x660018001000a)) (q (w 0x5e00b80630005 0x32c00b80190e69 0x1c005804e802f 0xc00b81c9001a) (w 0x4420d8097043e 0x60008015000a 0x96400040038012 0x1e0078000800b)))) (q (q (q (w 0x2004c0130001 0x1b74000400b84ae 0x3e3b08000801b 0x1c00480030bad) (w 0x8bc04381f68023 0x1d9c4e3803f045a 0x3ec3ab84c900aa 0x14dc17982f70c06)) (q (w 0x13842f18649114a 0x1da4087875b0566 0x3c3af8011098e 0x240018007001a) (w 0x3600580050002 0x3e21284c90ecd 0x43c3ad82b3001a 0x1400884c70ed2))) (q (q (w 0x1052006c00b0002 0x4a40718079138e 0x43c3ad800d00c2 0x131c3b484e10c06) (w 0x2400180070022 0x3600580050002 0x1c6c26485430ecd 0x2400380010022)) (q (w 0x3c3ab40138006 0x43c3ad82b30026 0x400884c70ed2 0x25aa007c00b000a) (w 0x1b941148129078e 0x180c006800f00c2 0x43c3ad82b309c2 0x1c00884c70ed2))))) (w 0x1400080090006 0x881730016 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h39 h55 h56 h59 h61 h79 h80 h94 h95 h96 h111 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s2577046 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1323 82),Z2376,Z3738⟩,⟨(R u1 Z420 1),Z1780,Z2690,(R Z3914 u56 56)⟩,⟨Z654,Z2054,(R (R Z2964 u123 123) u125 125),Z4016⟩,⟨Z1039,Z2250,Z3368,Z4119⟩⟩,⟨⟨(R u65 Z115 65),(R u96 (R u92 Z1433 92) 96),Z2453,Z3791⟩,⟨Z498,(R u98 Z1829 98),(R u119 Z2739 119),Z3934⟩,⟨(R u79 Z761 79),Z2096,Z3013,Z4034⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2270,Z3539,Z4135⟩⟩,⟨⟨(R u1 Z213 1),Z1507,Z2525,Z3854⟩,⟨Z547,(R Z1900 u103 103),Z2799,Z3953⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2154 98),Z3188,Z4055⟩,⟨(R u88 Z1211 88),(R (R Z2325 u111 111) u125 125),Z3595,Z4152⟩⟩,⟨⟨Z300,(R u98 Z1731 98),(R (R Z2620 u55 55) u59 59),Z3886⟩,⟨(R Z613 u80 80),Z1955,Z2912,Z3995⟩,⟨Z926,(R Z2220 u123 123),(R u63 Z3246 63),Z4089⟩,⟨Z1259,Z2356,Z3684,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1355,Z2380,Z3756⟩,⟨(R u1 Z426 1),Z1799,Z2710,Z3918⟩,⟨(R u79 Z659 79),Z2064,Z2977,Z4021⟩,⟨Z1058,Z2255,Z3432,Z4123⟩⟩,⟨⟨(R u65 Z127 65),Z1452,Z2459,Z3803⟩,⟨Z515,(R u98 Z1839 98),Z2753,Z3938⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2109,Z3071,Z4040⟩,⟨(R (R Z1151 u24 24) u55 55),Z2274,Z3553,Z4139⟩⟩,⟨⟨(R u65 Z231 65),(R u63 Z1568 63),(R u34 (R u18 Z2551 18) 34),Z3863⟩,⟨Z554,(R u34 Z1910 34),(R u127 (R u119 Z2837 119) 127),(R Z3957 u56 56)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2161 98),Z3197,Z4059⟩,⟨(R u96 (R u88 Z1223 88) 96),Z2330,Z3632,Z4156⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1737 98),(R u119 Z2632 119),Z3900⟩,⟨Z626,(R (R u39 Z1979 39) u55 55),(R (R Z2934 u59 59) u61 61),Z3999⟩,⟨Z937,Z2224,(R u63 Z3270 63),Z4094⟩,⟨Z1268,Z2361,Z3703,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1367 u59 59),(R u63 (R u39 Z2390 39) 63),Z3763⟩,⟨(R u65 Z447 65),(R u34 Z1810 34),(R (R Z2724 u55 55) u61 61),Z3923⟩,⟨Z669,Z2076,Z2992,Z4026⟩,⟨Z1070,Z2259,Z3471,Z4127⟩⟩,⟨⟨Z146,(R Z1471 u61 61),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3823⟩,⟨Z522,(R u39 Z1855 39),(R Z2779 u56 56),Z3943⟩,⟨Z790,Z2117,(R (R Z3093 u28 28) u59 59),Z4044⟩,⟨(R u88 Z1158 88),(R Z2299 u61 61),Z3575,Z4143⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨Z558,(R u98 Z1932 98),(R u127 (R u119 Z2850 119) 127),Z3981⟩,⟨(R u82 Z903 82),(R Z2191 u59 59),Z3220,Z4063⟩,⟨Z1235,Z2336,Z3639,Z4160⟩⟩,⟨⟨(R u79 Z343 79),(R u98 (R Z1745 u66 66) 98),(R Z2644 u123 123),Z3905⟩,⟨Z638,Z2011,Z2947,Z4005⟩,⟨(R u18 Z974 18),Z2230,Z3327,Z4098⟩,⟨Z1282,Z2365,Z3719,Z1282⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 (R u92 Z1421 92) 96),Z2435,Z3773⟩,⟨Z460,Z1824,(R u119 Z2730 119),Z3930⟩,⟨(R Z719 u80 80),Z2088,Z2998,(R Z4030 u56 56)⟩,⟨(R u18 Z1093 18),Z2266,Z3495,Z4131⟩⟩,⟨⟨Z194,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2499,Z3837⟩,⟨Z542,Z1877,Z2788,Z3948⟩,⟨(R (R Z801 u15 15) u32 32),(R u34 Z2134 34),(R u92 Z3113 92),Z4048⟩,⟨(R u119 (R u88 Z1165 88) 119),Z2309,Z3589,Z4147⟩⟩,⟨⟨Z288,(R u98 (R u65 Z1694 65) 98),Z2594,Z3882⟩,⟨(R Z588 u28 28),(R u98 Z1943 98),(R u119 Z2891 119),Z3985⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),Z2200,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4083⟩,⟨Z1247,Z2343,Z3665,(R Z4164 u56 56)⟩⟩,⟨⟨(R u88 Z389 88),(R u39 Z1763 39),(R Z2670 u56 56),Z3910⟩,⟨(R u79 Z648 79),(R u39 Z2018 39),(R (R Z2960 u123 123) u125 125),(R Z4009 u56 56)⟩,⟨Z1027,Z2240,Z3335,Z4115⟩,⟨Z1288,Z2370,Z3725,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u92 (R u82 Z1328 82) 92),Z2377,Z3739⟩,⟨(R u1 Z421 1),Z1792,(R Z2696 u84 84),Z3915⟩,⟨(R u79 Z656 79),Z2055,Z2965,Z4017⟩,⟨Z1043,Z2252,Z3380,(R Z4120 u56 56)⟩⟩,⟨⟨(R u65 Z118 65),(R u96 (R u92 Z1439 92) 96),Z2456,Z3794⟩,⟨(R Z509 u66 66),(R u98 Z1836 98),(R u119 Z2742 119),Z3935⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2102,Z3015,Z4036⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2271,Z3540,Z4136⟩⟩,⟨⟨Z218,Z1509,Z2537,Z3858⟩,⟨Z548,(R Z1901 u103 103),Z2802,Z3954⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2157 98),Z3191,Z4056⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z2326 u111 111) u125 125),Z3596,Z4153⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1732 98),(R u119 Z2621 119),Z3895⟩,⟨Z618,(R u39 Z1959 39),Z2922,Z3996⟩,⟨Z934,(R (R Z2221 u111 111) u123 123),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4090⟩,⟨Z1260,Z2357,Z3686,Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1363 u28 28) u59 59),Z2381,Z3758⟩,⟨(R u65 Z437 65),(R u34 Z1800 34),Z2719,Z3920⟩,⟨(R u79 Z660 79),Z2065,Z2978,Z4023⟩,⟨Z1063,Z2256,Z3437,Z4124⟩⟩,⟨⟨(R u65 Z128 65),Z1464,Z2460,Z3806⟩,⟨Z516,(R u98 Z1840 98),Z2761,Z3939⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2112,Z3082,Z4041⟩,⟨(R (R Z1153 u24 24) u55 55),Z2275,Z3560,Z4140⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z1571 63),(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨(R u79 Z555 79),(R u34 Z1916 34),(R u127 (R u119 Z2841 119) 127),Z3958⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2163 98),(R Z3198 u61 61),Z4060⟩,⟨(R u88 Z1224 88),Z2331,Z3633,Z4157⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1739 98),(R u119 Z2633 119),Z3901⟩,⟨Z627,(R (R u39 Z1982 39) u55 55),(R (R Z2935 u59 59) u61 61),Z4000⟩,⟨Z963,Z2226,Z3317,(R Z4095 u56 56)⟩,⟨Z1274,Z2362,Z3706,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u92 Z1370 92),(R u63 Z2394 63),Z3764⟩,⟨(R u65 Z449 65),(R u34 Z1811 34),(R (R Z2726 u55 55) u61 61),Z3924⟩,⟨Z671,Z2077,Z2994,Z4027⟩,⟨Z1072,Z2261,Z3488,Z4128⟩⟩,⟨⟨Z159,(R Z1473 u61 61),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3830⟩,⟨Z528,(R u39 Z1866 39),Z2781,Z3944⟩,⟨Z792,(R u34 Z2119 34),(R (R Z3094 u28 28) u59 59),Z4045⟩,⟨(R u119 (R u88 Z1159 88) 119),(R Z2300 u61 61),Z3577,Z4144⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨Z562,(R u98 Z1936 98),(R u119 (R Z2855 u103 103) 119),Z3982⟩,⟨(R u82 Z910 82),(R Z2193 u59 59),(R (R Z3224 u125 125) u128 128),Z4064⟩,⟨Z1236,Z2339,Z3641,Z4161⟩⟩,⟨⟨(R Z349 u103 103),Z1746,Z2647,Z3907⟩,⟨(R u79 Z645 79),(R u39 Z2013 39),Z2948,Z4006⟩,⟨(R u18 Z986 18),Z2233,Z3328,Z4100⟩,⟨Z1283,Z2367,Z3721,Z1283⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 (R u92 Z1426 92) 96),Z2446,Z3774⟩,⟨Z472,(R u98 Z1826 98),Z2732,Z3931⟩,⟨(R (R Z720 u80 80) u94 94),Z2089,Z3003,Z4031⟩,⟨(R u18 Z1094 18),Z2267,Z3496,Z4132⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2511,Z3840⟩,⟨(R u79 Z543 79),Z1886,Z2789,Z3950⟩,⟨Z830,(R u98 Z2145 98),(R u92 Z3117 92),Z4049⟩,⟨(R u119 Z1171 119),Z2311,Z3591,Z4148⟩⟩,⟨⟨Z293,(R u98 (R u65 Z1695 65) 98),(R (R Z2615 u55 55) u59 59),Z3883⟩,⟨(R Z590 u28 28),(R u98 Z1944 98),(R u119 (R u88 Z2892 88) 119),Z3986⟩,⟨Z917,(R (R Z2217 u111 111) u123 123),(R (R Z3229 u94 94) u128 128),Z4084⟩,⟨Z1248,Z2344,Z3680,Z4165⟩⟩,⟨⟨(R Z401 u80 80),(R u39 Z1764 39),(R Z2673 u56 56),Z3911⟩,⟨Z650,(R u39 Z2020 39),(R (R Z2961 u123 123) u125 125),(R Z4010 u56 56)⟩,⟨Z1032,Z2241,Z3337,Z4116⟩,⟨(R u18 Z1293 18),Z2371,Z3733,(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u92 (R u82 Z1329 82) 92),Z2378,Z3741⟩,⟨(R u1 Z423 1),(R Z1794 u103 103),(R Z2699 u84 84),Z3916⟩,⟨(R u79 Z657 79),Z2057,Z2966,Z4018⟩,⟨Z1051,Z2253,Z3412,Z4121⟩⟩,⟨⟨(R u65 Z125 65),(R u92 (R Z1444 u84 84) 92),Z2457,Z3795⟩,⟨(R Z510 u66 66),(R u98 Z1837 98),Z2745,(R Z3936 u56 56)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2103,Z3016,Z4037⟩,⟨Z1129,Z2272,Z3542,(R Z4137 u56 56)⟩⟩,⟨⟨(R u65 Z221 65),Z1510,Z2538,Z3860⟩,⟨(R u79 Z550 79),Z1905,Z2805,Z3955⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2158 98),Z3194,Z4057⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z2328 u111 111) u125 125),Z3613,(R Z4154 u56 56)⟩⟩,⟨⟨(R u39 Z316 39),(R u98 Z1735 98),Z2623,Z3896⟩,⟨Z624,(R u39 Z1962 39),Z2932,Z3997⟩,⟨Z935,(R (R Z2222 u111 111) u123 123),(R u63 Z3265 63),Z4091⟩,⟨Z1262,Z2358,Z3688,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1364 u28 28) u59 59),(R u63 Z2385 63),Z3760⟩,⟨(R u65 Z443 65),(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),Z3921⟩,⟨Z663,Z2067,Z2989,Z4024⟩,⟨Z1064,Z2257,Z3439,Z4125⟩⟩,⟨⟨(R u65 Z129 65),(R Z1469 u61 61),Z2472,Z3813⟩,⟨Z520,Z1852,Z2762,Z3941⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2114,Z3085,Z4042⟩,⟨(R (R Z1154 u24 24) u55 55),Z2276,Z3572,Z4141⟩⟩,⟨⟨(R u65 Z233 65),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨(R u79 Z556 79),(R u34 Z1917 34),(R u127 (R u119 Z2843 119) 127),Z3959⟩,⟨(R u18 (R Z900 u2 2) 18),Z2170,(R Z3200 u61 61),(R Z4061 u56 56)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z2332,Z3635,(R Z4158 u56 56)⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1740 98),Z2636,Z3902⟩,⟨Z628,(R (R u39 Z1983 39) u55 55),(R (R Z2938 u59 59) u61 61),Z4003⟩,⟨(R Z964 u84 84),Z2227,Z3318,(R Z4096 u56 56)⟩,⟨Z1277,Z2363,Z3716,Z1277⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u92 Z1375 92),(R u63 (R u39 Z2396 39) 63),Z3765⟩,⟨(R u65 Z450 65),(R u34 Z1812 34),(R u119 Z2727 119),Z3927⟩,⟨Z704,Z2083,Z2995,Z4028⟩,⟨Z1076,Z2262,Z3489,(R Z4129 u56 56)⟩⟩,⟨⟨Z176,Z1490,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3833⟩,⟨Z532,(R u39 Z1867 39),Z2782,Z3945⟩,⟨Z795,(R u34 Z2122 34),(R (R Z3096 u28 28) u59 59),(R Z4046 u56 56)⟩,⟨(R u88 Z1161 88),(R Z2302 u61 61),Z3578,(R Z4145 u56 56)⟩⟩,⟨⟨(R Z273 u2 2),(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2586 82) 98),Z3880⟩,⟨Z565,(R u98 Z1937 98),(R u119 Z2888 119),Z3983⟩,⟨(R u82 Z912 82),(R Z2195 u59 59),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4081⟩,⟨Z1239,Z2341,Z3644,(R Z4162 u56 56)⟩⟩,⟨⟨Z353,(R u39 Z1751 39),Z2655,Z3908⟩,⟨(R u79 Z646 79),(R u39 Z2015 39),Z2958,Z4007⟩,⟨Z1023,Z2235,Z3331,Z4102⟩,⟨Z1285,Z2368,Z3722,Z1285⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 (R u92 Z1427 92) 96),Z2448,Z3787⟩,⟨(R Z484 u2 2),(R u98 Z1827 98),Z2733,Z3932⟩,⟨(R (R Z721 u80 80) u94 94),Z2091,Z3004,Z4032⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2268,Z3536,Z4133⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2512,Z3847⟩,⟨(R u79 Z544 79),Z1887,Z2793,Z3951⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2148 98),(R (R Z3118 u123 123) u128 128),Z4052⟩,⟨(R u119 Z1174 119),(R (R Z2323 u111 111) u125 125),Z3593,Z4149⟩⟩,⟨⟨(R Z296 u66 66),(R u34 (R Z1729 u2 2) 34),(R (R Z2616 u55 55) u59 59),Z3884⟩,⟨(R u92 Z601 92),(R u98 Z1948 98),(R u119 (R u88 Z2895 88) 119),Z3990⟩,⟨Z922,(R Z2218 u111 111),(R u63 Z3235 63),Z4085⟩,⟨Z1251,Z2345,Z3682,Z4166⟩⟩,⟨⟨Z406,(R u39 Z1765 39),Z2678,Z3912⟩,⟨Z652,Z2051,(R Z2962 u123 123),Z4012⟩,⟨Z1037,Z2242,Z3339,Z4117⟩,⟨(R u18 Z1297 18),Z2374,Z3735,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1341,Z2379,Z3745⟩,⟨(R u1 Z424 1),(R Z1795 u103 103),Z2700,Z3917⟩,⟨(R u79 Z658 79),(R Z2060 u103 103),Z2969,Z4020⟩,⟨Z1057,Z2254,Z3417,Z4122⟩⟩,⟨⟨(R u65 Z126 65),Z1447,Z2458,Z3799⟩,⟨Z512,(R u98 Z1838 98),(R Z2751 u125 125),Z3937⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2106,Z3017,Z4039⟩,⟨Z1141,Z2273,Z3543,Z4138⟩⟩,⟨⟨(R u65 Z225 65),(R u63 Z1566 63),Z2539,Z3861⟩,⟨(R u79 Z551 79),(R u34 Z1906 34),(R u127 (R u119 Z2834 119) 127),Z3956⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2160 98),Z3196,Z4058⟩,⟨(R u96 (R u88 Z1222 88) 96),Z2329,Z3620,Z4155⟩⟩,⟨⟨(R u39 Z319 39),(R u98 Z1736 98),(R u119 Z2626 119),Z3899⟩,⟨Z625,(R u39 Z1965 39),(R (R Z2933 u59 59) u61 61),Z3998⟩,⟨Z936,Z2223,(R u63 Z3267 63),Z4092⟩,⟨Z1265,Z2359,Z3697,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1366 u28 28) u59 59),(R u63 Z2388 63),Z3762⟩,⟨(R u65 Z446 65),(R u34 Z1803 34),(R (R Z2722 u55 55) u61 61),Z3922⟩,⟨Z664,Z2070,Z2990,Z4025⟩,⟨Z1069,Z2258,Z3469,Z4126⟩⟩,⟨⟨(R u65 Z130 65),(R Z1470 u61 61),(R (R Z2482 u111 111) u128 128),Z3816⟩,⟨Z521,(R u39 Z1854 39),Z2763,Z3942⟩,⟨Z788,Z2115,(R Z3092 u59 59),Z4043⟩,⟨(R Z1155 u55 55),(R Z2297 u61 61),Z3574,Z4142⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨(R u79 Z557 79),(R u34 Z1922 34),(R u127 (R u119 Z2847 119) 127),Z3960⟩,⟨(R u82 Z902 82),Z2174,(R Z3201 u61 61),Z4062⟩,⟨(R u88 (R Z1231 u84 84) 88),Z2333,Z3637,Z4159⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1742 98),(R u119 Z2639 119),Z3904⟩,⟨Z637,(R (R u39 Z1984 39) u55 55),Z2946,Z4004⟩,⟨(R Z966 u84 84),Z2229,Z3325,Z4097⟩,⟨Z1280,Z2364,Z3718,Z1280⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1393 u95 95) u123 123),(R u63 (R u39 Z2399 39) 63),Z3771⟩,⟨(R u65 Z452 65),(R u34 Z1815 34),(R u119 Z2729 119),Z3929⟩,⟨(R (R Z718 u80 80) u94 94),Z2086,Z2997,Z4029⟩,⟨(R u18 Z1083 18),Z2265,Z3491,Z4130⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1494 u94 94) u95 95),Z2488,Z3835⟩,⟨(R u79 Z539 79),(R u39 Z1868 39),Z2787,Z3947⟩,⟨(R (R Z798 u15 15) u32 32),(R u34 Z2128 34),(R u92 Z3112 92),Z4047⟩,⟨(R u119 (R u88 Z1162 88) 119),Z2307,Z3579,(R Z4146 u56 56)⟩⟩,⟨⟨Z281,(R u98 (R u65 Z1692 65) 98),(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨Z572,(R u98 Z1942 98),(R u119 (R u88 Z2889 88) 119),Z3984⟩,⟨(R u82 Z914 82),(R Z2196 u59 59),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4082⟩,⟨Z1242,Z2342,Z3652,(R Z4163 u56 56)⟩⟩,⟨⟨(R u88 Z382 88),(R u39 Z1752 39),Z2656,Z3909⟩,⟨(R u79 Z647 79),(R u39 Z2016 39),(R (R Z2959 u123 123) u125 125),Z4008⟩,⟨Z1025,Z2236,Z3333,Z4114⟩,⟨Z1286,Z2369,Z3724,Z1286⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 (R u92 Z1432 92) 96),Z2450,Z3789⟩,⟨Z491,(R u98 Z1828 98),(R u119 Z2738 119),Z3933⟩,⟨(R (R Z723 u80 80) u94 94),Z2093,Z3010,Z4033⟩,⟨(R u82 Z1109 82),Z2269,Z3538,Z4134⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1499 u95 95) u125 125),Z2513,Z3848⟩,⟨(R u79 Z545 79),Z1898,Z2794,Z3952⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2151 98),Z3177,Z4054⟩,⟨(R u96 (R u88 Z1210 88) 96),(R Z2324 u111 111),Z3594,Z4150⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1730 98),(R (R Z2619 u55 55) u59 59),Z3885⟩,⟨(R u92 Z607 92),(R u98 Z1949 98),(R u88 Z2901 88),Z3992⟩,⟨Z924,(R (R Z2219 u111 111) u123 123),(R u63 Z3236 63),Z4086⟩,⟨Z1254,Z2354,Z3683,Z4167⟩⟩,⟨⟨(R u1 Z417 1),Z1770,Z2681,Z3913⟩,⟨Z653,Z2052,(R Z2963 u125 125),Z4014⟩,⟨Z1038,Z2249,Z3341,Z4118⟩,⟨(R u92 (R u82 Z1316 82) 92),Z2375,Z3737,(R u92 (R u82 Z1316 82) 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
