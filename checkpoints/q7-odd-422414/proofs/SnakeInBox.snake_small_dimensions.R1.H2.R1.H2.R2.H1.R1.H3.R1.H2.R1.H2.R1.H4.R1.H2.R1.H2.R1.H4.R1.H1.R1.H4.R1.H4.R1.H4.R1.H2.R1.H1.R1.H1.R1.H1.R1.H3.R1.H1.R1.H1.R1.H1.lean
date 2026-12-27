import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2567623 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 63225610018867) (lf 136904298930391) (lf 3514795)) (node (lf 2214731791) (lf 136901614297257) (lf 6510338127) (lf 3162467)) (node (lf 102814874558611) (lf 118211393151111) (lf 130307900334251) (lf 133050571571216)) (node (lf 7046897705) (lf 63228026200147) (lf 68727597867061) (lf 131955220676686))) (node (node (lf 13356032135) (lf 133603213598867) (lf 51133398212635) (lf 3162419)) (node (lf 10403111059) (lf 102816351084699) (lf 194621209362531) (lf 3506539)) (node (lf 846763051944411276) (lf 1663051) (lf 139104396091565) (lf 102265050841116)) (node (lf 32438747488267) (lf 1089988771796639890) (lf 66528306077785) (lf 136354072559706))) (node (node (lf 10403045515) (lf 12416622741) (lf 53332555817037) (lf 3178821)) (node (lf 10268893319) (lf 139100906021045) (lf 15638257863) (lf 3277173)) (node (lf 53328528744465) (lf 1053962173398212746) (lf 1080992568866095278) (lf 113261912113206)) (node (lf 11879686315) (lf 48934106488855) (lf 14020102025498824900700) (lf 133057014022256))) (node (node (lf 43433863553039) (lf 101167352135846) (lf 121510733389981) (lf 3473751)) (node (lf 101715094462613) (lf 1630279) (lf 136905372803273) (lf 3441023)) (node (lf 100616656707719) (lf 13893198023) (lf 1666395641519685682) (lf 138550948364346)) (node (lf 96218744414351) (lf 48934106603545) (lf 8658067577) (lf 96218744414351)))) (node (node (node (lf 9799024774) (lf 63225878470707) (lf 136903762043033) (lf 3293473)) (node (lf 79724123619464) (lf 833265998702641304) (lf 1843297) (lf 3359079)) (node (lf 14698111123) (lf 1035945575462789254) (lf 1941613) (lf 100065759117336)) (node (lf 15637749927) (lf 63227757748243) (lf 139104933028083) (lf 119861129461846))) (node (node (lf 92919001391241) (lf 1089973376486105234) (lf 12765570287405265141786) (lf 3408183)) (node (lf 14161240211) (lf 103366643761306) (lf 16242229475) (lf 3342701)) (node (lf 8117414155484147122316) (lf 50033081278475) (lf 1135037413930401964) (lf 123155772080156)) (node (lf 102815948431499) (lf 7852466261) (lf 13872528070709319761976) (lf 131956428636256))) (node (node (lf 13624369291) (lf 1499191) (lf 68725718605853) (lf 3293509)) (node (lf 118207768879239) (lf 139100905971869) (lf 1044962122311188646) (lf 3375481)) (node (lf 1417385) (lf 761933) (lf 7584194609) (lf 126456051843126)) (node (lf 15906250925) (lf 12617996333166656798742) (lf 139104664527069) (lf 138555109113976))) (node (node (lf 9731956871) (lf 100617260679318) (lf 139103322218701) (lf 3391835)) (node (lf 972878684850667668) (lf 56630687948871) (lf 1117020816129196200) (lf 83572547584016)) (node (lf 127005875364007) (lf 113813011087502) (lf 133605898215603) (lf 1835104)) (node (lf 792729753094504590) (lf 66526426882073) (lf 8658034785) (lf 792729753094504590)))) (node (node (node (lf 4765048839) (lf 11289920815357093109778) (lf 136904298930377) (lf 3326245)) (node (lf 96766755176584) (lf 11584834534455804051498) (lf 15101296856) (lf 3506535)) (node (lf 120409073868947) (lf 729161) (lf 68726792478765) (lf 119856968712216)) (node (lf 12416524425) (lf 133605092925651) (lf 139104664576181) (lf 131955757547606))) (node (node (lf 1812062219) (lf 4094107701) (lf 120410684874907) (lf 3277113)) (node (lf 954862087250813074) (lf 33539064504349) (lf 57731273482279) (lf 3457393)) (node (lf 10335993998) (lf 129207314784459) (lf 1974479) (lf 1425454)) (node (lf 1053937981860438154) (lf 16443416787) (lf 136904835801273) (lf 128658296356966))) (node (node (lf 112710479093899) (lf 11437260579666835947542) (lf 68725987057693) (lf 3440975)) (node (lf 118209782145171) (lf 4228341815) (lf 66527500754985) (lf 3187075)) (node (lf 1368103) (lf 13758980237) (lf 16175177905) (lf 1523770)) (node (lf 8707709976289488486540) (lf 118211661586583) (lf 139104597409980) (lf 8707709976289488486540))) (node (node (lf 13892706443) (lf 66524279136297) (lf 139103053652125) (lf 3539291)) (node (lf 32437539397643) (lf 12027736546106405347334) (lf 59930564976683) (lf 1179664)) (node (lf 1035927981531660455) (lf 6510206993) (lf 1099011914909499570) (lf 1982578)) (node (lf 62125695688721) (lf 66526963769417) (lf 3195139) (lf 62125695688721)))) (node (node (node (lf 11208351879) (lf 133603213615283) (lf 8265118743802991411352) (lf 3408175)) (node (lf 5570453523) (lf 11584834533905444192282) (lf 15101296856) (lf 3359083)) (node (lf 33537319477275) (lf 15638143177) (lf 139104396091627) (lf 131951596797976)) (node (lf 1400875) (lf 133605092909203) (lf 1117027414004367540) (lf 126458467762266))) (node (node (lf 5033385995) (lf 12685058227) (lf 120960977551514) (lf 3506491)) (node (lf 47832446984211) (lf 68723570860061) (lf 1612345848116068390) (lf 3424627)) (node (lf 10335993998) (lf 129207314768011) (lf 1925295) (lf 128654538260526)) (node (lf 4094009387) (lf 16443482325) (lf 136904768684216) (lf 138553901154406))) (node (node (lf 112711552966797) (lf 101717107957911) (lf 123709890977949) (lf 3162451)) (node (lf 118209782145159) (lf 1679561) (lf 13282196226605859799080) (lf 3416479)) (node (lf 30239724199943) (lf 1695823) (lf 64329148424243) (lf 126456320278586)) (node (lf 11142112670088899641358) (lf 118761685827734) (lf 1056863) (lf 11142112670088899641358))) (node (node (lf 7600842263877932630150) (lf 11511025036863824265240) (lf 9298167940976811278492) (lf 3440993)) (node (lf 10537361555) (lf 127008023060679) (lf 1630361895557480490) (lf 123154966773776)) (node (lf 1384489) (lf 7584096273) (lf 66528306159701) (lf 119860592590926)) (node (lf 132503030800529) (lf 123709622509781) (lf 3350935) (lf 132503030800529))))) (node (node (node (node (lf 1138823) (lf 63225878454323) (lf 123709622509721) (lf 3547567)) (node (lf 3288473615) (lf 136901614297241) (lf 6376087639) (lf 3260771)) (node (lf 120407060603027) (lf 127008023044231) (lf 15772442795) (lf 136349106503696)) (node (lf 11879653543) (lf 63227623530515) (lf 13724918087124272185396) (lf 133054732320846))) (node (node (lf 7305658333200028598407) (lf 837769598330101906) (lf 12765570287955625001034) (lf 3277107)) (node (lf 12013723795) (lf 846779546229620890) (lf 194621209395299) (lf 3539307)) (node (lf 990878240020267148) (lf 50033081294923) (lf 132507057627309) (lf 1277980)) (node (lf 58827831894059) (lf 1089990970819895442) (lf 13872528070710125199448) (lf 138553095848026))) (node (node (lf 11476787339) (lf 16443187381) (lf 68725987057755) (lf 3195205)) (node (lf 12282175639) (lf 103916399599773) (lf 15504007367) (lf 3309941)) (node (lf 1297054836503805968) (lf 1679437) (lf 1974385) (lf 117659958689846)) (node (lf 12684992683) (lf 47834326425623) (lf 14020102025498824900668) (lf 136355548954736))) (node (node (lf 43433863536651) (lf 101167352135830) (lf 139103053766813) (lf 3490135)) (node (lf 119309428007049) (lf 47834058006599) (lf 136905372803241) (lf 3473791)) (node (lf 127005875314855) (lf 113813078204559) (lf 1666395090623021106) (lf 1687630)) (node (lf 11745452199) (lf 53332287348809) (lf 8658067569) (lf 11745452199)))) (node (node (node (lf 2617368583) (lf 63225610002451) (lf 136904298930389) (lf 3178789)) (node (lf 792713258540826760) (lf 1116994424628740264) (lf 6510321753) (lf 3408231)) (node (lf 12550627467) (lf 1646665) (lf 68727060930667) (lf 1245208)) (node (lf 12416589993) (lf 63228026183699) (lf 136905641320661) (lf 123159664394326))) (node (node (lf 110511187435657) (lf 1482805) (lf 121510733439179) (lf 3424567)) (node (lf 14161436819) (lf 846779546229620890) (lf 16242262243) (lf 3285391)) (node (lf 990895282651824268) (lf 120410416455883) (lf 1135039063399170220) (lf 128653330300956)) (node (lf 129205167038635) (lf 7852499029) (lf 136905641238745) (lf 133055940280416))) (node (node (lf 13624500363) (lf 34638441930803) (lf 68725987057749) (lf 3342661)) (node (lf 118209782161559) (lf 139100905906333) (lf 1908841) (lf 3408249)) (node (lf 1482921) (lf 893005) (lf 7584161841) (lf 128655075131446)) (node (lf 12684992653) (lf 12617996332616565440534) (lf 139104664395965) (lf 12684992653))) (node (node (lf 11745239183) (lf 1515577) (lf 123709890863261) (lf 3440987)) (node (lf 972878684850667656) (lf 47834057990151) (lf 1117024664621220008) (lf 85771570872336)) (node (lf 127005338427527) (lf 6510207053) (lf 134156727894226) (lf 1884262)) (node (lf 1450033) (lf 66526963769429) (lf 8657969249) (lf 1450033)))) (node (node (node (lf 9597689991) (lf 102816619602099) (lf 123709622395033) (lf 3211559)) (node (lf 1204243) (lf 11584834534455804051482) (lf 15101296856) (lf 3211625)) (node (lf 120409073868939) (lf 14564270279) (lf 68727060930637) (lf 123155503644696)) (node (lf 15637881001) (lf 133605361361107) (lf 139104933028053) (lf 136353804124246))) (node (node (lf 2885804043) (lf 7852204085) (lf 120960977617098) (lf 3359035)) (node (lf 954862087519248530) (lf 68723570860085) (lf 56631493189671) (lf 3482023)) (node (lf 1261718) (lf 120410282221707) (lf 1974447) (lf 117659421818926)) (node (lf 1053944578930204810) (lf 14295916693) (lf 136905574121688) (lf 131956831289446))) (node (node (lf 95118293082253) (lf 11437260579666835849238) (lf 123709890978005) (lf 3457359)) (node (lf 12282159239) (lf 4228341807) (lf 66528037642313) (lf 3219847)) (node (lf 30239724216359) (lf 15906611405) (lf 16175145137) (lf 113262180548666)) (node (lf 1433647) (lf 118761685926086) (lf 139104597278908) (lf 1433647))) (node (node (lf 11745222791) (lf 66524279136281) (lf 9298167940976811344076) (lf 3318163)) (node (lf 50031738724379) (lf 118211393167559) (lf 1630362445917470794) (lf 113259361976336)) (node (lf 1035923583082487942) (lf 7583948817) (lf 133605831098546) (lf 2031736)) (node (lf 132503030849709) (lf 53332287234073) (lf 3285391) (lf 132503030849709)))) (node (node (node (lf 13355835527) (lf 102816619585683) (lf 9150593986187708924056) (lf 3440943)) (node (lf 10134659219) (lf 103916399648939) (lf 1859683) (lf 3391851)) (node (lf 121506572230805) (lf 14564270217) (lf 139104127639757) (lf 133051108442136)) (node (lf 32438747504683) (lf 133605361344659) (lf 1135041812513849524) (lf 128657491050586))) (node (node (lf 9597722763) (lf 12148170901) (lf 120410617757850) (lf 3522875)) (node (lf 47832446984199) (lf 68723570810909) (lf 1612345298024710182) (lf 3473779)) (node (lf 18143888220177) (lf 981897982156300426) (lf 1892559) (lf 133052584837166)) (node (lf 4094042157) (lf 14832803989) (lf 1121530463204868280) (lf 131957099724906))) (node (node (lf 918828892453707914) (lf 101717107859607) (lf 139103053766869) (lf 3359063)) (node (lf 7896026202252887867526) (lf 1745097) (lf 136905372803303) (lf 3359103)) (node (lf 56628540203047) (lf 5302214671) (lf 63228563054643) (lf 128655343566906)) (node (lf 11142112669538808283150) (lf 118211594469526) (lf 1056831) (lf 11142112669538808283150))) (node (node (lf 1187857) (lf 101717107974297) (lf 9298154428528259072156) (lf 3490145)) (node (lf 10537361547) (lf 118210990497927) (lf 15906726115) (lf 126453501706256)) (node (lf 7046766631) (lf 1728595) (lf 66528306159669) (lf 123159127523406)) (node (lf 1080961229026328744) (lf 136903762043093) (lf 3416479) (lf 1080961229026328744))))) (node (node (node (node (lf 1204359) (lf 63225475784723) (lf 136903762043081) (lf 3383707)) (node (lf 3288604689) (lf 136901614280857) (lf 6376087631) (lf 3309923)) (node (lf 102814874558603) (lf 963883583378350214) (lf 15772246187) (lf 138548129792016)) (node (lf 12416524455) (lf 63228026216531) (lf 13724936101522781667380) (lf 136353267253326))) (node (node (lf 84122371432583) (lf 1089973376620331187) (lf 12765570287955625000986) (lf 3326259)) (node (lf 14161207443) (lf 103366643826858) (lf 133606435250403) (lf 3178861)) (node (lf 990895282651873428) (lf 58829979623499) (lf 139104127393965) (lf 113260167282716)) (node (lf 58827026554891) (lf 1744981) (lf 13872528070710125199416) (lf 126458870415456))) (node (node (lf 13624270987) (lf 12685058197) (lf 53332555816989) (lf 3227973)) (node (lf 14429659287) (lf 139100906021037) (lf 15504007335) (lf 3342709)) (node (lf 434217) (lf 630859) (lf 7584194665) (lf 119858981978166)) (node (lf 15906218155) (lf 12617996333166656897094) (lf 14020102025498824769596) (lf 138554572243056))) (node (node (lf 43433863536647) (lf 828762948696850582) (lf 139103322218709) (lf 3539287)) (node (lf 828746454143238280) (lf 56630151028807) (lf 136904835670185) (lf 3506559)) (node (lf 127004935774343) (lf 13893197967) (lf 134706483716307) (lf 1753174)) (node (lf 11745452175) (lf 66526963769431) (lf 8658067553) (lf 11745452175)))) (node (node (node (lf 4764852231) (lf 11289668611578937106450) (lf 123709622493337) (lf 3260709)) (node (lf 96766755192972) (lf 1116994424494424216) (lf 6510321697) (lf 3424615)) (node (lf 14698111115) (lf 598087) (lf 62129722712141) (lf 113259898847256)) (node (lf 11879653513) (lf 12470512451469814947858) (lf 136905641320629) (lf 126458199326806))) (node (node (lf 900812294652502150) (lf 3825639475) (lf 121510733439131) (lf 3473719)) (node (lf 86321931657363) (lf 102816283967642) (lf 1892455) (lf 3375473)) (node (lf 10403111055) (lf 129206509478091) (lf 1974507) (lf 131951865233436)) (node (lf 102816082649227) (lf 14564368595) (lf 136905641238713) (lf 136354475212896))) (node (node (lf 95117487743115) (lf 31339772796951) (lf 53332555767837) (lf 3162439)) (node (lf 12282159251) (lf 851282596235411612) (lf 66528037642343) (lf 3424633)) (node (lf 1482925) (lf 14832738507) (lf 13577380161132188991536) (lf 131953610063926)) (node (lf 15906349229) (lf 119311441748119) (lf 139104127525053) (lf 15906349229))) (node (node (lf 13892722831) (lf 66524279136309) (lf 139103322218653) (lf 3473755)) (node (lf 1269787) (lf 56630151012359) (lf 1925227) (lf 100065222246416)) (node (lf 127005875298439) (lf 6510207049) (lf 134156727894194) (lf 1917034)) (node (lf 62125695688749) (lf 53332287332377) (lf 3162371) (lf 62125695688749)))) (node (node (node (lf 11208302727) (lf 100617462112403) (lf 136904298930329) (lf 3457325)) (node (lf 3422773267) (lf 11584834534455803985946) (lf 1843420) (lf 3309929)) (node (lf 8043618171440365453450) (lf 15638012103) (lf 68727060930605) (lf 126454038577176)) (node (lf 15637749897) (lf 133605361377491) (lf 139104933028021) (lf 138552827412566))) (node (node (lf 5033287691) (lf 7852236853) (lf 990912328639266970) (lf 3391803)) (node (lf 1237015) (lf 33539064438813) (lf 1612345848116297798) (lf 3359091)) (node (lf 1261710) (lf 129207314800843) (lf 1925351) (lf 119858445107246)) (node (lf 1053944579064422538) (lf 14832836821) (lf 136905574121656) (lf 133056342933606))) (node (node (lf 112710479126669) (lf 11437260579116744491030) (lf 123709890977997) (lf 3490127)) (node (lf 14429642887) (lf 4228309039) (lf 66528037642281) (lf 3375485)) (node (lf 56628003282983) (lf 14832738445) (lf 132506990739632) (lf 119859250413626)) (node (lf 11142112670088899674150) (lf 972895731106496662) (lf 139104060407996) (lf 11142112670088899674150))) (node (node (lf 13892706439) (lf 66524279119897) (lf 8265136760400524181660) (lf 3375457)) (node (lf 50031738707987) (lf 127007486189767) (lf 1630362445917470762) (lf 117657408552976)) (node (lf 1035927981128999046) (lf 7584096333) (lf 2007157) (lf 2064508)) (node (lf 97318524493969) (lf 66526963769369) (lf 3293443) (lf 97318524493969)))) (node (node (node (lf 11208417415) (lf 133603213631667) (lf 1794139) (lf 3457327)) (node (lf 10403094675) (lf 103916399648923) (lf 63229100089443) (lf 3441003)) (node (lf 121506572230797) (lf 15638012041) (lf 139104127639725) (lf 136349643374616)) (node (lf 58827026571307) (lf 1089990970954121427) (lf 1135043461982617780) (lf 131956025983066))) (node (node (lf 10403029131) (lf 16443154611) (lf 1810525) (lf 3350935)) (node (lf 10268893331) (lf 68723570745373) (lf 15638257891) (lf 3506547)) (node (lf 53328528777241) (lf 1053955576194228362) (lf 1892527) (lf 102266795671606)) (node (lf 7315267629) (lf 16443416725) (lf 2072701) (lf 136355146301546))) (node (node (lf 1171471) (lf 100617327796375) (lf 121510733455517) (lf 3408215)) (node (lf 1253401) (lf 1745101) (lf 136904835915977) (lf 3383707)) (node (lf 56628003266567) (lf 43435743043599) (lf 1666395641519816786) (lf 131953878499386)) (node (lf 97318524477583) (lf 1777753) (lf 778303) (lf 97318524477583))) (node (node (lf 1140973581) (lf 136901614297269) (lf 6510338139) (lf 3514795)) (node (lf 12550643867) (lf 127007083520135) (lf 15906726091) (lf 128652524994576)) (node (lf 3825606697) (lf 50033618231379) (lf 68727329415221) (lf 126457662455886)) (node (lf 1466419) (lf 119311441764505) (lf 3449251) (lf 1466419))))) (node (node (node (node (lf 1204363) (lf 32439284424723) (lf 119311441666201) (lf 3178785)) (node (lf 792713258540826760) (lf 136901614182553) (lf 6376054863) (lf 3342691)) (node (lf 12550627475) (lf 1035941177416278150) (lf 1062978719843958954) (lf 85772107743256)) (node (lf 11342766217) (lf 50033618214931) (lf 13724936103172250435636) (lf 138552290541646))) (node (node (lf 110511187370119) (lf 1089971177462849682) (lf 12765570287955624935450) (lf 3359031)) (node (lf 12013756563) (lf 103366643826842) (lf 15705358563) (lf 3244397)) (node (lf 990895282651873420) (lf 58829979639883) (lf 1080994218401956012) (lf 119857237147676)) (node (lf 102816082665643) (lf 7852433491) (lf 13872528070710125068344) (lf 128657893703776))) (node (node (lf 11476885643) (lf 16443220149) (lf 51133398229021) (lf 3260741)) (node (lf 100615582834823) (lf 139100906021021) (lf 15503777959) (lf 3252619)) (node (lf 160532187676712) (lf 7315497035) (lf 62129722695729) (lf 123157516910646)) (node (lf 12685025453) (lf 12617996333166656897046) (lf 14020102025498287898684) (lf 136355683172466))) (node (node (lf 9731956875) (lf 101167352037526) (lf 123709890928797) (lf 3359067)) (node (lf 972861642219094152) (lf 56630687899719) (lf 1080992019110232232) (lf 3539327)) (node (lf 100617059360903) (lf 13893165199) (lf 134706483585203) (lf 1785946)) (node (lf 11745419407) (lf 53332287348761) (lf 8658034801) (lf 11745419407)))) (node (node (node (lf 4764917767) (lf 11289920813158069854226) (lf 136903762026649) (lf 3309861)) (node (lf 96766755192968) (lf 1531963) (lf 106390194929471084095537184) (lf 3457383)) (node (lf 14698373275) (lf 7047028807) (lf 62129722712109) (lf 117657945423896)) (node (lf 15637815465) (lf 120410953392339) (lf 139104664576213) (lf 128657222615126))) (node (node (lf 1138699) (lf 7852171315) (lf 121510733373595) (lf 3522871)) (node (lf 99516339658901) (lf 1548349) (lf 57731273482311) (lf 3441009)) (node (lf 10335993998) (lf 113813212455051) (lf 1974503) (lf 138548935098396)) (node (lf 129205167022219) (lf 14832804051) (lf 136905641107641) (lf 138553498501216))) (node (node (lf 95118293049483) (lf 11437260579666835947558) (lf 68725987057741) (lf 3408207)) (node (lf 14429642899) (lf 1135011022027194524) (lf 62129454243881) (lf 3449251)) (node (lf 12081004712) (lf 15906480331) (lf 16175177961) (lf 136351656640566)) (node (lf 15906218125) (lf 119311441649815) (lf 139104597410012) (lf 15906218125))) (node (node (lf 11745222795) (lf 31339772715033) (lf 139103053717661) (lf 3490139)) (node (lf 32437539397651) (lf 56630687883271) (lf 59930565173291) (lf 102264245534736)) (node (lf 819750800968704134) (lf 7584096335) (lf 134156727763122) (lf 1966192)) (node (lf 62125695688745) (lf 66526426865689) (lf 3187075) (lf 62125695688745)))) (node (node (node (lf 10134610055) (lf 133602945179827) (lf 136903761928345) (lf 3359023)) (node (lf 5570256915) (lf 11584825526706189451290) (lf 1843416) (lf 3342697)) (node (lf 1286173) (lf 13490512009) (lf 13429788193594314162220) (lf 128653061865496)) (node (lf 8560118009301034123400) (lf 120410953375891) (lf 1135043461982863540) (lf 123159932829786))) (node (node (lf 2885902347) (lf 12416622771) (lf 120960977617050) (lf 3473723)) (node (lf 47832447000599) (lf 68723570860077) (lf 1612345848116297766) (lf 3391859)) (node (lf 1228942) (lf 120410416439435) (lf 1925327) (lf 126455514972206)) (node (lf 1417261) (lf 16443449557) (lf 136905573990584) (lf 136354877866086))) (node (node (lf 112711552868493) (lf 101717107957927) (lf 139103322218715) (lf 3539279)) (node (lf 14429905047) (lf 178126521466952) (lf 13282160193960348811304) (lf 3391869)) (node (lf 56628540153895) (lf 15906480269) (lf 1990771) (lf 123157785346106)) (node (lf 11142112670088899674126) (lf 118761685926038) (lf 1139544861982818492) (lf 11142112670088899674126))) (node (node (lf 13892968591) (lf 66524279021593) (lf 9298167940976811344028) (lf 3408225)) (node (lf 50031738707979) (lf 113812943986823) (lf 1630362445917274154) (lf 119856431841296)) (node (lf 1035927981531652230) (lf 7584096329) (lf 68727597867123) (lf 117661569302606)) (node (lf 132503030833297) (lf 66526426767385) (lf 3326211) (lf 132503030833297)))) (node (node (node (lf 13355901063) (lf 133602945163411) (lf 51133398278171) (lf 3522863)) (node (lf 12013707411) (lf 103916399583387) (lf 194620672491619) (lf 3457387)) (node (lf 121508719730843) (lf 1044953874296258696) (lf 139104396091597) (lf 138548666662936)) (node (lf 58827831877675) (lf 981902380739747986) (lf 2039929) (lf 133055537627226))) (node (node (lf 13624254603) (lf 12685090997) (lf 53332555817045) (lf 3547567)) (node (lf 100615582834835) (lf 103916399665309) (lf 128108608643271) (lf 3539315)) (node (lf 53328528777233) (lf 1053962173263995018) (lf 1695919) (lf 1490998)) (node (lf 90673421238059478307651596) (lf 1761367) (lf 68727329366077) (lf 138554169589866))) (node (node (lf 25839664226315) (lf 828762948696850582) (lf 139103053766861) (lf 3424599)) (node (lf 48932092911641) (lf 14228750536) (lf 136904835915945) (lf 3408255)) (node (lf 10847144912192706764806) (lf 12322848423038629232654) (lf 1666395641519816754) (lf 133053390143546)) (node (lf 11879702695) (lf 53332287348821) (lf 210015311609918) (lf 11879702695))) (node (node (lf 26940249612303) (lf 101717107875993) (lf 6510338135) (lf 3539297)) (node (lf 14698127515) (lf 127008023109831) (lf 15906726059) (lf 131951059927056)) (node (lf 7046832169) (lf 63227757764691) (lf 68727597867093) (lf 128656685744206)) (node (lf 32439284441139) (lf 123709622509769) (lf 3482023) (lf 32439284441139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cc23e5c39507a5 0xf4a0f8c6f103e2 0x1b7434447cd85c2 0x1f461fa87148f9f) (w 0x1f0c3d483f50e31 0x1edc3e887a48fa7 0x1f4636786cc8f6f 0x1f5636686cf0d5d)) (q (w 0x19e23ebc40705bd 0x13342d147d98d9e 0x181436d85de8fb7 0x1f7e36e86c88fbb) (w 0x19d436dc6dd0db5 0x1f3c36447e18bbe 0x1f8e36e86328f9f 0x1f963d983790df5))) (q (q (w 0x51c32486730c1d 0x17fc34747e785ae 0x98a3f5c4bb0fd3 0x1b6c36447ed830a) (w 0x1f6c3f7c5df0db7 0x1f7e3ef86268fe3 0x98a3f9c3350865 0x56c0ea47f584d6)) (q (w 0x1fe637285de8fef 0x1bc23fdc0c1026d 0xb4c39847fd86f2 0x32606483d88fff) (w 0x22400c1a303ad 0x1b4431048038442 0x201606b81388c43 0x170a403c2430b39)))) (q (q (q (w 0x20262f085810566 0x202e0f784d50a99 0x13342d487d50a99 0x88a3eac5e10a16) (w 0x7142e8480d846e 0x115c3ba480f8386 0x1252408c7670ed2 0x16242b7481388ae)) (q (w 0x205e2098496902b 0x16ca40cc415092d 0x314099481b89c2 0x207e03b8134903b) (w 0x19ea410c06f0011 0x1acc329467b8cfa 0x195633e86548ca7 0x199a315c5fd0c55))) (q (q (w 0x208e33a86678dba 0x180633786010c71 0x18e63ab82c70f5d 0x22412c6670da9) (w 0x20a607c882781f6 0x1252370c6e10bbd 0x104c20682df08d2 0x119416f482b892e)) (q (w 0xcdc3b1482d88d2 0xff61fe87d6905f 0x223ebc5ff0c39 0x11fc3b2483180e2) (w 0x14fc39848338ed2 0x2241bc763106b 0x20ee0848839821a 0x1e2624284870f12))))) (q (q (q (q (w 0x196a41ec6cf0cbd 0x1acc371465b8dba 0x76430ec5df0c3a 0x187e301861e907f) (w 0x1942420c66503b2 0x117c16f4843907a 0x211e36c86d6908b 0x4d2424c0770271)) (q (w 0x2136085884b80e2 0x188a427c10b0011 0x84630682110be6 0x18422f9c64105ad) (w 0x4d22fcc1470bf2 0x188e398861180de 0x1cfc00482d50216 0x2f409948518ea2))) (q (q (w 0x214442ac10710a7 0x16242db48518ea2 0x1d4442a800890af 0x216e02182ac90b3) (w 0x4e242ec10b026a 0x6b4004485f821e 0x218e1cb83d690c3 0x42c432c1070011)) (q (w 0x21a6037813890cf 0x20c43b1486b8216 0x21b616a87309063 0x21be3b1873f00ee) (w 0x2082438c5890ad9 0x21ce0998135019e 0x19a243ac1090265 0x21e632e88778db2)))) (q (q (q (w 0x12e243dc5e10ee5 0x16242d9487d8d1a 0x22062f3877290ff 0x21f2441c82d0929) (w 0x17a43b9487d8bfa 0xd3424a48858ed2 0x222619b8432910f 0x222e3da83850f31)) (q (w 0x22363b383850ee1 0x1d9a447c4cd0971 0x20c43b281090906 0x46c05947898f12) (w 0x4a204ec09d0776 0x1b92059c4710596 0x86c131411b8cfa 0x1ac62ff86b08dcb))) (q (q (w 0x1ca43d784490f2d 0x224e36e86989123 0x1ad244ac6cf0d71 0x1d400446dd8dba) (w 0x1d140ad8798912f 0x226e44986d49133 0x16a244ec0f90265 0x33c004489f8d92)) (q (w 0x8fc15348a181aa 0x211c36548a3846e 0x229636885ec8d97 0x229e0a380010c16) (w 0x1ada454c19d034a 0x68c0ed48ab8db2 0x1adc36c868a915b 0x97e0fe825e915f)))))) (q (q (q (q (q (w 0x17b62f785ed0001 0x17be06980cd0011 0x22458c5770ac1 0x1f7c2d448b38212) (w 0x1b6430c47df84a6 0x22de0878436916b 0x1712301c6030c75 0x56c25d463b8aee)) (q (w 0x22ee03a81369173 0x1e0245ec5ff0c59 0x133444f48bf86f2 0x230626685a8913f) (w 0x4d2461c5750b9d 0x116c42248c58086 0x4ca463c433108b 0xedc2cc48c9814a))) (q (q (w 0x1ade45a86b69197 0x22d62ae85091185 0x10da461c42d0551 0x1acc34f48cd8222) (w 0x234627c8637119f 0x234e2ea82470b9d 0x1662347c8bd0d1d 0x22f62ea85cf048e)) (q (w 0x1a6a46ac1a309ed 0x236631488d78db2 0x13e246dc3b10741 0x14242ea48dd893a) (w 0x1ae4367869c91bf 0x23862ae84f30d73 0x225a471c6030521 0x56c127489780e2)))) (q (q (q (w 0x239e1dc85d491cb 0x196632086d10cb1 0x1242474c4cb0969 0xcd421d48eb88ae) (w 0x23be03a87fa91db 0x1cc2478c31b0121 0x176446048f380ee 0x23de28585c691eb)) (q (w 0x10cc21c80a91071 0x23ee29b876291f3 0x1fb247ec765090e 0x5dc0b980ab014a) (w 0x1e24418853b0876 0x121c3b1836900ee 0x1e263b284830ece 0x1d8c3c4807506d1))) (q (q (w 0x125a3c4c765090e 0xd9c3c448ff8626 0x24063b284870ec6 0x16e4481c59d0ad9) (w 0x97412d814b0742 0x4e40bb8173014a 0x115c21d89010a7e 0xbd42538313062a)) (q (w 0x10e4229845505be 0x1d9c41980211076 0x1d9424387630906 0x1dca17ac8fd0f12) (w 0x17543ba478984e6 0x13dc15782b90a12 0x7409b48fd852a 0x14fc29d81769203))))) (q (q (q (q (w 0x2409c80cd120b 0xbd419b89011076 0x120c3b384870ec6 0x121c3b183650eca) (w 0x4ca17ac2f50eca 0xfe416f4907819a 0x24261ed83d705e6 0xf5c485c313060d)) (q (w 0x243e41d8132921b 0x2446242876701ae 0x244e1ff82f307b1 0xb7c1d683af0921) (w 0xb7a484c9131212 0x10c409c4915910e 0x1dba48cc767122f 0x64480491b86e6))) (q (q (w 0x24761ca843a9203 0x2446480891105e9 0x4ca367c6cf0d19 0x248617a891f81ae) (w 0x29c3f6c7ed02e5 0x35c3b1883100ee 0xf6c17f8921026e 0x35c48887631202)) (q (w 0x20c409b492185ea 0x244448089210152 0x5ca491c2f501ae 0x2ac13181850a76) (w 0x248c09c883100ee 0x240417a80d71242 0xb7a480c9110ec6 0xae4391491188aa)))) (q (q (q (w 0x7401083da9243 0x24961da82de9247 0x2404493c53f02ed 0x841b449298a76) (w 0x24a6494892b8032 0x1d9c491883b0875 0xbd44948763090a 0x1d8c03a88309253)) (q (w 0x7401083d89063 0x1d9c2428763120a 0x240417a838f07f2 0x24ac493492d9252) (w 0x249e48087630a76 0xc7a439c83b10e5 0x5bc17c8189030e 0xb7c1ff887302ee))) (q (q (w 0x24b448088f908aa 0xbd449384850ece 0xabc2e98774830f 0x169c14985750aee) (w 0x18142fd86c90c6a 0x82412786270c52 0x10e4076810f0ea2 0x1dcc16f827308aa)) (q (w 0x100c20083ff0e16 0x5442ee85d907ba 0x1dc449689010e7e 0x249c2428767072a) (w 0x841ec82f51252 0x61e17a8187003a 0x1da4240892b0ec5 0x12043b18905030e))))))) (q (q (q (q (q (q (w 0x61e48081870ed2 0x15d42bb85b30ee5 0x18d61b986f08c4f 0xcf43b7803f0116) (w 0xc5c0ef85390a66 0xc1c0bb876305b2 0x61c48084c706c2 0xd8c48641778042)) (q (w 0x840228009072e 0xc5e31a876e83bf 0xbe41eb83f91229 0x1d9c450839703be) (w 0x2424084850ed2 0x5dc1b180450ec6 0x5de0c382f50042 0xbd41cb80cf07b5))) (q (q (w 0x24143b141df82ee 0x77c3b3848506c7 0x12420efc0091202 0xffc0bb83d30856) (w 0x1d9c17a84810ed2 0x24041b18187090a 0x12044178766898f 0xfe41e9487388fa)) (q (w 0x1d9c19982df071e 0x131c0bb82f5090a 0x61c0ef88730ed2 0x24620efc90106c6) (w 0x7400c818708fa 0xd8e17a81df1246 0x75425b84ef0a99 0x17f430b86890d5e)))) (q (q (q (w 0x23d436486cd0c0a 0x22c13984cd03e2 0x10041a8870b0ee6 0xd8c3b489090806) (w 0x1dbc3b683dd0306 0x14dc1ec876b02e2 0x14ec41b853f0a62 0x5442ee85d906b2)) (q (w 0x61c480873f05ea 0x5400e801902ee 0x245c491417183be 0x7400c818705ea) (w 0x1d8c242876703be 0x1a6447e417182e2 0xb7a0bbc5dd0c66 0x12440c3c3b70636))) (q (q (w 0xf6c419883b0046 0xa5415785d306c2 0x10c421785ff0c6e 0x13dc19e833f0d3e) (w 0x5c42ee8509069e 0x1db402480ed0642 0x61c011883a83bf 0x8e0248171067e)) (q (w 0x2a417ac3db0ec9 0xd8e3b381150906 0x20cc24880230b9d 0x121c3b1832b085e) (w 0xd8c21883db0eca 0xd8419e40238092 0x15543b7438f8092 0x1dac3ed84cb038e))))) (q (q (q (q (w 0x1dcc36485a3059a 0x15d4123830307ba 0x20ec24884010c0a 0x1d940bb85cf0baa) (w 0xd0424084870ed2 0xe3c1a683610ec6 0x17643b681df0046 0x1d4402480ed0642)) (q (w 0x12143b340238e46 0x5de19683310ec6 0x77e1fc83ff05bd 0x10c43b4876507ae) (w 0x1d8c19d8481090e 0x24243b4432d8092 0x1d9c241847d0eca 0x5de0bb832d066a))) (q (q (w 0x5dc024853f0679 0xcd60e382cc865b 0x173c2ea824703d2 0x1cc4196834d069e) (w 0x5c401181990346 0x8e3a881770eda 0x9ac13982670e7d 0xe3e24a87688683)) (q (w 0x131e1a687630902 0x131c195836106c5 0x14c43b743618092 0x1a7c27b850b06c7) (w 0x68c14a86370bfe 0xd8419e832d0e62 0x1c8c01187750572 0x12407683210bba)))) (q (q (q (w 0x8e3a881770eda 0xe3a196c30107b5 0x1d9c19f847d069a 0x5dc02480ff06c3) (w 0x8c0878360898f 0x4e40248177098e 0x5de20882de8047 0x20c21b0c3650045)) (q (w 0x131e23e8767072e 0x1bc4277c52f1235 0x18ce0a4828c8bff 0x1da41ed842b0929) (w 0x1d9424287670902 0x18de1b08763090e 0xe5c1eb888703bd 0x11431b801b0012))) (q (q (w 0x1d9c24087690046 0x1d8c2438765090a 0x77c248402386c2 0x18de0d1875086c3) (w 0xe5c3b1883106d1 0x20cc3b483db0902 0xf62344c023092a 0x1f3c25b469983be)) (q (w 0x9cc0ad84cd11ea 0x1cfc24e870b0ee6 0x1db41ee84030802 0x14dc24882690ede) (w 0x1dc429d876b0a62 0x20c40b880ab0732 0x1da41b480770e62 0x8c241876508fa)))))) (q (q (q (q (q (w 0x1a243b384850ec6 0x1d9c241876507b6 0x1b40f846898d12 0x1dcc3ba83410faa) (w 0x100c20084690e16 0xf74263876903be 0xf6c1ec876f0eda 0x1dac29f85310a6e)) (q (w 0x5c43b183690a76 0x1a621a0c6890046 0x12143b4876708aa 0xd0634483410902) (w 0x133c2be82ef1151 0x15342e084f50976 0x1ab436a869b0d1a 0x186c30285fb0bfa))) (q (q (w 0x56c0ec86170c32 0x9a43b8873f093a 0x142c0f880ab0736 0x1dac3b7876d0876) (w 0x14c429b80930212 0x23cc418806d0a76 0x20441b4853f00ba 0x120c23f87630ece)) (q (w 0x10f41a08765090e 0x5c42ee85d90d12 0x10c00443418046 0xa9c154801b0156) (w 0x1d44087843b0272 0x20c2263c2af0572 0xe6c09c8765090e 0x1d8a2bec42d072a)))) (q (q (q (w 0x20ec3b282f7090e 0xc4c011843b07ae 0x216c00442f78682 0x1d9410483970ea2) (w 0x15840fe82690e7e 0x121c36a86050d6a 0xd9c31387630b8a 0x15f409c87710036)) (q (w 0x131c17b837b085a 0x1c8c16f8313062a 0x204422c845308aa 0x8c0b885d9087a) (w 0x12543b384890682 0x5c622989108047 0x12141a083670ec5 0x29c09940238046))) (q (q (w 0x4da1b3c26905ef 0xc0448740238046 0x12043b1847d0ece 0x8c41983410ed2) (w 0x1c41e883688047 0x12043b188a110e6 0x43421d80230ed2 0x8c3b488a110e6)) (q (w 0x1dac24e876c8683 0x131e0ef84968903 0x8a2bec34108aa 0xccc1b045d99142) (w 0x17642be8341086a 0xd021b0c5d9021a 0x8c1e6857d0922 0x22d4279434186c2))))) (q (q (q (q (w 0x15f6347825286c3 0xa222ecc5750b65 0x125c3b445fb846e 0xd043b3847d0bfb) (w 0x77c19783688c0b 0x1da43b18605079e 0x121441888a108fa 0x8c1a08767019e)) (q (w 0x16dc0c984e6865f 0x10bc24a43418b66 0x1d9424187671066 0xd9409a4605865e) (w 0x1d9430284870ec6 0x233c27b4605865e 0x7c00b83688c2f 0x18143b3876311f2))) (q (q (w 0xcbc3b284870906 0x23fc1b446278046 0xb7c01180a51062 0x1d9c313845308aa) (w 0x121c3b188330906 0x114e302832f0eca 0x20ec096801f06d1 0x189c229843a8c4f)) (q (w 0x1d9c24387630046 0x181419787650906 0xcbe0c281728047 0x29c229c7ed04d1) (w 0x189e06681330c0b 0x1902344c401092d 0x190616b8001114a 0x14f4346c539094d)))) (q (q (q (w 0x172c123859c8d1f 0x1a6e03381348d33 0xab2357c21d04d1 0xabc2ea46b5843a) (w 0x1f3e1db85ce8d9b 0x125a3eac1710929 0x91c16748338632 0x17943ba48738b96)) (q (w 0xc161898304910f 0x11de23b82dd08f1 0x32223cc39507ad 0xee42b540c987fa) (w 0x22d622b85d2914b 0x23ce27284050b65 0x64e2d981930b6d 0x10da108c211028d))) (q (q (w 0x15ca47ac43b069a 0x85413148fd843a 0x177c36d85a6842b 0x123a47fc5770db7) (w 0x21dc36f49018fc2 0x24262ef8423120b 0x243e23e85e50886 0x245619183290c81)) (q (w 0x173a48bc40107ad 0x12419e4919839a 0x1662493c4370866 0xa9a494c23d0ace) (w 0x142c279492b821e 0xe1c1be8640925b 0x104c20682de870f 0x5de2058176881b)))))))) (q (q (q (q (q (q (q (w 0x108c34f86b30cd9 0xa9234fc32709f2 0xb2497c23d048e 0x24c6048808d0026) (w 0x123a17fc2ff07b5 0x1af2411c4251046 0x24ce337855d0cfa 0x4ba49ac21d0ad9)) (q (w 0x1f64247493780ce 0x6bc35a465f8cbe 0x24e621e89008fb3 0x198a49dc18302e5) (w 0x177a08dc5df0236 0x1144480493d8dbe 0x1b5c36c893c927f 0x24024a1c5c11283))) (q (q (w 0x1b6436f49458886 0x192c16b46d78dae 0x251e03881388c97 0x171a331c67d0cc5) (w 0x1b9a36bc5df0dae 0x177c14c89498c06 0x18be31f862e8533 0x18fe2ef82510dce)) (q (w 0x252e1e9801f07ad 0xf4a4a6c3dd0921 0xd024a7c94b060e 0x100424849518802) (w 0x255600e817292a7 0x25524abc26104c6 0x255613082630296 0x219a119c2330b09)))) (q (q (q (w 0x133425a495980d2 0x163410b856c92b7 0x191632282d692bb 0x16ca4afc247054d) (w 0x16242e7496189b6 0x25962d7826292c7 0x125a4b3c0ed084d 0x10f424a496987ba)) (q (w 0x4cc4ac813692d7 0xcc422a843292b3 0x6260c484e692db 0x1672324c64905ad) (w 0x25be2b58573047a 0x1362371c6e30bbd 0x5ee25a84bb02f6 0x19ba32cc65905ad))) (q (q (w 0x44c21d466f8cfa 0xa4c4a485de8cfb 0x25c623285ce9293 0x24162ef89050849) (w 0x25ce24a83b5092d 0x10944bac0ed0265 0x177c36f86d90cd2 0x1b6602081368cd3)) (q (w 0xee434c46df8266 0x1f6e2f387da8d33 0x202a02cc0590165 0x11f44a240b38bce) (w 0x208e23e88229017 0x22fac5f50001 0x17c400045f78bee 0x17c630581468003))))) (q (q (q (q (w 0x51a305c60d028d 0x18540df41478c1e 0x183632182d6837f 0x177a16bc64705ad) (w 0x1acc0df45df8dce 0x183e3688680837f 0x230ac6d10c99 0x1b4c30640018da6)) (q (w 0x190e36386448c1b 0x182a322c6ab0d05 0x1aac16b460b8d56 0x1826339860885af) (w 0x19222fac6730be9 0x18f431246478ce6 0x17de31e85f68c4b 0x202a31ec3b11251))) (q (q (w 0x21dc32746498bca 0x193e12c880c8c9b 0x1252339c01904d1 0x21dc49e468188d6) (w 0x1aae19389088d07 0x24ea188c3110fcd 0x1ace131826101a6 0x1b1e00280a508a5)) (q (w 0x1b4615381c30361 0x1c05486d3855a 0x202e19984388dcf 0x210c1af4909821e) (w 0x22961d788a49087 0x24a62b683b10ae5 0x4d249dc8790851 0xf4a4a2c05d01da)))) (q (q (q (w 0x73429349778986 0x25c64b889798ba6 0x171c4bdc825084d 0x25f615c844901e6) (w 0x25fe17582e30c81 0xe7a4c0c0a5073d 0x126c2b949838156 0x26c12280b0930b)) (q (w 0x26e0998123024e 0x6c2091c5f70d0d 0xdec2b742458086 0x4524c4c1fd130f) (w 0xdec4c2498b800a 0x142c36b498583fa 0x263634184268daf 0x263e10f80cd04c5))) (q (q (w 0x264606880d90011 0x264e076837b086d 0x1b4610e86d10d69 0xf6a4cac45512a5) (w 0xc0c1ed49978732 0x108a4cdc0d51333 0x211c345464d8c9a 0x209641284248d17)) (q (w 0x267635e866f0849 0x12d4211866f0d21 0x1712348c32705d2 0x209615c80f3104a) (w 0x24524cfc0b7078d 0x191c34a42e385c6 0x1a5e2fb86968d2b 0xf1427988cf0cc1)))))) (q (q (q (q (q (w 0xe1419382e9093a 0x268e03481369343 0x4da4d2c0a10011 0x112441249a781a6) (w 0x26a605a8136904b 0x144e28a85130fcd 0x53a4d5c0b50265 0x25e42e749ad847e)) (q (w 0x164c2e749798b26 0x26c61bd83d6935f 0x19aa363c0ab0d8d 0x24cc21149b3912a) (w 0x26d600d83da9267 0x135a1c6c6590719 0x3141eb41818302 0x11bc23882de8cb3))) (q (q (w 0x1aa62fc86a8936f 0x53a3e7c3b50f9d 0x1f3c45e49b983ee 0x26f628585c09377) (w 0xf641e980a50745 0x10924e0c2f9137f 0x3141ec49c386f6 0x8ce11985a8938b)) (q (w 0x271e2c783910ad5 0x15b2119c2330b45 0x6042d349c98b22 0x29400441818b46) (w 0x266606c89989397 0xf624e6c3970011 0xbe41e949cf85c2 0x274e0fe863e93a3)))) (q (q (q (w 0x9a24dec5771379 0xce421c49d582da 0xab416281b093af 0x15bc2e582a693b3) (w 0x1674403895493b7 0x277618183d892ab 0x277e1548239044d 0x200c15649e1855a)) (q (w 0x279608282a893c7 0x1b9a4f3c2e90789 0x27a61d086e78156 0x27024f5c3ff092d) (w 0xdec2b049c185b6 0x10e24f7c1fd13db 0x1c05489f1867a 0x9824f9c9270742))) (q (q (w 0xb140a749f5843a 0x118422e82de93ef 0x118606a89dc88bb 0x4d24eec2fb07b1) (w 0x147c2e749f980ba 0xdec190836093f7 0x8a21b0c4370872 0x27f61348267046e)) (q (w 0x27fe13583dd0b6d 0xfee20283fb05bd 0x103e20b840f05bd 0x740c2825b02dd) (w 0x97a0b7c3d90992 0xb142ea425b84d6 0xb042e9425f8a3a 0x29c11344178b2a))))) (q (q (q (q (w 0x12a2500c2a50552 0x22542ae44a98a6a 0x281624e8a038dc2 0x1752503c21b04d1) (w 0x16e2504c51d0596 0x62c2dc4a0b8502 0x279e1c289e6941b 0x25942b6411b8236)) (q (w 0x283e0fb855492cb 0xd3c21945238a46 0x117c4b1434f86a6 0xe541a783fa9423) (w 0x284e10e82a6869f 0x28562c682190add 0xd3e1fd834f1421 0x258c2e882c708e9))) (q (q (w 0x14842e84a118b12 0xb7c28f8962942f 0xe4e1c988451433 0x260e2b589830ad9) (w 0x4d250dc21d12ad 0x63c2734a1d80da 0xb8424e84b4831f 0x2276067889c89cf)) (q (w 0x287e16d85930681 0x288627184db02e5 0x288e1dc83b10fe5 0xb7a4cfc3e7133d) (w 0x26bc16f497992f2 0x28c15349af908a 0x117622e8438944b 0xf1c1e2800f05e1)))) (q (q (q (w 0xbc617089c4801f 0x12da513c2db08e9 0x160a0abc4d102ae 0x2492268c6470d86) (w 0xdec4874a29869a 0x8d41d484d0921f 0xe6406883d6846b 0x171c11a85c09457)) (q (w 0x28b61cc83d6846b 0xf22517c2210559 0x1fbc2d44a3185c2 0x28ce32386c28fdf) (w 0xbfa51ac3ad0745 0x1af251bc0a90142 0x147c45e4a398cc6 0xb7429348bd85ba))) (q (q (w 0x28f61c283c69477 0xf124e2c3fd1389 0x200c1534a3f870a 0x227e3ee889e9483) (w 0x4da300c6010529 0x10444414a43912e 0x291e2e485b2948b 0xa52524ca45092d)) (q (w 0xedc2cd4a4b8c06 0x293e12385b4949b 0x98413380cd0451 0x294e061813694a3) (w 0x157c1c1824b0419 0x1a1c310849f0aba 0x83628985f90be2 0x92e2c0857f0a25))))))) (q (q (q (q (q (q (w 0xae426a84d30419 0x168c3ed82bd0576 0x17144de85c10b4e 0x19d436e85db0aee) (w 0x19e43e88677108e 0xaee0798424841b 0xf6215ec01d1395 0x3e4004449f8602)) (q (w 0x135620183d889a7 0x171a289c0470011 0x6bc15645a78572 0x11ac23382de8c43) (w 0x19e6087843a8cef 0x272e15482390559 0x15aa52ac4451045 0x4e252bc3b7075a))) (q (q (w 0xe7a52cc109017a 0x8e42e94a5b875a 0x24461da891094bb 0x297e21c80a90865) (w 0x2602530c0fd0269 0x210c4f34981875a 0x24ec4f3484385d2 0x21e41e2493b870a)) (q (w 0x28cc11948798852 0x28ce11082a68467 0x2440ca831d1261 0x8642c6856c94c7) (w 0xa9408581b094cb 0xaa405382a494cf 0x29ae2f2890094d3 0x1572536c845086d)))) (q (q (q (w 0x29be25d88af915e 0xf62538c23d044d 0x2215ec3d3057a 0x75a539c0a3002e) (w 0x33c43a4a758c3e 0x29de067813290eb 0x29e60e38239059d 0xf6253dc25d0559)) (q (w 0xc041968a7d946a 0x2a06051800894ff 0x15cc2b5823d0445 0x2a1628885c29507) (w 0xe5c486c90d07b5 0x1be61b986f8950f 0x15ca544c3950ae5 0x2a2e1ca856b047a))) (q (q (w 0x15ca0dcc1b9114d 0x2a361ca8a8b0446 0x4da547c1ad13c1 0xeb41ec4a9181aa) (w 0x269a180c301065a 0xd4c295432d80ea 0x2a4e17084ba8a57 0xb7a54ac10d0269)) (q (w 0x8a41314a9785f2 0x27f40b9814b030a 0x5740aa88a69533 0x12ec34585c482ab) (w 0x15cc2b7849b0aea 0x17441a984748d17 0x15b414e8a9b8ba6 0x2a7e1048560953b))))) (q (q (q (q (w 0xda2550c43106d1 0x22ac2b04aa38642 0x2a9e30f81d4954b 0x2342554c209049d) (w 0xc541ec48d1893a 0x6c4854aab8632 0x27f2556c3db07ae 0x273a557ca990032)) (q (w 0x15dc2d249cf87ba 0x42405281389563 0x27664ec82a69567 0x19f41d083af0871) (w 0x2ade2f78138956b 0x2a0246fc8df09ed 0x2ae6133826101a6 0xe82365c6cb0b85))) (q (q (w 0x56c3d24abb875e 0x7fc1598290957b 0x30400441ff85a2 0x4da55fc0bd0567) (w 0x28a424a4ac180ba 0xbdc1314a29892e 0x14942ea42f7819a 0x68c24e84f49587)) (q (w 0x4309815e958b 0x57e18983088003 0x157a309c0fb0269 0x162449a4ac7893a) (w 0x141c14d82229593 0x173c2e8834d0472 0xa6c283434d8a36 0x10ae2e785d10856)))) (q (q (q (w 0x10e228dc5cd1185 0x146c2e988c3853a 0x203421584fd09fe 0xfec18c89830b6a) (w 0x15ac055834d05be 0xd3652b85890ada 0x53c28e82c50ba1 0x16dc0c9880d046e)) (q (w 0x15b42b580ab069a 0xdbc3b1434d8b12 0x1da227ec7690857 0x18740ed44ff86de) (w 0x1876436873e8a37 0x1dba41fc15b107d 0x19243b3486d86de 0x2af655e87469597))) (q (q (w 0x2b363e2893f0e59 0x10e2567c4fd0edd 0x1cc2198c33108aa 0x62c2da48e591ca) (w 0x2b4e062828895a3 0xab2471c8e30bbd 0x1cc09b4ad5821e 0x214a56cc0c115af)) (q (w 0x14f40ba4adb8212 0xf944114add83d2 0x2b7e08582a89047 0x10b621683af0745) (w 0x2b862e883b90b31 0x176c193897b11ed 0x1b2c2d2497b8bba 0x69c0a746cb8bb6)))))) (q (q (q (q (q (w 0x1bc41b98762834f 0x2b961bc876895c7 0x1b2e28584cd0d95 0x2b9e2b68929100d) (w 0x1b7c574c0730011 0x87c169873103d2 0x30c35782690ea2 0x9a414e813295d7)) (q (w 0x1cc416987510186 0x15dc365876f0a66 0xabc3b58aeb0ee2 0x53c0e381c30ee6) (w 0x2bb61b8876895d7 0x5cc577c019026d 0x15dc365876f0a66 0x2bac12b8ae70ee2))) (q (q (w 0x16f4135827f0186 0xabc27684a70ed6 0x2142365c773047e 0x187439f82d115b2) (w 0x14cc18b46cb8d96 0x2b6456e806b10de 0x18740a781c3038e 0x8fc3658283050e)) (q (w 0x21be56c80088d97 0x187453482a90216 0x2b7639f82d10ea2 0x2bae05e81070271) (w 0x2b740d681e510de 0xb443a8861d0d96 0x1bc57446cb8e7e 0x1334299876e90df)))) (q (q (q (w 0x157c36e86c90b4a 0x87c3b88577093a 0x1dac13585db03fa 0x9a436582830ee6) (w 0x281c3a882d30e62 0x209256ec6cb0186 0x20963b883850aee 0x9a2574c0a704d1)) (q (w 0xdc43b14af18186 0x2bd6378876915e7 0x267257bc0c30265 0x1d9c39185610892) (w 0x1abc08780fd0ee2 0x109a4cec0ed0bba 0xc9c224855f1366 0x1d9c3918577093a))) (q (q (w 0x1abc08780fd0ee2 0x21bc39882d30ea2 0x4dc07685dd1062 0x2b7457881fd15ee) (w 0x1b2c14180c30ee6 0x2a443749b38ed6 0x2b9a56ec133026e 0x1dc42cf85bd04ae)) (q (w 0x8dc5734af18aee 0x15dc3b88af10516 0x61427684a70b7a 0x5d2578c59f1366) (w 0x29ba0bac61d15b2 0xe3a537c2e9070a 0x1774499843d0886 0x248c485865895f3))))) (q (q (q (q (w 0x1d9457c837b07b6 0x5443b5849d14de 0x1dc2485c32706b2 0x167c4858a6f95ce) (w 0x26cc36582570186 0x16f427684a715e2 0x2bc603b81729217 0x2bc257cc1371176)) (q (w 0x2be43b14af18032 0x1b2c0c280c31216 0x59c398490b9366 0x4343a8800905a6) (w 0x30c52c8139021e 0x5cc56d886e94b3 0x242c3b38a590032 0x1b2e4d981850d96))) (q (q (w 0x1b2c3b9828302e9 0x1bc20bac9b3030a 0xb4442846cb86e2 0x214630e873f02d6) (w 0x1cc443382d30ea1 0x1d42485c16902da 0x1cfc0b582d110ce 0x5d20b5c90b0c3a)) (q (w 0x5d40b58af710a2 0x242e3ff875090a3 0x1d9c4d9c3850ec9 0x13ac087899d1556) (w 0x7f4264852f0266 0x1abc3b8857704d2 0x219c09944eb8ee6 0x12ac275801b14b3)))) (q (q (q (w 0x13b4141827f0d5e 0x21ba275c17510a2 0x13ac56dc61d10aa 0x29c48344eb8ea2) (w 0x1cc41b3886e95f3 0x13ac16882d30e7e 0x21bc30e44eb90a2 0x13ae27580c3017a)) (q (w 0x4dc061853d0c39 0x18720bac17509d6 0x2b9437844eb94a6 0x6443382ac90a3) (w 0xe1417a4ae584ae 0x26743b3801b06f6 0x1abc3b8810f10ce 0x15dc099826903fa))) (q (q (w 0xa0c3b986af0ee2 0x1db40d584eb15ca 0x9fc13d814f02ea 0x1cc416987510c3a) (w 0x1dac174876485eb 0x2676365876289d7 0x2092572c3790edd 0x2ab43b282e90d16)) (q (w 0x1d8c2ee85db095a 0x9a40a882b90892 0x1daa345c2d10e7e 0x1dcc134868b02d6) (w 0x1d9c168873f0506 0x2a408488590e46 0x1bc43780a701f2 0x4cc09b807700e6))))))))) (q (q (q (q (q (q (q (q (w 0x14e430e42f585ea 0x5d43b682f50186 0xbd611f82a482eb 0xb1428e8ae104bd) (w 0x6ac16282a5043a 0xa0c13f8751029e 0x1cc430e82d304f6 0x97e0ba87750a72)) (q (w 0x1a2e2ed83851045 0x2802336c7eb0cd9 0xebc1cf4823858a 0x2bac0f2861c904b) (w 0x239c2cc48598436 0x53c40781c511cf 0x2164113828304fe 0x5d43ba82a9054e))) (q (q (w 0x1d8c29d876a90b3 0x10a42d28327099a 0x1af436e866f0d92 0xe1429085610ede) (w 0x19641dc87650baa 0x15d431e85991196 0x7f43b885dd0bb6 0x4fc345463d8ee6)) (q (w 0x119432c87690eca 0x39a345c43d076a 0x11d416f840d004e 0x27421685250d16) (w 0x53c31e85d30ba2 0x89c141827f0ee6 0x1db40ba877504d6 0x1d9c076877104be)))) (q (q (q (w 0x3044d186f10e46 0xd4c2998526804f 0x203c2e985d10362 0x149c29981b08a4b) (w 0xb741dc85d5038a 0x69c30e463d8a4a 0x18f42cc8283050e 0x3f401382a50a4a)) (q (w 0x219c085810f020e 0x97c0ba877510b2 0xa940858524804f 0x9c11b8243054e) (w 0x9e12f81750eea 0x219c14f807303d1 0x7a40358634834f 0x14cc3b781d3106e))) (q (q (w 0x62c0c2827f0c3a 0x5d43ba82c5029e 0x4e2143c027047e 0x7940d68aeb0566) (w 0x18740d382870567 0x53c0c5827f030a 0x1dd4013823f058a 0x10c09c402782ea)) (q (w 0xacc30e80c30da2 0x69e437813482eb 0x28bc35a827f8c3a 0x5d6013825f02ea) (w 0x2b6430e8aef0d5d 0x9c0ba88670182 0x240f38ae8804f 0x1cc436f8ad9026e))))) (q (q (q (q (w 0xb4439f80c305a6 0x30c09980270ea2 0x9c3a882d10e7e 0x5d60398138804f) (w 0x165a12fc23705e9 0xdc445f428791ce 0x110c222872e8567 0x1bbc1bc875685eb)) (q (w 0xde437745978eba 0x1a2e4cc8aac8c7b 0xa840048aef04d1 0x1af60618047020e) (w 0x2bc236ec0d7026d 0x5ac55642ff85fe 0x9a40c286dd05fe 0x35c00480a70152))) (q (q (w 0xbfe347856c82d7 0x2952377c32712f9 0xfd4388472f8bb6 0x1b640b548598f42) (w 0x5ae06b813301ae 0xa340b3823704d1 0x6ca36cc0271216 0x242c03981e90a72)) (q (w 0xc0a4818b030a 0x16bc2b541b38db2 0x2b5c48546d987ae 0x1cfa0b5c0d702d6) (w 0x22fe3a882d185a2 0x239e3ab84450e41 0x25f62fc86870941 0x220e24b83ff1105)))) (q (q (q (w 0x24324ccc681098d 0x5ac45f4a2f8732 0x29560838a7682d7 0x1bfa53bc42b0edd) (w 0x23d419e4ae186de 0x3540ba4ae98876 0x2bc60b3826882eb 0x4dc09a80d510cd)) (q (w 0x5ac57dca5510de 0x41c577800895fb 0x5ac12b82ad0216 0x2bfe57e861d01ae) (w 0x19c580c0690011 0x2c161b888309607 0x1d400d8a7d0d15 0x4cc085810f0012))) (q (q (w 0x35c57f8a070d5e 0x4dc0b58afd0c3a 0x1a2e57e861d01ae 0x2257fc10f0551) (w 0x9a2583c0430036 0x42c15080091246 0x35c1ed8b07100a 0x29540b5492394aa)) (q (w 0x2bf448f861c960f 0x6c4281856c9613 0x9c146814d0486 0x53c0d584a69617) (w 0xe8c585827d12ca 0x61401083d9075a 0xa84004826902da 0x2c1c584810b021e)))))) (q (q (q (q (q (w 0x187406b868b1246 0xa9a0b5cafd02d6 0x19341af42a1844e 0xdc437e464d8bba) (w 0x1de41b886f68d17 0xa8645182a08dfb 0xbd439384510f45 0x1c9e1b8877885eb)) (q (w 0x1c0638285770e01 0x42c09a80430551 0x2bf629784a69247 0x89c1564b078a5a) (w 0x4d453982a69613 0x2c2e2c485d094e7 0x29ca32fc65f1479 0xc8c1c349239246))) (q (q (w 0x2b6438543238652 0xd4c29343298c3a 0x29ce16082a48a4f 0x4d2014c029011d) (w 0x42c09a4b0d90ce 0x1c2c56d8aeb0012 0x41c09a43298652 0x2b9657286f095b7)) (q (w 0x4ca575c0fd04fd 0x25a43b440db81b6 0x19ac41e836f0792 0xba4193866b884e) (w 0x14fc3a6876b0e82 0x2d42ee85330a7a 0x1d1409b85390eda 0x3b457d8743021e)))) (q (q (q (w 0x11141c74b0f8c3a 0x1d14587838f887a 0xe3c3354b0f821e 0x1dbc3b5832705d2) (w 0x1774299853d106e 0x15cc3b8466b83a6 0x19aa589c37b1623 0x43c3b38329016e)) (q (w 0x3b45878afb0eca 0x14e43b643298c3a 0x187443787230652 0x261a13fc27f15d6) (w 0x1be43d443298aea 0x2b84379466b8ef6 0x19ae33582b38566 0x2ba2379cadb04fd))) (q (q (w 0x11ea37cc0071192 0xab223dc2d905b6 0x1bcc13f810703ca 0x28c09946f38c3a) (w 0x9fe13f81070de6 0x1252379c2f51121 0x149c2e9489188f6 0xc640c445278ba2)) (q (w 0xc4256dc5b50b6e 0x6ec0be82310692 0x178c2a685c30b82 0x8c6266854c8377) (w 0x13a2188c4e10aa9 0x1742274c5550a5e 0x109a570c5950582 0x22bc25a4aeb864e))))) (q (q (q (q (w 0x26fc0028306915f 0xb242e949bf8746 0x2c560d184f4961f 0x1da258bc4dd05bd) (w 0x1fac3714887910e 0x3cc4c647eb893a 0x9c074498d85a6 0x1d3c1f487089633)) (q (w 0xf941f487129637 0x1c741f387ac8e27 0xfd438747138e26 0xf9c2fe470f8f16) (w 0x3341b345fd8eca 0x35c56e83d6963b 0xb441ee870b0bfa 0x159c05582288bfb))) (q (q (w 0x25ec3b64567847a 0x20dc3b784490572 0x14cc3b387750a72 0x4e4086858901da) (w 0xa3c43780090452 0x1e4a4bdc23d05a6 0x10d2387c7130e1e 0x253a389c4550666)) (q (w 0x1c5a56ec3d3062a 0x1eaa58fc7a707ce 0x242a590c71b07ce 0x20822fec28f0bfa) (w 0x59c58c8137013e 0x22fc061826704c6 0xa3c485802707ba 0x103424b45fd8bfa)))) (q (q (q (w 0x28f451c8562881b 0x219c4024821870a 0xf4c18a85b8917f 0x1b9606686e49473) (w 0xc9c24e866d0851 0x74c41b466d8bba 0x10f421b86f29633 0xfe01f805a9647)) (q (w 0x244202dc4590929 0xf344c0445987fe 0x10b6054842c9223 0x23da31dc5e10c75) (w 0x120c51e48f78bc6 0x28f606089a29303 0x279a578c0d915e1 0x101451c49e7890a))) (q (q (w 0x46e242811a9473 0x1fc237cc1090df1 0x178447f47f18bce 0x1a7e242869e91ff) (w 0x21e249dc4851275 0x121c34848798906 0x11fe23f899e8d23 0x26f24cfc483147d)) (q (w 0x1c54749bd8bce 0x1aae24286aa947f 0x2682421c4871085 0x24a448149a1890e) (w 0x26d600b89b49207 0x1cba547c16713f9 0x10f421b472f870a 0x2c9e24e84b6964b))))))) (q (q (q (q (q (q (w 0x262e09c80031315 0x2ca63c383710e09 0x2cae37583710e49 0x12e2596c177092d) (w 0x14cc4854b2f85d2 0x210a599c28f1663 0x1d8c5748767064e 0x1db409c805d00ee)) (q (w 0x8a400281729087 0x2cde11c8262966b 0x99a59cc30707b1 0x3e44834b3b802e) (w 0x2b6e0b48ada967b 0x1dc259fc1e7026d 0x99a421c0a71086 0xe143364adb95b6))) (q (q (w 0x3b441d87710ece 0x59c12b81390ada 0x1a3c168815103ce 0x1d9417485390eda) (w 0x242c29e876b02d6 0x19b61698837051e 0x1bc10f80ab1085 0x3fc3b3484390de)) (q (w 0x13dc15c83270e46 0x198430188cf052e 0x142c1bd83c50cca 0x203c11487750ad6) (w 0x7a407680a70332 0xba40fe88430272 0x19b43b2814f04d2 0x2b6c0b5827d0502)))) (q (q (q (w 0x1dbc16885fd0bba 0x1a3c16988371666 0x14e43b6853d0ed6 0x4da114c28f1216) (w 0x9a40b587651086 0x1dac16885fd04ce 0xa3c48585390a7a 0x25ec07d8722852f)) (q (w 0xb440b380a70012 0x21e2336c28f1216 0x1d94174893b1626 0xc9c336826302d6) (w 0x4e4076883b0ece 0x8a414b81e702ce 0xb4c41b82d10bfa 0x1db429e876b0d1e))) (q (q (w 0x8a6147890b0a72 0x1d9c193838f084d 0x3b407d810d0e46 0x197443b81350bba) (w 0x21bc00482e90792 0x34c06b80cd0eca 0x1dac3b68229016a 0x242c41b853d0a72)) (q (w 0x17f4169828f0bba 0x184455c422985a2 0x12e42d4815104d6 0x198432d87e90d92) (w 0x176c21d837b078a 0x133416885fd0bba 0xc8429e876b05d2 0x14e43b683270ece))))) (q (q (q (q (w 0xb4c41b828f1216 0x34c0d98ab8852f 0x434084800902ce 0xc9c3b382970367) (w 0xb4c41b877305a2 0xa3c48585390eda 0x242c0d982d0852f 0x26a41e441b3851e)) (q (w 0x1f6c43786c90cb6 0x15ac2b98575014e 0x24ec43c877106f6 0x177407681b30ece) (w 0xba434787730bfa 0xa3c485853d0ed6 0x6ce14b82d3106e 0x242c16880cd034d))) (q (q (w 0x210c13441a7851e 0x6cc0d3813903ce 0x1dac29c82d10bfa 0x69e147890b0a7a) (w 0x35c0d9cb3f04cd 0xb440d3876502d6 0x1c8a0d3c28f1216 0x69c3b74297827a)) (q (w 0x1f220d3c2291666 0x4da114c7b9099a 0x136c2da438f80d6 0xb9e17383868b53) (w 0x222eec0d30011 0x20da2fecab902ce 0x17bc09b42d385a6 0xb4e1b782d28cb7)))) (q (q (q (w 0x196c43781dd1639 0x7763ff81a705a2 0x224016831b092d 0x1d8c1b986f103ea) (w 0x4dc01e80c30a7e 0x1da40378003026a 0x1ffc16981a705a2 0x13343e3403d83ba)) (q (w 0x33409c41a78f6a 0x1e5c4c0878a83bb 0x10a2168c7ab03eb 0xc9c27c42d3864e) (w 0x19b60b582628cb7 0x1dba3d5c4430ee9 0xf63ff8533007a 0x1f9a18ec31d0059))) (q (q (w 0x874573427784ee 0x1f1e29085d48f6b 0x1ffe2908287142d 0x77a421c4cb0aa9) (w 0x60c4fa487988d6 0x95c152493b9436 0x84c0a7497b83d2 0xec61d8859a9437)) (q (w 0x2b6e3e285770f81 0x129a573c1770921 0x2c6c3a14b138a7a 0x2c6e26685a48e87) (w 0x19f2599c3950ad5 0x12a4283467d8672 0x836106848e8953 0x98a59fc21d0549)))))) (q (q (q (q (q (w 0x2d0610e89f5003a 0x740b08a1b04c5 0xa1e14385d0803b 0xf5c1ed83131249) (w 0x2d161f489809687 0x149c1438a3b0b31 0x2cee00c8b3a9477 0x166e10e82130b35)) (q (w 0x18ea592c37b1649 0x171231dc5e11282 0x19bc36a84250652 0x16e2194c7f90fba) (w 0x1f7a5a3c5b5149a 0x1f7e13983e9016e 0x53a128c20904a1 0x2d2e13e8b498502))) (q (q (w 0x24d25a6c2c1054d 0x12c48e495f92be 0xa242db491d808e 0x27ae4f5882c969f) (w 0x174a5a8c6e70add 0x56c3a049199232 0x1ae42af4b538efa 0x82435cc49d162a)) (q (w 0x157c35b81d496ab 0x2d5e2c485b48d6f 0x2d663bd83270f2d 0x56c58a88d9049d) (w 0x236610482d5093a 0x13641a383a70d29 0x158c2af830f02fe 0x75425b84bb09f2)))) (q (q (q (w 0x1f5c24e81a311b2 0x22ac31688cf0fd2 0x56c104824f0c52 0x4f437444d985aa) (w 0xf45544629827e 0x1a5655385de8c5b 0xe5447a8b43086d 0xc5418c87ca8faf)) (q (w 0xf42f186e291b3 0x75401981b891eb 0xf44a4403383b2 0x25260d58b3e8373) (w 0x2212103c20704a9 0x11ca553c8870b2a 0x156092812100aa 0x1b12239c385153d))) (q (q (w 0x8bc10785830c4a 0x18960f8876e841f 0x20043a5815b0f61 0x62c0fd474b83b2) (w 0x1ec62858b1483f7 0x6c254fc21d0add 0x18ca554c68f0a06 0x18042134633829a)) (q (w 0x112e22586468c03 0x3f4323c9230265 0x112e227844a9247 0x113e138826d0bf1) (w 0x214a2fcc1010011 0x1ac09a485381f2 0x2d7646784f496b7 0x1aba5afc0fb0d35))))) (q (q (q (q (w 0xf43ee4b618032 0x142c5ae88f496c7 0x292e52585de96cb 0xe7a340c6810819) (w 0x109a5b3c5731252 0x270a5b4c5c709e2 0x11b424a49c390ee 0x2db622282ba96d7)) (q (w 0x174a4f6c57513d9 0x8240dc4b6f8b12 0x2dce15a85f096e3 0x155258dc5e71635) (w 0x54c1274b7594c6 0x68c4714b7784e2 0x115459648e3807a 0x2cb25bdc49516f3))) (q (q (w 0x88a5bec49508d6 0x163c2e94b7f8156 0x14d425584c89703 0x2e160d182909707) (w 0x17424dcc1f91371 0x158a5c3c243047e 0xc640c74b89893a 0x26da0c7c85716ae)) (q (w 0x215c5ab8b6f0632 0x85e10b89c89717 0x2002354c6a90a2d 0x2b0630f803d1582) (w 0x124246ac32711a9 0x2b2c3ba48cb9196 0x27960d689e4971b 0xb3a5c7c3790f89)))) (q (q (q (w 0xb3e15382ad0386 0x1eea518ca3106d1 0xba445c4b9186de 0x2e561dc859a9727) (w 0x1c9e24784430e4d 0x260a3c4c7890e15 0x147c2ea4b978b12 0x53a5ccc9b705be)) (q (w 0xba43f54b9b83f2 0xb143e34b9d82b6 0x1b3621e86cc973f 0x2e863b180610de1) (w 0x2e8e38284430ded 0x109c21180970bd9 0xd6e032806306b6 0x1f1a213c1fd0371))) (q (q (w 0x3cc39247c78596 0x122c2124ba58ef2 0x2e9e26d85b88917 0x2d360a78a1b1699) (w 0x3925d4c1eb0121 0xc1834bab815e 0x2ebe1628948975b 0x1caa4e9c0b513a5)) (q (w 0x5b40044bb1864e 0x56c5974bb3894e 0x4be034812e965f 0x1e02474c8e90b71) (w 0x20323c0c77f0a16 0x2ed62b5856d0156 0x19c02681f70119 0x3d407b85f4809b)))))))) (q (q (q (q (q (q (q (w 0xdfe1bf86408beb 0xb9e1e382e70791 0x1dba5dbc4450e45 0x56c59344ff89fe) (w 0x1a2e345877e9773 0x15b25ddc3e50db5 0xfd43c24247848e 0xfd437447858e1a)) (q (w 0x123c3c283710e06 0x1c1c0a086ea8dd3 0x27c05846298c52 0x1c7c1fa87c8813f) (w 0x1c9422887868dd7 0x123c2218b288e0f 0x1ba422186ea8f0b 0x1c7c1f38794977b))) (q (q (w 0x1e165de87848f2b 0x2ef6386813d0e49 0xdbc38c813d0e59 0x3f41544bbd977a) (w 0x1e1c3c085c6977f 0x49c1dd80b08f03 0x15142d140b18242 0x49e37087d11286)) (q (w 0x1b421ddca571305 0xeac11945038a06 0x1fc41bb83490fa2 0x151648086e1099a) (w 0x2432368c0170d5d 0x1e1e13383db0042 0x201a3e8ca5712dd 0x288c2ce48079446)))) (q (q (q (w 0x1e8c42c87269447 0x1ba637487851746 0x1c9e3e288ff0f81 0x1c1e247836f0e0d) (w 0x1b1c4fe80211531 0x1f0a3c2c3d707b2 0x1c043ed47278e4e 0x1bfe38187e50dfe)) (q (w 0x106a380c7e10e0d 0xc4e1eb83db0626 0xc12381c8e70ea9 0x49a182c01f079e) (w 0x1c6c38885770886 0x49e38f871d0e32 0xb5a10ac0bf0429 0x160413c863106ee))) (q (q (w 0x1b243ed87ef0afe 0x9e63ee84cd06ea 0x15fe4ab8b3514a1 0x23721b0c49d06c1) (w 0x2b322c0c3210346 0x18c63ee86750e0e 0x2ada383c50b1285 0x5cc0018b3b022a)) (q (w 0x35c3c38267072a 0xcdc0044719931e 0x1c165c787048e3b 0x3ec3d1cb3b0011) (w 0xaca3f0c133026e 0x216609a87e580e2 0x17764c785dd0fc1 0x2ae23f0c0671529))))) (q (q (q (q (w 0x268a46ec00902da 0x2ef448048e781a6 0x255e2bb87f09287 0x2236ecb030db9) (w 0x28de0208079146e 0x4cc09b80410229 0x2b360848906956f 0x4da59ac0fb0265)) (q (w 0x28de06b8133146e 0x19b218ec1950639 0x2c6430e466d81ae 0x18960e986249677) (w 0xa52149c03d0525 0xf41484295807a 0x200601e88008523 0x257a5b6c47d16d9))) (q (q (w 0x179c118495f8426 0x25c623289708463 0x1ffa59bc23f166d 0xf430047ff829a) (w 0x2d461108b508c03 0xa6241fc2d5107d 0xf43a54299807a 0x292e01e8a4a8e97)) (q (w 0x2e7223ec47d0cbd 0x12141ad4487890e 0xb9e24182e686b7 0x2dda128c03d04a1) (w 0x1214575465f85aa 0x2bae01e8b84890b 0x20824b8c58f12e1 0xb5424344838906)))) (q (q (q (w 0x20860228ab4890f 0x225bbc3690a81 0x1bfa5c2c71d156a 0xb744f846ff86f2) (w 0x27c657483a1075e 0x5c5c7c8210011 0x43c09a8133120e 0x26d400d8a7c973b)) (q (w 0x2ab44c5890c94fb 0x2e8e079872a9317 0x4dc02082f70f45 0x20823d1c0d70266) (w 0xbdc46e4821800e 0x2f0e5af80089783 0xcea241c49d0905 0x8c219dc4a90a6e))) (q (q (w 0x23fc1144bc58d62 0x115420642298fde 0xba43cc440d892a 0x25f23ccc3c91302) (w 0x142c3d880b31012 0x125c47889309013 0x23fe10d800891e3 0x1e722cbc03d0b2d)) (q (w 0x1c1436484430dfe 0x69a37fc7dd1202 0x16920d3c7ef0452 0x69c39341bb8376) (w 0x8a62a287b8834f 0x60e52881830afd 0x199c14989890575 0xe54219457f8fc6)))))) (q (q (q (q (q (w 0x1c9e4e882de8e0b 0xa623dcc3dd1361 0xf943d449318346 0x8323c8c7c30f22) (w 0x5ac3d1420d88a2 0x1c6c2668ab082d7 0x1edc37587d30d92 0x69e0d387dd07ea)) (q (w 0x3442b783b70625 0xc4e1cc8a2b043e 0x221dbc0d110c5 0x834391471b80ce) (w 0x2d7c3b787750ee2 0x19c378420d95ca 0x8340a087b7826a 0x836004870b0216))) (q (q (w 0x219c37f8b850565 0x2ad237fc4890e1e 0x240431882f5066e 0x1dc23e9c10b16be) (w 0x22431c77512ae 0x1c3c10686ff0fa6 0x50437846ff8912 0x2c34093871b0fa7)) (q (w 0x1c3c10686ff173a 0x1bfe37281278912 0x10e24abc107120d 0x18c43798337021a) (w 0x240421e848916be 0x1dac431876e866f 0x281a431c90b0c63 0x69c197820d019a)))) (q (q (q (w 0x1c3c43186ff04d6 0x1ac15941a78912 0x33408381391092 0x255c4378b0c841b) (w 0x69c1068126865f 0x69e01e8750824f 0x12243878631024e 0x27d40f1892e824f)) (q (w 0x1a3c17f87b51206 0x257c48141e3843a 0x83610e87d9094e 0xbfe10e87ed0d5d) (w 0x2437fc10b0419 0x23f428186b49093 0x212400386c70142 0x49c281c1e305fe))) (q (q (w 0x1dbc19b87fc9093 0x8a65658228866f 0x1c3c42481a7066d 0x24e421b43378912) (w 0x52c0b9492f8736 0x1c044038a2304ca 0x129c49780a10206 0x87c1cd856f0ae6)) (q (w 0x1dbc11483370012 0x49c42481a70aae 0x22081c4890e1e 0xdbc58c41a7920e) (w 0x40e3b781030453 0x250a132c0670fc9 0xbd402480b51462 0x9943098135026e))))) (q (q (q (q (w 0x122438787f90cc6 0x4343f0885884cb 0x2217ac76504ca 0x1d4401e82f50c4e) (w 0x99217ac1270a06 0x18a2132c06f152a 0x33459e813700d6 0xf417a82650012)) (q (w 0x40c28187650ea2 0x3442294103824e 0x1b7c00441278436 0x189c17ac0d704cb) (w 0x2a455643378206 0x4dc099807710de 0x40e081833701ae 0xcde085893715c9))) (q (q (w 0x9c19b86e50011 0x18c419bc1030186 0xf5c4f784528a07 0x1dc43b285770196) (w 0x1b7e1f283dd0eea 0xcdc081893d1156 0x142c0dd46e58a06 0x1dc43b684cd0aee)) (q (w 0xfac29c876b0eea 0x1f7436a86c90d5a 0x1eec1bd8a048377 0x1e4429c80cb07ae) (w 0x6ec3d98adb0f82 0xcdc28183dd0dca 0xbfa0ddc1030912 0x40c0dd81e30186)))) (q (q (q (w 0x96a19bc8630377 0x15dc2b085a502a2 0x1dd43b884cd111e 0x32c3c2425b8ed6) (w 0xcdc1ee83e50eca 0x18f219bc1bb0206 0xf43ae80c3071e 0x6ec19b86310a07)) (q (w 0x1b3c12d45a58206 0x24f437086c91156 0xf64170837b0fba 0x1d9406583dd07ae) (w 0x1694081850307ca 0x96e3b783370376 0x242c061838f0b2d 0x14dc3b643378912))) (q (q (w 0x1d8c35880b30a16 0x1d441b788f504f2 0x92406e876b0eea 0x40c0dd83370e62) (w 0x142c0be8bc48167 0x1db413c889f11ea 0x14e43b587750ea2 0xcdc06e82490166)) (q (w 0x2ce3b781030376 0x242c29f838f0565 0x3d42f6417d8196 0x223c21285f302ba) (w 0x1fe43f4866f06ea 0x1d9c47a802f0886 0x1dac3ba87510012 0x28ac1f883eb0e62))))))) (q (q (q (q (q (q (w 0xe541ec82e106f6 0x1d940be80cb07ae 0x96c05983dd07ca 0x20da13cc1030376) (w 0x1d9c3b684430d56 0x9e429c81d30eea 0x32c1eb839506f6 0xf741f2876502fa)) (q (w 0x40c0dd825b0166 0x2d7c5db40b38ede 0x3343b2800908fa 0x281a081c0b501ae) (w 0x240bec21b0fda 0x2ad20ddc13900ce 0x96e3b3836f105e 0x35c06681030012))) (q (q (w 0x219c3b88ae50376 0x4d438d86f08207 0x219c08181410c4e 0x40e4338af70e16) (w 0x40c1f2816b0ec9 0x2d9c2e584388207 0xab4253804b126a 0x42c0ddc7d9054e)) (q (w 0xbfc33680cd0012 0x40e0598103043a 0x9e615482c51699 0x4ca159c44508f9) (w 0xcbc0814337820e 0x40e3b7803d0ea2 0x1d943b882b304b5 0x6ee10e81ba84b7)))) (q (q (q (w 0x245af872304b6 0x2d443380cd01ae 0x1c2c1fa83790de2 0xcbe433893684b7) (w 0x1d8c433806d0271 0xde4378825b06de 0x219c163864684b7 0x1c2c12d813d0e46)) (q (w 0xfae4338af684b7 0x9e613c81a91699 0x96e05983eb04b5 0xa9a0ddc0070375) (w 0x96c3b743eb91fe 0xfc61bc87b684b7 0x1a6c23ec7d30e15 0x1b43fe450395ee))) (q (q (w 0x2406681390856 0x139c3b643f187e2 0xdbc3b1853706d2 0x1b8436784cd0a8a) (w 0x1d9c1ca8a9889cf 0x32c1eb837b0916 0xf941fa87650e16 0x1fe433784e707ba)) (q (w 0x104003876b0b7a 0x1c8a245c0ed0092 0x1db2273c44501f2 0x1d9c3f98a5f0b02) (w 0xdbc21e876309ce 0x2a42de89010a8a 0x1d92273c93d11ae 0x14fe1ee83e507ae))))) (q (q (q (q (w 0x2405080a909ce 0x1dac3a887310916 0x30c09e870a8917 0x10407d81370e46) (w 0x2db2245c48b027b 0x1c8c3b88765070a 0x1d4407c898f0f46 0x1fbc337826b0ece)) (q (w 0x2a429f81090ff2 0x133424580090142 0x40c12d83f10ed6 0x15ba059c76f0166) (w 0x8a405941038722 0x8a610d82ac8167 0x240412dcbb70ecd 0xfc623184368723))) (q (q (w 0x1db43b382d30ec5 0x2cf403b898a85a7 0x2445981370152 0x1dba03bc7650bde) (w 0x1bc40240b38166 0x24043dc84248917 0x832273c7f90cde 0x2cc3b945818376)) (q (w 0x4e458286f08167 0x1c15980b5065e 0x2bca159c7670ee2 0x2d7c197c6f10a62) (w 0x1d941f282b30e46 0x4a61de81288567 0xace2c082b30165 0xe8c16d83ad1671)))) (q (q (q (w 0x1c417f8aad077b 0x1c402848b01ae 0x1b7c38540718566 0x3340be42b387ea) (w 0xe145c4417d8012 0x1c6038817c8917 0x1dac3b887eb0ed9 0x2cc299807082fb)) (q (w 0x160657b870c80e3 0x24322cbc0d71531 0x2bdc38b43bd877a 0xe1c177876a8b4b) (w 0x1d941e483c7061a 0x4e4033899c870f 0x11041c380b50a62 0x242c3fc86631202))) (q (q (w 0xe1e017876507ca 0xa64157842111bd 0x18c621e81a311c6 0x35c22981fd0eda) (w 0x192448087510eea 0x242c398893d11ae 0x20c4402463d80e2 0x19b657b86ea8c93)) (q (w 0x19262d286ab0c91 0x192632484430cd9 0x16062c086ab0b49 0x14c42c086310b49) (w 0xdec0fe87510c92 0xfd406b853f08a6 0x235c0598387000e 0x1c44858731127a)))))) (q (q (q (q (q (w 0x1c405983870c7a 0x2ca038c0b30a66 0x69c03883878a5a 0x69e363857280e3) (w 0x69a2c0c5ef0265 0x169600481a7843e 0x1db2038c0710ecd 0x1c55a46318a5a)) (q (w 0xfae57f83eb0096 0x1db231ec91f1739 0x10f444a88d706c2 0x2404370893d0a5a) (w 0x1c21b0c76b0ee2 0x27343b2463d8c7a 0x12bc3b683c50672 0x10e41bd8a03093a))) (q (q (w 0x24042d1843d086e 0x1d445b186c90aee 0x1dd415987f90cc6 0x1dac37088950ee2) (w 0x14cc31e80711216 0x8f452e42b38166 0xacc1b08070847b 0xace31e890b0166)) (q (w 0x1d941ee83b70b2d 0x1c431e82b307ca 0x22159c0b30a66 0x1c743b1420d841a) (w 0x1fe433183c509d6 0xd86485876507ca 0x2ca257c4eb0ec5 0xe5410683610a66)))) (q (q (q (w 0x10dc21c837b0736 0x2a7a1b0c0710566 0x834153839b0d32 0x35c1eb4597843a) (w 0xf741f28765072a 0x1c4159863d9202 0x165c4858361087a 0x14cc03882b306c2)) (q (w 0x24740dd43618166 0x87435a852d13b2 0x10e402281388377 0x198c3b283c7016a) (w 0x6ec48583950ff2 0xf94004843706f6 0x10dc1cd83950eca 0x2cc03882b306c2))) (q (q (w 0x165c21e863c8b2f 0xd8405981bb1216 0x2cc29980710566 0x1c4085886500e3) (w 0xace06b87648377 0xd863ba84510e45 0xe422cbc5310779 0x209c0dd80b31662)) (q (w 0x35c2cb463d80e2 0x2cc31e83e50eca 0x1d5439787208b2f 0x1d941c8803d0ebe) (w 0xefc03b84528723 0xe4405080a7000e 0x2a429f80ed01f2 0x6ec03885970142))))) (q (q (q (q (w 0x1dc41c807080ef 0x1de03b80710212 0x1dac3a88ac50ee1 0x2a442741bb8eda) (w 0x129c03b807111fa 0x1c0c498872a8723 0x2d9c29fc1fd01f6 0x3b425384890012)) (q (w 0x1cc43b38901088a 0x165e3b283e51216 0x15c42ba87f51775 0x165c05380a10152) (w 0x14cc3b284a71216 0xe4403b80710166 0x169429f84528ae3 0x1cc425380ed01ae))) (q (q (w 0x3b406b84e7088a 0x242c244857100e2 0x14cc1c880770ece 0x2a42b940b38166) (w 0x20e40594391814e 0x1dc253839100e2 0x22038c38700e2 0x1de03889070a06)) (q (w 0x4f42f786050011 0x196a059c07700e2 0x1db41c3c763093a 0x1bc2273c7710ece) (w 0x1ac09fc723027e 0x2405080f9026e 0x2cc0388077027a 0xdfa03bc77300e3)))) (q (q (q (w 0x80c0aa40b38712 0x55600289fc827b 0x2d02101c0d30265 0x1453f437f8f6a) (w 0x14fe0028a7c8a07 0x18422b8c10d1095 0x163c0814597821a 0xfe4488896e8207)) (q (w 0xe642b9458f8802 0x86c4ec45a5843e 0x1c0898ab48c0b 0xcce19984328c7b) (w 0x202a324c0450269 0x344543466d821a 0x244c889968d63 0xe5c46644ab8956))) (q (q (w 0xcce1998926872f 0x22fc10e810b10b5 0x1b9636e8a368dbf 0x268a375c10f0c8d) (w 0xeb4493470181aa 0x1c760678a2c8e07 0x275a390cba50529 0x2a5c3e5472f821a)) (q (w 0x64c2fd856c8eab 0x8c3ee45fb8b6e 0x1e163c4873e8ebf 0x1e462f385e10f89) (w 0x1e8e00d801707b1 0x1dd428585e30ddd 0x1c8c3b3876d0ec6 0x1f0a377c0230ede)))))))))) (q (q (q (q (w 0xc1a2f0c5e10bc6 0x35c40283d90f46 0x1e8e59487ae860f 0x1802341c0230d05) (w 0xc9c01180f30572 0x1ed6242876c8f67 0xca23dbc36f0ead 0xca6011803d084e)) (q (w 0x2bac27c89850845 0x199c3f183270346 0x1aaa213c0231126 0x2c1c54187b986f6) (w 0x10f41b886f10dba 0xa3c443871d007a 0x125c3b3876d0ed2 0x146a3e0c52d0ec6))) (q (q (w 0x282a28dc02302b6 0x21dc3da47c389c6 0x1d8c011803d127a 0xae407983288f6b) (w 0x1f165c887a68653 0x2b3a3ecc36f0f2d 0x16ca3e0c7c1092e 0x1f76233846b162e)) (q (w 0x193a3f1c8510edd 0xf5c51c85730146 0x1fb62f1876e8fcb 0x1fce2d984bf0ad5) (w 0x14f40b747f587a6 0x1e443e4416f8b72 0x21ec19487228f23 0x1f0421e87670802)))) (q (q (q (w 0x1ed2194c7c110f2 0x2b3a3e4c88712ea 0x1d9a3fec3290a5e 0x129c4b789110f92) (w 0x1d8c29684fe8f93 0xed421e87c9100f 0x1f263fe83290f82 0x17142ba890f0ad5)) (q (w 0xc9c01e84270daa 0x15cc11d809e9017 0x3b41bd86f100aa 0x29ac3da86ab0282) (w 0x1c2c4438769007a 0x202c15780230eda 0x14cc39887690eda 0x13fc2538763110e))) (w 0x1ff43b183b508ee 0xf7419487c90812 0x1563b3843d0f82 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,30829600828698431366184966),(7,6937391252185562137352696987500616),(14,6899911046515666509959),(17,95),(19,12416393279),(20,792726453418598542),(25,50179614501320403205255507223513284614),(30,516155),(31,918845935957803149),(38,132502762168459),(42,5111768929709628531887624732778555),(44,9334975834338937225364),(45,15101288605),(56,614087779472288341232139903070),(59,74961887142613322904117342),(77,8117522241875204046988),(78,121508115734677),(88,56826155056903920744022156),(89,34759827421229969580310534),(100,968386083359498375),(109,7896026203352466604166),(129,1139544310817661106),(141,316947410474810426097557692478),(145,195164521971718),(147,69521167570066619963170950),(148,74054823978158554413744268),(151,84672462856327),(158,2332732137901572505995236178280458),(159,85771571437601),(163,222104838832168),(170,8929061901822569136263),(171,13208413748962376736809),(175,1035947225669755014),(181,14429904959),(183,75264192600716640591208646),(184,123709890977992),(186,118209245298823),(187,136904298930380),(189,891425031574052344718489616454),(190,599233709660650295198338236454),(192,7627077366491404415415201427030088),(193,599232499111769452597506089134),(195,134704738697353),(196,1080992019110232231),(199,76473745663680668939780273),(201,136905573990569),(211,8966153571994233585811),(217,101167352111254),(220,4722789854223926706202),(221,109416715953224384858914863),(223,128452353101016640017219596),(238,100615649910926),(239,123709622509772),(241,9298276039460415529135),(248,95667176218673),(250,846818694760842776950768074774),(253,1080965627274182828),(255,11585118260682304167978),(257,12282183815),(259,93694038682141518159069203),(262,5111781311830436381587432015020166),(263,36272091640008663909163026),(264,34456525915544702910005266),(266,828762948898070675),(267,1139544311555612853),(276,842273747041992851),(280,13577348635934797389872),(281,62476312257366017395436919340032163912),(282,63140926257734053179022696360545189960),(286,139102986346675),(290,1053937981860438159),(291,1094498966950027442),(293,37783396502006285545832488),(296,11437499272096421175318),(301,119857237205085),(303,102816753819818),(306,10067525766),(315,299606879753503323454850826265),(316,9334894775043940892811),(319,12550848575),(323,9335169527061367193780),(328,1414163272303001642),(329,1414163272303001626),(330,1414163272302936090),(331,85768416796697),(332,4722789853673566847002),(336,73146948904731627220058258),(345,12282159190),(349,104575551798932480008347677),(350,972895730300936330),(359,9298001285247925452954),(360,846824135148410040490903928854),(361,104580717454789894455574554),(363,220457719136328),(369,225331384385924658206408327174),(371,6936839127603273488371326264623110),(376,118761685459015),(378,118209782104198),(379,12349530259),(383,73450729886136376067539078),(384,968391031765778567),(386,119310837670039),(387,69521204589668203077492890),(392,1121528814205739184),(393,74962366942651357987012755),(395,16107307087),(398,128103306305670),(401,27506272503543844001349638),(404,5111768926989545437754709089689659),(406,13893034119),(407,16174415969),(408,1058469622188712090),(409,8634067138824709456011),(410,851282596235452572),(411,12550586515),(413,73148720008353628869181578),(416,9187577558973267247304),(422,9335174031210683580598),(423,9335174031209609765079),(429,117580801518802893049028623),(432,138548934877277),(433,1695856),(435,100616455241875),(447,76171477315281164759916679),(451,109415387251655096578826282),(454,34457559077345613054541842),(455,11745280145),(456,133605830647955),(457,76473745663681217957617864),(459,990912328974688403),(472,1135041812513841332),(475,986407080079843475),(477,9003105606939157668054),(478,599232500292500697545736077446),(501,599229175598801197092744413318),(504,1139531116342124698),(509,136903762043084),(510,119311441690777),(518,15101288601),(519,136903761952921),(523,1139547609687875765),(531,8377236837509392865375709563412527),(533,13825351777),(534,133055739748507),(549,1824026575072108616),(551,1842038771873669164),(553,8486326530506415587462),(556,1013431426891849943),(558,986399382491603098),(560,127008090284167),(569,111829918476942290041921591),(571,1135030266232520860),(572,1094495120471548054),(573,1135028616763613340),(574,83572548182049),(575,12618009843415447429145),(576,128658296430691),(577,284758551601751309691830812694),(578,12765628834750780792858),(579,316947410622438421332469669935),(581,111829881547431942942285874),(591,972895730904776839),(596,1090000867967975594),(597,70730536237648054674604166),(599,126458200178759),(611,15101255884),(616,36272091640008665385730100),(617,86322065784966),(618,1013428126947156118),(620,2434173912501107104681488659439663),(627,109416715953217789131284522),(628,9150670557825929183400),(629,126458199138375),(631,15502794769),(638,15034073201),(641,8929206034605582499975),(649,94018647244934),(653,38689426536200734379425806),(657,1085495067303846033),(658,9335151508261589835914),(659,9335151511563211866284),(661,1135039063399309484),(671,8929206034601757237383),(674,174245177351909006016041866308099236151328),(691,134704335896755),(696,14698537099),(702,13245041498890371907606),(703,68626344792006845190309010120823250970),(704,12282183818),(711,623995230382314998365729513623),(715,14698274955),(717,9298262511619103187123),(722,1094498968694874259),(723,114852675792881974466011165),(724,1121530463808970936),(748,136904768684149),(750,1094475876802994314),(751,237503102304318),(752,136355549028477),(758,213856219643910),(759,12282159242),(760,213308745809960),(761,213310893555784),(762,1824007880823758854),(763,224851335921670),(764,842259452384067718),(765,75264635376617605148623000),(766,828762948495360138),(767,15503327311),(768,232760536037143348928926007322),(769,3547451),(770,626468388938756412872705859722),(772,3318049),(773,220455571390504),(774,216059672625224),(775,3187043),(776,11745312907),(777,10537255051),(778,3187015),(779,1914089222441615402),(782,12215238719),(783,3547439),(784,1058448728715903115),(785,10335903790),(786,131951059410991),(787,1035928531287302278),(788,702645114417979425),(789,3449143),(790,11437499272096421175334),(791,3547447),(792,1974378),(793,136351858401432),(794,9664602191),(795,102261762416683),(796,8264992611671437213754),(797,37783396492988639789695036),(798,8929210537655118815371),(799,38689094494807957900247062),(800,3099395317538511470598),(801,218258695880776),(802,3285347),(803,12617998490),(804,13624361099),(805,224306009833544),(806,227808473316528056540720521230),(807,837771247530205330),(809,3481935),(810,3514703),(812,118761685926041),(813,13355924648408021327914),(815,11437526291494759424041),(817,3514711),(819,3383643),(820,45339441025420412311978046),(821,131956429406352),(822,120960977576075),(823,3514715),(825,824256598411174023),(827,123709890822301),(828,120410617757883),(829,3514721),(830,1058466323049701515),(832,15100780697),(833,23287824446),(836,16711950551),(837,1053955572166901857),(838,15436898479),(839,1859759),(840,2170475350252355925755882562535503),(842,38689094494803559316799526),(843,198463056855046),(844,136355885326525),(845,10335953035),(847,32342381650910976496230442),(852,37480832969660159670714408),(853,38689574245281106435366974),(855,1094477526070509718),(856,69521315270132644193656966),(857,8486331036855090684078),(858,1094477526070542490),(859,2353044269853599608671035514503206),(860,287236849716500806075570077743),(862,842273747109109913),(867,1035943925054292115),(869,9664471119),(870,139104059367485),(871,3449191),(872,8965959893569615552647),(873,8633918497494601515146),(875,316950433158366405037593706556),(876,75264598406562216347639958),(877,38690090862203211029659704),(878,118209782104209),(879,8966085996559346000006),(880,230906032537662),(881,233105055793214),(882,8523364136590689583238),(883,1053958323832209555),(884,479159448337125967234458777065634606596128),(885,14698381499),(887,76171182126839191989092411),(889,1135030266030686301),(892,128657558978707),(894,981897978128900186),(895,76171477315283363783172235),(896,14429593735),(897,70730278001255868624650444),(898,1094495670428688586),(899,316950433269073898224575283262),(903,1117015867252736089),(905,8302021236950171861131),(908,40379965858552142959091877301313667228),(909,80274080784518),(910,133605160050835),(912,777492238729148972721857060906),(915,8523368657785053659340),(919,129207382007947),(929,9150548930945954291766),(933,747786514375139103323181146126),(938,73450766923757856256327884),(943,27717009470),(960,7707939643711617773674649356976188),(962,136351656902713),(963,69521167673662056447795350),(964,136349642858551),(968,1135043461646393468),(970,9298122867041077305433),(972,6937153602757642903437406078885910),(977,1135030265225281660),(981,138544975421531),(984,109412398870107956040917039),(985,309517351981630540618521722909),(987,1008908578696323130),(988,63775559833090302382039102),(993,1121528812863414441),(994,1080992568462622799),(995,1139543211641249949),(997,1094495120471548102),(998,118761685925959),(999,139104060383445),(1000,9298276039463033053394),(1001,79171347030041),(1002,15101288648),(1003,1094495120403939478),(1004,1008926170882457679),(1005,13872496542763753201752),(1006,75264635322573860200186013),(1007,316949223900415307494430392345),(1008,14698029195),(1009,16107962512),(1010,616567590146562182669951115450),(1011,3099395317540793450536),(1012,3481959),(1013,316947410622438425180156444710),(1014,16107184253),(1015,38690090808160015501213752),(1016,36574286196931022201487422),(1017,75264635376620353927921863),(1018,75264635376620353927962834),(1019,91277699689437103546294314),(1020,235304079048766),(1021,10268819591),(1023,9335169527061702738093),(1024,11142315338119512449038),(1025,1094477525801844870),(1026,118209782169742),(1027,15772418254),(1028,4237642543515028428393852329292736487647207468),(1030,837771247731761298),(1031,139104596893867),(1032,121504357154906),(1033,16980386011),(1034,1139547611231568050),(1035,15101141145),(1036,16711950489),(1037,1121530463808848073),(1038,14429667481),(1039,13892968602),(1040,73148092724462484783751307),(1041,76473487157030168680571050),(1042,995415378779332754),(1044,10537361542),(1045,16980385945),(1046,139103322218696),(1048,9799065678),(1049,15638208713),(1050,1695790),(1052,120406926311558),(1053,14698111110),(1054,3449175),(1055,38689426680315922522431502),(1056,12654745684133082873870),(1057,132506990280809),(1058,139103053766856),(1059,3416445),(1062,13893066891),(1063,102814740267142),(1065,10537345171),(1066,12550611091),(1067,1139547611231617208),(1070,12550815883),(1071,120409073827982),(1072,842269349062525062),(1075,12550627462),(1076,96217603424395),(1077,102816082477195),(1078,16106922063),(1079,11745247375),(1080,1139547611231699122),(1081,1103503417425625244),(1082,14698602643),(1083,3416411),(1084,1013431426757615773),(1085,16644055165),(1086,1896072624640409638),(1087,1139547611231748312),(1088,16644055153),(1089,16980386007),(1090,16644833409),(1091,16913268865),(1092,990912328639307915),(1093,8929260079443331440723),(1094,133055537406035),(1095,13208413754460270542886),(1096,1135030815786868892),(1098,3449203),(1099,13892731023),(1100,8486484158686758821927),(1101,3121515),(1102,14429692051),(1103,316949224232528776009641082936),(1104,14429642890),(1105,102816753819802),(1106,133605831188693),(1107,1918659564040838266886),(1108,32340684347767820887670790),(1109,3416435),(1110,91277847263391892178780174),(1111,35063091988392191936053318),(1112,13651153631026661179442),(1114,1139544861244612796),(1115,120960977617083),(1116,13208332681418425950255),(1117,13892763783),(1118,9335169527061703000269),(1120,113643749955255696299327544),(1121,8117553791813956362419),(1122,11476877451),(1123,1139531116342493384),(1124,14161232019),(1125,9150688575524651630772),(1127,3481963),(1128,11621966739224950030378),(1129,139104060407989),(1130,109411771653779054783848495),(1131,3416427),(1132,1094502817254269129),(1133,1103514963975757970),(1134,1040432681274458250),(1136,35063092006408789468790858),(1137,38689574254271261716135983),(1138,93698170950976262201860146),(1139,12282110087),(1140,108208048306936699987705926),(1141,139103322202328),(1142,1058466323049865370),(1143,13892788359),(1144,8301827559072893902988),(1145,1121530462063894697),(1147,14020088508102268911676),(1148,120960977551494),(1149,1925198),(1150,1094498968359362743),(1151,842273747645841542),(1152,38689205319407381657403424),(1153,9298276039463032750258),(1154,38689094629935189986885658),(1155,12282183827),(1156,990912328303599755),(1157,12483674175),(1158,8486470663288824971398),(1160,119861331779735),(1161,1013428127551529110),(1162,27506161805062804009533446),(1163,1121520016703504534),(1164,139104597278893),(1165,16106774545),(1167,14429905050),(1168,85770296074299),(1169,12617998493),(1170,121510599164104),(1171,8634067138824709456076),(1172,133605831123122),(1173,120409141239986),(1174,13356005721448725102666),(1177,287236849347507371761057022026),(1178,1099011914909311159),(1181,73450729886136926427553966),(1182,228707009282110),(1183,316950432568012044583183843357),(1184,209465555796030),(1186,221199),(1187,113809789468811),(1188,8966176069101918019757),(1189,118761685926023),(1190,15101296729),(1191,8486475169637500305608),(1192,75264635363109005894017224),(1193,136904298954967),(1194,623996742240588306150480822446),(1196,12550586513),(1197,13208413754460270772294),(1198,1121529913046130869),(1199,8966135536155247419546),(1200,1121530463808970968),(1201,1139547611231781084),(1202,75264598406563314047271062),(1203,12765845008632473411658),(1204,1843289),(1205,1843293),(1206,1058469622188753101),(1207,9298276039463033012434),(1208,76473524289237686672859340),(1209,1843413),(1211,1040456322989613266),(1212,76473745650166570851860680),(1213,465521978879489530049099808910),(1215,26297235985448724523532298),(1216,12618090910408166268950),(1217,9003105606939157643476),(1219,134156727500883),(1221,569518312461489744622654816406),(1222,316941063208429071974319644701),(1223,133603012305043),(1225,120960976576539),(1226,1121520016971981005),(1228,15101255837),(1229,127008023134343),(1230,13825605729),(1231,12618090910408166268998),(1232,284758853980834210783664201807),(1234,85222285721734),(1235,12282085511),(1236,1163287),(1237,1261591),(1238,103916265373864),(1239,9335174027361318961352),(1240,118761685434451),(1241,117655462436947),(1242,118211594018951),(1243,139103053611165),(1244,132503232192657),(1245,9335169527061367455961),(1246,114852565094406983399596124),(1247,4908912642396202648349303235002568),(1248,8929264583050610270409),(1249,15385534868678362488858),(1250,118211191816345),(1251,1139544311555875029),(1252,1139544311555596466),(1253,102816485294234),(1255,118207567044679),(1257,54105001920977349363826743),(1258,1040432131183132807),(1260,76473192009122789901680778),(1261,76473524203656097062863002),(1262,972895730502123655),(1263,73146911988722182323912850),(1264,8929066404872709161106),(1265,8965959886421984624774),(1266,846779546028187787),(1267,103367400792108542938767439),(1268,73148646126798443791212718),(1269,139103322218711),(1270,1666466566462398514),(1272,599233709255209296722970951818),(1273,599233709292125307270466224332),(1274,1094477526137757862),(1275,1139514622124392616),(1276,1261583),(1277,1139544862318362829),(1278,8929061901822569136274),(1279,136905572950073),(1280,8929070911221921120426),(1281,38689906390261073732845630),(1283,842273746773524627),(1284,1139539913106366621),(1285,1121523865061089449),(1286,1121523865061040297),(1287,1085497268139040913),(1288,5132066197314388150353245138157755),(1289,1094478076094898330),(1290,1121529911972421813),(1291,1139544862318100653),(1292,76473745663681218024734920),(1293,842273747646120104),(1294,13892796561),(1295,9335174029561080512725),(1296,9187564044322335940742),(1298,846779544618852499),(1299,8265136760399987286172),(1300,15101157576),(1303,73450730012249808406995078),(1305,1094478076094660755),(1306,1089990971155439762),(1308,1121514518809747640),(1309,626472622208523650349258932396),(1310,10268844167),(1311,8929066404873044705419),(1312,8965964399367460831366),(1313,13892763794),(1314,139104932864217),(1315,9335174027911947329752),(1316,16980582625),(1317,4722789854223926640666),(1318,1135041812513890484),(1319,1121523863249158325),(1321,12282175630),(1322,14429937811),(1323,133605831155925),(1324,12550586502),(1325,981904030141407378),(1328,12550643854),(1329,1049435480402305164),(1330,1121529913046163637),(1331,70729097265498520043225243),(1332,103366643761299),(1334,1139531116342476954),(1335,9298276030114432434290),(1336,1103514961828012178),(1337,1139513522210095274),(1338,15975159617400802197518),(1339,16107815009),(1340,1135011021960126620),(1341,6899906535768877908119),(1344,98416425255046),(1345,8966135548799832473746),(1346,114852675792886373519163437),(1348,1094498968963571890),(1349,1094498968963571893),(1350,73450582456316567458594962),(1351,73146875099735434166681735),(1352,14429569159),(1353,1612398074918617126),(1356,599232499111764944048062873734),(1357,76473561110659443088392348),(1358,42041784876348427154792627861454028955),(1359,1099011913835569335),(1360,8080624277618901082254),(1361,113812742193227),(1362,1878064824006098994),(1363,134705208270977),(1364,124806113878154),(1365,128107534688406),(1366,8486470663288824971407),(1367,599232499111764944048062873743),(1369,120410684416142),(1371,981886983818363026),(1372,101167352037514),(1373,1089992620221554834),(1374,8486511180284925698087),(1375,10268893322),(1376,15975555966604409176111),(1377,1139531665762648237),(1379,13651113095330943262770),(1380,9335174031210079281335),(1382,14698340499),(1383,16107962574),(1384,1121530463204548777),(1385,7932933217693809836183),(1386,120409074057386),(1387,11745280135),(1388,11745304711),(1390,8597218685024632193230),(1391,103366643761291),(1392,1139547610761617589),(1393,13825605745),(1394,16107307105),(1395,136904298954956),(1396,8634062630277010899082),(1397,11585037196439035723823),(1398,15033032721),(1399,11208409223),(1400,968374537145409671),(1401,13825220625),(1402,15034073232),(1403,12282183833),(1404,12282388627),(1405,14429937839),(1406,16175153379),(1407,120409141239978),(1408,80274080784522),(1409,9799082127),(1411,1974499),(1412,73146911988722732079726738),(1413,1139547611231781052),(1415,1139544860908757149),(1416,124258908258418),(1417,15705333935),(1418,13355929156955920621615),(1421,13872496542763753201720),(1422,12282282131),(1423,8634085116382599127127),(1424,8929233021562488823895),(1425,9298167934925336166493),(1426,120406858768467),(1427,13208386729564038815782),(1429,927827294809759772),(1430,16711950540),(1431,108202698242195238399959087),(1433,1099011914909573335),(1434,10537320587),(1435,103916131229846),(1437,12214452287),(1438,12282208403),(1439,1094478076094898346),(1440,1094477526137757831),(1441,995413729243398294),(1442,103367622207080622914215958),(1443,9298280542513306992820),(1444,1121498024323219628),(1445,136901614297260),(1447,75264635254996223537774744),(1448,9003105611335123452051),(1449,8486430115490425069607),(1450,287236849716500806075570118703),(1451,1139547611231748280),(1452,8265123242997524987979),(1453,11745312913),(1454,1914089222441812010),(1455,10537279627),(1456,8965959893568541810823),(1458,37783101309056862575353898),(1459,8966135553199758000274),(1460,517286689427102108695301729244003095109658),(1461,16980385949),(1462,12765583798204147130397),(1463,1139547611231649980),(1464,38689869402176441069002778),(1465,14314948153214964662301),(1466,8892393589807288295564),(1467,72544183289043224811126926),(1468,136904298963163),(1469,16711950555),(1470,16711950493),(1471,950361788171845811),(1472,1139544311153205436),(1473,1089998668676251814),(1475,139104060121269),(1477,9335174031207529119901),(1478,9298140851200600817696),(1479,599229175598796675348692066438),(1481,108202661326189092844003375),(1482,9298262516566905512115),(1483,76473745663672971553325268),(1484,9335137985368885264541),(1485,1085466478122467473),(1487,1139543211641364653),(1488,113259361722383),(1489,8633778846318163615771),(1491,1121528813870317752),(1492,79723989368881),(1493,6789217056979600720008),(1494,1035941177416278155),(1495,9335147005211651268781),(1496,8633778838071021232156),(1497,8634098644228005576842),(1498,9003105606937009922230),(1500,108203104088588605979025455),(1502,8855364982675931406369),(1503,103366643761309),(1504,127005942538378),(1505,86321461862534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567623,get4 s2567623 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567623 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15204fc52d10d9 0x26d202ac329100e 0x8c004893d1386 0x8ee28588d48283) (w 0x1dd2194c3271259 0x1ee44b7405580aa 0x1caa27fc7bf094e 0x8c01e86ab0576)) (q (w 0xf5c06b8a828e57 0x21dc39547b58e3a 0x1cae011803d127a 0xcd62aa83350ba1) (w 0x3223dcc8810edd 0x2eb41ec40c985f6 0xbee18380d7022a 0x10f43b386ab0ed9))) (q (q (w 0xdec183c763110a 0x14bc25387b50f7f 0x1f0624b828f007a 0x3cc396836f0e51) (w 0xf449e8877090a 0x1d8c3b3876d0046 0x2db4392472d910a 0x1cb2392c77b0ef2)) (q (w 0x1cb63e08497087a 0x221421e86ab0f89 0x11c4237872706f6 0x125c3b3803d0ec6) (w 0x1cb602a872d0f82 0xdec24b803d060d 0xa3c39684a70f6a 0x2a0c0518572860f)))) (q (q (q (w 0x223a3dac3d70e5b 0xaec0ad837b0f9a 0x1dcc391876f0e7e 0x24f443b80230ed6) (w 0x8c01e86e10d9e 0xdec15d87228f83 0x14b43e080d707ae 0x14e4398893d10ee)) (q (w 0xc1c29a803d087a 0x14b43dc47c18046 0x1da23e0c3070f82 0x1f0402a87c988da) (w 0xb6451347c18ece 0x1ff6296876e8f9b 0xc1c04fc09f0ec5 0x3644ee43078f82))) (q (q (w 0x35c26083d88f83 0xf6411f8ad28983 0x21c408184bf1536 0x16cc42b84c1101a) (w 0x40e38e85890326 0x129c17d880d0ad9 0x215c2c4871d0206 0xc1c524828f0f9a)) (q (w 0xe64327410380aa 0x2aac2538add0ada 0xa3c08189b709ba 0xc1c2c485b310ae) (w 0x13ec5c3410380aa 0xa2606b834d0512 0x29243e6852d0681 0x1dba17dc5350b12))))) (q (q (q (q (w 0x11f43b444bf8bd6 0x2aac4e2828888fb 0xbec23889b7062a 0x16cc0c988570206) (w 0x40e02a83070b12 0x262a144c3ff1059 0x1d8c395837b0a5e 0x106c062843d110a)) (q (w 0xa3c14483b50f9a 0x14b43b3810300aa 0xc1e02a87c905f7 0xdec24d872d1685) (w 0x1d8c19386ab09f2 0x10f4147876d0346 0x8c01e893d11ae 0x2b0404286f0862b))) (q (q (w 0x1db418980d70dba 0x1cc42ef8901062a 0x22141fe83dd0a66 0x11c4011843d007a) (w 0x40c02a830708da 0x2b3c296876705f6 0xbee08180550512 0xa4c0fe8b1310e1)) (q (w 0x19c40d186030e62 0x2d6407984850c02 0x10043bd87a70e52 0x14cc38c42938046) (w 0xcd411185b109c6 0x21c42b582390732 0x2a6c147852f094e 0x11d41a980550b12)))) (q (q (q (w 0x40c17d8401076a 0x180c2138720860f 0xc560d1867f0cea 0x8c25f8bbd091d) (w 0xc5618a876c866b 0xaec2118bb10e49 0x14f4253856b06f6 0x19d433383150e62)) (q (w 0x10241ee8307066a 0xed454d82af0526 0x40c17d84010b12 0xa4e011843d00aa) (w 0x1d9a15dc0f30afd 0x101402a89b70526 0x1da2149c10305f6 0x8c15d43078802))) (q (q (w 0x14b419a86750e46 0x10242c483dd060e 0xed454d8767055e 0x10f402a82930b12) (w 0x26dc08182fb0802 0x15408182fb080a 0x40e43d877480ab 0x14cc149c90b0d55)) (q (w 0x8744aa42bb86f6 0x125c23b42fb926a 0x129c15d896e860f 0x10f43a9875b0a5e) (w 0x187433442bb8206 0x163c299837b05f6 0xaec29784a712de 0x15421e8307076a)))))) (q (q (q (q (q (w 0xaee011810308ee 0x1dd43b786d70ed9 0x259a183c0230206 0x24f4193864710ee) (w 0xc1c15787630eda 0x8c081843d0c3a 0x1b9406b89d4860f 0x14f4183821d14aa)) (q (w 0xaec183c0550ea2 0xcd618b8762862b 0x5020f1c1e305f5 0x21ac099813701da) (w 0xe6424b827f0b1e 0x129c0f1854112de 0x1d440818477062a 0x50621e80550576))) (q (q (w 0x78e01189410f01 0xfe41e984c3129d 0x11ec0a083af114a 0x100c24b414188ee) (w 0xc5602a87508577 0x1dbc3b58785113d 0x8c081827f0ee6 0x4dc5b080088837)) (q (w 0x100c20d80d70dfe 0x11dc52a849707ba 0x50429a83150a5a 0x17843c841418ece) (w 0xc9c030835e8837 0x8c3b1876d0de2 0x130636f8008884f 0x50623b86890281)))) (q (q (q (w 0x11de37d815b0dd9 0x1b4a27dc9e51481 0x364357457f9006 0xa4c3ad458f82da) (w 0x21e424b42938ea6 0x1efa2f0c1410b63 0xa4c2f082fb0c3a 0x40c4b7837b0a66)) (q (w 0x129c4528055087a 0x295458042938a5e 0x1da44ce8b5f026a 0xc540a080fd0d12) (w 0x24444b242938526 0x17ae07e881c85f7 0xc1c149c2930ecd 0x137417c816e860f))) (q (q (w 0x1f7439385650cee 0x5be233846b0802 0x119e3a987b70eb9 0x1ea4194889b11ed) (w 0x1f12194c7af0f4e 0x17e427d46478d3e 0x41405844fb93ca 0x40451945f98012)) (q (w 0xd542048a150bf2 0x119c4bb899b07f6 0xa4c0a0830702de 0x664323410180aa) (w 0x15a43b180fd0556 0x126c233810106f6 0xa4c0a0830702de 0xca2080c43d00aa))))) (q (q (q (q (w 0x10f43b1849b10da 0x2d2c0b182608653 0xabc1944569843a 0xa4c0a0816f0202) (w 0x248c2334101860e 0x2d7c335432982de 0x4d412282ad1006 0x137c26442458586)) (q (w 0xc181814f057a 0xca408f82c3048a 0x9160b7846714ca 0x186442385c50f45) (w 0x15d4264815103b2 0x53c2b5862509be 0x1741e7891116be 0x221c09a81330afe))) (q (q (w 0xaf630e873114ca 0xbee10e82fb11f9 0x53c26f81650991 0xb0c17d82bd0606) (w 0x91449182af023e 0x14f4080846714ca 0x15421e830702de 0x1f62080c2930282)) (q (w 0x5963bc879d0b62 0x40614981410202 0x1d741b785b10ead 0x92c3dd416f8ea6) (w 0x5e42e385c50f7a 0x53c42386ab0616 0x24f40f184ff0cee 0xb0c34c893504fe)))) (q (q (q (w 0x106c21e82af057e 0x129c452896f06f6 0x4040b789230046 0x78e0a080550526) (w 0x1efa122c0fd02e9 0x13ec08f820d04fe 0x25bc0b78399048a 0x78c02a81410526)) (q (w 0x150408084a7114a 0x5040b282930202 0x964555411f8526 0x15b42db85b3101a) (w 0x199c36a85c10aea 0x1f941bd83990846 0x8c21e84010cee 0xc9c28585e308ce))) (q (q (w 0x1d4c3ad87610eba 0x7944f14165894e 0x3f4530861100e6 0x47c02a81650a82) (w 0x4060a082930202 0x47a0a0c7ed0ee9 0x1e743bc87d90d12 0x253a080c1010526)) (q (w 0x2a7a08fc3af076a 0x201a0b2c3af0772 0x2d3a080c1010bc2 0xebc1dc8a150326) (w 0x78e4f5810082df 0x4ca106c0230dc1 0x121407689db13a6 0x1aac1bd893d10ee))))))) (q (q (q (q (q (q (w 0x2b3a122c023087a 0x4da125c52f03c6 0xdec3c480c5155a 0x1db421e86ab048a) (w 0x1d8c18a8767110a 0x1cfc12581e30202 0x14cc4368b3a848b 0x78c12287690c3a)) (q (w 0x248a0f1c1e3100e 0x8c4824245858e 0x62e0c5818e8497 0xd040c7c9110265) (w 0x129c4e3856b153a 0x162418a85330a7a 0x4040f18a490f9a 0x2a740c785fa8527))) (q (q (w 0x2c1c08f818f8ad6 0xc543e685890a5e 0x5ba15ec10103c6 0x2c0c045416f876a) (w 0x53c5ab81fb0322 0x63c2a0866b097a 0xb041498b51057a 0xd542c48a9b058a)) (q (w 0x292418a816f08ea 0x2a6a045c10103c6 0xc5408f816f93ee 0x1f3408081e30b12) (w 0x1fd41d7816e831f 0x215c0c98285031e 0xc54524808b0812 0x22e08081e30b12)))) (q (q (q (w 0x5be0808a4903c5 0x6540c7c0910cd5 0x6440c7419586aa 0x14b40c5819516ae) (w 0xb140a7847506aa 0x1f3408f8a9b0582 0x22c18a816f0a6a 0x22e0f181010b12)) (q (w 0x38400481050241 0x17ec1108aab0192 0x149c25381cf10e2 0x16cc26e84e11716) (w 0x3262c482c707f6 0xaac08e8a630cd5 0x1a3c10c828503f6 0xd3428e8501029e))) (q (q (w 0x11b45c588f30192 0x11c41fd85b309c2 0x284416389b70b12 0x22c238846f08da) (w 0x22e080831503c6 0x284c59f87c10a25 0x24d434c882d0512 0x64418f40c98b4a)) (q (w 0x18cc29382c1029e 0xf642b289f50196 0xbe439384c5097a 0x129c583882d0512) (w 0x59408084690192 0x18ca064c3150116 0x240d88b410d7a 0x1a645098b3f008e))))) (q (q (q (q (w 0x14cc58385a5126a 0x284c0238b3e8197 0xc542c784c0808f 0x11c00440e18116) (w 0x150449a8af10d32 0x32c10e80e1094e 0x2432065c08b062a 0x2fc2d284ab0986)) (q (w 0x1400383130732 0x2fe04580c90196 0x35c3578aef05fd 0xc5405f85350a72) (w 0x15a40a740bf8116 0x2402382c1058a 0x162454f83990b1e 0x215c48882628193))) (q (q (w 0x3242538baf1696 0x1624564821d153e 0x40404580bf062a 0x253c08f89be8117) (w 0x8c1e240bf8116 0x32e011848e8193 0x108a070c0230849 0x8c1e441018046)) (q (w 0x47601183ca820b 0x10a208fc023078d 0x8c1af41218046 0x5be011890082cb) (w 0x1b6a0c5c0230c7d 0x8c2ef418f8046 0x656011893c8323 0x1b8a0f1c0230ff1)))) (q (q (q (w 0x8c49941fb8046 0xa4e0118298850b 0x2632007c023001d 0x8c3f542998046) (w 0xaf60118a028557 0x18ea15fc0230fe1 0x8c0dc42f98046 0xbee01186008373)) (q (w 0x2da2183c02316c9 0x8c47143138046 0xca60118694862b 0x292a1a0c023107d) (w 0x8c5b8434d8046 0xd7e011854486ab 0x1c1a1dcc023113d 0x8c3cc43c58046))) (q (q (w 0xf2601186e8878f 0x24fa1e5c0230fdd 0x8c03844098046 0x5f6011817c80e3) (w 0x1da169c02305a5 0x5c405f40238046 0x5c6331810480ef 0x2dc0ad88410209)) (q (w 0x206c50c441b8bb6 0xae457544238b12 0x1dd43b687230ea2 0x10a62918b9a884b) (w 0x1acc49d81fd0849 0x106c32b873f0c06 0x7ac2148ba1084e 0x16342d585af0aaa)))))) (q (q (q (q (q (w 0x1d8c4c1873105d2 0x14c42968b070a66 0x1dac1ee87650ece 0x19dc20a870b0a5e) (w 0xd4c20887710816 0xd4e24b849502ee 0xd4a17dc0f305f5 0xd4e24a8b790d12)) (q (w 0x119422b8b071305 0x138441644158b12 0x162420a84010b66 0x106e00b853e882b) (w 0x127a043c067010d 0x1b1c486442781b2 0x2740734429800a 0x42c310409d8926))) (q (q (w 0x11d63af86d488cf 0x592247c1a30525 0xc9c330865313f2 0x197443b82d301da) (w 0xd6420e82e9023a 0x2534064449f89da 0x1740b28651107a 0xc9c576843d1352)) (q (w 0x1bc2255c49f05d2 0xf43a884ab12b2 0x127a255c49f016a 0x12ac326805d1352) (w 0x10e224fc2e9064e 0x246c3b144ab821e 0x1a6c37885370a5a 0x334069800910ce)))) (q (q (q (w 0x130e33984528983 0x24227dc9810ecd 0x28415640918396 0xe1424f44ff8436) (w 0x1d44066827e8a03 0x9fc3a84513807a 0x18f43b34523807a 0x34c00483bf0a02)) (q (w 0x148c260876d0a26 0x13063b8803d0ea2 0x130437884ef0ed5 0x24022883100ce) (w 0x34c43386b50a26 0x4d401e87510a46 0x1d4429180d310ce 0x219c00488c5007a))) (q (q (w 0x1d44289852301a6 0x86c5c74045807a 0x43c1f581c3055a 0x13be14082628983) (w 0x1d4408780450265 0x4da280c767007a 0xcdc4374513808a 0x11401e8751026e)) (q (w 0xf452c8750866f 0x14fe03486348a47 0x1db4296876f0a46 0x130c10d8831093e) (w 0xf43a8876b0a26 0x18742808385008a 0x17fc4184337866e 0x11452c800500d2))))) (q (q (q (q (w 0x4dc01e8751066e 0x644334337808a 0x9fc09b81330d5e 0x1dc4022803d0ea2) (w 0x5ac13f4045866e 0x9fe193876c82d7 0x1d44022816b0ec9 0xe14125403d807a)) (q (w 0x2460e38090808b 0x5020b5c49d0d21 0x14bc25743378a5a 0xe141ee80c90a62) (w 0x5041a984010eca 0x1d8a24fc8870206 0x40419385018a62 0x25ac24f865d10ee))) (q (q (w 0x1d941c283370eda 0x40c0a083530802 0x1f543b34141910e 0x221c08184110282) (w 0x40c24b88868207 0x5060ec87308207 0x14c429780770921 0xcde25f876880ef)) (q (w 0xcdc1a9ca490f71 0x127e29884118206 0x1db43b884d90e7d 0x27dc2e844bf8ed6) (w 0x221226cc10315c2 0x138c26c4513892e 0x15165cb87708a47 0xaa217dc2fb0e45)))) (q (q (q (w 0x2d2c25f4565858a 0x1e6c5758ba28b1b 0x16c652481028b1f 0x3cc350866f0909) (w 0x11c4391876309ce 0x127c08183fb00aa 0x68c21e8767110a 0x127c3b140558eda)) (q (w 0x2c1c4869689cf 0x754064817b00c6 0x187c41e86cf1002 0x68c0dd86a30d3a) (w 0x150c442859f0bb6 0x1dc424e828f066e 0x139c3b582e90eda 0x1dc42c483ba8017))) (q (q (w 0xf7408187671342 0x5ee3b284e7110a 0x6c40ddc04b0c79 0x16242e489f28713) (w 0x53c140880c8777 0x21c42b582370156 0x16342e0c8850206 0x22142cf85b504d6)) (q (w 0x2c1c296852f0a86 0x1d4419b85330e62 0x6ee0dd85248b1b 0x6ec12f8b491401) (w 0xeec29089f30b9a 0x127c44283370a5a 0x239439f41bb8206 0xdec06486650c5e)))))))) (q (q (q (q (q (q (q (w 0x21c42b5893503fa 0x16d42c6826b0376 0x40c2ed85210776 0x14b444283dd093e) (w 0x1d941748533160e 0x139c19b852f0ed6 0x221456884d88377 0x5241c48afe84bf)) (q (w 0xe2619b85330a5a 0xeee0a781c115fd 0x16244f985cb0712 0x127c0818ae104be) (w 0x6ec19b852d110a 0x13660e3858c8713 0x1d4400585891616 0x6ec2aa81eb0712))) (q (q (w 0xc64202876502f6 0x40c16c82db0616 0x1dac583888507ba 0x1cc4296876d0a5e) (w 0x1632005c3370a66 0x21142e789190a9e 0x27ea0ddc3370206 0x6ec0bd83fb00aa)) (q (w 0x1dac58388850206 0x1cc4296876d0a5e 0x1563a883370a66 0x15540fe86b30e7d) (w 0x1dc428f8b550d72 0x16242d585af05be 0x1d4402a85750b26 0x14bc3b588850206)))) (q (q (q (w 0x14cc398852d0eda 0x190202ac00b066e 0x12ec0d2806505ca 0x187c36781d503b2) (w 0x2384351869d0702 0x12742ed832709e6 0x242408786d2834b 0x139c0d28767108a)) (q (w 0x14b43b6852f0ed6 0xcdc1a185330e62 0x56c10581eb0206 0x14cc398852f0ed6) (w 0xd7427941a5866e 0x1fa446781d90976 0x157c35f86bb0c3e 0x1acc39f815b034a))) (q (q (w 0x176c299873109ce 0x1db4297876b093a 0x6960f583370a5a 0x1d9c42288c30ba9) (w 0x233c2798321064e 0x6940fe855f0d76 0x1dc428f849d0aaa 0x16242d585af05be)) (q (w 0x221408185750b26 0x1db4297876b09ce 0x15400583370a5a 0x154c2a8825e834b) (w 0x148c2aa41bb866e 0x1c0a12fc337110a 0xfec16f817b076a 0x6940dd825f0a3e))))) (q (q (q (q (w 0x127c081800b00aa 0x14bc3b58b07110a 0x2e19b852d0eda 0x1d9c0d1832705f5) (w 0x10f4238845f0ea2 0x173c12f82df055e 0x15542d583190ba2 0x14b43b684e7110a)) (q (w 0x1f3c19b85330e62 0x156081800b0a12 0x40c0dd84d90ba1 0x1ada0bdc3370aa6) (w 0x6962ed815b0412 0x68c0d281830e7d 0x12740f587310ea2 0x75a0c1c76b0ee2))) (q (q (w 0x157c35f861f1742 0x127c2ed81fd1372 0x231a0d2c1eb066e 0x1d9c1bd8765080a) (w 0x196c2ae8b930642 0x235c45586cf09f2 0x56c0ea86190c36 0x139c0d286b30e7e)) (q (w 0x7ac2ed85330e62 0x12742d785950aea 0x1540bd85890ee2 0x2214081800b0a12) (w 0x14b43b6852f0ed6 0xd2c35441a5866e 0x150c2de855f0402 0x6743b58771093a)))) (q (q (q (w 0x53c0bc873f0e62 0x60c0d281991046 0x1db42ba85890b5e 0xcdc29785330a5a) (w 0x142402a817b0b2a 0x67608188850016 0x1afc30f8ba103b1 0x56c0a781f9033a)) (q (w 0x1dac24f873f1046 0x60c0f585db0e62 0x22142ca85890b5e 0x14240bd85750206) (w 0x14b43b680550016 0x66419b852f0a66 0x127c5d04183834a 0xba41598266833b))) (q (q (w 0x6740ec816502a2 0x1afc35d861f0ca6 0x1acc0fe89b90abe 0x12740d284f10306) (w 0x16542c485af0ee2 0x1540f5817b0aea 0x1db4398800b0a12 0x14bc29685330ed6)) (q (w 0xcdc44281030bb6 0x68c3b6400b89ce 0xcdc157852d052a 0x2dc39f40558ea2) (w 0x25cc005417b8e16 0x67622b89f28307 0x21dc4dd843d0201 0x26841c2865d0a12)))))) (q (q (q (q (q (w 0x6743b3832713ce 0x40c0ef876b0eca 0x127c3b1800b07ba 0x11a445e419d8eda) (w 0x14b4297819c834b 0x1dc40c18103034a 0x60e00585b10016 0x12120cec4950015)) (q (w 0x194c43b8165128a 0xba419386610cba 0x2ada0ddc49f0ec6 0x2d40bd81a711fa) (w 0x6ec064810506f6 0x129c3b582e90a66 0x1d9c3b687650a5e 0x11b414484130a5a))) (q (q (w 0x67421e882d08ae 0x127c08181830ec6 0x2c1a9800b07ba 0x60e24b800b8206) (w 0x28e425d826b0af9 0x1dac4a7815b093a 0x1cc424f876d0a5e 0x2d41e982e10bb6)) (q (w 0x16ca0cec00b07ae 0x97e4b081bb95ba 0x672144c00b0a25 0x35c39f85330a5a) (w 0x1d940cec00b07ae 0xdec20883850512 0x1624583856a85b3 0xa2417dc1030ee2)))) (q (q (q (w 0xa26208837b05b2 0x40c44288eb0ecd 0x234402a42d98016 0x68c21185d50ee2) (w 0x1db43b582dd0a3e 0x127c296852f124e 0x3b421983210016 0x1cc43a88103086e)) (q (w 0xcf218cc8b70a66 0xc7a19bc42f0c92 0x34c0aa8021002a 0x10ec084810d0012) (w 0x1cc413584bf066e 0x14bc29685330b72 0x117c2cf8543093e 0xc6442284e110fe))) (q (q (w 0x563a881030016 0x40c5538b870b75 0x543b341098016 0xdec14482d90306) (w 0x6ac57441558822 0x10ec1628aff0096 0x12c584431f821e 0x14b45744337800e)) (q (w 0xc7c0a787c3066e 0x4240aa810f0876 0x2114270887f093e 0x2c0c187670632) (w 0x10441bd828905b2 0x21142708a470206 0xb640c187670632 0x2c081837b0512))))) (q (q (q (q (w 0x5420841558822 0x10ec0878015910a 0xa2629684108307 0xc7c19b87c3029d) (w 0x2114270887f093e 0xc6421781030016 0x13840848015110a 0x117c144833d108a)) (q (w 0x40c20888850632 0x13845238183093e 0x2c0818319108a 0x238200ac8850822) (w 0x16cc3b58575093a 0x1dc43b685090a5e 0xc84442800b10fe 0x16ca0c1c1030a32))) (q (q (w 0x1cc2144c8850016 0x14cc3b5873f16aa 0x12ac29787c30ea2 0x15d42ca85c9029e) (w 0x21fc3b881830512 0x148428488850016 0x153c08185190eda 0x4f20c1c1550822)) (q (w 0x12dc27c80950072 0x1fa446780550522 0x68c35f86bb0c06 0x6dc3a887310aba) (w 0xabc1628533093a 0x1dc42ba876d029e 0x27ec29688d30baa 0x26bc42283930ed6)))) (q (q (q (w 0x132c27084e309b6 0x155202ac103110a 0x117c04ac5d5038e 0x254081413d8206) (w 0x6de2e585b2812b 0xe8440280d70985 0x1cc413584bf0d8e 0x14bc29685330b72)) (q (w 0x2c43f859f0a86 0x159c144c103110a 0x25421681b70ba2 0x21fc09e89af05b6) (w 0x1d4408188850016 0x116c2168288827b 0x53c3e182250ea2 0x424005887f027a))) (q (q (w 0xa220dbc8850206 0x17542c982cd01fe 0x1f0c11281b70b9e 0x4243a8813d029e) (w 0x540c1805510fe 0x2214005841102aa 0x29c4369413d8206 0xcdc29685330dce)) (q (w 0x254255814f0f86 0x424005887f0b9e 0x10440aa801500aa 0x43c44281030306) (w 0x1f040044095827a 0x172c15087c304f2 0x16cc2dc86e713d2 0x116c43f852d0a66))))))) (q (q (q (q (q (q (w 0x4f40878095108a 0x40c00a818300aa 0x22140aa84110016 0xa243698750802b) (w 0x1c05585330a5a 0x21fc1d7842d0746 0x15608188850016 0x2a437382890ea1)) (q (w 0x173c2c983a30156 0x2c43f852d0a66 0x104402a8103110a 0x26fc1ce4055802a) (w 0x258c2e78593012b 0x54005849f0206 0x104402a84db09c2 0x2c1c5cb4109910a))) (q (q (w 0x4241d780950116 0x40c02a84e109b6 0x2214208800b093e 0x170442b4055802a) (w 0x256442800b0206 0x12d409082ed0be9 0x161c367866f0d86 0x13cc470869d0d42)) (q (w 0x1d4404a8771093a 0x164c1d7822b082e 0x53c3b584a7074a 0x138427184db05be) (w 0x104408185bd0996 0x1db419388850b3e 0x12742ec88e0812b 0x2c43f8771064e)))) (q (q (q (w 0x1daa084c103110a 0x25408481218a5e 0x148428f85190eda 0x104408180550a12) (w 0x15600a876702aa 0x22ba04ac52f0821 0x53c17481c71086 0x173c46987650aea)) (q (w 0x554081819d0baa 0x1dac296876d093a 0x221402a82fb012a 0x28342aa413d8822) (w 0x2214005813d09c6 0x132c2d9413d8822 0xa143b2857502d6 0x127409e843d033a))) (q (q (w 0x2c296876d064e 0x2543b5876702aa 0x54442805505f6 0x97c3b2413d8822) (w 0x1a7436784b505d2 0x238427984cb0aea 0x1db4193849d0212 0x1dac09e85090a32)) (q (w 0x1d9c02a82fb012a 0x127c0818885002a 0x125c0aa84110016 0x291c2aa400b8016) (w 0x2e00584e6802b 0x1cf202ac10b04f1 0x2563a587590682 0x472070c38501c1))))) (q (q (q (q (w 0x34c4fe4103870a 0x22541064109800a 0x198c08e413d8abe 0x55623a85c2823b) (w 0x6520b5c2c51585 0x6761c28183954a 0xa2a0dbc61703f5 0x293a112c5af0486)) (q (w 0x233c0fd422b847e 0x142c2f18154847f 0x9e6005834082ab 0x1d7a055c0ab044d) (w 0x165429342858016 0x9cc0c74289829a 0x16a45268ba68517 0x6de19381b68523))) (q (q (w 0x642150ca67054d 0x91c15042d98016 0x8640a6852d160e 0x91e44682d28433) (w 0x1d3c2f388c10e91 0xba40b881e28543 0xc66414813285f7 0x12ea18fc0731521)) (q (w 0x23a219bc4a302ba 0x83417d86cf07ba 0x13e219ec2e9093a 0x6bc4ef423f847e) (w 0x824149434188ce 0x4443738ae88527 0x2845124343800e 0xb1e1638bbe86a7)))) (q (q (q (w 0x394074831b1249 0xc6e0d78ade81d3 0x1dda09ec49d0279 0x1e0c3bf877d0916) (w 0xeb42db43898ef2 0x47a1c9c3b10742 0x83441e816f164a 0x40e1748102873b)) (q (w 0x1d9201fc351007d 0x5ac4bc43a589f6 0x137c26e814f105a 0x11a40b543ad9706) (w 0x61c28f855482d7 0x2b1c3cd4187832e 0x4a42cd41978f3e 0x13c0584129972a))) (q (q (w 0x42c061821b0586 0x2d1c271814f0bde 0x2c61098259043a 0x20f4168862902dd) (w 0x1a6c168c03d041a 0x30c05a8aff0de6 0x87400580d70216 0x10dc59182d0875f)) (q (w 0x71c043c0870016 0x2d420583b5075e 0xc7410d83930216 0x6a406b80030186) (w 0x2d1c271814f0bde 0xf7410e82590426 0x120c39a40b18162 0x1cec39987390e6e)))))) (q (q (q (q (q (w 0x1bec17d86f485a3 0xbec445811e8763 0x20f444a83890eca 0x14c41dac03d041a) (w 0x2c16f84190e26 0xec09a440587ba 0x7f420280b10077 0xe4c08580c3016a)) (q (w 0x14b406b84e10436 0x84c1488b470bde 0x1582058c21d04b2 0x2c7c590833d1116) (w 0x83444a83890eca 0x29e41d7803d0016 0x35c06180b503fa 0x53c2f781a90a5a))) (q (q (w 0x84c1488b4709c6 0x2c42db8575043a 0x1e543d7429184b2 0xf43af86d50b8a) (w 0xa4415482af010e 0xec09a84c10de6 0xe4c08580b50a62 0xc061831d0436)) (q (w 0x17bc0d4800b01ae 0x84c5a384e3029e 0x16dc5ca8575043a 0x4a201dc2590162) (w 0xea027c2c3009e 0x16dc5ca804f0922 0x2d1c271814f0162 0x42c12c8213043a)))) (q (q (q (w 0x2c1da403b8bde 0xc145c1852d116e 0xaa416388730a62 0x13e1ee80d7016a) (w 0xe22043c0610761 0x187c0eb80870a62 0xf41068191112a 0x6bc29783eb05a2)) (q (w 0x7e402781990536 0xf740c388db03d6 0x138c3e1800b0b6a 0x42c01d80550292) (w 0x8740fe853301ae 0x97412c80b50436 0x78a01dc5ef0006 0x5c4027c00b007a))) (q (q (w 0x2c642685ee810f 0x4a62b08385032d 0xcd20b8c3c70ef1 0x2c408581878d36) (w 0x53a01dc5ef0076 0x412058c1851146 0x7e61f38197816e 0x2210dc5ef1485)) (q (w 0x79e03981e7140e 0x99a0afc3cf02bd 0x7c35742918076 0x6436840218042) (w 0x13fc0e183528537 0x1ad40e180b08587 0xb0c55488fc8387 0xb0e00384ff014a))))) (q (q (q (q (w 0x98c13481c31425 0x131417f41c3843a 0x9a40e183910d1e 0xb0e10e80050586) (w 0x9a426288fb094d 0x141c5bb42d1843a 0x16bc1ec8b670862 0xa7c16281cd06fe)) (q (w 0x8447e81c30586 0x90c0a7816d0536 0x9a413181850ada 0x2a845b3429f843a) (w 0xa6c010821d11fa 0x16bc35e828c8043 0x25242a08021084e 0x5b40a7829f167e))) (q (q (w 0x9a40c281c30586 0x874131856d0486 0x70c1618501109e 0x59c427402185a2) (w 0x87413481c30042 0x231435a40218586 0xb0c069884f0012 0x122c3b340218042)) (q (w 0x1db43b587650ee2 0x1dac09e877082cf 0x1f6a09ec00b0eda 0xf94065416d87ca) (w 0x61614882608197 0x612121c0750271 0x15aa148c1610502 0x14cc10c429f8b12)))) (q (q (q (w 0xb4616e89708433 0x49a10ac27b0429 0x11543364127800a 0xcf600286b0863b) (w 0x1c21a9c2d50fed 0x222419940718bd2 0xdfe00186de8667 0x18121c9c4490f65)) (q (w 0xf40be43af800e 0xec6002862682fb 0xf12011c00b0045 0x179420443b58bc6) (w 0xd060038340878b 0x125a09ec03d0279 0x4dc29d801f02be 0x282a0afc06d06d2))) (q (q (w 0xa0413384c9060a 0x99e26f81630a76 0xee2038c59f00e1 0x2c0be43058bce) (w 0xb5616a851a82fb 0x10a21dcc1131041 0x1bc0f340d181a2 0xf1e07f813283cf)) (q (w 0x13a21e7c2b71509 0x7345ba43eb8f9a 0x4a444541cb8396 0x1fca094c1831156) (w 0x8842b944058b16 0x7344b142218732 0x1644587439996de 0x102e3d587668813))))))))) (q (q (q (q (q (q (q (q (w 0x10ea208c2e90191 0x57a209c4391576 0x9da20bc8911452 0x9d61f783f704ea) (w 0x152c1b482e10971 0xb541a9815b00ba 0xfbe1bd811e84ef 0x10da09fc13f0ed1)) (q (w 0x252c19c83d7134a 0x2cfa1ebc705072a 0x62a1fbc0470362 0x1d0c1504419816a) (w 0x7ec32981648543 0x3ac12080e68847 0x3ae26e882c81cf 0x91a0c9c5890325))) (q (q (w 0xd32120c00b0d06 0xd2408042478346 0x1de40ce8782869b 0x233c279419d8eee) (w 0x1d9c3b6832703f6 0x5ac57344278016 0x10a648c814d1196 0x29a40a480550435)) (q (w 0xa1a217c1c5058a 0xb140a6842f165a 0xc6c19d442f82d6 0xb140b5851d0356) (w 0x2cb218dc42908ae 0x534143833b82d6 0x79c4bd4287858a 0x4b40f441b38366)))) (q (q (q (w 0xa942a081b304ba 0xa1c0e481c50552 0x4b6217831b058a 0x6720d9c1df1381) (w 0xa9c40781fd0aea 0x1ddc02280ed0552 0x1de43c1882d0366 0x10f4162816b007a)) (q (w 0xcec2cc419d88ae 0x79e2148465029a 0x1e3c242803d0d05 0xeb431941e98016) (w 0x2412b802705fa 0x7a4022805511ba 0xa9453482a901da 0x5240a681e7101e))) (q (q (w 0x4b40ce843d058a 0x20b4005842f0636 0x23c2013c7710852 0x73c1b986f71056) (w 0x9c3ce82870392 0x4b40ce84570292 0x9e0058429085e 0x4b401381b31059)) (q (w 0x9e214845702d6 0x5ac0138b2d0ffd 0x31c09b4027858a 0x2c2c5a0829b0c66) (w 0x11c16181c50012 0x9e1628027167e 0x1bf2023c005145d 0x31e0b78b2b088a))))) (q (q (q (q (w 0x4b60d0806305a9 0x13ca05cc0b9040d 0x26b20cec3450696 0x64e5b788570326) (w 0x2e020d0c4a50721 0x2ed42db41b388de 0x1c2c14b8768838b 0x2dbc56482cc8393)) (q (w 0xd4a0e7c2170732 0x13ac21141e78346 0x1ff20f4c03d0016 0x1bc4002883106e6) (w 0xe640c9420780d2 0x1db419381e88327 0xbb432042178ece 0xe2c1c0865b006e))) (q (q (w 0x12140b2819d061a 0x194c19386ab093a 0x78c33781fb119e 0xf2c1e08252806f) (w 0x12dc2518687089e 0x64431781fb0fd2 0x95e2698132833b 0x65212ec4cd1771)) (q (w 0x198c08f41298252 0xa5e0028a8e850f 0xa96005803d0321 0x70a13dc27b1755) (w 0x23f45b380a9014a 0x44411442a7843a 0x28447642298012 0x1f444a540a1814a)))) (q (q (q (w 0xb7c20283d2859b 0x3fc40e42df87f6 0x15542d68a1685db 0xf9408242fd8a42) (w 0x1bc309431b85d2 0xcee139825280df 0x247a0cbc3e9032d 0x14f4398434590ce)) (q (w 0x15d44c3811e8697 0xfa4027818f0cc6 0x9ac12c82b30016 0x1dcc38580b5007a) (w 0x123c076869a84b3 0x14d43a8800b0eda 0x25c00042b38696 0x41408f81db0022))) (q (q (w 0x13c0c886630c3e 0x2e843b681a3091e 0xf400582490a6a 0x1d440bc834b095a) (w 0x2d4159853b0eca 0x1d9438583e9005e 0x2ae413081fd01ae 0x58c3b9825913ea)) (q (w 0x14bc183876e8003 0x137c5ab87750936 0x12943b681a30502 0x42b4875104ce) (w 0x21a000c34b0292 0x3cc391401187d2 0x5e63128800810f 0x190c10283830ac5)))))) (q (q (q (q (q (w 0x1aa435286a70bda 0x6f40bf85470a2e 0xca41878035001a 0x64430f8b2703b6) (w 0x65445581fb0fd2 0x3624e823f068e 0xbe20c8c03d057d 0x3ac43f42058572)) (q (w 0x2c0ca40eb8326 0x9662428877032b 0x99e21f84410be5 0x59419383370645) (w 0x12342f9860f06b6 0x19bc3f4836d06d6 0xe1401e804f03f6 0x1dc2159c2e906fa))) (q (q (w 0x264c0c142bf9512 0x22a149c2090526 0x2a8a187c7cb0a62 0x115c21b432385c2) (w 0x126c2ad8b10866f 0xdec143435386f6 0xdce40a877086b7 0x1dc21bec08b12c5)) (q (w 0x1bbc3a84047808e 0xe0e00584188703 0xe2e23b806116a5 0x1dc21cac3950ee1) (w 0x15ac3b843ad8ada 0xf2e2b787708783 0xe8a113c557044d 0x16243b843a38aae)))) (q (q (q (w 0x101600585a287a7 0x1dc21d0c5570741 0x2c2a6439b8736 0x108e00585c28833) (w 0x1dc2214c00b0b89 0x87c3b8421d843a 0x5be005816e843f 0x1dc2217c8fd0ee1)) (q (w 0x2c0c5443392de 0x10e635787708317 0x63a168c2d10ee1 0x2c0c0418f8016) (w 0x836005820c8303 0x7ea0f1c00b03c5 0x2c35541fb8016 0x11064c78770887f))) (q (q (w 0x1dc2222c8a50ee1 0x155c4e044559252 0x8d6005823488b7 0x1dc2232c7cb0ee1) (w 0x260c3b8434f869e 0x46e005811a88d3 0x1dc2237ca570ee1 0x155c54c4475951a)) (q (w 0x123654587708907 0x28fa24fc55713f9 0x2c11944a58aae 0x12ae2ab8aae8467) (w 0x10b225dc6d90ee1 0x2c14c442d8aae 0xaae00582aa8533 0x1dc215ec00b0579))))) (q (q (q (q (w 0x240c3b844bf90e2 0x132659987708983 0x1dc2269c5570ffd 0x27d43b844d99682) (w 0x1376585877089b7 0x1f7a26fc9c90ee1 0x155c51d44e78016 0x13c65ab877089d7)) (q (w 0x6e2279ca830ee1 0x257c3b841b98016 0x13ee3eb877089f3 0x12a227fcb510ee1) (w 0x23643b844a98aae 0xc4e00583128a0f 0x1dc218ac00b0629 0x2d9c3b8451392ba))) (q (q (w 0xca600583288a2f 0xd52243c00b090d 0x2c1af43558016 0x14662ee877086bf) (w 0x169a1e4c00b0791 0x155c1dc451b8016 0x5f62ab817c8773 0x1dc217fc2ff0ee1)) (q (w 0x16943b841a7834e 0x106e2ab841a8a3b 0xef2281c5570a05 0xdfc3b843bd8aae) (w 0xe461c8877086ff 0xb52045c08b0ee1 0x1ed43b842d58016 0x148e3aa87708a3f)))) (q (q (q (w 0x1dc2125c00b0495 0x15fc3b845258e3a 0x4262ab81088a4f 0x1120d2c5570349) (w 0x155c4f840458016 0x152e2ab8a008a7b 0x1dc204ac00b0129 0x10543b8429f853e)) (q (w 0xbee00582fa882b 0x6da11fc00b047d 0x8643b841b78016 0xd062ab83408433) (w 0xe72065c00b0195 0x843b8439d8016 0x59e2ab81668043 0xe222a6c557168d))) (q (q (w 0x155c09e43898aae 0x70e0e18770827b 0x28d22a8c55713c1 0xb0c3b845538aae) (w 0x60e00581828587 0xf3a14dc29b0ee1 0x155c20943cf8016 0xe661cc87708827)) (q (w 0x902063c00b018d 0xf5c3b842418aae 0x9de005827687af 0x1dc2204c4090ee1) (w 0x2c24743f787ee 0xa2e005828a891f 0x4b2110c2210ee1 0x6cc3b8412d8016))))))) (q (q (q (q (q (q (w 0x91e00582468367 0xda0d0c1a10ee1 0xb7c3b840378016 0x155c005812885bf) (w 0xa5e2ab82968253 0x1dc20c9c1930ee1 0x155c055447988f2 0x7160e287708157)) (q (w 0x1dc2166c2cd0ee1 0xa9c3b841cf839e 0x676005819c854f 0x32000c0010ee1) (w 0x3ac3b8400d8016 0xace00582b281d7 0x1dc2005c00b0525 0xdf43b84293861e))) (q (q (w 0x5060f88140861f 0x1d9a0f8c62b0419 0x12121bec76b070e 0x112412c438784b6) (w 0xc4c14a4259807a 0xa5607984490572 0x5d60ba88690011 0xae60fd849d16b9)) (q (w 0x1db43b183930e45 0x1d645dc873c8627 0x82409e43938eb6 0x1c045e145578e7e) (w 0x1db45dc873e8ab7 0x824247455d8ed6 0xc6655f83188abf 0x159e1e58575031d)))) (q (q (q (w 0x15a64c0883d0419 0x5ba2b5c1fd0795 0x1dcc01e876907ca 0x118c21e81f7027e) (w 0x210c25c456d88ae 0xf4174820d0d9e 0x1484299873102b6 0x14c429787630ed6)) (q (w 0x13ca25cc7650ada 0x28c2aa86990776 0x2d0c28384c9057e 0x211458384b9072a) (w 0x14840a4814d0492 0xe4421b43bb88be 0x12bc064443789e6 0xf4106883d0eca))) (q (q (w 0x3241f287688193 0x1dcc064894d0eca 0x2c1c21b837b072a 0xeec1248b9f0a62) (w 0xc444d740c98a5e 0xe6426e845f038e 0x1bc2064c5210192 0x13841b8855503ee)) (q (w 0x1cc403082788777 0x1da2030c1eb03e6 0x211428081f38776 0x29b21ddc52108ae) (w 0xd542b080ed06f6 0x14cc39883930412 0x15d412484cb09c2 0xf410688950d9e))))) (q (q (q (q (w 0xabc48c852f0a5a 0xeec5cf85210baa 0x17540e385550192 0x1db21c9c5210776) (w 0x1cc43a88209062a 0xb1415785330a5a 0x326064839309a6 0x1dcc3b483e5031d)) (q (w 0x17442ba8765007a 0x20cc2aa43938a42 0xf740c743bb89d2 0x117e3b98437892e) (w 0x17442ba803d0726 0x5241dd43938a42 0xac27443bb8a42 0x71c0a481cb0122))) (q (q (w 0x71c1dd802b827e 0x14841c980918596 0x2462908090838f 0x134c2ea85310115) (w 0x71c04881cb8a42 0xc9c14c40918192 0x1d9c3b6872304b6 0x1cc40da81d100a6)) (q (w 0x14c4299852d0ec6 0x1c064852103ee 0x2443c488550ea2 0x164074812480a7) (w 0x14c09f80ad01f2 0x2443b4878904d6 0x166197876880a7 0x1e240298265147a)))) (q (q (q (w 0x14dc04a40538122 0x1d8c30f8081010a 0x14bc3b582fb05b2 0x4fc3b9824507ca) (w 0x14cc398804d0de2 0x2d406080bd0012 0x1d943c4803d00a6 0x2443b480c90396)) (q (w 0x2443c4882b0492 0x1484415802a80a7 0x14c04887890596 0x1dac1598b6c8057) (w 0x1da4029c7670e46 0x7ec329830f0eca 0xf43b1819510ee 0x14b418a858e8103))) (q (q (w 0x1d44040820906aa 0x14cc39882d90c06 0xf406485210a62 0xb14165852f055e) (w 0x2060158a490056 0x21642a8a3d0011 0x14c3b283fd017d 0x17543b187cd0ed2)) (q (w 0x1d440da81d100ae 0x14cc0268731010a 0x65443b81fb0ca6 0x14c429781c9007a) (w 0x20409f81f70a5a 0x283a026c5210192 0x26dc3e3405389c2 0x1cc2029c52100a6)))))) (q (q (q (q (q (w 0x116c4d9408595b2 0xc44030876b0306 0x138428085b30aea 0x1d9c23889b7081e) (w 0x8243e9870b0de2 0x13402982450ea2 0x20426e80c9007a 0x155a029c02b0a42)) (q (w 0x175c50485750a5e 0x1374124875100a6 0x20402682450a42 0xac52487690056) (w 0x148423685d48057 0x14840f9404d8596 0x1f1c02689b70a02 0x13416584d2809b))) (q (q (w 0x22c179829280a7 0x5bc06583dd0eca 0x19d40d987691732 0x175421e846d050a) (w 0xac165852100a6 0x1343b9803d0192 0x196c0cc854a809b 0xb1424e85010eda)) (q (w 0x14b43b387510eda 0x7ec467814d0492 0x14e3b580c9007a 0x14b42e885750aad) (w 0x1d9c0798355055e 0x14c06485210492 0x1d9a029c04d0e46 0x14bc0294061810e)))) (q (q (q (w 0x2061ee81c480a7 0x10f41e98b0702de 0x32403040878732 0x91c3184091809a) (w 0x24604885330e62 0x175437881f707d5 0x1d443b48af3058a 0x32429885210292)) (q (w 0x1d5a04ac091009a 0x25426e82c5010e 0xac29082490122 0xe62015c053007a) (w 0x2e7c3a84087882a 0x17442ba8436812b 0xf40488751058a 0x1e2205fc02b0a42))) (q (q (w 0x20b405f80e9902e 0x14c0438091012a 0xac04387730056 0x2e8410b402b80a6) (w 0xf422f40878ec6 0xabc26e85d10aea 0x3a402985210056 0x175402984dd105a)) (q (w 0x246290802b055e 0x52427481f700b1 0x175406480910f9a 0xac15784dd009a) (w 0x156a015c0530a42 0x1da43e9804d913a 0x14fc41840538e16 0x24033863480b3))))) (q (q (q (q (w 0x13ea02cc83100b2 0x11d415f83910146 0x2562ba856a8123 0x99c30a8385001d) (w 0x28e44e8008801f 0x78a05fc10b0949 0x24843ba40c9823a 0x38622480e081d3)) (q (w 0x3ce47b88470329 0x101207cc50b0571 0x36414b411d87ba 0x526052889681b3) (w 0x1d420d9c03d0191 0xde455e40e981d2 0x1c2c0088772836b 0xb74195839e8023))) (q (q (w 0x71e2188134838b 0x1d920e5c23d0445 0x32617083d10192 0x12419f88a10389) (w 0x14dc0528365026a 0xc2416d839e8093 0x7e05283d1003e 0x12400f814906d1)) (q (w 0x3241b4401f8a76 0xdec05a803d0292 0x1241b281c68093 0x6d423b401f803e) (w 0x3261d1808a8093 0xca416c838b14e9 0x17b41588b728293 0x82407880ef062a)))) (q (q (q (w 0x3c60a981590abe 0x6120a9c0b70675 0x760a6827d003a 0xfea0dac08b12a5) (w 0x7161e9819313f6 0x7600e8291029d 0x62c2b4857513fd 0x120411f41c78306)) (q (w 0x2f0a0e8c4ed007a 0x1b3412341e391ce 0x107439180610532 0x59425988ac83e7) (w 0x7cc0f181f79742 0x6dc32a861f0a12 0xf402782d9047e 0x129c0d3876b06b2))) (q (q (w 0x68c0e881d309da 0x22c0e24223864e 0x78e59e81e2838b 0x8fc32a861f03ee) (w 0x1dd4189804f05b2 0x13b41ac803d0446 0x7de19381a30ed6 0x2e40bfc17f114d)) (q (w 0x7fc0268765165e 0x2e8409684ed0626 0x18bc16a806506b2 0x83436782d90c06) (w 0x56c19481b7037a 0x1dac0fb873f0346 0x210c59741bd807a 0x1dba111c04d0eca)))))))) (q (q (q (q (q (q (q (w 0xd645d082230a92 0x142410686cf05aa 0x56c19481eb036e 0xf43b581f70e7e) (w 0x6f43ba81f30346 0xc9c01e81b70a12 0xc9c0f941bd8346 0x13b40d183130eea)) (q (w 0x14240db41f386b2 0x7ce0d1803d03e6 0x77a0fbc2410ec9 0x88e1ca83d712da) (w 0x18e03280630bd9 0x8f60fe85750759 0x29ca0f8c03d03e1 0x114a11fc14f1436))) (q (q (w 0xf4142424183a6 0x62e01e818a84cb 0x5ba0cac03d0329 0xf4022416f807a) (w 0x12fc26f828c808b 0xf40ad815284cf 0x76601e81d882a7 0x7520ebc03d03ad)) (q (w 0xf40ed41d5807a 0x94e01e825283b7 0x952127c03d049d 0xf40c74255807a) (w 0x83601e820c831f 0x10fa0fdc03d03f5 0xf408d4285807a 0xa4601e82aa8237)))) (q (q (q (w 0x139a149c03d0579 0xf40194297807a 0xa6601e82f88067 0xd7a155c03d0651) (w 0xf418242b3807a 0xb2e01e83b4857b 0x2e3216cc03d0789 0xf412542dd807a)) (q (w 0xbce01e82fa8497 0x6da0aac03d02a9 0xf41ce41b7807a 0x60e01e818285f3) (w 0x109a063c03d018d 0xf414542fb807a 0x2e601e80b88517 0x4a201bc03d006d))) (q (q (w 0xf40ce4129807a 0x3601e800c833b 0x2a182c03d0705 0xf40a0400b807a) (w 0x52601e81488283 0x81207cc03d01f1 0xf42b44205807a 0x3ce01e80f2861f)) (q (w 0x159a15cc03d0571 0xf44564311807a 0x71e01e81c68627 0x5ba01ec03d03ed) (w 0x2540c541f7887a 0x3244124095831e 0xc9e331804e8193 0x242194c61f0549))))) (q (q (q (q (w 0x273c44742218442 0x2174004432b857a 0xcbe10e844109b2 0x17bc0218a61059d) (w 0x87415681c31146 0xa6c4d3432f865e 0xcbc08581070012 0x13c2ac8286865f)) (q (w 0x9cc05b828b0316 0x9ce193811e8317 0xaac35684b10831 0x29bc130428784ca) (w 0xa2e31b876c84c3 0x6da12bcad904ad 0x2d412a41b78a16 0xcee00682b8864f))) (q (q (w 0x5f219fc3df1229 0x2c1c260435f82a2 0xe2e31782548707 0x12521c8c69b0011) (w 0x21e404d43938116 0xe2c152409b87f2 0x2d4129438b957a 0x272195c15b0656)) (q (w 0x102c125409d8806 0x26d43b4837b0ece 0x3541e3813301da 0xb4a125c069027e) (w 0x19bc4da837b040e 0x27409f83c7009e 0x3b403a801300d2 0x175a04ec0d50266)))) (q (q (q (w 0x394112812b06ae 0x2bc13d82c9136e 0xff4201813f0496 0x2740a580e7080e) (w 0x4e009806901aa 0x2761ec855307b5 0x4e06a8013026d 0x11f4057c4590929)) (q (w 0x1184009813700d2 0x1406a8303013a 0x22ec1c9847c81cb 0x39e00980d50e02) (w 0x35418183db072a 0x10b409940e581ca 0x2bc06a83d50926 0x4c034847d0036))) (q (q (w 0x4ec391412b8836 0x4ac09b413b8de2 0x39e073812b81aa 0x10041fc84a70865) (w 0x11e41ca84590446 0x1c0423e888301ce 0x35400980e50256 0x2be05784968027)) (q (w 0x21d4072c0130011 0xbb43f0847c81cf 0x4c2073c0af01ce 0x72409f80c50e36) (w 0x2bc43a801301ce 0x29da057c0131076 0x1cc4076855f0c62 0x187c5d481d881cf)))))) (q (q (q (q (q (w 0x38c0a78057054a 0xbdc1d8815102c6 0x39c39f8215163a 0x3141c787310ea2) (w 0x1b432c83fd00ba 0x4fc05781150152 0x9fc0b240578392 0xf6c170804f0caa)) (q (w 0x1d8c02b80470342 0x31409f805d00da 0x1d9c08a80a90392 0x7cc3b64047815e) (w 0x2a6074835480af 0x7240628047026d 0x72406281330ed2 0x11c0338136808f))) (q (q (w 0x11e0e4813f018a 0x63401640e3809a 0x28a016c089011a 0x11f40628b350026) (w 0x1c2a023c04701c6 0x14404d40898276 0x1264004840301f6 0x146009846b113a)) (q (w 0x26e24b84030111 0x11c04d8051098d 0x26e299873080a3 0x1c8c3b982050ee9) (w 0x125421e88790ea2 0x125c1c984011106 0x77c1a8802c8147 0x57c24b801307fe)))) (q (q (q (w 0x2bc15d80a300da 0x1dba016c051008e 0x2954072404780b2 0x26640444051805a) (w 0x42c34d8133018a 0x2962028c02d00a2 0xb400981c9018a 0x17ac029401380a2)) (q (w 0x4e01680510026 0x832016c0630be1 0x148a028c19d10fa 0x14e1fd82df05b6) (w 0x2e4c12a81fd06a5 0x46c3a4408982b6 0x252051c7410e8a 0x1cc2057c04f06b6))) (q (q (w 0xbcc3b540e38a72 0x3a073c76301cb 0x5bc331899f061a 0xc3c0b8400f809e) (w 0x83405b883d022b 0x20f41d240a38146 0x4c61f282b28257 0xeb2091c1230945)) (q (w 0x15d427a813b8936 0x5960cf83cf0a22 0x155424884cb0239 0x562708014823b) (w 0x97a0b8c68d053d 0x6361ca83d3069e 0x14e1ca899500a5 0x8d20cec37b0621))))) (q (q (q (q (w 0x56c549419f86ea 0x82c10088a88343 0x79c04182d483b3 0x80628485d68107) (w 0x802006c00d1171 0x10840c184f70aea 0x65446b843d083e 0x20e0d180828307)) (q (w 0x200415b807d037d 0xce4209407d9012 0x2c52086c007021a 0xb4189400d801a) (w 0x3c415882b501de 0x187c10483150abe 0x18bc0a9402d854a 0x2240d941538cca))) (q (q (w 0x4b405c81230176 0x13b40ad82e91726 0x83436782a50c5e 0x6fe57e80908247) (w 0x80628584510a35 0x81625f8b7f053d 0x83431786cf0655 0xfa40c54207854a)) (q (w 0x82e26682968317 0x1cc204ac3ef0129 0x74c03c407380e6 0x6c60e981b080f3) (w 0x1cc20d6c1ad0e61 0x1ac398416982d2 0x7960f2873080d7 0x15020f0c1e10e61)))) (q (q (q (w 0x74c0b9421583a6 0x88e0e986e682e7 0x120a112c1d30d8d 0x1294398423583a6) (w 0x97e0e989d88497 0x1cc213dc1d30955 0x17f4398427f90de 0xac60e98a20852f)) (q (w 0x13fa15dc38f0e61 0x74c17f42c983a6 0x69e0e981a685b7 0xec2093c1d3024d) (w 0x74c36942df83a6 0xbfe0e9852685db 0x130a187cb5b0e61 0x74c068431183a6))) (q (q (w 0xcae0e983ae81a3 0xd0a1a7c81f0e61 0x74c1fb434383a6 0x1be037873086a3) (w 0x1cc20a0c1d30281 0x5d439841d390c2 0xd4e57d873082eb 0x1cc205fc0bf0e61)) (q (w 0x2b5c398425784ae 0xc7e18f873086ab 0x1cc20b8c1710e61 0x165c39840d981b2) (w 0xd6e009876486af 0xc520e3c385038d 0xc5208cc48f0232 0x59615b816503fa))))))) (q (q (q (q (w 0x14dc56742b79012 0x7521ccc52d071f 0x14430f819b03da 0x1460ad84cd054a) (w 0x1e120cdc853027d 0x8f412741d59056 0x1b2458d862d049f 0x126c152862f04ca)) (q (w 0x1b3c266815b096e 0x1dbc0ea839d841a 0x14b40eac2490ed6 0xe7e07183990ea2) (w 0x95c1d1c0bd0011 0x14940044257810a 0x1c2c1f48765063e 0x1d9218fc3dd04ae))) (q (q (w 0x2d41e183dd07aa 0x22c412a819106f6 0xa9431782090aee 0x1b3c44782e1112a) (w 0x31426a43af841a 0x1e141d780510eca 0x56c44782e1073a 0x9243a8876b0eea)) (q (w 0x1b3c1cf839909da 0x1d92028c0e3041a 0x3164cc868102f6 0x1d42028c0510ff9) (w 0x1443b941d583aa 0x16dc4f68adc80a3 0x48c3b143998b72 0xe62091c7510ed6)))) (q (q (q (w 0x20d456743998802 0x1d9440c817a873f 0x95413585370732 0x8243b5815b0c5a) (w 0x18bc1c782490ea2 0x38c1068895054a 0x126c0d0426b80a2 0x1d94200809108ca)) (q (w 0x1b3c124876b0246 0x38c29b8051041a 0x1d920d0c26b071e 0x68429b8123036a) (w 0x144135838f01c6 0x48e190827680a3 0x3a028c52d00a1 0x1dcc3b4876707ca))) (q (q (w 0x6860378256801f 0x1172028c53500a1 0x56412a425781fe 0x18bc12741598176) (w 0x2a20c7c2a5031e 0xe7a054c0ed01fe 0xc3c19a40ff9026 0x3fc41a80a9049f)) (w 0xa98ea2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8523220013704555978866),(5,66499000275189672045895722),(6,4036922185888840249218562394648995687376961574),(7,614085967374745421759193399328),(8,1116976276310638614),(9,1761313),(10,76473745654663023385190576),(14,1121499123834781831),(15,14161666199),(16,102816619053134),(17,1117019163707097185),(19,1139534413333717165),(20,792726453418598542),(21,139104395567159),(22,284758550716163460821070184477),(25,6125438744705404038538038238920710),(27,34760565381073707878440974),(29,1121499123834839191),(30,8634058128876406464538),(31,111611974221965),(34,517964540790104090),(35,16107323535),(36,69521499588920504027045927),(38,14429692049),(39,428),(40,15772106807),(41,9187519003931036016754),(42,1139513522344231051),(43,8633778838071021101103),(44,9799065713),(45,15101288605),(48,119857236893723),(49,1751943688910684175),(53,9731956782),(55,10537230382),(56,1035928528602734689),(57,9597673518),(59,1085491219751690440),(60,7600707155339020124207),(62,174853943860758061789782760731833536081971892958446160900102897681),(64,75264635300034418968510553),(65,91277847448039477437915153),(66,10268762158),(67,70730646931632093450600495),(68,7261870192064704909931283600498710),(69,995415378846400626),(72,8338914727845095194738),(74,846787561083497463969036558358),(77,1974318),(78,8043748798918967836787),(79,15772270689),(80,1058466322848080019),(81,569518312129322200471960215577),(84,8855423545961278267438),(85,950359589014364275),(87,36574212297355938035589142),(88,842274846687944858),(89,34759827421229969580310534),(92,11437373171306787553299),(95,842273195205484590),(98,123707273224215),(99,65894057930196371574030368),(100,8154442781860782784658),(101,12987052816778924843040),(104,8486470661088258187311),(108,7932937721840172687406),(109,7896026203352466604166),(112,104576695600647841765367834),(113,1925166),(114,1035876298645954582),(115,1035941169899167766),(116,138550948626493),(117,9335174024612942643314),(120,34760565182894980355907613),(121,563012083009683516),(124,4612203994514123972650),(128,1558296054712647754),(129,103367400792108542871592982),(130,1540279456911376406),(132,837770147146031219),(134,1058466323317743731),(138,846820508149536170096974290966),(140,3947868971642803986461),(141,4243215057748501389391),(142,931003756031114381797075394676),(143,1540279456911474710),(144,1974374),(145,7261850416457106974588870177710122),(147,8486470650642897723439),(148,70730646931578211273465906),(149,15533140412437671641110),(150,3800385095994014294027),(151,84672462856327),(152,307045703955184262902547406880),(157,134152364900451),(158,1053968764427460658),(159,123155772473377),(160,11142482000992471924750),(163,222104838832168),(164,69520835506133846121111594),(169,103669853607938883508887577),(170,563013732679901244),(171,13208413748962376736809),(172,11437373169107428827143),(175,123708951314577),(178,940943842255763620476385353773),(179,111834272426527470155358258),(180,127005875298350),(181,1139534414541709485),(182,113643491678320666228826199),(183,53332488683552),(184,9335174024062179360814),(185,1035920284480225327),(186,968358592347521070),(187,136904298930380),(188,91282754466637057448337422),(189,100065759387671),(190,1053968764359983142),(191,31736221446968253834412038),(192,931039717331005828323848421448),(193,5131915129939209256279175743225883),(194,1121499123901980838),(195,131955221020811),(196,1080992019110232231),(197,544998782669348889),(198,76473745654661923806494834),(199,68308773433751125872795686),(200,544999334170386520),(201,1139547609688113266),(202,416),(203,12618117929805699014681),(205,1008890439036698657),(206,6567585888473581248568),(207,63140865398124028405534714427599429704),(208,10537345070),(210,9335169526510873321587),(211,8486520188037359353903),(214,102815813951534),(216,1053936882281431087),(217,47834259308566),(218,9187491978484712587378),(219,4612194984015260409898),(220,32989308665882),(221,75264635318065312367788238),(222,8485984209099603533871),(223,72846414694414432224067698),(225,842273745968218226),(226,76473745654661374050680946),(227,75259875432023017860251670),(228,123155772538913),(229,9335043395481851289746),(231,76473745587108477003858034),(232,1035891143395065898),(233,842267148361449518),(234,5132063720527393858438840277458991),(235,1360113478899417102),(236,284758549830683712087677796358),(237,1360112928808026126),(238,100615649910926),(239,123709622509772),(240,94019452526638),(241,12282208401),(242,11476787246),(243,91277847448039477437923375),(244,1035945567341592590),(248,311),(249,5755866086190589894703),(250,846818694760842776950768074774),(251,121502545149984),(252,12618009843414642122777),(253,424),(255,11585118260682304167978),(256,114852565058373787259985949),(257,12282183815),(258,76473745587089785239273586),(259,64984227425315542352191535),(261,36574175471421784959795225),(262,420),(263,36272091640008663909163026),(264,34456525915544702910005266),(266,1080992568866095151),(267,8634112174271494742030),(268,132503701987442),(269,113811735593098),(270,102816619585650),(271,100617327632498),(272,8338914727844826472562),(273,1053958323831988271),(274,1035943925054070831),(275,819754100241612915),(276,8080516178031825469574),(277,136904768463029),(280,13577348635934797389872),(281,7626493056676983223126425174900808),(282,569508639874070957905364803631),(285,896306371543924372040243961903),(286,124252666609715),(287,9334894775044209459368),(288,8486326530504804843567),(289,113809789468807),(290,16980074653),(291,481918149437284378),(293,6899902023371278147630),(295,131955221020718),(296,11437499272096421175318),(297,1396146674501730326),(298,1396146124410372118),(299,120410080870557),(300,4612167953620597448730),(301,119857237205085),(302,886401642377635721902182293551),(303,76473192009122788559372335),(304,76171477238696330990502002),(306,413),(307,76472896852210410891444338),(313,48384350765078),(314,4464512927989814886425),(316,463901001410535438),(317,569508639874070957905968783407),(319,9799065646),(322,481935743771099215),(323,34156139364758386114945066),(324,9335174029561348718773),(325,128655343083563),(328,517972787932479526),(329,63779392733266),(330,940939013525403961419945697309),(331,828762946549137454),(332,563016481593065532),(333,842273745229897842),(335,1139547610090717298),(336,7626800098753644282063944331755574),(338,432),(339,8338910223695779127410),(341,26391433527334),(344,9187564044321865908271),(345,307045703955184262902547415072),(347,517290349550174368700421426915617247027247),(348,517973337956999210),(349,10067517486),(350,544997684231733304),(351,1017933926738837618),(353,102816619323506),(355,139100771664029),(356,9003065053097269018671),(357,563013732679901276),(358,76171477238713925323776114),(359,9298001285247925452954),(360,9335133493865563725938),(361,12766200861180406939674),(362,463901001343385614),(363,220457719136328),(364,563003285641101341),(365,69520134534365949092315183),(366,1135026959375073312),(367,126456119320623),(369,225331384385924658206408327174),(371,6936839127603273488371326264623110),(374,8633918497493259206703),(376,118761685459015),(377,463919145969901590),(378,118209782104198),(379,12349530259),(380,66194370657973198062354454),(381,1053962166820683855),(382,76473745654644879362752685),(383,70729060223369592003510319),(384,968391031765778567),(386,83016886444082),(387,4612194984015730008106),(391,10335952942),(392,8486326530504804917295),(393,11142315338119445266446),(394,481918149437308975),(395,16107307087),(396,86321931567238),(397,103367622153040725921095702),(398,123709756645515),(399,5792899202421480955950),(401,113808983547975),(403,1396198901304148006),(404,303),(405,76473192009125537338515503),(406,13893034119),(407,138551015956594),(408,1058469622188712090),(409,1053963273782313099),(410,16107815056),(411,1139534415481421978),(413,307043890308155370335036063782),(414,8486488680436113793171),(415,1967619063543171546052846694842374),(416,8670811987839701573747),(417,8634062628076712517679),(418,118210050842758),(421,1892398),(422,1558295504352813130),(423,13892796462),(424,70729097265501268687601711),(425,14429937710),(426,10067435566),(427,14697979950),(429,704545),(431,1053968767850012742),(432,138548934877277),(433,1695856),(435,100616455241875),(441,1139547609016713330),(446,109416273159295822887477290),(447,968376736503914610),(448,76171182126839191989338268),(449,9298276038360434098290),(451,856720399398518237010145697818),(452,7505070978810781986970028349177906),(453,569520124632220564321810636822),(454,34457559077345613054541842),(456,84672194420870),(457,1013429777355882610),(458,120410953375858),(459,990912328974688403),(461,120410684416114),(462,36574175471406391864254511),(463,16107962414),(464,963886882650996851),(465,84122774093958),(466,12618554848791562485782),(470,134155586650226),(475,986407080079843475),(476,8080637777418975797363),(478,569518312461471699435135221875),(480,134155586912370),(484,7140032177226632345236223594078240),(485,134154512908402),(489,139104933027954),(504,1139531116342124698),(514,1693419988130267224),(516,1139531664151781490),(518,15101288601),(520,12618036865563303231567),(521,8080637785666051260531),(522,9335174030110500823154),(523,9298172442926432616593),(524,1657386792527921200),(529,1711436585663037500),(530,94909975052706117683920943),(532,1711436585662906428),(533,13825351777),(535,1017928977057505394),(540,842273746773524594),(546,124259646742642),(549,1824026575072108616),(551,1842038771873669164),(554,124259109585010),(563,129205167079563),(564,9003029041347177382002),(567,124259378307186),(569,111829918476942290041921591),(573,1135028616763613340),(574,123155504037921),(575,12618009843415447429145),(576,128658296430691),(578,12765628834750780792858),(579,34760565381070958293868591),(581,111829881547431942942285874),(582,1017933926738862194),(583,481917599077490714),(591,6863013045421294633075),(596,1062978718233084019),(599,126458200178759),(605,75263971167721363864731762),(607,1139547610090455154),(612,1099002568590942322),(616,36272091640008665385730100),(621,842274297670320242),(622,1139547610761625714),(629,626472622134709627167352127603),(631,1121496924475957398),(632,1139547610493157490),(636,8338770595064497520754),(637,986406526230118514),(638,15034073201),(640,1974350),(641,8043748803866770071667),(649,1121520564311597170),(651,8338910223695174844530),(652,828762947287335026),(654,1017931725567844466),(655,68312278770055771986509938),(658,118761685409906),(661,1135039063399309484),(670,579422134970316159343226077299),(674,76473745587107379573063794),(678,9298280537012527595635),(680,6899902032168378056819),(683,8634112154473709068347),(686,108207494967663784778072111),(687,4243233054552609906714),(690,1139513521673158810),(696,14698537099),(704,12282183818),(759,12282159242),(763,224851335921670),(769,3547451),(772,3318049),(773,220455571390504),(774,216059672625224),(783,3547439),(785,10335903790),(786,131951059410991),(790,11437499272096421175334),(791,3547447),(792,1974378),(793,136351858401432),(794,9664602191),(796,8264992611671437213754),(802,3285347),(805,224306009833544),(815,11437526291494759424041),(817,3514711),(821,131956429406352),(823,3514715),(828,120410617757883),(829,3514721),(830,1058466323049701515),(837,1053955572166901857),(845,10335953035),(869,9664471119),(871,3449191),(878,118209782104209),(885,14698381499),(887,76171182126839191989092411),(892,128657558978707),(896,14429593735),(903,1117015867252736089),(919,129207382007947),(962,136351656902713),(963,69521167673662056447795350),(984,109412398870107956040917039),(993,1121528812863414441),(1008,14698029195),(1009,16107962512),(1011,3099395317540793450536),(1012,3481959),(1021,10268819591),(1024,11142315338119512449038),(1026,118209782169742),(1027,15772418254),(1032,121504357154906),(1038,14429667481),(1042,995415378779332754),(1045,16980385945),(1048,9799065678),(1050,1695790),(1052,120406926311558),(1053,14698111110),(1058,139103053766856),(1062,13893066891),(1066,12550611091),(1071,120409073827982),(1075,12550627462),(1089,16980386007),(1095,13208413754460270542886),(1098,3449203),(1100,8486484158686758821927),(1104,14429642890),(1107,1918659564040838266886),(1112,13651153631026661179442),(1114,1139544861244612796),(1115,120960977617083),(1122,11476877451),(1124,14161232019),(1127,3481963),(1131,3416427),(1139,12282110087),(1143,13892788359),(1148,120960977551494),(1151,842273747645841542),(1155,12282183827),(1161,1013428127551529110),(1163,1121520016703504534),(1167,14429905050),(1173,120409141239986),(1187,113809789468811),(1192,75264635363109005894017224),(1193,136904298954967),(1197,13208413754460270772294),(1204,1843289),(1205,1843293),(1215,26297235985448724523532298),(1228,15101255837),(1231,12618090910408166268998),(1235,12282085511),(1237,1261591),(1240,118761685434451),(1244,132503232192657),(1246,114852565094406983399596124),(1253,102816485294234),(1277,1139544862318362829),(1285,1121523865061089449),(1294,13892796561),(1295,9335174029561080512725),(1310,10268844167),(1314,139104932864217),(1316,16980582625),(1321,12282175630),(1322,14429937811),(1325,981904030141407378),(1328,12550643854),(1335,9298276030114432434290),(1339,16107815009),(1341,6899906535768877908119),(1344,98416425255046),(1357,76473561110659443088392348),(1369,120410684416142),(1382,14698340499),(1383,16107962574),(1386,120409074057386),(1393,13825605745),(1394,16107307105),(1396,8634062630277010899082),(1401,13825220625),(1402,15034073232),(1403,12282183833),(1404,12282388627),(1411,1974499),(1416,124258908258418),(1418,13355929156955920621615),(1421,13872496542763753201720),(1431,108202698242195238399959087),(1435,103916131229846),(1438,12282208403),(1442,103367622207080622914215958),(1449,8486430115490425069607),(1461,16980385949),(1462,12765583798204147130397),(1469,16711950555),(1470,16711950493),(1488,113259361722383),(1497,8634098644228005576842),(1504,127005942538378)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567623 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1f9a07fc4010375 0x256c0ab857b05ca 0xdec1d380ff0ee6 0x158c2ba850f0a1a) (w 0x12042ab82fb02ce 0x1dac3b787630eda 0x225410486cf0492 0x2a41cf8051041a)) (q (w 0x2c52054c8350ea2 0x12042ae81e70a8e 0x9243b5876f0eda 0x1b3c152861f0ea2) (w 0x1440ca88d7041a 0x14ec56740a98152 0x55e1a580a881ff 0x1ac13f819b08f9))) (q (q (w 0x2e2ba800a80d7 0x22d2054c0ff0151 0x182005c4570016 0xabc054800b16d6) (w 0x1db40d1855f062a 0x1d44104805102ae 0x1da429d842a8017 0xdec21a87668337)) (q (w 0x26f4458843d0842 0x1dca0ddc32101da 0x13dc05481bb16fa 0x10940d1855f0a16) (w 0x1b543b7876d0eea 0x2254152860304ca 0x55c0ca88d7041a 0x2c3a8820900a2)))) (q (q (q (w 0xecc05683a08017 0x2a623183f1024a 0x2b60fc86090285 0x12fc10282390511) (w 0x49600580510492 0x55e092834b094d 0xb2c0b783a90b05 0x6845b6872282df)) (q (w 0x147c385876706f6 0x1d941ee83f50122 0x1da43b981310566 0x1d4412485bd0ed6) (w 0x13c33784a70016 0x1d920ddc76f00a2 0x223c3c283dd05e2 0x56c1ce82b30262))) (q (q (w 0x9243b587690ee6 0x2c10686cf0b7a 0x4c63b781bb0ea2 0x4dc3b180b50635) (w 0x1da43b9806b106a 0x13c331835b0ed6 0xe9c08f406b8262 0x1b142478585049a)) (q (w 0xbbc453844f0062 0x2e4138826d03da 0x79c16a83e5111e 0x1dcc0ad839d02da) (w 0x1b242de876b0ed2 0xa94317861f04ca 0x834367804f0cc6 0x1ac1ad800b0346))))) (q (q (q (q (w 0x144098876d0ea2 0xc63b7819b0ede 0xc4092853b094d 0x13da018cacf00a2) (w 0x1dd428584fd0246 0x1b3c152861f0ed6 0x1dbc0ca88d7041a 0x144018876d0346)) (q (w 0x1dca035c39f0ea2 0x1ac2568775056e 0x1b5446b876f0eda 0xe7c13281950d5a) (w 0x14401887510016 0x112c360816e80d7 0x7bc0f681470c16 0x180c143837703fe))) (q (q (w 0x2c3b582a5060e 0x142c3b4806b0b3e 0x68c3b780310eea 0x1443b68751073e) (w 0x1d9c1858256823f 0x1b040b784430896 0x1a1432287230642 0x128410081ff09ee)) (q (w 0xc1c36a860311ae 0x142c13282a5032a 0x2c08f84ad0346 0x1dbc035859f0ea2) (w 0xc43ba80510eda 0x2b208fc39f0ed2 0x7b4453814705de 0xa1c05c803503de)))) (q (q (q (w 0x18bc1ad815b05aa 0xd60278663054a 0xb2c1ba83a709a1 0x11fc0fc830d0896) (w 0x128434286090286 0x7fc27b807b006a 0x198c46b8ae50402 0x65418386d50c06)) (q (w 0xd6c13282a5009e 0x142c1cf81a3023e 0x1dbc3b687750ed2 0x14401887510016) (w 0x72a018c06b0b3e 0x24429283ad0116 0xf741f48765106a 0x1e1458d82bd0aea))) (q (q (w 0x129c3b5882b0e16 0x1dbc12487730696 0x99436480310016 0xd6028815700a2) (w 0x1ae1ab86f90011 0x68404288350dde 0xc7a03dc75100a2 0x1d9c14a872300de)) (q (w 0xaf41f487650122 0x1dac03d870b0f0a 0x1dbc3a8800b094e 0x1b543b987750eda) (w 0x19bc152860304ca 0x1ee0288249009e 0xa543b3883500d5 0x1db40d080850e46)))))) (q (q (q (q (q (w 0xd41a5807a80d7 0x1dd4035875080f7 0x180c13286d5006a 0x144027866f054a) (w 0x4142ba808080d7 0x1d94257815502f6 0x1dd402d809101d2 0x2045be86ee8103)) (q (w 0x924253806b106a 0xd43b6876f0ea2 0x198c018807b0016 0xd61a58051009e) (w 0x2dac24a81f31021 0x1dcc0ea853b0ec6 0xd424487510eda 0x1ae01880510b7a))) (q (q (w 0x1894378823100f9 0xada03dc50b0346 0x1d9c2068785073a 0x1ec0af87630476) (w 0x1dd428584f70642 0x7ec018800b0ee6 0xa9430f86d50d5a 0x68c3b7819511ae)) (q (w 0x14403582650eda 0x1ae01a87510492 0x129c03dca4501d5 0x1ac018800b024a) (w 0x8f40aa407d80a2 0x126c5be80e9084a 0x1dbc3b687750f62 0x180c00580310ea2)))) (q (q (q (w 0x1ac0ca88d7054a 0x2e03e8051006a 0x14c400540318136 0x32c0c18766806b) (w 0x207407687650152 0xd43b1802d0e46 0x197c027867b0346 0x3b43b982a50c5e)) (q (w 0x82418a82af0abe 0x1443b680310ea2 0xc34192864a805b 0x267c08085790bee) (w 0x11cc0c180f501ee 0x1c8c0548767070a 0xd6c08c83e502b2 0x68c3b9802d0026))) (q (q (w 0x18bc027866f0cc6 0x3b41068895054a 0x82418a82af0abe 0x1443b680310ea2) (w 0x18b40ad8120805b 0x1d44124802d0f0a 0x2c01882a50c5e 0xd60de8500805b)) (q (w 0x2bca035c7670eda 0x134378806b0a76 0x1443a88249037e 0x1da4016800b0062) (w 0x1bc402e8028809b 0x79c04182d503d6 0x10240a781210346 0x1343b280cb087a))))) (q (q (q (q (w 0x19ec3b987510056 0xc4152861f009e 0xb4028800b0eda 0x7cc3b140298ed2) (w 0x6fc3b3806b0a76 0xc43a8800b0492 0x1da401680510eda 0x9401f88f8809b)) (q (w 0x1bc402e808f011a 0x79c04182d503d6 0x5142c240258346 0x1b0434984d70302) (w 0xdb416b860d0466 0x943b5853b0ec6 0xd2421e825b089a 0x1343b283e50196))) (q (q (w 0x16f42a180290e46 0x19ec3b987510056 0x187c13286c9009e 0x2c3b68031054a) (w 0x963b4802d00a2 0x50c30380630a01 0x79c16a80b900fe 0xd6c0d1876b02b6)) (q (w 0x18bc30f81170a5e 0x9340ce4029854a 0x14c43b182f30822 0x14bc0fe87730ed6) (w 0xf9401487230232 0x1dcc06e802506b6 0xc402786630ea2 0xb4028800b0eda)))) (q (q (q (w 0x56c0c740258ed2 0x14bc014c4a70ed6 0x1e1438583f50057 0x9243b4802d004a) (w 0x14400580310ee6 0x3140788722804b 0x18bc12482510c5a 0xfa404a402d854a)) (q (w 0xb4441876502f6 0x9441587850e16 0x1dcc018804f0cc6 0x14412487510eda) (w 0x2c540fe813a804b 0x173c1578509062a 0x6340e2402d8ba6 0x68c0ad800c807f))) (q (q (w 0x1b3c3b6876b0902 0x36106819511ae 0xc43a885bd00a2 0x13742a784f0809b) (w 0x12fc1028239046e 0x14412484a7009a 0xb2012c0250016 0x235c3b6876903ee)) (q (w 0x14bc012404d832a 0x16fc58a40258016 0x4f4240800d062a 0x8240ca88d70eda) (w 0x3602880310ea2 0x4b4597806502fd 0x1d9405c85310ec6 0x129c124809102ca))))))) (q (q (q (q (q (q (w 0x1b3c31782650daa 0x79c0ca88d7041a 0x180c0ff815b0c3e 0x68c16a8775054a) (w 0x943b587510eda 0x34005803100a2 0x3401a8766801b 0xc43a8876d0016)) (q (w 0x2e005852f00a2 0xa141c680970909 0x96005873e801b 0x8d2018c377033d) (w 0x35c4028241014e 0x3b40fe848e806b 0x35c40280518482 0x146028813880c7))) (q (q (w 0xb9c286832509ed 0xbc2b883e90ece 0x44004870b05de 0x14405a80cd0186) (w 0x1dbc3a880630eca 0xa2c3b9876b0eda 0x235c02786630a6e 0x460128835032a)) (q (w 0xbe02e806d02f1 0x187c017832d0021 0x20d43a8876d054a 0x14ec29880250a6e) (w 0x1962378a1e8023 0x1ae52d88250325 0x2410f839b06e5 0x254203ec32d0ae2)))) (q (q (q (w 0xa7c234801f1226 0x1fe1e982d1094e 0x1512040c07d0a76 0xe92032c07d00ca) (w 0x1c2c2b8807d87ce 0x2d406680c30012 0xbc03180510eca 0x198c196876d0ed2)) (q (w 0x20d4152861f009e 0x18e3a88537004a 0xbd2041c1e30e45 0xcb441a8065034e) (w 0x20c57240658022 0x1dbc3b687750402 0x9943b486d50ea2 0x14dc253802500ca))) (q (q (w 0x112031c53b00c6 0x14c4031406584b6 0x6cc18580b280c7 0x1d9405a815d00be) (w 0xaac40082e10612 0x1bc41b4803500a2 0x187c0af802f0c4a 0xae41528321068e)) (q (w 0xa2c3b5832d03a2 0x2c3a8873f0eda 0xbe0318537106a 0xc541d580ef041d) (w 0x3a40aa80f3048e 0x1db43ba8b7d0e46 0x20d400587510ede 0x18c04080110b3e))))) (q (q (q (q (w 0xbc29b80250022 0x2b3c008c53b0a62 0xcf441d8174805f 0x127c0b483bd01ae) (w 0xcf400880d901ae 0x4457140358022 0x34c066883880a3 0x9402882bb061e)) (q (w 0x2c01a873e80bf 0x20ec1878634806b 0x12bc0be81510212 0x9407180110ec6) (w 0x40c3b34035806a 0x35c3b280110ec6 0x13c33182bb016a 0x1dac01a802500a2))) (q (q (w 0xb442a240358ede 0x17e02f876e80a3 0x9fc031c9a70011 0x1be59e806f0103) (w 0x64458d82b504e9 0xf040fe85750372 0x1c2c1bd84471622 0x18441582d3090a)) (q (w 0x1db403783810e46 0x1d8c3b587730ece 0x1b2425387510ede 0x44027866f04ca) (w 0xd402f802501c6 0x2df40174061805e 0x14428e80c880df 0x129c0b882d1039e)))) (q (q (q (w 0x38c037838101c6 0x9402f8035005e 0x2201ac0610022 0x17e56687e111ce) (w 0x4dc05a896905e5 0x1d8c3b5800900ce 0x1b743b288e70022 0x9401a802f05be)) (q (w 0xbc0088334805f 0x15a01ac34b005f 0x78c02f87670a6a 0xbc01a80250c6a) (w 0x1dbc00887630ea2 0xd602981b4805f 0x14e3b480650ecd 0x294c17b80410011))) (q (q (w 0x722020c28315ee 0x106473804103c6 0xa5c28c8bc104f5 0x3ec14180c314a6) (w 0x4fc23e8b3d15ee 0x2e005873f0082 0x1da2020c09b005d 0x14b401740618046)) (q (w 0x544189863080cb 0x1d4401780d7093e 0x1d9c5a2870a80df 0x1c4408187148107) (w 0x198c08a408d8e1a 0xd741af408f809e 0x35c068806f093e 0x104a037c0110ec6)))))) (q (q (q (q (q (w 0x42441d843b044a 0x1bc257817d02a2 0x1db40e8837d0642 0x233c152861f0516) (w 0x104032801103f6 0x196017852f004a 0x1da403888e70d95 0x4401287630ee6)) (q (w 0x14242588b1480df 0x15d408e83dd080a 0x19422b802d0922 0x7f4130402d805e) (w 0x5440f5802d084a 0xa2c3b681db03ae 0x443a8876b1742 0x9943648b0700b6))) (q (q (w 0x1dcc0fd88cf0c06 0x14b402f82a50c3e 0x94032802f0136 0x6f404d402d80de) (w 0x1d443b187670eda 0xb4017852d0022 0x1d9a016c02f0a5e 0x443a8876300ae)) (q (w 0x16e0f186ca80af 0x17e01280110ec6 0x35c1ca84bb0f0d 0x26e41ee801480df) (w 0xf4c0e7804d108a 0x1bc402f85130ea2 0x2c3b4804106e2 0x2c1c29680110ec6)))) (q (q (q (w 0xbc0168065004a 0xf7c11784d0802b 0xb641b5842907c6 0x1dd41b080e9084a) (w 0x180c02f8723002a 0x167c13282a50daa 0x1da4020852d0ec6 0x2c1c03787650016)) (q (w 0xb4012802f0a5e 0x15a005c01100ca 0x1da4020800b00b6 0x9429680110ec6) (w 0x1ac14f400b805e 0xb45bd800a8023 0x1042968056802b 0xb40058b7d002a))) (q (q (w 0x56147800b805e 0xab412580ab15d1 0x2a012c00b1396 0xb04005402d8426) (w 0x1060d5800a805f 0x2a026c1af0015 0x44400540578226 0x17e087800a80b7)) (q (w 0x2a032c10b0015 0x3f4005406b853a 0x246083800a80df 0x2a04ac2a90015) (w 0xa8c0054097855a 0x2a610e800a814f 0x2a055c1ad0015 0xb1400540ad8352))))) (q (q (q (q (w 0x2e642a800a8167 0x2a062c0150c71 0x10bc00540cb90ce 0x36621c800a81a3) (w 0x2a06ec2230015 0x217c00540e994c2 0x3be12f800a81d7 0x2a078ca550015)) (q (w 0x136c00540f58cfa 0x3ee27c800a81ef 0x2a07ec2c90015 0xb6c00541038772) (w 0x426093800a820f 0x2a085c2cf0015 0xbfc005410f85da 0x44e233800a8223))) (q (q (w 0x2a08ac8b70015 0x15400541178656 0x466375800a80ab 0x2a08ec2c70015) (w 0x864005411f8686 0x4961a0800a8247 0x2a093c16b0015 0x19e4005412d872e)) (q (w 0x86010800a8263 0x2a09dc1850015 0x2c4005403b8076 0x4f60e1800a8163) (w 0x8420a1c5510015 0x24ac0054015802a 0x51e161800a828b 0x2a0aac29b0015)))) (q (q (q (w 0xd440054027804e 0x566114800a82af 0x2a0aec2a70015 0xd14005415f86fe) (w 0x5a6122800a82cb 0x2a0b5cad50015 0xd4c005416d83a6 0x2fe05f800a82df)) (q (w 0x2a0b8c84d0015 0x74005417591fe 0x5e653d800a803b 0x2a0bec5650015) (w 0xcbc005417f847e 0x88416680088017 0x11141994181872a 0x13241ca81810b3a))) (q (q (w 0x7945594181891a 0x20d457480250a7a 0x5bc07180bf00be 0x20d404d8ace804b) (w 0x4d437c827e817f 0x60e02f80e3069e 0x4e2042c0850195 0x202039c0d300e6)) (q (w 0xa4a040c0650122 0xe1408d84b50b42 0x7ec0ae849d0fd2 0xba43cb84a70f4e) (w 0x28a0c2c78b0f4a 0x85c3b140a387ce 0x63e051808c831b 0x5bc07188350079)))))))) (q (q (q (q (q (q (q (w 0x25a4047419181da 0x20e0418772832b 0x125c1ee89ab011d 0x1d9405f88350322) (w 0x4d2012c16f004a 0x1d320c8c0b904fe 0x12bc0cb419b8542 0x66c0cbc70b0ee6)) (q (w 0x198c36481910f0a 0x5bc3b2804f04ca 0x145a0c8c09b106a 0x66c1aa830503fa) (w 0x5bc13286c90f0a 0x60c01280850012 0x24403280e3094e 0x93a042c09b0322))) (q (q (w 0x1dd20c1c09b069e 0x1d8c3b3872304b2 0x26c02881918eda 0x129c41a80bf004a) (w 0x3b402f806f010a 0x960b780e30306 0x14605a81950ec9 0xb6016806b09d5)) (q (w 0x5b409c81e106cd 0x9403980ab0bde 0xabc04a4085812e 0x21431181748137) (w 0x94040802500e6 0x1dd40db8766804b 0x1d9a039c76d0ec6 0x92040c77501c2)))) (q (q (q (w 0x5ec12a40258696 0x9743b640858e7e 0x2ae3b587730e7e 0x133c12a82ef03b1) (w 0x15740ad80f90522 0x2fe3b587750eda 0x12a2070c33b0521 0x14aa071c339009a)) (q (w 0x1340718095039a 0x622026c72f00ae 0xa04505813b09ca 0x5cc0a5854c80af) (w 0x43a04ac13b0562 0x38e012857102ea 0x2841b380b104c5 0x564020800900b6))) (q (q (w 0xd32020c57102ea 0x16e175897f05c6 0x1e2050c9690255 0x1e609a8133002e) (w 0x2c61c880650011 0x9207cc3030139 0x5340d8414b80f2 0x5360878143044e)) (q (w 0x1e9a0acc0690269 0x4bc335416d890e 0x5ce0b8800882df 0x5020bac3910fc5) (w 0x1b4152861f0092 0x1dbc067813900ba 0xd9421d81668093 0x2a041068139112a))))) (q (q (q (q (w 0x14dc07780dd03fa 0x2fa0c1c007004a 0x1cfc05c853702f6 0x1b3c152862f0ede) (w 0x1243b28183041a 0x5d407f8acf004a 0x12403a81348093 0x3542814049959e)) (q (w 0x1bc076805280eb 0x17c06580750eca 0x422024cacf0092 0x35c4a380090a76) (w 0x3fe1968053804a 0x2d402b83dd0749 0x13c4a380550cc6 0x14ec08b80e30012))) (q (q (w 0x3fc19680250a6e 0x38a02bcacf0092 0x2bdc38540418082 0x1d943b482dd07ce) (w 0x15c196804101fe 0xcb40658049159e 0x4c202bcacf0092 0x29408f816b0a0a)) (q (w 0x9408180091502 0x4cc09a80170026 0x1dbc02c813481ff 0x4c03e876880b3) (w 0x16405c870b06b6 0x4cc05a804f0cc6 0x1f60f4876280b3 0x16602b80ff00b1)))) (q (q (q (w 0x5c403683a308f9 0x4d400b805901ff 0x32a02cc0570266 0x1bc09f81c9147a) (w 0x15e02b80590213 0x3a02cc53b0155 0x12b4567836f0082 0x1dbc03087690eca)) (q (w 0x3e024805702ca 0x3c069824302dd 0xcb4567400f8092 0x3c03280910012) (w 0xa64062400f8092 0x10f43b1836f0f5a 0x2e405281c9022a 0x46408182af0012))) (q (q (w 0x4d400b801300ae 0x10600781090266 0x4ac38780bd008d 0x15c0098041041a) (w 0x42409a8133016a 0x5c07f876f001e 0x3c0848133026a 0x50c4628008801f)) (q (w 0x104296811e8083 0x402024c025001e 0x46c1c28443067e 0x1c4438f80bb06da) (w 0x63c384870d0e2a 0x13c33786630146 0x1c54243871680af 0x2dc1c540618e12)))))) (q (q (q (q (q (w 0xe2403080a30e8e 0x1863b2820d112a 0x1dec3a3816d0f49 0x1840fe80ef00ae) (w 0x1d94024852d0a5e 0x1c04980b901e2 0x10600780250082 0x3a024c1250011)) (q (w 0x14b400740578a5e 0xc012814d00c3 0x1e4a020c041000a 0x1da4297807105f2) (w 0x2d4061803b0e1e 0x40c025813902d6 0x47c48f853d0826 0x10400780250406))) (q (q (w 0x35c1de404b80c2 0x1e3c070878c80e3 0x2d40bc808f0332 0x31c3c540a382a2) (w 0x10c0fe811d0252 0x28c09c84ef00ce 0xf7409d85b50aea 0x16f427187c30502)) (q (w 0x1eb2033c52f00aa 0x8c3bd80a3830a 0x45c004807100ce 0xbf2011c52f004a) (w 0x4ec059817d0382 0x122c37a401d803a 0x1a2c1b886fb0dee 0x28c10688950712)))) (q (q (q (w 0x83444a8389003a 0x7f400d8019013a 0x34c097810f0272 0x45c29780230006) (w 0x2cdc0534019804a 0x8e48f8040803b 0x17bc0a780ad012d 0x7f40b340678076)) (q (w 0x83444a80670482 0x14bc04a827d0502 0x1840258019004a 0x19e011800f0082) (w 0x240fa869b0791 0x2d406180cd0e1e 0x4cc027867b0cc6 0x12c00c802300ce))) (q (q (w 0x66007804100c2 0x6c04e852f0319 0x14069813900ba 0x104030804b0032) (w 0x14c40074019801e 0x17c07c40198032 0x1db200dc0d50122 0x1da43b18767070e)) (q (w 0x3b4030804f0cde 0x14c400c805f00de 0x40c29e400f801e 0x10c0a14019823e) (w 0x6402b818c8047 0x9409a805d00c2 0x3c084800f0026 0x4fc18c847c8033))))) (q (q (q (q (w 0x4cc09a801700da 0x3c00c810902e2 0x5e0788048801f 0x66001815900f1) (w 0x22011c0230299 0x22020c12d0e5e 0x5c1db852d009a 0xcc40ef804108ae)) (q (w 0x141404b4041801e 0x232409881331502 0x1604020810d0092 0x5a020c041021a) (w 0xe402d4017923e 0xe1402281010366 0x22640468b5307c2 0x76c4b58535011e))) (q (q (w 0xa94331866f0c3e 0x2d43b28093009e 0x2a0402e80970332 0x3c0128133026a) (w 0x4940248041002e 0xe634d8580802f 0xe4020c52d0669 0x62c3b94017802e)) (q (w 0x10e0bd80828073 0x3a00bc537002d 0x132c2ae404b9106 0x52429481eb0aaa) (w 0x14bc18e8199015a 0x834367814d0286 0x482026c00f004a 0x1db43b38449006e)))) (q (q (q (w 0x1d8c39187751742 0x5c1c88335009a 0x3c4cc804b004a 0x2d4050403781b6) (w 0x3c4106811f0266 0x5c01b8025001e 0x21c1908412806f 0x61c2978ba100fa)) (q (w 0xdc0b280090d36 0xdc4838025002e 0x245a025c173006f 0x1641b1404d81ba) (w 0x33c10686cf009a 0x3c01b8017004a 0x71c3b3404d8096 0x7f43b2873f02f6))) (q (q (w 0x37419b800701de 0x1d9402786630086 0x3c01280dd066e 0x10e026804b002e) (w 0x14ec29880bf0edd 0x1b3c152862f004a 0x1d940bd873f041a 0x13400b8043006e)) (q (w 0x1cfc01c870a8087 0x5440cc82aa8073 0xec09d8625012e 0x1544a382810a62) (w 0x287401281170012 0x6cc19181008013 0xe1422480b50cde 0x1d9c3918947009e))))))) (q (q (q (q (q (q (w 0x86c3ba8765008e 0xca40a0403b8a62 0xc440a8852f0ede 0x774066836700ba) (w 0x94004803b15f2 0x3c5be80e3143a 0xa340d8801c8013 0x98c18881630c66)) (q (w 0x2be40ee80cd06ce 0x14c004804b000e 0x9400b80370086 0x564001814a800f) (w 0x940a68537000e 0xe00380050006 0xc06982430031 0x8a001c025000e))) (q (q (w 0x2e409980c10092 0xc0128af7026a 0x1c440c587a08007 0x32c00140078e8a) (w 0x1c0402881368013 0x17c29a800900d2 0x3a00bc00f0006 0x5c02040199492)) (q (w 0x1d9400d876a802f 0x1cfc01c8ba104f2 0x204391401b8c4a 0x17c0768190803b) (w 0x3c524802380de 0x11201bc0170006 0x1e3b2800712d6 0x220c00388e70195)))) (q (q (q (w 0xdc001805f01da 0x5c0018023001e 0x22840ef89b08073 0x3b4007803d05a6) (w 0xee001805f00ca 0x19bc065801b034a 0xdc0128017009e 0x6e00780030072)) (q (w 0xb6013802d04d1 0x694027866f0075 0x34c0bf8161005a 0x6c01381b10012) (w 0x9400b8065001e 0x5c0118003006e 0x743b2401b8006 0x6c415800e803b))) (q (q (w 0x5e00180170046 0x17c0768883000d 0x1e00c800f0006 0x5c003832d0011) (w 0x19bc03a801c800f 0x1bc07680cb009e 0x1c00b800300be 0x1c47780ca800f)) (q (w 0x65a001c003002e 0x1e385876b02a6 0x53c0b1800101b1 0x5840a74001805e) (w 0xe0c09380d9020e 0x12444a981df079a 0x34415f84550192 0x51c2978b070246))))) (q (q (q (q (w 0x2600180a9004a 0x24007c0350429 0x2282004c0250006 0x17c1ca84fb01ea) (w 0x13ec0fe8326802f 0x3200cc05f057e 0xb7422183ed07e6 0x18bc1b580190ece)) (q (w 0x56c02782a50cde 0x14bc3ba84a70ed6 0x27c3b68a77007e 0xefc01287630006) (w 0xac567400d8026 0x1e143b983f5100e 0x1c2c0128003001a 0x392006c7690e7e))) (q (q (w 0x5ec3b18a770a5e 0x1da4006876507ce 0x5c0da400d8e16 0x25a407340138006) (w 0x14d4009876502f6 0x3c0124013801a 0x7c400c400f8006 0x12443b5847b02b6)) (q (w 0xfc2978b0700ee 0x94200800f16fa 0x1ec10a400f8006 0x3ca00bc0250006) (w 0x11240cc80ed0136 0x1d9c03981910e46 0x5c3ba8b7b16fa 0x64a00dc76d0ede)))) (q (q (q (w 0xf4c20a89fb02ee 0x1b3c044401d8006 0xa9410681b30c5e 0x6c297876b095e) (w 0x4c007876502f6 0x3439f80250ec6 0x11c0658134801f 0xc5c07887010027)) (q (w 0x1d9429a80068037 0x1cfc3b180250036 0x1d92011c00f0ee6 0x14b40114007800e) (w 0x17c1ca83368047 0x5ec1f480ae8057 0x1d8c001801b0eca 0x1dcc3c2873f0e16))) (q (q (w 0xf74014401b801e 0xac014c08b0922 0xae001852f004a 0x9401581810051) (w 0x14bc25387730e7e 0x6c29780070006 0x3c3c287730046 0x1e012873f001a)) (q (w 0x35c0b28155026d 0x4f2006c003000e 0xbcc0ae80b500be 0x14b4297876b094e) (w 0x343b283e7159e 0x1c38587630006 0x99c537400d8ed2 0x98c00281611766)))))) (q (q (q (q (q (w 0x57c06b816501b2 0x11c03140058152 0x51c054852d0226 0x26004800f8006) (w 0x42c11584bd01f5 0x6e054805f028a 0x34c13e80cb0215 0x57426280d901ee)) (q (w 0x85402380e90036 0x51c0548025002e 0x5e004800f0006 0x48c0ae805f0215) (w 0x5c5be801d160e 0x2600180a90012 0x9c10a800102ad 0x340078003004a))) (q (q (w 0x1c001800b000e 0x10441bd80d08003 0x4297876b094e 0x1d941f4804f0cc6) (w 0x243b9800f000a 0x1d8c3858007001a 0x56c10540018006 0x1cfc3b7876b0ee6)) (q (w 0x14ec00040058e16 0x2629b8000800f 0x1fc00883011535 0x3ac03780cb00d6) (w 0x3f400f88310272 0xf4c25f829f0a62 0x129c0018359004a 0x1d940fe80848017)))) (q (q (q (w 0x17c2b88019021e 0xd64010873f004a 0xc2006c0030002 0x1b5400182dd0886) (w 0x1db4285876704ca 0x100452d400f8eea 0x15d42d980fd0782 0x112420c82cb0996)) (q (w 0x2df420b87230c4a 0x1dbc285800f0ed2 0x99435684a70b3e 0xc3b6800b0eea) (w 0x32005c767004a 0x1dac005815b03e2 0x941ac80210e7e 0x14c40038009094e))) (q (q (w 0x1d92004c0030002 0x1e14002876f040e 0x41ac80210e7e 0x1dac00487730006) (w 0x42988025000e 0x292429d80048013 0x940b481c90a62 0xc00083590042)) (q (w 0x108a002c00906b6 0x15d40f685150066 0x26417783cb002a 0x9bc139810506f6) (w 0x1dbc0fe822d01be 0x198c298808504a6 0x13c36a861f0c5e 0x1dac0ad8265054a))))) (q (q (q (w 0x5ec0028775000e 0x1cfc1ad80250e16 0x41ac80210012 0x2e400940018006) (w 0x1dbc1bc86f1147a 0x2c2002c0010ed2 0x1a6c0884007947a 0xc012852d0196)) (q (w 0x2bd40008a3d000a 0x1fea002c0050a62 0x405c8013008e 0x22005c52d0013) (w 0x1c04340098a5e 0xe4c00080b9004a 0xc0058009081a 0x5ca001c001000a))) (q (w 0x405c800311de 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h55 h59 h61 h79 h80 h95 h96 h111 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2567623 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1239,Z2255,Z3337⟩,⟨(R u40 Z362 40),Z1429,(R u63 Z2390 63),Z3765⟩,⟨Z650,Z1790,Z2733,Z3915⟩,⟨(R u18 Z985 18),Z2070,Z2978,Z4110⟩⟩,⟨⟨(R u65 Z130 65),Z1280,Z2285,Z3553⟩,⟨(R u65 Z443 65),Z1490,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3808⟩,⟨(R Z718 u80 80),Z1852,Z2794,Z3945⟩,⟨Z1037,(R Z2114 u97 97),Z3085,Z4131⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1328 82),Z2331,Z3632⟩,⟨(R u79 Z543 79),Z1533,(R u119 Z2626 119),Z3847⟩,⟨Z795,(R Z1904 u97 97),(R u119 Z2855 119),Z4038⟩,⟨(R u82 Z1103 82),Z2179,(R Z3198 u61 61),Z4162⟩⟩,⟨⟨Z310,(R (R Z1389 u95 95) u123 123),Z2364,Z3721⟩,⟨Z594,Z1746,Z2690,Z3883⟩,⟨Z951,(R u119 Z1996 119),(R (R Z2935 u59 59) u61 61),Z4064⟩,⟨Z1167,Z2227,(R u63 Z3265 63),Z1167⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1248,Z2259,Z3473⟩,⟨(R (R Z401 u80 80) u104 104),(R Z1441 u96 96),Z2435,Z3784⟩,⟨(R u79 Z657 79),(R Z1796 u97 97),Z2753,Z3923⟩,⟨(R u82 Z1000 82),Z2080,Z2992,Z4114⟩⟩,⟨⟨Z184,(R Z1286 u81 81),(R Z2302 u61 61),Z3574⟩,⟨(R u65 Z450 65),(R (R Z1497 u95 95) u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3817⟩,⟨Z722,Z1867,(R Z2804 u114 114),Z3952⟩,⟨Z1057,(R u34 Z2131 34),(R Z3096 u59 59),Z4137⟩⟩,⟨⟨(R u65 Z238 65),Z1341,Z2339,Z3639⟩,⟨Z547,Z1545,(R Z2644 u123 123),Z3858⟩,⟨(R u82 Z906 82),(R u40 (R u34 Z1916 34) 40),(R u40 Z2875 40),Z4044⟩,⟨(R u82 Z1115 82),(R Z2195 u59 59),Z3220,Z4167⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1393 u95 95) u123 123),Z2369,Z3735⟩,⟨(R Z614 u80 80),Z1763,(R Z2697 u114 114),Z3895⟩,⟨Z961,(R (R Z2006 u104 104) u111 111),Z2958,(R (R Z4070 u32 32) u96 96)⟩,⟨(R Z1176 u95 95),Z2233,(R u63 Z3270 63),(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1260 u17 17),Z2266,Z3496⟩,⟨(R (R Z405 u80 80) u104 104),(R Z1469 u61 61),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3791⟩,⟨Z663,(R u40 (R u34 Z1810 34) 40),Z2762,Z3930⟩,⟨(R u82 Z1010 82),Z2093,Z2998,Z4120⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1299 18),Z2320,Z3585⟩,⟨(R Z509 u66 66),Z1506,Z2598,Z3829⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1886,(R u127 (R u119 Z2840 119) 127),(R (R Z4019 u32 32) u96 96)⟩,⟨(R Z1072 u81 81),(R u98 Z2151 98),Z3117,Z4153⟩⟩,⟨⟨Z282,(R Z1364 u59 59),Z2345,Z3683⟩,⟨Z554,(R u63 Z1566 63),Z2656,Z3866⟩,⟨Z917,(R u98 Z1938 98),(R u119 Z2889 119),(R (R Z4050 u32 32) u96 96)⟩,⟨Z1126,Z2211,(R (R Z3225 u125 125) u128 128),Z1126⟩⟩,⟨⟨(R u79 Z341 79),Z1403,Z2375,Z3741⟩,⟨Z626,(R Z1769 u33 33),Z2710,(R (R Z3903 u32 32) u96 96)⟩,⟨(R Z965 u81 81),(R u40 Z2020 40),(R Z2962 u123 123),(R (R Z4076 u32 32) u96 96)⟩,⟨Z1192,Z2240,Z3319,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1268,Z2271,Z3538⟩,⟨(R u1 Z426 1),(R Z1473 u61 61),(R (R (R Z2487 u80 80) u104 104) u128 128),Z3801⟩,⟨Z674,(R u98 Z1839 98),Z2781,Z3936⟩,⟨Z1023,Z2106,(R Z3015 u114 114),Z4127⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1319 82),(R (R Z2326 u111 111) u125 125),Z3595⟩,⟨Z528,Z1510,(R (R Z2619 u55 55) u59 59),Z3837⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1898,(R u127 (R u119 Z2847 119) 127),Z4029⟩,⟨(R u18 Z1081 18),(R u98 Z2160 98),(R (R Z3122 u123 123) u128 128),Z4157⟩⟩,⟨⟨Z293,Z1370,Z2359,Z3697⟩,⟨Z558,(R u98 Z1735 98),(R Z2673 u50 50),Z3875⟩,⟨Z934,Z1958,Z2922,Z4059⟩,⟨(R Z1154 u55 55),(R (R Z2221 u111 111) u123 123),(R u63 Z3235 63),(R Z1154 u55 55)⟩⟩,⟨⟨Z349,(R Z1415 u32 32),Z2379,Z3760⟩,⟨(R u79 Z645 79),Z1780,(R (R Z2726 u55 55) u61 61),Z3909⟩,⟨Z970,(R u40 Z2031 40),Z2968,Z4104⟩,⟨Z1227,Z2250,Z3328,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1242,Z2256,Z3339⟩,⟨(R u40 Z363 40),Z1430,(R u63 Z2394 63),Z3771⟩,⟨Z651,Z1792,(R u119 Z2739 119),Z3916⟩,⟨(R u82 Z997 82),Z2074,(R Z2989 u50 50),Z4111⟩⟩,⟨⟨Z139,(R Z1282 u81 81),(R Z2297 u61 61),Z3559⟩,⟨(R u65 Z446 65),(R Z1494 u95 95),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3809⟩,⟨(R Z719 u80 80),Z1854,Z2795,(R (R Z3946 u32 32) u96 96)⟩,⟨Z1038,(R Z2115 u97 97),(R Z3092 u59 59),Z4132⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1329 82),Z2332,Z3633⟩,⟨(R u79 Z544 79),Z1534,(R u119 Z2632 119),Z3848⟩,⟨(R (R Z798 u15 15) u32 32),Z1905,Z2859,Z4039⟩,⟨(R u82 Z1107 82),Z2185,(R Z3199 u61 61),Z4163⟩⟩,⟨⟨Z316,(R (R Z1390 u95 95) u123 123),Z2365,Z3722⟩,⟨Z611,Z1751,Z2691,Z3884⟩,⟨Z952,Z1997,(R (R Z2938 u59 59) u61 61),(R (R Z4067 u32 32) u96 96)⟩,⟨(R u119 Z1168 119),Z2228,(R u63 Z3266 63),(R u119 Z1168 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1251,Z2261,Z3488⟩,⟨(R Z402 u104 104),(R Z1442 u96 96),(R u40 Z2446 40),Z3786⟩,⟨(R u79 Z658 79),Z1799,Z2755,(R (R Z3925 u32 32) u96 96)⟩,⟨(R u82 Z1007 82),Z2083,Z2994,Z4115⟩⟩,⟨⟨Z185,Z1288,Z2307,Z3575⟩,⟨(R u65 Z452 65),(R Z1498 u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3823⟩,⟨(R Z723 u80 80),Z1880,(R Z2805 u114 114),Z3956⟩,⟨Z1058,(R u34 Z2134 34),Z3111,Z4138⟩⟩,⟨⟨(R u65 Z239 65),Z1342,Z2341,Z3641⟩,⟨Z548,Z1546,Z2647,Z3859⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1917 34) 40),(R u40 Z2878 40),Z4045⟩,⟨(R u82 Z1119 82),(R Z2196 u59 59),Z3222,(R u82 Z1119 82)⟩⟩,⟨⟨(R u79 Z334 79),Z1394,Z2370,Z3737⟩,⟨(R Z616 u80 80),Z1764,(R Z2699 u114 114),Z3896⟩,⟨Z962,(R u40 Z2013 40),(R (R Z2959 u123 123) u125 125),(R (R Z4073 u32 32) u96 96)⟩,⟨Z1182,Z2235,(R u63 Z3272 63),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1262,Z2267,Z3500⟩,⟨Z406,(R Z1470 u61 61),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3794⟩,⟨Z664,(R u98 Z1827 98),Z2767,Z3931⟩,⟨(R u82 Z1011 82),Z2096,Z3003,Z4122⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1303 18),(R (R Z2323 u111 111) u125 125),Z3589⟩,⟨(R Z510 u66 66),Z1507,Z2610,Z3830⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1887,(R u127 (R u119 Z2841 119) 127),Z4023⟩,⟨(R Z1074 u81 81),(R u98 Z2152 98),(R (R Z3118 u123 123) u128 128),Z4154⟩⟩,⟨⟨Z287,(R Z1366 u59 59),Z2356,Z3684⟩,⟨(R u79 Z555 79),(R u63 Z1568 63),Z2664,Z3868⟩,⟨Z922,(R u98 Z1948 98),(R u119 Z2892 119),Z4053⟩,⟨Z1129,(R (R Z2217 u111 111) u123 123),(R (R Z3226 u125 125) u128 128),Z1129⟩⟩,⟨⟨(R u79 Z343 79),Z1404,Z2376,Z3756⟩,⟨Z628,Z1777,(R (R Z2721 u55 55) u61 61),Z3906⟩,⟨(R Z966 u81 81),(R u40 Z2021 40),(R (R Z2964 u123 123) u125 125),(R (R Z4077 u32 32) u96 96)⟩,⟨Z1212,Z2241,Z3324,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1273,Z2275,Z3539⟩,⟨(R u65 Z434 65),Z1478,Z2488,Z3803⟩,⟨Z704,(R u98 Z1840 98),Z2787,Z3937⟩,⟨Z1025,Z2109,(R Z3016 u114 114),Z4128⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1322 82),(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨Z532,Z1519,(R (R Z2620 u55 55) u59 59),Z3839⟩,⟨Z788,(R Z1900 u97 97),(R u127 (R u119 Z2849 119) 127),Z4031⟩,⟨(R u18 Z1087 18),(R u98 Z2161 98),(R Z3123 u128 128),Z4158⟩⟩,⟨⟨(R Z298 u66 66),Z1375,Z2361,Z3716⟩,⟨Z562,(R u98 Z1736 98),Z2678,Z3880⟩,⟨Z935,(R u40 Z1962 40),Z2932,Z4060⟩,⟨(R Z1155 u55 55),(R (R Z2222 u111 111) u123 123),(R u63 Z3236 63),(R Z1155 u55 55)⟩⟩,⟨⟨Z353,Z1423,Z2380,Z3762⟩,⟨(R u79 Z646 79),Z1781,(R u119 Z2727 119),Z3912⟩,⟨(R u18 Z974 18),Z2064,Z2969,Z4105⟩,⟨(R Z1230 u96 96),Z2252,Z3331,(R Z1230 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1245,Z2257,Z3341⟩,⟨(R u40 Z373 40),Z1436,(R u63 Z2396 63),Z3773⟩,⟨Z652,(R Z1794 u97 97),(R u119 Z2742 119),Z3917⟩,⟨(R u82 Z998 82),Z2076,(R Z2990 u50 50),Z4112⟩⟩,⟨⟨Z172,(R Z1283 u81 81),(R Z2299 u61 61),Z3561⟩,⟨(R u65 Z447 65),(R (R Z1495 u95 95) u125 125),Z2525,Z3810⟩,⟨(R Z720 u80 80),Z1860,Z2799,Z3949⟩,⟨Z1039,Z2117,(R Z3093 u59 59),Z4135⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1331 82),Z2333,Z3635⟩,⟨(R u79 Z545 79),Z1535,(R u119 Z2633 119),Z3849⟩,⟨(R u18 Z891 18),(R u40 (R u34 Z1906 34) 40),(R u40 Z2871 40),Z4040⟩,⟨(R u82 Z1109 82),(R Z2191 u59 59),(R Z3200 u61 61),Z4164⟩⟩,⟨⟨Z319,(R Z1391 u123 123),Z2367,Z3724⟩,⟨(R Z612 u80 80),Z1752,Z2693,Z3885⟩,⟨Z953,(R u119 Z2000 119),Z2946,(R (R Z4068 u32 32) u96 96)⟩,⟨(R u119 Z1171 119),Z2229,(R u63 Z3267 63),(R u119 Z1171 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1256 u17 17),Z2262,Z3493⟩,⟨(R (R Z403 u80 80) u104 104),(R Z1446 u96 96),(R u40 Z2450 40),Z3787⟩,⟨(R u79 Z659 79),(R u40 (R u34 Z1800 34) 40),Z2756,Z3928⟩,⟨(R u82 Z1008 82),(R Z2088 u33 33),Z2995,Z4118⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1290 18),Z2309,Z3577⟩,⟨Z486,(R (R Z1499 u95 95) u125 125),Z2594,Z3826⟩,⟨(R u79 Z761 79),Z1881,(R u127 (R u119 Z2834 119) 127),Z3957⟩,⟨Z1063,(R u98 Z2145 98),Z3112,Z4139⟩⟩,⟨⟨Z276,Z1344,Z2342,Z3642⟩,⟨(R u79 Z550 79),(R Z1547 u96 96),Z2652,Z3860⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R Z2881 u55 55),Z4046⟩,⟨(R u82 Z1120 82),Z2200,Z3223,(R u82 Z1120 82)⟩⟩,⟨⟨(R u79 Z335 79),Z1398,Z2371,Z3738⟩,⟨Z618,Z1765,Z2700,Z3901⟩,⟨Z963,(R u40 Z2016 40),(R (R Z2960 u123 123) u125 125),(R (R Z4074 u32 32) u96 96)⟩,⟨Z1186,Z2236,Z3317,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1264,Z2268,Z3531⟩,⟨(R u1 Z423 1),(R Z1471 u61 61),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3799⟩,⟨Z669,(R u98 Z1828 98),Z2768,Z3934⟩,⟨(R u82 Z1012 82),Z2102,Z3004,Z4123⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1306 18),(R Z2324 u111 111),Z3591⟩,⟨Z512,Z1508,(R (R Z2615 u55 55) u59 59),Z3833⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1892,(R u127 (R u119 Z2843 119) 127),Z4024⟩,⟨(R Z1075 u81 81),(R u98 Z2154 98),(R (R Z3119 u123 123) u128 128),Z4155⟩⟩,⟨⟨Z288,(R Z1367 u59 59),Z2357,Z3686⟩,⟨(R u79 Z556 79),(R u63 Z1571 63),Z2665,Z3873⟩,⟨Z924,(R u98 Z1949 98),(R (R Z2911 u104 104) u128 128),Z4055⟩,⟨(R Z1151 u55 55),(R Z2218 u111 111),(R (R Z3227 u125 125) u128 128),(R Z1151 u55 55)⟩⟩,⟨⟨(R u79 Z344 79),Z1410,Z2377,Z3758⟩,⟨Z637,Z1778,(R (R Z2722 u55 55) u61 61),Z3907⟩,⟨(R Z967 u81 81),(R u40 Z2025 40),Z2965,(R (R Z4078 u32 32) u96 96)⟩,⟨Z1214,Z2242,Z3325,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1274,Z2276,Z3540⟩,⟨(R u65 Z437 65),Z1479,Z2499,Z3805⟩,⟨Z706,(R u98 Z1841 98),Z2788,Z3938⟩,⟨Z1027,(R Z2111 u97 97),(R Z3017 u114 114),Z4129⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1323 82),Z2329,Z3613⟩,⟨(R u79 Z539 79),Z1520,(R u119 Z2621 119),Z3840⟩,⟨Z790,(R Z1901 u97 97),(R u127 (R u119 Z2850 119) 127),Z4034⟩,⟨(R u18 Z1089 18),(R u98 Z2163 98),Z3177,Z4160⟩⟩,⟨⟨Z300,Z1381,Z2362,Z3718⟩,⟨Z565,(R u98 Z1739 98),Z2681,Z3881⟩,⟨Z936,Z1971,(R (R Z2933 u59 59) u61 61),Z4061⟩,⟨Z1161,Z2223,(R u63 Z3246 63),Z1161⟩⟩,⟨⟨(R u40 Z357 40),Z1424,(R u63 Z2385 63),Z3763⟩,⟨(R u79 Z647 79),Z1782,(R u119 Z2729 119),Z3913⟩,⟨(R u18 Z981 18),Z2065,Z2972,Z4108⟩,⟨Z1235,Z2253,Z3333,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1247,Z2258,Z3469⟩,⟨(R Z400 u80 80),Z1440,(R u63 Z2399 63),Z3774⟩,⟨(R u79 Z656 79),(R Z1795 u97 97),(R Z2751 u125 125),Z3918⟩,⟨(R u82 Z999 82),Z2077,(R Z2991 u50 50),Z4113⟩⟩,⟨⟨Z176,(R Z1285 u81 81),(R Z2300 u61 61),Z3572⟩,⟨(R u65 Z449 65),(R (R Z1496 u95 95) u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3813⟩,⟨(R Z721 u80 80),Z1866,(R Z2802 u114 114),Z3951⟩,⟨Z1051,(R u34 Z2125 34),(R Z3094 u59 59),Z4136⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1332 82),Z2338,Z3637⟩,⟨Z546,Z1536,(R u119 Z2639 119),Z3854⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1911 34),Z2872,Z4041⟩,⟨(R u82 Z1113 82),(R Z2193 u59 59),(R Z3201 u61 61),Z4165⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1392 u95 95) u123 123),Z2368,Z3733⟩,⟨(R Z613 u80 80),Z1754,(R Z2696 u114 114),Z3886⟩,⟨Z960,(R u119 Z2003 119),Z2948,(R (R Z4069 u32 32) u96 96)⟩,⟨(R u119 Z1174 119),Z2230,(R u63 Z3269 63),(R u119 Z1174 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1259 u17 17),Z2265,Z3495⟩,⟨(R (R Z404 u80 80) u104 104),Z1447,Z2458,Z3789⟩,⟨(R u79 Z660 79),(R u34 Z1802 34),Z2757,Z3929⟩,⟨(R u82 Z1009 82),Z2091,Z2997,Z4119⟩⟩,⟨⟨Z194,(R u18 Z1297 18),Z2311,Z3579⟩,⟨Z497,Z1500,Z2597,Z3828⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1882,(R u127 (R u119 Z2837 119) 127),Z3960⟩,⟨Z1069,(R u98 Z2148 98),Z3113,Z4140⟩⟩,⟨⟨Z281,(R Z1363 u59 59),Z2343,Z3682⟩,⟨(R u79 Z551 79),(R Z1552 u96 96),Z2654,Z3861⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1937 98),(R u119 Z2886 119),Z4048⟩,⟨(R u82 Z1121 82),Z2205,(R (R Z3224 u125 125) u128 128),(R u82 Z1121 82)⟩⟩,⟨⟨(R u79 Z340 79),Z1402,Z2374,Z3739⟩,⟨Z624,Z1766,Z2707,Z3902⟩,⟨(R Z964 u81 81),(R u40 Z2019 40),(R (R Z2961 u123 123) u125 125),(R (R Z4075 u32 32) u96 96)⟩,⟨Z1189,Z2239,Z3318,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1265,Z2269,Z3536⟩,⟨(R u1 Z424 1),(R Z1472 u61 61),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3800⟩,⟨Z671,(R u98 Z1829 98),(R Z2779 u50 50),Z3935⟩,⟨Z1021,Z2103,(R Z3013 u114 114),Z4124⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1316 82),(R (R Z2325 u111 111) u125 125),Z3594⟩,⟨Z522,Z1509,(R (R Z2616 u55 55) u59 59),Z3835⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1893,(R u127 (R u119 Z2846 119) 127),Z4028⟩,⟨Z1076,(R u98 Z2157 98),(R (R Z3120 u123 123) u128 128),Z4156⟩⟩,⟨⟨Z289,Z1369,Z2358,Z3688⟩,⟨(R u79 Z557 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2670 u50 50),Z3874⟩,⟨Z926,(R u98 Z1950 98),Z2912,Z4056⟩,⟨(R Z1153 u55 55),(R (R Z2219 u111 111) u123 123),(R Z3229 u128 128),(R Z1153 u55 55)⟩⟩,⟨⟨(R u79 Z346 79),Z1414,Z2378,Z3759⟩,⟨Z638,Z1779,(R (R Z2724 u55 55) u61 61),Z3908⟩,⟨(R Z969 u81 81),(R u40 Z2028 40),Z2966,Z4103⟩,⟨Z1224,Z2243,Z3327,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1277,Z2283,Z3543⟩,⟨(R u65 Z440 65),Z1481,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3806⟩,⟨Z707,(R Z1850 u104 104),Z2793,Z3939⟩,⟨Z1032,(R Z2112 u97 97),Z3071,Z4130⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1325 82),Z2330,Z3620⟩,⟨Z541,Z1532,Z2623,Z3841⟩,⟨Z792,(R Z1903 u97 97),(R u127 (R u119 Z2852 119) 127),(R (R Z4035 u32 32) u96 96)⟩,⟨Z1100,Z2170,Z3195,Z4161⟩⟩,⟨⟨Z303,(R Z1388 u95 95),Z2363,Z3719⟩,⟨Z584,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2682,Z3882⟩,⟨(R Z941 u17 17),(R Z1984 u55 55),(R (R Z2934 u59 59) u61 61),Z4062⟩,⟨(R u119 Z1162 119),Z2224,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u119 Z1162 119)⟩⟩,⟨⟨Z361,Z1428,(R u63 Z2388 63),Z3764⟩,⟨(R u79 Z648 79),Z1789,(R u119 Z2730 119),Z3914⟩,⟨(R u18 Z983 18),Z2067,Z2977,Z4109⟩,⟨Z1236,Z2254,Z3335,Z1236⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
