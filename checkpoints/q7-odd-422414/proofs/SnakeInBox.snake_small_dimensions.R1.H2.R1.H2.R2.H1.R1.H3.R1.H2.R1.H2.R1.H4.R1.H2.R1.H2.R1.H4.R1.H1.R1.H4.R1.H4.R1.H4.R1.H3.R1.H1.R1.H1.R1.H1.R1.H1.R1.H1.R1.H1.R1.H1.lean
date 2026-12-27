import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2083882 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 138552290541646) (lf 141838208024582) (lf 141838208024582)) (lf 26941189316623) (lf 13893197967) (lf 13429734148749316948012)) (node (lf 96216999387275) (lf 102816619585683) (lf 14564368533) (lf 139104664576181)) (node (lf 14563877015) (lf 35738222026797) (lf 14832853147) (lf 3277107)) (node (lf 127004935774343) (lf 1035945575865450695) (lf 194621209362531) (lf 113260167282716))) (node (node (node (lf 10134610055) (lf 126458870415456) (lf 10134610055) (lf 10134610055)) (lf 35737416622097) (lf 132505178595533) (lf 1974385)) (node (lf 11879456909) (lf 16443154611) (lf 14564384967) (lf 66528238960696)) (node (lf 120409073868947) (lf 106115557187757) (lf 68725987057749) (lf 3162467)) (node (lf 11879653543) (lf 15638077641) (lf 128108608413863) (lf 1884262))) (node (node (node (lf 900812294652502150) (lf 136355548954736) (lf 900812294652502150) (lf 900812294652502150)) (lf 132503030849705) (lf 8855446076609906933904) (lf 1085497268139327664)) (node (lf 12013756563) (lf 12282282134) (lf 48934106505241) (lf 68727262117948)) (node (lf 14832607389) (lf 9298023808194401697964) (lf 139103322218653) (lf 100065222246416)) (node (lf 96218878664843) (lf 129206509461643) (lf 132506789404873) (lf 128655075131446))) (node (node (lf 7453250302387237781643) (lf 1466419) (lf 1089988771796639890) (lf 1099011914909499570)) (node (lf 100615582834835) (lf 33539064422427) (lf 136904298930389) (lf 3350935)) (node (lf 123158188458128) (lf 1630279) (lf 53332488683600) (lf 102264782405656)) (node (lf 4094042157) (lf 14832771277) (lf 59380809351242) (lf 119859653066816)))) (node (node (node (node (lf 9799024774) (lf 128657222615126) (lf 9799024774) (lf 9799024774)) (lf 26391433494542) (lf 53331750412365) (lf 139104127639757)) (node (lf 113811198713999) (lf 837769598330101906) (lf 1761367) (lf 136905641074869)) (node (lf 32437539397651) (lf 68723570860085) (lf 14698569931) (lf 3178821)) (node (lf 127005875298439) (lf 1646665) (lf 16242229475) (lf 126454307012636))) (node (node (node (lf 13355901063) (lf 136354475212896) (lf 13355901063) (lf 13355901063)) (lf 62126769446957) (lf 132506252353743) (lf 62129655578672)) (node (lf 7674638247921714299016) (lf 1098981675319574676) (lf 14430134423) (lf 136905574121688)) (node (lf 1286173) (lf 139100906021045) (lf 68725987057693) (lf 3309933)) (node (lf 15637815465) (lf 8560262142083443769480) (lf 1044962122311188646) (lf 2031736))) (node (node (lf 5033287691) (lf 106114751766673) (lf 63228026216531) (lf 63228563054643)) (node (lf 86321931657363) (lf 35737953558569) (lf 66526963769417) (lf 139104664395965)) (node (lf 15100780697) (lf 35738222010417) (lf 8265136760400524181660) (lf 117657408552976)) (node (lf 129204227498123) (lf 1053962173263995018) (lf 128108608430249) (lf 105565599039546))) (node (node (lf 95118293082253) (lf 32439284424723) (lf 5973385299) (lf 66528306159669)) (node (lf 118209782161559) (lf 32989308600346) (lf 136903761928345) (lf 3195173)) (node (lf 1482925) (lf 56630687948871) (lf 6510280784) (lf 119856968712216)) (node (lf 11879686315) (lf 15906480269) (lf 130307900334251) (lf 131954281152576)))) (node (node (node (node (lf 1543626759) (lf 138552827412566) (lf 1543626759) (lf 1543626759)) (lf 97318524477583) (lf 62128917192783) (lf 139104396091565)) (node (lf 927837190414786698) (lf 3825639475) (lf 47834326425623) (lf 1135041812513849524)) (node (lf 50031738707987) (lf 68723839311925) (lf 1810525) (lf 3293509)) (node (lf 1035927981128999046) (lf 7047094345) (lf 57731273252903) (lf 1425454))) (node (node (node (lf 9740205152083657170950) (lf 133056342933606) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 62125695639569) (lf 132505178579089) (lf 132507057856689)) (node (lf 5570453523) (lf 30239992635415) (lf 1777753) (lf 136905574121688)) (node (lf 414364153013288980) (lf 106115557138589) (lf 121510733455517) (lf 3342709)) (node (lf 32438747504683) (lf 50033081278475) (lf 66528037642343) (lf 131953073193006))) (node (node (lf 11476770955) (lf 132504104607913) (lf 12470512451469814947858) (lf 63228495937586)) (node (lf 954862087250813074) (lf 66524279136281) (lf 136903762043093) (lf 139104597278908)) (node (lf 12953264273) (lf 4362534960) (lf 1843415) (lf 128652524994576)) (node (lf 129205167022219) (lf 6241755211) (lf 136904835670185) (lf 123157785346106))) (node (node (lf 918828891648401546) (lf 11289920813158069854226) (lf 7852499029) (lf 68727597867061)) (node (lf 963853893275631750) (lf 102816351084699) (lf 1794139) (lf 3326245)) (node (lf 56628540203047) (lf 127007486189767) (lf 15101272273) (lf 131951596797976)) (node (lf 12685025453) (lf 43985767317574) (lf 129758144512170) (lf 117661569302606)))) (node (node (node (node (lf 9597689991) (lf 131956025983066) (lf 9597689991) (lf 9597689991)) (lf 96218677297294) (lf 53331750395921) (lf 1135039063399415980)) (node (lf 360314359609671692) (lf 4094074901) (lf 47834259308566) (lf 66528306077753)) (node (lf 120407060603027) (lf 68723570810909) (lf 53332555816989) (lf 3162451)) (node (lf 7046766631) (lf 14564270279) (lf 57181517430822) (lf 1687630))) (node (node (node (lf 92919001391241) (lf 133056611369066) (lf 92919001391241) (lf 92919001391241)) (lf 97318524526737) (lf 132506252353681) (lf 132506990739632)) (node (lf 14161191059) (lf 30239925518358) (lf 53332287348809) (lf 68727329235005)) (node (lf 14832345243) (lf 139101174472861) (lf 139103322218709) (lf 83572547584016)) (node (lf 58827831861259) (lf 129206509478091) (lf 66528037642313) (lf 117659958689846))) (node (node (lf 13624270987) (lf 8855234388183685070992) (lf 133604958691475) (lf 133605898215603)) (node (lf 47830433718279) (lf 66524816023593) (lf 123709622509721) (lf 3227907)) (node (lf 105563586494608) (lf 1679561) (lf 1761487) (lf 138548129792016)) (node (lf 1417261) (lf 14027432139) (lf 1117020816129196200) (lf 136351925076026))) (node (node (lf 43431850270727) (lf 133602945179827) (lf 16443416787) (lf 139104933028083)) (node (lf 396347555212083220) (lf 846779546229620890) (lf 50583642390554) (lf 3326251)) (node (lf 96218610196615) (lf 127007083520135) (lf 15101272273) (lf 1277980)) (node (lf 15906349229) (lf 114912858300615) (lf 1941613) (lf 128656685744206))))) (node (node (node (node (node (lf 1138823) (lf 119861129461846) (lf 1138823) (lf 1138823)) (lf 216198623455920142) (lf 13893165199) (lf 139104396091627)) (node (lf 113809185431691) (lf 133603213631667) (lf 16443482325) (lf 134706483601589)) (node (lf 14563877013) (lf 35738222026781) (lf 121510733439179) (lf 3309875)) (node (lf 100617059360903) (lf 963883583378350214) (lf 194621209395299) (lf 117658213859356))) (node (node (node (lf 11208351879) (lf 128657893703776) (lf 11208351879) (lf 11208351879)) (lf 62126769446959) (lf 114912858316945) (lf 62129722499121)) (node (lf 11879456905) (lf 12685058197) (lf 14564384919) (lf 66528238829624)) (node (lf 120409073868939) (lf 106115557187741) (lf 53332555767837) (lf 3309923)) (node (lf 11342766217) (lf 15638143177) (lf 127008828350631) (lf 1917034))) (node (node (node (lf 900812294652559497) (lf 138554572243056) (lf 900812294652559497) (lf 900812294652559497)) (lf 106114751783057) (lf 8855446076609772716176) (lf 1990771)) (node (lf 14161240211) (lf 100617260679318) (lf 66526426882073) (lf 68726725247036)) (node (lf 8117414155484147122316) (lf 9298010295745849426076) (lf 139103053717661) (lf 102264245534736)) (node (lf 129204361732267) (lf 129207314768011) (lf 132506789404841) (lf 131953610063926))) (node (node (lf 15944059559947) (lf 32439284441139) (lf 1089990970819895442) (lf 133605831098546)) (node (lf 118207768879251) (lf 32439015923739) (lf 136903762026649) (lf 3293449)) (node (lf 160532187676712) (lf 47834058006599) (lf 53332488683600) (lf 105563317338136)) (node (lf 3288702989) (lf 15906513101) (lf 59380809351210) (lf 123158187999296)))) (node (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 25841342136334) (lf 62127843434573) (lf 139104127639725)) (node (lf 113811198697611) (lf 1089971177462849682) (lf 48934106587207) (lf 139104664330421)) (node (lf 32437539397643) (lf 68723570860077) (lf 14698569883) (lf 3195205)) (node (lf 819750800968704134) (lf 5436416071) (lf 16242262243) (lf 131951865233436))) (node (node (node (lf 13356032135) (lf 138553498501216) (lf 13356032135) (lf 13356032135)) (lf 62125695672337) (lf 123709085573265) (lf 62129655382064)) (node (lf 3422740499) (lf 1499191) (lf 118211661586583) (lf 16712106216)) (node (lf 51129237069837) (lf 103916399599773) (lf 105181121531399715324264476) (lf 3285391)) (node (lf 15637749897) (lf 1663051) (lf 127558852591782) (lf 2064508))) (node (node (lf 2885902347) (lf 132504104607917) (lf 50033618214931) (lf 63779392733266)) (node (lf 99516339658901) (lf 35737953558553) (lf 53332287234073) (lf 139104127525053)) (node (lf 12953297041) (lf 35738154893360) (lf 9298167940976811344028) (lf 119856431841296)) (node (lf 102816082649227) (lf 1053962173398212746) (lf 136905372803273) (lf 113262180548666))) (node (node (lf 112711552868493) (lf 63225878470707) (lf 6241853525) (lf 68727329415253)) (node (lf 118209782145171) (lf 32438948806682) (lf 9150593986187843240136) (lf 3227941)) (node (lf 12081004712) (lf 47834057990151) (lf 53332488683600) (lf 123155503644696)) (node (lf 12684992683) (lf 8707854109071898132620) (lf 130307900137643) (lf 133053792796736)))) (node (node (node (node (lf 4764852231) (lf 123159932829786) (lf 4764852231) (lf 4764852231)) (lf 96768768688294) (lf 53331750412305) (lf 132507057627309)) (node (lf 927837190414786694) (lf 4094074931) (lf 48384350765126) (lf 1135043461982617780)) (node (lf 50031738707979) (lf 35738221912093) (lf 53332555817045) (lf 3342661)) (node (lf 1384489) (lf 7047159881) (lf 56631493189671) (lf 1490998))) (node (node (node (lf 84122371432583) (lf 136354877866086) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446929) (lf 132506252353737) (lf 132507057660081)) (node (lf 10134659219) (lf 30790016974886) (lf 53332287348821) (lf 2072701)) (node (lf 414364153013288972) (lf 139101174472885) (lf 139103053766861) (lf 3252619)) (node (lf 58827831877675) (lf 12175328513094859710474) (lf 62129454243913) (lf 102266795671606))) (node (node (lf 13624254603) (lf 132503030800529) (lf 12470512453668838203410) (lf 134706483716307)) (node (lf 954862087519248530) (lf 35737953542169) (lf 119311441764505) (lf 139104060407996)) (node (lf 15100747921) (lf 12953559217) (lf 1843407) (lf 131951059927056)) (node (lf 837765199746654346) (lf 6241787981) (lf 1117024664621465800) (lf 126456320278586))) (node (node (lf 918828892453707914) (lf 11289920815357093109778) (lf 6241820693) (lf 13724918087124272185396)) (node (lf 963870385950048390) (lf 103366643826858) (lf 51133398278171) (lf 3162407)) (node (lf 56628003266567) (lf 113812943986823) (lf 1843417) (lf 133051108442136)) (node (lf 11879686285) (lf 43985767317518) (lf 129758144315562) (lf 119860592590926)))) (node (node (node (node (lf 10134560903) (lf 133055537627226) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 62128917192777) (lf 1080994218401956012)) (node (lf 360314359609671688) (lf 7852236853) (lf 14564384979) (lf 66528305946681)) (node (lf 102814874558603) (lf 68723570745373) (lf 68725718605901) (lf 3211609)) (node (lf 3825606697) (lf 15638012103) (lf 56631426072614) (lf 1753174))) (node (node (node (lf 110511187435657) (lf 136355146301546) (lf 110511187435657) (lf 110511187435657)) (lf 132503030849709) (lf 8855446076609906966728) (lf 1085497268139327664)) (node (lf 10403111059) (lf 100617327796375) (lf 66526963769431) (lf 68726792364093)) (node (lf 10537312397) (lf 139100905971869) (lf 123709890928797) (lf 85771570872336)) (node (lf 10994520702001000833034) (lf 113813212455051) (lf 66528037642281) (lf 119858981978166))) (node (node (lf 11476885643) (lf 8855301943827497320592) (lf 133605092909203) (lf 134156727894226)) (node (lf 47832447000599) (lf 66524816023577) (lf 136903762043081) (lf 3285391)) (node (lf 123155772539024) (lf 1745097) (lf 123159933796558) (lf 85772107743256)) (node (lf 3288703019) (lf 14832738507) (lf 1117024664621220008) (lf 138550948364346))) (node (node (lf 43433863553039) (lf 102816485367955) (lf 14295916693) (lf 136905641320661)) (node (lf 10268893333) (lf 102816283967642) (lf 50033282596890) (lf 3211569)) (node (lf 127005338443943) (lf 127008023109831) (lf 1859683) (lf 100066027552796)) (node (lf 15906218125) (lf 14027448523) (lf 68727060930667) (lf 131955220676686))))) (node (node (node (node (node (lf 1204359) (lf 123159664394326) (lf 1204359) (lf 1204359)) (lf 26391433527334) (lf 936862535504150670) (lf 132507057873101)) (node (lf 96216999387271) (lf 133602945163411) (lf 16443416725) (lf 139104933028053)) (node (lf 972861642219094152) (lf 68723839311931) (lf 121510733439131) (lf 3277117)) (node (lf 127005875364007) (lf 1035941177416278150) (lf 133606435250403) (lf 119857237147676))) (node (node (node (lf 13355835527) (lf 131956428636256) (lf 13355835527) (lf 13355835527)) (lf 62125695688721) (lf 132505178595529) (lf 62129454063665)) (node (lf 14026940553) (lf 16443220149) (lf 119311441649815) (lf 66527433523256)) (node (lf 981870491076804746) (lf 139101174472891) (lf 68725987057741) (lf 3342691)) (node (lf 15637749927) (lf 14564270217) (lf 127558852821190) (lf 1966192))) (node (node (node (lf 1138699) (lf 138555109113976) (lf 1138699) (lf 1138699)) (lf 132504104607919) (lf 1728595) (lf 64329148555315)) (node (lf 14161436819) (lf 35737953558581) (lf 66526963769429) (lf 139104664527069)) (node (lf 10537345169) (lf 9298023808193998979228) (lf 139103053652125) (lf 105562780467216)) (node (lf 102815948431499) (lf 981897982156300426) (lf 136904835915977) (lf 136351656640566))) (node (node (lf 95117487743115) (lf 63225610018867) (lf 1089990970954113170) (lf 2007157)) (node (lf 100615582834823) (lf 32989308665898) (lf 136904298930377) (lf 3244315)) (node (lf 1417385) (lf 56630151028807) (lf 6510313560) (lf 113259898847256)) (node (lf 7315267629) (lf 15906611405) (lf 59380809154602) (lf 126456722931776)))) (node (node (node (node (lf 1543577607) (lf 133055269191766) (lf 1543577607) (lf 1543577607)) (lf 97318524510375) (lf 53331750412361) (lf 130307900154029)) (node (lf 113811198697607) (lf 1089973376486105234) (lf 48934106587159) (lf 1135043461982863540)) (node (lf 50029725442059) (lf 68723570860061) (lf 14698504347) (lf 3227973)) (node (lf 1035927981531660455) (lf 5973286983) (lf 1892455) (lf 136349911810076))) (node (node (node (lf 7305658333200028598407) (lf 128658296356966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416572945) (lf 132505178595473) (lf 62129386946608)) (node (lf 5570224147) (lf 31339772796951) (lf 14430036119) (lf 16712106200)) (node (lf 51131384569883) (lf 139100906021037) (lf 139103322218715) (lf 3277173)) (node (lf 1044931881915957384) (lf 50033081294923) (lf 127008761233574) (lf 105564793733166))) (node (node (lf 5033385995) (lf 132503030833297) (lf 63227757748243) (lf 63779392733234)) (node (lf 117108525703317) (lf 66524816023607) (lf 66526963769369) (lf 139104597410012)) (node (lf 15100780689) (lf 4362567736) (lf 9298167940976811278492) (lf 123154966773776)) (node (lf 129205167055019) (lf 1679437) (lf 136905372803241) (lf 117660227125306))) (node (node (lf 112711552966797) (lf 63225610002451) (lf 7852466261) (lf 68727329415221)) (node (lf 118209782145159) (lf 103916399648939) (lf 8265118743802991411352) (lf 3260709)) (node (lf 1368103) (lf 56630151012359) (lf 15101305049) (lf 126454038577176)) (node (lf 11611234445) (lf 1695823) (lf 129207851638955) (lf 136352327729216)))) (node (node (node (node (lf 2617434119) (lf 126458467762266) (lf 2617434119) (lf 2617434119)) (lf 96768768688270) (lf 62127843434513) (lf 139104127393965)) (node (lf 927837190347636870) (lf 3825639445) (lf 48384350765078) (lf 2039929)) (node (lf 10404224881745549475850) (lf 68723839311917) (lf 53332555817037) (lf 3162439)) (node (lf 3288670247) (lf 5973286921) (lf 57181517660230) (lf 1523770))) (node (node (node (lf 92919001325703) (lf 138553901154406) (lf 92919001325703) (lf 92919001325703)) (lf 91882494582086001678942224) (lf 123709085524113) (lf 132506789224625)) (node (lf 10403094675) (lf 30790016974870) (lf 66526426882133) (lf 68727329366109)) (node (lf 10537361557) (lf 106115557073053) (lf 121510733389981) (lf 3187075)) (node (lf 58827831894059) (lf 12175328519691929477130) (lf 66527500755017) (lf 105565330604086))) (node (node (lf 10403045515) (lf 132504104607889) (lf 133605092925651) (lf 134706483716275)) (node (lf 1237015) (lf 66524816023605) (lf 123709622509769) (lf 3162371)) (node (lf 15101075609) (lf 12953551024) (lf 1794263) (lf 133050571571216)) (node (lf 1053937981860438154) (lf 5436448781) (lf 1117024664621465768) (lf 128655343566906))) (node (node (lf 1171471) (lf 102816619602099) (lf 14564368595) (lf 13724936101522781667380)) (node (lf 1253401) (lf 103366643826842) (lf 50583642456138) (lf 3244331)) (node (lf 10847144907794660253702) (lf 127008023060679) (lf 1843409) (lf 136349643374616)) (node (lf 15906250925) (lf 43985767284750) (lf 1062978719843958954) (lf 123159127523406)))) (node (node (node (node (lf 11208302727) (lf 136354072559706) (lf 11208302727) (lf 11208302727)) (lf 35737416622125) (lf 53331750363153) (lf 1135037413930401964)) (node (lf 9731956873) (lf 12685058227) (lf 119311441748167) (lf 66527500640313)) (node (lf 120407060603019) (lf 95509714816837451367415836) (lf 51133398229021) (lf 3178845)) (node (lf 7046832169) (lf 13490512009) (lf 128108608643271) (lf 1785946))) (node (node (node (lf 110512261177481) (lf 138554169589866) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783081) (lf 8265082710607389065360) (lf 132506990543024)) (node (lf 12013723795) (lf 12282380454) (lf 53332287348761) (lf 68727262249052)) (node (lf 12684861589) (lf 139100905906333) (lf 139103322218701) (lf 1179664)) (node (lf 10994736874783114616842) (lf 129207314784459) (lf 13282196226605859799080) (lf 123157516910646))) (node (node (lf 13624369291) (lf 8855301943827497287824) (lf 133605361344659) (lf 134156727894194)) (node (lf 47832446984211) (lf 66524279021593) (lf 119311441666201) (lf 3293443)) (node (lf 123158188490904) (lf 1745101) (lf 1843297) (lf 1245208)) (node (lf 4094009387) (lf 15906480331) (lf 1925227) (lf 113262583201856))) (node (node (lf 43433863536651) (lf 133603213615283) (lf 14832836821) (lf 136905641320629)) (node (lf 84122774184073) (lf 1548349) (lf 14832853203) (lf 3244337)) (node (lf 100616656707719) (lf 127007486173319) (lf 63229100089443) (lf 102265050841116)) (node (lf 8707709976289488486540) (lf 14027448463) (lf 68727060930637) (lf 133054732320846))))) (node (node (node (node (node (lf 1204363) (lf 126458199326806) (lf 1204363) (lf 1204363)) (lf 26391433527310) (lf 1712209) (lf 132507057873069)) (node (lf 113809185431687) (lf 133603213598867) (lf 9003002018649834406036) (lf 139104933028021)) (node (lf 1269787) (lf 33539064504349) (lf 121510733373595) (lf 3350935)) (node (lf 127005338427527) (lf 1035945575462789254) (lf 15705358563) (lf 123155772080156))) (node (node (node (lf 11208417415) (lf 133055940280416) (lf 11208417415) (lf 11208417415)) (lf 35737416605713) (lf 114912858284177) (lf 62129655578704)) (node (lf 14027202705) (lf 16443154581) (lf 14430134471) (lf 136905641238745)) (node (lf 981886983751221386) (lf 103916399665309) (lf 53332555702301) (lf 3309929)) (node (lf 11879653513) (lf 15638012041) (lf 127558852821158) (lf 1982578))) (node (node (lf 1812062219) (lf 132503030849681) (lf 63227757764691) (lf 64329148424243)) (node (lf 1220629) (lf 66524279136309) (lf 53332287332377) (lf 139104664527037)) (node (lf 12953297049) (lf 1581121) (lf 9298167940976811344076) (lf 113259361976336)) (node (lf 129205167038635) (lf 1053955576194228362) (lf 136904835915945) (lf 138550679928886))) (node (node (lf 112709673787531) (lf 63225878454323) (lf 1744981) (lf 68727597867123)) (node (lf 118207768879239) (lf 32989308665882) (lf 136904298930329) (lf 3178789)) (node (lf 1482921) (lf 56630687899719) (lf 6510313552) (lf 117657945423896)) (node (lf 7315365933) (lf 14832738445) (lf 58830449360938) (lf 128655746220096)))) (node (node (node (node (lf 2617319431) (lf 136353804124246) (lf 2617319431) (lf 2617319431)) (lf 97318524510351) (lf 62127843434569) (lf 139104396091597)) (node (lf 927820697673220230) (lf 1482805) (lf 48934106488855) (lf 1117027414004367540)) (node (lf 50031738724379) (lf 35738221977629) (lf 990912328639266970) (lf 3260741)) (node (lf 1035923583082487942) (lf 5973352521) (lf 57731273482279) (lf 138548935098396))) (node (node (node (lf 22541129293831) (lf 131956831289446) (lf 22541129293831) (lf 22541129293831)) (lf 62126769446953) (lf 132506252353741) (lf 132507057856721)) (node (lf 5570256915) (lf 31339772698647) (lf 972895731106496662) (lf 16712007896)) (node (lf 51131384569869) (lf 139100906021021) (lf 139103053766869) (lf 3309941)) (node (lf 1400875) (lf 58829979639883) (lf 1908841) (lf 113261375242286))) (node (node (lf 9597722763) (lf 106114751733905) (lf 12470404365078758055954) (lf 63779392602162)) (node (lf 810733705035423890) (lf 66524279136297) (lf 103972048106303450790821912) (lf 139104597409980)) (node (lf 15101075613) (lf 4362567728) (lf 1843419) (lf 126453501706256)) (node (lf 129204361715851) (lf 5436448843) (lf 132506789159081) (lf 119859250413626))) (node (node (lf 774704907479523466) (lf 63225878437907) (lf 5973385237) (lf 68727597867093)) (node (lf 819738705199775878) (lf 103916399648923) (lf 9150593986187708924056) (lf 3309861)) (node (lf 56628003282983) (lf 12027736546106405347334) (lf 1843421) (lf 128653061865496)) (node (lf 15906218155) (lf 44535523139655) (lf 129758144512202) (lf 138551351017536)))) (node (node (node (node (lf 4764917767) (lf 128657491050586) (lf 4764917767) (lf 4764917767)) (lf 96768768655502) (lf 62128917192781) (lf 1135039063399416012)) (node (lf 360297316978098184) (lf 7852204085) (lf 48384350666774) (lf 66528306077785)) (node (lf 102814874558611) (lf 68723839311901) (lf 68725987057755) (lf 3162443)) (node (lf 3825541159) (lf 14027399367) (lf 57181517660198) (lf 1572928))) (node (node (node (lf 110512261111943) (lf 131957099724906) (lf 110512261111943) (lf 110512261111943)) (lf 106114751783085) (lf 132505178546321) (lf 132506990739664)) (node (lf 12013707411) (lf 30790016876566) (lf 48934106603545) (lf 68727329366077)) (node (lf 12684861595) (lf 139101174472877) (lf 139103053766813) (lf 3219847)) (node (lf 58827026554891) (lf 120410416455883) (lf 66527500754985) (lf 113261912113206))) (node (node (lf 11476787339) (lf 7084346957107568115856) (lf 133605361361107) (lf 134706483585203)) (node (lf 47830433718291) (lf 35737953443865) (lf 136904298930391) (lf 3187075)) (node (lf 15101075601) (lf 178126521466952) (lf 1794255) (lf 136349106503696)) (node (lf 1053944578930204810) (lf 7315628109) (lf 1080992019110232232) (lf 131953878499386))) (node (node (lf 43431850270731) (lf 100617462112403) (lf 14832804051) (lf 13724936103172250435636)) (node (lf 48932092846103) (lf 103366643761306) (lf 50583642456090) (lf 3309867)) (node (lf 100617059377319) (lf 118210990497927) (lf 15101305049) (lf 138548666662936)) (node (lf 12684992653) (lf 43435675926542) (lf 129207784521898) (lf 126457662455886)))) (node (node (node (node (lf 13355786375) (lf 138553095848026) (lf 13355786375) (lf 13355786375)) (lf 35737416622121) (lf 62128917192721) (lf 1135039063399170220)) (node (lf 14026940559) (lf 12148170901) (lf 119311441748119) (lf 66528238960728)) (node (lf 120409073885339) (lf 106115557187765) (lf 68725718605853) (lf 3318163)) (node (lf 7046897705) (lf 14564335817) (lf 128108608643239) (lf 1835104))) (node (node (node (lf 900812294115631238) (lf 133057014022256) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524493969) (lf 8855446076609906966672) (lf 132506722107568)) (node (lf 14161207443) (lf 12282380438) (lf 66526426882121) (lf 68727262249020)) (node (lf 14832345237) (lf 7084401006900703232156) (lf 123709890863261) (lf 95667175669776)) (node (lf 102816082665643) (lf 129206375243915) (lf 136905372803303) (lf 126456051843126))) (node (node (lf 13624500363) (lf 8855301943827363070096) (lf 981902380739747986) (lf 134156727763122)) (node (lf 47832446984199) (lf 1531963) (lf 136903762043033) (lf 3326211)) (node (lf 123158188490896) (lf 14228750536) (lf 53332555800657) (lf 100065759117336)) (node (lf 3020251149) (lf 13758980237) (lf 59930564976683) (lf 117660629778496))) (node (node (lf 43433863536647) (lf 133602810945683) (lf 16443449557) (lf 139104664576213)) (node (lf 10268893321) (lf 35738222026805) (lf 14832853195) (lf 3162419)) (node (lf 127005875314855) (lf 127008023044231) (lf 194620672491619) (lf 105563585773596)) (node (lf 1433647) (lf 113813078204559) (lf 68727060930605) (lf 136353267253326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eb611282330f59 0x1eb439f82230e89 0x1eb620883f08e7f 0x20a2423c39f06bd) (w 0x1db2424c8210b62 0x13343b8484b899a 0xbd2426c841104a 0x212c410484f8176)) (q (w 0x16142d2484b9066 0x214e26e835e90a3 0x1d3a42ac5b10d3d 0x1cf242bc82f083e) (w 0x216e3d28859883e 0x58c388871f0ddd 0x2242fc35710bb 0x6942ed4861850a))) (q (q (w 0x21961ec884690c7 0x109e211842706bd 0x862433c3eb06bd 0x60c1604869839a) (w 0x17ba436c0e510d7 0xa0c179486f8ca6 0x21ce111835090e3 0x21d640c85190f15)) (q (w 0x1e5243bc3030f15 0xafa43cc791039a 0x107c2b4487b81aa 0x21fe0da820690fb) (w 0x220e3c888818f2a 0x15a4442c69d0c59 0xa1c004488786a2 0x1b9c39a86fe9113)))) (q (q (q (w 0xaca138c16304e2 0xc141a546ff859a 0xac1ba818e9117 0xe14210835e911b) (w 0x8ec31c488f872e 0x22462fc85fb1032 0x224e10a80590be5 0x22560e1823b0c0e)) (q (w 0x225e0f581ef0d9d 0x1aba44cc6030c6d 0x19e432f489b89be 0x227e30185ee913b) (w 0x22863f783230fb5 0x228419c832f0f91 0x228e2e586a89143 0x1eaa452c1490f3d))) (q (q (w 0x22453c7970672 0x2208cc119023a 0xd7a454c1170236 0x214a455c53d0a72) (w 0x614109485389a6 0x22be0e08214915b 0xd7a458c1850585 0x12ec3d448b38a66)) (q (w 0x1f1245bc79f116b 0x1ee63de87b90976 0x5aa45cc4df0d59 0xb3441448bb834a) (w 0x5aa45ec7bd0fc6 0x8dc0b548bf847a 0x9cc36d87009183 0x1c241ab46db8dda))))) (q (q (q (q (w 0x58c37086f08e03 0xd5c14a885c8dc3 0x1bc602a8218852b 0x230242ec6790d59) (w 0x7a417948c1847a 0x22ea461c32106aa 0x231635686af0cfa 0x231e17a805b05e5)) (q (w 0x84a464c5670f3d 0x7342f948cb839a 0x233e1228354919b 0x17c2468c6790cb9) (w 0x19e435448d38b0a 0x235e307863c91ab 0x23660bd85c30b55 0x230446dc29d0579))) (q (q (w 0x6142d548dd830a 0x23860c2821891bf 0x20c641884491029 0x238e18283030f1d) (w 0x1662472c317069d 0x1bc417b48e78b62 0x15f43d146f18396 0x208a475c7a711d3)) (q (w 0xa7c06948ed8afa 0x151419e814291df 0x23ce0d2863e91e3 0x18f431c83a10bb1) (w 0x5dc11e821691eb 0xc7c13a82f291ef 0x38414082be91f3 0xe7c1d1863e91f7)))) (q (q (q (w 0x20ac28f881291fb 0x7e42f948ff8f0e 0xf8c30f490183d6 0xd6c1ae84429207) (w 0x24160da82e88887 0x8841a84907861a 0x242e1f1861c9213 0x5aa486c63f0c72)) (q (w 0x7ac0ea490f83d2 0x1b52488c2f505f6 0x437389138e6a 0x1334351491582c6) (w 0x1eac33387a8922f 0x1b5c36a80009233 0x15ae266856a8dab 0x75a36bc6670c9d))) (q (q (w 0xb343ba491b83d2 0xd0c1aa491d8596 0x2486168875c923f 0x1b02491c42506bd) (w 0xb4448b49258cce 0x24a60b8859a924f 0x24ae02d805d0bed 0x10f2496c5f90d7d)) (q (w 0x24be31c863d0742 0x24c602b80590bed 0x1a92499c2cd06a1 0x180c2f849358b62) (w 0x24e62418548926f 0x24ee33282fd0da1 0x1b3249ec41f0c59 0xb343cb493f8c06)))))) (q (q (q (q (q (w 0x250e13586509283 0x1b42459c52f1165 0x199436849458542 0x1b324a4c511128f) (w 0x8524a5c6d3054a 0x8524a6c1eb03e2 0xa94347494f8342 0x1b424a8c6d30d9a)) (q (w 0x9ac17349538666 0x255e0da85e492ab 0x186a4acc47908c1 0x17e4369495b8c66) (w 0x6b24afc2fd12bb 0x170431b4961874a 0x25960b882b292c7 0x1c624b3c4830da5))) (q (q (w 0x25a638487198e6a 0x1d7238bc7350e2d 0x199c400496b82aa 0x25be19286d092db) (w 0x6b24b8c21b0c55 0x24d24b9c39d0736 0x8843a949758986 0x1ec60ff82230f62)) (q (w 0x1fb24bbc5fb0d85 0x17ec315497985a2 0x25f6186877e92f7 0x97a4bfc47d06bd) (w 0x6a42ec425f82d2 0xd7a4c0c6370c7a 0x11dc1af498389ca 0x261e26186a2930b)))) (q (q (q (w 0x96e12e816504b5 0x86212ec5af0d5d 0x244c3844989839e 0x2452384c3570002) (w 0x1a4a134c26304d2 0xd7a489c6c9054a 0x15ec32e498b8866 0x263e14182c2931b)) (q (w 0xbda4c8c28305f5 0x11fc36649938642 0x265e01e835e932b 0x15324ccc3990705) (w 0x196a2a5c54b06ba 0x12f42b2454d8906 0x174426d86a89337 0x1b6e36d8162933b))) (q (q (w 0x267e07580ed0011 0xafa4d0c2830cc5 0x199c35149a384ee 0xeb41d88708934b) (w 0xe841cb85aa934f 0x26ae2c2865a9353 0xd324d6c1f902d5 0x195c34749af862e)) (q (w 0xf9430e49b18542 0x179c17186509367 0x26d6128863885c7 0x18fa4dbc5fb0bc1) (w 0x16bc31f49b98b7e 0x1a944dec21b1377 0x260a4dfc2db06a2 0x10bc4c5498389c2))))) (q (q (q (q (w 0x18dc0fa89b29317 0x7040b549b38c7e 0x184c1af49c18012 0xbca4e1c8fd0c72) (w 0x1a924e2c2a1054a 0x13e24e3c5b1099a 0x253c10c49c98a2e 0x272e141865c929f)) (q (w 0x27362d9841b0c4d 0x273e0b5860b0d25 0x15a24e8c60702d5 0x104431349d38962) (w 0x275e28c856493ab 0x169a4ecc1d11321 0x27760bf89db8b86 0x15924efc40d0ad1))) (q (q (w 0x6840c749e18a22 0x27961b4849693c7 0x74a4f3c5290ac9 0xe1425749e983de) (w 0x27b60be82c093d7 0xd5a4f7c5170ac9 0x6044ed47138e26 0xd324edc16b0c3e)) (q (w 0x36c24b49f1860a 0x27d62d8859493e7 0x74a4fbc1d11111 0xc3436149f9800e) (w 0x27f618682e693f7 0x159a4ffc25106a9 0xa41604a018822 0x10443154a038056)))) (q (q (q (w 0x15641c38404940b 0xafc013818e870f 0xa5c33a4a07857a 0x282e05f82be9413) (w 0x169a506c5c70d5d 0x1972507c5c702fe 0xd5a508c67d04f2 0xac1c1470d8e1a)) (q (w 0x28562d28a138b4e 0x16b250bc37d0b59 0xbd2431c5a510c6 0xbb41444a19854a) (w 0x28762df86a89437 0x12ba50fc6790d99 0x12c42b24a2186c2 0x28960d285d69447))) (q (q (w 0x9e432f4a278d5e 0x1c441ab4a298cfa 0x28ae2bd865a8e23 0x196c33182a10d25) (w 0x166c0cc85bc945b 0x15cc35641998b2a 0x25a64b483568b7b 0x18f2517c5110acd)) (q (w 0x14bc3664a318aea 0x17bc02f83c48a5f 0x14e43664a338be2 0x5aa51bc67f146b) (w 0x12ba51cc253049a 0x1b3251dc36101aa 0x7ac0e94a3d9156 0x2f40044a3f85da))))))) (q (q (q (q (q (q (w 0x290e2df86369483 0xd42522c36107e9 0x9c15e4a478596 0x2dc4774a49857e) (w 0x244e241891291df 0x27b2036c06d11e1 0x12f44f948f181ca 0x1b7636e800093db)) (q (w 0x236fc6df0001 0x1b9c0b140018db2 0x1b9e37481628db3 0x58a374c6eb02c5) (w 0x1bbc0b146eb8dda 0x1bb6385835682c7 0x1c821abc70f06ad 0x1cd438a46ef8e6a))) (q (q (w 0x1bce39a86f28e17 0x1bb2373c7370dcd 0x1ccc00046ed8e6e 0x1ba639986e88003) (w 0x1baa386c7330e19 0x1cac1ab46eb8e56 0x1b8e38f86e286af 0x1c4236ec71f0db9)) (q (w 0x1c1c37c470f8e3e 0x1b7e38386de8df3 0x256a383c4791361 0x12d4387471187c6) (w 0x62414444b5897e 0x241bf845e897f 0x176431f4715818a 0x260430e81f502ca)))) (q (q (q (w 0x1c8608789fc8e3f 0x13d2395c01d031d 0x31432e4733875e 0xf9431e473588be) (w 0x256e3078a3c8e6f 0x16d62da85b710bd 0x4922dbc05b03a9 0x27f617a89b180b6)) (q (w 0x292e00380c31221 0x5aa381c6dd0e05 0x293e1258a4d84a2 0x1532528c60f1301) (w 0x11e4331454d88ee 0x7d430e4a538cba 0x186a52ac6370c7e 0x28d452bc6d103f2))) (q (q (w 0x296618a86e0946b 0x296e186851f0d85 0x28aa52ec67b1439 0x2fc22f4a2b888a) (w 0x2986349865e94bf 0x298e31e821b06a1 0x2632532c4450cbd 0x16fc4d9498d84c2)) (q (w 0x29a610d834e94cf 0x1b4a535c5bf0c7e 0x68415e4a6d864a 0x29c62708a5c94df) (w 0x25c2539c2610c9d 0xcbc36849718bf2 0x29de0f7861e94eb 0x8c0044a798bee))))) (q (q (q (q (w 0x29f616886a294f7 0x192a53fc363134d 0x1c3c3944a818cca 0x39c00446018c02) (w 0x17fc2fe885e8e53 0x2a0e2fd86268bff 0x1b3252bca570d99 0x16fc50a4a858d0a)) (q (w 0x2a2633286ac950f 0x1652545c305069d 0xa943694a8d86d2 0x11464b48450951f) (w 0xd7a548c4110ac1 0x1b4a549c5430a8a 0x11f44ca4a9583e2 0x18b40cd86a0932b))) (q (q (w 0x17042d24a978b76 0xdd42d24a9986ea 0xe6c1cb86369537 0x18f41d08638953b) (w 0x2a8612a863e953f 0xfda551c5851459 0x2a961b584970022 0x1a92553c5850bdd)) (q (w 0x115432d4a099412 0x282434f4aa98cfe 0x2aae340865c9413 0xfc2556c17f0581) (w 0x1b7a557c3d307a2 0xfd41f880490022 0x125c05684528023 0xf741e344538926)))) (q (q (q (w 0x2ace0d0816a9563 0x113a55ac4110ad1 0x113e326864b0162 0x2ade30283bd0bdd) (w 0xfd41f880490769 0xf5c1e885e08093 0x48c1e1850e876b 0x2aee47781049573)) (q (w 0x2af62d6839b0b4d 0x18da55fc32505ed 0x21bc49f4ac1880e 0xf6c519486f8c06) (w 0x1b3a561c585154e 0xe8c44c4ac58caa 0x9f432e4ac7873e 0x194c3674ac98d02))) (q (q (w 0x2b3608d82f69597 0x38c0044acf83a2 0x2b2c5194ad181ce 0x8bc16c888a9597) (w 0xf14003845e95a7 0x2b5e1b4849295ab 0x292a56cc69b0d81 0x71c30f4a4b818a)) (q (w 0xbda56dc5f70bde 0x2b7e1908add838e 0x2952570c5fd0c4d 0x2542571c3590b82) (w 0xa0c15e4ae58c1e 0x2ba6196816a95cf 0x24ee351893b0699 0x14c629a853106bd)))))) (q (q (q (q (q (w 0x17bc2fb83e514ed 0x29de33286aa8a6b 0x29ac575c4070acd 0x1ba437a81bc94d7) (w 0x12438b87008dd3 0x1bd6015818a8093 0x1692576c60f0d99 0x1ab237ac5a70dea)) (q (w 0x2bc62b28aef8962 0xd7a579c6050bdd 0x13441af4af58b96 0x17142d24af789b6) (w 0x2a6e2e28a9a95f3 0x2bee2d283991429 0x2bf627484e306bd 0x211e23e83e1108d))) (q (q (w 0x18da57fc5cb0d5d 0x18241af4b018c0a 0x2c1634386aa9607 0x2c1e305832d0da5) (w 0x1a1c584c3290da1 0xbdc060828a9617 0x572587c2f3161b 0x188c3614b11865e)) (q (w 0x11e42d084ae9627 0x3a435786ad0582 0x2c5e506816a962b 0x182c58cc33d0da5) (w 0x2c762e686ae9637 0x1a4258fc68702d5 0x2262590c5d702ce 0xcf40b54b239316)))) (q (q (q (w 0x2c9e203863e964b 0x1692594c0291331 0x112456b4b2b8942 0x2c064c58b0095af) (w 0x1bd2596c67d0d59 0x11743314b2f941a 0x2cce4598a1e9663 0x1b4259ac30514d5)) (q (w 0xa0c17a4b3783f2 0x2cee2088a829673 0x2cf633e827d0cbd 0x1b3a59fc3110699) (w 0x183c50f4b418c22 0x1cd432d4b4386be 0x2d1619083548e6b 0x175a5a3c283140d))) (q (q (w 0x18141af4b498352 0x2d361dc835e9697 0x1b9e11a86e70df5 0xd7a37dc6850d59) (w 0x1c5c1d94b4f88f2 0x16fc0c743b38e02 0x182c36747178b9a 0x181c126863c96a3)) (q (w 0x22cc542835e96a7 0x28661508a18950b 0x1254249801706dd 0xd7c3048950802f) (w 0x25461dc8af286df 0x2bce19b833302d5 0x1b825aac35b0a91 0xbca5abc229045e))))) (q (q (q (q (w 0x11641af4b59864a 0x1c3c397867296b7 0x25fe1ed897e96bb 0x2d725afc5af0b55) (w 0x196a5b0c29b08da 0x2d9622a8b638cf6 0x2d863618b610d79 0xd7a491c4211245)) (q (w 0x2b1e3018ac7132a 0x22224dac5c31369 0x9fc32f4b67959e 0x26161ed898496d3) (w 0x15a25b5c70f0e5d 0xdf42d54b6d8976 0xe8c4314b6f8312 0xd745724b718b4a))) (q (q (w 0x2dce308816a95cb 0x1b825bac4070ad1 0xd7430d4b7785aa 0x1a94312835096f3) (w 0x112424a46258ad2 0x2df6224849296f7 0xbd25bfc5b10c59 0x22ac1b74b819112)) (q (w 0x2e0e13082bc86df 0x1b425c2c6870d59 0x211c3544b878d0e 0x2e2e30486cc9713) (w 0x1b325c6c6810da1 0x2e3e30786370d4e 0x1a425c8c1f50d9d 0x2e563558b9388fe)))) (q (q (q (w 0x1b025cbc2a50d55 0x6bc2f14b998a52 0x19c433785fe9737 0x2e7e12e862c973b) (w 0x18b25d0c10f09ed 0x19542fa4ba38b5e 0x2e9e2c28862974b 0x225d4c8bd0d41)) (q (w 0x161a5d5c027017e 0x2eb60e68217030e 0xa525d7c1cb05ed 0x66c0f183d508de) (w 0xd3a0f1c1330262 0x27bc3e342958606 0x15a21eac7bd0f72 0xb6c3e2446f8826))) (q (q (w 0x2ece0e682fa9763 0x17da5dac4cd13dd 0x13343e24bb78b0a 0x2eee26685649773) (w 0x2cfa5dec2db0699 0xa5c3604b3f85aa 0x1b625dfc311069a 0xd7a5e0c21d043e)) (q (w 0xd325e1c53f0a76 0x235a5e2c2ff05a6 0x87c0b148d78862 0xa7417d4bc7843a) (w 0x47c17b4bc985ee 0x11fc23a865a9797 0x2f3e0428216979b 0xbda5e8c57b0b49)))))))) (q (q (q (q (q (q (q (w 0x16145e64bd3839a 0x2f5e11d821497ab 0x8625ecc47508bd 0x8625edc94f0322) (w 0x1b425eec2171236 0x2c044c14bdf8676 0x5ec2d34be189c2 0x2f9623a8a5e97c7)) (q (w 0xf125f3c27d05e5 0x2fa62fb85f107ba 0xbd2504cb6b1411 0x7d43694b6b850e) (w 0x6940c84beb83e2 0x2a9c2c28a7897db 0x2fbe1d1835e94f3 0x2fc62c28bd515f6))) (q (q (w 0x2fce13e867d0cb9 0x84a515ca2b136d 0xc7c0b54bf582f6 0xbca5fcc32117ef) (w 0x18f25fdc2f70182 0x120c3564bfd83e2 0x3006186877897ff 0x1ab2601c6630f4d)) (q (w 0xada590c6af1642 0x23d2602c5ad02da 0x10f2603c1650476 0xa741a24c0987b2) (w 0xa841444c0b83e2 0x2a2a606c6630cb6 0x6141604c0f8466 0x304e0f786389823)))) (q (q (q (w 0x16942d681a50315 0x17ba60bc375182b 0x24524f4c5f713d2 0x15220b7c17302de) (w 0x1b44367817387ca 0x193a48ac65d05de 0x16bc3144c1984d6 0x291a60ec6af1837)) (q (w 0x92c5a24c1f8446 0x308e0fc861e9843 0x309601180250b59 0x196a613c2211515) (w 0x5b45c14c298cf2 0x26ee20389ba9707 0x178a615c6150da5 0x2d2a616c1b50afa))) (q (q (w 0x15f43264b4b91fa 0x30c62e58636985f 0x17d2619cbef0d55 0x1b3c1ed829d1436) (w 0x31461986090d9a 0x2f3433c865d0cb6 0x17da2fac6790d5a 0x1cd250dc5f107ba)) (q (w 0x2f3432d83bd0936 0x30de1118206986b 0x30dc3f189d50fb9 0x30de05480750f4a) (w 0x1e6461cc07b0e79 0x244080802c9877 0x155c2768381186e 0xfa43c887350a9e))))) (q (q (q (q (w 0x16bc2f7849b0bf2 0x289432d8bcd06be 0xe8c2eb81a90356 0x30de26f815c8703) (w 0xfd261ec2230f2d 0x10543164c3f86d2 0xd5461a83809883 0x7340e889f705da)) (q (w 0x6a45e6835f035e 0xe8c2eb81670512 0xe0632e865b018a 0x1f8261ac1710411) (w 0x286c1af4c4393de 0x1e1a622cbcd0746 0xe046224c47862e 0x279c3c043818d56))) (q (q (w 0x1e7c3d289d51002 0xa7414f81430b5e 0xfa430685c702d6 0x2a9c53c8afb0bf2) (w 0x142c27e854f0aae 0x17d424d87350a12 0x2f34258865d0cb6 0x17bc1f1843a988b)) (q (w 0x15c439a85090aae 0xe7c5e6865b0936 0x30ca1c0cc450702 0xe0424d8735156e) (w 0x17c21c0c65b179a 0x18a43d24c338c0e 0xe061c086ac988b 0xbda624c41107e5)))) (q (q (q (w 0x308e50d85f11846 0x1eb2625c30505c9 0x1bda626c5f70756 0x29b20ddc1bb0dba) (w 0x2237bc5f90a22 0x84c011805517f6 0x15453d4c4f842a 0xbda53dc2150426)) (q (w 0x31460df8c4f989e 0x120c3474c5382d6 0x5aa62ac6d30d9e 0x8ec53d4c57837e) (w 0x60c07282c298b3 0xbec0f582f498b7 0x317e1be802c98bb 0x16b2630cabd0705))) (q (q (w 0xda43ef4c638b0a 0x16142d34c658fca 0x31a6061865e98cf 0x2c3a635c3610b59) (w 0x11dc22f4c6d865a 0x259e4b3868e98df 0x2f7259bcb370d99 0x301a638c2190386)) (q (w 0x182c2f84c738c22 0x1a3263bc1c318eb 0x107c3fd468d92ce 0x14643c749678826) (w 0x13343ad478f8a2e 0x13343b44c798f1a 0x262c31f4c7b903a 0x1f4428c877c98fb)))))) (q (q (q (q (q (w 0x3206301863898ff 0x320e37087250b01 0xfca642c3af07e1 0x60c1614c87875e) (w 0x322e0e282f69913 0x1e3c3c28529103d 0x25b64b687fc991b 0x186a647c6790d9d)) (q (w 0x7345f44c9187ca 0x32560e685f69927 0x2582532c66514c9 0x323447f49618746) (w 0x31a66348b6a91ff 0x1b4264bc5fb0f45 0x31ba648c6cf1922 0x154422f4c998a0a))) (q (q (w 0x61c10b4c9b8a9e 0x2f3a64fcc25193b 0x240b58ca182f2 0x22651c1bf0396) (w 0x329e0428ca58102 0x85a651cca3042a 0x2c92654c021004e 0x1eac3bc86d30d0e)) (q (w 0x5aa592c5170a32 0x32a45204cab83de 0x32be16082bd195b 0x904658c23b02d5) (w 0x22ac45985489967 0x32d62418a9307c2 0x32de0fc81f518a1 0x289265cc1c31865)))) (q (q (q (w 0x1aac3568cbb8746 0x11fc1ad8a26997b 0xc2513ccbd0d22 0x58a018c395001e) (w 0x26c0ef80310dc6 0xd6422040318132 0x145c2b3409b887e 0x13ea1cac79f03bf)) (q (w 0x10f221fc3af020e 0xe543d5444186ba 0x1b8e2aa83958f3a 0xbd25e8c36117a1) (w 0xa8415289c500b6 0x7bc0fa8212997f 0x85c02b81d69983 0x33162d886289987))) (q (q (w 0x19542c44cc78446 0x2f2e1978bca9993 0x2b8a665c32506a9 0x2aca666c35b1316) (w 0x2ace31b863f0c22 0x2a3e3018a8f127d 0x32d63678cb50da5 0x1e7a667c5bf0c71)) (q (w 0x14442198cd195d6 0x2a7a219c6110da6 0x10ce308843303e2 0x1e54669c2210529) (w 0xcf43bc873d065a 0x10cc65a83370f2e 0x167c1094cd58c22 0x18e40f58c3319af))))) (q (q (q (q (w 0x1a146038cb503e2 0x10cc45586cd1316 0x33663088cd50f22 0x1e7464380750429) (w 0x101c66c87a30a9e 0x33543c8879903d6 0x18442198cb503e2 0x32d419b833d02be)) (q (w 0x1e6a66ac6110866 0x1ea42ac8cd996da 0x1e7c2108407150a 0x14642b34cdb8852) (w 0x1e7c66d879d19bb 0x1de42038cd50852 0x18442198cb5067a 0x336e2aa879a99ab))) (q (q (w 0x2a143d485690976 0x10c43cf8cdd0f3a 0xcf43bc8cd50872 0x18442038433196a) (w 0x1a1c19486ce8867 0x335623e86ac950b 0x4a42ae84f10a92 0x337c455879e99bf)) (q (w 0x22cc549879d0ef2 0xf94343863f0b96 0x2e2266fca851616 0x288c3544b898c5e) (w 0x1ac2670c5110d0e 0x33843cf88ab09ca 0x2a145c48cdf0c62 0x18da358c6871616)))) (q (q (q (w 0x2c7442386ab0d8a 0xcbc0ac4b898b9a 0x337e4f6875c82b3 0x1aaa670c34d0f2d) (w 0xf4c42f4ce38b9a 0x15940f084730532 0xd341a880f90ad2 0x1d741c482cb01b6)) (q (w 0x2bdc57e835f0f36 0x3e63c984b10c1e 0x18e214cc2210e79 0x1b4c17e834f0436) (w 0x2dd432040f981f2 0x1b4c17e834f0436 0x339647e835e88e7 0x984673c8eb0c99))) (q (q (w 0x6842d382bd0f42 0x180c307858b19ca 0x12c423987a70b9a 0x19e434280f90cca) (w 0x64c2e68b8919c6 0x11ce25182c081f3 0x3e43cb82511995 0x29b451c815881f3)) (q (w 0x10bc30786410da6 0x3e43cf898309ce 0x17343578b890b9a 0x1e9a07cc6b102d6) (w 0x2e140b5415999ce 0x256c4c14641963a 0xb5c1b3885e8d63 0x178c1a685950366))))))) (q (q (q (q (q (q (w 0x1e5c2b4856507a6 0x2f3417e833311d6 0x1e6c3ae84670da2 0x183c57b8afd06be) (w 0x16bc25886cd0bf2 0x172c358879f051e 0x1a9c49f87a30b0e 0x1e7c4f085bf0f42)) (q (w 0x172c353816b0d62 0x12c407c87950b9a 0x15943cf46b18c82 0x23ac0da85e292b7) (w 0x17e465987a10f22 0x18dc31f8ab30b4e 0x1e8c35586790b16 0x1e7a2f1c7951132))) (q (q (w 0x26544c58ab38ad2 0x178c31984070962 0x183c4c18ab28c67 0x101c25886330c72) (w 0x1ac432080f90bc6 0x49207cc6b1160a 0xbcc17a805b18d2 0x18ce1d7879c8bc7)) (q (w 0x13e2320c8eb0f41 0x10dc1af46b1875e 0x338e57b8bd89713 0x33963d28a830f45) (w 0x339e1d1839910a1 0x1eb43ae84d90f3d 0xa143c986a305a2 0x2a9c1d583bf0012)))) (q (q (q (w 0x12c43d48a2d0c12 0x198c32d866517aa 0x1c4f444d98b0a 0x33a60bf817b0512) (w 0x198c33e89f702d6 0x2f62675c5850cb6 0x124a676c0c50aae 0x286c2588ceb088a)) (q (w 0x2a9c306879b0b0a 0x33be5ea835f0772 0x33b632d8ced0cb9 0x33b43538cef0b4d) (w 0xdf41bd83610b0a 0x19f458b4ced86e2 0xd742ab873499df 0x283c0b54cf18b0a))) (q (q (w 0x33c453c85f504f2 0x287406280090782 0x16146768cef0cba 0x2d6a676c37d06f6) (w 0x72455380090772 0xdc41be8ced03de 0xd7c22c800896b7 0x2d6c2fb8a1b0782)) (q (w 0x2d6e1b8837d0b0a 0x5ac676c5c70b4d 0xee4553860d19d6 0x19ec33e835f1436) (w 0xdf42c28b5b0cb6 0x147c35e4b5b86e2 0x30c3ce81430ef2 0x155c22f4cef88ba))))) (q (q (q (q (w 0x1a4c1528cee99e3 0x117405c87350cca 0x18243d58a2d19e2 0x2a9c2fc83e507d2) (w 0x33be2c2835d0772 0x154c3cf84bb0925 0x1de417e814299e3 0x1e6c2228cf099e7)) (q (w 0x170c67485a699e3 0x29e40f789f702d6 0x33a62c28aa70bee 0x7b40a187210ef1) (w 0x1e5413081d3147e 0x5ac2e1863a947f 0x17ac51f8cb91966 0x169c0d0863e8c77))) (q (q (w 0x18ec619816b0b86 0x50c3bc463b8782 0x187c52d81fb03f2 0x1bd251fc7ab0bf2) (w 0x33d60b281c30bb6 0x33de2d381a9042d 0x33d40b581d302f6 0x1e5431d8a3f11a6)) (q (w 0x2444482850182 0x33a41ff83f90782 0x121433f879d0f56 0x33c432d85570d06) (w 0x33bc1af854d14a6 0xdf41b88b5b0f52 0xdee1b0858506f6 0x136408289210d41)))) (q (q (q (w 0x1e641b084f1078a 0x161432d866506f6 0x15543ce43f98f52 0xe0c3d283f907ff) (w 0x2af42d785c30356 0x5ac0e9817b0b4e 0xfe602f837b0b0a 0xf14369835d1459)) (q (w 0xe6c1c185551586 0x5940f581c30dea 0x2dc05e879307f2 0x14062827f050a) (w 0x17c2f5837b0b0a 0x13660f8816a87f3 0x1a0431dc2c10511 0xd7438a8a2d0e6a))) (q (q (w 0xdfc014802b078a 0xdec02f83f90012 0x50c60049218b0a 0x196c341863a96b7) (w 0x24841de835f08ae 0x241bc802b0052 0xfe602f858507f2 0x12143cf810519bd)) (q (w 0x2fc422b865b0a9e 0xd842c283bd06be 0x28b2490c37b0f36 0xf141ae87150da6) (w 0x7c01489211586 0x22243c9837f06f2 0x16141fc828305da 0xfe602f85eb06f6)))))) (q (q (q (q (q (w 0x1c561c1800508bd 0x24861bf845b0011 0x2fc61af83bd0e29 0xde4519845d0011) (w 0x294c4908bf106b2 0x17ac02f83f90cc6 0x221fcc37b0b0a 0x337e22e8c018786)) (q (w 0xbdc1444ad595aa 0x1e7a677c00700ba 0x33bc1e2854f189a 0x1b1c3d2816b02fe) (w 0x28b415086030c16 0x2af456a865b0cc6 0xd841ad837506f2 0x286c2f8837b0f32))) (q (q (w 0xe0a626c58507f2 0x176a677c0050aaa 0x276c50a81651866 0x19fc677800906fe) (w 0xf0c22b865b0d06 0x31341af85f106f6 0x33be2c283f91436 0x1af435f851f19e5)) (q (w 0x196c3d58665090a 0x1741c184551552 0x1e741e2800300a6 0x31341af854d19de) (w 0xfe42f88a1b0bf2 0x33a21fcc37b0b0a 0x1154554865b0d06 0x31362c2835d14a6)))) (q (q (q (w 0x1bd4674c279057d 0xa22677c1670bb6 0x1a4c0b5865d155a 0x182451684ab19de) (w 0xe0c626835f0c0a 0xc00381cf03a2 0x17dc55381ef06f6 0x28b2255c58507f2)) (q (w 0xdfc4908c4d1606 0x31361fc8aa70b0a 0xd7c38a86091459 0x85c0e94cef8b0a) (w 0x29e44ed863104fa 0x30942fb8aa703de 0x33c62c28a5306ba 0x4143ae84c30925))) (q (q (w 0x19fc32d844508f6 0xa46778bd519e2 0x28541c185a1003e 0x16142558c4d0f36) (w 0x2a9c3d4837b06c2 0x19fc4ed44ab87f2 0xd7422b865b0d06 0x1cf420a8626989b)) (q (w 0x1e942ed81a90152 0xd7c55b83e907c6 0x16bc612801f189a 0xdec3cc8a150706) (w 0x17dc55381ef0bf2 0x1554255858507f2 0x86c05444ab8956 0x313610582051876))))) (q (q (q (q (w 0xfd420a863f0f49 0x33be054873d1872 0x73c0288c4d0f21 0xfe42fb81af1262) (w 0x5b41bd839d072e 0x33c62c284ab157a 0x28b406086c50a1d 0x33ce22e865b0cc6)) (q (w 0x1d7467ac4c314f9 0x2eac05c810519f3 0x1e4c4f482870cc6 0x1a040b5817f02f6) (w 0x16142fb8aa703de 0xafc3c94cfb8cca 0x4143ae84c314fa 0x28b40628bab0172))) (q (q (w 0x33cc39a866519f6 0x2af43cd8cf10012 0xe641ba8379073a 0xfe455384ab06b6) (w 0x2c5a1fcc5850f52 0x2b5455385f703de 0x16141ac839906f2 0xfe433e867b06f6)) (q (w 0x2a9c2e38caa8957 0xd7c5f88a151436 0xdec2c289210956 0x12ae1fc867d0cf6) (w 0x171c2d3802b19d5 0x161455381ef02d6 0x27dc0e94ceb87f2 0x171c2d3802b02f6)))) (q (q (q (w 0x33c61fc858502d6 0x169c37a802b10c1 0x15443d6879e99e7 0x33ee3cc83610706) (w 0x1431dc0290c75 0x70c67985a119f6 0x1e946788165038e 0xeac1ec83dd1486)) (q (w 0xdec1af8a1b19d6 0x198c1fc867d0cf6 0x14445ad4ceb8b0a 0x7ec0fc86bd0d7e) (w 0x33cc0e185f10bf2 0x1e5458b858502ca 0x2444480c1016e 0x33ac1cc85c506f2))) (q (q (w 0x199433e84ab0cc6 0x12ae3d583f90b0a 0x2d6e32e82790701 0xd741e24ceb8b0a) (w 0x31c44f48bf10a12 0xe025f8c5850cb6 0x33ac0b58bf10506 0x30940158a150b8e)) (q (w 0x2484062800906f2 0x1614255865b0cba 0x234a1bcc3f906f6 0x283c0b5860b112e) (w 0x19e42fa865d04f2 0x17141c144ab8b0a 0x196c67186a9094e 0xf0c50d80070006))))))))) (q (q (q (q (q (q (q (q (w 0x12ac1bc81c90bee 0x24861bd858507f2 0xe645f8c5c50d5d 0x286c490867b06be) (w 0x9e4507816b0392 0x16141fc84ab06f2 0x2cbc65b816a9243 0xd7c1cc85c5141a)) (q (w 0xa244fb85f11436 0xc2c2867b0cfa 0xfe42558379000e 0x161449083811242) (w 0x68c677492187f2 0x5ac48187910342 0x1e640f781cf00a2 0xd7c1ba8ad4965f))) (q (q (w 0xc1bd85f71436 0x198c1fc84ab06f2 0x2b562c2892114a6 0x24c41bd8361165d) (w 0x171c2d3805f154e 0xde456a81c902d6 0x248432e867d0956 0x28321bdc58507f2)) (q (w 0xdec302835f11fa 0x5ac2e385a70342 0x2b5402f81c9154e 0x248432e8a530cfa) (w 0x16141fc84ab06f2 0x18142e0835e86f3 0x176c1ac8a7886f7 0x19f41fcc68106f6)))) (q (q (q (w 0x5ac13c865d14a6 0x73c0e48aa7182a 0x16b40d2800300be 0x7261bc88510b0a) (w 0x74c06281870011 0x19f45f9865b0cba 0x240c381d29243 0x196c32e80c504fa)) (q (w 0x2b5434183f895ab 0x7bc2f5816b1242 0x21442c285ad034a 0x1a821fcc1c906f2) (w 0x1ea40c4879305a2 0xf641ef8c4c965f 0x31362e0835f12a2 0x2dc459781050eb9))) (q (q (w 0x3054612801d189a 0x5b442885af0f22 0x19941fc8aa7035e 0x28b45d582bf054e) (w 0x2b5415086810d06 0x16b40e481691242 0x1de2597c58506f2 0x13d40878517114a)) (q (w 0x1e6c67a875d09f6 0x2466f845b0f3a 0x2cbc0ff818710f2 0x11145d582bf0f26) (w 0xa843408a2d0f56 0x2b543d486650d06 0x16142d681691242 0x2a9c1d581c906f2))))) (q (q (q (q (w 0xafc60a48a587f2 0x11e432b845f000a 0x694452816b0386 0xde42d68bab10a2) (w 0x22490c1c90b0a 0x2b5606284bf897e 0x15443cf8b2509e9 0x26141de879d1242)) (q (w 0x294c34985c506be 0x7242228ad50cba 0x71c1fc8aa70756 0x694452816b0d66) (w 0xde442885850b5a 0x141428c149243 0x1b4a25fc5ad097e 0xeac27a8ad58a22))) (q (q (w 0x11140f583f9154e 0x11743ce89210f56 0x7240e184bf0cc6 0x694452816b038e) (w 0xde442885850b5a 0x2cbe219863c964b 0x2a439e82250409 0xe841d38009184a)) (q (w 0x2cbc3d285db164a 0x198c49087ab0cf2 0x71c3c884bf0cba 0x5ac0f481ed0386) (w 0x6bc0e483f9114a 0x16142d681a502da 0xaca0e4c37910a2 0x9c082875d05a2)))) (q (q (q (w 0x16b40b681ff182a 0x2a439e43f98f26 0x18a4313821b082a 0x24c41e080530f32) (w 0xfe43c881870012 0x19741308279053e 0x5ac1d083a70d02 0x1ea43d285db16e2)) (q (w 0x16bc25586030c16 0xde442885ad034a 0x7242f885f90bee 0x32dc14443f98b0a) (w 0x822255c169030a 0x2a439e8c3b044a 0x5b425f89310782 0x7242fb83790b5a))) (q (q (w 0x18a2452c7910b0a 0x3094054873d044a 0x1e444528283182a 0xe9c349865d0956) (w 0x16bc2ed835b0742 0xde442885ad034a 0x7d40b487a50bf2 0xfe450d861f03f6)) (q (w 0x22962c281c90be2 0x17141af867b0701 0x72450d837910a2 0x17451f49218b0a) (w 0x24841418795097e 0x12ac22b847b0f3a 0x19ec2a68a530cb6 0x5a445285c506be)))))) (q (q (q (q (q (w 0xde42d688510c3e 0x7242fb8a1b0be2 0x3012255c3f90b0a 0x4143ae82d101b6) (w 0x16b460a8027003a 0x50a25fc79b0f26 0x61c004805300ba 0x1e7452d8779097e)) (q (w 0x196c3ca845508ae 0x9e413e829d053e 0x15345ea8a530d06 0x30cc1bd87a902d6) (w 0xfe43d584ab0b7e 0xde442885ad034a 0x7242f885f90bee 0x9fc52943f98b0a))) (q (q (w 0x694619837b02d6 0x17c41bc88510b5a 0x12ae1fc85850392 0x12fe1ad867b174d) (w 0x12fc51685c506bd 0x9fc32d816b0c16 0x21442d681a5018a 0x72450d85f106f2)) (q (w 0xfe625583f90b0a 0x273c0b486810c3d 0x1974529835f0b8a 0x17c450d84ab07f2) (w 0x21442d681a50392 0x1ea20e4c58506f2 0x12c425d83798d5e 0x12ae2be859a87f3)))) (q (q (q (w 0x176a25fc10f09f1 0x130c3b548a58742 0x12f441449218976 0x1d9a490c9210eea) (w 0x1d723b3c805099a 0x31414649cf899a 0x198a51fc2a10cae 0x1d9c4074a5b888a)) (q (w 0xebc41e47679242 0x2c9615082bc9243 0x2a25d5ca3f057d 0x12f44134c05874e) (w 0xcdc1aa4c4d8ee6 0x84a675c23719bf 0x2f41464cef80ae 0x1e6a678c2c1057a))) (q (q (w 0x73c4494cf381d2 0x33be67782169127 0x1e9a67ac3e900e1 0x11fc5a54cfb8392) (w 0x2d2e357890d0d56 0x33f60d481a5042d 0x18aa67fc5cd1219 0x9ec17a4d018466)) (q (w 0x12c4357876684f7 0x34160bd816a9a07 0x7344e24d078b0e 0x342e4ae862a9a13) (w 0x10445488d0d8a22 0x924127816a9a1f 0x98433282a89a23 0x4c417386c1018e))))) (q (q (q (q (w 0x1a2c1af40c7861a 0xd641ae84ec8263 0x1c460fa87109a27 0x14ba24fc49f17c9) (w 0x1094618452f8cfe 0x2f960768c88884b 0x2c52644c16519fd 0xc0494b1589a2)) (q (w 0xa1c63440918122 0x31a60f7861a8127 0x33fe192831f0d25 0x345652986930cb9) (w 0x284e42885851425 0x5aa0f3c1e710bd 0x15f42cb4d1799fa 0xac2d08bec9a33))) (q (q (w 0x347619983549a37 0x347e40084130eb1 0x348639d84130f01 0x84c67781ef03ad) (w 0x18761ac861c9a47 0xf12692c3690b31 0x140c74d2787b2 0x5dc47a4d29851a)) (q (w 0x841604d2b830a 0x187630e85d89a5b 0x2702697c1851979 0xb024e0c279050a) (w 0x2af42ed4d319a5e 0x55c39e4d338b4e 0x104420a8d358f3e 0x34e62a687349a6f)))) (q (q (q (w 0x74a69dc5570f39 0x34f62f885ef00be 0x169269fc48501a1 0x60c0044d418b16) (w 0x1d3420a87f49a87 0x351e04580089a8b 0xafa6a4c2770579 0x1ea26a5c6ab0542)) (q (w 0x286c30f4d4d8d56 0x31842d64d4f8be2 0x204c5bd880498c3 0xebc2f34d51904e) (w 0x354e0e68c4e8bcf 0x492597c611165d 0x70c1094d558176 0x356609c815a9aaf))) (q (q (w 0x356e216842902b5 0xbd26aec0890151 0x5a447c85b78b6e 0x3a415f4d5f863e) (w 0x358e2f486389ac3 0x2d026b2c6110da5 0xbca346c6110d1a 0x55c12c4d6783de)) (q (w 0x2d1c0d08ae69ad3 0x35b613a816a9ad7 0x1a426b7c2371689 0x10543fe4d7188f2) (w 0x199c41f4d738eaa 0x1bac3824d759086 0x1c1611e83548dd7 0x2fec17b805d0249))))))) (q (q (q (q (q (q (w 0x35e62d886a09aef 0x4ca6bdc0c30cc5 0x22026c04d00c6 0xcac17b406390da) (w 0x91c10a41339ada 0x4ce09982fa9afb 0x35fe124824f1ad9 0x360615f80bb05f5)) (q (w 0xa0c5738027057d 0x36166b682be9b07 0x1c4a6c3c02702fa 0x47c3bc4d8996ae) (w 0x36362618b7a9b17 0x324462a8b790d1d 0x161c1bf85aa96f3 0x141e2838d769b1f))) (q (q (w 0x193266ac68519a9 0x8c69646418c82 0xe841cf86ae9a5b 0xdce1b98404873f) (w 0x1a426c8c4e701e1 0x25326c9c28304ea 0x8626cac2fb00aa 0x36541794d978306)) (q (w 0x36660f88cee9b2b 0xbca6c0c2811b01 0x24c44344d9b8502 0x367e074875c9b3b) (w 0x36865bc81f518a9 0x368e6a781f50be1 0x24326d2c2250e79 0x153c3ce461d8c3a)))) (q (q (q (w 0x36a607582be9b4f 0x35b26d5c1850579 0x36b615f82c102fe 0x3c26d7c17f18c1) (w 0x1abc16081010946 0xd546b681a90342 0x369c3cf4db185ea 0x1b026d9c5290a3e)) (q (w 0x17c2532c4f714ca 0x1aba0acc159125a 0x2e562e6892d972a 0x1e626dac12114f5) (w 0x14a45754db786d2 0xc8c3bc83250f56 0x12ec2b24db98f3e 0x1b0a6dec79b1b77))) (q (q (w 0xbf46dc863d0bf2 0x1de419287ab0a52 0xc7c0b582510646 0x1b026dcc79f0642) (w 0x37063568dbf8cca 0x36f26e1c5650962 0x1e646e187a90ab2 0x1e7c29482fd1402)) (q (w 0xc8c3bc83250f56 0x1e8a6dccdb90f4a 0x371e3d38dc58392 0xada6e4c5c71259) (w 0xad26e5c2d101b6 0xca417a4dcd84d6 0x15542ab83829b9f 0x374e0bb82c09ba3))))) (q (q (q (q (w 0x1fca6eac1bf17f5 0x1eda6ebc5550ab2 0x18f26ecc7f702e2 0x18c43554ddb996a) (w 0x27fc58f83550d9e 0x29da58fc3550496 0xcdc07c4a778b5e 0x19e43554b1f963e)) (q (w 0x377e2be88149bbb 0x1d826f0c3250d9d 0x8526f1c7d11776 0x3796001802303ae) (w 0x20ca6f3c10f0ef1 0x18fa6f4c7c502e2 0x68410c4deb885a 0x165c332898c9bdb))) (q (q (w 0x1d324c6c6a10dfe 0x21ca6f7c7f51882 0x71c63a4df185b6 0x37ce0d7820498eb) (w 0xd326fac223069d 0xfa430f4df78596 0x65c14b81629bf3 0x32fc4278008832f)) (q (w 0xaf415f8027054a 0x16fc5a54dfb8542 0x112460c4dfd999e 0x2bbe3328aee9833) (w 0x20146ffc5291b85 0xda41d7882c9c03 0x1fa2701c3f507e6 0x20b239fc7b10e7e)))) (q (q (q (w 0x82443f87c102e2 0x381600382888f63 0x3302703c2830cbd 0x5e410b4e09830a) (w 0x383611182049c17 0x2962707c5210e1d 0x105c5704a598622 0x85c042888895c3)) (q (w 0x2d5c3984e1199de 0x2c4e58985668e63 0x384e11c823f02d5 0x385629285210e25) (w 0xa5e14b87310ce5 0x277a339c3c30bed 0x149470747318992 0x62407282c093bf))) (q (q (w 0x385e3218cf09c1f 0x320e33386711905 0x9ea70cc187142d 0x540ba427b822e) (w 0x169c67e8d3282eb 0xb3c16386e09c37 0xb3e0bb816a858f 0x226cac1cb1b29)) (q (w 0x2bc2284e1d822e 0x387e55e835e88a3 0x165a710c45706bd 0xca40b54e2382e2) (w 0x73c10a4e25865a 0x38a604582149c4f 0x1c4a715cc2518c1 0x14a43c142c7858e)))))) (q (q (q (q (q (w 0x38be0468bdc9c5b 0x1592718c183042d 0x1aaa56cc34d15b2 0x139c3564e338b7e) (w 0x33b60bd8cec9c6b 0xdec31e4e378b0a 0x333c0f7890c9c73 0x18141dc85f29c77)) (q (w 0x18141de85f29c7b 0x39061198c409c7f 0x390e3318a5308bd 0x14a4722c4130acd) (w 0x6840c84e478f06 0x392e0b682b89c93 0x2fd2726ca711315 0x5443a44e4f9986))) (q (q (w 0x394e20f81de9ca3 0x159272ac5290acd 0xa744674e578ece 0x1b4c54f8a929cb3) (w 0x17e456a4e5b8c22 0x397620b8d8895ab 0x2e8272fc02317d9 0x2bf43574ba18a32)) (q (w 0x183c731c5cd1cc3 0x251614e89449ccb 0x376a733c6790da1 0x107c2b34ddb953e) (w 0x39ae1118a8a9cd3 0x18f447e83e506bd 0x39be2fd86289cdb 0x1b02738c4c90ac1)))) (q (q (q (w 0x6d41724e738a2e 0x39de2c285f49ceb 0x101273cc0c50511 0x39ee0e980570b3a) (w 0x387a73ec6030c79 0x39b270fc5850cfe 0x16146304e6d88fa 0x3a060e185f29cff)) (q (w 0x133e376871b099d 0x1bb60f481f50be5 0x18f431f861315e9 0x1c6e2188b888c27) (w 0x33bc6564af58c26 0x2e260c28c11057a 0x289a656c24d02c1 0x297a741ccbd0542))) (q (q (w 0x197c15f84fd08ee 0x32ba52fc2790d02 0x15f43284caf99de 0x3a1e54f8cb49d0b) (w 0x2d22744c0e10011 0x2d2642e8ddd0746 0x377473383a31525 0xe8c3564e8b90ba)) (q (w 0x2c1658286870bae 0x387a746c16d0b31 0x10dc31f4e1f8c12 0x1a1c6484e8f8b82) (w 0x171427486ae9d23 0x343c2588b9e9d27 0x173c1af4d0f8822 0x2cc61428b309d2b))))) (q (q (q (q (w 0x33c274bc3af12ad 0x5b46784e9982ee 0x2d2e5a586389d37 0x3a762df8245140d) (w 0x1b5a621cc430fdd 0x1c0c13946d78892 0x1c0e28b87aa84e7 0x145c40e4e9f8f3a)) (q (w 0x740824ea1908a 0x3a964f787aa9d47 0x33d40a14ea78f3a 0xb24113816299eb) (w 0x3aa61a6834f058a 0x193a755c2211265 0x27bc3ce4ead8892 0x155c23787989d5f))) (q (q (w 0x60c6574eb19d5e 0x3ac675887aa9d67 0x3ac2566c1cb1599 0x1e9a758c73d116a) (w 0x7b40a14eb58cbe 0x1ffa099c32b0266 0x15942b384bb0826 0x3ae625d89ee9d6f)) (q (w 0xd126f5c5c31bd5 0x3aee17a82fb03d6 0x3af625d89e70ef1 0x7e475fc1ef05ed) (w 0x1ea475e87aa9d83 0x3ac4761c1451d7b 0x3b1604682169d63 0x26ba758ceb10f3d)))) (q (q (q (w 0x1f0a4d7c7e3117a 0x1e42763c16b0b9a 0x1d40b68201042e 0x155c3a54ec98436) (w 0x3b362e6863e9d97 0x3272767c4610a1d 0xd842024c9d811a 0xb2411683509da3)) (q (w 0x3aa652c8ea89da7 0x106476987130e1e 0x27bc2b384b90966 0x277c7544ed58a2e) (w 0x15a42b384b91c2a 0x3b4c2ab87990826 0x3aa639e8ed50f3a 0xc7276ac793028a))) (q (q (w 0x3b543d5431d8dd6 0x3b56045894e8dd7 0xb040d281331ad9 0x1ab435581010206) (w 0x23c4099816a9daf 0x3b6602881428267 0x112427b4edb85ee 0x145c76fc7a71dbb)) (q (w 0x47c004879d1b06 0x3b8647d81070236 0x171c3d0858902b1 0xbf419582ed02d6) (w 0x1abc09980091db6 0x19946c98b93019a 0x98414182751dae 0x694357413391f6)))))))) (q (q (q (q (q (q (q (w 0xc9c195810102d6 0x4cc17a82bf057a 0x1eac75886eb1dc2 0x41433d88ee8267) (w 0x18342f941598d5a 0x1bae18b87808c1b 0x24a276bc3171b85 0x17345a5492986d2)) (q (w 0x1de418b8dfe9dc3 0x4cc75887ab1bff 0x195c32c83808267 0x1aac3328b989d63) (w 0x3b5e76b87789733 0x3b8e1af85d10d5d 0x333a772c5290ef1 0x159a773c1f903e2))) (q (q (w 0x12e424b4ee991fe 0x3b946e14eeb86c6 0x3bbe1268af49ddb 0x1e5a778c1c70c19) (w 0x23410c41338266 0x1254577864e9de7 0x4cc3cf4ef58892 0x17cc20f8ce48267)) (q (w 0x7a40fa87a51aee 0x6a4150816b149e 0x12c41fc86ad0b5e 0x33966dc856506aa) (w 0x3bde2ab8e450f31 0x1eac772873d19ca 0x1d5a672c151028e 0x3ade75b85650976)))) (q (q (q (w 0x3be63c68d2116d9 0x14a44228d1f16d9 0x3af275bceb71df2 0x3b82672c14719ca) (w 0xe9c01f4ebd84a2 0x2d40d481051dc3 0x12c41fc80050176 0x1cf477b8eaf024a)) (q (w 0xbd4179835500b6 0x51c3d58db91dca 0x1d4a672cce502a2 0x259e4b387470822) (w 0x3bde5a281e91325 0xb0265fccbf02d5 0x39a43d24ef9834a 0x4ce67281329df7))) (q (q (w 0x159420f84bb1081 0x4cc3cf4efd8ace 0x3bfe2e385aa8267 0x3aa63cb8ea90f55) (w 0x144475481451dad 0x1e4c3cb87ab0266 0x36ee6dd87a89d53 0x3aa609985111d52)) (q (w 0x3c060a0813905e9 0x2bc2781c4831b25 0x4cc7548f030a22 0x3aa609985111b76) (w 0x3c040af8dff1d85 0x4cc3d587971d52 0x13b2099c79f19ca 0x1aac23e8ce58746))))) (q (q (q (q (w 0x8e410a4dff8d5a 0x3012761c1bf1d53 0x20410a4c05873e 0x24745d8875e9e0b) (w 0x24744bc87629763 0x25e606d875c923b 0x193a783c1c71865 0x5dc10b4f09891a)) (q (w 0x399c1454f0b847e 0xcbc08b81391616 0x3c3e75687549e1b 0xa2a788caeb0151) (w 0x4cc5c280c110ba 0x50c30480709e27 0x7bc00380c903aa 0x1c673386d30516))) (q (q (w 0x225c33c8ef50f4d 0x3bd62e883f88193 0x5ac0f48b2f1df5 0x144439e8a931dea) (w 0xcbc0a282f700e2 0x41277ac4b1170a 0x1a1414588ef017a 0x2e1401c86ad10ba)) (q (w 0x32478487a69df7 0x225c33286790f3a 0x9842ab82f702d6 0x3bd67868ef48193) (w 0x5ac1968f130191 0x2e1477a815f1df6 0x2452064c4b10266 0x1e9c33c8ddd0b3a)))) (q (q (q (w 0x10141b0879d16fa 0x20c57e8423070e 0x35dc27484e30006 0x3c34789812502be) (w 0x155c17882ef0182 0x19e439a40838266 0x245654980708847 0x3bd65c28efb02d5)) (q (w 0xbdc5c289e100e1 0x2c2c48a4efb865e 0xbdc77d84e91526 0x1de248ac32f028a) (w 0x245477dc79d13ae 0x32409985570106 0x17441af40838f3e 0x182457e8ee28193))) (q (q (w 0x7bc34281d502d6 0x231c58586d30da2 0x24561978f0105e6 0x17ba771c0390209) (w 0x19e476f4f09969a 0x2d4771816b112e 0x231c08381250176 0x1e745c282f505e6)) (q (w 0x3c4e6fa87a49dbf 0x3c5617e832d01f2 0x1e743bc85191dbe 0x1e5c25887910aae) (w 0x3bec3cf4edf8f3e 0x57c76f85571df7 0x20e0998083122a 0x24563ce8ead0f4d)))))) (q (q (q (q (q (w 0x199414182610aae 0x3b7e04184b10d5a 0x3c3e2b4841f1e1d 0x245635686651229) (w 0x183c3328f0f0f49 0x2bf454986d30da2 0x1e7c3ce891509d2 0x155c13082831dbe)) (q (w 0x514099832f0106 0x292446380089dbf 0x4cc1978edf1e1f 0x17ca76fc08311f6) (w 0x184431e4f179aee 0x146451189149e33 0xa0c3cf879d0ef2 0x3b7c041855704c2))) (q (q (w 0x288e57488c6922b 0x2e1435781a50012 0xafc15e8a490202 0x4cc04188fb122a) (w 0xd7c30786d28107 0x1abc34285cb1526 0x292400449158d5a 0x1564041879a95d3)) (q (w 0x1ea4755873c8107 0x514755c7970f26 0x275a76fc7910106 0x1ea478dc7790976) (w 0x155c3ce8edf1e3b 0x251c3274edf8106 0x11242b289478a22 0x1ea43ce87a70976)))) (q (q (q (w 0x3c6c3ce4f1f865e 0xa0c78f8f1b8f52 0x20c2ab82611dbe 0x21f441f4f1f8266) (w 0xcb46b34f218eaa 0x3c8443d8b7a9acf 0x17a472187a90976 0x45c0f781d50c06)) (q (w 0xbd417988c70da6 0x21ee0a28f01065e 0x3c861948dfb0d9d 0x1b3c791c6650d45) (w 0x34ec43d8f1c9e4b 0x155c2ac8f1f1dbe 0x20e3cf81330106 0x1e6a43dc31715b1))) (q (q (w 0xbd2041c5590106 0x47c585807180e2 0x57c5e58537065e 0x17e460d86aa95b3) (w 0x140417b4c1b8cf2 0x3b7e19681ef166e 0x2c3260dc2231835 0x2fea586c16903de)) (q (w 0x1a1c145800703aa 0x143a78fcb0d1922 0x186c14583dd018a 0xcb419482ef0d96) (w 0xda425546cb9e3e 0x14cc57e8ef49e3f 0x3c9e6478a1f065a 0x7a40f6803b1e21))))) (q (q (q (q (w 0x1b4c17b85111166 0x16dc1794f29865a 0x1b4c28082f48b6f 0x173412986389e57) (w 0x2b761968adc9e5b 0x3b7c07c8c1b0f49 0xcb45864edf8cf2 0x2bf430486ca9e5f)) (q (w 0x3b7c7978ef501f2 0x2ad43d246cb828a 0x3e4797c4b11dbf 0x48404a8f291dea) (w 0x3c9c1458005000e 0x1e440a286cb150a 0x88c50241218f32 0x359c07c87a50d97))) (q (q (w 0x16bc1fc4a058bf2 0x281478a8f2a9e4f 0x1e7c3cb87990242 0x1224041855b15b2) (w 0x3afa090c7910266 0x259c2b34a05865a 0x1a1474386129d7f 0x281417b8b4103d2)) (q (w 0x20c2ad4e87865a 0xcb46b24f158912 0x39967328f2c9e53 0x3a1e74385011e51) (w 0x1d02798c4e91165 0x884799c757059a 0x11ba79ac34f069a 0x17ac0ea4f378976)))) (q (q (q (w 0x1c1c502850f00be 0x47c36882f50da6 0x3ce65e58537065e 0x1e9279dc2cd0699) (w 0x3cfe1668f3d90e6 0x15927a0c7a90f26 0x3d0e35189499292 0x1b427a2c5cf0c7d)) (q (w 0x3c8e25d85011e46 0x1c1e36887070a1d 0xbdc0ea805f13c2 0x16dc25d82cd1e46) (w 0x388432d4f238f26 0x38862e785c30b0e 0x3c8c17e8f3b0f25 0x3d0430886030f52))) (q (q (w 0xbf479d4f238f22 0x1e4c25d82cd1e4a 0x1e7c3cb8f230f52 0x48609981211e2a) (w 0x143c02f85eb1561 0x1b4473386d312b2 0x2f2c29b832f023e 0x2ac62fc8c1c92b3)) (q (w 0x5f400481230a1d 0x18541ee827502d6 0xafc16088b308c2 0x40427484e315fa) (w 0x12241118c1b1562 0x35b42db446191f6 0x1fec7328e870c06 0x343a230c79108c2))))))) (q (q (q (q (q (q (w 0x5aa558c7a50446 0x18442db82751cca 0x1e442308ab10c06 0x40445d82c088c3) (w 0xca436386ad0d56 0x2902230c461065a 0x4146b680e5038a 0xd7c357803b0ba2)) (q (w 0x120c17b80d315fa 0x1b3c79585010a66 0x122447d89590da6 0xf0c2f94533950a) (w 0x2ac6796816a9177 0xbf41968df50f4a 0x1e442308a850a66 0x25640af879f0f2e))) (q (q (w 0x12242ad812111f6 0x3152230c0830266 0xbd40b58283140a 0xcc69680a88a67) (w 0x1a3c1ad843b0012 0x7ec30a81f510e2 0x23ec0b481ef1e52 0x2221dc6d30da2)) (q (w 0x225e5c2c11b0e 0x48c21d8bcb01ca 0x2221dc8fb0a02 0x306e5bc8bcb83a2) (w 0x15c45984370151 0x17c383825300a2 0x23c460d860303aa 0x31542998a050072)))) (q (q (q (w 0xbdc17a828304ea 0x2ba221dc8fb0876 0x2a2299c12305de 0x684028805716ea) (w 0x1ffc0b580090976 0x5fc4f287a08e0f 0x1c1c3d4816b0976 0xafc17d80d501fe)) (q (w 0x23ec1418ae71b06 0x1e8478f87a28e0f 0x30042fb4a058f4e 0x23c40bf8589140a) (w 0x23ec160816d02d6 0x2ba61768329065a 0x1e8460dc4bb13c9 0x12242c58daf0f52))) (q (q (w 0x22ec3018f1298ab 0x3940b58c550012 0xbb43cc8ae901aa 0x4cc194832d05fa) (w 0x5fc5024ae991f6 0x1e64004816b03a2 0xaf452482fb02da 0xca4299870715d2)) (q (w 0x4cc3c8843b065a 0x57c041879711f6 0x3c5409984611e72 0x2de2090c79f0242) (w 0x1cca21dc2f703a2 0x1eac3ce87a30a2e 0xbcc0e3879f0f32 0x111423c86910cae))))) (q (q (q (q (w 0xe9c01f801f095e 0x226c0b28169020a 0x1ca42ad84df0d5a 0x46c08b81350ab6) (w 0x11860af811f0656 0xec0518af50bad 0x2fec14581590cf6 0x5140b2816905e6)) (q (w 0x30141c241598d5a 0x145258095095e 0x16c0f481ed024a 0x226c26f814502b2) (w 0x1fec1118c1c82b3 0x28043d245338fba 0x16fc394c7990e0f 0x34a0acc89b02b2))) (q (q (w 0xd6c01d8105016a 0x2d424280d2940b 0x1fec2fd85329497 0x14ce38388010ff2) (w 0x7e408280a50c7a 0x292c3c8815903e2 0x5a40a284df0d5a 0x19ec777853282b3)) (q (w 0x1ab40b487910516 0x231c0f88f108a67 0x49403280550a66 0x5140ac80e301fe) (w 0xc5c739406589be 0x375c40087dd0f02 0xa2c32a85f681ff 0x5661798bfb1aee)))) (q (q (q (w 0x18f42eb859d095d 0x281408280a50146 0x38c0a2816502d2 0x1742f881250186) (w 0x71c0ac890103f2 0x5660b481451496 0x1ab40ac80650f3d 0x156c47f84df1136)) (q (w 0x336c0418461028a 0x145c40c40658242 0x1cfc10341599086 0x145c3a5428b8f22) (w 0x291425744618eb2 0xd74348865715a2 0x172c31e8407087a 0x6bc61d87990516))) (q (q (w 0xa2e2ad84df0f22 0x1ab2348c221040d 0x156c26f889b0516 0x1f7c34887488517) (w 0x7140f7828b0aaa 0xbdc17a81af03d2 0x484041832b1876 0x57c03281690f22)) (q (w 0x1a4624288ee8517 0x41451980e30a65 0x18f466480a50862 0x3fc383824d0b7e) (w 0x1ab434886651136 0x23fc3cf814509be 0x3b0466d81450ab6 0x19414581451d76)))))) (q (q (q (q (q (w 0x1960b481210106 0xa2e3c583171085 0x1eaa299c0550249 0x391439e478b9dae) (w 0x3a7c522c799140b 0x48466d80831497 0x199407f4ae98f3e 0x27aa07fc4df0d5a)) (q (w 0x49400280e30186 0x2bd450c816a95eb 0x17342e585bf197e 0x137c44d86ad0e0e) (w 0x3fe2ad88ff01fe 0x1e0c40883171c01 0x1e7c07f85550fbe 0x20c0328ae9028a))) (q (q (w 0x21ec3bc40658242 0x1e5c07fc7ab0f52 0x1c1e3cd855511fe 0x1c1c41589af0f0d) (w 0x4840328eab028a 0x2b642ad40658f22 0xc72383c0650106 0x1c417b431d83ba)) (q (w 0x32444d4071865e 0x359c2db816b0c12 0x1b4c34280711e1a 0x1e6450285110da2) (w 0x137c5c2815f065e 0x1c603280830e0e 0xc72383ce450e89 0xd3c10382d905aa)))) (q (q (q (w 0x3aac3c8431d9212 0x359a038c79f00e2 0x2d47714787961a 0xbd4092816b01c6) (w 0x2e142aa8ef5118e 0x1e1c36940b589be 0x137c42e8a010a22 0x18f421885488f0f)) (q (w 0x2d04308824d0d0a 0x1e1c3d244319e52 0x2d62aa80b50862 0x1e94218cdf50f2d) (w 0x5ac44d85cd0f0f 0x1e6405a82fd065a 0x5143cd84df170a 0x148c38940b58f3e))) (q (q (w 0xc3c37045238a4e 0x1324204834d0e26 0x159c10e821f098a 0xb3428c89331e86) (w 0x1e4c3d4879d0ef2 0xc3e3cb87910aaa 0x21ee3c98f3b0f51 0x2b6617e89af8f2e)) (q (w 0x1e6c3cc879f061e 0x1940388145016a 0x19609080830f22 0x2c540668ea3031d) (w 0x3a416081a509be 0x1ab46c980719136 0x1e6c6b084df02be 0x156a05ac0650242))))) (q (q (q (q (w 0x33647d815f12b2 0x22342d089150bad 0x1c41978463095e 0x57c14182c1034a) (w 0x358426f80e91136 0x20c05a80cd0aaa 0x1e6a038c06511f6 0x118c25740b58242)) (q (w 0xcc0c78b150b42 0xb040d28691020a 0x3a444d82830d5a 0x2d42aa8d6109be) (w 0x19447d8071028a 0x1e7c2aa8a4a80e3 0x1cf4110831c819b 0x1acc0948c3b05be))) (q (q (w 0x1c406687a90f22 0x1e5c04180b502be 0x23fc07f879e819b 0xa0c6b040ff8aaa) (w 0x94c47982c08243 0x5a4196868c861f 0x10443d2830f1b0a 0x14640908567080e)) (q (w 0x1e643cf879d0ef2 0x1554038808301fe 0x51403280b501d2 0x1e9a032c797019a) (w 0xc410440718cf2 0x15a417f8ed3040e 0x1eaa018c221069e 0x3e2041c8e31dda)))) (q (q (q (w 0x88c3d280b5965e 0x12ec75740cd8436 0x3fe2ab87a90f56 0xb9a090c0650f29) (w 0xc76503830f84c2 0x1eac74f83051b85 0xbf456a48f38aae 0x107c1a78d010ace)) (q (w 0x1b4c2128a92922b 0x1e9407c833d0c22 0x10960af873d122a 0x25660a282950ef1) (w 0x109647980cd084a 0xa64479ca8b0f55 0x292c0a280829497 0x292e19e8d648107))) (q (q (w 0x14dc48a87a501f2 0x156c0af873d019a 0x1e4409084250106 0x3e41268b2e819b) (w 0xc0c6fa87a5084b 0x20c06681450ef2 0x20e3cf87910242 0x58a066c1a904ad)) (q (w 0x1c3c16a82d90602 0x88420e8909069e 0x144c3bc81450e7a 0x15a42b283d30a32) (w 0x1e743d487950976 0x1943cd87910aae 0x3cdc39e41218106 0x20c09087990f52)))))))))) (q (q (q (w 0x1943ca89590f36 0x148c5bb834c84af 0x12ec2b48565081a 0x5143bc87a90606) (w 0x874110821f0e7a 0x4843cc879504ae 0x20c032879b0f22 0x68431c40838f3e)) (q (w 0x40438b86ae8243 0x95e15f82bd1492 0x17cc73e8a9f1811 0x20c3cb45238c06) (w 0x8240b682c08107 0x24562d083848e2f 0xc620980f50061 0x12bc002888d1229))) (q (q (w 0x21740d28a3f051a 0xb0444d86ad1ac2 0x2e14018879301d2 0x1e6454587ab09be) (w 0x1e543c882210ab2 0x3a411087168063 0xc43d489330f26 0x1e7c39e8c3b0442)) (w 0x20c03287910ab2 0x63 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(8,15089796983700009967634),(11,98531217830747915955060808),(24,8265006131818114711617),(36,262470492258855283224249696326),(38,3394538712521905414155),(49,824254949345083530),(50,1008911882198040729),(54,9334975834338937225364),(56,139104933027954),(65,1008923977161490585),(72,113261375783055),(73,1099011912359174291),(77,1080987069898670224),(90,139104932995248),(99,56826191806242788984725530),(100,1121524414548639913),(102,8597047526795563597968),(124,139104932995244),(127,1135043459431538775),(140,120407060603014),(144,1085497268139008167),(152,1139545409590984885),(153,1135030263950286935),(172,9298239996914467348573),(177,222104838832168),(183,31131758528153741401669642),(185,8744765618765524795548),(186,10847144907794660253719),(203,1819518574713471015),(204,108807751488354105707528262),(221,17531121683048928624328710),(228,16309379303),(239,68725987041360),(241,1866202061346350925282251137851418),(243,32946327979816186408239144),(299,9187564016834813739161),(301,1080969475564880016),(302,16711876713),(303,8855301946026721869968),(308,17833685210871661313736710),(312,34456378341592113233592338),(313,34456525915544701164929030),(317,846779546430840979),(325,9298239962829606625341),(330,35738087718941),(331,297140974715081595626671513649),(332,79169199677487),(355,36573105438660073663946796),(359,824257699600760999),(369,34760565358550211042435099),(391,98410317701146),(398,69519986919890853407711258),(427,220457719136328),(439,76473708765686172778922184),(441,7674777890850203615367),(444,15571026040),(445,8892398125847945208020),(448,9187577560622870315190),(451,69520909405732027682111622),(458,138553499271248),(463,16711819465),(473,32039633624114613744893962),(474,58830449516621),(490,76171477229706174433812534),(508,127549859110999),(511,1761370),(529,76473745663672971553325268),(530,139104932995217),(531,116562259992721),(536,105560700059695),(537,139104395862189),(541,42041866003515191594967011814043500683),(543,698116772222091343),(544,8265100726655300206736),(545,1080987070167130256),(551,102158511920029105136517204),(552,34457559077345613054541851),(553,102158438020457321854566470),(560,9298140877039728304144),(567,53332220174353),(569,119311441518758),(591,119861331779735),(597,517972787932479526),(602,1824024375511933004),(607,414381198463688733),(615,36271058496239748084465688),(620,103915929870504),(643,66800641758581733673107611),(657,626470506330012834728263368848),(663,1139544312226996437),(664,121510733349021),(665,981870491076804751),(666,9298240006267967611082),(677,1135030266232520860),(678,133605831188693),(693,544988887400448025),(730,36573880323514957748928556),(731,8633923006042299809964),(734,16712106209),(753,73753441096000287909757084),(755,481939042305957930),(762,9335174031210683580598),(767,37783101318056363772248104),(768,33853944816845430664527916),(774,1058458625931321514),(777,9187564032779745624237),(782,5111781311226231937892171847663784),(786,4464621025927824416824),(793,119853948723275),(797,60150922525369571753476231),(800,8929278100439850442802),(825,1058470171944239243),(838,76473708765689468830515373),(840,134702188167317),(856,481935743771074586),(869,4169450602749730758703),(874,213856219643910),(875,4612231017210325950514),(876,213308745809960),(877,34456525915544702910005266),(878,222652312666118),(879,224851335921670),(880,224853617901608),(881,138553499246672),(883,33851841631294956146851856),(884,32038452888361113923944458),(885,7600761188634916823101),(886,129206173704365),(887,3187043),(888,846779546028261515),(889,3186983),(890,8560329705972183711912),(891,1139516821147066461),(892,3350827),(893,139104932790485),(895,544971292731129894),(896,213310893555784),(897,138544975421531),(898,106115489980585),(899,7084198295983297781824),(900,3099395317538511470598),(901,3187015),(902,218258695880776),(903,222656742391880),(904,130307833077937),(905,224306009833544),(906,65894353330339971014918343),(907,824241198402494478),(908,3187027),(909,132505379938449),(911,623996742093032377856596476104),(912,562999985160208413),(916,131955220553820),(917,1035923583082487945),(920,66526963687497),(921,481935743771099215),(922,9003105606939157643476),(923,1085489020191482032),(927,8855301942176215605295),(947,1117015867252736089),(963,131954280726575),(965,9298280495225246548033),(967,1134992874514653275),(982,508960089509019718),(984,70730646769417284110114830),(988,9150593984536427307062),(1048,8929260079443331440723),(1059,14832836817),(1060,9150621011627119288416),(1061,9150621011629736509529),(1062,9150666047626010296409),(1063,846779546229465235),(1064,1094503917638443206),(1065,119311441690777),(1066,544999334170386520),(1067,8855473062466563088465),(1068,79172421296209),(1069,131951059804241),(1070,139104933011672),(1071,3099395317540793450536),(1072,1094475326778589318),(1073,9150666051479267770566),(1074,119311240405195),(1075,71334740879533037279838348),(1076,1058448728514674830),(1077,100617059221639),(1078,100617059246215),(1079,76473524293741835720483018),(1080,1094478076094898346),(1081,62126769504303),(1082,8855419025868775497821),(1083,8855139778499468304443),(1084,129204092354606),(1085,136351656190012),(1086,62128917250065),(1087,481917598943272974),(1088,837728357784608782),(1089,837765195383570446),(1090,4464621021529240969264),(1091,4464621025927287545904),(1092,1094477525801844870),(1093,562985691509096496),(1095,8892366588004559020166),(1096,574470071142725062103885766746),(1097,1062978716488294539),(1098,1085496714558021771),(1099,139104596893867),(1100,1139543212648366288),(1101,136904768675993),(1102,1139547611231568050),(1103,1139543212648317130),(1104,851266649557827642),(1105,1121530463808848073),(1106,1117024664621293736),(1107,103914385932352),(1108,102814874558598),(1109,139103322218696),(1110,1040432131049119914),(1111,792729753295634571),(1112,1040432131183337622),(1113,139103053766856),(1114,136345952133207),(1115,136354474958935),(1116,136905573982361),(1117,1062978719373934731),(1118,9150593972441799458873),(1119,869293696008708268),(1120,106114953126063),(1121,106115422896301),(1122,1121529912374952103),(1123,103366643826827),(1124,15033139280),(1125,1058448728581857446),(1126,1062978718233223343),(1127,132504104698031),(1128,1139547611231699122),(1129,1094504467595583658),(1130,1139547611231748312),(1131,1139543210634641553),(1132,1085494517078286505),(1133,103916131229862),(1134,8523265060698026549423),(1135,1044962120432017583),(1136,1040432130981970062),(1137,1134992872366907451),(1138,68723839205405),(1139,544997684231585830),(1140,128650578813027),(1141,133056611278947),(1142,8634085096041432768608),(1143,116560246309013),(1144,100616656593031),(1145,138542827659312),(1146,9150670557827942449320),(1147,869295345141883022),(1148,869297544702107818),(1149,102816619372691),(1150,132505715417264),(1151,1135030266030686301),(1152,129206173802669),(1153,1135039063399211180),(1154,481918149437284378),(1155,4612167936026263920666),(1156,35737886384145),(1157,1135037413930442924),(1158,9298244509318241452204),(1159,98967926169768),(1160,8633918497494601515146),(1161,136355885326525),(1163,544999333096259609),(1164,138555109056627),(1165,1053944579265749130),(1166,1116998270905163831),(1167,76169447916702588443394204),(1168,9298212923638247186507),(1169,132505379938511),(1170,563016481593065532),(1171,544999333096251417),(1172,3800470679781707800623),(1173,129207784136843),(1174,1135044011537268916),(1175,72846488503903778604712080),(1176,129207784038539),(1177,66524816007216),(1178,544997684231733304),(1179,1139543212648317098),(1180,9039913523944877555868),(1181,9335043359741414219832),(1182,508963939007463441),(1183,1139544862318485724),(1184,105561236906039),(1185,517967838720778295),(1186,139102986346675),(1187,9334899241255139164210),(1188,1139514067670278232),(1189,139104060407989),(1190,103915594293390),(1191,96218677321870),(1192,1085496717980852429),(1193,1139544860908855477),(1194,517946946456313882),(1195,486447588594638895),(1197,15033139288),(1198,139102986403949),(1199,139102985756733),(1200,977391631870533798),(1201,1085497268072218825),(1202,463901551636135983),(1203,1080977169931051089),(1204,186372858675272),(1205,15101075480),(1206,9298248997517256466510),(1207,1139544860908855483),(1208,130304007086160),(1209,905332938320978086),(1210,4464621029226292117529),(1211,563012083009683516),(1212,83568722632727),(1213,563012083009585200),(1214,7084252354570109820987),(1215,121510599155912),(1216,9150670557827942711496),(1217,136904298930380),(1218,121510196502728),(1219,544999332425170969),(1220,1058442130840731787),(1221,132506252378321),(1222,601675432936124829964601581606),(1223,1094477526070509718),(1224,1094477526070542490),(1225,869297544030929050),(1226,139104060383445),(1227,954875282531164297),(1228,977398780709625990),(1229,53332488675353),(1230,1121530462063894697),(1231,118209782145162),(1232,1094498968359362743),(1233,100617461874835),(1234,563016481593032760),(1235,27506161805062804009533446),(1236,127007620407462),(1237,1099011915513651410),(1238,130304812941480),(1239,136352328237116),(1240,981878737481195666),(1241,9298244509318241820880),(1242,1085497268072095913),(1243,563012083009732682),(1244,1121528813870252208),(1245,132502963167313),(1246,132505110650929),(1247,8892267458776856535065),(1248,73448995856160252103032966),(1249,8892375597952793968813),(1250,134702725243050),(1251,4464621029226963206169),(1252,563003285842771994),(1253,1099011914909311159),(1254,508966138433773641),(1255,83571004678233),(1256,1085497818096238760),(1257,14563418192),(1258,508966138500882511),(1259,53332421574685),(1260,8966176068551893532811),(1261,623993417178057513059625566343),(1262,1085494518957400233),(1263,1824026575072108616),(1264,14831853656),(1265,1035925232752582790),(1266,463919145969901590),(1267,68725987016733),(1268,8670987639222433071242),(1269,569517707998579937309006938246),(1270,436896997308817433),(1271,68725987041368),(1272,68723839295544),(1273,396364600662482969),(1274,544997684231815238),(1275,8966176068551625236614),(1276,837765199746654355),(1277,563009333223710749),(1278,65893393987040003142942866),(1279,132504104698025),(1280,62128917282895),(1281,13356163207),(1282,79171347513423),(1283,1035928531555958952),(1284,307045703955143722258691358792),(1285,116010759110803),(1286,136904701575337),(1287,1121523315976364201),(1288,1121529913046130869),(1289,73450914556265487358607560),(1290,8560329705974331457736),(1291,1040455772629418119),(1292,134702725243034),(1293,129207784546474),(1294,1121530463808970968),(1295,1139547611231781084),(1296,972895731106103367),(1297,9334894773395344654475),(1298,1080992019110232231),(1299,76171514204273412018700455),(1300,1121529911972389045),(1301,73753440677124285508771914),(1302,9298276039463033012434),(1303,14831853648),(1304,132506990682288),(1305,8707921672962785788108),(1306,626471413208890032881827225804),(1307,1139544312227045589),(1308,132503232192657),(1309,972895731105456151),(1310,1139544861982859464),(1311,134704335896755),(1312,98416425255046),(1313,1121528814205984976),(1314,113259362132060),(1315,35737819283481),(1316,12282380423),(1317,1139543211641249949),(1318,1085473625149415596),(1319,132504104632497),(1320,76473708761179823231574216),(1321,133605831123122),(1322,9298244509318241714380),(1323,9335151511563212128460),(1324,1842040971433844776),(1325,133605830836307),(1326,9187573055923462799573),(1327,9335146997516881813685),(1328,76171477315273469722001586),(1329,1085497266527543352),(1330,73448811145479500027363354),(1331,76171514199766513923891408),(1332,11878801468),(1333,75264524642039040540418108),(1334,1139540462862344379),(1335,100617260769449),(1336,9187573055923462873301),(1337,98414076256338),(1338,1139544860908806301),(1339,16711065705),(1340,76171292834334579537576138),(1341,792729753094414482),(1342,544999332492271641),(1343,225331384385924658206408327174),(1344,134697892724818),(1345,563012083009781840),(1346,1139547610761617589),(1347,75264524642109967228846280),(1348,16711876725),(1349,68723839295536),(1350,468430992672743503),(1351,1139543212648267957),(1352,508960090381549647),(1353,139103053611165),(1354,1139540462862213293),(1355,544999334170198057),(1356,1085494518957662409),(1357,1121523315976626377),(1358,132506990485703),(1359,132506990485680),(1360,1085495067505336465),(1361,76171477315286115515269330),(1362,396364601266618375),(1363,1094504467595583690),(1364,1139544311555875029),(1365,1139544311555596466),(1366,127005875314838),(1367,51132592922694),(1368,9187564045972006076561),(1369,15033106512),(1370,62128917250127),(1371,1085496717980950733),(1372,8670960626972128403595),(1373,65289816484907333759189128),(1374,127008761258150),(1375,1139516821147566234),(1376,132506990739537),(1377,73450951463264434129682638),(1378,9335147005764091478195),(1379,1139543212648243404),(1380,1139544311555645621),(1381,5132051339918259620950751416254652),(1382,846779546028187787),(1383,1058449279075721355),(1384,118207768879242),(1385,4612231016109069262889),(1387,4243215057748501389391),(1388,136352328294582),(1389,76171182131347189529133243),(1390,1139539910891774106),(1391,1058452027854921882),(1392,563012082808397901),(1393,9298244509318174605513),(1394,9335169527061703000269),(1395,133603213631654),(1397,14026547292),(1398,1139544862318362829),(1399,16711065689),(1400,136905573015644),(1401,139101174472872),(1403,136903762043084),(1404,1121523315976511686),(1405,8560329705974532849870),(1406,136903761952921),(1407,136905372664009),(1408,8892389116998885998797),(1409,1139541013624946888),(1410,9335174029561080225960),(1411,1139539913106481325),(1412,1139544860908806325),(1413,1139547609687875765),(1415,8929070911221921120426),(1416,9335061413179365482648),(1417,4612194978517769224241),(1419,1121523315305250988),(1420,1139540462862180509),(1421,1139539913106366621),(1422,136905372663977),(1423,139104932995265),(1424,623997044361407791259610415304),(1425,9335137998015416770772),(1426,134702456807590),(1427,132506721845329),(1428,977398780709626007),(1429,1044962122311344343),(1430,136905506881717),(1431,139104395591853),(1432,1094498968963309715),(1433,9335174031210750632136),(1434,616566985867709923647262564411),(1435,139104597278893),(1436,1094478076094898330),(1437,4612194984016132972623),(1438,1121529911972421813),(1439,68727597441077),(1440,1139544862318100653),(1441,76473745663681218024734920),(1442,106115422879917),(1443,8966153550553756844200),(1444,9335174031211019157681),(1445,9298280541963551113388),(1446,1058462474557808840),(1447,134704336044232),(1448,1139544861915447469),(1449,1085496716772614289),(1450,8265136760399987286172),(1451,1842034374364004401),(1452,1139516821147631786),(1453,9187577560622870315189),(1454,36272091640008665385730100),(1455,127006881923177),(1456,309521281802277595749064212552),(1457,1121529913046376658),(1458,1121529913046393045),(1459,73450914358082912149282950),(1460,1099011913835520147),(1461,1094478076094660755),(1462,66526963753040),(1463,1044962121035997319),(1464,9150666051479267909830),(1465,1139543212782157992),(1466,14026547288),(1468,626472622208523650349258932396),(1469,517963990832963606),(1470,517963990832963654),(1471,544997684231667760),(1472,8965964399367460831366),(1473,12281339943),(1474,139104932790453),(1475,1139547609687883957),(1476,127005875372207),(1477,1139544861915709645),(1478,1139544311153000629),(1479,76473745654662473696542925),(1480,1139544858761240749),(1481,1135041812513890484),(1482,9298280542513910939817),(1483,136904768463029),(1484,9187523452546893447197),(1485,94015492808802),(1486,37783396502006285545832488),(1487,1121515062055010352),(1488,436899197137412125),(1489,128100688592944),(1490,74055672631994578025996458),(1491,74962367014719950362837190),(1492,614085966415816481548637372512),(1493,1103497919666249878),(1494,68613440138143526198296711),(1495,846779546028163211),(1496,1116992773347090489),(1497,1058448728716075162),(1498,563016480385097753),(1499,1094503917571096746),(1500,9150404769024406110233),(1501,66526963793945),(1502,66524816048153),(1503,68725651284021),(1504,1747432393037717551),(1505,123709890822301),(1506,35738087759897),(1507,1819489987075645487),(1508,102816485294234),(1509,1058448728246075526),(1510,133605831155925),(1511,792729752825897095),(1512,127558851780679),(1513,1058449279075868826),(1514,1094503917571219669),(1515,1085463729074946190),(1516,981904030141407378),(1517,8486322025257252274310),(1518,8633913992245169733770),(1519,1139544860908757149),(1520,9187564045425740357849),(1521,1044962122311000233),(1522,968374537145409671),(1523,1094478076094881962),(1524,8670987648019868237962),(1525,139102986313901),(1526,1049465169229701254),(1527,128107668996300),(1528,136904701575369),(1529,1121529913046163637),(1530,1040428282691272873),(1531,869298644482097320),(1532,106115557187752),(1534,1085497266528559277),(1535,136904030486741),(1536,1058466322579603590),(1537,124258908258418),(1539,9150670557827942441133),(1540,8265082710607321956496),(1541,9298023808193931911324),(1542,8966135548799832473746),(1543,563012080190840849),(1544,127005875363990),(1545,1085495065357689003),(1546,8523413684433464967302),(1547,69823804979450584575099014),(1548,4280162589091381600311),(1549,4464575989931483717654),(1550,1121515062055239728),(1551,508942495712141337),(1552,132504104689837),(1553,76171182131347188388020378),(1554,127008760782983),(1555,562985691509022737),(1556,1139547611231699154),(1557,1139531665762648237),(1558,4243237584543737667631),(1559,522480785875066930),(1560,1121528814205796553),(1561,1085496717980573866),(1562,463901001410535438),(1563,9187487474335329288348),(1564,79170139185167),(1565,113259361722383),(1566,105560699969583),(1567,463918595744325646),(1568,508963937799503889),(1569,9298140903428007329856),(1570,131948643942448),(1571,8264843975289668640829),(1572,508960089509019662),(1573,562985691509047338),(1574,8929233021562488823895),(1575,846779546095444138),(1576,846779546095444141),(1577,6936818043812968784040),(1579,842272098110234792),(1580,8892118868581959295122),(1581,824256600088977543),(1582,102816283992218),(1583,69823103782471361639809159),(1584,8523413693231168536710),(1585,1094503917571063974),(1586,8486466149785069477952),(1587,1094503917638443174),(1588,1080994218401956011),(1589,127008760971335),(1590,76473487157030168680571050),(1591,995415378779332754),(1592,6862977020473640075402),(1593,9335169526511208620205),(1594,1139539913509134509),(1595,1139539913509036205),(1596,9150287705671201398812),(1597,9150566928848098377817),(1598,1085495068646342832),(1599,8264979100320718872634),(1600,1139543212648366256),(1601,37783396502000237560561704),(1602,481935193277063238),(1603,481935193277063182),(1604,9298280541963685331113),(1605,846779545893945483),(1606,1135026963334570077),(1607,1139547611231781052),(1608,9335151511563211866284),(1609,71032730812578761746538634),(1610,1058470170803527855),(1611,128651249983597),(1612,995413179554291858),(1613,123709286932626),(1614,1040445325188653191),(1615,1040455770549117063),(1616,792729753027223687),(1617,6899893028269067485329),(1618,788210208870621318),(1619,96217066512527),(1620,96768768532615),(1621,130304208887976),(1622,8892339555409530822808),(1623,100617126535334),(1624,1085466478122492072),(1625,132503232192687),(1626,1139540462124204220),(1627,130304678682797),(1628,1085496717980590253),(1629,1080992019110371495),(1630,1121530463741853863),(1631,1103484724587069579),(1632,130303873360038),(1633,70729023428980979902275750),(1634,544997684567400496),(1635,4464621031976145002543),(1636,134705611301043),(1637,139101174456496),(1638,9298244509318174744777),(1639,1121528814205984944),(1640,15034097756),(1641,292766414526455825),(1642,139104932831445),(1643,8597223194668955984042),(1644,117655865139280),(1645,1794134),(1646,53332421509149),(1647,139101174366381),(1648,12885393464),(1649,9187460452737296728210),(1650,8597191663976556691608),(1651,1094503917571219657),(1652,133602945179798),(1653,139101174358189),(1654,1121523315976298665),(1655,96768768655499),(1656,1089973376687440038),(1657,100615582834774),(1658,4807475826508591366795195292188810),(1659,8523413671788208767118),(1660,684613671599136823),(1661,15772475506),(1662,128104850071694),(1663,9150688559029829476539),(1665,1044958273214808153),(1666,1040430481714544807),(1667,8634098642579275219111),(1668,1103511113872875695),(1669,9335043396576731594800),(1670,9334899240155627520048),(1672,106114953126033),(1673,1008925627905581208),(1674,9298276039463032750258),(1675,1049437680969285774),(1676,517972787999858726),(1677,128106460790951),(1678,139101174407344),(1679,9298086833846011830353),(1680,7600761199081552486428),(1681,8744810635517526139046),(1682,468430991934480422),(1683,981899631557959818),(1684,599232499111751435999570624679),(1685,74962293209700666021634215),(1686,12282093703),(1687,9187577558970112794791),(1688,9187577558970112794774),(1689,9150666051479267508390),(1690,12952797200),(1691,106110456045647),(1692,9003105606939359002838),(1693,1695834),(1694,8707921672960638042284),(1695,1103480874954039442),(1696,1089999768255258822),(1697,824254950284607626),(1698,8265069165717538734161),(1699,932341339932188806),(1700,100617462005907),(1701,1121523862846480534),(1702,16376463480),(1703,9298240006267967209642),(1704,73148277209932459902959638),(1705,1058449279075877039),(1706,981870491076845706),(1707,1058442681200779430),(1708,1008927822968979600),(1709,1085482423054205080),(1710,62871780364736984255660168),(1711,70729281732942006387622062),(1712,118209782366361),(1713,8892389116999019921579),(1715,1139541010403442861),(1716,72543851081002966320513192),(1717,8966153550553756868782),(1718,842273747646120104),(1719,106115422871725),(1720,1135041812513841332),(1721,8929151952371149840465),(1722,9298249016208954138736),(1723,8043694750228364476572),(1724,544999334170386488),(1725,1094498966211616915),(1726,1085463728873414798),(1727,7121285486199533084817),(1728,102816619511955),(1729,133603213631623),(1730,842273747176325270),(1731,842273747176317063),(1732,34155253799430815851380785),(1733,120409073868828),(1734,4464630029828476837910),(1735,8634121186418619629703),(1736,75263934283242612441890950),(1737,9298262511619103187123),(1738,842270998598623371),(1739,824254950485901447),(1740,851276548451647627),(1741,846779546565165203),(1742,8670987630975357599883),(1743,118209782145048),(1744,626472622208523650349258932401),(1745,9298240006267967250602),(1746,79172420902959),(1747,1843290),(1748,118209782366355),(1749,127005875388591),(1750,1040434330542112918),(1751,69823804974949733793865862),(1752,5050797892990843520773415360413830),(1753,8389369885),(1754,8080516174183870578843),(1755,113256610586695),(1756,123158255870139),(1757,136345952157783),(1758,117655865139292),(1759,134698563764284),(1760,1121515062860415036),(1762,16309346410),(1763,15503081578),(1764,9298280542513239851177),(1765,544983387358937113),(1766,517946396499173398),(1767,1139513522210095258),(1768,120409946644614),(1769,100617059377302),(1770,846779546028318867),(1771,14429143118),(1772,8486430115490425069607),(1773,1139543212715114672),(1774,139104933011688),(1775,8486484121854260568154),(1776,1139544861982597307),(1777,8264979098123574673466),(1778,70729023428980979902242951),(1779,85768014356507),(1780,9150620988537844391975),(1781,8892371088853192482961),(1782,797233352721899662),(1783,67707446605558077847240752),(1784,544997681681260569),(1785,94011465785382),(1786,62126769537071),(1787,35738154885145),(1788,1135039063398908045),(1789,134702725259445),(1790,9298280541963484004524),(1791,9187577550176570228888),(1793,70730646359605113329934350),(1794,837769598330101899),(1795,1099011913835569335),(1796,1067480117562171565),(1797,792729753027199111),(1798,508942495175229478),(1799,127005875183751),(1800,73449143430113391803678865),(1801,98967926202513),(1802,1837537373954220104),(1803,837770148085809267),(1804,1040455772629491847),(1805,74962256293718159898493070),(1806,842259452384067718),(1807,76473598089726430331855014),(1808,604188190307191776821747744937),(1809,468430992672481327),(1810,139100906021032),(1811,1058442681200525451),(1812,932341891634380939),(1813,8523413693231168536719),(1814,7895909093815544946774),(1815,70729798237268071574225031),(1816,824255500577259655),(1817,136905574195431),(1818,136905574064281),(1819,9187573052624927580329),(1820,72846451650961772264423600),(1821,623997044324487282614945054891),(1822,1085496716705767594),(1823,1085496717511073962),(1824,508963937799643153),(1825,8966135553199758000274),(1826,53332488609809),(1827,64683287296536943734153233),(1828,1035927981732978822),(1829,91812912316438),(1830,9187573055923462873297),(1831,579425760714622238660811366566),(1832,963876433397727248),(1833,563012082338586641),(1834,68725986951197),(1835,9150593984534414106716),(1836,1085473625216540847),(1837,9335137972173134995613),(1838,279803768429039432424491483185),(1839,1049465169229701263),(1840,136904768585881),(1841,1121528812057993369),(1843,1139547611231649980),(1844,62128917282833),(1845,563012080190840879),(1846,1085489020795486384),(1847,563012083009781808),(1848,544988887400448073),(1849,563013731606028348),(1850,481918149437308975),(1851,9335174031210683621558),(1852,950361788171845811),(1853,38718451175941767950235793873742168235),(1854,1139543212648169648),(1855,73450914551752541345202310),(1856,1062978718233125037),(1857,76171514204273412018692263),(1858,517972787932577842),(1860,824242854582894726),(1861,1139547611231387805),(1862,91816201084998),(1863,1085494517279621265),(1864,76473745650166568704188588),(1865,136904701452441),(1866,1085495617529675945),(1867,3984978655114472939567),(1868,8929061901823508865193),(1869,1089973376687439911),(1870,616566985941803192001534238888),(1871,138553095626845),(1872,9298276025712023183453),(1874,138544975405144),(1875,138553095626840),(1876,788225053955334286),(1878,522480784801194034),(1879,119855156830296),(1880,9187573052623585460403),(1881,100617126535303),(1882,134154512908402),(1883,76171477148609492753850455),(1884,563016480385097815),(1886,9298280541960933834921),(1887,1080977169931051100),(1888,130304678666394),(1889,842269349196734606),(1890,932341891634348167),(1891,75264229273503114548084790),(1892,3288653839),(1893,113809117888528),(1894,1121528812326486185),(1895,599229478014840648822615654546),(1896,936862535503691847),(1898,932341341543014539),(1900,66497856824778177679360139),(1901,66497856896835771717288075),(1902,517964540790104090),(1903,131947905613903),(1904,1049431081818857606),(1906,85770296369245),(1907,1121528813870096557),(1908,9298167939323382210640),(1909,436896997912944662),(1911,1121528812594897041),(1912,1058458625931436205),(1913,932341341542989959),(1915,106115422855322),(1916,128105386942614),(1917,123159933321304),(1918,9150665977802995195921),(1919,1121523314097201318),(1920,121508585685149),(1921,9298262516566905512115),(1922,792729753094332555),(1923,1085496717980688557),(1924,8707921672962383143112),(1925,824254950418817166),(1927,846779546565230738),(1929,131945757900847),(1931,71335294308865850207453340),(1932,1139543210835968173),(1933,1117012564825088087),(1934,1116978476005154903),(1936,1139540460647669941),(1939,57730870747223),(1940,1139543211641364653),(1943,131955958751311),(1944,9335174019114981859481),(1945,9150404794861318774800),(1946,9150404794861318799407),(1948,9335169514413695025309),(1949,66524816048183),(1950,131945757868079),(1951,1080930435384926255),(1954,1085481872895901865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083882,get4 s2083882 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083882 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e143d28a390169 0x1de428c878b1402 0x1e642aa84df0f3a 0xc3c6b040b58ab2) (w 0x379c18180b510f6 0x1e7401881450ef2 0x1554032879f0f2a 0x1aba018c7970106)) (q (w 0x157c5cf40658b7e 0x9f42db40838962 0x159c1e784f8816b 0xcb464543cf8a2a) (w 0x21c0c48c5e8f17 0x492446c03301ca 0x373a48ac003000a 0x322a4acc16b1ada))) (q (q (w 0x2d9c17a4ad58656 0x2bd652c8e1495d3 0x18f2586c2a102d5 0x49a58aca9f1812) (w 0xe1a5b3c003000a 0x33431b4b7780aa 0x151461540cd8c7a 0x6946784b9f867a)) (q (w 0x35825fdc6af10ba 0x88c4994c0584f2 0x317e1298dea98ab 0x6d473a8b830415) (w 0x322e2c28dae9707 0x17ca680cd930d59 0x2e7c0e3860b078a 0x1e62687c5550ab2)))) (q (q (q (w 0x1b9408a4d659a76 0x45605780018002 0x1b3c36885e91a71 0x34e60b887a08dcb) (w 0x20d26e1c40d1ce1 0x2c740b54deb8a2e 0xcac193816a9c03 0x1fe42fd87fa9ccb)) (q (w 0x1edc16687fe9ce3 0x3a8e50088409d0f 0x179a755c3690fa5 0x11243284ebb836a) (w 0x2dfa76bc26b1da7 0x68c3954ee38822 0x20f428b88168e57 0x17c40f58d3c907b))) (q (q (w 0x196c73c865c9ddb 0x3bd608986dc9cf3 0x3bb42f783db0da5 0x2b1656282f29e1b) (w 0x28ca77ac1111de9 0x18247844f0d9e1a 0x19f43554f0986be 0x3c56222850e9e23)) (q (w 0x2e9a78fc9f71435 0x5b46354f2386b2 0x111e223870898d7 0x1b4a384c6550d55) (w 0x17bc7768f2589fe 0x3cb628c877e9e57 0x243a786cf2b1e19 0x1ec43ca4f2b8352))))) (q (q (q (q (w 0x1e8a79bcc3b0f63 0x30fc3d04f418d62 0x259c7a3c7991e87 0x2c3a7a4c1511876) (w 0x159c0d785111616 0x54461d8967040e 0x2c7c1928ccb0436 0x3d36209873c9e97)) (q (w 0x1e6a7a7c5690f32 0xcdc3464f5187fe 0x3d4e68c87a28d1b 0x1de43ca8519097d) (w 0x86c61d887e9eab 0x39d417e835502a2 0xc43d1879504d6 0x1a827abc7930f22))) (q (q (w 0x3d341f94f599232 0x3d3661d87a3075e 0x104c66c4f5b8f32 0x336639e87a90aaa) (w 0x3d2c7aec7990f3a 0x1e4401881511eb6 0x5447a64f4b9eae 0x3d363cc80310f22)) (q (w 0x391e3a48e471021 0x32347adce450e95 0x5440998e470aaa 0x1fc27afc031028e) (w 0x3d347af8dd70266 0x1e7c3d38f571e96 0x1e641d78f549e97 0x3d5e0a38f4d8f46)))) (q (q (q (w 0x3d5e7ab81511eb9 0x3d5a7a6cf4d1eb9 0x21727abc031163e 0x5444b38f4d13a6) (w 0x3d2c0188f57028e 0x5a41998c9093a7 0x92c05a8a4e9eaf 0x1e9205ac3251996)) (q (w 0x144453685f90c56 0x259c665821b0ace 0x3d2c4e98151016a 0x36943d240b58062) (w 0x5b46d2c20913a7 0xa74152865c9ebf 0x3d842df85869ec3 0x3d8e1a98343121a))) (q (q (w 0x15a468f89e71a41 0x2932690c6ad0962 0x3d8c1aa8d210cfa 0x3d1a526c151028e) (w 0x3ba2690c79b1876 0x101c6908f478aaa 0xd5477381f90c7a 0x2d47a58a4d0496)) (q (w 0x1e440188151028e 0xc40a381511e9a 0x1f2c43f87f8949b 0x1f5c0da88369a43) (w 0x16442d5882c9e97 0x18ac31685df0b5e 0xfcc1fa83611e96 0x824690820702da)))))) (q (q (q (q (q (w 0x54461d896713a6 0x177e3c88031149a 0x2912526ce470fe1 0x51c526855511fe) (w 0x2d4018813302a2 0x3d1c52640b58bbe 0x51c0a8813312ce 0x2d605a879e8bbf)) (q (w 0x2e0e3c88b830f29 0x2aee0748abb1ac1 0x54461d8b830f45 0xc41aa82fd0f22) (w 0x297c3684b83816a 0x86c4414a5f8d02 0x54461d87a31706 0x962441c0310f22))) (q (q (w 0x1b4a5c1c16702d2 0x9d42db4d21945e 0xc94665824b149e 0xb040748a4c9e8f) (w 0x243418f816b034a 0x51c5a283550266 0x357c0b54a4d82a2 0x293412582511ada)) (q (w 0x220c01880b51e8e 0x48c3c58db0949b 0xc9478780e51482 0xa0c6d0478b91f6) (w 0xc9447d8f0f0f16 0x1c5c074855b1996 0x86c0a88b831876 0xc405a87911996)))) (q (q (q (w 0x29342ef8a4d1106 0x2d63cf80311106 0x1eac39e8ee51c89 0x1f0c61a882e8bbf) (w 0x16ac2f985f90c56 0x81c1d58361035e 0x143a3c5c3f307ea 0x24fc572805b0ca6)) (q (w 0x7ac459843d03a6 0x39f41aa8a9f0bda 0x180c7868b1f0a46 0xc0c589a89107) (w 0x17cc2c481d312c6 0x5ac27f88b30d02 0x94412586d30d9e 0x180c786888306a6))) (q (q (w 0x29366f382e89483 0x6bc17e87951eba 0x148e58f852306aa 0x17cc572c1af040d) (w 0x5ac345854907b6 0x94412586d30d9e 0x2904291821b06a6 0x148e3c88c3b0c06)) (q (w 0x1a2e3038b151201 0x51c520c5df0f31 0x51c0a8852302a2 0x2c5a291c031016a) (w 0x3d247ae85690962 0xccc19b815112ce 0x1e442ad84f10f36 0x2c5601883550a46))))) (q (q (q (q (w 0x1e746d0c5190ef1 0x3c362aa8db18ace 0x148c4b38147162a 0x96258ac03102a2) (w 0x12c43698a0d0c16 0x3d742b385690a22 0x156c3cd84f11e92 0x5444b38791016a)) (q (w 0x51c786803106a6 0x2c54018815112ce 0xfcc3cc4b158a46 0xd0c48083ab1e8f) (w 0x15a425886ad054a 0x30ec2ad84f11eba 0x1e927a4c9671e1a 0x3d742b385690106))) (q (q (w 0x3c344b3855b09e2 0x3d241aa821b12ce 0x51c05a8523162a 0x1e7c018879102a2) (w 0x148e6dc83548107 0x271258ac1330f35 0x180c367816b15ca 0x92c61d821b064a)) (q (w 0x20c0a8852304a2 0x2b9601880b50f22 0x23fc522ca450f3d 0x1fc472388049e1b) (w 0x2b940998f0d0aaa 0xc40418151028e 0x1bb42868d7695cb 0x54412c8adf038e)))) (q (q (q (w 0x2d40a38db906aa 0x143657280830062 0x1e7a56fc1470061 0x36e40414e479d7e) (w 0x1e2c3cc40838062 0x86c3cf8c3b12ce 0x12ec43e478b86aa 0x1e943d4873d0f36)) (q (w 0x6a40d0878a9e1b 0x14340a8808306aa 0xc405a879115ca 0x1364345816a8107) (w 0x3d743cf44d9853a 0x35842ad84f104ae 0x2d4041815109b2 0x3d7c46d42578062))) (q (q (w 0x13663c881511876 0x14360a889671e8d 0x13640b589010756 0x1e440a88c3b04ae) (w 0x1e7c01880b50106 0x54461d850c84af 0x1c843ca44d98f3e 0x1a2e61d82088a1b)) (q (w 0x3a4160872182da 0x86c0a887910ab6 0xc4041825706aa 0x6bc0b682028f17) (w 0x13fc15085f3057a 0x180c36986cf02d6 0xd54125821b0f22 0x1e7c0a88a408407))))))) (q (q (q (q (q (q (w 0x54461d81470406 0xc405a808304ae 0x1362101c78b0f22 0x80c12c86ed0756) (w 0x1e4412b835502a2 0x36c2101c031016a 0xd0c640879f12ce 0xb040d081a5028e)) (q (w 0x59c05a855b01d2 0x20c101815102ca 0x2fec78642578062 0x13660b382c10202) (w 0x5b427fcc3b1b49 0x5941a1855509b2 0x544441879f02ce 0x1e4412b81470686))) (q (q (w 0x59401880b50106 0x1ea226cc20302ce 0x1e643d287a11dc6 0x322c6ee878b8f3e) (w 0x9440d481a119e2 0x51c1a184d90436 0x59c05a82570aaa 0x20c10188f102ca)) (q (w 0x1abc3c542578062 0x33c407481011916 0x9440d481a10582 0x2d412b83550436) (w 0x20c10188f102ce 0xd6c55d42578062 0x286c31f88531812 0xd541768d4f0bee)))) (q (q (q (w 0x6940d185891996 0xb0455682830342 0x5440b280e91ac2 0x249440644d9828e) (w 0x14a4091880f13b2 0x204440280091d7a 0x23c40b281330f06 0x13642ad814711f6)) (q (w 0x1823c5c32505fa 0x48c0e888bb1bf2 0x594192878b0012 0x23ec26c855b1802) (w 0x48c21d478b91e2 0x33ca21dc55b0012 0x404357843b0266 0x6a40d08ae70582))) (q (q (w 0x13643c5835504a2 0x544048825711f6 0x80c0b3816511e2 0x20e01880b50106) (w 0x3fc1a182a515e1 0x51c47f85590f36 0x2d604185570062 0x2d40fc8aeb0c79)) (q (w 0x155c018814711fe 0x1e7c0188af30106 0x159a05ac03106a6 0x1e940a8820390b2) (w 0x51c21dc8ff04af 0x1e7c2ab8af309b3 0x2d60418031016a 0x1e9c28c8c2d0f11))))) (q (q (q (q (w 0x1e7437a87a318fe 0x17e431886810b16 0x14440b586d30da2 0x1e443d484bb0aca) (w 0x51c2ab85590f36 0x2c7c05a83550496 0x1e2e3cf80830062 0x1de43d58de7018d)) (q (w 0x92c69d879502d6 0x51c063c8ff06aa 0x20c018878b0aae 0x1444101478b816a) (w 0x54412c81f50da6 0x220e01883550f4a 0x2d63cf878b016a 0x2d43cf855709b1))) (q (q (w 0x2d604180310f16 0x16241dc8e7b1c79 0x5ac0a386810a92 0x39f444c824b1a7a) (w 0x1b4c36784831246 0x1e2e2ab860315e6 0x1074259804d0765 0x1de47aa873d0832)) (q (w 0xfb42b385651a76 0x1e6c0a388ff0bba 0x155c0a882fd0ab2 0xc404180b50f16) (w 0x155c063404d8f3e 0x20c01880b50f16 0xc2026cadf009a 0xee449c40c795e6)))) (q (q (q (w 0x7d437686d30d9e 0x155c1aa815104b2 0x2d402680c715be 0x10ea05ac0310106) (w 0x2d456f879f0aae 0x1360188083009a 0x2c7c05acf1d1a75 0x1e6c0188083028e)) (q (w 0x31e3cf80830ab2 0xc402683251105 0x1a0464840c7818e 0x31c3cf43b382d2) (w 0x20c2ac8b14818f 0x80a026c04d018e 0x1e9469d87790a32 0xc458f8151028e))) (q (q (w 0x368469d40c78106 0x156405a879a8407 0x31c0418031028e 0x36e41a140b58f3e) (w 0x9441aa8147018f 0x155c26c816502ce 0x2d4018804d0106 0x51c0998342809b)) (q (w 0x1343cf441986aa 0xbd44638124809b 0x1abc08082c0883b 0xc7221dc1a90342) (w 0x379c1868b990b7e 0x3fc3cd431d8ef2 0x1e5418e80ff8ab2 0x34ec2ac879b0266)))))) (q (q (q (q (q (w 0x1340a380b50f56 0x95a099c0830062 0x20c09985571d3e 0x1062099c0b50062) (w 0x15643cd80ff0876 0x134099816502ce 0xc604180b50062 0x1e7a026c24b06a9)) (q (w 0x37fc36840318062 0x283205ac6870107 0x21f439e41339656 0xc7643e87a484af) (w 0x15643cd8419897a 0x15740ff80310eba 0x297c527443b8e7a 0xce40a5843b06aa))) (q (q (w 0x29cc15f443b8ab2 0x1b4406a866509b3 0x11242b28511092a 0x1d7425e843b0f4e) (w 0x7fc018879d0f36 0xce42ac85570aba 0x171c6ee8cf08877 0x355415f478b82fe)) (q (w 0x266a441c2f5118e 0xc43cd875d0406 0x157421d855903fe 0xd5412a815a8407) (w 0x80e10187968877 0x1b1c0d28e2119e1 0xc9431e863f1cfa 0x20ba45dc2510666)))) (q (q (q (w 0x13343ff492586d2 0x13440b949398eca 0x1a1c35686d10d9e 0x56c124824f02d6) (w 0x15a20b9c55506aa 0x29063ae89d9899a 0x2d252fc55d0062 0x5ac52f87a902e6)) (q (w 0x56c69b8249049e 0xc421d83550f4a 0x3b7c3cc40b58aba 0x235c5ba88ba82e7) (w 0x156c0b98a4f02b6 0x1e6405a8af30666 0xc43ae87a9099a 0x1e7245dc55d03fe))) (q (q (w 0x133445d855513ae 0xc43bc875d0f52 0x2fea45dc55d03fe 0x2bcc45d8b1f1e5e) (w 0x1e6405a8db90666 0x24ba05ac55d03fe 0x2e7c0a586110496 0x235e26687d89177)) (q (w 0x3482497c1390da5 0x157445d81f512ce 0x133439c48bb8672 0x159c49c84130eae) (w 0x22ec0b549d78aca 0x22ee19c83550296 0x1abc3d484cd10f9 0x21f252fc2c10946))))) (q (q (q (q (w 0x6840d48a5f1a06 0x1d7452787a51176 0x1cf41aa855d0062 0x1ea245dc3390296) (w 0x22ec5c18b1f13b2 0xd540a5873d0826 0xc43ae80b50672 0x1e5c3cc855d03fe)) (q (w 0x3fc2ad40b58406 0x133442242038912 0x23fc2b248bb8eee 0x297e278855d13b3) (w 0x1b0a46bc8d70ec1 0xebc23681b10c02 0x39cc174838f0822 0xc342b384bf079e))) (q (q (w 0x156449c88d71bce 0xc43b38c791176 0x13c42ae88ff03fe 0x375c3f841b194be) (w 0x1d9c2aa8c7a897f 0x38b440846018aba 0x297e2ae88ff0aaa 0x2002539cee50f55)) (q (w 0x15923c0c7810a52 0x156468f4adf94e6 0x15a42b285171022 0x80e278855d0406) (w 0x22ec2ac851713ad 0x7fc01882030ece 0x12f475742038aba 0x2b963cd87ab0eba)))) (q (q (q (w 0x15a42b285171a3d 0x92c5868e9c962b 0x159a595c6ad0d5e 0x2cac5ccc9671d3e) (w 0x30062788b150962 0x1dc43bb8e530e71 0x3a9425884bd1656 0x80c60085590f36)) (q (w 0x2cae2ae81ff0062 0x1e64600c4bd08dd 0xc47a8875d0e7a 0x52c595855d03fe) (w 0x52c5958d3b06aa 0x3b945004b2b86aa 0x30b63d587990f4a 0x1da447f899b1005))) (q (q (w 0xc461685570ab2 0x1d7263cc55d03fe 0x1564645c79b097a 0x7fc0188565185a) (w 0x10ec63c878f0aba 0x15740ff80311656 0x1abc10186009657 0x15740ff80310962)) (q (w 0x118443e815898f3 0x15a42b289670aae 0x9440d48c7902b3 0x2cae5958355049e) (w 0x31e63bb84bd1021 0xf1a679cbb50f51 0x2ec30f850f1a7a 0x37fc1ae8475000e)))))))) (q (q (q (q (q (q (q (w 0x128c276855b01e2 0x1aac2cf8e330b8a 0xafc5038a490d5a 0x5a414e82a511b6) (w 0x1d74772899a878f 0x7fc0188f510f56 0x266e59583350aba 0x159c203863d1859)) (q (w 0x7c40fc899b0f1e 0xc41e3816b066a 0xf1e595855d03fe 0x7fc018860115bd) (w 0xcc40d8c1b10aba 0xcd40d8499b9656 0x2cac1e3899b02d6 0x157447f8af08363))) (q (q (w 0xa9447f8e570aae 0x15740ff80310662 0x6c42ab85591656 0xc46458564878f) (w 0xcd447f855d03fe 0x1564595855d02d6 0x2fe41e381b10aae 0x94476641b19656)) (q (w 0x15a40ac8407078f 0x336a0acc1b10296 0x5643ae879d097a 0x5662ae81ff0062) (w 0x12c435785cd1731 0x52c0ac84f1162a 0x52c7a741598362 0x7fc01881590c02)))) (q (q (q (w 0x52c0ac82030aba 0x7fc0188ae482b3 0x5642ab85590aba 0x6c40b28167018e) (w 0x21320accb2b0aba 0x15942b389390822 0x236c67841b18aba 0x200473886c28407)) (q (w 0x2d40ac87969337 0x56625e89ee816b 0x21745e685d109d9 0x11c45044adf9bba) (w 0x16c442a841b07a6 0x1a32504c5690aca 0x844c7468d82d2 0xd540f9814295cb))) (q (q (w 0xf842a34b15866a 0x2e6613a8d5e9657 0x1325fcc1671729 0x2e44648404d866e) (w 0x2d4619b8b509723 0xd52616c6791979 0x336e15e8a070342 0x1f3a68fc2a10519)) (q (w 0x1ad43134d2198fe 0x10442d888551522 0x36862e1890c9abf 0x26626d2cde705cd) (w 0x962252c029094a 0x3844d1425983ea 0x5940d4891e9333 0x36c65138cf09347))))) (q (q (q (q (w 0x34a65038d2919e1 0x1d443a985fb1989 0x35d461747538eb2 0x1d72662c83f106e) (w 0x17ec35e4d75828e 0x215e42b897a9baf 0x202a710c3470169 0x2062716c771097a)) (q (w 0x12f43e64e3d92ee 0x12f43c147cd8ec2 0x378c3ec475b8eb6 0x378e0fd8df88f07) (w 0x1e7a39fc1ff0e7d 0xc9c13d4df98a9e 0x2b5608d8ad484f7 0x1a32099c5c70265))) (q (q (w 0x2f4427468d963e 0x37260b38dc8909f 0x343a73dc5cd1d39 0x2c7c5fc4d0f95aa) (w 0x14e629c8a3497f3 0x3af2283c50705ed 0x19fc29c4a35963e 0x2fee0b38bfa8a73)) (q (w 0x396a3c5c1670f15 0x104c1f94e5b867a 0x11061ad84409d3b 0x33164208cc5105d) (w 0x1cee3a585190e75 0x208a75ec1e903a9 0x130c3ae4ee38bf6 0x36de6db87a09dcb)))) (q (q (q (w 0x24b2786cbe100c9 0x2052797c1670352 0x105461f4f4786d2 0x241e08789069e93) (w 0x20527a5c1f91a9d 0x223c4c789021e 0x6146994f4d8502 0x201c261876c9e9f)) (q (w 0x3d465c48790900f 0x204230ec61d11e9 0xb3a7aac82b0976 0x3d7615f82c104ea) (w 0x19b42274f5f9ade 0x113e38081630e32 0x3a6238cc41f08c1 0x8dc1aa4e9982ce))) (q (q (w 0x1e7219ac3351ec7 0x1e543d18779120e 0x3d9611e8b88920f 0x1e943d488550f41) (w 0x29be5378a069ecf 0x1e7a661ccc30425 0x12ec412425784ae 0xd527b4c8411016)) (q (w 0x3b943d44f6b9182 0x20727b6c79b1dcb 0x19a42da4f6f8a32 0x19a6675816a8b6b) (w 0x34627b8c5191401 0x23ac2ca4f7382da 0x3dde6f3879c9eeb 0xbca7bcc2811b51)))))) (q (q (q (q (q (w 0x3dee6b682bd041a 0x1d4e2d8893d0ea5 0x1d4c41a88571059 0x20b60bb8cee8ea7) (w 0x81242bc0811c4d 0xa0c15f493d987a 0x3b462038ed09c4f 0x1c4a7bec4830cbd)) (q (w 0xcb44ac4f7f94b2 0x5dc5734f8185ee 0xca4196816b1f07 0x25627c2c1cb10e2) (w 0xbd24accf81038a 0xb540f34f819e9a 0x73c33941e785b2 0x3e1e22a865e8ce7))) (q (q (w 0x3e02796cf2d0fc1 0xa446c44f89865e 0xf3c173841b08d2 0x33745d0834d0aca) (w 0xc0c28c8295021e 0xc1428b8b128523 0x12140a144699516 0x2e860408d7c9627)) (q (w 0x1e8a6bec4491d09 0xd7a6c4c7990e66 0x9044164a5194a2 0x65e3878196905b) (w 0x3a1612081770425 0x1d2a7c5c607180d 0x2ebc7c04f8d828a 0x3e0635c87aa975f)))) (q (q (q (w 0x412505c0c51415 0x1f721ccc399073a 0x265c1d4439d98ca 0x3046bd49978b9e) (w 0x35ee6f5881498cb 0x37ae3d186b10f31 0x151a7c7c79d1d3e 0x11342234f918a9a)) (q (w 0x296e1308a5a888f 0x285a7c9c02117b9 0x60c7174a178312 0x3e5608f81429c5f) (w 0x28f2483c9070f55 0xbea51ec3590c12 0x19fc7c34f978396 0x3e66457816a9f0f))) (q (q (w 0xa147cdc45b0cc5 0x3e7e0a487789f3b 0x18a27d0c39b0709 0x362c17a4fa38446) (w 0x1e6a6c5c2fd062e 0x261429a4fa592f2 0x1f0a4c2c54d145a 0x1d063db87411c82)) (q (w 0x2f6a7d3c5bf15f5 0x180c5194fa98396 0x3eb648e87b49f57 0x1f9c3ee810f0d61) (w 0x3ebe3e487e10efe 0x18f271ece3d102d 0x36243ce4fb19a46 0x1f8a7dac4451f67))))) (q (q (q (q (w 0x2ed63f68763176a 0x2caa7dbc3051779 0x24e42b24fb98882 0x275c3cf49398fea) (w 0x1ea47db875c93af 0x280440c4fbb8f2e 0xebc6f384f89f7b 0x1e142fd89fa9f7f)) (q (w 0xb844bb47859032 0xb862fd85e50d62 0x27ee3f083051c79 0x43c187c30f14c9) (w 0xc146f3830e94cb 0xd641ad85469c7b 0x3f0e33e8a1c9f83 0x1f8a7e2c4450e65))) (q (q (w 0x1e5a383c7dd0e0e 0x86c5454fc79516 0x3f2e0b8820a9f93 0x3e427e6c08510c1) (w 0x3e46561858507ca 0x3eea522c5111489 0x2efc5ae4fbb828a 0x159c2368409081a)) (q (w 0x27425aece7313de 0x274631f863d0b9a 0x1e647dd869516b9 0x152c32185110f3e) (w 0x1e5c2a88a45060a 0x1cde1f0873696bb 0x2caa5aecb5d0f39 0x293a52eca6714ba)))) (q (q (q (w 0x13346ba4b2b965a 0x26026bac7a913de 0x152a7ddc3e107ca 0x15443cf8b5d1aea) (w 0x1cdc5ff85469aeb 0x15445ae8d751656 0xf6c37687369657 0x1405e89ea9aeb)) (q (w 0x14440a58f5a9f9f 0x2cac3f988130a96 0x2cae3d5855116ba 0x2d763ee83051335) (w 0x1e943d183af05c1 0x2cac2888b5d05c3 0x27ee595851113f6 0x1e62186c30d14c9))) (q (q (w 0xb86595851105c2 0x205c288814f0f09 0x375c34b8a828f0b 0x204c34bc4111522) (w 0x206440e88170f0a 0x14444fd82e10fe6 0x2cac3d242e19656 0xc3471e877e8f0b)) (q (w 0xe242ff477f8a22 0x19bc3cb8ad31786 0x144436186c10ce2 0x27ee18287968ce3) (w 0x1ea43c2877f0ce2 0x1e7c6e18b9c8ce3 0x2b4c3cb477f8f32 0x1b0c36087a50efe))))))) (q (q (q (q (q (q (w 0x17fc35b8a968eff 0x2a446e189d5098a 0x1f943f185b10822 0xc1418487dd0fd2) (w 0x11a43f6477f8efe 0x3e443bf88291082 0xb8459585110ce2 0x1444186877888d3)) (q (w 0x2a42338c469029e 0x1b7a3bfc8211096 0x15ec38989f506da 0x16c44c284c515c2) (w 0x1e843cc8d5f1b86 0x144408981110f3e 0x26160d887f48f0b 0x3d9c2ff84c50f3d))) (q (q (w 0x189c31686b7032a 0x27d42cb83ef06ca 0x15ec4c2877f0b62 0xc241d581470a6a) (w 0x1e943c2830f09f2 0x3f042a584690a22 0x2cac17086711f22 0x20a475187fe85c3)) (q (w 0x2cac338851105c2 0x27ec6e042e18f3a 0x196a170c2e10a22 0x1e92187c6a90b3a) (w 0x394c3a343ef992e 0x1e4a234c7f50ff6 0x1e7c4e98c351c42 0x52c75f45358f42)))) (q (q (q (w 0x104451746718fea 0x152c33887a50f3e 0xb8459585110aa2 0x280441542e18f56) (w 0x1aa62bb82e08ce3 0x204a35bcee31049 0x14444ad47478aca 0x1aa43c2c4b10eff)) (q (w 0xebc4db42e185c2 0x26167e28a2c8d53 0x3d024eac4b113c1 0x27ee3cc879d1bce) (w 0x28be4098c7b0ac9 0x1fcc532cfbd1025 0x31ec2098f8c9523 0x37aa54bc5650ace))) (q (q (w 0x2b862888ad39bce 0x1e4a595c247042d 0x1e5c3d4893304f2 0x69c10d816b0cbe) (w 0xea431f86110d8a 0x2a4c1ba85c112c6 0x10447d987a5088a 0x2b841708567080e)) (q (w 0x14442a8879f0f32 0x2d761238e8e92c7 0x5ac126c24d0e79 0x1a0454f86370352) (w 0x111432d8a930d8a 0x10442098fb30f4a 0x258c2c38567080e 0xb8428887990f3e))))) (q (q (q (q (w 0x204a4b1cae10aa2 0x1e7254bc551152e 0x180c54f496392c6 0xf94554854895c3) (w 0x1e7a561cac30b0a 0xd645aa4c358aa2 0x1e6420887a496ab 0x180c575898098f7)) (q (w 0x1ca42ae8b550a22 0xb842ae8ac30a22 0x367c56584ae992f 0x24cc26682fd0f26) (w 0x1e5c3d48565069e 0x180c5708a9d0436 0x1a040b54acb8e52 0xd7c2888aca9abf))) (q (q (w 0x30d464b85450a86 0xd2a4b1c2e112c6 0x37bc4124acb8446 0xc3e18784ae9b87) (w 0x258a394c7290f3d 0x27ea4b1c2e110ba 0x3f3c14449fb8a22 0x32d423b8f870666)) (q (w 0x180c7dd89810a92 0x258c16f89fb1586 0x27ee2a88b5505c2 0x1e7a548cad31521) (w 0x2a462888a91192e 0x233a4fdc9fb0aa2 0x258c4fd8ad38672 0x1b1432f4c9785c2)))) (q (q (q (w 0x3bc0c580bd136a 0xdd425785ab004e 0x26d62a880310b82 0x1b1405e8a9d095d) (w 0x161c32d8c0d0cc6 0x36224daca93136a 0x144464b89b5088a 0xb7c4fd896305c2)) (q (w 0x26d454b87f2936b 0x6c24dac9fb0a22 0x14444da879f028e 0x26d64b189fb0aa2) (w 0x1b3c128824b1abd 0x1e7a54bc60315c2 0x51c2888a9d8362 0x2a4c54b8551192f))) (q (q (w 0x27ec4da82e10672 0x32d47d849b592c6 0x614579816b1982 0x15242a685871eca) (w 0x2d541228d1d0e6e 0x38843cf49fb8aa2 0x27ec6afc79115e7 0x27ee2a882e105be)) (q (w 0x1d743d4856b0f3d 0x1524203844102a2 0x2b0c7dd86031302 0x2d54170851113f6) (w 0x258c4da8a910aa2 0x1544579456b8aa2 0x15ac4da8ad30f22 0x2a4a4dac2e112c6)))))) (q (q (q (q (q (w 0x15aa4fdc339152e 0x15444da8963192e 0x22aa2b5c2e110ba 0x2b0c7dd44d589aa) (w 0x21dc3f4496396aa 0x26d65d8835090ef 0xb842b584d50f3d 0xb844ea856a85c3)) (q (w 0x13567da8a2c85c3 0x28aa2b5c6eb1001 0xebc6eb87330cca 0x152e2a8854a8dd7) (w 0x1e624eac2e10f29 0x28ae3d187a50dd6 0x3f2a548ce710d79 0x33341af4a9780f6))) (q (q (w 0x1f4229dc53b0a7e 0x14fe3e587431c8a 0x3f0423e8a6709dd 0x2b4e13e8c5694cf) (w 0x4e40a08f0105ee 0x26cc2e187951b13 0x5946d049b39f72 0x36846c487829b43)) (q (w 0x14444d98145048e 0x2b345c047838a76 0x152c17087829367 0xdfc46c816a8f07) (w 0xbd44d981bf04fa 0x29743c14b8185ee 0x5823c1c54b0a76 0x152c29d8d898062)))) (q (q (q (w 0x388610d89b49bdf 0x1cdc1af84771ef9 0x334431e4e3d9c42 0x28e46d0816b1d82) (w 0x14445da8e3d04fa 0x2ce40a2853b0272 0x5041708def0f2a 0x14ec52e8fc10272)) (q (w 0x1d2a5dac7830a96 0x28bc16681451212 0x1f8440e8b390f76 0x1e0c3c88bb50f9e) (w 0x504170851114ba 0x1e0e2a5853b0272 0x5041708b810f29 0x1d32517c54b0272))) (q (q (w 0x6bc103822113de 0x144429f870705ee 0x30ec3a387910962 0x299c0a28a2f0f22) (w 0x12c423e854707c2 0x50417085110f06 0x1eac2a5853b0272 0xbdc56982f48a77)) (q (w 0x3e3c26284508a7f 0x2f3a228c7a91f66 0x22244884707830e 0x103422885648e8f) (w 0x2882228c8c90812 0xebc39983f7088a 0x2886076898e8f07 0x16c70e4a2f8312))))) (q (q (q (q (w 0x208a52ec8711672 0x153426a4a678e66 0x1356288853b0b0e 0x1cdc1238e450e85) (w 0x1f2c2a885470fa2 0x161c2a682e10a22 0x32cc39b4ad38a76 0x2b4c5f985510a8e)) (q (w 0x135429d85870a9a 0x18f451c816095a7 0xf941f08bf30062 0x13544ea85510a8e) (w 0x2b4c29d85870a9a 0x14ee502879e89ab 0x152c2a8814b1489 0x2ec41a544d589aa))) (q (q (w 0x2b3470e89b2948b 0x208c375882495a7 0x190c3cc84511056 0x12a44c744518912) (w 0x2e06703817f0dd7 0x13542a8851108a1 0x1c945ab897a88a3 0x104418889b70b02)) (q (w 0x1f5c3e883af12ee 0x1f2c3ea87db0f92 0x15943fa47258b1a 0x171c62b8218936f) (w 0x61c25785ab0042 0xcac58b4bb586fe 0x2c5e59e8bb515a6 0x2c5e58b86530d59)))) (q (q (q (w 0x8e410d8a051b85 0x171c0b581bf03fa 0x2b4c0c38d8f0b5e 0x2ed60bd8efe83fb) (w 0x5ac19581fd136d 0xf941f38b3d176a 0x12c457b849b0942 0x190c2a88725162e)) (q (w 0x61c2d641fd8a22 0x33b40b543e786fe 0x2fcc1f38ad30656 0x190c288872503fa) (w 0x11442a884d505c2 0x1aa43eb41fd8a96 0x1c963e587d50fb6 0x1fec3db8c1f0ec9))) (q (q (w 0x1aa441249b78fba 0x2c5e2b2882b1046 0x1b2a5e7c4b10af6 0x1aa43d24c1f87de) (w 0x20aa62bc7ab0f46 0x2f3c4db46b78d6e 0x3bc32c8655061e 0x29744548b6b05ea)) (q (w 0x1ab432a8f00861f 0x2f3e170857b0e4a 0x2f3c2588b17136d 0xc43c8830f145e) (w 0x15440fe857b0e4a 0xb8426a854b08a2 0x5fc15e430f8a22 0xc3a4dbc2830e4b))))))))) (q (q (q (q (q (q (q (q (w 0x1b2a0a0c54b0282 0x1f5c3e887910bf6 0x1f2c3ea87db0f92 0x1b2e56a816a861f) (w 0x24423eac8a90e8d 0x9c25786570272 0xc3c1bf85ad0d5a 0x2fcc09986cb0faa)) (q (w 0x1e12187c551061e 0x7f40a0830f0aa2 0x13542a582e108a2 0x1fcc2a88a648283) (w 0x50626a85110282 0x20020fec14b13ad 0x14ea187c14b08d2 0x154418785110296))) (q (q (w 0x13542a581410f3a 0x11142888fb28283 0x5042c3854d145a 0x27345b08564861f) (w 0x200473887fb0fee 0x6a410944518fea 0x19c6338884288d3 0x151c1e684511456)) (q (w 0x1a542a885870a9a 0x190c26a8141061e 0x313a0a0c79d0a22 0xc3e1a6821b05fa) (w 0x2332228c2cd1266 0x18fa26ac3e507b6 0x245f680811f72 0x904109821502f2)))) (q (q (q (w 0x1f0a3c2cf8b02d6 0x1f5642087e908a2 0x22f44fa8a3b0569 0x1eda488c8210f7a) (w 0x1f724ebca0108a2 0x244648889d71402 0x1ffc4ebca011051 0x313a3eac7d51222)) (q (w 0x1e143ea88c10646 0x15ec130827d050e 0x153423e8e070cbe 0x13542a384770906) (w 0x14440e685511f22 0x1e164ea81410a96 0x24ca3eac2cd1319 0x27bc3de49118436))) (q (q (w 0x34e4159498d8f8e 0x1d7c5dc85649457 0x2ec45158a3b8f7a 0x1ed47d689649457) (w 0x984515ca2b0fca 0x151c23b84830cbe 0x14443c880311f76 0x15447c88fc10f0a)) (q (w 0x17a44c04a658282 0x4e40a582f71f72 0xc8c7dd85470a9a 0x3f044ea854b14ca) (w 0x29960a085511f22 0x2c05883b104e5 0x41c45484f709f2 0x190c17e831105ea))))) (q (q (q (q (w 0x1e5c5d8834d04c2 0xc449c8a2b0ce2 0x152c17085110f22 0x15447c8878513aa) (w 0x81a005ca650282 0x299464b40b19876 0x2e2a5800b0aa2 0x9ce23b84831c0d)) (q (w 0x2c1418f010a95 0x28043eb400b93aa 0x17cc10d8df289f3 0x19c61ed83e50e6e) (w 0x1e162a38af717fd 0x291c3b644d589aa 0x1cdc338821b02e2 0x2ffc2a387970f26))) (q (q (w 0x2cf455880cc8ce3 0x211c24d8ef107ca 0x1e44338897f15ee 0x1e547e084d50062) (w 0x50400585511f22 0x1544288872905c2 0x15443c2800a819b 0x1d0c54b879089ab)) (q (w 0x13e439b814b048a 0xf941ed85f3035e 0x1f4c3d987d109aa 0x152c17085110f96) (w 0x3340a085511f22 0x1ab46648f00819b 0xf6c2f7895b0962 0x1444066878507ca)))) (q (q (q (w 0x15447c8800b0a96 0x3de45e5400b8282 0xf941ed85f31b06 0x27541398547019b) (w 0x1e7400581410aa2 0x50648887368017 0x80400a80470375 0x1e0c2f386b10626)) (q (w 0x354056834d0dfe 0xb343998933056a 0x11f42bd82610f46 0x5042a4854d1f0e) (w 0x1e5c3d487790a22 0x1e642a8800b05c2 0xf841f28a62802b 0x2b66778888808f))) (q (q (w 0x5ac2e18aeb0c7d 0xd3410d82fd1682 0x120c7c3827d06a2 0x204c16680470a92) (w 0x144400a881d0fc2 0x562a889d50016 0x15ec22881af0bcd 0x11e39984450cb6)) (q (w 0x154428880150e51 0x2d5452840158f26 0x161c554854907c2 0x1ca42a8800b002a) (w 0x2b0a00ac5110aa2 0x215a0a0c00b0aa2 0x233422083c5048e 0x5720ddc6031302)))))) (q (q (q (q (q (w 0x15240dd82018062 0x6ee0058b5512c6 0x1142170c30f06a1 0xc4e3d4830f839a) (w 0xf863d28c5513ad 0x1e4c28883130f22 0x5044ea87990376 0x563cb8551002a)) (q (w 0x5ac0df8cc11589 0x363c2e085c90766 0xcbc569818707ce 0x86c747853a8377) (w 0x28ec1f08bb106a2 0x6ec3c880311272 0x159c53388128377 0x32a420384af088a))) (q (q (w 0x173c120863f11fa 0x2b242888c7302d6 0x1a82189c3770b0e 0x209442480470cca) (w 0x204c4118829117a 0xf86042802c808f 0x11143998a01106d 0x6c426e80e7095e)) (q (w 0xc4c0238fbd06ee 0x2a4c0dd879915a6 0x540058541065e 0x1d7a023c51113aa) (w 0x12c426684af01ce 0x1f043998565088a 0x11c3dd87c50f7a 0x2a4c56983770f32)))) (q (q (q (w 0x275400a8541065e 0x28aa023c5110016 0x1e8c3ce873314b6 0x1e4401889390b0e) (w 0x150428881bb008e 0x2c00a89d51526 0xea426e89b4808f 0x8fc0d481a70136)) (q (w 0x180c10d827d02d6 0x233462782f306ee 0x6ee19781cd15a6 0x1ea2189ce2115c1) (w 0x28043e144519e7e 0x1e6418984510f7a 0xf140dd87910062 0x14440238acf1a1e))) (q (q (w 0xcbc54985410a8a 0x1e5c005801513aa 0x32445c88b44802b 0x27f45ac4047864a) (w 0x18cc3d141bb864a 0x1544192843a8627 0x275400a8511153a 0x233a21dc5510016)) (q (w 0x23046654451864a 0x10ec01884510766 0x2c4ea8015064a 0x14440fe443b8aa2) (w 0x51c00a843b0aa2 0x26020fec0150876 0x230221dc603196a 0x7345ac8c4f04fa))))) (q (q (q (q (w 0x213c4f54451864a 0x6ec277891508b6 0x120e1928f8705ea 0x135632a85e91bc1) (w 0x9f40ad8d111995 0xc42a88b550906 0x275400a814108a2 0x5060fe85510016)) (q (w 0x2d64627827d117d 0xb2228c325039a 0x126c25483a9034a 0x135451986c50cb6) (w 0x52c55f809b0122 0x5ac1bb80370272 0x1544780827d1112 0x2b3c4fd8a930a8a))) (q (q (w 0x5046878451064a 0x2c4ea801503fa 0xde2a8815c802b 0x2c00a86791172) (w 0xf9457b885c8283 0x19e44ea81411bc2 0x3a2a0a0c00b002a 0x275400a8141065e)) (q (w 0x26c443840158016 0x3e744e589131672 0x3e144cf898e8283 0x1b245c041fd830a) (w 0xdde14188c71446 0x1d1c71380eb0249 0x28bc0fe8f2106ee 0x9cc2a8854907ca)))) (q (q (q (w 0x7f42c3814083fb 0x50600a89d50016 0x7f61978d8314b9 0x5400589d50282) (w 0x9cc06685488283 0x27540fe8551002a 0x33600a800b0282 0x381c42e849f057d)) (q (w 0x3344ea86790506 0x1ffa005c00b002a 0x846cb401592da 0x5066cc86f0819b) (w 0x1d403d82150f21 0xdde7d2879284e7 0x5aa228c24b0c25 0x228c5a144839f86))) (q (q (w 0x32143ce449f8cf2 0x13563d187991b6e 0x121c33080b7019d 0x14ee33d86ac89f3) (w 0x1e743d18fbf0f29 0x8c0c845418f32 0x152615285bc8a8f 0x152e1098e5f0429)) (q (w 0x17061d78e031011 0x213a2e4c5510f35 0x361c078816b063e 0x2fe46b682bf057a) (w 0x164c24c46339842 0x7346bb85f68b27 0x131c26587128cc3 0x132e10d8f50898f))))))) (q (q (q (q (q (q (w 0x89610d82251ea1 0x132e1a78df50995 0x572338cb250d59 0x9dc6d447378286) (w 0x2a4034815c8e8f 0x159c1eb862a8f07 0x172c5a74785882e 0x159a3e9c6af0d5a)) (q (w 0x56a204c4090a2a 0x15647e7484f9ac2 0x24465928e32917f 0x10142d685ed0b15) (w 0xc00380f09227 0x258e3088bfc9273 0x25b652181f51371 0x18aa4d8c4bb0ac1))) (q (q (w 0x182436949b58bf2 0xa7c08180d093ab 0xbd402881430902 0x275e08d800705ee) (w 0x206a020c3a50081 0xc5c6fa49fb93de 0x28ae201821693fb 0x244e107820d1225)) (q (w 0x3c92517c11f17a5 0x28ee30586ed03e2 0x1f8252dc18310d1 0x2047614a6596f6) (w 0x2a5e7798d4694cf 0x3d3254ec0cd01e1 0x2ac616082bf0306 0x1f8a561c1850b59)))) (q (q (q (w 0x1eb43f44ac5816a 0x324c566866095ab 0x2ba258bc5530a9e 0x31ac24c4ae99152) (w 0x15bc3694b398572 0x2d3e5cd8b0e9683 0x10bc58085c314a1 0x2c8a217c35906ba)) (q (w 0x112427d4b019d2a 0x2d662b986ae9647 0xf125c0c0f90f51 0x304c5eb4b9b87b6) (w 0x255c3c84bb98476 0x1d8c06d87b49797 0x2ec65d88fac979f 0x2dca5f6c2210ead))) (q (q (w 0x1e8a5b9c6af0b9a 0x1d417c879510fe 0xbdc14683bb00c2 0x1a141af83bb16ee) (w 0x7cc10d86ad191e 0x162449b823b0f22 0x2431e81e9191e 0x172c5b98e0112c6)) (q (w 0x323c67842f98d5e 0xeee31e89e31b36 0x1a141af83db070d 0x1ec403a86cf0da6) (w 0xeec3c8821b0b96 0x24dc11d86af05f2 0x7a44b18c8f0b12 0x31b45b9863d1c02))))) (q (q (q (q (w 0x8ec0f482f90776 0x38044b18c8f0c7a 0x3dd43d042f996e6 0xd7c1ed840506c2) (w 0x323c36786d30d0a 0x1e4458787b100ea 0x86c35785cb0b5e 0x7a42c489370476)) (q (w 0x38044b18c8f0c7a 0x2a4c48a43bb96e6 0xa3417b86d30a02 0xbe400283bb1492) (w 0x38044b181e9191e 0x1abc2e58b730c7a 0xbe40b480f885f3 0xeee224849885f3))) (q (q (w 0x192a17cc06505f1 0xbf41a647b18892 0xbe437d892290ff 0x1bee3018cb485f3) (w 0x248e2f783d91465 0x281a5b9c23b18a1 0x1b4a5bbc64d04c2 0x184449b8d7503d6)) (q (w 0x15f474d859697f3 0x9843264bfd8ffa 0xcb45b98b7697ff 0x2fe43fc857d17fa) (w 0x1abc2d785cb06be 0x2c745c2816b0fee 0x1ff42c486850cca 0xbe403286ad0cf2)))) (q (q (q (w 0x9ac544864c96ef 0x2fe617c8b770f6e 0x159a451c8a31165 0x2b0628886c51582) (w 0x2ff6369832d1c01 0x2ff42fc86c7169d 0x2ddc3438bf90f96 0x2b025a7c2f90ffa)) (q (w 0x15440b587f50b9a 0x1fc4364868716e6 0x376412e85968d93 0x1f2c3fb86c90f5e) (w 0x1ff45bb806517f2 0x1fd2364cb4f05f2 0x1ebe2968c3115d6 0x1b2422487f31166))) (q (q (w 0xbe43fe86650c96 0x1ab45a786c50a22 0x1fdc42e87fd0afa 0x2e6a364c06505f2) (w 0x17bc02f893f1146 0x1b243fc89370c06 0x1ebc1af48a385f2 0xf6e28883db1736)) (q (w 0x5ac2e68a691901 0xf6c36982fd03d6 0x17c45186870d0a 0x180c3ee89370bde) (w 0xbe617c86c90ff2 0x19417c885d0b11 0xf6e1a8879685f3 0x1692364c177195d)))))) (q (q (q (q (q (w 0x2df23d7ca15072e 0x1a6434e864b17a2 0x1a76224862d0b5e 0x1f72451c1a90ba9) (w 0x22141a849379d0e 0xc3628f830c910b 0x3412534c5530f31 0x1646ce894d1ec2)) (q (w 0x16145db8be9162e 0x2b060e6854f0aa6 0x2bae6998e2b19ed 0x3aa258bc1af17d1) (w 0x230410b4b4f8386 0x2dde1968c2a9183 0x1ab42b68b8b1305 0x11244a38fb28adb))) (q (q (w 0xfca4a3c79b0f4e 0x251c6d345c18b82 0x15442a78947865a 0xa7432f4b8b8aa6) (w 0x3dec1aa4bd1854a 0x23a5fccd6f0e0a 0x23de47b817719de 0x1aba5fec31f17f1)) (q (w 0x335a594c2c11652 0x170c31f4c138c6a 0x30c67b8879c9857 0x1de43cc879f0f4a) (w 0x31ae012838298ab 0x2dca64bc03109d9 0x17ec35f4cb59dce 0x33460aa80309993)))) (q (q (q (w 0x294c061850b08bd 0x9f47b082f50cc6 0x8542a3821299af 0x33b657e885c8a8f) (w 0xc44055c0ab0db5 0x8a41a682b3056e 0x2aa36dc351045e 0xd3415982b70526)) (q (w 0x2ae1a8822f0452 0x3bca114c1cd05c1 0x1bdc3154293830e 0x2a0a170c41f1cd2) (w 0x5a474846f78b62 0x3416734874899ef 0x31aa54bca970431 0x30ac10b85a9072e))) (q (q (w 0x1922d4c5c302f6 0x197a687ce331726 0x59c13e853f1932 0xebc2f240938126) (w 0x326638d863e8bcb 0x11dc28280c308bd 0x14162e68ddc88ef 0x34e617981cd0b0d)) (q (w 0x236410b89a918d5 0x1ed24d4c16b1a0e 0xebc27d4c6b8e82 0x1e8c3d384491a8f) (w 0x1c4a6bac7990f3a 0x1c4a6cbc4b30972 0x1eea205c40f0816 0xc14361440f96f6))))) (q (q (q (q (w 0x366e33386bc9b33 0x2d426d3c58517d1 0x1b625a8c60b174a 0x165218cc3190636) (w 0x15f44f284b104ba 0x12945da425d86d2 0x2df43ce431b941a 0x1ef445e82b4974b)) (q (w 0x59430888f49b53 0x37661aa88bc9b87 0x2fd26f7c9d3040d 0x130c4f94df38482) (w 0xbe656382f893e7 0x277c118822b089d 0x394c4bd83b50a42 0x23ac734841f139a))) (q (q (w 0x1eac3d383ef0f46 0x1cf43d287a10f3e 0xf040e785f68457 0x113e23d8142876b) (w 0x380e73e81a91131 0x21a270ec12505ed 0x38860e682150342 0x38f636889c5161d)) (q (w 0x324a729c0e51d11 0x2240408bf50b12 0x397e71081cd047e 0x412060c0c10a65) (w 0x3124400409d813a 0x211c73645339056 0x135c71a80f0908f 0x39a62a880f09893)))) (q (q (q (w 0x6a43644e6d82aa 0x39c613a8283125a 0x3402743c34f0f2d 0x24b42eb835b0746) (w 0x84a680c2750506 0x3a2613a8e851962 0xaec13a814102d5 0x364464b4e719ce2)) (q (w 0x10544da4d918946 0x13b44558a690da6 0x26d42728160936b 0x1aac49687a508fe) (w 0x6a4120873d0d5e 0x86c48782ed1e16 0xa0c75988c1019a 0x39469682bb04ea))) (q (q (w 0x3e52066cf4d01da 0x574050832f0a6e 0x2e0412d40a1849e 0x1e72272cd5f0d2a) (w 0x1e9c3cd89b596f6 0x5940d684e50142 0x572050c3a30962 0x7d417b86d30272)) (q (w 0x13961968783121e 0x9d42728d7f1995 0x964497815a89cb 0xcb458f8ef71996) (w 0x13960b584e502c2 0xa0c1d1892d0142 0x3b469682bb01aa 0x3441cf80cd0036)))))))) (q (q (q (q (q (q (q (w 0xa047a680e506b6 0x174427240a184ea 0x28435686af1b26 0xe7c066801b1a5a) (w 0x9d47a680e506b6 0x162463a89468143 0x364c2e885c502d6 0x153c2a986ad0d5e)) (q (w 0xd641ad80a11306 0x3b413a828304c2 0x2c1c5c540a19e9a 0x1e8412e87a2873f) (w 0x2d62272c7a70f36 0x2e2e66589478352 0x283e2c58a0f09c9 0xbb42f88eff0b11))) (q (q (w 0x1a141af86090da6 0x5ac5348a0f0ada 0x9d413088ab073e 0xa407682bb01aa) (w 0x1cfc058456d8506 0x22ae48189228163 0x5346c9835d00e5 0x2c445580a90b7a)) (q (w 0x17342c48be9035e 0x154c0b281a90b8e 0x9d4141892d0a9e 0x1ec43ce48ab8f22) (w 0x16f4332879b0f4e 0x5ac0e38be90af6 0x34b4076801b1156 0x9d4050856d0a9e)))) (q (q (q (w 0x154c0668f4d0506 0x1e94620873c9157 0x171c2c48ada9207 0x3bdc1ae816b078a) (w 0x53c2de81251b26 0x39414088ab0c66 0x24b42a9854f01da 0xa0c7a680a10ada)) (q (w 0x3ab43f8456d84ea 0x1394455c7f30ffa 0x154c2a785bd0cca 0x1fdc6be87f0941f) (w 0x1fc63f987fd0ff2 0x15b42c585ad141d 0xaec06a828304c2 0x15b67a6802901da))) (q (q (w 0x1d743cf84bd13c9 0x1e843cd80e501aa 0x283e7a6856d01da 0x283c56dc4f11ac9) (w 0x1ab433286409d17 0xf241ae84ed1d1f 0x35442b48407080a 0xa469680d504c2)) (q (w 0x15b42ad80e50142 0x3a461418f4d01da 0x3a3a476c8ed1041 0xa0c1308e910962) (w 0x3a3e14187a71d16 0x2034626855713f5 0x1b423fec7fd104e 0x3354342896f1622))))) (q (q (q (q (w 0x1eac2ad85891e12 0xa0c74780e50142 0x15b47a680ed1d16 0x1734783816a901b) (w 0xe3c2ff8fa293f7 0x27bc2b38bbf1c5a 0x2c8205ac517016a 0x27bc05a84b108ce)) (q (w 0x164c32840b58d66 0x20943f184491c1a 0x1e843ce80b5100a 0x353c0d782ed06aa) (w 0x34040b281930352 0x24b42d787fd13f6 0x3a3c745880d0d66 0x28406a827504c2))) (q (q (w 0x3b42c480e50ada 0x1e4450782831e9a 0x2a4c09240b5819a 0x3365838add1166) (w 0x119e3cd8b7b0f4d 0xbf473945938506 0x27223fec10705ee 0x159c20384050756)) (q (w 0x1ff663c85170ffa 0x1ff441387b11009 0x164c25886ad0cca 0x354141855b0f3a) (w 0x39401480ed1a5a 0x1ab425881728b27 0x1e7c3d3864d0cca 0x71c06685930aae)))) (q (q (q (w 0x15ec2c5816b0b7e 0x2d42d685ab0b8e 0xa0c13080a10ada 0xa415d82750502) (w 0x2cec3d540a19e9a 0x1e8c05ac7990f4a 0x13962728798819b 0x19942b6c6410f4d)) (q (w 0xfbc31345938d5a 0x18a23d8c7a50f56 0x1ff63d287ab07de 0x752406c3690775) (w 0x1f7a0eac0a903da 0x2dda4e4c7eb14ca 0x240c3cc453d8a7a 0x88c3d24a0f8e7e))) (q (q (w 0x2b7631687a494cb 0x1ab422684a30f35 0x165c332866d02de 0x30cc475864d0ca2) (w 0x3a243c881d90f4e 0x16243d0816b038a 0x343c3d585af0b9a 0xaec13a8261125a)) (q (w 0x11614180a1008a 0x17433285f30c81 0x7144ac8a430d9e 0x594308832d0866) (w 0x9843d3804501f2 0x3c2022c0a10506 0x205a0b7caf715fa 0x364a0e2c81b185e)))))) (q (q (q (q (q (w 0x3e8a226cf031626 0x19063f188250d6e 0x712336ce2d1049 0x8620e2c64f0892) (w 0x23ae05081cb0576 0x1e643cf8c310ef1 0x1547388baf065e 0x1e94050800311d6)) (q (w 0xc0788555008a 0x3c42a882810142 0x1e4414080a10006 0x28415d86f091d7) (w 0x39c40504b118f22 0x16246ce84e49627 0x2c4417789590636 0x3a415d80d50506))) (q (q (w 0x1e4458980a111d6 0x50c01880d08637 0x23ae35785d11526 0x23ac0b7854513ad) (w 0x5940288c910d0a 0x2b3c08d895905ee 0xd746c848eb8006 0x5be001816f06b2)) (q (w 0x5ac0d48ccb0401 0xc6c0ff82750c2a 0x17142b649d78d5e 0x199413089d706be) (w 0x5bc35786ad0d0a 0xc6c0ff827511d6 0xa0c14080a1008a 0x1824064816a91d7)))) (q (q (q (w 0x1abc36988eb160e 0x9d40b786ad0d0a 0xa04050831b03fe 0x32428887288193) (w 0x30ec6f740c9808a 0x3c0c578879e82df 0x342475c0c90a22 0x50c35681030902)) (q (w 0x40e13a8281089a 0x46c081805105ed 0x80406480a111d6 0xc6c0ff81a906aa) (w 0xa0c0648275125a 0x318425685ac80a3 0x1136066879e8207 0x3404001858b0205))) (q (q (w 0x28415d828300a2 0x189a028c0c9008a 0x16bc3d2879f18f6 0x1742f985f90207) (w 0x24b402881d105ee 0x28413a82830192 0x2e4c6244051808a 0x1fa4145834e8193)) (q (w 0xc73680508517 0x3c5a475c2810142 0x17e41f781d11572 0x1e5c3d58223183a) (w 0x35c4022831b0f4a 0x14406486ad1e06 0xa0413a80a10006 0x3b6a475c8eb0506))))) (q (q (q (q (w 0x3c0c47584850236 0xa0c06486ad1b26 0x28400182750502 0x16bc62240c980a2) (w 0x54c0aa86af0e7e 0x1b4c2fc8e6909ce 0xc6c05080030502 0x15bc0648051008a)) (q (w 0x1554078405180a2 0x1132064c0030062 0x1e1a08dc6af0b5e 0x46c226c2fd064a) (w 0x46e022831b00a2 0x28340b5832102b9 0x113408d8c230b12 0x14417782ed0062))) (q (q (w 0x9d4022831b03fe 0x12c477d411b8506 0xc6c0ff80c90236 0x1ca208dc2810142) (w 0x23ae3cf844d9d3e 0x144064811b065e 0x284022831b03fe 0xbf43c340c98502)) (q (w 0x39b402880450636 0x32414080a10006 0x14674f879e808b 0x3263fd8df50fb9) (w 0x209208dcc470fc5 0x1eaa18dc9671a8a 0x1e643cf8797183e 0x1442b349d78f4a)))) (q (q (q (w 0xc42ac80f09573 0xaec00186f115e3 0xa0405080450aa6 0x256476a8af09623) (w 0xc58882ed05de 0xa0405080450aa6 0x2c4c5348af085df 0xc02283ed05de)) (q (w 0x572022c2810142 0xc42e380a18d96 0x88c73742ef8aa6 0x1dc43b7877712b3) (w 0x202c4ac880895e3 0x27bc6b249599022 0x2bc44ac84bd0f56 0x154c2ac83ed0c82))) (q (q (w 0x7444958c228c83 0xbbc2c4864112b3 0xa0c13a8791158a 0xbbe2d785530062) (w 0x154c1778d7f0a45 0x56c0d286ca85df 0xbbc2a980310582 0xa0c496804504ea)) (q (w 0x238468042ef84ea 0xbbc0e5808b1daa 0x20b45eb816a85df 0x148e13a81cb0116) (w 0x19061608d0f031d 0x154c01882750141 0x148c0188633172a 0xa0c2a9855905de))))))) (q (q (q (q (w 0x11432040a184ea 0xa0c13a8b950006 0x18f42ba815e85df 0x308462c823b1d82) (w 0x72c5d08f5d0d96 0xa041418b9505de 0x289a177c04504ea 0xa0c7ae8141030a)) (q (w 0xb02291c04504ea 0x36b47414633808a 0x11414186418c66 0x1e9411187fc905b) (w 0x24b42d787970f22 0x1e423fec2750506 0x1ff45a28d7f09fe 0x63c496859f12b2))) (q (q (w 0xc13a828302da 0x148c41681650142 0x28602282c105de 0xa0c0b58b950c81) (w 0x1e42177c04504ea 0x17c227fcaf317f2 0x2ff41674523839a 0x13fe6dc84fe8c83)) (q (w 0x12ec2ac8d051015 0x90c2b3856512ce 0x1b4c2888d1d119e 0x15542ac800a8ffb) (w 0x1c143fe8668905b 0x196c27e87348cd3 0x8f436447fd8a9a 0xccc4acc16b125b)))) (w 0x19a63348af1866e 0xb0407280ed1cad 0x2bce15e89450a22 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(5,1094496220117393614),(8,15089796983700009967634),(10,9298276038911934242894),(11,98531217830747915955060808),(24,15033811097),(27,118210386165912),(32,977373488317800582),(34,1121499123834839191),(35,9335151511563211907259),(36,262470492258855283224249696326),(38,139104395731117),(40,138553499271261),(49,824254949345083530),(50,136905372786904),(54,9334975834338937225364),(56,139104933027954),(65,76473745668175471400419480),(72,113261375783055),(73,604188189569231917139658973359),(77,1080987069898670224),(78,7969682573058819367055),(80,9298280512273448853643),(85,34458555115943455212625958),(86,73449143430113391803678854),(88,8855365002466603425834),(90,9298239990317062094945),(96,981883135527706767),(99,76170591646365303897948316),(100,8855365002462174347311),(102,9298240005716868661345),(124,139104932995244),(127,138555109793889),(129,1080992018707628140),(138,3062420740409147867142),(140,120407060603014),(141,8265006121920630620221),(144,1085497268139008167),(152,1139545409590984885),(153,1121523315976626345),(160,842269349196906635),(172,563003285842878489),(177,222104838832168),(183,1080977169930641450),(185,131955220553816),(186,10847144907794660253719),(203,35364179619045444489150503),(204,108807751488354105707528262),(216,9150666037730405523548),(221,76472601740338977031028882),(226,599233709217874405780867440690),(228,16309379303),(234,4746598883509989897574609851596936),(239,68725987041360),(241,1866202061346350925282251137851418),(243,299614435835041842712264810553),(254,1139544308938367133),(256,123158188638364),(257,1089975026156232870),(274,1040432126820229137),(276,1058448728513847352),(277,623994928667409467766488563798),(294,132503030833168),(299,123154966913112),(300,8855504605810728960144),(301,1080969475564880016),(302,75259875504089410138923030),(303,8855301946026721869968),(308,17833685210871661313736710),(312,34456378341592113233592338),(313,792726998207307791),(317,102816485187731),(325,9298239982623769100336),(328,4169401059854355226653),(329,1040445325121503367),(330,35738087718941),(331,297140974715081595626671513649),(332,79169199677487),(355,36573105438660073663946796),(359,824257699600760999),(368,76471679376073006422294545),(369,34760565358550211042435099),(375,9298280512273448853676),(380,76473745654670719161204814),(390,1094443435035156509),(391,8670811983989195677751),(393,128657490829387),(396,1747465378990456861),(397,1080987069696835665),(398,131947905613841),(410,106114617548957),(427,220457719136328),(439,76473708765686172778922184),(441,7674777890850203615367),(443,117659959230487),(444,15571026040),(445,8892398125847945208020),(448,9187577560622870315190),(451,69520909405732027682111622),(458,138553499271248),(460,905332936777318548),(462,8486466157489234174016),(463,76473487328187845711339570),(473,9335147007963584495797),(474,1058470171138973835),(477,517963990765715478),(483,1121528812326625449),(487,53332421484570),(490,76171477229706174433812534),(493,12885360688),(496,59848285179029953738506375),(499,1040455773166362759),(503,131957099831405),(508,127549859110999),(511,1761370),(516,53332421501005),(517,1837530776011939919),(519,65893172301802461796417558),(524,1080917242721542161),(526,8043627195683594010770),(529,76473745663672971553325268),(530,139104932995217),(531,116562259992721),(535,76473708761182573151494313),(536,105560700059695),(537,139104395862189),(541,76473708761182573486997692),(543,698116772222091343),(544,1008923428546789520),(545,1080987070167130256),(547,34759827421229969580310534),(550,9298240000220116664417),(551,66498779342142890883367052),(552,9187564032779745763501),(553,102158438020457321854566470),(560,9298140877039728304144),(563,1089988763675459606),(564,1049434931854647462),(567,53332220174353),(569,119311441518758),(571,121510397894811),(577,75264598474125007253766312),(591,76473745663681218024767700),(594,119310837670039),(597,517972787932479526),(602,1824024375511933004),(607,113255738163278),(611,1837521980254421017),(613,1040432126820360252),(615,36271058496239748084465688),(618,8634112174270957936720),(620,824241202966454354),(626,75264561549111112553316374),(636,40546383056589018126502645403584004248),(639,123158255853751),(642,1139547611231821993),(643,8154375214670621786268),(646,837738256274964509),(657,1062978719843836079),(663,1139544312226996437),(664,121510733349021),(665,76170591704876360428765198),(666,72544035688064085943246862),(668,76473524289237686672859340),(669,136905506881749),(670,1139534414541709485),(671,8965964399368870363290),(672,8634058124477018112092),(675,8486322025807343861928),(676,136904298700981),(677,8597218666330316988586),(678,133605831188693),(693,9298086840439994327101),(694,1089999768120098866),(713,9187568548475477622834),(724,596756922740528242234702028969),(730,299616854830509825973505589292),(731,8633923006042299809964),(734,16712106209),(736,70730646913550066519760910),(740,1843286),(751,1134992877668802639),(753,73753441096000287909757084),(754,486447589735653418),(755,481939042305957930),(762,9335174031210683580598),(767,37783101318056363772248104),(768,1116976276981891161),(774,1058458625931321514),(777,9187564032779745624237),(782,623996742093032377854448730280),(786,4464621025927824416824),(793,1121499123834839206),(797,60150922525369571753476231),(800,7121285486199264608423),(816,71032730812568866141888668),(820,76473265823123431350018145),(822,8855446079355061403737),(824,1121515066753458342),(825,1058470171944280203),(837,927820691297132582),(838,1139543762806513837),(840,134702188167317),(843,37783396483988587696324687),(846,4685536234693829617914987982299184),(852,4612194984015730270287),(856,481935743771074586),(859,9298240005718076661856),(868,100617126535337),(869,842272097640358027),(874,213856219643910),(875,4612231017210325950514),(876,213308745809960),(877,309519468376461012179993681958),(878,222652312666118),(879,224851335921670),(880,224853617901608),(881,138553499246672),(882,626471413319574997075018350763),(883,33851841631294956146851856),(884,32038452888361113923944458),(885,8966086009753754329254),(886,129206173704365),(887,3187043),(888,846779546028261515),(889,3186983),(890,8560329705972183711912),(891,4612231016111888195664),(892,3350827),(893,9335137998013873062076),(895,544971292731129894),(896,213310893555784),(897,138544975421531),(898,106115489980585),(899,1040428282691068039),(900,1121529913449144499),(901,3187015),(902,218258695880776),(903,222656742391880),(904,130307833077937),(905,224306009833544),(906,65894353330339971014918343),(907,824241198402494478),(908,76170370064718250629636177),(909,132505379938449),(911,623996742093032377856596476104),(912,927833342123311151),(914,127005875388585),(916,131956429406300),(917,126455515504777),(920,66526963687497),(921,481935743771099215),(922,9003105606939157643476),(923,554663635604325653466427064460),(925,8043483056850581823504),(927,1080969473349263407),(928,72543150055170422816120886),(931,118209782390931),(937,5111761502069724527681246396686384),(941,7895909108658951888924),(947,1117015867252736089),(959,15034196056),(960,9298086840441269624910),(961,4543774792309250267780996622565512),(962,62128917159984),(963,131954280726575),(964,8486484144393913065499),(965,9335174024610325127337),(967,1134992874514653275),(982,508960089509019718),(983,8560329705974331482318),(984,1135039063197024336),(988,9150593984536427307062),(998,7896044216647773003834),(1001,1121528812863643852),(1002,73446708122085550532780070),(1016,599233709661055685144626184242),(1022,1099011914909589718),(1027,8486466127797655748697),(1030,4243215057748434214934),(1046,16309264599),(1048,8929260079443331440723),(1054,9298212975316300472413),(1059,132505983983792),(1060,9150621011627119288416),(1061,9150621011629736509529),(1062,9150666047626010296409),(1063,8265109719559024378000),(1064,1094503917638443206),(1065,119311441690777),(1066,544999334170386520),(1067,1058442681200550027),(1068,79172421296209),(1069,131951059804241),(1070,139104933011672),(1071,3099395317540793450536),(1072,1094475326778589318),(1073,9150666051479267770566),(1074,119311240405195),(1075,71334740879533037279838348),(1076,1058448728514674830),(1077,100617059221639),(1078,100617059246215),(1079,76473524293741835720483018),(1080,1094478076094898346),(1081,62126769504303),(1082,8855419025868775497821),(1083,8855301932278463569979),(1084,129204092354606),(1085,136351656190012),(1086,62128917250065),(1087,12684107832),(1088,837728357784608782),(1089,8043627195683929735324),(1090,4464621021529241034800),(1091,4464621025927287545904),(1092,1094477525801844870),(1093,562985691509096496),(1094,8523328107792261324935),(1095,8892366588004559020166),(1096,574470071142725062103885766746),(1097,1062978716488294539),(1098,1085496714558021771),(1099,139104596893867),(1100,1139543212648366288),(1101,136904768675993),(1102,1139547611231568050),(1103,1139543212648317130),(1104,851266649557827642),(1105,1117024664621465777),(1106,1117024664621293736),(1107,103914385932352),(1108,102814874558598),(1109,73148055830984780174442546),(1110,1040432131049119914),(1111,792729753295634571),(1112,1040432131183337622),(1113,139103053766856),(1114,136345952133207),(1115,136354474958935),(1116,136905573982361),(1117,9298275989428407902297),(1118,9150593972441799458873),(1119,69521204589670402100715667),(1120,869293695874416782),(1121,106115422896301),(1122,1121529912374952103),(1123,103366643826827),(1124,15033139280),(1125,1058448728581857446),(1126,1062978718233223343),(1127,132504104698031),(1128,1139547611231699122),(1129,1094504467595583658),(1130,1139547611231748312),(1131,9150422813660022513722),(1132,1085494517078286505),(1133,103916131229862),(1134,8523265060698026549423),(1135,1044962120432017583),(1136,1040432130981970062),(1137,1134992872366907451),(1138,68723839205405),(1139,544997684231585830),(1140,128650578813027),(1141,1135039062526869710),(1142,8634112177563386011744),(1143,116560246309013),(1144,100616656593031),(1145,138542827659312),(1146,9150670557827942449320),(1147,510089633608674139846841860230),(1148,869297544702107818),(1149,102816619372691),(1150,132505715417264),(1151,1135030266030686301),(1152,129206173802669),(1153,1080943082386087984),(1154,481918149437284378),(1155,9298212975321669664815),(1156,35737886384145),(1157,1135037413930442924),(1158,9298244509318241452204),(1159,98967926169768),(1160,9187564043223428407462),(1161,599232802154984686535585423531),(1162,119857237680263),(1163,544999333096259609),(1164,138555109056627),(1165,1053944579265749130),(1166,1116998270905163831),(1167,76169447916702588443394204),(1168,9298212923638247186507),(1169,8707921672962785812686),(1170,8855473044873370263623),(1171,544999333096251417),(1172,3800470679781707800623),(1173,129207784136843),(1174,106115154436265),(1175,1139540460714565787),(1176,129207784038539),(1177,66524816007216),(1178,544997684231733304),(1179,9150512907648506642489),(1180,117657945956491),(1181,9335043359741414219832),(1182,864753254016565286),(1183,1139544862318485724),(1184,105561236906039),(1185,517967838720778295),(1186,139102986346675),(1187,136904298602665),(1188,1139514067670278232),(1189,139104060407989),(1190,103915594293390),(1191,96218677321870),(1192,1085496717980852429),(1193,1139544860908855477),(1194,517946946456313882),(1195,486447588594638895),(1196,869295345477476524),(1197,15033139288),(1198,139102986403949),(1199,139102985756733),(1200,977391631870533798),(1201,1139543210836074669),(1202,463901551636135983),(1203,1080977169931051089),(1204,186372858675272),(1205,15101075480),(1206,1121528813870252205),(1207,1139544860908855483),(1208,130304007086160),(1209,905332938320978086),(1210,4464621029226292117529),(1211,563012083009683516),(1212,83568722632727),(1213,563012083009585200),(1214,7084252354570109820987),(1215,121510599155912),(1216,9150670557827942711496),(1217,136904298930380),(1218,5111781311830288920183047419813967),(1219,544999332425170969),(1220,1058442130840731787),(1221,132506252378321),(1222,9298167919527810760758),(1223,1094477526070509718),(1224,1094477526070542490),(1225,869297544030929050),(1226,139104060383445),(1227,4888595568657767060404891605606545),(1228,100617461899411),(1229,76171182126832587268276284),(1230,1121530462063894697),(1231,118209782145162),(1232,1094498968359362743),(1233,76170923687756981402411164),(1234,563016481593032760),(1235,27506161805062804009533446),(1236,328071086316460095474590004743319542161580),(1237,1099011915513651410),(1238,130304812941480),(1239,136352328237116),(1240,544988887400505424),(1241,73449180359629785277874310),(1242,981847946591658006),(1243,1094501715594895529),(1244,1121528813870252208),(1245,132502963167313),(1246,132505110650929),(1247,8892267458776856535065),(1248,73448995856160252103032966),(1249,8892375597952793968813),(1250,134702725243050),(1251,4464621029226963206169),(1252,73148055830977081713885206),(1253,1099011914909311159),(1254,508966138433773641),(1255,83571004678233),(1256,9187564045424129376432),(1257,131951059410991),(1258,1139539913106628796),(1259,76171182126842490524270639),(1260,9298167939323382210648),(1261,623993417178057513059625566343),(1262,1085494518957400233),(1263,1824026575072108616),(1264,14831853656),(1265,1035925232752582790),(1266,463919145969901590),(1267,68725987016733),(1268,8670987639222433071242),(1269,569517707998579937309006938246),(1270,436896997308817433),(1271,68725987041368),(1272,68723839295544),(1273,544983388365709337),(1274,544997684231815238),(1275,8966176068551625236614),(1276,837765199746654355),(1277,75264524660128214834176180),(1278,563012080190742557),(1279,132504104698025),(1280,62128917282895),(1281,13356163207),(1282,79171347513423),(1283,1035928531555958952),(1284,37481165033591828967596120),(1285,14161469587),(1286,136904701575337),(1287,8855365002466603892783),(1288,1121529913046130869),(1289,73450914556265487358607560),(1290,8560329705974331457736),(1291,1040455772629557383),(1292,134702725243034),(1293,129207784546474),(1294,1121530463808970968),(1295,1139547611231781084),(1296,8966085996559346221191),(1297,9334894773395344654475),(1298,1080992019110232231),(1299,76171514204273412018700455),(1300,1121529911972389045),(1301,932354536085250214),(1302,9298276039463033012434),(1303,8670956106328527200413),(1304,132506990682288),(1305,8707921672962785788108),(1306,1121528811319820457),(1307,1139544312227045589),(1308,132503232192657),(1309,1139539913039290541),(1310,1139544861915750605),(1311,134704335896755),(1312,83571004678224),(1313,1121528814205984976),(1314,9150404799259365310512),(1315,35737819283481),(1316,12282380423),(1317,1139543211641249949),(1318,702611573675876394),(1319,132504104632497),(1320,76473708761179823500034248),(1321,133605831123122),(1322,9298244509318241714380),(1323,9335151511563212128460),(1324,1842040971433844776),(1325,8670811988390866698375),(1326,8965964399369407144070),(1327,1134992874514653270),(1328,76171477315273469722001586),(1329,1085497266527543352),(1330,131945757810735),(1331,842269349196734603),(1332,1843278),(1333,75264524642039040540418108),(1334,1139540462862344379),(1335,1035928531555983534),(1336,9187573055923462873301),(1337,138548934877277),(1338,1139544860908806301),(1339,16711065705),(1340,76171292834334579537576138),(1341,792729753094414482),(1342,544999332492271641),(1343,225331384385924658206408327174),(1344,134697892724818),(1345,563012083009781840),(1346,1139547610761617589),(1347,75264524642109967228846280),(1348,16711876725),(1349,68723839295536),(1350,468430992672743503),(1351,1139543212648267957),(1352,72544183180914497052966990),(1353,139103053611165),(1354,1139540462862213293),(1355,932341341542989970),(1356,1085494518957662409),(1357,1121523315976626377),(1358,64684283645937042022654098),(1359,132506990485680),(1360,1085495067505336465),(1361,76171477315286115515269330),(1362,396364601266618375),(1363,1094504467595583690),(1364,1139544311555875029),(1365,1139544311555596466),(1366,127005875314838),(1367,51132592922694),(1368,842273747377504394),(1369,15033106512),(1370,62128917250127),(1371,1085496717980950733),(1372,1135030266030202960),(1373,65289927314005407328051336),(1374,127008761258150),(1375,1139516821147566234),(1376,8966176092743968186543),(1377,1040455772025577647),(1378,1008911881928704047),(1379,1139543212648243404),(1380,1139544311555645621),(1381,508942496047759407),(1382,846779546028187787),(1383,1058449279075721355),(1384,118207768879242),(1385,8965964399368870273158),(1386,72542633163494654481055808),(1387,4243215057748501389391),(1388,136352328294582),(1389,1794126),(1390,131948375310384),(1391,626472924476808986263375126680),(1392,1139543212648112304),(1393,9298244509318174605513),(1394,8965959893569615552647),(1395,133603213631654),(1396,8966176069101917806726),(1397,614090803558139187331616596134),(1398,1139544862318362829),(1399,16711065689),(1400,1139516821281890479),(1401,626472621544184129378420056161),(1402,37782510950181813489213480),(1403,136903762043084),(1404,1121523315976511686),(1405,8560329705974532849870),(1406,136903761952921),(1407,136905372664009),(1408,76473450479738445022986409),(1409,1139541013624946888),(1410,9335174029561080225960),(1411,1139539913106481325),(1412,1139544860908806325),(1413,1139547609687875765),(1414,134702188298408),(1415,8929070911221921120426),(1418,8117436682278578372756),(1419,8670987648019867975723),(1420,1139540462862180509),(1421,1139539913106366621),(1422,136905372663977),(1423,139104932995265),(1425,517963990765748250),(1426,134702456807590),(1427,132506721845329),(1428,75264192524144450668519590),(1429,1085463728604979342),(1430,136905506881717),(1431,139104395591853),(1432,1094498968963309715),(1433,9335174031210750632136),(1434,616566985867709923647262564411),(1435,139104597278893),(1436,69823804402924402805981206),(1437,4612194984016132972623),(1438,1121529911972421813),(1439,68727597441077),(1440,139104060448956),(1441,76473745663681218024734920),(1442,106115422879917),(1443,8966153550553756844200),(1444,9335174031211019157681),(1445,9298280541963551113388),(1446,1058462474557808840),(1447,1058442131310518414),(1448,626471110792823555704424341674),(1449,1085496716772614289),(1450,1008927827197239452),(1451,1842034374364004401),(1452,16712007905),(1453,9187577560622870315189),(1454,1085494517279613073),(1455,127006881923177),(1456,309521281802277595749064212552),(1457,1121529913046376658),(1458,1121529913046393045),(1459,119859250946183),(1460,1099011913835520147),(1461,1094478076094660755),(1462,66526963753040),(1463,1044962121035997319),(1464,9150666051479267909830),(1465,1085470876840091821),(1466,14026547288),(1468,626472622208523650349258932396),(1469,517963990832963606),(1470,517963990832963654),(1471,544997684231667760),(1472,139104395559032),(1473,1080963428250927248),(1474,139104932790453),(1475,1139547609687883957),(1476,127005875372207),(1477,9335174021312260038825),(1478,1139544311153000629),(1479,76473745654662473696542925),(1480,9335151511563211866289),(1483,136904768463029),(1484,8633945524040772264110),(1485,995415378242396298),(1486,37783396502006285545832488),(1487,139101979648157),(1488,1085463728873414795),(1489,128100688592944),(1490,981847946591658054),(1491,74962367014719950362837190),(1492,614085966415816481548637372512),(1493,1103497919666249878),(1494,68613440138143526198296711),(1496,1116998272919207993),(1497,1058448728716075162),(1498,1121523314097250473),(1499,1094503917571096746),(1500,1085495065290580110),(1501,66526963793945),(1502,66524816048153),(1503,68725651284021),(1504,1747432393037717551),(1505,123709890822301),(1506,35738087759897),(1507,1819489987075645487),(1508,102816485294234),(1509,783685715971620923),(1510,133605831155925),(1511,7084369463005371957271),(1512,133604757184693),(1513,1058449279075868826),(1514,1094503917571219669),(1515,1085463729074946190),(1516,981904030141407378),(1517,8486322025257252274310),(1518,8633913992245169733770),(1519,1139544860908757149),(1520,9187564045425740357849),(1521,1044962122311000233),(1522,968374537145409671),(1523,1094478076094881962),(1524,8670987648019868237962),(1525,139102986313901),(1526,9150233644881339097135),(1527,128107668996300),(1528,136904701575369),(1529,1121529913046163637),(1530,1040428282691272873),(1531,869298644482097320),(1533,9335174016363987919017),(1535,98414076256354),(1536,436896997912551441),(1537,124258908258418),(1538,1094492919233421465),(1539,9150670557827942441133),(1540,8265082710607321956496),(1541,9298023808193931911324),(1542,8966135548799832473746),(1543,563012080190840849),(1544,127005875363990),(1545,72846377854976078946623658),(1546,8523413684433464967302),(1547,69823804979450584575099014),(1548,4280162589091381600311),(1549,4464575989931483717654),(1552,132504104689837),(1554,127008760782983),(1555,562985691509022737),(1556,1139547611231699154),(1557,1085494517749383337),(1558,9335174031211019157671),(1561,1085496717980573866),(1562,1761376),(1563,9187487474335329288348),(1564,79170139185167),(1565,113259361722383),(1566,105560699969583),(1567,463918595744325646),(1568,508963937799503889),(1569,9298140903428007329856),(1573,562985691509047338),(1575,846779546095444138),(1576,846779546095444141),(1577,6936818043812968784040),(1578,1080987070502650012),(1579,9298240005709620797519),(1581,824256600088977543),(1582,102816283992218),(1583,1085494517682217105),(1584,8523413693231168536710),(1585,1094503917571063974),(1586,133605830647955),(1587,1094503917638443174),(1588,1080994218401956011),(1589,72543150100227312495427638),(1590,76473487157030168680571050),(1591,995415378779332754),(1592,6862977020473640075402),(1593,9335169526511208620205),(1594,1139539913509134509),(1595,1139539913509036205),(1596,9298122867041077305433),(1597,131955220553809),(1598,1085495068646342832),(1599,8264979100320718872634),(1600,1139543212648366256),(1601,37783396502000237560561704),(1602,481935193277063238),(1603,481935193277063182),(1604,9298280541963685331113),(1605,117657945514073),(1606,1135026963334570077),(1607,1139547611231781052),(1608,9335151511563211866284),(1609,71032730812578761746538634),(1610,1058470170803527855),(1611,8265118743802991411374),(1612,1085495067773632657),(1613,123709286932626),(1614,1040445325188653191),(1615,1040455770549117063),(1616,792729753027223687),(1617,6899893028269067485329),(1618,788210208870621318),(1619,96217066512527),(1620,96768768532615),(1621,130304208887976),(1622,8892339555409530822808),(1623,100617126535334),(1624,1085466478122492072),(1625,132503232192687),(1626,9187564043223696793773),(1627,130304678682797),(1628,1085496717980590253),(1629,1080992019110371495),(1630,1121530463741853863),(1631,1103484724587069579),(1632,130303873360038),(1633,8633913992795529773222),(1634,623996742129952889802278699058),(1635,4464621031976145002543),(1636,563013732679901244),(1637,139101174456496),(1638,9298244509318174744777),(1639,1121528814205984944),(1640,12953436313),(1641,292766414526455825),(1643,1094498968627798197),(1644,1117013113775595599),(1645,8486371572000851640494),(1646,53332421509149),(1647,139101174366381),(1648,12885393464),(1649,9187460452737296728210),(1650,8597191663976556691608),(1651,1094503917571219657),(1652,133602945179798),(1653,139101174358189),(1654,1139547611231518873),(1655,96768768655499),(1656,1089973376687440038),(1657,1116961433574924313),(1658,4807475826508591366795195292188810),(1659,9335174029561348718773),(1660,684613671599136823),(1661,15772475506),(1662,128104850071694),(1663,9150688559029829476539),(1664,623997044287575755326783643816),(1665,1044958273214808153),(1667,8634098642579275219111),(1668,1103511113872875695),(1669,9335043396576731594800),(1670,9334899240155627520048),(1672,106114953126033),(1673,1008925627905581208),(1674,9298276039463032750258),(1675,1049437680969285774),(1676,517972787999858726),(1677,128106460790951),(1678,139101174407344),(1679,1103514962096447634),(1680,8265123232005697019962),(1681,8744810635517526139046),(1682,468430991934480422),(1683,981899631557959818),(1684,73148498426729119549341864),(1685,74962293209700666021634215),(1686,12282093703),(1687,9187577558970112794791),(1688,9187577558970112794774),(1689,9150666051479267508390),(1690,12952797200),(1691,106110456045647),(1692,8486524694388450672815),(1693,1695834),(1694,8707921672960638042284),(1695,1103480874954039442),(1696,1089999768255258822),(1697,824254950284607626),(1699,481935193411280922),(1700,100617462005907),(1701,1121523862846480534),(1702,16376463480),(1703,9298240006267967209642),(1704,73148277209932459902959638),(1705,1058449279075877039),(1706,981870491076845706),(1707,1058442681200779430),(1708,1008927822968979600),(1709,1085482423054205080),(1710,62871780364736984255660168),(1711,123158255820974),(1712,118209782366361),(1713,8892389116999019921579),(1714,737358),(1715,1139541010403442861),(1716,72543851081002966320513192),(1717,8966153550553756868782),(1718,842273747646120104),(1719,106115422871725),(1721,8929151952371149840465),(1722,8929278093848820244506),(1723,8043694750228364476572),(1724,544999334170386488),(1725,9298194960917522554973),(1726,4243233078744281964594),(1728,102816619511955),(1729,133603213631623),(1730,842273747176325270),(1731,842273747176317063),(1732,123158188638352),(1733,8080516175280025903165),(1734,4464630029828476837910),(1735,8634121186418619629703),(1738,842270998598623371),(1739,1837521980254511180),(1740,563009333223759931),(1741,563016481593196636),(1743,118209782145048),(1744,9298244509318174343337),(1745,9298240006267967250602),(1746,702611573675876402),(1747,73450914551754740368490634),(1748,74961665822243221167030294),(1749,127005875388591),(1750,1040434330542112918),(1751,69823804974949733793865862),(1752,623997044361407791257596911796),(1753,8389369885),(1754,8080516174183870578843),(1755,126457662332999),(1756,123158255870139),(1757,136345952157783),(1758,117655865139292),(1759,134698563764284),(1760,1121515062860415036),(1761,9335169526511208628397),(1762,16309346410),(1763,15503081578),(1764,1135044011537260713),(1765,544983387358937113),(1766,517946396499173398),(1767,1139513522210095258),(1768,120409946644614),(1769,100617059377302),(1770,846779546028318867),(1771,563013732679901276),(1772,74961665804228828026634297),(1773,1139543212715114672),(1774,139104933011688),(1775,8486484121854260568154),(1776,1139544861982597307),(1777,138554573168781),(1778,70729023428980979902242951),(1779,85768014356507),(1780,9150620988537844391975),(1781,1053955568677117978),(1782,797233352721899662),(1784,544997681681260569),(1785,1085494515534741673),(1786,62126769537071),(1787,35738154885145),(1788,1794144),(1789,134702725259445),(1790,9298280541963484004524),(1791,9187577550176570228888),(1792,1121528812863389868),(1793,1139543212648169641),(1794,837769598330101899),(1795,1099011913835569335),(1796,1067480117562171565),(1797,792729753027199111),(1799,127005875183751),(1800,73449143430113391803678865),(1801,98967926202513),(1802,1837537373954220104),(1803,837770148085809267),(1804,1040455772629491847),(1805,74962256293718159898493070),(1806,65893393987035604089716874),(1807,76473598089726430331855014),(1808,1058448728514699406),(1809,468430992672481327),(1810,139100906021032),(1811,133603213631638),(1812,932341891634380939),(1813,8523413693231168536719),(1815,70729798237272470224715911),(1816,824255500577259655),(1817,136905574195431),(1818,136905574064281),(1819,9187573052624927580329),(1820,72846451650961772264423600),(1821,623997044324487282614945054891),(1822,76473487305652255388516522),(1823,1085496717511073962),(1824,508963937799643153),(1825,8966135553199758000274),(1826,53332488609809),(1827,1080987069696835676),(1828,1035927981732978822),(1829,91812912316438),(1830,9187573055923462873297),(1831,579425760714622238660811366566),(1832,963876433397727248),(1833,100615582834826),(1834,68725986951197),(1836,1085473625216540847),(1837,1139543208688459933),(1838,279803768429039432424491483185),(1839,73148683038287243408384145),(1840,136904768585881),(1841,1121528812057993369),(1842,103916399558813),(1843,1139547611231649980),(1844,1013393489176707206),(1845,563012080190840879),(1849,563013731606028348),(1850,481918149437308975),(1851,9335174031210683621558),(1852,9003105606937009897652),(1853,75264524651099022461124785),(1854,1139543212648169648),(1855,73450914551752541345202310),(1856,1062978718233125037),(1857,76171514204273412018692263),(1858,1085468127255675049),(1859,12885393456),(1862,91816201084998),(1865,136904701452441),(1866,1085495617529675945),(1867,3984978655114472939567),(1868,1089973376687399081),(1870,436892599530430478),(1871,138553095626845),(1872,9298276025712023183453),(1874,138544975405144),(1875,138553095626840),(1877,8486339991271142645818),(1878,522480784801194034),(1879,119855156830296),(1880,9187573052623585460403),(1881,100617126535303),(1882,134154512908402),(1883,76171477148609492753850455),(1884,563016480385097815),(1885,3948044634570407501871),(1886,1053939631262097546),(1887,1080977169931051100),(1888,130304678666394),(1889,842269349196734606),(1890,932341891634348167),(1891,75264229273503114548084790),(1892,3288653839),(1893,113809117888528),(1894,1121528812326486185),(1895,599229478014840648822615654546),(1896,932356183070220359),(1897,517967839324987442),(1899,4243192539750297198647),(1900,66497856824778177679360139),(1902,517964540790104090),(1903,131947905613903),(1904,1049431081818857606),(1906,136349643120727),(1907,1121528813870096557),(1908,9298167939323382210640),(1909,436896997912944662),(1910,8707921672960839467182),(1911,1121528812594897041),(1912,1058458625931436205),(1913,932341341542989959),(1914,1824007880823758854),(1916,128105386942614),(1918,9150665977802995195921),(1922,792729753094332555),(1923,1085496717980688557),(1925,824254950418817166),(1926,9187564045425740407009),(1927,846779546565230738),(1928,136905507012789),(1929,131945757900847),(1930,990912328102002771),(1932,1139543210835968173),(1933,1117012564825088087),(1934,1116978476005154903),(1935,73450914529229594131062918),(1937,74962367014719950362878150),(1939,57730870747223),(1940,1139543211641364653),(1941,128105185681579),(1942,8043645193034236928064),(1943,1135044011536818345),(1944,9335174019114981859481),(1945,9150404794861318774800),(1946,9150404794861318799407),(1947,579425459221082137794584117295),(1948,9335169514413695025309),(1949,66524816048183),(1950,131945757868079),(1953,1035875748420378638),(1954,1085481872895901865),(1955,8486484108109022879815),(1956,4169428079254035374094),(1957,76171182140359338062487722),(1958,842273747645841542),(1959,74962256293718160435437736),(1960,127005875372078),(1961,1053905541703458854),(1962,9298167937122211668057),(1963,9335151511563211907253),(1964,9298275972385373749304),(1966,842273747377684630),(1967,869297544702058646),(1968,133605830926517),(1969,106115489980589),(1972,9150666047630171045977),(1973,106115490021551),(1974,136353804386393),(1975,9150566911255912357917),(1977,752164366870970471),(1979,119857236893723),(1983,37782031258274703375573032),(1984,138546317598781),(1985,1094477526070583465),(1987,1139544310817661106),(1988,76471457997153916479946886),(1993,70729023424472431063023751),(1995,842270998598467723),(1996,6641620596288398672011),(1997,1094498968694833299),(1998,1094498968694874259),(1999,15100747804),(2000,1049465170840576134),(2003,75264524642109967430238414),(2004,69520134529876093897367686),(2005,76473450479738995181469900),(2007,579421832443650317704653144128),(2008,72846414644858892733243558),(2009,1053962173397303378),(2011,563016478237351961),(2016,1135030266232520905),(2019,105561505357872),(2020,97315168198715),(2021,463901001343385614),(2022,73448995856160250357997706)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083882 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244c4808b1d7d 0x352468e824315e6 0x2bc446782a11eae 0x2bce15e89450a22) (w 0x2cc15486c519e9 0x266415f815b0176 0x18aa059c00904ee 0xf8c1ee838712ce)) (q (w 0x60c121821b06b2 0x34745798211030a 0x17e4382816b119e 0x213a05dc66915e2) (w 0xed42ad80530286 0x162433985f71256 0x8463688681054e 0xaa409f80fb02b5))) (q (q (w 0x3ee15f82110d8a 0x162428883b51d7d 0x186c07d8279128a 0x83405981850176) (w 0x90c5798183119e 0x2bc4382816b1a3a 0x2bc446787a50cd2 0x3afa059c7a919d6)) (q (w 0x396414e83550486 0x1ea46de8d610ab2 0x1ea44e785648177 0x1e444ac80bb01f7) (w 0x2ee3c880b30e06 0x12ec3cd855918f5 0xd5209fc5650ace 0x159c203863d03f2)))) (q (q (q (w 0x1c0c11b87a9027e 0x2ee3c880bb0166 0x15942098e510c01 0x155c6dd84bf0ace) (w 0x15a209fc79d0aaa 0x1044421421192ce 0x9de36085671002 0xaa6203863d18f5)) (q (w 0x14a40fc82370ace 0xcd43bc8ceb0f56 0x18f46df8d2e87bb 0xf742ab83fd11fe) (w 0x7e44a682130f56 0x33ac19a82fd03d6 0xf7225fc23706aa 0xcd41aa8c8d0aae))) (q (q (w 0x7fc05d813f046e 0x4fe3cf84bf0166 0x128c0808d5b0ab5 0x32f435682450c7a) (w 0x9e42c58f4e866b 0x6146d586711312 0x353c3a98cc487bb 0x1ea410d8243041a)) (q (w 0x34c41aa85890166 0x3964150829d04f2 0xb0415f8c1104c2 0x3b2a25fc79f027e) (w 0x16c43168967083e 0x1ea405d87a10f4a 0x91410d879f03fe 0x40467246698486))))) (q (q (q (q (w 0x28a45968f1108ae 0x2e8c68146c58aaa 0x18b441b47038cda 0x1e9c52f878104ba) (w 0x51c2d789670ace 0x83438186af1a9e 0x16242b484b10ce2 0x155c2aa89670d8a)) (q (w 0x90c10d879f027e 0x12fc06a8669048a 0x32340a3870284bb 0x1e9442c85670ad2) (w 0x90c122879f0436 0x8346a7822a8d8b 0x128c51486710b12 0x97436284890952))) (q (q (w 0x19a41218245027e 0x404041422b897e 0x9765c286870946 0x19a412e822b0f41) (w 0x3592115c4bf06a6 0x1e6c25d825d93ca 0x1e7c0ff87a90176 0x19a625f80d50f42)) (q (w 0xcd42ad862f1ab9 0x9743cd4335997a 0xd74039833509e2 0x104276815b1272) (w 0x1ab42e584b10202 0x1e843348b97197a 0x12fc06a8167027e 0xa9446d83311d66)))) (q (q (q (w 0x1592020c22b06aa 0x297c35680bb0c02 0x10424484a301d2 0x34741aa8331054a) (w 0x12fc3cf81ff0456 0xd741f28ece8083 0x162c2ad85f30c3e 0x3d3c107808b00b2)) (q (w 0x19c41ee80550166 0x21b407481010012 0x12fc0b3879f027e 0x6145c482451a92) (w 0x2ee0208dab04f2 0x176c45283730421 0x842080c79f0ece 0x12c427684431226))) (q (q (w 0x17b408086ad0b8a 0xa45ee88df0b5a 0x3c449c8a9d1a5a 0x35240b3879f09fe) (w 0x36ac13c82a1048a 0x2e2412184bf0176 0x50a080c041030a 0xf7402a8fc1009e)) (q (w 0x19c400480b30bb6 0x12b425180ed11be 0x2ec0ad81010aaa 0x35241228243053e) (w 0x6145c48dab11ba 0x59c3cf84bf0082 0x10409f89588083 0x6845a48cf08083)))))) (q (q (q (q (q (w 0x1060208d5e809f 0x2ce777867b1c65 0xfd205dce4d12d9 0x19f47194101882a) (w 0xc6128c70827f 0x330a107c18518c2 0xd52108c16b02ee 0x3d5a115c3370492)) (q (w 0xd641e4425d8d0e 0x3c4465d82bc8663 0x2a3a19ac279165a 0x1021b9c0410ade) (w 0x3cbc68043dd94d2 0x110e1aa8cdb1ad6 0x3d7c02286410579 0x18cc15e44bf9ade))) (q (q (w 0x18be0118ae489ff 0x1eaa319c4c3092d 0x31b2320cdc512f6 0x3a5463e466982d2) (w 0x31a4334861a8d8b 0xf861f0815e8e07 0xc23a9c17d09fd 0x1ff23c0c54f1b56)) (q (w 0xd7429c47fd905a 0x148e65b85228a73 0x22fa427c4df1575 0x2c7c17c40c5818a) (w 0x185e381861685f3 0x16a2381c35b132d 0x59451a45a98482 0x10de21b870290b3)))) (q (q (q (w 0x25da381c23d11ed 0x5443ac48bf8a2e 0x12dc260871291bb 0x26e4059890a91bf) (w 0x23470548f7999e 0x244e1ac85d29217 0x197a4acc5c70b0d 0xc9417a896f08ee)) (q (w 0x14b6296891488ef 0x57a091c1231f2d 0xf946474989847e 0x1714712835f0da2) (w 0xb21f2c6790b8e 0x25043c949978122 0x28d671286d09283 0x39f252fc54f0081))) (q (q (w 0x14321b9c373149e 0x6bc15e88f904c2 0x1ec104820702da 0x86c1228a4f0f22) (w 0xbf4361450d87ba 0x18f42fc851f06aa 0x1e741b987ab0a1a 0x1de42ae8d3514be)) (q (w 0xdce0208575029e 0x1b0c36a82dd0631 0x16bc2fc810d0d4a 0x18f43588aa50896) (w 0x147c2868fb30c7e 0x1de42ae8d350f56 0x1e6c2618575029e 0x5543ae87a90aa2))))) (q (q (q (q (w 0xdcc3d183af07da 0xf740208a5f0f3a 0x1e444ab879485bb 0x5ac2fc892d1996) (w 0xebc68e8b2f0c7a 0x1ec440431987ba 0x91452787911732 0x1e8c16e83190436)) (q (w 0x1e741ee857506e6 0x1042ae8d3514be 0x1e444e9862a80f7 0x17e466f816b125a) (w 0x1c9216ecd1d0f4a 0x215417387a104c2 0xcdc332810f02d6 0x1b4c366879505fa))) (q (q (w 0x55c68e82dd14da 0x53c3bc8a5f0f3a 0x15bc1ee87a51a6e 0x1ec2a8879b0986) (w 0x1040aa875d0f52 0x86c1a98d0a821f 0xf743d28d37021e 0x43e020807b0ade)) (q (w 0x1a8c320869d0f4d 0x16c42dc8b9d0f42 0x1ea43158c410b76 0x1e9216ec7ab0f36) (w 0x3b244734319844a 0xc643d08db71e92 0x1e6c261810f05ba 0x1ec3d28d370aa2)))) (q (q (q (w 0x1ea43ce8d350eba 0x297c2ae83dd07da 0x200a03dc04102aa 0x43e2e083f51e8e) (w 0x239a16ec3331719 0x1ea43d287a11b6e 0x1b5c3d443198f36 0xc343bc43738f3a)) (q (w 0x59c027807a87eb 0x112e3c5807a809f 0x19e42de404f809e 0x143603d8d1d19e2) (w 0x33c41aa8259191d 0x59419b8ceb0456 0x8ae03d84ff02d2 0x16ee3d089e50f35))) (q (q (w 0x19c40b68d250f41 0x1abc2d783dd1b62 0x23044f445c180f6 0xf146968d3709aa) (w 0xb04142893901e2 0x16540b6857b057a 0xf741f683690b32 0x1e842a7848902aa)) (q (w 0xcd44d185d706b2 0x1abc2d7814f0b82 0x1e942e4807b0ae6 0x2b742d78b5881e3) (w 0x1054078822500f6 0x157469a83dd0f4a 0x8960e38be881e3 0x13fc0c287210f21))))))) (q (q (q (q (q (q (w 0xfb40ab807b01e2 0x2fdc1aa433587ba 0x86c19a44d5968a 0x3c427f817f09aa) (w 0x12fc221433580f6 0xcd619a80f100f6 0x1354221c1a516b1 0x3c427f833506a6)) (q (w 0x110c0b540f180f6 0x347466583370a1a 0xcd603d80f106aa 0x2c140b58ceb1a51) (w 0xd4e03d8b49009e 0x2afc4f1852d0da5 0x5ac4878ceb03ea 0xc9465e81a10d0e))) (q (q (w 0x53c19a835309fe 0x2d0219ac07b01e2 0x6840c2815704b2 0x3c403d84ff064a) (w 0x55c3454353866a 0xf743c8821b07da 0x8ac6b4444382da 0x3c41a9804f0886)) (q (w 0x5ac34385bc8457 0xd4c027822b19d6 0x5aa027c0f100f6 0x347466583370896) (w 0x3c419a804f06aa 0x39543ad404f8082 0x1ea078c56918f2 0x3b9c6fe422b897e)))) (q (q (q (w 0x4fc2528d40866b 0xafc5378e7b00ca 0x5ac03d83dd07da 0x4fe027824b04a2) (w 0x18f42bc853b1315 0xa340b581f906a7 0x8ac46780411cb2 0x8ae03d804f048a)) (q (w 0x1c1158e69057d 0xfb40ab8703011e 0x34b4020815507ba 0x39ec786813e8457) (w 0x914020807b14de 0x135c2dd413f809e 0xaec48886710962 0x5ac03d83dd01aa))) (q (q (w 0x13c02082510496 0x1e4461d8717027e 0xf741f6821b048a 0x4fe027804102ae) (w 0x7ac027822b17ad 0xbba115c13f06aa 0x1ec0278b1f1842 0xd0c0fc8a308497)) (q (w 0x2c7c14e814f0496 0x10409f807b06aa 0x15e431f424b809e 0x4fc020804f0d5e) (w 0x15240b5428d80f6 0x104027828d0b9a 0x10603d813f06aa 0x1040b2822b140d))))) (q (q (q (q (w 0x4fc1aa824b066a 0x10603d804f163e 0x13e0fc81f106a5 0x1c6c03dc0411b11) (w 0x7e40f8863d0cf6 0x5940b48d29009e 0x126c64b413f9dce 0x2082115c65b179a)) (q (w 0x2a343fa424b8ad2 0x13443cd824b0ad2 0x161c2f983fb10ca 0x12c4203822b0af6) (w 0x7c431e85af03d6 0x5a4694804f03f2 0x4fc3568ee702ca 0x23b42cb404f8b96))) (q (q (w 0x164a09fc821104e 0x98447f85610962 0x8ac2aa80f08457 0xc427f816d027e) (w 0x594773832b168e 0x30ec08787f081e3 0x10e42a8854f0f22 0x16244fd80f10852)) (q (w 0x18f4203804f168e 0x9840fc81f102d2 0x16bc7738165140e 0x3c66db8492809f) (w 0x13c0fc81f10c71 0x21744238a1e809f 0x5a4027832d1a52 0x7e477381f102ca)))) (q (q (q (w 0x208461f87f4809f 0x196c24d879b0ad2 0x3b9c43285f30b0e 0x1a9c258840703d6) (w 0x7c431e85710c72 0x204430410f83f2 0x43c23a84410cbe 0x1d431e857107fa)) (q (w 0x7e40f886390d4e 0x7ac5eb82130306 0x18f2087c1f1009e 0x1c6c047413f87fa) (w 0x12bc15d86628457 0x1ab433d822a8497 0x12a45d5428d8306 0x3592125c6ad0496))) (q (q (w 0x1e6c2ad84f11e86 0x22544c585870496 0x19ec447813f051a 0x60c773810f0d5a) (w 0x7ac5eb80750426 0x7e4027863d080e 0x3654004410f83e2 0x60c08782831b02)) (q (w 0x13c0f881eb0426 0x43e6c08008809f 0x92e14080a10011 0x71632781c51061) (w 0x1ea2140c8ff0a81 0x3e2146c79f1776 0xa343d28a1f0c22 0x1e4a14ec79f1402)))))) (q (q (q (q (q (w 0xa743cc42ef8082 0x1e743cf87790a32 0x15444f7879e853b 0x13e21a9c5550f3a) (w 0xf762c384550cf6 0x1cf40b58b531dde 0x101c2098a6b163a 0x2cb450085670f4a)) (q (w 0x1e5c18b83530962 0x33cc28c87990082 0x1564416829d0f56 0x1e742a8879f0ef2) (w 0x37da1a9c75d0aaa 0x1142214c793062e 0x26e40b589d107ba 0x1e942038b1d149e))) (q (q (w 0x1e5c5968a010ace 0x1e6428c83530852 0x20b414e87ab19e6 0x15443cf87790ab2) (w 0x12c43ae85550f3a 0x1e7c14e87ab13de 0x15542ac875d0f3a 0x388214ec82d0aa2)) (q (w 0x25140b543539262 0xdec0fa8da307bb 0x73c49888d3042a 0x21442d6800902f6) (w 0x129c22a865d07ce 0x20b44d5858508b6 0xd4e1a98c928853 0x73c469837b1a9d)))) (q (q (q (w 0x116c253800910a2 0x5a434186811546 0x2f8a1bdc58507ce 0x110e65c816b0b86) (w 0x31dc6d38e051a29 0x5ac7a781c30a46 0x17ca221c5850886 0x225411d863d1a4e)) (q (w 0xd7a225c6070386 0x33bc30788891f0e 0x36841ba837f1a46 0x90446c817b0c72) (w 0x187c51944a58b86 0x24c46d18214897f 0x18f4795863689ab 0x135e50d86051246))) (q (q (w 0x50c27cc0310539 0x2fa4498892b042a 0x378c0fa81f903de 0x1544554882d0c3e) (w 0x28cc22a865b090a 0x14361ae85590aaa 0x1eac3d48fb70f29 0x2b14018852d8eba)) (q (w 0x1042a881ff0a83 0x158612086c88a93 0x2aa414185490f22 0x181c0b58a5316ca) (w 0x15641ae8a330a1a 0x33cc3d545498aaa 0x15c63ae879d0f3e 0x15e65f4892b05ed))))) (q (q (q (q (w 0xd4c2c9c0310ae1 0x3034519860702d6 0x724062850d0a92 0xd6c2a885550ab2) (w 0x294c5548bcd06ba 0x412286c45516ca 0x152607384af003e 0x72c3788e49189d)) (q (w 0x228416682b48b2f 0x1e722ddc8450f8e 0xc8c6d485bb1ce6 0x1eaa2ddc2fd05be) (w 0xbf42dd88ff0d82 0x24257859701aa 0x15640188549070a 0x15442aa80c504c2))) (q (q (w 0x6c4203871e8b77 0x1443cf85c18ace 0xd742ac8c0d0b76 0x1214332855116ca) (w 0x155428684550cb6 0xd6c52980c51552 0xb6c35140c5979a 0x1da430087e10b77)) (q (w 0x22ec2dd87ee8b93 0x3a842e485170eee 0xc5ee45bb8b82 0x12bc1c280250056) (w 0x1e7c2dd803101d2 0x156406280410506 0x2f341ae835b0aa2 0x196c3328a5316ca)))) (q (q (q (w 0x2aa42aa850d08aa 0x33bc6588d32818b 0x3a40c28009155a 0xc41f38b651f3a) (w 0x23a2ddc0c50aa2 0x31522e0cbdd013a 0xfc0a280a514aa 0x17040bd85a1020a)) (q (w 0x303400380bd095e 0x156401883e70b76 0x294c5e6835d06b6 0x115432d84850aa2) (w 0x31455485550a1a 0x2962a88160807f 0x15542a88b650ae1 0xa7201fc03f1552))) (q (q (w 0x41c6f544858296 0x39cc17e85bb85ee 0x1eac44481cb0a2e 0x19941f3879d0ab2) (w 0x155428684550cb6 0x2aa4529803f018a 0x9c25745c1986a 0x36822e4c37f0b5a)) (q (w 0xa72300c18b0342 0x169c2e186418d96 0x172444481b10c02 0x30d42e0803100a2) (w 0x1434062803f0506 0x2f345548a5316ca 0x15442aa855908aa 0x30540bd8640807f)))))))) (q (q (q (q (q (q (q (w 0x28b444484a70b5a 0x2b2062c283007e 0x2b60bd8be30352 0x5ac2e181210b4d) (w 0x305a286cf290c1e 0x3c7c0b5835f06a6 0xfc2aa855918ea 0x2dc425745c18506)) (q (w 0x295c1af865706ea 0x29f43c945c9905a 0x19063d484cd0c03 0x1d943b883af0f59) (w 0x2b4a345c7690ede 0x1904345469d865e 0x129c32d86650c83 0x17241ac886306c2))) (q (q (w 0xa0c07785550ab2 0x14341af468b850e 0x20b42e0868b1532 0x12ba062c0c5007e) (w 0x1ab2286c65b0d4e 0x34440ad45c18cae 0x2224365815d168a 0x1544062813302d6)) (q (w 0x1b2c533815e818b 0x5ac2a880311ade 0xc405680c51112 0x2fd2056c551018a) (w 0x1e7a062cbe30352 0x50a056c551015a 0x142345c0690656 0x3dc3d485651cce)))) (q (q (q (w 0x1ac615982b905a2 0x1d7414e87930656 0x5b40c0816b0f3e 0xf9c1bf80310b5a) (w 0x15541308283015a 0x3172056c82d0aa2 0x2cec40c4181887e 0x6062d78181103e)) (q (w 0x60440b883d09ed 0x13da0c0cc5d020e 0xf9e3f988010a2e 0x10fe1968d670da5) (w 0x3174083818107cd 0x16fc2ac8555088a 0x10fc33184a70b4a 0x71c6d34181905a))) (q (q (w 0x351c41146cb9256 0x1b2c0c088130fea 0x3174083843f0d26 0x16942d681a502d6) (w 0x198c32e8445094e 0x15442aa8559015a 0x1eaa056c03f105a 0x37120c0c7951f8e)) (q (w 0x16fc46885af016a 0x156433184a70b4a 0xb1a05ac5510f3e 0x3ecc35085150a26) (w 0xe243ce87930f52 0x1c6c0af42c78b5e 0x18543698963066e 0xb1c1af8863173e))))) (q (q (q (q (w 0x6940b5879f03b2 0x111425385ad0b4a 0xafc2ac85550aa2 0x3bb436942c78952) (w 0x345416384430c16 0x16b40d2816b016a 0x197425386650b4a 0x20b42aa85590cc6)) (q (w 0x1e4205ac0ad007e 0xb1e02085510a82 0xb1a1c4c55109f1 0x61451f849b0d5a) (w 0x129c22d82890b5a 0x5ac59b80ad016a 0x28fc14485ad02fe 0x2b4416845b094e))) (q (q (w 0xaec2e442c7816a 0x184430a860b1a66 0x22b41c4454182ca 0x1b4c19e81eb03e2) (w 0xe2641686790a82 0x15062d684ad0581 0x168625085a10d5d 0x1684286c50d0b49)) (q (w 0x1502365c5410576 0x1a4c1c4816b02fe 0x196c05a803f0d96 0x19043cf4389858e) (w 0x1f5c46b8ab48a83 0x6bc17287d10f96 0x170c36982fd11a6 0x6ac08285411c3e)))) (q (q (q (w 0x1994130816b0b86 0x16b41b085a70cf2 0x1b4c21989628c83 0x19040b286151a66) (w 0x128455e835f0cf2 0x15442aa85590b5a 0x2f405b803f105a 0x2d40568389181a)) (q (w 0x2532219c2c70cb6 0x5ac0c589630456 0x8ac2e181208457 0x2a641af860f0da6) (w 0xd846d385408243 0x5ec2d2803103a6 0x31520e9c165034a 0x62c63b85c900da))) (q (q (w 0x10cc09081d302d6 0x15442aa85590cf2 0x196c332803f105a 0x2dc6328007000a) (w 0xb1c1c48c0d017a 0xa72036c0b5015a 0x369a090c1ed0286 0x27c1f5418b8386)) (q (w 0x33045ee808f00d6 0x15542ac83cb105a 0x27e2aa890680d7 0x1e4404f8b1513ad) (w 0x20b42a8855900d6 0x16842d385bf0392 0x2a6c0b5835f0a1a 0x2f40368a2d0266)))))) (q (q (q (q (q (w 0x140038c65016e 0x2d41638389181a 0x1ca2035c03f015a 0x144036c5590aa2) (w 0x2b62a8809f8aaa 0x5ac05ac1c30a8d 0x1a447cd80d2817b 0xfa41ef85ee8267)) (q (w 0x8ae495812683a7 0x70c163c4d517d1 0xfa621b81608713 0x10ce22d82870cc5) (w 0x13562a885550ae1 0x10dc26a885902c1 0x1544018849b094e 0x181c0b5803f06be))) (q (q (w 0x15542ac84d71466 0x2bdc35744d5815a 0x173c26a8a2d0a1b 0x181c0b5803f06be) (w 0x156405684d71466 0x1c6c0b044d58aaa 0x1a4c73188591d9a 0x90401f85511cf2)) (q (w 0x181c0b584d506a6 0x155405684d71466 0x135412086c90ab2 0x135c519860702d6) (w 0x135605685550ab2 0x322458e81a108e5 0x15060d082c088e7 0x12a42a08ef91219)))) (q (q (q (w 0x11ce0b28473145a 0x8442d0c9d70f21 0x1042a8855915ce 0xfc26a847302ca) (w 0x1e442ac89d68b4f 0x5dc02085c98aa2 0x11ce01f84d508e6 0x169a320c6eb1341)) (q (w 0x12a451686af0352 0xb04239803f0946 0xea4433447388e6 0x29602080a48b4f) (w 0xc402085511959 0x49a365c5510476 0x86c0c046d780aa 0x86477785a08dd7))) (q (q (w 0x49c02d86d702c2 0x5822d0c0410286 0x1e1c3c8470380d2 0x7c40f582130e3f) (w 0x1c0c2d082fd009e 0x135441685510ab2 0x34432080410aaa 0x28b4239816b1f3a)) (q (w 0xb04074803f0952 0x2f740e08218809f 0x3a4027829c8b43 0x12a4331404f8582) (w 0x10401b42bb8576 0xe9c32b89ea806f 0x213c6b084df1136 0x1ac01f85590d26))))) (q (q (q (q (w 0x154401881830576 0x27047824641809e 0x126c082815f0146 0x190432e865b0012) (w 0x34c01b80310306 0x3e74020803f0aa2 0xde02782bb08e6 0x145c40a86f71031)) (q (w 0x1bde37582148c83 0x1c8628b87330f31 0xd34392c69b0d7d 0x224420983050ad2) (w 0x1f3c0b5874b0fc2 0x1ca639087f3103a 0x15a41a685f90e49 0x17542098305180e))) (q (q (w 0x1f3c0b5874b0fc2 0x1c8439487f3103a 0x1bdc04087ab0f46 0x111445c879f1382) (w 0x156432e865b0012 0x3e742aa84d500d6 0xc40c184730082 0x12ba2eac04f0aa2)) (q (w 0x137c44d86571f42 0x60c2ea86931ac2 0xfc2a885590062 0x175602782bb00d6) (w 0x8540a181c1024d 0x1c0c11c8127929a 0x1040c18161194a 0x29477789d68def)))) (q (q (q (w 0x15640b586f70f22 0x154426a882d0aaa 0xdc02784730082 0x3e7401f85d501a2) (w 0x7e447a89d6814b 0x63c5b3814303e2 0x10438186f70f22 0x175406880a502d6)) (q (w 0x20b42a88559006e 0x155426a806b007e 0x389c02784731f3a 0x12ba01bc04f0576) (w 0xea2027caf70b82 0x13c51688a30936 0xbcc04d83eb06be 0x3b0c5b981f303ea))) (q (q (w 0x15442ac8c51037e 0x2ae2052c94d105a 0x17063cf847392ce 0x15442a381ed0152) (w 0x126c3578a250742 0x39e43498005181a 0xc1e58027014a 0x8c01585550ab2)) (q (w 0x5940c68191003a 0xfc03584d5006e 0xf2c0528f630dd6 0x7401585590006) (w 0xfc2aa84d5004e 0x6340c88023129a 0x17560b2806b006e 0x3443cf81271dd1))))))) (q (q (q (q (q (q (w 0x7b40028551105a 0x8ec309840717ae 0x29473c86930baa 0xac2ac80030796) (w 0x644013801d0046 0x155426a8165031a 0x49e01f803700d6 0x35ec2cc838d099d)) (q (w 0x16bc2b3856908d6 0x101c09380f50f3e 0x8ec3e98613079a 0x126c34a86af0baa) (w 0x29473c8c0d0d26 0x74011802b0796 0x6440018005004e 0x1564244816d031a))) (q (q (w 0x1354035803f0aa2 0x2960b280370aaa 0x1b5a07ac5510dc5 0x1564140412798ca) (w 0x7b626a85510aaa 0x114420385511191 0xdc73c869300da 0x15442aa8051007e)) (q (w 0x14003808e80db 0x50c05b86628503 0x84c65281eb08b6 0x20b411c8069010a) (w 0x3d2093c555024e 0x49c11d879f12ce 0x7b426a80a50b42 0xc6a228c5590aa2)))) (q (q (q (w 0x114407a84071f62 0x15442ac85a1024e 0x49e0f680a509aa 0x2de06880b71f35) (w 0x49c018806d02c1 0x10441f340d18aa2 0x11143cf87a501ea 0x15640838c65181a)) (q (w 0x1a4c77785510aaa 0x34401b803f1cf2 0x32420880f487cf 0x50c17e879f0f4a) (w 0x344777806907ce 0x49c0188791016e 0x39e434981ed00da 0xfc41685510ab2))) (q (q (w 0x1a2c0ae4069806e 0xc84090406d82c2 0x20b42a8806d1326 0x1b601f80b700d2) (w 0x37aa064c921103d 0x41c068c79d00a2 0x13542a8855900da 0x13c451406d8aaa)) (q (w 0x26c1f588530b4e 0x8400c802505e6 0x7c411c823b011e 0xf2c2a3821903e6) (w 0xc46608141037e 0x594052806900da 0xfc41685510ab2 0xdc2aa84d500d6))))) (q (q (q (q (w 0x41409d806e809f 0xc1e580030b4e 0x4d44d94069834e 0x1a4477806d827a) (w 0x129c0b581a7020a 0x28b4451849b0952 0x1ac01f882d1a2a 0x135430c80310aaa)) (q (w 0x15642a8809b009e 0x226c0d4816a80d3 0xbd2034c04f00d2 0x195c099813d026a) (w 0x137c25786ad020a 0x1792052c0e7007e 0x204c3fa88230d6e 0x210c06485328243))) (q (q (w 0x190434b40c99002 0xfcc1d7881d1032 0x20f47228750824f 0x3243cc81270277) (w 0x94052812112ce 0x1d40d7808f0032 0x1a410b821319de 0x155426a806b0ab2)) (q (w 0x1fe2034c5510062 0x3b344c240a58276 0x5ac230874b0482 0x29455c84070826) (w 0x1ad435040a58f32 0xbb42228dd90e66 0x345451688290bca 0x84c64485af035e)))) (q (q (q (w 0x20ac4118241121a 0x29440987f502d6 0x135401f855900d2 0xc402780370aaa) (w 0x8fc65140698aa2 0x5ac2a880310193 0x1a6219804f00d2 0x2bc1fb836d0001)) (q (w 0xebc0db8fb30252 0x1e8c028829d01a2 0x15647e587990f3a 0x452000c5550aa2) (w 0x1fc03e8fb30252 0x1e64028829d01a2 0x42a885550ab2 0x1e443c980018f42))) (q (q (w 0x5ac21982df0192 0x135401b804f00d2 0x294239407d80d6 0x1f43c980010f22) (w 0x1ac01f85510ab2 0x13c01b855509aa 0x15443cf806905be 0x544462884c8003)) (q (w 0x259c258899b1402 0x69448685670aca 0x23fc0d0835505fa 0x1a60d083550646) (w 0x190403ec2cb099d 0x104459d85b30db6 0x20543dd87e1156a 0x145c29085250fe6)))))) (q (q (q (q (q (w 0xd94166807c80ff 0x102464285130156 0x1f1c3f78ab50822 0x1fc4008835103e) (w 0x11b47bf407d907a 0x266c3ee84170836 0x159c2b288011522 0x1a43d2807d1402)) (q (w 0x64c0d281a1121a 0x5ac0b682df0c86 0x15642448001186a 0x135403585510aaa) (w 0x2a42000c04f006e 0x273440a40699402 0x1f3c185830910be 0x148429285fb1992))) (q (q (w 0x1eac034883d0a2e 0x15640b587a50326 0x1c143f140698aaa 0x6d417e83050f22) (w 0x1adc41285e51992 0x5ac41588230fa2 0x156403488130fea 0x1e42034c5510aaa)) (q (w 0x86c12082531e6e 0x1a4c034816b1912 0x13c0008e790cca 0xfc2ac84d5006e) (w 0x4c36a400180d6 0x157c3808c8507e6 0x250435086a30726 0x1e4c493875d028e)))) (q (q (q (w 0x379c08881131702 0x1e541d785150a26 0x4e1d7873309f6 0x8542a58c990501) (w 0x257c74b40378482 0x249c3ec404f9cea 0x1e4402787610f66 0x1c0eb80370062)) (q (w 0x11143318c0d04c2 0x1e743d187990026 0x15542ac882d0aa2 0xfc2a8816b0f3e) (w 0x1ac0008e790cf2 0x370c3088a948027 0x20b473c86790026 0x23d2009c00100d6))) (q (q (w 0x59430886cb143e 0xde000806b105a 0xc43cf8a410f51 0x2fb2027c63d080e) (w 0x101c3cf834f1482 0x129c2e784370c7e 0x196c1af816b0936 0x2b1401882fd0d8e)) (q (w 0x13c30780410f22 0x154401f80370422 0x1c6c7a240698002 0x154403d407d86be) (w 0x13c307816b00fa 0x1544000803f0422 0x582027c013006e 0x1042a0825301d2))))) (q (q (q (q (w 0xdc027816b0aa2 0x26740b5404f8026 0xdc02786791686 0x401f882d0026) (w 0x5ac2a080688027 0x126c2548037093e 0x199432d8e790da2 0x401f882d0026)) (q (w 0x21045de87708027 0xde0208ac51bea 0x1e44108821b1d0d 0xde0b28041006e) (w 0x154401880e91ba5 0x1e8c74b8794809f 0x582034c7990f3a 0x1e44108807b847e))) (q (q (w 0xbf436985f900d2 0x1564000882d006e 0x1042a880130aaa 0x2fea01bc04f02ca) (w 0xdc614807d8936 0x26b450f40378002 0xcf462a407f9cce 0x2962a885550ab2)) (q (w 0x1e7c3d18c7b190d 0x1cda055c7990f3a 0xc40c780b716ce 0x1ac01f8551042a) (w 0x7d40fd8cab0082 0x5ac00980a50da6 0x15540008037105a 0x2de1198884815f)))) (q (q (q (w 0x4c055c0750155 0x3262ac85550aa2 0x2be06480af0581 0xaec69180690f21) (w 0x1b4c2fc81f5015e 0x20b401b816b014a 0x4c2ac85550002 0x20a44248ba8806f)) (q (w 0x25043d44069904a 0x1fa41668840814b 0x35e43d440af8f86 0x32605287a50f42) (w 0x19e403580d18cca 0x4c00080371cf2 0x1b4c4b88354806f 0x44419c8c548223))) (q (q (w 0x1e94416879f0822 0xdc2ac85550aa2 0x15643cc80010026 0x6bc526879c8027) (w 0xd5417e86c70be2 0xc463b816b047a 0x40098e79053a 0x235a01bc5550aa2)) (q (w 0x39142b4874302a2 0x1f3c3eb8c7f0822 0x15542a88799006e 0x4443d240378ab2) (w 0xdc19c814b12ce 0xde000882d0ab2 0x1ac01b80d11cf1 0x3eaa01bc5510f3e))))))))) (q (q (q (q (q (q (q (q (w 0x212c55a40d189ae 0x271a088c7f7105e 0x1e5c3ae811585b6 0x1043cf81110f4a) (w 0x182c0b5804f0f52 0x15642aa80d11466 0x3b46e941118aa2 0x7ac1df816b0012)) (q (w 0x182436985ef1dda 0xdc7ce81111436 0x4c068806b105a 0xde2ac85550002) (w 0x30a42fa807d00fd 0x44168013006e 0x30a424d86ac8027 0x57a01bc0010cf2))) (q (q (w 0x34c14e81050072 0x1544368896f065e 0x10cc000803f105a 0x29ea03ec4a90026) (w 0xbec09280551bda 0x5e401a83e080ff 0x1fc0e580090223 0x12a400984330aaa)) (q (w 0xc403e8657094e 0x17943d1407f8aa2 0x1e64093c79d0243 0x1b4c17985f9035e) (w 0x4416807f065e 0x4c2a8803106a6 0x1f432b85590aaa 0x1fc0a381ba80ff)))) (q (q (q (w 0x4c21980010aaa 0x1fa203fc07d0cae 0x1f943f68763138e 0xfa41af413b8fc6) (w 0x133455a41418c1e 0x1e7c3d4875d0f4a 0x1b4c0a0815d8f32 0xb444e3418f865e)) (q (w 0x1e4c3d4875d0f4a 0x265a0dac79f0f42 0xd5411e81a1034e 0x231c004818f0296) (w 0x154403f829d065e 0x1564000803f105a 0x12a401b80130866 0x1f603e8657094e))) (q (q (w 0x183c38d83970879 0x15e203fc6390c7e 0xe141ac861b03a2 0xc944c4418f8006) (w 0xc43788cef065e 0x198c4448012836f 0x854040815e8377 0x684197832503db)) (q (w 0x6ec0e581b70b2e 0x1ac2a8803101ce 0x4c03e89a10002 0x6de197829c81cf) (w 0x5940a089130c35 0xaee79e813a8283 0x6dc369814101a2 0x85c0d68bb10f22))))) (q (q (q (q (w 0x441685511996 0x1ac01b85590aaa 0x84013803f095a 0x268407380ef0036) (w 0x506009843300fa 0x96c1af80a70751 0x15642aa80d10c12 0x20b400086d3007e)) (q (w 0x3461a8813a814f 0x29c38883a914a2 0xdc01f85511762 0x4369821b00d6) (w 0x30ec29a40a7905a 0x15440538251049e 0x6c256806b0ab2 0x10cc4d080e701de))) (q (q (w 0x1e440a081a90026 0x4c00081b700fa 0x230403d401b81ce 0x9c01081410036) (w 0x10cc2a880e701de 0x6e009807d1342 0x94705821b01a1 0x1b4c0b2818f1112)) (q (w 0x173c03f40219762 0x1ee307824106be 0x1b4c03d8f6b0041 0x44168551036e) (w 0x268433185590aaa 0x12bc03580370026 0x8601f807d0036 0x1fe3b689650ebd)))) (q (q (q (w 0x1ac2053c9170f89 0x1fc05387a102e2 0x6d203fc79f1762 0x6dc03f835504a2) (w 0x15442aa80210f22 0x198c1308001105a 0x4c4d0865b0cca 0x8603e806b006e)) (q (w 0x2102053ccff1ed5 0x3463e187e91266 0x8fc03489670c56 0xac01282170436) (w 0x17e403d818f1112 0x19940b2882d0da6 0xc4053806b1342 0x6c25785510042))) (q (q (w 0xdc03e86630cb6 0x15642aa80010026 0x15241c2407b807e 0x1ec19781330732) (w 0x196c00d84af0042 0x4035803f00fa 0x6ea00dc0130ab2 0x262410981ed02f2)) (q (w 0x198c176832f064a 0x4009801b0936 0xcbc14e80310aa2 0x8600980010aa2) (w 0x1ee09289150b2d 0x44403ec49b0375 0x72c25084a30aa2 0x126c4d0807b05ee)))))) (q (q (q (q (q (w 0x155403584330036 0x2aa03dc0130042 0x5e401688530c1e 0x1ec566807d006a) (w 0x128425185510e0a 0x401086d30036 0x15540098353105a 0x90447e407b8ab2)) (q (w 0x1ec27783590c36 0x15442aa855906a6 0x59401b8013007e 0x401086d30036) (w 0x2ec415d407b905a 0xd543c8803100fb 0x1ac00989a111fa 0xc4277849b0042))) (q (q (w 0x154401b803f00f6 0x1d410340a78036 0x15e40d789f7005a 0x86c3c881650c36) (w 0x94403f40ab8342 0xd641d280a70156 0x1ec018879109de 0x98433280210da6)) (q (w 0x1284331865b1342 0x154400d849b0946 0x4035803f105a 0xdc00985590aaa) (w 0x8621f816a8037 0x1fa01fcbeb02d5 0x1e445a286d10cca 0x984141816b065a)))) (q (q (q (w 0xfe018803f0042 0xa0c36981f50a8d 0x5ac21f832d037e 0x4c01b801b007e) (w 0x15442aa806b0002 0x8e42e04001905a 0x164c6288b730027 0x5ac2a885550ab2)) (q (w 0x20b40008655146a 0x2dcc009816a8037 0x15442aa855918a2 0x432a8a3502d6) (w 0x2d4c0b04013905a 0x136c30683d90bae 0x154435686ab15ee 0x128c250802c806f))) (q (q (w 0x52c35680910086 0xf146bb800906b2 0xbdc2aa855900ba 0x1ab2016c5510062) (w 0xdc0168ef115ee 0xa1c0b58585031a 0x1544018801b0506 0xb600086550026)) (q (w 0x15442e0848513ad 0x161c71985590aaa 0x4c0188791005a 0x195451a85510036) (w 0x3712009c82d0002 0x6e3cc879d0bce 0x71c2c385550ab2 0x5ac2bd8013035e))))) (q (q (q (q (w 0x299c72340138002 0x253410980230012 0xa1c2ac829d0062 0x155447f8c0b05da) (w 0xcac4168655146a 0x15440b580130642 0x304c27c402d8002 0x161c016863d0c72)) (q (w 0x28d40fc8c0b05da 0xc84195882d0caa 0x1544000816b0026 0x161405e84f8805b) (w 0xc841958c0b005a 0x19541418a350026 0x40b5882d0aa2 0x1a4c61b84ae8027))) (q (q (w 0xd641ae865f070a 0x241e28d5508b6 0xcac480891500ba 0x71c2c282f30642) (w 0x10fc2a885550ab2 0x5ac0098c5d105a 0x1544100402d8002 0x12bc26f829c806f)) (q (w 0x7c422d82130b46 0x365417980091aaa 0xb42c38037037e 0x4c62e8555122a) (w 0x1aba01bc00102d6 0xbcc220890f1386 0x3b9c2df896d0166 0xbcc0df85c8807f)))) (q (q (q (w 0x156401f80370656 0x5ac009843f0aa2 0x40168587105a 0xde0b580131186) (w 0x197c257847f0d25 0x3554109845b0b46 0xbcc19581f1024a 0x42aa81bf1b2a)) (q (w 0x164c62e882d087e 0x10fc2aa8551006e 0x161c416816b0026 0x2982009c001005a) (w 0x1e52016c49b09a6 0x1e743d5803787ea 0x281201fc0130aaa 0x52c021c79900a2))) (q (q (w 0x15442aa8559007e 0x1762c280bc807f 0xfe2a8803f0f3d 0x1b4c035c1f506a9) (w 0x20b401f833700f7 0x7e450f403f82d6 0x18e462a407f9cce 0x7ac0fc82130b3e)) (q (w 0x3152048c587067a 0x26c1d480fd0286 0x38c0048a7b0102 0x167c2d18187095e) (w 0x19fc429835f042a 0x32ac0fd8cc10ca6 0x1b4c36886110c2a 0x154401885590122))))))) (q (q (q (q (q (q (w 0x40b585870aaa 0x5ac4168beb105a 0x10e021879e8123 0x1e5c059831710f5) (w 0x51462a87790f56 0xfc04885870086 0x15542a8800102d6 0x1b4c47540918ab2)) (q (w 0x17422581f503e2 0x15542ac80310122 0x40b5882d0aa2 0x24616589f080bb) (w 0x1eac3ca87970eba 0xfc00980a78f26 0x133449d40ab80ba 0x1e7c3cb875d0f52))) (q (q (w 0x2ac03f80b39762 0x5ac416855100ba 0x3aec6e2405d807e 0x1e64055c79d0f2a) (w 0x161c5c48791017b 0x39e2bd860b03ea 0x39c369833d0539 0x39e41685550ab2)) (q (w 0x86c077c5f90551 0x3f65458d990ace 0x1eac02887950f2e 0x15442ac879f0223) (w 0x1ea2073c55501ce 0x22fc5de87a5166a 0x1e5c3ae8dc5060a 0x1e7c3d580510f2a)))) (q (q (q (w 0x21402141338f3a 0x1b343758cef0012 0x22c42d08655050a 0x15642c28e09030a) (w 0x1544018882d0aaa 0xa146b0413b81d2 0x4c01f805d01ce 0x215a0a0c00102d6)) (q (w 0x8cc39e41618472 0x63e3cb818d8f4a 0x4ec2c3844b0302 0xfc02e80e70062) (w 0x40b585510026 0x84a0dac5590aaa 0x6d411c81611a86 0x4ec2c381c3050a))) (q (q (w 0xfc07385510062 0x4c000805d02d6 0x240b081b4836f 0xc40db8be50282) (w 0x39c09d85870aa2 0x5ac009803f00ba 0x195415f413b8002 0x39c074813b166e)) (q (w 0x5ac009803f00ba 0xb0a009c001105a 0x5dc785899f1f9a 0x8fc650403f8026) (w 0x39e4b9838480bb 0x39c257896109dd 0x1740a285510ab2 0x38c05940e7847e))))) (q (q (q (q (w 0x1b3419f867f01ce 0x7342f486d3143e 0x59441685510426 0x2422d803f0b0a) (w 0x8fc42b800100ba 0x16c43ea40e78026 0x1e5c3d087a90f4a 0x3774640816d0f26)) (q (w 0x42c280e7034a 0x4c11f8857007e 0x18fc2f4854a81cf 0x134429d413b8c7a) (w 0x4ec2038ab88283 0x15542a8879f047e 0xfc073879f089a 0x15542ac823f10ae))) (q (q (w 0x42c280130aa2 0x1e5c0528350807f 0x5044ce8b0281cf 0x39c0a0c679143e) (w 0x31ec3d28233072a 0x15643cf87970e7a 0x1544009882d0aaa 0x4c416814081cf)) (q (w 0x39e01f80e68283 0x1b2415e81a90e11 0x45439c41b582ee 0x95a0dbc7570e9e) (w 0x16140db87a9016e 0x15a205bc5510002 0x154418d80b7109a 0x1e7c0da87970ab2)))) (q (q (q (w 0x400980e7009e 0x14205bc551007e 0x159c25884af10de 0x154441685550ad2) (w 0x23c65480250f3e 0x84c67782170bda 0xe52073c5510ab2 0x39c0d281b59902)) (q (w 0x4c05b82410aaa 0x101c2a8803f0002 0x2dc12085610276 0xfe00085850026) (w 0x2de2a885550369 0x10ec17e8bb119c1 0x4c05b85cf01ea 0x154401880010b0a))) (q (q (w 0x195449f40b7807e 0x69457382bd0682 0x5f451040e782ca 0xd042f489911152) (w 0x39c6408639068a 0x4c0b28001105a 0x17a4438852c81cf 0x6d65628c810c72)) (q (w 0x6d42e7843b0729 0x4c2aa80b701ce 0xc43c880010b0a 0x60205bc551007e) (w 0x35ac5378655127e 0x1e5a073c21b0b0a 0x180c36982fd148a 0x2dc10d80e7072a)))))) (q (q (q (q (q (w 0xc4000882d0aaa 0x3d205bc03f0aa2 0x18da05bc0b70282 0x15c2073c63d0352) (w 0xfc01885550b9a 0x2dc2038e030aa2 0x14342b840f58026 0x380c073860501ea)) (q (w 0x4c2aa80b7080e 0x2de2a8803f0062 0x1614056814100f9 0xfc01887910002) (w 0x1ea203ec0b70aa2 0x1e843d2875d022a 0x42c281410f3e 0x1f456280b70062))) (q (q (w 0x2b401f87910aa2 0x2ab42c3403f816e 0x1f60098001007e 0x275c36882fd1e25) (w 0xaf43c88655158a 0x16ac2e181a919de 0x5fc03e84ad133e 0x4c41685510ab2)) (q (w 0x1f6000803f0b0e 0x42c3857b0155 0x15643cc8555007e 0x2ed425086ae8157) (w 0x2cc05340ad8b8e 0x15440558791015a 0xfc2c38013105a 0x217a053c07d0002)))) (q (q (q (w 0xbfc28a85130992 0x21ec2b38ab50602 0x31ec3d287950f52 0x1e640c9879d0f3e) (w 0x29c01880ad0f2e 0x4c2a885550ab2 0x1f4000803f0b0e 0x159455a8874814f)) (q (w 0x22f449d88288157 0x1ffa055c7970156 0xb405589370d46 0x197c25786650962) (w 0x6b422d81450b3a 0x1c1c01c8e110012 0x20b42a885550ab2 0x33bc56880a700fa))) (q (q (w 0xfc2c3801302f6 0x15a43fa402d8002 0x2094720874c8157 0xc6c05585690fc6) (w 0x196409e82f48157 0x12c42578105026a 0xd42d7815f0156 0xb4047837f1b1e)) (q (w 0x1564677821715a2 0x161c0bd80a70aa2 0xb60008013007e 0x1284082806d02bd) (w 0x8fc2d58d8f095a 0x154401681a9034e 0x161c009817b014e 0x3cb2016c001007e))))) (q (q (q (q (w 0x1e7c5d881b106a2 0x6a46c785710d3a 0x29c03e85550436 0x4c01f858702f6) (w 0x15642a8802d0002 0xa7453a8042806b 0xdfc65484af0ca6 0xd46778217011e)) (q (w 0x20b42a885550ab2 0xfc2c3817b014e 0xd601680010026 0x1c1c14e869d0ae1) (w 0x29c2a88555047e 0x4009803f0b0e 0x2d7c055402d805a 0xb401a84b10942))) (q (q (w 0x4c0bd85510ab2 0xb6000803f0b0e 0xb201ac1af0035 0xfc2c38013015a) (w 0x291c3ae402d8002 0x1e943cb82230f26 0x1f401680310f22 0x19542db402d8aa2)) (q (w 0x1b61978a750087 0x368402882531409 0x15543cf829d00da 0x12940188165105a) (w 0xfc0008587005a 0x2ca036c5510026 0x1544018882d0a0a 0x1f4009802d094a)))) (q (q (q (w 0x4cc01f80010b0e 0x1544018855500da 0x42c3802d094a 0x15643cc8013007e) (w 0x25bc1928042805b 0x36842528791017a 0x20b42aa85590b0e 0x4c12881650af6)) (q (w 0x1bea01fc02d0002 0x9447018ae10672 0x15442aa829d0ae2 0xb40098859007e) (w 0x1b62588ab28087 0x2b440478025095e 0x3204449865319fa 0x20b42ac8603127e))) (q (q (w 0xc409d840702a2 0xfc2c280410aa2 0x4c12880430002 0x4ec2038395005a) (w 0xfc2c280430062 0x42a8855504a2 0x9601680410026 0xd540a38165018d)) (q (w 0x15440098031047a 0x341c727403f805a 0xba2021c1650b0e 0x159c690859b0f12) (w 0x1f42cd882080fb 0xd7c1b0897302da 0x194c33f8853095e 0x2b4403786cd07d6)))))))) (q (q (q (q (w 0x6bc0e785e90bda 0x5942bd882d0aaa 0x54418d809b028e 0x941aa82fd0ab2) (w 0xfc66580430b0a 0x4c2a88031047a 0xe62037c02d0002 0x214c32f83a90952)) (q (w 0x1824363835f01a6 0x23c14488931f0e 0x6940d181790502 0x10c0378213042a) (w 0x26c1aa803f1996 0xc40a8823d028e 0x4c00085510ab2 0x6012802d0082))) (q (q (w 0x10a009c3390539 0x399c0ae403f847a 0x20b42a885590026 0x60008025005a) (w 0x15440008025013d 0x19f434088448003 0x23fc72288dc8027 0x254c3d54025828e)) (q (w 0x29f2016c001105a 0x200401287771176 0x19f434080130f8e 0x15542ac802d0cca) (w 0x4e61a80010aa2 0xc42b388cf18f5 0x15542ac80510ae2 0x4c3598c350aa2)))) (q (w 0x9600082a50cfa 0x3aba016c6b30ae1 0xb4596806f8962 0x15542a88c350026) (w 0x2d8002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16309215412),(5,1094496220117393614),(8,15089796983700009967634),(9,1094492919904518268),(10,9298276038911934242894),(11,98531217830747915955060808),(13,8966158071197357326378),(16,9335043396031472877736),(18,1103515513798533302),(22,1094492919904518296),(24,15033811097),(26,8966158071197357924450),(27,1094476974502420571),(31,70730536138562265601663145),(32,1581239),(33,70730536107033769406750889),(34,1121499123834839191),(35,9335151511563211907259),(36,262470492258855283224249696326),(38,139104395731117),(39,118209782292633),(40,138553499271261),(46,96218610016391),(49,824254949345083530),(50,136905372786904),(52,614090803521236679888703750240),(53,130305081442477),(54,15034163280),(55,119861331075169),(56,139104933027954),(61,1139531664957341869),(63,1139547611231649965),(65,76473745668175471400419480),(72,562985691509088281),(73,604188189569231917139658973359),(78,7969682573058819367055),(80,9298280512273448853643),(82,136352328237113),(87,9150666030035837517881),(88,8855365002466603425834),(90,71032878224385271357874344),(93,9187573055923462873261),(96,981883135527706767),(98,1040455770481967273),(99,76170591646365303897948316),(100,9150666050927230107764),(102,9298240005716868661345),(104,9150666030035837517872),(115,132506990543017),(119,927838287577227345),(120,1035941169899167826),(124,139104932995244),(125,136349643186268),(126,7600621561654245072955),(127,138555109793889),(128,508950193299922958),(129,1080992018707628140),(135,842273747041861766),(136,76170591758964641236467809),(140,120407060603014),(141,8265006121920630620221),(144,1053901692540149802),(145,986391134678147211),(147,1053962166820528170),(152,1139545409590984885),(157,596758131813980357348623253679),(159,1085497266461343887),(172,563003285842878489),(176,1058442131310518411),(177,222104838832168),(183,1080977169930641450),(185,131955220553816),(186,10847144907794660253719),(192,138551351525424),(197,601709892007974833099011104906),(198,131951059542065),(199,131954281414705),(203,35364179619045444489150503),(204,108807751488354105707528262),(226,599233709661055631262449590322),(228,16309379303),(233,129207784546445),(234,4746598883509989897574609851596936),(239,68725987041360),(241,1866202061346350925282251137851418),(243,299614435835041842712264810553),(254,1139544308938367133),(257,1089975026156232870),(263,571996610354788220889556443309),(264,70729023460508926341406892),(274,71032730812578761746522250),(276,1058448728513847352),(277,8670987648018525937810),(293,9298280512273448853638),(294,132503030833168),(299,123154966913112),(300,8855504605810728960144),(302,9335174029561348759733),(303,8855301946026721869968),(308,17833685210871661313736710),(312,34456378341592113233592338),(313,792726998207307791),(315,76171182000682320014311484),(317,102816485187731),(320,113259563843727),(325,9298239982623769100336),(326,136354474983449),(328,4169401059854355226653),(329,1040445325121503367),(330,35738087718941),(331,297140974715081595626671513649),(332,79169199677487),(334,133605092458648),(340,1062962773569052753),(355,623994324019996184319509258410),(359,824257699600760999),(366,1139544311153041589),(368,76471679376073006422294545),(369,34760565358550211042435099),(375,1581110),(380,9335174030111171772494),(390,1094443435035156509),(391,8670811983989195677751),(393,128657490829387),(396,9150666050928706699302),(397,1080987069696835665),(398,131947905613841),(408,1053962173196869770),(410,9298280541963484111024),(425,71032730812578761746538665),(427,220457719136328),(439,76473708765686172778922184),(441,9150566914005899337778),(443,117659959230487),(444,15571026040),(445,614092315158176105130213417135),(448,9187577560622870315190),(451,69520909405732027682111622),(452,623994324019996184319509258413),(458,138553499271248),(460,905332936777318548),(462,8486466157489234174016),(463,76473487328187845711339570),(473,9335147007963584495797),(474,1058470171138973835),(477,517963990765715478),(483,1121528812326625449),(487,53332421484570),(490,76171477229706174433812534),(493,12885360688),(494,1139531664017686696),(498,76473745663676820716421307),(503,131957099831405),(508,127549859110999),(511,1761370),(516,53332421501005),(517,1837530776011939919),(519,65893172301802461796417558),(524,1080917242721542161),(526,8043627195683594010770),(529,76473745663672971553325268),(530,139104932995217),(531,116562259992721),(532,9003105611887832391855),(535,76473708761182573151494313),(536,105560700059695),(537,1094498968694907027),(543,1139531664554606765),(544,1008923428546789520),(545,5030639291597622239972017665597608),(547,34759827421229969580310534),(549,8892389109301029232813),(550,9298240000220116664417),(551,66498779342142890883367052),(553,102158438020457321854566470),(560,9298140877039728304144),(563,1089988763675459606),(564,1049434931854647462),(567,53332220174353),(571,76473561196225635710099634),(577,75264598474125007253766312),(597,517972787932479526),(602,1824024375511933004),(607,623994324019996184319509495980),(611,1837521980254421017),(613,1040432126820360252),(619,72846451619429427644571828),(620,824241202966454354),(626,75264561549111112553316374),(639,136901748514982),(643,8154375214670621786268),(657,1058470169796796589),(663,1139544312226996437),(664,121510733349021),(668,9335147007963584798933),(670,1139534414541709485),(671,8965964399368870363290),(672,100617193595030),(675,8486322025807343861928),(678,133605831188693),(688,132503433502889),(693,9298086840439994327101),(694,1089999768120098866),(696,1135043460573380760),(700,71032730812578761813745834),(724,72846304045474638944657577),(730,299616854830509825973505589292),(733,70729761352793720747688027),(734,16712106209),(751,1134992877668802639),(753,73753441096000287909757084),(754,486447589735653418),(767,37783101318056363772248104),(768,819721660420259865),(774,1058458625931321514),(779,73148867591322213893497014),(782,623996742093032377854448730280),(786,4464621025927824416824),(791,1094477526070321287),(793,544983388365463574),(797,60150922525369571753476231),(816,71032730812568866141888668),(820,9335142475223409205418),(822,8855446079355061403737),(824,1121515066753458342),(825,1058470171944280203),(838,1139543762806513837),(840,134702188167317),(846,9335146978822566682758),(852,4612194984015730270287),(866,8892344070006086434985),(868,100617126535337),(874,213856219643910),(876,213308745809960),(878,222652312666118),(879,224851335921670),(880,224853617901608),(882,626471413319574997075018350763),(883,33851841631294956146851856),(884,32038452888361113923944458),(886,129206173704365),(887,3187043),(889,3186983),(890,8560329705972183711912),(892,3350827),(893,9335137998013873062076),(895,544971292731129894),(896,213310893555784),(898,106115489980585),(899,1040428282691068039),(901,3187015),(902,218258695880776),(903,222656742391880),(905,224306009833544),(906,65894353330339971014918343),(907,824241198402494478),(908,76170370064718250629636177),(909,132505379938449),(911,131954281660476),(917,126455515504777),(920,66526963687497),(921,481935743771099215),(922,9003105606939157643476),(925,8043483056850581823504),(927,1080969473349263407),(928,72543150055170422816120886),(931,118209782390931),(937,1121499123834757255),(947,1117015867252736089),(959,15034196056),(960,1040451922728206489),(961,4543774792309250267780996622565512),(962,62128917159984),(965,9335174024610325127337),(967,1134992874514653275),(983,8560329705974331482318),(984,1135039063197024336),(988,9150593984536427307062),(998,7896044216647773003834),(1002,73446708122085550532780070),(1022,134156727894237),(1027,8486466127797655748697),(1030,4243215057748434214934),(1046,16309264599),(1054,9298212975316300472413),(1060,9150621011627119288416),(1064,1094503917638443206),(1066,544999334170386520),(1067,1058442681200550027),(1068,136905372475561),(1069,131951059804241),(1070,139104933011672),(1073,9150666051479267770566),(1076,1058448728514674830),(1077,100617059221639),(1078,100617059246215),(1079,76473524293741835720483018),(1080,1094478076094898346),(1081,62126769504303),(1082,8855419025868775497821),(1083,8855301932278463569979),(1084,129204092354606),(1085,136351656190012),(1086,62128917250065),(1087,12684107832),(1089,8043627195683929735324),(1091,4464621025927287545904),(1092,1094477525801844870),(1093,562985691509096496),(1094,8523328107792261324935),(1098,1085496714558021771),(1099,139104596893867),(1100,1139543212648366288),(1101,136904768675993),(1102,1139547611231568050),(1103,1139543212648317130),(1106,1117024664621293736),(1107,103914385932352),(1108,102814874558598),(1109,73148055830984780174442546),(1110,1040432131049119914),(1111,792729753295634571),(1113,139103053766856),(1114,136345952133207),(1115,136354474958935),(1116,136905573982361),(1118,9150593972441799458873),(1122,1121529912374952103),(1125,1058448728581857446),(1126,1062978718233223343),(1127,132504104698031),(1129,1094504467595583658),(1130,1139547611231748312),(1132,1085494517078286505),(1133,103916131229862),(1135,1837517582073692185),(1136,1040432130981970062),(1137,1134992872366907451),(1138,68723839205405),(1140,128650578813027),(1144,100616656593031),(1145,138542827659312),(1146,9150670557827942449320),(1147,623997044398305785206686482577),(1149,102816619372691),(1150,132505715417264),(1151,1135030266030686301),(1152,129206173802669),(1153,1080943082386087984),(1154,481918149437284378),(1156,35737886384145),(1157,932341891634372743),(1158,9298244509318241452204),(1159,98967926169768),(1164,138555109056627),(1165,1053944579265749130),(1166,1116998270905163831),(1167,76169447916702588443394204),(1170,8855473044873370263623),(1171,544999333096251417),(1172,3800470679781707800623),(1173,129207784136843),(1175,1139540460714565787),(1176,129207784038539),(1177,66524816007216),(1178,544997684231733304),(1180,117657945956491),(1181,9335043359741414219832),(1182,864753254016565286),(1183,1139544862318485724),(1184,105565331071033),(1185,517967838720778295),(1186,139102986346675),(1187,136904298602665),(1188,1139514067670278232),(1189,139104060407989),(1190,103915594293390),(1191,96218677321870),(1192,1085496717980852429),(1194,517946946456313882),(1196,1121524965713928361),(1197,15033139288),(1198,139102986403949),(1203,1080977169931051089),(1204,186372858675272),(1205,15101075480),(1206,1121528813870252205),(1210,4464621029226292117529),(1211,563012083009683516),(1212,83568722632727),(1213,563012083009585200),(1214,7084252354570109820987),(1215,121510599155912),(1216,9150670557827942711496),(1217,136904298930380),(1219,544999332425170969),(1221,132506252378321),(1222,9298167919527810760758),(1223,1094477526070509718),(1224,1094477526070542490),(1225,869297544030929050),(1226,139104060383445),(1228,100617461899411),(1232,1094498968359362743),(1234,563016481593032760),(1235,27506161805062804009533446),(1236,328071086316460095474590004743319542161580),(1237,1099011915513651410),(1239,136352328237116),(1240,544988887400505424),(1242,981847946591658006),(1243,1094501715594895529),(1244,1121528813870252208),(1245,132502963167313),(1246,132505110650929),(1247,8892267458776856535065),(1249,8892375597952793968813),(1250,134702725243050),(1252,73148055830977081713885206),(1253,1099011914909311159),(1255,83571004678233),(1256,9187564045424129376432),(1258,1139539913106628796),(1260,9298167939323382210648),(1261,623993417178057513059625566343),(1262,1085494518957400233),(1263,1824026575072108616),(1264,14831853656),(1266,463919145969901590),(1267,68725987016733),(1268,8670987639222433071242),(1270,436896997308817433),(1271,68725987041368),(1272,68723839295544),(1273,544983388365709337),(1274,544997684231815238),(1276,837765199746654355),(1278,563012080190742557),(1279,132504104698025),(1280,62128917282895),(1281,13356163207),(1283,1035928531555958952),(1284,37481165033591828967596120),(1285,14161469587),(1286,136904701575337),(1287,8855365002466603892783),(1288,1121529913046130869),(1289,73450914556265487358607560),(1290,8560329705974331457736),(1291,1040455772629557383),(1292,134702725243034),(1293,129207784546474),(1294,1121530463808970968),(1295,1139547611231781084),(1297,9334894773395344654475),(1299,76171514204273412018700455),(1300,1121529911972389045),(1301,932354536085250214),(1303,8670956106328527200413),(1304,132506990682288),(1305,8707921672962785788108),(1306,1139544860908806312),(1307,1139544312227045589),(1308,132503232192657),(1309,1139539913039290541),(1310,1139544861915750605),(1313,1121528814205984976),(1315,35737819283481),(1316,12282380423),(1317,1139543211641249949),(1319,132504104632497),(1321,133605831123122),(1323,9335151511563212128460),(1324,1842040971433844776),(1325,8670811988390866698375),(1326,8965964399369407144070),(1329,1085497266527543352),(1330,131945757810735),(1331,842269349196734603),(1332,1843278),(1334,1139540462862344379),(1335,1035928531555983534),(1336,9187573055923462873301),(1337,138548934877277),(1339,16711065705),(1340,76171292834334579537576138),(1341,792729753094414482),(1342,544999332492271641),(1343,225331384385924658206408327174),(1344,134697892724818),(1345,563012083009781840),(1346,1139547610761617589),(1347,75264524642109967228846280),(1348,16711876725),(1349,68723839295536),(1351,1139543212648267957),(1353,139103053611165),(1355,932341341542989970),(1359,132506990485680),(1360,1085495067505336465),(1361,76171477315286115515269330),(1362,396364601266618375),(1363,1094504467595583690),(1365,1139544311555596466),(1367,51132592922694),(1368,842273747377504394),(1369,15033106512),(1370,62128917250127),(1371,1085496717980950733),(1374,127008761258150),(1376,8966176092743968186543),(1377,1040455772025577647),(1378,1008911881928704047),(1379,1139543212648243404),(1380,1139544311555645621),(1381,508942496047759407),(1382,846779546028187787),(1383,1058449279075721355),(1384,118207768879242),(1385,8965964399368870273158),(1386,72542633163494654481055808),(1387,4243215057748501389391),(1388,136352328294582),(1389,1794126),(1391,626472924476808986263375126680),(1392,1139543212648112304),(1393,9298244509318174605513),(1395,133603213631654),(1396,8966176069101917806726),(1397,614090803558139187331616596134),(1398,1139544862318362829),(1399,16711065689),(1402,37782510950181813489213480),(1403,136903762043084),(1404,1121523315976511686),(1405,8560329705974532849870),(1406,136903761952921),(1407,136905372664009),(1408,76473450479738445022986409),(1409,1139541013624946888),(1411,1139539913106481325),(1412,1139544860908806325),(1413,1139547609687875765),(1414,134702188298408),(1415,8929070911221921120426),(1419,8670987648019867975723),(1420,1139540462862180509),(1421,1139539913106366621),(1422,136905372663977),(1423,139104932995265),(1425,517963990765748250),(1426,134702456807590),(1427,132506721845329),(1428,75264192524144450668519590),(1429,1085463728604979342),(1430,136905506881717),(1431,139104395591853),(1432,1094498968963309715),(1433,9335174031210750632136),(1435,139104597278893),(1436,69823804402924402805981206),(1438,1121529911972421813),(1439,68727597441077),(1443,8966153550553756844200),(1444,9335174031211019157681),(1445,9298280541963551113388),(1446,1058462474557808840),(1447,1058442131310518414),(1448,626471110792823555704424341674),(1449,1085496716772614289),(1450,1008927827197239452),(1451,1842034374364004401),(1453,9187577560622870315189),(1454,1085494517279613073),(1456,309521281802277595749064212552),(1457,1121529913046376658),(1460,1099011913835520147),(1461,1094478076094660755),(1462,66526963753040),(1463,1044962121035997319),(1465,1085470876840091821),(1466,14026547288),(1468,626472622208523650349258932396),(1469,517963990832963606),(1470,517963990832963654),(1471,544997684231667760),(1472,139104395559032),(1473,1080963428250927248),(1474,139104932790453),(1475,1139547609687883957),(1476,127005875372207),(1477,9335174021312260038825),(1479,76473745654662473696542925),(1480,9335151511563211866289),(1483,136904768463029),(1485,995415378242396298),(1487,139101979648157),(1488,1085463728873414795),(1489,128100688592944),(1490,981847946591658054),(1491,74962367014719950362837190),(1494,68613440138143526198296711),(1496,1116998272919207993),(1497,1058448728716075162),(1498,1121523314097250473),(1499,1094503917571096746),(1500,1085495065290580110),(1502,66524816048153),(1503,68725651284021),(1504,1747432393037717551),(1505,123709890822301),(1506,35738087759897),(1507,1819489987075645487),(1508,102816485294234),(1509,783685715971620923),(1510,133605831155925),(1511,7084369463005371957271),(1512,133604757184693),(1513,1058449279075868826),(1514,1094503917571219669),(1515,1085463729074946190),(1516,981904030141407378),(1517,8486322025257252274310),(1518,8633913992245169733770),(1519,1139544860908757149),(1520,9187564045425740357849),(1521,1044962122311000233),(1523,1094478076094881962),(1524,8670987648019868237962),(1527,128107668996300),(1528,136904701575369),(1529,1121529913046163637),(1530,1040428282691272873),(1533,9335174016363987919017),(1535,98414076256354),(1536,436896997912551441),(1537,124258908258418),(1538,1094492919233421465),(1539,9150670557827942441133),(1540,8265082710607321956496),(1542,8966135548799832473746),(1543,563012080190840849),(1544,127005875363990),(1546,8523413684433464967302),(1548,4280162589091381600311),(1549,4464575989931483717654),(1552,132504104689837),(1554,127008760782983),(1555,562985691509022737),(1556,1139547611231699154),(1557,1085494517749383337),(1558,9335174031211019157671),(1561,1085496717980573866),(1562,1761376),(1564,79170139185167),(1565,113259361722383),(1566,105560699969583),(1567,463918595744325646),(1569,9298140903428007329856),(1573,562985691509047338),(1577,6936818043812968784040),(1578,1080987070502650012),(1579,9298240005709620797519),(1581,824256600088977543),(1582,102816283992218),(1583,1085494517682217105),(1584,8523413693231168536710),(1585,1094503917571063974),(1586,133605830647955),(1587,1094503917638443174),(1589,72543150100227312495427638),(1591,995415378779332754),(1592,6862977020473640075402),(1593,9335169526511208620205),(1594,1139539913509134509),(1595,1139539913509036205),(1596,9298122867041077305433),(1597,131955220553809),(1598,1085495068646342832),(1601,37783396502000237560561704),(1604,9298280541963685331113),(1605,117657945514073),(1608,9335151511563211866284),(1609,71032730812578761746538634),(1610,1058470170803527855),(1611,8265118743802991411374),(1613,123709286932626),(1614,1040445325188653191),(1615,1040455770549117063),(1616,792729753027223687),(1617,6899893028269067485329),(1619,96217066512527),(1621,130304208887976),(1623,100617126535334),(1625,132503232192687),(1626,9187564043223696793773),(1628,1085496717980590253),(1630,1121530463741853863),(1631,1103484724587069579),(1632,130303873360038),(1633,8633913992795529773222),(1635,4464621031976145002543),(1636,563013732679901244),(1637,139101174456496),(1638,9298244509318174744777),(1639,1121528814205984944),(1640,12953436313),(1641,292766414526455825),(1643,1094498968627798197),(1644,1117013113775595599),(1646,53332421509149),(1649,9187460452737296728210),(1651,1094503917571219657),(1652,133602945179798),(1654,1139547611231518873),(1659,9335174029561348718773),(1660,684613671599136823),(1661,15772475506),(1662,128104850071694),(1668,1103511113872875695),(1670,9334899240155627520048),(1673,1008925627905581208),(1674,9298276039463032750258),(1675,1049437680969285774),(1676,517972787999858726),(1677,128106460790951),(1679,1103514962096447634),(1680,8265123232005697019962),(1685,74962293209700666021634215),(1686,12282093703),(1688,9187577558970112794774),(1689,9150666051479267508390),(1691,106110456045647),(1692,8486524694388450672815),(1693,1695834),(1694,8707921672960638042284),(1695,1103480874954039442),(1700,100617462005907),(1701,1121523862846480534),(1702,16376463480),(1704,73148277209932459902959638),(1705,1058449279075877039),(1707,1058442681200779430),(1708,1008927822968979600),(1710,62871780364736984255660168),(1712,118209782366361),(1713,8892389116999019921579),(1714,737358),(1716,72543851081002966320513192),(1718,842273747646120104),(1719,106115422871725),(1721,8929151952371149840465),(1722,8929278093848820244506),(1723,8043694750228364476572),(1724,544999334170386488),(1726,4243233078744281964594),(1729,133603213631623),(1730,842273747176325270),(1731,842273747176317063),(1733,8080516175280025903165),(1734,4464630029828476837910),(1739,1837521980254511180),(1740,563009333223759931),(1741,563016481593196636),(1743,118209782145048),(1745,9298240006267967250602),(1746,702611573675876402),(1749,127005875388591),(1750,1040434330542112918),(1751,69823804974949733793865862),(1753,8389369885),(1754,8080516174183870578843),(1755,126457662332999),(1756,123158255870139),(1757,136345952157783),(1760,1121515062860415036),(1762,16309346410),(1763,15503081578),(1764,1135044011537260713),(1765,544983387358937113),(1766,517946396499173398),(1767,1139513522210095258),(1768,120409946644614),(1769,100617059377302),(1770,846779546028318867),(1771,563013732679901276),(1773,1139543212715114672),(1774,139104933011688),(1775,8486484121854260568154),(1776,1139544861982597307),(1777,138554573168781),(1778,70729023428980979902242951),(1779,85768014356507),(1780,9150620988537844391975),(1781,1053955568677117978),(1784,544997681681260569),(1785,1085494515534741673),(1786,62126769537071),(1787,35738154885145),(1788,1794144),(1789,134702725259445),(1791,9187577550176570228888),(1792,1121528812863389868),(1793,1139543212648169641),(1795,1099011913835569335),(1796,1067480117562171565),(1799,127005875183751),(1801,98967926202513),(1802,1837537373954220104),(1803,837770148085809267),(1804,1040455772629491847),(1805,74962256293718159898493070),(1806,65893393987035604089716874),(1808,1058448728514699406),(1809,468430992672481327),(1810,139100906021032),(1811,133603213631638),(1812,932341891634380939),(1813,8523413693231168536719),(1815,70729798237272470224715911),(1816,824255500577259655),(1817,136905574195431),(1818,136905574064281),(1819,9187573052624927580329),(1820,72846451650961772264423600),(1821,623997044324487282614945054891),(1822,76473487305652255388516522),(1823,1085496717511073962),(1824,508963937799643153),(1825,8966135553199758000274),(1829,91812912316438),(1830,9187573055923462873297),(1833,100615582834826),(1834,68725986951197),(1837,1139543208688459933),(1838,279803768429039432424491483185),(1839,73148683038287243408384145),(1840,136904768585881),(1841,1121528812057993369),(1842,103916399558813),(1843,1139547611231649980),(1845,563012080190840879),(1849,563013731606028348),(1851,9335174031210683621558),(1852,9003105606937009897652),(1854,1139543212648169648),(1855,73450914551752541345202310),(1856,1062978718233125037),(1857,76171514204273412018692263),(1858,1085468127255675049),(1862,91816201084998),(1865,136904701452441),(1867,3984978655114472939567),(1868,1089973376687399081),(1870,436892599530430478),(1871,138553095626845),(1872,9298276025712023183453),(1874,138544975405144),(1875,138553095626840),(1877,8486339991271142645818),(1878,522480784801194034),(1880,9187573052623585460403),(1882,134154512908402),(1883,76171477148609492753850455),(1884,563016480385097815),(1886,1053939631262097546),(1888,130304678666394),(1889,842269349196734606),(1890,932341891634348167),(1891,75264229273503114548084790),(1892,3288653839),(1894,1121528812326486185),(1896,932356183070220359),(1897,517967839324987442),(1899,4243192539750297198647),(1900,66497856824778177679360139),(1902,517964540790104090),(1903,131947905613903),(1904,1049431081818857606),(1906,136349643120727),(1909,436896997912944662),(1910,8707921672960839467182),(1911,1121528812594897041),(1913,932341341542989959),(1914,1824007880823758854),(1918,9150665977802995195921),(1923,1085496717980688557),(1925,824254950418817166),(1927,846779546565230738),(1928,136905507012789),(1929,131945757900847),(1930,990912328102002771),(1932,1139543210835968173),(1933,1117012564825088087),(1934,1116978476005154903),(1937,74962367014719950362878150),(1939,57730870747223),(1940,1139543211641364653),(1944,9335174019114981859481),(1945,9150404794861318774800),(1946,9150404794861318799407),(1948,9335169514413695025309),(1949,66524816048183),(1956,4169428079254035374094),(1957,76171182140359338062487722),(1958,842273747645841542),(1960,127005875372078),(1961,1053905541703458854),(1962,9298167937122211668057),(1964,9298275972385373749304),(1966,842273747377684630),(1968,133605830926517),(1969,106115489980589),(1972,9150666047630171045977),(1974,136353804386393),(1975,9150566911255912357917),(1977,752164366870970471),(1979,119857236893723),(1984,138546317598781),(1985,1094477526070583465),(1987,1139544310817661106),(1988,76471457997153916479946886),(1993,70729023424472431063023751),(1996,6641620596288398672011),(1999,15100747804),(2003,75264524642109967430238414),(2004,69520134529876093897367686),(2007,579421832443650317704653144128),(2009,1053962173397303378),(2020,97315168198715)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2083882 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f613e831f0bc5 0x51c03e803707fd 0xb400985550002 0xa8c0824013804a) (w 0x126c254845b083a 0x42aa827d0cbe 0x126c2548104804b 0xde3688180805b)) (q (w 0x4c000882d17a2 0xb415180368137 0x4c000882d0136 0x15ac3ee4025804a) (w 0x159c14582770822 0x94332868111fe 0x15542ac82470146 0xc40098c350002))) (q (q (w 0x4c0af821b0aa2 0x15440af40258aa2 0x2bb462a40378026 0xa8c016803b06be) (w 0x25143688f870cbe 0x441685550ab2 0x85201dc0370aa2 0x1c1c0048081006a)) (q (w 0x23d422640358b0e 0x156421485470bd2 0xc461a800102ce 0x15442aa803b004a) (w 0x422d8b688137 0x156404d8034813f 0x942a880310aaa 0x64201ac09f006e)))) (q (q (q (w 0x85c01981af0036 0x12a404e802d042a 0x197432d829f0936 0x40b38559006a) (w 0x155401b80250062 0x215c7d9401b8aa2 0x111401680330012 0x15ec32e865b053e)) (q (w 0xc400085590036 0xec47f8037004a 0x22e404f85510aaa 0x1eac07e87948037) (w 0x85a01acfaf005b 0x161c257809d0b46 0x107422d843301c6 0xdc0128559006a))) (q (q (w 0x12c415282a70542 0x155401888ff0aca 0x1544000801b0d02 0x85a01acc350026) (w 0x41404e80330322 0xd41bd885715a2 0x1a0447f85650962 0xdc00d867d054e)) (q (w 0x59c2aa8031004a 0x6e2a88c350002 0x238c3be83170fb5 0x6e00d829c804b) (w 0xb201ac68117bd 0x9f4088402d80a2 0x30d42a885550ab2 0x400d80350026))))) (q (q (q (q (w 0x111427b4037905a 0x7346f5403b967a 0x41c01d85710062 0xb419382f505e6) (w 0xdc3ce879700a2 0x4c00d882d006a 0x15542a88001186a 0x12a415f40138ab2)) (q (w 0x6e000801304f2 0x197c51486810ae1 0x4c13c8c050036 0x62aa85510002) (w 0x17da009c2210e95 0x18a00dc5ef1956 0x24943fd402d9332 0xee4c186ae806f))) (q (q (w 0x2d6a031c2411d99 0x16bc746409b8cfa 0xfc41e88048813b 0x2efc0f286d88093) (w 0xd3c1a6819b0d86 0x12c0ed86e8813f 0x1ea2051c2e705ca 0x3584053c75d05b6)) (q (w 0x1de41818da48157 0x2ce1c781e2815b 0x1e6c1bb84c313c9 0x53c3cb40b78eba) (w 0x34e0c6834e817b 0x2e246d582791965 0x294168896a81c7 0x126207ac7a90f26)))) (q (q (q (w 0x3f62248b7d01ee 0x18243d385870845 0x12c4270898316fa 0x1ea2088c79b0f3a) (w 0x24cc41d40b7816e 0x1fb208ac7e70f82 0xd443f487e51af2 0x1f945bf87ec8267)) (q (w 0x1d143ee84150fd2 0x15f44fa41358fd2 0x1b94179413d86d2 0x506194827d0766) (w 0x30617b80c105e5 0x27d20aec4e700c9 0x205440e81a786d2 0x6c6669873c835b))) (q (q (w 0x84c07c818510f5 0x86c0c681af165e 0x1e44181829505d2 0x1e746f387950362) (w 0x1de43cb87950a9e 0xec41d786e8836b 0x9cc5c082d507ee 0x8b40d78b2f069a)) (q (w 0xba410d818d044e 0x6c40da8db7052a 0x1e642a8879b0e7a 0x153c3ce8de70aa6) (w 0x1e5c3bc87950606 0x6d626189be8363 0x2cbc5c081530eba 0x10e43cb85510f36)))))) (q (q (q (q (q (w 0x24143d141b78362 0x91c51c8791151e 0x1e746f3856f036e 0x1de43ca83030a9e) (w 0x37d20dbc1b10f2e 0x1e5c3bc87950606 0xada0ddc1b70f4a 0x1e4c05283f70922)) (q (w 0x8540b6818500ea 0x197c3408e130426 0xebc27d8445113a 0x2aac70941cb9b8a) (w 0x27d40b6857b0426 0x1e843d287a90632 0x4445c2833e83c7 0x78c733807f143e))) (q (q (w 0x1e643cd81cb1b6e 0x9840db81b10aa6 0x379c17481af05ce 0x1de43ca83030f3a) (w 0x15bc0dd87910f2e 0x1622088c5510a9e 0x1e4c1d585f70996 0x35d4224895509f6)) (q (w 0xba40d781110f4e 0x1e6c2a981b70f4a 0x1e54181879d1bce 0x15442a787970ef2) (w 0x5541bb8b388223 0x15443cd84490082 0x15ec76b41b184d6 0x1e6c2a7879d0362)))) (q (q (q (w 0x1e4c3ca87a70aa2 0xddc24c41b18082 0x1e6c2a7879d0892 0x1e9c02081550aa2) (w 0x1e6c08881b11b6e 0x2da0d8c5530aa2 0x15440aa857310ba 0x1e842a987990082)) (q (w 0xfc5e540b78392 0x2cdc73c85f902d6 0xb743ca80410d9a 0x262c073403f8f46) (w 0x147425a8aa4836f 0x6cc6f5816304d2 0xb9c17482630372 0xbf419b816b0326))) (q (q (w 0x1e4c2a887950f36 0x1e743d183af0082 0x1ea42a987990a9e 0x6e674b87908367) (w 0x154c3cc879d0e0a 0x17e43d1854f0f2a 0x5aa0ddc56f0da6 0x6cc36981bb00d6)) (q (w 0x1e8c1d7803f0cf2 0x379c0d882dd016e 0x1e743bc87990f2a 0x4442b7854f0aa6) (w 0x1ae2b7807a807f 0x161469e817b15d5 0x2de4c1885c80f7 0x192a088c2511855))))) (q (q (q (q (w 0x12dc56b81b18afe 0x1c74391852b08e2 0xeb41d886d50dba 0x35c22484fb09ee) (w 0x98415f41b381b2 0x72e2bf86510377 0x78e46f844915ae 0x13d455783690395)) (q (w 0x1b7c39181e3075a 0x1acc0d981131dea 0x1e6401f81290aba 0x153c3ce84490aa6) (w 0x1d7406c80d701aa 0x1e420d9c5510f36 0xf5c1b08e971586 0x11c426c41cb955e))) (q (q (w 0x1e8438e81cb0a56 0xb8c089857d0daa 0xebc3998d750b16 0x157435981b30bba) (w 0x154c3cc803f0252 0x1e9c2a7879d0892 0x1d7406c80d701aa 0x2be2089c5510f36)) (q (w 0x2c6c342835f0b16 0x2e140b58b37173e 0x12c41b08db70f16 0x36345bd84990f52) (w 0x1d743d384490226 0x153c2a9879d0f26 0xfc2a8879b0ade 0x1ea416d89868227)))) (q (q (q (w 0x2cdc03f86650253 0x199433c81288367 0x27746db84988253 0x1cd432d8539088a) (w 0x15ec2a785510aa6 0x1e743d183af0bc2 0x17e42a987990a9e 0x1ea20e5c56f0d9a)) (q (w 0x72405b8db70c66 0x72e2a981cb147a 0x2dc3d482db12e9 0x24fc51e87a10f4a) (w 0x6e20f1c56f0392 0x15040f187a30422 0x1b342fc81cb01aa 0x1e5c0d9816b0252))) (q (q (w 0x1e643c9875d0082 0x1e6c2a785530f3a 0xfc08980350aa2 0x261c41d41138ade) (w 0x261c40e41298ede 0x1e440948e970ed2 0x17e415b816d1982 0x199448e8a690da6)) (q (w 0x2cdc03f8b1b067a 0x44c4bc856f0a9e 0xfc0a785510f36 0x1d744c387a88253) (w 0xf341ab41b3923a 0x19d42e1872d14ae 0xd841c6846d0b56 0x161c2228499092a))))))) (q (q (q (q (q (q (w 0x6cc3328e790cbe 0xadc130826302da 0xaac359891d056a 0x37720d9c9790c86) (w 0x19e473c85870b8e 0x2da0d9c2ab0366 0x2de2b78a1f0c12 0x6e64f286a31065)) (q (w 0x72e3f68df70ee9 0x130c4038d790ee1 0xbf448e81b90396 0x29a433286d300f6) (w 0x154c2178a3d0c12 0x5ac05b879b12f2 0x53c2b780350aa2 0x28dc580407b807e))) (q (q (w 0x24d43f241b98c06 0x72e261893b0fd2 0x72c3b881a70ed9 0x3243328e790af6) (w 0x1ec0dc8a69123a 0xaac0d980b70f52 0x15bc01a812902d6 0x1e6c089803f029e)) (q (w 0x5ac0d981c90aa2 0x15bc01a814f0252 0x15443cd8113007e 0xad413587a680f7) (w 0x44c4bc891d016f 0x53c03d85510f36 0xb2c3b940c9807e 0x1da416587e08253)))) (q (q (q (w 0x69c60c87a6834f 0x1e6c2a78979016e 0x53c03d81130aa2 0x5aa0d9c665007e) (w 0x2dec09441cb9636 0x12c405b81a71392 0x3240a781b30d5a 0x153c089897900f6)) (q (w 0x1e5401f85510f36 0x1d3a01fc03f0292 0xda41ce80371c82 0x20fc7208754806f) (w 0x16643d0407b8fd6 0x112432784990562 0x54c635803700f6 0x16bc0d284ff0f36))) (q (q (w 0x2e2c3578a690cca 0x154c5068b1d0d5a 0x153c3ce803f0aa2 0x1ee5818d74806f) (w 0x1b1c1af89d509c9 0x3f41a640b78d0a 0x1d743d387971b6e 0x2dc36982fd0f3a)) (q (w 0x69427f879b06ee 0x15442a985c70ba2 0x2de2a7803f0ade 0x1e743d38db70775) (w 0x1ab405b86ae8193 0x2c2c42e816b006e 0x2e2c2b9856f007e 0xfc2b78b0b02d6))))) (q (q (q (q (w 0x1e94080873c806f 0x2fd40d485ab06c2 0x38842c4807502f6 0x2de0e68e5f06a6) (w 0xbdc07ec2fd0861 0x25202ac79100aa 0x29a405b80551a5a 0x1562a9854f007e)) (q (w 0x36b449c8153141d 0x154401f85530b5e 0x1a3c07e86d0812b 0x15bc2a9838306b6) (w 0x25408741018aa2 0x25601f817f0b56 0x18a41d080a90e7d 0x16bc0d481ab0ba6))) (q (q (w 0xf42b983a8821f 0x1cfc1a78134807b 0xf621a803c8227 0x54c0678573090d) (w 0x43c089803d06de 0xbdc17e832f0d8e 0x1c495805308ca 0x17c45f485f70bf2)) (q (w 0x1e4408080950b12 0xdc2a98a69016e 0xfc0b580550aa2 0x18aa01ec54f0ade) (w 0x5340394095987a 0x3b4c3a540738152 0x9840398d730e92 0x7c01482bf0a82)))) (q (q (q (w 0xc2a785510aa6 0x1cc39f40cf880e 0x16bc0d481ab0c52 0x101c20a80cf0b56) (w 0xf142f985f9012a 0x16242bd817d14d2 0x153c2a9800317d2 0xd641ae836e819f)) (q (w 0x1e4402a803d019e 0xfc534816b016e 0xf601b854f0aa6 0x1e4401e80fd1c79) (w 0x29a42b7816b016e 0x1e942a9854f007e 0x1041928e3c807b 0xf601f856f007a))) (q (q (w 0x7c0d4840700e5 0x28547158c61012a 0x7e2a8855310c6 0x1e5c02accc70f41) (w 0x1543d440739bd2 0x24f40b6801f0f2e 0xd6c3d285530162 0x17e430485e90d1e)) (q (w 0x1e440e886d30da2 0x29a42b7816b016e 0xdc01e81af007e 0x29200fc5530a9e) (w 0x1e5c111834b057a 0xbb43d2893d02da 0x2dc3c8801f05fa 0xfc01b8a6902d6)))))) (q (q (q (q (q (w 0xf40d785530a9e 0x1e440ab816e803f 0x2dc01e81af003e 0x153c01f855302d6) (w 0x35a4665401f94d2 0xaf4039403d807e 0x1e9449e816d1a66 0x7342f4803d0f22)) (q (w 0xca42fc82f3035e 0x7c0b3894b128a 0x7e01b803f0ade 0xf640c85e5106d) (w 0x206c0d68ddf102d 0x285401e81211006 0x59c1ac81af0bb6 0x2de42fc861b138a))) (q (q (w 0xf62c586d30da2 0x322039c0d30f2d 0x1e5c3d2887b0996 0x3d7438f40958f36) (w 0x54c04a80d506ee 0x1cc2a8854f0aa6 0xfc2a9803d05fa 0x7c53485510a9e)) (q (w 0x1ea01ec56f006e 0xd744a28dcf020e 0x1e6c30b8b7906b2 0xf40208a6d064a) (w 0x15bc2a78553003e 0x7e2a88037007e 0xbd40838d750f35 0x15442a7803f0aa6)))) (q (q (q (w 0x20247568838807b 0x15b2039c79d0bca 0x1cc0d78b0f13ba 0x9841ee89451156) (w 0x162c01f8553007a 0x1b4433286d30bf2 0x154400f854f0ade 0x1ce76484aa807b)) (q (w 0x27746db87a107ee 0x1e8c1d7887b069e 0xbf42c587a70f2e 0x15443cd85530f32) (w 0x54c009879080f7 0xb6c3dd87690ac2 0x20741a6834f059a 0xc940b5807b0fc2))) (q (q (w 0xfc01e82fd0652 0x4e01b801f0a9e 0x2a3c0b5857501cd 0x15bc00f80130c06) (w 0x19fc4e5887a8027 0xbf41a7821b0d8a 0xdc009832902d6 0xfc1928797007e)) (q (w 0x1e444db8f34803f 0x86c61584391352 0x7c3cb8587069e 0xdc2a885530372) (w 0xca40b582fd0026 0x6da00fc03f064a 0x5ac00f835d0c1e 0x1e4200fc03f0652))))) (q (q (q (q (w 0xa0c15e81771e26 0x8cc0a98f32807b 0xd341a780af1762 0x7c19282fd006e) (w 0xca40b5803d007e 0x7c01f801305fa 0x7e01f83250f2e 0xdc3d4815519f1)) (q (w 0x1b442a8879b0cca 0x1043c9856f003e 0x371402a87a4807b 0xa0c44140558f52) (w 0x73402a879080f7 0xf43cb85dd0c06 0x4c00f86d30bf2 0x1562b7803f006e))) (q (q (w 0x25617986550af1 0xfc2a7855300aa 0x4c2b7801f0da2 0xad424684fa80ab) (w 0x25043c983af0d46 0x1e8c3cd879d0f52 0x15442a78a69015f 0xbdc08382f304c2)) (q (w 0x15bc00f86d10cca 0xfc01b803d00aa 0x17e42a78126806f 0x1542b786d314d2) (w 0xde00f8037035e 0x7c01b81fd00f5 0x4e01f854f0026 0x10fc1308283073d)))) (q (q (q (w 0x7e2b7803f0026 0x185c733806b015d 0x199429e854f0aa2 0x2c1c7948a69166e) (w 0x3b04083843f04c2 0x4c2b7832d0da6 0x20ba009c01f007e 0x20fc40c88371afa)) (q (w 0x4f440a401f9016 0xde40e88171006 0xf666783e31371 0xc201fcab709ad) (w 0x22245d940558a8e 0x1ee18f8be680d7 0x33b442e89831bfd 0x6ac77040af8cf2))) (q (q (w 0x2f54673835e8163 0x33e28b89b0816f 0x296a069c0410f2d 0x3da42b440e7811a) (w 0x3af40ea40fd904a 0x43e6be87a28203 0x3542089c7a10f3a 0x98408941218ad2)) (q (w 0x1e6c5a38a490f4e 0x155c16081830312 0x9c27f41278ea6 0x360c2c54127824e) (w 0x29c4844129942e 0x1e4401881358e7a 0x4f6093855301a6 0x1cf443e8cb30f49)))))))) (q (q (q (q (q (q (q (w 0x360c5248d5104ea 0xc55880d50ece 0x3d720b7c183042e 0x3bcc0df816f01ca) (w 0x49c09e808d0306 0x3592093c5530aae 0x29c1a8413d88ce 0xc43b3813c82df)) (q (w 0x39c1f682c101aa 0x6241be8c630aa6 0x4f60c484ff024e 0x9d463a8f07144d) (w 0x360c2c48a491b0e 0xc409e813509fe 0x154c09380e70f22 0x21cc41240e781a6))) (q (q (w 0x20a46f8876a824f 0x10ac3b3856901fa 0x39c0698407085a 0xb6c09340fd8f22) (w 0x16d2093c8290ed6 0x1a8c41f81e108e2 0x1a946f88bbd06a2 0x15a42b283d305b6)) (q (w 0x79a09ac0d30f52 0x37d466386250836 0x1da43ba87710a26 0x15a42b283d3026a) (w 0x1d9c2ab80d3024e 0x1db416d8624824f 0x49c419882f1042 0x1e442a980d30ece)))) (q (q (q (w 0x1d9c4df41279b06 0x154c3d480d30eba 0xc407ec0fd024e 0x3f607380fd02a6) (w 0x22943b389b70241 0x155c203842d0856 0xb0406a888d16de 0x48607380fd0312)) (q (w 0xaf2093c22302dd 0x317c5a981359ada 0x48409481270f4a 0x1e4407e8189111a) (w 0x4d207ec0e701a6 0x3f40c18f0b1d86 0x1ab207ec0e7010e 0x48608281450d22))) (q (q (w 0x139c27484e3192d 0x2ac407380330242 0x3f407282bf0006 0xf245cf8d768067) (w 0x3a0c63a832d0202 0xc2138eef080a 0x40600e8589010e 0x48674186851979)) (q (w 0x10b451c85530f05 0x7404381010242 0x281c5018d8704ea 0x155c0208d8309fe) (w 0xcc07e875301ce 0xcc0c484fe8067 0x60c27f403381fa 0x20aa019c0fd0066))))) (q (q (q (q (w 0x21e3e888251cd6 0x38ba073c22311e5 0x2fc71340fd8006 0x40614189a11c86) (w 0x486001808b1f51 0x3662093ce351231 0x4a654585670c46 0x386a09ac16704bd)) (q (w 0x189209ecc25030e 0x12ec49a417d8976 0x1a8c23586bc834f 0xd2c52c87130cde) (w 0x17c20d5c6290b72 0x19ac0d841ad9e96 0xebc36e89a70e46 0x9e472141b18762))) (q (q (w 0x6b46d18d528367 0x153c01841b7839a 0x144c20687128373 0x102426385650ad2) (w 0x87c16b835083a3 0x3954059834c83ab 0x1aaa059c52913ce 0x1bea0f1c1cd138a)) (q (w 0x69466141e595c2 0x144449d41e782ca 0x37cc2e18d6283db 0x10042fb41fd8b52) (w 0x16fc3d74201842a 0x9040fe420792da 0x8462df8e3a83fb 0x39f210fca591e75)))) (q (q (q (w 0x130c49d41e583ca 0x1a641a6423385b6 0x96e2e1816a84a3 0x370212fc1e70c7d) (w 0x15f43544263860a 0x9ce63187a684d3 0x9d628985150e01 0x1cf43d282e10f3d)) (q (w 0x86c12282430026 0xd5213bc32506aa 0x104334828b83d2 0xc94145429d864a) (w 0x1d7430087a88517 0x19e43ae87a90986 0x104023879b0cca 0x9641aa4047853a))) (q (q (w 0xa7e0b2832514da 0x4e4023850716a1 0x264c1798157053e 0xa7413b83250516) (w 0x1cf2023c1551842 0xa8e25d829d863a 0x1e7c152c85b0acd 0x1340fa8a6d0a22)) (q (w 0xac602381511996 0x1341248d59053d 0x264c02382771996 0x256a023c2b10516) (w 0x144435784b10aee 0x11c0b58ccb0352 0x37fa124c687009b 0x59c665825902ae)))))) (q (q (q (q (q (w 0x9246f08277009a 0x10643ae404d963e 0x4c3cf42498e7a 0x93c3cd8b1f0492) (w 0x134585816b1996 0x9f423b404d808e 0x36c3e142498d02 0x93c1aa42598ee2)) (q (w 0x155c0b9428b864a 0x1e9c3cf8b7b0f3a 0xddc145816b0492 0x1e6c02681570ece) (w 0xd520b9c0470082 0x5ce192817304aa 0x1e6c0ad8f391369 0x1343b3817304ee))) (q (q (w 0x5aa124c2490f4e 0x11c192824913fe 0x11e009804106ee 0x1d9c0b9829d0f3d) (w 0x3344023804d0026 0x1924601404784ee 0xb9a026c4450af6 0x12520b9c30704ce)) (q (w 0x22743d34249888a 0xa2e00087a684ef 0x33da14ece771691 0x2bdc5c2429f963e) (w 0xade68a87a68563 0x6363cb818d07b5 0x25b424142bb814a 0x161c726887a85ab)))) (q (q (q (w 0x199431e865b1c0e 0x1b0c36087a50bf2 0x1e5410d844512ee 0x147c186834f0e66) (w 0x1e743d587a3062e 0x154c3cb87790f32 0x3532171c0130a9e 0x160c2ca85af04a2)) (q (w 0x27c36086ef0cca 0xc5c28f87a11b6e 0x1e6c3ce87ab0392 0x1e5c00086430ef2) (w 0x1774009854f0aa6 0x18c410a41c985c6 0x73c49888631466 0x1cd4004835b06ba))) (q (q (w 0x161422182a104fe 0x473f8d1b02f6 0x161479184be84a3 0x335c783825a85f7) (w 0x2ba12dc5850002 0x389451a86cf0c2a 0x384a000c00102d6 0xc066d58b8904f2)) (q (w 0xc1e01880890ab5 0xc2619583210391 0x153c2a981c7012a 0x1124333864a812b) (w 0x146c2fe86bc8617 0x2a8c34189aa863b 0x9ac16280a28643 0x8ec6ab40a38336))))) (q (q (q (q (w 0xc8e46987a68337 0xac2192c5850135 0x97454280470c12 0x13344a48a7c84bb) (w 0xcfe4e787a8866f 0x1e9a13cc2790f4d 0x9fc3d3427d84fa 0xd0633e87a684ff)) (q (w 0x1e9a1a5c6810f4d 0x16143d343578cb6 0xdb644487a686cb 0x1e9a1b7c6430b15) (w 0x19643d3437b8caa 0xe3632987a6870b 0x1e9a1cfc64308c5 0x115c3d343a188aa))) (q (q (w 0xea622c87a6874b 0x1e9a1d6c45d0f4d 0xa0c3d343af88b6 0xec633d87a68507) (w 0x1e9a143c2870f4d 0x23143d34285850a 0xefe32185888777 0x1e9a1e5c98f0f4d)) (q (w 0x2a8c3d343d19452 0xf6653887a687af 0x1e9a1edc8510f4d 0x294c3d343e18a9a) (w 0xf9e29787a687c7 0x1e9a1f4caa70f4d 0x1cd43d343f390de 0xfde59687a687eb)))) (q (q (q (w 0x1e9a1ffcba70f4d 0xe043d34411979a 0x105653c87a68703 0x289a20ccbf30f4d) (w 0x2dac3d3441d8c86 0x10ae50987a68853 0x1e9a216c9cb0f4d 0x2b9c3d3442f90e2)) (q (w 0x10ce3218dc88863 0x1e9a21acddd0f4d 0x30343d34437967a 0x10ee59987a68873) (w 0x1e9a21ecac90f4d 0x399c3d3443f9422 0x113642e87a68887 0x1e9a228ce430f4d))) (q (q (w 0x38dc3d34455976e 0x11663218b0e88af 0x1e9a22dcf610f4d 0x26ac3d343b38766) (w 0x80e321820288bb 0x1e9a231c6430d19 0x30b43d3446595be 0x11ae3218e9888cf)) (q (w 0x1e9a236cb310f4d 0x2c3d3447398ca 0x11de56987a68017 0x1e9a23fca5d0f4d) (w 0x1f543d344838a7e 0xc3618687a6890b 0x52243ceb10f4d 0x2d243d340158c86))))))) (q (q (q (q (q (q (w 0x12364c887a68913 0x1e9a24dcae90f4d 0x30a43d344238846 0x128646a87a6893f) (w 0x1e9a251ccd70f4d 0x319c3d344a59582 0x12a678887a6894f 0x1e9a049c0930f4d)) (q (w 0x190c6ba44b597a2 0x130e32184e4897f 0x1e9a263c8f70f4d 0x2ec3d344c98ffa) (w 0xf961f287a68177 0x15b2266ce270f4d 0x18bc3d344cf8c86 0x134e321866889a3))) (q (q (w 0x7a26acb630f4d 0x1fc3d3401f8c86 0x5060a087a680ff 0x1e9a0c5c18b0f4d) (w 0xb743d344d78d3a 0xd601a87a685bb 0x1e9a04dc09b0f4d 0x190c064407d80fa)) (q (w 0x13667c187a68193 0x1e9a057c0af0f4d 0x6cc3d3407b80f6 0x2de05b87a68367) (w 0x1e9a0e2c6430389 0x190c68f406b80d6 0x40608087a689b7 0x1e9a071c0e30f4d)))) (q (q (q (w 0xa743d344df9cfe 0xb5616a87a6853b 0x1e9a270cce90f4d 0x9443d342e385c6) (w 0xbee17d87a684a3 0x1e9a12dc25b0f4d 0x43d341c98392 0xc0618087a68003)) (q (w 0x1e9a184c3090f4d 0xc843d34095812a 0xc9619287a68643 0x1f5a272cf330e89) (w 0xcd446744e790ee 0x20a219acb1f048a 0x111427d44ef9ede 0x13e602d8ed889eb))) (q (q (w 0x1b4c368860f0261 0x13ee18286be8263 0x1e943cf885b0c55 0x141e2d88d188a0b) (w 0x144c286c41b1cb9 0xd342b4856505fe 0x34842b2451d86a2 0x2ad43e1452b8fa2)) (q (w 0x14be1bb89e48a5b 0x1bd2299c2611d69 0xd940db4535836e 0x106c34d8b608a73) (w 0x14ee2b386bd0aca 0x18ac1c8819f15e9 0xd443c286290a76 0x2c4082419f869e))))) (q (q (q (q (w 0x2db4277878c8163 0x70471443918ace 0x5940df854689df 0x14f620b85628a77) (w 0x5d615a81750565 0x300a250c5c50941 0x199429940b98172 0x5e22480168a67)) (q (w 0x14b63db852d0f79 0x207c40e82d11349 0xdba29fc0db16f6 0x85c1098e2b0386) (w 0xdba2a4c18502d6 0x78c1b7454b839a 0x7f41b785a883c7 0x1536719813483fb))) (q (q (w 0x2463081cf06dd 0x13ac01e835e8ac7 0xf647e89b90882 0xad45e7887304b1) (w 0x1106750882884b3 0x13ae149854b1c31 0x152e5438fa715fd 0x15ae012897d0fdd)) (q (w 0x5f22b6c51f1db9 0x12ec24a417d859a 0x1e7c2b7c79b0f52 0x2f6422f84790d5a) (w 0x111406a85530aae 0x67a05fc559017e 0x1e943d5879f07de 0x3d54422419f8f2e)))) (q (q (q (w 0x1f8c5b687ec88f3 0x15ac01287c88aef 0x3a7c6eb87aa804b 0x15e60a387788ad7) (w 0x117a281c50318dd 0x2a1dbc35d076e 0x254401f400b873e 0xd3c2388296807f)) (q (w 0xa5e6648977069a 0x1e821cfc3e50b0d 0xd842c885af0b56 0x372c4f986a502da) (w 0x11321f2c75d05a2 0x2db42b487a90962 0x1e6c3cf885b072a 0x1e6c77283e488e3))) (q (q (w 0x90c1aa43e58d2a 0x28bc3d145839b72 0x216c3d5897b072a 0x233c12e821b0f4a) (w 0x35bc0ad816b06aa 0x160c6dc87050f3e 0x97472a87aa872b 0x233c0b5824310b6)) (q (w 0x1de46dc870506aa 0x1e541ca81471ade 0x24645ff425d8f3e 0x6dc03d82f30af6) (w 0x1eac4bd87a310f2 0x1e5418f87a503fe 0x216c0b5873d05c2 0x8f412182370f4a)))))) (q (q (q (q (q (w 0x1e7c3ca821b048a 0x3994629407b84ba 0x365c370828f163a 0x63c11385550f36) (w 0x12c41a3821b045a 0x1cf429487790a4a 0x120c1208c88846f 0x9842828065099e)) (q (w 0x362c35d86b917a6 0x1acc11b834f05fa 0x14a43bc811f0962 0x104c2b485670f3e) (w 0x13c42a78d650f3e 0x3e43d582378e7a 0x91c12287970476 0x2eb465382368487))) (q (q (w 0x2c2c5e487970f56 0x326c27e850b04ba 0x48c1d283ad0012 0xb7c13e8419086e) (w 0x1a1c5c08c90846f 0x5a40b386951c4a 0x3347938ab485c3 0x23a42ca40cd8f4a)) (q (w 0x24343d08db70b5e 0x73417080cd0422 0x2392170c1691792 0x2c2c3d58d8b0166) (w 0x47c28082f10ef2 0x1e5c17081071b6a 0x35943cf825d0f36 0xb7c2a785551a76)))) (q (q (q (w 0x10da059c23709e2 0x8de76e84f7088a 0x10da170c10709e9 0x1e6418982e1097e) (w 0xb8627881070aa6 0xb842888b0b00a1 0x8de2788107046e 0xd42178cd8709fd)) (q (w 0x358c5f142af855e 0x354a18fc5c317ea 0x28c54543959cca 0x79220cc30513e2) (w 0xd4479d821b05fa 0x3140b544f5859a 0x14e40e6843d18ea 0x181c74040c586ca))) (q (q (w 0x10f4742816a887b 0x142e12082168a03 0xd12292c41107e9 0x25414445299152) (w 0x27a2144c2a1161a 0xd741ff83c504b6 0x114414483f506b6 0x6941b285530516)) (q (w 0x9cc0c3818907b6 0x11421ffc003000a 0xffc1c085510512 0x141ed81a506ca) (w 0x942144c2730312 0xd9421c8451090e 0xf8c71c82fa84a3 0x5ac106827f064a))))) (q (q (q (q (w 0x944003818b17d2 0x15d42a98013094a 0x6941b28c150516 0x62e144827307b6) (w 0xa1423980b90285 0x17ac00481d31dda 0x27a45f483c51736 0x113a05cc28b0202)) (q (w 0x34fa0e9cc9b0a06 0x1a4a128c1430292 0x9441f08bc30b8a 0x30cc0d681d306ae) (w 0x6c0b5805300be 0x2e4003892b0366 0xa2c2a980130392 0xa241ed81a506ca))) (q (q (w 0x9cc0c581850082 0xec30583d680a7 0x2af4191817f161a 0xee1b28a1b06be) (w 0xf5c50682d50a69 0x117c01d84390026 0xf141fa800708a2 0xdc41cb839b06ea)) (q (w 0x286c05b845506be 0x72201dc05306ca 0x378c020822b0286 0xea4243847b085a) (w 0x13541d8844d035a 0x286c05b832307b2 0xd9401d83e107c6 0x241e0842a8173)))) (q (q (q (w 0x59469985db0056 0xe0a0a1c3650c3e 0xe842a983c50006 0xd6c0298a1b08aa) (w 0xe0a0c5c3650076 0x30cc2a989db0516 0xd6c0298a1b0646 0x62c19083650076)) (q (w 0xa2c0a1418b8172 0x286c22a83230316 0xd9401d835b00a6 0x154c1e2403b8172) (w 0x286c22a803b000e 0x1c5201dc01306ca 0xdc45a640b9893a 0x1544353842a8287))) (q (q (w 0xd9405c835707ae 0x18ea05cc01300a6 0x25460180050056 0x5ac1fa87150706) (w 0xd9404d8a0d0aa2 0x2204ac0b900a6 0xf5c38a837f075e 0x50c5198359012a)) (q (w 0x17c009805306ca 0x28ca04dc03b07d2 0xd9404d835d0aa6 0x96c10b89e88137) (w 0xc612802b0c62 0x14c14583830856 0xd7420a855306b6 0xec04d85eb0026))))))))) (q (q (q (q (q (q (q (q (w 0xa2c38a402b86ca 0x4c029809507ae 0x4044fc40958056 0x83458686f508a2) (w 0x105463e83f50342 0xd6455e839b06ea 0x17ac009805306ca 0xac01d809b03de)) (q (w 0xac2a980948057 0xee23981248057 0x14e3278aef16f5 0x18f204ac17b0a15) (w 0xa2c2ad409b8e36 0x50e09b842e8173 0x1d720c5c68906bd 0x144407d41ad851a))) (q (q (w 0x2d60b280b481f7 0x172c5ec83a906bd 0xd045cb84b50d5a 0x74e2e384a68367) (w 0x8362e68be11639 0xfd40d4839f03cd 0x1134038843509c6 0x11dc08d422b8516)) (q (w 0x210a08dc2fd1056 0x15a44f785650e32 0x8f410d819e84a3 0x28ac5da425b8482) (w 0xf7c6ae427382f6 0x224213838715fa 0x1abc144c4e909c6 0xe402e808919fa)))) (q (q (q (w 0x3224238803104e6 0xa2c018822b04b6 0x51c48f40398172 0x1f42044c16502ce) (w 0x1d344158825181e 0x224115c2510fc6 0x5e425882891696 0x388435784350346)) (q (w 0x1e740b28cfd042e 0xc401c84570172 0xa2c18384708113 0x2e404483fd00c6) (w 0x14a417940898062 0x234045837b00d6 0x8ac71081cd036e 0x122435786ab0962))) (q (q (w 0x90411e823f0352 0x2e401c84570112 0x1e740b281670062 0x2260a481c88073) (w 0xdda01cc03902aa 0x240a0bcc0d50582 0x16bc0a681a3831e 0x15cc0e48a690d5e)) (q (w 0x5fc59485aa8457 0x3224115417f8b8e 0x34dc3d8422b8026 0x15cc35785af0f4a) (w 0x4c6448a690456 0x16bc0d1422b928e 0x53458e8a690d5e 0x1cf20d1c1c90ae6))))) (q (q (q (q (w 0x30e43d087a51e92 0xd0c1dd88ca84a3 0x8f4382814f0ae6 0x53e009816502ce) (w 0x1e441e3825114d1 0x68c0ab879b029e 0xa2c2ba822b0056 0x55e1458470829f)) (q (w 0x5940b3814b018d 0xd540a7885902ae 0x31c1278470818f 0x31e145814f10b2) (w 0x11d413b82611b49 0x174417e852b09da 0xa7466583390962 0x113403884350106))) (q (q (w 0x2164020879d018e 0x20e1458039029e 0x1c46898dff14ad 0x216404180c7089a) (w 0x20e0a780390516 0x53c23289590869 0x108a063c28b0072 0x1ed20abc28b0822)) (q (w 0x1ed20d1c34d04b2 0x3b1a115c7e51c46 0x8ac6fa87710596 0x5940b3879b0346) (w 0x3c4c56241a38b5e 0x119c10987910346 0x17a417e8261086a 0x11d44ca844304ee)))) (q (q (q (w 0x55c2bd808308fa 0x31c56380b70912 0xa2c01c814f1a26 0xe8c21a40c7889a) (w 0xa2c22680c709da 0x1492063c14f0072 0x1bc3cf41578516 0x1be06387ab029e)) (q (w 0x21a0d1c0c70f55 0x84e3c88ac513de 0x88c0438a8b0f99 0x1e4456282130cda) (w 0x6a421886c90f56 0xa2c58e86af0776 0x53c01c879d02ca 0x21e03780c70106))) (q (q (w 0x31e4165851d0fdd 0x1fbc3e387db1086 0x1f42109c82b0eee 0x1dac3de87e30122) (w 0xa2c10989ef0457 0x1d8c1828e72847b 0x8ac3cd87cd097a 0x2c741458213047a)) (q (w 0x1e6a109c6ad0cca 0x365a0acc28b02b2 0x15947398a59063a 0x64c0ac87630ee2) (w 0xa2c3cd86ad0cca 0x20c0378b1d0a2e 0x5663ce81a30072 0x7341dd84690d5d)))))) (q (q (q (q (q (w 0x32840c6422b82ca 0x33241a8811b0436 0x21cc3c8822b1046 0x1f8c1658b1d104a) (w 0x68c0ac876b0f7a 0x1ab433280870426 0x53c04180c700de 0x1fba01cc79d0072)) (q (w 0x1be41584790c4a 0xc3c3f184bb1885 0x20e3d483d50f36 0x2634166806f1085) (w 0x1e6c25d8c4313de 0x86c76287f480df 0x19bc205816d0236 0x12141a683511506))) (q (q (w 0x21244118069043e 0x1f8c45e88251042 0x64c037882b0f7a 0x1a601c828b0106) (w 0x17ec1c7841716c1 0x20ec42081df13de 0x1a442288290882 0x1a614580390106)) (q (w 0x1be01c828b00dd 0x21f408a897b08f1 0x14f2041c55d083e 0x3ccc2fd81ab0976) (w 0x1d443ac875708c2 0x107c06740838106 0x1fb43f087ef0e8a 0x20e145879b0106)))) (q (q (q (w 0x5ac710840106a5 0xa2c2518c950a46 0x7440ea86e0810f 0xe8c4bf860c818f) (w 0x113444b80af0b0e 0x1c403f84c9086a 0xc841a5845c815f 0xb2457a8842819f)) (q (w 0x1abc2d787410c5a 0xc6c2b38351069e 0xe7456a411b8aba 0x8ec1d5811b0fba) (w 0x86c51d82390dda 0x385205ac557016a 0x1e9463d8a010022 0x27c41568c4a82b3))) (q (q (w 0x14ec2a38795035e 0x3743d581591966 0x5660b284b9091e 0x172c6cb83cd06bd) (w 0xb1435780cd0dc2 0x135413082b50592 0x36dc24c84451806 0x1e6c0ac85870962)) (q (w 0x12c41fb855d0062 0x35943c9828b03b2 0x1e7405a85570f2e 0x1e6c25c855d0062) (w 0x12c4226828b0962 0x5ac58e80cc816b 0x1134145879b1aca 0x8ac0b5415987ee))))) (q (q (q (q (w 0x1afc16285fe831b 0xc144f886650f4a 0x1e540c986ad163a 0x11343cb816b0f56) (w 0x5640c6879307ee 0x12cc3ce8557016a 0xc41fb879b0972 0x2d614584b10aba)) (q (w 0x11fa0accbf106bd 0x10045eb418d9cca 0x68e0e1844b087a 0xa141af83b11d69) (w 0x2447a8a9f077e 0xef428481850306 0x32e40cd823b0346 0x181c0b28895087a))) (q (q (w 0x68e5b687a88337 0x13c46b28cd91bf1 0x5ac11d8f188357 0x159a0e8cb1d170a) (w 0x177c6fc41d594e6 0x89c3cb421395b6 0x99c3c986e10082 0x1774261421f84d6)) (q (w 0x76c0de8bfb0a92 0x87c15c82e50f26 0x86c006802f001e 0x4b436f8099012e) (w 0x155c084810b0256 0x2e142a7803103fe 0x1be43ca8555089a 0xb9c0ee82ea801b)))) (q (q (q (w 0x1e5a007c21f0dc2 0x8b40b587a508c6 0x3e00781930462 0x4bc3cb895505dd) (w 0x5cc0078099052a 0x1e542268b85001a 0x5cc33b864e801b 0x1b7c223810904de)) (q (w 0x1cbc006807700f2 0x1e5439e8d970e1e 0x12cc22687790a4e 0x15a42b384b10972) (w 0x1a546fc85550f36 0x84c3598adb0356 0x2bf44598b8e801b 0x101c4b381d109d2))) (q (q (w 0xc42ab8213001a 0x360d58df90a9e 0x15a2007c54f02b6 0x30043ae402f897a) (w 0x1eaa03bc79f1aca 0x1e62ab8c7b084a 0x1abc04bc1a509fd 0x4266a48e168133)) (q (w 0x51c085c151001d 0x4b669881b88257 0x1c00281171f11 0x27e36a809e822f) (w 0xad2097c1430919 0x128a0a1c6a30a66 0xccc14f415b8516 0x2e0058c6e82e7))))))) (q (q (q (q (q (q (w 0x328a021c1670085 0x379466141a59c26 0x5061a581408357 0x1eaa09dc13b0b0d) (w 0x6f639e8795184e 0x7cc03041d18f22 0x27f43bc40618382 0x1e7a0e0c7970f56)) (q (w 0x98c3d441d583aa 0x16bc7b941db8f56 0x9e2084c6af0212 0x1e04070890f0ac6) (w 0x5fc7078c111712 0x6e42aa88e1030a 0x24050812283bb 0x2860dc886d11f6))) (q (q (w 0xfdc1e88a0b17b1 0x445578d968373 0x1252008c0dd091e 0x36c53e82b50c8e) (w 0x86c71841f385a2 0x1e9443983510f22 0xb040b683188427 0x87e2a9855101ca)) (q (w 0x34b410f80a70425 0xaa109c0410f2e 0x2bac5ee857b0616 0x15443cd854f0aa6) (w 0x2b2c70780a6843f 0x1e94182821f0f22 0x1eac3ca87a90f3a 0xc109818901a6)))) (q (q (q (w 0x84e69680130a9e 0x29c35289bd1115 0x1ea4707821f9dca 0x84c2a8879b0aea) (w 0x1e5400980d30f56 0x87e10f87a8844f 0x1994333857b07e9 0x176435f859506b6)) (q (w 0x23d431f85f90b5e 0x8b60a68c3a8457 0x5b43c880ad0412 0x2924160886d04c2) (w 0x23c4072822b0436 0x1e743d08305043e 0x1eac3cb8db70f52 0x153c2a985750082))) (q (q (w 0x84c2a8879b0026 0xb6436c40ad844e 0x2cfc1a78351062a 0x2b605687948427) (w 0x53461d82990411 0xba210fc16d0aa6 0x3ddc1df84bf162e 0x1e5400181c9004a)) (q (w 0x1e6c009854f0082 0x87c113c5530aa2 0xb0210fc2c10f22 0x87e435821f0312) (w 0x1e443ca80e70f49 0xa42d585bf0026 0x39e056821f004e 0x345c115cb250b79))))) (q (q (q (q (w 0xc2d580e718e2 0x9c01480ad1a5a 0x8ac0564029843e 0x5ac235814e81cf) (w 0x153c0018c7101ce 0x2b601380ad1a5a 0x2b4113814d03a1 0x1e5c009821f0052)) (q (w 0x246475640298082 0x39e0c482bc815b 0x39c13084ff0159 0x1e6c00981890052) (w 0x10c42a7879d0aa2 0x1e6a056c0290312 0x10c4073c0d50192 0xa42a8854f004e))) (q (q (w 0x1e920c4c553015a 0x81410d893d0c7a 0x5b42c381af0bd2 0xf2c08081c9025e) (w 0x15442ba854f0082 0x4be0c480ad0052 0x4920c4c1890581 0x361c0c441d1845a)) (q (w 0x74417b421f8052 0x86c75e81f10412 0x7fc01480050006 0x38720e8c5530a9e) (w 0x536054814d03ee 0x81410481af1876 0xa42ba80050006 0x28c20fbc5530a9e)))) (q (q (q (w 0x1e5c0548a6503f6 0x2a62a985751876 0x153c00280030299 0x3d4a0a6c0290aea) (w 0x53439f863f0b5e 0x7dc054820b035e 0x5b4395802303a2 0x15d402087a10312)) (q (w 0x87c056812f03fe 0x153c001821f044a 0x4bc1df80290aa6 0x34b410c4023815a) (w 0x8c3c88183037e 0x98408740a98052 0x60c40680d50586 0x20441348808821f))) (q (q (w 0x29a43d28037021e 0x4043d080230f22 0x153c05685510b0e 0xa405482f10026) (w 0x35b407382c2806f 0x34b40c182170482 0x161c08080a9006e 0xa42a885530a9e)) (q (w 0xde0118791015a 0x324c43483bf09a1 0x8c3c88183006e 0x153c2a98029015a) (w 0x12c17340238006 0x5b4255402985ca 0x14443698050806f 0x101c4b68c7a8097)))))) (q (q (q (q (q (w 0x104c1268c7a8153 0x291c3c940ad8f32 0x1ab45868a6e81cf 0x1d740d680e700ca) (w 0x95412980310f2e 0x104c63d873d048e 0x1e642b285670962 0x86c2a8879f0ab2)) (q (w 0x43c0568566821f 0x2b62a8879f0ab2 0x43e0f881f50095 0xcec0b581a10405) (w 0x2b3c267412f865e 0x385c00485ab04c2 0x3ac07684ad057a 0x5ac2a081a10352))) (q (q (w 0x15442aa85590172 0x2e1c6b0816e81d7 0x1e5c10d80eb128a 0x4bc36886650082) (w 0x1e7428c8779021e 0x14442ac80b90f3e 0x15442aa80ad00a2 0x52c527850481d7)) (q (w 0x226c3ae40ed8436 0x1e5c1a880e7014a 0x86c0b581a901da 0x1e7c3ce85190ef2) (w 0x2b4025810f0bf2 0x3b62a8855501d6 0x24cc3ae81470f2d 0x3b45c387a9124e)))) (q (q (q (w 0x144410d86d10cca 0x1e7428c877900a2 0x3ac3c980ad0f3e 0x229a075c5510aaa) (w 0x1de407582fd069e 0x86c05685170a32 0x15443cf85550f3a 0x367c7ae8030815b)) (q (w 0x3e414681ad1282 0x33741a88c7b1702 0x14641a783030f2a 0xd1c3cf879d0ef2) (w 0x3ae2ac85550aa2 0x13741cc800b095d 0x32c1ee8a930a86 0x156405380ab01d2))) (q (q (w 0x2e3a381670aaa 0xcec5c385450561 0x2ac00580a48157 0x2e0758351068e) (w 0x2fea036c55100d9 0x31ec03686af012e 0x15443cf855901f2 0xcfc07d893a80db)) (q (w 0x13c03687a9014e 0x2e8a027c5510f3e 0x2e0444d87a518f6 0x39c499875d0f52) (w 0x2c0b5804f0f26 0x2e2ac85510f3e 0x221c25885af06f1 0x31ec036cab50c5a))))) (q (q (q (q (w 0x1e640058b2f0f4a 0x2b42a8879f0ab2 0x18ac453895c8017 0x159c28885190ef2) (w 0x25e35987a518f6 0x15a428c8579067d 0x1d72055c79f0ace 0x5ac1998151066e)) (q (w 0x17842be87a10222 0x1cf42fc87a30626 0x101c20982a91cfa 0x1e7c3cc879d0156) (w 0x2e0405c80410f26 0x25c055cb2f01f2 0x1e742ac800b0f2e 0x2b42a8879f0aaa))) (q (q (w 0x1de445383548017 0x2ac63d85670a32 0x1acc3cf879d0f2e 0x5d42c7864c812f) (w 0x2ae13282c50566 0x193a073c1170349 0xbfc13382e709e6 0x2ac3c980e70f2a)) (q (w 0x1c4c3798b57051e 0x1994313839304ea 0x145402586d10bf2 0x159c3bc85110a26) (w 0x1e7c3ce8ab519ba 0x2ae1118791045e 0x28c35785dd03cd 0x1e54027879310f6)))) (q (q (q (w 0xcbc19d834d02d6 0x12c43bc82fd067a 0x1e4455a8cdd0156 0x1e9463d818f0446) (w 0x1e7c3cc879d0172 0x2b40058097068e 0x2ae2ac85550aa2 0x1bf435184c50e19)) (q (w 0x1cc437382350536 0x250443d81e10812 0x19142f040e7868e 0x1bfc3d183130bf2) (w 0x65427a86a11bb6 0x21ec07382fd033a 0x18843cf87990f3a 0x25043c980b901f2))) (q (q (w 0x2cbc5c08097068e 0x39c03a8e9c81cf 0xc40d781ff042a 0xc4c2fc875d0bca) (w 0x13d46ed83370f46 0x1e743c9887b05fa 0x3e404b879f0f32 0x1e82073cb2f1702)) (q (w 0x17840d7857d115a 0x236c6ed40e98bca 0xc4c07440eb9a56 0x3ac2fc86030f46) (w 0x3a659780f90f3a 0xc410e80c70eb9 0x5ac14780e90f22 0x1e7c3cc879d009e)))))))) (q (q (q (q (q (q (w 0x39c05c8b2f012e 0x1544056800b0156 0x159a005c5590aaa 0x31ea027cd9b01de) (w 0x1af204bc4071372 0x12c42fc86ad0cca 0x1ea40ef85650552 0x1e742ac80b9009e)) (q (w 0x1e7c2aa8e9f015a 0x2e00587ab0aa2 0x2ae0f481f105ed 0x2b619d8a930261) (w 0xe22063c23b1cb5 0x41c62e40e798ee 0x3ae709821681d3 0x19dc169829b0699))) (q (q (w 0x86c5e38f5081db 0x9fc1a08eb481df 0xce01980fc821f 0x4460d081a90b55) (w 0x45e2b489bb0d49 0x1e6a097cdfb0d59 0x2c64541318016 0x5be005855a829b)) (q (w 0x1c4a0a6c14d0f3d 0xb4c13186e10a36 0x3db20bac34d05ae 0x132c3d241838016) (w 0x3243ca85bf060a 0x35409787ab0f2e 0x1abc3568b0d057e 0x4c258816702d2)))) (q (q (q (w 0x153c02081830aa6 0x3ba097c131029a 0x3dc28d80c90e1e 0x2a2c4f88bc504c6) (w 0x1eac3ce87970f2a 0x60c2a980130962 0x13040a6854f0082 0xbca07bc131096e)) (q (w 0x15b40e387791cca 0x92c62e8107097e 0x2643ce87ab02d6 0x4c258812f01ee) (w 0x4c401181830aa6 0x2663ae814d0a9e 0x1e4c224826b00a5 0xddc0c1879d0f2a))) (q (q (w 0x2643cd814d0a9e 0x286435640f78016 0xdac1368a7e825f 0x1124591849900a6) (w 0x154c3ce87930f32 0x626005879b0a9e 0x5aa0cacbb50f21 0x14c1308c5d0866)) (q (w 0x4bc3ce80c90892 0x12dc07b8189020e 0x60c2a980130962 0x2c04c879b06ee) (w 0x2663ae814d0a9e 0x5d207bcd090d59 0x1e5c0b5830503b2 0x1e740a7804107ee))))) (q (q (q (q (w 0x1e5400987ab0a9e 0x1de404880bc82eb 0x1e540ba8793061a 0x4c258879d0f56) (w 0x60c09884b70982 0x2f60a680990a9e 0x7240b588a918b9 0x10401183f70506)) (q (w 0x16ea0bac54f029e 0x5ac38783090a36 0x16040d7815b0e46 0xfbc62b85e50af6) (w 0x163416a802b1b8e 0x153c3ce814f0aea 0x154c3cc80130f56 0x136130804c8313))) (q (q (w 0x5c60b889290572 0x8e435785af1205 0x1e446298b730436 0x10dc0b5830902e2) (w 0x1e846db8499088a 0xddc3c987990312 0x130425b80bd02ea 0x2c0c1814f0262)) (q (w 0x5342a9854f0962 0x8ca04cc75d0132 0x2f62b8879f01f6 0x1ea41bb81f3081d) (w 0xb6c0f6881081f7 0x200c3ef89ef0aca 0x536005880f100a 0x53406980bd0f51)))) (q (q (q (w 0x1e6a05ec0990082 0x2c04c80bd01f6 0x5360f68564817b 0x1f7c16d89a51022) (w 0x104005880f100a 0x101c0da8c7a82e3 0x1e7c55987a90f2e 0x2640b880410aae)) (q (w 0x7cc3c940bd817a 0x26405e879b0f52 0x1ae41a640bd8016 0x5c616d85650d46) (w 0x5c40bac14d0f55 0x1ea43cb809905b6 0x1e4a0b8c79f0082 0x50c3c9418385a2))) (q (q (w 0x2641bb8495088a 0x2f40c1800b0f36 0x5aa05ec7a902e2 0x9240a1417185ba) (w 0x26920a1c7a905a2 0x1043d58797014e 0x2f400987a90f26 0x27943f240a78132)) (q (w 0x27943df41838fba 0x29a20c4c5530f6e 0x1eac24b89f11d56 0x68616d80130132) (w 0x8c0d0887f0935 0x1040c182db0392 0x2642a785530056 0x153c01580990312)))))) (q (q (q (q (w 0xb6c49a87a48307 0x1e840208797036a 0xac3d4818306ee 0x15d42a7800b014e) (w 0x29e04c80bd0262 0x29c009854f0a7d 0x50c04c80bd0262 0x26409880a701b6)) (q (w 0x1e5c16d89a4814f 0x3ea06dc7a90f56 0x153c00580db0082 0x26405e81310026) (w 0x3ee16d879681b7 0x7840ce8c8318ad 0x27941a8834d137e 0x1e643cb86a50d46))) (q (q (w 0x154c2ba879d0f56 0x1ea407d854f0026 0x29c05e80990262 0xbf423f879481f7) (w 0x50e1bb834d13e2 0x1e5c1bb802305b6 0x1ea417180fb0f56 0x2f400980a701b6)) (q (w 0xf943c940a78016 0x1ea405380410016 0x1a1c6ff40a78eba 0x153c053800b1616) (w 0x344c5058ce2817b 0x29c00583f707a2 0x1aac1d28bee81b7 0xfdc1a083d11a26)))) (q (w 0x153c053800b02d6 0x60e00581b881f7 0x171c1b28afb1419 0xb3c27f41898016) (w 0x1004710816a833b 0x1a1992a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,76473745668155128153440370),(5,215),(6,986390583445758096),(7,120409006768272),(8,240188478430582115732390600727),(9,2072801),(10,9298276019114752237646),(11,807171665994927526810191773768),(13,1058470170803470504),(15,594281949503914164038923059250),(16,9335043396031472877736),(17,15100993671),(18,1135012671697158205),(20,32989308665867),(21,1058472921126355058),(22,824258249356419210),(23,53332153073689),(24,15033811097),(25,8634040110628063273095),(26,1139531664151781490),(27,752164366870962246),(28,136903828775026),(29,8338910191807794069618),(30,5050916748231932690344004375937168),(31,1085496717980836020),(32,1581239),(33,8634098645877877235881),(34,1121499123834839191),(35,139102583791803),(36,262471399174598938029111967814),(37,1062972671993020509),(38,6644457523),(39,62266173527083829852643420),(40,138553499271261),(41,75259875432023019672190998),(42,69521499588938100039286937),(46,96218610016391),(48,61057284826165919385501835),(49,1121528812326477993),(50,136905372786904),(52,2810220604306951295125867129805582189152059483),(53,71031291772857637833588850),(54,4169401053807980847152),(55,343044507239979069757526036786966866698331),(56,139104933027954),(57,4243233078742872367119),(59,1008889885455212561),(60,9187464916748666150993),(61,1008912431282774074),(62,73752518646206061589266546),(63,1139547609687761010),(65,2810231494007185004215628040107299781300584488),(67,8670987648018593210482),(68,123707944280178),(72,562985691509088281),(73,604181540218852525506794217586),(74,1085494515534733454),(75,9187518993482788905041),(76,1245273),(77,1085497266796888209),(78,128104312660038),(79,37782326356633686603022342),(80,9298280529865903366297),(81,2332739567355529043142499535036462),(82,136352328237113),(83,2031768),(84,9187518993482587578449),(85,102816216883354),(86,1139543210299138205),(87,9335174024062448279666),(88,70427898675125208245993606),(89,9187464939842236186799),(90,5050889501762491855947771490811993),(91,1058472920589369458),(92,123159933730930),(93,9187564043226246914162),(94,1139531114798817432),(95,14161666199),(96,8043627195683057139855),(98,8855495628299160641650),(99,1139543208621351069),(100,8486484171882576404502),(102,76171182126832587603894351),(103,9150643533480057020530),(104,9150666030035837517872),(105,1499200),(109,8265123230358107783282),(113,1085494516071653490),(115,72544220164525770350649517),(116,102816283992091),(117,810744151335379086),(118,112434676557187075568836633),(119,14906009643680916734001),(120,1035941169899167826),(122,136354542829625),(123,9187537013379595411631),(124,139104932995244),(125,8080498157585867931762),(126,8634008573885799587975),(127,138555109793889),(128,8338910223695779127410),(129,1080992018707628140),(132,616559428421391601848783036519),(133,986394433749745817),(135,1121511768084078706),(136,127006882013353),(137,8634112174264851030066),(138,9150639008438073245744),(139,8892123343589384847416),(140,120407060603014),(141,343046002945987933917392894879980575006768),(144,8486434621845811880075),(145,986391134678147211),(147,9298258015164019155059),(148,4612194978517769265211),(149,120409476776089),(150,75264635363102955760984214),(151,1121515067021893786),(152,86),(153,74962256289195864613126192),(154,1080969475833340048),(157,72846267156486791007436975),(158,9150666051479267565703),(159,1085497266461343887),(160,76473413509683054946721906),(161,4340824414297918515911322845511703),(166,9334597490184165007416),(167,1121520016904495218),(171,1099002568523849842),(172,1121523315305513164),(173,124257364779122),(174,1121528813870391449),(176,1058442131310518411),(177,222104838832168),(183,15034171598),(184,9335043399329470808178),(185,1139547610627449013),(186,4575337519167100690488),(188,117658885488663),(190,4464621025927757307959),(191,9187518997882849386665),(192,138551351525424),(193,1121516166265086066),(196,9187537021627207590002),(197,1121531011081502901),(198,6899906534668695027826),(199,131954281414705),(202,1121523314097201198),(203,35364179619045444489150503),(204,108807751488354105707528262),(205,1085496715094909101),(206,9187320822455069958316),(207,76171182126842489584107568),(208,71032730763028720015237292),(209,136345952116816),(211,4464621029226963460152),(213,8633913992795529773191),(216,20771520163811004558456401839370944518),(217,616566985388495456928032792690),(219,9298240006267967332527),(221,12282150963),(222,1135009370342957103),(224,1135012669683540015),(226,70730646931578211273465906),(228,123707944304754),(229,9335110968167825211549),(233,9187537021624724537458),(234,138553498763344),(237,9298131856645998256187),(238,75264155653174300312281230),(241,75264192582680799255847027),(242,1139543212648005808),(254,72846303991427043289276531),(256,8670987641970541060266),(259,75264524642109967228846253),(262,1121528814138826921),(263,571996610354788220889556443309),(264,76171514199766513923522731),(265,1747465383017193520),(276,1058448728513847352),(283,75264266189509808718831703),(289,9187564036626627043503),(293,9298280512273448853638),(299,123154966913112),(302,1121519465471008826),(303,72846414644858892733243561),(312,34456378341592113233592338),(314,1747449987975569480),(316,100617462112370),(317,102816485187731),(318,102816485367922),(320,113259563843727),(321,102816619585650),(322,100617327632498),(323,102816350888050),(328,4169401059854355226653),(329,1040445325121503367),(331,37783359595007339110342716),(337,1080943083527086167),(338,131951059804252),(343,292764215570391063),(347,9298276030114096889970),(349,1117024661869609104),(355,623994324019996184319509258410),(368,616564870026443938522305618007),(380,9335174030111171772494),(384,1040432130981765234),(387,8265123247398658908303),(397,1080987069696835665),(399,8892389116445841547433),(402,1121525515335147634),(408,1053962173196869770),(410,1121528813870129327),(416,136905640812658),(421,139104664068210),(427,134155586912370),(434,129208120270962),(438,842271545871089778),(439,15705333875),(441,9150566914005899337778),(443,117659959230487),(445,134705409581170),(450,124808731189362),(451,69520909405732027682111622),(454,134705409843314),(456,74961665939322517894914128),(458,8670811984542576214173),(466,120410819158130),(470,120410684416114),(473,9335133493863080435826),(474,1058470171138973835),(475,7896156836882275721362),(479,15436898419),(487,53332421484570),(494,1139531664017686696),(499,1139540462795399282),(503,131957099831405),(505,76473450479735696176791666),(507,136903694655602),(508,127549859110999),(524,37783175091511413495488558),(526,76171514195260711850270835),(532,846779544618819698),(535,846779546565165170),(536,102816619479154),(539,1121511768487010418),(541,9335174027361318928498),(543,1121520564311597170),(544,9298276029017134923869),(549,8892389109301029232813),(550,139104932790386),(552,8338910223695174844530),(553,102158438020457321854566470),(556,6936818044912748806259),(557,124257498996850),(565,837770147750289523),(566,1017933924591100018),(567,53332220174353),(571,6936818041062914310258),(577,6936818041063652671602),(591,1139547610090717298),(592,9335174024612338540658),(596,136904768397426),(597,517972787932479526),(602,115461405974642),(611,623997044324487282061497999474),(612,134155587002482),(614,102816619348082),(617,9334894774494520754291),(618,1121520566325100658),(619,9334894770645156020338),(620,842273747377660018),(621,1103484175300837491),(623,71032915262005098922950770),(624,100617461874802),(626,9150449851753615007760),(627,8855301948774091194429),(629,8523328109992760893555),(631,932341891634405515),(636,8117414163180929843339),(637,563013732344012859),(639,136901748514982),(640,72846451511323793389117610),(643,4464630041924447559718),(646,34155733450810477121011761),(662,8855446074959027961910),(663,64684246648829265239007311),(664,121510733349021),(669,8486344547104082747565),(675,8486322025807343861928),(677,9187564043226314358990),(678,75264635322555715573653648),(688,132503433502889),(693,9298140861647639371873),(694,4612203982418153283610),(695,1117010361842286614),(699,9150593972435423985728),(724,72846304045474638944657577),(754,486447589735653418),(782,623996742093032377854448730280),(786,4464621025927824416824),(816,71032730812568866141888668),(824,1121515066753458342),(825,1058470171944280203),(868,100617126535337),(878,222652312666118),(887,3187043),(899,1040428282691068039),(901,3187015),(903,222656742391880),(907,824241198402494478),(908,76170370064718250629636177),(909,132505379938449),(921,481935743771099215),(925,8043483056850581823504),(959,15034196056),(960,1040451922728206489),(967,1134992874514653275),(988,9150593984536427307062),(1054,9298212975316300472413),(1066,544999334170386520),(1067,1058442681200550027),(1078,100617059246215),(1081,62126769504303),(1082,8855419025868775497821),(1084,129204092354606),(1085,136351656190012),(1086,62128917250065),(1100,1139543212648366288),(1103,1139543212648317130),(1106,1117024664621293736),(1108,102814874558598),(1111,792729753295634571),(1113,139103053766856),(1114,136345952133207),(1115,136354474958935),(1126,1062978718233223343),(1127,132504104698031),(1132,1085494517078286505),(1138,68723839205405),(1140,128650578813027),(1144,100616656593031),(1149,102816619372691),(1151,1135030266030686301),(1152,129206173802669),(1157,932341891634372743),(1158,9298244509318241452204),(1164,138555109056627),(1165,1053944579265749130),(1175,1139540460714565787),(1177,66524816007216),(1181,9335043359741414219832),(1185,517967838720778295),(1190,103915594293390),(1191,96218677321870),(1192,1085496717980852429),(1204,186372858675272),(1206,1121528813870252205),(1211,563012083009683516),(1216,9150670557827942711496),(1228,100617461899411),(1239,136352328237116),(1242,981847946591658006),(1244,1121528813870252208),(1245,132502963167313),(1249,8892375597952793968813),(1250,134702725243050),(1256,9187564045424129376432),(1260,9298167939323382210648),(1263,1824026575072108616),(1264,14831853656),(1266,463919145969901590),(1267,68725987016733),(1270,436896997308817433),(1271,68725987041368),(1280,62128917282895),(1284,37481165033591828967596120),(1286,136904701575337),(1290,8560329705974331457736),(1294,1121530463808970968),(1297,9334894773395344654475),(1305,8707921672962785788108),(1306,1139544860908806312),(1308,132503232192657),(1313,1121528814205984976),(1315,35737819283481),(1317,1139543211641249949),(1329,1085497266527543352),(1331,842269349196734603),(1332,1843278),(1339,16711065705),(1341,792729753094414482),(1344,134697892724818),(1348,16711876725),(1349,68723839295536),(1351,1139543212648267957),(1353,139103053611165),(1355,932341341542989970),(1360,1085495067505336465),(1367,51132592922694),(1369,15033106512),(1370,62128917250127),(1371,1085496717980950733),(1379,1139543212648243404),(1382,846779546028187787),(1383,1058449279075721355),(1387,4243215057748501389391),(1388,136352328294582),(1392,1139543212648112304),(1393,9298244509318174605513),(1397,614090803558139187331616596134),(1402,37782510950181813489213480),(1406,136903761952921),(1407,136905372664009),(1412,1139544860908806325),(1420,1139540462862180509),(1421,1139539913106366621),(1422,136905372663977),(1423,139104932995265),(1425,517963990765748250),(1427,132506721845329),(1429,1085463728604979342),(1435,139104597278893),(1447,1058442131310518414),(1450,1008927827197239452),(1454,1085494517279613073),(1462,66526963753040),(1465,1085470876840091821),(1466,14026547288),(1469,517963990832963606),(1470,517963990832963654),(1472,139104395559032),(1473,1080963428250927248),(1474,139104932790453),(1475,1139547609687883957),(1476,127005875372207),(1480,9335151511563211866289),(1487,139101979648157),(1488,1085463728873414795),(1490,981847946591658054),(1497,1058448728716075162),(1500,1085495065290580110),(1504,1747432393037717551),(1506,35738087759897),(1508,102816485294234),(1515,1085463729074946190),(1516,981904030141407378),(1517,8486322025257252274310),(1518,8633913992245169733770),(1539,9150670557827942441133),(1540,8265082710607321956496),(1543,563012080190840849),(1544,127005875363990),(1548,4280162589091381600311),(1549,4464575989931483717654),(1565,113259361722383),(1567,463918595744325646),(1569,9298140903428007329856),(1579,9298240005709620797519),(1581,824256600088977543),(1582,102816283992218),(1584,8523413693231168536710),(1593,9335169526511208620205),(1595,1139539913509036205),(1597,131955220553809),(1614,1040445325188653191),(1615,1040455770549117063),(1619,96217066512527),(1623,100617126535334),(1626,9187564043223696793773),(1628,1085496717980590253),(1630,1121530463741853863),(1631,1103484724587069579),(1632,130303873360038),(1633,8633913992795529773222),(1638,9298244509318174744777),(1661,15772475506),(1668,1103511113872875695),(1670,9334899240155627520048),(1675,1049437680969285774),(1676,517972787999858726),(1688,9187577558970112794774),(1692,8486524694388450672815),(1693,1695834),(1701,1121523862846480534),(1705,1058449279075877039),(1714,737358),(1719,106115422871725),(1730,842273747176325270),(1745,9298240006267967250602),(1749,127005875388591),(1750,1040434330542112918),(1751,69823804974949733793865862),(1753,8389369885),(1754,8080516174183870578843),(1755,126457662332999),(1757,136345952157783),(1763,15503081578),(1766,517946396499173398),(1768,120409946644614),(1769,100617059377302),(1770,846779546028318867),(1786,62126769537071),(1787,35738154885145),(1791,9187577550176570228888),(1792,1121528812863389868),(1793,1139543212648169641),(1796,1067480117562171565),(1799,127005875183751),(1801,98967926202513),(1803,837770148085809267),(1808,1058448728514699406),(1817,136905574195431),(1818,136905574064281),(1823,1085496717511073962),(1829,91812912316438),(1833,100615582834826),(1840,136904768585881),(1841,1121528812057993369),(1842,103916399558813),(1845,563012080190840879),(1865,136904701452441),(1872,9298276025712023183453),(1874,138544975405144),(1875,138553095626840),(1878,522480784801194034),(1882,134154512908402),(1883,76171477148609492753850455),(1884,563016480385097815),(1889,842269349196734606),(1896,932356183070220359),(1899,4243192539750297198647),(1902,517964540790104090),(1903,131947905613903),(1909,436896997912944662),(1914,1824007880823758854),(1918,9150665977802995195921),(1925,824254950418817166),(1927,846779546565230738),(1930,990912328102002771),(1933,1117012564825088087),(1934,1116978476005154903),(1944,9335174019114981859481),(1958,842273747645841542),(1961,1053905541703458854),(1964,9298275972385373749304),(1966,842273747377684630),(1969,106115489980589),(1979,119857236893723),(1984,138546317598781),(1993,70729023424472431063023751),(1996,6641620596288398672011),(1999,15100747804),(2009,1053962173397303378),(2020,97315168198715)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2083882 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2c2df81e30a95 0x2dc26a8158834b 0xd9400d83bd0a12 0x1e5200dc5570312) (w 0x1e446d687a51cd6 0x1eac6a58c110b7e 0x2dec00980d506ee 0x29c04c879d0ab6)) (q (w 0x2de0b4800b0f36 0x1cf44dc8fc900f1 0x15a4237840718f6 0x1e6405380990f2a) (w 0xdba0acc54f0f3e 0x152c5218bc90bd2 0x1de42038c7b023e 0x2f43d589e70ad2))) (q (q (w 0x2dc2a7879f02b2 0x2de00580a70132 0x3bc0d88ef51645 0x35c1bb80d906c6) (w 0x1eac5be8bc51516 0x156c2248b7b0026 0x2643ca81590f3a 0x1e64005879b0b1a)) (q (w 0x5ac0748b22817b 0x8c0bf81b10496 0xddc06c87ab06c6 0x2dec009849301ae) (w 0x2643ce855b0892 0x2c3cd858d014e 0x2a42b440e98f32 0x153c3cf80a70132)))) (q (q (q (w 0x159457a8df68153 0x21cc1b0819481df 0x1eac07c87a513da 0xddc1658eeb01de) (w 0x5ac0c9817f0f26 0x3a42a7879f0152 0x1e6c0538099017a 0x2a605b87990016)) (q (w 0xe2c00b870b04e9 0x5e2b2856916fa 0x154c05bcd3b0f3e 0x1e6c3cb80a907da) (w 0x2a604c800b0b1a 0x1e843cc8ad70f39 0x26405480bd8f36 0x2746a540e98016))) (q (q (w 0x279406a817901df 0xddc05380990016 0x1e6c3d08db713ca 0x26407484f11aca) (w 0x66208fc00b0152 0x277c4e8872711d2 0x31ec20680791472 0x15a455a873d080e)) (q (w 0x1a5404c846f0aca 0x1e7c2788d65014e 0x1e6c3d08db70a9e 0x2c054811f01d2) (w 0x3b40dd8eac81d3 0x2df41b3870f0e5e 0x3541bb85130a2a 0x2645bd89ef0aca))))) (q (q (q (q (w 0x1e6c3d080a70d2a 0x34ec3cf87970016 0x2a605480e90aa6 0x1e5413082e105e9) (w 0x37dc04882b505fa 0x60c3c983770596 0x1e74005879b014e 0xad2048c0130f56)) (q (w 0x1e4c1bb82610596 0x6bc3ca842f05e6 0xa5c2f282fd060a 0x5ac05d87a507de) (w 0x156c00987ab0122 0x371c3cb87990f3a 0xe434a800b19f6 0x1fa048c0a70152))) (q (q (w 0x3a6053809913c2 0x1e7c4b68407005d 0x29c005879b0a9e 0x3b463d802e81db) (w 0x153c3cf817f01f6 0xbe053800b0f36 0x291c2b4821b012d 0x1e7c3cb802f0f26)) (q (w 0x29c04c80910a9e 0xa436e402f8152 0x2f1416b816304e2 0x35c06c8143060a) (w 0x1eac0c689e50f2a 0x156c00981c90046 0x1e6c3cb87a10f32 0x764155802f0132)))) (q (q (q (w 0xe4005818302d6 0x114a014c0a9014e 0x2abc290840d12d2 0x3b7a048c5650ad2) (w 0x3594053809901f2 0x25e2a7879f09e2 0x25c06bc0910f55 0x1e7c2788d650132)) (q (w 0x2c3cd8db70a9e 0x25c07480d6812f 0x35943cf879b1b6e 0x2c01484f10a9e) (w 0xa601780a90132 0x2643d0852f0f31 0x1dea04bc00b0f36 0x2e1c01a82fd1bee))) (q (q (w 0x2642b285110a32 0xbc04b40d7814e 0x35c3d540298052 0x1e7c04c80db13de) (w 0x27bc3d580e902d6 0x154c3cf8d3b0132 0x29c05485570072 0x34ea014c0290f2e)) (q (w 0x13e448d402f96f6 0x27640a58b83152e 0x12d408783550f3e 0x13b423a8481086e) (w 0x16fc2cf8dff02e6 0x12a419281570b8a 0xbc05383f70682 0x1043cd83770ab6)))))) (q (q (q (q (q (w 0x1fa054c0990016 0x3a9469d40d78efe 0xe4054816b01ae 0x1e6c1bb855b005e) (w 0x26405380290082 0x1cf2054c79f0016 0x31ec03b85bf1542 0x29c04c8569080e)) (q (w 0x13c4014800b0f36 0x1de3cf80a90aae 0x2a6005802f0ab5 0x155c06bcdb7092d) (w 0xddc3cd80990152 0x5c206cc0410016 0x1e7c2b2851100fe 0x29c06c80390132))) (q (q (w 0x36c04c8ea681b7 0x36e3cf802900ee 0x2c7c6b28edf0f3d 0x242074c0a70132) (w 0x264076cd651b6e 0x1eac06c800b0f36 0x1dc278855701d2 0x1de3cf80db0052)) (q (w 0x153c3cd80991369 0x104005807706ee 0x15cc1fb40d98052 0x13472585ac81b7) (w 0x315c3ce404d8af6 0x2ec5348793009a 0x12541b080db02d6 0x1e6c04c802b092e)))) (q (q (q (w 0x10400583770026 0x153c06c814f0052 0x10404b80a700ee 0xa603b85530052) (w 0x1d72015c3a51d69 0x22dc09840298052 0x45c5c480a4809b 0x104c63d873d048e)) (q (w 0x1ea43cf87991566 0x1de02680290062 0x25e0148c110061 0x4c403b83ed016d) (w 0x1532026c04d0b1a 0x38426d8e17194e 0x30446d58b8909fe 0x1de014818503ba))) (q (q (w 0x2666e683490145 0x354c0b5832d03a9 0x2643ca80b3072a 0x1e9463d806d0436) (w 0xc40ff85dd00ca 0x1e64005855b0f3e 0x8204cc029141a 0x1ab406687950d0e)) (q (w 0x5b415c826104d6 0x86c0c7870718c2 0x31ec500806d0a22 0x2641b780650f4a) (w 0x1e6c3cf8797141a 0x156c03b87930f32 0xa4018804d0016 0x26e4123873c8043))))) (q (q (q (q (w 0x1e642038c7b0826 0x12c400880208133 0x1e4c04c85690ace 0xc42ad879900ee) (w 0x1e6c3cf804d0052 0x38426d40118016 0x25c3568dab09fe 0x860148031030a)) (q (w 0x3994196878f1db9 0x2ecc179816b020e 0x1e6c0ff887901ee 0x375203bc7950016) (w 0x288c0b58009065a 0x1ab4332856b170a 0x1e8c2d285bf0f4a 0x1e54275807706de))) (q (q (w 0x14c1b0826104d6 0x34ec22485570932 0x14e506800b0f36 0x1c8c3878ef5079d) (w 0x3ab204bced70afe 0x25c03b82611512 0x2c3cd858d0bba 0x2a2460c4077941a)) (q (w 0x34ec005879b0f2a 0x1e6c11b812e812f 0x25dc3d540a38016 0x116426982fd00a2) (w 0x1e94051816b037e 0x1dc3d1809700ca 0x843c9805301be 0x12c425984b9141a)))) (q (q (q (w 0xfb42ab8d3b002e 0x2c3cf879b0022 0x1342c680290062 0x86120831e8023) (w 0x802026c17d1031 0x2532029cc771b46 0x385a032c9010802 0x5aa03bc16b02ee)) (q (w 0x25e014802d0ac2 0x62a053ccb90ce6 0x5ac73086ad0b96 0x2de0148e6315fa) (w 0xa401880a702dd 0x45a053c011077e 0x12ec05dc9330436 0x1e5c3cf87a9014a))) (q (q (w 0x2c3cd80a70f26 0x5bc55b80b6814f 0x441df8cb9014e 0x122053c0290062) (w 0x2ad42b384b30972 0x1e7c3d28db718f6 0x1e6c0b784f11aca 0x4405385dd0016)) (q (w 0x29e547816a8093 0x25a066c02d00ed 0xefc65c8049076a 0x25e01480310022) (w 0x298a06cc4490add 0x1f8440e87bb059a 0x32c08280d501b2 0x29c0b583a716aa))))))) (q (q (q (q (q (q (w 0xbe470188991302 0x180c44f83fb158e 0x25442ab83ed0016 0xefc0248cb90262) (w 0x25c01480310022 0x29e45a8ea4812f 0x2dc04b80ff0091 0xefc65c804912a2)) (q (w 0x1e7c01480310022 0x14e0e18052812f 0xa401681a100ed 0x18943d24077876a) (w 0x2de3cb87a9014a 0x14c03b8131116a 0x441df8049012e 0x193a06cc0290062))) (q (q (w 0x1dc3c9826b1512 0x25c02981310892 0xc400883bf0092 0x4a43d540778052) (w 0x18243cb87a500a2 0x1dc57e83b90bde 0x12404b85570f2a 0x3640148011077e)) (q (w 0x1e7c02485570f3a 0x2c2409c866080ef 0x6dc5e489c50652 0x14c03b81cd0342) (w 0xc40248557012e 0x12600883bf0052 0x3543d180370581 0x1e6c1b487a91836)))) (q (q (q (w 0x13c43d08d650016 0xde008804902de 0x14e357809d0ce1 0x35c06a80ef0581) (w 0x1ab203bc0530962 0x12c424580979502 0x1e846db8076813b 0x11ac3cd803702d6)) (q (w 0x4400580290062 0x1de00887a0806f 0xda461f89bb0b31 0x1f7400a84fa81b3) (w 0x1d403b879501b2 0x33040f7816d17ae 0x31cc60387ab0bf2 0x8ec008800b0f36))) (q (q (w 0x560148031006e 0x166403a85af1771 0x36611d836901b2 0x2742d78b270ad1) (w 0x1fe42be84ab1a32 0x385c0b6807701b2 0xdc0b4823b002a 0x2c3cd80290062)) (q (w 0x1e6a00ac79f0092 0x36e0058037916a 0x346410d869906a1 0x1104621883d038a) (w 0xf74130816d0c3a 0x2a406a82bf0582 0x36c2b285110f36 0xa4018846b0f42))))) (q (q (q (q (w 0x2c00880150aae 0x23a404e40e98092 0x2c3cd84b100a6 0x16bc68c883c813b) (w 0xb046a583dd02da 0x159406a8511057e 0x5ac074809d0152 0x155c3d0800b0f36)) (q (w 0xa4018846b002a 0x20ea074c0110092 0x16bc68c88171d72 0x2f5c1fe87ab0c7e) (w 0x301c66081ef02da 0x8ec2ab879b18e6 0x2c00880290062 0x29dc32540ef8092))) (q (q (w 0x11243d1857d1a32 0x385c0b6800b0f36 0x138c4e140f782d2 0x2468c81090b5e) (w 0x385c0b680f7102e 0x155c436804901de 0x3a411d84ef02d2 0x1dc0148031002a)) (q (w 0x48c00440158f3e 0x156c25d87a9008a 0x35407080e501ae 0x2c01480311eba) (w 0x7e40508c06808b 0x5bc0148b73065a 0xa40188131008a 0x8540fc813e808b)))) (q (q (q (w 0x1de11d81bf16e6 0x2c743568cbf0011 0x38425884bb0f52 0x35405480291eba) (w 0x4c401985571eba 0xa4018800b008a 0xa4018804500ee 0x12400880150f3e)) (q (w 0x2cac15380b0802b 0x5ac0c886ad0d5e 0x12c425d87a9163a 0x1e6c00880290062) (w 0xc00a800701e6 0x3c52019c0570016 0xcc2b280f10a22 0x443cd805b00be))) (q (q (w 0x1aba019c16f0016 0x2c740b580cb0162 0x1e6c25884bb0f52 0xc00a800701e6) (w 0xcc5d0800f0016 0x1e0b780290062 0x85410c82410321 0x1444222850f00b2)) (q (w 0x474003856501e2 0xc0198ba1001e 0x543cd80290062 0x1e0b7800b0022) (w 0xce0c8808f17b9 0x862013c0271f25 0x660828019003a 0xcc0b580cb004e)))))) (q (q (q (q (q (w 0x2c742a38247001e 0xc425884bb0f52 0x543cd80110052 0x1c0eb816f0016) (w 0x91c019401d8092 0x90412f40278a8e 0x1e5c15787928067 0x602022c1150956)) (q (w 0x6401484e9015a 0x5ac00780cb008a 0x151c013821b048e 0x35420384910066) (w 0x7406b856901e2 0x5bc3d0800703ae 0x543cd80290062 0x1e024800b0022))) (q (q (w 0x2bfc6618635070d 0x36c58e81910d5e 0x2f6c02f80490962 0xa401880110116) (w 0x6600a80070006 0x642b48ed11749 0xc0458bdb00be 0x543cd80290062)) (q (w 0x1c2ab800b0022 0x1e5460c87928007 0x1e6c35686651a76 0x12c406d80198016) (w 0x1e4a00ec007002a 0x1e5408a857d1286 0x5400c40278092 0x13a405680508033)))) (q (q (q (w 0x5ac013815f0032 0x2e9424885650f42 0x1c2ab879b0152 0xcc2a382470436) (w 0x2c00e8569080e 0xc0eb8011002a 0xe01480310092 0x1fe2003cc3f0f31)) (q (w 0x1a00cc0d91a32 0x640b6821700ea 0x18e42d7879b0f42 0x1540f7863d080e) (w 0xc400181650476 0x2c00880490052 0x155c0254007802a 0x18f42038567000e))) (q (q (w 0x8ec02a81ef03d6 0xa4018800302ca 0xe3cf80150022 0x1e0b582430165) (w 0x12c425d87a9163a 0x156c3cd80290062 0x29405d40198016 0x543d487970f26)) (q (w 0x740318006803b 0xc400c8569080e 0x2c2ad80030052 0x6611d853a800f) (w 0x540148031000e 0x3802003c0110006 0x12ec69d87a90146 0x76005879b0962))))) (q (q (q (q (w 0x144156893b1701 0x14443cb87930226 0x155c00e80a90aca 0xc400c879b000e) (w 0x4400180150052 0xe3cf80490016 0x36dc61f807300d9 0x1e8463d87a50f46)) (q (w 0xc09887990f2e 0x36a003c0110092 0x440b587a1013a 0x124014803108d6) (w 0x1104283883c802b 0xf740b6801f1a62 0xafc16082610542 0x2a42b280d50a22))) (q (q (w 0xc4235816b002a 0x155c3cd87a10052 0x2c0248003000e 0x5b47a940158022) (w 0xdc3578e170b5e 0x2c02487a10962 0x7600a81690022 0x2cdc224857d1501)) (q (w 0x1444750881d1076 0x21540cb8506803f 0x1e8c289841b034e 0x15a41e98d3b0f4a) (w 0x9840e240278aca 0xce69882bf0cca 0x159406a8027003e 0x540ec801d0152)))) (q (q (q (w 0xa4018879b0f42 0x12400180070aae 0x34ea00ac00b0022 0x12ec3d4819d0146) (w 0x3d7406a802f0962 0x3c3a00ec0290062 0x199419681c504c2 0x13fc35688fb083a)) (q (w 0xa425884bb0f52 0x205200fc1690aae 0xcc3d44017802e 0x2a406a8017004e) (w 0x4c400e81d9003e 0x1c1f68557002a 0x4400180290062 0x25a00ac79f0092))) (q (q (w 0x34ec47487a90892 0x1e6c3d084b10976 0x4400380490016 0xab42868350802f) (w 0x1e94089851304ca 0x15a469d87970f26 0x155c00b80a90aca 0x1240088003000e)) (q (w 0x1e7c00580150f36 0x192c33281268007 0x31842bd80130052 0x2c2a98023030a) (w 0x1c224879c800f 0x1e001854f0262 0x394a008c1bd0f2d 0x1c5c17e8779159e)))))))) (q (q (q (q (q (q (q (w 0x1cf4110834f11ca 0xa400887970f56 0x1c3c88c3b0026 0xa2003c0030aa6) (w 0x2f04109401182a6 0x1124325857f0dde 0x1e743d589190f52 0x4400340158f2e)) (q (w 0x9841b940078006 0x153c15f80530023 0x4c3d5800b0f36 0x83400882be802f) (w 0xfc519860702d6 0x1eac06a84b1002e 0x1e6c6db80c9017a 0xefc2a980130f42))) (q (q (w 0xc2a7800b000e 0x39c0e780cc8023 0x153c01482c7036e 0x3d3200bc5530026) (w 0xbf43ca82bf159e 0x37d473580d50382 0x1e6c06487ab0f4a 0x4400b87910f2e)) (q (w 0x4c0058007077e 0xc011854f0aa6 0x4628f8f9e800f 0x1eac3d184490e66) (w 0x2c534879b0f3a 0xc2a780130052 0x3d41144007800e 0x5ac20c8795034a)))) (q (q (q (w 0x154c0ff81fd0896 0x1e4c2ee800b0a9e 0x29200bc0130f56 0x26e400a401d82ba) (w 0xd341a883110436 0x1eac00b8791003a 0x15d401485dd0f2e 0x1e6c001854f0026)) (q (w 0x562c6800b000e 0x1ea42d7801d1eb1 0xdbc666854b142a 0x154c0098029002a) (w 0x56001800b000e 0x147c18b810d013d 0x37c0a487790ada 0x1e7406487ab01ba))) (q (q (w 0xa400a87970f26 0xc2a785530026 0x5600580070f36 0x38d200bce6b0831) (w 0x15ec052864b0cca 0x4c01481b70452 0x153c3ce84490f2e 0x76005879b0006)) (q (w 0x743c881490381 0xa42ee80170f2a 0x1eac00387930f2e 0x5400187a50026) (w 0x1c0088fb2800f 0x1e6c3ce87ab0892 0x154c00980290016 0xa2001c0030a9e))))) (q (q (q (q (w 0x1ee4296400782a2 0x4e08580288023 0xa200ac1470051 0x7ac7b1401782aa) (w 0x914020805502d6 0x13da00ec0290062 0x1de42248f770a32 0x5bc69d879f0f2a)) (q (w 0xc0a3800b0f36 0xa4001812b0052 0x1e7412e80a6803f 0xa4018879b0f3e) (w 0xc00f804705be 0x13c3d440238016 0x1de412e807b1b66 0x155c3d5879f028e))) (q (q (w 0x7c16f80470046 0xc014800b0062 0xe014800302aa 0xc0c282790579) (w 0xc1a08e32803f 0x9e00180e28047 0x25b42df83fd1771 0xadc1428008805f)) (q (w 0x8ec2c380fd09de 0x15840b5819b18e6 0x382458c40338006 0xa1407082be806f) (w 0x27bc504403f8012 0x25420188d8808b 0x124063816a8093 0x8c017816a8097)))) (q (q (q (w 0x4d2017c0030072 0x1aac2cf8cc3028a 0xfdc1a0832502ae 0xc05c802f02d2) (w 0x1282027c0290062 0x1fc5cf8a9315fa 0x25da029c0030052 0xc0c4d74055860a)) (q (w 0x278401a40578f2e 0x27bc3d580570ef2 0xa40188003003e 0x15e3cf87a90976) (w 0xa8a02dcf1b0f3d 0xa401880270602 0x1ea43cf800b0f36 0x12c3d540278006))) (q (q (w 0x16c01380b713de 0x2e4014803100ae 0x12ec3ca879d0006 0x1e7c005879b0f52) (w 0x3ad41a58ea4804f 0xc2708279017e 0x1143d2404b8f3a 0x1140258032808b)) (q (w 0x1ea43cd84bb0f42 0xce001879d0016 0xcc05289ef02e9 0x2e40148031004e) (w 0x12ec3ce87970006 0x1e7c005879b0f52 0xce0288054804f 0x1e5c02782910ef1)))))) (q (q (q (q (q (w 0x1e943ca879d0f3e 0xc405c8027005e 0x1eaa022c0030052 0xa443bc80530066) (w 0x371c3d2804502d6 0x2e40148031005e 0x1e543ce879f0f2e 0xce00180270072)) (q (w 0x1aac2eb8b811d49 0xfdc1a084b109d2 0x1a543ce802902d2 0x76a022c0030072) (w 0x1eac02889ef0962 0x2c34a879d015e 0x1e5c3cf804502d6 0x1e5401980030072))) (q (q (w 0x51c78e4027804e 0x1e6c014879f0f3a 0x4ea019c0270016 0x740d9845b0842) (w 0xa941228335119e 0x1de43cf879d0a32 0xcc0a88039002a 0x2c05c80270082)) (q (w 0x7601480310006 0x2c12080430b51 0xd2c26486d0804f 0x15a2019c00308b6) (w 0x91c04d40418636 0xc0c284308087 0xd2c0498a34808b 0x12e001800b0652)))) (q (q (q (w 0x8ec19680c10429 0x124025816b037e 0x1466dd879a809f 0x13c005805591fe) (w 0xc400e80030172 0x12c02a404f8052 0xc400e800b02ce 0x3b0c0af40578052)) (q (w 0x5ac0df832d0182 0x16e0148031003a 0xc4005830701d5 0x21f439d405f8052) (w 0xe4402888750abe 0x17c027800b0f36 0x15c014803102f6 0x13c02d8054809f))) (q (q (w 0x1a7a027c00b00ae 0x199402884410976 0x10141e483b71d6a 0x61c2d586350b5e) (w 0x11dc1be808d193a 0x12c1938365159a 0x1e6c0ad827d04f6 0x124027800b003a)) (q (w 0xa401880030172 0x5ac1958b728097 0xc05c80490096 0x13c0148031003a) (w 0x176c19884048093 0x2340c385ab114a 0xc9c566847706fa 0x12e00180c502ce))))) (q (q (q (q (w 0xcac02ac29308ed 0x12c001816b037e 0xdf4088890a8097 0x1f8402687ba80b7) (w 0x16c26b87a900de 0x1e6c02780490096 0xc00580b9008a 0x11600e80290062)) (q (w 0xfdc0a084b113b1 0x2e4017801d0016 0xa401880450006 0xe40388000805f) (w 0xc1c76140018006 0x2c017816b02be 0xe4014801d0062 0xfda017c003008a))) (q (q (w 0x2c21b827b17b2 0x15405c40498006 0xa4018832b037e 0x74017804902d6) (w 0xbe00180450072 0x2fc0928d850241 0x34245d98eb50186 0x5a40ad827d0b0e)) (q (w 0x161a022c00302ce 0x2c080842f00ca 0x492024c1bf0006 0x151c05581f11baa) (w 0x5ac0df80490242 0xc26c404b808a 0x30c3638eb4809b 0x1ac1b688cd068a)))) (q (q (q (w 0x23420080c10012 0xc2c381cd1c42 0x1340908165008a 0x1740af40458096) (w 0x13e01480310012 0x13c21482fd10f5 0x13409080450076 0xc05c87970096)) (q (w 0xbc00e80290062 0xc02580b88077 0xe400e80290062 0xee01780030076) (w 0x56c13e83271a71 0x1c6406840458006 0x24ba025c5690aca 0x1ea425d804b0656))) (q (q (w 0xcac00c879b0906 0x151c0fa82390436 0x5ac0df80b90092 0xbc01d80450016) (w 0xc0148031003a 0x375465e8a968097 0xdec05c80490032 0x5ac0df832b05e6)) (q (w 0xc4017803b008a 0x12c001801d0052 0x13c043819e809f 0x151c10d804b0002) (w 0x5ac0df80490032 0x74017803b008a 0xc05c80290062 0x234454806a8003))))))) (q (q (q (q (q (q (w 0x3bf200cc5871c42 0x4cc272841f1a1a 0x1994005879b01a2 0x2062024c21b1722) (w 0xbb402480690106 0x17410d8241129e 0x1144004890b011a 0x21c01c81930016)) (q (w 0x402681210032 0x74017803b0172 0x12601480310006 0x1414384d7056d) (w 0x13409080190092 0xc05c80010072 0x74017803b008a 0x63cf80290062))) (q (q (w 0xc03e834100ad 0x142002c001003a 0x35bc002816b0072 0x23fc00180290062) (w 0x2c00e8001008e 0x600080150f3e 0x2409e8247193d 0xd940678673075a)) (q (w 0x401480310006 0x1c6c1ee802a800b 0x243431f88b30696 0x26ba00cc1690006) (w 0x167c019801d804a 0x2d741238cc30032 0x14018801f02d2 0x660008029001a)))) (q (q (q (w 0x6456c83b30039 0x40068003000a 0x160148031003e 0x240338b7507d5) (w 0xd5c2648509075a 0x86c66181ab0b3e 0x17e421d8025069e 0x13a457e86ab0206)) (q (w 0xfdc1a080230962 0xc40b48005064a 0x1e5c014800d0aae 0x32ba002c0010006) (w 0x660c2816b0472 0x1844012c3e70085 0x401480310006 0x1ea2017c16b0057))) (q (q (w 0x444d784e702fa 0x1e6c00087970aae 0x7401780118016 0xa400680310032) (w 0x131a00ec0050002 0xc411c80030056 0x3cc403f402b8052 0xce0018029089a)) (q (w 0xac0198c7b03a9 0x140b5801d0036 0xc014800d0aae 0x137c66140058002) (w 0x5940bd823f00ba 0xa401880030016 0x1e7a00ec0010aae 0xa4006801d000a))))) (q (q (q (q (w 0x14dc01a40058002 0xc1443d402b8006 0x7c3ca87970067 0xac3d580290062) (w 0x10200fc001000a 0xfdc01184b1028a 0x140008557003e 0x7e3cf80030052)) (q (w 0x8ec31e84070345 0xc4704800b0f36 0x14dc01b40238052 0xae00080290062) (w 0x1f644208c0f0ead 0xc6c01587ab16da 0xc406980190046 0x5ac005879b0052))) (q (q (w 0x1400f80010aae 0xaec0a280288033 0x8e00085371496 0x14c42b3840715c5) (w 0xcc3ca402b8a22 0x1d1420985768067 0x5143cd80330fba 0x1eac00580050aae)) (q (w 0x6401180290002 0x1e7c002801f02d6 0x46402c850e8033 0x14c41428009070a) (w 0x3a4c10781dd0f02 0xc4001800b1c1e 0x8e00085570052 0x23c02c802b0a1d)))) (q (q (q (w 0x287453d8187071a 0xf410882811982 0x16fc11d8bb90c72 0xa4018800b040e) (w 0x14c00180010aae 0x155c0c7811a8057 0x12e43cb80338002 0x1e6c01580410962)) (q (w 0x8c029801b0016 0x7c0b580050006 0x51400c80010aae 0x663cf80050052) (w 0x1f4200dc5370d99 0x6c3d581a31516 0x4446e883590c36 0x137c18d837b0436))) (q (q (w 0x15846d787811712 0x155c00180d311e2 0x594005879b0002 0x74014803102f6) (w 0xd940108aea8037 0x42ab80030016 0x7e014803102f6 0x1400e801b0575)) (q (w 0x7c0008557004e 0x1600c80290062 0x9c25880410f3d 0x7400281d3141a) (w 0xc4001801902f6 0x1600085570052 0x86c36882fd069d 0x2475a885709fa)))))) (q (q (q (q (q (w 0x266413c834b10da 0x401480310006 0x584042803e8033 0x1e5c00c816b169e) (w 0xa40188003001a 0xd40e5400d8002 0x4001800d0a6e 0x8fc42b8008801b)) (q (w 0x95a00cc0290062 0x1e7c3d487a50976 0x23c42b080e10032 0xa4018800d1ba6) (w 0x3b2006c00b0f36 0x13c400187a90976 0x1e6c00080198aae 0x1e7c3d580050016))) (q (q (w 0x4dc287400d801a 0x2b840f28c0907e6 0xa401882411c06 0xd458d816b0aae) (w 0x4001800f0a6e 0x2c0d1879a8037 0x42ab801b0636 0x180c012401b8f3e)) (q (w 0x401480310006 0x1e7c006801b0022 0x36014801b028a 0x1400580190f35) (w 0x1e7c000800d0f56 0x2bf4304843a801b 0xc014844d09d2 0x1aac71f85d68023)))) (q (q (q (w 0xd042748afd039e 0xc0b383f7005a 0x6601480010062 0x21b40018161007d) (w 0x8fc364401b8052 0xc400c801b02d6 0xdec339401b8052 0xa140cd8009025a)) (q (w 0xc6e982bf02d6 0xa4018886d0002 0x1e5c0c78a8a803b 0xf0c0e785010f2a) (w 0x6c00e80e10012 0x21b400887ab0032 0x3400280290062 0x4400040198002))) (q (q (w 0x359405a80908023 0x13c400180291b6e 0x1eac005879b0aae 0x1400680190022) (w 0xba006c79f0002 0x1eac2b0873d09c2 0x24463d841301aa 0x359425d8ab313ca)) (q (w 0x1e7c3d487a11b6e 0x13c401480310006 0x2c00085570f36 0xc143d54011800a) (w 0x29443d84bb029a 0x1e6c3ca87970f52 0x463cf80110016 0x2047098f0b1f31))))) (q (q (q (q (w 0x345c03088ae8033 0xfc41fc80750756 0x4642098569187e 0x2400c800f0e7a) (w 0x13c43d08db71aca 0x10fc2ab800b0f36 0x14006858708da 0x4443680010006)) (q (w 0x663cf80290062 0x111424f80ed0f55 0xc01480b501e2 0x642c3879b09e2) (w 0x42ab800d0016 0x163cf8011000a 0x316c00480e10999 0xc400182830246))) (q (q (w 0x1592004c0010052 0x21ec0a686a31f02 0x2c3cd87a90976 0x140048797014a) (w 0xdb462e400d8f3e 0x3b0c11c80851b6a 0xc400181bf14ce 0x32d401980010052)) (q (w 0xfdc506844d02d6 0x2642b484b10972 0x155c01480310f2e 0x2c004879b0002) (w 0x1e7c002800d0006 0x104c03c873c8023 0x359405a85690122 0x13c400180291b6e)))) (q (q (w 0x443cd80010aae 0x3400280090016 0x4c00040058f3e 0x1c0024009800a) (w 0x5400480471d6e 0x2c3cd80010aae 0x972003c79f000a 0x1c0a8800f05be)) (q (w 0x40148031002a 0x2240144001800a 0x2001c0010006 0x3002e) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h55 h59 h61 h64 h79 h80 h92 h95 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2083882 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4113,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1135,(R u111 Z1999 111),(R Z2776 u50 50)⟩,⟨Z329,Z1273,(R u98 Z2158 98),Z2998⟩,⟨(R u80 Z598 80),Z1502,(R u111 Z2306 111),Z3559⟩,⟨Z953,(R Z1793 u97 97),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3949⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4135,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1190,Z2040,Z2859⟩,⟨(R u80 Z393 80),(R u82 Z1323 82),(R u111 Z2201 111),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z663,Z1528,Z2341,Z3765⟩,⟨(R u82 Z997 82),(R u98 Z1837 98),Z2630,(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4163,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1215,Z2062,(R Z2911 u128 128)⟩,⟨(R u65 Z449 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2232,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u80 Z713 80),Z1548,Z2371,Z3901⟩,⟨Z1052,Z1894,Z2679,Z4045⟩⟩,⟨⟨Z244,Z1235,(R Z2114 u97 97),(R Z2962 u123 123)⟩,⟨Z541,Z1455,Z2261,Z3328⟩,⟨(R u80 (R Z828 u79 79) 80),Z1746,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3924⟩,⟨(R u18 Z1087 18),(R u98 Z1942 98),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4069⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4119,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2013,Z2787⟩,⟨Z336,(R Z1282 u81 81),Z2170,Z3007⟩,⟨Z624,Z1507,(R u111 Z2313 111),Z3632⟩,⟨Z963,Z1799,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3955⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4139,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1197,Z2045,(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨Z402,(R Z1337 u92 92),(R u111 Z2209 111),(R (R Z3118 u123 123) u128 128)⟩,⟨Z671,Z1533,Z2345,Z3816⟩,⟨(R u82 Z1009 82),Z1850,(R Z2643 u119 119),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z207 1),Z1222,Z2076,Z2932⟩,⟨Z486,Z1399,Z2240,Z3222⟩,⟨(R u80 Z816 80),Z1617,Z2377,Z3907⟩,⟨Z1059,(R Z1903 u97 97),Z2683,Z4050⟩⟩,⟨⟨Z287,Z1247,(R u34 Z2119 34),Z2969⟩,⟨Z548,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2269,Z3489⟩,⟨(R u82 Z910 82),Z1763,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3930⟩,⟨(R u82 Z1103 82),(R u98 Z1950 98),Z2733,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4123,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1161,Z2019,Z2794⟩,⟨(R Z350 u79 79),(R u18 Z1290 18),Z2185,(R Z3016 u114 114)⟩,⟨Z637,Z1513,Z2329,Z3639⟩,⟨(R Z967 u81 81),(R u34 Z1811 34),Z2604,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4155,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1201,Z2053,Z2898⟩,⟨(R u1 Z426 1),Z1355,Z2223,(R (R Z3123 u92 92) u128 128)⟩,⟨(R (R Z694 u16 16) u142 142),Z1538,Z2362,Z3849⟩,⟨Z1025,Z1867,Z2652,Z4030⟩⟩,⟨⟨(R u65 Z226 65),Z1226,(R Z2088 u33 33),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨(R Z509 u66 66),Z1404,Z2252,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u80 Z820 80),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R u127 (R u111 Z2414 111) 127),Z3913⟩,⟨Z1069,(R u34 Z1910 34),Z2693,Z4056⟩⟩,⟨⟨(R Z296 u66 66),(R Z1259 u17 17),(R u34 Z2134 34),Z2978⟩,⟨(R Z560 u79 79),Z1490,Z2276,Z3496⟩,⟨Z935,Z1778,(R u111 Z2466 111),Z3936⟩,⟨(R u82 Z1113 82),(R (R (R Z1979 u47 47) u55 55) u167 167),(R (R Z2748 u119 119) u125 125),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4129,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1181 u95 95) u119 119),Z2026,(R Z2801 u114 114)⟩,⟨(R (R Z377 u16 16) u136 136),(R u18 Z1305 18),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3086⟩,⟨Z651,Z1519,Z2333,Z3697⟩,⟨(R u18 Z974 18),(R u98 Z1827 98),(R (R (R Z2619 u55 55) u59 59) u179 179),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨⟨Z184,Z4159,Z184,Z184⟩,Z1211,Z2057,(R (R Z2907 u119 119) u128 128)⟩,⟨(R u65 Z441 65),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2228,Z3196⟩,⟨(R u80 Z701 80),Z1542,Z2367,Z3895⟩,⟨Z1043,Z1881,Z2664,Z4039⟩⟩,⟨⟨(R u65 Z233 65),Z1231,Z2100,Z2958⟩,⟨Z521,Z1412,Z2256,Z3321⟩,⟨(R u80 (R Z824 u79 79) 80),(R u98 Z1735 98),(R u127 (R u111 Z2425 111) 127),Z3917⟩,⟨Z1076,(R u98 Z1932 98),(R Z2697 u114 114),Z4063⟩⟩,⟨⟨Z307,Z1265,(R u98 Z2151 98),Z2992⟩,⟨(R (R Z588 u16 16) u140 140),(R Z1498 u125 125),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3525⟩,⟨Z949,Z1782,(R u80 Z2479 80),(R (R Z3940 u15 15) u79 79)⟩,⟨(R u82 Z1120 82),Z1985,Z2753,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4114,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1150 u31 31) u151 151),(R u111 Z2002 111),Z2781⟩,⟨Z330,Z1274,(R u98 Z2160 98),Z3001⟩,⟨(R u80 Z604 80),Z1503,Z2307,Z3560⟩,⟨Z960,(R Z1794 u97 97),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3950⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4136,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1191,Z2041,Z2875⟩,⟨(R u80 Z396 80),(R u82 Z1331 82),(R u111 Z2203 111),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z664,Z1529,Z2342,Z3773⟩,⟨(R u82 Z999 82),(R u98 Z1839 98),Z2636,(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4164,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1216,Z2063,Z2912⟩,⟨(R u65 Z450 65),(R (R Z1393 u95 95) u123 123),Z2233,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z722,Z1551,Z2374,Z3902⟩,⟨Z1053,Z1898,Z2680,Z4046⟩⟩,⟨⟨Z249,Z1236,(R Z2115 u97 97),(R (R Z2964 u123 123) u125 125)⟩,⟨Z542,Z1464,Z2265,Z3357⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1751,(R (R (R Z2457 u16 16) u47 47) u176 176),Z3925⟩,⟨(R u18 Z1088 18),(R u98 Z1943 98),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4070⟩⟩⟩,⟨⟨⟨⟨Z88,Z4120,Z88,Z88⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2014,Z2788⟩,⟨Z342,(R Z1285 u81 81),Z2172,Z3010⟩,⟨Z626,Z1509,(R u111 Z2315 111),Z3633⟩,⟨(R Z964 u81 81),(R u34 Z1800 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3957⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4140,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1198,Z2046,(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨(R u1 Z420 1),Z1341,Z2211,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z680,Z1534,Z2355,Z3823⟩,⟨(R u82 Z1012 82),Z1852,(R (R Z2645 u119 119) u123 123),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z211 1),Z1223,Z2077,(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨Z497,Z1400,Z2241,Z3223⟩,⟨(R u80 Z817 80),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2378,Z3908⟩,⟨Z1063,(R Z1904 u97 97),Z2690,Z4053⟩⟩,⟨⟨Z289,Z1248,(R u34 Z2128 34),Z2971⟩,⟨Z554,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2270,Z3491⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1764,(R (R (R Z2461 u16 16) u64 64) u176 176),Z3931⟩,⟨(R u82 Z1107 82),Z1955,Z2736,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4124,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1177 u95 95) u119 119),Z2020,Z2795⟩,⟨(R Z351 u79 79),(R u18 Z1293 18),(R (R (R Z2191 u47 47) u59 59) u171 171),(R Z3017 u114 114)⟩,⟨Z638,Z1514,Z2330,Z3641⟩,⟨Z970,(R u34 Z1813 34),Z2610,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨Z172,Z4156,Z172,Z172⟩,Z1202,Z2054,Z2901⟩,⟨(R u65 Z434 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2224,Z3177⟩,⟨(R (R Z695 u16 16) u142 142),Z1539,Z2363,Z3854⟩,⟨Z1032,(R Z1875 u33 33),Z2653,Z4034⟩⟩,⟨⟨(R u65 Z227 65),Z1227,(R Z2089 u33 33),Z2946⟩,⟨(R Z510 u66 66),Z1406,Z2253,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u80 Z821 80),(R u80 Z1646 80),(R u127 (R u111 Z2416 111) 127),Z3914⟩,⟨(R Z1070 u81 81),(R u34 Z1916 34),(R Z2694 u114 114),Z4059⟩⟩,⟨⟨(R Z298 u66 66),(R Z1260 u17 17),(R u34 Z2135 34),(R Z2989 u50 50)⟩,⟨(R Z564 u79 79),(R (R Z1495 u95 95) u125 125),Z2283,Z3498⟩,⟨Z936,Z1779,(R u111 (R u80 Z2468 80) 111),Z3937⟩,⟨(R u82 Z1114 82),(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R Z2750 u119 119) u125 125),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4130,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1182,Z2028,(R Z2802 u114 114)⟩,⟨(R (R Z378 u16 16) u136 136),(R u18 Z1306 18),(R u111 Z2197 111),Z3087⟩,⟨Z652,Z1520,Z2337,Z3726⟩,⟨(R u18 Z981 18),(R u98 Z1828 98),(R (R (R Z2620 u55 55) u59 59) u179 179),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨⟨Z185,Z4160,Z185,Z185⟩,Z1212,Z2058,(R Z2908 u119 119)⟩,⟨(R u65 Z443 65),Z1381,Z2229,Z3197⟩,⟨(R u80 Z708 80),Z1545,Z2368,Z3896⟩,⟨(R Z1044 u17 17),Z1882,Z2665,Z4040⟩⟩,⟨⟨(R u65 Z237 65),Z1232,Z2106,(R (R Z2959 u123 123) u125 125)⟩,⟨Z522,Z1413,Z2257,Z3324⟩,⟨(R u80 (R Z825 u79 79) 80),(R u98 Z1736 98),(R u111 (R Z2430 u79 79) 111),Z3918⟩,⟨(R u18 Z1077 18),(R u98 Z1936 98),(R Z2699 u114 114),Z4064⟩⟩,⟨⟨Z310,Z1267,(R u98 Z2152 98),Z2994⟩,⟨(R u80 Z592 80),(R (R Z1499 u95 95) u125 125),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3546⟩,⟨Z950,Z1789,Z2488,Z3944⟩,⟨(R u82 Z1121 82),(R u111 Z1986 111),Z2755,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4115,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R Z2007 u119 119),Z2782⟩,⟨Z332,Z1277,(R u98 Z2163 98),Z3003⟩,⟨(R Z615 u92 92),Z1504,Z2309,Z3602⟩,⟨Z961,(R Z1795 u97 97),Z2525,Z3951⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4137,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1192,Z2043,Z2878⟩,⟨(R u80 Z397 80),(R u82 Z1332 82),Z2205,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R Z666 u79 79),Z1530,Z2343,Z3774⟩,⟨(R u82 Z1000 82),(R u98 Z1840 98),(R (R Z2641 u119 119) u123 123),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨⟨Z194,Z4167,Z194,Z194⟩,Z1217,Z2064,Z2921⟩,⟨(R u65 Z452 65),Z1395,Z2235,Z3220⟩,⟨(R u80 Z814 80),Z1552,Z2375,Z3903⟩,⟨Z1057,(R Z1900 u97 97),Z2681,Z4048⟩⟩,⟨⟨Z276,Z1239,(R Z2116 u97 97),Z2965⟩,⟨Z546,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2266,Z3445⟩,⟨(R u82 Z906 82),Z1752,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3928⟩,⟨(R u18 Z1089 18),(R u98 Z1948 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4121,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1156,Z2016,Z2789⟩,⟨Z345,(R Z1286 u81 81),Z2174,(R Z3013 u114 114)⟩,⟨Z627,Z1510,(R u111 Z2317 111),Z3635⟩,⟨(R Z965 u81 81),(R u34 Z1801 34),Z2594,Z3959⟩⟩,⟨⟨⟨Z139,Z4153,Z139,Z139⟩,Z1199,Z2047,(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨(R u1 Z421 1),Z1344,(R u111 Z2214 111),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z681,Z1535,Z2358,Z3847⟩,⟨(R Z1021 u92 92),Z1854,(R (R Z2646 u119 119) u123 123),Z4019⟩⟩,⟨⟨(R u1 Z212 1),Z1224,Z2080,(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨Z498,Z1401,Z2242,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u80 Z818 80),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2379,Z3909⟩,⟨Z1064,Z1905,Z2691,Z4054⟩⟩,⟨⟨Z293,Z1251,(R u34 Z2131 34),Z2972⟩,⟨Z558,Z1478,Z2271,Z3493⟩,⟨Z917,Z1765,(R u111 Z2462 111),Z3934⟩,⟨(R u82 Z1108 82),Z1958,Z2745,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4127,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1179 u95 95) u119 119),Z2021,Z2799⟩,⟨(R Z352 u79 79),(R u18 Z1302 18),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3071⟩,⟨(R Z639 u15 15),Z1515,Z2331,Z3642⟩,⟨(R u18 Z971 18),(R u34 Z1814 34),(R (R (R Z2615 u55 55) u59 59) u179 179),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨Z175,Z4157,Z175,Z175⟩,Z1205,Z2055,Z2904⟩,⟨(R u65 Z437 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2226,Z3194⟩,⟨(R u80 Z698 80),Z1540,Z2364,Z3866⟩,⟨Z1038,(R Z1877 u33 33),Z2655,Z4035⟩⟩,⟨⟨(R u65 Z231 65),Z1228,Z2093,Z2947⟩,⟨Z512,Z1407,Z2254,Z3317⟩,⟨(R u80 Z822 80),(R (R (R Z1654 u92 92) u95 95) u128 128),(R u127 (R u111 Z2420 111) 127),Z3915⟩,⟨(R Z1072 u81 81),(R u34 Z1918 34),(R Z2695 u114 114),Z4060⟩⟩,⟨⟨Z300,Z1262,(R u98 Z2145 98),(R Z2990 u50 50)⟩,⟨Z565,(R (R Z1496 u95 95) u125 125),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3521⟩,⟨(R Z940 u17 17),Z1780,(R u111 (R u80 Z2470 80) 111),Z3938⟩,⟨(R u82 Z1115 82),(R (R (R Z1983 u47 47) u55 55) u167 167),(R Z2751 u125 125),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4131,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1184,Z2029,(R Z2804 u114 114)⟩,⟨(R u80 Z384 80),(R u82 Z1319 82),Z2198,Z3091⟩,⟨Z653,Z1525,Z2338,Z3742⟩,⟨(R u18 Z983 18),(R u98 Z1829 98),Z2623,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨⟨Z186,Z4161,Z186,Z186⟩,Z1213,Z2059,(R (R Z2909 u119 119) u128 128)⟩,⟨(R u65 Z446 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2230,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u80 Z709 80),Z1546,Z2369,(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z1046 u17 17),Z1886,(R Z2673 u50 50),Z4041⟩⟩,⟨⟨(R u65 Z238 65),Z1233,Z2109,(R (R Z2960 u123 123) u125 125)⟩,⟨Z528,Z1414,Z2258,Z3325⟩,⟨(R u80 (R Z826 u79 79) 80),(R u98 Z1739 98),Z2435,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u18 Z1081 18),(R u98 Z1937 98),Z2700,Z4067⟩⟩,⟨⟨Z316,Z1268,(R u98 Z2154 98),Z2995⟩,⟨Z593,Z1500,(R u111 Z2303 111),Z3547⟩,⟨Z951,Z1791,Z2499,Z3945⟩,⟨Z1126,(R u111 Z1993 111),Z2767,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4118,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2011,Z2783⟩,⟨Z333,Z1280,Z2166,Z3004⟩,⟨Z618,Z1506,Z2311,Z3613⟩,⟨Z962,(R Z1796 u97 97),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3952⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4138,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1196,Z2044,(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨(R u80 Z399 80),(R u82 Z1334 82),(R u111 Z2207 111),Z3111⟩,⟨(R Z670 u79 79),Z1532,Z2344,Z3799⟩,⟨(R u82 Z1008 82),(R u98 Z1841 98),(R (R Z2642 u119 119) u123 123),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z205 1),Z1218,Z2067,Z2922⟩,⟨Z459,Z1398,Z2236,Z3221⟩,⟨(R u80 Z815 80),Z1606,Z2376,Z3906⟩,⟨Z1058,(R Z1901 u97 97),Z2682,Z4049⟩⟩,⟨⟨Z277,Z1242,Z2117,Z2966⟩,⟨Z547,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2268,Z3488⟩,⟨(R u82 Z907 82),Z1754,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3929⟩,⟨(R u18 Z1094 18),(R u98 Z1949 98),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4122,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1158,Z2017,Z2793⟩,⟨(R Z348 u79 79),Z1288,Z2179,(R Z3015 u114 114)⟩,⟨Z628,Z1512,(R Z2327 u125 125),Z3637⟩,⟨(R Z966 u81 81),(R u34 Z1810 34),Z2598,Z3960⟩⟩,⟨⟨⟨Z147,Z4154,Z147,Z147⟩,Z1200,Z2051,Z2897⟩,⟨(R u1 Z424 1),Z1349,(R Z2220 u123 123),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z691,Z1536,Z2361,Z3848⟩,⟨Z1023,Z1866,Z2647,Z4022⟩⟩,⟨⟨(R u65 Z221 65),Z1225,(R Z2086 u33 33),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨(R Z506 u66 66),Z1403,Z2247,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u80 Z819 80),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R u127 (R u111 Z2411 111) 127),Z3912⟩,⟨Z1065,(R u34 Z1906 34),Z2692,Z4055⟩⟩,⟨⟨(R Z294 u66 66),Z1254,(R u34 Z2132 34),Z2977⟩,⟨(R Z559 u79 79),Z1479,Z2275,Z3495⟩,⟨Z924,(R Z1769 u33 33),(R u111 (R u80 Z2465 80) 111),Z3935⟩,⟨(R u82 Z1109 82),Z1959,(R (R Z2747 u119 119) u125 125),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4128,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1180 u95 95) u119 119),Z2025,(R Z2800 u114 114)⟩,⟨(R (R Z375 u16 16) u136 136),(R u18 Z1303 18),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3085⟩,⟨Z650,Z1516,Z2332,Z3661⟩,⟨(R u18 Z972 18),(R u98 Z1826 98),(R (R (R Z2616 u55 55) u59 59) u179 179),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨Z177,Z4158,Z177,Z177⟩,Z1210,Z2056,(R (R Z2906 u119 119) u128 128)⟩,⟨(R u65 Z440 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2227,Z3195⟩,⟨(R u80 Z700 80),Z1541,Z2365,Z3868⟩,⟨Z1039,Z1880,Z2656,Z4038⟩⟩,⟨⟨(R u65 Z232 65),Z1229,Z2096,Z2948⟩,⟨Z516,Z1411,Z2255,Z3318⟩,⟨(R u80 Z823 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 (R u111 Z2422 111) 127),Z3916⟩,⟨(R Z1074 u81 81),(R u34 Z1922 34),(R Z2696 u114 114),Z4061⟩⟩,⟨⟨Z304,Z1264,(R u98 Z2148 98),(R Z2991 u50 50)⟩,⟨Z575,(R (R Z1497 u95 95) u125 125),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3524⟩,⟨Z948,Z1781,(R u80 Z2474 80),Z3939⟩,⟨(R u82 Z1119 82),(R (R (R Z1984 u47 47) u55 55) u167 167),(R (R Z2752 u119 119) u125 125),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4132,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1187,Z2031,(R Z2805 u114 114)⟩,⟨(R u80 Z388 80),(R u82 Z1322 82),Z2200,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z654,Z1527,Z2339,Z3756⟩,⟨(R u18 Z985 18),(R u98 Z1836 98),Z2624,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4162,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1214,Z2061,(R (R Z2910 u119 119) u128 128)⟩,⟨(R u65 Z447 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2231,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u80 Z710 80),Z1547,Z2370,Z3900⟩,⟨Z1051,Z1888,Z2678,Z4044⟩⟩,⟨⟨(R u65 Z239 65),Z1234,(R Z2112 u97 97),(R (R Z2961 u123 123) u125 125)⟩,⟨Z532,Z1447,Z2259,Z3327⟩,⟨(R u80 (R Z827 u79 79) 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2446,Z3923⟩,⟨(R u18 Z1082 18),(R u98 Z1938 98),Z2710,Z4068⟩⟩,⟨⟨Z319,Z1271,(R u98 Z2157 98),Z2997⟩,⟨(R u80 Z596 80),Z1501,(R u111 Z2304 111),Z3553⟩,⟨Z952,Z1792,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3946⟩,⟨Z1129,Z1997,Z2768,Z4112⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
