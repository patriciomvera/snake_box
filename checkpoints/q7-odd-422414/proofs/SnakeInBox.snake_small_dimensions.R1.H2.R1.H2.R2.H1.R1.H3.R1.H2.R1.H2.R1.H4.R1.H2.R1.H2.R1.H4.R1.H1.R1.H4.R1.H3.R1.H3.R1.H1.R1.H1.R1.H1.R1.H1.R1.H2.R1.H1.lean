import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3457393) (lf 548875) (lf 548875)) (lf 127005338443943) (lf 5973286983) (lf 139104396091597)) (node (node (lf 113809185431691) (lf 10201333784) (lf 113809185431691) (lf 113809185431691)) (lf 91277957943850287122169894) (lf 62127843434569) (lf 139104664576213)) (node (node (lf 100615985504407) (lf 16912769148) (lf 100615985504407) (lf 100615985504407)) (lf 12148170901) (lf 66526426767385) (lf 909407)) (node (node (lf 990895282651873428) (lf 131955220676686) (lf 990895282651873428) (lf 990895282651873428)) (lf 12550824091) (lf 893029) (lf 3506491))) (node (node (node (lf 11208351879) (lf 3473785) (lf 11208351879) (lf 11208351879)) (lf 11879653543) (lf 58829979623499) (lf 7449731119)) (node (node (lf 7600842271574514024582) (lf 119857237147676) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 62125695688749) (lf 941365585509941392) (lf 66528440295513)) (node (node (lf 84122774184073) (lf 119858981978166) (lf 84122774184073) (lf 84122774184073)) (lf 93696104730988573316399126) (lf 12765570287955624935450) (lf 3260675)) (node (node (lf 87421510402190) (lf 131956025983066) (lf 87421510402190) (lf 87421510402190)) (lf 103916399665309) (lf 1908841) (lf 3244363))) (node (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (lf 90067113590792198824411146) (lf 1053962173398212746) (lf 132506990739632)) (node (node (lf 936845489248256136) (lf 14362591262) (lf 936845489248256136) (lf 936845489248256136)) (lf 797232803100295312) (lf 981902380739747986) (lf 1121530463204868280)) (node (node (lf 32437673631771) (lf 131953878499386) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023607) (lf 68725987057741) (lf 3522847)) (node (node (lf 6510092317) (lf 131957099724906) (lf 6510092317) (lf 6510092317)) (lf 4228243487) (lf 136905372803241) (lf 3490139))) (node (node (node (lf 112711552868493) (lf 128652524994576) (lf 112711552868493) (lf 112711552868493)) (lf 4094042157) (lf 1695823) (lf 16309313715)) (node (node (lf 7748434236364146507923) (lf 1335363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816485367955) (lf 14832803989) (lf 14020102025498824769596)) (node (node (lf 102815008776339) (lf 13825065027) (lf 102815008776339) (lf 102815008776339)) (lf 833265998702641304) (lf 6510321753) (lf 3506479)) (node (lf 1384611) (lf 14228750536) (lf 1062978719843958954) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 14027399367) (lf 1135039063399415980)) (node (node (lf 96217938927759) (lf 133051108442136) (lf 96217938927759) (lf 96217938927759)) (lf 97318524510375) (lf 62127843434513) (lf 1117027414004367540)) (node (node (lf 118209782161559) (lf 11677491246) (lf 118209782161559) (lf 118209782161559)) (lf 16443187381) (lf 119311441764505) (lf 8658067577)) (node (node (lf 1302559) (lf 14631485530) (lf 1302559) (lf 1302559)) (lf 35738222026805) (lf 108203214782563847118798918) (lf 3375425))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (lf 12416589993) (lf 99740291179273090748661770) (lf 62129856913489)) (node (node (lf 97316511015053) (lf 131951865233436) (lf 97316511015053) (lf 97316511015053)) (lf 62126769446959) (lf 63228026183699) (lf 113643749955258445950943288)) (node (node (lf 119307280507017) (lf 131953610063926) (lf 119307280507017) (lf 119307280507017)) (lf 100617327796375) (lf 14698569931) (lf 3449251)) (node (node (lf 6509813789) (lf 15435874400) (lf 6509813789) (lf 6509813789)) (lf 139100905971869) (lf 66527500755017) (lf 3440975))) (node (node (node (lf 10403045515) (lf 86871082516496) (lf 10403045515) (lf 10403045515)) (lf 129204361732267) (lf 6241787981) (lf 1085497268139327664)) (node (node (lf 5570224147) (lf 126454441230366) (lf 5570224147) (lf 5570224147)) (lf 32439284441139) (lf 1744981) (lf 2072763)) (node (node (lf 32437673615371) (lf 548928) (lf 32437673615371) (lf 32437673615371)) (lf 66524816023605) (lf 139103053717661) (lf 3260709)) (node (node (lf 6510092305) (lf 133057014022256) (lf 6510092305) (lf 6510092305)) (lf 70922862567481) (lf 1117020816129196200) (lf 3408225))) (node (node (node (lf 918828892453732493) (lf 138548129792016) (lf 918828892453732493) (lf 918828892453732493)) (lf 12684992683) (lf 100949364644900102929432590) (lf 2007157)) (node (node (lf 117108525703317) (lf 14631067738) (lf 117108525703317) (lf 117108525703317)) (lf 133602945163411) (lf 119311441649815) (lf 16980484317)) (node (node (lf 120409073901723) (lf 827459) (lf 120409073901723) (lf 120409073901723)) (lf 33539064487979) (lf 106390194929471084095537232) (lf 3326259)) (node (lf 1482921) (lf 12027628456416746422278) (lf 62129722712109) (lf 3441003)))) (node (node (node (node (lf 89070240874630) (lf 3228021) (lf 89070240874630) (lf 89070240874630)) (lf 8486285992611741450374) (lf 14564335817) (lf 7584211047)) (node (node (lf 113810124955787) (lf 10940022812) (lf 113810124955787) (lf 113810124955787)) (lf 792729753094504590) (lf 132505178595533) (lf 8121147495)) (node (node (lf 100615985488007) (lf 126455514972206) (lf 100615985488007) (lf 100615985488007)) (lf 31339772796967) (lf 136903762026649) (lf 8658034801)) (node (node (lf 17044242358287) (lf 15705227370) (lf 17044242358287) (lf 17044242358287)) (lf 33539064504349) (lf 128108608643271) (lf 3178821))) (node (node (node (lf 110511187435657) (lf 3473789) (lf 110511187435657) (lf 110511187435657)) (lf 15637749897) (lf 113813212455051) (lf 111225898279995991999184944)) (node (node (lf 97316510998665) (lf 10603487262) (lf 97316510998665) (lf 97316510998665)) (lf 62126769446929) (lf 133605092925651) (lf 136905641238713)) (node (node (lf 119309428007049) (lf 12482773050) (lf 119309428007049) (lf 119309428007049)) (lf 828762948696850582) (lf 990912328639266970) (lf 3383707)) (node (node (lf 4362330129) (lf 16643981408) (lf 4362330129) (lf 4362330129)) (lf 4362592311) (lf 108807751456828358694338600) (lf 3162451))) (node (node (node (lf 13624369291) (lf 102264245534736) (lf 13624369291) (lf 13624369291)) (lf 129204361715851) (lf 14832738507) (lf 13651122103080490647602)) (node (node (lf 10403094675) (lf 136350046027806) (lf 10403094675) (lf 10403094675)) (lf 63225878470707) (lf 7852499029) (lf 1925339)) (node (node (lf 87421711769747) (lf 786496) (lf 87421711769747) (lf 87421711769747)) (lf 94300641436780481642561560) (lf 1135028616763637916) (lf 3162411)) (node (node (lf 417827) (lf 138555109113976) (lf 417827) (lf 417827)) (lf 581699) (lf 13355938164705535475786) (lf 3162467))) (node (node (node (lf 43433863553039) (lf 95667712540696) (lf 43433863553039) (lf 43433863553039)) (lf 15906250925) (lf 113813078204559) (lf 68727329415253)) (node (node (lf 1237015) (lf 15436374118) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 118761685926038) (lf 1139544861982818492)) (node (node (lf 8043618172539944263818) (lf 16241279043) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 11584834534455804051482) (lf 106994141352965631956762658) (lf 3473719)) (node (lf 30239724216359) (lf 118210990497927) (lf 110016382146554406048989228) (lf 3178861)))) (node (node (node (node (lf 4764917767) (lf 3375481) (lf 4764917767) (lf 4764917767)) (lf 7046766631) (lf 15638012041) (lf 7449960527)) (node (node (lf 113811198697607) (lf 10469507100) (lf 113811198697607) (lf 113811198697607)) (lf 96768768655502) (lf 132505178595473) (lf 7986798647)) (node (node (lf 6715326495144419672198) (lf 12214337590) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 65424633258023) (lf 51133398278219) (lf 8657969217)) (node (node (lf 87421510402190) (lf 16913186940) (lf 87421510402190) (lf 87421510402190)) (lf 68723839311925) (lf 127558852821158) (lf 3293509))) (node (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (lf 58827831877675) (lf 120410416439435) (lf 132507057856689)) (node (node (lf 792713258540826760) (lf 102265185058846) (lf 792713258540826760) (lf 792713258540826760)) (lf 132503030849705) (lf 120410953375891) (lf 136905574121656)) (node (node (lf 7969822186296669536392) (lf 119859250413626) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558581) (lf 53332555816989) (lf 3359007)) (node (node (lf 4362313753) (lf 131956831289446) (lf 4362313753) (lf 4362313753)) (lf 4228341807) (lf 132506789404841) (lf 3359067))) (node (node (node (lf 112709673787531) (lf 14362476560) (lf 112709673787531) (lf 112709673787531)) (lf 1417261) (lf 14027432077) (lf 16443662547)) (node (node (lf 14161207443) (lf 12482723875) (lf 14161207443) (lf 14161207443)) (lf 92487031301390908245950482) (lf 14295916693) (lf 68727329366109)) (node (node (lf 102814874558611) (lf 16107044928) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297257) (lf 6376087631) (lf 3359023)) (node (lf 1466531) (lf 11953940565911115726914) (lf 130307900137643) (lf 3424615))) (node (node (node (lf 43433863536647) (lf 10201096216) (lf 43433863536647) (lf 43433863536647)) (lf 8707709976289488486540) (lf 114363102445710) (lf 112434676557187076642734132)) (node (node (lf 87421443301523) (lf 16107462768) (lf 87421443301523) (lf 87421443301523)) (lf 7852204085) (lf 1777753) (lf 1056831)) (node (node (lf 121508719730843) (lf 119860592590926) (lf 121508719730843) (lf 121508719730843)) (lf 12685107379) (lf 133056343859362) (lf 3359035)) (node (lf 56628003266567) (lf 127008023044231) (lf 132507057873101) (lf 3285391))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3482023) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100616656707719) (lf 7047028807) (lf 139104396091565)) (node (node (lf 87420906365063) (lf 126454038577176) (lf 87420906365063) (lf 87420906365063)) (lf 91277957943850287122169870) (lf 44535523123217) (lf 139104933028053)) (node (node (lf 118208171548823) (lf 100067235512366) (lf 118208171548823) (lf 118208171548823)) (lf 16443154611) (lf 12691792317210304249880) (lf 909375)) (node (node (lf 990895282651873420) (lf 133054732320846) (lf 990895282651873420) (lf 990895282651873420)) (lf 12550758555) (lf 958565) (lf 3522875))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (lf 12416524455) (lf 58829979639883) (lf 1974385)) (node (node (lf 1187857) (lf 10469769244) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 1080978823225868432) (lf 66528306077785)) (node (node (lf 101715094462613) (lf 12214599734) (lf 101715094462613) (lf 101715094462613)) (lf 101717107957927) (lf 12765570287405265141786) (lf 3293443)) (node (node (lf 2080612377) (lf 136354072559706) (lf 2080612377) (lf 2080612377)) (lf 103916399599773) (lf 66528037642343) (lf 3342667))) (node (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (lf 90068884478223274941366282) (lf 1679437) (lf 1085497268139327664)) (node (node (lf 936845489248239752) (lf 119857371365406) (lf 936845489248239752) (lf 936845489248239752)) (lf 1080961229026328744) (lf 1089988771796639890) (lf 2072819)) (node (node (lf 50029859676187) (lf 133053390143546) (lf 50029859676187) (lf 50029859676187)) (lf 31339772715033) (lf 68725987057693) (lf 3178789)) (node (node (lf 4362280977) (lf 133056611369066) (lf 4362280977) (lf 4362280977)) (lf 35738356228145) (lf 132506789159081) (lf 3539291))) (node (node (node (lf 112711552966797) (lf 131951059927056) (lf 112711552966797) (lf 112711552966797)) (lf 7315267629) (lf 44535523139599) (lf 16309182643)) (node (node (lf 86321931657363) (lf 13825761358) (lf 86321931657363) (lf 86321931657363)) (lf 133602810945683) (lf 9003002018649834406036) (lf 14020102025498287898684)) (node (node (lf 120407194820755) (lf 1753155) (lf 120407194820755) (lf 120407194820755)) (lf 1116994424628740264) (lf 70925010313297) (lf 3522863)) (node (lf 1417379) (lf 1630279) (lf 1941613) (lf 3342697)))) (node (node (node (node (lf 1204363) (lf 3424627) (lf 1204363) (lf 1204363)) (lf 127005338427527) (lf 14564270279) (lf 1135037413930401964)) (node (node (lf 113810124972175) (lf 136349643374616) (lf 113810124972175) (lf 113810124972175)) (lf 97318524510351) (lf 62128917192781) (lf 1135041812513849524)) (node (node (lf 100615985488019) (lf 113261375242286) (lf 100615985488019) (lf 100615985488019)) (lf 12685058197) (lf 136903762043081) (lf 8658067569)) (node (node (lf 2080595991) (lf 1753184) (lf 2080595991) (lf 2080595991)) (lf 35738222026797) (lf 108203214782563847118798886) (lf 3473729))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653513) (lf 99740291233316286277107722) (lf 62129722695761)) (node (node (lf 114908697059469) (lf 133051376877596) (lf 114908697059469) (lf 114908697059469)) (lf 62125695688721) (lf 12470404363979179180050) (lf 113643749955258445950812216)) (node (node (lf 101715094446217) (lf 133053121708086) (lf 101715094446217) (lf 101715094446217)) (lf 828762948696850582) (lf 120410684874907) (lf 3482023)) (node (node (lf 2080579601) (lf 15704342624) (lf 2080579601) (lf 2080579601)) (lf 139100905906333) (lf 66527500754985) (lf 3457359))) (node (node (node (lf 11476787339) (lf 10939924496) (lf 11476787339) (lf 11476787339)) (lf 102815948431499) (lf 7315529805) (lf 1990771)) (node (node (lf 3422773267) (lf 128653464518686) (lf 3422773267) (lf 3422773267)) (lf 63225610018867) (lf 6241820755) (lf 1990891)) (node (node (lf 50031738740763) (lf 13825065024) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023593) (lf 139103053652125) (lf 3309861)) (node (node (lf 1335331) (lf 136355548954736) (lf 1335331) (lf 1335331)) (lf 4362575921) (lf 1117024664621220008) (lf 3440993))) (node (node (node (lf 1171471) (lf 85772107743256) (lf 1171471) (lf 1171471)) (lf 15906218155) (lf 100949364644899552838074382) (lf 68727597867123)) (node (node (lf 810733705035423890) (lf 786467) (lf 810733705035423890) (lf 810733705035423890)) (lf 6863008549520194945170) (lf 118211661586583) (lf 16980484285)) (node (node (lf 120409073868947) (lf 15435874371) (lf 120409073868947) (lf 120409073868947)) (lf 33539064422427) (lf 1859683) (lf 3359031)) (node (lf 1482925) (lf 118211393167559) (lf 68726792478765) (lf 3457387)))) (node (node (node (node (lf 1543626759) (lf 3309941) (lf 1543626759) (lf 1543626759)) (lf 8486322021408760414342) (lf 15638077641) (lf 7584211023)) (node (node (lf 113811198697611) (lf 95667980976156) (lf 113811198697611) (lf 113811198697611)) (lf 96768768688294) (lf 114912858316945) (lf 8121147447)) (node (node (lf 118208171532423) (lf 128654538260526) (lf 118208171532423) (lf 118208171532423)) (lf 31339772796951) (lf 136903761928345) (lf 8658034785)) (node (node (lf 86441664369572064459407374) (lf 16107880560) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 68723570860085) (lf 128108608413863) (lf 3195205))) (node (node (node (lf 110512261177481) (lf 3506557) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034123400) (lf 120410282221707) (lf 111225898279995991998988336)) (node (node (lf 114908697043081) (lf 10940039198) (lf 114908697043081) (lf 114908697043081)) (lf 97318524526737) (lf 118211795902611) (lf 136905641107641)) (node (node (lf 828746454143238280) (lf 12482797626) (lf 828746454143238280) (lf 828746454143238280)) (lf 101167352037526) (lf 1810525) (lf 3162391)) (node (node (lf 6509813777) (lf 16912449632) (lf 6509813777) (lf 6509813777)) (lf 4362592303) (lf 108807751488355205353373736) (lf 3293523))) (node (node (node (lf 13624500363) (lf 9664200720) (lf 13624500363) (lf 13624500363)) (lf 129205167022219) (lf 15906480331) (lf 13651122103080490516530)) (node (node (lf 14161191059) (lf 138549069316126) (lf 14161191059) (lf 14161191059)) (lf 63225610002451) (lf 14564368595) (lf 1925307)) (node (node (lf 87421711769739) (lf 827456) (lf 87421711769739) (lf 87421711769739)) (lf 101717107974297) (lf 6510338139) (lf 3244331)) (node (lf 811043) (lf 614467) (lf 13355938164705535475754) (lf 3309923))) (node (node (node (lf 25840603750411) (lf 100065759117336) (lf 25840603750411) (lf 25840603750411)) (lf 12684992653) (lf 114363102478534) (lf 68727329415221)) (node (node (lf 30238650327059) (lf 15704342563) (lf 30238650327059) (lf 30238650327059)) (lf 4094074931) (lf 972895731106496662) (lf 1056887)) (node (node (lf 8043618171440365453450) (lf 16643981379) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 11584834534455803985946) (lf 106994141370980030466244642) (lf 3522871)) (node (lf 56628003282983) (lf 127008023109831) (lf 110016824868412175078228012) (lf 3244397)))) (node (node (node (node (lf 4765048839) (lf 3408249) (lf 4765048839) (lf 4765048839)) (lf 3825606697) (lf 8560262142083443769480) (lf 7449960495)) (node (node (lf 113811198828687) (lf 10469531676) (lf 113811198828687) (lf 113811198828687)) (lf 96218677297294) (lf 132505178579089) (lf 2039929)) (node (node (lf 7896026202252887867526) (lf 12214362166) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 93696104730989123407855654) (lf 51133398278171) (lf 8657838145)) (node (node (lf 10671571094) (lf 14630518874) (lf 10671571094) (lf 10671571094)) (lf 68723839311917) (lf 1044962122311188646) (lf 3342661))) (node (node (node (lf 1812062219) (lf 3408255) (lf 1812062219) (lf 1812062219)) (lf 32438747488267) (lf 129206509461643) (lf 132507057660081)) (node (node (lf 936828446616682632) (lf 10603724830) (lf 936828446616682632) (lf 936828446616682632)) (lf 132503030849681) (lf 133605092909203) (lf 136905573990584)) (node (node (lf 972878684850667656) (lf 12483035194) (lf 972878684850667656) (lf 972878684850667656)) (lf 31339772813337) (lf 68725718605909) (lf 3408159)) (node (node (lf 6509797401) (lf 133056342933606) (lf 6509797401) (lf 6509797401)) (lf 4228341791) (lf 136904835915977) (lf 3391835))) (node (node (node (lf 112710479093899) (lf 119856431841296) (lf 112710479093899) (lf 112710479093899)) (lf 3288703019) (lf 15906611405) (lf 134706483716307)) (node (node (lf 12013756563) (lf 12483584058) (lf 12013756563) (lf 12013756563)) (lf 102816619602099) (lf 14832836821) (lf 68727329366077)) (node (node (lf 120407060603027) (lf 16241279040) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297241) (lf 6376087583) (lf 3408175)) (node (lf 1859747) (lf 1679561) (lf 15772442827) (lf 3457383))) (node (node (node (lf 43433863667727) (lf 113259898847256) (lf 43433863667727) (lf 43433863667727)) (lf 1433647) (lf 113813011087502) (lf 139104933028083)) (node (node (lf 100615582834835) (lf 16241279011) (lf 100615582834835) (lf 100615582834835)) (lf 7852236853) (lf 66526963769429) (lf 974959)) (node (node (lf 121508719730837) (lf 13825212494) (lf 121508719730837) (lf 121508719730837)) (lf 12685107355) (lf 133056612294818) (lf 3391803)) (node (lf 88859811120682653817520134) (lf 963883583378350214) (lf 132507057873069) (lf 3375473))))) (node (node (node (node (node (lf 1138823) (lf 3539313) (lf 1138823) (lf 1138823)) (lf 127005875314855) (lf 5973352521) (lf 132507057627309)) (node (node (lf 96216999387271) (lf 128653061865496) (lf 96216999387271) (lf 96216999387271)) (lf 91277957943850287122137102) (lf 62128917192783) (lf 139104933028021)) (node (node (lf 100615582834823) (lf 102266258800686) (lf 100615582834823) (lf 100615582834823)) (lf 12685090997) (lf 12691900403601361141784) (lf 778303)) (node (node (lf 8117414155484147122316) (lf 136353267253326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 846779546229620890) (lf 1892455) (lf 3309885))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (lf 11342766217) (lf 50033081278475) (lf 62129856946281)) (node (node (lf 5435957263) (lf 126454307012636) (lf 5435957263) (lf 5435957263)) (lf 62125695688745) (lf 1728595) (lf 66528306077753)) (node (node (lf 119307280507029) (lf 126456051843126) (lf 119307280507029) (lf 119307280507029)) (lf 101717107957911) (lf 121510733439179) (lf 3326211)) (node (node (lf 2080612369) (lf 138553095848026) (lf 2080612369) (lf 2080612369)) (lf 139100906021037) (lf 62129454243913) (lf 3359055))) (node (node (node (lf 11476770955) (lf 83572547584016) (lf 11476770955) (lf 11476770955)) (lf 102816082665643) (lf 6241755211) (lf 132506990543024)) (node (node (lf 1204243) (lf 10603986974) (lf 1204243) (lf 1204243)) (lf 1080961228892078224) (lf 1089990970819895442) (lf 2072811)) (node (node (lf 50031738724379) (lf 136351925076026) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136297) (lf 121510733455517) (lf 3195173)) (node (node (lf 6509764625) (lf 136355146301546) (lf 6509764625) (lf 6509764625)) (lf 35738222010417) (lf 136904835670185) (lf 3318163))) (node (node (node (lf 918820095555379338) (lf 133050571571216) (lf 918820095555379338) (lf 918820095555379338)) (lf 7315365933) (lf 100949364644900102929465414) (lf 133605898215603)) (node (node (lf 117108257235091) (lf 1753123) (lf 117108257235091) (lf 117108257235091)) (lf 102816619585683) (lf 119311441748167) (lf 16980549869)) (node (node (lf 102815008776331) (lf 14630469699) (lf 102815008776331) (lf 102815008776331)) (lf 1116994424494424216) (lf 6510321745) (lf 3162419)) (node (lf 1482915) (lf 56630151028807) (lf 68727060930667) (lf 3359083)))) (node (node (node (node (lf 1335435) (lf 3506547) (lf 1335435) (lf 1335435)) (lf 127005875298439) (lf 15638012103) (lf 1135039063399170220)) (node (node (lf 113811198713999) (lf 138548666662936) (lf 113811198713999) (lf 113811198713999)) (lf 97318524477583) (lf 62128917192777) (lf 1135043461982617780)) (node (node (lf 118208171532435) (lf 14362722350) (lf 118208171532435) (lf 118208171532435)) (lf 16443220149) (lf 119311441666201) (lf 8658067553)) (node (node (lf 2080595983) (lf 1753189) (lf 2080595983) (lf 2080595983)) (lf 35738222026781) (lf 108203214782563847118569510) (lf 3522881))) (node (node (node (lf 84122371432583) (lf 3416479) (lf 84122371432583) (lf 84122371432583)) (lf 15637815465) (lf 120410416455883) (lf 62129722695729)) (node (node (lf 97316511015049) (lf 136349911810076) (lf 97316511015049) (lf 97316511015049)) (lf 62126769446957) (lf 12470512450370236071954) (lf 113643749955258445145505848)) (node (node (lf 119307280490633) (lf 136351656640566) (lf 119307280490633) (lf 119307280490633)) (lf 101167352135846) (lf 14698569883) (lf 3514795)) (node (node (lf 4362330137) (lf 16107044960) (lf 4362330137) (lf 4362330137)) (lf 1135011022429913260) (lf 66528037642313) (lf 3490127))) (node (node (node (lf 13624270987) (lf 95667175669776) (lf 13624270987) (lf 13624270987)) (lf 102816082649227) (lf 7315628109) (lf 64329148424243)) (node (node (lf 5570453523) (lf 131951999451166) (lf 5570453523) (lf 5570453523)) (lf 63225878454323) (lf 7852433491) (lf 1990875)) (node (node (lf 50031738707987) (lf 1753152) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023577) (lf 1135028616763703500) (lf 3326245)) (node (node (lf 319523) (lf 138554572243056) (lf 319523) (lf 319523)) (lf 4362543153) (lf 1925227) (lf 3490145))) (node (node (node (lf 25840603766799) (lf 86871619387416) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 114912858300615) (lf 66528306159701)) (node (node (lf 954862087250813074) (lf 1335392) (lf 954862087250813074) (lf 954862087250813074)) (lf 8929043885775664726162) (lf 118761685926086) (lf 16980353213)) (node (node (lf 120409073868939) (lf 15704342595) (lf 120409073868939) (lf 120409073868939)) (lf 32439015923739) (lf 63229100089443) (lf 3408183)) (node (lf 98967590600866) (lf 127007486189767) (lf 68727060930637) (lf 3506539)))) (node (node (node (node (lf 2617368583) (lf 3342709) (lf 2617368583) (lf 2617368583)) (lf 8486322024707295297670) (lf 14027399305) (lf 7584210991)) (node (node (lf 96217938911367) (lf 100066027552796) (lf 96217938911367) (lf 96217938911367)) (lf 792729753094504590) (lf 132505178595529) (lf 7986896999)) (node (node (lf 118209782210711) (lf 131953073193006) (lf 118209782210711) (lf 118209782210711)) (lf 65424767508531) (lf 1117012018828214424) (lf 8658034753)) (node (node (lf 87421577519247) (lf 16242098290) (lf 87421577519247) (lf 87421577519247)) (lf 68723570860077) (lf 127008828350631) (lf 3227973))) (node (node (node (lf 900812294115631238) (lf 3539325) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400875) (lf 129206375243915) (lf 111225898279995991730552880)) (node (node (lf 114910844559501) (lf 95668115193886) (lf 114910844559501) (lf 114910844559501)) (lf 132503030849709) (lf 133604958691475) (lf 136904835801273)) (node (node (lf 972861642219094152) (lf 113262180548666) (lf 972861642219094152) (lf 972861642219094152)) (lf 100617260679318) (lf 53332555817045) (lf 3277079)) (node (node (lf 6510092319) (lf 15704342629) (lf 6510092319) (lf 6510092319)) (lf 4362592287) (lf 136905372803303) (lf 3211609))) (node (node (node (lf 7453250302387237781643) (lf 9664225296) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8633913990596238000266) (lf 14832771277) (lf 13651122102529593851954)) (node (node (lf 10403111059) (lf 11678277678) (lf 10403111059) (lf 10403111059)) (lf 63225878437907) (lf 14832804051) (lf 1794235)) (node (node (lf 102815008792731) (lf 15435874368) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297269) (lf 6510338127) (lf 3309867)) (node (lf 1368227) (lf 680003) (lf 13355938164705535279146) (lf 3359079))) (node (node (node (lf 25840603750407) (lf 102264782405656) (lf 25840603750407) (lf 25840603750407)) (lf 15906349229) (lf 936862535504150670) (lf 68727597867093)) (node (node (lf 30238650327047) (lf 15704809578) (lf 30238650327047) (lf 30238650327047)) (lf 7852171315) (lf 118761685827734) (lf 1056879)) (node (node (lf 8043618172539877081226) (lf 16912449603) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 11584834533905444192282) (lf 133606435250403) (lf 3211577)) (node (lf 30239724199943) (lf 118211393151111) (lf 110016824881924623227781164) (lf 3309933)))) (node (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (lf 7046832169) (lf 1663051) (lf 7449927759)) (node (node (lf 7600770206283894702214) (lf 113260167282716) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1450033) (lf 132505178546321) (lf 66528440393833)) (node (node (lf 7896026205551422750854) (lf 113261912113206) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 93696104730989123407855638) (lf 12765570287955625001034) (lf 3162371)) (node (node (lf 10671571086) (lf 126458467762266) (lf 10671571086) (lf 10671571086)) (lf 68723839311901) (lf 127558852591782) (lf 3342663))) (node (node (node (lf 5033287691) (lf 3441023) (lf 5033287691) (lf 5033287691)) (lf 58827831894059) (lf 981897982156300426) (lf 132506789224625)) (node (node (lf 7674638247921714299016) (lf 10603749406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833297) (lf 133605361344659) (lf 1121530463204868280)) (node (node (lf 972878684850651272) (lf 126456320278586) (lf 972878684850651272) (lf 972878684850651272)) (lf 35737953558569) (lf 68725718605853) (lf 3473695)) (node (node (lf 4362313745) (lf 136354877866086) (lf 4362313745) (lf 4362313745)) (lf 4228309039) (lf 136904835915945) (lf 3440987))) (node (node (node (lf 95118293082253) (lf 9664462864) (lf 95118293082253) (lf 95118293082253)) (lf 4094009387) (lf 15906480269) (lf 134706483585203)) (node (node (lf 14161240211) (lf 524323) (lf 14161240211) (lf 14161240211)) (lf 100617462112403) (lf 16443449557) (lf 14020102025498824900700)) (node (node (lf 102814874558603) (lf 16643981376) (lf 102814874558603) (lf 102814874558603)) (lf 136901614280857) (lf 6375989279) (lf 3440943)) (node (lf 434217) (lf 1745097) (lf 15772442795) (lf 3506535))) (node (node (node (lf 87420906365067) (lf 14362542104) (lf 87420906365067) (lf 87420906365067)) (lf 26941189349415) (lf 1712209) (lf 136905641320661)) (node (node (lf 118207768879251) (lf 16241680498) (lf 118207768879251) (lf 118207768879251)) (lf 12416622771) (lf 66526963769417) (lf 974943)) (node (node (lf 846763051944411276) (lf 126457662455886) (lf 846763051944411276) (lf 846763051944411276)) (lf 102816351084699) (lf 827491) (lf 3440955)) (node (lf 100617059377319) (lf 1035941177416278150) (lf 139104127639757) (lf 3408241))))) (node (node (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 7047159881) (lf 1135039063399416012)) (node (node (lf 113809185431687) (lf 131951596797976) (lf 113809185431687) (lf 113809185431687)) (lf 91277957943849737030778894) (lf 53331750412305) (lf 136905641074869)) (node (node (lf 118207768879239) (lf 11677466670) (lf 118207768879239) (lf 118207768879239)) (lf 12416622741) (lf 136903762043093) (lf 14093888997944969642046)) (node (node (lf 990895282651824268) (lf 138552290541646) (lf 990895282651824268) (lf 990895282651824268)) (lf 1548349) (lf 65427989127239) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (lf 15637749927) (lf 99739700883462732043010058) (lf 62129856946257)) (node (node (lf 79724190736521) (lf 128653330300956) (lf 79724190736521) (lf 79724190736521)) (lf 35737416622097) (lf 63228026200147) (lf 113643749955258445950943320)) (node (node (lf 101715094462601) (lf 128655075131446) (lf 101715094462601) (lf 101715094462601)) (lf 101717107859607) (lf 14832853203) (lf 3350935)) (node (node (lf 4362330141) (lf 827488) (lf 4362330141) (lf 4362330141)) (lf 139100906021021) (lf 62129454243881) (lf 3408207))) (node (node (node (lf 13624254603) (lf 85771570872336) (lf 13624254603) (lf 13624254603)) (lf 96218878664843) (lf 7315497035) (lf 132506722107568)) (node (node (lf 1812127763) (lf 10604027934) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 1089990970954113170) (lf 2072795)) (node (node (lf 32437673615379) (lf 138550948364346) (lf 32437673615379) (lf 32437673615379)) (lf 66524279136281) (lf 121510733389981) (lf 3227941)) (node (node (lf 6510092313) (lf 138554169589866) (lf 6510092313) (lf 6510092313)) (lf 4362575929) (lf 1080992019110232232) (lf 3375457))) (node (node (node (lf 918828891648401546) (lf 136349106503696) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879686315) (lf 100949364644900102929465358) (lf 1099011914909499570)) (node (node (lf 99516339658901) (lf 1753251) (lf 99516339658901) (lf 99516339658901)) (lf 133603213631667) (lf 119311441748119) (lf 16980549853)) (node (node (lf 120407194820747) (lf 786499) (lf 120407194820747) (lf 120407194820747)) (lf 1531963) (lf 6510288977) (lf 3309875)) (node (lf 1417385) (lf 56630151012359) (lf 62129722712141) (lf 3391851)))) (node (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (lf 6715398561535624495238) (lf 13490512009) (lf 7584211051)) (node (node (lf 96217938911371) (lf 86871887822876) (lf 96217938911371) (lf 96217938911371)) (lf 96218744414351) (lf 62128917192721) (lf 8121147507)) (node (node (lf 118209782145171) (lf 11677728814) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 136903762043033) (lf 8658067521)) (node (node (lf 2080563215) (lf 15436791910) (lf 2080563215) (lf 2080563215)) (lf 68723839311931) (lf 108203214782563297027211302) (lf 3547567))) (node (node (node (lf 92919001391241) (lf 3441021) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 129206509478091) (lf 111225898279995991999184976)) (node (node (lf 114908697059465) (lf 138548935098396) (lf 114908697059465) (lf 114908697059465)) (lf 62126769446953) (lf 120410953392339) (lf 136905641238745)) (node (node (lf 119309428007061) (lf 138550679928886) (lf 119309428007061) (lf 119309428007061)) (lf 101167352135830) (lf 14698504347) (lf 3547567)) (node (node (lf 6509813785) (lf 16241279072) (lf 6509813785) (lf 6509813785)) (lf 4362592315) (lf 66528037642281) (lf 3539279))) (node (node (node (lf 11476885643) (lf 100065222246416) (lf 11476885643) (lf 11476885643)) (lf 129205167055019) (lf 14027432139) (lf 13651122103080490647634)) (node (node (lf 10134659219) (lf 133051511095326) (lf 10134659219) (lf 10134659219)) (lf 32439284424723) (lf 7852466261) (lf 1990843)) (node (node (lf 50031738707979) (lf 14630469696) (lf 50031738707979) (lf 50031738707979)) (lf 94298575369917379513745432) (lf 1135028616763703452) (lf 3309863)) (node (node (lf 352291) (lf 136355683172466) (lf 352291) (lf 352291)) (lf 96718788228421268288241712) (lf 59930565173323) (lf 3514795))) (node (node (node (lf 43432789811215) (lf 10939990040) (lf 43432789811215) (lf 43432789811215)) (lf 11879686285) (lf 114912858267791) (lf 66528306159669)) (node (node (lf 954862087519248530) (lf 15435874339) (lf 954862087519248530) (lf 954862087519248530)) (lf 8929061900174174208146) (lf 972895731106496662) (lf 139104664395965)) (node (node (lf 8043618172539944263826) (lf 16107044931) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 11584834534455804051498) (lf 106993846205060452603936802) (lf 3424567)) (node (lf 1368103) (lf 127008023060679) (lf 68727060930605) (lf 3539307)))) (node (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (lf 3825541159) (lf 15638143177) (lf 7449960551)) (node (node (lf 113810124955783) (lf 102265050841116) (lf 113810124955783) (lf 113810124955783)) (lf 96768768688270) (lf 114912858284177) (lf 7986896951)) (node (node (lf 118209782145159) (lf 102266795671606) (lf 118209782145159) (lf 118209782145159)) (lf 65424767508519) (lf 1794139) (lf 8657969249)) (node (node (lf 87421510402190) (lf 16644751480) (lf 87421510402190) (lf 87421510402190)) (lf 68723570860061) (lf 127558852821190) (lf 3260741))) (node (node (node (lf 900812294652502150) (lf 3359103) (lf 900812294652502150) (lf 900812294652502150)) (lf 32438747504683) (lf 129207314800843) (lf 132507057856721)) (node (node (lf 114910844559497) (lf 100066161770526) (lf 114910844559497) (lf 114910844559497)) (lf 97318524493969) (lf 133605361377491) (lf 136905574121688)) (node (node (lf 972878684850667668) (lf 14362820666) (lf 972878684850667668) (lf 972878684850667668)) (lf 1515577) (lf 68725987057755) (lf 3293463)) (node (node (lf 1946361873) (lf 128658296356966) (lf 1946361873) (lf 1946361873)) (lf 4228341815) (lf 132506789404873) (lf 3342681))) (node (node (node (lf 86321394720907) (lf 113259361976336) (lf 86321394720907) (lf 86321394720907)) (lf 8633913991695749628042) (lf 15906513101) (lf 16443662563)) (node (node (lf 12013723795) (lf 12215148598) (lf 12013723795) (lf 12013723795)) (lf 92484965266054652776169490) (lf 16443416787) (lf 2072701)) (node (node (lf 120407194837147) (lf 15704342592) (lf 120407194837147) (lf 120407194837147)) (lf 101717107875993) (lf 6510338079) (lf 3326251)) (node (lf 1400995) (lf 811075) (lf 13355938164155175485482) (lf 3408231))) (node (node (node (lf 43432789794823) (lf 10201071640) (lf 43432789794823) (lf 43432789794823)) (lf 15906218125) (lf 114363102478478) (lf 68727597867061)) (node (node (lf 10256524826167014998022) (lf 16107044899) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 4094107701) (lf 118211594469526) (lf 1056863)) (node (node (lf 1286173) (lf 14362984526) (lf 1286173) (lf 1286173)) (lf 103916399648939) (lf 128658297348258) (lf 3277113)) (node (lf 56628540203047) (lf 127007486173319) (lf 139104396091627) (lf 3342701)))) (node (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (lf 7046897705) (lf 50033081294923) (lf 7449927727)) (node (node (lf 7600842263877932630150) (lf 14362574876) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 35737416622125) (lf 1080978823360118984) (lf 66528440393817)) (node (node (lf 1253401) (lf 14362787894) (lf 1253401) (lf 1253401)) (lf 93696104730989123407757334) (lf 12765570287955625000986) (lf 3187075)) (node (node (lf 10671538318) (lf 128657491050586) (lf 10671538318) (lf 10671538318)) (lf 95509714830349899516968988) (lf 127008761233574) (lf 3162443))) (node (node (node (lf 5033517067) (lf 3473791) (lf 5033517067) (lf 5033517067)) (lf 58827831861259) (lf 1053962173263995018) (lf 132506990739664)) (node (node (lf 936845489248256140) (lf 113260301500446) (lf 936845489248256140) (lf 936845489248256140)) (lf 132503030800529) (lf 1089990970954121427) (lf 136904768684216)) (node (node (lf 1269787) (lf 128655343566906) (lf 1269787) (lf 1269787)) (lf 35737953558553) (lf 68725987057749) (lf 3490079)) (node (node (lf 6509797393) (lf 138553901154406) (lf 6509797393) (lf 6509797393)) (lf 4228309023) (lf 136905372803273) (lf 3473755))) (node (node (node (lf 112710479126669) (lf 126453501706256) (lf 112710479126669) (lf 112710479126669)) (lf 7315234859) (lf 8707854109071898132620) (lf 16309313747)) (node (node (lf 14161436819) (lf 1335360) (lf 14161436819) (lf 14161436819)) (lf 133602945179827) (lf 16443482325) (lf 14020102025498824900668)) (node (node (lf 120407060603019) (lf 16912449600) (lf 120407060603019) (lf 120407060603019)) (lf 136901614182553) (lf 53332690018385) (lf 3457327)) (node (lf 10773348927599370633250) (lf 1745101) (lf 15772246187) (lf 3539303))) (node (node (node (lf 96216999387275) (lf 119856968712216) (lf 96216999387275) (lf 96216999387275)) (lf 25841409253391) (lf 53331750412361) (lf 136905641320629)) (node (node (lf 87421443301511) (lf 16644333688) (lf 87421443301511) (lf 87421443301511)) (lf 12685058227) (lf 66526963769369) (lf 974911)) (node (node (lf 990878240020267148) (lf 128656685744206) (lf 990878240020267148) (lf 990878240020267148)) (lf 12550824107) (lf 860261) (lf 3473723)) (node (lf 96218610196615) (lf 1035945575462789254) (lf 130307900154029) (lf 3441009))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243a4e9c4b709d9 0x241a4eac85d0556 0x214a4ebc2ab0562 0x275e4eb884d0552) (w 0x1214309855508c9 0x1844309897c93b3 0xf441eb858893b7 0x7340e9858a93bb)) (q (w 0x278620883e093bf 0x278e23d840908ed 0x16224f2c3e309d9 0x185448849e78d22) (w 0x187c48a49119372 0xa0a488c9110c22 0x20e43ea49e980da 0x27b60da88cc93d7))) (q (q (w 0x20e439c49ef935a 0x27c60da88c88e73 0x26c23aec81f0eb9 0x220a4f9c9a90b46) (w 0x6d446849f589fe 0x26b427f888693ef 0x124c23b49f99396 0x20824fec08d13f7)) (q (w 0x20863ed86a90e56 0x26a23c6c72f0f19 0x20724fac9bd13ea 0x207c3ff49ff903e) (w 0x1aa431a87ff903a 0x280e28683e09403 0x240a3acc8390eb1 0x1a9a502c3b30762)))) (q (q (q (w 0x220a503c5a30d22 0x20dc3834a09838e 0x20e440c4a0b8e62 0x283e41c87c6941b) (w 0x2062508c839106d 0x168c503858913d6 0x1de2509c6910c22 0x40c0cf47799072)) (q (w 0x23342478848942b 0x286639587da942f 0x284440c4a1b8b1e 0x281c30887071423) (w 0x28343b54a1d8d22 0x287e0da88c0941b 0x2212410c8210b15 0xcdc1974a21838e))) (q (q (w 0x289611385ca9447 0x2782513c01f08f1 0x28ae23c8a29889e 0x20dc516c8390ff5) (w 0x28c60e48860945f 0x28ce249849707c1 0x1d0251ac43107c1 0x205c3f947418e5e)) (q (w 0x17ce1ec85f30f2a 0xa0251bc24f0535 0x1d643fd4a3983ee 0x210642087069477) (w 0x241a51ec0ff033d 0xefc45d4a3f8772 0x41c27a4a419232 0xebc1d889169487))))) (q (q (q (q (w 0x291e348898e948b 0x292630786171371 0x265a525c5531311 0x292c4c54a47948e) (w 0x265c349891e9497 0x28ae515847a949b 0x293e34886931249 0x293c49686991379)) (q (w 0x154c2ab88c2949f 0x266c2ad88c494a3 0x8f41414a5194a2 0x295645a88b914a7) (w 0x6d452bc1b110b9 0xecc1d7890494b3 0x1d0c412876494b7 0x6823b2c1df05b2))) (q (q (w 0xd0418d4a5d822a 0x10342c985c894bf 0x1244218847294c3 0x29961c783ce94c7) (w 0x1902346c3090d19 0x18c2533c64708ae 0x13d2534c2a50b5e 0x1f52535c4090822)) (q (w 0x12441f047d5945a 0x29be20483fd14db 0x18fa538c2fd05d5 0x134c5144a738bee) (w 0x29de104859894eb 0x241c48c89550b6a 0x1afa53cc95d12b2 0x40c0cd4a7b8a1e)))) (q (q (q (w 0x29fe45a890d14fb 0x66c0808103123d 0x2a0e04d819c9503 0x23c542c8e70021) (w 0x240c04d891c950f 0x235c04780109513 0x1f3c3e64a8b9206 0x1eae40187aa8f9b)) (q (w 0x1c6c45d4a8d907e 0x1c6c4404a8f918a 0x1f3c3d64a9190ee 0x1dba3b0c7610f5b) (w 0xedc45c4a938e52 0x2a5e41c87b8952b 0x1cb43c04a998f8e 0x2a6e416877a8f03))) (q (q (w 0x24ea3c0c7810f81 0x26ca54ec9310e36 0x1c6c4a74a9f8e1e 0x23a40084aa19336) (w 0x2a8e54b882891d3 0x42480c9010021 0x23b40084aa591be 0x236e46d8010954f)) (q (w 0x1e6a554c15102a6 0x2aae3a683d90e4e 0x1c1a556c3f308e5 0x1424501483d907a) (w 0x23a404889789407 0x2ac6395875e955f 0x2ace553809112f5 0x239c4bb80910021)))))) (q (q (q (q (q (w 0x2ade2aa898a956b 0x3e40818ab5956a 0xc7a55cc19d0336 0x26c4864abb866e) (w 0x2c0b74abd92ee 0x59c008416f82e2 0x20e43b5417182c6 0x18d439788048ed7)) (q (w 0xebc1dd88ba957f 0x2b0e46b80109583 0x1c1c3af8803107d 0x1d8a562c2850ebf) (w 0xd044cb4ac78e5e 0xcd2564c94d123e 0x20b44154acb8412 0x1cb6396873e959b))) (q (q (w 0x26c239fc50f0d75 0x2b3e49189510682 0x77c3ba88270e89 0x2b4e04d81a095a3) (w 0xa5a56ac0910339 0x239c0f64ad78136 0x2b663c883d891cf 0x2b6e45b869311a1)) (q (w 0x1c9e0ef87270e99 0x1d3612680930535 0x22da56ec0490535 0x23c0ce4adf8762) (w 0xef40b2890715c3 0x2b8e4988919154a 0x584572c0f90335 0x2b8e4988ae315cf)))) (q (q (q (w 0x2a92574c67b0d75 0x13c2575c93115ce 0x2445524aed8972 0x7540ec833495df) (w 0x5940b088e895e3 0x93c1494af382d2 0x59404781a095eb 0x2bbe577894a95ef)) (q (w 0x26c57cc3bd120d 0x2a2257dc94b1232 0x2a2657d83b30762 0x58455283b11585) (w 0x1a3c4ad4afb82ca 0x1a4c4ae4afd92ba 0x1a4c4d84aff9232 0x2a6c3b64b019246))) (q (q (w 0x2c1619083711607 0x1e92583c1630335 0x2c2e3e38b099072 0x1ada3ddc82d0f75) (w 0x16d44c7467b8cf6 0x1c244d84b0d9326 0x1c5c4d84b0f8e1a 0x1c4c4ae4b118e22)) (q (w 0x1c544d84b1392a2 0x1dba38acb130e36 0x5ec077475d8eba 0x24120bdc30b09c2) (w 0x22e2270c8b50776 0x138627083c10772 0x16723b7c81f0f51 0x82414d47a98412))))) (q (q (q (q (w 0x232430e88be9627 0x22fc30c88ca962b 0xe3c1c688ae962f 0x22e43a680109633) (w 0x241c310894a8e9b 0x22ec1d988b49637 0xed41e08906963b 0x168c2c64b1d963a)) (q (w 0x2c8646a8010963f 0x42578caf10021 0x155c46048e391c6 0x155c4644b239316) (w 0x15b44654b259352 0x26aa594c8cf164f 0x2ca42ab89af0ada 0x23b42ab88b29657))) (q (q (w 0x2cb62a3817e91db 0x2cbe049824d052d 0x10bc12485ff0bc1 0x152c1d581848bff) (w 0x2cc625984f0830b 0x7541084b338a12 0x190420985c88423 0x18444e04b358c8a)) (q (w 0x1a544ca4b378c2e 0x26b438989ca9673 0xb941974b119622 0x191a59ec0fb1677) (w 0x200259fc411082e 0x186c48a4b418e56 0x183c4894b439382 0x266a489cb430c2a)))) (q (q (q (w 0x2d0e45189b30a7a 0x128a306c4570c19 0x1f925a2c3dd07be 0x2d1e40c87e59072) (w 0xdca5a4c3f708f1 0x18c25a5c397047a 0x207c4054b4d9476 0x11402580b8969f)) (q (w 0x201e41c8806808b 0x191c32084570c15 0x2d4611482c09073 0x66a5a9c0970021) (w 0x7244a74b55821a 0x1f944144b5790b6 0x2d6e40387fa96b3 0x2d76404882d0ed9))) (q (q (w 0x106a5afc1510335 0x20643564b61845e 0x1b84394882e96c7 0x4340084729903a) (w 0x2b3440d481d8226 0x2c1e0868b0696cb 0x8f4143875d0635 0x2d9e382870105a2)) (q (w 0x2da64bd85591335 0x1d0c5b5c8250e39 0x21725b6c1df0006 0x22c4284b6f834a) (w 0x255a5b8c9351172 0x23425b9c8610392 0x20b44044b758cd6 0x2de6403881896ef))))))) (q (q (q (q (q (q (w 0x2d7418e4b7b8ca2 0x19125bec7050ca2 0x72448c4b7f853a 0x2e0e11e82869703) (w 0x58c5c2c10b0335 0x202441687d6970f 0x2dd65ba88d29013 0x216455c81c510f9)) (q (w 0x25c54281630116 0xb1c1954ab98122 0xa5c5c1ef1713 0xffa38ec71f0e3a) (w 0x55c0ce471f8812 0x1ff656687fc971b 0x194a5c7c02708f1 0x58c5534b918cd6))) (q (q (w 0xc7c50686ac9727 0x11ec38f8476941b 0x2e5613382548e3f 0x1dec5cbc82d0eb5) (w 0xcfc1a0888a8ef7 0x252c0e0889c9733 0x248c2aa891c9737 0x154c2aa8978973b)) (q (w 0x12645b7497996d2 0x68c4404b69935a 0x2e8624a83e0973f 0x2e8e38282d106e9) (w 0x1e0a5d2c1f7050d 0x44c0cf472f8e5e 0x15e60ed85788f07 0x67a5d3c7791051)))) (q (q (q (w 0x1cac3b84ba9812e 0x2eb621b847a9757 0x2adc525843712ed 0x123c1558634975f) (w 0x1e925d8c7010dee 0x1cac3c547a5945a 0x15542ab88be8e57 0x25ec2ae88c48f17)) (q (w 0x294421b855d8f16 0x1cae39588008f17 0x2202400cb030635 0x22ea516c86d0aae) (w 0x155c45b4b038682 0xb4432a4bb39246 0x2ede55b8976976b 0x243c4ea8b4d0505))) (q (q (w 0x2d3638287010dee 0x2e9638287011749 0x1a22476c8ed0021 0x68c4514bb989ba) (w 0x280c07e84ee9777 0x2ef62d0841a89df 0x2efe44781bf1091 0x77c3d888250e85)) (q (w 0x2f060d5885c8f63 0x155c45a4bc3918a 0x155c4654bc5921e 0x200c3f54bc79356) (w 0xa5a5e5c77f1793 0xa5a5e6c26904da 0x2eac3ed4bcf8442 0x2eae16883708fb7))))) (q (q (q (q (w 0xdca5e8c23d0ba9 0x1f9a5e9c5d51796 0x2f5e3b68bd5905a 0x2f66553855511c5) (w 0x2f2e1b98bcb0ba5 0x202e405881f0fd1 0xdba5edc64f0ba2 0x28ec1414bdd8e5e)) (q (w 0x1f9e5cb87e69477 0x235c5ce809116a5 0x2acc2a98aae91af 0x2abe4bc8461012e) (w 0x58449c85531275 0x178c31f4b5382c6 0x2e7609f819a972f 0x2c823cfc8250f3d))) (q (q (w 0x28f25efc0970136 0xa9c4314be1812e 0x1b8a48ac9d7122a 0xd1c4ae4be38bca) (w 0x5c60b8819a97cb 0x1f625f3c5e50c65 0x4540cd481f903e 0x844111832e97d3)) (q (w 0x2fb61f9847a97d7 0x2fbe4a7855312a1 0x13da5f8c3971131 0xf825f9c0250052) (w 0x29ac2788bf589b6 0x26c23b4bf788aa 0x2fee1f5847297f3 0x2bbe4a5809715dd)))) (q (q (q (w 0x2ff6012802909e9 0xff45ffc40b09e1 0x300e0b181a09803 0x172253aca7509e9) (w 0x301631f8645045a 0x13da603c4f71299 0x2de43554c0987ea 0x178c5bf4c0b8c9e)) (q (w 0x3036163833496ff 0x67a607c1e706c9 0x155c25c88bb15de 0x25344a884f70aaa) (w 0x13541f04c1197de 0x1afc184868a9827 0x36c0cd4c158d6e 0x1c045e54c17866a))) (q (q (w 0x8c0cf4bcb8e0a 0x22ec1fa81709833 0x154c4a788df0aae 0x30444a885551296) (w 0x59c56a4171929a 0x155c45d88df103a 0x5c44a885551296 0x237e0b3819c82e3)) (q (w 0x171a608c6690d6d 0x306e35b86bb045e 0x11ec60ec0510339 0x308611686be983f) (w 0x2fba611c2510535 0x11ea0b8c94d02e2 0x2afc3b14bef8136 0x2afe11182108ec7)))))) (q (q (q (q (q (w 0x36c5f5cbeb0669 0x309e085819b184b 0x1b8a437c86f0021 0x1e42398c7311052) (w 0x1e461ec800316d6 0x2dae16482cf16d9 0x6720f0c1e10021 0x8f45e54c2980fa)) (q (w 0x30b617383349857 0x67a5d1c77b1745 0x2aac0ef4c2f81aa 0xce01983e09557) (w 0x30c6386871b12bd 0x153e2a783df0aa1 0x290a2a8c091033d 0x8bc35d4a439406))) (q (q (w 0x2ffc27b4c338d6e 0x30d62ca857897ff 0x1aaa61bc2dd065d 0x19ac508c7071422) (w 0x1eec41d4c398d1e 0x30f6383851d1877 0x30fe2a9870d0a6e 0x107e20f84250f21)) (q (w 0x109620984090b39 0x182a3c8c1c71245 0xdb432a4c4188b6 0x1cc43dc4c438bae) (w 0x13a427147318a3a 0x2c2c2b447b989d6 0x2c2e309848508ce 0x311630785e50ba1)))) (q (q (q (w 0x191a623c5b50c8d 0x1482624c29d0b42 0x3102625c4230286 0x3106323863f04e2) (w 0x1fae3f588030f7d 0x108c401c5d70a3a 0x190430283e0989b 0x6944354c4f967e)) (q (w 0xfcc27b4c51908a 0x315629b852098a7 0x11da5e7cbcf0535 0x203262bc0510092) (w 0x31663e0864f0f9e 0x67a62dc08b08f1 0x12343174c5d8116 0x1f40cb4c5f8b4a))) (q (q (w 0x318602b8054832f 0x1c1a631c2210421 0xd5c1994c659076 0x20b441d4c678406) (w 0x1b74415c7071056 0x1e6e3cd83d8905b 0x1b7a41dc02d0265 0x4540cf4c699052)) (q (w 0x31b631b86b698d7 0x20de41b8a0f0ad1 0x283e31787d50b11 0xdd4637c72f1085) (w 0x1ffc3174c718e0e 0x1dca3ffc5a3140e 0xc7442187738f1e 0x9c278478f8e0e))))) (q (q (q (q (w 0x8c2394c7389da 0x7c23d4c7588ee 0x31e660483f518ef 0x11ea63dc39706e1) (w 0x1dcc1904c7d804e 0x31cc1fe84ec98ff 0xf8c27c84ec9903 0x11cc63a83fe9907)) (q (w 0xa40138332990b 0x32261ac86be990f 0x842645c4850c65 0x3236196832f004a) (w 0x1c1a647c4f90ad1 0x168c4f34a2f945e 0x3246114833293cf 0x16f42cc82230d7d))) (q (q (w 0x325610285989927 0x1b723cac79507b1 0xfea64bc62f0ffa 0x32662cb85990052) (w 0x28962cb8a250b3d 0x21c264dc5b50d6d 0x52c1ba4c9d8376 0x328601680ba993f)) (q (w 0x1482651c2270b8d 0x42428a4ca58296 0xf62653c4ed09ee 0x30641fe47998f32) (w 0x17ce13185f29833 0x4241bc8370e0d 0x20740cf81510106 0x22d4449884d02a6)))) (q (q (q (w 0x6d40e081c914fe 0x1f3c3e0481d91aa 0x1f3e63787068f83 0x138a45ac5a10b11) (w 0x1f3c1b848d581d2 0x1dbe3b787d88f9f 0x1f663838c3b0a3d 0x1b8253fc3f309d9)) (q (w 0x16d431f4c3b974e 0x32a6024819e98df 0x2a343834cab8336 0x15de0ed8576951b) (w 0x83a177c1d905dd 0x75410a420f83aa 0x15ee0ed857a842b 0x952176c1d905d9))) (q (q (w 0x754109425583ae 0xbae0ec82ea8427 0x29c212bc1d704ad 0x2abc5284a7183b2) (w 0x2f7e0488bde955f 0x90a5cac1d71729 0x1c445034243839e 0x10ae1e9842a940f)) (q (w 0x109a214c3d30851 0x15fc2d8442787a6 0x16ce2bf85b28b63 0xb6233cc5830cf1) (w 0x74416b42d983a2 0x17d62c085f485af 0x12aa2f8c5810be1 0xf5425644ab87aa)))))))) (q (q (q (q (q (q (q (w 0x9060e78240895b 0xfa20fdc1cd03f5 0x74c2b843e987a2 0x15be0e9856e8ae3) (w 0x2c8a2b9c1d30ae5 0x2ad45914abd957a 0x2cce07e8b32956b 0x2eca031c0630309)) (q (w 0x23c611418591ae 0x308e0828c6691af 0x29a262ac55318a9 0xebc5324a698e22) (w 0x284e3888a1294cb 0x1d9252fc3b114bd 0x1a5c5be476583a2 0x2c2e38b8b0a96fb))) (q (q (w 0x2902270c4e114a9 0x22cc3a64a5595c6 0x2b8e1db8b048e9b 0x107a582c69716cd) (w 0x1844507441f87a6 0x1c8e3918002941f 0xa392c7250005 0x1d0c0ef40038e42)) (q (w 0x1d0e3a281de8e43 0x77a3a2c74703bd 0x1d2c0ef47478e92 0x1d263c983d883bf) (w 0x1c1a1ecc79707b1 0x20fc383474b9086 0x1e4e41287d08e0f 0x1d42399c8250e65)))) (q (q (q (w 0x209c3a14751904a 0x1d2641387488e87 0x1d123cbc8171021 0x205c3ca4745902e) (w 0xe3fc80028f2b 0xf623a3c7f90e8d 0x1f1439b43d98ff2 0x1ece3e287b28e6f)) (q (w 0x1e62391c7c50e45 0x1e1c3ab47998f8a 0x1da63c387688eaf 0x42392c7870e49) (w 0x79400841d583aa 0x76e0ed801083cb 0x420e5c1cb0021 0x76400841d783ae))) (q (q (w 0x78e0f1801083b3 0x423c3c8e10021 0x23c400847c59166 0x1fe647e80108fa3) (w 0x42408c8f90021 0x23fc00848179122 0x209e47a8010904b 0x7b2008c84b0021)) (q (w 0x340f640098012 0x3e00781ec801b 0x15ba0f6c3d70ae1 0xf5c2b9456f87ae) (w 0x7b62be81ec8ae3 0x15c22b7c57d0add 0x89c53045718afa 0x15f655b8abc8ae7))))) (q (q (q (q (w 0x299241fc61514d1 0x1a4c52f48438e1e 0x22461dc8b4a9097 0x67a459c5551615) (w 0xf8c23948e18042 0x23d63dd87a691e3 0x9c40f385c90c8d 0x51463d48f98c16)) (q (w 0x23fe1928a7091fb 0x297e006800903b1 0x2aaa202c4051555 0xcd2530c5a90b56) (w 0x3645f54a65957e 0x282c3c44a69800e 0x2af65178632956f 0x672585c6011809))) (q (q (w 0x14845a5c06b027e 0x11cc026843e96cf 0x9c43054c6788f2 0x1c9a305c63f0c8e) (w 0x2a8c290439b8736 0x32b633e8c9a98f7 0x312a657c04102fd 0x245904c4b8a7a)) (q (w 0x5ca658c00d001e 0x42c1974cb3800e 0x16d46204cb585d2 0x2af62f28abc996f) (w 0x13da65cc2210659 0x12a420f4cbb87f2 0x32fe56687d6997b 0x1b82660caa30a3d)))) (q (q (q (w 0x108c3984cc39052 0x1f043ee4cc58bca 0x1b8c2f18644998f 0xffc23c4cc9853a) (w 0x10fc665c04d000a 0x193428f4ccd990a 0x1b8247ec6e111fa 0x42c5904ccf8c9a)) (q (w 0x840ea4cd18222 0xe7439486aa99a7 0x1ca6347866b0a7a 0x1fd23f0c7990fc1) (w 0x1e6613285f10f32 0x311266ac083033d 0x19ac2b68a07168e 0x335e088819e968f))) (q (q (w 0x2aaa66cc0f1033d 0x18ba66dc5ef0bda 0x17943174cdd945e 0x14f40a288fc99bf) (w 0x29a606f8a6891fb 0x2d3c3de4ce1898a 0x316662c851c99c7 0x18fa672c02309ed)) (q (w 0x12942764ce78b42 0x30f2674c51d07c6 0x15a261ec6190846 0x121441b4ceb8f9a) (w 0x40c27848378c26 0x15242a583e099db 0x40c60c84f499df 0x1a0425888d49833)))))) (q (q (q (q (q (w 0x33c634788408d03 0x148a3fbc7270fed 0x86c3544c439886 0x1b72679c5af0c6a) (w 0x20744384cf58bca 0x13b406c84c4903b 0x33e61f78cf789ea 0x165a2f8c7f30be1)) (q (w 0x2e5a67dc3ef0b6e 0x71c40e4b978b42 0x165a40ec90d120e 0x42427a4cfd87de) (w 0x1034204863e99ff 0x340e08184f49a03 0x7b425687b30fa5 0x193c06684aa895b))) (q (q (w 0x41c27b40cd8ca2 0x119401e842a9a0b 0x45c65d403d88d2 0x18d422685f28857) (w 0x13d22f9c5a30c5e 0x11142e84d0787c6 0x1c9c3f1444d889a 0x33d63358cf48fc7)) (q (w 0x34262cf840d0b31 0x13d2673cce70b11 0x105c5394d0b87f2 0x36c1974d0d8822) (w 0x344620b860a9a1f 0x336c1a582af079d 0x1b8c37086770cea 0x34562f6862e9a27)))) (q (q (q (w 0x194a67cc3dd19f1 0xcb268bc2c7094a 0x20744874d1985ce 0x4f406780ee903b) (w 0x15141f040ef8276 0x1d4c1214d1b8a8e 0x44c6854d1d8e8a 0x347e0ab819a9a17)) (q (w 0x16642cb8029041d 0xccc17e82ee9a43 0x142c27a4d23866a 0x16fc1f04d2587de) (w 0x142c28383e09a4f 0x34ae2dd85969a53 0x32622ddc5bb19f9 0xf8264cc5970816))) (q (q (w 0x3052288c5130a22 0x16d464d851389be 0x136c22a89e099fb 0x13d42c9833293c3) (w 0xd6c08486bf1a5b 0x2e2619b8b889a5f 0x34c61ee84131829 0x1d4639087510481)) (q (w 0x34ce41e8b4f0c9d 0xb9419a4d358ada 0x34e6186868a9a6f 0x170432082290d7d) (w 0xbc09d4d3b8bee 0x34fe13382c09a7b 0x35062e381e90d15 0x148265ec4a71979))))) (q (q (q (q (w 0x11f43224a999532 0x35166498d209a87 0x16ea66fc48519bd 0x1e4c39045bb8aea) (w 0x10744784d478ae2 0x23f61cb88fc9a93 0x171a6a5c08b0339 0x17e41f04d4d845a)) (q (w 0x35461f985969a9f 0x354e239840b1909 0x13d26aac6c50af5 0x306a513c3f5144e) (w 0x11ea6abc3dd0d06 0x135c1f04d598102 0x21c0408b209ab7 0x2b643cf84289abb))) (q (q (w 0x17042da82108f3f 0x195417a86789abf 0x189436e4d618c9e 0x1896347866b0d4e) (w 0x358e1ee83eb19ed 0x18926b2c04b08ed 0x1f2c5058acd13fe 0x1a3c2b487c70f92)) (q (w 0x39607280e08c4b 0x1c9a3e4c66b0dc1 0x1a9a156c2ad055e 0x189c31486dd16ca) (w 0x1896347866b0c4a 0x11da313c45117e9 0x43c27846298876 0x13d26b3c4bb0f97)))) (q (q (q (w 0x10bc4fd4d69864a 0x2ab4229863e93f7 0x11ca6b5c4910b6a 0x12445d04d6d885e) (w 0x12542df860a9743 0x12545fd4d6f87c2 0x35ce25d84f09ae3 0x190a6bac2290c8d)) (q (w 0xfac6334d778bc6 0x301422988f89af3 0x23e620e847a88a7 0x3542609c4511825) (w 0x16843054d7b8b6a 0x11dc1f1842d0b12 0x134c2624d7d88f2 0x13d406c8a7e9aff))) (q (q (w 0x3546294d8187e6 0x105c5124d8381ba 0xd7c35f4d858b2e 0xfb46954d878b7a) (w 0x34ae110820e87db 0x662681ca031a05 0x1e041b94d8982a2 0x102c6868c668f03)) (q (w 0x1da43cd4d0d87b6 0x362e34286ba8ed3 0xdca6c6c7ad0fd9 0x1dcc18f4d8f8e5e) (w 0xf8422d863e9b23 0x1f6e3ed85889b27 0x1a2a6cac6cd1829 0xc3435c4d9789ba))))))) (q (q (q (q (q (q (w 0x366e080819e9b33 0x367633b867519b5 0x28926cfc1450a3d 0x2b3c35445758aea) (w 0x9406c81d49b43 0x36961fa84f49b47 0x369e52683f3149d 0x24b26d4c1511585)) (q (w 0x13c0eb492d869a 0x2ade55b88429b57 0xfd427a84d31455 0x183c5f34dad9812) (w 0x36a60a98da897cf 0x36be040849908ed 0x1c826d8c09308ed 0x282a6d9c29f0546))) (q (q (w 0x10bc4fe4db58d2a 0x3c0068ac29b6f 0x36ee335864e9b73 0x34aa6dec1b51231) (w 0x314a695c021051a 0x1b346334dbf8976 0x246dc4dc187be 0x370e04282989b73)) (q (w 0x1e4643987911231 0x36f645b8dbd1245 0x15a26e2c2bb052d 0xa5a54cc14b1532) (w 0x3e40d04dc7856a 0x1b342bd4dc982c6 0x3736049847a9b97 0x2f3e5e782130535)))) (q (q (q (w 0x373e14c8b950535 0x1662171c2e30ccd 0x26c23c4dd18402 0x3756227843e9ba7) (w 0x375e0b281611585 0x37660c180d1030d 0x1b726edc2270425 0x8c27a4ddd8d46)) (q (w 0x8041494ddf833e 0x378e13686449bc3 0x5fc0c0827300cd 0x379614e8be680cf) (w 0x379e45181a71189 0xcfc567850f1101 0x37ae5ca82989bd3 0x31e26f6c29b1789))) (q (q (w 0x11ec02488ed0a5a 0x15745918d8307e6 0x6fc4474def94a2 0x30366068bb29be3) (w 0x30326f9c3351765 0x201c142865503ee 0x1c1440287fb158e 0x2c926fac6fd0e02)) (q (w 0x34a44688a25168e 0x107423684ed09f2 0xf8425788cd0aba 0x2f1c36388d31646) (w 0x1b44366857b119e 0x1ffc5924a2594a2 0x14c44688b751bde 0x1bdc27c89e11a52))))) (q (q (q (q (w 0x11f45288b230e02 0x223c0e081708fff 0x14c406a88ed02be 0x168c4688c1b09be) (w 0xf8c5928b2b141e 0x1ffc27684f114fe 0x233c2f28a2518f2 0x1b4436688d3178e)) (q (w 0xf8446684af0d8e 0x11f424984970932 0x157459186fd0dee 0x23b23ffc8c514a2) (w 0x204512c53101aa 0x294460d847709be 0x13c4639855d155a 0x157c5074df79646))) (q (q (w 0x1bdc2b68b751426 0x157e46885a30dfa 0x157c507c6cd119d 0x2f1a6fcc6d70bca) (w 0x23145288df90da2 0x1ffc2ae8aad164a 0x37dc1f188cd1646 0x234c3ff8b2309da)) (q (w 0x37de1f08a510d8e 0x1b445e388f11bf1 0x2c944628df71a52 0x2c8c3ff855d155a) (w 0x294436388d3119a 0x56c1cb888e91e3 0x179411e88ed1796 0x31d462b88b91656)))) (q (q (q (w 0x1b543668bc7027e 0x2c9452886d10a62 0x2f2e591855d155a 0x8f45f18b590ba5) (w 0x2f1c59583970bca 0x1b5436886cd1172 0x2d6652887010dee 0x223a615c3971855)) (q (w 0x2f2c2998d1b16b2 0x234c47889fd178a 0x2ab45928a510d8e 0x2c8c2ae87ff119a) (w 0x1ffc2ae8b2317f6 0x1574040847691e3 0x21c23a4b598ffe 0x2dfc2e94bcb87ea))) (q (q (w 0x1f5c5638bd50506 0x168411e85890fbe 0x310445c8bc71656 0x1b3429886d50da2) (w 0x2c9437e87010e0a 0x11dc03583e3155a 0x2c8c2ae84730d8e 0x28646734b7f94a2)) (q (w 0x2244615877f0bc6 0x1b443668bc71656 0x1dfe52886fd0e02 0x5ac0ad88b9111e) (w 0x2f144698b7f027e 0x11dc1f1808d0d8e 0x294425c88f108e6 0x1ffc2ae8aad164a)))))) (q (q (q (q (q (w 0x2d64476416b9646 0x15745918bcb02d6 0x21c23c416b8ffe 0x8f46f6489187ea) (w 0x43c2eb8ddb046a 0x141c3eb84f117aa 0x114c3058d7d1172 0x1b3459586c70daa)) (q (w 0xfcc1f58b2507c2 0x107437e870108f2 0x12e43c58bc7085a 0x10e43ff889111da) (w 0x2c8c528855d02d6 0x2c140f7859e91e3 0x15ec36a88b908a6 0x10b41f08dc1119e))) (q (q (w 0x1ac3c58bc71a22 0x23441a3808d178a 0x13bc51684ed1a52 0x13dc0878bb3085a) (w 0x23b425c88f108e2 0x10e459187ff1122 0x1b1c2ae8a5102d6 0x45c47648f194a2)) (q (w 0x2942582cb23021e 0x37ac5e74b598d8e 0x7bc0fb8bc50daa 0x207c582858f1766) (w 0x311428387e909e2 0x1b344678b2b0abe 0x2c9447683e10972 0xfcc1fa83eb08e2)))) (q (q (q (w 0x2c8c37e870107c6 0x10e4216841d118a 0x234c2f2855d14a2 0x2f1c47888cd16b2) (w 0x283a2afc16b0f16 0x13e469488d1168e 0x162a507c4b909da 0x23b25bfc7e9103e)) (q (w 0x1ffc5918a0f1122 0x294421c842d083a 0x5ac3c58bc70aba 0x2d6446988f1119a) (w 0x372c6c24a0f8abe 0x22444768d811a52 0x2f2e528855d1646 0x157c5e58a0f1649))) (q (q (w 0x1e2c216843911e2 0x29442ae87ff02d6 0x157e0e28a2c82d7 0x212459184ed1406) (w 0x28923ffc8c502d6 0x29442ae8b2318f2 0x2784024853091e3 0x283e21c847308f6)) (q (w 0x283c478c9e111e1 0x13dc3ff842d08e6 0x29442ae8b2309da 0x14c40ad8bbe8fff) (w 0x23b40b588c514a2 0x2c8c3ff855d07ea 0x2f2e68d8df0944b 0x21244628a51144a))))) (q (q (q (q (w 0x2c8c3ff83eb02d6 0x144c35b4a258aba 0x1ffc1f58bca8a27 0x23145288b230aba) (w 0x37c25e5c16b1092 0x28945e5853102be 0x5ac42488c514a2 0xf84599855e944b)) (q (w 0x10e447683eb085a 0x1ffc1fa8a51144a 0x5ac424855d1646 0xb44328455f918a) (w 0x30546a08c1a8fff 0x193c5ad862e944b 0x1bdc4688b750b46 0x37ca5e5c6fd0e02))) (q (q (w 0x19540f782c705a2 0x1fec4f588070b16 0x1bf438086f70c5e 0x19cc3388aaa97f7) (w 0x201c2e9864f0472 0x19c637e87010fca 0x2aae049809911d9 0x1fec5f382ab178a)) (q (w 0x2fec2d385a50ce2 0x289427284e71456 0x157437b83e10886 0x161446388bd1162) (w 0x1b5445c84af0972 0x2f1c46985e51796 0x23140b58849091e 0x12dc4678b2b119a)))) (q (q (q (w 0x157c2528b2314a2 0x142c69884728ce3 0x17945e5867107d6 0x23142ae88cd091e) (w 0x2f1c469816b1092 0x12dc59588cf094a 0x157c52885291646 0x138462485888ce3)) (q (w 0x1fbc3f48ac7103e 0x174a270c6fd0e02 0x117c11e84e10bc6 0x23b40498041178a) (w 0x11dc63a83e300d6 0x35c41f0849108e6 0x149c29488b90ce2 0x2f1c2ae87010daa))) (q (q (w 0x12dc59584af0972 0x13865918a510abe 0x163c2afc8090c9d 0x2f2e33486bc8ce3) (w 0x1382624c6d114a1 0x1e82270ca510da2 0x17a421382f50e8a 0x193c32a81f30bce)) (q (w 0x201c14085d30bae 0x20143fd8ac70fca 0x109e37e87010e0a 0xcdc3278b5d063d) (w 0x179e35b86bf0cd2 0x138652886c709c1 0x34a41f08cfb1b09 0xfcc3c5842d0af6))))))))) (q (q (q (q (q (q (q (q (w 0x12dc2ae84e11192 0x1e865288b23095e 0x20162768da309e9 0x2ecc41183471b21) (w 0x28b40788b050d4e 0x280c62988d116ea 0x201427c87a11a52 0x165c2cf85a103de)) (q (w 0x1c1437b88cf0af6 0x138446483f30dfa 0x10b43c58b591646 0x1b342ae8a510872) (w 0x12e4298478b94a2 0x201401089e111da 0xfcc23d8aad14a2 0x1e2c6f7855d1646))) (q (q (w 0x15ea3d0c4e11192 0x1e84411c59f0da2 0x2324366855d07e6 0x1e865918a5109c2) (w 0xfcc52886cd1045 0x157427088c91646 0x298c5d888cc9047 0x104c3ac83e10ff6)) (q (w 0x8f42cb82870b42 0x1b4445c8bc70af6 0x212438087050daa 0x1b340358aad02d6) (w 0x24c5e28a51118a 0xfcc3c5847b0f42 0x157427088c91646 0x29fa0b5c82303de)))) (q (q (q (w 0x1e840b584af141e 0x2c8c27088c907e6 0x28320b5ca510aba 0x165c2cf85a103de) (w 0x28b44d883471b96 0x1c1437b85090a0e 0x13e407886d10dfa 0x29fc5078b051766)) (q (w 0x29440b5855707e6 0x13862ae8b2318a6 0x2ab23c5c6cd14a1 0x105c1f0842d11e2) (w 0x13843c5857b0b2e 0x314c53f86d1141e 0x29442ae8b2307e6 0x13dc478847289c3))) (q (q (w 0x294459184ed141e 0x1b5449d47a18aba 0x1bf4382831d05a2 0x34a44d8834701e2) (w 0x13dc5078b051766 0x1e842168a03145a 0x5ac2ab8a510aba 0x26ca411cb2309da)) (q (w 0x2064355866b0d8e 0x294437e86f70ed6 0x208c27c816b0aae 0x2ecc69489b1068e) (w 0x28b427b8a0f160a 0x13b43d0842d1406 0x29440b58557135e 0x29443668b230aba))))) (q (q (q (q (w 0x1e860ad8bba8ed7 0x2cd2229c46d08a5 0x208e0f3846d856a 0x26b422987a10a61) (w 0x136c4d8866b1426 0xf8c27884f91a52 0x2cac1ef89af07d6 0x28b42708b250f16)) (q (w 0x1dac1fa88ed1666 0x1b1c4d98b230aba 0x114e0b5855714a2 0xd1e335834716f9) (w 0x1dc435b8a191169 0x1c145be831d0cd2 0x19423d0c6fd0e02 0x19a42c488099012))) (q (q (w 0xcdc35f86bb0b42 0xb441a389b10f42 0x3c42748b051766 0x1b544d9893b08a6) (w 0x23b45998a2d0d8e 0xf8c52886fd0e02 0x1574591876b07ea 0x2cac0b58557135e)) (q (w 0xd1e2708b250f16 0x151437083971145 0x18f414b44538a66 0x89c65182110f43) (w 0x1240278c57065a 0xb445d984530a62 0xfd437b8651058e 0x10e436389b3135e)))) (q (q (q (w 0x2c8c2ae83eb068e 0x2ddc0b5855714a2 0x16842c487d7159a 0x1dac1f1878b1656) (w 0x138459286fd0e02 0x23c433486ba91e3 0x23c659185070d7e 0x8d411e82971789)) (q (w 0x14c42a288a2941b 0xdca507c13f0282 0x1c0438285d30db6 0x1f5c5ea87df0e5e) (w 0x11dc31e8a0c8db7 0x1b6c11e8bc50126 0x1c042d085891836 0x294421c8b250dfa))) (q (q (w 0xa5a36dc6690aba 0x20c45e28b411bca 0x1bdc2f286df1856 0x228c23e8b69072e) (w 0x124027815f18ae 0x144c33487df8a62 0x2c943c58b2b0d6e 0x283c28389b309c2)) (q (w 0x2c8c2ae84390d8e 0xd1c528816b0aae 0x48c0754831978e 0x14c4271815f060e) (w 0x16243eb8acd08a6 0x20c42d086b10db6 0x1c0437b88f1141e 0x2cac5e383e30dfa)))))) (q (q (q (q (q (w 0x2c2708b250f16 0xd1c21c86c71366 0x29442ae876b07d6 0x141c278816b0aae) (w 0x16ac3d846db9646 0x16240668239059a 0x27ac403837306e2 0x20d441483970e5e)) (q (w 0x1bdc2a284531146 0x145c37e87010e0a 0x155c47589a714a2 0x33633584c902d6) (w 0x1f7a229c1ef0535 0x1b6c4d8866b019a 0x26cc36a893b141e 0x2cac1a384390d8e))) (q (q (w 0x13845928a51178e 0x26bc2ae876b07c6 0x1b440b585570f16 0x27f45b740cd94a2) (w 0x3341f0842d068f 0x2944591876b07d6 0x16ae0b585570aba 0x14c40af815b11d9)) (q (w 0xf8421683f51a36 0x2c8c3b583eb019a 0x2f1236dca510aba 0x26b42f28c2b0b56) (w 0x1e2c3688b2b178e 0x228c0a084e1164a 0x26cc36a893b0db6 0x5ac2ab8a510d8e)))) (q (q (q (w 0x1dfc1a38bc48b57 0x228c0a085ab0922 0x26cc36a893b0db6 0x3341f0842d0d8e) (w 0x2c8c3b583e307d6 0x5ac2ab8a510aba 0xa12066c4e1164a 0x1c0438286f70ec6)) (q (w 0x2f121a3c27b13aa 0x124c23e83470126 0x34a4476842d08e6 0x36142d081ef0042) (w 0x28ac03585970b3e 0x12e40b585570aba 0x2c8c2728a51095e 0x28aa1a3c623019a))) (q (q (w 0x12bc25c855d1556 0x33459184e514a2 0x2f9c11e842689c3 0x1b5423e89b31276) (w 0x20423989d50d8e 0x118437b80390872 0x23ac4d385170aba 0x2f1427289af094a)) (q (w 0x2c945958bc709c2 0x5ac2ab857b068e 0x2c8c52880cd096e 0x37d45f344279892) (w 0x129437b86c71366 0x2f1c5e284e7135e 0x15ec1a38b251656 0x2c8c52880cd096e))))) (q (q (q (q (w 0x155c27089d51892 0x6ac516434782d6 0x11f4239842d1406 0x84043885d068e) (w 0x12e42ae842711da 0x3340b5855709ca 0xd1e0358b2314a2 0x28aa213c1ef16fd)) (q (w 0x2944257855d068e 0xd1e0668b2309ca 0x23b451488911781 0x280c51684b90872) (w 0x155c257855d085a 0x2c8c52880cd02d6 0x11cc6b88a6c89c3 0x13941a389ad09c2))) (q (q (w 0x12bc0b585570aba 0xd1e5288b23019a 0x13865f3823d1475 0x2f1c36a89b31276) (w 0x31243638bc513aa 0x1ac00f88ed0126 0x1c1437b84f508f6 0x294406684b90e02)) (q (w 0x124c23e83471646 0x155c2ae8491135a 0x17945fd45ab82d6 0x28944d9893b13e6) (w 0x12bc25286c70daa 0x294406684b7135e 0x5ac2ab89ad1646 0x31245e38b2b164a)))) (q (q (q (w 0x16ac1f984eb164a 0x12dc2ae847d0922 0x33425783e1068e 0x30322d5ca511646) (w 0xa1c5d2865503de 0x1fbc3f48ac7169e 0x178c49d823d0ba6 0x117c5e38b2b0daa)) (q (w 0x24c0208c49178a 0x23b42758b2500d6 0x289c2398aad08ee 0x1c0438283e10b56) (w 0x12e4252855d0dfa 0x33425b89af095e 0x5ac2ab8b2314a2 0x8f45a645ab868e))) (q (q (w 0x26cc49d89f30bca 0x1b1c36a8d951aa2 0x31245e28bc70af6 0x104c24b88ed0126) (w 0x11cc4d6806b003e 0xfac6b884f508f6 0x5ac2ab855d0b56 0x33425784b70972)) (q (w 0x16ae1a38a511646 0x290c51684971781 0xf841f584b911da 0x155c06684af085a) (w 0x16ac21c8b2302d6 0x23b4513855d14a2 0x15741a385ab0872 0x2c8c52880cd0972))))))) (q (q (q (q (q (q (w 0x33652880cd0a4e 0x15f45ec8b0712f1 0x9ec04780950136 0x434601416b819a) (w 0x59c3c18bd8868f 0x5ac4bc8bb7068e 0x3340b5819d019a 0x5ac0ce80cc8aaf)) (q (w 0x15f66bf84f48abb 0x5945258113154d 0x67c0ce816916a6 0x7622d5c93b019a) (w 0x5ac2d546db81ae 0x33446f8aa68b57 0x2ebc6e746f782d6 0x44c013802517de))) (q (q (w 0x9523b1c0cd000a 0x373c5e7821303ce 0x1bdc086898a8ed7 0x155c0b580cd0ec6) (w 0x3340cf85ab06ce 0x13c3b546f782d6 0x375423c476b979e 0x1e2e0278dce8eff)) (q (w 0x2fbc3d8ca7508f1 0x3323efc3f51812 0x2f3a418c16b033e 0x1440278bef07e6) (w 0x4345538835833a 0x292c4188763022a 0x155c2d583670dee 0x2f620b5c0cd02d6)))) (q (q (q (w 0x67c0ce811302ce 0x2edc4bc80cd068e 0x16ae20583fc868f 0x1aa237bcc0109ed) (w 0x58c5ec48ed93fe 0x23c64bc80cd02ce 0xa6a4eac2090665 0x67a506c1d703aa)) (q (w 0x59c0b18a0d0ec6 0x155c04d855d02d2 0x44c3ef455d819a 0x14c5e747638136) (w 0x1f7e23c847707e6 0x454086883511d1 0x15744c487631062 0x5ac2a985570136))) (q (q (w 0x24460f416b819a 0x167c113820e8aaf 0x71c43f420f8b2e 0x23a2418c1030abb) (w 0x33b40cc80dd02a6 0x21fc450808b0206 0x7240e381c110b6 0x283e06e8aae906b)) (q (w 0x20d442d84e918b9 0x13da41ac3f50392 0x20c40cf819b141e 0x292c4bc80cd106a) (w 0x8f414048319336 0x283e3bd8372906b 0x26aa418c83102e1 0x228a509c9af0d96))))) (q (q (q (q (w 0x2a9c44081530372 0x67c0ce81130206 0x154c52580cd155e 0x228a514c1711062) (w 0x544516c85d037a 0x4340cf819b0116 0x292c4bc80cd1452 0x20c60b888310aa6)) (q (w 0x13d24bccde91245 0xfd61fa8c0909a6 0x2172514c1b91101 0x126442e4a3b8386) (w 0x292e15482a7135a 0x335a528c1671725 0x70c4404a63812e 0x25c559819b01f2))) (q (q (w 0x334045885d08c2 0x28a2536c0cd033a 0x25c0cf80cd01fe 0x3340ab8a511146) (w 0xdc2514ca6d1062 0x6f442e48019002 0x55c47888a30106 0x1f451d4a6d819a)) (q (w 0x40c086888117b2 0xd1c536819b0226 0x20c40668a29176e 0x1dee3bd836e868f) (w 0xa0a1a3c34712a1 0x28a638087051746 0x654011852d09ed 0x1f9c2ea48f191e2)))) (q (q (q (w 0x2e943ae83208fcf 0x1bf637e870503ee 0x21ec03e81c510ad 0x236a536c10311c6) (w 0x7140084a7585a2 0x21f4086886e9557 0x4545c28ab4955f 0x167a55ac0cd032a)) (q (w 0x70440b4b0587e6 0x2c961f1858e9647 0x2abc5c681bb102d 0x2a4e54983209657) (w 0x58c2978c7d1509 0x2ae40ce819f02ce 0x20c41a380cd176e 0x2ae61f9820e8a5f))) (q (q (w 0x61416886fd0fa2 0x1ac0b580f1156a 0x8f436687f903b6 0x236c5ef86d1104e) (w 0x2c1c36a80970122 0x5ae06688310a5e 0x61451482a702e1 0x5ac0cd8af1027e)) (q (w 0x209c00887f9047a 0x244045809711b6 0x1b3436886d517be 0x334418852f160e) (w 0x23c4066416b80d6 0x5c60b5852f1062 0x5c40cd801f14d9 0x2c1c1a3855502d6)))))) (q (q (q (q (q (w 0x5ae06688310a5e 0x59c08181131655 0x2c1c0b5819d033e 0x33441883470a5e) (w 0x88c177832e819b 0x5ae691821103d2 0x5c60fc81f316d9 0xa020c2cb770ca5)) (q (w 0xb4418d4347958e 0x2fb43d88c528a5f 0x139451546fd87e6 0x103427a47b189a6) (w 0x7dc2b74831882e 0x175c5ea87d691e3 0x1bbc69c4a298b1e 0x13c401185aa8ddf))) (q (q (w 0x846914a6d89ee 0x13e46834ab582d6 0x84011859e9657 0x2d4e33586a8969b) (w 0x29ae1ed8a6b1af1 0x2d66088810b1509 0x46e002800b0235 0xccc19681110db5)) (q (w 0x2d965b286de96bb 0xdba5b4c5b50b31 0x2db61db82c90726 0x2d222edc5db087d) (w 0x2cfc6a74b7d812e 0x2e4e228843e96ff 0xffa5d1c40d07fd 0x16fc31f4ba58816)))) (q (q (q (w 0x2ec60dd8898975f 0x25ec45f81b51295 0x2ede24486349767 0x2be65028af91231) (w 0x254445d81b310a5 0x255450489a89777 0x2f06385862e9413 0x252a5e2c48508cd)) (q (w 0x18bc31884850552 0x2f665ee874a978f 0x1ec45d4bdd871e 0x1c8c3aa4bfb9296) (w 0x243fc47558482 0x2446d4c01801a 0x2540cf4c03801a 0x22da60fc0ff181b))) (q (q (w 0x58c5724a95952a 0x440df88169857 0xa4c0248cd29893 0xeec48b4c79852e) (w 0x1b3c17643bb877e 0xeec54a42ed870a 0x29041da8ade8777 0x13e427888c09483)) (q (w 0x2400687c4952b 0x168c2448a0095bf 0x2d3404c88c9117e 0x280638186ff0df2) (w 0x108c5f387a508cd 0x1d3445f8c7d8912 0xc8c14d806b1402 0xad41c28849119a))))) (q (q (q (q (w 0x1be456f82670566 0xa7419b87050e06 0x230c369857b1196 0x1b24469866b0daa) (w 0x1d3645c86cf119e 0x3c17282670709 0x2b7a3a6c8b90e9a 0x280414d4adf801e)) (q (w 0x223c0ae87c5040e 0x15ec467866b037a 0x1b2436986cf11a6 0x334e0e488c49403) (w 0x28040ac81bd111d 0xad43a68849119a 0xa74133826d0566 0x2b7c46888b9066e))) (q (q (w 0x37453688c08e9b 0x2b7c1228297070a 0x2ca45ba88209403 0x1be436986cf119e) (w 0x208646887030dfe 0x1be42118c7b17c5 0x168c4104c7b8e0a 0x82446481ef11a2)) (q (w 0x335e56f82450526 0x230c4478a950e51 0x31e40ac80dd119e 0x9d41c286cf0daa) (w 0x234c66b88cd166a 0x82419383230d92 0xcdc37c874d0526 0x22e456f824511a2)))) (q (q (q (w 0x2dd45bd86a88e53 0xb1c17388cf1652 0x1d3646886ff0df2 0x1bfc37c8b650d51) (w 0x2b0439488ba952b 0xd5c1ad8353163a 0x3c55247299482 0x914126800916cb)) (q (w 0x240068b6496f7 0x335e15a8c7896cb 0x2b04673c6c91261 0xcd2683c729076a) (w 0x23b2688c207020a 0x1b744aa882f0b46 0x226414d853d0412 0x3444552815d0092))) (q (q (w 0x253c37f86f90702 0x1b3c4ad866b0daa 0xe0636989570bca 0x1c1438186f918f9) (w 0x2640498aa4905f 0x1ac429882f1296 0xa4c14d829d0566 0xcdc1c083850646)) (q (w 0x2c745bd835b12ba 0x29041a9835716ca 0x1b4c4ab8d0712be 0x2b0449886d5129e) (w 0xe121c0c729076a 0xad466b82930646 0x24c45bd838112b2 0xed45b28b1d1582)))))))) (q (q (q (q (q (q (q (w 0x29041a983570e52 0x163c1f18c068703 0xed438186ff13d6 0x25642f1846c91db) (w 0x23b44148cf50dba 0x19ac29e89550ada 0x253c44c81ef0412 0x56419a895712b6)) (q (w 0x1b4c36786d501ba 0xe0407d82e5070a 0x2dec1ad895d0df2 0x2d9458e8ac11262) (w 0x257c520835306ae 0xe0639483b51a0e 0x25642f285a31529 0x8243358955166a))) (q (q (w 0x1b3c149895712b6 0x9b413a895d0da6 0x341c4af8381070e 0xed44988b7b16ca) (w 0xd4c1ad83570e52 0xcdc5608b1d1482 0x11b604a8aa48703 0x20bc394c6d5129d)) (q (w 0x1ac544885312b2 0xa6c14e82b3056a 0x2be45b28b7b0526 0x23b648c83b71262) (w 0x93404a8ae703ad 0x2be41c082930532 0x8a448c83b71262 0x2a56211894e9513)))) (q (q (q (w 0x9340f28a3d0701 0xe0454488ed0536 0x2be448c83b71262 0x23c04a81e4947b) (w 0x23b457c8a3d180f 0x24c457383811512 0x23b61c08919076e 0xe0451ec1010335)) (q (w 0x36c19a4a8991da 0x23b41c081011512 0x11b6047846c9513 0x68263ec1010669) (w 0x338c2904cf588da 0x15b4211853d0ca2 0x256c4a788990cd6 0x24c4616816902aa))) (q (q (w 0x2bbc23689070772 0x341e09f87050dfe 0x28f46838d9b0701 0xe04080835b12ba) (w 0x23b45448c7d058e 0x11b2476c9550702 0x2a260cd819f01ba 0x1b3c49883b9120e)) (q (w 0xe0408083230cce 0x31f6335895b0cd2 0xedc683c6cf1261 0x19ac4ad8c7d1232) (w 0x31f647685cd0aee 0x344657c8c1f0425 0x34c647682230702 0x1bfc62c853712a1))))) (q (q (q (q (w 0x16ac6764c598e0a 0x129427b8bf30b57 0x25542b6894d18b2 0x13da62cc42308c2) (w 0xd409a45ab8b56 0x34434683dd09ba 0x2a2423680890cce 0x241c103819b033e)) (q (w 0x256c36789310772 0x40434d822318b2 0x23b469883230702 0x1b5c2e6857718fa) (w 0x31f604d821098b3 0x31f26a0c19f1752 0x35044a54c7d8042 0x88c1c0810118b2))) (q (q (w 0x241a62cc8ed1a62 0x24c455283b9040e 0x37240d0816902ce 0x30ac2364d418202) (w 0x253c6a080210422 0x88c1c08d3118b2 0xd6c6884c2b91da 0x23b41118c2b12ba)) (q (w 0x59455248ed8702 0x6fc4294c2b82c2 0xedc52a4c599132 0x344657c89190416) (w 0x241c61583b91261 0x24c2698c209041a 0x246410583b71856 0x23b2698cd3115f2)))) (q (q (q (w 0xe046988a3d1a22 0x28fc4984d1191da 0xfee68483fa947f 0x167c0118c2b0335) (w 0x34442e68c2d0af6 0x2952476c38111da 0x24c44768af9012a 0x305c23648ed8702)) (q (w 0xedc1dc8919120e 0x23b61c08d1111da 0x40407c846d15f1 0x24c2476c38111da) (w 0x2a9414d83b7049a 0x3fc07c8af91232 0x3444476819f0202 0x1b4c4ab48ed8702))) (q (q (w 0xee449888ed14ab 0x66c1c04d11920e 0x353e0cf83809a83 0x35e62c28a6d1299) (w 0xcd46bc8d3112a9 0x37457583b71232 0x254047846d01b6 0x34446a08d4f0136)) (q (w 0x1b4c4984aeb8702 0x2bac0808919076e 0x23b61c088ed12ae 0x2bae11482230525) (w 0x344647686c512bd 0x11b467a878b0535 0x33d650d87be8f17 0x26c54485ab1299)))))) (q (q (q (q (q (w 0x40410482071a9e 0x16ae1dc89070702 0x241c2d58c170f15 0x40436489310772) (w 0x3444476895f0702 0x1e2e26a84c08b57 0x16ac48c83b719cd 0x6722d5c8ed12be)) (q (w 0x40407f80f91516 0xec41d983811a82 0x88c14848ed8b56 0x307c6eb4a898452) (w 0xebc1c08a05122e 0x281647685ab0762 0x3446243848f1301 0x34c629b8539115d))) (q (q (w 0x24ec0b28161154d 0x353e0e488509a83 0x35e61c08d9b1409 0x4041048a6d126d) (w 0xebc1c0809b140a 0x36c06e83350b56 0x35e4502810102c2 0x23c0f1838111da)) (q (w 0x35e61c08d79012a 0x2132215c42b14d9 0x5945908083037a 0x296c0aa889302c2) (w 0x16ac1d988ed0702 0x2814080819f1af2 0x254578484d8702 0x5940808d9b1af3)))) (q (q (q (w 0xd4c1ab800f1806 0xecc1d7884d1962 0xd5c1a988ed0b56 0xcd21c0c381140a) (w 0xdf61be81d711c2 0x16ae48783b91a81 0x224a426cc5318f9 0x6ec44b4893993a)) (q (w 0x16ac44983b910ea 0x29b4104838102a2 0xcd46358223109a 0x45457880dd01b6) (w 0x213652d8a3e8b57 0x16ae08a8ca90b55 0x66a449c8310b91 0x21322d5c1150b56))) (q (q (w 0x16ae08a85ab181a 0x291449883b71231 0x24ec29c889691c3 0x243e211846491db) (w 0x1bda502c15116a9 0x16ac4704a3f8976 0x296e0b08b548b57 0x254044808f0021)) (q (w 0x2fcc014857c96ab 0x303608a8af09807 0x2a2a63ec2070669 0x9ec04a846d0762) (w 0x6740898afa9517 0x2a2e52d8a8b033e 0x2bee08a8d79033d 0x2bec64ec1650335))))) (q (q (q (q (w 0x16ac52d8a8b022a 0x2d941d98cb095f7 0xdee1bd819a9953 0xe140b28c0315e1) (w 0xc8c08a8a5b06f6 0x1b3c36a8afb15f2 0x20c578437b8b56 0x10aa601c11500fa)) (q (w 0x2bc404b80230afa 0x30b40cd816502d2 0x2be408a837b1a6e 0x4540cf85ab15f6) (w 0x16aa0b4cafb15f2 0x2fa457c437b94b6 0x5941be4be995f6 0x4540b4837b17d2))) (q (q (w 0x5a657d85ab15f2 0x134c1bdc6cf0989 0x26921bec4f709ea 0x150e69888a10a86) (w 0x21922d5c66b1385 0x24924e1c8690cd6 0x6fc4224afb8ada 0xe0e1c1829a837f)) (q (w 0x2fa657c8a8b123d 0x2a2c5f483b11299 0x150c5a14a8b95f2 0x2d3410582988a87) (w 0x2b7c0ff8dc29687 0x7fe122824d03ae 0xa4c042807f03a9 0x29020ffc1ff052e)))) (q (q (q (w 0x15ec2cc4a8b9516 0xa625f4c6d30d9e 0x2b7a698c01f004a 0x15e26bcc2b9056a) (w 0x328a6bec5e10d96 0x364635c86bb082e 0x13741ee8ca30d7d 0x1012651cd910d16)) (q (w 0x98410d82f70892 0x18c436f86dd0c5e 0x162c46444058e16 0x365630a86348893) (w 0x1f126e0c3df0941 0x9526e4c081010e 0x79c57582990096 0x18c26e5c2290446))) (q (q (w 0xafc56f4dd58b46 0xc409a4dd7857a 0x37a62da86409bcb 0x19526f5c1bd1091) (w 0x71c45d4ded969e 0x71c4364def90da 0x37d618286b89be7 0x1bc26fbc1c510d9)) (q (w 0x14826fac6851bea 0x12741f04df98846 0x37f62da88c89bf7 0x157e34a855f0b11) (w 0x131467b800707f9 0x1c2c2f28cdc9bff 0x8bc20b85ca99bb 0x77416c4e018d6a))))))) (q (q (q (q (q (q (w 0x1c8c3a7876703f6 0xdbc1b980150196 0x1d643bc82810506 0x8f430d83cf0f12) (w 0xa0c01d8372802b 0x543c487590ef2 0x5611e861b079e 0x230a01dc23d0ba5)) (q (w 0x16f42cc40cb8a6e 0x7ee028817483bb 0x319a16cc43708ed 0xffe64283ff08a2) (w 0x2c3c4d9871313a1 0x30c454f89508e9f 0x33bc1d586f08ecf 0x15b450d8706953f))) (q (q (w 0xedc1d789189437 0x262c27f887c876f 0x305e0858c16961f 0xc0c32e80df05dd) (w 0x104c3d085c69c07 0x2c3e58789968f43 0x13c2702c7fb0c5d 0x10346404e0781ba)) (q (w 0x32fc2c54e0989da 0x382e0258292997f 0xccc19680d705dd 0x383e047819e9c1b) (w 0xa623efc0930fbd 0x1a646fe4e0b9c16 0x2dfa6fec8b715b6 0x1afc41c86b909ba)))) (q (q (q (w 0x8b4113829896ff 0x5940b08af0844f 0x20e2708c11514ba 0x103435f4e138b82) (w 0x42c59d4e1589da 0x1c0c37f8a289677 0x15b467a85229453 0x1c1438186ff0846)) (q (w 0x1d5e3ab87a299eb 0x296652c8cd31091 0x294a669c0e70279 0x3fc5614a538c36) (w 0x137c3774e1781f2 0x35760468d5c8ddf 0x2eea5acc11516b1 0x22c6e44bbb94b2))) (q (q (w 0x385e0808e169b93 0x2f9a2adc55b1949 0x3c52f4be78e16 0x2ebe24a8bae94bf) (w 0x2f8a3e4c7090f91 0x3fc66a4be38e16 0x31f608b8c7c81ff 0x1a0262fc61118bd)) (q (w 0x156462546818a12 0x32962088d0c9897 0x2eda5e2c6131789 0x142c70a4bb78c26) (w 0x337e38b8cde9a1b 0x1f7a3cfc3d30f3d 0x73c3aa47df800a 0x10ae00f842a8eab))))) (q (q (q (q (w 0x2872709c1e71c25 0x1c2461c4a1d8e22 0x31362ac8c4c9873 0x20da64bc70b192d) (w 0x1c4467948378e2e 0x336e2c08cda99e7 0x2f1a6cec5811b39 0xebc5ee4bc78e2e)) (q (w 0x5c60e6817097bb 0x3372530c57f14c1 0x185c50d4cdd8c1e 0x138630d84e09437) (w 0x17ca312c7010c49 0x1a5c2f345f38c22 0x1c0638b8c5e8bcf 0x358a340c5490d01))) (q (q (w 0x15545e2450b8a16 0xdf636a837c978b 0x337a01dc61b0075 0x18646264c5f8c32) (w 0x20de2aa8836989b 0x2f1a61ec5591879 0x1c3c5ee4bc78c2a 0x286e34a8a1a97bb)) (q (w 0x1892270c70b09c1 0x1c442f946258dea 0x337e00f8ce48be7 0x32ca672c56d0b15) (w 0x376a659c1a1000a 0x9522c9c0290b26 0x17640298e1584d6 0xa4c7058e149c33)))) (q (q (q (w 0x386e0b4894c9c2b 0x387603581ef0531 0x386e1d78e1b1581 0x8240d0809b0ded) (w 0xcbc5ae80df01b6 0x2c085894d02d2 0x2b041db83af000e 0x253270fc367109a)) (q (w 0x81c552804f14ba 0x387c2368299052e 0xebc1b38ac1109a 0xff427a4e1f876e) (w 0x8240fe8b349c43 0x388e00f8332966b 0x3642712c1511709 0xba419a4e278412))) (q (q (w 0x78a714c46d0216 0xb7c1748b65048e 0x38b60278c789c57 0x34262cc8d090b95) (w 0xd3a717c10f1181 0x27423a1c7430eea 0x2e123bac9bf0b46 0x672687c10b1a1e)) (q (w 0x38ce0478e3182a6 0x16c20dfc1bb037d 0xebc48345b18fc6 0x81c0ea43b98772) (w 0x44450647e396ba 0x12244bd4b5d8216 0x2240cf4e3590ba 0x26404987c49c6f)))))) (q (q (q (q (q (w 0x26ec2d189ce9c73 0x38f60078a0c9c77 0x1c7a1fdc3fb0b3d 0x67a71fc0050876) (w 0xedc08a8333051a 0x253456083b91c3e 0x148a1d7ce1b075e 0x19ac4cc43b78846)) (q (w 0x108c2eb43b9932a 0x18fc22e860a9583 0x387e0b4832e9c37 0xda720c53712bd) (w 0x84419544198832 0xcba721c00701aa 0x14942764e458212 0x15b465f86de8a4b))) (q (q (w 0x1c0c37f86f90bca 0x391e0328278997f 0x24006800f03b5 0x392e16d8a5e9c93) (w 0x1a2a726c00f03a9 0x19ac4e44e4f89ae 0x2d6c3184e51939a 0x1be42b685a30ca2)) (q (w 0x28925adc7030dfe 0x168c3544e5389be 0x395e0e088ba9cab 0x39660ff82b315bd) (w 0x2f9a72dce451181 0xe123fecbe30ffa 0xcba72ec3a105b6 0x34661738d19004a)))) (q (q (q (w 0x941018e4b065d 0xebc36988b88407 0x9063a982409cbf 0xcb23a9c2ad0f35) (w 0x398656f8e4b06aa 0xf8c2cf86d30af5 0x91414d806b08d2 0x3962731c7050e06)) (q (w 0x1ae416d82e50b7a 0xa4a72cc209065a 0xd6473082b3048a 0x82424488491cb2) (w 0x1ae41aa8d789cb3 0x396446685b50c8e 0xebc45c847d163a 0x2fa61048be89cb3))) (q (q (w 0x39645db87a51cc5 0xacc424829d0df2 0x91410482930d9e 0xe1272cc3af1172) (w 0x38e41728d3701aa 0x168472c88bf1cc7 0x35e413688cd17d2 0x9141048b130526)) (q (w 0x22e41ac835515be 0x9b47314e65875e 0x398e12282930536 0x234c461806b105d) (w 0x1b2436a83831196 0x230a1c1c3850da6 0x1b5446588d3105e 0xa6c03586d30d92))))) (q (q (q (q (w 0x91473188bf1092 0x39a66bc8b1c9ccf 0x22e472c8e63117d 0x35a44604e59875e) (w 0xacc42483830d76 0x22fc122829d04da 0xa4c1d788b91cc6 0x39642e38417081a)) (q (w 0x22e42d08b1d048a 0xe0e0f388cd075e 0x35a66988e2f0f89 0xcd272cce2f1a6d) (w 0x9141268e4b1ad2 0x2c741d788b91482 0x22e472c8a409ad3 0x70c4244e59875e))) (q (q (w 0x1f141038299010a 0xebc45c824d1176 0x29041c0886d163a 0x108c36a88c28387) (w 0x2dd2731c3af1172 0x1be43558e6b8d92 0xcdc1d788b90dfe 0x19b43b44e6d91a2)) (q (w 0x1bfc32a864f05ae 0x11ec45f42d7875e 0x175c1f1841d1cc6 0x20644f587e50b1e) (w 0x39640f7828f1cda 0x8d438186ff0386 0xebc45c824f1196 0x29dc464428f963a)))) (q (q (q (w 0x192c2bd8a41051e 0x2c741d788b9049e 0x8244f58448851f 0x1ab46b4881903de) (w 0x1bfc37c85a1045e 0xcdc58e8a410e06 0x1b3c45c444991a2 0x11241474769875e)) (q (w 0x9140fe8adf06aa 0x290410488c91652 0x2c741d788b9049e 0x2ddc16b428f8c96) (w 0x28a446187d70842 0xf8c25284b90b1e 0x13e428084f509e2 0xd5459488d1051e))) (q (q (w 0x2b7c46480c505e2 0x7f410483270f8a 0x231c45e81ef040e 0x22ec1d887030dfe) (w 0x232c1268245046a 0x2c741d788b9049e 0x2904325838110da 0xa3c72c81c2851f)) (w 0x2a2c45c41c39182 0x2bac58e428f875e 0x13dc2058bf485af 0x42189e2)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,95791385696512750625230446789075657602576056309899298),(25,954875282531164297),(29,13355929156955920621615),(30,55501962291568291390370549320192196678),(34,792727552393306248),(49,9334975834338937225364),(51,66498447057536491931697290),(101,8043492053604476100638),(102,95),(114,64383048328715367900954771),(119,65289816507438526236926088),(127,87421443252359),(141,963870386017198219),(180,118209916428351),(181,599232499111764944048062873734),(183,981886983952629915),(184,2089335797133173826439968242941962),(189,121508719665298),(194,15385116046009188368434),(203,716157013214765195),(223,83572548182045),(225,55919313181292950509314078),(229,80273610948643),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,1121523315976249510),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(246,194621209362531),(253,8043694749126906568850),(255,463043982848657011876903919646),(257,6899911046515666509959),(263,8523413684433464967302),(264,1035923583082487942),(265,1035927981128999046),(266,1035927981531652230),(275,128104850071694),(288,14610082540448072949770),(289,10994736874783114616842),(298,1053944578930204810),(299,1053944579064422538),(327,100066161844254),(342,123616834470152191827386402),(363,833259400894595135),(364,1058466322915647630),(369,9003105606938620502163),(373,837769598330101906),(374,56826413423925238221193362),(375,1089973376486105234),(419,130870278536229392593797158),(445,981901281160814738),(446,968382784086392978),(448,12416393279),(449,41377170871030443089977066964845584414),(461,1012672734756945604285477224482),(471,516155),(475,104576031423285595711594522),(476,1135040161366614133),(477,102266796490815),(492,14794739153262386675778),(500,1468216364308684806),(502,1121523315976560841),(506,968391031765778567),(509,8523413693231168536710),(511,4746653366473757432139193024839814),(514,284383374490713567236819640542284531886791210102628386),(524,1049431082355728518),(527,2028466290842674116885172300431366),(528,995413729243398294),(530,127007620407462),(531,109716179874033452744237154),(532,12175328513094859710474),(533,7933045820878834753671),(550,13355938164155175641165),(553,96218677100583),(566,788217355763310656),(597,1522266157712302098),(598,4206317070399232958482),(624,2535581007247054731934273276076046),(631,7933045819780329840787),(645,9187568539678377894089),(648,136903761952921),(649,9298280542513307295960),(658,8154447287659701821638),(663,767558491911644794567556259878),(673,138553096110173),(679,138553297944732),(680,113810125013131),(683,113812742332555),(685,12765561280205473407007),(686,981868288160776257),(687,287236849790274271574143680582),(695,194620672491619),(696,194621209395299),(697,136355079839911),(698,74962367014719950362837190),(699,15705358563),(700,16242229475),(701,16242262243),(702,73148055835491134084399250),(713,128106460790951),(725,8929278042715825545322),(728,2434149150677748454006948261855266),(729,13282196226605859799080),(733,9187573052624927908041),(749,1022436975872401546),(755,41376927422658410936198717563786805270),(760,14610325769466728251436),(761,4103505916690493054526937070523963172245274690),(762,13429788193594314162220),(767,8670987641972487217325),(773,9298244509318241714380),(774,1135039063399211180),(786,2535600816706752643054070257090622),(787,121510599155912),(788,1058460275534053515),(824,2393611570080687379791000315150374),(828,13724936103172250435636),(829,1139547611231748312),(832,9335146994218279608473),(838,1135043461982617785),(877,98416425255046),(887,134706416558269),(891,8486470663288824971398),(894,1040449725315334286),(896,13577312604388663763017),(899,15643415500136571977790),(906,2031745),(910,14351864145614343323654),(911,8486466158039661658246),(912,14315123789751604543522),(913,14942159955973048975366),(914,15089733908562725388294),(915,15089887040847405711394),(916,12550094912),(917,3023169),(918,3514655),(919,3547451),(920,2596457946921700691196017059119164),(921,3186967),(923,3318039),(924,3383583),(927,1121530462063755417),(928,3547423),(929,2028399433919380983149711151349784),(930,14647165183078376472610),(931,14794739135668052885538),(932,14499591248083033849922),(933,15938563405315924803646),(934,2810231494006556227234087953286394064199417886),(935,16913465473),(936,2028384577127457100133599765872650),(937,18777373889419200718953653516160606242),(938,163425616307353245215308726278),(939,2711851),(940,3383599),(942,2548015),(943,11179303434298860486718),(944,2744623),(945,968387731083485319),(946,282280554095039643588122443794),(947,2064513),(948,133601266491422),(949,579425458483194356600140841094),(951,2941263),(953,3547447),(954,9298276032309361516649),(956,3383611),(957,11179006164834193915946),(959,70730204160228680669446282),(960,12802319643320634392602),(961,118208171458695),(963,80273610948675),(965,995415378779332754),(966,3547457),(967,2596440616365613470552250971996182),(968,12215058486),(969,3187043),(970,14647165200672710262850),(971,3252597),(972,2271899778577775247328590166507581),(973,15052993570294320398402),(975,262473514573395310948597170186),(976,70428415436174596618125454),(978,3023183),(980,1044962120432017583),(981,3481935),(982,3514703),(984,977399330801049742),(985,3318099),(988,73752592532275843088703636),(989,3416411),(992,3514715),(994,711649014735487006),(996,14020088512500852293692),(997,972895731106373779),(998,3514721),(999,2596440616365613470554450263687194),(1000,1035908187906162790),(1002,3023207),(1004,2596440616365613605679483058634778),(1005,93998336402091954316001350),(1007,7933036814229268979851),(1008,13318999627365622546498),(1009,6789226074074862731402),(1010,3383659),(1011,11179222364007808188458),(1013,2974043),(1019,13466573562360965169186),(1020,1089951383434608754),(1022,37783101309053563100954672),(1023,111829992268435379385229367),(1024,2393477855931832759431817549103130),(1025,2231330005192241800838497230733354),(1026,972895730300936330),(1027,3383667),(1028,13245293733458880512050),(1029,3039595),(1032,1080944184179867760),(1035,702641815480746012),(1038,1425454),(1039,3449191),(1040,41875712367843886710728734713403719710),(1041,9150670557827942441133),(1042,1116972981198831736),(1043,1053922586415644778),(1045,14056995509797550538814),(1046,2596457949944826978045973163114558),(1047,2535581007247460636867287574519822),(1048,128107534688406),(1050,747749033136291575730931097638),(1051,35667481079691966308540478),(1052,9298244509318241452204),(1053,6789090952341408063623),(1054,15495841547546895564862),(1055,13577348635934796931113),(1056,15790989452726248390718),(1057,11806479192865622130736),(1061,11437526296992653131814),(1062,12483674175),(1079,684627416971264024),(1096,968388282986668167),(1097,9150634525731381903510),(1113,34155733486843123370377230),(1114,108207457569732895869517894),(1130,73752592536779443454320793),(1131,1058442130840871051),(1133,837749804301860922),(1135,120407194714251),(1136,12483739711),(1137,927821796849270862),(1139,117659825176744),(1140,981864992377716826),(1142,837755298839748666),(1144,13060772240176380764199),(1146,2842959),(1148,113812742193227),(1150,517286693199637728055689100903967705489437),(1151,837771247530205330),(1152,1134987379708313724),(1159,826977195650700046106884694086),(1160,131956831797359),(1161,131957100232815),(1162,1080959577744744497),(1174,9150404751430072582169),(1212,8006855301971831169081),(1249,9298248963432396005392),(1257,1094495120471548102),(1258,1040432681274695830),(1259,95667176218673),(1260,12322934001327489499206),(1261,126457662546031),(1262,13208400242012188368963),(1263,13208400242012188368931),(1264,14832836817),(1265,113813011112078),(1266,118761685925959),(1267,108203325476542386793103430),(1268,747749031476021552104815714321),(1269,3383655),(1270,1080950779504500801),(1271,131951999451201),(1272,1035914782559707201),(1273,1117019159009239136),(1274,1117019161626460249),(1275,1116979577060335681),(1276,1117024659184681049),(1277,1058459725644046478),(1278,932357836364963985),(1279,3449209),(1280,21011383269310592383583233092744934316973128572958),(1281,119311441690777),(1282,118208171581587),(1283,13872496542763753201752),(1284,15436284006),(1285,15237587130514961842238),(1286,788210208669253766),(1287,11179006164834193850394),(1288,2596448046424512694996076985827384),(1289,7651278944),(1290,118208171548814),(1291,8855148803293056737310),(1292,3481959),(1293,316947410622438425180156444710),(1294,36574286196931022201487422),(1295,117658348167233),(1296,1053925882802741313),(1297,100617260548153),(1298,623997044361407791259610415304),(1299,972895730972352647),(1301,977397681265098894),(1302,85771571429441),(1303,13614273652028521300030),(1304,1053921484756230209),(1305,116562259992721),(1306,954876934080757899),(1307,1058448728514674830),(1308,747749032988717620942231429162),(1309,79171280183321),(1310,100615985512601),(1311,73450730012249808406995078),(1312,12215107647),(1313,968386083359498375),(1314,102266795728959),(1315,136354878636151),(1316,131956831281259),(1317,7711671320714378879023),(1318,136353804632183),(1319,136354878374007),(1320,986375739971518560),(1321,91277847263391892245962766),(1322,12550225984),(1323,79171280183327),(1324,10604380225),(1325,118210050646163),(1326,968374535870169230),(1327,98968060395688),(1328,2454431560583041301546289728946210),(1329,113811735699591),(1330,69520060747405050101547142),(1331,132506722082992),(1332,1035943925054292115),(1333,8634058129426230091926),(1334,8486470663288824971407),(1335,8892366588004559020166),(1336,837771247731761298),(1337,1139543212648366288),(1338,56220437682920203387068467),(1339,1044962122311065775),(1340,68308736531263476317208622),(1341,1121523864993988761),(1342,118208171557017),(1343,1040450275608510671),(1344,87421510426678),(1345,113811198828698),(1346,117657543196806),(1347,7895994680903451402374),(1348,833262149740863630),(1349,12550848575),(1350,12359895055016271790142),(1351,10604257310),(1352,10201604120),(1353,127243796225294532914495510),(1354,981843547941068864),(1355,3383643),(1356,21269615559050744215698446167692501023),(1357,3416379),(1358,12483305530),(1359,9335151509361906786461),(1360,14630789210),(1361,3121499),(1362,80273610948672),(1363,80273610948704),(1364,6862904954082770862138),(1365,5387097863744826122265),(1366,1040449725382910154),(1367,5866749245605387747352),(1368,3481903),(1369,5866722219609308266574),(1370,599232499111764944048062873743),(1371,21270183525946208624933707471389130800),(1372,69823804979453883109982342),(1373,93698576846899878155304982),(1374,21270183525947115909783397579920752688),(1375,1035929630799093894),(1376,109411845440759198718222378),(1377,819735405792378934),(1378,2596440616365613470547852388515854),(1379,3547439),(1380,136353804632121),(1381,1040432131183337622),(1382,3416445),(1383,136351656443961),(1384,11548112178695171801122),(1385,932341340804694166),(1386,113810125045899),(1387,932341891634380959),(1388,14315123807345938333762),(1389,1116992773750186014),(1390,788223404419539083),(1391,810742502202261534),(1392,96217939001483),(1393,292171985335607490481387421718),(1394,87421510426771),(1395,102815008759955),(1396,1139547611231617208),(1397,101716571013289),(1398,986407080079573139),(1399,716152614697943104),(1400,824241204979908742),(1401,842260551895662682),(1402,1058448728581857446),(1403,842269348257251467),(1404,12215238719),(1405,8486321992267675230262),(1406,136355683164224),(1407,136351656632384),(1408,136351656632416),(1409,711635265403674654),(1410,1040455773166624934),(1411,120410952949907),(1412,3383631),(1413,76473708761179823231574216),(1414,1121524414682103910),(1415,136353804386393),(1416,16644964481),(1417,1040432130981970062),(1418,1035941174596984862),(1419,1053955573106466846),(1420,1134992872366907451),(1421,113261375512640),(1422,11678236735),(1423,886401642488316187993707167782),(1424,783706608773414958),(1425,5756041752418271895617),(1426,108206203191135883620007974),(1427,8633787858466026315806),(1428,8929278060856559296542),(1429,118207567044679),(1430,8080597228530393317516),(1431,932347939015483531),(1432,972895731307430035),(1433,118211795427475),(1434,74962293209700666021634215),(1435,131957099716711),(1436,133055269232743),(1437,842274297670262931),(1438,842274297670213779),(1439,132505715417264),(1440,3481969),(1441,1040455770549117063),(1442,131955691233424),(1443,309521584070648513799190675530),(1444,1040445877024571527),(1445,10670530575),(1446,127008760782983),(1447,3449203),(1448,833263249520951440),(1449,930969599781064653718936158264),(1450,788217355763310608),(1451,119856431898714),(1452,100615985488010),(1453,20106926480521241346459497879342301232),(1454,6752296548333794738314),(1455,87421711728787),(1456,65289669010057027776749704),(1457,124524082331790107717861432),(1458,98967590600768),(1459,104577949884669811864715279),(1460,1121528813870399654),(1461,16616688732438838669006218255830958086),(1462,11585118260682304167978),(1463,79171279904797),(1464,6862832853051513225232),(1465,128652524994657),(1466,9298275992726473170974),(1467,3416435),(1468,3088755),(1469,6899893027719043416128),(1470,1040445877024710791),(1471,623997044324500793410673049772),(1472,100062068129809),(1473,747749033136291575730863915022),(1474,100615985512595),(1475,120408805466259),(1476,824250001340702771),(1477,828762946816860199),(1478,120407194837134),(1479,936862532081139847),(1480,111830250545372059864285234),(1481,1053963823470960778),(1482,1053944579265749130),(1483,132505110683753),(1484,1116976274834137143),(1485,113260167438414),(1486,10671538203),(1487,83569326415901),(1488,132505379938511),(1489,1049465171377447046),(1490,1035947225669755014),(1491,3121467),(1492,113810125013127),(1493,94904919870141509616984090),(1494,1058466322848465038),(1495,1121528814205788361),(1496,85768417050649),(1497,13825720398),(1498,111829992263922432835280951),(1499,111225898279992691517685777),(1500,1117027414004408500),(1501,1294480),(1502,7969930299079226622057),(1503,711654512695975966),(1504,111225787599531549741875280),(1505,86871083057177),(1506,12322934001327489499150),(1507,111228775972070390909116463),(1508,3481963),(1509,1121523865061097589),(1510,103915594293390),(1511,8486322025257252274310),(1512,109411845445267745006903343),(1513,2231332483791665460843981494894618),(1514,3416427),(1515,2974007),(1516,2596440616365613470554450263687210),(1517,2393611570080687402313947328168010),(1518,309520677191730770604596805674),(1519,932332543839166510),(1520,113810125037703),(1521,14020088508102268911676),(1522,1116927895785627673),(1523,13577366650333239574576),(1524,1044962119693820079),(1525,8486326530506415587462),(1526,1040449725315760270),(1527,932356186829086879),(1528,702630265642000443),(1529,118211594215559),(1531,995413729243439254),(1532,936862535503962271),(1533,927828388952268815),(1534,118761685573767),(1535,118211594494102),(1536,8929034874177625145458),(1537,7932924197847889485967),(1538,9150670557827942711496),(1539,815247750492995727),(1540,968389382498336903),(1541,2596448046424512717516274146099256),(1542,7932924197847889428614),(1543,1116994424494465176),(1544,136904768684149),(1545,121510196502728),(1546,9298280542513307254996),(1547,100616455315603),(1548,69521204589668203077296281),(1549,9187577558973267247304),(1550,111611101692043),(1551,96217938993287),(1552,1121515066820534441),(1553,100616656593031),(1554,69519986919883712622649478),(1555,8486326528306385674374),(1556,87421510361227),(1557,842260551895662656),(1558,1094477526070509718),(1559,87421577486478),(1560,16912490593),(1561,136905573990569),(1562,133056142303399),(1563,828762948898046099),(1564,309521584070634995852476137528),(1565,11622025295916583059516),(1566,316948317316753594907674402878),(1567,309520677191744295698673778750),(1568,9298244509318241820880),(1569,33801262269128468290514974234973724355269818400827),(1570,13356005721448725102666),(1571,1121528813870252208),(1572,5756041755717075517537),(1573,104576695564619044209549341),(1574,32342381650910976496230442),(1575,8892375597952793968813),(1576,702645114417438744),(1577,1040449725517127830),(1578,12765709902292852490266),(1579,114363102093451),(1580,85771571437632),(1581,936862535235395729),(1582,113810125013137),(1583,111225787599529900205940815),(1584,61057026490673648194666635),(1585,1035925232752582790),(1586,15348267594957219151934),(1587,8634058125577939419334),(1588,15200693646216236204092),(1589,118209782210702),(1590,9187577559523492823249),(1591,1121528814205984976),(1592,2596440616365613470553899903827994),(1593,118761685926023),(1594,114363102478471),(1595,932356186828890247),(1596,792729753094414482),(1597,2535581007247497584407427622076442),(1598,968374537145409671),(1599,130870573684138420438614038),(1600,8486475169637500305608),(1601,118211593576519),(1602,8486466158589753508040),(1603,109413756493959),(1604,1121523865061089449),(1605,911162558709727166456853553200),(1606,8486331036855090659496),(1607,106393478589529442245902416),(1608,824256049930616982),(1609,1121523315976634537),(1610,1044962122311065769),(1611,309520072839573508968824930384),(1612,8560329705974532849870),(1613,1121530463808970968),(1614,102815008735371),(1615,94904034426425421198606367),(1616,7674534665130284777607),(1617,623997044361407791257462669479),(1618,9335137988668561154249),(1619,74961333870937287085834423),(1620,810743601982406719),(1621,10671538315),(1622,9187573055923462799573),(1623,8117274542246028501131),(1624,810743601982406702),(1625,65893320073950822701056135),(1626,1094475876803010707),(1627,76171514199766513923891408),(1628,828762948696940713),(1629,1040449725516660871),(1630,2332724719933924086383570313297926),(1631,20771540478413699246004402463181340710),(1632,14056842373115293614106),(1633,15200693646216236073020),(1634,21270183513565901537836806884918157372),(1635,2941275),(1636,940907275311942854472238596145),(1637,69521130771167260804972683),(1638,579425459663930110651060027592),(1639,940873120095320660024565923891),(1640,6752292044734167334958),(1641,7969822201690302128264),(1642,87421241925767),(1643,8892118868581959295122),(1644,10671472663),(1645,2535581007851665260734022372622370),(1646,309520677302469803284835729470),(1647,118211594018951),(1648,73148498570860252624249006),(1649,3039579),(1650,886400735683257500131486654502),(1651,16979066938),(1652,856719797112265680849350508615),(1653,129662016957052695708631120),(1654,972895731106177177),(1655,139103053611165),(1656,129359785610246975551946814),(1657,7627097171416302116710106792591401),(1658,19109822912278910582534009236425588762),(1659,8929206035155875692742),(1660,8929264583050610270409),(1661,1085494518957662409),(1662,76171514204273961841959128),(1663,972895730301067417),(1664,132506990485703),(1665,968386083359547545),(1666,968389381894381703),(1667,16307978298),(1668,9150666051479267508390),(1669,1040450275608092807),(1670,1121514518809747640),(1671,101167351980179),(1672,1080977166776803345),(1673,284378990019264943820358941187833030701461579550392354),(1674,911162559152462536124746301517),(1675,13651540972480653852787),(1676,1094477526137757831),(1677,121510733349021),(1678,2150183021712667094620374800023562),(1679,120407194837142),(1680,8560329705972183711912),(1681,8929061901822569136274),(1682,1121523315238314134),(1683,1121528814004502732),(1684,136903762043084),(1685,100067437764751),(1686,70428452361209932601024662),(1687,9187518998982964994201),(1688,96768768532615),(1689,2596440618179777179421165010698302),(1690,21270041544128734653858721112894619710),(1691,842273746773524627),(1692,1135041812513849533),(1693,9335174030111171870889),(1694,7969822195092963901585),(1695,797232803033186448),(1696,716157561896435770),(1697,132506990280785),(1698,75264192600716640590938286),(1699,282282369181081190045405478946),(1700,114363101438023),(1701,113810125045905),(1702,1080992019110232241),(1703,837748702038204474),(1704,1044962122311327951),(1705,8486479672687237652682),(1706,16980525283),(1707,9335174029561080512725),(1708,932356186828841099),(1709,134704336044232),(1710,932325396946477102),(1711,9187564044322335940742),(1712,7545972485668620737230982064275538),(1713,8929206035155875651785),(1714,936862535503929483),(1715,1094493471136735379),(1717,9187564043225576104141),(1718,1058460275534569670),(1719,76171514199766512648708300),(1720,1085485721589465289),(1721,1094493471136465043),(1722,1085495067505270953),(1723,1085495067505197165),(1724,8892141388779454971934),(1725,9187564043226314367183),(1726,1062978720112394410),(1727,1089990971155439762),(1728,1040450275608486035),(1729,1040449725315375251),(1730,9150666051479267909830),(1731,1121523315305160857),(1732,716158662482223246),(1733,1139547609419415733),(1734,2974031),(1735,15975159623998677270554),(1736,9187577558973266985127),(1737,8892375600151817486536),(1738,111225898279992691584794671),(1739,1135041812513890484),(1740,1121523863249158325),(1741,100615985504398),(1742,2535600817311215543840439949131810),(1743,104575551798932480008347677),(1744,7626800084243361331969447426850912),(1745,116009685147786),(1746,972895730904776839),(1747,1117006520397512823),(1748,6715331001493094449206),(1749,94018647244934),(1750,968387729405624455),(1751,1085481323206942859),(1752,936862535503962251),(1753,117269494144196338226946082),(1754,124826313759667769133744190),(1755,1058459725644292241),(1756,819754099772031030),(1757,111830250545372059864416338),(1758,12215107638),(1759,8966158069548157419667),(1760,959381633421082768),(1761,792729752825897095),(1762,1085463728873414798),(1763,1085463729074946190),(1764,932325396946477086),(1765,1053944579802652841),(1766,932356186829086859),(1767,8633913992245169733770),(1768,1044962122311000233),(1769,936862535235526815),(1770,911162559004888583535338512432),(1771,8892141388778314014750),(1772,990895282651816076),(1773,1049465169229701254),(1774,940873120095347690419899826265),(1775,972895727683551367),(1776,1040428282691272873),(1777,1085497266528559277),(1778,7969898747490334834833),(1779,86871888363585),(1780,1121528814205984944),(1781,711647910324060189),(1782,15532689998047968116786),(1783,86871619936286),(1784,711654509541310481),(1785,711652310518341662),(1786,9335174027362191507637),(1787,711652310518054929),(1788,104576031423286146071388186),(1789,1085484072456257681),(1790,8892380082307343507486),(1791,4908912642396202648349303235002568),(1792,131957033476281),(1793,134704335896755),(1794,124524082295756912920952912),(1795,972895727415115923),(1796,8597218685024632193230),(1797,96768768655499),(1798,8929061902373466046630),(1799,96217938968715),(1800,7932942225441410891910),(1801,9298280541963685331113),(1802,8744810635517526139046),(1803,716156463526002742),(1804,130305752514731),(1805,9298244509318241714317),(1806,96768767614991),(1807,7932924208294122405951),(1808,69521204589668203077222534),(1809,828762947891355783),(1810,100615985537171),(1811,75264635363083714307678375),(1812,73448995838140904985714752),(1813,601694174053664785228046057536),(1814,792729752087707787),(1815,824245603362037790),(1816,87421711663243),(1817,96217939026059),(1818,927820695659610193),(1819,96217938968721),(1820,7637740263321761865758),(1821,9150675058121249792105),(1822,54408119017795615619891334),(1823,8671005660219421343883),(1824,1134960438653182016),(1825,569508035411287266775788642451),(1826,968375087236792473),(1827,4787153802823830210221431613161610),(1828,124806650757288),(1829,842273747646120104),(1830,6641602578041531351174),(1831,1135041812513841332),(1832,9298249016208954138736),(1833,5111783788315420822729688700616904),(1834,930969599633477189230731780152),(1835,86867928399901),(1837,6789226075724063121438),(1838,6899906541816393212058),(1839,129203219980318),(1840,616550663598469403297403093022),(1842,5050924175870729403444073396166686),(1843,254561620097115608690083280426226552274974),(1844,8892141388778313343006),(1845,9150427320559527157790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8c224c1b9111d 0x28a629e8c7a8a03 0x22e4182850115bd 0x22ec1c0886d075e) (w 0x1f140ac80648a03 0x1040558459070a 0xa5c13c82070646 0x7ac6bc82930c8a)) (q (w 0x1961d788b9048a 0x2804447808d1bd5 0xa3402487c502b2 0x1f12055c3af1172) (w 0x6f4447815902ba 0x2ac14b82b31092 0x81c1918327070a 0x9140f585011176))) (q (q (w 0x2ae1d788b9163a 0xa4c14e82b31ccd 0x91403288cd0156 0xebc45c8501163a) (w 0x1f140ac844880cb 0x81c19183850092 0x1941388293052e 0x91445d838110da)) (q (w 0xebc45c8501163a 0x2fa43588e6480cb 0xd9403283af1172 0x19658e838103d6) (w 0x9341c280491625 0x9c460810f0f8a 0x22e410483350b3e 0x2b741c240ab875e)))) (q (q (q (w 0xc9c08787c5049a 0x6f663e83af1172 0xcd427b81ef1649 0x193c25288c1037a) (w 0x1c0c37f89eb100e 0x1b3c3698b29119e 0x19c213cc3af1172 0x13c41f181ef094a)) (q (w 0x23040de84f5066a 0x9e440c86ab09f2 0x2dd405588c91652 0x1b4c36788cf0af6) (w 0x392c56f835511a2 0x1be436b850100ca 0xebc45c87030dfe 0x233a032cb1d066e))) (q (q (w 0x234a055c7690386 0x22e403281bd8d92 0x2ac1494065875e 0x19458e82290446) (w 0x1961d788b91516 0x2302055ce57111d 0x388a0e1c333022e 0x1b2445c42798042)) (q (w 0x1fc52c4501875e 0xb9c16d868a8ce3 0x14043678d968ed3 0x2aa4f5c3af1172) (w 0x27ac186838502ba 0x1f1435c84dd0ed2 0x1941478501118a 0xa6a055c3af1172))))) (q (q (q (q (w 0x80c19649eb840e 0x13746cb876903d6 0x22e40558d190d72 0x14041478065075e) (w 0x80e1038b1c8157 0x2c4c1488e691a99 0x80c19682db163a 0x1941d788b904f2)) (q (w 0x80e0558417051e 0xa4a3b4cd790525 0x280620b85c7045a 0xe0c50085bd15bd) (w 0xb6c05586af0ed2 0x22e41478065065a 0x37c21c1cb1d075e 0x7fc1c288490746))) (q (q (w 0x22e456f8d7919ae 0x19c414b41ff875e 0x19c60ae8e5c8b7b 0x22ec2de82bb14b1) (w 0x2c7435780651c4e 0xa3c05582030f8a 0x20242c540ab8706 0xb1c17388cf1652)) (q (w 0x1da40ff8e5f03de 0xebc45c87030dfe 0x10c22f41ff851e 0x18f431c854f00a2) (w 0x19c436a838507c2 0xb6c18686870b7a 0x22e43e288c503fe 0x168445d8501075e)))) (q (q (q (w 0x232435d86690b7e 0x19405586bf0b6a 0x9e44f541ff851e 0xa3c03281ff0407) (w 0xa3c032820283ff 0x212414e882e8407 0x38e403f8e0b117e 0x171c589820900d6)) (q (w 0x1b5434588c307ba 0x234c1d788b90d9e 0x80c3e288cd0a02 0x397c46581eb03fe) (w 0x19405586bf051e 0x80e03280ab0d76 0x23021c1c0650d75 0x1b5451284c51a1a))) (q (q (w 0x8241c186870cfe 0x7fc1018adf1cc2 0xa3c03283af1172 0xa4a0ffc0ab0a02) (w 0x7f403280ab1842 0x2ae58e81ff051e 0xb940ffce2f065d 0x1941d788b90156)) (q (w 0x1940ff40ab851e 0xebc45c828f05ca 0x14f466087c883ff 0x168c65f42038e0a) (w 0x396c43643838cd6 0xcb40f78821069a 0x23443648065051e 0x175a280c3af1172)))))) (q (q (q (q (q (w 0x14642f587950482 0x2b343e486df089a 0xebc38186f917aa 0x163a120c4a70cd6) (w 0x206c3eb86ab1906 0x3914436834d0482 0x231c45e84a51182 0x232c38186ff0df2)) (q (w 0xcb40f786d51186 0x234c3358065051e 0x2ca41d988cf0d92 0xebc45c86d30d9e) (w 0x2cd41d08e688483 0x1b7c29e85e3111e 0x193c40388290f92 0x233428085a90482))) (q (q (w 0x8244648b290706 0x1f1401c88bb163a 0x230c0f780250cd6 0xcbc46588d3119e) (w 0x1b3c36a8379065a 0x1be41c386d30d92 0x1941d788b90dfe 0x7fc05588d1051e)) (q (w 0xb6c00f832a86f3 0x22e410387690536 0x2c741478065075e 0xe7410188c28657) (w 0xe1444786d5027e 0x2ac46882db0ce2 0xa3c1bc86cf119e 0x1f1445d83af1172)))) (q (q (q (w 0x2302101c1ff0656 0x163c19483e306fa 0x1da463c81ef070a 0x22e438186ff1af2) (w 0x2c741bc828f075e 0xe74120444d83fe 0x223c36488d30406 0xebc45c82db0ce2)) (q (w 0xe445d85a9051e 0x168c466832b0f8a 0x80e0ff80ab11a2 0xe1422682c71011) (w 0x35e463c86d31652 0x233458e82030483 0x2ac46886ff0b46 0xde436788cf03fe))) (q (q (w 0x902101c3af1172 0x1b3c46781ff0dfe 0x2c741d788b906f2 0x90416d85008483) (w 0xa3c1d788b91176 0x22ea120c2030156 0x22ea195c0ab0a02 0x234c2f28b5b0786)) (q (w 0x1b4c36488cb0e9a 0x1b3c46780ab11a2 0xb1c1d788b9051e 0x80c12088cd0656) (w 0x90615588488407 0x29dc149822d1a11 0x2ac3118b1d0412 0x1b3c2bd82031192))))) (q (q (q (q (w 0xcae1d788b9051e 0x8243b482db0659 0x1941d788b9163a 0x1b4c1954379851e) (w 0x80c4648379119a 0x233c73583af1172 0xebc45c80ab0d9e 0x1f1410381c28157)) (q (w 0x934147806503fe 0x2ac1d788b9163a 0x2ae087832e80cb 0x1f220e1c2090659) (w 0x7fe34787091056 0x232a101ca0b1985 0xcae467828f8d96 0x11aa18ec2d10639))) (q (q (w 0x2aba1bcccf10f5a 0x3c43743c38226 0x209a226c009001a 0x1406007800d0012) (w 0x1466007800903ad 0x3c006800911c5 0x25f40fb891c8b53 0x187c30d89b68b7b)) (q (w 0x5060a088a08d57 0x186c11e87e714a5 0x202c3284705875e 0x1d36168856d0076) (w 0x2f4a3b4c5b51a41 0x1f9e1d7823d0c36 0x20264bd84231335 0x202e1d783bd122d)))) (q (q (q (w 0x50240dc49b07c1 0x2f5c18d41418296 0x1a5c2b681f70076 0x1f82410c2d1077a) (w 0x8742d98447099a 0x175c32a86510806 0x2084140858b0b1e 0x2ac430f856d047a)) (q (w 0x2ddc3b88bc91432 0x7dc168831b0eda 0x382a2d9c3bd0d32 0x391a3b8c1e30426) (w 0x1a644dd425784ae 0x208607884f08fc3 0x340078009154d 0x3c0048c489057))) (q (q (w 0xebc2974a01801a 0x5140a5888e8a5f 0x243e30c890e94b3 0x3400780090fa1) (w 0xa043ae852e955f 0x26ac4d4823d03ee 0x202c4d789231276 0x3c600475d8d56)) (q (w 0xa0c3b084669017 0xd1e1a3874a8ec3 0x2b761d7870b0e0d 0x22023e7c3af0f9d) (w 0x2cd64628b25835a 0x77a346c4dd0d19 0x2f4e2c1821705f2 0x141ae83550231))))))) (q (q (q (q (q (q (w 0x1a1438a4bd78016 0x1ec4bd4be98ece 0x5f402f854c97eb 0xed40324c018302) (w 0xf061e080649843 0x2664624c6c71311 0x31ee34b899498f3 0x4d420a80af0069)) (q (w 0x3e40cf819b01a2 0x249c0fb89b6815f 0x25fa20ac28514a6 0x2ada641c6210c36) (w 0x8ac1614ab78e1e 0x371265fc0bf0176 0x7ac6074cc18112 0x1e063c08520981f))) (q (q (w 0x330e13b8271017d 0x351a66bc5330305 0x1b8c131866b0cee 0x319456685610dc2) (w 0x34362b086e084c7 0x2a121ccc3990735 0x34660ce839b82a6 0xa0268ac48b1a29)) (q (w 0x37742b4477b8ef6 0x351e0aa8d4a9a43 0x18c631886a50dbd 0x2b926a6c05702f9) (w 0xee43ff4d6982a2 0x21c5a443b9932a 0x2d26044819c8fff 0x174a6bcc251052d)))) (q (q (q (w 0x183c55e4d979792 0x37760498296957b 0x11da6f5c1531851 0x1c726f8c0810872) (w 0x16d435c4e238292 0x77610081dc9c4f 0x1d2a2f8c7450be1 0xa7442147459b1e)) (q (w 0x239e2fd88e69b1f 0x253446081b51315 0x21f40e3898a9c5f 0x395e09f8ad29c8f) (w 0xa4272cc0f91b11 0x3d438e4e5b83de 0x144465683e09cbb 0x476071811c9cbf))) (q (q (w 0x19e229cc5391b3d 0x1b144c84d9f899a 0x398e03582969cc3 0x66c0ce80f9150d) (w 0x396460f8d18950f 0x23c0a88a849a33 0x2a1e60f8d19150e 0x391a68cc14f18e1)) (q (w 0x2a1e717894d150e 0x262a5d5c3af1755 0x2a1c44f894d0382 0x391e3888e54950f) (w 0xdba2e2c5c50d81 0x313a18cc2810632 0x389c5bf86bf09ba 0x263c4c98b0d1bd2))))) (q (q (q (q (w 0xc661d7831889bb 0x352c07f81510735 0x72444f887d10b2 0x2a121cdc1c1038e) (w 0x22c23b843b1cb2 0x21f442c84990ffe 0x7040e381c9113e 0x264c4c8898f12ee)) (q (w 0x185430d861f0c42 0x313e4c58b7f921a 0xa1c2c7823d0ae1 0x1ccc07b80130032) (w 0xb241678db30f26 0x7dc18d831f0a5e 0x98c61c4019875e 0x173436589950772))) (q (q (w 0x262c1c788e5131a 0x2adc387883d169e 0x98e0668999075e 0x7b44bb8ac11311) (w 0x26543c98d4b0d9a 0xdcc1688db3027e 0x264411e8bdd16da 0x31945ea872f04c6)) (q (w 0x6415388590546 0x207c1c7898b038e 0x1d2c5638773107a 0x263447281890e1e) (w 0x3344cc83af156e 0x265c5268ac9189e 0x2a1c486894d1c5e 0x1f3a131c937123e)))) (q (q (q (w 0x1c744c482cf029a 0x1ac03c8721171a 0xcf419c823b046e 0x258c55b8281050a) (w 0x7dc1c788e5131a 0x1c3c34c874b158e 0xf3400c4079875e 0x7040e3889f00f2)) (q (w 0x2b1c0c488e5131a 0x20f440f874b0ee6 0x25dc1d7870f0d32 0x31ba03cc98f0736) (w 0x1afc28885f90936 0xee62c28993161a 0x100c2b485370079 0x1c9c2d884f90f46))) (q (q (w 0x16842f785ed0d7e 0xee424286350c66 0x2adc19b833d0672 0x161434d88e5131a) (w 0x1fec42087cd0f5a 0x173438783af1416 0xd7c1ae88e6807b 0xaa44c984dd1bd2)) (q (w 0xe6c4bb803d053a 0x72442c81c710fa 0xf64cc80790b0a 0x2b1c55b83110501) (w 0x2f741d7870f0e96 0x7b42f1803a8737 0x36cc4c987931bd2 0xb441cd829d0552)))))) (q (q (q (q (q (w 0x264411e8bdd16da 0x31943978bd5007a 0xebc472898d0e96 0x266403c85850e1e) (w 0xf43658c7a807b 0x7b648f890d16fe 0xc663ac87790631 0x210c18a83170ef5)) (q (w 0xe3c1d783190f12 0x127472f8360862f 0x20e4323845703d6 0x2c3442c8de91c26) (w 0xaa415384dd1326 0x264411e8317053a 0x161401e8c7b03da 0x262c1318b7f00f2))) (q (q (w 0x243448f8937019a 0x38bc4a68999150e 0x2cfc22d83e0807b 0x7c418d40798c8a) (w 0x64419041ed868a 0x51c7114191850e 0x7d40f8872104c7 0xdbc5b68191072a)) (q (w 0x1cbc3b98ac718e2 0x39720c8c3af0e96 0x13f42b4431981e6 0x186c11e8bd8868b) (w 0xebc400439b875e 0x660e380188773 0x312226ec6c30079 0x18041f04571829e)))) (q (q (q (w 0x1de63418ba08e67 0x1dee3288d9f0ca9 0x1c9c3c988150ade 0xce619e83390e42) (w 0x31ec168839b1cc1 0x247c49b84dd132a 0x33401e8a87121a 0xcf64a6898b0e36)) (q (w 0xa8c5b580730031 0xda414382810026 0x1dcc40f884b063e 0x7dc3a5883d158e) (w 0xe2c38d83af0c3e 0x6630d8e608027 0x12ac391823b1a31 0x194432a866d0192))) (q (q (w 0x1ecc1d78c6516ee 0x31c0e380f680e7 0x15bc11e8c7104c6 0x1c8439b879300e6) (w 0x14bc0f681f503be 0x643a5878f0ee6 0x4c26e899505a2 0xebc472898d12c6)) (q (w 0xf4543890d123e 0xe2c4c5871b019a 0x253449b833d0712 0x4e5648a4d132e) (w 0x1b0c4ca83c70a5d 0x187c0fb874b0ee6 0x1c6c06683af0d32 0x20d419c40739316))))) (q (q (q (q (w 0xe2c1d7831b078a 0x53463c40c785a2 0x8f463885710e46 0x1e4c40a877b0ade) (w 0x7c40ef87210e4e 0x2b1c3b980c703ea 0x64632874b16ee 0x1b0c4ca8c7b05a2)) (q (w 0x23944c6896300e6 0x1c6c06686d7075e 0x1a6c1c4838b1316 0x24dc4a6833d0026) (w 0xf4543890d123e 0x15bc33786508027 0x191200cc7d303be 0x136c03c403d8bee))) (q (q (w 0x1d243da850480e7 0x5c4151828080f3 0x181469340c78eca 0x37ea064c6450c8e) (w 0x77e06481718936 0x1b6a140c05d017d 0x27541968e0b1a62 0xc0c65143398412)) (q (w 0xe1c37843039b22 0x8bc64a433d8a66 0xe263fb85f486d3 0xf162d18a2f1b29) (w 0x2a12255c06b033d 0x2a040cf80ff0092 0x2164080830f1c4a 0x724460889f10fa)))) (q (q (q (w 0x4c0da81c1038e 0xcb2009c94d1316 0x2f4226ec2ff060a 0x3832282c6210846) (w 0x283c529457183fa 0x19ac4574605847a 0x2cdc4db466d9156 0x14dc4d1466f9492)) (q (w 0x1704494472793a2 0x14dc37047379b72 0x1d963658b168e93 0x26023c9c0990535) (w 0x218a3d1c6190c1e 0x1ece6888857090a 0x191a101c5370405 0x1ed624c85c1057e))) (q (q (w 0x9143fbc2b3052d 0x2e6449688729003 0x2e645f28876906b 0x21dc1d98870915f) (w 0x1466006851890e3 0x2396342835d0d75 0x1a6430f81f71589 0x247e347874a91cf)) (q (w 0x24a631086151301 0xcb2496c2a91915 0x1c4429493783aa 0xecc55249899296) (w 0x14dc42d498d9642 0x32c469485b90d2 0x264638e87f08197 0x265e4c5871b1299)))))))) (q (q (q (q (q (q (q (w 0x26662c1857f0d4d 0x283e44a86931159 0x1e62517c5b50d7d 0x112e36e86e10896) (w 0x60a140c2bd0501 0x11f4061479980ba 0x293624c82809493 0x1e62540c05f02fd)) (q (w 0x37640fd47998756 0x3a40bf4a8788be 0x4ca562c545156f 0x76449b4ac981ce) (w 0x2c361128332926f 0x34f2590c00507f9 0xb7c7224b3786ae 0x15c05d4b3f86a6))) (q (q (w 0x2a1e543818296db 0x2dfe34b82d10f9d 0x211a5c6c1c11141 0x1f125ccc1c10392) (w 0x11fc1a24bd181f6 0x148465e851e868b 0xd7433f86ba97b3 0x24741a0898497cb)) (q (w 0x22560e088949893 0x34004800f102d 0x263e59c898e989f 0x2ce646886911191) (w 0x2fa0cbc153032d 0x5fa63cc29d00d6 0x1c8a139c3ad04e6 0x2c3409d4c8b829e)))) (q (q (q (w 0x322e0a68c8a961b 0xd4264ac66b1a65 0x6a444c435195a2 0x327e11e8c9e95a3) (w 0x146265ec15d1549 0x1a5c3fc4d1184ce 0x36e4004800d001e 0x349e34b88b69a33)) (q (w 0x1a544924d3d919e 0x1f8449549258d2e 0x7dc67247e1924a 0x270472a89c49b3f) (w 0x1a4c4904db3936e 0x6cc42349219346 0x90446649a38352 0x2dc058845e8483))) (q (q (w 0x24bc34989d08163 0x268e4d18bbe925f 0x2efe49a807b1171 0x36e64c082ab10ad) (w 0x268c4628b6f1145 0x2dbe4148be29347 0x37ee44381c712b1 0x388e0da81af10ed)) (q (w 0x220a6f9c1b51be5 0x2d92439c8730d32 0xd546c54e558752 0x21ac0e288469b17) (w 0x6ec62741bf837e 0x13fc4e84c4f889a 0x6cc6fb49d1911a 0x21240d788449bef))))) (q (q (q (q (w 0x6ec4544e599bee 0x1b2c4ab4e5d910e 0x1a9a730c4231cbf 0x20f44ff882d0c56) (w 0x30b600f8c2c9ccb 0x76a733c45100a9 0x26ea734c10f022e 0x273a735c68f0d22)) (q (w 0x57c2984e6d8d2a 0x273461c89c89cdf 0x19b450388a49ce3 0x356621d8d588cdb) (w 0x29a4691802902d5 0x39ac73689bc9ce7 0x39ae73889ca937b 0x3932736c3f309e9))) (q (q (w 0x2d8a726c00d0012 0x39d62d18b639416 0x24e273bc3f31455 0x1b6470248ed91da) (w 0x168c50e88371416 0x15a236cc4850d22 0x14dc42087cd1cca 0x21fc30a868f0cd6)) (q (w 0x223444588871112 0x87e10f874290ff 0x78a3a1c0fb186d 0x198c2784c3798ae) (w 0x3652702c1091c8a 0x123e2d1848f0556 0x1d1c1ec85ef0e01 0x19d433b834f0eee)))) (q (q (q (w 0x345440c8a0716c6 0x1a4450587fb0b46 0xf1634883c4869f 0x4ca1ecc5e50b55) (w 0x179441645ab81c6 0x81411685988bdf 0x1d1e5f189a08e03 0x237a3bbc15315a9)) (q (w 0x115c66148df80fa 0x3072303c6090c0e 0x19ac50e4ad580fa 0x300e6018c6a983b) (w 0x12404f8d8315e1 0x39960a9819a9987 0x4540cd8cc3033d 0x39e608581e29987))) (q (q (w 0x106273dc0910341 0x26c71c42318462 0x387e08a8e1e8833 0x2f4a1e1c1030785) (w 0xebc1b84bd3839a 0xdce1d7837286e3 0xdba1bac3af06e9 0xebc529436f875e)) (q (w 0x14be34b852e94a7 0x14e2487c559121d 0xebc6da45398aa6 0xc7634b831c9b6b) (w 0x7b268ac70b1a29 0x1c446ea41ed8d26 0x18161d786049bab 0x123a1a2c7130689)))))) (q (q (q (q (q (w 0x15fc2d8448f8e22 0x1d460e787508b63 0x390a270c3af09c1 0x1a543a64e3981b6) (w 0x1e061d787808e9b 0x17c2057c007015d 0x1bec18b45f18b02 0x24b6310892c862f)) (q (w 0xe22473c3bd11cd 0x44473c43898b02 0x31c61d78c709c87 0x1d82312c7030c49) (w 0xebc20a47618c42 0x7460e88b6a882b 0x1d12101c70d0405 0xebc47e4745875e))) (q (q (w 0x1d763f0875c91fb 0xde23b8c1e70ee1 0x1c4c69043798ab2 0x66347801896d7) (w 0x344a00ac3b30029 0x18444f34d138e32 0xc761d7831c93cf 0x37520f6c3bd03d9)) (q (w 0x15541a24d218c22 0x15563868748868b 0x24b2386c5591bf1 0xebc64f47498e32) (w 0x10563558414925b 0x77a55ec70b1579 0x154c10141df857a 0x154e2ac8bd88407)))) (q (q (q (w 0x15f22acc3dd1b81 0x14622beccdf0046 0x32cc37b426b84d6 0x1cbc1b84bd994da) (w 0x9e45784c9f8f86 0x66c0cf80491a1e 0x17944d54cb3822a 0x375636289aa9b83)) (q (w 0x34826fccdeb154d 0x30e43ba4e799682 0x6ac4234e7d96c6 0x26cc2a181fe908f) (w 0x21b273fc9b1135e 0x68c4234c5198a2 0x7f457a484798a2 0x26e430e898095eb))) (q (q (w 0x39f471d49db93b6 0x10143544c5196c6 0x26a430e897a880b 0xa5c2ec871e9cfb) (w 0x38fe0498e3e8bb3 0x39d2628cc511cd5 0x1b2c3374e6b8c22 0x81c0478e109ceb)) (q (w 0x5a417283330fc6 0x163a3f1c1151c3e 0x11f41f18be70faa 0xfa23eac47708f6) (w 0x12c464043e98f3a 0x15c60f485708f3b 0x294a708c41d00a9 0x6dc4244e1f958e))))) (q (q (q (q (w 0x6de423888f10da 0x2872423c61912f9 0x233446888c900ca 0x32e665c8c8c9d03) (w 0x2aa741c2c71259 0x5a46594e8585ca 0x916122851882d3 0x250a28ccc071c61)) (q (w 0x251c4a0893d183a 0x3a1e0fe8e0a9287 0x35e2744c2e90155 0x168c5a94d7980fe) (w 0x27444fc88191112 0x314450584ff13ea 0x71444349d1937a 0x27e60878aec93eb))) (q (q (w 0x21fc615834d18a1 0x2c3c52386d5033a 0x2a941a6886e96a7 0x3a2e523807d18a2) (w 0x214a711ce231bdd 0x7140e3819d00fa 0x26344388b1d02ca 0x89611282109d1b)) (q (w 0x3a3e4af8c1d12b5 0xd34748c1c510a5 0x2d4c43f8e8b18a2 0x3a3440e8e230daa) (w 0x21fe4888b0f148e 0x388c5a9c1611709 0x3a3c4ac487f90fe 0x30744444e8b92aa)))) (q (q (q (w 0xd34443888d1106 0x24444268c511d16 0x21fe5878a4710fe 0x2d52746c3a30709) (w 0x21ba5aac46d0392 0x5946158e8f838e 0x2d4c7118b55033a 0x19ac5034b539c46)) (q (w 0x221c44688831112 0x2d4c43f48879032 0x282c1a6888690ff 0xd365878a4713a2) (w 0x21d649881c710e9 0x71c1a686111105 0x37ec43a83af1d16 0x4a1a6cb0f10fe))) (q (q (w 0x2faa1a6c34d0d9e 0x183243fc2e5021e 0xa5c6be847704e2 0x221e128843b0126) (w 0x2bc24e8c66b0405 0x388c61381151956 0x3745364a07869a 0x67c0cd809b16aa)) (q (w 0xd345038e23022a 0x66c024898c869b 0x2c740808ae7033e 0x291e0808e0e940f) (w 0x40459d8af71021 0xe044ac83b500ca 0x4045aa819e94db 0x2d1c02b8e1095ef))))))) (q (q (q (q (q (q (w 0x2264126815d00fe 0x257c4ad8aa512ae 0x2eec1da81a912aa 0x2cf43698af700ca) (w 0x2cec57b4cab8702 0x281c6558a6c9677 0x2c341084a07869a 0x40427c83810666)) (q (w 0x291c5424211963a 0x291e1c08b3d0fc6 0x15b41f184a50abd 0x13d427885a30cd6) (w 0x257c4ad89570212 0x1941da894d12aa 0x29b438186d3148e 0xd3450384f90422))) (q (q (w 0x1f4460e89008423 0x2afc69b4a078ff2 0x32745034a47967a 0x8441a68101148e) (w 0x291e07d8a4694db 0x23244678c1d11a5 0x3a2c53681b5157f 0x37ac4664a6d8422)) (q (w 0x7240da88a910c6 0x291c53688110382 0x29b61088e8b069a 0x2afc586cae715ed) (w 0x844745834d036a 0x2cec4664c1d94da 0x19bc73881b5066e 0x3a2c5368c1d0da6)))) (q (q (q (w 0x2faa536c211069a 0x2cee08484f11a2e 0x257c4ad894d0cd6 0x32760848af0983b) (w 0x23bc4b583990f35 0x1dd42d785ed03fe 0x18cc2bf8e3b0b46 0x30721ccc2a90c6a)) (q (w 0x159c1cc45af89f2 0x207427e84fb0ac2 0x2ddc2d78a0b0ff6 0x264a1ccc9bd18ca) (w 0xe6472889c91676 0xd344888c6516ee 0x29b427c8211137a 0x19ac2f284048733))) (q (q (w 0x257c4ad89570b46 0x25244a988dd12aa 0x26ec3a98d20880b 0xf6468a88fb12e2) (w 0x13ec2c186a30cd6 0x1b4c33743d989fa 0xf6633b83d88b5f 0x23cc4b682f719b5)) (q (w 0x1b7467986e11b66 0x13f427d83d90bde 0x282c41488190ff6 0x10140da88d3137a) (w 0x1fec2b3856109f6 0x26f450588291032 0xf662d78b0d0da6 0x19bc4e084a51a69))))) (q (q (q (q (w 0x264c369810909e2 0xf644dc8e511392 0x84453684f90732 0x846367834d137a) (w 0x66c0cf8049140d 0x6d455f81011c4a 0x28f21ccc1c10cda 0x6d41b988cd027e)) (q (w 0x14fc530823707b3 0xe3c37086a70a82 0x25bc4e689b91ca2 0x31441a4839911ee) (w 0x20741a689431d16 0x1cbc50588291032 0x21344de89110e96 0x7bc5c443998422))) (q (q (w 0x2c7c33586530d52 0x25544af895b0b46 0x16be4f68958880b 0x42427a8e7309e1) (w 0xd341cc84f90026 0x38dc6a743998422 0xed403286dd8202 0x4a3a9c3af1262)) (q (w 0x1b444ce47758212 0x26fc4dd86250a6e 0x2bda312c66f0c22 0x6d43368abf1c4a) (w 0x189450588190382 0xe643a98e8b137a 0xf62312c34d0422 0x1a9c36f8a6104be)))) (q (q (q (w 0x1cbc1a485410a7e 0x31440ff88191052 0x23dc4de8a0b0e96 0x272472889b912de) (w 0xf6674589cd071e 0x6d44548e251199 0x276c44388110382 0x3a2c31283d90cde)) (q (w 0x8441cc87531286 0x37c69143d9869a 0x19ac686453f866a 0x26fc49e89bb071e) (w 0x2ddc40f8405163e 0x319441e88191052 0xf8c25289bd1416 0x13c429f81ef09ea))) (q (q (w 0x1016009810909f2 0x39142ff8353001d 0x2bc459980df07c2 0x19bc4ed888707d6) (w 0x13d43a98579080a 0x13e4278853f03fa 0xf64009834d0212 0x2332202c3990422)) (q (w 0x147c06e814b15a6 0x20a44438a971022 0x14dc101855513b6 0x286c4e086d11342) (w 0x250472889c9071e 0x10144ac89cd1372 0x12941f1853f03de 0x4c08484f109ea)))))) (q (q (q (q (q (w 0xe643a983d909f2 0xe66108834d137a 0xed40328cb515ed 0xebc42683811262) (w 0x20fc2f28e5e87b3 0x1a4456e834f1682 0x23744aa895f1262 0x3672202c94912a6)) (q (w 0x28746908635091a 0x1fec2d189dd13be 0x150641e881f1416 0x23246138deb0fa1) (w 0x366a2aac8a510be 0x261c43488d30116 0x18d41a584850a82 0x168c50587fb1cd6))) (q (q (w 0x6d42aa85418d22 0x101415481c10392 0x244440e830f023e 0xd34108839907b2) (w 0x179410d8e78880b 0xd3c3488e6b15ba 0x25544af893112ae 0xd3e4a4895311ba)) (q (w 0x72473583cd0a81 0x40471b4541836a 0x17fe42f88c90af3 0x6d42ff86910a81) (w 0x1b2c73a834f0392 0xf6408f830f080a 0xd3e1a682110732 0x309c1eccdeb1021)))) (q (q (q (w 0x6d44548863119a 0x2332202c1c10392 0x7240da88630af2 0xd3c4ac84050a83) (w 0xe04702434f869a 0x7e40a6871c880b 0x345458f851f15b2 0x21045a08a190f82)) (q (w 0x168c56e80390a6e 0x24c4552894f0d22 0x254c46e895512be 0xf142aa41f99292) (w 0x159c0e081c9036a 0x20740fc85558552 0x359c27e84fb1222 0x12dc27a83e3094a))) (q (q (w 0x4c202810909e2 0x8441cc834f09f2 0x11f46d841f9869a 0x30f466e841d1296) (w 0x1a442d18537187e 0x25544af894f12ae 0xe3c29b8be289f7 0x15e649e899d136e)) (q (w 0x6d457b8cdd1195 0x20a42bc85a30ace 0x159c64b45799416 0x26744db85370bca) (w 0x15e4348869f0d42 0x7bc33183348af3 0x1a4441e881f163e 0x2bc427d8579137e))))) (q (q (q (q (w 0x359c0fc86cb1cea 0x12dc27a83e3094a 0x4c202810909e2 0x8441cc834f09f2) (w 0x173c2c441f9869a 0x20a440f86a30dc6 0x30fc505883d0406 0x14dc3658e751382)) (q (w 0x25044d08691071e 0x7e44ac89cd1372 0x129425b83e3080a 0x4c08484f109ea) (w 0x8441cc834f09f2 0x71c43841f9869a 0xd365868b528423 0x21d21a7c6c903f1))) (q (q (w 0x24c41da80650dba 0xe661d7834f109a 0x6a444c81591979 0x2f421dacc2b1176) (w 0x55440b44058202 0x1b0c0b544fb82c2 0x173e04086288af3 0xc42ffccef0f31)) (q (w 0xf82312c0bb197e 0x125c2498cef156e 0x189602b80810c4a 0x13d229ac5350be5) (w 0x108c29a80f1191e 0x2f141f1894d07ca 0x252c0c9848508d2 0x52c44c862517f6)))) (q (q (q (w 0x30a471188bb0352 0x1cb43d6848f10a6 0x282c42087c70ff6 0x2554498894f0d22) (w 0x244436b894912a6 0x30a44224535903a 0xf1446445f3947a 0x223c31288bf090a)) (q (w 0x71c2f98e231776 0xaa40e081c9036a 0x14d640e89110a6a 0x30a42f9ce9110ed) (w 0x1b1c29a4625947a 0x14d61a7839903f2 0x4c43b810915d9 0x602314c4f909fe))) (q (q (w 0xc467787991caa 0xeac0be466d805e 0xd4c1ab800f00ba 0x2264071866d0266) (w 0x2eec45d80fb0352 0x7e45528b851c46 0x352c471469f8a6a 0x3a350c7c50022)) (q (w 0x33bc3cc81810752 0x1a8e071802f0062 0x2eec44780fb0b56 0xcdc3508b851c46) (w 0x1a441e28b63090a 0x1a861e285670b46 0x21bc3e284050335 0x2e1435088c88dbb))))))))) (q (q (q (q (q (q (q (q (w 0x7240da81c70dba 0x14d434f82a90382 0xe6440e891103f2 0x13e427880128a6b) (w 0x4040dd88768d3f 0x1240a9819f1132 0x388c3ba85788d43 0x4a3a9c00b0d42)) (q (w 0xbc71c483f9966 0x20fc711816f0b56 0x2b4445d483f81aa 0x21c60b1815b109b) (w 0xcdc247883f10a5 0x21c45058b630ff6 0x2a9406a80dd0d3e 0x255434885a30ea6))) (q (q (w 0x2f23a9c81d1222 0x303205ecc63044a 0x404435416382c6 0x1dd4711483f82a6) (w 0x71c0e08579107e 0x7e41cc834f0ea6 0x20722bcc5350016 0x101443745558aaa)) (q (w 0x2e2c1b8440581aa 0x2b1c3978b71050a 0x1d2c19b83c7090a 0xaa43488e6b078a) (w 0x1dd603581b50392 0x1dd43e881511149 0x10140e0813f033e 0x1e7a202c1b5038e)))) (q (q (q (w 0x1336290851f099a 0x1f14447815b1185 0x1d1411d823d099a 0x1214245848d0f82) (w 0xf1442083c70aca 0x22e44638e811cd6 0x15e420288c91672 0xaa409f89110aaa)) (q (w 0x1d4c0da81c1103a 0x7e41cc834f0a6a 0x233471283d8869f 0x7240da88a910c6) (w 0xd3e1a789590382 0x1542fe80b50945 0x24c14b847713c6 0x276c128843b1afa))) (q (q (w 0x1b1433743d98cde 0x122e64e886e880b 0x7840f2811f06c9 0x223a245c48b126e) (w 0x123642681c1036a 0xbfc1808c291a9a 0x2cac735430185de 0xcbc0f783370b1a)) (q (w 0x207c2d183011a46 0x2d92266c691107a 0x17fc56f45358bfe 0x13d42868535036a) (w 0x7bc0fe858d07c6 0x388c084848d1776 0x18d414e8e0a8aab 0xccc19b8e6b0ace))))) (q (q (q (q (w 0x4242668b3f0aaa 0x20f43fd881f0026 0x1b2434885a31416 0x2b845dd8e2307b2) (w 0x13364f8895487b3 0x1b721eccae107b2 0x2a940da8579838e 0x155419943d987b2)) (q (w 0x2e1471180fb0e86 0x1a7c6b3853e8bff 0xd4c735855509f2 0x207c00985ff066e) (w 0x1a4430885a3107a 0x13345c28e2301f6 0x7e41ec8b850d92 0x12321ecc34f0732))) (q (q (w 0x15565a98b0d02ba 0x54c0e081c710d5 0x17fe0058af70d42 0x255c4a783b71295) (w 0xf1c3e788b8876f 0x1b1425283b7036a 0x16341f184f708f6 0x391419982c703de)) (q (w 0x1b767118109066e 0xf8c14e8e5b0b19 0x13e42b384f50c6a 0x4c08486dd1cd6) (w 0x20f43fd87c1103e 0x1a442d18a0b1082 0x12340af84cd1c46 0x13c20285550bfe)))) (q (q (q (w 0x101609f80510092 0x374712809b17b1 0x2d642458163033e 0xf64202834d0026) (w 0x58e0fc8399069e 0x5641a6c1b50f89 0x2a922aac48d076a 0x288c735434d869a)) (q (w 0x37434f84cd0d22 0x15541a680db01aa 0x7e41ec840502c6 0x3a3a0b1c34f0732) (w 0x2ea0fccaa515ee 0x359c6b143998062 0xf665998a0307c2 0x58c4ac85411bf5))) (q (q (w 0x23d44874163869e 0x199c361868c869f 0x38946f58824880b 0x6d4456886711a2) (w 0x58c4ae81c10392 0xf742698e2082c7 0x124403444d3898a 0x255430b895680d3)) (q (w 0x17fe0298d648a83 0x209a346c07f1b89 0x1bda36ec7d10c2e 0x2bbc52e44d389a6) (w 0x2c2c1f047539176 0x3a1a426ca6b0eeb 0x17ec41148718572 0x257c36289569047)))))) (q (q (q (q (q (w 0x1b7c2d08d76910f 0x29a40b5488f8d4e 0x211e42389b691df 0xce2e180330835) (w 0x24c22e1cba108e5 0x2a1247bc3af1842 0x18744bf448b8916 0x232a423c8470c2e)) (q (w 0x1c7a47dc8c90c2e 0x2aa4a1c0510092 0x4041084971880a 0x84658e86250336) (w 0x21160e481c71089 0x189631281011852 0x287c4a6499d9c5e 0x26764ce819b1373))) (q (q (w 0x26ee5878a3d1371 0x34ca245c99d0915 0x2e144dc499d96ea 0x2e144c6448b8916) (w 0x2a92108cb1d0422 0x2e140cd86250af2 0xe3c10145798312 0x22ec46988b916ea)) (q (w 0x2d92312c8c3119e 0x2eec6eb898d836a 0xd4c18083309373 0x2f401789b90ce2) (w 0x20452680bb017e 0x134c02b84990bfe 0x4242468bbb069a 0x257a05ec5791c46)))) (q (q (q (w 0xe1c4ad894f13a2 0x2eec3128c01036a 0x126460249c9891a 0x175c21188bf14d6) (w 0x22e401d823d0bc6 0x187c4618b291196 0xd5c28685348077 0x19b42d5813506a6)) (q (w 0xea1abc0e30212 0x1b140da8c6517aa 0x38c59989c906ae 0x122c08480bd10fe) (w 0x2eec24684cd0c3e 0x84440e85791c46 0x13ea01dc9bd02c6 0x2f61da81650382))) (q (q (w 0x67c0e081c7107d 0x2bc21dac0490d42 0x122e1da8b59184a 0x5742aa45358076) (w 0x19b60098555891a 0xd34269849918ad 0x309471181091776 0x14d4711866d0212)) (q (w 0x1bda01dc1630076 0x147c20e84a51b5e 0x173a29ac53718aa 0x1b0c4af466d8932) (w 0x52c41fc5350d43 0x1eec498894f1176 0x17ac063487f98ca 0xe3c30f823d0736))))) (q (q (q (q (w 0x1b8c0a68677051e 0x234c1c785350406 0x282c414864b0196 0x31943dd874b158e) (w 0x230c01c861f0d22 0x2132063c8bd118e 0x1b0c063428f8932 0x21fc063c1b51172)) (q (w 0xc3c1a680130212 0x1a445dd8e2302c6 0x14d62bc84cd0c3e 0x38c07084bb0025) (w 0x1b3c29a82e901f6 0x15e440e8e23091a 0x253a108c03b0422 0x31c0848163107e))) (q (q (w 0xc3c1a680130212 0x2eec711813f02c6 0x1a4430f8c650f76 0x4ca063c555099a) (w 0x3445328331044a 0x207406380db01aa 0x8442458e23163a 0x55c591403b8076)) (q (w 0x2e1c2bc83b5154a 0x346363895e818f 0x388c009810917d5 0x2eec1a686d50602) (w 0x388a108c03b018e 0xcca180c0c7148e 0x30e419b85ab044a 0x256c31486c712be)))) (q (q (q (w 0x2c7440e84cd0c3e 0x31c2468e2301f6 0x89601d82110602 0x14cc37b842d0a61) (w 0x7fc25c89f91406 0x1b1c469838f0026 0x8940da88cf1172 0x388c10880fb0602)) (q (w 0x2c7440e84cd0c3e 0xec366803b018e 0x57c0ad834c8423 0x31c2468211044b) (w 0x15b4560403b8076 0x256c4a789571296 0x2ca456088be8423 0x8440da88c31196))) (q (q (w 0x84436188388423 0x17244238c6517aa 0x2fc01888f70932 0x11411a8247049a) (w 0x1a3402b807f1af2 0x13342468e2310e2 0x2cf2108cbbb0576 0x15b464a42478702)) (q (w 0x256c2a0895712be 0x2ca44ce43018d22 0xc040da88cf11f6 0x1b2407084a5048e) (w 0x133434886d305ca 0x388c1a680e301f6 0x29843534247891a 0xe5425284470d3e))))))) (q (q (q (q (q (q (w 0x315428f882d0726 0x132429b866b03fe 0x23744a489c912be 0x253c498814b12b6) (w 0x1eec50588191176 0xc0647b869118ca 0xd345dd83570025 0xcc62bc848d1c46)) (q (w 0xf642ec8ba30c85 0x23424c89fb08f2 0x150430e894b06af 0x2eec15d83310602) (w 0x388c1a680e301f6 0x1a441088247091a 0x58c01d8579099a 0x108c2528c428603))) (q (q (w 0x232c59488bf0dee 0x4c3628b33051e 0x18945a787bb17aa 0x3ec5dd883d18ca) (w 0x230c47b8e23069a 0xc040da88b9119e 0x13343488211048e 0xa3e0b1803b0af2)) (q (w 0xa3c47d83571629 0xaec7118301036a 0x1a44108834d1776 0x15e40b1803b099a) (w 0x11542e48642851f 0x9d40bf854d07b6 0xd4c60083ad00ba 0xcd419784b503fa)))) (q (q (q (w 0x1b0c36782e901c2 0xd3407d80e3051e 0x133415d86910422 0x15e47118bbb091a) (w 0x3162108c1630076 0x67c044828f9732 0xed40fc80d502a2 0xc06716834c83f3)) (q (w 0x29bc098808d0181 0x13dc27886f71666 0x37400982bb0156 0xaec18080db01aa) (w 0x7e47118bbb0aaa 0x2ae0b1803b0422 0x2b1405f80311035 0x1a3402b807f008a))) (q (q (w 0x1b3c12341f98576 0x388c5dd848d03f2 0x58c01d80ab018e 0xbc4118a5e8423) (w 0xcdc2b685ab12ae 0x1a443358c390ca2 0x38416e80d1058e 0x4a068c0e301f6)) (q (w 0x2d3c06882478972 0xb62068c691107a 0x18744a5808d0932 0x18a44ad80d10a82) (w 0x223c24c86f681a3 0x2dd4469838f0026 0x3ec34882bb0d8e 0x233c6da88291032))))) (q (q (q (q (w 0x23dc06881b51172 0x2eec24681f9069a 0x8440b1803b1c46 0x91c05580c7099a) (w 0x2eec24681f9069a 0x8440b1803b1c46 0x26ea123c0ab018e 0x23ea16cc4f913f2)) (q (w 0x3440da82470da2 0xb6410888f7099a 0x2eec24681f9069a 0x2ac06381631c46) (w 0xba407040d18076 0x3ec07180d1097a 0xec0b181f9069a 0x31c2468bbb1c46))) (q (q (w 0x31c24682250156 0x12646f8403b8156 0xa6c11482448157 0x131460440c78532) (w 0x15f2068c00707ea 0x59c73d41f9800e 0x89604d8a0c8423 0x11e2122c9430339)) (q (w 0x10341fe4247809a 0x20140ed8b0485b3 0x306a180c3f31b02 0x44c66a43319ca6) (w 0xed60868d7286af 0x1ff21ecc005087d 0x29c433342b18562 0xfd633e84b10d76)))) (q (q (q (w 0x16d42cc82211c25 0x137c333440d8ed2 0x9345e7448b89aa 0x12f621f847a896b) (w 0xf3a29ac1131bbd 0x59461445798e56 0xd3e1a7870c8afb 0x122a2ecc8af1231)) (q (w 0x27022f5c6db03b6 0x267a312c7a30c26 0x1c2454646298e8e 0x1a7e70a86448c87) (w 0x1cae011801f09e9 0x13d433185730669 0x190c487457389e2 0x22fc46588d115b6))) (q (q (w 0xeec36587651186 0x122a1ddc0cd0d9e 0x1adc2c883f501ae 0x135427884ed0d9e) (w 0x22fc61e88ca87eb 0x52c28f448b9186 0x1a4c61e4643819a 0x1e8e51089568e8f)) (q (w 0x4542b947fd9356 0x246434c89549037 0x13d439583fc9047 0x252a41fc11514ba) (w 0x21364bd88570392 0x209c47487471049 0x12ec39581531b52 0x33b40cf819b094a)))))) (q (q (q (q (q (w 0x19123a3c6cb0206 0x1f0c2f1878d1b1e 0x3341c7851d0e62 0x2a5c5b3846a8e63) (w 0x210a43fc0cd1612 0xe3c3c488291992 0x12944f2887e911f 0x21fe41a8731111e)) (q (w 0x21dc4a884ff16c5 0x33457f85d912ba 0x2484211887e89ff 0x13fc41a888f1416) (w 0x13fe3a387fd0c32 0x153c299881b109a 0x1b2c62085a1075e 0x176606686c30ece))) (q (q (w 0x14640cf8da31b9d 0x14660f582c1180e 0xcd40a98bfd03a9 0xd823a3c115107e) (w 0x191428c87471832 0x19642a686bb08b6 0x382425d84d50cc6 0x176465b85c10b7e)) (q (w 0x1b0c620854f0d9e 0x38dc40e45198d96 0x71c50583c31906 0x2474624888f0d26) (w 0xebc4bd894b130a 0x1b2c27f85d9819a 0x1b0c3a78deb075e 0x13fe2d0881b019a)))) (q (q (q (w 0x16f411e8317068d 0xebc4bf894b123a 0x1cc22dec0cd108e 0x2a9441388e90846) (w 0x330414e881d0b7a 0x116c12a83370c8a 0x300c2a681df0d76 0x129425d84d50cb2)) (q (w 0x1d9c27f8cb71c12 0x14cc62085191bd6 0x1b0c2a786cf0d96 0x4342f544ff8a6a) (w 0x156426a8deb09e2 0x14d427f84550a9a 0x243a27fc6c30a9e 0x108c5848a9719d2))) (q (q (w 0x7244af4519819a 0x16f643489b30ab3 0x37ac29a83b51201 0x153c27f85bd0bd7) (w 0xd6c2b944ff8d86 0x223a2b9c1091c0a 0x2b3c34987319416 0xebc4a889231362)) (q (w 0x37bc4624747819a 0x206e27f8bba8e9f 0x20d672c8bc31101 0x23445058341111d) (w 0x1d9445d88b71bfa 0x31923b2c0cd075e 0x1d1c3dd81b515fe 0x52c1d786190e1a))))) (q (q (q (q (w 0x6d44ab487f819a 0x6d44a748af9356 0x186443f874711ef 0x1d9c3658765115e) (w 0x122a3b2cbb30d86 0x190c4a7448b9bfa 0x1d6c3ac87bb111e 0x2074245807b082a)) (q (w 0xcdc322829d0576 0x19642a686bb08b6 0x32dc70484a509aa 0x1b2c2998c410eca) (w 0x1b0c3b3881b075e 0xd3a245c4ff1766 0x23dc4cd434f8296 0xfd41dd88af069e))) (q (q (w 0x137c2768c8107c6 0x115424e854d09aa 0x14cc5d9848b08fa 0x206c27f86cb0d86) (w 0x31042b9874e8777 0x253a1fac6cb0d86 0x137e4cd848b8aba 0xfd47118b2512a1)) (q (w 0x1b2c3618c410ae6 0x2eca1fac3bb09fe 0x1ff43a784df069e 0x13b427883e30212) (w 0x11f422a854d09aa 0x1b0c29983bb07ea 0x257a1ddc4ff0d96 0x26cc1fac8d3036a)))) (q (q (q (w 0x1b0c27f83bb0abb 0xe3c71a82b08777 0x25444d689ab10ba 0x7245f188628563) (w 0x2b844eb44ff871e 0x25645528be702a6 0x14643fd882909fe 0x1ecc5ab8b730a6a)) (q (w 0x2dba27fc84d0562 0x12141c785198a32 0x20445528aa7104e 0x13fc6f588e311d2) (w 0x1b2c29983b50a6a 0x13fe36183bb0a9e 0xe3c2ad8aa317c5 0x266c4d58809118a))) (q (q (w 0x14622b9c951135a 0xe3c0da88cd090a 0xe4c2c385b08a33 0x2f8c12d821d0806) (w 0x2f9c62f85d516d6 0x2f243e3882918ca 0x2a5c3dd834f1682 0x156c24285e50f7e)) (q (w 0x146445d895911ba 0x87606683af0846 0x232a201c8f71185 0x100c10e8519915e) (w 0x13fc2b98bb30c4a 0x1d9c1dd86cb0a66 0x17ac469421d8d86 0x257c0e481b510d2)))))))) (q (q (q (q (q (q (w 0x1b0c2a7821d1366 0x1ac6dc84e0843b 0x2b8471887b3103a 0x260447181531bd6) (w 0x27d21ddc97b12fe 0x37ac0cd88630206 0x236a270c81102a6 0x1b3c1da8deb0a6a)) (q (w 0x13fc0da88b889ff 0x153c49881c910a2 0x1b3c361821d1276 0x119c5a5870c843b) (w 0x108c30c8b09152e 0x15cc4d944ff819a 0xad400a881c8a6b 0x32cc2c2882b066e))) (q (q (w 0x1d1c6028b3f061e 0x23ac4b3864b0a2a 0xe3c3b386cb1356 0xa744a886c31366) (w 0x25e434c8730802b 0x1ad44d48cb31246 0x1cc1168015196e 0x115422d86191882)) (q (w 0x26ac3b3895107b6 0x1b0c299854d1366 0x25ec1d784db0d96 0x207200ac0cd043a) (w 0x1c34282813f1692 0x2f8c4148a970fca 0x26b4158838f0bca 0x26cc4cd89ab12a2)))) (q (q (q (w 0x1b2c3618533002a 0x68c45d401592f6 0x20720d1c89910ee 0x1cc3c082bb047a) (w 0x2eec22a838f0296 0x26ac4a88809118a 0x14cc2a689b31336 0x21aa158c0cd09b6)) (q (w 0xac429a455b835a 0x1b2c3618533002a 0xe5c3c04015843a 0x51621180cd028a) (w 0x1754386836b17c5 0x282c5e487c11052 0x1c2c1d78add1082 0x1762158c0cd0bca))) (q (q (w 0x21ec2d4850f167e 0x21340e38deb057a 0x30c436589871296 0x1c344a745358d86) (w 0x18143ad838f0f76 0x3fc430457394a6 0x15cc4ab88270392 0x54c0a88b55103a)) (q (w 0x67c0cd806b027e 0x71c41145738206 0x105440e458790e6 0x674086806b16aa) (w 0x1c343d145b18336 0x2b1c2d8813f0916 0x161c420874b0f82 0x32dc35a88471966))))) (q (q (q (q (w 0xebc29985730a2a 0x310461883db0a9e 0x33426d854d08aa 0x40c5af89008917) (w 0x21a44468deb01fe 0x122c4af81c9038e 0x1cc14e822d0a6a 0x153c36585331882)) (q (w 0x87426d854d08aa 0xeea245c6c3002a 0xf0c07f819b02a2 0x21340e38deb10f6) (w 0x18a21ddc9871296 0x245228ac94f071e 0x13845aa895901fe 0x66c03581511166))) (q (q (w 0x13860818573033e 0x12142b484ff0f8d 0x108c2708dfb09ff 0x33ac41944e1819a) (w 0x268428a84850a6b 0x2d7c4134515819a 0x22146f580ff0206 0x255c0e481c710c2)) (q (w 0x138627c851509c2 0x271c4d284ff1399 0x14cc24583bb09c2 0x8742a784f90d96) (w 0x33436180151862 0x26e459f87648777 0x2eec71182bd0a1e 0x310403983f5045a)))) (q (q (q (w 0x153422a86cb0a66 0x1b0c00a821d09b6 0x14d45f143f58776 0xe3c0da88cd090a) (w 0x121454c448b819a 0x122c4ac88bb09c3 0x145428c80cd0846 0x234c21184e08917)) (q (w 0x122c4e389a5139a 0x30c41dd83f51766 0x13e436586c30a66 0x560668015043a) (w 0x65c07f815111b5 0x72408188510336 0x153c49d893110ea 0x87636786c3002a))) (q (q (w 0x22e449881b51275 0x1b3c10e80150777 0xf6c1ee854c802b 0xfd651889aa843b) (w 0x2202245c67f1935 0x255a270c8451476 0xa1a27fc94b0c32 0x3340fb86990ebe)) (q (w 0x1456201899a850f 0x14d64a5861d12a9 0xac22a7c5c11911 0x33466242b18846) (w 0x16c63348c1a8ae7 0x17564be86991239 0x17664db8699124d 0x39122f5c0d711fd)))))) (q (q (q (q (q (w 0x1a64427462986b6 0x1cc63958ca08cb3 0x26c22adc1a70ab5 0x1d3e4ae874793ee) (w 0x25423accdc11359 0x300a3afce23166a 0x108c62247659c4a 0x1e8e0e3888c8f03)) (q (w 0x13d23d9c3f11485 0x20fc08a81731642 0x206e5cd897a8fcb 0x208e2468de712a1) (w 0x20ce07180fd0269 0x20fe45f84851199 0xf3a422cb8d129d 0x1fc1a648518552))) (q (q (w 0x1c5c38d895890d3 0x17ce2f9895090e7 0x8f4626487f89c2 0x228c5cf88c4910b) (w 0x25640e088a8911b 0x255c0e088a6911f 0x228c0dc8950915f 0x156c224886c9167)) (q (w 0x82c6e141a38346 0x156e0aa8a7c8893 0x21b63df8bc90f01 0x24ea3acc7591365) (w 0x136c640487590ea 0x27bc4ac48bf89aa 0x23de26689a891a7 0x24c449d81c1112d)))) (q (q (q (w 0x22a40e089ac91ff 0x1f6606687d8922b 0x25e60df84e112a1 0x37fa4c3c0b91775) (w 0x267600a8c81117e 0x267e3498697139d 0x26861b88ba70f91 0xcd463e810f03ad)) (q (w 0x64e0668192934b 0x147a290c0cd0a41 0x33428e451f819a 0x15a606685688a3b) (w 0x119a291c0cd0a45 0x3342344467819a 0x1196066846488d3 0x30e2235c0cd08d5))) (q (q (w 0x3343c749b7819a 0x26e60668a0a8f1f 0x1d2a4ddc0cd1421 0x33441e474b819a) (w 0x271e0668c64907b 0x1c1a420c0cd1081 0x3346384707819a 0x23f606688fc9393)) (q (w 0x200a4e6c0cd19e1 0x3345ee4803819a 0x27460668cdc939f 0x34ca4ebc0cd1435) (w 0x33450e49db819a 0x1d86066876093cb 0x7fa416c0cd1059 0x3343e741ff819a))))) (q (q (q (q (w 0xe6e066839a8f9f 0x6424f6c0cd1579 0x3341a34191819a 0x247e066891e868f) (w 0x1d12473c0cd11cd 0x3345bf4745819a 0x27d60668e6a93e3 0x1b622f7c0cd0bdd)) (q (w 0x33473f46d9819a 0x281e0668b6293ef 0xeda01dc0cd0075 0x3340b143b7819a) (w 0x33606683c482c7 0x2b8a1e2c01f13d5 0x108c3824397872e 0x27ae0d588528e0b))) (q (q (w 0xffc64280051725 0x204694830087ff 0x282e5f68aad0926 0x176a508c01f03f1) (w 0x9423c859f089e 0x31ec1f980d1003e 0x346002830f0fc2 0x34a42bd88051609)) (q (w 0x3441f9842d086e 0x1f8463d899f000a 0x71c44440d1861e 0x31ec4cf850f135e) (w 0x69c0bf88aa885b 0x344180804700a2 0x13644cf850b1826 0x10b453f83f319ee)))) (q (q (q (w 0x10de63d830f0fc2 0x14421b8ae1119d 0x10ec2bd83f3041e 0x1f84068842d0602) (w 0xc0421c8c7b061e 0x31ec18787e1085a 0xc02068c95b01a2 0x714432420f8e56)) (q (w 0x34a44d788890926 0x344556899f0a1e 0x10b663d830f0fc2 0x219469e81b3135d) (w 0x1cac1078a0b0122 0x267c0688bed085a 0x34618787e118f6 0x326c51783091c9d))) (q (q (w 0x10de02b817e885b 0x66c06e80490ff1 0x342c0818ced033e 0x31ec287830f0fc2) (w 0x6d44d7499f933e 0xc3c4ad899f1a7a 0x282e1848360933f 0x1d8250dc3e308d1)) (w 0x26ba3b0c423047a 0x267c444895b038e 0x13545fc8ce0933f 0x287608a84f11826))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,1753274),(10,1094496220117393614),(12,549957784193497929607120731413282958934050),(25,4888595568657767060404891605606545),(29,74961887142613322904313953),(30,1139543212648169648),(34,792727552393306248),(49,9334975834338937225364),(50,10603716638),(51,66498447057536491931697290),(52,72845492303143909704466573),(57,1085489020795486384),(60,297135835857880420980431011864),(85,1085487920612253835),(87,7969934784534295027859),(88,71334740848004539675189385),(94,842260551895662689),(99,6899915548466227757198),(100,9187564032779745624237),(101,9298140884736309698590),(102,2596448044913134028016010284892207),(104,1089984917264023607),(114,64383048328715367900954771),(119,65289816507438526236926088),(127,87421443252359),(141,963870386017198219),(142,529893348768813499840763961478),(160,981870484633411611),(162,309517351981630540618521722909),(177,74962256289190918019350625),(180,118209782210623),(181,599232499111764944048062873734),(183,981886983952629915),(184,132505379938449),(189,121508719665298),(194,15385116046009188368434),(200,11693407055853687609605208276125465695437935886367),(201,10551816850382935736334),(203,716158662482206859),(209,10604478616),(219,86871888822416),(222,102814941413406),(223,85772108693601),(225,1040432681274720431),(229,80273610948643),(232,2028404386284037923462673126735878),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,1121523315976298665),(239,1121528812594897041),(240,92918531571846),(241,95117554827398),(242,99515601338502),(246,11437526291494759424041),(252,8929206034601757237383),(253,8043694749126906568850),(255,37783396492997435882717244),(257,309520677413163774677482979388),(263,8523368657784717566090),(264,986402128519151755),(265,1035927981128999046),(266,1035927981531652230),(270,138553297944777),(271,2129900615736198756450881027457048),(274,7637740263871517638790),(275,128104850071694),(280,128103306305670),(288,8855148803289835233310),(289,10994736874783114616842),(290,69521130766637268804395142),(291,936862535571259531),(298,1053944578930204810),(299,321265438430319699119964784956359499186314),(305,117570471193471488694116358),(309,130304208887976),(313,623988277693617491513252724884),(316,101167351849095),(320,8892267487368790024334),(323,316945899317405285277269049358),(327,10470162529),(342,123616834470152191827386402),(344,2535593388461943322483516661948475),(363,833259400894595135),(364,1049465170840576134),(369,9003105606938620502163),(373,837769598330101906),(374,56826413423925238221193362),(375,1089973376486105234),(384,8523368657784717525126),(385,623997044361407791257462661287),(395,309520977762821076142776508458),(396,117570471175457090184601610),(398,11437499272096421175318),(405,86869069873182),(408,623997044361407791259945992392),(412,1040432681274704047),(414,1139544861981777981),(418,12987052816778924777545),(419,316948317427298927719261487142),(422,711649014735487073),(423,264946977058590268120166260767),(424,2434136759790973803798492227059736),(427,118208171483271),(436,1040455771153162409),(439,1414163272303001642),(440,1414163272303001626),(441,1414163272302936090),(442,1414162721943142426),(444,21270102388880153671922322583323131918),(445,981901281160814738),(446,968382784086392978),(448,12416393279),(449,2535600816706752625042968336105510),(452,307042983687456028022492430370),(459,2535593372139415359103045017485334),(460,7674750842310646415500),(461,38689980141187678482087983),(471,516155),(474,1094493471136538771),(475,104580717454789893650120730),(476,292171985335611996830599266330),(477,12483543098),(480,10603716655),(481,968361341193633816),(482,824254950485975175),(492,1053962173263995015),(500,1837511533753065478),(502,1121523315976560841),(506,128652524994625),(509,8523413693231168536710),(511,579425459774628592790428836040),(513,119857371422810),(514,74962366951659658565591218),(518,623997044324487282064853745838),(522,747786514375139103323181146126),(524,932341339932188702),(527,2028466290842674116885172300431366),(528,995413729243398294),(530,127007620407462),(531,109716179874033452744237154),(532,12175328513094859710474),(533,7933045820878834753671),(534,76171514204273961841918163),(539,8117274542246028517515),(548,1040428282691068039),(549,4237315833064222388369022851401518292576829506),(550,810742502202212376),(553,96218677100583),(562,12322920481182758551622),(563,12322920481182758551566),(564,12322920481182758518798),(565,12322920480632667160590),(566,788217355763310656),(581,9187573055923462799541),(582,10604478561),(583,111225640025575111036100625),(597,10671538191),(598,4206317070399232958482),(602,69520134529876093897367686),(606,70730204160229230425260170),(614,126454441230433),(617,599232500292500697545736077446),(622,103916131229862),(623,14630977626),(624,10201727041),(631,7933045819780329840787),(637,6899798441129537486876),(639,128656685785152),(640,1053941280395296874),(642,109411771653779054783848495),(645,9187568539678377894089),(648,136903761952921),(649,9298280542513307295960),(650,14631026778),(652,15704768618),(654,1558296054712647754),(655,1558296054712647706),(656,1558296054712582170),(657,1558295504352788506),(658,8154447287659701821638),(663,11437499272096421175334),(666,126457662529600),(668,12765583798204147130397),(671,8929174493463661822102),(672,128658296397888),(673,138553096110173),(679,1121528812863414441),(680,113810125013131),(681,57491443542417847953778846112267059206),(682,842260002139848801),(683,113812742332555),(684,138546787393553),(685,968376734893449369),(686,16912728188),(687,287236849790274271574143680582),(692,12987084341976316444752),(695,194620672491619),(696,8929061902373466005673),(697,2596457948433337581060219975884860),(698,74962367014719950362837190),(699,15705358563),(700,111528129518700475678392368),(701,16242262243),(702,102815008694411),(707,1035927980054863969),(713,128106460790951),(724,927840490828922958),(725,6789108968389319221384),(727,131951999451233),(728,9187559539076259971189),(729,163354646046384696539016463816118745096239),(733,9187573052624927908041),(734,16912613500),(737,1085484072322023622),(738,9187577545777181294761),(743,1058460275534078091),(746,1035941176207663182),(748,1053968768856678506),(749,1022436975872401546),(755,41376927422658410936198717563786805270),(757,102266997989527),(759,2596457949944826991557872429269054),(760,277331515939561726010775109666),(761,10201727040),(762,13429788193594314162220),(767,114363102224523),(770,32340979549718945017839630),(771,9298240007368015487118),(773,9298244509318241714380),(774,1135039063399211180),(786,1080992567254704207),(787,121510599155912),(788,1121514516997619865),(792,517290344804090521445893640713561082110000),(801,12765561280206010277919),(812,819734305005428752),(822,1085496716705276043),(823,131957100691567),(824,6899906541816393212043),(828,13724936103172250435636),(829,1139547611231748312),(832,9335146994218279608473),(838,1085463728873414795),(847,72846414644858892733243558),(848,16308469824),(849,76470351061902905220145289),(853,128658296397871),(876,21270183533374756145477666480610467902),(877,98416425255046),(878,8634112134683976319087),(887,134706416558269),(891,8486470663288824971398),(894,1040449725315334286),(896,1040455771018895529),(898,267427390608980068933149515790),(899,1909596618669015102),(902,12765628834750780792858),(906,2031745),(910,14351864145614343323654),(911,8486466158039661658246),(912,14315123789751604543522),(913,14942159955973048975366),(914,15089733908562725388294),(915,9298276025712023183453),(916,12550094912),(917,118761685377159),(918,3514655),(919,3547451),(920,65289927295974515405848711),(921,1139543212782420168),(923,75264229273503114548084790),(924,3383583),(927,1121530462063755417),(928,3547423),(929,828762948898070675),(930,38689980154698477364133914),(931,136350046027841),(932,111225344855148633803726895),(933,1945625415687979070),(934,287236849716500806075570118703),(935,16644292728),(936,247605539200129040543652315146),(937,64986515006251908035248158),(938,163425616307353245215308726278),(939,2711851),(940,1135039063197065312),(942,4908922549542187436908397598212143),(943,1294488),(944,2170443156859309931684232843091982),(945,968387731083485319),(946,968374535870193809),(947,2064513),(948,75264524642109965081100456),(949,579425458483194356600140841094),(951,2941263),(952,69519950035413761118060678),(953,3547447),(954,76473708761179823500034248),(955,113810125070475),(956,9335174032310597722319),(957,7545972485668620737230982064013362),(959,70730204160228680669446282),(960,109412398870107956041179215),(961,118208171458695),(963,80273610948675),(965,995415378779332754),(966,3547457),(967,316948317427298932117844934678),(968,12215058486),(969,932341341542989959),(970,14647165200672710262850),(971,3252597),(972,9335043388333347782801),(973,15052993570294320398402),(974,73450730016758360065032392),(975,262473514573395310948597170186),(976,70428415436174596618125454),(977,1134990677303369793),(978,3023183),(980,1044962120432017583),(981,3481935),(982,3514703),(984,977399330801049742),(985,968386083560824967),(986,1121528812259319953),(988,73752592532275843088703636),(989,3416411),(992,3514715),(994,711649014735487006),(996,14020088512500852293692),(997,972895731106373779),(998,3514721),(999,38689980154698477364199450),(1000,1035908187906162790),(1002,2308402099796724131998143935266975169005355046),(1004,316948317427434059349931573274),(1005,93998336402091954316001350),(1007,7933036814229268979851),(1008,133056343490679),(1009,7932942225442484772927),(1010,313096003411681376216554038223465289580690),(1011,32644945066126123295170586),(1013,2974043),(1019,788225053955334286),(1020,1089951383434608754),(1022,15704719466),(1023,1040445877024596103),(1024,842269349196734606),(1025,272379151024434571454303518762),(1026,972895730300936330),(1027,3383667),(1028,981897975645864011),(1029,1089970077414260850),(1032,1080944184179867760),(1035,702641815480746012),(1037,13825704014),(1038,1425454),(1039,3449191),(1040,118761685925911),(1041,1294492),(1042,1116972981198831736),(1043,1053922586415644778),(1045,98967590600800),(1046,316950433342874386968502566974),(1047,2535581007247460636867287574519822),(1048,128107534688406),(1049,7969961800084342595720),(1050,10604445840),(1051,35667481079691966308540478),(1052,9298244509318241452204),(1053,6789090952341408063623),(1054,1891582220159533118),(1055,8855364983771751915550),(1056,1927611017178497086),(1057,11806479192865622130736),(1058,119857237205082),(1059,128658297176175),(1061,11437526296992653131814),(1062,13825605710),(1064,792320314938127972792055300143),(1069,9298140877039728304144),(1076,52896334436872588398477409),(1078,104878927046553096636031055),(1079,684627416971264024),(1080,1085468127255666827),(1081,16107184225),(1082,12483493946),(1087,1245328),(1090,264948790484262719457119920175),(1091,8322367552),(1094,86871888822368),(1095,131951865233505),(1096,968388282986668167),(1097,9150634525731381903510),(1098,819740900598489142),(1111,128653330301025),(1113,10469769241),(1114,108207457569732895869517894),(1119,8486497687635838484680),(1129,16107421808),(1130,73752592536779443454320793),(1131,1058442130840871051),(1133,837749804301860922),(1135,120407194738827),(1136,12483739711),(1137,927821796849270862),(1138,1139547609419391129),(1139,4722830383871055749134),(1140,981864992377716826),(1142,981886983817895994),(1143,599232500034115663481835536518),(1144,13060772240176380764199),(1146,2842959),(1147,15436333158),(1148,113812742193227),(1149,1053968767246000158),(1150,7708172398800220013494626989596701),(1151,12483526714),(1152,1134987379708313724),(1159,12322906976431257542726),(1160,131956831797359),(1161,131957100232815),(1162,131951865233473),(1167,15938563406965527920702),(1168,1117012566570098778),(1170,126456051982451),(1172,131955220668463),(1174,94904624852840169098043423),(1175,1135043457754038391),(1179,828762946549137542),(1185,8486466158036507517062),(1208,5030639288877022623496438497558675),(1212,10470228112),(1219,792720405366407304),(1220,927820692370874383),(1222,810742502201761823),(1223,133056343752823),(1224,13466420430076284846086),(1227,1753217),(1228,13872528070710259392600),(1230,69521389070625237620080840),(1231,133048893849655),(1232,309521584070553912365539541018),(1233,10604478608),(1234,64986515114354248252702858),(1243,37783396492997435614281784),(1244,1860057022767939646),(1245,316949224417054772337985437752),(1246,136355684073591),(1249,9298248963432396005392),(1251,1873567821650051134),(1252,38689980154697927004340250),(1254,15790989454375851507774),(1255,37783285789990254262239274),(1256,37783285803524145908678718),(1257,1094495120471548102),(1258,1040432681274695830),(1259,38689869460746876463071270),(1260,12322934001327489499206),(1261,316948317648898581472310083646),(1262,13208400242012188368963),(1263,13208400242012188368931),(1264,14832836817),(1265,113813011112078),(1266,4464634545523806371902),(1267,13208413754460270772294),(1268,747749031476021552104815714321),(1269,79169132421145),(1270,37783285803524144297918512),(1271,131951999451201),(1272,38689869474234035106930714),(1273,1117019159009239136),(1274,316949224417041257690812629048),(1275,5111781311527762065174281176203324),(1276,986407080079843475),(1277,1058459725644046478),(1278,932357836364963985),(1279,3449209),(1280,6641602578040793202785),(1281,119311441690777),(1282,118208171581587),(1283,316949224417027747441686331448),(1284,15436284006),(1285,1103483625746530456),(1286,788210208669253766),(1287,1116992773615968284),(1288,1089990971020664967),(1289,7651278944),(1290,118208171548814),(1291,8855148803293056737310),(1292,3481959),(1293,12323321318042336092174),(1294,329431550967299578517967489943339152105631),(1298,623997044361407791259610415304),(1299,972895730972352647),(1300,2535581007247460636867288379924506),(1301,977397681265098894),(1302,85771571429441),(1303,1121528813870317752),(1305,116562259992721),(1306,954876934080757899),(1307,1058448728514674830),(1308,747749032988717620942231429162),(1310,100615985512601),(1311,73450730012249808406995078),(1312,12215107647),(1314,102266795728959),(1316,792713258406576209),(1317,7711671320714378879023),(1318,8892262983769162653838),(1319,136354878374007),(1320,986375739971518560),(1321,11142315338119512449038),(1322,12550225984),(1323,79171280183327),(1324,711654509138894875),(1325,118210050646163),(1326,968374535870169230),(1327,98968060395688),(1329,113811735699591),(1331,132506722082992),(1332,1035943925054292115),(1337,1139543212648366288),(1338,56220437682920203387068467),(1339,1044962122311065775),(1340,68308736531263476317208622),(1341,1121523864993988761),(1342,118208171557017),(1343,1040450275608510671),(1344,8117490716677812420753),(1345,113811198828698),(1346,117657543196806),(1347,39216688545572550453213186462703657100),(1348,833262149740863630),(1349,12550848575),(1351,10604257310),(1352,10201604120),(1353,127243796225294532914495510),(1354,981843547941068864),(1355,3383643),(1357,3416379),(1358,12483305530),(1359,9335151509361906786461),(1360,14630789210),(1362,80273610948672),(1363,80273610948704),(1364,6862904954082770862138),(1365,5387097863744826122265),(1366,1040449725382910154),(1367,1035926881885814886),(1368,3481903),(1369,5866722219609308266574),(1370,599232499111764944048062873743),(1372,69823804979453883109982342),(1373,93698576846899878155304982),(1376,109411845440759198718222378),(1377,819735405792378934),(1378,8080633257327412322444),(1379,3547439),(1380,6789217056979600720008),(1381,1040432131183337622),(1382,3416445),(1383,136351656443961),(1384,85768417050655),(1385,932341340804694166),(1386,111611101716619),(1387,932341891634380959),(1388,14315123807345938333762),(1391,810742502202261534),(1392,96217939001483),(1394,87421510426771),(1395,102815008759955),(1396,1139547611231617208),(1397,101716571013289),(1399,716152614697943104),(1400,824241204979908742),(1401,842260551895662682),(1402,8670811988390934077609),(1404,12215238719),(1405,8486321992267675230262),(1406,136355683164224),(1407,136351656632384),(1408,136351656632416),(1409,711635265403674654),(1410,1040455773166624934),(1411,120410952949907),(1412,3383631),(1416,16644964481),(1417,1040432130981970062),(1419,1053955573106466846),(1420,1134992872366907451),(1421,113261375512640),(1422,11678236735),(1423,886401642488316187993707167782),(1425,5756041752418271895617),(1427,8633787858466026315806),(1429,118207567044679),(1430,8080597228530393317516),(1431,932347939015483531),(1432,972895731307430035),(1433,118211795427475),(1435,7969817691493336531089),(1436,1117019162029252638),(1440,3481969),(1441,1040455770549117063),(1442,131955691233424),(1443,309521584070648513799190675530),(1444,96217939001489),(1445,10670530575),(1446,127008760782983),(1447,3449203),(1448,833263249520951440),(1450,788217355763310689),(1451,119856431898714),(1453,20106926480521241346459497879342301232),(1454,6752296548333794738314),(1455,87421711728787),(1456,65289669010057027776749704),(1458,98967590600768),(1460,1121528813870399654),(1462,7674552679528794251400),(1466,9298275992726473170974),(1467,3416435),(1468,3088755),(1469,6899893027719043416128),(1470,1040445877024710791),(1472,100062068129809),(1473,747749033136291575730863915022),(1479,936862532081139847),(1480,111830250545372059864285234),(1482,1053944579265749130),(1483,132505110683753),(1486,10671538203),(1488,132505379938511),(1489,1049465171377447046),(1490,1035947225669755014),(1492,113810125013127),(1493,11585073225236054728730),(1494,1058466322848465038),(1495,1121528814205788361),(1496,85768417050649),(1497,13825720398),(1498,111829992263922432835280951),(1499,111225898279992691517685777),(1500,1117027414004408500),(1501,1294480),(1502,7969930299079226622057),(1503,7600896314764337471503),(1504,111225787599531549741875280),(1507,111228775972070390909116463),(1508,3481963),(1509,1121523865061097589),(1510,103915594293390),(1511,8486322025257252274310),(1513,1819518574713471015),(1514,3416427),(1515,9187311814154826997899),(1517,2393611570080687402313947328168010),(1519,932332543839166510),(1520,113810125037703),(1521,14020088508102268911676),(1522,1121529912375025817),(1523,13577366650333239574576),(1524,16443154561),(1525,8486326530506415587462),(1526,1040449725315760270),(1527,932356186829086879),(1528,702630265642000443),(1529,118211594215559),(1530,927794302950825999),(1531,995413729243439254),(1532,936862535503962271),(1533,927828388952268815),(1535,118211594494102),(1538,9150670557827942711496),(1539,815247750492995727),(1540,968389382498336903),(1541,2596448046424512717516274146099256),(1542,7932924197847889428614),(1543,136351858401432),(1544,136904768684149),(1546,9298280542513307254996),(1547,100616455315603),(1549,9187577558973267247304),(1551,96217938993287),(1552,10603733055),(1553,100616656593031),(1555,8486326528306385674374),(1556,87421510361227),(1557,842260551895662656),(1558,8965959893569615552647),(1559,87421577486478),(1561,136905573990569),(1562,133056142303399),(1563,7674777874904198037638),(1565,11622025295916583059516),(1566,316948317316753594907674402878),(1567,309520677191744295698673778750),(1570,13356005721448725102666),(1571,1121528813870252208),(1573,104576695564619044209549341),(1574,32342381650910976496230442),(1575,6641602578040793268321),(1577,1040449725517127830),(1578,12765709902292852490266),(1579,114363102093451),(1581,936862535235395729),(1582,113810125013137),(1584,61057026490673648194666635),(1585,1035925232752582790),(1587,8634058125577939419334),(1588,15200693646216236204092),(1589,118209782210702),(1590,9187577559523492823249),(1591,1121528814205984976),(1593,118761685926023),(1594,114363102478471),(1595,932356186828890247),(1596,936828446481719311),(1598,968374537145409671),(1599,130870573684138420438614038),(1600,8486475169637500305608),(1603,109413756493959),(1605,122407096840672632358789126),(1606,8486331036855090659496),(1608,824256049930616982),(1609,1121523315976634537),(1612,8560329705974532849870),(1613,1121530463808970968),(1615,1562782060006227994),(1617,623997044361407791257462669479),(1618,9335137988668561154249),(1619,74961333870937287085834423),(1620,810743601982406719),(1622,9187573055923462799573),(1623,8117274542246028501131),(1624,810743601982406702),(1625,118209849516191),(1628,8486331036855090684078),(1629,1040449725516660871),(1631,72543223806133316550246540),(1632,1085463728873529489),(1633,69823399006950929938382982),(1635,2941275),(1637,69521130771167260804972683),(1638,579425459663930110651060027592),(1639,940873120095320660024565923891),(1640,6752292044734167334958),(1641,7969822201690302128264),(1643,846763051944345693),(1644,10671472663),(1645,2535581007851665260734022372622370),(1647,118211594018951),(1649,3039579),(1650,886400735683257500131486654502),(1651,16979066938),(1654,972895731106177177),(1655,139103053611165),(1658,19109822912278910582534009236425588762),(1659,8929206035155875692742),(1660,8929264583050610270409),(1661,1085494518957662409),(1662,76171514204273961841959128),(1663,972895730301067417),(1664,132506990485703),(1665,968386083359547545),(1666,968389381894381703),(1667,16307978298),(1668,9150666051479267508390),(1671,101167351980179),(1672,98967926169768),(1673,34714232176001999533105540104646632769758310137890),(1674,111225787599531549473382477),(1676,8929043885775195013239),(1677,121510733349021),(1678,2150183021712667094620374800023562),(1679,120407194837142),(1680,13577348635934797389872),(1681,8929061901822569136274),(1682,1121523315238314134),(1683,819742001586921502),(1684,136903762043084),(1685,100067437764751),(1686,70428452361209932601024662),(1687,9187518998982964994201),(1688,96768768532615),(1692,1135041812513849533),(1693,9335174030111171870889),(1695,797232803033186448),(1696,716157561896435770),(1697,132506990280785),(1698,75264192600716640590938286),(1699,932347937874485393),(1700,114363101438023),(1704,1044962122311327951),(1705,8486479672687237652682),(1706,16980525283),(1707,9335174029561080512725),(1708,1058459725174284427),(1709,134704336044232),(1710,932325396946477102),(1711,9187564044322335940742),(1712,7545972485668620737230982064275538),(1715,1094493471136735379),(1716,87421711753363),(1717,9187564043225576104141),(1718,1058460275534569670),(1719,76171514199766512648708300),(1720,1085485721589465289),(1722,1085495067505270953),(1724,1058442681200550027),(1725,9187564043226314367183),(1726,1062978720112394410),(1727,1089990971155439762),(1729,1040449725315375251),(1730,9150666051479267909830),(1731,1121523315305160857),(1732,716158662482223246),(1733,1139547609419407541),(1734,2974031),(1736,9187577558973266985127),(1737,8892375600151817486536),(1738,111225898279992691584794671),(1739,15680227917992938979370),(1740,1121523863249158325),(1743,7261394826717245441077138673819695),(1744,7626800084243361331969447426850912),(1745,116009685147786),(1746,972895730904776839),(1747,1117006520397512823),(1748,6715331001493094449206),(1749,94018647244934),(1750,968387729405624455),(1755,1058459725644292241),(1757,111830250545372059864416338),(1758,12215107638),(1759,8966158069548157419667),(1762,1085463728873414798),(1763,1085463729074946190),(1764,932325396946477086),(1765,1053944579802652841),(1766,932356186829086859),(1767,8633913992245169733770),(1768,1044962122311000233),(1769,936862535235526815),(1770,16979411040),(1772,990895282651816076),(1773,1049465169229701254),(1774,932341891634380939),(1776,1040428282691272873),(1777,1085497266528559277),(1778,7969898747490334834833),(1780,1121528814205984944),(1781,87421711687819),(1782,15532689998047968116786),(1785,86871619936321),(1786,9335174027362191507637),(1787,86871619936273),(1788,5866771760855215292512),(1789,131951596798049),(1791,4908912642396202648349303235002568),(1792,131957033476281),(1793,134704335896755),(1795,972895727415115923),(1796,8597218685024632193230),(1797,96768768655499),(1798,8929061902373466046630),(1802,8744810635517526139046),(1803,716156463526002742),(1804,130305752514731),(1805,9298244509318241714317),(1806,96768767614991),(1807,15975362285431414972430),(1809,10604445793),(1811,1121530463808970936),(1812,73448995838140904985714752),(1813,601694174053664785228046057536),(1816,87421711663243),(1817,96217939026059),(1819,96217938968721),(1822,54408119017795615619891334),(1823,8671005660219421614219),(1824,1134960438653182016),(1825,824253850236149898),(1826,968375087236792473),(1827,113643491687329515422146616),(1828,124806650757288),(1829,842273747646120104),(1830,98967590600871),(1832,9298249016208954138736),(1835,932341340804661275),(1838,1080949682677350497),(1840,1094424742532309056),(1841,96768768688143),(1842,87421711728779),(1843,66800715464475091397607563),(1844,1022435325195247754),(1846,1040450275608486038),(1847,8117553796212875042955),(1849,599232500034174211926862971030),(1851,8523373161384681005198),(1853,932332544376094859),(1854,126457662529632),(1857,94907281256061970101428255),(1858,968376736571383955),(1860,1094492919300546707),(1862,6899884019420209848474),(1864,79171347283993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7415583391039 0x305c1048cc2943f 0x2bd42bd4a21800e 0x303c725822906d2) (w 0x288e10489d5066a 0x3692518c10f1661 0x16fc6ad4a3b822e 0x11a2521c6bf0d76)) (q (w 0x11bc0644a4780f6 0x20c641885c694c3 0x22222b8c2290ae1 0x6d40e388cf0202) (w 0x256c4d7899f1256 0x29ae13a818294cb 0x326a536c6031bc5 0x9c46234a6f8d06))) (q (q (w 0x3fc3fc4a7198de 0x21940cb8a3d02a2 0x72446788891156 0x29940da81c70382) (w 0x267c49589af12b6 0x66c0a887f8933f 0x2ea3fcc19701fe 0x1fe44324a3d82e2)) (q (w 0x22240e088ab0392 0x1fe60da88cf038e 0x219609080e91479 0x22243fc81031329) (w 0x1fe60da81c7119e 0x22260bf89e10279 0x30a3fcc7f912b5 0x233e09a88ab93c2)))) (q (q (q (w 0x1d2a05ac0b5030d 0x344a4cac1930e82 0x1d2c4dc878d1052 0x28f638783af071e) (w 0x271a532c08116d9 0x4b40614a8d959a 0x5fa54cc05f02fe 0x26ba551c05702a6)) (q (w 0x8f44e447f98ff2 0x185415589e8956f 0x14724f4c1890782 0x29844184abd8a6e) (w 0x9b460a8805013a 0x12cc1c286c9179a 0x82427884bb01ba 0xd545bd8b6505ca))) (q (q (w 0x24c410381d51d0a 0x290458e81fd075e 0x50c67a894a9063 0x226404683e3094a) (w 0x2014278894f12ae 0x1b4c1d18bcd12b6 0x22ec1c286cf0daa 0xb94104895503de)) (q (w 0x3a141aa8b7b16ca 0xebc498820703aa 0x20c45208b1d03fa 0x2c7410381d51c0e) (w 0x168c2af48319482 0x20e4335856d12b2 0x93c144895f12ae 0x129406e83850d92))))) (q (q (q (q (w 0x2014278889307c6 0xd9418286cf12b6 0x13e4418895d181e 0x8244aa81fd0e06) (w 0x754742838105ca 0x24c45208b1d040e 0x15b4605424f875e 0x256c25289570cd6)) (q (w 0x257436780e10da6 0x1bfc37c8355060e 0xebc4988a4105ca 0xe8c5d84289866e) (w 0x2d945bd838512a2 0x7f4364895f0512 0x21dc172820912aa 0x81c0ea8e850702))) (q (q (w 0xebc4988a41163a 0xe040d1424f849e 0x7541278e8502b2 0x2c7410383af1262) (w 0x1fc400424f9482 0xd960d588768513 0x11ea2afc8f508cd 0xadc4f5477f8efe)) (q (w 0x27aa400cb1d1176 0x934400829100fe 0x45c0848aa510ee 0x7f44a68e850666) (w 0x2c7445d83af1262 0x12a43aa41fd9482 0x174432a83e704be 0x2f245a7858f1582)))) (q (q (q (w 0x312c3df87bd1432 0xa6c44c895503de 0x2524024815d1626 0xf0445d87030dfe) (w 0x24c412680391482 0xf062118b1d075e 0x6944ac868d10a5 0x22640a18a290eab)) (q (w 0xe1c5e68b650ce2 0x22ec14d8329070a 0xebc498824d1482 0x20bc4ac47bd963a) (w 0x20be14e82b51003 0xe8c1c283290526 0x69444c867116ca 0x1ef4035807f10a6))) (q (q (w 0x1b544af894f0782 0x7f452088bb0d92 0x2c741d78931049a 0x3a345b243c192b6) (w 0xebc498867102ba 0x6960d288528ce3 0x1efc5e487810ea9 0xebc67347559896)) (q (w 0x257c3aa87288f03 0xb1c33888990f02 0x7f452088bb0782 0x2c741d78931049a) (w 0x257c400894e8783 0x1b2436a8853056a 0xa74035807f1c96 0x82419c8b13065a)))))) (q (q (q (q (q (w 0x29041e0856d12aa 0xebc498824d03fa 0x24c452a895b163a 0x21b4625432d875e) (w 0x195467185228783 0x1d56269894c8e53 0xcb44ea87bd8daa 0x2c00284611482)) (q (w 0xcb658e83af1262 0xcb619683af1a0d 0x81c5528e851299 0x290458e83af1262) (w 0x45c5524801865a 0xebc4988e851063 0xcb441cca41129a 0xcb44008332865b))) (q (q (w 0xc34651432d9482 0x25641c1895d1b22 0x7bc1c3895f12b6 0x1441c2438392aa) (w 0x1bfc4ac83830faa 0x7bc1d789310e06 0x25544ad856d12be 0x1afc01d895c8707)) (q (w 0x11ec3d084e912a2 0x1be4028894318ae 0x290458981fd000a 0xebc498824d0126) (w 0xcb44a58839163a 0x11dc03480548f43 0x168435c895c80d3 0x2864414858b0f92)))) (q (q (q (w 0x107429087bf152e 0xe141c3830d00d2 0x1a3415a8b650f42 0x15b40a1853d0706) (w 0x1b3c36a895b129e 0x257c44c86d312ae 0xca44aa87810ce2 0xa7414d8b1303de)) (q (w 0x20e41268b2f0126 0xebc49887030dfe 0x7f45208b1d1176 0x2d6a034c32d1296) (w 0xc0c2f2895d0cd6 0x2564364895712be 0xb1c7258dc70da6 0x7f4367895b065e))) (q (q (w 0x290403489d512aa 0x24c14d8b2f053a 0xebc498824d1296 0x7520fec32d163a) (w 0xccc197820705ca 0x24c458e806903fa 0x2532034ca41075e 0x7f65208335049e)) (q (w 0xb940ec86d503f1 0x24c452081fd05ce 0x2c74063894d075e 0x7f4034832305b6) (w 0x31e1d789311482 0xebc4988a230f79 0x24c00580051482 0x1a41c080c7163a))))) (q (q (q (q (w 0x382c104875483b3 0x1b4c4a78957105e 0x2d94364895f0daa 0x1b3c0ec835506b2) (w 0x24c03f894b10a6 0x140348a4100d6 0xebc49880c70016 0x1f544a541d9963a)) (q (w 0x256c028856d0782 0x2f344ac86cf070a 0x22ec38186ff1b8e 0xa740f78b1312aa) (w 0x257c3388899052e 0x290414d83230f02 0x93403481d91512 0x2c741d78931018e))) (q (q (w 0x257401d895083f3 0x253c0fc800d06aa 0x290458980050df2 0x93403481d91512) (w 0x2c741d78931018e 0x29541d789310daa 0x2d92063c3af1262 0x69444c41d984da)) (q (w 0x2c7445d867100fe 0x1a452080c7064a 0xe1418281d8834b 0xa4c0d28aa501aa) (w 0x24c41e282d70536 0xc941938b1d075e 0x6960348a41018e 0x9340ecc9a51299)))) (q (q (q (w 0xebc49881a503f3 0x31c1928327163a 0x119a034c0691482 0x8242cf40c78f4a) (w 0x7f60b48a8a834b 0x81e089810d1549 0x24c403481fd1299 0xd0c1c44069875e)) (q (w 0x1bcc5ed41fd8676 0x26442fa424f8dea 0xb6e228843c85af 0xb9600680091c79) (w 0xb9e5b2871b1055 0x152c0c18dd9186d 0x315c21880548607 0x11840f18aef0647))) (q (q (w 0x16cc0fe874c864b 0x343c52d8919153a 0x255c4ad8877064a 0x254c46e894912aa) (w 0x96422186230dae 0x1d720fec7670d8a 0x343c52d8923067e 0x78c559832284b3)) (q (w 0x7f438d888104b2 0x1b1418180ef1776 0x99c40e8a6d04de 0xf8401a82e7056a) (w 0x17043348be9144e 0x28bc35d8ba10b7e 0x1d9c34d8ae90d7e 0xb9a077c29d08c2))))))) (q (q (q (q (q (q (w 0x16fc30186b717d2 0x208a12cc767175e 0x1bc46e7854b0136 0xc1436282130fbe) (w 0x2d4417386c906aa 0x18fc3588d6b144e 0x8a412c83e10c02 0x1c540778ba10ece)) (q (w 0x22643dd85388607 0x33b438d875b094a 0x28741b0875d082a 0x2a8423b806b1776) (w 0x1b143638451153a 0xad437886c9103a 0xc0c0f58a9f14da 0x1ac46b58337053a))) (q (q (w 0x9641f086010c7e 0x3bc5d087670452 0x3be3b386c30e2a 0x191c32285bf0e65) (w 0x1d9c38a8ba101de 0x26b438c895081df 0x3be077830390e6 0x1d9a191c6c50ecd)) (q (w 0x33c07543258dda 0x33e27884e30246 0x3ae38d8a4b0eb9 0x255c4ad85b31231) (w 0x48e4a9894912aa 0x13ac73980eb81d6 0x2a742378297103a 0x1dc4075881c8653)))) (q (q (q (w 0xb9c19b8361020e 0x4545dd40eb953a 0x12cc19484f501d6 0x9b41348325019e) (w 0x180c54f8a6d074a 0x188c1ee830505ce 0x1aec19b8c330d36 0x29bc19186c30d06)) (q (w 0x1d9c07783030e2a 0x26bc2d98922819f 0x269c4b389a91356 0x3ac38d812281d7) (w 0x382c091c81d01d7 0x2a741aa81e50426 0x18dc36482e7144e 0x135437886030c72))) (q (q (w 0x1adc34d86230966 0x1a0c35d83371866 0x1c5453783230d86 0xc72192c7670606) (w 0x2464194c56d0fb6 0x1bcc4aa895712b6 0xca4491432d8dea 0x1c6c4d489ab135e)) (q (w 0xca637a86f3065a 0x1d9c19486c91539 0x1aec19b86b70b42 0x2b443a9432981e2) (w 0x1c6c446432d92a2 0x2a7c364816f065a 0x45417386c70c06 0xca41ad8a3106aa))))) (q (q (q (q (w 0xc9427884ed07c6 0x1aec19186c3019e 0x1c543418a6f1866 0x1d9c07783dd0606) (w 0x1ad465940cf88c2 0xc0c2838ba10c7e 0x1dac27481a081df 0xca63b18dd30136)) (q (w 0xf240fe864d12b5 0xa7411e860506ea 0xc0c300864504de 0x1c6c44341fd8ece) (w 0x1eec28f81fd1356 0x66c3ad813f1536 0x11cc03584e9082a 0x1144550847718ea))) (q (q (w 0x1bc436380eb0a66 0x34fc1608a6d0d86 0x17040778329103a 0x2eec14e86af0d6a) (w 0x18046b586450c7e 0x1d9c36b8d291742 0x188c28785070d36 0x33e1b380cf0606)) (q (w 0x33a077c6c90ecd 0x1d9c0778a9d0d8a 0x1c6c4aa40cf8e2a 0x9a437841fd9352) (w 0x1c6c4ab43298c06 0x33c4cb432d9356 0xcee2e08d74819f 0x191c30085bf1999)))) (q (q (q (w 0xd0e01e8645188e 0x1d9c536830505cd 0x1bc436283fe86b3 0x16fc2da86390d62) (w 0xcec35f43818686 0x2a746e581228707 0xd743604123866e 0x1c6c4ad438597d2)) (q (w 0x1b1c3b343a5935e 0x1c5419d83588783 0x18046948996878b 0x33c24c83028793) (w 0xd5419b80ea87ff 0xb9c34d8c6f0d76 0xaec40e8715153a 0x191431f822d057a))) (q (q (w 0x1b2406786e90dce 0xffc3b386c30d8a 0x1bc2237c3030c46 0xb9c5f486bb078a) (w 0x1ed43b38645057a 0x33c1ff846f0e2a 0xc9427143c58606 0x1adc35d8381060e)) (q (w 0x1bac37282e707c2 0x9641e286030c02 0x33c23787150f6a 0xc0c1ff87670d8e) (w 0x1c543b383c904b3 0xf646a943258606 0xf166338d29174a 0x162403583e31455)))))) (q (q (q (q (q (w 0x1fa4563881f082a 0x2a423b43c98fde 0xf242eb841d08be 0xbfc64683c507be) (w 0x2074378856d047a 0x1abc35a81fd05ce 0xa7415e82bb0b42 0xc94322863f18de)) (q (w 0x2a7419683a50f6a 0x33c37a86f30e2a 0x1b0c36386c50d92 0x96418183ff0ece) (w 0x22c28781a28153 0x11dc38a85b51746 0x33bc31f85c318ea 0x2a437484db0c4e))) (q (q (w 0x1b1c1818259194a 0x2a63b380cf07fe 0x25ea067c7c10e19 0x966054894b0e36) (w 0xf543ca848310b9 0x1c3429184cb0ac6 0xb9c178877b06da 0x1fcc15d82b50f2e)) (q (w 0x8e411e85f5103a 0x2f545bb890f1582 0x1f743eb87ad0f82 0x1b5c37a86f30b12) (w 0x188c38a869b0ece 0x15b412c84230606 0x12a429143258b02 0x1fc43fa871d1916)))) (q (q (q (w 0x73c11f82390bea 0x1f5c3e08bd51582 0x1ca21b6c4230fba 0xb5637984a905aa) (w 0xb5e11f823905ad 0xcf61b9833d0e19 0x1fbc3f6872f0f82 0x1bd416a82d71582)) (q (w 0x193a1e2c4230dae 0x1fa46268b4f09a2 0xb5c56c8ac1094e 0xf140a7814d0e3a) (w 0xf941f3836d13be 0x1bcc2c0832507a2 0x188c3b386d70dea 0xb5e2b682590606))) (q (q (w 0x146c6b084d1049d 0x17443f48b4f0de6 0x1c6c4a943258dea 0x8fc19e436d934e) (w 0x53416a414f829e 0x148c192851c847f 0x1c9440a879b094e 0x6c1f2814f047e)) (q (w 0x27744ef858b0b12 0x1fb4397881f0f82 0xb5c2e887ef0fd2 0x18fc2d086af0b82) (w 0x34a422186010c8a 0x1bd4379856d132e 0x1a6c18187670dae 0x964211836d0e2a))))) (q (q (q (q (w 0x53e36183a48037 0x1b1c3b38aa10036 0x1b140fe8767065a 0x3bc54e401b8ece) (w 0x15ea00dc01b047f 0x18046948c990d86 0x6c2da8c6f14e6 0xc0c38a80a90ece)) (q (w 0xb5636187668037 0x1c44c4871b10b9 0x2a82038c2590152 0x1b14363832d0ec2) (w 0xb5e12c87670df2 0xa7423e80ef153a 0x141c4cb43258036 0x6c181871502e2))) (q (q (w 0x1bc43578a66867b 0x119c6c685d686db 0xcb42b68423047a 0x1d9c37a8a9d0d8a) (w 0xf0455086c904b2 0x115c1d28de903fa 0xc9419e84a10d86 0xc0c38a80a90ece)) (q (w 0xc9600d841108fa 0xc96192833d00e1 0x7746fa82b505cd 0x1c543b385b51bd2) (w 0x37d417341dd8606 0x1d9c31e82b50572 0x162a1e2c3030e2a 0x1ac0f784670ede)))) (q (q (q (w 0xca45e683c98526 0x1bcc1e482968653 0x109c70543c98dea 0xf2411a82551582) (w 0x15b455084230652 0x1b14077832d0d8e 0xdb432085a10d5e 0x35540ee81fd078a)) (q (w 0x12843618457074a 0x1044192881d067a 0x96400d847d13c2 0x1bd437987150606) (w 0x119a00dc0a90ece 0x207c3d6858b1c3a 0x15b456087e90fda 0x3be21186f50de6))) (q (q (w 0x15b407782350791 0x97c1b940ef8846 0xb441dc432584ca 0xcf606a8aa48653) (w 0xdb664d8e090d6d 0x32042da81dd1a89 0xdb437286e71a02 0x6c27680a90ece)) (q (w 0xdb4373876683bb 0x7721dcc01b0152 0x4543b386c50af6 0x192c38a899709e2) (w 0x77625283030036 0x7740a7c14f0ecd 0x6c37386b683bb 0x1c21e4c7670e2a)))))))) (q (q (q (q (q (q (q (w 0xcb4341876102e2 0x1b2436286b7153a 0x11f414e83c5103a 0x1be41e4863f0c82) (w 0x1c54181801b0ece 0x12fa1e4c3c11542 0x12cc3f243d99bfe 0xeac40e899701d6)) (q (w 0x11f431e82e701de 0x1bc419b8359060a 0xf641ef86831486 0x1b243628a9d065a) (w 0x1a6c311801b0152 0x16fc2d083c11542 0xf242da81fd0b82 0x1c5436183a50606))) (q (q (w 0x1b0c1ec40eb8ece 0x16fc2da80eb09aa 0x6c05487670792 0x3ae1e087150606) (w 0x277429183e71915 0x1f04409858913be 0x1fa43f68679103e 0xe942b685d1049e)) (q (w 0xbc43648a9d05aa 0xf8417381fd0992 0x16842df85c10b6a 0x1d9c36b86f50de6) (w 0x108c38a869b0606 0x304412740ef865a 0x19ec1d284230ada 0xb563b387150036)))) (q (q (q (w 0x165c1f083ef097d 0x15ec16a81fd14de 0x17dc19680ef0cf6 0x3ac2f186030c02) (w 0x774181801b0ece 0x3ae1e08aa10e2a 0x8fa077c6e51935 0x11f4550832d0ec2)) (q (w 0xad440e8071053a 0x16d435f822905ce 0x1be46f48c9b0d0a 0xf040778c6f02e2) (w 0x6c3b3871514de 0x3be3b386c50606 0x18fc11fce09132d 0x3ac077801b0152))) (q (q (w 0x2a411f42d58606 0x1c416b423f8036 0xb9c341881d03be 0x37d435b829d078a) (w 0x1b2454e823f0c82 0x1c54181801b0ece 0x3ac07782d508fa 0x1b2409186be80e3)) (q (w 0x1c5434d801b0ece 0x6c03885c10a9e 0x192c07783230c46 0x1c61818715029e) (w 0x3ac03883b9132d 0x265a038c3030e2a 0x15b4127866906da 0x178c2fb832d0846))))) (q (q (q (q (w 0x53c07781fd00e2 0x1c541e08aa101d6 0xc0c00d80a90ece 0x6b44a8407183ba) (w 0x2a65478a911c46 0x4f409d80250239 0xd7c0178a7b0466 0x3ae2e0854f057e)) (q (w 0x19ec6498d3b0af5 0x3ac05440ef8b82 0xc0c00d8bbb1046 0x190208ec71500e2) (w 0xe141738603057a 0x1c54181801b0ece 0x1c40548bbb023a 0x2a7c34181de8247))) (q (q (w 0x2394173414f8c06 0x2a409185bf029e 0x6c3b38bbb1046 0x47438a80710606) (w 0x1c663686f08037 0x213200dc01b04b1 0x29bc2d480a983be 0x47664d868501de)) (q (w 0x392430083ed07c1 0x4745d08a7118de 0x326c53780ef0d0a 0x18fc37286b681df) (w 0x10640d88010823b 0x340078295011a 0x35242e841238012 0x271c40f8bd50b12)))) (q (q (q (w 0x15b40918ca9107a 0x754361880b0d2a 0x14045b28aaf0dba 0x9ac007800d0012) (w 0x178c30185f70c72 0x4742e085a10036 0x11340e3882a8247 0x7dc39b893706b6)) (q (w 0x32a441e881f0b16 0x3c2d0801b1962 0x1a545b28009001a 0x53e361880b0ada) (w 0x440d6c1c91055 0x1b74413814f0576 0x245b28aaf0d8a 0x1704311800f001a))) (q (q (w 0x53e0918645023a 0x1bc41b084d519d9 0x29741f086830d76 0x315c23b8ccb0862) (w 0xaf45dd41d58122 0x53c53681d50c8a 0x4742df85c10246 0xe020eac14f03c6)) (q (w 0x1b1c7068a690f96 0x191463186c30d92 0x13c4069813483bb 0x17041b0838101fa) (w 0x4e40db41fd8d8e 0x37406981a100c6 0x18e67b84f108e2 0x105449e88e7122d)))))) (q (q (q (q (q (w 0x18c0868bba8273 0xf8422f84791746 0x7f435d86830dce 0x170401a826f0d8e) (w 0x2ac409c806b0b7e 0x20743f086ab0e0e 0xad40ea81dd15f2 0x1b0c362811d057a)) (q (w 0x191414e814f14da 0xd6364801b0246 0x16240fb856d1255 0x16340fb89270b1a) (w 0x9c5d48bba80c7 0x2ac409c806b08f2 0x207435586c90e0e 0xaf414e801b15f2))) (q (q (w 0x263c32286c5056a 0x53c3618035144e 0xe0465c41a18246 0x289c15a8a6d0d8e) (w 0x1b2417741b78c8a 0xd400381a1036e 0x474091814f0d86 0x48e0408834806b)) (q (w 0x39ec09180c11069 0x1ee425981e518ae 0x1ba41a18c6709c6 0xf8431c83070d8e) (w 0x1aec2fb85bf0c02 0xd447282310d0a 0x26c6e74123823a 0x207c031414f8fbe)))) (q (q (q (w 0x11e441e8a0907c6 0xb0440e808b0d56 0x1b1467781a3029e 0x84c09186450de2) (w 0x168400d8381144e 0x238447281eb0b82 0xc1436383550fc2 0x16fc01a86850d76)) (q (w 0x3bc36186c9023a 0x18e24c8bba806b 0x1c208ecc2100d1 0x12545d08cef0d06) (w 0x18e03180348247 0x53e4158cef1401 0x6861478a2d12a1 0x2a920dbc0050489))) (q (q (w 0x3c0048011035a 0x24450a81b6835b 0x6b60f181ac836f 0xd840578be1036e) (w 0x6dc1b040af860a 0x25e20dbc1eb04ae 0x48c0db814f06ba 0x30cc31e80af00e2)) (q (w 0x1de463686b70d76 0x124424a849904f6 0x1dfa038c6c90d8a 0xa646ed8593000a) (w 0x26c3bc86b70c7a 0x1b1c3628071103a 0xa64193819e80e3 0x1425e40af8136))))) (q (q (q (q (w 0x348a091cd5f0052 0x30320a7c0070222 0x6de21f871f1462 0x2c0b581150489) (w 0x1adc091814f036e 0x5ae08581ac8247 0x25c0b58c271569 0x2e8405781230122)) (q (w 0x1b1436484910932 0x18f42a786c30d8e 0x1c435d83550d6e 0x3bc01a80630ef2) (w 0x6e454f889c806b 0x1aec2df835b10f6 0x362c2d486030d6e 0x1a0c05440638a9e))) (q (q (w 0x153c6c585a900c6 0x25da031c0351296 0x195433484a506da 0x15b441e8b4f0ca2) (w 0x25fc423898305a2 0x1b2436286c3126a 0x17544a583b112fa 0x3bc01a8063123a)) (q (w 0x2d0438340358036 0x10a43ab824280c7 0x148c12e803f088a 0x1f041ba83710c86) (w 0x1954407880d0e5e 0x9243fb403f8296 0x2a60c289c680e3 0x302057c07b0325)))) (q (q (q (w 0x2a12077c085005a 0x48e07f8deb15ce 0x2b9c07f857d1509 0x48c460416b9182) (w 0x262c0e381b510fa 0x69c0b5887c8247 0x5ae4a680130372 0x25340b58123113d)) (q (w 0x7244a640138026 0x4e00988591316 0x48e359830906c5 0x30a0b5c5b90c8d) (w 0x5fa0c2c05f0936 0xc146cc41a781c6 0x7a40f582c2835b 0x1adc50586be836f))) (q (q (w 0x7565e487068373 0x179438589b918d1 0x7f650d859c83bb 0x11e2109c7ad1081) (w 0x187c51c42319a56 0x8fe21185228467 0x245a121ca8d0dc5 0x4a122c3af1516)) (q (w 0xebc4dc424f8226 0x9666d4819a84af 0x90a135c0950f05 0x19ac4164243871e) (w 0x11e4205862684df 0x2d34589428f88ee 0xb0e1148e0a8583 0xb5600d811d138d))))))) (q (q (q (q (q (q (w 0x24c20eac1d50bad 0x1d2a16bc9450682 0x8d44e742e798fe 0x1a5c16889c88607) (w 0xc9e20884a28647 0xf4c1eb85d112d9 0xd0e1df8064865b 0x5f2063c0c70c65)) (q (w 0x1ec235435982b2 0x1ce4f0807286c3 0x2a943e281b5154d 0xdd615a8a5e86db) (w 0x23244d481af1105 0xe161d980688703 0x21021d2c1150025 0x1d421d9c01b070a))) (q (q (w 0x135c26243b98bd2 0xf066bf86bb077f 0x10da1e2c0cb1189 0xf264118bbb02ba) (w 0x26521f2c48908d1 0x4a1f3c1890686 0xc3c54543ed97da 0x26c6178a8287ff)) (q (w 0xec61d880688817 0x5846688bdf033d 0xebc482890302ca 0x454486441580ca) (w 0x242c20a819b1206 0x10561c283b100ca 0x2c4a122c3b10489 0x4545ae8e3f04a2)))) (q (q (q (w 0x2c4c4a144278136 0x4545ae8a83009e 0x26c0cf809b0222 0x446122841500ca) (w 0x44449a87e312ed 0xebc0328415048a 0x1940c4811c80cb 0x11ec227847880cb)) (q (w 0x91609f817e8223 0x13da20ac1c71295 0x10a61f984bb021e 0x191a222c0211859) (w 0x1184312444d8b82 0x34634b80d088df 0x1d0a238c16509f5 0x1884523448386a6))) (q (q (w 0x8ce1de8232892b 0xf921b0c62106c1 0x184458f43e58c26 0xee389803a8937) (w 0x512250c68f1721 0xf6c3d941458a7a 0x88e11182c28947 0x309a161c69113e9)) (q (w 0x187c14344bd800e 0x12fe3858572850f 0x1d82268c3dd117d 0x73c68e44e3875e) (w 0x14e606f84f089f7 0x9ba2a7c6171b3d 0xebc121426f8d1e 0x31e30980c68487))))) (q (q (q (q (w 0x3322b1c70b0bdd 0xf7401940cd8e22 0xac630c82b08067 0x1b622b9c3dd093d) (w 0x1a4424d457d8e2e 0xee34d803a8937 0xb0a2c5c6191581 0xef414342c38e22)) (q (w 0x35e06b8538850f 0x9ba29cc6990a9d 0x1c3c121426f8e12 0x77630781dc8487) (w 0x3322a7c60f0ac5 0x127401940cd8c2a 0x12761ef85728067 0x22da2b1c6130af9))) (q (q (w 0x39dc40245739606 0x2c145a683f3000a 0x196c276457d9572 0x157e2af85208b27) (w 0x148c28e813f19ad 0x68e0c081a28b2f 0x5d40b78043030d 0x5be13981808087)) (q (w 0x9ce6e8822d1bc1 0x217a11fc14b047d 0x884648459f8cb2 0x68e02181a28443) (w 0x5d22d4c05d0185 0x13422045b38092 0x1c005809c8b73 0x175629b854e8b7f)))) (q (q (q (w 0x36822f4c1831045 0x2c444d689b113e6 0x15cc46845ef949e 0xb5e16b89168ae7) (w 0x17d62e88d8d08cd 0x20ca2d5c0fd0b55 0x2fd446245f79406 0x233403d89808c07)) (q (w 0x38607e80e08c47 0x2c6444b839d128d 0x18961058dce873b 0x253a021c0430301) (w 0xae41ba46379c82 0x2a94089894c86eb 0x26c0cf840b0aae 0xb441cb895e8c73))) (q (q (w 0x7bc4ad80d10d8a 0x235c49886cb1132 0x9c5528c2b02a6 0x102c21389190c72) (w 0x67c078819d027e 0x186c55b40d18136 0x25643088954872f 0x136c4f08d92884f)) (q (w 0x2564242894a89b7 0x113615c844c8c73 0xfac5d082471ae1 0xacc15b8ade848f) (w 0xd6607183588c83 0xba474486b30ccd 0x10a42bb89711ace 0x19366b382e90976)))))) (q (q (q (q (q (w 0x33f232ccacd05a9 0x34b226dc5b509b6 0x119a338c10906b6 0x17945e044678846) (w 0x4ec18381348cf3 0x50c52c88968d07 0x1d120a0c1411272 0x13422f4143847a)) (q (w 0x15e62bc86328d0b 0x2ab423c804d0601 0x7044d84301944e 0x1a3636680148c67) (w 0x311a358c007147d 0x2b2a359cde908ae 0x13c206ac2e901aa 0x210a360c4b10a12))) (q (q (w 0xe6c1a387890622 0xe3c11e83171372 0xc5e0e38bb08623 0x21ac44081c110ed) (w 0x1b6418b88b28db3 0x24fc2b6893c8dcb 0x1bae57d89268dcf 0x2a92119c23d0465)) (q (w 0xdca376c0fd020e 0x3e46d546f59876 0x38dc5a48cc1183e 0x1c0e25b8cde8df3) (w 0x2a92384c35316c9 0x3732385c19b02a2 0x1b0c31b470f8876 0xc2c0c146378d9a)))) (q (q (q (w 0x3b6005805701da 0x148a185ca630ebd 0x18c6ca47118296 0x13344f947138c2a) (w 0x6c1548713019a 0x2e3a38ac9ef0e8e 0x143c1854717803e 0x2b22185c0131476)) (q (w 0x9dc378471986a6 0x302213bc3ab030e 0x24c25a471b822e 0x17fc02a44b5800a) (w 0x20462b843100b2 0x16641178d0880b3 0x44c08688248e53 0x1a5c366899e8e67))) (q (q (w 0x1a5c365899e8e6f 0x283c0dd8b008e87 0x1ccc4458e31061e 0x1a4c009819f0206) (w 0x1a5c361899e8e8f 0x1ccc6df88248e9b 0x337a3a8c0970122 0x267c3a38b4d0cbe)) (q (w 0xc3c52780130d2e 0x222c09f8a7c8cbf 0x1c9c24381c50abe 0x108c03586fb1602) (w 0x293c3a38751130a 0x27140098697133e 0x1cdc49086930e86 0x3152243c74d061e))))) (q (q (q (q (w 0x11ac3d387bb173a 0x209425d84f707c6 0x219c03e8b010e66 0x1ac37d865f090e) (w 0x1d1c3a889850846 0x4c34b899f149e 0x24843498743138a 0xc3c3a6892f0e6e)) (q (w 0x157e34988d1090f 0x4340898aab0785 0x389c18381868cbf 0x51444c81ad0cfe) (w 0x8f41888e491c36 0xaec40e840d02e2 0x1bfc37982bf057a 0xa7428385b50df6))) (q (q (w 0x4c2308517002a 0x51634b899f061e 0x514009850f10fd 0x26cc3d1895e828b) (w 0x1b0c28785cd028a 0x121c0098697133e 0x121c365850f0ffa 0x5160098697133e)) (q (w 0x143c0a286cd09bd 0x4c34b899f090e 0x25ec20a887a828b 0x35ac69441ad8a1e) (w 0x5143598d28882b 0x121c0098415035a 0xf8432b8cfa828b 0x164c67d41ad8d66)))) (q (q (q (w 0x105630583e10812 0x326c32d8ced0371 0x6e651782290b6a 0x166420682b51c99) (w 0x28bc36582290372 0x6b42da867b0916 0x121c0a28cad1936 0x1a5c4cf830f0026)) (q (w 0xf842dd8414828b 0x34a46568c9b0cf6 0x2da20d6c5b50d66 0x10320dcce4d1c92) (w 0x1b2c0dc82b50cae 0x326c245867b0452 0x1d7a206c5b5145e 0x5140d6840d0a1e))) (q (q (w 0xc3c0098697133e 0x2c1431e8230835b 0x1d3a118c3f31aa2 0x5160a281ad0d26) (w 0x2552088c11107c1 0xad40d6c81d0622 0x1a6437d86ff0de6 0x199a188c29d028a)) (q (w 0x2322206c6bb0bd6 0x167c4d480910366 0x1244218805908ee 0x105634c8145061e) (w 0x12c433e840d09e1 0x1b2c206c5771ade 0x4c20a8d29006a 0x293c1b38697133e))))))))) (q (q (q (q (q (q (q (q (w 0x1056230830f028a 0x118469480350819 0x25c6fb40358d96 0x1c5c4488dad0b3e) (w 0xc3c0098a4f0a1e 0xb8e25d82e2881b 0x1036009840d144d 0x2abc2e0833b0d71)) (q (w 0xa740d6433b85c6 0x1abc5578a67089a 0x1bfc379833b0cfe 0x176436189bf0df6) (w 0x10343e886cb0aee 0x293c01a84911352 0x4c34b899f06ce 0x1a6420a8145061e))) (q (q (w 0x124418880c8835b 0x17641ef86c3137e 0x293c34c80350d96 0x1a5c4cf801306ce) (w 0xe0a064c145061e 0x19fc55783118b82 0x1f44064833b035a 0x26a43658577081a)) (q (w 0x1a6420a80350922 0xd9c34b899f0026 0xd61878145149e 0x19fc35d835d0b0d) (w 0x267c4d48311155e 0x1a641878a4f0d2e 0x161c4d440c9828a 0x143c2c341ad8d32)))) (q (q (q (w 0x4c4d480c90623 0x1a640a2830f149e 0x4c18889a88193 0x1a640a2830f149e) (w 0xcee18785868623 0xa040cb872b0fa1 0x7240e0885f114a 0xed419d810312aa)) (q (w 0x1a5c4cf80130d32 0x5144d48311099a 0x1e72064c0c90d32 0x26a2188c3dd0a0e) (w 0x7244aa433b8366 0x5c42cf89a90d32 0x267c52780350622 0xc3c06480130d2e))) (q (q (w 0x255201ac1450d32 0x32634c88a50382 0x217c0cb80ff0fa1 0x161c0e483b50206) (w 0x26a40648955099a 0xc3c34b899f0026 0x143c0d640c98d32 0x3241878013149e)) (q (w 0x12ec0868c528193 0x39dc04b809103b6 0x4461f98110828b 0x2a2c08e87e30025) (w 0xc4623e8b96835b 0x6b452281690025 0x207208ec069023a 0x7f208ec11d070a))))) (q (q (q (q (w 0x2eda0b4c06b051a 0x74c2e941ad8f4a 0xc1c0be41d3839e 0xa3617e8aca83fb) (w 0xe0e23d80530efd 0x1784138863b0c19 0x2fbc5fc8c350d8a 0xcf6024833c870b)) (q (w 0x70c10484dd03f9 0x16840b441fd8082 0x25643098489176e 0x22640fe8b65056a) (w 0x2b345a087ab11fa 0x1cec39e8a9b0f76 0x257c4a7814b0326 0x1b2c3fc86c50da2))) (q (q (w 0x24c03f894b10a6 0x6c2368aa51176 0x3c4369893100d2 0xa7403581c315d6) (w 0x2c4c19e82090526 0x43c4a641699596 0x5a6565816903fb 0x8240b4825103b1)) (q (w 0x5a463e894c82d3 0x2d0c1178e2a82d3 0xcf610483390526 0x42403f89eb10ed) (w 0x348c13c88bb0db6 0x297c16e82fd180e 0x1b4c36581690412 0x164470084f2881b)))) (q (q (q (w 0x314c510809c882b 0x17ac003800b01be 0x7ac1598e0d05de 0x5a41048b13081a) (w 0x103636986cb0ae2 0x344416e88311a45 0x8242b8840d04a2 0xb7636581690da6)) (q (w 0x92452f85dd06d1 0xb7419c829305fa 0x241c1048169129a 0x926582894c82d3) (w 0x350c23442dd8412 0x13fc4a587070f56 0x1a400d872905ba 0x1ac0d283e30412))) (q (q (w 0x241c19c81690af6 0x11ac4fc8a9485bb 0x255c104894b07f6 0x241c0d283e302d2) (w 0x183c38387ab0492 0xb7434d86b514f2 0x1614034801b061e 0x1ac53b89570412)) (q (w 0xce40b4857b169a 0x1ad42784069920e 0x37c0348afd129a 0x385412a81e30db6) (w 0xa2c0258b4d0672 0x5a42bd8a770412 0x4243af4069920e 0x8241fd8a5d0517)))))) (q (q (q (q (q (w 0x8240b4857b0492 0x13c6918005120e 0x8240348dcf0016 0x1a61bf890702d2) (w 0x9540f180fb181d 0x29740d588ba84ab 0x214c124887707f6 0x344415d804b06a6)) (q (w 0x7e439482551c16 0x2b2c0e1802706d2 0x5a42bd81a500d2 0x27aa0d5c9070412) (w 0x22ec1fd82dd811a 0xa647058e43134a 0xd5443b8d1116ca 0x2b2c013820906b6))) (q (q (w 0x1a40e18369034a 0xda648381690af6 0xda412a804f0355 0x2b2c0e1802703f2) (w 0x15ec0d2820900d2 0x20d2013c90702d2 0x24c04783fb0212 0x342415d82c11626)) (q (w 0xa4c0b4857b04e6 0x1a64838209004e 0x2d9403481fd03c9 0x8241498d09056a) (w 0x5a42bd82c104e6 0x22ea034c907004e 0x42c1fd887705ba 0x3ee104810f01f6)))) (q (q (q (w 0x214c085c1ad07c9 0x2a94049807f1296 0x1a434d8a7901f6 0x16842c2801b061e) (w 0xb040d283e314ee 0x2c4c03581690af6 0x8240138293053a 0x9244a54069920e)) (q (w 0xacc4ac88530216 0x2b2c17e8b6506ea 0x1ac14e806913aa 0x9c589829304e6) (w 0x29dc0d285a107c6 0x241c104801b0af6 0x19344a6402782d2 0x241c04c8093154a))) (q (q (w 0xd92034c02702d2 0x382c15a800d06a6 0x214c45d809d01f7 0x198419e41a5803e) (w 0x69456582fd06ea 0x9c7148069045e 0x3ea0d2c9070412 0x1ea4011809d10e2)) (q (w 0x9c71488bb034a 0x214c03489070412 0xce416f8374813b 0x241c04e80fb8386) (w 0x10544a6409d804e 0x8c56587a90cca 0x382c5528d311686 0x69601389070412))))) (q (q (q (q (w 0x119c4a789d31299 0x42c3fd83e31612 0x6c2d08e01176e 0x42e42989590912) (w 0x2c243fd8be70d41 0x42c3d483e307ca 0x5a427f8957053a 0x25642448907004e)) (q (w 0x214c034894b013a 0x9c71485bf034a 0x1a404e89070412 0x696366894e8217) (w 0x257c2f280c71cc2 0x25644ab801b0d86 0x2564244810b143e 0x5a4034894b013a))) (q (q (w 0x692034c853004e 0xf943d38bd50b16 0xfcc4a6409d87c6 0x15ac3d4809d1296) (w 0x25641628701045a 0x214c013816912ae 0xa645898267046a 0x276483820900d2)) (q (w 0x31e0298bed1299 0x2d9407d83530be5 0x2c4c133809d0572 0x9c10480690532) (w 0x1bc4a54069920e 0x42e1148708813b 0x1ea445d83f30139 0xa64110822d022a)))) (q (q (q (w 0x22ea04ec20900d6 0x31c08a894b00de 0x2d9416f8acb134a 0xa64133894d013a) (w 0x214c034806b1626 0x1a601389070412 0x1b345f6868d0345 0x1b3c03f8b1300a6)) (q (w 0x137408a810f1cd2 0x1ca4183810b1596 0xb7c0e183550412 0xacc15b8b65004e) (w 0x253403489070576 0x2a9417481d880df 0x1bc1498e0b0892 0x241c104802700d2))) (q (q (w 0x1a60a58192804f 0x3612037c6cb0ff1 0x1b343fc409d8ad6 0x1a3c33581dc818f) (w 0x43e1ee82468217 0x5a630c8213121d 0x68e35483cd0c69 0x2a20d2c6cf0ff1)) (q (w 0xb440ff89f10a36 0x75a0d5c6930cd6 0x14820d6c15302a2 0x21ba0e1c4650aca) (w 0x7666f58357140a 0x21f2076c0ed1545 0xa8c2f841d983b2 0xfac62d41dd853e))))))) (q (q (q (q (q (q (w 0x1b620fcca3307c2 0x13844408df303b2 0x1fe20fec87703b3 0x380c27842138d86) (w 0xe441668370845b 0x1a603d8068845f 0x1ee4ae86331159 0x333a123c6b10ff1)) (q (w 0x26e43e787d91052 0xf3450342498036 0x1fec2d684810c6a 0x18c212ac01b1372) (w 0xf3c1a4834b19b6 0x1e6c15682678036 0xadc4c6864084e7 0x6c42842938566))) (q (q (w 0x184c0318634853f 0xe3c1b840638036 0x1fc63042a38296 0x10e468d8e6e856b) (w 0xb4413f82e68573 0x6c1de83230d2e 0xb1625b87f88583 0x1fe2166c64b05dd)) (q (w 0x192c34442dd8cce 0xb9e325868a85bf 0xf3a177c64b0af5 0x192c26242fd8036) (w 0xce600d86ac860f 0x1fe219ec01b0d4d 0x192c26143498962 0xd4e32584c68697)))) (q (q (q (w 0x1fe21aac4bb0ff1 0x198c3fc43658cba 0xdd600d862e86d3 0x1b7a1bfc01b0dc5) (w 0x6c2b443918036 0xf9600d86e0879f 0x1fe21fdc67d0ff1 0x6c31a42e985d2)) (q (w 0x10563258afc881b 0x3052226c64b1771 0x6c3c744818c96 0x12263258cf6890f) (w 0x26ea245c01b1371 0x1a043fc44b18036 0x12ee00d874a896f 0x271a261c01b1079))) (q (q (w 0x6c42044c58036 0x133600d8706898f 0x273226ec01b1879 0x192c67e44df8036) (w 0x145e3258cf889e7 0x142a2b2c5750ff1 0x192c691450b8c96 0x15c63258a248ad3)) (q (w 0x144a2bac64b1a71 0x192c37745138c96 0x161e00d89d68af7 0x270a2c9c01b13b5) (w 0x192c72845998c96 0x16b600d87ce8b3f 0xe6a1bcc01b06f1 0x6c0c8439b8036))))) (q (q (q (q (w 0xd1e00d83468323 0x26622ddc01b123d 0x6c47345bf8036 0x112e00d844a8b83) (w 0x34622e9c01b0e89 0x6c4f845d98c96 0x17ae32589bc8bbb 0x281a2f8c64b13ed)) (q (w 0x6c0b145f38036 0x101620287f882c7 0x2842305c64b11dd 0x192c29f460d8c96) (w 0x134e32584d28a7f 0xa1a00ac0150ff1 0x6c3ec42878036 0xed61da87f88c5f))) (q (q (w 0x10b2198c64b0661 0x192c0a7442d8c96 0x4e600d8138829f 0xc8a1ecc64b07b1) (w 0x6c0ea43238036 0x95e00d825683ab 0xf021f3c01b07cd 0x192c6bf43c18c96)) (q (w 0x2a600d80a88c63 0xefa222c4450ff1 0x10a43fc43bf8c96 0x18ce34687f88853) (w 0x1fe21cbc01b072d 0x6c2bc46358c9a 0x136e32584da8af3 0x50a171c2e30ff1)))) (q (q (q (w 0x5143fc41438036 0x18ee00d86f4828b 0x1c4a31bc6370ff1 0x1b043fc463d8036) (w 0x35606a87f88c83 0xe12326c7030ff1 0x3ec3fc43858c96 0x5a600d816881f7)) (q (w 0x6aa0d1c01b0345 0x2f943fc401b8036 0x424287822c8357 0x8b61ad873f0c52) (w 0x15e2314c1c71d21 0x26b44d98759071e 0x22c0a881a08c97 0x1bf232bc19f0336))) (q (q (w 0x15b42c5465b8136 0x17c608e85f08b17 0x4455381c50785 0x2b8452d819b1692) (w 0x33c263465d84d6 0x33e30c811d0a7a 0x6540678af10bb1 0x4fc3648a0d1202)) (q (w 0x209c4718af308e2 0x7840f282250da6 0x5840b2826b03c6 0x12cc24040cf834a) (w 0x1a5c0d2416189e2 0x33e067865c82cb 0x9ae15b82b30019 0x11b6552846d0c49)))))) (q (q (q (q (q (w 0x140478251179d 0x14f65aa8aa688e3 0x2fb4112805315ad 0x15b46cb40538136) (w 0x186c40e45d9899a 0x19760ce88228c4b 0x60a2ecc6950bb1 0x3392330cdd902ea)) (q (w 0x1baa331c68f0b46 0x14e448b466585a2 0x762333c93f127a 0xd5c6fc467b838e) (w 0x19fe16884868cfb 0x962340c2d1072d 0x9666f580ff1c2e 0x154a344c0770325))) (q (q (w 0x137c3e087cd068a 0x246444a8922868b 0x1a2e09680ba8aa7 0x80415b80890531) (w 0x1a365c089228403 0x36f2350c1030025 0x9663c8855304b2 0x96612c868d109d)) (q (w 0xeb22a9c1070025 0xc141b1468d84da 0x1aa668084888d4f 0x4a036c06d0b81) (w 0x340431f84170912 0x208c2a48cef02e2 0x84c36386e91776 0x16a615e85a8882f)))) (q (q (q (w 0x1ab655381a9102d 0x1abe55381b30021 0x1ac630a82c107cd 0x28146f583571549) (w 0x7f44a886290d67 0x121a314c0130ebe 0x65c40e80f10c42 0xd5c55346b59c66)) (q (w 0xcfc16886b5140a 0x1ad61d781c70d2e 0x25ec35a876504b1 0x71c36481f910ea) (w 0x1d7c0fe862909c2 0x1b942a4854b0026 0x22840d4899a83f3 0x18a634b86b08a93))) (q (q (w 0x1c840f882a50509 0xa9630a818f0632 0xbdc1cf82610505 0x2f4c328426186d6) (w 0xdbc1cd82370ade 0x1c8c3e9878504c2 0x6340a381f703ea 0x18a424383210292)) (q (w 0x1cbc3b98ac705a2 0x18542618b4f0976 0x23c432841478d2e 0x1f4c17b82fb0a5e) (w 0x8dc11d8723054a 0x62c1cb85dd0646 0x2d3c0a380f501e6 0x12ec2618ac70ee6))))) (q (q (q (q (w 0x51e16886970c2a 0x15620a4c57d1249 0x9865ab885b0a6e 0x23e04780950a79) (w 0x2a9204acb4f0985 0x72455242fb9646 0x13121b5c011154e 0x102c11243978f76)) (q (w 0x12ec3c682fc873f 0xe745f8895e8a7b 0x2f8c56684c48ab3 0x1eac266456f8c1e) (w 0x1b6155806c8ca3 0xaae5dd808106d9 0x170a358c28b1181 0x11d2087c10f146a))) (q (q (w 0x2a9a23ac0811466 0x25340da875f020a 0x41614586b101b2 0x1421c82ab08f5) (w 0x1ad6028847a8d63 0xaac5dd805702fe 0x5fa35cc823000a 0x1ae235dc04700a2)) (q (w 0x1ac43c584c109b2 0x41606c828b020a 0x414145c4eb0025 0x217c29c8860820b) (w 0xe7449844c1909e 0x1354033439d8ab2 0x1abc3e2406787be 0x11ec0248cae8ab3)))) (q (q (q (w 0x41c4d185590876 0x135426c80d9106a 0x139c275806f0912 0xe1c64f45598026) (w 0x10c0a582d10c86 0x240429b86d311b6 0x1f1455388e90d5a 0x96426c84a5020e)) (q (w 0x13ac24484d50d8a 0x414009806f09ce 0x2af449d46ad81b2 0xc841688939128e) (w 0x131c25d87c10ee6 0x2074488838103ee 0x176c2ef8793160a 0x1a5c23080650da6))) (q (q (w 0x126400f847b083a 0x1b1435681191122 0x41412c80d90ab2 0x13ac24483df1b46) (w 0x1294009806f09ce 0x13ac2ac8d5901e2 0x29d21c0c6d10026 0x1f442b686550daa)) (q (w 0x129400f88271586 0x20d22acc92501b2 0x156423d45db820e 0x249433784c3169e) (w 0x11840328da3160a 0xe0416282ef020a 0x4c27584af0b86 0x23442d085e68ab3)))))))) (q (q (q (q (q (q (w 0x123c31e856d03ee 0x233450b82411192 0x22dc4658849118a 0x164c5e58866891f) (w 0x13042b686630b42 0x130c40f806d10c2 0x6cc4d6406d83ee 0x2aec03641b390c6)) (q (w 0x1b625d877303ee 0x96219dc33b10bd 0x123c0d9833b00da 0x2ae40a4848b0ff6) (w 0x11d46e6881d1226 0x1942e18559000a 0x41425280f108c2 0xbbc25784eb09ce))) (q (q (w 0x14a41c08013058a 0x1f1400f877e80db 0x4c03684eb01b2 0xe0c14d41498702) (w 0xb1647c851c8367 0x13ac25282130196 0x131c3e088c3118a 0x41445b88c90d32)) (q (w 0x1941c088fb00da 0x1702065c01308c2 0x24c6e4881d0482 0x1af4468424180d6) (w 0x198c2d0833b866e 0x20740fb8539063e 0x195416888b9096a 0x90406583bf164e)))) (q (q (q (w 0x129407888cd0292 0x1dcc46584e701b2 0x130c5a7881f0976 0x41445b88c90d32) (w 0xe04009806d11f6 0x6f2065c46100ca 0x1a9419d4149987e 0x7dc29c831f0b42)) (q (w 0x107423d8419103a 0x195416888b90292 0x12941df8b270b26 0x12ec3b988c31196) (w 0x1a642618b4f103e 0x1f120a4c46100ca 0xd240878ba1144e 0x23ec46480cb0292))) (q (q (w 0x13ac27380d901e2 0x22dc03683810026 0x442065c8c5020a 0xc046d1820f084a) (w 0x2eea087c4eb09ce 0xc041a481499466 0x4c06584eb09ce 0x83e21b8822837b)) (q (w 0x8c46ee4241968a 0x37341c180510482 0x20140128ab90832 0xbbc26c84d5160a) (w 0x32c18081bd0912 0x13ac273810501b2 0x32e03683810026 0x8c404983831bb9))))) (q (q (q (q (w 0x2f3a0dec2ef1572 0x6f410a80930706 0x14410741bd900a 0x6f45a2808108f6) (w 0x414402802518ce 0x135426c83df0702 0x4c27384eb0912 0x1aec411402580da)) (q (w 0x6ce04981b280a3 0x5fc35d804108f5 0x147c16088ec837b 0x6f40a085490326) (w 0x506230806504b2 0x1f040a080490d69 0x207435584c70e5a 0x3c423080650366))) (q (q (w 0x135426c80cb094a 0x1b427384eb0912 0x4c0128b05124a 0x506082838105de) (w 0x15b426182d11bd9 0x209c36e87d111b6 0x1184032825918ee 0x945828925094a)) (q (w 0xf7c21f810505de 0x4c27384eb0912 0x1b406c81410702 0xdb4083875e8283) (w 0x6f20d9c01301b2 0x20416241bd82ba 0x6f44d185490a86 0x19426387c10d92)))) (q (q (q (w 0x12d440e86ab08c2 0x2c1449281410366 0xbbc26c84d5004a 0x139c08284a50912) (w 0xe04009806d09d6 0xe641f040258196 0x20423a8431008e 0x4645dd80479466)) (q (w 0x13ac08280d9000a 0x46600980250692 0x32c06c85db0d5d 0x11e2065c0130232) (w 0xd240658a3309d6 0x236a0a0c013004a 0x1f44143823d034a 0x504035801f104e))) (q (q (w 0x43c1c080d9103a 0x4c01283490232 0x1dfa00fc10504b2 0x464065801f011a) (w 0x4c275838100da 0x962758556803f 0x1282036c3a5003d 0x136403340cb85a2)) (q (w 0x65432f8a010696 0x78c553801f0116 0x19e06c81e503c2 0x236c26182d11525) (w 0x313a082c46100ca 0x6741a981550206 0x3c403381050daa 0x7940f081e3154e)))))) (q (q (q (q (q (w 0x1b412c81f70c3e 0x7c06c8225103a 0x14ac29188e880cf 0x4fc0ca847b083a) (w 0x41600f80d9094a 0x2e0c087c06f104d 0xa2c082819d00d6 0x131c25d87c1158e)) (q (w 0x7dc30f81a511b6 0x89440e806d04b2 0x1184032801f01b2 0x197c009406780ce) (w 0x1f4455c8012820b 0x7c112806d00ce 0x15f2033c0d903b6 0x1a6400987d10692))) (q (q (w 0x8940ed80670d2e 0x1b412c801f01b2 0x46a033c01f049e 0x7c033806d004a) (w 0x28aa00fc01f0d42 0xb72012c4e90a12 0x52033c06f0aee 0x2b1c25d406d860e)) (q (w 0x16c733818281b3 0xf7c2a3806c80b7 0x46e66c831e8233 0x36ea0a0c4e51749) (w 0x7520cac3d507ae 0xf4c40e8625047a 0x6ce49983af07ae 0x6f653f801f1cd9)))) (q (q (q (w 0x14e32d810d00a5 0x1eb411a8e6308d5 0xd4107c4c703aa 0xf5c1e983d11266) (w 0xf4410742158c32 0x59430c83d707a6 0x1192107c3b1042a 0x131c3d6846b014a)) (q (w 0x18641d883d307a2 0xd40b28932814b 0xaec42a80a502cb 0xd0408d40a5841e) (w 0x11f42f18c6f12e6 0xcb445e806b04fe 0x2f541b0846b08ca 0x13140ea87ad0ee6))) (q (q (w 0xf4c1e883b30976 0xec44a485cd07ae 0x594052881d0c32 0x6c442a40a592c2) (w 0x6f20b2c8bd0237 0x25cc4b18d6b1a52 0x6d44b341b18d26 0x6545bc8338841f)) (q (w 0x13e42d089730682 0x258c0de8d511af6 0x6c44a486c912ea 0x17340d282ef014a) (w 0x8561078948832b 0x196c15d810309c1 0x85445e876300a6 0x25240ca81b312c6))))) (q (q (w 0x21e2029c0a50362 0xf5c5da40a5835e 0x19441b0419587aa 0xf4c38841b18c42) (w 0xf440d8422587aa 0x1bc4b641b187a6 0x259a120c0530463 0x259428e824f8a6e)) (w 0x1f0436286d112ea 0xf541e98195101a 0x90434b805312da 0x483))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,214),(10,995415378846400626),(12,549957784193497929607120731413282958934050),(13,2535600816706641872498391851163703),(15,14161666199),(18,8006855315719552426126),(19,127005874454574),(25,72845750544066088493457553),(26,132499137585207),(29,1035928528602734689),(30,1139543212648169648),(31,160632386989300444661250819980686965194783),(33,544759510679549846363074363538),(34,792727552393306248),(35,7822351841237635571851),(40,990903529056141451),(41,1085494510970495031),(44,936862535705043083),(45,61964384996719718646792331),(49,35667481111210566026248240),(50,639039),(51,1099004767009914994),(52,708129208448498569317777137686),(54,66801195282514881545879698),(55,1925234),(56,1058442131310518414),(57,132505983983792),(60,297135835857880420980431011864),(61,16644276344),(71,96217938935951),(74,203967326699582),(78,9150666051478663774307),(82,83569393819679),(84,35667591841231097060376626),(85,1085487920612253835),(87,86441110967258649601458198),(88,71334740848004539675189385),(90,66498631664601462463430801),(94,842260551895662689),(99,1794162),(100,15436013623),(101,111830250545370408382062647),(102,36574175471417937138941999),(103,118210050777247),(104,1058459723630895168),(106,8523220017003292156018),(107,118761685672083),(108,166583931355198),(112,64987511238522682488291475),(114,64383048328715367900954771),(117,616566985314505793359047762065),(118,544757696220778661555605741707),(119,7674638264415126954119),(125,8892371076209278574706),(127,87421443252359),(130,716155363544612961),(133,37783396492999086156791868),(135,657601420891930730),(136,8523364152535823220878),(140,66801084584032741841150098),(141,79169334026271),(142,63),(145,1103501218134016168),(156,747786514375157185341655736334),(160,1035947225468428422),(161,35667370444245926192472090),(162,571996912696964135681015406706),(163,11327920135987659663918201597774435037508725366812),(164,116562259992734),(167,6863013045421898522739),(176,623997043992364815143595565171),(177,9150666050926625734753),(178,86871082819649),(180,35667259691734886355877950),(181,1085494517749383337),(183,76170444040882567483965588),(184,132505379938449),(189,121508719665298),(194,8892253978219175354504),(200,1393957206464263975729614395201538190475542559),(201,10551816850382935736334),(202,13651122102527513288759),(203,716158662482206859),(208,1278096),(209,62481180028242346940089194846519689281),(210,1532018),(211,8117274542246364078220),(213,1121515066619011186),(214,770202957992124550),(216,4353787422603817115679),(217,837765196122251331),(219,131953543487662),(220,9187564043223227007144),(222,127008090284239),(223,85772108693601),(225,7018540700058759718332985284018202),(229,80273610948643),(232,2028404386284037923462673126735878),(233,1630363545496281123),(234,35667370444266817920155690),(235,94018043199622),(236,10201079832),(237,124804368777350),(238,2271899778576889718031463504797730),(239,1121528812594897041),(240,92918531571846),(241,95117554827398),(242,99515601338502),(246,11437526291494759424041),(252,139103053217907),(253,8043694749126906568850),(254,1245208),(255,37783396492997435882717244),(256,1040427732532715665),(257,309520677413163774677482979388),(259,968361341193633856),(263,4496826399),(264,986402128519151755),(265,2072690),(266,548895),(270,138553297944777),(271,2129900615736198756450881027457048),(272,100617193595030),(273,101716571005067),(274,1558295503346032671),(275,128104850071694),(278,1121514517198987417),(279,11585073224685896048666),(280,7651278915),(281,91277847448039477437923375),(287,104576031409769848825667615),(288,1085494508286074935),(289,37783285790013895976951867),(290,990878239617548315),(291,8486470661086043594866),(292,20771581043231999301519647839170813978),(295,68725718605891),(298,2454463750047336555212186703110206),(299,227057070882875),(300,1490998),(304,1135026962529263709),(305,117570471193471488694116358),(307,2329668621640077112017333441217684011361398714820307845154),(309,810745251450986635),(311,37783396492997436956704830),(313,156341414694711391859883995551988250118672553321991934491327103010),(315,9335151500564001693844),(316,101167351849095),(320,8892267487368790024334),(324,842269349196734603),(326,8523229028602338467990),(327,995414828620832910),(329,6641625099887354978401),(335,96718234826099057001693231),(337,94905288935630121780789279),(338,27587103532848423718288243475398351234539247034378),(341,932331994083352710),(342,123616834470152191827386402),(344,309520677302469796687564628027),(346,61057211016662830317445259),(348,8080619774019407945867),(353,4464621029226359275576),(358,837768498751094899),(362,228709022744686),(363,1116994974383554617),(364,1049465170840576134),(365,995415378242396298),(367,1117027411990839411),(369,9003029039695694815346),(370,810744151738220686),(371,1135041810500321395),(372,100617327632498),(373,837769598330101906),(374,56826413423925238221193362),(375,15705333875),(381,702641815480746081),(382,11806208975238779568176),(385,51686191006029058138398770),(387,981901281160478835),(389,136903090692231),(392,132498466873425),(395,10469777433),(396,117570471175457090184601610),(398,11437499272096421175318),(401,4243246565351491977242),(402,1414190210337841178),(403,1080983221607956624),(404,292188608102538697478144049178),(405,86869069873182),(406,1630431715351429187),(408,623997044287575774020696080499),(414,13872496543863466164312),(417,10603716663),(418,1349351632678799754947238800162535962763804678),(419,35667370241577345085685798),(420,118211795902578),(422,711649014735487073),(423,264946977058590268120166260767),(424,2434136759790973803798492227059736),(426,118211661160562),(427,118208171483271),(428,6936818031167041331340),(434,134704335839346),(436,14161436786),(437,80274013634694),(438,86871217619078),(439,1414163272303001642),(440,1414163272303001626),(441,1414163272302936090),(442,13577312605488510992464),(444,2454456321499705461409618837618702),(445,981901281160814738),(446,968382784086392978),(447,1711436585126035516),(449,8634058125027579355278),(450,4766878825091691523225683280257139),(452,307042983687456028022492430370),(456,1711436585663037500),(459,190773187166270),(461,4353913519544891490351),(462,138550948626493),(463,932341340804563078),(471,516155),(472,516151),(473,235303408091183),(474,972895727683526770),(475,104580717454789893650120730),(476,18777556488058128429460754557214982154),(477,12483543098),(479,1103501769634365555),(480,9187460449436949430387),(481,968361341193633816),(482,1135026963468754974),(484,990894732963119243),(487,1585320401323098192),(492,569518312498392242719450267763),(498,1711436585662906428),(499,35667370210042800435806222),(500,1837511533753065478),(502,127007486197902),(506,128652524994625),(509,136905641074802),(511,12549873719),(513,119857371422810),(514,74961739721824905826025586),(517,113811198828691),(518,13577312605488242360368),(522,136347428741184),(523,139104395960478),(527,2028466290842674116885172300431366),(528,995413729243398294),(531,131956831281216),(532,8523364149785433104498),(533,7933045820878834753671),(534,76171514199764863649734771),(539,8117274542246028517515),(546,842273745229897842),(548,1040428282691068039),(549,517249969260297448407461202620828797698114),(550,1117027412326383731),(553,96218677100583),(562,12322920481182758551622),(563,100949364703452945466384398),(564,12322920481182758518798),(565,12322920480632667160590),(566,579425760714617726263345889344),(567,131957099716687),(568,8671005642625087955083),(576,9298280537014675341427),(577,100617461899411),(579,35667370241581743669133334),(580,8043753311868605218931),(581,227057070882878),(582,10604478561),(586,12322785372643577421855),(589,13208413754460270542886),(590,131955691233486),(593,118210990121095),(597,10671538191),(598,4206317070399232958482),(600,36574359997421963809636408),(603,9335020892325443477618),(605,237502431346750),(606,1035928531287400595),(607,309519165923766794971811274812),(609,230905361580094),(610,228706338324542),(611,235303408091198),(614,233104384835646),(616,1035949424760234190),(617,569518312461471699435135221875),(621,76171514199764863985188979),(622,35667259696244533498601534),(623,1927607168686473278),(625,264946674421302480245042307086),(631,7933045819780329840787),(633,76171514199764863985320051),(637,262473513392659557448776220682),(639,128656685785152),(640,1053941280395296874),(642,109411771653779054783848495),(645,9187460451637516640371),(648,136903761952921),(649,9298280537015010918515),(650,14631026778),(651,8523377665534265466995),(652,15704768618),(654,1558296054712647754),(656,1558296054712582170),(657,1558295504352788506),(658,8154447287659701821638),(663,11437499272096421175334),(666,126457662529600),(670,35667370255095841421721648),(671,7785363769252576936051),(672,128658296397888),(679,37783285817038243527098430),(680,113810125013131),(681,10268893319),(682,842260002139848801),(685,968376734893449369),(686,16912728188),(687,136347428249630),(689,309521583996816496009513918526),(690,74962256311735308865028210),(692,6863013045421294633075),(695,37783285803524145103224892),(696,623997044287575771271648575603),(697,1116992773749678110),(698,1135041810500395123),(699,15705358563),(700,2292184664665230442981363114508336),(701,134705007009907),(702,69823804979456633566838958),(707,4243233078742872473638),(709,109412029908202684592807978),(713,35667591841231098134282302),(715,104579020079579251822182474),(716,9297807598024261525520),(719,9298239943588489093232),(724,8892267487368790024328),(725,7932928700348475007112),(726,4353927030343773601818),(727,131951999451233),(728,9187559539076259971189),(729,8043618172539877081231),(732,1053962173398212751),(733,1945621567195955262),(734,16912613500),(735,1693419988264460376),(736,463901001410535438),(738,9187577545777181294761),(743,1058460275534078091),(745,4353927030343773536282),(746,309520677413177290974326120510),(748,34760676084064395414978602),(750,4243246565901516333082),(756,990895282718982284),(757,136354877857907),(759,113648177709826068980858976),(760,623996741244130806466526052412),(761,36574359970397067510530104),(762,272379453587957883988618067982),(763,7933018772341022417032),(767,114363102224523),(769,927828391099752463),(770,32340979549718945017839630),(771,9298240007368015487118),(773,569516195771272647961903939699),(774,981902925864427635),(785,8855364983772758269967),(786,11677851755),(787,121510599155912),(788,284760363367005101018820329494),(791,35667370376708975755771930),(792,981904029939548275),(793,121510464962674),(794,8634044614227690414194),(795,62678673104960),(796,1080977166776803392),(797,37783211921946417352228890),(800,968391028141899890),(801,12765561280206010277919),(805,343044507442535741727573823938123696373808),(806,986406525491798130),(811,113810125013139),(812,209467569258606),(814,10470244494),(816,544759510679549846363074297994),(817,886401642377635723551718563878),(818,70730646769448073858342963),(819,7261682063565781206096727329161263),(822,1085496716705276043),(824,75264229494199290384801945),(828,111225787599531549674766416),(829,10201342017),(830,7932816110357320966240),(831,292188609947226617297316012054),(832,35667554911686113263738906),(833,972877035583225992),(834,71334740861516985543000203),(836,86441110967249853172858887),(837,65591900248760962237186188),(838,1135011022429913265),(847,72846414644858892733243558),(848,10671562903),(849,76470351061902905220145289),(851,1116996623853338792),(852,596758433602663867491290783859),(853,128658296397871),(857,968361341596344384),(861,990903528989032587),(882,1278104),(883,8634112156672665083962),(886,968358042658750528),(891,8486470663288824971398),(892,1085463728135282833),(894,1040449725315334286),(898,267427390608980068933149515790),(901,5866771763053768785984),(902,12765628834750780792858),(903,1058459725174530187),(906,5030631862443535578108080519888943),(908,6752323568832181616776),(909,968389382498607239),(910,14351864145614343323654),(911,8486466158039661658246),(912,14315123789751604543522),(913,14942159955973048975366),(914,15089733908562725388294),(917,118761685377159),(918,3514655),(919,3547451),(920,65289927295974515405848711),(924,3383583),(927,1121530462063755417),(928,3547423),(932,111225344855148633803726895),(934,16979517495),(935,16644292728),(940,1135039063197065312),(943,1294488),(945,968387731083485319),(946,968374535870193809),(948,75264524642109965081100456),(953,3547447),(954,76473708761179823500034248),(955,113810125070475),(963,80273610948675),(965,995415378779332754),(966,3547457),(972,9335043388333347782801),(975,262473514573395310948597170186),(981,3481935),(982,3514703),(984,977399330801049742),(986,1121528812259319953),(988,73752592532275843088703636),(989,3416411),(992,3514715),(996,14020088512500852293692),(998,3514721),(1000,1035908187906162790),(1011,32644945066126123295170586),(1013,2974043),(1022,15704719466),(1023,1040445877024596103),(1025,272379151024434571454303518762),(1027,3383667),(1028,981897975645864011),(1032,1080944184179867760),(1037,13825704014),(1038,1425454),(1039,3449191),(1040,118761685925911),(1041,1294492),(1043,1053922586415644778),(1049,7969961800084342595720),(1051,35667481079691966308540478),(1053,6789090952341408063623),(1055,8855364983771751915550),(1057,11806479192865622130736),(1058,119857237205082),(1061,11437526296992653131814),(1062,13825605710),(1069,9298140877039728304144),(1074,596734554919356978718689050764),(1076,52896334436872588398477409),(1082,12483493946),(1087,1245328),(1090,264948790484262719457119920175),(1091,8322367552),(1092,517514552801962505459857457288),(1095,131951865233505),(1109,8154438258465516388488),(1111,128653330301025),(1114,108207457569732895869517894),(1127,547222695745580433061920735368),(1129,16107421808),(1130,73752592536779443454320793),(1131,1058442130840871051),(1133,837749804301860922),(1135,120407194738827),(1137,927821796849270862),(1140,981864992377716826),(1147,15436333158),(1151,12483526714),(1152,1134987379708313724),(1159,12322906976431257542726),(1161,131957100232815),(1162,131951865233473),(1170,126456051982451),(1172,131955220668463),(1174,94904624852840169098043423),(1219,792720405366407304),(1230,69521389070625237620080840),(1232,309521584070553912365539541018),(1233,10604478608),(1243,37783396492997435614281784),(1255,37783285789990254262239274),(1256,37783285803524145908678718),(1258,1040432681274695830),(1260,12322934001327489499206),(1264,14832836817),(1265,113813011112078),(1266,4464634545523806371902),(1267,13208413754460270772294),(1268,11142342353119804121105),(1270,37783285803524144297918512),(1273,1117019159009239136),(1277,1058459725644046478),(1278,932357836364963985),(1279,3449209),(1281,119311441690777),(1282,118208171581587),(1286,788210208669253766),(1289,7651278944),(1290,118208171548814),(1292,3481959),(1303,1121528813870317752),(1304,972895731307700371),(1305,116562259992721),(1307,1058448728514674830),(1310,1393961291182158803052055612238810979617955874),(1313,9187564034978970435768),(1316,792713258406576209),(1318,8892262983769162653838),(1319,136354878374007),(1320,986375739971518560),(1321,11142315338119512449038),(1323,79171280183327),(1325,118210050646163),(1326,968374535870169230),(1330,7674777866107433869448),(1331,132506722082992),(1333,8744747577974642131084),(1341,1121523864993988761),(1344,8117490716677812420753),(1347,39216688545572550453213186462703657100),(1355,3383643),(1356,4462667441652123926058495919726737),(1357,3416379),(1362,80273610948672),(1363,80273610948704),(1364,6862904954082770862138),(1366,1040449725382910154),(1374,12765709902292852555850),(1378,8080633257327412322444),(1379,3547439),(1381,1040432131183337622),(1382,3416445),(1383,136351656443961),(1385,932341340804694166),(1386,111611101716619),(1394,87421510426771),(1407,136351656632384),(1408,136351656632416),(1411,120410952949907),(1412,3383631),(1417,1040432130981970062),(1419,1053955573106466846),(1421,113261375512640),(1429,118207567044679),(1430,8080597228530393317516),(1433,118211795427475),(1435,7969817691493336531089),(1436,1117019162029252638),(1443,309521584070648513799190675530),(1445,10670530575),(1447,3449203),(1451,119856431898714),(1455,87421711728787),(1456,65289669010057027776749704),(1466,9298275992726473170974),(1467,3416435),(1470,1040445877024710791),(1473,747749033136291575730863915022),(1482,1053944579265749130),(1486,10671538203),(1488,132505379938511),(1493,11585073225236054728730),(1494,1058466322848465038),(1497,13825720398),(1501,1294480),(1502,7969930299079226622057),(1503,7600896314764337471503),(1507,111228775972070390909116463),(1508,3481963),(1511,8486322025257252274310),(1514,3416427),(1515,9187311814154826997899),(1520,113810125037703),(1521,14020088508102268911676),(1525,8486326530506415587462),(1526,1040449725315760270),(1529,118211594215559),(1531,995413729243439254),(1532,936862535503962271),(1533,927828388952268815),(1535,118211594494102),(1538,9150670557827942711496),(1547,100616455315603),(1549,9187577558973267247304),(1551,96217938993287),(1553,100616656593031),(1556,87421510361227),(1561,136905573990569),(1567,309520677191744295698673778750),(1570,13356005721448725102666),(1577,1040449725517127830),(1578,12765709902292852490266),(1581,936862535235395729),(1582,113810125013137),(1589,118209782210702),(1593,118761685926023),(1596,936828446481719311),(1600,8486475169637500305608),(1603,109413756493959),(1613,1121530463808970968),(1619,74961333870937287085834423),(1629,1040449725516660871),(1631,72543223806133316550246540),(1635,2941275),(1641,7969822201690302128264),(1647,118211594018951),(1654,972895731106177177),(1655,139103053611165),(1663,972895730301067417),(1665,968386083359547545),(1666,968389381894381703),(1671,101167351980179),(1674,111225787599531549473382477),(1677,121510733349021),(1679,120407194837142),(1680,13577348635934797389872),(1682,1121523315238314134),(1683,819742001586921502),(1685,100067437764751),(1687,9187518998982964994201),(1696,716157561896435770),(1699,932347937874485393),(1704,1044962122311327951),(1707,9335174029561080512725),(1710,932325396946477102),(1716,87421711753363),(1718,1058460275534569670),(1719,76171514199766512648708300),(1720,1085485721589465289),(1724,1058442681200550027),(1726,1062978720112394410),(1729,1040449725315375251),(1730,9150666051479267909830),(1731,1121523315305160857),(1732,716158662482223246),(1747,1117006520397512823),(1750,968387729405624455),(1755,1058459725644292241),(1762,1085463728873414798),(1766,932356186829086859),(1770,16979411040),(1778,7969898747490334834833),(1780,1121528814205984944),(1781,87421711687819),(1789,131951596798049),(1792,131957033476281),(1795,972895727415115923),(1796,8597218685024632193230),(1797,96768768655499),(1804,130305752514731),(1807,15975362285431414972430),(1809,10604445793),(1817,96217939026059),(1819,96217938968721),(1826,968375087236792473),(1827,113643491687329515422146616),(1830,98967590600871),(1835,932341340804661275),(1838,1080949682677350497),(1842,87421711728779),(1844,1022435325195247754),(1854,126457662529632),(1857,94907281256061970101428255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90413fc6d31265 0x2af2029c05312da 0x22f2120c3d507a6 0x395c45e4287836a) (w 0x2594145c2250a46 0x187407889610da2 0x1dcc3e084c5063a 0x654407880d16ee)) (q (w 0x25ac34c83d507a6 0xb0613f805300de 0xa2e1ea83d30515 0x7dc2c78a190999) (w 0xb04162c9090c3e 0x25ac34c83d707a2 0x29ec4b142c180a6 0xfc67688bc85bb))) (q (q (w 0x290c168896512c6 0xf5c288806f0da2 0x14c4b5869907aa 0x24cc16083370b9a) (w 0x2522180c27b0da6 0xb0418089730682 0x21e419f89488603 0x2522180c2c10602)) (q (w 0xaec08dc8bd0236 0x17e4217864517f2 0xc064b083010922 0x207c2c485a105b9) (w 0xcfc4b988790986 0x1a641eb83d10682 0x252419b805312d6 0x14c4b583010c3a)))) (q (q (q (w 0xf5c1e882c50582 0xb06029896b0d32 0xb0616083af04fd 0x162423283110ba1) (w 0x133440f87ab1792 0xf5c1e983d10986 0x25ac34c83b10c2e 0xb16160896d00a6)) (q (w 0x126416ec1c910a9 0x16242d0863f12ce 0x178c1e884c3103e 0x1a642668bc90ba2) (w 0x25b430b83d700ca 0xf4c029896b0582 0x14e4a482c512c2 0x83e4a4820f1179))) (q (q (w 0xb0662286c912e9 0x1a5c162c4cd1792 0xef41eb83d3034a 0xc06029896f0c2a) (w 0x242418086d312d9 0x11ac5a585228603 0x6c43d587c1117a 0xf4c1e884cd098e)) (q (w 0x6c630a896507aa 0x25b44b2824f1109 0x84c03780c712ea 0x1a5c49983d507ae) (w 0x6c2188c9090602 0x25bc48483bd018e 0x6520d8c31100a6 0xc440d88095812a))))) (q (q (q (q (w 0x25bc4848615077a 0x6c6180893300a6 0x242430a83bd0129 0xc04499805312de) (w 0x25d461f89648623 0xf541e982130da2 0x25bc4848615077a 0x6cc4b6831100a6)) (q (w 0x15f219cc9670602 0x258c0de8507028a 0xce406486970abe 0x6c44b0830f0312) (w 0x143c0528966828b 0x1a4c4b98963037a 0x22f40d889610192 0xc4411840a5828a))) (q (q (w 0x29618080a50366 0x31c4b283970449 0x25ac30881a51266 0x1184032805312de) (w 0x6c604c8dac828b 0xa2c238810d0f0d 0x131c0ea87c112da 0x24cc11a80c712ca)) (q (w 0x26c0678763179e 0xf5c1e98145117a 0x25ac30880a5061e 0x1184032805312de) (w 0xee40ea414592c6 0xb2c369896d065a 0x2f242c486550b4e 0x130c266881f169e)))) (q (q (q (w 0xf5c1e983d106ce 0x9ec1ea800112d2 0x14c4b78611014a 0x24ca000c46100ca) (w 0x1940a28001012a 0x25bc4b5861108c2 0xebc04a400180a6 0x18ac037832c80cb)) (q (w 0x1eac5e4858908ca 0xf4426184cd103e 0x44b083d707a6 0x25ac3088065075e) (w 0x256499805312de 0x1ac3158a370659 0x163c235846503de 0x207c3d58bc90b12))) (q (q (w 0xf4c1e884c3099a 0x25ac30880a507ae 0x44b0805312de 0x2940678343012a) (w 0x70444d4001812a 0x60008962812b 0x33e1d783ff1265 0x25b4406819500dd)) (q (w 0x25bc06784c70c1e 0x183c4b6827f00a6 0x33c029896f098e 0x25b430782c4828b) (w 0x25bc1eb83d30da6 0x258a0cac0cf00a6 0x4049843b17da 0x44c4b141d5814a)))))) (q (q (q (q (q (w 0x259401f828b117a 0xf5c04c83f7175a 0x25b4230827b07aa 0xfc0ea8786807f) (w 0x194168860f12da 0x14c4b781951266 0x5143e08001014a 0x259c0d788bc807f)) (q (w 0x1bf4012810d10f2 0x60008963037a 0x404d808d0235 0x25b2000c03f014a) (w 0x13345e483d70582 0x184c0328933019e 0x14c4b7800112c2 0x19449986d307a6))) (q (q (w 0x25bc00089610c26 0x96037800180a6 0x2f24622821312e9 0x944b6860f099a) (w 0x25bc1eb83d30002 0x902000c0cf00a6 0x25d44b28c450fd6 0x1bc10980c712da)) (q (w 0x14c4b783d707a6 0x64b380010d2e 0x25240b882dd12cd 0x4043208962804b) (w 0x25240da867b117a 0x944b380011236 0xf4c1278802804b 0x25944ba83d507ae)))) (q (q (q (w 0x8f4037896d018e 0x1bc4b689090c4a 0x259a01fc1a51266 0xbf43c48a970482) (w 0x3ec34f8337053a 0x24cc1c7803f0412 0x448d8949034a 0x31c4b28975023a)) (q (w 0x96109802500de 0x187c4b081b11211 0xec26281170c3a 0x25ac000891b0d22) (w 0x694116867a807f 0x9043dd803f12e6 0x25241098975023a 0x31c4b280011236))) (q (q (w 0x964b38963004a 0xfe4b08091041d 0x89409f8a5d1179 0xfc3f687c10a46) (w 0x18d411e87870bae 0xf4c30a806f12da 0x944b783d507ae 0x31c4b281a51266)) (q (w 0x448d830b12c6 0x31ac4b1403f92c2 0x83c029c0011236 0x266037863480cb) (w 0x2643c3809300c9 0x246c185803f1212 0xfe4b189610002 0xfcc589870f0705))))) (q (q (q (q (w 0x1efc50c89e712d6 0x24c02988bd044a 0x448d83d707a2 0x944b780c712ca) (w 0x258c4b081a51266 0x22f2032c03f12e6 0x1bf43e08115044a 0x1a442eb896b0fda)) (q (w 0xf5c1e981b3047a 0x69449980011236 0x258c4b080c712ca 0x242430a803f12e6) (w 0x33204cc02512de 0x2fb423b896b08fa 0xebc04c896d0876 0x258c4b081a51266))) (q (q (w 0x2424154803f12e6 0x944b7894900ca 0x244040816480cb 0x1964b0894900ca) (w 0x1e1c174842917d5 0x22f408a809b012e 0x2584000891b042a 0x279a04cc06512c6)) (q (w 0x4fc4b58523198e 0xf4408a8a5d0dfa 0x246c1ea83d707a6 0x2594012896f0002) (w 0x25cc4b18961018e 0x361204dc099007e 0x6f41f986fd1cd2 0x1efc50c89e712d6)))) (q (q (q (w 0x26404d88bd044a 0x258c01f897300ca 0x246c1eb83d112c2 0x25bc06389650002) (w 0xfe0d28933004a 0x1efc3d589d912cd 0x25941e983d1044a 0xfc0d28933018e)) (q (w 0x22f2032c02512de 0x258a029c06500a6 0x148c09f819b022a 0x1eec11288bd07aa) (w 0x14c035846b0f4e 0x944b7803f0c26 0x31c4b283d307a2 0x448d81a51266))) (q (q (w 0xa431884f4804b 0x5442b4878717e6 0x940ab815502a6 0x66c000891b022a) (w 0x258c000891b022a 0x64b38949012a 0x960de89e11559 0x25244b38001050d)) (q (w 0xa61f980128003 0x96201fc1710c89 0xfac12340538d32 0x392032c35509ee) (w 0x314c4d440958966 0x26b4309861112f6 0x153426a84208133 0x254452b88c48137))))))) (q (q (q (q (q (q (w 0x255c33585d4814b 0x3364ae894f12be 0x33e0de85070221 0x11cc2768081064d) (w 0x1eb41d940e588f6 0x26b207dc621092a 0x40645488cd0352 0x11ba086ce5d1359)) (q (w 0x36452941158da6 0x47440e89c11226 0x11f414e80c281b3 0x1a5c28783b4822f) (w 0x26b208dc1890abe 0x5165728151111e 0x5140868a051325 0x24a431183e6821b))) (q (q (w 0x4741424145919a 0x59608e828282ab 0x64a0cac11d05f9 0x47418f4193823a) (w 0x6be08e831a8353 0x30fa0d8c11d0641 0x4744db41b3823a 0x83e08e848683ab)) (q (w 0x12c210ac11d0915 0x47441b4225823a 0x90608e84ba8463 0x1312127c11d0985) (w 0x474263427b823a 0xa0e08e84cc84ff 0xa142c11d09b9 0x439140038002)))) (q (q (q (w 0xa2e0008724850f 0x137a160c0010e39 0x4744e842c5823a 0xb7608e85868597) (w 0x2792174c11d0b25 0x4740ff42fd823a 0xc0608e837883ff 0x642185c11d13d9)) (q (w 0x418c41918002 0x74600081d08623 0xd1a131c00104c5 0x4741014319823a) (w 0xc6e08e85ba8407 0xb0a18fc0010895 0x4742a742c3823a 0xc9e08e85628643))) (q (q (w 0x18ba196c11d0be5 0x451e4339823a 0x9be08e826e8677 0x2a203cc00100f1) (w 0x4742bc40a9823a 0xd0e08e8714867f 0x1a2124c11d0491 0x47400d4069823a)) (q (w 0x18e08e80628037 0x9ce000811d04e5 0x99e08e800104cd 0x42a0b4c11d02d1) (w 0x47414f410b823a 0x95608e8254853f 0x19fa1a3c11d0c95 0x474057434b823a))))) (q (q (q (q (w 0xd4e08e8688815f 0x15ba1a2c11d0689 0x4742ec4361823a 0xe0608e8b8286f3) (w 0xa96000811d0549 0x51a1c1c11d0a79 0x332000c001023a 0x156c46640cd823a)) (q (w 0x256448a8dfb036a 0x1c6c215411d935a 0xe5e30c8466828f 0x19e21ccc6911c8d) (w 0x2f42aa43a58c1e 0x1b6036878a817b 0x198a1bcc61706f1 0x1a5c34043af8c1e))) (q (q (w 0xed630c85f48763 0x2eea1dcc35b145d 0x6821dec0ab0122 0x11dc5d084af0572) (w 0x10e40098d710156 0x59c41140ab877a 0x20404889a2877b 0x1438f43d18cba)) (q (w 0xef41e843d38872 0x15c40b180a4877b 0xf4c0a084af1466 0x7c29f82110412) (w 0x37344f184770572 0x31c21c80050126 0x392052c3bd0156 0x10e415c83db07d6)))) (q (q (q (w 0x39400f860a81cb 0xaaa108c0c7000a 0x1410883d30122 0xbfc16642118016) (w 0x3544700832f0306 0x104368801f05de 0x2fb40de802501ca 0x57c05282110026)) (q (w 0x31c21c800b077a 0x10636386d50156 0x29649885dd1231 0x2fb4020804f179d) (w 0x39604980050872 0x10e44f18d1b0cb9 0x2b4c0a442118126 0x844298801f095e))) (q (q (w 0x24c21c80e508ee 0x12bc00940938026 0x2dd44f4859e81cb 0x5244f489ca8293) (w 0x1664433414996ea 0x33c00941498292 0x1b9a067cda7124a 0x52432780a90cca)) (q (w 0x2b1c5a78055046a 0x904127857108b2 0x1ec43558ba107c2 0x24c40e8bed095e) (w 0x11dc36a86c70da2 0x10e44f1847b019e 0x4c2528041018e 0x33c15c89a2819f)))))) (q (q (q (q (q (w 0x33e0ce843913c6 0xae4411414991be 0x39451941498292 0x524067843908ee) (w 0xaaa067c43913c6 0x33c048800b000a 0x33e49280c68123 0xa2c2d283e905b9)) (q (w 0x24f446c866703ee 0x31a072c3b11282 0x22dc46588b90762 0x39416981b08293) (w 0x24f449f807503ee 0x9043b9862907ce 0x1d6355824f103e 0x229c150822f0549))) (q (q (w 0x4e447989b5127e 0x3cc07a818f01ca 0x2b1c397881f00ea 0x4040638241049e) (w 0x2ac067814904b2 0xe423086d10d56 0x4fc049881d0082 0x2440b3816d02be)) (q (w 0x10e4048804907da 0xf841f889008083 0x852024c0e901a6 0x2cac24d40758d2a) (w 0xb1c15140918586 0x9ac073817c8127 0xe54192837e8157 0x34e08f887e819f)))) (q (q (q (w 0x14d422481ad0339 0x71c044829708c2 0xaec4ac40e581a6 0x3cc072889881e7) (w 0x34c0e381bb0c26 0x351c236854081cb 0x252c068840b0eee 0x71c06980e5062e)) (q (w 0x346068894a81a7 0x34e08f80d30ebd 0x672072c11f0ebd 0x19b45be8aa502a2) (w 0x1ff44aa808b0932 0x47c58d86e512b2 0x187c30a8625038e 0x3ce06980e5103a))) (q (q (w 0x6fc3bb8105033d 0x281400940f5823e 0x1ddc07a80970022 0x39407981bf10ae) (w 0x714069881d0c42 0x184c40840d3823e 0x3444ab40e591c6 0x18543078613103a)) (q (w 0x2f841cf40d192b2 0x35a400840f38eee 0x6845dd8e33183e 0x4407c865681eb) (w 0x6845dd877717c2 0x3d440e862110ae 0x2a92008c0d303fa 0x307c38540f58cae))))) (q (q (q (q (w 0x6845dd8b1b1c66 0x15445f080f48203 0x7243508bbb0202 0x34c0fe8bbb0022) (w 0x34437c8b1a8023 0x40607c8e3681eb 0x20743108b5f1139 0x283207cc0f90202)) (q (w 0x238c310881d0112 0x18846f5889c8113 0x3e404486f9103a 0x3d40e080ff03fa) (w 0x22600880d303fa 0x3e648a86131035 0x3e460f8e3301c9 0x224494881d0202))) (q (q (w 0x34c0fe801101ea 0x39635081968113 0x4340728be11021 0x396079881d0c2a) (w 0x94456a83851af1 0x1bc17281e511ae 0x102c0388201183e 0x39448a8615103a)) (q (w 0x22c06981fd01a2 0x316a038c0890022 0x22403884990052 0x1ffc1a640718022) (w 0xaa044c66d0932 0xd34016820b0aa6 0x34c0fe80290e1e 0x2242d78615103a)))) (q (q (q (w 0x18546ae80710022 0x1c400880890b5e 0xae04288688053 0x16bc15d8d790699) (w 0x188440e80110c26 0x112403880291766 0x184c40e85af0576 0x440148bb30c42)) (q (w 0xea405a401180e2 0x4f2014c48d0526 0x4da038c35f0a22 0x15c1a6408986b6) (w 0x123471180bf01de 0x6e2015cbbb0056 0x2d664d80eb0d0e 0xae5dd81710055))) (q (q (w 0x1e2068c0f10361 0x188440e4079880e 0x39614689d481a7 0x24c2075c2bf02d5) (w 0x9ba077c94f0296 0xacc5dd40f38a6e 0x41c016868281eb 0xae15d802a81f3)) (q (w 0x23a207fc6970651 0x37ac1ab89010a6e 0xd2a080ca0510b6 0x281433e41058d2e) (w 0x35046148aa6821b 0x4e61ab836714b6 0xf9a0a4c1ef0b39 0x24a40a28629177e)))))))) (q (q (q (q (q (q (q (w 0x190c4cd41458d2e 0x5ae1e788c51276 0x37920b6c31107cd 0x16cc05f418f8a1a) (w 0x6b6083883a833b 0x6a2054c2d10151 0x2460fb809101e2 0x7d4390826302d9)) (q (w 0x55411d823703e2 0x5961208ac702ca 0x26ac49d8e1f0481 0x27c326801482db) (w 0x1f04386810e813f 0x14b466f410f84fe 0x9641b483348373 0x2d5c13083390abe))) (q (q (w 0x181450941bb894a 0x21744a8838f054e 0x143c2de81bb1276 0x624306872b19be) (w 0x66c09f802100d6 0x207404b884d0c42 0x156c0898d1f183e 0x5b20ddc0830342)) (q (w 0x9da0dfcb010d8a 0xcd4097800906ca 0x143c0df83331846 0x1404f872b19be) (w 0x18840d0802100d6 0x207442e82a7109a 0xeda04fc60d12a2 0x1b141fa41bf80de)))) (q (q (q (w 0x12942918423037e 0x1f045ab860d19be 0x157c42686210766 0x1caa0dfc259103a) (w 0x1b413b41c58a1e 0x4bc00483650692 0xcd40a3814f0e56 0x27c0df83331846)) (q (w 0x68468f855b0376 0x20c60f8189000e 0x4fc0e280970042 0x1bc204bc1130336) (w 0x4cc091818708ba 0x39c38c83a919de 0x143450181a10376 0x44c04b81e90d06))) (q (q (w 0x3da00ec01d0106 0x2e2001c0030e6a 0x67a04bc0c108b2 0x21fa00ec113003a) (w 0x44c00e819f0106 0x208c2518d1a803b 0x2ea041c01d0ebe 0x208c501805f0372)) (q (w 0x745dd875f005a 0x1b54363868c813f 0x27c596818301ce 0x20c501805f0186) (w 0x1d7c5dd802d1046 0x9b40044083803a 0x27e06181830452 0xf8400483f116c1))))) (q (q (q (q (w 0x2ea060c05f00ba 0x4ec07480c10e56 0xb404180f9026a 0x1d7c4118bbb020e) (w 0x1cc45dd4083803a 0x3de00e875f003a 0x302089c01d0ebd 0x3e409d813501d2)) (q (w 0x44c0838bbb005a 0x74411801d01ee 0x6b435381868183 0xafc00480e70e32) (w 0x30c28781070b52 0x208c501805f005a 0x3de00e80c11776 0x11140ba809f04f1))) (q (q (w 0x30c0db8007000a 0x208c02f80bb010a 0x1b241dd409f9776 0x2b1c138860914a6) (w 0x1464220824108be 0x27c12c869300de 0x337c306811901ee 0x1d3c0418007000a)) (q (w 0x30c14e806b0a1e 0x2ecc042881d0c42 0x17c01680bb010e 0x3045dd88231406) (w 0x20e00e875f003a 0x1d7a042c01d1775 0xb600e8085005a 0x14b418381a50cc1)))) (q (q (q (w 0x31cc00380050bd2 0x8a4004826d08b2 0xf8404b80f90276 0x4d4074872b0946) (w 0x208c3af802d020e 0x46400e8bbb0106 0x1c2518c7307c2 0x41c09a80e91466)) (q (w 0x2eec411875f005a 0x2fea042c083003a 0xadc40e85c10686 0x4cc12c80e70012) (w 0x2eec411875f190e 0x1d3c47b8691053a 0xc141148008810f 0xfe404b826d010e))) (q (q (w 0x41c016847d0046 0x5c45198a030a1e 0x2eec3af80850a12 0x1d7a004c01d0106) (w 0x2542011c01d1a0a 0xb0c0318087879a 0x27e2d18691064e 0x1d3c27c847d0aba)) (q (w 0x234c5198bb30a1e 0x1d7c042850902e2 0x30600e80831776 0x3de10986c70c61) (w 0xed440484230805 0x842e5859b0ad6 0xeb404b81e700d6 0x146407385e50d1a)))))) (q (q (q (q (q (w 0xc1c0ba806f02fe 0x1044411802d08fa 0x28cc5d984590a1e 0x2eec284817111a6) (w 0x30447b80050aba 0x1c04189e101ee 0x21450180090046 0xba2010c01d0ebe)) (q (w 0x31c347866b013a 0x157406088f70042 0x2401184a501ee 0x184c287874f000e) (w 0x28cc5d9817111a6 0x2eec3af80850a12 0x694004c01d0106 0x23dc3188cba8043))) (q (q (w 0xe9c2ae809f0042 0x11f400380090daa 0x1d3c27c81071046 0x234c5198bb30a1e) (w 0x1d7c042850902e2 0x2600e80831776 0x23dc1fc837b09ed 0x1b2436a855d013e)) (q (w 0x13e4083847d000e 0x5c4469850f0e9e 0x2eec2848a331766 0x743af80850106) (w 0x96405482d6800f 0x1674011820d094a 0xcf447b85a107f2 0x20640ea866b013e)))) (q (q (q (w 0x1a3c37882150aba 0x1c33080c7089a 0x184c004818701ce 0x116422b8bb311a6) (w 0x280c3a781711466 0x13e44f0850f0a12 0x1d7c4118bbb010a 0x1400e808308fa)) (q (w 0x60c1c3810a800b 0x15c368815f0a32 0x14c2003cbbb1046 0xb2a004c4b902b6) (w 0x168409586971492 0x143c240873f04b2 0x234c003874f045a 0x1a341d68275007e))) (q (q (w 0x2b140c180e70aea 0x1b440af8519086e 0x31c004836d00ae 0x2eec411875f000a) (w 0x59440e40098dae 0xd2c15a82f9079a 0x6340c5823507ca 0x95c2d689cf1052)) (q (w 0x106a00ec38f05a2 0x26b42db83ef02e2 0x254400e86131cfa 0x208c47589a7118a) (w 0x2eec3af80310776 0xac40e401d9766 0x8630986210b5e 0x23dc2db83ef0b39))))) (q (q (q (q (w 0x1ac14e8d2b0b82 0xac05d80c3103a 0x141b6805702e2 0x2eec3af80311046) (w 0xf8c5de4023861e 0x1ac14e8469081a 0x23da015c0bb0186 0x2b1c2e081550292)) (q (w 0x9f4068402d8482 0x23744a9819109ea 0x15201fc2a91176 0xb40358bfb0606) (w 0x2eec4118057007e 0x2aa016c2410ee6 0x8d4022836f070e 0x1024016881d056a))) (q (q (w 0x16bc242802b0826 0x1fec3d6872f0046 0x8412b827f0482 0x15c1dd82d1003a) (w 0xc4411800506da 0x765d98bbb0ebe 0x96408485270841 0x280c2a28533003a)) (q (w 0x18cc3af8d1b0a8e 0xdb40af80090082 0x349200ec823000a 0x1d3c47b82590212) (w 0x7434786950d2e 0xdb468d80410c66 0x24411875f000a 0x346c5018de4803b)))) (q (q (q (w 0x74010c0fd01c6 0x208c3af80090a8e 0x1b1c2ae40099776 0x1a32004c009003b) (w 0x15c21b818301ce 0x2e420485250047 0x280c1f080310176 0x15c0268433158a)) (q (w 0x1b5c5dd88230ebe 0x862a38020805b 0x840c082ff02dd 0xdb407184b901c2) (w 0x208c3af8005005a 0xdb2010c6d71776 0x74010815f02b6 0x2600288230012))) (q (q (w 0x347a00ec1031a3d 0x2a9c55281c70786 0x860048b07000a 0x8400e88df10fd) (w 0xbec553401d8012 0x684081819900fa 0x2c1c002801d0dca 0xbec528401d8012)) (q (w 0x2c1c00e816702ae 0x221a004c0050012 0x6414381f51096 0x16fc37b81ed0b0a) (w 0x1427c850f00f6 0x9043b982151032 0x2074310824f169e 0x8dc11d839d0dae))))))) (q (q (q (q (q (q (w 0xb441d885dd039e 0x4fc081811b0646 0x240b980dd018a 0x55200cc81d0c42) (w 0x1eb45638469022e 0x76310827f0482 0x1a3c20a81c11159 0xf8c7268061003a)) (q (w 0x329c0f782050262 0x120c60b8d0f097a 0x207447f801904b2 0x206c03581031c6e) (w 0x143450185090a1e 0x5cc06e808b19da 0x6637281a10012 0x305c68785950809))) (q (q (w 0x11ac21188ae8043 0x96408d827f0f5a 0x1bc27b83e30042 0x33b42878019048e) (w 0x1ac045881b0c42 0x40c0d08e37103a 0x5cc06e80db0dca 0x40c0cf8009108a)) (q (w 0x2c040a140198dca 0x13dc03780211356 0x37406d813f048e 0x1a3c0a18dd48043) (w 0x143c4d880210be2 0x22c40d8ced0c42 0x2544451838d142a 0x4fc0b980dd0032)))) (q (q (q (w 0x38dc40e88ff0012 0x66c37281030342 0x67a00cc6e50206 0x684081801900fa) (w 0x8608680198dca 0x76440e83b10c81 0x2aa40e3808f104e 0x1acc0cf8a05027e)) (q (w 0x1d9412c80050336 0x81a016c0210032 0x2f1a01fc1030cf6 0x8542d088110ff6) (w 0x178c26986b70ed2 0x238c2f083630c42 0x135c0ed81d703ca 0x1a5c676802f0966))) (q (q (w 0x3a409a8137103a 0x1471b86410a12 0xf7c21e876504b2 0x19ec3594041807e) (w 0xfc016804100ab 0x37ac01080190012 0x37ac01f402d8032 0x67c01080190083)) (q (w 0x3172010c02d0116 0x8ac01b402d8082 0x3b201bc0bb017e 0x115401b404182a6) (w 0x540fc854d043a 0xfc03e80570082 0x6201bc0050206 0x5440d3403f80aa))))) (q (q (q (q (w 0x117c01a86088083 0x84c0808441021e 0x1d9412c80a300de 0x238c31081e311d2) (w 0x140cb805f0082 0x240202ace37103a 0xec41c788270d8a 0x96400480550bba)) (q (w 0x188446d8aa50eca 0x65c02f804111c6 0x38dc40e802d000a 0xe6c4134055973a) (w 0x24042f082d1071e 0x2a940ed81d711b6 0x152c22d8a050d2e 0x207402a82db002a))) (q (q (w 0x964002803f1c6e 0xb401b81970eca 0xfe00c80090042 0x10646d804110e9) (w 0x207415484ab09c5 0x20442f085011c6e 0x238c0f281e303c2 0x23a455281db03ae)) (q (w 0x28140cb8009000a 0x113c0b884570082 0x17c01f847d08aa 0xb401b8197000a) (w 0xfe00c80090042 0xc1c02acbff07c1 0x111c0ee40618012 0x6cc4218285053e)))) (q (q (q (w 0x12429b838f0486 0x1dcc0d782130592 0x7dc10a82410f12 0x37943e880c9066e) (w 0xfbc20784a50276 0x340c02a83e11406 0x38dc40e862100c2 0x2a940e588e30cf6)) (q (w 0x240028a0511d2 0x65c016876504b2 0x362405385f68093 0x12446d88750082) (w 0xb401b8197000a 0xfc00c80090042 0x54435185f68083 0x542a681f900c2))) (q (q (w 0xb401b803f0082 0x43401080190012 0x28141b540218032 0x21fc0818e65000a) (w 0x1a9a00cc0190042 0x8609b8135005e 0xb62ee83c70209 0x1eec11f83c50a39)) (q (w 0xde48784230f4e 0x115422c81a7060d 0x10dc1b6403f87be 0xf8404d8a3101d2) (w 0x2eec4118005007e 0xf12020c75f0212 0x1d3c34781ff01f6 0x127c40e842d0c42)))))) (q (q (q (q (q (w 0x16cc02783df1626 0x10406e836d060e 0xe3c01b851900de 0x14541dd847d0dae) (w 0xff41f18bb30012 0x129400c8409000a 0x374351404189ca 0xea400640499066)) (q (w 0x1eec2cb80558756 0x146448784230f4e 0x1241b680570d8a 0x139459b80410aba) (w 0x2eec411847d094a 0xf8c5d980090a2a 0x643af8109000a 0xe9434e83908083))) (q (q (w 0x15741c788d30bca 0x2b343fd82130e9e 0x5a43d38b090d1e 0x14541dd847d121e) (w 0x5c41f18bb30012 0x143c3a78bbb0a12 0x1d7c084804109e2 0x23ac13340498032)) (q (w 0x1fec41483cd0a76 0x7540ff82030f1a 0x184c12a831b042a 0x15741c7866b11a6) (w 0x1464037868f0d8a 0x143c0b8874f0092 0x10427884f90a12 0xeec5dd875f0212)))) (q (q (q (w 0x645d980090a2a 0x146400d806e8083 0x1a4c46981690c26 0x142428781710e9e) (w 0x2ecc5dd875f08fa 0x1f22024c55d07c6 0x1cbc41482a3078a 0x19ac329880f100e)) (q (w 0x13c403784a505a2 0xa8a030c693071e 0x443b688c51536 0xe3c168801b063a) (w 0x3c407e806f0682 0x14541dd875f00c2 0x642ae82590012 0x127c2fd80b480c3))) (q (q (w 0x37a203dc45707c2 0x127418480430d1a 0x29ec28986b701d2 0x208c3af80090902) (w 0xf341a5407d8032 0x16d4469861300c6 0x1bc34b807d0b42 0x2ecc23e80f101fa)) (q (w 0x124030874f00f6 0x10412c855d071e 0xff41dd80090a2a 0x208c5dd8409000a) (w 0xc1a03dc0190ebe 0xf7c01fc03f01ba 0x13c4037842d093e 0x1d7c030874f00f6))))) (q (q (q (q (w 0x102400283fd1046 0x9642ae838f0092 0xeec00485150082 0xabc0e840618032) (w 0xc5411c8353067e 0x269c4628759135a 0xe3c62a837106e6 0x1ee01a84230c32)) (q (w 0x52c28d8be31199 0x3f41b6803900f6 0x1eec56684f101e2 0xd425287410e5e) (w 0x5a401b87af0f4e 0x1240308519121e 0x1d7c23e855d071e 0x2ecc00485150776))) (q (q (w 0x96400283e30032 0x184c46940358082 0x5a43628518806f 0x11f41f182590e9a) (w 0x2400c85151766 0x26201ac0350082 0x9ca020c6130b5e 0x20a45e4851903a6)) (q (w 0x19d431687890ff6 0x95403785830cee 0xcb41c182150506 0xd04349801b044a) (w 0x1d7c287874f09f2 0x9ac705401b871e 0x1f9c40e80e50412 0x179425f83c50296)))) (q (q (q (w 0xd5428c836d0846 0x14545dd800500de 0x6c12c855d094a 0xe3c469809f11ee) (w 0x1d3c27c85150aba 0xfc109875f0a1e 0x5c4411847d09ee 0x280c22185091776)) (q (w 0xa744c3403f8ebe 0x1a4c1c385b30706 0x964021817f0682 0x4a408480fd024a) (w 0xeec4118009007e 0x143c3a780351766 0x1d7c501845913c2 0x2eec0b880370032))) (q (q (w 0x643af85091766 0x2b3c1c380fe806f 0x1b14216804303de 0x9641a484d5052a) (w 0x21940a581710576 0x13b446289ad1626 0x44128807f09ea 0x188447b8519103a)) (q (w 0x1d7c309861d0c32 0x2ecc00485150776 0xdb402b8037006a 0x645dd8823000a) (w 0x1261a484ec807f 0x3c426a82450059 0x3a402484f509da 0x33fc12c817100c3))))))))) (q (q (q (q (q (q (q (w 0x2eec41180570ebe 0xa74148881c80f7 0x16cc0278383053e 0x1e24021817f070e) (w 0x7d40e8404f842a 0x20742bf82190716 0xa741358063032a 0x1bc28c407d8072)) (q (w 0x2e403583970107 0x13c073812100fa 0x14541dd875f11a6 0x1e245dd882300ae) (w 0x83c13f87ad042a 0x1d3c1a081a903de 0x9043b9825901e2 0x334a027cbb308fa))) (q (q (w 0x1f613580b717ae 0x4fc29184230105 0x1f405c812102fe 0x15c5d9875f00fe) (w 0x1e2042cbbb1046 0x18c0b585ed099e 0xf143a482030552 0x1a446388c5119a)) (q (w 0x15741c78085103a 0x1f04027869b0426 0x9fc3e387fb0e5a 0x2ecc28a847d042a) (w 0x1ec3af8cff023e 0xeec002836d007e 0x122425284f501e2 0x6401b84ed00da)))) (q (q (q (w 0xcaa027c009006a 0x1e646683c5097e 0x1e2442183150545 0x1cec39c82a91536) (w 0xabc390408b80d2 0x14641a382c10472 0x1bc18a82c9059e 0x1cbc1a982a306e6)) (q (w 0x207404287c30e82 0x23ac4d389ad0116 0xe3c03c81b50296 0x1a4c3a6874f0aba) (w 0x11f4244806d009e 0x9645d980090a2a 0x1ec01c875f19fe 0xeec002836d007e))) (q (q (w 0x13b425284f501e2 0x18401a8019006e 0x141b68057007e 0x9641dd8bbb1046) (w 0x1d7c01a803719fe 0x3f427a403f8032 0x1d7c01a8037007e 0x381c0bf40358032)) (q (w 0x379405983e108aa 0xde07180fd1066 0x105405280fb004d 0x146431b834e807f) (w 0xf8c1fe803f00de 0x14541dd847d000a 0x2407789511766 0x143c28680351176))))) (q (q (q (q (w 0x11644f08187070e 0x208c3af80e31406 0x5fc06e84f70032 0xdc50189e108b2) (w 0x208c3af80fd01c6 0x2eec0b889590c26 0xde00c8bb3006a 0x10c37880e705bd)) (q (w 0x14dc052855d070e 0x10543188231194e 0x3bc4a885151046 0x13e430988bb0012) (w 0x643af850f0a1a 0x2fec2718082807f 0x261c14e826b103a 0x17a4073812d0b66))) (q (q (w 0x14541dd875f0086 0x2eec41180571766 0x2bfc11e8026809f 0x1eec39782d506e6) (w 0x159428c83b70f86 0x1865d989590c26 0x1cb412d835303a1 0x174c031821b0626)) (q (w 0xb0c12c827f0b5a 0x23dc0b18a4f0b46 0x261a03cc74f0c26 0x2074035855d0052) (w 0x8c40a183e70a6e 0x2bfc0788129024a 0x129465384f704b2 0x1e42b280610a32)))) (q (q (q (w 0x11f401f804f070e 0x254c4a885150776 0x184c45d800901de 0x2ecc01a817112b2) (w 0xdc1b680570072 0x13e45dd8823000a 0x115c28789e10a1a 0xa600c875f1406)) (q (w 0x9c397823d06e5 0x5a44878aff0f5e 0x13c03783870a32 0x3bc5d985150776) (w 0x1b142ae40279176 0x5a429b8519007f 0xff401384150462 0x143c4f0802907c6))) (q (q (w 0x1d7c23e84f90a1a 0x25445d980090a2a 0xd45dd817112b2 0x1400c803706da) (w 0x13ec10b81b0804f 0x9040b482f70ee6 0xc8c34b834b04ba 0x96405282d1028a)) (q (w 0xc1c27880f10212 0x22ec00480ef12a6 0xa64ac86130032 0xd3c29b82130ab9) (w 0xf8c014806f0a32 0x14541dd875f08fa 0x22ec00489511766 0xe45dd8171006a)))))) (q (q (q (q (q (w 0x1400c803706da 0x12fc28c404f804e 0x484021838700de 0x2074035807d0172) (w 0x1f0c3a080690326 0x1d342ae85370c86 0x2ecc28a83bb15fe 0x256445d80ef12a2)) (q (w 0xdb402b803502e2 0x2eec4118005006e 0x643af8cff04b2 0x13d40788009002a) (w 0x13c01384ed094a 0x14dc01f83b6806f 0xdc13f83390f82 0x2407789510a2a))) (q (q (w 0x5c44ac86131176 0x645d980351776 0x13c01384ed094a 0x24013804f0912) (w 0x2c4ce8042804f 0xde00c80091046 0xdc1b684b309dd 0x14d467f80a5070e)) (q (w 0x24077800507fa 0x14241ef83dd1176 0x64411875f01d2 0x13f41a9841e806f) (w 0xf3c3a780f10952 0x13cc04d86430a42 0x1cb428a8533082e 0x424052403f8f9a)))) (q (q (q (w 0x129428c84f10022 0xeec3af86430e1a 0x261a027c9511176 0x157402a802f057e) (w 0xe1c2d9804f0a6e 0x14543af804302fe 0x22ec00480ef12a2 0x208c002836d00ae)) (q (w 0xb12030c0191776 0x1c343a785190022 0x14cc20b84f3007e 0x254428a83bb00c2) (w 0x24077895311ba 0x13fa01fc0191176 0xee412c40618022 0x18413d8697082a))) (q (q (w 0xdc599803f0f76 0x13241ef89511766 0x208c3af80e90a12 0x2bfc10140378032) (w 0x1841c3866907f6 0x157446a8c810212 0xd243208b330086 0x127c01b8015096e)) (q (w 0xf741ef850901d2 0x145401a8951004e 0x64004875f1046 0x34543cf402788fa) (w 0xd62d184fd0596 0x6c4178821706a1 0x19c16382eb041e 0x33c01a874f07f6))))) (q (q (q (q (w 0x1fec3b98c55079e 0x1f043e68a9b159a 0x9fc16a82150482 0x14dc01c82590192) (w 0x157407886ed0212 0x12dc1a486411666 0xeec411846108fa 0x28cc264811f0a2a)) (q (w 0x254c46e895111ee 0x256445d800901de 0x124c50181bd084e 0x645dd84990ebe) (w 0xcc40214035804e 0x157429b8249070e 0x14541dd8d571666 0x2544411875f01d2))) (q (q (w 0x1a5445d800901de 0xde213801911ee 0x33462a841d1af9 0x1a544a885150aba) (w 0x2cc2fb403f91ee 0xfc6778043030e 0xc8c1c385e3046a 0x168c12c80a506ea)) (q (w 0x1f0401b874f02c6 0x1a5403a827f0ff6 0x3bc4ac8427006a 0x2400288bb12a2) (w 0x125c24c83bb08fa 0x23dc4118a3301d2 0x2eec2498a03037a 0xd600c80270ebe)))) (q (q (q (w 0x1bc446a801f0041 0x178c334855d19de 0x13f41ba83990676 0xcb43fd88190ac2) (w 0x2ce42b985a3042a 0x3a45dd874f02c6 0x22c446388230ebe 0x23dc2d78611036a)) (q (w 0x18442d88202803f 0x4243204021871e 0xde34c869504b2 0x7c6ab80210ab9) (w 0xdc28a80050b5e 0x7e3af81bd11ee 0x861a483fb00cd 0x177412c81090111))) (q (q (w 0xe3c15182c70042 0x208c0748d570aba 0xdc16a8a9b0296 0x863af81bd11ee) (w 0x7bc28184010935 0x8d415682910f6e 0x16b42e9832d05ea 0x23414e83cb079a)) (q (w 0x27cc40e840d0346 0x207c010874f0686 0x85412787fb1032 0x23144d6814b0c22) (w 0xdc00f88eb134e 0x13240de88f7006a 0x126424b8a331406 0xeec28a811f0926))))))) (q (q (q (q (q (q (w 0x64004875f1776 0x2b3a00fc02708fa 0x1722010c3371c8a 0xaec0468647044e) (w 0x184430f88d3103a 0x301470c8dc4804f 0x177c5ca4035811a 0x11dc14c829b0bfe)) (q (w 0x7c00c8bbb011a 0xd4469849b03de 0x23423b847907c6 0x2eec013824f103e) (w 0x23dc3a78691003e 0x35c5f540358032 0xdc0488258806f 0xcdc2e4864711a6))) (q (q (w 0x20cc09b802f015a 0x1415580fd01c6 0x207c12087731046 0x1a445dd8027049e) (w 0xfe40e88f70e9e 0x14bc033c35509e1 0x4dc12c833703ee 0x1407e80e3006e)) (q (w 0x3a0c4624037903a 0x964084803b17d6 0x2fc28c829d0466 0xdc1b680570b9e) (w 0x1dcc01a881d007e 0xb541208a9b158e 0x7c5dd8005004e 0x2428a83bb1046)))) (q (q (q (w 0x6447b874f0d22 0x29942fb836c804f 0x208c01383db0062 0x6400f8bbb000a) (w 0xe3c4f38388804f 0xde417981f30716 0x24b416e81430ada 0x2a6c28c8635047a)) (q (w 0x187c127881f05aa 0x157201ac14b0d22 0x143628beb0126 0x23144a883e3006a) (w 0xeec01d8ca711d6 0x3f422180090a2a 0x7c5dd805906da 0x14286850907c2))) (q (q (w 0x207430f82d51536 0x9c47b874f0d22 0x299c46940358032 0x126c2c6829d0b42) (w 0x35b403583e30b82 0x187c127881f13f6 0xe0201bc1f70d22 0xdc28c823318f2)) (q (w 0x2b1c01a825903ee 0xeec40e861f0482 0xf8402f88f70d22 0x7c5dd850d0a12) (w 0x64013874f1046 0x15745a388d2806b 0x3c1d4830d05c6 0xbc15d80f50cc2))))) (q (q (q (q (w 0xa3c28c8577083a 0x36dc4fe80bb017e 0x1641b68035011a 0x23dc27c8009000a) (w 0x14241f0805f0e9e 0x208c00f8bbb0a1a 0x2dd201ac019004e 0x14cc67787c10c86)) (q (w 0x15b40bf827f05d2 0x38c1aa80dd0c2e 0x11c6b6836d0a32 0x17c01a84a50282) (w 0x23dc3a783e10d22 0x143441183bb0a2a 0x2400280270a12 0x1d7c00c801f1776))) (q (q (w 0x643af40278032 0xe441c78950806b 0x1aa201bc66b01e6 0xaa01fcc0507ba) (w 0xb3402b80210ace 0xc42fb8cd306da 0x208c00f800507b6 0x8619b80191776)) (q (w 0x33fc25280cb04b1 0xe6401083fd1902 0x1401f88d305fa 0x20643fd8035003e) (w 0xb545bb827f0f5a 0xdc2f1866b0bd6 0x23dc30e80751052 0x14543a780271766)))) (q (q (q (w 0x8600c83bb0012 0x143417e8c0511a5 0xdc2f1802109f2 0xd400f855d0cd6) (w 0x20a43a785150776 0x2ecc47b861d00ea 0x860048019004e 0x117c1d785b908a5)) (q (w 0x1dd4677805f11a6 0xae284850d1406 0x13d403f80fd06d9 0x279c0f783e30536) (w 0xac01f88d3075e 0x8d411e85e3103a 0x15b4211858b0ba2 0x208c00286c50a32))) (q (q (w 0x2f543a785151776 0x1874127881f05aa 0x842f58bb311ee 0x7c00c80090776) (w 0x91a010c035004e 0x21c690402b81fa 0x157446983270586 0x117c2f185fd0bf2)) (q (w 0x187410a87fb086a 0xe0a01fc74f0d22 0xec54c8573053a 0x22ec4628387027e) (w 0x108c11f85970a46 0x13e4501803f0a32 0x187413f87c1000a 0x15c3a788f70d22)))))) (q (q (q (q (q (w 0x1e64011403b9776 0x1a0c11485b3001a 0x103c09d80c30176 0x129401d84f507fa) (w 0xeec00a801f0dee 0x15c5d980090a2a 0x9c01a802b06da 0x2eec0108823000a)) (q (w 0x170440e403b8032 0x2ec14e826b00d6 0x15c07381210186 0x27cc2318374807f) (w 0xf9c2f185f9135a 0xf841e2845f0a6e 0x148c19c84230a32 0x1f0428a84a50692))) (q (q (w 0x187410a87fb04fe 0x15743a788f70d22 0x1a40948c8080d3 0x2ec017803100aa) (w 0x61c35d813f0b66 0x42412c803f02fe 0xdb402b803b01e2 0x145dd8bb311ee)) (q (w 0x5400c8823003e 0xd4010802b0012 0xd6c0294021804e 0x171c33486bf0642) (w 0x29342ae8c1b11a6 0xbc018800d19de 0x2042e78a650a32 0x23dc5dd88230ebe)))) (q (q (q (w 0x3f403340278a66 0x540d5802706da 0xae3af850f000a 0x4dc0ef835d001d) (w 0x143c07e80e31666 0x1a1c1ae873e806b 0x173c01380591ade 0xcc43da803506da)) (q (w 0x208c002850b19de 0xac3af850f1776 0xcdc0828258804f 0x134c35f80f10212) (w 0xc424485f705b2 0x2674268861d07b6 0x1401580271766 0x143c47b8bbb1046))) (q (q (w 0x382453d40278ebe 0x96408283370782 0x1426980f10212 0x37941ec402b8a1e) (w 0x3f40718b330dee 0x145d9861d0056 0x143c47b8bbb1046 0x374540402b8ebe)) (q (w 0x38c59984f107c2 0x22d435b403581fa 0x13c427a83bf07c6 0x154346403b8d2a) (w 0x48439f8043061a 0x93c40f803b024e 0x146401786170ada 0x15c2e78a65017e))))) (q (q (q (q (w 0x142c01a836d0556 0x208c00286950056 0x1d7c28788f71776 0x7c01083bb004e) (w 0xf82015c0090032 0x7ec13880e90162 0x1a34011800d030e 0x299405f802f0062)) (q (w 0x1d7c1b682ab00ae 0xd201dcbbb1046 0x672029c0fd00ca 0x15c02184370d1a) (w 0x42401f825880cb 0x2ec2d9802280cf 0xff420780698186 0x15c032806709ea))) (q (q (w 0x6ac029836d0076 0x14013802b0426 0xeec5dd88230012 0x7c3af850f11ee) (w 0x1a2010c0210032 0x16440b0402780ae 0x1a5c14285190bc2 0x284565825906c6)) (q (w 0x3c3468269017e 0x37406f817d060a 0x13d409b802f094a 0x7c002883309e2) (w 0x38c07e800b0042 0x645d980090a2a 0x28415d88d28057 0x89406180bb0c26)))) (q (q (q (w 0x13e45d983370262 0x8c44a8403b8e9e 0x6e27c86130036 0x6c46982bb00e5) (w 0x2ecc29989d504b2 0x1d3c347855d004a 0xcf40b2821e8037 0x206445d88dd17f6)) (q (w 0x16041328393071e 0x9bc0ff8215053a 0x28431080bf03aa 0x1a3c01d801b103a) (w 0x13e4287874f0cd6 0x945d980150056 0x110c02f845b08a2 0xf841dd85150aba))) (q (q (w 0x64004800519de 0x3f4005811f003e 0xae29980211666 0x148c2e884cb0959) (w 0xb543e08bd50a42 0x35412c869304fe 0x117c2f187e7103a 0x146422086190846)) (q (w 0x314005858500de 0xee5d98515027e 0x186402085f90a31 0x15743008cbe80a7) (w 0x2b3456580370142 0x14c2ee82d504b2 0xe1c00285e304ea 0x33c68f1766)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,168799163937384778608992708832252615974940),(1,10276976379467807206752262),(2,1761415),(3,544759811803988418270950482033),(4,14698602682),(6,98967590600843),(7,98967590600851),(8,1058472915823878241),(9,214),(10,995415378846400626),(12,14429929631),(13,12656157506990998443330156438645397731518104683258615333224507),(14,2941296056848323772270967209115662),(15,14430118074),(16,15436800186),(17,5111711969959087980787826905194635),(18,1040453024387555530),(19,2810193379723431028579318333088167203429245064),(20,12053359568991202625848715958008300332853090424195497364774922),(21,547234484506477753159996563601),(22,34760675890383219937460246),(25,72845750544066088493457553),(26,544758907212827268873561727121),(27,940872213253382006360291106875),(29,172874819728978225657806833096700926957824242019172411),(30,1139543212648169648),(31,4219129956978867245673241209790519),(32,72543482222672238823202895),(33,544759510679549846363074363538),(34,792727552393306248),(35,7822351841237635571851),(36,972895731307823218),(39,258929040895106233861115931779485878638837647878357018),(40,990903529056141451),(41,586848566132630372373433802831),(42,1139514620849135755),(44,936862535705043083),(45,61964384996719718646792331),(48,8523323583848849875008),(49,4353940565333321048112),(50,2810193379723431028585967462007551309397500043),(51,6543634093673885207332950185721581686936763453307920227285069557588779034),(54,8154442781860782784658),(55,1925234),(56,9187397375950341701768),(74,64987621918987124745617555),(82,56221765744897521483218970),(87,10551893420373029634070),(94,102814740168801),(105,11677851727),(108,594281947437428411741864591374),(117,1085494517749325969),(119,981886977643372571),(125,4353791932801051123743),(133,4612231017211802509372),(134,968361341596344416),(136,8523364152535823220878),(138,131953945600079),(142,131955825270896),(156,968376734893351008),(182,579412157790097099043658653710),(189,121508719665298),(194,8892253978219175354504),(199,7933005259342915731601),(201,1288046537603203086),(208,1278096),(210,1532018),(222,127008090284239),(225,7018540700058759718332985284018202),(254,1245208),(255,4612231017211601059900),(257,37783285817036593588559932),(266,27716927598),(272,100617193595030),(273,101716571005067),(289,37783285790013895976951867),(300,1490998),(309,810745251450986635),(311,4612231017211601191004),(319,28723560558),(320,8892267487368790024334),(324,842269349196734603),(329,6641625099887354978401),(341,932331994083352710),(344,309520677302469796687564628027),(354,235303609458798),(362,228709022744686),(371,1135041810500321395),(374,56826413423925238221193362),(384,299616250183069514332228861966),(387,981901281160478835),(389,4612217505313005895728),(396,4353927023745898463270),(397,237502632714350),(398,11437499272096421175318),(399,63140865388219903370051416335550390344),(401,4243246565351491977242),(412,4353927047938107392026),(414,13872496543863466164312),(418,164715775473486298211332861347963936653318),(428,6936818031167041331340),(432,4612217505313005994044),(438,86871217619078),(442,13577312605488510992464),(446,968382784086392978),(477,12483543098),(484,990894732963119243),(522,136347428741184),(539,8117274542246028517515),(621,76171514199764863985188979),(625,264946674421302480245042307086),(637,262473513392659557448776220682),(642,109411771653779054783848495),(649,9298280537015010918515),(650,14631026778),(651,8523377665534265466995),(652,15704768618),(656,1558296054712582170),(685,968376734893449369),(686,16912728188),(701,134705007009907),(725,7932928700348475007112),(727,131951999451233),(729,8043618172539877081231),(738,9187577545777181294761),(750,4243246565901516333082),(756,990895282718982284),(759,113648177709826068980858976),(763,7933018772341022417032),(769,927828391099752463),(771,9298240007368015487118),(786,11677851755),(787,121510599155912),(792,981904029939548275),(796,1080977166776803392),(797,37783211921946417352228890),(812,209467569258606),(824,75264229494199290384801945),(834,71334740861516985543000203),(837,65591900248760962237186188),(838,1135011022429913265),(857,968361341596344384),(882,1278104),(898,267427390608980068933149515790),(918,3514655),(934,16979517495),(935,16644292728),(943,1294488),(953,3547447),(982,3514703),(988,73752592532275843088703636),(992,3514715),(996,14020088512500852293692),(1011,32644945066126123295170586),(1038,1425454),(1040,118761685925911),(1041,1294492),(1055,8855364983771751915550),(1061,11437526296992653131814),(1087,1245328),(1092,517514552801962505459857457288),(1109,8154438258465516388488),(1127,547222695745580433061920735368),(1129,16107421808),(1147,15436333158),(1219,792720405366407304),(1232,309521584070553912365539541018),(1255,37783285789990254262239274),(1279,3449209),(1281,119311441690777),(1333,8744747577974642131084),(1347,39216688545572550453213186462703657100),(1356,4462667441652123926058495919726737),(1381,1040432131183337622),(1382,3416445),(1417,1040432130981970062),(1419,1053955573106466846),(1433,118211795427475),(1435,7969817691493336531089),(1493,11585073225236054728730),(1497,13825720398),(1501,1294480),(1514,3416427),(1531,995413729243439254),(1561,136905573990569),(1655,139103053611165),(1683,819742001586921502),(1687,9187518998982964994201),(1729,1040449725315375251),(1731,1121523315305160857),(1778,7969898747490334834833),(1826,968375087236792473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2242575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1eb43e081c30c05 0x1a631082c50602 0x15742d0866b0679 0x27fc15d803d0c92) (w 0x2eac2ee877d0082 0x1a440e8acb04b2 0x19c22f841d0882 0x2ecc1f1803b0d1e)) (q (w 0xeec28a874f09ee 0x37406d8d83070e 0x61c27c850f027e 0xac02f803502fe) (w 0x64004818f07c2 0x2ccc07e800b003e 0x645dd80e30042 0x962015c0191046))) (q (q (w 0x26b433886130bba 0x2c4a01ac4db0a26 0x8d440e825900fe 0x268431d862105a2) (w 0xd43a7866b03fe 0x14545dd81b50296 0x2ecc002802b06da 0x15741dd838f0a66)) (q (w 0x6f400a851719de 0x6441180210012 0x460088b16806b 0x19cc15482af09f5) (w 0xd8403189cf04be 0x349c16882430406 0x144c2d0867104b2 0x20fc463838f0a66)))) (q (q (q (w 0x7fc3a784db0b5e 0xe3c01a88c50022 0xe45d985150776 0x14cc002802b06da) (w 0x5428b8cef0aba 0x208c0108009037a 0x20840c940118032 0xce403b872d094a)) (q (w 0x1d3c20a8345058a 0x254c46e89511176 0x178c2c885e0806b 0x14841ba84ed083a) (w 0x1f043fd84a50a32 0x85419c82b1046a 0x96434b832304fe 0x18e428985a10ce2))) (q (q (w 0x18401a84db0b5e 0x4445d895101de 0x5428b8cef0aba 0xeec411802b0a66) (w 0x6f45d980090a2a 0xa2008c0190042 0xe1c1f1818701d2 0x1f04252804f09da)) (q (w 0x14541dd827f0672 0xdb402b80391766 0x2eec41180050056 0x22ec00480ef0022) (w 0x6f44a886390032 0xa4c40e40298042 0x16cc0738001017e 0xa42f481870a6e))))) (q (q (q (q (w 0x254c07780a5070e 0x7c45d895111ba 0x5dc00485150776 0x14015836d00ae) (w 0x184c0088bbb1046 0x6401081bd1766 0xc1a000c2590d2e 0x3c40c384f101d2)) (q (w 0xa62ee802d070e 0xc1c013812109e1 0x10dc0c180e900aa 0x9640008029027e) (w 0x7c0048d871a5e 0xac1b680570776 0x445dd8823000a 0x6f45d988d30c26))) (q (q (w 0xa016c0190042 0x52c0a681cd002e 0xd04014884b063a 0x47c12c800105a2) (w 0xdb402b80390776 0x2eec41180050056 0x145418d87730022 0x6f45d986130012)) (q (w 0x192000c0190042 0x4dc021830500aa 0x2cdc278830701d2 0x208c00f80090212) (w 0x64015836d1776 0x1d3a001c011000a 0x64469802d0002 0x16cc53540018006)))) (q (q (q (w 0xa615e82810c8a 0x2fc2ee82bb01a5 0x10c09f85b3070e 0x3ac006402d82fe) (w 0x4014802d01ce 0x6f45d983bb003e 0x14015836d00ae 0x4400c8bbb1046)) (q (w 0xc12c80210012 0xe3dc80488003 0xa63f382bb1039 0xf8422f85e30c0e) (w 0xc3418281370006 0x146402a800d0846 0x1bc017803104da 0x16cc1c380bb017e))) (q (q (w 0x5fc0288043027e 0x2428a83bb003e 0x15c01081bd1766 0x208c002802b06da) (w 0x400880191776 0x5b424284e28007 0xafc310851901b2 0x1d3402a881d00de)) (q (w 0x9c14e826b00d6 0x48412c80c30176 0x14541dd801f0212 0x840de8bb30012) (w 0x14015836d00ae 0x39c00080111776 0x600c88230006 0xbc06182290275)))))) (q (q (q (q (q (w 0x9d434280be804f 0x9c02a800d0d1a 0x427a83ef07c2 0xdb402b8021003e) (w 0x445dd80050056 0x208c00180e901ce 0x9c454340018032 0xbc018800d07c2)) (q (w 0x17a42d980bb017e 0xc07380e90002 0x2eec1b680570022 0x6400480051046) (w 0x1a2a000c02b003e 0x208c2f481870b66 0x11fc18f40039776 0x22ec4a880fb090a))) (q (q (w 0x16041c78acd094e 0x7fc16a83390846 0x2074310806904de 0x5f400d83e3027e) (w 0x4a4096813109ee 0xf8429984431776 0x189c0128bb30a12 0x1434677855d0cd6)) (q (w 0x143c3a7868f1046 0xd1400b801c8023 0x254446e80ef015e 0x1cb41c783e31176) (w 0xb140ff84f70b02 0x5f4310812504de 0x1ac03f85b3103a 0x1b434780110176)))) (q (q (q (w 0x942ae8bb3002a 0xc299862719de 0x14342848021003e 0x1d3c00485150776) (w 0xac1b680570a1e 0x45dd8823000a 0x1f242ae40038032 0x46411853319de)) (q (w 0x178c2fe85050a31 0x4422f8a990046 0x1a3c16a8bd5159a 0x2eec41180570776) (w 0xa7438240118c42 0x117c54c85190bc6 0x2074008801500de 0x13403f85b31766))) (q (q (w 0xeec00f806b0556 0x14341f080090a2a 0x15c287874f0a12 0x208c002802b06da) (w 0xe1c00c80011776 0xa430440178006 0x4fc22f84230bc6 0x1bc21b80510a32)) (q (w 0x208c02b8515002a 0xda00acbb31776 0x1a3c2f180530cb2 0x15c028845e803b) (w 0x2072011cbbb1046 0x189c0bc801b0022 0x54318801d0046 0x4c413680550aba))))) (q (q (q (q (w 0x2ecc0178129025a 0x5c08880bb017e 0x15c2218003070e 0x14541b683e10e9e) (w 0x143c4118bbb0776 0xac00085090a1a 0x7c00c8009000a 0x600c875f0042)) (q (w 0xe840be4003834a 0x108c180400981ce 0x143c5d9806b0e9e 0x16402d83e30c4a) (w 0x146414484f117ee 0x1454183854d06fa 0x1b5436481090da6 0x60c0be80e905da))) (q (q (w 0xd641b6815d0496 0x140f5805d0746 0x2eec411875f0002 0x88445540118006) (w 0x60c1768109166e 0x5601780010012 0x146200bc2bf0309 0x47400cc10b0da6)) (q (w 0x143c501874f002e 0x44006802f0006 0x15741c38bbb0ebe 0x6e4118001074e) (w 0xc00c8c330e9d 0x1d7c0178017023a 0x208c5dd8011001a 0x42459b40178002)))) (q (q (q (w 0xf7c17380168033 0xf2200bc0030aba 0x1d7c2bd82e701d2 0x2eca00ec823074e) (w 0x20744c386210556 0x1d3c111822903fe 0xf24038813d0a66 0x2eec3af802f0016)) (q (w 0x861f58046803f 0xfbc013803f11ed 0x3a41f082590812 0x142ae8019003e) (w 0xe1c1d3801b002e 0x2c008800d002a 0x5740048bbb0006 0x8e000875f1046))) (q (q (w 0x145428b85370bdd 0x1a6c335800703fe 0x1e000811d0006 0x1c3a7835f0b89) (w 0xcc08a82151032 0xf840108bb30046 0x7400f80e902f6 0x6412c8697002e)) (q (w 0xe1c1d3855d0036 0xc5dd8005002a 0x574004800d0016 0x44000875f1046) (w 0x23dc36a8516800f 0x96434b831903ee 0x1d7c00084110032 0x2e30d80031776))))))) (q (q (q (w 0x3914185869704b1 0x17a41d383770aba 0x3a400583e108aa 0x8a423e8889023a) (w 0x146405d829d057e 0x94c0258045103a 0xbc0038235049a 0x40ae8009001a)) (q (w 0xc5dd88230ebe 0x8a446740038022 0x5fc007802f0b56 0x56407e80e30012) (w 0x4002800306da 0x445dd88230ebe 0x3c17080948007 0x38c6f2802f07c2))) (q (q (w 0x280c2fb815901fa 0xc02b805f06da 0x1d7c4118bbb0022 0x66a001c001000a) (w 0x6840818139017a 0x400180050dca 0x4340e386b2800b 0x142ad81fd10fe)) (w 0x980010006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h43 h95 h96 h97 h111 h112 h114 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R u1 Z14 1),(R u1 Z14 1)⟩,Z950,(R u34 Z1801 34),Z2793⟩,⟨⟨Z330,(R Z3931 u112 112),Z330,Z330⟩,Z1151,Z2017,Z2997⟩,⟨⟨Z544,Z4016,Z544,Z544⟩,(R u82 Z1322 82),Z2243,(R u63 Z3244 63)⟩,⟨⟨(R Z720 u80 80),Z4110,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u125 Z1492 125),(R u34 (R u18 Z2560 18) 34),Z3595⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3862,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z997 82),Z1860,(R u63 Z2826 63)⟩,⟨⟨Z352,Z3951,Z352,Z352⟩,Z1186,(R Z2059 u112 112),Z3079⟩,⟨⟨Z593,Z4040,Z593,Z593⟩,Z1367,(R Z2300 u61 61),Z3323⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4129,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z1532,Z2647,Z3665⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3885,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1044,(R Z1904 u97 97),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z404 u80 80),(R Z3970 u43 43),(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1229 u96 96),(R Z2112 u97 97),(R Z3123 u128 128)⟩,⟨⟨Z621,Z4061,Z621,Z621⟩,Z1401,Z2343,Z3467⟩,⟨⟨(R u16 Z793 16),Z4158,(R u16 Z793 16),(R u16 Z793 16)⟩,(R u63 Z1573 63),Z2691,Z3739⟩⟩,⟨⟨⟨Z289,Z3913,Z289,Z289⟩,(R u18 Z1087 18),Z1958,(R u125 Z2956 125)⟩,⟨⟨Z455,Z3991,Z455,Z455⟩,Z1267,(R u98 Z2161 98),(R Z3200 u61 61)⟩,⟨⟨Z656,Z4079,Z656,Z656⟩,(R Z1441 u96 96),(R u16 Z2448 16),Z3542⟩,⟨(R u82 Z901 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2749 u119 119),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,(R u98 Z1826 98),(R Z2801 u114 114)⟩,⟨⟨Z334,Z3937,Z334,Z334⟩,Z1156,Z2021,(R Z3015 u114 114)⟩,⟨⟨Z548,Z4020,Z548,Z548⟩,(R u82 Z1329 82),Z2253,(R u63 Z3265 63)⟩,⟨⟨Z724,(R Z4114 u43 43),Z724,Z724⟩,Z1501,Z2615,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1007 82),Z1875,Z2865⟩,⟨⟨Z382,Z3957,Z382,Z382⟩,Z1191,Z2083,Z3093⟩,⟨⟨Z600,Z4046,Z600,Z600⟩,Z1381,(R u125 Z2319 125),Z3333⟩,⟨⟨(R u16 Z781 16),(R Z4135 u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,Z1545,Z2655,Z3683⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3897,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1053,(R u34 Z1916 34),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z421 1),Z3975,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1236,Z2117,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z632,(R Z4065 u96 96),Z632,Z632⟩,Z1407,Z2374,Z3493⟩,⟨⟨(R u16 Z797 16),Z4162,(R u16 Z797 16),(R u16 Z797 16)⟩,Z1619,(R Z2697 u114 114),Z3759⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3917,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1107 82),Z1983,Z2965⟩,⟨⟨Z498,Z3998,Z498,Z498⟩,Z1277,Z2205,(R u125 Z3211 125)⟩,⟨⟨Z660,Z4087,Z660,Z660⟩,Z1452,Z2456,Z3561⟩,⟨(R u82 Z907 82),(R Z1768 u43 43),Z2757,Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3845,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z966,(R u98 Z1836 98),(R u63 Z2811 63)⟩,⟨⟨Z341,Z3942,Z341,Z341⟩,(R Z1176 u95 95),Z2040,(R u63 Z3023 63)⟩,⟨⟨Z555,Z4028,Z555,Z555⟩,Z1343,Z2265,(R u63 Z3269 63)⟩,⟨⟨Z735,(R Z4119 u43 43),Z735,Z735⟩,Z1506,Z2623,Z3632⟩⟩,⟨⟨⟨Z185,Z3877,Z185,Z185⟩,(R u82 Z1012 82),Z1882,Z2881⟩,⟨⟨Z391,Z3961,Z391,Z391⟩,Z1202,Z2093,Z3112⟩,⟨⟨Z611,(R Z4050 u96 96),Z611,Z611⟩,(R Z1391 u123 123),(R Z2324 u111 111),Z3341⟩,⟨⟨(R u16 Z785 16),(R Z4139 u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,(R u63 Z1560 63),Z2671,Z3697⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3902,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1065,(R u98 Z1936 98),(R Z2934 u61 61)⟩,⟨⟨(R u65 Z437 65),Z3979,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1248,(R u34 Z2134 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z645,(R (R Z4070 u96 96) u112 112),Z645,Z645⟩,Z1420,(R Z2379 u112 112),Z3517⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4167,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u34 (R u1 Z1663 1) 34),(R Z2721 u61 61),Z3765⟩⟩,⟨⟨⟨Z310,Z3922,Z310,Z310⟩,(R u82 Z1115 82),Z1997,Z2971⟩,⟨⟨Z512,Z4006,Z512,Z512⟩,Z1288,(R (R Z2219 u111 111) u123 123),(R Z3229 u128 128)⟩,⟨⟨Z668,Z4097,Z668,Z668⟩,(R Z1470 u61 61),Z2512,Z3577⟩,⟨Z922,Z1781,Z2776,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3858,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z974 18),(R u98 Z1841 98),(R u63 Z2820 63)⟩,⟨⟨Z345,(R Z3946 u96 96),Z345,Z345⟩,(R (R Z1180 u95 95) u119 119),Z2047,(R u63 Z3036 63)⟩,⟨⟨Z559,(R Z4035 u96 96),Z559,Z559⟩,Z1356,Z2281,(R u63 Z3273 63)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4123 u43 43),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z1513,(R (R Z2642 u119 119) u123 123),Z3639⟩⟩,⟨⟨⟨Z194,Z3881,Z194,Z194⟩,Z1032,Z1893,Z2898⟩,⟨⟨(R Z400 u80 80),Z3965,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1215,Z2103,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z615,Z4055,Z615,Z615⟩,Z1395,Z2333,Z3460⟩,⟨⟨(R u16 Z789 16),Z4154,(R u16 Z789 16),(R u16 Z789 16)⟩,(R u63 Z1568 63),Z2680,Z3733⟩⟩,⟨⟨⟨Z277,(R Z3907 u43 43),Z277,Z277⟩,Z1076,(R u98 Z1944 98),(R u125 Z2944 125)⟩,⟨⟨(R u65 Z447 65),Z3985,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1259,(R u98 Z2152 98),Z3194⟩,⟨⟨Z650,(R Z4075 u96 96),Z650,Z650⟩,Z1429,(R u63 Z2396 63),Z3536⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R Z1729 u2 2) 34),Z2736,Z3787⟩⟩,⟨⟨⟨Z319,Z3926,Z319,Z319⟩,Z1126,(R (R Z2009 u111 111) u119 119),Z2991⟩,⟨⟨Z539,Z4010,Z539,Z539⟩,(R u18 Z1303 18),Z2223,(R u63 Z3236 63)⟩,⟨⟨Z707,Z4104,Z707,Z707⟩,(R u125 Z1480 125),(R (R Z2538 u97 97) u114 114),Z3589⟩,⟨Z936,Z1792,Z2782,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3830,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z951,(R u34 Z1802 34),Z2794⟩,⟨⟨Z331,Z3934,Z331,Z331⟩,Z1153,Z2018,Z3003⟩,⟨⟨Z545,Z4017,Z545,Z545⟩,(R u82 Z1323 82),(R Z2245 u43 43),(R u63 Z3245 63)⟩,⟨⟨(R Z721 u80 80),Z4111,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u125 Z1493 125),(R u34 (R u18 Z2561 18) 34),Z3596⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z998 82),Z1866,Z2859⟩,⟨⟨Z353,(R Z3952 u112 112),Z353,Z353⟩,Z1187,(R Z2063 u112 112),Z3085⟩,⟨⟨Z594,(R Z4041 u112 112),Z594,Z594⟩,Z1369,(R Z2302 u61 61),Z3325⟩,⟨⟨(R u16 Z778 16),Z4131,(R u16 Z778 16),(R u16 Z778 16)⟩,Z1534,Z2652,Z3670⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3886,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1046,Z1905,(R Z2908 u119 119)⟩,⟨⟨(R Z405 u80 80),Z3971,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1230 u96 96),(R Z2114 u97 97),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z622,Z4062,Z622,Z622⟩,Z1402,Z2345,Z3488⟩,⟨⟨(R u16 Z794 16),Z4159,(R u16 Z794 16),(R u16 Z794 16)⟩,Z1611,Z2692,Z3741⟩⟩,⟨⟨⟨Z293,Z3914,Z293,Z293⟩,(R u18 Z1089 18),Z1962,(R u125 Z2957 125)⟩,⟨⟨Z486,Z3994,Z486,Z486⟩,Z1271,Z2166,(R Z3201 u61 61)⟩,⟨⟨Z657,(R Z4081 u43 43),Z657,Z657⟩,(R Z1442 u96 96),Z2449,Z3543⟩,⟨(R u82 Z902 82),Z1746,Z2753,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3837,(R u65 Z28 65),(R u65 Z28 65)⟩,Z962,(R u98 Z1827 98),(R Z2804 u114 114)⟩,⟨⟨Z335,Z3938,Z335,Z335⟩,Z1158,Z2025,(R Z3016 u114 114)⟩,⟨⟨Z550,Z4022,Z550,Z550⟩,(R u82 Z1331 82),Z2257,(R u63 Z3266 63)⟩,⟨⟨(R u16 Z725 16),(R (R Z4115 u43 43) u112 112),(R u16 Z725 16),(R u16 Z725 16)⟩,Z1502,Z2616,Z3617⟩⟩,⟨⟨⟨Z139,Z3874,Z139,Z139⟩,(R u82 Z1008 82),Z1877,Z2871⟩,⟨⟨Z383,Z3958,Z383,Z383⟩,Z1192,(R Z2086 u43 43),Z3094⟩,⟨⟨Z605,Z4047,Z605,Z605⟩,(R Z1388 u95 95),Z2320,Z3335⟩,⟨⟨(R u16 Z782 16),(R Z4136 u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,Z1546,Z2656,Z3684⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3899,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1057,(R u34 Z1917 34),Z2912⟩,⟨⟨(R u1 Z423 1),Z3976,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1239,(R u34 Z2122 34),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z634,(R Z4067 u96 96),Z634,Z634⟩,Z1412,Z2375,Z3495⟩,⟨⟨Z830,Z4163,Z830,Z830⟩,(R u16 Z1620 16),(R Z2699 u114 114),Z3760⟩⟩,⟨⟨⟨Z300,Z3918,Z300,Z300⟩,(R u82 Z1109 82),Z1984,Z2966⟩,⟨⟨(R Z506 u66 66),(R Z3999 u112 112),(R Z506 u66 66),(R Z506 u66 66)⟩,Z1282,Z2211,(R u125 Z3212 125)⟩,⟨⟨Z663,Z4091,Z663,Z663⟩,Z1455,Z2488,Z3572⟩,⟨(R u82 Z910 82),Z1777,Z2762,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3848,(R u1 Z99 1),(R u1 Z99 1)⟩,Z967,(R u98 Z1837 98),(R u63 Z2814 63)⟩,⟨⟨Z342,Z3943,Z342,Z342⟩,(R (R Z1177 u95 95) u119 119),Z2041,(R u63 Z3025 63)⟩,⟨⟨Z556,Z4029,Z556,Z556⟩,Z1344,Z2269,(R u63 Z3270 63)⟩,⟨⟨Z750,(R Z4120 u43 43),Z750,Z750⟩,Z1507,Z2630,Z3633⟩⟩,⟨⟨⟨Z186,Z3878,Z186,Z186⟩,Z1021,Z1887,Z2883⟩,⟨⟨Z392,Z3962,Z392,Z392⟩,Z1211,Z2094,Z3113⟩,⟨⟨(R Z612 u80 80),Z4051,(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R Z1392 u95 95) u123 123),Z2329,Z3422⟩,⟨⟨(R u16 Z786 16),(R Z4140 u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,(R u63 Z1562 63),Z2673,Z3704⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3903 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1069,(R u98 Z1937 98),(R Z2935 u61 61)⟩,⟨⟨(R u65 Z441 65),Z3980,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1251,(R u98 Z2145 98),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z646,(R Z4071 u96 96),Z646,Z646⟩,Z1423,(R u63 Z2385 63),Z3521⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1666 1) 34),(R Z2722 u61 61),Z3773⟩⟩,⟨⟨⟨Z314,Z3923,Z314,Z314⟩,(R u82 Z1119 82),(R (R Z2005 u111 111) u119 119),Z2972⟩,⟨⟨Z524,Z4007,Z524,Z524⟩,(R u18 Z1293 18),(R Z2220 u123 123),(R u63 Z3233 63)⟩,⟨⟨Z669,Z4099,Z669,Z669⟩,(R Z1471 u61 61),Z2513,Z3579⟩,⟨Z924,Z1789,Z2778,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3859,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z981 18),Z1850,(R u63 Z2821 63)⟩,⟨⟨Z346,Z3947,Z346,Z346⟩,(R (R Z1181 u95 95) u119 119),Z2053,Z3071⟩,⟨⟨Z562,Z4036,Z562,Z562⟩,Z1363,Z2283,(R u63 Z3274 63)⟩,⟨⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z4124 u112 112),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,Z1515,(R Z2644 u123 123),Z3641⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3882,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1037,Z1894,Z2901⟩,⟨⟨(R Z401 u80 80),(R Z3966 u96 96),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1218,Z2106,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z616 u80 80),(R Z4056 u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1397,Z2335,Z3462⟩,⟨⟨(R u16 Z790 16),Z4155,(R u16 Z790 16),(R u16 Z790 16)⟩,(R u63 Z1569 63),Z2681,Z3735⟩⟩,⟨⟨⟨Z282,Z3908,Z282,Z282⟩,(R u18 Z1077 18),(R u98 Z1948 98),Z2946⟩,⟨⟨(R u65 Z449 65),Z3986,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1262,(R u98 Z2154 98),Z3195⟩,⟨⟨Z651,(R Z4076 u96 96),Z651,Z651⟩,Z1430,(R u63 Z2398 63),Z3538⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1735 98),(R u125 Z2743 125),Z3789⟩⟩,⟨⟨⟨Z320,Z3928,Z320,Z320⟩,Z1129,(R (R Z2010 u111 111) u119 119),Z2992⟩,⟨⟨Z541,Z4011,Z541,Z541⟩,(R u18 Z1306 18),Z2235,(R u63 Z3241 63)⟩,⟨⟨Z716,(R Z4105 u112 112),Z716,Z716⟩,(R u125 Z1483 125),(R (R Z2539 u97 97) u114 114),Z3591⟩,⟨Z941,(R Z1794 u97 97),Z2783,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R u65 Z24 65),(R u65 Z24 65)⟩,Z952,(R u34 Z1810 34),Z2795⟩,⟨⟨Z332,Z3935,Z332,Z332⟩,Z1154,Z2019,Z3004⟩,⟨⟨Z546,Z4018,Z546,Z546⟩,(R u82 Z1325 82),(R Z2247 u43 43),(R u63 Z3246 63)⟩,⟨⟨Z722,Z4112,Z722,Z722⟩,(R Z1494 u95 95),Z2594,Z3603⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z999 82),Z1867,Z2860⟩,⟨⟨(R u16 Z362 16),Z3955,(R u16 Z362 16),(R u16 Z362 16)⟩,Z1189,Z2064,Z3086⟩,⟨⟨Z595,Z4044,Z595,Z595⟩,Z1370,Z2307,Z3327⟩,⟨⟨(R u16 Z779 16),Z4132,(R u16 Z779 16),(R u16 Z779 16)⟩,Z1535,Z2653,Z3680⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3895,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1051,(R u34 Z1910 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z406,(R Z3972 u112 112),Z406,Z406⟩,(R Z1234 u96 96),(R Z2115 u97 97),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z628,Z4063,Z628,Z628⟩,Z1403,Z2362,Z3489⟩,⟨⟨(R u16 Z795 16),Z4160,(R u16 Z795 16),(R u16 Z795 16)⟩,Z1617,Z2693,Z3756⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3915,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1094 18),Z1979,Z2958⟩,⟨⟨Z489,(R Z3995 u43 43),Z489,Z489⟩,Z1273,Z2198,(R u125 Z3208 125)⟩,⟨⟨Z658,Z4083,Z658,Z658⟩,(R Z1446 u96 96),(R u16 Z2450 16),Z3553⟩,⟨(R u82 Z903 82),Z1752,Z2755,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3840,(R u65 Z29 65),(R u65 Z29 65)⟩,Z963,(R u98 Z1828 98),(R Z2805 u114 114)⟩,⟨⟨Z336,Z3939,Z336,Z336⟩,Z1161,Z2028,(R Z3017 u114 114)⟩,⟨⟨Z551,(R Z4023 u43 43),Z551,Z551⟩,(R u82 Z1332 82),Z2258,(R u63 Z3267 63)⟩,⟨⟨(R u16 Z726 16),(R Z4116 u43 43),(R u16 Z726 16),(R u16 Z726 16)⟩,Z1503,Z2619,Z3619⟩⟩,⟨⟨⟨Z172,Z3875,Z172,Z172⟩,(R u82 Z1009 82),Z1880,Z2872⟩,⟨⟨Z385,Z3959,Z385,Z385⟩,Z1197,(R Z2088 u43 43),Z3096⟩,⟨⟨Z606,Z4048,Z606,Z606⟩,(R (R Z1389 u95 95) u123 123),(R u125 Z2321 125),Z3337⟩,⟨⟨(R u16 Z783 16),(R Z4137 u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,(R Z1548 u96 96),Z2664,Z3686⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3900,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1063,(R u34 Z1922 34),Z2922⟩,⟨⟨(R u1 Z426 1),Z3977,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1242,(R u34 Z2125 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z637,(R (R Z4068 u43 43) u96 96),Z637,Z637⟩,Z1413,(R Z2376 u112 112),Z3496⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4164,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u16 Z1623 16),Z2700,Z3762⟩⟩,⟨⟨⟨Z308,Z3919,Z308,Z308⟩,(R u82 Z1113 82),Z1985,Z2968⟩,⟨⟨(R Z509 u66 66),(R Z4000 u112 112),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1285,(R (R Z2217 u111 111) u123 123),(R u125 Z3213 125)⟩,⟨⟨Z664,Z4093,Z664,Z664⟩,Z1464,Z2499,Z3574⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1778,Z2767,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3849,(R u1 Z100 1),(R u1 Z100 1)⟩,Z969,(R u98 Z1838 98),(R u63 Z2815 63)⟩,⟨⟨Z343,Z3944,Z343,Z343⟩,(R Z1178 u119 119),Z2043,(R u63 Z3029 63)⟩,⟨⟨Z557,Z4030,Z557,Z557⟩,Z1345,(R Z2275 u112 112),(R u63 Z3271 63)⟩,⟨⟨Z761,(R Z4121 u43 43),Z761,Z761⟩,Z1509,Z2636,Z3635⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3879,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1023,Z1888,Z2884⟩,⟨⟨Z395,Z3963,Z395,Z395⟩,Z1212,Z2100,Z3117⟩,⟨⟨(R Z613 u80 80),Z4053,(R Z613 u80 80),(R Z613 u80 80)⟩,(R (R Z1393 u95 95) u123 123),Z2330,Z3427⟩,⟨⟨(R u16 Z787 16),Z4143,(R u16 Z787 16),(R u16 Z787 16)⟩,(R u63 Z1563 63),Z2678,Z3726⟩⟩,⟨⟨⟨Z244,Z3904,Z244,Z244⟩,Z1074,(R u98 Z1942 98),(R Z2938 u61 61)⟩,⟨⟨(R u65 Z443 65),Z3982,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1254,(R u98 Z2148 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z647,(R Z4073 u96 96),Z647,Z647⟩,Z1424,(R u63 Z2390 63),Z3524⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1668 1) 34),(R Z2724 u61 61),Z3784⟩⟩,⟨⟨⟨Z317,Z3924,Z317,Z317⟩,(R u82 Z1120 82),(R Z2006 u111 111),Z2977⟩,⟨⟨Z529,Z4008,Z529,Z529⟩,(R u18 Z1297 18),(R (R Z2221 u111 111) u123 123),(R u63 Z3234 63)⟩,⟨⟨Z670,Z4101,Z670,Z670⟩,(R Z1473 u61 61),Z2525,Z3582⟩,⟨Z934,Z1790,Z2779,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z983 18),Z1852,(R u63 Z2823 63)⟩,⟨⟨Z348,Z3949,Z348,Z348⟩,Z1182,Z2056,Z3073⟩,⟨⟨Z564,Z4038,Z564,Z564⟩,Z1364,(R Z2297 u61 61),Z3317⟩,⟨⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z4127,(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,Z1516,(R (R Z2645 u119 119) u123 123),Z3651⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3883,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1038,(R Z1900 u97 97),Z2904⟩,⟨⟨Z402,Z3967,Z402,Z402⟩,Z1224,Z2109,(R Z3121 u123 123)⟩,⟨⟨(R Z617 u80 80),Z4059,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1399,Z2339,Z3464⟩,⟨⟨(R u16 Z791 16),Z4156,(R u16 Z791 16),(R u16 Z791 16)⟩,(R u63 Z1571 63),Z2682,Z3737⟩⟩,⟨⟨⟨Z287,(R Z3909 u112 112),Z287,Z287⟩,(R u18 Z1081 18),(R u98 Z1950 98),Z2948⟩,⟨⟨(R u65 Z450 65),(R Z3987 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1264,(R u98 Z2157 98),(R Z3198 u61 61)⟩,⟨⟨Z652,(R Z4077 u96 96),Z652,Z652⟩,Z1436,(R u63 Z2402 63),Z3539⟩,⟨(R u18 Z891 18),(R u98 Z1736 98),(R u125 Z2744 125),Z3791⟩⟩,⟨⟨⟨Z328,(R Z3929 u43 43),Z328,Z328⟩,Z1130,Z2011,Z2994⟩,⟨⟨Z542,Z4012,Z542,Z542⟩,(R u82 Z1316 82),Z2240,(R u63 Z3242 63)⟩,⟨⟨(R Z718 u80 80),Z4108,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1490,(R u34 (R u18 Z2551 18) 34),Z3593⟩,⟨Z948,(R Z1795 u97 97),Z2787,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,Z960,(R u34 Z1813 34),(R Z2800 u114 114)⟩,⟨⟨Z333,Z3936,Z333,Z333⟩,Z1155,Z2020,Z3007⟩,⟨⟨Z547,(R Z4019 u96 96),Z547,Z547⟩,(R u82 Z1328 82),Z2252,(R u63 (R Z3247 u61 61) 63)⟩,⟨⟨(R Z723 u80 80),Z4113,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1500,Z2602,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1000 82),Z1874,Z2862⟩,⟨⟨Z380,Z3956,Z380,Z380⟩,Z1190,Z2070,Z3092⟩,⟨⟨Z599,Z4045,Z599,Z599⟩,Z1375,(R u125 Z2308 125),Z3328⟩,⟨⟨(R u16 Z780 16),(R Z4133 u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,Z1536,Z2654,Z3682⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3896,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1052,(R u34 Z1911 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),Z3973,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1235,(R Z2116 u97 97),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z630,Z4064,Z630,Z630⟩,Z1404,Z2364,Z3491⟩,⟨⟨(R u16 Z796 16),Z4161,(R u16 Z796 16),(R u16 Z796 16)⟩,(R u16 Z1618 16),(R Z2696 u114 114),Z3758⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3916,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1103 82),Z1982,(R Z2962 u123 123)⟩,⟨⟨Z497,(R Z3996 u43 43),Z497,Z497⟩,Z1274,Z2200,(R u125 Z3209 125)⟩,⟨⟨Z659,(R Z4085 u112 112),Z659,Z659⟩,Z1447,(R u16 Z2453 16),Z3560⟩,⟨(R u82 Z906 82),Z1765,Z2756,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,Z964,(R u98 Z1829 98),(R u63 Z2808 63)⟩,⟨⟨Z340,Z3940,Z340,Z340⟩,Z1167,Z2031,(R u63 Z3019 63)⟩,⟨⟨Z554,(R Z4025 u112 112),Z554,Z554⟩,Z1341,Z2259,(R u63 Z3268 63)⟩,⟨⟨(R u16 Z729 16),(R Z4118 u43 43),(R u16 Z729 16),(R u16 Z729 16)⟩,Z1504,Z2620,Z3620⟩⟩,⟨⟨⟨Z184,Z3876,Z184,Z184⟩,(R u82 Z1011 82),Z1881,Z2880⟩,⟨⟨Z386,Z3960,Z386,Z386⟩,Z1200,Z2091,Z3111⟩,⟨⟨Z607,Z4049,Z607,Z607⟩,(R (R Z1390 u95 95) u123 123),(R u125 Z2322 125),Z3339⟩,⟨⟨(R u16 Z784 16),(R Z4138 u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,(R u63 Z1557 63),Z2665,Z3688⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3901,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1064,(R u98 Z1932 98),(R Z2933 u61 61)⟩,⟨⟨(R u65 Z434 65),Z3978,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1247,(R u34 Z2131 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z638,(R Z4069 u96 96),Z638,Z638⟩,Z1415,(R Z2378 u112 112),Z3505⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4165,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1628,Z2706,Z3763⟩⟩,⟨⟨⟨Z309,Z3921,Z309,Z309⟩,(R u82 Z1114 82),Z1991,Z2969⟩,⟨⟨(R Z510 u66 66),Z4005,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1286,(R Z2218 u111 111),Z3222⟩,⟨⟨Z667,Z4095,Z667,Z667⟩,(R Z1469 u61 61),Z2511,Z3575⟩,⟨Z917,Z1780,Z2768,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z972 18),(R u98 Z1839 98),(R u63 Z2817 63)⟩,⟨⟨Z344,Z3945,Z344,Z344⟩,(R (R Z1179 u95 95) u119 119),Z2044,(R u63 Z3031 63)⟩,⟨⟨Z558,Z4034,Z558,Z558⟩,Z1350,Z2276,(R u63 Z3272 63)⟩,⟨⟨(R (R Z771 u80 80) u95 95),(R Z4122 u43 43),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,Z1510,(R (R Z2641 u119 119) u123 123),Z3637⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3880,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1025,Z1892,Z2897⟩,⟨⟨Z398,Z3964,Z398,Z398⟩,Z1214,Z2102,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z614 u80 80),(R Z4054 u43 43),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1394,Z2332,Z3428⟩,⟨⟨(R u16 Z788 16),Z4153,(R u16 Z788 16),(R u16 Z788 16)⟩,(R u63 Z1566 63),Z2679,Z3732⟩⟩,⟨⟨⟨Z275,Z3906,Z275,Z275⟩,Z1075,(R u98 Z1943 98),(R u125 Z2943 125)⟩,⟨⟨(R u65 Z446 65),Z3984,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1256,(R u98 Z2151 98),Z3177⟩,⟨⟨Z648,(R Z4074 u96 96),Z648,Z648⟩,Z1428,(R u63 Z2392 63),Z3525⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1669 1) 34),(R Z2726 u61 61),Z3786⟩⟩,⟨⟨⟨Z318,(R Z3925 u96 96),Z318,Z318⟩,(R u82 Z1121 82),(R (R Z2008 u111 111) u119 119),Z2978⟩,⟨⟨(R Z534 u43 43),Z4009,(R Z534 u43 43),(R Z534 u43 43)⟩,(R u18 Z1299 18),(R (R Z2222 u111 111) u123 123),(R u63 Z3235 63)⟩,⟨⟨Z671,(R Z4103 u43 43),Z671,Z671⟩,Z1478,(R (R Z2537 u97 97) u114 114),Z3585⟩,⟨Z935,Z1791,Z2781,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z985 18),Z1854,(R u63 Z2824 63)⟩,⟨⟨Z349,(R Z3950 u43 43),Z349,Z349⟩,Z1184,(R Z2058 u112 112),Z3074⟩,⟨⟨Z565,(R Z4039 u43 43),Z565,Z565⟩,Z1366,(R Z2299 u61 61),Z3318⟩,⟨⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z4128,(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,Z1526,(R (R Z2646 u119 119) u123 123),Z3661⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3884,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1043,(R Z1903 u97 97),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z403 u80 80),Z3969,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1227,(R Z2111 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z618,Z4060,Z618,Z618⟩,Z1400,Z2341,Z3465⟩,⟨⟨(R u16 Z792 16),Z4157,(R u16 Z792 16),(R u16 Z792 16)⟩,(R u63 Z1572 63),Z2690,Z3738⟩⟩,⟨⟨⟨Z288,Z3912,Z288,Z288⟩,(R u18 Z1083 18),Z1955,(R u125 Z2955 125)⟩,⟨⟨(R u65 Z452 65),(R Z3988 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1265,(R u98 Z2160 98),(R Z3199 u61 61)⟩,⟨⟨Z653,(R Z4078 u96 96),Z653,Z653⟩,Z1440,Z2440,Z3540⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1739 98),(R u125 Z2746 125),Z3792⟩⟩,⟨⟨⟨Z329,Z3930,Z329,Z329⟩,Z1141,Z2016,Z2995⟩,⟨⟨Z543,Z4014,Z543,Z543⟩,(R u82 Z1319 82),Z2242,(R u63 Z3243 63)⟩,⟨⟨(R Z719 u80 80),Z4109,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u125 Z1491 125),(R u34 (R u18 Z2557 18) 34),Z3594⟩,⟨Z949,(R Z1796 u97 97),Z2789,Z3828⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
