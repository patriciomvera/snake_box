import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2569749 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 639011) (lf 90119) (lf 90119)) (lf 100616656707719) (lf 5973352521) (lf 134706416615604)) (node (node (lf 112711552966797) (lf 1015886) (lf 112711552966797) (lf 112711552966797)) (lf 15906218155) (lf 63227757748243) (lf 3457327)) (node (lf 47830836387863) (lf 4094074931) (lf 14765670602) (lf 3162467)) (node (lf 121508719730829) (lf 102816283967642) (lf 66527500754985) (lf 9664315408))) (node (node (node (lf 4765048839) (lf 1335420) (lf 4765048839) (lf 4765048839)) (lf 7046897705) (lf 12175328511995280900106) (lf 1711436585126035516)) (node (node (lf 95667176464522) (lf 1015909) (lf 95667176464522) (lf 95667176464522)) (lf 97318524510375) (lf 7852466261) (lf 3309881)) (node (lf 819738705199775878) (lf 1499191) (lf 778319) (lf 3539307)) (node (lf 18144022470681) (lf 12685058205) (lf 129207851638955) (lf 10201096216))) (node (node (node (lf 92919001325703) (lf 117659958689846) (lf 92919001325703) (lf 92919001325703)) (lf 58827831877675) (lf 13758980237) (lf 3211529)) (node (lf 7674638256168252833928) (lf 11879702697) (lf 12617996333166656897046) (lf 3293509)) (node (lf 7969714099905612644488) (lf 100617260679318) (lf 106994141352965631956762658) (lf 3252619)) (node (lf 417827) (lf 1450145) (lf 7315726417) (lf 10469531676))) (node (node (node (lf 9597722763) (lf 12483231802) (lf 9597722763) (lf 9597722763)) (lf 129205167022219) (lf 5436465229) (lf 3227941)) (node (lf 14161207443) (lf 102816619602099) (lf 66526426882121) (lf 3277139)) (node (lf 12550643867) (lf 833265998702641304) (lf 1612345848116297798) (lf 3359103)) (node (lf 1876149) (lf 43435608825863) (lf 134156727894226) (lf 639006)))) (node (node (node (node (lf 1335431) (lf 1876003) (lf 1335431) (lf 1335431)) (lf 127005338427527) (lf 15638012103) (lf 66527500640313)) (node (node (lf 17043571204107) (lf 128657222615126) (lf 17043571204107) (lf 17043571204107)) (lf 15906349229) (lf 133605092925651) (lf 3211569)) (node (lf 47832446984211) (lf 93091568025198314593337364) (lf 14094516378) (lf 3408231)) (node (lf 8117414157133615939724) (lf 33539064438813) (lf 128108608430249) (lf 126453501706256))) (node (node (node (lf 13355786375) (lf 11677581358) (lf 13355786375) (lf 13355786375)) (lf 11342766217) (lf 15772246155) (lf 3187075)) (node (node (lf 26940249612303) (lf 15436021862) (lf 26940249612303) (lf 26940249612303)) (lf 96768768688270) (lf 14832804051) (lf 3506491)) (node (lf 84628054252200188107210772) (lf 31339772698647) (lf 6375989279) (lf 3408241)) (node (lf 2214846481) (lf 4228341807) (lf 1062978719843958954) (lf 15369175064))) (node (node (node (lf 110512261177481) (lf 128655075131446) (lf 110512261177481) (lf 110512261177481)) (lf 90067113590792198824411146) (lf 15906611405) (lf 3211543)) (node (lf 1812127763) (lf 11879653521) (lf 118761685926086) (lf 3293511)) (node (lf 7969822190145161560200) (lf 66524279136281) (lf 1089997568963535010) (lf 3449251)) (node (lf 1466531) (lf 680003) (lf 202317388120112) (lf 15369207836))) (node (node (node (lf 10403045515) (lf 1876035) (lf 10403045515) (lf 10403045515)) (lf 8633913990596238000266) (lf 663631) (lf 3162407)) (node (lf 1220629) (lf 133603213615283) (lf 66526426865689) (lf 3424599)) (node (lf 1286173) (lf 32439015923739) (lf 128108608643271) (lf 3473791)) (node (lf 56628003282983) (lf 98530627489893313900199942) (lf 2007157) (lf 15435874334)))) (node (node (node (node (lf 89070240874630) (lf 15436374118) (lf 89070240874630) (lf 89070240874630)) (lf 8486322021408760414342) (lf 14027399305) (lf 1693419987324829752)) (node (node (lf 25840603750411) (lf 15435874405) (lf 25840603750411) (lf 25840603750411)) (lf 26941189349415) (lf 14430134419) (lf 3424565)) (node (lf 84023517546404981246148614) (lf 16443154611) (lf 8389369933) (lf 3539303)) (node (lf 18144022454287) (lf 68723570745373) (lf 59930564976683) (lf 9664692240))) (node (node (node (lf 11208417415) (lf 126455514972206) (lf 11208417415) (lf 11208417415)) (lf 15637815465) (lf 6241755211) (lf 3293443)) (node (node (lf 97316510998665) (lf 15704490090) (lf 97316510998665) (lf 97316510998665)) (lf 3288719405) (lf 16443449557) (lf 3309885)) (node (lf 119307280507029) (lf 11437260579666835849238) (lf 5973352481) (lf 3506545)) (node (lf 88521223381137) (lf 4228243487) (lf 7315742765) (lf 10201530392))) (node (node (node (lf 1138699) (lf 12482797626) (lf 1138699) (lf 1138699)) (lf 96218878664843) (lf 44535523106831) (lf 3359007)) (node (lf 5570256915) (lf 63225610018867) (lf 118761685827734) (lf 3342667)) (node (lf 32437673631771) (lf 11511308765289616048152) (lf 860261) (lf 3219847)) (node (lf 1384611) (lf 1745097) (lf 1990771) (lf 10469965852))) (node (node (node (lf 13624369291) (lf 983107) (lf 13624369291) (lf 13624369291)) (lf 7315234859) (lf 663625) (lf 3424553)) (node (lf 99516339658901) (lf 133602945163411) (lf 66526426767385) (lf 3318163)) (node (lf 85837127663781805736280076) (lf 11584834533905444192282) (lf 1044962122311188646) (lf 85771570872336)) (node (lf 56628003266567) (lf 127007083520135) (lf 68727329415253) (lf 1015838)))) (node (node (node (node (lf 2617368583) (lf 16241680498) (lf 2617368583) (lf 2617368583)) (lf 3825541159) (lf 8560262142083443769480) (lf 68726792364093)) (node (node (lf 43433863667727) (lf 16241279077) (lf 43433863667727) (lf 43433863667727)) (lf 11142112670088899674150) (lf 5973385299) (lf 3506487)) (node (lf 118207768879239) (lf 12685058197) (lf 14832803997) (lf 3391851)) (node (lf 86441664369572614550798350) (lf 12685107373) (lf 1630362445917274154) (lf 10939990040))) (node (node (node (lf 9740205143287027277830) (lf 11677958190) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 8560118009301034123400) (lf 7315628109) (lf 3482023)) (node (lf 7674566190327676371080) (lf 3288670225) (lf 16443416725) (lf 3178821)) (node (lf 119307280490633) (lf 100617327796375) (lf 1585318751787155488) (lf 3424627)) (node (lf 88521156264080) (lf 1548465) (lf 68726792233005) (lf 10940022812))) (node (node (node (lf 5033287691) (lf 15369453626) (lf 5033287691) (lf 5033287691)) (lf 129204227498123) (lf 12322848423588720623630) (lf 3490079)) (node (lf 12013707411) (lf 63225610002451) (lf 66526426882133) (lf 3457359)) (node (lf 102814874558611) (lf 12416639129) (lf 1908965) (lf 3441021)) (node (lf 1482921) (lf 125358554317000) (lf 1666395641519685682) (lf 11677319198))) (node (node (node (lf 95118293049483) (lf 15435874382) (lf 95118293049483) (lf 95118293049483)) (lf 7315365933) (lf 14027391120) (lf 3309867)) (node (lf 1237015) (lf 8929061900174174208146) (lf 119311240331416) (lf 3473761)) (node (lf 103914654638221) (lf 102816351084699) (lf 1908841) (lf 95667175669776)) (node (lf 88859811120682653817520134) (lf 1646665) (lf 112434528969722038816768052) (lf 12215148598))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335374) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875314855) (lf 7047094345) (lf 134705476960436)) (node (node (lf 918828891648401546) (lf 14362124374) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685025453) (lf 12470386349580669698066) (lf 3506479)) (node (lf 47832447000599) (lf 4094107701) (lf 14765670554) (lf 3309923)) (node (lf 6936696433977169445004) (lf 1548349) (lf 8121032777) (lf 117657408552976))) (node (node (node (lf 9597689991) (lf 100067235512366) (lf 9597689991) (lf 9597689991)) (lf 89464347826477860678582280) (lf 15772262603) (lf 778303)) (node (node (lf 95667176464518) (lf 1876092) (lf 95667176464518) (lf 95667176464518)) (lf 96218744414351) (lf 7852499029) (lf 3326265)) (node (lf 963853893275631750) (lf 34638441930803) (lf 778271) (lf 3244397)) (node (lf 18144022470673) (lf 12684992669) (lf 129758144512202) (lf 10201186328))) (node (node (node (lf 110511187370119) (lf 12214640694) (lf 110511187370119) (lf 110511187370119)) (lf 32438747488267) (lf 14832771277) (lf 3244303)) (node (lf 1204243) (lf 97318524493969) (lf 12617996333166656798742) (lf 3342661)) (node (lf 7969822190145161576596) (lf 1515577) (lf 106994141370980030466244642) (lf 3375481)) (node (lf 811043) (lf 103366442483872) (lf 7315726385) (lf 10469621788))) (node (node (node (lf 10403029131) (lf 12483264570) (lf 10403029131) (lf 10403029131)) (lf 6862972516324592599178) (lf 5436465229) (lf 3260709)) (node (lf 12013756563) (lf 100617462112403) (lf 66526426882073) (lf 3293523)) (node (lf 12550627475) (lf 1531963) (lf 1612345848116297766) (lf 3383707)) (node (lf 1026919682631073954) (lf 56630687899719) (lf 134156727894194) (lf 14362001438)))) (node (node (node (node (lf 1204363) (lf 1335397) (lf 1204363) (lf 1204363)) (lf 127005875298439) (lf 13490512009) (lf 1693419988130267224)) (node (node (lf 25840603766799) (lf 133055269191766) (lf 25840603766799) (lf 25840603766799)) (lf 15906218125) (lf 118211795902611) (lf 3244337)) (node (lf 30238650327047) (lf 12416622771) (lf 1810525) (lf 3424615)) (node (lf 8117414155484147122316) (lf 68723570860077) (lf 128108541542600) (lf 128652524994576))) (node (node (node (lf 10134610055) (lf 117659421818926) (lf 10134610055) (lf 10134610055)) (lf 15637749927) (lf 128656552321162) (lf 3195139)) (node (node (lf 82209907429036952849072140) (lf 15436054630) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 96768768655502) (lf 16443416787) (lf 3522875)) (node (lf 84628054252200188107210760) (lf 30239992635415) (lf 6241853521) (lf 3441009)) (node (lf 2214830105) (lf 4228341791) (lf 129207784521898) (lf 126454038577176))) (node (node (node (lf 110512261243017) (lf 133053121708086) (lf 110512261243017) (lf 110512261243017)) (lf 90068884478223274941366282) (lf 14832738445) (lf 3375385)) (node (lf 3422740499) (lf 797232803100295312) (lf 972895731106496662) (lf 3342663)) (node (lf 1269787) (lf 66524279119897) (lf 1089999767986790562) (lf 3473785)) (node (lf 1859747) (lf 811075) (lf 202317387923504) (lf 126454307012636))) (node (node (node (lf 11476787339) (lf 15435874371) (lf 11476787339) (lf 11476787339)) (lf 1417261) (lf 5436465169) (lf 3211559)) (node (lf 86321931657363) (lf 133602810945683) (lf 8120901705) (lf 3473751)) (node (lf 51129237069837) (lf 11584834534455804051498) (lf 127008828350631) (lf 3506559)) (node (lf 56628540153895) (lf 98531217821732469624815622) (lf 68727597867123) (lf 15704342558)))) (node (node (node (node (lf 1105927) (lf 15704342563) (lf 1105927) (lf 1105927)) (lf 8486322024707295297670) (lf 15638143177) (lf 68727329366109)) (node (node (lf 43432789794827) (lf 15436914790) (lf 43432789794827) (lf 43432789794827)) (lf 34637904994343) (lf 133605092909203) (lf 3359031)) (node (lf 100615582834835) (lf 12685090997) (lf 6241755165) (lf 3309929)) (node (lf 18144022421519) (lf 11658617006051033448476) (lf 58830516477995) (lf 85772107743256))) (node (node (node (lf 13355901063) (lf 128654538260526) (lf 13355901063) (lf 13355901063)) (lf 12416524425) (lf 7315497035) (lf 3326211)) (node (node (lf 114910844559501) (lf 16241328242) (lf 114910844559501) (lf 114910844559501)) (lf 3288719401) (lf 14564368533) (lf 3244351)) (node (lf 101715094462601) (lf 11437260579116744491030) (lf 1585318752055656528) (lf 3539313)) (node (lf 10805813401) (lf 11732412989545260630046) (lf 68726792478765) (lf 10201563160))) (node (node (node (lf 1006739467) (lf 12482887738) (lf 1006739467) (lf 1006739467)) (lf 129204361732267) (lf 43435743043599) (lf 3408159)) (node (lf 5570453523) (lf 63225878454323) (lf 118211594469526) (lf 3359055)) (node (lf 32437673615379) (lf 12416639157) (lf 893029) (lf 3375485)) (node (lf 1417379) (lf 1876169) (lf 64329148555347) (lf 10469998620))) (node (node (node (lf 13624500363) (lf 14362001486) (lf 13624500363) (lf 13624500363)) (lf 4094042157) (lf 663569) (lf 3162411)) (node (lf 117108525703317) (lf 133603213598867) (lf 119311441764505) (lf 3375457)) (node (lf 86322065875085) (lf 103916399648939) (lf 1044962122311188646) (lf 9663922192)) (node (lf 56628540137479) (lf 127008023044231) (lf 68727329415221) (lf 11677319203)))) (node (node (node (node (lf 4764852231) (lf 983075) (lf 4764852231) (lf 4764852231)) (lf 7046766631) (lf 1663051) (lf 1711436585663037532)) (node (node (lf 81605370723237347941498886) (lf 16242221170) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11142112670088899674126) (lf 6241820755) (lf 3522871)) (node (lf 118209782161559) (lf 16443220149) (lf 14832738461) (lf 3441003)) (node (lf 86441664369572614550765582) (lf 12685107357) (lf 1630361895557480490) (lf 95667712540696))) (node (node (node (lf 84122371432583) (lf 102266795671606) (lf 84122371432583) (lf 84122371432583)) (lf 1400875) (lf 14027432139) (lf 3514795)) (node (lf 7674638247921714299016) (lf 11215841098488869093392) (lf 1761367) (lf 3195205)) (node (lf 119309428007061) (lf 101167352135846) (lf 1859683) (lf 3473779)) (node (lf 1335331) (lf 1548449) (lf 110016824868412175078228012) (lf 95667980976156))) (node (node (node (lf 2885902347) (lf 126456320278586) (lf 2885902347) (lf 2885902347)) (lf 102816082649227) (lf 12322848423588720590862) (lf 3522847)) (node (lf 14161191059) (lf 63225878437907) (lf 5973401673) (lf 3490127)) (node (lf 10537361555) (lf 101717107875993) (lf 1941733) (lf 3473789)) (node (lf 1876137) (lf 1630279) (lf 1666395090623021106) (lf 12214255646))) (node (node (node (lf 112710479093899) (lf 15704342606) (lf 112710479093899) (lf 112710479093899)) (lf 11879686315) (lf 1728595) (lf 3326251)) (node (lf 17044108140563) (lf 8929061901273685835922) (lf 14832787659) (lf 3490145)) (node (lf 103914386137229) (lf 103366643826858) (lf 8121032807) (lf 100065222246416)) (node (lf 100617059377319) (lf 5436416071) (lf 112434676543674628493180980) (lf 12482723875))))) (node (node (node (node (node (lf 1138823) (lf 14362001443) (lf 1138823) (lf 1138823)) (lf 100617059360903) (lf 14027399367) (lf 66528306077785)) (node (node (lf 918828892453707914) (lf 15369683030) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906250925) (lf 12470512450370236071954) (lf 3522863)) (node (lf 30238650327059) (lf 7852204085) (lf 14765605018) (lf 3342691)) (node (lf 8117288054694580748428) (lf 33539064504349) (lf 8121032745) (lf 9664503824))) (node (node (node (lf 10134560903) (lf 102266258800686) (lf 10134560903) (lf 10134560903)) (lf 11879653543) (lf 13758980235) (lf 25636356158)) (node (node (lf 95667109314694) (lf 128658296356966) (lf 95667109314694) (lf 95667109314694)) (lf 792729753094504590) (lf 7852433429) (lf 3359035)) (node (lf 963870385950048390) (lf 31339772796967) (lf 6376054863) (lf 3285391)) (node (lf 2214846493) (lf 851282596235411612) (lf 129758144512170) (lf 117657945423896))) (node (node (node (lf 92919001391241) (lf 15369420854) (lf 92919001391241) (lf 92919001391241)) (lf 58827831894059) (lf 15906513101) (lf 3490065)) (node (lf 1543675923) (lf 11879702673) (lf 12617996332616565440534) (lf 3162439)) (node (lf 7969822186296669536392) (lf 66524279136309) (lf 133606435250403) (lf 3408249)) (node (lf 1368227) (lf 581699) (lf 7047094321) (lf 117658213859356))) (node (node (node (lf 11476770955) (lf 639043) (lf 11476770955) (lf 11476770955)) (lf 8633913991695816810658) (lf 5436465225) (lf 3309861)) (node (lf 14161240211) (lf 133602945179827) (lf 8120901717) (lf 3342675)) (node (lf 12550627467) (lf 33539064487963) (lf 1612345848116068390) (lf 3408255)) (node (lf 1368103) (lf 56630687948871) (lf 134156727763122) (lf 827422)))) (node (node (node (node (lf 1335435) (lf 1876131) (lf 1335435) (lf 1335435)) (lf 6715398561535624495238) (lf 14564335817) (lf 1693419988130267192)) (node (node (lf 43432789811215) (lf 14362280022) (lf 43432789811215) (lf 43432789811215)) (lf 8707709976289488486540) (lf 16309199059) (lf 3162419)) (node (lf 47830836371463) (lf 12685058227) (lf 8389369941) (lf 3457383)) (node (lf 8117414157133615890572) (lf 68723570860061) (lf 128108407095464) (lf 133050571571216))) (node (node (node (lf 11208351879) (lf 11677769774) (lf 11208351879) (lf 11208351879)) (lf 12416589993) (lf 1679437) (lf 3227907)) (node (node (lf 97316511015053) (lf 133056611369066) (lf 97316511015053) (lf 97316511015053)) (lf 96218677297294) (lf 14295916693) (lf 3244349)) (node (lf 84122774184073) (lf 11437260579666835947558) (lf 6241853473) (lf 3457393)) (node (lf 2214830097) (lf 4228309039) (lf 1941613) (lf 128653061865496))) (node (node (node (lf 900812294115631238) (lf 12214796342) (lf 900812294115631238) (lf 900812294115631238)) (lf 90068884532266470469812234) (lf 15906480269) (lf 3244315)) (node (lf 5570224147) (lf 1466419) (lf 118761685926038) (lf 3162443)) (node (lf 17044376608787) (lf 66524279021593) (lf 1876069) (lf 3506553)) (node (lf 434221) (lf 11953940565911115726914) (lf 202317119488048) (lf 128653330300956))) (node (node (node (lf 13624270987) (lf 15704342595) (lf 13624270987) (lf 13624270987)) (lf 3288703019) (lf 5436465169) (lf 3309863)) (node (lf 117108257235091) (lf 102816619585683) (lf 5973286937) (lf 3490135)) (node (lf 51131384569883) (lf 11584834534455804051482) (lf 127558852821190) (lf 3539327)) (node (lf 30239724199943) (lf 127008023060679) (lf 66528306159701) (lf 16241279006)))) (node (node (node (node (lf 1006706695) (lf 15704809578) (lf 1006706695) (lf 1006706695)) (lf 1384489) (lf 14564270217) (lf 68727329366077)) (node (node (lf 25840603750407) (lf 15704342629) (lf 25840603750407) (lf 25840603750407)) (lf 26941189316623) (lf 16309182611) (lf 3424567)) (node (lf 118207768879251) (lf 12416622741) (lf 8389369885) (lf 3342697)) (node (lf 17044242358287) (lf 11658900734476825231388) (lf 1630362445917470794) (lf 10200793112))) (node (node (node (lf 13356032135) (lf 133052584837166) (lf 13356032135) (lf 13356032135)) (lf 15637881001) (lf 6241787981) (lf 3350935)) (node (node (lf 114910844690577) (lf 16241361010) (lf 114910844690577) (lf 114910844690577)) (lf 3288719377) (lf 16443482325) (lf 3350935)) (node (lf 119309428007063) (lf 101717107957927) (lf 1585318752055656480) (lf 3359091)) (node (lf 10805813393) (lf 1548473) (lf 8389501005) (lf 10469228572))) (node (node (node (lf 1812062219) (lf 117660227125306) (lf 1812062219) (lf 1812062219)) (lf 102815948431499) (lf 12322848423588720623686) (lf 3440927)) (node (lf 10134659219) (lf 32439284424723) (lf 1777753) (lf 3408207)) (node (lf 32437673615371) (lf 101717107974297) (lf 958565) (lf 3391869)) (node (lf 1482915) (lf 1745101) (lf 1666395641519816786) (lf 286750))) (node (node (node (lf 7453250302387237781643) (lf 827470) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315267629) (lf 14027423944) (lf 3195179)) (node (lf 954862087250813074) (lf 6863008549520194945170) (lf 119311441666201) (lf 3408225)) (node (lf 103914386186389) (lf 103916399648923) (lf 127558852591782) (lf 9663963152)) (node (lf 88858040197222780681601030) (lf 117661167575174) (lf 68727597867093) (lf 11678277678)))) (node (node (node (node (lf 2617434119) (lf 1335416) (lf 2617434119) (lf 2617434119)) (lf 3825606697) (lf 58829174317131) (lf 1711436585663037500)) (node (node (lf 96216999387275) (lf 983141) (lf 96216999387275) (lf 96216999387275)) (lf 11142112670088899641358) (lf 7852433491) (lf 3211577)) (node (lf 118209782145171) (lf 16443154581) (lf 121510263619740) (lf 3457387)) (node (lf 86441664369572064459407374) (lf 103916399665309) (lf 130307900334283) (lf 100065759117336))) (node (node (node (lf 92918464454791) (lf 12214362166) (lf 92918464454791) (lf 92918464454791)) (lf 32438747504683) (lf 14832738507) (lf 3547567)) (node (lf 7674638256168252850316) (lf 11879702701) (lf 48934106488855) (lf 3227973)) (node (lf 119309428007049) (lf 101167352135830) (lf 63229100089443) (lf 3506547)) (node (lf 319523) (lf 1515697) (lf 130307900154029) (lf 100066027552796))) (node (node (node (lf 5033385995) (lf 128655343566906) (lf 5033385995) (lf 5033385995)) (lf 129205167055019) (lf 12322848423038629232654) (lf 3178789)) (node (lf 10403111059) (lf 92484965266054652776169490) (lf 8120901719) (lf 3539279)) (node (lf 102814874558603) (lf 12416622745) (lf 2007269) (lf 3506557)) (node (lf 1482925) (lf 47834058006599) (lf 134706483716275) (lf 12482723870))) (node (node (node (lf 95118293082253) (lf 16241279054) (lf 95118293082253) (lf 95118293082253)) (lf 12684992683) (lf 63227757764691) (lf 3359023)) (node (lf 17044108140551) (lf 1482805) (lf 14832787611) (lf 3514795)) (node (lf 121506572181645) (lf 103366643826842) (lf 7047274569) (lf 102264245534736)) (node (lf 96218610196615) (lf 5973286983) (lf 134706483601589) (lf 12483584058))))) (node (node (node (node (node (lf 1204359) (lf 14362632278) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 14564270279) (lf 66528306077753)) (node (node (lf 1171471) (lf 126458199326806) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 14430150867) (lf 3178801)) (node (lf 47830836371475) (lf 7852236853) (lf 120960373571738) (lf 3359079)) (node (lf 8117414157133615939732) (lf 68723570860085) (lf 108807751456828358694338600) (lf 15369109520))) (node (node (node (lf 11208302727) (lf 11677491246) (lf 11208302727) (lf 11208302727)) (lf 12416524455) (lf 129206375243915) (lf 3162371)) (node (node (lf 1187857) (lf 133056342933606) (lf 1187857) (lf 1187857)) (lf 96768768688294) (lf 14564368595) (lf 3391803)) (node (lf 1253401) (lf 31339772796951) (lf 6376054815) (lf 3375473)) (node (lf 2214846489) (lf 4228341815) (lf 129758144315562) (lf 10201374744))) (node (node (node (lf 110511187435657) (lf 126456051843126) (lf 110511187435657) (lf 110511187435657)) (lf 58827831861259) (lf 14027432077) (lf 3522833)) (node (lf 1812111379) (lf 11879686289) (lf 118211661586583) (lf 3211591)) (node (lf 7969822190145161576584) (lf 66524279136297) (lf 1053968771944571042) (lf 3424633)) (node (lf 1400995) (lf 614467) (lf 202317388120144) (lf 10469810204))) (node (node (node (lf 13624254603) (lf 14362001475) (lf 13624254603) (lf 13624254603)) (lf 8633859947400709554314) (lf 5436465225) (lf 3326245)) (node (lf 14161436819) (lf 102816485367955) (lf 5973385241) (lf 3359063)) (node (lf 837755303000948874) (lf 33539064422427) (lf 1612345298024710182) (lf 3441023)) (node (lf 30239724216359) (lf 47834057990151) (lf 133605831098546) (lf 1875998)))) (node (node (node (node (lf 1335443) (lf 15435874339) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 15638077641) (lf 1693419988130136120)) (node (node (lf 43433863553039) (lf 14362312790) (lf 43433863553039) (lf 43433863553039)) (lf 1433647) (lf 16309215443) (lf 3309875)) (node (lf 47832447049751) (lf 12148170901) (lf 6241820701) (lf 3506535)) (node (lf 18144022454295) (lf 68723570810909) (lf 1925227) (lf 9664659472))) (node (node (node (lf 13355835527) (lf 15369355310) (lf 13355835527) (lf 13355835527)) (lf 11879653513) (lf 5436448843) (lf 3260675)) (node (node (lf 114910844559503) (lf 15704457322) (lf 114910844559503) (lf 114910844559503)) (lf 1450033) (lf 14832836821) (lf 3277117)) (node (lf 101715094462613) (lf 11437260579666835947542) (lf 6241787937) (lf 3482023)) (node (lf 2214797329) (lf 4228309023) (lf 8389501035) (lf 133051108442136))) (node (node (node (lf 900812294652502150) (lf 12214829110) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816082665643) (lf 44535523139655) (lf 3490077)) (node (lf 3422773267) (lf 32439284441139) (lf 972895731106496662) (lf 3244363)) (node (lf 17044376608779) (lf 11511025036863824265240) (lf 827491) (lf 3187075)) (node (lf 10773348927599370633250) (lf 1679561) (lf 1657384043480219696) (lf 133051376877596))) (node (node (node (lf 11476885643) (lf 16241279043) (lf 11476885643) (lf 11476885643)) (lf 4094009387) (lf 663629) (lf 3326247)) (node (lf 99516339626131) (lf 133603213631667) (lf 8120901657) (lf 3342685)) (node (lf 85837127663781805736280084) (lf 11584834534455803985946) (lf 127558852821158) (lf 83572547584016)) (node (lf 56628540203047) (lf 118210990497927) (lf 66528306159669) (lf 983070)))) (node (node (node (node (lf 1543626759) (lf 16241279011) (lf 1543626759) (lf 1543626759)) (lf 3288670247) (lf 15638012041) (lf 68727329235005)) (node (node (lf 43432789794823) (lf 15705350250) (lf 43432789794823) (lf 43432789794823)) (lf 25841409253391) (lf 1089988771796639890) (lf 3473719)) (node (lf 100615582834823) (lf 16443187381) (lf 12839492372788570325020) (lf 3359083)) (node (lf 86441664369572614550798358) (lf 12685107381) (lf 1630362445917470762) (lf 10200834072))) (node (node (node (lf 7305658333200028598407) (lf 11677925422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637749897) (lf 5436448781) (lf 3449251)) (node (node (lf 6493974569610265067656) (lf 1015928) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288702993) (lf 14832803989) (lf 3547567)) (node (lf 101715094446217) (lf 101717107957911) (lf 1585318752055590944) (lf 3391859)) (node (lf 10805780625) (lf 12685025441) (lf 8389500973) (lf 10469269532))) (node (node (node (lf 2885804043) (lf 12483076154) (lf 2885804043) (lf 2885804043)) (lf 129205167038635) (lf 100948774286038799349235726) (lf 3473695)) (node (lf 10403094675) (lf 63225878470707) (lf 5973401685) (lf 3440975)) (node (lf 10404224881745549475850) (lf 12416639145) (lf 1876195) (lf 3416479)) (node (lf 1417385) (lf 1876173) (lf 1666395641519816754) (lf 1335326))) (node (node (node (lf 86321394720907) (lf 1876046) (lf 86321394720907) (lf 86321394720907)) (lf 4094009357) (lf 14027423888) (lf 3244331)) (node (lf 954862087519248530) (lf 8929043885775664726162) (lf 119311374647496) (lf 3440993)) (node (lf 103914386186381) (lf 103916399583387) (lf 127008761233574) (lf 10939924496)) (node (lf 88859811084653856798556166) (lf 126457260597382) (lf 68727597867061) (lf 12214255651)))) (node (node (node (node (lf 4764917767) (lf 1015843) (lf 4764917767) (lf 4764917767)) (lf 7046832169) (lf 58829174300683) (lf 1711436585662906428)) (node (node (lf 96216999387271) (lf 1876088) (lf 96216999387271) (lf 96216999387271)) (lf 11142112669538808283150) (lf 6241853525) (lf 3277113)) (node (lf 118209782145159) (lf 9002857885867424759956) (lf 778327) (lf 3506539)) (node (lf 1318945) (lf 103916399599773) (lf 130307900137643) (lf 102264782405656))) (node (node (node (lf 110510650499207) (lf 12214452278) (lf 110510650499207) (lf 110510650499207)) (lf 58827026571307) (lf 15906480331) (lf 3383707)) (node (lf 7674638256168252850312) (lf 97318524526737) (lf 12617996333166656897094) (lf 3260741)) (node (lf 6789122479188201341064) (lf 101167352037526) (lf 106993846205060452603936802) (lf 3309941)) (node (lf 352291) (lf 1515681) (lf 130307430383788) (lf 102265050841116))) (node (node (node (lf 5033517067) (lf 133053390143546) (lf 5033517067) (lf 5033517067)) (lf 129204361715851) (lf 1712209) (lf 3195173)) (node (lf 12013723795) (lf 92487031319405306755432466) (lf 5973401625) (lf 3162451)) (node (lf 10537361547) (lf 12416524441) (lf 1892455) (lf 3539325)) (node (lf 1876141) (lf 56630151028807) (lf 133605898215603) (lf 548894))) (node (node (node (lf 112710479126669) (lf 983118) (lf 112710479126669) (lf 112710479126669)) (lf 11611234445) (lf 63227623530515) (lf 3440943)) (node (lf 30238650343447) (lf 3825639475) (lf 14161633435) (lf 3539297)) (node (lf 121508719730837) (lf 103366643761306) (lf 7047274537) (lf 9664225296)) (node (lf 127005338443943) (lf 7047028807) (lf 134706416615636) (lf 1335363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a445cc52108a9 0xf141e585609177 0x6f40e18562917b 0x230620683d8917f) (w 0x1c1a461c08b0535 0x1d8c32848c58ec6 0x19fe3a4867e8ca3 0x15ec463c4ef0f55)) (q (w 0x231e46388a89193 0x1caa465c7490e8d 0x13e2466c7470e92 0x15142b648cf881a) (w 0x234e27a83d891a3 0x1bda33ec7630cf9 0x14e446ac7470e92 0x182a46cc60f11af))) (q (q (w 0x194437948db8af6 0x189246fc19b11bb 0x1d0a470c63f0ec2 0x1d8c37948e38ec6) (w 0x239e3b1876091cb 0x14e4474c6250de6 0x23b6462874291d7 0x23be2bd88db0ac2)) (q (w 0x1e22352c7630d49 0x11cc3b948f188e6 0x23d631c870c91e7 0x239c3a148f78ace) (w 0x1a4a47cc62511cf 0x8ac2c6469391c6 0x23f621d88c091f7 0x1d8447fc7630e4d)))) (q (q (q (w 0x44c178833c9203 0x241631e865a9207 0x16ec35e87410e45 0x1bf432245bb879a) (w 0x1c8e12e82ac8c8b 0xcf2483c1ef0531 0x19f4393490985de 0x2436177837a9217)) (q (w 0x1db2487c76b0c49 0x196e32d86250c7a 0x2446340872f0cad 0x244e3ec825d0fb9) (w 0x14e248ac0f90679 0x134248bc473035e 0x91414d49198232 0x24763ec87dd1237))) (q (q (w 0x4248fc2090ae9 0x1a32490c1c905e6 0x12c42f0468d8e9e 0x180a491c489099a) (w 0xe1c30e4925862e 0x16142e449278bee 0x103426849298566 0x23fc383492b880a)) (q (w 0x15ec2b285c70e0f 0x1b42d3492d8b5e 0x662498c2a9125f 0xc2c17a49339222) (w 0x24de103856e926b 0x1bd249cc39b10c5 0x4249dc7550eae 0x18fc3a9493d900e))))) (q (q (q (q (w 0x250637e86fa927f 0x1b6a4a1c72f0db1 0x251634186db8dfa 0x14da4a3c6370d29) (w 0xe9c3ee494991ba 0x56c0af80109297 0x1a9e3ab86a6929b 0x253e0b087fd1299)) (q (w 0x424a8c8210021 0x18d436147fd8ffa 0x18924a9c667079a 0x13cc46947678ece) (w 0x255624784c891a7 0x1d4a4abc6390d01 0x147c41549598cfa 0x1f84293887292b7))) (q (q (w 0x2034008495d8a42 0x257e166836c901b 0x1ba24b0c63b0d31 0x259632a89638e92) (w 0x1d8c37349678986 0x25ae4a3865492d3 0x25b632c89610665 0x1da23fcc7f90021)) (q (w 0x1a0631286810e5e 0x18f4342496f853a 0x130c4b186d68d0b 0x944154497188b6) (w 0x25d626e87ee92e7 0x25de42084dd1099 0x1d524bcc9690de5 0x18ec32c497b8eae)))) (q (q (q (w 0x1a743a8865e8cb3 0x1bec29b497d839e 0xaf40f1463b8c76 0x25fe45188211072) (w 0x25fe4bf82c11071 0x201e442880703c5 0x78a4c0c6b90799 0x1f62410c8a31042)) (q (w 0x1f6a4c1c823075e 0x260c4c2c3b1075a 0x73c31a86669307 0x199e07085028c6b) (w 0x261e2ab855d0bc5 0x26261be806f06f5 0x262e14e867d0de5 0xd024c6c4910999))) (q (q (w 0x169a4c7c1c50392 0x38c008499184ba 0x26562a285a49327 0x1bcc4cbc7630da5) (w 0x195a4cdc45b1333 0x23d4375499d9286 0x1a524cfc4c30aca 0x5fc07b467f8cfe)) (q (w 0x66a18cc319096e 0xeac412469592ce 0xea43ee49678fb2 0x1b5a4d0c9670762) (w 0x14a43ec49a38e92 0x81c2ba49a59052 0x26a610382ac934f 0x1fa44d5c57b0ac9)))))) (q (q (q (q (q (w 0x26b438385cc935b 0x424d6c7e90af6 0x263c00849af8fea 0x200e4018010931f) (w 0x1fb44d8c53d0fd5 0x26d618780f69367 0x1fba4dbc51b0309 0x15742f049ad935a)) (q (w 0x96c15449b98aae 0x13cc24584cc9377 0x83e0e2820e8917 0x66a3b5c6fd0ed5) (w 0xb841bd49bd8cb6 0xbb419e49bf872e 0x18e439649c18226 0x1c42d3854a8e5b))) (q (q (w 0x20ac26e88369387 0x9f414485a6938b 0x156c22285be938f 0x272e3b187169393) (w 0x27361c6824506dd 0x273e0eb81dd06c1 0x274620d847b0a11 0x1ce24e9c90b0b91)) (q (w 0x1ac05b49d58e92 0x23fc38b49d780ca 0x27663b1873491ff 0x276e29185210fc1) (w 0x23fe2e388ff0b2d 0x1d4a265c4870995 0x276439349dd9396 0x1cd649f873493bf)))) (q (q (q (w 0x1d6249fc7430c21 0x18de3a3861f0c6e 0x1d1e185831306f9 0xa7a4f0c97b0e89) (w 0x1d3c313467f8cfe 0x73c001865d13c7 0x279e277860e93cb 0x1cda4f4c5eb0fdd)) (q (w 0x27643a147378eae 0x91414f49eb8bae 0x27be1c1861c93db 0x1324f8c4b301ed) (w 0x27a43f849f3882a 0x18a4313800293d3 0x18fc38b85968c4f 0x18fe4bd87288c53))) (q (q (w 0x184238bc5eb0bb1 0x9a2349c3310d26 0x91441b472984f6 0xd243ca49f590c2) (w 0x18f631e86aa93ef 0x159a355c34913cd 0x155c2a449e783de 0x1a943a945498396)) (q (w 0x27ee28a861a93f3 0x16aa31cc6390d2d 0x173234bc06b00da 0x1d3c32e49fd88e6) (w 0x140a4ffc1cf0dbe 0x1cbc38e4a0182c6 0x9f414182a88e3b 0x18e631c870c9407))))) (q (q (q (q (w 0x1c62386c2d706d9 0xb2405b47198eae 0x1ce43a4871a940b 0x281e31e836a8e73) (w 0xcb2485c90b0535 0x1d3c36f4a0983de 0x1b363a786cc8dbf 0x172a505c5eb1101)) (q (w 0x102411c4a0d855e 0x16bc3104a0f8816 0x284e4b487269423 0x172a50ac48f0a11) (w 0x1d243854a178b5e 0x274e4e9829c9433 0x286e018803509a5 0x1b4a50ec4af07b1))) (q (q (w 0x10541ec48e391c6 0x1c42154a1f8962 0x288e16683409443 0x83a512c8ed0ac5) (w 0x289e1a0833d044e 0x1ae23ccc7990021 0x278e1e6800313c6 0x28a616782d513c9)) (q (w 0x60a515c31b0c05 0x42516c0790746 0xbbc1a041d183a2 0x28c61778380945f) (w 0x73a519c39906fd 0x155c2a3495392a6 0x28d623985388a8f 0x133251bc6fd0e61)))) (q (q (q (w 0x234c48c4a39891e 0x28f625a85e09477 0x133251fc48d0a06 0x140a520c4d3080e) (w 0x65a521c509087a 0x179a522c5270202 0x15ac2a44a4785de 0x292e171833c9493)) (q (w 0x239e31288e70c1d 0x23a429a4a4d8bd6 0x140c5108500949f 0xcbc4b5819a9443) (w 0x294e2d7859494a3 0x2956014840b009d 0x25e429c4a578466 0xc6c1bd4a598986))) (q (q (w 0x237429c4a5b8622 0x234235819914bb 0xeac0a8819694bf 0x235e46b861094c3) (w 0x13a531c57b09de 0x299606080bd0046 0x178a51bca370df5 0x11c42e34a6785de)) (q (w 0x11a4414457d8afa 0x29ae21485aa94d3 0x29b629c899908a9 0xcba4b0c9610dd9) (w 0x29740cb496b92d6 0x29be23485c694bb 0x14e2538c2611461 0x13bc29a4a7388ca))))))) (q (q (q (q (q (q (w 0x29de0d3879a94eb 0x130c312876b0dd9 0x29e63b286248ed7 0xcfa53dc515149d) (w 0x1d9253ec20106b6 0x18943aac7550eae 0xf323b2c61b0eaf 0xec09f46c38d86)) (q (w 0x2a063a9861c94ff 0x2a0e2b680350add 0x15142df81d70b1a 0x23942994a8587aa) (w 0x1c1c2b047618ec2 0x15ec23487078b8e 0x1bb637e86ec91cb 0x1dae08783af0ed5))) (q (q (w 0xdc4543c63d0ed9 0xfdc2644a898c4a 0xdb44fc86209517 0x59441289a1071a) (w 0x52c16680e30022 0x17943fa894d0f76 0x140428584b51072 0x140a4a6c5ad0a12)) (q (w 0x179c25a84291326 0x25342ce87f50bc2 0x236c46685c6929b 0x1a6a546c8310af6) (w 0xcbc3b6869b8d6e 0xcc2664a8f8c4a 0x1d5430e4a918992 0x1d7431047558c4a)))) (q (q (q (w 0x2a4e29a86fb0dfa 0x16b441483e511c9 0x20ac29d8831106e 0x12bc25a8a910bc2) (w 0x2a3254ac94d0a02 0x17a441b89c508d2 0x20a42588a910b5a 0x253454a859d0bc2)) (q (w 0x171c51b85328b3b 0x2a3634d8332929b 0x28fc28080711325 0x2a142f085e7096a) (w 0x20bc3fa859d0a8a 0x264e5488a8a8b3b 0x67c15780bd0ef1 0x83a054c0870152))) (q (q (w 0x2a1619d833d0062 0x26841d782ef1045 0x112421f85009517 0x1676417859d07b2) (w 0xf942e38a13097d 0x2a422d4a1388d2 0x1c9c36b85390b96 0x1ba43b187490de6)) (q (w 0x11a428f84bf0dce 0x1b5e08781968153 0x27142bd8a131051 0x123c415851f106e) (w 0x20c42ce847b0b5a 0x1ba648086248dcf 0xf34380874f0d71 0x24062bd85608d73))))) (q (q (q (q (w 0xf32509c3570675 0x18fc30d46bd8d7a 0xd41fa4a958b8e 0x15e454bc56d0ade) (w 0x15b447d85769533 0x1134054882891f7 0x20ac4e283d9088a 0x11ec2d6848f091a)) (q (w 0x151447d83db0b3a 0x1f62054c82f0dce 0x4408a859d94ee 0x106c2d346e78fea) (w 0x25e42994a778476 0x1b041e649798986 0x158437883df0d83 0x17840e7853b0cca))) (q (q (w 0x17a42fa85f7043a 0x1cc446d86110b9a 0x1bec37e874d0e1e 0x15ec4a685330b6e) (w 0x108c28046fb88d2 0x135437d850b1537 0x209c41489a51326 0x10b4418882d0fe6)) (q (w 0x2a7641b882f07b2 0x17842f383110c05 0x256c4e286fa953f 0x108c280850b1052) (w 0x20b43f98827153a 0x20bc1ec842d1062 0x16ea4adc839106e 0x235430545bb84ea)))) (q (q (q (w 0x2a863098532953b 0x14da3b0c7610c49 0x234551c4591332 0x2a9e4cd8538954b) (w 0x1422554c4af0a01 0x2a1c3124aab82ca 0x1da63b48624950f 0xcba36cc6d90e5e)) (q (w 0x238c46d472f821e 0x16d44a648e39176 0x2a2e54587d8955b 0xdb2557c3a71049) (w 0x24044184ab1950e 0x1bec2348aac9567 0x184c47746fb8af6 0x20a41f286fb11ca))) (q (q (w 0x20c441687f3104e 0x20ac4e285e10a76 0x238a37dc839106e 0x106c41483e5138a) (w 0x1bec2f484b50a02 0x20ac418883712b6 0x22ec4d1870a8df7 0x69c52e470b9566)) (q (w 0x134c07c87d91516 0x106c0a5870b07b6 0x234c28085030f36 0x264c23484d5095e) (w 0x20dc1ea882f1052 0x14ec2f2895b0df6 0x12c44c9470b8bc2 0x256c37d870b11c7)))))) (q (q (q (q (q (w 0xe6c1be46fb934a 0x23961f288ba8e17 0x2a5c4e285790c15 0x37c00848ef906e) (w 0x1d0c47784cd1522 0x20a445d86d30ec6 0x23ec1ed841b0fea 0x17a42588073105e)) (q (w 0x168c4ca85e70bc2 0x1b4e37d80a90a8a 0x1b4c3b1c42307b1 0x1bec2a285a3105e) (w 0x7942b140a98152 0x1bee04681988da7 0x151a3fac0d91369 0x72417c45478396))) (q (q (w 0x8360e2820c85f3 0x17fa109c1c50425 0x72c2a545ff8aba 0xbde0e482f68a97) (w 0x992131c1c704c5 0x71c1344265838e 0x99e0e3826684d3 0xbea108c1c50421)) (q (w 0x157430042fb8392 0xbd60e482f48c03 0x180a477c55d1249 0x15642c546038aba) (w 0x16362ac858c8b17 0x24d22dfc55b0b7d 0x157450f49258392 0x1ca60e38728926b)))) (q (q (q (w 0x92a4adc4b51455 0x15542fd424b837e 0xfae1e283ea8bf7 0x932210c3c70841) (w 0x15442c3424d837e 0x17e62aa85f88b0f 0xb7216fc1c105bd 0x6f40fa42dd8382)) (q (w 0x12161e4848483eb 0x922241c3c90905 0x6f40fc4249837e 0x7de0de81f683f3) (w 0x15021f4c3c507d1 0x70c29f45418386 0x150e0e185428a7f 0x29f2245c1150915))) (q (q (w 0xebc36b4995822e 0x24764d0891c8daf 0x29424d1c1cb1385 0x147c52c49b5875e) (w 0x287e2908a6c9387 0x25e2515c52914bd 0x18c400149798a3e 0x18ce31980028c63)) (q (w 0xa315c62b0005 0x18bc001462d8c5a 0x18be32e81ce8007 0x73a32ec65f039d) (w 0x198c0e7465f8cc2 0x73e33281ce8cc3 0xc22111c6710445 0x1acc1d943098d22))))) (q (q (q (q (w 0x198e35d83cc8767 0x18921e6c6bf0799 0x1d2411146258eda 0xc263a483088447) (w 0x191a327c6fd0c9d 0x1d3c38046478d6e 0x19c63a786c48ccb 0x19ca334c74f0cd1)) (q (w 0x1d4433a46738e9e 0x18ae3a8862a8ceb 0x198a32ec7510cb9 0x1d0431646638ea2) (w 0x197e3a0865e8c5b 0xa348c7410d79 0x1c9433040038e4a 0xf3639283cc8cc3))) (q (q (w 0x1b8a359c6f10d91 0x1bc431846b78de2 0x1aee37886c08c63 0x19ea337c6b50cdd) (w 0x1ad4351467b8d6a 0x18ce35a86328d47 0x420e2c1c50021 0x72c00841d583aa)) (q (w 0x6ee0dd80108397 0x420e3c1c70021 0x74c00841c98392 0x1ad63ff801083a7) (w 0x4235ec80b0021 0x204400846bf8fae 0x1b1640c80108d83 0x42364c7b90021)))) (q (q (q (w 0x205400846e3903a 0x463bb80108de3 0x78a004c00903c5 0x3c0f1400d801a) (w 0x78e1e58540801f 0x150a29fc3cb0a7d 0x153c0f145418796 0x14fe2a7853e83c7)) (q (w 0x152a2a0c54f0a81 0x15744ad45438aae 0x1b5e29386d68a97 0x268a1d4c3a91399) (w 0x6a451546fd80de 0x1c96293876a8e03 0xbd23a0c6130b8d 0x240e447498416))) (q (q (w 0x10044a9474f801a 0x1dae03782668ea3 0x1db600380e1144d 0xe041be827d04cd) (w 0x1ee600580e50eef 0x1a3a3ebc6e90b95 0x12a451e468f8c62 0x178c25585e68fff)) (q (w 0x11744ce81988957 0x294c38e87689017 0xf744f148119066 0x23422c481587ce) (w 0x20762f48a669033 0x26ba4adc6330dc9 0x268e006800f0012 0x13023ebc5af0fad)))))))) (q (q (q (q (q (q (q (w 0x47c4d749cd88f6 0x11ec2814a27823a 0x28f62608a2b8296 0x65a528c3f309a5) (w 0x187a52cc90f0cb2 0x25ec3844a5d92f6 0x29b60cb87d894bf 0x16ac53ec2810b7d)) (q (w 0x2ab607c84d09517 0x160c2c2827312a5 0x171c2e5861d124e 0x712559c7270ea6) (w 0xb3448a4ab5805a 0x18de31b860e922b 0x26ba389c6bb0e25 0x2ade2668a9101ba))) (q (q (w 0x140c06e8071135d 0x2ae62668a910a02 0x16bc3aa4abb890e 0x16dc2da89528eab) (w 0x2afe15785cc957b 0x171a560c6e90b8d 0x11ec2664ac38b5e 0x1db6073876c958b)) (q (w 0x134a563c3db09a5 0x1b1c1f54ac9805e 0x268e41789a29597 0x15ba566c01b07d5) (w 0x2b462bc8acf83ca 0x2b323b0c4690ec1 0x198c22c84550d8e 0x1832569c4eb0a56)))) (q (q (q (w 0x2b562c285cd043a 0x175c306857b0a7d 0x2b540e783010606 0x16dc2da86bb0e06) (w 0x13ac272861b0c3e 0x2754465897b0e5a 0x1d9c53c87690ec2 0x186a56bc4690bd6)) (q (w 0x85c0e74ad98b5e 0x2b7629d85d695b7 0x115256fc53f0bad 0x2462566c459159a) (w 0x151454f491987e6 0x2b8e2fa861a95c3 0x17ea572c5450b45 0x17ee3058611060a))) (q (q (w 0x1152573c3ed0ae9 0x18ca574c4350862 0x116c22a8059002e 0x130c066848495d7) (w 0xfe41e640cd897e 0x33423d86e10152 0x20d4413882d097e 0x172c139861c8153)) (q (w 0xbfc0e785b715db 0x1aec381853f0bae 0x293456a860b0b06 0x1d9c46589d50bd6) (w 0x1da43968a7912f6 0x2bc6309860a95df 0xf6c4684af38b8e 0x163c57788350152))))) (q (q (q (q (w 0x258c3f98827105a 0xe4a054c8310ece 0x1874559830304e6 0x922559c5eb149a) (w 0x9b40e78af5924e 0x78c4088597083e 0x20cc2d785cb1566 0x1fcc413882d0152)) (q (w 0x29e44bd871911c2 0x15ec38187690e5a 0x1a4435d86770d5a 0x2bcc2bc85850b06) (w 0x20b428a85110a1a 0x1cb43b388cb104e 0x271441c84690ed2 0x120a054c8371056))) (q (q (w 0x20462eb85d501a6 0x2ada579c7030a7d 0x140c214842311a6 0x26ba57bc82f0a02) (w 0x1404282849102be 0x2bee1d0800c95f3 0xfcc57ec11909a5 0x115402c842095ff)) (q (w 0x110405c405988b6 0x1e6c0d888d31603 0x18cc26980fb0052 0x65c043809301f2) (w 0x119429786c30332 0x209c416882f08be 0x1eec28685110fe6 0x1e6a581c0130a2a)))) (q (q (q (w 0x11540d383db15fa 0x1c043bc8b030a72 0x56c3ec89af156e 0x140c20d814b00e2) (w 0x1eec285848f0a02 0x2acc2e547018a2a 0x2bbc34885af0d5a 0x182c23488db0b06)) (q (w 0x143438088350bd6 0x209c41685150a22 0x238405488370fe6 0x1d9c4658625120a) (w 0x250436d8a7912f6 0x20e43b4872d121e 0x1b9c08c859c8e03 0x1b9e08f8a508b3b))) (q (q (w 0xf644d783ed1475 0x294641784230852 0x2b4c20d891915f1 0x12ec413882d1062) (w 0x1354277879b09ca 0x12444d74ab38a16 0x108c4178af71476 0x46457c4ab78852)) (q (w 0x1641ed84d1156e 0x14ac559853d1066 0x209c41686910d9e 0x13bc3cd84eb09ca) (w 0x1eec288850b09aa 0x275436d88110a2a 0x260436f8767121e 0x209c41685110bd6)))))) (q (q (q (q (q (w 0x2ace27284eb0976 0x108402c800107d5 0x1a4456986c70d9e 0x14ac27284eb0cc6) (w 0xf6c51d8af88003 0x10b42898ae90f76 0x2bdc2488a510002 0x209c416882f0b1e)) (q (w 0x2aec277879b0976 0x628584d51062 0x2a22528c0f914d9 0x2bac16d85db0b26) (w 0x5943ec882514b2 0x13441ed83f3135e 0x11ec248814b14a2 0x2b4c20d85010a0a))) (q (q (w 0x1fcc413882d0d86 0x13ac26a84bb0a16 0x2414295852d09ca 0x1b6c3b389d50c4a) (w 0x92216dc831121e 0x176433a81cf05a6 0x1b1c359805704da 0x166423d86050b0a)) (q (w 0x171c2e58459159a 0x10b421c84311442 0x20b4000883305b6 0x14ac27584bb0fe6) (w 0x29e438c876713aa 0x1da4396890f0db6 0x142c05488370e02 0x173421c85ba8003)))) (q (q (q (w 0x163c16dc57b0b8e 0x164e41b8827105a 0x15842ddc3db09a1 0x10e421885948ceb) (w 0x17342d88ada8873 0x17bc30285630b8e 0x1aec4c086df1022 0x164c419853d0872)) (q (w 0x275438c872d0002 0x1d9c53c87691432 0x1fcc413882d1566 0x139427580a90976) (w 0x641b87010a56 0x20d22c9c48f1571 0x1c0426a85930002 0x1c52000c50b0152))) (q (q (w 0x43b040a98c6a 0x1ace49d85348b27 0x2b5c41c47018c3e 0x1fcc413882d0b1e) (w 0x1c5641a8001106e 0x20e4408c5eb15b1 0x20dc41a87151066 0x1c560008a7912f6)) (q (w 0x1eec412c15f1429 0x1f6445d81a50836 0x1334264859d07b6 0x250429b8715091e) (w 0x4234890f0db6 0x62c989c509aa 0x5122c9c11b1471 0x17a42f1459d8fea))))) (q (q (q (q (w 0x15dc204856e8e2b 0x294618d8602935f 0x1342536c0f909a5 0xc3417b4ab387e6) (w 0x2ae61c0837f156f 0x65a50fc469143d 0x5741bf49499292 0x125a569c2611577)) (q (w 0x257a56bc50501ca 0x257e28185e50296 0x1ee256cc34311cd 0x95c1bf47b981ce) (w 0x16d42e34adb8732 0x2b1257bc46315df 0x11ec2ec4ac581f2 0x106c2824af9859a))) (q (q (w 0x2c0e215850495fb 0x1c52582c2ef0675 0x145429b47158a76 0x2c2628886c2960f) (w 0x2c2e28d851907b1 0x168c2d5844914f9 0x164366898094fb 0x18ee31d890e961b)) (q (w 0x832389c7130b0d 0x2c3e2b7856d006a 0xd0419f830b05f1 0x2c4e08f8ab29623) (w 0x2c5628684d70a65 0x2c5e2b68407152d 0x230625784431181 0x140a56bcad70a01)))) (q (q (q (w 0x2c6e2488b1982b6 0xdec1bf80e305ed 0x69c08089c2963b 0x18bc3398248963f) (w 0x1d9c4ea85d49643 0x2c9602281469647 0xdea593c9d50ecd 0x179a594c2ef04ae)) (q (w 0x16bc4a64b2b892a 0x1ae40f14b2d88d2 0x45c105833e965f 0x2cce4a0871e9663) (w 0xcea59ac44307b1 0x11a45614b378416 0x2cee35c85409673 0x2a1259ec07d016d))) (q (q (w 0x19943174b3f85de 0x98a5a1c5411683 0x19743444b458502 0x2d1e03e81828d13) (w 0x2d2623981ad0a6d 0x14125a5ca370b95 0xb442eb4b4d9616 0x17ac30f4b4f8be6)) (q (w 0x235646a853496a3 0x158a5a9c6630d8d 0x66a0f5c58103d6 0x1cfc2fc4581821e) (w 0x10f450e4b558d76 0xc1c2508b5496af 0x2d560b28a708943 0x2d66249811d0999))))))) (q (q (q (q (q (q (w 0x128631084a10c35 0x2d6e24a81630a11 0x2d761e783d509ed 0xbd25afc41309ed) (w 0xbcc1c04b61861a 0x2d9635d873e96c7 0x2d9e2e38a370a71 0x2c625b4c4dd0a71)) (q (w 0x104c47d4b19892a 0x2a7429c4b6b8ada 0x1cf6376873c953b 0x11cc51a8a370b99) (w 0x2dbe2bd85cc96db 0x60a5b8c92106f9 0xb3419d4b738742 0x6000882896eb))) (q (q (w 0xdba5bbc6db0e3d 0x6d43dd4b798c7a 0x2a4e28a8a9296f7 0x2d2e2398b4b1469) (w 0x1c025bec5150e01 0xb725bfc515035a 0x17542eb847f0646 0x18bc382868d0a7e)) (q (w 0x18da16ecabd0c6a 0x2be41be43238bd6 0x2af223fc1610a06 0x20a346c5f70bea) (w 0x160c16e4af98882 0xe441c7838d0b0a 0x186c307860b11b6 0x27642f5861f1022)))) (q (q (q (w 0x232c37a897b0de6 0xbfc56f42dd8dee 0x16bc4c08abd0cca 0x187428685110b06) (w 0x187c307860b11b6 0x25ec37989d90bd6 0x2b7e37b88cb0dea 0x2e062c2834d0c21)) (q (w 0x2e0e23885830b99 0x16fa5c2c54511f5 0x7125c3c60303ba 0x151a5c4c03101c2) (w 0x2e2e12e82ab0412 0x16b42d785a71091 0x2e3e2858504971b 0x73a5c8c5e51095))) (q (q (w 0xf6c5534b938606 0x148426684d309aa 0x2e5e12e8380972b 0x16aa5ccc06f038d) (w 0xb141554b9b8a8a 0x160c2c28abc973b 0x17a42f58b90973f 0x2e8604c883e9723)) (q (w 0x2e8e0a981550c65 0xe025d2c3050c3d 0x1fe25d3c37f061a 0x2ea6422800f001a) (w 0x7525d5c16106fd 0x245d44bad82b6 0x12c425385e0975f 0x2ece04f82aa9763))))) (q (q (q (q (w 0x2ec25dac25f00e9 0x17ac3054bb78a8a 0xaac39482ac9773 0x1a5608086948e53) (w 0x140a5ddc1ff0add 0xba41bd4bbd894e 0x2f064cc8458977f 0x2eba2fdcb650bf5)) (q (w 0x69c3ed4b65908a 0x2f0e179837c975f 0x2f161d183a116c9 0x23b630888ed0ac9) (w 0x2f1e0c480d70319 0x30411b841714c9 0x2f2e234883e9793 0x2a2e57285451515))) (q (q (w 0x2edc58b841307b1 0x24845954b178a8a 0x181430d4b2b8ff2 0x2f3e0ff82a6979b) (w 0x2f461cc839716c9 0x2f4e1bf80e306f5 0xdec1c18ad515bd 0x212c2f585d7059a)) (q (w 0x1fdc41e853b0a8a 0x232c37989d91086 0x2b7e4a087310dee 0x188c41f88190fb5) (w 0x1ef240cc9970836 0x1bcc29b851502c2 0xa9a40cc6231032 0xad441182a9005a)))) (q (q (q (w 0xd7c5b24bd5855e 0x6b43da4bd786ba 0x2f6e1c687b497b3 0x277650889dd0b2d) (w 0xe341d489f91421 0x2f7616b85d693f3 0x7225efc5ad0b95 0xa6a5f0c0df0056)) (q (w 0x9144854be38d0a 0x12bc281490b942e 0xce41c04be587b2 0x2fa606f81c897cf) (w 0x142428284a91669 0x2fae0eb8268966b 0x179c2f0831105e9 0x2fbe2d9861c97db))) (q (q (w 0x13345f8c40707ed 0x2fd62488bf389a6 0x179a5fbc48f0bcd 0x2fe624785e10622) (w 0x123c5fc82f50bcd 0x2ff612d8ab897f7 0xcfa5f2ca4317c9 0x7141564bff840e)) (q (w 0x8ac1064c01838e 0x16fa601c56d0aee 0x2d142d14c058892 0xfb41ec4b458b56) (w 0x89c17c833c980f 0x3026588820f03b2 0x18ba605c2b50ef9 0x2d4c1f44c0d8ce6)))))) (q (q (q (q (q (w 0x1cdc2ec4b53878a 0x30463428298981f 0x2792609c2d70659 0x13421e5c3cb0a9e) (w 0x14fa4f2c4130812 0x1c643844c1583de 0x306630a836a982f 0x27462cd89d10bb5)) (q (w 0x134c266802f17e1 0x141422485a897e3 0xa242df45a98846 0x16ee26a85ba9837) (w 0x3076016802f0aed 0x2f9260fc5eb0c19 0x2f9626984cd07da 0x162a610c3ed09a1))) (q (q (w 0xcc2bb4c2393ca 0x125c2548504984b 0x278430e4c279556 0x30a6254849693c3) (w 0xa62615c0e10bc9 0xe1c1b54c2d83ca 0x288a617c3a7059e 0xa340064a2383ca)) (q (w 0x30ce2d7861c9863 0x7e261ac30d05f1 0x175a61bc62b0cd6 0x10fc2d54c398a7a) (w 0x2643b9443f8b4a 0x22c3c04c3b811e 0x261dcc3b0fc2 0xf9422d49a5934a)))) (q (q (q (w 0x30fe2348780987b 0x2d9a620c46d0b99 0x2644de4b6788d2 0x11a45e085389887) (w 0x311608784c09783 0x2623c0990fc5 0x5443e14a099412 0x14d2624c8530fc2)) (q (w 0x43c4da4c4b8a2a 0x313624785e0936b 0x30ea627c46908b1 0x306c1bf4c518176) (w 0x189260dc43f0b4a 0x97c1564a07940e 0x924318867898a7 0x3156162878c8493))) (q (q (w 0x226c00680090d89 0xb0415e800898af 0xb0415e874e98b3 0x3400487fc98b7) (w 0x252c3ed4c5d90b2 0x2abe1d68aae9297 0x240e381c5054d 0x1f9c0064c5f801a)) (q (w 0x318e3f3800898c3 0x31866318c610d7d 0x3a631cb65075e 0x2d941d78c630fce) (w 0xa9c0348ab498c7 0xeac41d4c658552 0x3c62e4c67875e 0x319e633894a98d3))))) (q (q (q (q (w 0x317a635cbd318c9 0x31ac1bf4c5f801e 0x317c637c24f18db 0x31bc5eb4c718fce) (w 0x260c6338c71075e 0xd741af83bd076a 0x13343f14c7386b2 0x319263ac4d509ba)) (q (w 0x5843da4c7782c6 0x1f9c0078c6098f3 0x31ee0b1838098c3 0x27a44f5c9eb0c19) (w 0xb3417787ed1366 0x27843064c7d8fde 0x27a42f187ec98ff 0xdec1c18c7f0bd2))) (q (q (w 0x1fac3f885af18fa 0x1c1a63ec7ef0af6 0x15ec63f470787ca 0x12ac4774c818b5e) (w 0x23543074c838bc6 0x32164d783f491ab 0x15ba643c5450aed 0xc4c1bd4c898a8a)) (q (w 0x8b411382a69917 0x32360218140845b 0x280e1278a0306fd 0x2d9442382350ae1) (w 0x93c15183e50a86 0x12441c0884104ba 0x106c2848b5b01ce 0x188c22d845907b6)))) (q (q (q (w 0x322a151c747010e 0x1b9c5f845718616 0x28d461f853897e3 0x6ac3df4c8b8c46) (w 0x13bc3c94c8f8f3e 0x11ac5534c918fa2 0x11cc5314aa78c46 0x2d9264ac1af1927)) (q (w 0x216262ecc5d074e 0xe9e0078b65074e 0x18d464bc70503c5 0x326e2498bf29933) (w 0x32762848a430855 0x27464e589d913a1 0x11ec2cd87390bb5 0x142c28285030836))) (q (q (w 0x14f44e886f30a6e 0x8141a047398c46 0x282e505887c93a3 0x1e3264fc5eb1159) (w 0x2352650c7910bd6 0xeb44154ca38c46 0x23c4b84ca59082 0x25c631183e508da)) (q (w 0x211a653c3e5107d 0x111c0424ca98a7a 0x2852655c0b7017e 0x27c409f4cad80da) (w 0x7f4155802b028e 0xe5c5e88caf8082 0x32c64c180070786 0x169442384e515bd))))))))) (q (q (q (q (q (q (q (q (w 0x15ec5cf85ad04ba 0x285c2e685cb1092 0x11cc29b86f90e5a 0x31643bd8adf85fa) (w 0x145465882af058a 0x31cc426884f034a 0x210c3de879d0fb6 0x188c422883d0fee)) (q (w 0xbc1564cb19306 0x244c3f48209123e 0x17343f585790af6 0x14dc37c872d142e) (w 0x1fc428a81ad08e6 0xabc16287730fde 0x3182659c28f06c6 0xf0c1cc8397195e))) (q (q (w 0x1ed43ca8c731966 0x188c0038cb1075e 0x15e42b74caf9306 0x26cc4f487e90c16) (w 0x36c54f8c750fda 0x14ec3f787e701da 0x1dcc0d6853481db 0x4fc0a1804509aa)) (q (w 0x1454639862301da 0x38428440ed8fe2 0x16642cb841b01da 0x1d644e589411196) (w 0x16bc50887530eba 0x96c0e383770fd6 0xd8c153823b1226 0x1fc428a8383051e)))) (q (q (q (w 0x1d4c4d9862881db 0x151c2d78a110bce 0xe045cb823b0fd6 0x1fa406e80e101be) (w 0x1b450a8bfc98eb 0x49412d82a918ca 0x1fc428a8c7503a2 0x26cc2d789dc98eb)) (q (w 0x2e5c2f2823b0fd6 0x180c06b80db0702 0x4fc25980f70fea 0x8a43f48c75028e) (w 0x318428a80ed03fe 0xe0c1cc83970fe2 0x31cc3da89830786 0x151416e87ec81db))) (q (q (w 0x1fa427289130b4a 0x15ec5cf87eb0b5a 0x1cb42e68a170b96 0x6b423985370df2) (w 0xbf43f787f10a2a 0xb1415e877318c2 0x1e5407682af0582 0x1f543ef87e50f6a)) (q (w 0x260c147862306c6 0x2b7c5d440ed995e 0xb0416282bd0ef6 0x1fdc41e8623055e) (w 0x35c09f49dd9086 0x15240e88b6301ba 0x16b45c685a500da 0x1cb4537883e81af))))) (q (q (q (q (w 0x15ec06b86210eb6 0xa9c5e78229108e 0x213c426825d0552 0xf0c5e883831306) (w 0x25045e5853681af 0x35c4248a110eba 0x14544ee83c30706 0x31cc426884f034a)) (q (w 0x3b41d787bd0f3a 0x35e65789830c46 0x3b63ce83af0f29 0x27763fc83af0d7d) (w 0x20a56fc16101ad 0x2ff40c181870896 0xb1417382e915be 0xaf41608c6301e2))) (q (q (w 0x260c639839b0786 0xdf2076c0d701da 0x35c1cd80ed15be 0x3b612e85aa81af) (w 0x188c6278b770b31 0x1424073837c95bf 0x2b7c20d8b7782c6 0x8ec3f887eb0b5e)) (q (w 0x58c1514adf97a6 0x13bc29c86f3132e 0x2b7c1d781a7109a 0xf0c06b862308d2) (w 0x21c4c18bd304ba 0x2b7e1d7883e8547 0xa8e1518b8d8fc2 0x89c63181630e8d)))) (q (q (q (w 0xf0c4e782a30556 0xa8e06b81271306 0x17a449084950bc9 0x25ec5a8861f1096) (w 0x188c27785350dea 0x6841c1800b000e 0x1ef4427851501ae 0x2134151839b075e)) (q (w 0x2e7c30841a1875e 0x17dc4bd88cb0c42 0x328c37a86f70bea 0x145427781ab0a6a) (w 0x1fbc3f887b50692 0x1f6c3ea87df0fca 0xa8c1c1839b0342 0x1faa0d0c0d70c46))) (q (q (w 0x58c1be42a38b5e 0x318c17383971753 0x260c0d082bd0582 0x264440c837e8343) (w 0x16b42d7884904ba 0x69c27784731696 0xb14426884f0ef6 0x260c31183c3055e)) (q (w 0xef45e8c3af01ae 0x13f45c84c75872e 0x322a5c8c50b1946 0x165c04f871f1282) (w 0x322e11d853b1716 0x14544ec847f0f79 0x17ac3078ca30e86 0x2e4464585e31096)))))) (q (q (q (q (q (w 0x69c27788490b5e 0x31ac42789dd04ba 0x213463a837d1312 0x2f441a1830b062e) (w 0x68406b8983072e 0x298c4234b91875e 0x2b7c01784690aea 0x69c155825b038e)) (q (w 0x21341138235045a 0xebc093862306c2 0x68406b89830686 0x1b455a4adf9722) (w 0x9744c882a9054e 0x188450885ad1092 0x145429a86f512f6 0x21343de81a709de))) (q (q (w 0x2b7c1e183830736 0x68406b89830c46 0x2ad61d7884f075e 0x2ad415e82c118c5) (w 0x2d2a55ac9831722 0x48256fc4ef035e 0x1a325c8c4cd1522 0x232c5c1860f1702)) (q (w 0x245c37c86f70e5a 0x1fbc1a484ef15be 0xabc16287730fe2 0x1f6c06b89830c46) (w 0x2ad43f287df0faa 0x307410482aa97a3 0x6bc6498c8b0fd2 0x9743f584ef0c46)))) (q (q (q (w 0x158c60b859698d7 0x178c3f489b30af6 0xaac5c581e50412 0x16bc6358773013e) (w 0x8ec12e81c70fd6 0xc2c18b85711312 0x1fc43f783970786 0x305e0fe8bb29717)) (q (w 0x93c12d81c718c2 0x27c04e81c498eb 0x31d663a82a9054e 0x8b412d8c6b038d) (w 0x18841c183c318e2 0xadc0e786bb0a22 0x17dc2c18b9f15be 0x183c5c086110bea))) (q (q (w 0x1bd437b897b1196 0x2e2c63a8773122e 0x1fbc3f8834909de 0x68406b89830c46) (w 0x1f943ef87d50fb6 0x11d206bcbd1156a 0xaaa0d0c445081e 0x31c255ac02b0062)) (q (w 0xa2414281d703ba 0xe041418c7695bf 0x1d42141c2ef06f6 0x9cc10e8303086a) (w 0x172430e861b0b8e 0x2e2e0af85048ea3 0x1cc2d14bd18852 0x158c3f44c6b8b4a))))) (q (q (q (q (w 0x11dc1e7847898eb 0x11e6037837c88ef 0x322e1c18a110fe1 0x2ccc649c4690a6d) (w 0x1ac1344b3394a6 0x15ec2e442698556 0x32c60238140995f 0x1c642cb4cb3836e)) (q (w 0x5842814cb594f2 0x2b062d78ac0996f 0x8d465cc4130b19 0x32f612285969977) (w 0x32fe209840711a1 0x26bc5f2cbe507e9 0x1f9c630826303fe 0x2f92660c0730a8a))) (q (q (w 0x75c1298b0f0812 0xbc407180df1982 0x1f9c00380e705d6 0x8d419f42eb8a8a) (w 0xdac0c58bda9983 0x29e454486a70296 0x9fc13e82531342 0xbd43f88cc118c2)) (q (w 0x12342f085fd0972 0x257421183d90ffe 0xfc401a8033152e 0x1f7417586bf07e6) (w 0x1cc11d85450fce 0x28fc1ec42eb859a 0x15143f38bdb8846 0xbac490837907e2)))) (q (q (q (w 0x124c35f42eb80e6 0x125435f4cc187e6 0x179c255876307e2 0x15143f3807305d6) (w 0x125421486be85d7 0x25164a2829c8ec7 0xf441f88763153d 0x2f92661c5450fce)) (q (w 0x2f9600380e301be 0x16fc54b81d70b19 0x12345f286bf07e6 0xf6425585a50852) (w 0x1f9c175843f1986 0xf5454542eb8a8a 0x15143f38cc1153e 0xf542df4be585d6))) (q (q (w 0x136427086909983 0x25a402c84bf0d9e 0x11b42e38727132e 0x8c423d80bb0ee6) (w 0x1134222858d153e 0xa466083d9085a 0x2a5c1fa8579183a 0x1f7c3f387e312ba)) (q (w 0x1f841ed858f0fca 0x2b9414085ad0fde 0x1662a282eb0b56 0x16450a806f17c9) (w 0x1662a282eb0b56 0xa6461d82af0175 0x1f644d08681053e 0x1a5c12f826100ca))))))) (q (q (q (q (q (q (w 0x101417585ab0476 0x7941f6895d0816 0xbae2a28059135e 0xbac35f8495153d) (w 0x1f9c02c83d107e2 0xf3c54540598a8a 0x8ac03982eb8b1a 0x16446885450aee)) (q (w 0x1afc1048262888b 0x17842f180e705d2 0x8ac2cf82ea89b3 0x16446885450aee) (w 0x98c27f837c85d7 0x2a7c18d82eb15ca 0x136418887e70bfa 0x1642bb844503ba))) (q (q (w 0x8243b144ff8a8a 0x13642fe8a9f09fe 0x15142bb87e703ba 0xbac572844500b2) (w 0x13663a486be85d7 0x12ac30144ff81ce 0x111427f859f8bc6 0x8ac1758c6104ae)) (q (w 0x16446885450aee 0x1c1788c0289ff 0x179a26cc57709b2 0x94c12b84d909fe) (w 0x8ac22282eb18c2 0x16446885450aee 0x81c56f82f485d7 0xad44e9444583ba)))) (q (q (q (w 0x1a5c05d87731876 0x23442bc84d91342 0x16b402c857703ca 0x1f642a282eb0b4a) (w 0xd141a38c0c89b3 0xa741968057049a 0x1ccc342869b0532 0x2ec3b982b50b92)) (q (w 0x1f6c4c18c03183a 0x1f6426c836305de 0x180c2f182cd088a 0x16341e8840f082e) (w 0x163c3f287d50fde 0x15dc11581e50af2 0x7742d6805911a2 0x16fc145828504d6))) (q (q (w 0x151417585a5087e 0x2a7c1e88b84888b 0x151402c87e701ce 0x12ac5c34059888a) (w 0x169421f80590bc6 0x2fa202cc54505d6 0xaac19f833b013e 0x14f447b876885d7)) (q (w 0x12ae6398142888b 0x136643084e30f3d 0x319a27fc40f0b19 0x137c3d845fd86c6) (w 0x13bc3d2474989ba 0x23de27787948ec7 0x22324aec0e705f1 0x171a4e9c7490ec6))))) (q (q (q (q (w 0x1cd430e4be58e4e 0x330627787ee981b 0x132626484091325 0x264e39d88f50ac5) (w 0xa9a52fca5f0ac5 0x37c17c4cc380d6 0x1e52662c33f0676 0x33261d58cc79982)) (q (w 0x1dcc3da8473160d 0x2c1e0cf81b70366 0x316c665c3a30785 0x12b418787f518c2) (w 0x1c3c4a08b070956 0x81c3f4857b0aca 0x39c1ed81e503f6 0x133419e84d1067e))) (q (q (w 0x1fbc26e87e30236 0x252c4d087e70fe2 0x188c1d58cc918e6 0x332a4a5c36309aa) (w 0xc3c0268c61058e 0x50c11480350816 0xcf4268833f028e 0x1fbc26e87e30236)) (q (w 0x3182664c4d506b2 0x24c2665c3a30742 0x330c155493184be 0x116453b87ea9987) (w 0x30ec235891d0536 0x276c3ec87730fc2 0x1643f6491d9342 0x8c411582aa94ef)))) (q (q (q (w 0x151c0ff8c5e8457 0x96c5f44ccd8aae 0x140a667c37d06fe 0x17c14d4cd18a16) (w 0x1b343b4842112ae 0x23a41e38b151302 0x17342e585510b6a 0x116422d83dd0dd2)) (q (w 0x1b6623485210db2 0x15441e283dd0e25 0x334e205804c8e27 0x33562688147006a) (w 0x1b6266bc8f911b5 0x63266cc4690fae 0x19c0424cdb9616 0xb1c1648b64810b))) (q (q (w 0x3376078814896cb 0x2be266fc1a90fb5 0xd645eb4af980ce 0x1d8e26e876297af) (w 0x31123a7c00f0e9d 0x47c4e84c458a4e 0xe9e1d38c5c93a3 0x1bea37ec5570df9)) (q (w 0x147c58a46fb8a52 0x16062938580962b 0xf2a5b3c52116cd 0x26e454f43cb8386) (w 0x2c7e26f8b1e953f 0x2fc2124c1bf0491 0xf943894bf18056 0x2cb62908b2c8e27)))))) (q (q (q (q (q (w 0x2e7a55ec5531579 0x154c3464b9f8aa2 0x1a5629386948d1b 0x28605080050145) (w 0x313a051c3af0b01 0x148464945818a42 0x2f062908bc0989f 0x1d825fec00b17f9)) (q (w 0x148459947618a42 0x317628f8cd89667 0x31a2649c1a50fa5 0xac5644c6990b2) (w 0x1400381669593 0x336629e856282cf 0x7d2549c6231525 0x11ac3c841f58042))) (q (q (w 0x11ac3e14ce19102 0xd4c62f4ce38ee2 0x7941554ce586ae 0xd4c4d14ce7810e) (w 0x1c1074ce986ae 0xf944554ceb85f2 0xc3419e4ced9102 0x33c61f287e099df)) (q (w 0x2df2679c0df0d7d 0x25ec5084b7d8c46 0x268267bc6f519eb 0x1bc6324cf986c6) (w 0x267e311899e99f7 0x33f62b789af0b19 0x18443a68941122d 0x1dcc3f787950af2)))) (q (q (q (w 0x71c017809f134e 0x3394129854305e2 0x31cc1ab8cfd0aae 0x188c19f83410686) (w 0xa9c2fe894b0756 0x1fc267fc2ab1986 0x272c2cb8d018b5e 0x17a43078d038e86)) (q (w 0xeac3f7894b0bca 0x94c29d85430fd6 0xd5c1a98c6119fa 0x71c19d80e10686) (w 0x8ec67f802b17d2 0xeac15582a71986 0x2f8419d4cff8bfa 0x94c6728be1867e))) (q (q (w 0xa9c15585570a8e 0x2f841554d059986 0x32543f44be19986 0x27c3b987ef0f2a) (w 0xd0c0e383ab0c46 0x3842f34d0798e6 0x341c684c2f10682 0x330c15382ab17c2)) (q (w 0x2f862fe8cff1a0a 0x1fac2bd8d030c21 0xeac3f787e91366 0x33fc12983431296) (w 0x31845f082a70476 0x17f41d5835706a6 0xcec0158cf297c3 0x17f41d58be1067e))))) (q (q (q (q (w 0xd3a5f0ccc30556 0xa32679c65d0d3a 0x332c03e87eb04a6 0x6ac3f887b50b5e) (w 0x16b448b85390ee6 0x252c31184690b8e 0x1d344a0874b0e5a 0x81c3f487ef0af6)) (q (w 0xd4c6308c730f2a 0xeac2fe8be103f6 0x15ec4a586110fc2 0x2f8410387e90fde) (w 0x1ae267fc3ab0bfa 0x28442fa854107f6 0x16d431b83230a66 0x1fc43da85150c42))) (q (q (w 0x33fc1e183831996 0x25ec4a085630aca 0x1d0c3a2874d118a 0x7944a586230c22) (w 0x15ec3f287df03f6 0x2f8410387e90fde 0x1f82191c3ab0bfa 0xc145a0463788d2)) (q (w 0x173430f8541043a 0x2314396897b0ac6 0x1bd416e85af0b6e 0x14cc4a686f30df2) (w 0x1fc43da85150c6e 0xd0c1e183831996 0x1fbc3f4857b0646 0x188c3ef87d50fca)))) (q (q (q (w 0x7ec0f2894b0756 0xc8e2fe8be1040e 0x1ae6455857b116d 0x1fc24a6c5eb16fd) (w 0x18441ef821d0d1a 0x1cb446589ab0b9a 0x1bcc37c86f7118a 0x188c29c8a9d16ce)) (q (w 0x1f7c0cf81e51296 0x1fa43f7857b0faa 0x11a42fe8be1040e 0x1522191c3ab0646) (w 0xc8c3f04b678bbe 0xf8c34643238756 0x1cc1314b7f8b8e 0x26825f0c5a50b46))) (q (q (w 0x161a191c3630646 0xb143b940a98152 0x33e419183ab08e6 0x26860198be88b0f) (w 0xcfc0f282071359 0x31841a98587055e 0xc8c67c82c1057a 0x1fa24d6c5fd0756)) (q (w 0x33fe1ed83e5134e 0x2ffc3f483e51359 0xb0415e8c6106a6 0x17f41d5832319f2) (w 0x45c0af86be935b 0x332c07881870226 0x6bc28587b50f2a 0x270c4bc819f035a)))))))) (q (q (q (q (q (q (q (w 0xb143b985fd1296 0x33e416082bd18c2 0x25e607c83ab0646 0x27643f689e90bad) (w 0x14ec39382cd05ca 0x81c2bb85cd0676 0xf9467f87e90af2 0xabc4d6897907b6)) (q (w 0xaf463083530b0e 0xeac1918cf90582 0x15ec3f749798bfa 0x15e44d387e9135b) (w 0x245c37c872d0b9a 0x252c311811b0f2a 0xb143b98587055e 0x17f41d5832319f2))) (q (q (w 0x234c0af85a899ff 0x6b43ca87b50956 0x14e448b89b3033e 0x1cc446289410ac6) (w 0x1afc4d685cd0e4e 0x79410282a10a92 0x1fa417282e3061e 0x188c5ff833d067e)) (q (w 0x1f9c2c382af1296 0x31841a982c50ee6 0xc8c67c82c1057a 0x150a0d6c5fd0756) (w 0x15bc19d8c5305ca 0x1fbc2bd87e9040e 0x1cb404385cd0af2 0x245c0d786f9154e)))) (q (q (q (w 0x33fc35f879507b6 0x6b408f811d0236 0x252c31189790fc6 0xb143b98587055e) (w 0xb0415e8c6106a6 0x17f41d5832319f2 0x16fa0d6c3ab0fc2 0x22ca171c5a5087e)) (q (w 0x3002191c8a70af6 0x3c36043ab801e 0xb0415e8c59001a 0x3400786e28957) (w 0x15da2c3c89f0012 0x177c28445a9990a 0x17ac44745fd8a86 0x974636494b9116))) (q (q (w 0x32162778ca292f3 0x33e61cc839718bd 0x33fe26183e510a5 0xdf2681c0dd06f9) (w 0x7744df876b8ed6 0xd344a94d05872e 0x342e08d833c9a0f 0x151a686c2ef1905)) (q (w 0x2c14687c59f0406 0x23042814d1185de 0x13bc28a8ca29a27 0x14f452f861c9947) (w 0xcc0914a5f8b5e 0x2cfc1128b049a2b 0x34662ab8ce49a2f 0x227c44d85eb1145))))) (q (q (q (q (w 0x25442f58c569a37 0x24006800f0dc6 0x3c0e54d1d9a36 0x347e2ab8009001a) (w 0x712690c2e10e9d 0x11b443e4d23801e 0x277c2e44d258f1a 0x277e29e857b0bae)) (q (w 0x1ab632f86ad0725 0x349e3da83af0f79 0x188c3b98cc71695 0x35c0d981b5033e) (w 0x23441f4d2998ce 0x1ccc32380ab1a57 0xebc3bd84730b96 0x9dc69381b51a52))) (q (q (w 0x67c13985b70722 0xbda13bcc6701ae 0x39c247839305fa 0x58465b86b106fa) (w 0x142c28888410d76 0x14dc26f84ed09ce 0x67c0d68623122e 0x210c41e838301ae)) (q (w 0x17cc054464788e6 0x1ce42ec881107f2 0x212c23d850b1616 0xae450a85090a0a) (w 0x166450b85c70836 0x97416688490b5e 0x5841bf837d0476 0x210c3fb80d7033e)))) (q (q (q (w 0x1ab2054c473108a 0x285c30d82b9060e 0x26422f9c1ad0b5e 0x277440c8bd517be) (w 0x1ab65698bd306fe 0x272c1c180a91305 0x1be439686f313b2 0x1e7432386f512f6)) (q (w 0x35c0da877b0366 0x1cce63382771a4e 0x97420d85991091 0x5841bf85070476) (w 0x1ce61c1850b0c32 0x17cc424825d0d59 0x404260847b0e72 0x25ec399884109be))) (q (q (w 0x1bd44b489cb0e5a 0x11cc32386f30df2 0x1fdc421877b0f3a 0x67c4c186230fb6) (w 0x6cc0da82770706 0x191e63380d71a4e 0x17cc3f5825d1755 0x1be437a872d12f6)) (q (w 0x67c4c186230a6e 0x1f943ea82770706 0x191c1d7877308e6 0x319c06b8d27036a) (w 0x3d41ea842a8be7 0x2be40c5830f01b2 0x96c12e824f0a0a 0x142c0b0837f06fa)))))) (q (q (q (q (q (w 0x349c0da81b30be6 0xe0c63380d71306 0x2132215c5150317 0x191e42585f38bd6) (w 0xebc356c9e90fd9 0x15ec30646478c8e 0x16bc4c888488e67 0x107442447398b5a)) (q (w 0x211c0e788d10d76 0x15ec2c286470bea 0x62c1c78277109a 0xf6c42187f7107a) (w 0x15e437a897b0c36 0x106c39c8a6f07fe 0x1be439689830b02 0x1bcc4cb862308b6))) (q (q (w 0x319c06b819f189e 0x1dec04684690856 0x1a2415d4647875e 0x11a453785cb043e) (w 0x16bc4bc88488d13 0x191c05382c50d12 0x260c1d787f71086 0xe3c13b8383130a)) (q (w 0x313c37c872d0316 0x10ac63380d7033e 0x175c17487ec8c8f 0x25e4166853b18b6) (w 0x9741bd8bd30b4a 0x16b42d786150fd6 0x1bcc4ec83831306 0x319c06b819f189e)))) (q (q (q (w 0x185632387e70856 0x160c599841d0d75 0x27a40f187eb0bea 0x1c144d689790fde) (w 0xabc10f81cf0c6a 0x185453785cb0c36 0x191c3ef87d50fca 0x1be437a872d12f6)) (q (w 0x67c4c18469189e 0x9dc1c18c6701ae 0x62e215818b071e 0x9de3f583af1091) (w 0x2d8a0c5c18b1719 0x7f42a489dd02c6 0x318c1538931179e 0x35c1cc8397076e))) (q (q (w 0x260c633825d0b4a 0x10ae1e08c6c876f 0x16bc13b825d076e 0x319c06b89830b5a) (w 0x319c1e080d6876f 0x188449d8c4e8c2b 0x31b41cd8d270a2a 0xedc0c580d7033e)) (q (w 0x18545c68c671306 0x191e1cd8baa8c2b 0x18ca344c48f1521 0x2e320a6c14f029a) (w 0x1d744a0814f989e 0x62c06b819f1422 0x319c30a825d04ee 0x2bf42cc47399306))))) (q (q (q (q (w 0x23463a989cb1033 0x273249dc4ef1099 0x106c42085070202 0x276439685990152) (w 0x1be415b89691396 0x24ec29c8b4b0de6 0x1dec3ce847311a2 0xe6c0da81b302c2)) (q (w 0x1ce428585151a4e 0xedc06b819f0c46 0x185412e82770476 0x2a63ed898318ce) (w 0x2c1a283c1610a09 0xebc63380d70c46 0x67c0a747398152 0x28d20a7cc6701ae))) (q (q (w 0x188c0da8773198e 0xebc63380d7033e 0x53a468c1270152 0x53e4688d270a2a) (w 0x142c28a85071a4d 0x25ec2cc8a110836 0x53c37986f51396 0x9dc11d83b70316)) (q (w 0x260c633861504ba 0x1bd428a8cf4829f 0x1e540d987391a4e 0x9dc05483af029e) (w 0x35c0c5861504ba 0xeca054cc671306 0x172c10f82b50cbe 0x53e0d684730b8e)))) (q (q (q (w 0xb1c6308d211a09 0xf0c0c5c2c50592 0xe440a78773036e 0x25ec5088383071e) (w 0xc8437c86f50e5a 0x1f9c0d687dd0152 0x163c63987e50faa 0x1f9c0c5414f8b5e)) (q (w 0x9de3118b488317 0x1143f1811b028d 0xe5c3f78c6109ba 0x62c26a83c30732) (w 0x188c29b8533033e 0x18dc63981ad0fba 0x163c0a782770ee6 0x2924268414f8152))) (q (q (w 0x1c426e85ab0fc6 0x1f7426a8adb0fde 0x80c2a443b3835a 0xede1778d2105c6) (w 0x134430ac9750fc5 0xeda39cc4d5006a 0x1ce435f82610766 0xbbc63989c10fce)) (q (w 0x2a419c81ad0fba 0x18521d9c7950fd6 0x2a41d9833f0236 0xece3ca814f18e6) (w 0x1afc13081650701 0xecc1dbc33d022e 0x1fac63980a91382 0x6b43ee8795029e))))))) (q (q (q (q (q (q (w 0x2a44e083b68767 0x1e540a787eb18e6 0x2aaa0a7c1ad0fba 0xb743f743b78852) (w 0x188c3f084690a66 0x1fb43f287d50fbe 0x1f74054814f05de 0x313a0a7c3b3035a)) (q (w 0xe7c1bf43b39336 0x18fc50b46159a42 0x1fb43b9881108e6 0xbbc15787eb0316) (w 0x26241e18ad30fde 0x1f74054839b0366 0xe0231fcc73035a 0x18fc3ca46158c2a))) (q (q (w 0xab231fc14f0f6a 0x2cb43f04739813e 0x1fa42d289ad0fd6 0x82c142827b0a92) (w 0xcf419f8d2105de 0x270435f8117132a 0xe6c0d983c31992 0x31cc0a787b50c7e)) (q (w 0x6b43ee80a90f2a 0x191c3ee414f8fce 0xb24690463f835a 0xb7429a48d1858e) (w 0x188c3f78cc71277 0x49c3f287d50fbe 0x1f7405482ef0fda 0x53c3da81ab035a)))) (q (q (q (w 0x80419d463f8c7e 0xe5c1cc800906ae 0x6b43ee80a906f6 0x18fe31f86bf0fce) (w 0x1fb42d3807114e1 0x16b42d789e90fd6 0x2a46638a9316fa 0x31d24bac1ad0fba)) (q (w 0x178c02c82930a76 0x1fb42c18b8305de 0x17a434688c50e5a 0x2df437986f905ba) (w 0x2a431184ef0a6a 0x1f643f287d50fbe 0x318410a81ab0706 0x16bc3f58399072e))) (q (q (w 0x25d24c1c1ad0fba 0x25d609381ab0706 0x1d744a08c4f0fc1 0x1ed44ba863e8ebb) (w 0x24343f64975829e 0x1fbc277853505ba 0x188c3da81ab12ea 0x1f7c0d687dd0152)) (q (w 0x25d60a787e50faa 0x25d44c2c39b1575 0x18fe0d687dd0c7e 0x25d60d68bd30fb9) (w 0xd5c19e80dd0701 0x25d41cb839918c2 0x1f74054863f05da 0x260c3f7463f835a))))) (q (q (q (q (w 0x4743f184df1526 0x31840d58357067a 0xe6c1cb83990f6a 0x1f7405482ed0706) (w 0xbb45d44975835a 0x25d40d687dd0152 0x1acc4084975829e 0x1fb2359c62309de)) (q (w 0x165c408853b1a1a 0x1bcc37a89cb12f6 0x1fbc0d687dd0152 0xfc53249838b5e) (w 0x260c299845f0182 0x95c13f86bf0fd6 0x3184277825504f6 0x188c1a983570fde))) (q (q (w 0x67c11d81270152 0x6b43ee81af0ee6 0xcec10586be807f 0x23441648261150a) (w 0xe6c01f83c30316 0x6bc0d587730f6a 0x6b43ee80a9033e 0x2cdc542403f8fce)) (q (w 0x15dc3f4418b9a42 0x27a42eb88db0a76 0xcfc3f682cd0066 0x62c1008b050676) (w 0x2a413082570d7e 0x1fbc3f381ad0fba 0x1fb429d881c9337 0x16bc35985970c36)))) (q (q (q (w 0x25ec465899b0fd6 0x1bd437b89cb13b2 0x331c29a87ef0de6 0x6b43ee80a90c46) (w 0x1ace01f823b024e 0x82c2ba8033067d 0x236c30587e90af2 0x2c14018833c903b)) (q (w 0x348419e499b85de 0x1aca4e6c0310402 0x1ace0a7863f12ea 0x95c29a89830fd5) (w 0xd5c3f78c6109de 0x25d401f86b306a6 0x2a4311863f0476 0xfe0a781ad0fba))) (q (q (w 0x1fbc27789830a69 0x53e0a786230476 0x6b43ee857118e1 0x14dc51b8a168c7f) (w 0xabc15f877308e6 0x1d7464546b38c46 0x15c463086b30c7e 0x53c11681ad0fba)) (q (w 0x2a8a0a7c03f0fd6 0x26a404387e108d2 0x169420d82830a92 0x8b46308adf1322) (w 0x188c0a7825d0ae2 0xfc0d687dd0152 0xac03686be829f 0xa0c2a48bff1352)))))) (q (q (q (w 0x97456f89910b4a 0x3182141c1ad0fba 0x9740548283137e 0x18fe01f81ad0fba) (w 0x1f841ed84730765 0xb0c04385750ee6 0xa9c15685490462 0xb8c31f81fb160a)) (q (w 0x2a4311825d0506 0x53c01f81ad0fba 0xece03486be829f 0x18342ea84990ea1) (w 0x275439387530c16 0x165c38d89cb1196 0x1f543ef89b30af6 0x1fb43f585af0fca))) (q (w 0x37c55a86be8bab 0x1fa231fc33f0676 0xd0c2a18cfd18fa 0xe641bd8335121a) (w 0x6b43ee835318c2 0xd67 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(31,783695060813733918),(44,133606435250206),(66,918845935957803149),(80,11678122127),(81,10551929453568162258958),(84,12214837311),(102,846853145309238579751365017670),(107,102816552321087),(118,1058470170803527855),(166,123615100178952994481725446),(167,71029778914629522387370014),(179,102265051635847),(197,564557181985426462793897672839),(208,15906709713),(214,516155),(221,80273610948643),(226,91819019944070),(227,94018043199622),(228,98416089710726),(229,124804368777350),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(234,99515601338502),(241,194621209362531),(245,13208413748962376736809),(250,10847005300604660940839),(251,10847144907794660253702),(252,10847144912192706764806),(262,819750800968704134),(263,1035923583082487942),(264,1035927981128999046),(265,1035927981531652230),(273,127243279689435022388150280),(277,128104850071694),(278,101716571013289),(292,163425616307353245215308726278),(293,10994736874783114616842),(294,10994736881380184383498),(305,837765199746654346),(306,1053944579064430763),(307,1053937981860438154),(308,70729023428980979902275750),(315,1585317650597388305),(321,581887435804127558174664810526),(337,128651249950750),(365,500916249595990120877827675837286534676546),(366,480499473734255568198226914068165044748317),(367,11289920815357093109778),(369,129207784276138),(373,55617340003333672558272650),(378,837769598330101906),(379,1089971177462849682),(380,1089973376486105234),(381,1089973376620322962),(388,127243722429311588778786836),(396,121508719665298),(401,133056342933609),(467,6863008549519725232191),(468,94905289007684416478355482),(469,564555066033151200969620537478),(473,698138216188919838),(475,129206710657163),(485,29922832695026112912244742),(486,14794739153262386675778),(500,12027664488512367419398),(501,12027736550504451858438),(528,1486246156249423882),(533,846779546028294305),(540,1630361895557636173),(543,129207784546474),(546,34760565381074805980643366),(571,1712272),(572,846779546229629067),(575,111833755728525175682924659),(577,1522263958689046546),(578,1522279351851835410),(581,118211795427475),(592,517249969341432039186687935647780430217282),(597,8486529193589360418918),(612,1049465171511795922),(613,972895731307823254),(620,837753099548024890),(639,15638077608),(643,120959836577949),(671,194620672491619),(672,194621209395299),(673,16242262243),(675,15705358563),(676,16242229475),(677,16443482301),(696,102816753819818),(702,202317388111945),(704,183623744045070),(707,98967590600824),(709,15638249672),(710,15638003880),(713,1094493471136735385),(718,534854176828931903333271257224),(719,133605830852786),(724,1040455773099180166),(733,118207567044679),(735,15906472108),(746,599233705786802526618783137822),(761,819723859510845494),(764,13724918087124272185396),(765,511805285337479959051515661745160391819330),(766,1053967120931905690),(767,16443654356),(768,16443654324),(769,16443408564),(778,68915671624569631903293594),(786,28991799358),(787,14351864145614343323654),(788,1860046026913366058),(789,14499438098204019736582),(790,14647012050793696149510),(791,14315123789751604543522),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,663582),(796,2941239),(797,423388947876921376),(798,3547451),(799,55617340003333672558215198),(802,3514641),(803,12550750365),(807,3514653),(808,3383583),(812,3514655),(813,19261014078),(814,14499591230488700059682),(815,14647165183078376472610),(816,14794739135668052885538),(817,14499591248083033849922),(818,3187043),(819,120956615057555),(820,3186983),(823,3350823),(824,3187015),(825,3186987),(826,108206830817305543899406434),(829,3350827),(830,3383599),(831,11474154062865580212238),(832,20334755902),(834,3547439),(836,133605160050823),(838,309521584144417456451582492706),(839,11326598117525976858630),(840,14647165200672710262850),(841,299612924825278217823925354518),(842,217903743633626957657296543758),(843,129207784038539),(845,3547447),(849,3350841),(850,3383611),(851,3416379),(853,1693419988129865753),(854,16241303582),(857,70728986567015280826376222),(858,80273610948675),(859,3318099),(860,15436054633),(861,14942313105852063088706),(862,80273610948709),(863,80273610948638),(864,1035908187906162790),(865,15052993570294320398402),(866,1089951383434608754),(868,702641815480746012),(870,3187019),(873,1612380482799722594),(875,10551929453568162258970),(876,309517049565654143682017091598),(877,3514703),(879,3187027),(881,80273610948728),(883,1040449725516931207),(884,24763940926),(886,3514711),(888,1053922586415644778),(893,86441110967250403264249873),(894,1090000867430719627),(896,37783211930971210739318816),(899,32644834516286962831851599),(901,102816283861146),(902,94904919870141509616984090),(905,297137346941367964621597106216),(906,133602609111139),(907,13651153631026661179442),(908,3416427),(910,3481963),(913,1058448728514674830),(914,396364600662482975),(916,8633913992245169733770),(918,3481969),(919,93694961032856553415655455),(921,1693419988130259000),(922,3121523),(923,3416435),(924,788223404419457159),(926,3039575),(928,13577366652532061610064),(931,102816753819802),(932,10201276503),(935,1026919683100868776),(936,4237642504136466479389822913818292476390613026),(938,4612208494814343708732),(939,25569247294),(944,50583441104958),(945,117657945710681),(946,4612208495364099768382),(947,28186492990),(948,28454928446),(949,70729097265498520043225259),(950,1035943925054292115),(955,8633918497494601515146),(972,684627416971264024),(988,1053958323832209555),(1003,4612167955269932269616),(1018,116560246309013),(1020,819735405792378934),(1022,837749804301860922),(1023,133605831188693),(1025,80273610948686),(1027,963869287847886934),(1029,1906742119637174596216205915406350),(1030,125903880405126),(1032,14020088512500852416604),(1034,16617114724944771795730637837180223498),(1036,13356433585953380851754),(1038,930986526882424623121807638558),(1040,98967590600828),(1042,1094492920508293259),(1116,1504246261309063238),(1117,183623744045126),(1118,196819561537603),(1119,196819561537571),(1120,125359158403281),(1121,91276186993368266130579473),(1122,3383655),(1123,126454038577241),(1124,1035911485299957849),(1125,3449209),(1126,3088753),(1127,119311240405144),(1128,8412557571359201697937),(1129,1026940026482163865),(1130,36574286111356581564579872),(1131,36573843389496612975214624),(1132,36574286111354382004453408),(1133,1693419988130259032),(1134,2892063),(1135,106691171848117653227094030),(1136,27716730942),(1137,9039940542243771400392),(1138,1504258906229694538),(1139,4464634535077439062072),(1140,23690199102),(1141,423386748853665824),(1142,36573843430029008950460454),(1143,16443408569),(1144,126453501706321),(1145,9664339998),(1146,3481959),(1147,83571004612638),(1148,25300811838),(1149,1040456873416392902),(1150,1026940026280878283),(1151,3984978662262573760554),(1152,1612355193965133894),(1153,1094475876802961555),(1154,3547423),(1155,91277699689437103546294314),(1156,1094477526137757846),(1157,309517351538778067464444305422),(1158,1094478076094898346),(1159,28723363902),(1160,2482463),(1161,1058439924568932382),(1162,101167351095319),(1163,1585318751786704913),(1164,1040450275608043655),(1165,91277847263391892245962766),(1166,827035228849715896124080259102),(1167,1044962120431952007),(1168,1094477525801844870),(1169,1094498968695120022),(1170,837771247731761298),(1171,14020088512500382261301),(1172,1657391190573965353),(1173,118211527385238),(1174,37783396456964789767815206),(1175,1062978716085379211),(1176,1062978716488294539),(1177,91579599102934788543299598),(1178,134704738697353),(1179,1044962122311065775),(1180,103914385932346),(1181,1393961290683434593691365431811998123836047389),(1182,963850593868234838),(1183,1855549573910167608),(1184,3514721),(1185,3481935),(1186,12359597778953730048014),(1187,3449143),(1188,232760535631260920716745457686),(1189,1089988765688963158),(1190,309521584070562934958024007697),(1191,86322065752122),(1192,80273610948732),(1193,2028448957264014187371642338213922),(1194,133605160050886),(1195,3481903),(1196,3121455),(1197,12507189738243388162054),(1198,1089987120784113843),(1199,777500098112323832210052841531),(1200,2810167),(1201,3449175),(1202,2810143),(1203,102266258841646),(1204,3383639),(1205,10588710352276196573206),(1206,10588710351726105116694),(1207,3468267135425726169102),(1208,255042247670909146304857948177),(1209,792729753295634571),(1211,117659958714422),(1212,1058449279075877039),(1213,3416445),(1214,11548112178695171801122),(1215,98967925784622),(1216,14315123807345938333762),(1218,102815746990219),(1219,16309330098),(1220,103366643826827),(1221,13023680565607273906190),(1222,118761685434515),(1223,824241204979908742),(1224,1062978718233223343),(1225,1670892643272114214),(1226,100616656593031),(1227,3383631),(1228,2892111),(1229,1094477526137757831),(1230,2744607),(1231,257522661258232982507863982102),(1232,109413420687498),(1233,810743601982406702),(1234,11677450286),(1235,1044962120432017583),(1236,1040432130981970062),(1237,1612355193964904486),(1238,7047274526),(1239,127008761258150),(1240,1053905541636317214),(1241,1089999759597133854),(1242,232759023588511171590498803726),(1243,7563885732483294199948),(1244,16309330130),(1245,842269899086741643),(1246,3468267126628559273998),(1247,102816619602090),(1248,842274297670213779),(1249,3247018814125625311254),(1250,117659421843502),(1251,129206173802669),(1252,15906513068),(1253,3383659),(1254,68915671629080378624761991),(1255,101717040799896),(1256,968374537145409671),(1257,14362542169),(1258,3449203),(1259,6494024117452704669832),(1260,3383667),(1261,95),(1263,299616552599068435315392135216),(1264,1697925786780926012),(1265,2028448957264014187361744988487686),(1266,128107534688406),(1267,13208332681418425950255),(1268,7852679198),(1269,36574286205938771480215602),(1270,91277847263391892178780174),(1271,1711471770639171692),(1272,977380085656101010),(1273,977373487780929670),(1274,837765196256469035),(1275,684613667639451678),(1276,37782879880552540019073050),(1277,1711436585663037469),(1278,202317119225873),(1279,12507342870528068485154),(1280,120960373448851),(1281,842269349196808334),(1282,6235720152578331345032),(1283,3468267142023601340458),(1284,767575416430541658444316205106),(1285,133049028091982),(1286,202322018664528),(1287,7416487435123968778406),(1288,1711436585058926652),(1289,100617260703910),(1290,133605092835482),(1291,1657393389530382384),(1292,3449191),(1293,118211594215559),(1294,1026942225639637192),(1295,396360202884530208),(1296,128657626120396),(1297,100615380688935),(1298,1697914241036337190),(1299,7932924206094562181166),(1300,16616688732438838669006218255830958086),(1301,14764630043),(1302,6383294111765882896523),(1303,1094477526070509718),(1304,1094477526070542490),(1305,102815948423322),(1306,1585318751786762257),(1308,133605160050838),(1309,8412683683694915035271),(1310,103371274567829975963230230),(1311,133605831123098),(1312,118211594494102),(1313,14094540954),(1314,86441406115155582617075737),(1315,1094498968359362743),(1316,133056142303399),(1317,828762948898046099),(1318,37783396492988639521259576),(1319,423388948413792288),(1320,16443408573),(1321,1630371791766306890),(1322,109412682498185),(1323,109413823348873),(1324,3468267126628559306774),(1325,134702725243050),(1326,1878069771875614780),(1327,309520072913346972265690398758),(1328,86441664356061815668711446),(1329,36573806496004065898790937),(1331,1099011914909311159),(1332,11677605934),(1333,129207784259723),(1334,118211594469399),(1335,202317388120143),(1336,8966176068551893532811),(1337,12986931214640310984736),(1338,12987052815129656950809),(1339,129208119345182),(1340,27918057534),(1341,4612109405175033364509),(1342,129207784677578),(1343,55616491349509745386070151),(1344,1855551773738893372),(1345,127558852821127),(1346,8486331036855090659496),(1347,21140062270),(1348,3468267141473241481242),(1349,1094503917571113162),(1350,15975159621249294188566),(1351,3468267139824309649430),(1352,118761685926023),(1353,37782916756028488824389661),(1354,4612208495364770857040),(1355,1044962122311319752),(1356,1040455773099458665),(1357,129207381934285),(1358,36574286156393677350109216),(1359,133605831114962),(1360,106390084339086880857063504),(1362,232760535631337505000222089233),(1363,26599282932372098632523790),(1364,119311307522250),(1365,115462278439051),(1366,118761685827607),(1367,102266258841655),(1368,3468267142023601340442),(1369,1040450275608019079),(1370,96768768532615),(1371,1089975025887764626),(1372,8929066404872709161106),(1373,846779545692643467),(1374,309517956149306867213540851746),(1375,202322018631760),(1376,4612167960768430080062),(1377,1657393389530579024),(1378,118761684885527),(1379,118211594076231),(1380,118211594018951),(1381,14462706768234112671750),(1382,6775131975356348764950071230414920),(1383,127558852821031),(1384,127008760471591),(1385,1058449279075721355),(1386,13873608934620693921833),(1387,1089992070465749194),(1388,6825840306605429293118),(1389,129205167038618),(1390,1666456664482406450),(1391,1067455927769473054),(1392,8966176092744169717970),(1393,14020088512500382531669),(1394,1094504467595583690),(1395,1044962121573015718),(1396,12322848430735546228806),(1397,67963555842068352477073370509482319890),(1398,114861530230041754171211821),(1399,1657393389329055821),(1400,113643639274789055085912152),(1401,222108463186019),(1402,63144374267366975972841018894749884426),(1403,1657393389329047629),(1404,111611974123661),(1405,8412566572510404124811),(1406,14765211723),(1407,1040449725516685447),(1408,62871706699349633019265160),(1409,1053963272775221386),(1410,1094477526137757862),(1411,12987232991552559890462),(1412,123315045737121698873409602),(1413,125359158263965),(1414,454634856505791655805331191643960242651202),(1415,8560329705972183711912),(1416,8929061901822569136274),(1417,1040450275608289415),(1418,1585335794150318160),(1419,73450914551760238665187532),(1420,133605428011155),(1421,120960708747411),(1422,8929070911221921120426),(1423,391857152744218649),(1424,2028384577127457100133599765872650),(1425,4280162592940142247998),(1426,65288783422205408773849233),(1427,24898158654),(1428,8966176069101918019757),(1429,73450582312183234219262006),(1431,282281160255261593010564563010),(1432,1040432681274515591),(1434,1026935627563204762),(1436,1657393389530579023),(1437,282282369181081207639739269186),(1438,53199119357155448965939336),(1439,73450729886136926427529384),(1440,13097638680886774136866),(1441,282282369181081190045405478946),(1442,8670987639222433071242),(1443,56825896815999337094086801),(1445,3984920106667969085457),(1446,1026931779137937562),(1447,13651153627726985224245),(1448,14020088512500852293692),(1449,247614002861602096447494873094),(1450,1094503914618151051),(1451,1026942225639629000),(1452,1094493471136735379),(1453,133604220297363),(1454,14564376781),(1455,128107669012692),(1456,851282596369686674),(1457,1094477525197996179),(1458,819754100107386934),(1459,126459072635059),(1460,12987052815129321799712),(1461,1040456873416532166),(1462,3837346154078292672529),(1463,1657391190238691376),(1464,8965964399367460831366),(1465,6678442016945235722380),(1466,101167352037427),(1467,111063292403859),(1468,15975159623998677270554),(1469,783714855579664412),(1470,37783211903933668177215517),(1471,4103507277820041862967444893888667729357242402),(1472,1693419986250702873),(1474,8966176092744169619654),(1475,134706080940236),(1476,116009685147786),(1477,120959836332171),(1478,12214452287),(1479,13557252189),(1480,7969961829223346929810),(1481,122105197404643204859756578),(1482,64987511112381206024683534),(1483,1058448728716075162),(1484,94018647244934),(1485,1094503917571096746),(1486,96218408689806),(1487,309521583849251543470790049826),(1488,819684822149750799),(1489,123615100291544634567647238),(1490,14020088496554242416693),(1491,102816485294234),(1494,815237854619844742),(1495,100059182276633),(1496,133605831155925),(1497,792729752825897095),(1498,71031845175179849388621963),(1499,1094503917571219669),(1500,13872514559911175979096),(1501,1044962122311000233),(1502,120960843423898),(1503,1094478076094881962),(1504,396360202884218894),(1505,1094478076094660755),(1506,851280396406726710),(1507,8117414157133615882380),(1508,70427603630808318149271692),(1509,12214476854),(1510,114852565094403134571905113),(1511,1040428282691272873),(1512,129207381500043),(1513,103366643761299),(1515,101716369547318),(1516,85764121804817),(1517,73450914538248339331809434),(1518,13651113095330338922551),(1520,8707921672960638042284),(1521,15975159617400802197518),(1522,226506643931216),(1523,6899906535768877908119),(1524,98416425255046),(1525,1053944578863079562),(1526,8966135548799832473746),(1527,14020088509751536091181),(1528,968389380887666823),(1529,1035946125889290374),(1530,1035946121862733958),(1531,133605831139506),(1532,133605831139509),(1533,8966135551548611543186),(1534,8929066404873044705419),(1535,1040432681274695830),(1536,788210208669253766),(1537,8523413684433464967302),(1538,15906611372),(1539,8523422700980582056135),(1540,599232499111764944048062873734),(1541,837748699420827695),(1542,1670904189016703036),(1543,1878064824006098994),(1544,15975159617400802197542),(1545,93695994050526330485137446),(1546,13060772240176380764199),(1547,792729753027223687),(1548,777464127920110809494598336554),(1549,1058470169796755610),(1550,127008760782983),(1551,13872514559911175979064),(1552,1040450275608436886),(1553,128108541436054),(1554,1040455769877831815),(1555,73147908202978552159813771),(1556,1089992620221554834),(1557,1099011911687790739),(1558,11142585555746422120490),(1559,11585118260682304167978),(1560,4787213223945863495938016134922379),(1561,1711436585663029308),(1562,1089975026156200082),(1563,2068969203979630533421375311396870),(1564,13651113095330943262770),(1565,9664061455),(1566,100949106390486919353589774),(1567,9664339984),(1568,1657381842778980369),(1569,28412671625756449282711574),(1570,12617969311018801094687),(1571,963817604559265807),(1572,102265051004955),(1573,12987070829527897997341),(1574,134156727894231),(1575,193520221151264),(1576,62870636513462784874635279),(1577,1058442130840731787),(1578,1089968428347703312),(1579,8929034874177625145458),(1580,1026919682966675591),(1581,8412526043962652614802),(1582,37782141952244445815889934),(1583,8412526042313250930856),(1584,98967590600734),(1585,819754099772031039),(1586,792729753094414482),(1587,12483739711),(1588,837768498281513018),(1589,129758144512139),(1590,846779546095444138),(1591,846779546095444141),(1592,56826413414915840278855710),(1593,12416393279),(1595,842269899086971035),(1596,102814739316764),(1597,102816283967635),(1599,37783396497499936803749944),(1600,37783396497499386980827192),(1601,133605830893746),(1602,36574286102333437243555865),(1603,1094503917571063974),(1604,1094503917638443174),(1606,65289410570967669760229511),(1607,837755302798901281),(1608,85772108242972),(1609,85770228736031),(1610,4464575988280135458833),(1611,224308023312483),(1612,282281160255261575416230772770),(1613,8966153565944704819334),(1614,128656954572938),(1615,8929278042715825545322),(1616,1089950282781990928),(1617,309521584107316793922929532953),(1618,963870387493060671),(1619,819711762869313590),(1620,8486321992267675230262),(1621,435806883542358030672054009992),(1622,1094492917286953099),(1623,1657391190574424112),(1624,65289410570967669760229521),(1625,7969898747490334834833),(1626,3984978658963770294314),(1627,120960373448861),(1628,15638143144),(1629,15638143161),(1630,13355929156955920621615),(1631,1094503917571219657),(1632,5972934681),(1633,96768768655499),(1634,8929061902373466046630),(1635,10201276446),(1637,103915124400158),(1638,70730536080009972552138919),(1639,6936818041062713122950),(1640,14094123101),(1641,896308694488260742),(1642,4381532844222440085561630317002896),(1643,4464634540025644253246),(1644,13208386729564038815782),(1645,68916151262428048192077964),(1646,65288783476248604570755208),(1647,100059182276625),(1648,9664692305),(1649,85771571306524),(1650,8412548564159745613996),(1651,96768767614991),(1652,833266548055834670),(1653,599232499111751435999570624679),(1654,126452159406151),(1655,851281496925184150),(1656,56630687883294),(1657,247605237042488134778759692312),(1659,1589839395119923260),(1660,8412566580757278351528),(1661,792729752087707787),(1662,127008760987814),(1663,846807205722264854221115834390),(1664,7315742750),(1665,846779546229465235),(1666,8633918500243850543278),(1667,164713282643592123120496281013406914592793),(1668,1094498966547251347),(1669,968375087236792473),(1670,1094498966815842487),(1671,73450877442072918235619495),(1672,73450877460089516103991465),(1673,1026940026146660506),(1674,963879731866034322),(1675,73450729886136926427553966),(1676,8375655076012326510764),(1677,16242221173),(1678,1089970077414260853),(1679,124806650757288),(1680,8412557571359201657000),(1681,68915413320611904489603206),(1682,133050571571281),(1685,819684821075894287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569749,get4 s2569749 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569749 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0c31a838f18f1 0xa4c21a856507f6 0x24a42e485c70936 0x25ec39685d90c36) (w 0x1d143a588c513b2 0x27a463f860d0e86 0x15242d285ad0fe2 0x1f543ef855f0af6)) (q (w 0x1fbc0d687dd0fca 0x2b7c3ec87ed04d6 0x14ec67e85a50fd2 0x183c3a189d90bae) (w 0xcd435989e911ee 0xd0c1bd837f059a 0x24343f687ef18e6 0x1f741a98c610732))) (q (q (w 0x18d45844293835a 0x1fc42fa85f7007e 0x183c3088b810b06 0xd0c3f287d50fbe) (w 0x93c47b826b0f2a 0x31cc3f781ad0fba 0x106c28387b48d67 0xfc2cc850b0a2a)) (q (w 0x6b43ee87f10b5e 0x1fac35987431396 0xa4c11d824f04ae 0x6b43ee835318c2) (w 0x1ace3118a748527 0x133426984071439 0x1d7620384f88e8b 0x25d626684d3095e)))) (q (q (q (w 0x1ed24a9c5f712a5 0x17524c1c1b50a2a 0x59435f49dd93d2 0xa4e1ab8292943b) (w 0x1f7414983bf01ad 0x2a43f84293835a 0xb4015833e946f 0x1cf639e85d894cb)) (q (w 0x1ed253ac06d0a09 0x1f7401f8515130a 0x2a8e3f88985835a 0xcc4c2c9850d7d) (w 0x28dc1768c7a95bf 0xb8a584c1ad0fba 0xac1d94b2d8732 0xcf40188a1c8767))) (q (q (w 0x2c241498a370676 0x2cce0d687dd0702 0x1f9c59bcc5b054d 0x1f7451b82e11612) (w 0x277a5a4cb33035a 0x14545a84b838b5e 0x2ea62eb89d90ea6 0x1fa414187b51366)) (q (w 0x7ec1038d210c2a 0x1f9c3f889e91692 0xe0c58487ef0526 0xbbc3f68375059a) (w 0x6b43ee8a371666 0x28dc10089848507 0x2ea24c2c7f11612 0x6b43ee8c1b0a76))))) (q (q (q (q (w 0x1fb44f487f10fde 0x2b7c2bb4b498f6a 0xa4c51b833f1612 0x27642eb89b30fd2) (w 0x150c2d7861d0ea6 0x34844c28b490fd6 0xe6c1cc87f113d2 0xbbc1ba87ed0506)) (q (w 0x1f743f38b33059a 0xa0e1c18a37035a 0x1fa41bac57b14bd 0xe641cb8c610406) (w 0xe0c51b81ad0fba 0xdd24c2c5eb03ca 0x127c3a843758bd6 0x236c3f885af1022))) (q (q (w 0x276439687430ea6 0x26cc2eb89eb0e76 0x1f943ea87df0fd6 0xa0c48687ed0fde) (w 0xb340d687dd146e 0x169252fc9ad1666 0x331a56fc2e3050a 0x236c56f83c3160e)) (q (w 0x1cc439589411196 0x15243f782930c46 0x28dc141890d0abe 0x1fc452f81ad0fba) (w 0x1cae15a87728c47 0x16b43ec89830b92 0xf0c2d28c65007e 0x1f741bf8b090526)))) (q (q (q (w 0x1f8201fc283035a 0x23cc2e6473188da 0x188c01f82af11a2 0x15243f38a5f0fe2) (w 0x28dc141890d0abe 0x26b459981ad0fba 0x26a41d98bfe807f 0xece5848a370526)) (q (w 0xa4c1058c25067d 0x287451b803f0fd2 0x33f2311cb0906fe 0x188c3ee49838462) (w 0x2072311c283035a 0x28dc149811711ee 0xdfc1d98aa2903b 0x1f74141803f0fd2))) (q (q (w 0x207419f43b3835a 0x1d0c1d986bf0416 0x188c29d85d713b2 0xfc3f4837b059a) (w 0x1fb458487ef0526 0x1f7451b8283121a 0x24343f689e9035a 0x6b43ee8a370506)) (q (w 0xc406e86be807f 0x1bc1bc833b067a 0x28dc14981ad0fba 0x25c43f04283807e) (w 0x188e20d85088767 0x236a4b8c11d0679 0x1fbc47b857b144a 0x17a463082030fd2)))))) (q (q (q (q (q (w 0x179413e83970a76 0x1afc1be81130bce 0xa0c19e81e51712 0x6b43ee8b051336) (w 0x26a601f8a370526 0x6b43ee828306f9 0x231467889aa8507 0x1f8c26e88db0e86)) (q (w 0x8043f486bf12e2 0xe5c4f48c610406 0x7943f7828304fa 0x28dc14981ad0fba) (w 0xa0e4d487ed007e 0xcea4d4c47b19a1 0xa0e51b82930506 0x17543f4820b19f9))) (q (q (w 0x150c3f889e90fde 0x8ec3f38d2115b6 0xbbc3f6803f06f2 0x28dc14182ed0d7e) (w 0x18fa2eac1ad0fba 0xb8414987e718b6 0xbb435f85d50402 0x6b43ee8a370506)) (q (w 0x1d0c4ec847e8c7f 0x142c28a881d0f6a 0x1fbc0cf814f067e 0xa4c1e187f113d2) (w 0x80417787ed06e6 0x28dc14182ed0d7e 0x18fc13381ad0fba 0x53e2ea81d7007e)))) (q (q (q (w 0x18fc3ec88f70765 0x26543f388d10ee6 0x1fa408f87e301f2 0xa4c19f80330aea) (w 0xa0c17686bf0402 0x8c40d687dd146e 0x53e3f785d5029e 0xcf419f82031a41)) (q (w 0x1fb44c2833a8403 0x341463087f11a22 0x96c51b829306fa 0x9843f5806f04aa) (w 0xfc0d687dd029e 0xece10185a88507 0x1fa42bd89b30e0d 0x348431b87e10766))) (q (q (w 0xbbc68085430fce 0x12ec14182610fd6 0xfc0a7800504aa 0x17560d687dd146e) (w 0x6b43ee82ef0505 0x27743f8463f946e 0x8ec51b82030fd2 0x6b43ee814f04c2)) (q (w 0x1c1e31f87ed007e 0x8ec2bd89b311fd 0x1f740a782610fd6 0x1f84234803f035a) (w 0x131c555481d8c7e 0xcfc40e87e90aee 0x1f9c6908d010e0e 0x1fac03982550526))))) (q (q (q (q (w 0x150c51b85d50fc6 0x1f740a782610c7e 0x1fbc141803f035a 0x53e3ab8b50807f) (w 0xa0e4d9857b0ac5 0x2f3a149c9db029d 0x1a3430f45d58582 0x1c9c3a984eb14de)) (q (w 0x1f8431fc8e10ec2 0x1f7c3f487ef0af6 0x8541c1803f0faa 0x276c1cc839718c2) (w 0xe6c3da87f10a2a 0x1fb402c87ea8e0f 0x1d5e3ab8a10903b 0x145401f80590fd6))) (q (q (w 0x23fe0a787ee91ef 0x145438388f70fda 0x1ed41c1803f13b6 0x1752383c7f10736) (w 0x138430548f784ba 0x1a4a270cabd173e 0x1a4e1a484e30206 0x175a4c2c2d7065d)) (q (w 0x8b468f49ad981a 0x268419d422d8ae2 0x15bc2bb82350402 0x1cc50a49a18406) (w 0x35c3cf49b380de 0x3c3cc49dd835a 0x1ea400487a9001a 0x3400486f0943b)))) (q (q (q (w 0x71a512c897001e 0x167a52fc00f0012 0x2c261ab8aa39a3e 0x3c00680091005) (w 0x7f41534b3390ee 0x21e40f7883e9693 0x259e4b380009753 0x2eae0e982111985)) (q (w 0x2f5608780ff0f49 0x2f7e41d82451091 0x6340c380630105 0x304e0d68c12981b) (w 0x1e7c3ee810110a9 0x1e74080884098eb 0x340084bd597aa 0x3c00486c098f3))) (q (q (w 0x315a63dc893001a 0x106c2cc4c7d801e 0x3046608862498ff 0x123c52187450a05) (w 0x102420989549917 0x25542b484c88813 0x10241ec8b570ffe 0x123c2818a43142a)) (q (w 0x313c04c88de8813 0x15a6294880a8993 0xcc2405c1ad0ed1 0xd0c1e14cc9821e) (w 0x2ac60d68ab099eb 0x9842d58b670701 0x2c225b3caab02ca 0x34061da83531652))))))) (q (q (q (q (q (q (w 0x2e5c1bd83b918c9 0x273419f4d2784ba 0x34a616a8332939b 0x18d4696c5b70c39) (w 0x15042f187050bd2 0x16c1254d2f8a76 0x34c60d6836b06da 0x34ce1788c2b0679)) (q (w 0x16fa615cbe91855 0xc140e74d35889a 0x71269bc5550432 0xec401f4d399a06) (w 0x1ac0308c309a77 0x21240f788a49863 0x32f269ec29d1236 0xcd41534d3f8b5e))) (q (q (w 0x9544864d4186f6 0x37c2664d438732 0x33f26a3c0e71a8b 0x142c0c44d4983ca) (w 0x353604581989a97 0x2cfa6a7c68d14b9 0x34341778d051a22 0xa3c0d68ca510aa)) (q (w 0x35464ed88e0994b 0x21ca6a9ca6f10e5 0x22ec4394d5588d2 0x23e647c860c9aaf) (w 0x2d0e2f585f71685 0x356630f862104ea 0x18826adc50d0d75 0x35542e645b98b72)))) (q (q (q (w 0x276c3b48d5d8e5a 0x62a6afc88d0af6 0x31ac12b893d132a 0x62e4e088850b4a) (w 0x2cea577c46f15dd 0x183427284eb0bd6 0xdac42a4b3b8c22 0x2af41e182ff0736)) (q (w 0x8ec4e984eb0366 0x16b430985a519ae 0x14343e28d550b8e 0x14ec4028d590a2a) (w 0x25ec312863d1112 0x8741a182af14f2 0x1da43968aef1676 0x223c4ed87671196))) (q (q (w 0x219c441888d0af6 0x13ac35d4d619abe 0x73c5a18cd709ca 0x8746b0830304e6) (w 0x232c6af8aef1676 0x219c3b487670e5a 0x22342bd88051106 0x31b25a1c88f13b6)) (q (w 0x16941718adf0512 0x299c4a54d6184ba 0x34ec4154d638bd2 0x6b442a8d611acb) (w 0x2d0e29d88891686 0x85c6b3c32d1081 0xb341e181cf06b2 0x28442f1838304e6))))) (q (q (q (q (w 0x17a42fb81b70d76 0x18344e984e50a56 0x201444188670c22 0x1e0c2378471111a) (w 0xabc4ed8ac108e6 0x31fe11d8c7e9ad3 0x223c4ed8d551581 0x35ae446857b1686)) (q (w 0x35b63068d630151 0x167c5c4825b14b5 0xbbc5238b051212 0x21541a180a914ce) (w 0x22326b7c88f035a 0x223c0d688551ada 0x1d2c3968d529adb 0x20ac2bd8d6f1ada))) (q (q (w 0x35ac4478ca50b5e 0x2d0c2c7853d1116 0x2d0e2af853b111a 0x932652c9db0c49) (w 0x355450b4d5380ae 0x35b647087271ad7 0x1b0a6b7c88f13b6 0x21ca6b8c5110a1a)) (q (w 0x8ec1714d739672 0x34c41b58d7584d6 0xa646a9829c9aef 0x2e241308a5a9aa7) (w 0x291c4848b050b3e 0x291e6868a6705de 0x356a52dc4eb14e5 0x16b46354a678a22)))) (q (q (q (w 0xaac01785a894e7 0x7741714d5b8aee 0x39c1b582f50476 0x35e62f185e1059a) (w 0xaac0178d091279 0x14ec10385771986 0x78a684cb43110e 0x17ac5974d7b8e06)) (q (w 0x172420184350946 0x16bc50b8a110c3a 0x17ac2fb8c98965f 0xa9c6618bea9933) (w 0x75c4d04beb99fa 0x26861038cfd1986 0x268449b82071305 0xa6c00c81f89307))) (q (q (w 0xb9c1be41f98532 0x1cb46b549a182b2 0x141463f837e9afb 0x299c6bd4c7f82c2) (w 0x360600e81f69aff 0x252a568cad10531 0x33f430682c11a12 0x14ec49b82070af2)) (q (w 0x34264468b43110e 0x360e59d846f0b9d 0x36162b7822b19f9 0x360e6c185b51675) (w 0x299c5e6cbcd0a65 0x34bc1c586349b0f 0x304c16682cf1116 0x16142b781e5065a)))))) (q (q (q (q (q (w 0x14fc6c187050af2 0x1a6c443853b100a 0x1c9c3a187530c4a 0x220c5a1888d1aa2) (w 0x36264ed888f10ce 0x1d0c68488411ad6 0x35ae4478d510e4e 0x169464c85ad0ec9)) (q (w 0x19bc0fc823b047a 0x1c142c1858514ce 0x14fc6c18d890e06 0x255c29d88051112) (w 0x354439387431016 0x219c4418b43111a 0x35ac415888f13b6 0x91456885c89b13))) (q (q (w 0x35ac4158d890b5e 0x221c29d880b12ae 0x1c9c44789db1686 0x11c42e74ad19aa2) (w 0x188430e8a670c0e 0x18d22e7c38b0b6e 0x2fa26b5c347068a 0x361419d80330d2e)) (q (w 0x36261038bff0aee 0x15e45f48a730b91 0x15bc19f833b0066 0x24a431a4a738aee) (w 0x8ec2d285ad124e 0x20ac53981e50532 0x210440589571b12 0x1c0c38285cf1ad6)))) (q (q (q (w 0x220c43388890a7e 0x2d0c443853b100a 0x1c9c446888f13b6 0x2b441a18d510ea6) (w 0x362e53387648b9f 0xe2c2c28607039e 0x2cbc49385c908e2 0x2b442e785af142e)) (q (w 0x219c6a887270ea6 0x276c5a188051106 0x21ca2e7c88d111e 0x16d435d4ad1988e) (w 0x358c30784e50eca 0x220c4478a67111a 0x8ec6084b2f90ce 0x2c3c0eb82e31b1b))) (q (q (w 0x160c2b781e5165e 0x1c9c3a18d830af2 0x3584381882b1aa2 0x220c43388890a7e) (w 0x276c5a188870a76 0x173c42a888d111e 0x17242db8d6a965f 0x15bc53985791082)) (q (w 0x221c29d88051106 0xd0c446888f1686 0xa646ba8d529b07 0x1c9c6c181e50d02) (w 0x1c14415867b1aa2 0x222429f8b2f1ac2 0x14ec2e788551ade 0xa722e7c9db1686))))) (q (q (q (q (w 0x8d45394ad195a2 0x186a539c56f19fa 0x2bbc59d4b2f94ce 0x14cc30287649677) (w 0x160c2e185c514ce 0x219c29f87031676 0x223c4ed8b431106 0x1c9c37985cf111a)) (q (w 0x362a59dcd510e86 0x1c0c2f185830bd2 0x222c0f182cd1ad2 0x2fac0f28c13065a) (w 0x14ec441886710aa 0xabc4468b43110e 0x16bc2c787530b9e 0x223c59d86250d36))) (q (q (w 0x1d0c684884113b6 0x252c3064beb9aa2 0x35a6446888f1ad2 0xdf44c481631279) (w 0x8241968cf9059a 0x34244208beb03fe 0x15bc0f282af110a 0x189434d8d690af2)) (q (w 0x1d0c3a98b3b13b6 0x221c29d85cf1aa2 0xd646b34beb9686 0x6dc0e783c30602) (w 0x18744e98a670706 0x32643c188e70eca 0x2fac41582b1056a 0x160c2c2856f03ca)))) (q (q (q (w 0x189434d8d690af2 0x220c4338b3b0b5e 0x2d0c443853b100a 0xabc446888f13b6) (w 0x35443a987430b9e 0xb5c697894a9677 0x16dc6bb861d059a 0x18f41a28d6b04e6)) (q (w 0x362442a86251082 0x2014441828f1ac2 0x223c4ed88870a76 0xd0c6a88753111a) (w 0x22242e78b3b043a 0x2d0c29f87050cf6 0x299c275860a8cf7 0x2fae4938d590b86))) (q (q (w 0x21540c585ad0c39 0xc0c1a587a517d6 0x35ac64c86351082 0x1c1433d882b0562) (w 0x219c444853f0e06 0x2d0c29d88051106 0x1d4c3a1888d111e 0x2cec10e83431aa2)) (q (w 0x35cc447418b8b9e 0x299c1398b928cf7 0x160c30387650c3a 0x16bc33d87a5843a) (w 0x201444188670316 0x1c9c446888f13b6 0x173c59d8d510ea6 0x2a44c18d648317)))))))) (q (q (q (q (q (q (q (w 0x2d0c443853b110a 0x223c0c581ad10aa 0xcec0178be88b9f 0x8d41158cc317fe) (w 0x81c2bb8cfd0462 0x35e44a54937926e 0x1f124c1c8550bd2 0x19a40fc4b3b82c2)) (q (w 0x252c5ee46698c5e 0x2d540e54b939116 0x2fae24a8a0097bb 0x18f446589830c19) (w 0x158a4c1c6250ece 0x7d62bd890103ea 0x330c155809f1279 0x34be12f82a89a13))) (q (q (w 0x30741fa46978d2e 0x1f126acc9af0aee 0x359e28585151632 0x10a404e80771769) (w 0x359c3e2893d02be 0x18a43a14bb58a2a 0x26ee04e89ba8c53 0x342668482091279)) (q (w 0x25ca175ccc305d5 0x81c1754973813a 0x35be1c183c29ad3 0x276c2e78b271725) (w 0x181452e4b27911a 0x21cc3b08a791306 0x2ed41b1888d13b6 0x2104593888f0412)))) (q (q (q (w 0x201a4c1cd5b126e 0xc2c07180d9168e 0x1f140da83c31906 0x29764478383071a) (w 0xd1c3b086090c7d 0x342452e898310e6 0x20144338697176a 0x7fc104888d13b6)) (q (w 0x24dc4208b27111e 0x35f4405463f9ab6 0x223c4ed863f1112 0x297638e85969307) (w 0x2c9e2d7823b1969 0x358467c888918da 0x356c0ff898310aa 0x223c4ed85cf110a))) (q (q (w 0x2d1e2bd8d5c9307 0x168c1ed841b1aad 0x172c2bc85ad0ada 0x1da439689430b9a) (w 0x260c3c1847313b6 0x1f5c4448d5f110e 0x276c4c1878308e6 0x260e6af8887111e)) (q (w 0x11cc56f87d71111 0xb1467e87830542 0x357c44389830582 0x2b624c1c88f13b6) (w 0x2af46b48ad989ca 0x219c5c9884105a6 0x29e439b85d7100a 0x223c446894b13b6))))) (q (q (q (q (w 0x31b25dac5cf1116 0x32d612e88f719f2 0x172c56a85831769 0x1d9c39688cb0b9a) (w 0x276c43984690ed2 0x260c2a2888d1296 0x2ed64428cb510aa 0x2af41038ad90675)) (q (w 0x160c42082cd05a6 0x172c56a8b930bae 0x1cb439b88cb0b9a 0x11cc3b48a790ece) (w 0x32d442a8bb50f06 0x219c2a2888b1296 0x276c2e78805110a 0x2b664c1888d111e))) (q (q (w 0x276c56c8d6d1111 0x14342994ad9911e 0x17342e58b9f09ca 0x1da4487872d1282) (w 0x223c4ed880510ce 0xb143c18473111a 0xb0415e880705fa 0xba44034ad995b2)) (q (w 0xee416082bd06f6 0x23142b181e5054e 0x9746aa85cd0e4e 0x15ec5a3880b10aa) (w 0x2b6444385470a92 0x22344ed85cf1306 0x2b666ac8d849307 0x359c31d81a90fc5)))) (q (q (q (w 0x2e4c56c8209127a 0x1e0c2398a790e6e 0x24dc34b863f1082 0x215444689db0b9e) (w 0x22144c182af196a 0x94c672463f911e 0xb34103833b054e 0x1cdc5c985d71082)) (q (w 0x1514445894b14f2 0x221465a88550c7e 0xabc44689db0b9e 0x18cc6b8463f9306) (w 0x18cc36583ea95b3 0x32c439845b003e 0x21c420832d0662 0xa9c15481e5040e))) (q (q (w 0x1e942c1805f0476 0x19ec52985970b8a 0x1cb44a1871d12f6 0x18943b48a790d36) (w 0x219c31f88890b5e 0x276c2e788051106 0x260c157888d111e 0x19bc0fa463f8abe)) (q (w 0x139455e86c3068a 0xf7c3468cd70c1a 0x158c10b887314de 0x23d44658aef1202) (w 0x219c3b487670e5a 0x276c2e788051106 0x15ec4c1828f111e 0x7d6446863f110e)))))) (q (q (q (q (q (w 0x182c1a284e51579 0x1724238868d0c1a 0x21042bc82150b9a 0x219c539856f19fa) (w 0x295231fc88d100a 0x15b405d80bd036e 0x117c23985790f06 0x75c14585cb0b92)) (q (w 0x21c2d282e30b5a 0x79414c829d0476 0x1894342888f0c7e 0x1d9c46587690e5a) (w 0x19ee4ed81f51056 0xd0c1ac87630c1d 0x139429947a58676 0x172c56a8583157a))) (q (q (w 0x14345cf49838b9a 0x11a42e685cb1306 0x201443382d110e6 0x232c3b4872d111e) (w 0x175c48789410ece 0x276c53c87371116 0x260e2e7888d1296 0x21043d281e515a1)) (q (w 0x260e2eb82cd1306 0x19ec2a2888b1296 0x1894342888d0b9e 0x1d9c4658a790e6e) (w 0x19ee4ed81f51056 0x2a6252acc470b01 0x16b42df85c7079e 0x106c2d585a30502)))) (q (q (q (w 0x1cb4439846914aa 0x20ac4ed87691286 0x13ac55e4a5583ea 0x183430582ff09ca) (w 0x27fc2414a738b86 0x1d9430e850d0602 0x2c8c2eb80d314e6 0x29542a2888b1296)) (q (w 0x232c33d82b30562 0x29e43b3873712f6 0x173c402888310ce 0x20ac446888f13b6) (w 0x139466b467b83ea 0x1724238868d16a6 0x27fe2bd8aef0b9a 0x295627284eb16a5))) (q (q (w 0x21541668c190af9 0x17d46b185e316a6 0x295466b85e91296 0x220c43389ff0522) (w 0x15ec57789db100a 0x7a40f8888f111a 0x7d441581ef1082 0x2b4620d85809533)) (q (w 0x17342d682950b46 0x158c54c846914de 0x1cb44a188f51202 0x173c31287690c7a) (w 0x15ec0fa882b13b6 0x27fa54cc887111a 0x27fe2bd85cd08d2 0x2d4c2388aa10af9))))) (q (q (q (q (w 0x295652a8cd70bea 0x2af442a830306d5 0x1e9453984e505de 0xf7c3468cd70c1a) (w 0x27fc1488a5514de 0x7bc0f881e91082 0x2bbc480856303ca 0x1cb447a88cb1282)) (q (w 0x1da43b3890f0c7a 0x201444188670c4a 0x20ac44789db0b9e 0x1524446857b03ea) (w 0x19ec0f8c8871532 0x284428a87c48cf7 0x2cea420c3830736 0x2b045e688838a2a))) (q (q (w 0x8ec420837f1aaa 0x250469f859710aa 0x29e4487871d12f6 0x276c2e785af0ed2) (w 0x7d4415888d111e 0x18fc11d8c2c93ff 0x19ec157888f15be 0x189434289ff1112)) (q (w 0x1d9c46587690e5a 0x18fe4ed81f51056 0x18fc2a289831115 0x172c2c285830d1a) (w 0x20144338d550b9a 0xabc446888f0b9e 0x1a144ff88890cf6 0x1cdc3b4872d0c4a)))) (q (q (q (w 0x20ac3b388cb14f2 0x22240f889db03ea 0x163454b41f193fe 0x1aec5338ae283eb) (w 0x1c9c2e38aef08e2 0x160c6c3463f8ea6 0x18fe3a9863f0b8a 0x18fc33dc927039d)) (q (w 0x1c7c4e589410ea6 0x18fe15885af1a7e 0xaaa402c42916cd 0x10aa415ca65040a) (w 0x374484442b8776 0xbbc6808d27172e 0x260e15e8d1e90cf 0x219c2a48cb511ee))) (q (q (w 0x358421580d7137e 0x22146b2886784ba 0x27fe0f881ad10aa 0xee41cc8ccd054d) (w 0xbbc4df890d0b3e 0x1884441837c94ab 0x165c4e587531082 0x173c1778a550476)) (q (w 0x2a42d781ad10aa 0x21060f889ff1112 0xdd446581e50f49 0x26b44438759059a) (w 0x150c4a589370c3a 0x16bc2e788411116 0x22344ff88890152 0x1e960f88d6503e2))))))) (q (q (q (q (q (q (w 0x210644780a903e1 0x24f2441c3bd19c9 0xcf419d80dd040a 0xdf44c4824f1106) (w 0x6b442a888506f6 0x223c3d2838303e2 0x8ec52e48839082 0x316c2eb8c6d0e76)) (q (w 0xbb4170888b1296 0x16bc44182cd05de 0x2214433888d1112 0x7c40d688550b9e) (w 0x210444787a50706 0x189a2e7c1f11aca 0x3e44de473b82aa 0x21060a887c48f4b))) (q (q (w 0x220e2d78a5d1015 0x18ea442cb790c49 0x24f63e2851508d6 0x18ea4ffc72d1015) (w 0x29564ed84730a2a 0x2c2a539c10b0c4d 0x10044f14a97808e 0x14c25280c5002e)) (q (w 0x14d429b861f086e 0x5c40b78199032e 0x193c32c89410ea6 0x14541b686a90d4a) (w 0x148c0d6838d02a2 0x276c4e988e680a7 0x5be23985ca818b 0x1bea0b8c1ad0e19)))) (q (q (q (w 0x79c19644018cb6 0x6541994437868e 0x1c5430e44a5853e 0x54c39d464f997a) (w 0x7b40f3862f0cb7 0xdac61784a50716 0x18f434d86851512 0x29ca352c1ad0c4a)) (q (w 0x79c51446fb820a 0x1c3611e824303da 0x281a38ac4eb0a65 0x1a3239dc1ad048a) (w 0x9405b4a078566 0x18bc332853e94e7 0x2a86166873a9533 0x73c29f85ef0bad))) (q (q (w 0x2443184ae38e06 0x39c17a4b23812a 0x2d1e5ea87e29677 0xcf25b3c73b1111) (w 0xa142d34b799906 0x9141b54b9384f6 0xf7c2328454976b 0xf7e36886c30842)) (q (w 0xcec6618ab517d1 0x220a22ac20717fe 0x245452c4c198a7a 0x30be2858a4e985b) (w 0x14f453c87190b35 0xc34189833a988f 0x32d60d688e08627 0xcfa672c1fb1989))))) (q (q (q (q (w 0xa7c0cd81e501f2 0x1f3c2f587d29a13 0xb7e34782de9a4f 0x14e2347c46b10fd) (w 0x23443f48df91be 0x2aee12d8aba9aab 0x14d429b84dd0d1d 0x355e627887e8d1f)) (q (w 0x55e316864d02ad 0xa7a326c09910fd 0x22ba488c19b1222 0x31126acc3e5088a) (w 0xf242624d5b88f6 0xaac0004d5d878a 0xabc04381e5052a 0x70406782de852b))) (q (q (w 0x43c4b586d6819f 0x1ce612e873885bf 0xf7426d84651385 0x270e04689bc92d7) (w 0x1a3c29a84dd0f1d 0x1f446718b688d1f 0x22dc6708b689abf 0x1a3e3478d5f0a2a)) (q (w 0x213a5b4c473187d 0x2a60548a37075e 0x26f436d84bd08b5 0x18ea51bc90f11d6) (w 0x11cc29b4c3f88e6 0x145416e827699c3 0x2e865d087da84ef 0x12ec5ea81030f29)))) (q (q (q (w 0x357e04c819a8207 0x3452f4d638202 0x1ba637485cc94bf 0x25ba6b2c08b0539) (w 0x26e444d4d6783de 0x1dae3b5837a9ad3 0x2fa263ec89b18f9 0x71419d4d6d84aa)) (q (w 0x22cc6ac88a89ae7 0x35d625c87f49ab3 0x143e289850f0d85 0x144e0f789451879) (w 0x2a724a2c2031989 0x15443054d7788be 0x2b4c3604d798aaa 0x11405b4d7d914a))) (q (q (w 0x23ac22f80c09b07 0x362609281429b0f 0x31e6004800f18f1 0x4926c5c4d5028d) (w 0x29940e94d8f8056 0x3646078813e94cb 0x364e0af815b1005 0xcfa6b9c1c91ae5)) (q (w 0x27d44574d958452 0x365e5d18d7093eb 0x4421adc35b1649 0xb9468541118c92) (w 0x19fc199435586aa 0x19fe2a283b28c93 0x4fa558c2d71561 0x112c05c4b25808a)))))) (q (q (q (q (q (w 0x366606c81428897 0x1c526cdc1e51821 0xf942b3471588ca 0x367e174837c9b3b) (w 0x21f443f84dd1771 0xe7c1ce8c609773 0x36862d7887a873f 0x34004800f0d91)) (q (w 0x369608981ca9b47 0x2f26d3c9d704c5 0x36540a34da988be 0x25f64be83509b2b) (w 0x36ae1bd82cd0665 0x278a5c2c3cf1709 0x10743894dad88fa 0x160422d8b151672))) (q (q (w 0x272c36d89410e4e 0x242c69f82b30e3e 0x9ec52f471388d2 0x35666ac887e962b) (w 0x33626d7c1a50f7d 0x5440cc4db183de 0x24f44474db3834a 0x2646d9493d8f06)) (q (w 0x217443d87eb0f9a 0x216c39988609b67 0x6940d487709b6b 0xa740cc872a9b6f) (w 0x178a6dcc685120a 0x5441d44dbb8636 0x218445b87d10fde 0x324e64987f09b7b)))) (q (q (q (w 0x167608d859d1a15 0x36fe0ec81dd0595 0x2f666db8bd90ee5 0x370642980990fb9) (w 0x1fc26e1ca170fe1 0x1e026e2c7dd1216 0x156c52f4dc7856a 0x6945304dc985c6)) (q (w 0x37362ad8be09b97 0x2dc21d804708e9 0x6a43c04dcf817a 0x24f44394dd18fc2) (w 0x374e0d48786927b 0x1dc26eac16115b5 0x375e15a877d02a2 0x376644080530f85))) (q (q (w 0x3762420c84110a9 0x7426ecc86510ea 0x14f465e4ddb8852 0x377e0d48c3e9bbb) (w 0x69c3b782c71439 0x6943c94de18352 0x6ac3da4de3834e 0x34520d5cde30f2a)) (q (w 0x13bc43f4d1581be 0x6f461b4de58f46 0xad42e6829d0b0a 0x379e2778860986f) (w 0x2b9263cc78718f1 0x22da572cb9b0502 0x1e7a6f4c7b309de 0x14543e84de79bce))))) (q (q (q (q (w 0x1f0c28a88809bd7 0x37ae6f588b69bdb 0x35363c18d4d0fc5 0x14d429b84691bc9) (w 0x6a40d787949bdf 0x1dcc0d3876e9be3 0x36844404df39be2 0x37de19a8cfc9beb)) (q (w 0x33126fcca4d18f9 0x325443c43138626 0x37ee3d1887f0f02 0x60c0c484b701e9) (w 0xcf410581229bfb 0x2b626ffca850676 0x11c4048809502a6 0x200443a89bd14b2))) (q (q (w 0x34ec4704e0190ca 0xb1c1e14e038de6 0x31f2703c1b51c0b 0x258c51e4e098742) (w 0x28f6080876714b2 0x382e2e68b9f0b95 0x232c3b285c10c15 0x2da446f4e0d8ece)) (q (w 0x2962707cd3b1876 0x384669d8c431892 0x69c527850b1479 0x128c2fd4a3d89be) (w 0x17ee2a28a468947 0x28f2709c3991651 0x23445424e159a76 0xcec68a85769c2f)))) (q (q (q (w 0x34561018545067e 0x141428485df14f9 0x7644a285489c33 0x248c19c8bf69c37) (w 0x26e42a28cfd15c2 0xd45f94923891e 0x37ba570c33f09a6 0x52c285819711ba)) (q (w 0x387e70c8e1d8a02 0x47c70f842917d1 0x248c5428ae101f2 0x387670e85089c3f) (w 0x383c0da84af0a39 0x383c46780b909aa 0x13542588a21126a 0x2554212806d00ce))) (q (q (w 0x3e42b581c51c3a 0x25c419d85e70bca 0x123c3738d3b067a 0x65c04c8c48919f) (w 0x1bfc58589050336 0xce42ba8def07da 0x288464584090a16 0x34ec70e842500e2)) (q (w 0x123c37381c91372 0x2ec454f440985e2 0x28e4269856b126b 0x233c20480f9067e) (w 0xf444714409891e 0x2e546fd48cf91de 0x63403e8c3b16d2 0xfbc27c8b0b0966))))))))) (q (q (q (q (q (q (q (q (w 0x322c2698bf302ce 0x179468f83371472 0x26e41a188cf0bc2 0x12d45104167891e) (w 0x387a259c8ef07aa 0x1c470e48cf891e 0x3e408f8be9147e 0x2a1457088e3953e)) (q (w 0x123c46784090a8e 0x49c69d828f03e2 0x23aa467ce15034e 0x21cc4e98b9588d2) (w 0xed449181669763 0x13e20b3c353077e 0x263c1f680711552 0x1b9c64584d3099a))) (q (q (w 0x17942a382f1066e 0x26e40b384b30bc2 0x34ec4678bb1091e 0x59e70a81a7024e) (w 0xb8a19bce150b9d 0x284c19f8be91366 0x75c10186e70a8a 0x3872259c48f06ae)) (q (w 0x3e408f811d1bb6 0x123c1ab84b315c2 0x2b8447185e68967 0x123c25984090a8e) (w 0x34ec0b38357066e 0x242a0b3c1a7024e 0xcde0458473056a 0x233e1a9874f1611)))) (q (q (q (w 0x178c2638b85170d 0x156c2a28489067a 0x26e61d18e0691c7 0x24ba554c56b09a5) (w 0x372c648492f9392 0x10542684b859bce 0x284a20ac04f14ae 0x2c22509c1d91a1e)) (q (w 0x25c45ee4a5786a6 0x295c4cd81f1148e 0x72a584c2ef1c26 0x263a5c3c11d023e) (w 0x15ac10584d30926 0x347c6a18b87145e 0x7c42cf85471763 0x2f761778b091a0a))) (q (q (w 0x34145ee83571a21 0xa3c0b382ef1612 0x27e20b3ce151a76 0x1b244fcc51502a2) (w 0x2c263fe89510de2 0x343e4108df90b0d 0x22ba57dc3a315f5 0x13bc6874d119b7a)) (q (w 0x14c3e84d0f8b0e 0x21c440d889d116e 0x11a46f64dbd90c2 0x37ee29a85391bf3) (w 0x2646e081bf1bb1 0x376669d829d0532 0x2202703c0991781 0x23aa709c87d149a))))) (q (q (q (q (w 0xcdc4574e1d96d2 0x387e43088b70f1e 0x388669388db0f95 0x388e43182451161) (w 0x10a42858b8b1bd5 0x2e2c264887e9717 0x38044404e258dc6 0x14d429c846910a6)) (q (w 0x389470184ef1c03 0x2442712c1a71a76 0x193614789f50c9a 0x380669d8e031c01) (w 0x7943268e0389de 0x34ec712854319fa 0x3062326c0f9034e 0x22cc45488af13ea))) (q (q (w 0x380c713c861116e 0x47408f864d1c4a 0x59c0d3828f01f2 0x193670a8d3b03e2) (w 0x1b2c58583f907d5 0x5445d185050fa2 0x66422d80fd0296 0x1bcc48289970336)) (q (w 0x381c29c841b0dfe 0x21c40d3809908d2 0x157c43f881b113e 0x37bc07e8d9687d7) (w 0x2414379819b0332 0x11a422d86dd132e 0x13441ed8de50132 0x22dc1f584d509da)))) (q (q (q (w 0x2184438881b113a 0x22021f5c1a7024e 0x21d4400886515b2 0x14e41fcc46908e2) (w 0x265e47486cb8a6a 0x2b66588820b131d 0xefc1de8415017d 0x39c0718cd09b2f)) (q (w 0x117c5b48d97067a 0x365e00385350a72 0x55402e8bc110a5 0x365c37f89050332) (w 0x24456c8007014a 0x3ec07e899700a2 0x69c093828f1c02 0x7c432683eb09de))) (q (q (w 0xfae69d8e1502ce 0x2b6614f805b0331 0x2b625e0cb9510fd 0x243c31286590d0a) (w 0xd0c5264ad98122 0x55419f886310be 0x24456c819903ca 0x3ec07e865907f2)) (q (w 0x380448788eb149e 0x365e0d38d3b1782 0x3022701c64d02ce 0x13443b68b11006a) (w 0xfac70184d5099a 0x34ec14781f10c9a 0x25121f5c1671c2a 0x16bc6ee464d83b2)))))) (q (q (q (q (q (w 0x1e2c3c687910efa 0x365c07c8e008edb 0xa7a4a2c167034e 0x1ac03289c918a2) (w 0xb8c5f0823b04c6 0x89431286851c4e 0x13bc66281e50452 0xd5c70d864d128a)) (q (w 0xa3c1f581d903ae 0x21fa1f5c1671a76 0x310c70949459886 0x26423488de9393) (w 0xb8468248df90e6 0x2acc65d857298a3 0xcd412a898f07e6 0x15ce1be837f05da))) (q (q (w 0x75265dce1310fd 0xb844df839708f2 0x347c0b28ada88f3 0x98459649bf970e) (w 0x33f419c81c51312 0x47408f8479137e 0x2cb66218b32937f 0x2cb41cc89890389)) (q (w 0x150c6288cfd0672 0x47c69d828f137e 0x306a4dfc0f9023a 0x9840b28adb1a3e) (w 0x82c0e282e1165b 0x365e19e82ed067e 0x2cca6eec5590ad9 0x5945194b33972a)))) (q (q (q (w 0x7145998e0184aa 0xcfc17082ed0416 0x15ca701cd3b067a 0x6640a58adb0a86) (w 0x11a429c86ff120a 0xed46878cbb0132 0x26fc701834306a6 0x59c1f58d3b03e2)) (q (w 0xdfa2b9c1a71c2a 0x52c52c49bf9ada 0xb845998399137e 0xd0c4e449bf81f2) (w 0x47c4a289bf150a 0x69c69d80f911be 0x15cc0b383eb1c2a 0x310c6f648df851e))) (q (q (w 0x2da41fc89b901f6 0x4c4758a4f15b2 0xb840f2820f1666 0xa3c0d38a85067e) (w 0xd0c5ca8cba87f3 0x69c69d88df07f2 0x59e2b9816707d6 0x348468e88db1125)) (q (w 0x236a1fcc2e10b0e 0x15ce3c788f11942 0x348468e8cd71125 0x14d246fc2e10b0e) (w 0xf0a4dfc51519ee 0x37ea4e4c39b036a 0xb244e488e991d2 0x265a56ccd3b1c1e))))) (q (q (q (q (w 0x2734176898f00a2 0x3e407d80fd067a 0xd5c0ed81d715b2 0x69c1f581671a76) (w 0x10bc02e89e282cf 0x13441ed845d08b6 0x3e407d80fd0332 0x69c6f289450132)) (q (w 0x274c27684e709aa 0x227440d8871024e 0x243c32c86db09de 0x215207ec1671a76) (w 0x24691416796ce 0x238449f43eb801a 0x13343ae84d2885f 0x24fe2bd842e8ebb))) (q (q (w 0x218442d8c950ef9 0x263e0da8186928b 0x2d024cbc2c91c2d 0x2e525b3c1e30562) (w 0x325607e87e11a76 0x1d8444185831afd 0x91467bc4691582 0x34ec2af80590fd6)) (q (w 0x1fbc3f887e50fbe 0x184c5f24d0f8ba2 0x15ec66b876111c2 0x343c3f44be588d2) (w 0x1fc43ee87ef17ca 0x320a687c0fd1a76 0x28341e14d239bee 0x19343058ccb173e)))) (q (q (q (w 0xd2c28687270e86 0x29343b088e10686 0x1fa468787ed13d2 0x6ac23487ef17ca) (w 0x49c69d8c95033e 0x1f843f887d50fbe 0x283607e8cc101fa 0x284430d838b1931)) (q (w 0x1cb44bd8d3f1252 0x1bcc37c86f51396 0x73a37ac5af0a6a 0x38342994c958562) (w 0x318264cc90f1282 0x128a687ca8505ca 0x335c3a1846f08e2 0x15ec47088eb149e))) (q (q (w 0xcf406e8b988947 0x266c383837d06f6 0x9bc0fc4b9985de 0x73c30e866d0562) (w 0x11c42868a67157a 0xd341a586850ea6 0x189447088eb149e 0x331c3f789e9149a)) (q (w 0x1f7c0938d3b0642 0x2e643f687e50faa 0x157c07e87f1141a 0x268410581c683f3) (w 0x318419d837b1312 0xf0c16382c911a2 0x6ac6f8839b0ee6 0x1f9c09381f9033e))))))) (q (q (q (q (q (q (w 0x335a0fcca0d01fa 0x1fa466087ef13d2 0x34ec5cc87ed03f2 0x1faa0fcc0fd141a) (w 0x17ec486853b164e 0x34ec52687ed1a1a 0x31841cc83430fe2 0x13bc506835706a6)) (q (w 0xd3607e81f90fde 0x2c9e59485471a19 0x13bc1a68a4d0fda 0xd5c63087ef0732) (w 0x1fc40fc834306a6 0x3f650680fd1a76 0x7e650e83a10355 0x22c51a82b51315))) (q (q (w 0x2c4718122869b 0xb94131833d0bce 0x82c50e82e317c2 0x14a471c54519fa) (w 0x26e42cf8793059a 0xd343b788e303ba 0xa3c2a28cfd03ca 0x1e843cb87a71a76)) (q (w 0x37fa4c5c7b30f3e 0x287458c82e50812 0x1dbc3c9850b1372 0x1eb419b89f90dea) (w 0x157c69d828f1316 0x1ecc3cf87970f4e 0x34524c5c0fd0f62 0x1cea259cd3b0966)))) (q (q (q (w 0x6d41e18a0d8706 0x1eb419b876f0592 0xb3402987930966 0x34ec4c582030676) (w 0x1ecc3d087970f4e 0x1e8a4c5c0fd0f3e 0x19f43938a1708d2 0xcec12281e50532)) (q (w 0xf0c17287ad055e 0xa3c0fc8a1d11c6 0x3f43cf87b31a76 0x19f60d589b9033e) (w 0x98c03281a11791 0x1514171856f17c2 0x1cec3d641a18406 0xf0c16683830342))) (q (q (w 0x19f410182c90676 0x6a40d5876f1372 0xa3c3cf898b033e 0xa14165498b81fa) (w 0x6cc57d83c29653 0xf3c1aa81f49793 0x156c2a285bf001a 0x7d42148ae483eb)) (q (w 0x151467e81c518d6 0x1e1a572cb311206 0x167c512874f066e 0x330668f8c691042) (w 0xb9419e80f91c1d 0xcfc0f2834c9a1b 0x6221a6c08b0f4a 0x1dd437a850b02be))))) (q (q (q (q (w 0x1e2c3c8877d0f0a 0x6cc1d18079069a 0x27e43be46f58abe 0xd343c587710f22) (w 0x343466081d30dea 0x2cc44818d3b1c3e 0x60a37ac98b15ca 0xe84686c07702be)) (q (w 0x34560db81d501e2 0x15642b68c4d07e9 0x167c3a783d30aba 0x1f421facd151a3e) (w 0x384268ac8af13f2 0xb9419e8d6d81f2 0x344fc87c89aff 0x35fc6348821144a))) (q (q (w 0x2cc448183f51612 0xfd637a898b15ca 0x2504083810d0d95 0x14469d890f1c22) (w 0x18f45da8db28d97 0xb346fd86ff120a 0x34ec36581f11a16 0x240c0e989b915ca)) (q (w 0xb1c1e183831662 0x262c37a81b707ea 0x21744df87be8d97 0xe0c4dc8ae50d96) (w 0x6dc1fa82c70786 0x37ea365c98b0dea 0x5441b786a91282 0x218c45887d3048a)))) (q (q (q (w 0xb1c1e183830d96 0x1bd40db83f51372 0xfd64c58d3b15ca 0x7d414482850785) (w 0x151467e81c518d6 0x35220facb311206 0x9144418c110a76 0x2da461d890a850b)) (q (w 0x1e1c0088bc9055e 0x36dc3c587910efa 0x6a459889031a76 0x186a354c19f03ea) (w 0x17a4285829912b2 0xcec18f818d03ca 0x3c41d08077055e 0x1b8c5e485af05ca))) (q (q (w 0x227c4fa88af0b0e 0xcea30dc9b9051e 0x1b2e17282af1b36 0x6342f4850b1931) (w 0x289417280f1063e 0x1bd615783b9050a 0x225c1c18aa10b3d 0x2f241e181e10aae)) (q (w 0x240c5988d730dea 0x186c6b9807703ea 0x2cc40fa89b91206 0x142c2f48e0c8deb) (w 0xabc0c6831f0fae 0x2f2417280f10742 0x1bd442c885d18d2 0x1dc4dc81f50c36)))))) (q (q (q (q (q (w 0x1bd64818b311ae6 0x20845e482450d95 0x1bd445188631162 0x240c5988d731372) (w 0xacc5b346cb83ea 0x157c17e82851106 0x193a37ac2450ba2 0x1cec3a98719059a)) (q (w 0xf0c1c188e114f2 0x1bd400682c70c9f 0x1edc3e387c90b5e 0x1b2c64987cd0f7e) (w 0x67c0d281f50d52 0x2cc46b98d3b07ea 0x361a1fac98b1206 0xf0a354c1b300ee))) (q (q (w 0x1aa40db86cb874a 0x34ec70780450592 0x1aa607c81d703b2 0x78c1c583871681) (w 0x1dd412288830e76 0x1e443c5877d0f0a 0x1a42fe83b28deb 0xe92485c0b700da)) (q (w 0xb241e1890b00ee 0x67c0d486f5008a 0x46c166867f0d52 0x854101833f0676) (w 0x35cc1fa81d903ae 0x17444c589031662 0x21046a643f58abe 0x16bc57146a99a76)))) (q (q (q (w 0xd3c0e6892705a6 0x161453386a1039b 0x1d4c39b860b0b06 0x238453c8c990e86) (w 0x1ebc3d885eb149a 0x1e5c3d0879f0f66 0x56c37146f58f4e 0x21062858b8b030e)) (q (w 0x52c09f80f914b1 0x242e0c681870162 0x142c48580f11665 0xf0c70e89b9149e) (w 0x2f824acc1b30c9a 0xe841d18d1f1b92 0xa3c32689591317 0x3f42af83f50dea))) (q (q (w 0xa724acc3211a76 0x202c0f289571876 0xa3c6df877d198a 0x21fa4dfc2af1a76) (w 0x262c59888410ec2 0x4fa420c1b30c9a 0x34d40588be11b4a 0x17ac43e4aa180ee)) (q (w 0x292a584c7611932 0x2c244404a4b8226 0x2a840c6850b0ec2 0x26e459880f11082) (w 0xf0c4ac81a9137e 0x1bd40d9828f1316 0xc8469d80fd0abe 0x2b7a420c3f50c9a))))) (q (q (q (q (w 0x331468f81e51b1a 0xabc4df89b91082 0xa3c326898b0786 0x157c1fa86f50366) (w 0x6a41908d3b01fa 0x145464c484192b2 0xd343b887911942 0x25646f58a4e92b3)) (q (w 0x23a24accd3b17b2 0x382a4dfc8411a76 0x2384297850d0e4e 0x349c6d18c9905fa) (w 0x1f443e487b70f82 0xb1c4df81a51926 0x6dc32683c3055e 0xfd437a884112b2))) (q (q (w 0xc8469d80fd0abe 0x2d066b68cee937f 0x117c21480a50179 0xe944e3828711d6) (w 0x6dc69d828f1682 0x2b8a5b3c3b912b2 0x2e7c5338ae385a6 0x2b5430e85830b6e)) (q (w 0x1d0c3a987370c16 0x14344708a790e4e 0x1f04693814f0a5e 0x1f3c3df87b70f8e) (w 0x2d9c0d28c930fa2 0x1bd459889bf0706 0x34ec07e855f07ea 0x2106420858f0642)))) (q (q (q (w 0x31a24dfcd3b1c39 0x242c0788a25048a 0x26e45278c110a16 0x7941e182af137e) (w 0x1934420854319fa 0x157c1fa86f50366 0x26fe1908d3b01fa 0x289468e87551041)) (q (w 0x2d9e1c183a10746 0xfd4420864d137e 0xa143c549bf9a76 0x25425e4c7910efa) (w 0x172c03b86f10b5e 0x2c24285852f031a 0x238439380f11496 0x28941428c689613))) (q (q (w 0x2f244dc8e231612 0xf0c1578c1113ea 0x150c67e81e5051e 0x2d9c0d481b30c9a) (w 0x1bd4598864d137e 0x34ec07e855f07ea 0x1efa4dfc8410642 0x388c28a87cd050a)) (q (w 0x39c6684b099822 0x66419e814b05f2 0xa1c05e80870f4a 0xabc1e18b41074a) (w 0x23ac32c845f1612 0x33f40f2890f149e 0x25640db864d0a86 0xfd437a8841137e)))))))) (q (q (q (q (q (q (w 0xc8469d80fd0abe 0x1d4c4f783c29613 0x16bc14288e1055e 0x1f443e687bf1a4e) (w 0x6dc58481a51926 0x1bd442089bf12b2 0x34ec19083f50c9a 0x33521fac55f01fa)) (q (w 0x22c68446f58236 0x2a1c68848418352 0x1a9c1d449bf9a76 0x12cc49143a98ca6) (w 0x274c07e876f0352 0xb240d044b387ea 0x12cc4dc81b511c6 0x30da0d0c0fd051e))) (q (q (w 0xa7412180c9003a 0xad44208199137a 0xc840d4808b08e6 0x196447087270abe) (w 0x763128685121e 0x382c29585311bdd 0xbf41d083c3055e 0x1dbc4dc81b5143a)) (q (w 0x23843798727003a 0x68432687b109ca 0x1e843cb83f51a76 0x7607e879f0f66) (w 0xcf407c84c90f45 0x1e4c28a8053059a 0x1e7c3d9801d1bc6 0x34ec3d387970f42)))) (q (q (q (w 0x46c19f401d81fa 0x7d40d0c2030cfe 0x22c4b741f59662 0x1bd42e784dd0f1e) (w 0xabc6df8cc503ca 0x1354147898b0786 0x2a5c48544b38366 0x227c2c380f119ba)) (q (w 0x19344dc898b0786 0x14ae0d9828f03ea 0x50c6a380f105f1 0x169a33fc11b1a16) (w 0x1bc03885cb0b5a 0x2a840c18d730e4e 0x3c4525853111c2 0x173c26e85870a56))) (q (q (w 0x262c1e182af0cfe 0x193425989b91662 0x135414781b303ea 0x2cc40d08ae483eb) (w 0x30fc3c741a1803a 0xc3c0a244b39bd6 0x351c1f682f9009a 0x46c685852b89a2)) (q (w 0x2cc425984dd03e2 0x740fa84d517b2 0x6843268d3b07ea 0x36f40a88c2c8343) (w 0x1fd2471c8610fa2 0x342c2668143095a 0x69447149238236 0x248c2e784dd0fa2))))) (q (q (q (q (w 0x740fa81a1036e 0x761fa84d51a76 0x686447833710a9 0x1ecc3d683370edd) (w 0x6843c141f58f3e 0x1342ce41a19112 0x80c37a83ed0366 0x133419f84d10912)) (q (w 0x7d40d0811b1626 0x25be26a8e1f09ba 0x25bc4e9867d0811 0x3f400e8d3b07ea) (w 0xf0c1668a0c8813 0x6d420482c91426 0x1ecc3d689f91922 0xfd400e896f0f3e))) (q (q (w 0x22da204cd3b01fa 0x173a30dc1b70c36 0x135430d84dd0b26 0x1c4a2c9cb311206) (w 0x22dc43088af0a76 0x21c26e83b310fe 0xb2408d80b70b9e 0x1dc2c9835b008a)) (q (w 0x13544818b311ae6 0x3454430435b836e 0x27e442a43b3916e 0x137444487c5111e) (w 0xd6c2c9c9230766 0x34ec4b78409036e 0x741fa84d501fa 0x342c589852a86b7)))) (q (q (q (w 0x7d426e81a10236 0x68632684d51c3e 0xac43a98a670cf5 0xa1447087650566) (w 0x1ebc2d784eb0bd6 0x1e7c3d987ad0f62 0x34ec3d387970f42 0x14ae15783c28813)) (q (w 0x27d42c38c110742 0x173c67e84dd03ca 0xa3c26a89b90cfe 0x164c0db85430c9a) (w 0x19340d08409036e 0xfd426a801d06b6 0x376200ec0fd1a76 0x66416681e51bae))) (q (q (w 0x1a14482833d067e 0x14e470786ff01f2 0x11cc15a85cc8343 0x2384393835b8af6) (w 0x34ec3d8876f0f56 0x39c60443f581fa 0x1344266833f006a 0x2b82204c11b1a16)) (q (w 0x2f943c045938236 0x6a43c4878f0f22 0x186e00e8d3b1c3a 0x22c2398a3710fd) (w 0x173c26e878f0352 0x9ec56f85df0b26 0x2a144c583c30596 0x377a2c9c1b3051e)))))) (q (w 0x173c26e878f1716 0x26540e88d950236 0x186c26a89030b26 0x741fa8d3b0366) (w 0xb27 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95663820357678),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(14,69822329100303197851213855),(31,516126),(41,2535548808413768843689140559274013),(44,133606435250206),(66,918845935957803149),(80,11678122127),(81,10551929453568162258958),(84,1491007),(98,7895891077219287023672),(102,846853145309238579751365017670),(103,282270278373146871828672757766),(107,102816552321087),(118,1058470170803527855),(126,100611622559769),(129,819738700904062999),(136,118477903405421912725274630),(166,123615100178952994481725446),(167,37783396492988639789695036),(171,163425615864559321056148537350),(179,579420622779519532381589880879),(183,202317387661329),(184,11585073225236054728730),(197,117654388654142),(208,16992008451642626694391360833665692993226723811342),(213,10470228001),(214,516155),(221,80273610948643),(226,91819019944070),(227,94018043199622),(228,98416089710726),(229,124804368777350),(230,2476797177598539945268245632101397246910517682602154147864),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(234,99515601338502),(241,194621209362531),(245,13208413748962376736809),(248,14362001470),(250,579412159044628799751473848344),(251,10847144907794660253702),(252,6973643971367295787032),(256,69823878640316744065187990),(262,819750800968704134),(263,1035923583082487942),(264,1035927981128999046),(265,1035927981531652230),(273,127243279689435022388150280),(277,128104850071694),(278,8375664084311025746090),(292,163425616307353245215308726278),(293,10994736874783114616842),(294,10994736881380184383498),(305,837765199746654346),(306,1053944579064430763),(307,1053937981860438154),(308,70729023428980979902275750),(315,20771641890457787794295341075637968913),(321,108207790133549826729885726),(322,4685652604079615645265570499526703),(329,4612231017210392854588),(330,423372453121941519),(337,128651249950750),(365,500916249595990120877827675837286534676546),(366,480499473734255568198226914068165044748317),(367,215420307252143256309569151002),(369,129207784276138),(373,6789226074625692450961),(378,837769598330101906),(379,1089971177462849682),(380,1089973376486105234),(381,1089973376620322962),(388,127243722429311588778786836),(393,8929075414271926919334),(396,121508719665298),(401,133056342933609),(411,37782879745444551197974545),(422,3732416481539289474336683370733585),(426,1094492919233421465),(429,1657391190238421009),(442,37783396492995787353456678),(463,851283145185796126),(467,6863008549519725232191),(468,86745039725285669549088794),(469,564555066033151200969620537478),(473,8633913981796721483807),(475,129206710657163),(485,29922832695026112912244742),(486,14794739153262386675778),(495,555396320233986056471704803145841553981450),(500,12027664488512367419398),(501,1026919682631073959),(506,8486326516210750701615),(508,7626785243472176737839112221163608),(512,28412671625748202878353425),(516,4908912641791702714434056992702617),(522,64986588856281901023961222),(528,1486246156249423882),(533,102816082641057),(535,4464580491881910616120),(539,93696215411453015573782569),(540,1630361895557636173),(543,129207784546474),(546,34760565381074805980643366),(549,66800826302568819349110920),(554,1040432681274704047),(571,1712272),(572,842273747780124806),(575,111833755728525175682924659),(577,1522263958689046546),(578,1522279351851835410),(581,118211795427475),(592,517249969341432039186687935647780430217282),(593,20605488388509700368824287919824420896),(594,51513710277886982325783510540131491867),(597,8486529193589360418918),(601,5756032735320727863328),(612,232760535594367440815730712598),(613,972895731307823254),(620,837753099548024890),(624,511805451490984385436834557390216818393122),(639,15638077608),(643,120959836577949),(647,15052993575241854238749),(649,17115717207659283387569644421469560846),(661,103366442352689),(671,194620672491619),(672,194621209395299),(673,16242262243),(675,15705358563),(676,16242229475),(677,16443482301),(692,195616893917576365164294520846),(696,102816753819818),(697,113647956303813902884020240),(702,202317388111945),(704,183623744045070),(707,98967590600824),(709,15638249672),(710,15638003880),(713,40380067198792989736081977554917253151),(718,534855084556336815274632355976),(719,133605830852786),(724,1040455773099180166),(732,14020088496555383291949),(733,118207567044679),(735,15906472108),(743,1753174),(746,127005338452137),(761,819723859510845494),(764,13724918087124272185396),(765,1094503917570973879),(766,1053967120931905690),(767,16443654356),(768,16443654324),(769,16443408564),(778,68915671624569631903293594),(785,14094123083),(786,28991799358),(787,14351864145614343323654),(788,1697916440328028202),(789,14499438098204019736582),(790,14647012050793696149510),(791,14315123789751604543522),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,663582),(796,2941239),(797,423388947876921376),(798,3547451),(799,1393961289354206607810573524412768441015271458),(802,3514641),(803,12550750365),(804,153521189446292954884379688974),(806,8929264565456276480169),(807,330785036461155508389659063902673404649519),(808,3383583),(812,3514655),(813,117570471193471488694116358),(814,14499591230488700059682),(815,14647165183078376472610),(816,14794739135668052885538),(817,14499591248083033849922),(818,3187043),(819,120956615057555),(820,3367551376800435427685103380448792050972033058),(823,3350823),(824,3187015),(825,3186987),(826,108206830817305543899406434),(832,20334755902),(834,3547439),(836,133605160050823),(838,309521584144417456451582492706),(839,12987210468604540280864),(840,14647165200672710262850),(841,36573843357957120254591001),(842,217903743633626957657296543758),(843,1058470169058599051),(845,3547447),(849,3350841),(850,170157800717126471842226497721177003540511),(851,3416379),(852,47524241745526771947993938792563343391),(853,1693419988129865753),(854,16241303582),(857,12987052814028199165977),(858,80273610948675),(859,3318099),(860,15436054633),(861,14942313105852063088706),(862,80273610948709),(863,80273610948638),(864,1035908187906162790),(865,15052993570294320398402),(866,1089951383434608754),(868,702641815480746012),(869,56221839824644083232800924),(870,3187019),(873,1612380482799722594),(875,10551929453568162258970),(876,309517049565654143682017091598),(877,3514703),(879,3187027),(881,80273610948728),(883,1040449725516931207),(884,468426043662254128),(886,3514711),(888,1053922586415644778),(890,4381532844222993492391289991405712),(893,117570471175457090184601610),(894,1090000867430719627),(896,37783211930971210739318816),(899,12685107230),(901,102816283861146),(902,2028404386284037923464322595741730),(906,12987052815129657335881),(907,13651153631026661179442),(908,3416427),(910,3481963),(913,1058448728514674830),(914,396364600662482975),(916,8633913992245169733770),(917,79168125919262),(918,3481969),(919,93694961032856553415655455),(920,5436063761),(921,1693419988130259000),(922,3121523),(923,3416435),(924,8670811983992216232071),(925,3948026603128125538351),(926,1544798451580682290),(928,13577366652532061610064),(930,8412710711340798935190),(931,102816753819802),(932,10201276503),(935,1026919683100868776),(936,4237642504136466479389822913818292476390613026),(938,4612208494814343708732),(939,4612167955270737575996),(942,968390482211307670),(944,50583441104958),(945,117657945710681),(946,4612208495364099768382),(947,28186492990),(948,28454928446),(949,8633923006042299809964),(950,896341737088615979290546528272),(955,8633918497494601515146),(972,684627416971264024),(978,5571340082712265613326),(988,1053958323832209555),(1003,4612167955269932269616),(1018,116560246309013),(1020,819735405792378934),(1022,837749804301860922),(1023,133605831188693),(1025,80273610948686),(1026,129208052834443),(1027,963869287847886934),(1029,28454928443),(1030,125903880405126),(1032,14020088512500852416604),(1034,16617114724944771795730637837180223498),(1036,13356433585953380851754),(1038,127001244287006),(1040,98967590600828),(1042,1094492920508293259),(1045,828762948562706567),(1056,50184158065644464861394410762706083857),(1075,1058471269308424255),(1089,4612167957469895024682),(1090,3468267142023601274906),(1116,1504246261309063238),(1117,183623744045126),(1118,196819561537603),(1119,196819561537571),(1120,125359158403281),(1121,91276186993368266130579473),(1122,3383655),(1123,126454038577241),(1124,1035911485299957849),(1125,3449209),(1126,3088753),(1127,8966144542254990459048),(1128,8412557571359201697937),(1129,1026940026482163865),(1130,36574286111356581564579872),(1131,36573843389496612975214624),(1132,36574286111354382004453408),(1133,1693419988130259032),(1134,2892063),(1135,40213812289747434693226353427504365630),(1136,27716730942),(1137,3772983803527779890799270231801887),(1138,1504258906229694538),(1139,4464634535077439062072),(1140,702613224822390816),(1141,423386748853665824),(1142,36573843430029008950460454),(1143,16443408569),(1144,126453501706321),(1145,9664339998),(1146,3481959),(1147,1058472918575866025),(1148,4464634540575399854136),(1149,1040456873416392902),(1150,1026940026280878283),(1151,37783175037483061575385118),(1152,1612355193965133894),(1153,1094475876802961555),(1154,3547423),(1155,91277699689437103546294314),(1156,1094477526137757846),(1157,20097744033825811472667717183574595084130407677983),(1158,1094478076094898346),(1159,28723363902),(1160,1906700021514556485133593624100878),(1161,1058439924568932382),(1162,101167351095319),(1163,1585318751786704913),(1164,1040450275608043655),(1165,91277847263391892245962766),(1166,827035228849715896124080259102),(1167,1044962120431952007),(1168,1094477525801844870),(1169,65289927187904618030137497),(1170,837771247731761298),(1171,14020088512500382261301),(1172,1657391190573965353),(1173,118211527385238),(1174,37783396456964789767815206),(1175,8670911061535019360395),(1176,1062978716488294539),(1177,91579599102934788543299598),(1178,133605831155922),(1179,127008761110703),(1180,103914385932346),(1181,1393961290683434593691365431811998123836047389),(1182,64683287382103687386611744),(1183,4464575988282283245624),(1184,3514721),(1185,3481935),(1186,69520097465206624779436057),(1187,3449143),(1188,232760535631260920716745457686),(1189,1089988765688963158),(1190,309521584070562934958024007697),(1191,86322065752122),(1192,80273610948732),(1193,170161290407195015609613930756355599433762),(1194,133605160050886),(1195,3481903),(1196,4908798741332273542626709105664031),(1197,12507189738243388162054),(1198,1089987120784113843),(1199,777500098112323832210052841531),(1200,2810167),(1201,3449175),(1202,2810143),(1203,102266259095598),(1204,3383639),(1205,391856603189739542),(1206,10588710351726105116694),(1208,968375087236792467),(1209,792729753295659147),(1210,995413729242972310),(1211,117659958714422),(1212,1058449279075877039),(1213,3416445),(1214,297135834677144667480610062360),(1215,98967925784622),(1216,14315123807345938333762),(1217,1022416083339305128),(1218,93695994050526330485137430),(1219,16309330098),(1220,103366643826827),(1221,8670820997239321985181),(1222,118761685434515),(1223,8117414155484147122321),(1224,1062978718233223343),(1225,1670892643272114214),(1226,100616656593031),(1227,569521333742904006832557506705),(1228,2892111),(1229,1094477526137757831),(1230,2744607),(1231,257522661258232982507863982102),(1232,846779546430840979),(1233,810743601982406702),(1234,11677450286),(1235,1044962120432017583),(1236,10335526995),(1237,1612355193964904486),(1238,37783212025555599678210098),(1239,127008761258150),(1240,1053905541636317214),(1241,133605092581515),(1242,232759023588511171590498803726),(1243,7563885732483294199948),(1244,101166680875153),(1245,842269899086766219),(1246,3468267126628559273998),(1247,8633913981796721868847),(1248,842274297670213779),(1249,28412671625748202878320657),(1250,117659421843502),(1251,129206173802669),(1252,842274297200484497),(1253,3383659),(1254,68915671629080378624622727),(1255,101717040799896),(1256,968374537145409671),(1257,14362542169),(1258,3449203),(1259,6494024117452704669832),(1260,3383667),(1261,95),(1262,819743103312715800),(1263,299616552599068435315392135216),(1264,1697925786780926012),(1265,2028448957264014187361744988487686),(1266,128107534688406),(1267,13208332681418425950255),(1268,7852679198),(1269,36574286205938771480215602),(1270,91277847263391892178780174),(1272,977380085656101010),(1273,977373487780929670),(1275,684613667639451678),(1276,4612167936026263937053),(1277,1711436585663037469),(1278,202317119225873),(1279,24763940923),(1280,120960373448851),(1281,842269349196808334),(1282,6235720152578331345032),(1283,2535600817311067803251364384333858),(1284,767575416430541658444316205106),(1285,133049028091982),(1287,7416487435123968778406),(1288,1711436585058926652),(1289,1094503364593860777),(1290,133605092835482),(1291,1657393389530382384),(1292,3449191),(1293,118211594215559),(1294,810742502202212376),(1295,396360202884530208),(1296,128657626120396),(1297,100615380688935),(1298,1053941280395296874),(1299,7932924206094562181166),(1300,16616688732438838669006218255830958086),(1301,14764630043),(1302,6383294111765882896523),(1303,1094477526070509718),(1304,1094477526070542490),(1305,102815948423322),(1306,1585318751786762257),(1308,133605160050838),(1309,8412683683694915035271),(1310,423386197889638425),(1311,133605831123098),(1312,118211594494102),(1313,14094540954),(1314,86441406115155582617075737),(1315,1094503917235429559),(1316,133056142303399),(1317,828762948898070675),(1318,37783396492988639521259576),(1319,423388948413792288),(1320,16443408573),(1321,1630371791766306890),(1322,562984040429494289),(1323,1094476426558980268),(1324,3468267126628559306774),(1325,12987052815128784871456),(1326,1914089222441812010),(1327,1026919682631098536),(1328,86441664356061815668711446),(1329,36573806496004065898790937),(1330,6789226072974478663818),(1331,14942425704639981224002),(1332,11677605934),(1333,129207784259723),(1334,118211594469399),(1335,202317388120143),(1336,8966176068551893532811),(1337,53198639701270538600153223),(1338,120956614992011),(1339,129208119345182),(1340,27918057534),(1341,4612109405175033364509),(1342,129207784677578),(1343,55616491349509745386070151),(1344,1855551773738893372),(1345,127558852821127),(1346,8486331036855090659496),(1348,3468267141473241481242),(1349,1094503917571113162),(1350,15975159621249294188566),(1351,3468267139824309649430),(1352,118761685926023),(1353,37782916756028488824389661),(1354,4612208495364770857040),(1355,8412710679451136041097),(1356,262474119626695491017844785186),(1357,129207381934285),(1358,36574286156393677350109216),(1359,133605831114962),(1360,175864869012105885234793904797180189584063640760328326),(1361,1094473677444317352),(1362,232760535631337505000222089233),(1363,26599282932372098632523790),(1364,8523418197380820164758),(1365,115462278439051),(1366,118761685827607),(1367,102266258841655),(1368,4243174508307478405146),(1369,1040450275608019079),(1370,96768768532615),(1371,1089975025887764626),(1372,8929066404872709161106),(1373,846779546028187787),(1374,309517956149306867213540851746),(1375,202322018631760),(1376,4612167960768430080062),(1377,1657393389530579024),(1378,118761684885527),(1379,118211594076231),(1380,118211594018951),(1381,14462706768234112671750),(1382,6775131975356348764950071230414920),(1383,127558852821031),(1384,183632065585166),(1385,1058449279075721355),(1386,13873608934620693921833),(1387,1089992070465749194),(1388,3793266208897903652165846774833174),(1389,129205167038618),(1390,1666456664482406450),(1391,129207784317098),(1392,8486470663287348846742),(1393,4505254168113135039341533031778151344304881698),(1395,1044962121573015718),(1396,12322848430735546228806),(1397,67963555842068352477073370509482319890),(1398,114861530230041754171211821),(1399,202318528970829),(1400,113643639274789055085912152),(1401,222108463186019),(1402,63144374267366975972841018894749884426),(1403,1657393389329047629),(1404,111611974123661),(1405,1026924630164873355),(1406,14765211723),(1407,1040449725516685447),(1408,62871706699349633019265160),(1409,1053963272775221386),(1410,1094477526137757862),(1411,12987232991552559890462),(1413,125359158263965),(1414,454634856505791655805331191643960242651202),(1415,8560329705972183711912),(1416,8929061901822569136274),(1417,1040450275608289415),(1418,1026919682966642856),(1419,73450914551760238665187532),(1420,133605428011155),(1421,120960708747411),(1422,8929070911221921120426),(1423,391857152744218649),(1424,2028384577127457100133599765872650),(1425,122406174417886809864421391),(1426,55616823422429918951276689),(1427,73450729890642175456633005),(1428,1067450430144184464),(1429,73450582312183234219262006),(1430,1058448728850235531),(1431,1002846284386229907804389965890),(1432,1040432681274515591),(1433,54408008319276089298370592),(1434,1026935627563204762),(1435,68915413352140950373449874),(1436,1657393389530579023),(1437,950361788171845811),(1438,53199119357155448965939336),(1439,73450729886136926427529384),(1441,117654657196118),(1442,8670987639222433071242),(1443,963870386016665623),(1444,792729753094529159),(1445,3984920106667969085457),(1446,1026931779137937562),(1447,13651153627726985224245),(1448,14020088512500852293692),(1449,247614002861602096447494873094),(1450,1094503914618151051),(1451,1026942225639629000),(1452,1094493471136735379),(1453,133604220297363),(1454,14564376781),(1455,128107669012692),(1456,851282596369686674),(1457,1094477525197996179),(1458,819754100107386934),(1460,1179729),(1461,1040456873416532166),(1462,3837346154078292672529),(1463,1657391190238691376),(1464,8965964399367460831366),(1465,6678442016945235722380),(1466,101167352037427),(1467,111063292403859),(1468,1094498966547349654),(1469,783714855579664412),(1470,37783211903933668177215517),(1471,4103507277820041862967444893888667729357242402),(1472,1693419986250702873),(1473,309521584107551009145864208432),(1474,708157923277918347322682761238),(1475,1022435325195247754),(1476,116009685147786),(1477,129201945378909),(1478,12214452287),(1479,13557252189),(1480,7969961829223346929810),(1481,129206173704365),(1482,423386748786556960),(1483,1058448728716075162),(1484,1094477526137757726),(1485,1094503917571096746),(1486,96218408689806),(1487,309521583849251543470790049826),(1488,100059182391311),(1489,123615100291544634567647238),(1490,14020088496554242416693),(1491,102816485294234),(1492,1035927975088218151),(1493,569507430690109531080629567622),(1494,815237854619844742),(1495,100059182276633),(1496,601708682934567744636454338728),(1497,792729752825897095),(1498,94904624722236330264117295),(1499,1094503917571219669),(1500,13873041483265863245902),(1501,1044962122311000233),(1502,120960843423898),(1503,1094478076094881962),(1504,540483638237052960),(1505,1094478076094660755),(1506,851280396406726710),(1507,8117414157133615882380),(1509,12214476854),(1510,7708187196958688130282974318657616),(1511,1040428282691272873),(1512,129207381500043),(1513,103366643761299),(1514,963870386016215063),(1515,101716369547318),(1516,10470162465),(1517,73450914538248339331809434),(1518,73449143448126690331115582),(1519,8633913996085943459883),(1520,8707921672960638042284),(1521,15975159617400802197518),(1522,37783396438945443992952894),(1523,6899906535768877908119),(1524,98416425255046),(1525,133605428256915),(1526,8966135548799832473746),(1527,14020088509751536091181),(1528,968389380887666823),(1529,1035946125889290374),(1530,1035946121862733958),(1531,133605831139506),(1532,133605831139509),(1533,8966135551548611543186),(1534,8929066404873044705419),(1535,1040432681274695830),(1536,788210208669253766),(1537,8523413684433464967302),(1538,15906611372),(1539,8523422700980582056135),(1541,837748699420827695),(1542,544755279439118145865691332752),(1543,1878064824006098994),(1544,3468267135425726201894),(1545,11437499272096421175334),(1546,13060772240176380764199),(1547,792729753027223687),(1548,37783175096035906192629802),(1549,1058470169796755610),(1550,127008760782983),(1551,13872514559911175979064),(1552,1040450275608436886),(1553,128108541436054),(1554,1040455769877831815),(1555,73147908202978552159813771),(1556,1089992620221554834),(1557,9003105565702706249862),(1559,995347200601473056),(1560,584376614251204040031361687691),(1561,1711436585663029308),(1562,1089975026156200082),(1564,13651113095330943262770),(1565,9664061455),(1566,100949106390486919353589774),(1568,1657381842778980369),(1569,28412671625756449282711574),(1570,12617969311018801094687),(1571,34760565381074806249078826),(1572,102265051004955),(1573,12987070829527897997341),(1574,134156727894231),(1575,193520221151264),(1576,1053945129424298158),(1577,1058442130840731787),(1578,1089968428347703312),(1579,8929034874177625145458),(1580,1026919682966675591),(1581,8412526043962652614802),(1582,37782141952244445815889934),(1583,8412526042313250930856),(1584,98967590600734),(1585,819754099772031039),(1586,792729753094414482),(1587,12483739711),(1588,837768498281513018),(1589,129758144512139),(1590,846779546095444138),(1591,846779546095444141),(1592,56826413414915840278855710),(1593,12416393279),(1594,963872585039691799),(1595,842269899086971035),(1596,810742502202146832),(1597,1035926881885814886),(1598,1089970077414260850),(1599,109415904089295917333446763),(1600,37783396497499386980827192),(1601,133605830893746),(1602,36574286102333437243555865),(1603,1094503917571063974),(1604,1094503917638443174),(1605,1094500068206264470),(1606,65289410570967669760229511),(1607,837755302798901281),(1608,85772108242972),(1609,10469998625),(1610,122105197364106410368237602),(1611,224308023312483),(1612,37783396497492239417278526),(1613,8966153565944704819334),(1614,128656954572938),(1615,8929278042715825545322),(1616,1089950282781990928),(1617,309521584107316793922929532953),(1618,3539006),(1619,819711762869313590),(1620,8486321992267675230262),(1621,435806883542358030672054009992),(1622,1094492917286953099),(1623,1657391190574424112),(1624,65289410570967669760229521),(1625,7969898747490334834833),(1626,27716730939),(1627,120960373448861),(1628,15638143144),(1629,8928647518424142430264),(1630,13355929156955920621615),(1631,1094503917571219657),(1632,40380046916382176752813108950634717215),(1633,96768768655499),(1634,8929061902373466046630),(1635,10201276446),(1636,93694961032856553415557151),(1637,103915124400158),(1638,70730536080009972552138919),(1639,6936818041062713122950),(1640,14094123101),(1641,896308694488260742),(1642,4381532844222440085561630317002896),(1643,4464634540025644253246),(1644,13208386729564038815782),(1645,68916151262428048192077964),(1646,65288783476248604570755208),(1647,100059182276625),(1648,1585318752055197713),(1649,85771571306524),(1650,73146875104243433854066857),(1651,96768767614991),(1652,833266548055834670),(1653,599232499111751435999570624679),(1654,126452159406151),(1656,56630687883294),(1657,247605237042488134778759692312),(1658,103365905481785),(1659,11419330891918729960611309248981568744267188756522),(1660,8412566580757278351528),(1661,792729752087707787),(1662,127008760987814),(1663,846807205722264854221115834390),(1664,8966176068552027988146),(1665,846779546229465235),(1666,8633918500243850543278),(1667,164713282643592123120496281013406914592793),(1669,968375087236792473),(1670,6936696433976766767243),(1671,601708379116548728304499490846),(1673,1026940026146660506),(1675,73450729886136926427553966),(1676,8375655076012326510764),(1677,16242221173),(1678,1089970077414260853),(1679,124806650757288),(1680,8412557571359201657000),(1681,8966158075593995247784),(1682,133050571571281),(1683,1089956879851757596),(1684,93694038682141518159069203),(1685,819684821075894287),(1686,1711436585662644269),(1687,1058442681200525451),(1688,777516413555760094553181634604),(1689,1099011912090706067),(1690,15906209933),(1691,14905496164052754554914),(1692,56826413405903691610931334),(1693,516143),(1694,6125867125761139547940346212507662),(1695,13356005718149585920047),(1696,56826413437437686773571754),(1697,1094477526070567051),(1698,972895731106341011),(1699,118761685672083),(1701,6936696433977169379421),(1703,69288544881103632464085666617761267746),(1704,3383358),(1705,6126025544605040431963892701560870),(1706,65972778180623),(1707,193522100305952),(1708,599233709660614266402460123174),(1709,12618523254323059023903),(1710,1540282755446235158),(1711,708130115142863273691581767702),(1712,129207784399023),(1713,5801001905668814834171443130130457),(1714,91276186993368265862144017),(1715,31133308122215975332732942),(1716,15369650290),(1717,123617129618052973334986786),(1719,101166882226237),(1720,15053106169082238533698),(1721,828762946549137542),(1722,134702188167317),(1723,63170838709404949778464800),(1724,206716307021912),(1725,222109000056931),(1726,569509244484586243007020089446),(1728,10847144907794660253719),(1729,53198971783200660266270860),(1730,1040455770481934478),(1732,4381530368342877992106098368331910),(1733,6789122479188201242713),(1735,963870385950048399),(1736,55617266144289887205113992),(1737,86322065752142),(1738,65288783485260751829147798),(1739,71032915140395815497171094),(1740,65288783467241405047554195),(1742,13208332681419566997542),(1743,1094478076094881946),(1744,128651249950798),(1745,8412526040113757782044),(1747,460566893770466156751975751816),(1748,6493974569610265067601),(1749,767579650770305587601245257750),(1750,156546505898354161178027518096747805097990),(1751,837755296490463263),(1752,108203104088588605979025455),(1754,13872987473606244515896),(1755,85771570913311),(1756,8782639913524531851987331699654670),(1757,1094498966950027442),(1758,6862891422935876370463),(1759,99517682008208),(1760,102258474082319),(1761,1657383492113530910),(1762,460546036331594454954756259854),(1763,79170072092719),(1765,10551960980964509982742),(1766,8671001163215454716076),(1767,61359479320016439129260172),(1768,9664315425),(1769,125903745327135),(1770,129205167038621),(1773,1058457524204880006),(1774,127008962789574),(1776,6641625096038660710431),(1777,85772107784223),(1779,102264782659642),(1780,10201563225),(1781,10469965917),(1782,10469744718),(1783,1585350638027112480),(1784,10200817681),(1785,10201727009),(1786,15704367182),(1788,10469744721),(1789,1585352837050335264),(1790,465519862336850895076083253388),(1792,12550774923),(1794,846777896626552977),(1796,8929075406574271570034),(1797,7464236255726741517752486557253666),(1804,1094503915624751258),(1806,648570029293944864),(1807,70729023284835547873665055),(1808,113647956303820502168436764),(1809,1053944575707963435),(1811,73148646198841741694402654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569749 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34ec61d8b690341 0x14543b841a197b2 0xd361a68a4f0f22 0x83a0d0c5930341) (w 0x83e268833f006a 0x36f426e81f10236 0x186e26a8a85059a 0xcfc24482290b39)) (q (w 0x238a33dc11b099a 0x186c33d85cf09ba 0x164c5ec81a109aa 0x741fa8d3b051e) (w 0xb2c13d8ade8343 0x1e022c9c98b0786 0x8ec420829f0132 0x75c66282e303ca))) (q (q (w 0x25640d9859303b2 0x243c32c854907ea 0x68469d86250d0a 0x12ca33ec28f003a) (w 0x34ec5ec86a909ba 0x1e3c11d88408967 0x75c26e82e30cff 0x12cc0d985930b9e)) (q (w 0x1a1433e84d50812 0x152448786250cb2 0xfd469d828f0342 0xb9450e41a1803a) (w 0x16dc2be43f5950a 0xd3c34f8661079a 0x236c21785f50bee 0x1c9c2bd8aef0e86)))) (q (q (q (w 0x20943cc457d91c2 0x274c3448b591bb6 0xfd410a857d09aa 0x1e5c3d383211372) (w 0x164e3d887ab0f42 0x1e4c02989151b95 0x1e843cb87a71bc6 0x1d442d68be08cfb)) (q (w 0x17ac66b860d09ca 0x164c2a487af0af6 0x1d4c32c867d1372 0x238448787270e86) (w 0x1e7c3d987b10f56 0xa3c3d387970f42 0x68400e80fd1a76 0x347c6e6874e8b27))) (q (q (w 0x2da354ca8505ca 0x275c03b80c1125e 0x265402282c91ae6 0x26e40db89030d52) (w 0x1ba62bd86e88e27 0x36f2389c28f0e25 0x1b2a3c0c7d1034a 0x1b2e0ec81d70592)) (q (w 0x271c2148a651b9d 0xa1e16383c3050e 0x1c4c48186cb0d52 0x164c0db801d051e) (w 0x33ac66246a98342 0x1bc0c148e3950a 0x3c4171826300ca 0x369c17149158742))))) (q (q (q (q (w 0x245447180450592 0x24be2a481b71372 0x2646e08c4906e1 0x8ec342863d0536) (w 0xf0c1578adf0c4a 0x2a1447182cd061a 0x1aa42a4892f0d96 0x34ec1478593036e)) (q (w 0x7d40d0c1a1003a 0x193a0facd3b01fa 0xfd41b8c5af0592 0xa3c0fa89b9036a) (w 0x1eb43d9879f1a76 0x7d600e80fd0342 0x1e4c33e81510751 0x7d460c87ae8753))) (q (q (w 0x1eb43d582450752 0x68407e879f0f66 0xcdc3c441f5803a 0xcde42d88ab114a) (w 0x1e2c1d4c5af195d 0x1c9c1ad83f58f22 0xf0c157833711c2 0xb946608e1f0746)) (q (w 0x164e0d9828f150a 0x193e3be873b0f15 0xcfc0d4808b0f49 0x1c9c157822507ea) (w 0xd6c327467d91c2 0x1c9c33e83c30706 0x284c70f82cd11c2 0x164e0d98593066e)))) (q (q (q (w 0x1c9c1c1852b195d 0x224c2d788e10e76 0x1d3c5128c691042 0x2a1416682e50b0e) (w 0x1cec452464f851e 0x1cec45746a990b6 0x25540b347a590c2 0x116c61e84d507b6)) (q (w 0x204c44a887b0afa 0x1b6c39d88b110da 0x59e3d286a9121e 0x218c42e857b1581) (w 0x117c35487a502ce 0xe0c05b80c1010e 0x7441e182cd00ee 0x265402282c91426))) (q (q (w 0x26e4481864f042a 0x34ec19081b30b26 0x7d40d0801d01fa 0x224402987ca82cf) (w 0x216c455880f10d6 0x21a402987c88b27 0x31a4410854d1012 0xd32354c2cd0e9e)) (q (w 0x7469d828f0c36 0x1e960b38bd903ea 0x196426a867b0965 0x2f643d2890f069a) (w 0xd360b381f51a76 0x22ac45289f90f95 0x184c49444b390b6 0x22fc45e84a30afa)))))) (q (q (q (q (q (w 0x15ec46d8a4f1af2 0x174407e83210c36 0x23843a18727051e 0xecc25987671432) (w 0x7d41a681b70d96 0x740d08d3b02ce 0x1f3439d87be8767 0xf0c1c183b3034a)) (q (w 0x2a14166864f058e 0x59c1a681b70d96 0x68400e8d3b051e 0x14bc485416783ea) (w 0x22944088a170a16 0x1d4c39388ab114e 0x173a1a6c2af11c2 0xece26a84dd0812))) (q (q (w 0x327a204cc2f1215 0x64454444a38b5e 0x218c31286851236 0x236c25188b11c46) (w 0xd341d98409195e 0xf0c71382af0596 0xb340ee83a101e2 0x6cc1478a8511c6)) (q (w 0xd3647087430e4e 0xcde19b835b0ed9 0x229c45285eb1865 0x174c45a44099156) (w 0x236c45f85630afa 0x35e43b38a190af6 0x357426088e10e86 0xcf468580f90b9e)))) (q (q (q (w 0x15f648786ed0642 0xbe419c80eb027d 0x389c1d984090afa 0x8a411283c30706) (w 0x76410a8cc503ca 0x6cc4708753069a 0x68407e8d3b051e 0xd360b381f5003a)) (q (w 0x29e43938719066d 0x68469d89bf11c2 0xcde1a68167003a 0x2384379861b1bf5) (w 0x6942988e208afb 0x1d0c2bd85cd0afa 0x12cc15788e10e4e 0xb3418683c30f02))) (q (q (w 0x6dc3658a8511c6 0x7d40b3834d066e 0x740d08d3b051e 0x11cc61d8dc4803b) (w 0x59e69d872b0ee6 0xd5419f82030e9d 0x1f820d0c11b1a16 0x6843f184dd19ee)) (q (w 0x34ec3f781671372 0x3f43ca87df0fce 0x17442af87f10fca 0x1f7402c87eb048a) (w 0xe343ab4167803a 0x1fac0b387b50a2a 0x1f743f88d3b00b2 0x2ca448e4059803a))))) (q (q (q (q (w 0x202c4a18957051e 0x6cc1e182af0fba 0x3f43ca864d1996 0x1bf20b3c01d00b2) (w 0x2a840c1818d180a 0x3c452581d5122a 0x1fac0b389b918c2 0xf0c59882af050a)) (q (w 0x34ec14781b31996 0x1f743f880fd0f2a 0x59e02c864d003a 0x1ed428a838d11fd) (w 0x34ec02c87ed02ce 0x16600e87dd0fe2 0x1c4c68783710fd5 0x1c9c1ad87731372))) (q (q (w 0xa3c0d987ef11c2 0x1fc407e87951a76 0x7402c87e90fba 0x343c481828682cf) (w 0x28443b987eb0d96 0x1c9c3a98b0706b6 0xe343f788e10de6 0xa3c0b387b50a2a)) (q (w 0x1fc407e87951a76 0x7402c87e90fba 0x27a41d98cd682cf 0x3f43ca828f0fde) (w 0x1fa469d81670fda 0x19a200ec01d00b2 0x1d4c49489270c7e 0x1c844e586850e4e)))) (q (q (q (w 0x1eb412285af1a7e 0x157c691853b0a8a 0x1e5c3d38d3b0642 0x287413587b10f42) (w 0x1e7c3d9835706a6 0x16607e801d06b2 0x88c14e80150071 0x19040e781e90566)) (q (w 0x183433186bb0bee 0x1394275835b15de 0x10bc39387430d0a 0x15ec47086250ece) (w 0xd0c69d80590f56 0x1ec43d087970f4e 0xd5c1a98a1d04d6 0x3f400e83590f66))) (q (q (w 0x299c5718abc8073 0x1d4c2f5814f0c3a 0x16653c873711c2 0x59e0e78abd165d) (w 0xe1c49385af00b1 0x18342bd858502ce 0x139427587430ea6 0x1ebc2f58a4d11c2)) (q (w 0x1e9c1a18d3b0072 0x9ac3d887a10f2e 0x1ecc1ab8353143a 0x3f400e83590f3e) (w 0xe61ad87ee803b 0x1d9202cc0fd0f61 0x234433f41a18b5e 0x5744c483c306fe))))))) (q (q (q (q (q (q (w 0x227c1ac839b0366 0x7d66f58d5683d3 0x1bcc32c868503d2 0x1b8c470890f0c4a) (w 0x7469d89c11662 0x284a111c05906b2 0x266c59f81c516aa 0x1e3a142c2ef160a)) (q (w 0xcfc46881e51aca 0xabc4ca8117150a 0x6cc0f483c30dc6 0xa3c1ac89c10736) (w 0x196434281f5113e 0x238448786250de6 0x7469d80590446 0x23444c486e280b3))) (q (q (w 0x1e3c1cd89c91662 0xd644e0889f0fa2 0x88e4cb89c883d3 0x7a444f87d10f1e) (w 0x6940d487b106b2 0x7407e828f00b2 0xdf40ac879880b3 0x7a6177899b1312)) (q (w 0x21040b0823b0c29 0xc40ea42879a76 0x80450e8d030676 0x1dbc4e489b911a2) (w 0xa1e1cd87a9050e 0x2440c5848102ad 0x175c2ec8013023e 0xb345f489bd14b2)))) (q (q (q (w 0x80c100833b01f2 0x1e5c1b1828703ae 0x19640b487a10f52 0x1cdc3128685121e) (w 0xe6c0f487af14f2 0x62e07e8d3b003a 0x11ec143c50b196d 0xb343d685d90342)) (q (w 0x1cdc0c5898915a6 0x7a43d785eb14f2 0x3f400e8d3b0736 0x2f743a48a4e8317) (w 0xa3c17785fb1426 0x37ba0f4c01d1a76 0x1e4c28a88e10de6 0x16469d818b066f))) (q (q (w 0x1dba0c5c0fd0f66 0x2384393835b0446 0x1ea400e8d3b051e 0xcdc111c0fd0f56) (w 0x1ecc02c8d3b0316 0x5843c9418b81fa 0xbbc0f4837d0a2a 0xd5c50e83990f66)) (q (w 0x7407e818b06a6 0x95c5e9879883d3 0x253c1be433795a6 0x33f41aac335069b) (w 0xcde1b183370a86 0x1e4c28a838f029d 0x18342c28167066e 0x13ac3a187531626))))) (q (q (q (q (w 0x238406284d509ca 0x7a43d785eb149a 0x1e5c3d380591a76 0x9ac1a187b30f42) (w 0xd4c1ab8a1d0732 0x59e07e801d0316 0x2c9c3d785eb11f1 0x59c3d5857b03d3)) (q (w 0xd4c1ab8a1d0732 0x7469d818b0686 0x59e07e87b300b2 0x82c517802b14e5) (w 0x378450e879900fa 0x3144509815d02b2 0x67c17785fb06fa 0x378c1cd81a90ede))) (q (q (w 0x26240188d388317 0x26e446882010676 0xcda1b8c39b0786 0x31450e84d51626) (w 0xd0c1a98357149a 0x62c3d785eb06e2 0x6a43b787b30f52 0x3166f1839b033e)) (q (w 0xd4c1ab81e91439 0x1eac2bd82230686 0x59c6f1839b018a 0x3f469d828f0f66) (w 0x347a062c059003a 0x34140e2859f1a86 0xbbc2fd8b051426 0x9540ae8a3282cf)))) (q (q (q (w 0x7a65698d728317 0x6840ae80771a95 0x208468e8a251ae6 0x8c42b742238596) (w 0x57400843378406 0x9ec14e8a330116 0x189434282231372 0x31441cd83c3055e)) (q (w 0xcdc67e81e5051e 0x6cc1e181e90a86 0x88e1ac89c10736 0x270423c8b2d1ae5) (w 0x7406283591662 0xece28a87c8866f 0x28946b981a1001a 0x2042259c8211a3a))) (q (q (w 0x1b1436486f10a2a 0x1d4c2598e0112a2 0x88c19b8c5111c2 0x2cc414789c102ce) (w 0x7402c80c506b2 0x137456c43379a76 0x80407c811b0b9e 0x7419b81d703b6)) (q (w 0xcde062835900b2 0x28943a783b31021 0x1e221d9cc7d1042 0x664045857d87ea) (w 0x1a3c49e45d38296 0xa6a30dc8e10de6 0x1f246d1463f9266 0x23ac23985728c83)))))) (q (q (q (q (q (w 0x223a2b9c8e10e86 0x13743c187c514aa 0x29f456b464d8ae6 0xa12327c3d50846) (w 0xb2a142c3591382 0xf0a334cadf04ae 0x83a33dc39b0366 0x19342b9811b09aa)) (q (w 0xd64334867b041f 0x9846b9467f8a92 0x75c4ca82e30d1f 0xd644e0867f0d97) (w 0x174c30a467f8a92 0xabc16581df04f6 0x83c14783590cf6 0x1964470872706b2))) (q (q (w 0xcdc142867f121e 0x34ec00e8059018a 0x23c450b420f851e 0x19f44558d7d0597) (w 0x27041cd867b055e 0x19fc470872706b2 0x7402c8337050a 0x83c4ca828f1a76)) (q (w 0x12b40a245d3818a 0xcfc26682290b3a 0x19342b9811b09aa 0xa141ac820f0ba6) (w 0x7402c80c5066e 0x362a107c28f1a76 0x7a41fc81170076 0xd644e0839b1372)))) (q (q (q (w 0x248c5a144ad836e 0x224c2eb84d509ba 0x234462b8d1d07f2 0x6dc1ac89c1058e) (w 0xb8a1fcc2e1059a 0xfe41e1839906e6 0x6dc2a48359095a 0x289461c889286e7)) (q (w 0x26e44688c571a3a 0x12b617082cd1392 0xecc1fc83990785 0x2a141708373095a) (w 0xdce0db83591382 0x135426e892303e1 0xdcc164867b11d2 0x1d4c39b820f036e))) (q (q (w 0xd644708a790e86 0x34ec00e80c5050a 0x7c602c8337051e 0x3812107c9c10d95) (w 0x1a405b42858732 0x19ec5388db700c6 0x2cfc68b85470452 0x71423c81670b3e)) (q (w 0xbbc582899b1382 0x88a0b3c19f06b2 0x19a2111c3591662 0x15243c483f5041e) (w 0xabc47087270446 0xd6469d8bd90cf6 0x3140f881670352 0xcde147801d00b2))))) (q (q (q (q (w 0x173c2bc84dd0c15 0xb24022811b0472 0x1d0c6d182010406 0x349c59888e108f2) (w 0x34ec11189c10f92 0xa3c02c8167034a 0x7c40cf8337050a 0x80600e80c506b2)) (q (w 0x15ec4e48727157d 0x224c3e4853111c2 0x34ec5428d2111be 0xa3c00e819f050a) (w 0x349c1c187548447 0x19ec1e187cd1926 0x152411182c9041e 0x6940b383370402))) (q (q (w 0x3141ac81f1033e 0x7469d828f00b2 0x3160b7878e80b3 0x31ac13086fd06fd) (w 0x1fa42d68b310d7e 0x1c9c3f5835b0b96 0x1fbc23988e10fae 0x1dcc38389c10e56)) (q (w 0xd645cc87f11a76 0x16400e80fd0f2a 0x2a14598847882cf 0xf0c16488d118c2) (w 0x6dc14287071382 0x1e540b383590fce 0xa3c07e801d00b2 0x23ac28a8ce2803b)))) (q (q (q (w 0x25143cf4059949e 0xd5c0e988ce81fb 0x10440274167901a 0x10ba0b7c0b7017a) (w 0x1b8c3fe857b035a 0x17ac65141f18d82 0x218c42f88610f7e 0x6b464781ad0f3e)) (q (w 0x83e1458d348403 0x2682111c1bd1a6d 0xafc4b9428b873a 0x40e1908102866f) (w 0xdba1adc1ad06d9 0x6b41b5436d835a 0xdbe0d6891a86d7 0x30f21b9c8930955))) (q (q (w 0x148c6e5439d8a4a 0xfe606f8d028767 0x30aa208c52114b5 0x6fc5904479800e) (w 0x12b629389b48957 0x1c32293c2ef1a01 0xebc16f45d38382 0x14962928d6285bf)) (q (w 0x2a2230ac3ad1acd 0x148c4a4464d835a 0x19a60d68d3c8a47 0x14a264c5210991) (w 0x7045144053834a 0x19fe2948c428cfb 0x3382360c1ad1109 0xeb4324451f8a3e)))))))) (q (q (q (q (q (q (q (w 0x1b2e0eb8baa8c93 0x257a200c5290801 0x6b462e4529835a 0x12961d884a48dfb) (w 0x3322386cd3b1b71 0x6b44c24713875e 0x10de1d684368e43 0x1cba38ac5210e29)) (q (w 0x6b45da472f875e 0x14961d885248eab 0x19fa264c3b10991 0xeb4289467f8762) (w 0xf7e29083de8a27 0x44371894d12a1 0x2202290c6c50d92 0xf5458147579772))) (q (q (w 0x125e64e84970952 0x2db2140c28114bd 0x6b463444a98af6 0x6bc3cf476d9666) (w 0x257457047838efa 0x58438547a5867a 0x203667887e88fc7 0x2982420c4e30f65)) (q (w 0xad43c5486b8202 0x293435c4885848a 0xe8c2c348cf885e 0xe641cb858691bf) (w 0xe641cb8c7c91c7 0x23fe1d083c291f3 0x2cc46b9490b9b7e 0x222427187ac922b)))) (q (q (q (w 0x7945ba89ac9237 0xdd42f585af0a7a 0x32bc46688da86eb 0x24760708c9c919b) (w 0x148637184dd0a41 0x224a494c9e111b5 0x346c451889b1706 0x2332451c2cd1a42)) (q (w 0x225a466c5af0bd6 0x33f2451cd211146 0x12a43be492f840e 0x2152499c1ad10b6) (w 0x6b4499893d89ba 0x23ac0d987629267 0x186e0cf8b690c36 0x18a62d7853d0c51))) (q (q (w 0x1d8e21788cf0645 0x233e44384e30f55 0x217c42d84e31199 0x21743cf885510c6) (w 0x1ecc0a88a44919b 0x335c2d7894b0fe2 0x10224a2c1ad195e 0x22c24a4c8ab071a)) (q (w 0x32bc66b89450946 0x128e0d68e211292 0x32bc2d78841111d 0x1964251891b119e) (w 0x243c39387430ea6 0x128e46681ad11c2 0x21060d6815114b1 0x236c3a1896919fd))))) (q (q (q (q (w 0x216c63a84e30bd6 0x1e7c42a886310be 0x9dc3df48cd90c2 0x215c42887fb0efa) (w 0x233e0d6886310be 0x32624a2c5af1525 0x208428a84dd16fa 0xe6432088071a3a)) (q (w 0x25361c1839b072e 0x218c3df84dd1289 0x25160d6885d10aa 0x1efc26e85eb16f9) (w 0x253442a886310be 0xb8a4a6c383035a 0x1eca4a7c39904ba 0x388453d87f110d6))) (q (q (w 0x238448787430cb2 0x232c46d8c7a92b3 0x16bc271861d0eb2 0x201c68e8821143a) (w 0xe0c1cb8399144a 0x13642f589288eb3 0x218c42f885b0b5e 0x1ab226cc85d10aa)) (q (w 0x197434e834f10d6 0x252c6508305056e 0x335c6bc8e21043a 0x196447087430ec6) (w 0x28642bd88bf121e 0x240215bc1ad0ece 0x1ebc530853d097a 0xd3e27187930f2a)))) (q (q (q (w 0xd3c4a58c33111d 0x23843a982b71236 0x243c32c87671432 0x23843a98409035a) (w 0x1d6425184d9035a 0x210443042b78706 0x1ec43f7810111c6 0xade15b888d0fa2)) (q (w 0x259c1cb83991345 0x128e6ac888c869f 0x2204676808d0d29 0x223c3f887910f66) (w 0x138e3ac88e289b3 0x1f2a32ec38316a1 0x23ac53d88f1036a 0x1f2c43587e88d2b))) (q (q (w 0x1a76443885b0f56 0x21843e8886b0fdd 0x1efa3acc88d0f62 0x1df2420c86314f6) (w 0x1a544554855946a 0x25144304695833e 0x1374447486b835a 0x23c61d18c68910f)) (q (w 0x2314369c6d30675 0x167a48dc727059a 0x24a6177854718a2 0x28424a2c2b50f11) (w 0x14f44d6494b971e 0x15ec2e38d250bd6 0x11ec555495d8b5e 0x257445385eb0bb2)))))) (q (q (q (q (q (w 0x1d4c3ad89d90e5a 0xea4512475b9296 0xea616082af06e6 0xea2141c2830fd1) (w 0x15ec63d43a9857a 0x2ab24a5cd1d0c1a 0x27fc1d4495d87b6 0xb041478c6912fe)) (q (w 0x246c65743a9857a 0x14f42bd85af13be 0x217c42e885b0bd6 0x1a5248dc1ad10c6) (w 0x25243e54695918e 0x31046d0494990b6 0x216a4afc57b195e 0x6b442f885d06ea))) (q (q (w 0x39c563856486eb 0x331417c81e50672 0xe8c3e642f9861a 0x25be42e8a2514c2) (w 0x11441fd85f516a5 0x2844560861d086a 0x1f324b9c01b0b5e 0x21744b78a610742)) (q (w 0x15944de854f12e6 0x7940fd82830ac6 0xbe419e833b01f2 0x189448284bb0af6) (w 0x1d9c50c88e10ea6 0x1024141c38306ea 0xe0c1ba88e10ea6 0x286417c86d286eb)))) (q (q (q (w 0x218c29e81ad0ece 0x22d445888ab0d72 0x85c02f84aa85f3 0x158c2ca8597195e) (w 0xc0446289cb0e5a 0x36d44f587430e96 0x16bc29e8c8104d6 0x216c63485eb0af6)) (q (w 0x218c42f885710ba 0x11cc3b74217835a 0x281c2e3440989de 0x22f445f860d0b9a) (w 0x11cc54e44ab8af6 0x1df42f5857b09de 0x189642f885b0f3e 0x20e2369c1d919c9))) (q (q (w 0x123c280474b803a 0xe340a8835a9073 0x22fe0fd833a917b 0x335a369c3570da5) (w 0x25be3f787e9007e 0x24ce0d6893310c1 0x12a643084a910b5 0x25ce1c1823b06d5)) (q (w 0x161a134c269054d 0x18ca4bfc80709ba 0x434083850f0112 0x5441d9851f0332) (w 0x1f443f7878f09b6 0x206c438889d10c2 0x24f44304089911a 0x26162348852927b))))) (q (q (q (q (w 0x11ec0f289930bb5 0x342c266833f059a 0x14f42bd811b06b2 0x217c42d885d0f3e) (w 0x14f407c86749317 0x1e543d787ad14c2 0x26aa33ac4d51922 0x134419f83db03ca)) (q (w 0x2d4a4c9c11b06b2 0x134421c80f91386 0x1dbc1ed80210c76 0x6d42b085630812) (w 0x1eb43d386750a7a 0x15ec4c987950f5e 0x13bc0cf84d50976 0x243c32c84eb09ca))) (q (q (w 0x1d9c50c8a790e32 0x288c2b344bb835a 0x134423d83db0bb6 0x312c5bd4561899a) (w 0x1d3423989410ef2 0x15ec2f5860b153a 0x271441b8831106a 0x19d60cf874b003a)) (q (w 0x13bc3dd81b30f35 0x67c54a8a9d0a2a 0x13bc16e86b29327 0x6dc3dd879b0a2a) (w 0x264c2398779036a 0x20cc2bd85eb0b5e 0x1fcc4138831106a 0x7441b8001105a)))) (q (q (q (w 0x273216ec19f0e96 0x46c4e0868f04ae 0x13bc2d6879b0b4a 0xefc0cf8a9d1326) (w 0xbb44b8468f905e 0x17ac534868e8d67 0x20dc41888350af6 0x152433a82dd003a)) (q (w 0xf6c58f42dd8e96 0x15e40d9856d0f36 0x11cc13b8a9d0f76 0x1fcc4168001033e) (w 0x24ea13bc5eb104e 0x82c1a646758a2a 0x27642eb8575059a 0x1bcc29d857907b6))) (q (q (w 0x28d413b8a9d163e 0x6cc3bc879b08e6 0x1f6433a87bb036a 0x1fcc41388350bd6) (w 0x271441b8001105a 0xd8c3a585cf003a 0x9de16e83bb033e 0x1e6c4fd81b30f75)) (q (w 0x2a9c36a84ef12f6 0x15e42b683db08b6 0x16bc4148993011a 0x40cf85431066) (w 0x11cc41b88350bd6 0xcfc1018d96869b 0x4740f481b88407 0xd34101811b023e))))))) (q (q (q (q (q (q (w 0x1f641df83bb0ef2 0x1e6c277867483d3 0x7a40da81b70f76 0x20b43f98827106a) (w 0x9dc00e88370002 0x7a60cf874b05ba 0xdf44c480dd038d 0xbbc484890d1336)) (q (w 0x7a61dd83bf03d2 0x19d213bc1a91469 0x29a454e42dd834a 0xd644cb867a869b) (w 0xd3433ac1a70f36 0x9dc3bc82dd0f76 0x236c3a689410fb2 0x20b44e288310af6))) (q (q (w 0x441387f3105e 0x7441b88350bd6 0xd0c295468f8e96 0x6a423988d91696) (w 0x33f410583548a57 0x14ac3bc837106ae 0xd8c2a188330b5e 0x1eec1cd85eb105e)) (q (w 0x1fcc413883505ba 0x82e41b8001105a 0xd2c260847d173d 0x270448a41018202) (w 0xd0c4b481010f36 0x14ac46c8a9d0de6 0x1fcc0d4847304ee 0x33a2080c5eb104e)))) (q (q (q (w 0x4043bc83711baa 0x1eec1cd820b15a6 0x20d434787d905ba 0x20b441787f3104e) (w 0x744e288370002 0x4060f4874b0b9e 0x9dc1a686750ef1 0xb743a687bb1282)) (q (w 0x1fcc417882d0c16 0x20d42f58001104e 0x82e41b88310af6 0x365419f88d119a9) (w 0xd644918d0b0cf6 0x1354277879b0236 0x20dc41787d90416 0x4040f4874b003a))) (q (q (w 0x80c5698a268417 0x1de429585af1066 0x20d42f5882f06e2 0x11fa101c39b0fb2) (w 0x69c64289d90a16 0xd64307879b0e86 0x1eec1cd82030686 0x209c3f9882d05ba)) (q (w 0x1f643a588350bd6 0xdc466942038002 0x248c6ca814709a2 0x2c4c3cd811b06b2) (w 0x20bc10184d509de 0x404105801d106e 0x353c549410183d2 0xf8c3848515034a))))) (q (q (q (q (w 0xe6c4cf85630f76 0x2e640f282150706 0x2cfc29d83c301f2 0x15ec68b8909160a) (w 0x24a44188527148e 0x80e41387f3106e 0x299c35d846f1799 0x17d42fb8583039e)) (q (w 0x1e6c5c0860f0c22 0xd6446589410ea6 0x1c6c38f89cb0686 0x8ec13d85970786) (w 0x16bc486853b04d6 0x20cc1a7859f1346 0x80c2fd8a1318a2 0x441687f3104e))) (q (q (w 0x173c00e89c5106e 0x40417781e90e96 0x24244028b868003 0x4044948527148e) (w 0x2ec42cf41e98002 0x7a42fd8a1318a2 0x608082ef0002 0x259a080c2c90785)) (q (w 0x25ba000c001003a 0x1fbc3f689e909ba 0x10ac12d8d7283d3 0x80e1e083bf1056) (w 0x82e09180dd199d 0x80c17689c1067a 0xeec1df83c11056 0x3484451889e869b)))) (q (q (q (w 0xaf4160833b069f 0xd5655a8205055e 0x48c15b82ed117d 0x82e19083550416) (w 0x253c12e8adf0785 0x82e5ec820a856f 0x27046b98165199d 0x31945f34321822e)) (q (w 0x14841aac25b1986 0x45c19083830772 0xadc2e7820b1382 0x82e0008549069a) (w 0xb1417581fb09c5 0x137416e814e8643 0x1ad435e89510a2a 0x1b2437186c50376))) (q (q (w 0x20ac1c183211382 0x82c16289bb0786 0x15241a682b703d2 0x161a0a7c5cf0002) (w 0xb8415782bd1146 0x202443482dc8417 0x25fc41084b30a9a 0x33e44718c7d0c82)) (q (w 0xb8410583c30732 0xcf40fd820505da 0xadc0f4814f067e 0x173c0008549069a) (w 0xcec150837a829f 0xaf4160834f0417 0x53c1cd83c3055e 0x41a68549056e)))))) (q (q (q (q (q (w 0x2084314894a829f 0x31f42c38a2518f6 0x25e46a0823b049e 0xd4c1de8357076a) (w 0x40a783218686 0x262406e8d72829f 0xe64551434d86fa 0x266c0fd834d072e)) (q (w 0xd361778909160a 0xd341da8b2714ad 0xadc1a742ef85de 0xf0415e82c10416) (w 0xf0c1778549055e 0x2084166875a8417 0xcf403688e3144a 0xd541548c6503f6))) (q (q (w 0x35cc4dd825b1986 0xee41cb83991056 0x80c15b820b0706 0xbbc0a785490d66) (w 0xbbc190414f8002 0x316a0a7c001029e 0xcec22a82ed05c2 0x93c6a04203840e)) (q (w 0x80c1de83b51a32 0x40a789370aae 0x6b448d8860829f 0x137413b857c8407) (w 0x22bc2d780c48417 0x82c0f44277916e 0x1da44a0872d04ee 0xabc105c203121e)))) (q (q (q (w 0x173c0a78001058a 0x69c6f8876e856f 0x274c5b481ad11d6 0x7540f48117119a) (w 0x331415b8adf04be 0x4162833901be 0xade2e78549029e 0x82e15082e30415)) (q (w 0xb1415e82af067e 0xadc2a4814f0002 0x82c19d42b78b9e 0xaf415785cf056e) (w 0x15240a78001058a 0x331c356896e8417 0x15ec4fe83f4856f 0x22ac16588a485c3))) (q (q (w 0x1da4396827705c2 0x47c5f442038406 0x2b7c12f82a1067e 0xb2e2a482af0406) (w 0xcec15082e30405 0x53c2a4820b0596 0x416282bd055e 0xaf41d485868407)) (q (w 0x257c3be420b8582 0x243c0d6886310b6 0x130437586ed0e5a 0x27fc13b42cb89ba) (w 0x3e423d82cb10c2 0x82c1728b790bce 0xb14157814f0b9e 0x9de2a382030002))))) (q (q (q (q (w 0x1df46f387830951 0x9dc5fc820a8597 0x80c000814f0a8e 0x1e1c39689fc8417) (w 0x161c3a7857b1016 0xabc1728c6906e6 0x9de16082c5057a 0x24cc3be81a9007d)) (q (w 0x18c00842e1835a 0x61c0c681a901ba 0x14cc2858bd912de 0x2da42f4831d11d6) (w 0x2504260847b0bca 0x18e07c890f0dda 0xb141e082af05c2 0xb8c68f8205067a))) (q (q (w 0x80c13b833b0542 0xb0415e820b029e 0xb862e784dd0002 0x3142e6857f1579) (w 0x18c39684d709b6 0x1e3c0d684731016 0x21c445b88a910c2 0x347c17e82e11036)) (q (w 0xcec10282a105c6 0x53c2e78277067a 0xb1415e83c1055e 0x82c10180010582) (w 0x231c464856280c7 0x2e2c3b388eb1432 0x37cc16581ad0c76 0xa84171853b16d2)))) (q (q (q (w 0x25c419d81c503ca 0x18c13b89d11a16 0xaf416282030416 0x18e0a78001055e) (w 0x24f431281b3119d 0x67c0d6886110c6 0x274c0d98dea818b 0x1e3c51a851f0407)) (q (w 0x67c48789410c36 0x712062c5cf018a 0x13546a3898b0d2e 0x49c08d8a9d067e) (w 0x18942bd84730bd6 0x218c42d877d10be 0x82e2a4882b10c2 0x12ec4a481b30f55))) (q (q (w 0x3140cf857309de 0x53c0d68a7912f6 0x351c26a857284ef 0x20ac13b86971ae6) (w 0x31410581ad0a92 0x403183c3033e 0x14f42b042a1829e 0x330c34b8339115e)) (q (w 0x15cc26a8d470392 0x286415088a91166 0x6b453c87670e6e 0x67c000882b0416) (w 0x18c1e180c50a92 0xb743df42a1829e 0x215c42887fb10be 0x2102165c1ad10c6))))))))) (q (q (q (q (q (q (q (q (w 0x173c4e982cb12b2 0x6b46f382ca85bb 0x134426a88e88597 0x1d9c50c856507b6) (w 0xbac0f283390596 0x1e042c9857b05ba 0xa840da81b7056e 0xf0c0cf8001059a)) (q (w 0x18ea150c14f00c6 0x189443142038406 0x306445742dd90c2 0x8ec13b88b71166) (w 0x26f434a80870552 0x35cc34b82dd035a 0x3146858971056e 0xf0c0cf80011056))) (q (q (w 0x3e42a4814f00c6 0x37ea062c2a1067a 0x243c32c8941170a 0x6b4165886084ef) (w 0x6d40db82b704ee 0xa8419e80f9018a 0x18c1e1819f029e 0x171c2d68c30818b)) (q (w 0x1be4128872d0552 0x2154634857b08e6 0x9de42c885b0efa 0x67c13b81ad1c39) (w 0x80c47542a189ba 0x21843c781ad08e6 0x67c2e782a10407 0x1224205859c8543)))) (q (q (q (w 0x134426681b307ee 0x67c13b84d51bce 0x330c0fd82a10672 0xb9441582f10392) (w 0x53c03183c3018a 0x1cc15442778002 0x23ac26a8a38856f 0xce413b81ad033e)) (q (w 0xb9466181fb0542 0x7245b4814f0786 0x18c062882b05e2 0x319464542778002) (w 0x9dc44f858704a2 0x330c0fd83390542 0x53c17882e50392 0x18c1e180011056))) (q (q (w 0x1cb45bf4277818a 0x11cc37c899f153a 0x1df442a82b90af6 0x218c42887fb10b6) (w 0x186c26e81ad1266 0x173c0cf833b03ca 0xf0c13b833d01f2 0x53c101814f00c6)) (q (w 0x80e03183c3033e 0x57c2a384291429 0x25c40dc8d7317ee 0x20ac13b82031a16) (w 0x31403183c30002 0xcdc3548c608373 0x80e17882e50392 0x232c34e88db0eb1))))) (q (q (q (q (w 0x14d437f86f7120a 0x38406e85e919a2 0x6dc4e981231a66 0xbac0fd8203067a) (w 0x67c06281b9036a 0x53c031882b0786 0x26cc15441238002 0x48c4b88d73013a)) (q (w 0x6d417581fb0406 0x20ac0cf80c50372 0x53c00080630786 0xe8c1d08c5e80c7) (w 0x6b44a68859018b 0xee426e85730247 0x2220dcc6d30b9e 0x1bcc2b98659018a))) (q (q (w 0x218465a81ad121e 0x1b4c1dc81b9113e 0xe843c38c5e8113 0x7a45ec81a90746) (w 0xee40a786d30112 0x2262e7800100c6 0x16bc6b9893110b9 0x17a42e38d330b5a)) (q (w 0x11cc37c8a9d0e5a 0x216c3be88550af6 0x387441581ad10c6 0x2242e784dd029e) (w 0x6e600080630772 0x35cc62f81fb1985 0x37ac48183a30742 0x11cc70e863b13a6)))) (q (q (q (w 0x227c430878f035a 0x224415814f0372 0x6e600080630772 0x7ec6658dd318bd) (w 0x240c6b98cc30407 0x2f646f983a30742 0xee441580890372 0x342a044c00100c6)) (q (w 0x15ca0dcc2dd0416 0xee404481b9035a 0x82e000814f00c6 0x14546b98b1b0f25) (w 0xa0c31d86970a16 0x1bd43d987ab0812 0x20ac10584d509de 0xc4c2a486d30776))) (q (q (w 0xee404481b9035a 0x82e000814f00c6 0x37aa13bc3a318bd 0x1e3c239863b018a) (w 0x6e40d6820b113e 0xee40a780010da6 0x25c2062c08900c6 0x319465641b985e2)) (q (w 0x35cc105c9b30552 0x20ac06281b98372 0x18c04480010772 0x46c101833e818b) (w 0x2f646f983a30742 0xee40008089018a 0x1946d4408980c6 0x31604e82a911d6)))))) (q (q (q (q (q (w 0x23a41d183a10ed9 0x2f0208dc4dd0246 0x128a091c861035a 0xcf2101c5490d2e) (w 0x80c6b981131b32 0x28f43d8812309aa 0x46c43081ad03d2 0x53c369831303ca)) (q (w 0x18c1dc882b0776 0x21aa089c5cf0002 0x3415483a104be 0xee41c18337013a) (w 0x1efa08dc1ad10b2 0xc6c5be8c690746 0x46c6b98d330bd2 0x20ac1c181ad10c6))) (q (q (w 0x46e1dc82eb03f6 0x157418d827711d1 0xeec0628d731a66 0xee417581fb1056) (w 0x34ba062c5cf09ba 0x46c0624123813a 0x22408985cf09ba 0x316000814f00c6)) (q (w 0x342a382e51b75 0x240c6b983370246 0x1fbc0d68a3d0f62 0x7ec062889f10c2) (w 0x53c2e7811305d6 0x403183b91056 0xc343d240c58112 0x35cc089c11d12e2)))) (q (q (q (w 0xdd417c411b8246 0x31ea101c14f0002 0x80a141cd1d19ae 0x224062882b0236) (w 0x53c00080630772 0x22bc11d8c188237 0x80e04e81230552 0xc342c383a30f01)) (q (w 0x80c6b98971059a 0x22a445988610fde 0x20ac0a7811b116e 0x22406282eb03f6) (w 0x6e400080630772 0x18c1dc882b018a 0xf5c59a40c58002 0x11c05e811b88ea))) (q (q (w 0x275c037807300ca 0xcdc04e81f90552 0x1be0d383bb0772 0x1e7c3df8a4b11e1) (w 0x7e452582828543 0x349c66b87ca83f3 0xa840d681f90746 0x69c0d2806f1ae6)) (q (w 0x18c1dc882b03d2 0x53c36980c50112 0x7e62e784dd0002 0x1ec43e88a4b11bd) (w 0x7a46b981a7034a 0x22a445988610406 0x53c36981f9116e 0x403183b91056))))) (q (q (q (q (w 0x7a62e780c50112 0x1fa43f88be50fc1 0x173c26e806f007e 0xc6c13b81aa83f3) (w 0xee469989030aba 0x1bc0fc87ee8407 0xbac0fd82031ae6 0x18c1dc882b03d2)) (q (w 0x1be06280890002 0x1940b78c351a15 0x44c6b9809d0552 0xbac0fd882b0776) (w 0x22403781b90772 0x403183b91056 0x11242824063829e 0x1a403685a70b7e))) (q (q (w 0xaf46b98c5304be 0x155c62d82e50a86 0xcec22a8bff01be 0x18c0008207126e) (w 0x2a746208ca080df 0x22629c86f90e5a 0x1d5c0448b6d0f1d 0x14e42bc86f71196)) (q (w 0x274c2e789a716d2 0x2cc408f80331be6 0xb9416282af00de 0x2ffc06f855718b6) (w 0x81c49b833b08aa 0x2332019c0630002 0xcc1ac814f035a 0xd644e983430ec6)))) (q (q (q (w 0x16426c40638066 0x319410781ad1bfa 0x94449880fd1be6 0x320c52b8547066e) (w 0xd0c0b38cc3066a 0xed41df83bd06a6 0x37ea02cc35913a6 0x1d3458c89410356)) (q (w 0x17a4477860f096a 0x16417884950bca 0x53c00089d300c6 0x16601983590686) (w 0x6b410b86970ff9 0x307a031c549051e 0x37a43a187af0af6 0x1d8c47084ef118e))) (q (q (w 0x2260e382e280df 0x302031c06300dd 0x15ec2f581a71aee 0x379c07e87dd00fa) (w 0x216c42f879f18d2 0x1bc0d6820110c6 0x4031811d082a 0xef41a98343029e)) (q (w 0xcc1ab8359077e 0x82c0b3406380b2 0xcc1de800100df 0x1d7204ec06300b2) (w 0xbc408e85e50962 0x274062c49316b2 0xcc1ac805900c6 0xa9c0f284a280b3))))))) (q (q (q (q (q (q (w 0x22bc29e88830476 0x18e45981ad1152 0x16ac20d88e51975 0x173c4e9806304a6) (w 0x22dc48786db0a92 0x37f2031c8a9035a 0x2760e9807902be 0x37ac04e811d1319)) (q (w 0x245c0d784d50c76 0xed41df878f08e6 0x1ec41ab83530b0e 0x2384379803306b2) (w 0x2760a78861035a 0x44e154827f02dd 0xcdc371811d17e9 0xd0c0008063013a))) (q (q (w 0xd5c1a98587077a 0x53c430803306b2 0x11a41ce406380b2 0x44c043887f013b) (w 0x1bcc36d89170f1e 0x173c4e988e1121e 0x1bc089c8a90f62 0xd5c1a98587035a)) (q (w 0x3141de83bf06b2 0x161c0d680630226 0x53c000805910c2 0xd641df83bd06a6) (w 0x23aa02cc03306ae 0x18e0d68df313a6 0x2c44031848f17e1 0x3f45b48007156a)))) (q (q (q (w 0xef410282ab013e 0xd0c0a780590002 0x235202cc03306b2 0x60c2f481ab19a2) (w 0x38406e80d508f2 0xbc4062834113a6 0xed41ac83bf0686 0x94c2a1827f1986)) (q (w 0xef410382a71a32 0xd5c0008059125e 0x274c46b40638066 0x269c2ef85790dce) (w 0xbc1a08df316d2 0x18c0b38ab5013e 0xaac66183590686 0xa9c68c82530a86))) (q (q (w 0x16449783bd040e 0x18e01983570002 0x22dc4308883115d 0x346411d825300c6) (w 0x81c49782a70a76 0xef40a7800100b2 0x2ea000c03306ae 0x2af2019c0bf02f2)) (q (w 0x4fa02cc81310da 0x173a031c0eb0362 0x1be26a84dd099a 0x60a05dc25f14d5) (w 0x27cc09f40c58362 0x70c2ed40fd8286 0x3942f341138382 0x12046d6411d81c6))))) (q (q (q (q (w 0x2c0b28c26823f 0x53e26385088287 0x2daa0b3c4250a01 0x1244500416f9bba) (w 0x59e0b38a2082f3 0x1f843e188bd10a5 0x28842148500835f 0x7a60a581708373)) (q (w 0x162081c103168d 0xb42ba40598b5e 0xf542468a2083f3 0x2260e9808883f7) (w 0x7160e281d119f9 0x2552044c1cb0111 0xc5407b4201980e 0x1342101c141028e))) (q (q (w 0x1e42102c02f0056 0x1a0414f4207811a 0x2b02105c9db03de 0x11a43b081a10c0a) (w 0x3fc264421793b6 0xfbc51d4277834e 0xbd44928cdc8507 0x1e240f7877a8543)) (q (w 0xba4127874e8573 0xb762358aa48597 0x2dc2170cd451721 0x276c16e42e59576) (w 0xdfc165837c85bb 0xbae1048bb28597 0xbbe03b807d04cd 0x247a178c1590395)))) (q (q (q (w 0x36842cb42f987e6 0x15da186c88110f6 0xdea189c3f30412 0xb944908159038e) (w 0x57417842e59576 0xb760d482dc85e3 0x71a18dc35f0cf5 0x4bc0c1432184b6)) (q (w 0xcde505887e866b 0x66a0cbc9db032d 0x276c25f419b93b6 0xcee4ed85388673) (w 0x66219ec9db0a69 0x276c0ce419993b6 0xcfe4ed8536833b 0x130a1a0c9db0a65))) (q (q (w 0x276c262434d93b6 0xd4e4ed84c0869f 0x116a1aac9db08b1 0x276c22b435793b6) (w 0xdce4ed845c86e3 0x293a1bac9db1379 0x276c52643a993b6 0xf5e4ed8a608783)) (q (w 0x2a3a1f1c9db14c5 0x276c473440993b6 0x10ae4ed8766882b 0x243a22ac9db14f1) (w 0x276c3b4445793b6 0x116e4ed8acc88b3 0x193222ec9db15d5 0x276c066447f93b6)))))) (q (q (q (q (q (w 0x12064ed8a58819b 0x2c32251c9db15d1 0x276c65a44a993b6 0x12d64ed88ea8967) (w 0x2b0225dc9db1411 0x276c22244bf93b6 0x13064ed863a888b 0x2c1a261c9db19ad)) (q (w 0x276c3b244c593b6 0x138e4ed880a89b3 0x1cea28fc9db1105 0x276c3eb452193b6) (w 0x14ae4ed86a48a4f 0x311a299c9db1799 0x276c608453593b6 0x14e64ed86148a6f))) (q (q (w 0xa52289c9db0a25 0x276c360429593b6 0x15ce4ed8dee8ac3 0x2ac22bec9db0e19) (w 0x276c31f459393b6 0x764ed801c8b3b 0x24fa2dfc9db0ec5 0x276c0d045fb93b6)) (q (w 0x18464ed8be48343 0x7c230ac9db1221 0x276c62541f193b6 0x10be4ed842e8c37) (w 0x2312c9db14f5 0x276c380400193b6 0x18ee4ed8b948c53 0x357a31fc9db0dd1)))) (q (q (q (w 0x1bb41a6464d93b6 0x2f5408187da8ceb 0x1a064b2834e8207 0x1f82347c3e5069d) (w 0x1a56439883f095a 0x66a34bc02d0421 0x25741ab469d811a 0x139c27686c28d4b)) (q (w 0x13b61ed835689cf 0x1fb4354c09910f9 0x1ace234887c8d5b 0x11d235ac09906ad) (w 0x5440cc46c18876 0x35c402e86328da7 0x21f236ac33f06aa 0x1ba628a86e7989e))) (q (q (w 0x1bae32886f30675 0x278a37ac64d08d2 0xcfa37cc49b01a2 0x31c0cb47019332) (w 0xd02063c0fb0252 0x3ee26e84571282 0xe840bb8a0518f9 0xb2463e41298746)) (q (w 0x4bc07880b71372 0xd7463e4709825a 0xb1c16481490e1b 0x2e405b818d1182) (w 0x17fa38dc89b0e12 0x58417d831f0962 0xb2463e835d0292 0x1f3c0b9807d0252))))) (q (q (q (q (w 0x1c361af870c8e3f 0x1c6c03e871f0786 0xac08b80250252 0x1ebc06e815f0d8a) (w 0x13da08bc7cf0f1a 0x2fc0a4840d177a 0x1b12012c0250232 0x60401281298cce)) (q (w 0x1c3403b83c302f6 0x26436c402580fa 0x2ae4177858f10fa 0x17fc18f80df05f6) (w 0x12bc469888b116a 0xe8466e801d131e 0x20d463e83b101e2 0xabc16282c90162))) (q (q (w 0x1f403f870d004a 0x763e787ed1136 0xe8463e82c91b05 0x7438481830746) (w 0x23040a4401d8f9e 0x29d43624025830a 0x30401280d50632 0x4a206ac02b1136)) (q (w 0x11406a80610302 0xac1e183a118fa 0x3c45b940618e1a 0x18405682c918fa) (w 0xe8c19a89b880c3 0x45c00e806100fa 0x6943d7878d0f9e 0x67c3f681a70352)))) (q (q (q (w 0x24ac07d888a803b 0x30422f844307b2 0x142c25b81371166 0x26e40c4818318e6) (w 0x226c163807d0746 0x103447e8b3480c3 0xb2402281470182 0x226c07980f118fa)) (q (w 0x382206ac0610e1a 0x35409f8183008a 0x31f206ac0610e1a 0x3c40bd81018202) (w 0x23fc63e41178e1a 0x45c09f80450162 0x1f3c030870d01aa 0x1fb40d481a50f1a))) (q (q (w 0x4fa030c01d033e 0x5dc0b983c30162 0x31f41d08cda81ab 0x226c09f8045008e) (w 0x3c408041178e1a 0x1c3406a811702ea 0xf940f788ec81ab 0x15d426e88a70646)) (q (w 0xb441a888b10fa 0x1b1404f8205005e 0x2dc060806909fe 0xd0c09b80eb0276) (w 0x230406041019166 0x63454b81178282 0x26e41ac884b0202 0x75c163807d0746)))))))) (q (q (q (q (q (q (w 0x31f206ac89b01aa 0x3543e74101964a 0x67c0d481a50f1a 0x763f68061003a) (w 0x1863d781a70fd9 0x2cc0c6401d803a 0x4a64828ca481ab 0x160c4a942ef833a)) (q (w 0xd664bd8454866b 0x30227bc00b19f5 0x11fa362c1850272 0x26641ab4709848a) (w 0x230a38dc4690676 0x247238fcd3b056a 0x24140cc473b82c6 0x241d5474b8dba))) (q (q (w 0x15c458e43ab801a 0x99c03981428e9b 0x9e4138836c8287 0x1d2e3a583548eaf) (w 0x20ea0a1c14304c9 0x19a6334885b0a72 0x1d662eb89d50855 0x11623adc50b067d)) (q (w 0x303c22a47638e5a 0x6fc0e1859a8ecb 0x1da604c819c8ecf 0x5cc3b6c02b0281) (w 0x5ce01d80c1017e 0x31b23b7c39b06fd 0x1de61278399057a 0x2a023c0c71d08b1)))) (q (q (q (w 0x15d23c1c5af1aa2 0xab4118808709da 0xa9a276c1ff179e 0x84a34bc2a90d2e) (w 0x39c17b4787805a 0x1f5e239833e8f4b 0x10523ecc4690675 0x42c0a647f38692)) (q (w 0x6620a6c1990336 0x108c28341298252 0x6b406b883a900b 0xa7c4428c0a9017) (w 0x136c3614827853a 0x118c361482989ae 0x1454260446388ce 0x19d633a845688cf))) (q (q (w 0x6b425a482b87ca 0x20be2f584d8905b 0x28a3c0c7810b35 0x20c642587ed003a) (w 0x175a419ca8d1949 0xb5c23f48378bd6 0xd344b087209083 0xd3c24c848490a3)) (q (w 0xebc01f4855869a 0x21b621d8b0090d7 0x2c0b187b91939 0x21c604c85808f73) (w 0x1c8a439c1b11961 0x220e12e82a9044a 0x60a2c4c5890831 0x23740cb415982b2))))) (q (q (q (q (w 0x2d605a80d4910b 0x30206ac09906e5 0x1a0405148a3836e 0x11a42934681821e) (w 0x1cf639e8352914f 0x22f63f481a70f55 0x1fac3f08b390fe1 0xea44d48352917f)) (q (w 0x212461c42b12c6 0x267406a40858882 0x103c36040d58c9a 0x110612e85a4881f) (w 0x171a360c46d06ad 0xbba463c3fb07fe 0x38c0e342ef90d6 0x233e0008b8c919b))) (q (q (w 0x32723dcc28f0f71 0x137419e48d18922 0x235e4f8814691ab 0x151a140c55b0501) (w 0x23665fb848f1552 0x236e164835f0785 0x236a23cc00b08f1 0xec432648db836e)) (q (w 0x23761d689068c9b 0xa0a369c1ad0da5 0x2c39d4283879e 0x16761d8859c8e77) (w 0x5ca30ac3b10c29 0xf2437c41738362 0x5361d7814c8df3 0xa0a08fc3c9023d)))) (q (q (q (w 0xeb4105428387a6 0xebe1d886f48417 0xec61af835d0011 0xda1e4c0991349) (w 0x43c34743d38142 0x1a061f286808d1f 0x1fc237ac38b17dd 0x40544207840e)) (q (w 0x2eec1188bce91bf 0x94e129869691c3 0x124e24982f30bcd 0x1832473c2ff019d) (w 0x10ac46584151192 0x1fa439987ee9193 0x15cc4a0845691d3 0x23ae0008c668ae7))) (q (q (w 0x1f0a476c11500c5 0xf9419c48f188d2 0x17242348df491ff 0x30a428449038b9a) (w 0xa042d549078a0a 0xd2c68342818b46 0x1fa2274c4e909e2 0x173a278c847021e)) (q (w 0x10a441245ab821e 0x3740e585e6904b 0x10a4266850317d2 0x242641c848f1522) (w 0x22e421883c70951 0x311465384f0921b 0xce440683530672 0xcec2328d708673)))))) (q (q (q (q (w 0xb0c630490f867a 0x1c1c46d42bf857e 0xf0417287ec8587 0xf0c6638343182e) (w 0xfc0cf81ab0fde 0xafe16187f1057e 0xafa172c39b0355 0x17ec3f742bf83b2)) (q (w 0x67c1e18cc70686 0x24463f482e5007e 0x41e1828b06c1 0x244417589bb0d7e) (w 0xb1417282bf033e 0xd7463842bf8356 0xe6463042e58786 0xb1416182e5072e))) (q (q (w 0x56215fc19f057e 0xec59e415981d6 0xbea172c09f0587 0xad4289491181be) (w 0xc540a04513811e 0x9142b04315828e 0x1f4426187ca922b 0x246e00087bc922f)) (q (w 0x18ec43f491d8692 0x248e0038c9a923f 0x34a248ec91d0f25 0x8642b141098212) (w 0x5ac05549298442 0x11cc32289410fae 0x5ae2a2811c8157 0x191642e853d10b5)))) (q (q (w 0x12d2497cca91091 0x91446e493389ba 0x24ee36d8372926f 0x2b22126c6790499) (w 0x1bb422b493f891e 0x252e4908b969293 0x367a4a6c57b1b61 0xe5c5df494f872e)) (w 0x2edc65f83d892a7 0x25763b185cc92b3 0x168a474c9e911d1 0x2d1caf9041e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(14,16241279009),(18,37887237359087562859652910133361606792),(25,62871116281940435107168392),(28,1657381290875535377),(31,516126),(41,309515235402071392051897032733),(44,70726772624412777812230184),(48,133051108442145),(49,55616380669045303061651592),(55,115458788237401),(66,111611974221965),(68,129202415288454),(78,1504258906229694478),(80,11678122127),(81,10551929453568162258958),(84,1491007),(85,129659065185231187910729742),(90,66498631664601462463430801),(93,129207784300683),(98,56825306493165181198278796),(99,5801462419665033234209012604674067),(102,103375628089503363965288518),(103,282270278373146871828672757766),(106,195616893917576373410698878998),(107,102816552321087),(118,1058470170803527855),(125,544986138285834302),(126,455612715245090992391564951686),(128,40212879281571180919325734689263722610),(129,117659959230487),(132,93694961032858202682998803),(136,118477903405421912725274630),(137,203417369329699),(139,37887480728195765903539943364824760456),(141,114912522731674),(142,133605830647955),(143,2332724718724998253256490438705158),(145,1058442681200550027),(148,279240771163602958),(161,8929278091647650201771),(166,8296213649545309759541139105619982),(167,968384983914987671),(171,163425615864559321056148537350),(172,56826413324833400894414988),(179,128657626120331),(181,1094503917570711699),(183,127008761389254),(184,11585073225236054728730),(185,534852967607865303783185719431),(188,120960708993171),(197,102815948316811),(203,10551816850933027127318),(204,10551816850933027127310),(205,10551816850933027094542),(206,10551816850382935736334),(208,563013732277125182),(213,10470228001),(214,516155),(215,11585393033590585540658),(220,120960373588107),(221,80273610948643),(226,1040455768535548038),(227,94018043199622),(228,98416089710726),(229,124804368777350),(230,2476797177598539945268245632101397246910517682602154147864),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(234,99515601338502),(241,194621209362531),(244,11585253399457786454071),(245,13208413748962376736809),(248,69520097474238018390523960),(250,193524516454432),(251,10847144907794660253702),(252,1044962120431689863),(253,133606368051413),(256,73450766964290252902662348),(257,534854175943384603354314457224),(258,118761685377159),(259,79173159346191),(261,463901001343385614),(262,819750800968704134),(263,1941645),(264,1035927981128999046),(265,1035927981531652230),(267,4612231012812346482750),(273,1819518574713471015),(277,128104850071694),(278,8375664084311025746090),(292,163425616307353245215308726278),(293,10994736874783114616842),(294,14905446625006609326090),(297,71032878224385271357874344),(305,837765199746654346),(306,1053944579064430763),(307,1053937981860438154),(308,8633913992795529773222),(315,3394556724172843900953),(320,1058470170803470504),(321,118210990121095),(322,842274296999182481),(323,115461271560285),(325,102816485187731),(329,4612231017210392854588),(330,34088149114895),(336,4381461043096104420541146531512456),(337,128651249950750),(347,914327493124669579),(348,8486322008206566809616),(351,842269347316768798),(353,435807185773817442327222927495),(357,73450656103665879947215002),(365,500916249595990120877827675837286534676546),(366,414374601393692689),(367,26296202859679909463449626),(368,7969961829223347151000),(369,129207784276138),(370,435807790716356108556700885127),(373,1040428282691068039),(375,247715023680618510),(376,1022419930287661190),(378,837769598330101906),(379,1089971177462849682),(380,1044962121572802695),(381,1089973376620322962),(388,127243722429311588778786836),(390,1630431714545877034),(393,1040455773166362759),(394,7969808679346279465096),(396,121508719665298),(397,842269898684211353),(400,842269349062525062),(401,133056342933609),(410,170161290407207399846005228937199151808546),(411,16241303630),(412,12618608874393092939858),(413,193519952724000),(414,193520221224992),(415,193520221159456),(416,193520221225040),(422,1540279456911376406),(423,1540278906820018198),(425,1540279456911474710),(426,1504246261309063182),(427,1504246261309030414),(428,3121214),(429,1414163272303001626),(437,1414163272303001642),(438,1414163272302936090),(439,11142315338119512449038),(440,12322785372643846045710),(441,1504245711217672206),(442,279240771163570190),(462,12322888959833724805134),(463,851283145185796126),(467,6863008549519725232191),(468,50583440965664),(469,8412526041763293757582),(471,3246982767184114343958),(472,1026922431410020487),(473,1288061931101593622),(475,129206710657163),(480,4612231017210124419128),(484,783669770032766991),(485,29922832695026112912244742),(486,14794739153262386675778),(489,59848248285541806252294279),(491,10551803340134145040406),(495,67797402372312751034098613982509678602),(497,4464575980583554121753),(500,12027664488512367419398),(501,1026919682631073959),(506,111229809129357253850562576),(508,103366643605651),(512,2914864804417272758289),(516,279253966913945622),(519,15638077643),(520,1585333594590093344),(522,544999332492329016),(528,1486246156249423882),(533,3440702),(535,544992735422562360),(539,11437526291494759424041),(540,1630361895557636173),(543,129207784546474),(544,1062978719843836079),(546,4243233078742872473638),(549,66800826302568819349110920),(554,3407934),(555,3506238),(556,3473470),(557,827042477460455760500823244872),(558,8296332496021207130562548075782162),(561,15052993570294656000066),(563,562993938047434781),(571,1712272),(572,134156727279763),(575,32438948806682),(576,279240771163602966),(577,1522263958689046546),(578,1522279351851835410),(581,118211795427475),(585,1094498968694907027),(587,8929278091646307811466),(592,517249969341432039186687935647780430217282),(593,1504253408134668358),(594,6288294709540321106910483858055195),(596,55497419007051623021921723318199173186),(597,62481180615028041365966158995760021551),(598,26296202859679909463449614),(601,3383355),(602,48383880839200),(605,93698170950976262201860146),(607,563008784273375294),(608,50582904094752),(609,544999333499174974),(610,1585355589789130782),(612,3394556719773790756886),(613,972895731307823254),(620,563013732344234046),(624,511805451490984385436834557390216818393122),(625,3473467),(627,15052993573043099418649),(628,2454419176951112886146214660423705),(630,100953829121806994521063503),(632,1035927976699158551),(635,96768768565387),(639,15638077608),(643,120959836577949),(647,15052993575241854238749),(649,31133049948876931300974609),(655,563008783870550058),(656,481918149437308975),(657,27808245609429035710103574),(658,86441406191725022686732313),(659,563008782662615088),(660,94909679945352030299062331),(661,20771215838525594552040946039781605407),(665,940940819941246109653683372112),(666,4243233078743140909098),(667,279249568330498086),(668,463901001410535438),(671,194620672491619),(672,194621209395299),(673,16242262243),(675,15705358563),(676,16242229475),(677,16443482301),(688,32989308600346),(692,195616893917576365164294520846),(696,102816753819818),(697,83569058234400),(702,130871532847266911867846670),(704,183623744045070),(707,98967590600824),(708,69823436013043914066174088),(709,15638249672),(710,15638003880),(713,517946946456313882),(718,14508844018487257410519054),(719,133605830852786),(721,1058470168789909645),(724,1040455773099180166),(725,117651435413527),(732,14020088496555383291949),(733,118207567044679),(735,8929260026116077764664),(743,1753174),(745,247607957310063223079140941863),(746,127005338452137),(761,819723859510845494),(764,13724918087124272185396),(765,544992185666748472),(766,1053967120931905690),(767,16443654356),(768,16443654324),(769,16443408564),(776,4612231010613054791742),(778,14206428078128464511811598),(781,1585335794216992797),(785,14094123083),(786,562998336093945885),(787,14351864145614343323654),(788,4612208486567603830816),(789,14499438098204019736582),(790,14647012050793696149510),(791,14315123789751604543522),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,663582),(796,2941239),(797,48383813730336),(798,3547451),(799,544992185129877552),(800,810742502202245148),(802,8634112156672665083962),(803,12550750365),(804,16624574905800796888285198),(806,10551893420373096783894),(807,1090000317608280269),(808,3383583),(812,3514655),(813,117570471193471488694116358),(814,14020376745076430102620),(815,14647165183078376472610),(816,14794739135668052885538),(817,14499591248083033849922),(818,3187043),(819,120956615057555),(820,747786514375157185341655736334),(823,3350823),(824,3187015),(825,3186987),(826,396364600662540310),(829,842274297200484505),(830,2028404386284037923462673126735878),(831,355810211233259542),(832,255041945254986797511415685134),(834,3547439),(836,133605160050823),(838,309521584144417456451582492706),(839,103366957998188231465033759),(840,14647165200672710262850),(841,36573843357957120254591001),(842,64684246315537051739750414),(843,8486322025807343861928),(845,3547447),(846,86441110967250403264217105),(849,3350841),(850,100953275899579284265820174),(851,3416379),(852,1089933785140813839),(853,1693419988129865753),(854,133048557756431),(857,16241279057),(858,12322785372643577421855),(859,3318099),(860,15436054633),(861,14942313105852063088706),(862,80273610948709),(863,80273610948638),(864,1504245710948802574),(865,15052993570294320398402),(866,36558171682005433899783182154179158156),(868,702641815480746012),(869,69519950035413761118060678),(870,3187019),(873,10551803340134145040398),(874,263428181326936631277573165434871483868691853077495814),(875,10551929453568162258970),(876,309517049565654143682017091598),(877,3514703),(879,3187027),(881,80273610948728),(883,1585400117392539680),(884,12987597767728475406365),(885,157785824821280),(886,3514711),(888,1053922586415644778),(890,14020088509751536082989),(892,2028471242300489109506482273075206),(893,117570471175457090184601610),(894,37782141952242796548448270),(896,184174372323360),(899,12685107230),(900,481917599077490714),(901,102816283861146),(902,1089972826193207410),(905,11437373169657520111647),(906,1585333595462557769),(907,13651153631026661179442),(908,3416427),(909,396360202615783438),(910,3481963),(911,1360112928807968785),(912,11437499272096421175318),(913,1058448728514674830),(914,396364600662482975),(916,8633913992245169733770),(917,79168125919262),(918,3481969),(919,11437373169657520209951),(920,5436063761),(921,1693419988130259000),(922,3121523),(923,3416435),(924,8670811983992216232071),(925,128655411044499),(926,35063091916325800731099158),(928,13577366652532061610064),(930,8412710711340798935190),(931,102816753819802),(932,10201276503),(933,198094285300995596590237564942),(934,8929070911222122463402),(935,1026919683100868776),(936,4237642504136466479389822913818292476390613026),(938,11585037196439035723823),(939,1414190210337841178),(940,522480785270751282),(941,193528878202912),(942,968390482211307670),(944,50583441104958),(945,3022910),(946,522480784197009458),(947,199018785882147),(948,86441110967258649601458198),(949,8633923006042299809964),(950,65287897906425678936473735),(951,102815746990234),(955,8633918497494601515146),(956,12550791341),(960,481939041164967978),(961,563013732276879420),(963,1035927981531652239),(972,684627416971264024),(978,1089987120515678387),(988,128655411011631),(1003,193520220766225),(1004,193519952715808),(1009,12550815901),(1017,4464634531777159290905),(1018,116560246309013),(1020,819735405792378934),(1022,837749804301860922),(1023,133605831188693),(1025,80273610948686),(1026,1058466872469971101),(1027,963869287847886934),(1029,100066296062006),(1030,126449676247070),(1032,14020088512500852416604),(1034,16617114724944771795730637837180223498),(1036,13356433585953380851754),(1038,127001244287006),(1040,98967590600828),(1042,1094503916496986251),(1043,747786512751654489700100784142),(1044,15052993573043837698114),(1045,3800425643785434152982),(1046,48383880814624),(1047,4612231017211466842174),(1048,10552627581334896435214),(1049,279253416822489110),(1051,13651153631026661310514),(1052,133605428486346),(1056,517946396431958042),(1064,284752808613717738307371589654),(1066,103375628089502813068115986),(1075,1058471269308424255),(1077,516151),(1078,7564079388915934544008),(1080,1504245711217483807),(1081,65289410557456870878118033),(1089,1058448728514699406),(1090,13023680556810107043862),(1091,117656066662489),(1105,7674638252319962136712),(1107,563008782595506224),(1116,1504246261309063238),(1117,183623744045126),(1118,126454038577185),(1119,202325843836958),(1120,125359158403281),(1121,5681993539302667321366),(1122,3383655),(1123,202317387866183),(1124,8486186887577992675384),(1125,3449209),(1126,806238351946498182),(1127,639039),(1128,1053960520640651402),(1129,1026940026482163865),(1130,1585333595462623264),(1131,3732409073848838952774638649884808),(1132,8966171580345093513366),(1133,103365435662481),(1134,11142297321521979711530),(1135,63),(1136,1040455770481967273),(1137,103916399558776),(1138,1504258906229694538),(1139,282270278373169389826809610246),(1140,1693479911446478878),(1141,1523775),(1142,64986551913254707258335368),(1143,16443408569),(1144,10469646364),(1145,9664339998),(1146,3481959),(1147,1058472918575866025),(1148,1089975026223218802),(1149,1040456873416392902),(1150,1026940026280878283),(1151,12618036865563303231567),(1152,1612355193965133894),(1153,202325843836976),(1154,3547423),(1155,1089988771125084306),(1156,1094503916833013975),(1157,6789217066325919375504),(1158,6774587281134563385326454354542662),(1159,1010265462141132818458998226976),(1160,1089973376620322967),(1161,1058439924568932382),(1162,481918149437284378),(1163,8486204899225844039708),(1164,1040450275608043655),(1165,10469425180),(1166,702645112874147868),(1167,65976603754528),(1168,1094477525801844870),(1169,1094501167717859475),(1170,837771247731761298),(1171,14020088512500382261301),(1172,1612345298024603689),(1173,118211527385238),(1174,37783396456964789767815206),(1175,8634112154473641828406),(1176,1062978716488294539),(1177,544983389036855328),(1178,133605831155922),(1179,91277847448039477437923375),(1180,103914385932346),(1181,1932087675817869326),(1182,117660227149882),(1183,133605092352135),(1184,3514721),(1185,3481935),(1186,1035907085977919535),(1187,3449143),(1188,2809918),(1189,73450914353572713774268550),(1190,108203325485547936780050479),(1191,133603213615258),(1192,80273610948732),(1193,133603213615274),(1194,133605160050886),(1195,3481903),(1196,8966176092744169758924),(1197,12507189738243388162054),(1198,57179973861424),(1201,3449175),(1204,3383639),(1205,391856603189739542),(1206,10588710351726105116694),(1209,1414234198319259698),(1210,995413729242972310),(1211,117659958714422),(1212,1058449279075877039),(1213,3416445),(1214,297135834677144667480610062360),(1215,963869287847886937),(1216,14315123807345938333762),(1217,1022416083339305128),(1218,12482912314),(1219,16309330098),(1220,103366643826827),(1223,8117414155484147122321),(1224,1062978718233223343),(1234,11677450286),(1236,10335526995),(1237,1612355193964904486),(1239,127008761258150),(1240,1053905541636317214),(1241,133605092581515),(1243,7563885732483294199948),(1244,101166680875153),(1245,842269899086766219),(1252,842274297200484497),(1253,3383659),(1255,101717040799896),(1257,14362542169),(1258,3449203),(1259,6494024117452704669832),(1262,819743103312715800),(1266,128107534688406),(1267,13208332681418425950255),(1268,7852679198),(1270,91277847263391892178780174),(1275,684613667639451678),(1277,1711436585663037469),(1280,120960373448851),(1281,842269349196808334),(1287,7416487435123968778406),(1288,1711436585058926652),(1290,133605092835482),(1291,1657393389530382384),(1292,3449191),(1293,118211594215559),(1295,396360202884530208),(1296,128657626120396),(1298,1053941280395296874),(1301,14764630043),(1302,6383294111765882896523),(1304,1094477526070542490),(1305,102815948423322),(1308,133605160050838),(1311,133605831123098),(1312,118211594494102),(1313,14094540954),(1316,133056142303399),(1320,16443408573),(1321,1630371791766306890),(1326,1914089222441812010),(1327,1026919682631098536),(1331,14942425704639981224002),(1334,118211594469399),(1335,202317388120143),(1338,120956614992011),(1339,129208119345182),(1342,129207784677578),(1343,55616491349509745386070151),(1345,127558852821127),(1349,1094503917571113162),(1352,118761685926023),(1356,262474119626695491017844785186),(1357,129207381934285),(1359,133605831114962),(1365,115462278439051),(1367,102266258841655),(1369,1040450275608019079),(1371,1089975025887764626),(1372,8929066404872709161106),(1374,309517956149306867213540851746),(1377,1657393389530579024),(1378,118761684885527),(1380,118211594018951),(1381,14462706768234112671750),(1383,127558852821031),(1384,183632065585166),(1386,13873608934620693921833),(1389,129205167038618),(1390,1666456664482406450),(1391,129207784317098),(1395,1044962121573015718),(1398,114861530230041754171211821),(1399,202318528970829),(1400,113643639274789055085912152),(1401,222108463186019),(1402,63144374267366975972841018894749884426),(1403,1657393389329047629),(1404,111611974123661),(1405,1026924630164873355),(1406,14765211723),(1407,1040449725516685447),(1413,125359158263965),(1415,8560329705972183711912),(1418,1026919682966642856),(1419,73450914551760238665187532),(1420,133605428011155),(1422,8929070911221921120426),(1425,122406174417886809864421391),(1426,55616823422429918951276689),(1429,73450582312183234219262006),(1435,68915413352140950373449874),(1436,1657393389530579023),(1437,950361788171845811),(1438,53199119357155448965939336),(1442,8670987639222433071242),(1444,792729753094529159),(1446,1026931779137937562),(1447,13651153627726985224245),(1448,14020088512500852293692),(1451,1026942225639629000),(1453,133604220297363),(1454,14564376781),(1455,128107669012692),(1456,851282596369686674),(1457,1094477525197996179),(1458,819754100107386934),(1460,1179729),(1463,1657391190238691376),(1467,111063292403859),(1476,116009685147786),(1479,13557252189),(1480,7969961829223346929810),(1481,129206173704365),(1483,1058448728716075162),(1485,1094503917571096746),(1486,96218408689806),(1487,309521583849251543470790049826),(1488,100059182391311),(1489,123615100291544634567647238),(1490,14020088496554242416693),(1491,102816485294234),(1492,1035927975088218151),(1494,815237854619844742),(1495,100059182276633),(1499,1094503917571219669),(1501,1044962122311000233),(1502,120960843423898),(1505,1094478076094660755),(1506,851280396406726710),(1507,8117414157133615882380),(1509,12214476854),(1511,1040428282691272873),(1512,129207381500043),(1513,103366643761299),(1515,101716369547318),(1516,10470162465),(1517,73450914538248339331809434),(1519,8633913996085943459883),(1521,15975159617400802197518),(1525,133605428256915),(1526,8966135548799832473746),(1529,1035946125889290374),(1531,133605831139506),(1532,133605831139509),(1533,8966135551548611543186),(1534,8929066404873044705419),(1536,788210208669253766),(1537,8523413684433464967302),(1539,8523422700980582056135),(1541,837748699420827695),(1542,544755279439118145865691332752),(1545,11437499272096421175334),(1546,13060772240176380764199),(1549,1058470169796755610),(1550,127008760782983),(1552,1040450275608436886),(1553,128108541436054),(1554,1040455769877831815),(1565,9664061455),(1570,12617969311018801094687),(1572,102265051004955),(1574,134156727894231),(1575,193520221151264),(1578,1089968428347703312),(1580,1026919682966675591),(1582,37782141952244445815889934),(1584,98967590600734),(1585,819754099772031039),(1588,837768498281513018),(1590,846779546095444138),(1591,846779546095444141),(1592,56826413414915840278855710),(1595,842269899086971035),(1596,810742502202146832),(1597,1035926881885814886),(1598,1089970077414260850),(1599,109415904089295917333446763),(1601,133605830893746),(1603,1094503917571063974),(1604,1094503917638443174),(1605,1094500068206264470),(1606,65289410570967669760229511),(1608,85772108242972),(1609,10469998625),(1610,122105197364106410368237602),(1611,224308023312483),(1614,128656954572938),(1618,3539006),(1621,435806883542358030672054009992),(1625,7969898747490334834833),(1627,120960373448861),(1628,15638143144),(1630,13355929156955920621615),(1633,96768768655499),(1635,10201276446),(1637,103915124400158),(1638,70730536080009972552138919),(1640,14094123101),(1644,13208386729564038815782),(1646,65288783476248604570755208),(1647,100059182276625),(1651,96768767614991),(1654,126452159406151),(1657,247605237042488134778759692312),(1658,103365905481785),(1660,8412566580757278351528),(1662,127008760987814),(1670,6936696433976766767243),(1673,1026940026146660506),(1677,16242221173),(1678,1089970077414260853),(1679,124806650757288),(1683,1089956879851757596),(1685,819684821075894287),(1686,1711436585662644269),(1688,777516413555760094553181634604),(1695,13356005718149585920047),(1704,3383358),(1705,6126025544605040431963892701560870),(1706,65972778180623),(1709,12618523254323059023903),(1712,129207784399023),(1716,15369650290),(1717,123617129618052973334986786),(1719,101166882226237),(1720,15053106169082238533698),(1722,134702188167317),(1724,206716307021912),(1725,222109000056931),(1728,10847144907794660253719),(1729,53198971783200660266270860),(1730,1040455770481934478),(1732,4381530368342877992106098368331910),(1735,963870385950048399),(1736,55617266144289887205113992),(1737,86322065752142),(1742,13208332681419566997542),(1749,767579650770305587601245257750),(1751,837755296490463263),(1752,108203104088588605979025455),(1760,102258474082319),(1761,1657383492113530910),(1763,79170072092719),(1768,9664315425),(1773,1058457524204880006),(1776,6641625096038660710431),(1780,10201563225),(1782,10469744718),(1785,10201727009),(1786,15704367182),(1788,10469744721),(1797,7464236255726741517752486557253666),(1804,1094503915624751258)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569749 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20414684490311 0x257e4a4834e8893 0xabc2d689310f99 0x1f4c2e68a6f1586) (w 0xabc27b496188d2 0x106c21085050a4e 0x1f444b0857b08b6 0x116e23487d300a2)) (q (w 0x26943da86fb0c99 0x260433886cd08b6 0x142c288850d09ba 0x1f1c26084b50822) (w 0x1443e887c10f6e 0x1cb423487d30f7a 0x250432c84591286 0x1082338c00108ae))) (q (q (w 0xbbc0a58b8f042e 0x1f043db86cd0df6 0x1f4c3de80510fa2 0x1ed404c85810836) (w 0x1b3600084591286 0x259628684e50ec1 0x13ac2c18af1118d 0x1b344c047158e2a)) (q (w 0x1c544b287c10f8e 0x11a44a187b50d6a 0x10ac46584571282 0x1f443e984590e5a) (w 0x10cc2998af68d9b 0x2642c086cd0862 0x11a43e987d10f6a 0x250c396845512f6)))) (q (q (q (w 0x10ce22b894108b2 0x24c417e84ed1305 0x16b45cf825f0176 0x1edc10b85330f9a) (w 0x11544bd84690f82 0x259422b89411286 0x25842bd87cb0fa6 0x116439684330f76)) (q (w 0x35ac20a425f8fa2 0x1ed2276c5b70d1a 0xabc27b8cd11ab6 0x1b3c22d84ed0b96) (w 0x14b433186910d8e 0x97c28585111ae2 0x1eec4b085830b0a 0x258c33889650866))) (q (q (w 0x1164215872d1286 0x1f443e087b70f8e 0x11a43e980010f7a 0x2a7a12fc7c311be) (w 0x10ce08e8495147e 0x2a4222dc4dd0829 0x173c24784ed926a 0x1a460188c248ce3)) (q (w 0x1b3660e82091b09 0x1b3e2b7823519f9 0xbd41bc8bdb1c31 0x7640eb859f05c6) (w 0x1f2401a83f119fa 0x97c21986c90002 0x67c08783ae87e3 0x13743c982030f6a))))) (q (q (q (q (w 0x7943e286930f86 0x5bc2bb83d113ca 0x12fc3e683f111f6 0x1f4c3e887c90af2) (w 0x1eec1d688f10d22 0x97c21986c90d9a 0x1b2454180010f7a 0x1ed2101c25f0866)) (q (w 0x1f4426e834d021e 0x252433880010f7a 0x97c21986c907b6 0x6ac1f143f191be) (w 0x23c408c891d0f26 0x20ac3e143e38fa2 0x173a349c7d109ba 0xdc07c869307c6))) (q (q (w 0x1f2c1f888df127e 0x97c21986c90406 0x245c396874087c7 0x1f2c2bd845901f6) (w 0x23c41f8c7d109ba 0x1f4c46f83e30f8a 0x219c3e643e38406 0x1efc1f287bb125a)) (q (w 0xfc40d688cf075a 0x43de87d10f92 0x23c433887cb0fa6 0x1b2410183e303ca) (w 0x19c2101c25f0866 0x23c42bb88df07e2 0x1f4c1018029004e 0x80e12f84330d92)))) (q (q (q (w 0x8de20b82370b19 0x1cca1f1c86b1235 0x1b0c34685b71ad6 0x13ac57785c703d6) (w 0x259439387431432 0x15ec6a8842b0c22 0x1edc3e385450f96 0x80c29d87d10f82)) (q (w 0x1f0c23480010f7a 0x1f142fb845a83d7 0x9b441c8d6b0c6a 0x35c452985970836) (w 0x87c2c1871d0a16 0x149c25f8459042e 0x11a40f587cd0b5e 0x1f1c00087bd0f86))) (q (q (w 0x14ec3e887c10f6e 0x7ae1f187d30406 0x80e08a81190d91 0xfc612f84910d91) (w 0x130436d85110951 0xf8c3e984bf08ae 0x15ec23487c10f8e 0x2acc3e587c30fa2)) (q (w 0x1bc26883db07e2 0x139427585cf0406 0x1f4412f84dd1922 0x11ec3b243f189aa) (w 0xc0456a8abc882f 0x20bc3b287270e86 0x133423d8d510526 0x14c429685cf0406)))))) (q (q (q (q (q (w 0x349c26e84e509d6 0x1f043db8c910fa6 0x1f440f587cf04be 0x80e1f183f109aa) (w 0x35aa12fc47b0e2d 0x25946b88b9f15da 0x1c9c1a284690ec2 0x1d0c30585830ea6)) (q (w 0x170441743019aa2 0xfc66a886f30682 0x187413988f10b95 0x14346b88b9f1ad6) (w 0x1d4c305858307e2 0x35441a287270e86 0x1ef43e98d270782 0x1f3c10183e30002))) (q (q (w 0x1edc3e387d103d6 0x2c8c6bd41eb8f82 0x80e122836f11ba 0x1994591820b03c5) (w 0xac4159862f039e 0x80e1228d3f0406 0x17921f1c4bf0fe1 0x1fa222dcb610a96)) (q (w 0xe8c0074577834a 0x2abc40545c18742 0x2bd432f40d781ae 0x165c2ca81bf00be) (w 0x1a2c332867303c6 0x15442bd82bb0d0e 0x1c744bd8273043e 0x116422a8527097e)))) (q (q (q (w 0x1d8c705405f8b5e 0x237c00e84008577 0x31540a5887d0fda 0x23dc47c897906fe) (w 0x10066b0854904ba 0x197e000886b1095 0x1424285841b05b9 0x38c3f6887d0a06)) (q (w 0x16fa16ec78d01ce 0x22cc2a186cf00de 0x1c341af8adb041a 0x1be000865f0686) (w 0x6dc03782850201 0x334413b887c80df 0x1bc3d780011096 0xb9c07380d905ba))) (q (q (w 0x20d400380e301be 0xebc43e406f8fda 0x3fc00e88b309de 0x1fb441a80011096) (w 0x167405586828203 0x22e04582b50e3e 0x1e343e78ab90476 0x1fb400081b70366)) (q (w 0x1aa414d40ab803a 0x2ae411d8ca50d0a 0x1ebc05583c3055e 0x1fb441a865f0202) (w 0x1bc17b830b156e 0x1aa40cc406f8002 0x197c65289050157 0x1fb441a801d0296))))) (q (q (q (q (w 0x1ba445a406f80de 0x40632886f3003a 0x1f3a13bc06f0fc5 0x2aa080c2770202) (w 0x40441a865f003a 0x290c24880f68157 0x51c09f88d309e6 0x20c40cd888b01f2)) (q (w 0x40600e865f1136 0x40432886f30dcd 0x1144eb8cab010e 0x8ec28a808b0f1a) (w 0xe5c1dd83b50772 0xe043e7839911f2 0x22d400e870b06fa 0x441a80ab0296))) (q (q (w 0xdd2037c7ed00de 0x4425865f01fe 0x18403787ed0f5e 0x18641a86ad00de) (w 0x127c21883fd1301 0x18ec2c08c4f0d6a 0x66432d809908d2 0x196436d89410216)) (q (w 0x26400e845706ea 0x226443788170fda 0x217c000884b0cbe 0x18643e883500c2) (w 0x1be2858afd0b01 0xd32045c1b10d89 0xd52055c3e509ba 0x140c20d850b0e02)))) (q (q (q (w 0x1d6c28041018a12 0x1d2c328841b0de6 0x6c6080814b0332 0x9de018802b0e45) (w 0x1b0216ec46908cd 0x17c43e87ed011a 0x18142b6878307b6 0x12fc2bc88b30646)) (q (w 0xa3c2a188ad116a 0x12d422c894300c2 0x217a02fc01d0cbe 0x9cc4bc81cf070e) (w 0x87c2e1861d0706 0x87e0308899102e 0x34c41678b9f1165 0x4200884b10be))) (q (q (w 0x205c2e586190b6e 0x1c9c030828f10de 0x197c22a86a71aa2 0x22ca185c8b50b1e) (w 0x1d4c185821f0c0a 0x17c25a849f1aa2 0x13044378a670cf2 0x22d444c801d0cbe)) (q (w 0x217c1678d30843f 0xa3c00084011096 0x1154353858f00c2 0x2b54459430b8cbe) (w 0x9d4309830b0c6a 0x87c2e385cd0c32 0x205c5338d710cf2 0x10ac465889910de))))))) (q (q (q (q (q (q (w 0x197c2608d510e4e 0x17e45a805f003a 0x12d402f84eb1165 0x2e7a02fc01d0cbe) (w 0x31f42e685cb05fa 0x21bc40b82bd0582 0x354439382af00c2 0x12d402f84c1093e)) (q (w 0x22cc45a801d0cbe 0x8942ba401d8d66 0x2924153405f8462 0x2152030cd6104ba) (w 0x123c294421f8dca 0xa4a185c01d04eb 0x17ac3c14323871a 0x234352869c8803))) (q (q (w 0x14a6643801c89e7 0x82a2b6c2450a55 0x26419982ef06d2 0xf6c26987a301f2) (w 0x15143d581ef0ace 0x1e740038bfb0a76 0x329434d848f0f3e 0x1e8a2b3c45911ea)) (q (w 0x28542bac41b10e2 0x1b6c2b3879902b6 0x80a2b3c00108ae 0x1c7416b82cf05aa) (w 0x329422c856d0d0a 0x16765fb801c8407 0xb5c4208a2b0ec9 0x14ec2ba8b448b7f)))) (q (q (q (w 0x10ac36d89d50bae 0xf0a2bac79b08ae 0x40cf8de106c2 0x169c04c8ad086c3) (w 0x138c3d687a31286 0x83c3cd82630406 0x6343cf82c502be 0xc743f183c3131e)) (q (w 0x1e5c0ee8311062e 0x27743ce87a70f42 0x2e42107c7b30002 0x98e2478b190962) (w 0x410786010c06 0x1802107c19f0f2a 0x83c1d08a5104c6 0x20942b3420f8002))) (q (q (w 0xb143cd81a10f5a 0x17fc18883c30fc6 0x14642a5860311de 0x27742f4820f0a16) (w 0x67c3ca87b30002 0x13543b087a2841f 0x123c2f282e104c7 0xc46285800113ba)) (q (w 0x244417d84910eb9 0x3e41a18408862f 0x12440778745063e 0x2e42077c51b0f52) (w 0xb5c18b80ef082e 0x98c00e85190f3e 0xb82077c79d0a16 0x5841be82cd082e))))) (q (q (q (q (w 0x742f5826301de 0x1ec43d989dd0622 0x14ca077c50b0002 0x14c429684e5173e) (w 0x1bcc2f583c10c1a 0x98e6a887530e86 0xe4c1b182d70ae9 0x9e45e886610d5e)) (q (w 0x68414984d90f5a 0x1e740b487a70f2e 0xaea13cc5eb0002 0xb1413c852f0a1a) (w 0xd0c1a383c3055e 0x27743d0879704c6 0x43ce819f0f66 0x159c5104279803a))) (q (q (w 0x634162807f0f36 0x24940af830f0786 0x2c6428185e5196e 0x1ec40778279091e) (w 0x83c3ca800113ba 0x2492077c2fd033e 0x48213ccb19196e 0x230423c80bf127e)) (q (w 0xb8413c851b0e8a 0x9e63d4848f0bca 0xb4415dcadd0add 0x10ac13188c913aa) (w 0x8cc13c801d0bd6 0xf0c1a18227046a 0x3bc3d883610592 0x27743ce87a10f2e)))) (q (q (q (w 0x67c3ca87b30002 0x37c3a240ef841e 0x9d42f2845b0a36 0x26a2113c383091e) (w 0x164c14985d90296 0x89c00e85eb05ae 0x3294215863d13aa 0xe0c1cd879f0f62)) (q (w 0x1e743d4820f01de 0x67c3d9800113ba 0x1dea077c1ab1be6 0x35543c7420f9a56) (w 0x1fbc0d4878e844f 0x8ec4a38daa846b 0x7bc0cd86150caa 0x9e62f3801c84eb))) (q (q (w 0xb461c282d306b5 0x1e3a169c46d0a25 0x28544464311858a 0x2d8c59b4317821e) (w 0xd8644f8ba70702 0x68c18b896d0d39 0x1b43c7839b0fa2 0x84411282a91376)) (q (w 0x1fbc435836103ca 0x28c4426837f10fe 0x68e0028381059a 0x227c62c8b4911c5) (w 0x68c490837f174e 0x455b41a38702 0xab2108c0070346 0x8441bf43179436)))))) (q (q (q (q (q (w 0x8445e986e28423 0x39e0738c9c86c3 0x22da1c2c2110dc6 0x22340bc850b0c42) (w 0x220c043837307ca 0x106c2d682890b0e 0x1d4c1c280ed0882 0x21fc22b8d510db6)) (q (w 0xb9c0d185491152 0xd841c182110dc6 0x1b8c176884d10d6 0x45fe40ed8422) (w 0x3b61c081a301da 0x720bccb630039 0x26409441a39246 0x7040de86488253))) (q (q (w 0xa5c4194211837e 0xa5e1d6884105ae 0xb9e15c808f1751 0x72176c48f0039) (w 0x178c00e42e985d2 0xe162f0801c86c3 0x721c9c5e50039 0x17442ff43ad8a8a)) (q (w 0x116e490801c882f 0x72236c5d10a85 0x177c00e44798bba 0xbde2e882f6891f) (w 0x72244c4890039 0x125400e448d891a 0xbee2e882fa892b 0x72179c2f30039)))) (q (q (q (w 0x17442a444d9942a 0x14c651f801c8a27 0x72299ca9f0039 0x255400e45438ffe) (w 0x15265ad801c8a8b 0x722b3cbb70039 0x2fec00e456f9632 0x169e5fc801c8aeb)) (q (w 0x2ae22d6ca8b0039 0x2cac00e45cd8ba2 0x177e58b801c8bbb 0x722f0cbc30039) (w 0x167c00e45e39906 0x1796344801c8b3f 0x346a2f3cc4d0039 0x174468e45ff8ba2))) (q (q (w 0x18565f6801c8c03 0x7230cc9b30039 0x322c00e46499472 0x19865cd801c8cbf) (w 0x2c72332cbeb0039 0x386400e46718ba2 0x193e2e8864e8d07 0x7208ec11d0039)) (q (w 0x20e400e41fb83f6 0xb2e165801c8d0f 0xcda100c2010039 0x17440a143378ba2) (w 0x125e2e884968287 0x72344c5d10e99 0x236400e468b9912 0x1a964c3801c8d27))))) (q (q (q (q (w 0x72354c5d1120d 0x209400e46ad9212 0x124e249801c8d5f 0x72359c94f0039) (w 0x5ac00e46c192a6 0x1b164ac801c82d7 0x1e92364c94b0039 0x13b400e46e38ba2)) (q (w 0x10ce219801c89db 0x18200ec93f0039 0x30ec41340618ba2 0x1b9e1768c9c8ba3) (w 0x1ba622c853d14b9 0x1c06467887910f6 0x3362386c8f30b95 0x18ec429472d8af6))) (q (q (w 0x1f340d287ea8e9b 0x1d8e16b87088eb7 0x1f6a3c6c0970339 0x18ec41f4793834a) (w 0x1e4c05484d50f2f 0x1f6441f40a98f7a 0xc8e28a83228f33 0xfc23ccc4d50f31)) (q (w 0x1c5c305847b050e 0x1f8c42782cd0be6 0x1d0c05484d5109a 0x202c21589d51aa2) (w 0xe2c1c38cf28153 0xf04149860b0442 0x13543fb88430be6 0xa1e0d3884f109a)))) (q (q (q (w 0x142c6a883a90e86 0x20ec3ed880b09aa 0xa1c1d4479b8152 0x202c6a8874309aa) (w 0x18d41c58d2c850f 0xd2c25a84030d86 0x20f43fb8843034e 0x1d0c30582210ea6)) (q (w 0x7321a5c4d51aa2 0x160c36186bb0d46 0x182c110834b0986 0x17cc1e085110a1a) (w 0x1fdc4218287109e 0x1d0c42684d5107a 0x10ac4ea8d510ea6 0x2a441d87db1016))) (q (q (w 0x149426f86ea8153 0x8865d7879c839b 0x1dea143c7930f79 0x2e8462e434b99be) (w 0x173c1628823107e 0x202c422814911a6 0x100e157884f033e 0x100c26fc0f116c9)) (q (w 0x67c05c80bf00fe 0x5ec1e14403850e 0x344a292c287033e 0xf6425383c302ee) (w 0x21142928149081a 0x2cc1438447033e 0x111e1d08b648167 0x21140a488c1016a)))))))) (q (q (q (q (q (q (q (w 0x2dc26f8287033e 0xa1c0cf84030166 0x2d7c0548686816b 0xac11c8147081e) (w 0xf0c1438bc5005a 0x29d43fc402d833e 0xf0c0bf8175005a 0x2d405780f301d6)) (q (w 0x1fe2016c19f050e 0x2a603480dd0056 0x2cc0168025027e 0x2d4143819f108a) (w 0x30422380c4805b 0x140a057c287033e 0x2bc05683c30302 0xa1c3fc80e101ba))) (q (q (w 0x67c09f802b005a 0x1e6c26c40ad816a 0x1b40348125030a 0xac056800b00ee) (w 0xa1c0cf8149027e 0x149406040ad816a 0x2d94056802d033e 0xb614380ad01e2)) (q (w 0x2d945e281170319 0x67c422835d06be 0x1f409d8135050e 0x2b6016828717ae) (w 0xb4143807d17ad 0x2dc0548182815f 0xd741af8b65178a 0x2bc0978287033e)))) (q (q (q (w 0x144419a40a9805a 0x3ec21784150566 0x210c41d86fd12ca 0x67c405883d0fee) (w 0x142c10b40b3909e 0x58456d81891092 0x208c2e789770166 0x213c40582e5040a)) (q (w 0xd7c5e2884d0686 0x117c0168bd704d6 0x30441f80b7010e 0x2a4057831516ca) (w 0x2ce14380ad033e 0x142c49580fb0b9d 0x1a4224818907b2 0x117c05987f900d6))) (q (q (w 0x21345e280c1016e 0x3ac1af8bd716ca 0x2a40a0831501e6 0x211401680ad015e) (w 0xb6143819f1016 0xb40228bc5050d 0x2114585828680d7 0xf0a054c02d008e)) (q (w 0x67c078813716ca 0x2f5c1e140ad850e 0x2a40c6807d0162 0x67c016806b015a) (w 0xe4a016c34b050e 0xb4110406b859a 0x2a623d8532805b 0x164a056c3ad1ac1))))) (q (q (q (q (w 0x360419640af8296 0xec0a440b3865e 0xd7c00640b58762 0x6a400840e186ba) (w 0x45e26e85fa8023 0x4d60028c071805 0xa72110c29705dd 0x1bec31781e70566)) (q (w 0x9cc14d41938326 0x9ae1b38303072a 0xa1e29f82230bad 0x9ac1b58521047a) (w 0x7b431887030d62 0x5540c8815303de 0xb5c11084090666 0x329431e869b0d0a))) (q (q (w 0x175a135c42b13aa 0xc1c6098297982a 0x18c40c987030606 0x164c420823d0486) (w 0x42c082818f0e12 0x1a1434d89d504d6 0x63e16b8ca50856 0x35d407b80db04f1)) (q (w 0x197a07bc4b9063a 0x15d42ce811d01be 0x237c442861a81bf 0x1ef40a587db109e) (w 0x3e40168cb70a06 0x151426a82ed09a6 0x14ca08ec84501be 0x20fa135c54305da)))) (q (q (q (w 0x179426a82e5943e 0x106c0b283db0bba 0x9ac3438503023a 0xbb4422802d01be) (w 0x134c08c84f8823b 0xf54211854707e6 0x1794343811d079e 0xeb4510426b85da)) (q (w 0x20fc1d78822860f 0x3e4183854704ee 0x1f6c26a811d005a 0xc1e2f2826b05da) (w 0x237c4118ba10ad1 0xf6c41f8a210e46 0x1f6c135830709a6 0x52c343841b005a))) (q (q (w 0xbb450d801d0a06 0x134c1ed82e484d7 0x1a1c20d82ed005a 0x1792172c5e509aa) (w 0x65c32886f30f32 0x9ac41d81ad0fb6 0x52c17280f9005a 0x208a135c2ed0a06)) (q (w 0x15a40438ba10e52 0xf64211883f0d26 0xe4c1ed84070962 0x1f6c47584d30c92) (w 0x1fe433280dd01c6 0x106c0a5807104d6 0x211401686870a06 0x17a4035426b85da)))))) (q (q (q (q (q (w 0xe34314835b00d7 0xb96427802d1076 0x83c41187390a8d 0xf6c38d8ba107e6) (w 0x29b43ed883f005a 0x1f6c46f8a1b0a46 0xb942a481650396 0x2d5c3de84d90296)) (q (w 0x142c08e82ed1616 0x1f6437f863d08d2 0x135441f884504d6 0x5a428e420f805a) (w 0x9ac10783cf095e 0x21242d0876e85cb 0x213c26c841b14a6 0x14ec17287bd02c2))) (q (q (w 0x1f6437989cb023a 0xb9601684d5107e 0x20ec0d6802d0ae5 0x9ac10784f50a16) (w 0x1bcc627420f85ca 0x1ef41eb865105cb 0xedc357883b0fb6 0x142c01680dd0ff2)) (q (w 0x192407c85e504d6 0xc1e176820f107e 0x25c049863309cd 0x22e41b9833d08c2) (w 0x195c32889430de6 0x23ac6a882e4863b 0xc7432688230d92 0xb441e87f71086)))) (q (q (q (w 0x3e41ed826b0a16 0x30c20d8545107e 0x72c3ed81150f3a 0xc1c26c8429023a) (w 0x30e10785e50c92 0x1d7c48283d70fb5 0x3e4285802d0c3e 0x2c2c3de838d0c92)) (q (w 0x4742a383ed109e 0x9ac422820f0a8a 0xb3402987da85cb 0x20ec17285e90726) (w 0xbb441e87f71086 0xfb44278b0b0f7a 0x83c2a2811d0a8e 0x14e061826b108a))) (q (q (w 0x1b406a82ad1045 0x1fe455586190836 0x14c39d87db11be 0xb406185470ad6) (w 0xf6c2f2811d05da 0x83c32480f90a8a 0x128c2544053907e 0x136c22b84c10db6)) (q (w 0x20f4421882d09ae 0x6b402985cf005a 0x30e2c784691076 0x20ec0d6802d0c75) (w 0x30c02985cf097a 0x35601687968187 0xbda08ec8df09aa 0xdf40c3830f01b2))))) (q (q (q (q (w 0x106020813e81b3 0x6b600086890785 0x1ba2107c3591421 0x4631426b8b5e) (w 0x76c2ab8b0e85cb 0x2cec6b443078ab2 0x12aa18ec1e10d4a 0x1f9a19ac6c31ad6)) (q (w 0x11ec403897f188a 0x155c4088d690bce 0x208400088450aba 0x227c0f081df03b6) (w 0x10ac4b18d510ea6 0x1f241cd8c7e8697 0x1c641a5850b0a2a 0x76c41085af08aa))) (q (q (w 0xcd21a5c1e103be 0x21dc23489650e2a 0x7bc1588aef1356 0x8ec63d88dd0af6) (w 0x11042d289a5060e 0x1a1450c834b112e 0x10ac37987270e86 0x15342ab8d51194a)) (q (w 0x211443488090ab6 0x77c0ed88210002 0xb92183c89f03c2 0xc1c0f081df03b6) (w 0x153418083c085cb 0x208442288691012 0x76c0f081df074e 0xb9418e85ff113e)))) (q (q (q (w 0x29ba183c8770002 0x20241a28609157a 0x20844b2884510d2 0x76c0f081df074e) (w 0x12cc393874315aa 0xb9418e85ff10b2 0x13ac43b84690002 0x224a183c89f060e)) (q (w 0xc1c3998c13159e 0x12cc65287430d36 0xe9c18e889f0bfe 0x155c0f082e510b2) (w 0x21142ac81df03b6 0x36c43c541db8002 0x22da0efc77b0f12 0x1cc41f141e1910e))) (q (q (w 0x612172c7eb0ee6 0x4435f41858366 0x1e2c10187908023 0x1df43bf87850eea) (w 0xc764d58860860f 0x3c430182a10725 0x6240c184b7025a 0x1ec0d989b68543)) (q (w 0x57c0ed88d300f7 0x1409081250262 0x2c2c0dc41318002 0x1ec02583d9090e) (w 0x40028121024a 0x76c57d407b83b6 0xbec20b831e8373 0x136400085cd0a8a))))))) (q (q (q (q (q (q (w 0x1341e8840b15f2 0x3403b81b30306 0x6e40c1807900ca 0x6cc092813300f6) (w 0x4c400080050242 0x28b4070407b83b6 0x4840d9807b0292 0x76c0988001000a)) (q (w 0x19a43428ca480f7 0x76c4d2846d026a 0x15d410085468267 0x10f4214876f0266) (w 0x2840c48c3b00ea 0x9ec4dc80d7134a 0xabc00082bd00f2 0x4d60ed81b30786))) (q (q (w 0x18643b780670541 0x6cc00082ed09b2 0x10946ed813284f7 0x40d980d7000a) (w 0x5f60be85048267 0x2c2c23b814f0831 0x1f8c099817d0312 0x3cc096827b05ee)) (q (w 0xb0411888db055e 0x4bc1e180f1001a 0x4ce0ed80010366 0x1a141ab8ba90539) (w 0x53e22b8ca50db6 0x35c4d28c3b0265 0x4d400688db0582 0x4c40d981250786)))) (q (q (q (w 0x1ec07980f1025e 0x76c00080050242 0x1064263850281af 0xa4438f41338462) (w 0x174433482e503be 0x286461d8bd10a8a 0x23ac65286850856 0x4cc50782390af2)) (q (w 0x6e400280010426 0x11dc1cd88eb134a 0x4cc1f685888267 0x1d2099c4770372) (w 0xf645e8842504ca 0xe6c1d180a10266 0x1b415b407583b6 0x49403a82c10a0a))) (q (q (w 0x3cc096812f0262 0x6e400080050242 0x1ec06b817b02fe 0xb2453a80b680eb) (w 0x6e40bf817b00ea 0x6cc03d812d01ae 0x57c00080050242 0x32941738be280eb)) (q (w 0x76c1ec407b8a6e 0x35e0ed88fc8143 0x3a090c1db11a5 0x76c006400f83b6) (w 0x260ed8008801b 0x2c2a096c1db1181 0x76c3a7413183b6 0x4d60ed85de8267))))) (q (q (q (q (w 0x1d120bec1db19f1 0x76c32f417f83b6 0x77e0ed8a5e8373 0xb2a109c1db1699) (w 0x76c100426583b6 0x9ee0ed83aa8403 0x2c52012c1db0049 0x76c1f542a183b6)) (q (w 0xb2e0ed83b0856f 0x1702172c1db0d89 0x76c05a42e783b6 0x3860ed80e0816b) (w 0x60a06fc1db01bd 0x256c24241db81e2 0x20ac4af849901a2 0x120402a809707ca))) (q (q (w 0xb343ac40d186ea 0x1b041bd853b13d2 0x149c3f589131ac2 0xe5c01f828f0fe2) (w 0xaf44798c610fba 0xbee15782c1058a 0x15ec29d8bbb0fd1 0xa8c45f85970af2)) (q (w 0x354439387eb0fe2 0x8ec01f84550e32 0x25e46378c6118da 0x100413242a38e0e) (w 0x73c1cf816104e6 0x161428a8a670f6a 0x12fc29382170b06 0x1f7c3f2803f0faa)))) (q (q (q (w 0xbf40ec87eb0fe2 0xfe31b87e10546 0x61a132c54b0725 0x22ea151c13102b6) (w 0x21941e383c50db6 0xc7c4358456863f 0xeb405680de863f 0xc7c000883c866b)) (q (w 0x5fe27d817e863f 0x200c35f8c010791 0x75c129434b810e 0x1c4c02a88e684a7) (w 0x1a6c36b80a30666 0x167a1acc31f120a 0x69c3f84395875a 0x2841728c20873f))) (q (q (w 0xfcc17684d2874f 0xe9c24484cc8757 0x23342ce43a785ca 0xe9c21f86190372) (w 0x134a1d3c3ad0756 0x2acc1f9816f091e 0x70c6ce880e82df 0x137419d43af837a)) (q (w 0x237c49987ee8763 0xf1e46f8456878b 0x35421e4c8df1949 0x237c25a43d591be) (w 0x18ac2328aca87af 0x1b6c085835506e6 0x237c18f845706ea 0xf6618f881486e7)))))) (q (q (q (q (q (w 0x14a21f1c9e515cd 0xc61d5803107e6 0x19841d680711835 0x237c204407184c2) (w 0x19d422884b48757 0x7cc31843eb91be 0x43c39783330446 0xdaa0f9c8df063e)) (q (w 0x25cc1e144038706 0x8ec4204407854e 0x103e08a84cc8813 0xa6a14ec8df0539) (w 0x237c14c429b91be 0xa7e46f829e8533 0x66a0cbc8df032d 0x237c0cc419b91be))) (q (q (w 0x67646f819c8333 0xcc2197c8df065d 0x237c196433191be 0xcce46f8332865b) (w 0xea21bac8df06e9 0x237c1e043a991be 0x105646f84148783 0x10aa20bc8df0ec1)) (q (w 0x237c22a441991be 0x10f646f84588857 0xa21fc31f0c59 0xc7c3184003863e) (w 0x111e18f86328883 0xf3216dc31f05b5 0xc7c35d43cd863e 0x115e18f898088ab)))) (q (q (q (w 0x198a22cc31f0d85 0xc7c3134477863e 0x122618f862a890b 0x120222ec31f08b9) (w 0xc7c250448191be 0x129e18f8abc8943 0x2e7a254c8df1349 0xc7c34644ab863e)) (q (w 0x12d618f8ba28963 0x92225bc8df0975 0x237c2224249863e 0x12e618f8750888b) (w 0x130a25dc8df0981 0x237c36c44bf91be 0x130e46f8d528983 0x299a263c31f09c1))) (q (q (w 0x237c14944d9863e 0x137e18f8d708527 0xf7a270c8df0a4d 0xc7c29543df863e) (w 0x13e618f8b2289cf 0x19f2290c31f0df5 0xc7c32d4523863e 0x149e46f85348a4b)) (q (w 0x14da294c31f0ba5 0xc7c287452b91be 0x55e18f81568a1f 0x33a14ac8df0529) (w 0x237c2fd40cf863e 0x68646f81a08a6b 0x10ba29bc8df0c21 0x237c312442f91be))))) (q (q (q (q (w 0x152e46f863a8a93 0x85a2a6c8df0c7d 0x237c34e421791be 0x3ee46f80fa8aaf) (w 0x31a2acc31f0da9 0xc7c0a640c791be 0x156e46f882e829b 0x1e0a2aec8df1055)) (q (w 0xc7c414456991be 0x118e18f84628ad7 0x119a2bac8df0f01 0x237c3a5446791be) (w 0x170646f88c28b13 0x1d922e8c8df0ce9 0x237c48f45d391be 0x15ce46f85728bbb))) (q (q (w 0x1fca274c31f09d1 0x237c08445df91be 0x17ee18f890e8213 0x25921f8c8df07e1) (w 0x237c4ae45ff91be 0x237c18f83008c13 0x6c646f81b08603 0x80a16ec8df05b9)) (q (w 0x229a101c31f11be 0x237c094461191be 0x9d646f82748253 0x24ca2dfc8df0b7d) (w 0x237c279461b91be 0xc7c46f826289e7 0x100646f840084c7 0x1ea2b6c31f0ad9)))) (q (q (q (w 0x237c0a7407b91be 0xc8e46f8322829f 0x9aa08bc8df022d 0x237c4af426b91be) (w 0x189e46f874c8c4b 0x1e32314c8df0ed1 0x237c107462b91be 0x18b646f86e8841f)) (q (w 0x20ca318c8df13d9 0x237c0c9463391be 0x237c0594193863e 0x35646f80d48167) (w 0x63e18f88df031d 0x342183c8df060d 0xd2a068c31f11be 0x237c1ac431f91be))) (q (q (w 0xd66221844a8697 0x1ae20a806b0755 0x173203ac00b00e9 0x69c0e6444b8002) (w 0x130630884c0839b 0x1dca308c3670535 0xe43f44307860e 0x23cc6e140398ee6)) (q (w 0x18ee0d487eb0e56 0x18fe3da84670fe1 0x140a32dc67f0951 0x124c06f465f85da) (w 0x25440ad8c928927 0x3072330c0691592 0x19840dc466388da 0xec436466185da))))))))) (q (q (q (q (q (q (q (q (w 0x56c3c8868712a2 0x48464981a90262 0x19840dc86491482 0x1ecc3f8819f05da) (w 0xb2c6c84661873e 0x2dc16482c71042 0x6a43c8803b00fe 0x19a63f8819f1926)) (q (w 0x63c285880510c5 0x69440f88a1082e 0x19f62dd83568ceb 0x26464984690cea) (w 0x19d621e89430fe2 0x21c0c884090551 0xf6c030835710c6 0x1141738bc680c3))) (q (q (w 0x67c33480b712a2 0x1e4403f81a70f66 0xb9e64987f10352 0x254407580e50309) (w 0x105c28582e7013e 0x18426984d109aa 0x1fc33a84a9058a 0x1ecc21e894308d2)) (q (w 0x1fc40d48791034e 0x24e2030c6611926 0x2f1c0c2838303d2 0x27c4a8851b01d6) (w 0x18f4000884f00fe 0x110c173409f8792 0x1e4403f819f017a 0x39664987f10352)))) (q (q (q (w 0x294331894d1155 0x67c072809f0952 0x1e440d387b31926 0x106450c88b10352) (w 0x1fc4000884f00c2 0x27e33088b71102 0xd542e585910535 0xb1425484690132)) (q (w 0x1c9c4a1809f055e 0xf241ea843d0d0a 0x1e4444080611162 0x1fc4000884f0352) (w 0x2841f7895080c3 0x254204fc0f301b6 0x50405080290916 0x1344266809f10e6))) (q (q (w 0x184090819f1926 0x1e42030c39f0f66 0x1863f880610352 0x27e29a85bb1355) (w 0x3e44d586390661 0x36e2a2864907b6 0x10f2072c2710491 0x358425441e99286)) (q (w 0x81c0f4839c84e3 0x29e447846b014e 0x1be20f4c4a30ad5 0xd6a173c3fb086a) (w 0x18821adc36b00b6 0x55a1cec38b0eae 0x15409580c7002a 0x21fc1a487a2802b))))) (q (q (q (q (w 0x4ae1628df2818f 0xfbe1d183a118f1 0x6c2204c3ad0c29 0x110e04c81b188d2) (w 0xf1a245c14b0331 0xf222a2c3e51276 0x10c425d45918d36 0xf1c36d846106aa)) (q (w 0x18e66d787dc8b77 0x19863d881a70fdd 0xb41a483c1073d 0x159c0fd439f8002) (w 0x12dc3ae8975117a 0x1ac16682e101f2 0x1a6c01682ed0726 0xfc3ee41fb8792))) (q (q (w 0x29dc18581fb055e 0x22f428586170b96 0x18f42f485f70956 0x14dc20b85ff0e4e) (w 0xf541e485df085e 0xd2466387d50fc2 0x1fc431b802d0cc2 0x1984663839f034e)) (q (w 0xcb201fc001034e 0x90c0c941fb83de 0x164c4208685070e 0xb40c782210792) (w 0xe2c2c941938002 0x4016818f0326 0x44e789b88327 0xfe01f80ee85c3)))) (q (q (q (w 0x175c24285550c5d 0x6fc16b823d0486 0xc2e1a483c081df 0x1dc0c1830f1311) (w 0xeb458743498742 0x12de24486c6873f 0x14de1108dc105dd 0x74608c807503a1)) (q (w 0xbba08dc43b0235 0x46c090443b8a42 0xc640bd808b09ea 0x74409f8175028e) (w 0x236c022835f11da 0x22e0cf803f0592 0x46e1d083a31041 0x74c0c6813b0409))) (q (q (w 0x1b3c0f841d180fa 0x347c16582b70686 0x56c1e1835d03a2 0x64c25441f182be) (w 0x37c35e81bb054a 0xb2c63481df056e 0x5a40008c611a3e 0x56c0a5803f06ba)) (q (w 0xb0c0e9419382be 0x57c29681f10326 0xf0c285808b02b6 0x2920c9c03f033e) (w 0x134420280bf054e 0xb2c0ef82b70142 0x3cc09d8137025e 0x263c03f807d00ee)))))) (q (q (q (q (q (w 0xf0c1ae81930312 0x142c045819f007e 0xb5c30085d280ef 0x2bc281412f88f6) (w 0x347c63480df025e 0x1dc1c183a10746 0x22c000802d0a16 0x37c149858680ef)) (q (w 0xe841d1811b1a3e 0x1dc04580010706 0x174c26a8ac480ef 0xb5c2f584150756) (w 0x161c06f882118d2 0x22c000802d1a3e 0x1dc1e1835d0686 0x742057c03f033e))) (q (q (w 0xec1418b3d0262 0x24ac060411b83a6 0x6240c18131026e 0x1f408d807502be) (w 0x1dc1e1803f015e 0x13d465940af833e 0x2bc08a80eb0546 0x1de0cf803f00ee)) (q (w 0x77c09981ad0bc5 0x56408d40af9a3e 0xd74057807d0316 0xfc03b867b0736) (w 0x29fa03bc08b033e 0x5741a440af8232 0xd7407880af03aa 0x46c09987e28237)))) (q (q (q (w 0x1dc163808b033e 0xa2c007411b807e 0x1dc163808b0236 0x23b402382a28237) (w 0x34340ea412f81e2 0xd7407880af025e 0x80c56f86f0815f 0x401680df031e)) (q (w 0x347c1508c6902d2 0x3c00681bb0d7a 0x2bc630812f8012 0x22c0cf803f0236) (w 0x1dc16284a9058e 0xe840978cca815f 0xb1c25480af0736 0x1de0458077058a))) (q (q (w 0x22e32081a518c1 0x2be0d2807703d5 0x83c3f5881d04a5 0x31c431c838d0646) (w 0x36a08dc7b50a2a 0x1fa40f7853509aa 0x4be3f78a7701b7 0x98c0acc38f0525)) (q (w 0x85c3f041838a2a 0x12a40c1812f0eb6 0xd0c64985150236 0x401687b50faa) (w 0x2bc16383c30fde 0xfc46d808b033e 0x207406d40af80ee 0x14540c1838d041e))))) (q (q (q (q (w 0x3e419840db8faa 0x175a04fc1ef013e 0x1fbc4f48b510e6a 0x14ec2d287ea8237) (w 0x46e16b811b041e 0x2d8407181150371 0x187c17685e90726 0x38e1c183d50ea6)) (q (w 0x324c31c85150236 0xb41cc827d0512 0x2bc1c1803f0002 0xe9208dc0770f6a) (w 0x46c05780770e0e 0x46e0d281ea815f 0x129a057c077015e 0x36c2a6834708e2))) (q (q (w 0x188430f87e90bea 0x83c1918753103a 0xe343ea87ef07aa 0xc8c3f740db8a2a) (w 0xb1406d84a8825f 0x4bc07183c3055e 0xb40cf87dd0a2a 0x2bc1ae82fd0002)) (q (w 0x1dc64981eb007e 0x36e03b81eb034a 0x8ec53b88dd0fd1 0x77417486c10ed6) (w 0xa5a071c4a9072e 0x1c1433984c3064a 0xe441a38d6b0c5e 0x17ac14982631022)))) (q (q (q (w 0x1d4c34289d501c6 0x14541ea83c90832 0xb43f287d50fde 0x324c1b182fd0002) (w 0xb1425481eb055e 0x36c0cf83970786 0x1dc01f80af06ba 0x10dc54c85d6815f)) (q (w 0x7ac0d280ae81b7 0x149421d407780ee 0x8f40f381ed0c5e 0x1a1414d829d0486) (w 0x242c5ec40af8792 0x67c01f835d00ee 0x3f408a81d481c7 0xa0c098412f83b2))) (q (q (w 0x3f403a812e8307 0x4be078835d03b2 0xbec27081a90f15 0xf0c15783631322) (w 0x4645b4800500c2 0x30340c6844d15f2 0xd74071812f0306 0x67c0ee803f01e2)) (q (w 0x18603b8bd90742 0x1ca434385130b45 0x8c17c8af900c2 0x4fc2c6818d004e) (w 0x1408c82830306 0x3c41d080e3025e 0x67c0ec81dd06ba 0x18603b8bd9007e))))))) (q (q (q (q (q (q (w 0x46416580410011 0x45403a80108083 0x38e03b8bd9007e 0x2f640af815b0021) (w 0x61457c8212825f 0x3f409f804b025e 0xe8c02080e3076a 0x1dc5ec803f033e)) (q (w 0x132c050404b80c2 0x4840a080430052 0x4bc08c80410102 0x67c0258187031a) (w 0x18403b8bd9007e 0x13d408c8c8c8083 0x50420584d08087 0x4c427a804301c6))) (q (q (w 0x1dc5ec803f033e 0x3400840418082 0xfb405040438012 0x1e440d487f08097) (w 0xfc08c80e28103 0x3f6212821281c7 0x13411783c302ea 0x3cc268840b0142)) (q (w 0x440cf80e3028e 0x2f6401f804101d6 0xa4268404d80ee 0xfc0cf8147009a) (w 0xe1c184402981c6 0x7941e9404d8bee 0x30ec1e48685053a 0x2da461d814e825f)))) (q (q (q (w 0x403b83db07e6 0x4e4071812f0952 0xaf425482af0052 0x10c1d1819f0786) (w 0x2f64030804101d6 0x2e4a097c03f00ee 0x18ec1834141884e 0xf5439381410307)) (q (w 0x40168bd90316 0x4bc00882bd0952 0x67c02183a30786 0x2f6402080eb00c2) (w 0x1dc01f80290242 0x14a41a2804c825f 0x10643b9877d015e 0x1a1414d81bf053a))) (q (q (w 0x184c15d404d8792 0x1c341a0852914ee 0x6a423987dd0fd2 0x14e414d829d009a) (w 0x27546bc81831876 0x1bcc39387430d0a 0x8941ea83c90832 0x135411a82af0462)) (q (w 0x8e42bc8608815f 0xa7402681e508e6 0xf243a186851af2 0x136000802d07aa) (w 0x308c30585eb0729 0xe9c4a241418af2 0x61630585630bd6 0x249c31084d9039d))))) (q (q (q (q (w 0x14ec0c285830b86 0x79414f823b05c6 0x1a1450c81410472 0x1dd418387430ea6) (w 0xf2420c82b10f0a 0x1cac60581a907aa 0xf0c1c18c3b009a 0x3a40cf82f5015e)) (q (w 0x4016823501d6 0x13540308bd901c6 0xfc014813900ee 0x4bc10a81d70082) (w 0x1e240d48038809b 0x57422d816f0073 0x8ec1bf867106f6 0x14e439386850536))) (q (q (w 0xb403083d50792 0x2f641cd80e30002 0x19ec61d82af00ee 0x1dc5ec803f009a) (w 0x30742d08212809b 0xa9c1558c230022 0x2be5ec82391986 0x3ac0fe80fd0021)) (q (w 0x1dc5ec803f0082 0x3a4057826881d3 0xb041e1867b02ea 0x4bc0eb804d0952) (w 0xa427a81210272 0xfc02080eb033e 0xa6071807717b2 0x330c15582050021)))) (q (q (q (w 0x1b6c1ab8dc6809b 0x2da461d83c7029e 0xf6c03b80011566 0x104014813b09a2) (w 0xe2057c0e3007e 0xa342de80a107c6 0x28640c1809f04b2 0xf2420c87270d36)) (q (w 0x4403c818b07aa 0x3cc02684a9015e 0x38c000802d046a 0x10c09d83b50686) (w 0xfc02080eb06be 0xef403b806117b2 0x112405040398052 0x1b2c27b825107da))) (q (q (w 0xe401a8011041a 0x40cf83bd09a2 0x4ec1da80e301e6 0x3ac014835f0086) (w 0x1845ec803f0082 0x4603b808100ee 0xa60e581c90b3d 0x2e405e822f009d)) (q (w 0xe615284a8806b 0x68a01fc21912f9 0x7540144041822a 0x14bc1398620809b) (w 0x11542e385c9039e 0x13e2fa8aef0962 0x13c238874101f5 0x1d0c1a383450c16)))))) (q (q (q (q (q (w 0xf54217897b0e4e 0x1faa027c4dd0856 0x92030c7ad034e 0x96075806301ba) (w 0x3cc0ba80d70a09 0x363c0a3813f025a 0x405b80c1004a 0xd7c16480450022)) (q (w 0x67c1d183a1144a 0x10345de80a0804b 0x40088d8f0066 0xe8c1d08a250592) (w 0x1fc0a4813f0cce 0x940c0817b02ee 0xe8c512835f008a 0x21ea012c19f0742))) (q (q (w 0x13542858033882e 0x52c314887a80c7 0x19643f58063030e 0x337409f83c701f2) (w 0xf0c16280b10952 0x1f4512835d01e2 0x18e01288db033e 0x26e400080b51b11)) (q (w 0x1dc26a803280ef 0x2894078818d0a16 0x236c008819f1372 0x228a019c063004a) (w 0x1bc203bc12d027a 0x1f605e817300d2 0x249408787210725 0x21240ae87eb10ba)))) (q (q (q (w 0x1db459e407f8686 0x17a403f86f10076 0x1bdc34d88cb0c1e 0x1f422f83410dfe) (w 0x63428584fd00ee 0x18c000819f018a 0x173c45784dd0686 0xd7451282c70022)) (q (w 0x1de01288db0066 0x1a41ed81f90de1 0x142c36d818906ae 0x45c20b83c7114a) (w 0x21c22f887b09fe 0x1dc09b8b3d0182 0x22bc51284dd058e 0x67c019834306ba))) (q (q (w 0x9446d80110b9e 0x56c062403380c6 0x94031803301d6 0x6a43f5402580c2) (w 0x963ad80250f16 0x2a4408a80750de1 0x1c5c4584033899a 0x1cdc019847b00c3)) (q (w 0x212442e82d70856 0x10dc12540638002 0x1484220862f0cf2 0x164c16880570712) (w 0x54408581051082 0x1a616b83b30da6 0x217403480630f99 0x212401288951026))))) (q (q (q (q (w 0x1a6c48287eb0002 0x18e45783c90c7a 0x11ec215873700c1 0x18416687e280c3) (w 0xce03188af0066 0x12ac030c3470c19 0x27ec27584e500b2 0x9440985eb0a92)) (q (w 0x1661ea87530e86 0x162031c47b0ba5 0x1f34458851502b2 0x22bc00088490066) (w 0x1662a5887a8067 0xce01984d5004a 0x1f3443d82dd1161 0x46408a86f100ea))) (q (q (w 0x135402c4069804a 0xcc01280690c92 0x43c01284808067 0x21243f580331112) (w 0xe1c01f40598002 0x5c41ce833311aa 0x1a9c4bd89470de6 0xb7c32986550ca2)) (q (w 0xfe16b810f0dae 0x1a7c1c585b90799 0x2e92034c35112fa 0x136c034c0690606) (w 0x235419e821909ae 0x251c37987210666 0x194c32a865112f6 0x135c39e407785ae)))) (q (q (q (w 0x21ea03ec47d0be2 0x2224087802512d6 0x1fac00088490066 0x27e1ea875280ff) (w 0x1fc03482190c65 0x22c403e8127013e 0x2224087885d05ae 0x442487eb0066)) (q (w 0x1102034c813112a 0x1a6c0e783330032 0xd145a886ff0716 0x27c03488d5068e) (w 0x54c0aa80770146 0xb5c4588127007e 0xcc444810f10ba 0x9400088490fd6))) (q (q (w 0xb5c1d58813112a 0x4424810f10ba 0xfe01988890fd6 0xcec1fd801b0df1) (w 0x43c4288c4500d3 0x1bb416f84ad00aa 0xb5c39786991282 0x1f626e88ae80ef)) (q (w 0x9444a881300ee 0x1fac000884910ba 0xfc28880331112 0x1f444440779162) (w 0x114443d407f8066 0x258c379834d0676 0x27e01286550ca2 0x250462280690699)))))))) (q (q (q (q (q (q (w 0x1b5c0aa83c70dda 0x43c012807f013e 0x204c3f580331112 0x4424885d112a) (w 0x1a6458803f0a22 0x15ac1a683fb0675 0xd3204fc51109be 0x2224087802100fa)) (q (w 0x1fac00088490066 0xe2c1c3863480fb 0x27c03e84b502e2 0x258c37983330432) (w 0x195432886a7128e 0x1dc03480a30ca6 0x217416b88b1007e 0x43c01288951026))) (q (q (w 0x442480331112 0x13741d4403f8fd6 0x22bc0198889004a 0x6cc1cd80d880d3) (w 0x1a428585150f9a 0xfc45880590296 0xb0418d403f8002 0x9fc0328a2504ce)) (q (w 0x584174837f0312 0x1660d987e30736 0x1961af82c10785 0x74c34b8209054d) (w 0x289415e807904fe 0x1960d9800100ca 0x1a6254867f10f5 0x62407880eb00ca)))) (q (q (q (w 0x22240878025030e 0x1fac00088490066 0x142c28a87cd0366 0x43c012806880cb) (w 0x2d842cf40699112 0xb04134856f199a 0xe8c1d08a2500d2 0x1fac000884900ca)) (q (w 0x14543e680590066 0x120201fc03f0a16 0x43c012803f0296 0x442480331112) (w 0x170201fc8b10fd6 0x1bfc48286d70296 0x43c01f8025067a 0x22243f580011092))) (q (q (w 0x22ba019c07f0066 0xce01987ad09de 0x152a01fc0970969 0xce43d8033004a) (w 0x16600c801b0889 0x19602d805d0ae9 0xa62034c2d70665 0x117203bc21d0432)) (q (w 0x12a203cc107097a 0x93c254407d8ef2 0x27e50184a880ff 0x12a2057c3eb06e9) (w 0x2b425440b18d9a 0x2d618083c0815b 0xf5c43a880105cd 0x15400d80af0752))))) (q (q (q (q (w 0x1bb41a9848106ea 0x115a00dc5d1078e 0x143423280cd0dbe 0xf5c4b189430946) (w 0x2e620c843d0752 0x174205ec9630831 0x294a062c01b101a 0xaf412940cd88a6)) (q (w 0x1742a240d78002 0x23fc08f80930332 0x258c4a184a308ca 0xea41eb810d120a) (w 0x15741e48419087a 0x110433640dd87ca 0x55417740e383ee 0x7dc33584890126))) (q (q (w 0xb5c3908333068e 0x1a2074c3c90d36 0x37441f4069821e 0x43c421810f0fee) (w 0x1e40f48c4e81bb 0x31606e80c481d7 0xa7a06ec47107ad 0x352078c1bf037a)) (q (w 0x3c02140f392ee 0x41e2bd804e8087 0x18fa086c10f0901 0x155c3c741158c6e) (w 0x186c32c87ef10fe 0x89c1ab4117878e 0x1b6c25e87ef10fe 0xf1c08b83d70c36)))) (q (q (q (w 0x43c061883e822f 0x47e4b483388187 0x49e62788d510fd 0x4b645480d110fd) (w 0x4be00d84dd1036 0x15aa09bc47b04f1 0x111c382407980f2 0x12a209dc5410273)) (q (w 0x35e444e413d8552 0x1184288833e8283 0x92c22086788293 0x1b6c26a84f2829f) (w 0xf241e383d7120a 0x11941f0837082b3 0x1c0c22084d9012e 0x11ec20d85db0a7e))) (q (q (w 0x163c28585030a0a 0x12d40a4856a82b7 0xf5424080970de6 0x6a0b7c375015e) (w 0x173c0b8c4dd021e 0x12340b5840882e7 0x105a0b5c3ad0a62 0x12ea0bac4dd0a16)) (q (w 0x5ba0bbc85308d2 0x206c42688b7021e 0x11ac0ac417b913a 0x15442a98a6e82b3) (w 0x11ec26e8c448303 0x116427285fa8307 0x2ca0c2c1490822 0x35ac3068c130436)))))) (q (q (q (q (w 0x1bd42b681850cde 0x197a059c2d70bd6 0xea4240850b0296 0x626085819a830f) (w 0x12020c5c1b90b9d 0xcca01fc375007e 0x197c2e7418d86d2 0x139427582da831f)) (q (w 0xf540bb854b0e4e 0x5de429846910ae 0x165a053c0a70f21 0x140a0c9c2410b66) (w 0x1874285836504be 0x68e0a585eb0ab6 0x62e07c810f0315 0x16aa0d6c6d701e5))) (q (q (w 0x30c2e741bb81be 0x135428586ac8187 0x1f620e8c7d9189e 0x154c30e41d389ba) (w 0xf5437941d58aaa 0x7a6043819c83b3 0x24c0698447043d 0x19640ce862b069e)) (q (w 0x12cc39340d38dda 0x25c0c4419d8302 0x7c653e85048313 0x152a07ec15f01f9) (w 0xdd407c84690cfa 0x152a0afc3c70db6 0x26141f280d101d6 0xf54379885710b6)))) (q (q (q (w 0x28641d783c70db6 0x147c40f40eb8832 0x7e60df81c31026 0x2f2c0b7814900f1) (w 0x20ec3fb884f01aa 0xf54379883f1086 0x38a03cc3c70db6 0x2ca071c219037a)) (q (w 0x92c11382070f0a 0x10fc1548677058a 0x8ec1378057010e 0x21042c98199037e) (w 0x1d0c379810b020a 0xf1c32c84b30ea6 0x2ce2548419128e 0x115c2f685f1116d))) (w 0xd5c292855508ca 0x11ec1ed81130bb2 0xf1c36d84cd09a2 0x89c41913aa))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,183),(1,1805962143481282566),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1761313),(10,26127463991406715145169588564263474929107327959055),(13,396364598112149526),(14,118207097659506),(18,15704342561),(20,810728206537638002),(22,12214255649),(24,1058472920454586482),(25,1917034),(26,515043508537341656271311437958),(28,792727004046802990),(31,123615579906890551083130902),(32,1035946122064060530),(33,810742502202146849),(37,1040449725651321031),(38,80273610948722),(39,309521583664761586384086777889),(41,118209714733110),(44,517972787932028935),(47,127006882013353),(48,13872496542763148828713),(49,116006262300722),(50,58830448975883),(52,93695994163116321102151711),(53,63473070155292609173970966),(55,1504286944178855950),(56,1058472918575571058),(58,10537328779),(59,1360118426701742121),(60,6863008498384514580511),(61,8486322008206633984042),(62,12550774830),(63,102815948431406),(64,9664692257),(66,111611974221965),(68,129202415288454),(69,810742502202245153),(78,1504258906229694478),(79,842268248410013742),(80,14228750536),(81,10551929453568162258958),(83,963849493416829007),(84,124259041951827),(85,12618117938602933084182),(86,1058472918575366190),(87,3247018813573319352342),(88,127008760717358),(89,156546838043034403108076745611067581980688),(90,2535600817009057835389477812887586),(92,309519467896949264999437090848),(93,129207784300683),(94,343),(97,71032287946592605601783831),(98,569507428439282448180212662303),(99,83568118669367),(102,109412398843081409199398927),(103,34456525915544701768908806),(104,282281462007011051268118667286),(105,71282163684086375678262412946939527190),(106,12214534198),(107,129208052736173),(108,544750443698991235197847158899),(109,276895188119542529707702894009510433681369394770706466),(110,5906178080),(111,1017931725769457778),(112,101716369547403),(113,30829711536184471387717638),(114,32945368614000418885812230),(115,1053940729431351434),(116,1349351631349145734466019032249844137680060422),(117,569508637328136512118181855263),(118,8486344543255389225080),(119,503637012683250568798615480422418822086662),(120,166029410197518),(121,14362787894),(123,1103506163989913714),(125,66526628208720),(126,112713364906123),(128,7748326109286393708558),(129,117659959230487),(131,309521583627868098236667674657),(132,11437373171306787553299),(134,391843406298734618),(136,118477903405421912725274630),(137,2408773149202216900053526609257309789181034502),(138,10469244958),(139,79170676326432),(141,10469253151),(142,14564114486),(143,15238046532859849269330),(144,119311441690777),(145,1058442681200550027),(147,193520221216800),(148,355810211233259546),(149,97318524354593),(150,569488690052112845996042739734),(151,8486015732094817525782),(152,14832697501),(153,98968060395688),(154,8671010165468786425970),(155,124256760250451),(156,1598796560622239750),(157,34458297014635613919461382),(158,96768432914478),(160,25233760344),(161,8634040092485383184499),(164,1585335793613381664),(166,1012721392360838498943123038222),(167,262457192598933338477446643718),(171,17530678889124769464139782),(172,968317352741691409),(173,2268343350421034819254806426978885556837632040001169670154),(175,968317352741691406),(179,128657626120331),(181,8671010163267883942002),(184,544983387358887967),(185,963836844402016287),(186,121504155754575),(187,56219625949604372533428256),(188,842266599142613106),(189,55010552402899919991734303),(190,851283145722814632),(191,995413728840736918),(192,24696889423),(193,12618523272465000882207),(194,123323420671536547930693664),(195,7932613410433286791190),(196,10551893424771143294983),(197,693617018469081111),(198,93693927983656080322551830),(199,120956614754390),(201,13356005718149585920045),(203,1288047087694594070),(204,1288047087694594062),(205,1288047087694561294),(206,6778642491),(208,68727262240860),(209,940946260107434379333461303323),(213,10470228001),(214,86446092128612496764559386),(215,11585393033590585540658),(216,945799354604838926),(220,118207835979890),(221,68311171816739776359555095),(226,1040455768535548038),(227,94018043199622),(228,98416089710726),(229,124804368777350),(230,3210093800229515288601),(231,14905419600110310195234),(232,12987566292009107447840),(233,1585333595127013408),(234,208915598712892),(236,353),(237,56826191963904516446953612),(239,98967590625448),(240,14362312793),(241,194621209362531),(244,1288108110589935638),(245,1277980),(248,129207784521882),(249,421969577030705656456758333513648002187274),(250,193524516454432),(251,10847144907794660253702),(252,15703957539),(253,11437445227251558137903),(256,8523368657785053610098),(257,309517352276634317414853787679),(261,463901001343385614),(263,68726658138172),(264,247723820377620494),(272,34758794277445106609111062),(273,1819518574713471015),(275,79172890517519),(277,128104850071694),(278,8375664084311025746090),(282,9664659489),(283,1908873),(292,17531121683048928624328710),(294,14905446625006609326090),(303,13651540942794041221170),(306,995410979054829682),(307,1053937981860438154),(309,563013182521401386),(312,129207784398894),(314,3813556026193075980536481566605326),(315,1058448728514551943),(316,124258908258418),(317,810744151738220686),(320,1058470170803470504),(321,118210990121095),(322,842274296999182481),(323,67133519155187911042231414372339908647),(330,3288653839),(333,1360113478899417102),(334,1360113478899384334),(335,1360112928808026126),(348,8486322008206566809616),(351,842269347316768798),(357,101716369547399),(361,3800421135786149535761),(366,68724778598429),(368,95118293139601),(369,129207784276138),(370,1058472920589369458),(372,102816485367922),(373,1040428282691068039),(374,14430134386),(375,247715023680618510),(376,1022419930287661190),(377,102816350888050),(379,819754100241612915),(380,1044962121572802695),(381,97318523584542),(389,4612231017210124361753),(390,1630431714545877034),(392,97318524092432),(393,1040455773166362759),(394,7969808679346279465096),(395,7933045803835532099719),(397,842269898684211353),(398,13208706482936276795430),(399,80273610948623),(400,842269349062525062),(401,563016481592795165),(406,1396146674501828646),(407,1396146674501828630),(408,1396146674501730326),(409,1396146124410372118),(410,8671010164367127076978),(411,7852679246),(412,12618608874393092939858),(415,193520221159456),(416,193520221225040),(421,71946777681972486200700469567958466566),(425,1540279456911474710),(426,1504246261309063182),(427,1504246261309030414),(428,8154384206473894936712),(429,1414163272303001611),(432,134155586650226),(437,1414163272303001642),(438,1414163272302936090),(439,11142315338119512449038),(441,138849496507191171376971297960972481839114),(442,17594266599438),(450,134155586912370),(463,71032952232041246404968562),(468,6174736416),(469,30790016974870),(470,129208120270962),(472,1585333595127021600),(475,129206710657163),(480,563016481593032760),(482,47834124779550),(483,428),(484,432),(485,29922832695026112912244742),(490,413),(491,5906235424),(492,2028456387322359838346022978994186),(495,8276050094276458866467115964661770),(500,12027664488512367419398),(503,851272699087028240),(504,4612231017211265515608),(506,111229809129357253850562576),(508,103366643605651),(512,563016481593188412),(513,1414234190802993194),(515,777481961752963220729441509426),(519,972895731106128019),(520,1585333594590093344),(522,66528238829624),(523,6174736463),(524,420),(528,1486246156249423882),(533,416),(535,66527433523256),(537,15167807602),(539,11437526291494759424041),(540,1630361895557636173),(542,424),(543,1787947744971800582),(544,1823976541990764550),(545,945799355611480095),(546,517972787932479526),(547,1841990940500246534),(549,842266599142604915),(554,1824012830304206920),(555,1747451636638908488),(556,1837523629186318408),(557,842271545871089778),(561,1837523629186359375),(563,68724845707293),(566,15705333875),(571,1769969634775760968),(572,134705409581170),(575,32438948806682),(576,17594266632214),(577,1522263958689046546),(578,1751918947952836614),(580,1769933346462318598),(581,1288114707726852110),(582,14295916658),(583,124808731189362),(585,1017931725500735602),(586,14161174642),(587,8634040081488521805939),(592,63140865398124028221031242144504447048),(594,6288294709540321106910483858055195),(595,37782953631507184999530530),(596,1425454),(601,3383355),(602,15089702383366206349318),(603,1472695771055865862),(604,517290344743221005784890492409459530735650),(605,6174670880),(607,66528238952536),(608,4612077875028900044814),(610,1585355589789130782),(611,62476251402708054862894843430483329058),(612,3394556719773790756886),(620,1824026575273435208),(623,1837537374155546696),(625,3473467),(627,2535548806298001085418097323819039),(628,299611715936415142285970522137),(630,1017931727379685490),(632,1035927976699158551),(635,96768768565387),(636,14942074387581001416719),(639,15638077608),(643,120959836577949),(647,1837523629790265373),(649,15436898419),(655,563008783870550058),(656,14351814606019314769930),(657,247605841542286926641138581510),(658,14351832620417824284678),(659,517972787932512298),(661,26391433527334),(664,124259109388402),(665,124259042738290),(667,56219293610941029929926678),(668,463901001410535438),(671,194620672491619),(673,124259646742642),(675,15705358563),(676,68725382578205),(677,5906227232),(683,10551893412126692392977),(684,32156760415885819247750630545068359802523874344966),(685,563016481593196636),(686,463919145969901590),(688,32989308600346),(692,68727262240828),(694,2535566149850188328264132368547871),(696,102816753819818),(697,10201301024),(698,58830449360938),(699,126450682568733),(702,130871532847266911867846670),(704,183623744045070),(708,24181431311140196295327758),(709,15638249672),(712,311),(713,517946946456313882),(718,124259243802738),(719,124256894992498),(723,124259243827314),(724,1040455773099180166),(726,1058472919716937842),(733,43435876941838),(735,8117089873214856159274),(736,693602726965411862),(742,6899902032168378056819),(743,1753174),(745,63779392602162),(746,127005338452137),(750,8053784608),(752,846779544618819698),(753,124257230536818),(754,118761685311602),(755,134155586953330),(761,819723859510845494),(764,13724918087124272185396),(766,1053967120931905690),(769,16443408564),(776,91276150149420264703877134),(778,8338874179505261527154),(780,118208976740466),(781,66526292607008),(785,14094123083),(786,47834259308566),(787,102260487438368),(788,10551893420373029634070),(790,517973337956999210),(791,14315123789751604543522),(792,11142315338119445266446),(794,15089887040847405711394),(795,663582),(798,3547451),(799,85767275937822),(802,8634112156672665083962),(803,12550750365),(804,118761685434482),(806,10551893420373096783894),(807,1058470171608981619),(808,3383583),(812,3514655),(813,783669768019501078),(814,14020376745076430102620),(815,120960708722802),(818,120958829617266),(824,6936818044912748806259),(831,355810211233259542),(832,255041945254986797511415685134),(833,1058456975120220274),(834,3547439),(835,120960709116018),(837,1058473471284396146),(839,103366957998188231465033759),(840,127008760848519),(842,64684246315537051739750414),(845,3547447),(852,963881381267652723),(853,1693419988129865753),(854,1058466873208397938),(857,102816485163122),(858,12322785372643577421855),(859,3318099),(860,15436054633),(863,80273610948638),(864,102816485294194),(868,71031291772857637833588850),(870,127008761045127),(873,10551803340134145040398),(875,10551929453568162258970),(877,3514703),(881,950359589014364275),(883,1053960520640577650),(886,3514711),(890,14020088509751536082989),(892,2028471242300489109506482273075206),(896,8634112117639532363818),(899,12685107230),(900,481917599077490714),(901,102816283861146),(907,13651153631026661179442),(908,3416427),(909,396360202615783438),(910,3481963),(911,1360112928807968785),(912,11437499272096421175318),(913,1058448728514674830),(914,396364600662482975),(917,79168125919262),(918,13208413755560050876454),(919,11437373169657520209951),(921,1693419988130259000),(931,102816753819802),(932,10201276503),(938,11585037196439035723823),(945,4243233054552609906714),(947,199018785882147),(949,8633923006042299809964),(955,8633918497494601515146),(963,1035927981531652239),(988,128655411011631),(1003,193520220766225),(1004,193519952715808),(1009,12550815901),(1018,116560246309013),(1020,819735405792378934),(1022,837749804301860922),(1025,80273610948686),(1030,126449676247070),(1032,14020088512500852416604),(1036,13356433585953380851754),(1038,127001244287006),(1051,13651153631026661310514),(1056,517946396431958042),(1066,103375628089502813068115986),(1117,183623744045126),(1119,202325843836958),(1122,3383655),(1128,1053960520640651402),(1130,1585333595462623264),(1131,3732409073848838952774638649884808),(1133,103365435662481),(1134,11142297321521979711530),(1136,1040455770481967273),(1138,1504258906229694538),(1140,1693479911446478878),(1146,3481959),(1152,1612355193965133894),(1153,202325843836976),(1154,3547423),(1158,6774587281134563385326454354542662),(1162,481918149437284378),(1164,1040450275608043655),(1171,14020088512500382261301),(1172,1612345298024603689),(1175,8634112154473641828406),(1179,91277847448039477437923375),(1182,117660227149882),(1184,3514721),(1187,3449143),(1195,3481903),(1211,117659958714422),(1218,12482912314),(1223,8117414155484147122321),(1237,1612355193964904486),(1239,127008761258150),(1240,1053905541636317214),(1252,842274297200484497),(1257,14362542169),(1258,3449203),(1267,13208332681418425950255),(1268,7852679198),(1275,684613667639451678),(1277,1711436585663037469),(1280,120960373448851),(1291,1657393389530382384),(1292,3449191),(1305,102815948423322),(1313,14094540954),(1321,1630371791766306890),(1335,202317388120143),(1339,129208119345182),(1357,129207381934285),(1365,115462278439051),(1369,1040450275608019079),(1389,129205167038618),(1399,202318528970829),(1401,222108463186019),(1407,1040449725516685447),(1415,8560329705972183711912),(1426,55616823422429918951276689),(1436,1657393389530579023),(1442,8670987639222433071242),(1447,13651153627726985224245),(1454,14564376781),(1460,1179729),(1463,1657391190238691376),(1467,111063292403859),(1476,116009685147786),(1479,13557252189),(1483,1058448728716075162),(1486,96218408689806),(1488,100059182391311),(1491,102816485294234),(1492,1035927975088218151),(1494,815237854619844742),(1509,12214476854),(1511,1040428282691272873),(1516,10470162465),(1519,8633913996085943459883),(1529,1035946125889290374),(1545,11437499272096421175334),(1549,1058470169796755610),(1550,127008760782983),(1565,9664061455),(1570,12617969311018801094687),(1572,102265051004955),(1575,193520221151264),(1595,842269899086971035),(1609,10469998625),(1610,122105197364106410368237602),(1611,224308023312483),(1614,128656954572938),(1621,435806883542358030672054009992),(1628,15638143144),(1630,13355929156955920621615),(1635,10201276446),(1651,96768767614991),(1654,126452159406151),(1657,247605237042488134778759692312),(1658,103365905481785),(1662,127008760987814),(1679,124806650757288),(1719,101166882226237),(1729,53198971783200660266270860),(1737,86322065752142),(1752,108203104088588605979025455),(1760,102258474082319),(1768,9664315425),(1780,10201563225),(1782,10469744718),(1785,10201727009),(1786,15704367182),(1788,10469744721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569749 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44c0b7c4d50a95 0x157c05981950b76 0x56416b810b01f2 0x313c24f85168167) (w 0x10840ce82030a96 0x55436886ef06e6 0x4a42dd86d3096a 0x1a14059809901e2)) (q (w 0xf1c1e486f30cb2 0x414087855f0966 0x26142ac40b38216 0x61422380930332) (w 0x10443fd885710c6 0xf1c37986590db6 0x2184085810507aa 0x2ce08785cf0166))) (q (q (w 0x133426884870095 0xaac07483108097 0x12a419981e5037a 0x21c046809702a6) (w 0xdd4240867f128e 0x3a62af82d70832 0xb64223818510c5 0xb1415581e50666)) (q (w 0x23404b84a90efa 0x1bcc4a380870126 0xf5420c83750cfe 0x3a443087fb10ae) (w 0x364c521408d8166 0x14ec26683130242 0x6bc38b85d708f6 0xb5c43f8881066e)))) (q (q (q (w 0x18f420c89d510a6 0x90c09c40b38792 0x15b427385d70a7e 0x200443a8881066e) (w 0x3a620c89d505ae 0x173c3d180b30952 0x43c082810b01fe 0x234429855f01f2)) (q (w 0x19ac07481f68167 0x54c1a380190912 0x12041d5833300aa 0x10644a380b306ea) (w 0x21fc429880105ae 0x1922046c55f011a 0x173c04680f902de 0x37b41d440b3821e))) (q (q (w 0xfcc0598d9301d3 0x6e432484d309aa 0x3e408785cf05da 0x1d464e40b3811a) (w 0x417681b9066a 0x2bc26e817a8227 0x5440f581130b9e 0x2be00084810296)) (q (w 0x52c285865f1279 0x261424084bb07ae 0x2cc046865b015e 0x1b342198088815f) (w 0x137400d41138176 0x135428c82008037 0xbb40c3865f1486 0x52c624801b0b9e))))) (q (q (q (q (w 0x2cc057887f0902 0x38c199408d811a 0x2be16b872102a6 0x2ce3de851b0a09) (w 0xb1442784f70646 0x2ca071c4250002 0x2e8409486d30296 0x1fe421280e30952)) (q (w 0x12c266877b0922 0x47441f8ab302b2 0x41e38659109a 0x441d80f301f2) (w 0x61442740b3811a 0xf5437980b3007e 0x20ec421883f109a 0xfe000808d0fee))) (q (q (w 0xfc059c05301e5 0x325a01fc001011a 0x9143b38575088e 0x3f2046c42b0e32) (w 0x48402540e3879e 0x200c02884468097 0x1334216849108b2 0x414085804b1566)) (q (w 0x146400887501f2 0x3ba07ecb5d05c9 0x275414d836f0a7e 0x3be1e486850832) (w 0xabc14884030785 0x14fc18285d6823b 0x1c1408e836f01de 0x1a40f681e7096a)))) (q (q (q (w 0x1a1431e83430422 0x6440a9894713aa 0x14dc20c83c90756 0x43c0cf855f05ae) (w 0x442e78001005a 0x10c437c40ef807e 0x105c1ee83e7188a 0x1741e386ed0e4a)) (q (w 0x1b6c2c0893d0273 0x370429b8159878e 0x3bc42b87fb10a6 0x173c000802d021e) (w 0x20da077c03f0022 0x33f411a80810a76 0x79420382c1058a 0x275431e834300d2))) (q (q (w 0x10641e483ab128e 0xb4087819f05ae 0x5be00885cf0002 0x24f443185eb0169) (w 0x215c3fd885310c2 0xfc016801102de 0x2d607784a90002 0x8f42208705050d)) (q (w 0xd6c1b58153096a 0x275416b85930eaa 0x6f41e4863d0832 0x64430840ef83da) (w 0x67c08e80ef0442 0xd0c1e4863d0d0a 0x1a416b810f0756 0x442e78419128e)))))) (q (q (q (q (q (w 0x115a077c001005a 0x311420e855309ae 0x11ec1868cbd07ba 0x1b9428481e310aa) (w 0x149425a841b0e0a 0x84431881ed011a 0x52c0c8815502a6 0x1bb40128245021e)) (q (w 0x1c641e48685078e 0x23600885cf0856 0x7e443a82031101 0x94087808d0c52) (w 0x442e783c70cb2 0xb425480b50abe 0xa7a046c001007e 0x26bc0f2833306d2))) (q (q (w 0x6440f884230142 0x10644a3810f0296 0x442e783c90d0a 0x9e45c48146823b) (w 0xccc19882cd0686 0x2844d7804703ca 0xeb42148423026a 0x16b40718b44808f)) (q (w 0x69c3e187a3008e 0xbbc3148c3b034a 0x12a4087819f023a 0x251c1e38659075a) (w 0xb400885cf0832 0x2d4046803f02d6 0x14b410740478002 0xccc622836503c2)))) (q (q (q (w 0x16a430a81e508f6 0xb408786cd0866 0x101a046c0110b9e 0xeac199834303ca) (w 0xf2431e8419128e 0x311426b83d88143 0x154c284847b0c4a 0x166c2cb841b083a)) (q (w 0x1bb408781c106d2 0x52c2158719078e 0x202071c15302aa 0xabc1628b69142e) (w 0x14ec071830c823b 0x1bb4012808d06d2 0x1c6420c8947078e 0xb400885cf0856))) (q (q (w 0x38e1a18d6e811b 0x79411d833106da 0xbbc04382ab0552 0x10644a3810f033e) (w 0x442e783c90c7a 0x28209ac001005a 0x4d40cf810f011a 0x173c1ea8727023a)) (q (w 0x2d4000802d0022 0x9601f8047004a 0x11c01283ad0225 0x5642e74025816a) (w 0x215c000802d0022 0xbbc01f80250ff6 0xb408788531b82 0x9400885cf0002))))) (q (q (q (q (w 0x1aa023c03f0952 0x13c622860708f6 0x215c0878861127a 0x173c1e386ed0ff6) (w 0x38c20a406b8022 0x67c42e806b0ad2 0x2d41628001005a 0x11c49e886110c6)) (q (w 0x4401281a90efa 0x10cc3fe406b807e 0xbac03583ad0246 0x6a43be8047058a) (w 0x9605a803f004a 0x21245ef851f109d 0x15b4455403f925e 0x12940de81ef1122))) (q (q (w 0x91401f82d70ec6 0xf243428419128e 0xfe00080250066 0xb407781ef00d1) (w 0x11e00080110b9e 0xfc06f80790b9d 0x401285470952 0x224410188aa80d7)) (q (w 0x148c0ea88a0811b 0xacc158833306ca 0x7e4046893703de 0xf543a9803302aa) (w 0xf243428419128e 0x28c04a86d7021e 0x2d625483c70cb2 0x38e15982b10a45)))) (q (q (q (w 0x37c2e780b500d5 0x42a384a9007e 0x844046406b804a 0xcc205ac2450416) (w 0x24dc0f782af19ea 0x24540e08383011a 0x251c05a81910e12 0x67c1e486850832)) (q (w 0xb40878001005a 0x406f85cf00d6 0xfc01980250a8e 0x15ec426403f8952) (w 0x211c019883f1672 0x941ea87270002 0xab2035c001109e 0x68c454408d83ca))) (q (q (w 0x1d4c01288ab0b5e 0x2d620c89d507aa 0x176c2eb849d0905 0x1b9405a853d01df) (w 0x2754087810b096a 0x7e416b81530832 0x16c4120862c816b 0x2bc29e85d70446)) (q (w 0x1c8419980190882 0xa3c0fc80b506ea 0x55420c89d5128e 0x22a2057c2d702a6) (w 0x11bc25040b5804a 0x106c282850b0976 0x1d4c28f85990a9e 0x16bc215871907aa))))))) (q (q (q (q (q (q (w 0x9040f985688227 0x251c089836906ce 0x6c0a981550832 0x52c08785c109b6) (w 0xcc0fc80d11102 0x43c00d80b5021e 0x405780df0b9e 0x1ac01f80330a8e)) (q (w 0x161403040af804a 0xe1c31788a90bd6 0x3bc29e88911156 0x91c24280030dc2) (w 0xb5c420826f037e 0x1d0c00080df0b26 0x173c20c89d507aa 0x313c3eb809a8007))) (q (q (w 0x10fc223864309be 0x414085800280c3 0x151c05786d70902 0x1ac1e386590066) (w 0x4dc6224003804a 0x28426e81a3059a 0x1e242d782c51152 0x67c01985471156)) (q (w 0x173c087803f0352 0x1bb41ea8753005a 0x4420c89d5078e 0x1ae01280010006) (w 0x1424120841b0a4d 0x175c0de847b03e6 0xb5c29e80690bb6 0x401680110b9e)))) (q (q (q (w 0x26e0a981550296 0x10cc30a818310fd 0x4401685cf07ca 0xe1c2fc40af8002) (w 0x137439f81a1041e 0x1c9435b852d09ae 0x173c08780af10aa 0x54c1e386ed005a)) (q (w 0x10644a389d50136 0x2a2057c0010022 0x173c0f08c450a62 0x2bc000802d0022) (w 0x1bb401985470136 0x10644ea8947078e 0x1ac0a580250006 0x1e24162813480d7))) (q (q (w 0x1a411d808c8137 0x21c20c89471082 0x1e3a046c10f05de 0x4d415782c507ea) (w 0x6a404d83d50e4e 0x9401f800300d6 0x21e40ad8c4e8007 0x54c0aa814b05ae)) (q (w 0xf54379880f1122 0x10644ea83c70db6 0x74443c403f9156 0xf5437988a902e6) (w 0xfc0128001108e 0xc0128001108e 0x160419b85be807f 0x1b6c07c819502fe))))) (q (q (q (q (w 0x89a035c41b078e 0xa545ce8b6916de 0xdd4199808703ca 0x251c259872700d6) (w 0x1ae11d82d70832 0x220443a84db00c1 0x239406281bd0032 0x1ac2e780a300d2)) (q (w 0xfc0a98155051e 0x1b6c32c84b30de6 0x420c8947078e 0x108c20d80d705c6) (w 0x94289814b03e2 0xff403040198006 0x3542c080971176 0x213c0f8841b107e))) (q (q (w 0x1b6c00c88430fee 0x144c25983c70de6 0xc14780250002 0x660a981550296) (w 0x15cc1418041063d 0x1d4285813106ea 0x6e432f81eb01f2 0x173c087812e807f)) (q (w 0x5440a58025007e 0x400c80b30032 0x15c137814e8033 0x164c4208105037e) (w 0x11dc088403f802e 0x2bbc27284e909d6 0x17cc2bd860b0e66 0x43fb8843109a)))) (q (q (q (w 0x1584065838b00f2 0xb8c427823b08fe 0x1d0c393851301ae 0xfc42380170966) (w 0x12041e386590332 0x163c1478019004a 0x2fca00bc0010006 0x142c34385a1062e)) (q (w 0xbb432484d50752 0x66404380c301be 0xf1c240865901f2 0x640128001002e) (w 0x2ea419940178006 0x18c0d840198cfe 0xf2c1a2830510fe 0x14e4609823d043a))) (q (q (w 0x3bc29f81ef0416 0x3c425a87050dca 0x163c0aa8153032a 0x42c1e4868513aa) (w 0xb5c0018019021e 0x5c2548419128e 0x21fa01fc001004a 0x304c181862f086e)) (q (w 0x2ea4048823d0a42 0x164c420880110ea 0x6401f81290332 0xf1c32c84a90002) (w 0x9400b8419128e 0x38c46e403f85ae 0x6443c887506d2 0x62c1ba867f012a)))))) (q (q (q (q (q (w 0x10644a3814b02aa 0x1e8a00cc3c90d0a 0xea42858a9b0242 0x173c32482ed09aa) (w 0x120436b80f901fe 0xf1c32c80190252 0x15e0e1813a8033 0xc000803f0031)) (q (w 0x6601280170952 0x20fc5d0806f189d 0x37201fc4a90296 0x4a441f406189d6) (w 0x1bcc36d803f00c7 0x425484b3078e 0x76a00bc0170032 0x2f641f780430106))) (q (q (w 0x67c16082c50256 0x4016819f0142 0x52c046401981ae 0x43c05d864f0032) (w 0x144c0d480110b9e 0x66000802d05ae 0x642548591008d 0x137409c85808033)) (q (w 0x224440788a910f2 0x15ec0278880807f 0x274400887510fe 0x401680110b9e) (w 0x173c01f83c70db6 0x441e386db005a 0xf62021c1910002 0x22ac24d82d50a22)))) (q (q (q (w 0xb1439283530142 0x1e2426e84170126 0x224440788a910f2 0xb42e7810f033e) (w 0x441e386ed0352 0x34c05040478002 0x8d443f82c507ca 0x173c087819f1036)) (q (w 0xf1c000802d0022 0x15ec0278cec80d3 0x4008802d0b9e 0x2ac39281411002) (w 0x1d0c023806909ba 0xbbc1e386ed07aa 0xb400885cf021e 0x5c00c80430002))) (q (q (w 0x82a021c003004a 0x173a023c1ef031a 0xf1c36d802d007e 0x64401280010022) (w 0x173c0878191008e 0x10644a384a9005a 0x400b80110086 0x24a42bd8350807f)) (q (w 0x13e402b86a10ac6 0xccc1988109059e 0x443c88011752 0x18a420c8a19128e) (w 0x24404a83c70cb2 0x12a401f810f05de 0x163c0d380190086 0x442e780250006))))) (q (q (q (q (w 0xe0008017005a 0x5e00881070b9d 0x251c1ba8ce70665 0xff428740198832) (w 0x189c627815706ae 0x1bcc42b8853130a 0x6541e386db07aa 0x20ec082810b088e)) (q (w 0x1fec42e864500ca 0x165416c80e4807f 0x11ec20d85db0aea 0x313c28585030a0a) (w 0xf54379883b10a6 0x10ac38c841913aa 0x41ba80590c8a 0x94001885b10ba))) (q (q (w 0x21743228065007e 0xa3c00180250002 0x3ac0c7403f8296 0x1bcc4298c4f0a16) (w 0xfc021c14b07aa 0x218201fc003004a 0x10e429084570822 0x189c6278093093e)) (q (w 0x21743fd885710a6 0x10ac38c83d50de6 0x12041e386590332 0x1914000883b007e) (w 0x173c06f8003004a 0x151c41d803f0dae 0x9400083c70cb2 0x12dc1f4403f8006)))) (q (q (q (w 0x11e087810b020a 0x286442e872d10c1 0x441d81ef0832 0x6ea02bc02510b6) (w 0x441d80250a8e 0xc01f84a900ae 0x1a617f80ce80b3 0xccc19880950122)) (q (w 0x15c02c848106ea 0x216c01f84a903de 0x420c89471076 0x218a01fc003004a) (w 0x1fec42b8861002e 0x94000883b10b6 0xfe001803f00af 0xc7202cc0690661))) (q (q (w 0x286417684d307b6 0x135432440698832 0x15ec0348329085e 0x3e408785cf10c2) (w 0x4001883b10b6 0x1641994069804a 0x16602a81ef012a 0x9403480430901)) (q (w 0x10e00180570006 0x16c13684410499 0x42c0ca820b0a72 0x111c1ef4057820a) (w 0x16042dd849f00ba 0x6544298627189e 0x163c42d87fb10ae 0x1b6c1ea86f3007e)))))))) (q (q (q (q (q (q (q (w 0x4140858025078e 0x16e00080031076 0x111c430818502ed 0x664429809300d3) (w 0x216c3fd885700b6 0xf54379803f0b1e 0x42c01283c70cb2 0xc000883b020a)) (q (w 0x66402e858080b7 0xb64034405d8126 0x12a43be82c50032 0x214c6e085570312) (w 0x16c240837500aa 0x20ec42d87fb10ae 0x1bcc021803f0b1e 0xc1e3865907aa))) (q (q (w 0x157200cc0250002 0x173c0878853127a 0x9442d80190022 0xe00180011076) (w 0x1a6c0cb80590335 0x129c5374019920a 0x10442bd8345068e 0x127c3f887ef11d2)) (q (w 0x1bcc39387430976 0x1fa425986370a96 0xc3ea87dd0fc2 0xf940c0890c804b) (w 0x136c26b8469189e 0x136457985d6807f 0x12ec4ea87f113d2 0x18dc16b841900c2)))) (q (q (q (w 0xc3f287dd0fde 0x10e012858f0abe 0x103a02ac6370789 0x12641d440598922) (w 0x14fc38184d908aa 0x10444f487170bae 0x10644ea87e50fde 0xf1c4a087f10292)) (q (w 0x1a600187dc80b7 0x1afc0b3825f0fe1 0x331c285891900b2 0x1fbc2a58c4f09aa) (w 0x27541e389410fc2 0x1a400182d70832 0x173a012c043004a 0x96001802500aa))) (q (q (w 0x1c9c0e8803f0b9d 0xf542a586db1282 0x20743f487e1078e 0x9600180250b1e) (w 0x136449386f5039d 0x313c2d785850c0a 0x1fc445f854b0822 0x1f543ee87e10fde)) (q (w 0x1c9c1e389410fca 0xcc00183d50ea6 0x78c2ba4025804a 0x136422783e50e06) (w 0x186c26e88d50172 0x10e1e389410822 0xc00080250fb5 0xad40f7829c804b))))) (q (q (q (q (w 0x1f0c3b887cb011e 0xf5c2338de880ab 0x1fbc663830a80b3 0x188c2ba40698f2a) (w 0x10644ea85db08f6 0x1be16284a880d7 0x12a203ac1cb0389 0x824254407984ba)) (q (w 0x2360fe84a88107 0x12a2047c2a70951 0xa3c13340938556 0x26e15684a8812f) (w 0x12a204ec25b0951 0xa3c05240a18582 0x2a60ff84a8814b 0x12a2055c28f161d))) (q (q (w 0x1c8c25440af979e 0x2d611584a88167 0x12a205cc17d0951 0x31dc25440bb845a) (w 0x31614787768187 0x12a2065c3130951 0xa3c0a140cf85f2 0x34e13d84a881a3)) (q (w 0x1daa06acb970951 0xa3c3c340d7851e 0x37e15f84a881bb 0x12a2071c8e10951) (w 0x9dc25440e58d92 0x3b607684a881d7 0x12a2077c3210951 0x1754254410785f6)))) (q (q (q (w 0x446147839e8213 0x1fc2089c0110b9d 0x1fa43f287d5002e 0x47601280030fde) (w 0x207429f82d7106d 0x27a40f141238abe 0x249c0e781930dea 0x136438181230b5e)) (q (w 0x160c2c2875313aa 0x13c1ea84190e3a 0x157c3f0841709c6 0x13743f887e50faa) (w 0xc3ee81130fde 0x43ed811d004a 0x153c2eb40038006 0x8a405540258aaa))) (q (q (w 0x4761d682370d16 0x48e0e581c906c1 0xa053c0a71155 0x122c35f412b86c6) (w 0x9c2097c0030b9a 0x1a0a09ac0030a26 0x23407280d50852 0x347c050808f0186)) (q (w 0x9c403c807d0d82 0x143a046c1350006 0x23e6278453029a 0x1664285841b0a0d) (w 0x22a445585af0ab6 0x1f8c166806b0a7a 0xc21e871d02c2 0x22a413588b681cb)))))) (q (q (q (q (q (w 0x37e0d280de826b 0x213c3f8881f011d 0xc342ba89010aa6 0x1bcc29e862d04d6) (w 0x23d41e4890507aa 0x23e030843d0e3a 0x4de45582dd10f1 0x37c5ec408f811e)) (q (w 0x7ac09a808f01bf 0xc11d803301ca 0x4e6323800281cb 0xdd406480650491) (w 0x9b401c80870332 0x240c0f28021055e 0x15ec3968901117e 0x24141ea87270a7a))) (q (q (w 0x4ac21e88f50792 0xa010c08f026e 0x840fa403981be 0xcc09c81eb0072) (w 0x23407283d50de6 0x19613587f08043 0xa047c2e90005 0x95c00140df872e)) (q (w 0x4de130800281cb 0xa03cc0790005 0x594001413b88b6 0x50e0b180028283) (w 0xa0a4c1610005 0x574001414d86f2 0x5461cd8002829f 0xa0a9c37b0005)))) (q (q (q (w 0xdf4001415586fe 0x56e1c0800282b3 0xa03fc07f0005 0xe64001409d813a) (w 0x586179800282bb 0xa0b1c2550005 0x2b6c001416586ee 0x5be500800282d7)) (q (w 0xa0b9c1790005 0x2aac00141779836 0x5ee225800282f3 0xa0bec5e10005) (w 0x2cc001417f9466 0x27e04f80028167 0xa0c0c7470005 0xedc00141838ae2))) (q (q (w 0x61e1fc8002830b 0xa05cc0b90005 0x1c1c001418996ee 0x2ee05d80028317) (w 0xa061c0c30005 0x4ac0ab418d8cca 0x63e4e4800282af 0xa0c8c2850005)) (q (w 0xc6c001419385e2 0x3160628002832b 0xa0cdc5070005 0x354001419d8ce2) (w 0x68e385800281ab 0xa06bc0d70005 0x1f400141a78f72 0x6a62e6800280fb))))) (q (q (q (q (w 0xa0d7c6b30005 0x9c400141b18d82 0x6ee3f180028373 0xa075c0eb0005) (w 0x2e9c00140ed81da 0x70613a8002837f 0xa077c0ef0005 0x4ac08340d981b2)) (q (w 0x2b60568002820f 0xa0e1c12b0695 0x4ac00a400380e2 0x15e0958056802b) (w 0x66a00cc12b0031 0x1b9a038c41b0a16 0x1bca095c59d029a 0x47e1d884dd023e))) (q (q (w 0x22a4113868110fd 0x4b208fcb69023e 0x43c0e1801b037a 0x10c3f5401b8792) (w 0x1f943f087ef0fe2 0x6340e380130036 0x1bcc11d81270a16 0x173c079801387aa)) (q (w 0x842a3809d0256 0x13b4014401b811a 0xa617684930b4e 0xa4301854302cd) (w 0x10e2d385e705da 0x10a074c54b01d1 0x49e010808d0a8e 0x3b40aa81710315)))) (q (q (q (w 0x52436b811481db 0x3cc48280ed0296 0x6c09385cf0792 0x13740ca87d08037) (w 0x77c19c80a10e92 0x1fc64e81af08f6 0x5240f540ed813a 0xe2076c11301da)) (q (w 0x2f4076403982d2 0x8400d808d0072 0x1edc3e380168043 0xe464987d10f96) (w 0x6c01680210272 0x1a3c43f40178002 0x25dc26e87ef1152 0x220200dc5cf0672))) (q (q (w 0x9ac4274021814e 0x60c09f408d908e 0x1c02053c07901d6 0xfc3ec40bd9bea) (w 0x3ae0a78bac807f 0x3b603c88d101dd 0x4f404d822501a5 0x1faa04fc1bf013e)) (q (w 0x2122032c7e900ca 0x1004427408d811a 0x2ca069c84d1092 0x24a011c023004e) (w 0x4d44574027810e 0x2a405080268127 0x62c06981df0146 0x9e1c1807f01be))))))) (q (q (q (q (q (q (w 0x6ec03fc03903d5 0xe40d181ea8143 0x3bc06584968153 0x2ce236809d002e) (w 0x3b42e740d381aa 0x56400b809d004e 0x1c06a83c70cb2 0x313a013c0a901a6)) (q (w 0x1c7420d830d171e 0xf1c21e85751282 0x7ac019853b0072 0x3540d781a30b3e) (w 0x9e0ad823b004e 0x1e407380790165 0x327201cc027013a 0xe409d80b1091e))) (q (q (w 0x9c04e8079002e 0x6a403e800e8073 0xe400b8109037e 0x2a601c817e813b) (w 0xbc091806d0bf9 0x2bc071805f08f2 0x5cc05680a90266 0x27404f8027011e)) (q (w 0x2e2013c0170072 0x63201cc1090772 0x213202fc49504ca 0x6b204ec7ef021a) (w 0x4542e783c70cb2 0x5240a180ef0196 0x9c236814b002e 0x534050409f80f2)))) (q (q (q (w 0x27e013809f0143 0x7406780b51971 0x21c01b40a98bca 0x120432c80f90332) (w 0x2a40774037878e 0x27c01380170286 0x14ec0e9830c813f 0x8ec0a180ef0162)) (q (w 0x52c2e7809d002e 0x10f438e83c71282 0x1e603c8027013e 0x1e603c80a1004d) (w 0x5040a18075002d 0xdc083409f804e 0x20c011809b005e 0x52c00b80c3013e))) (q (q (w 0x347a017c079004e 0x4ba01bc07d01be 0xf1c32c80b1063e 0x9c00b81430282) (w 0xbe017846d00f2 0x20e07581510339 0x2f640c98023014d 0x54c037830f1be6)) (q (w 0x347c05d80370786 0x5c084807d0372 0xbc03c8027033e 0x5c05880828047) (w 0xbc236807900fe 0x54a011c0270046 0x6c403e80390266 0x1e401180170212))))) (q (q (q (q (w 0x1c7c15c40178002 0x30ec03d829f0e56 0x12e2011c43d12ae 0x2ea414f4027894e) (w 0x32ac22f808706aa 0xbe042841b0182 0x6dc2b98df900b1 0x10f436d8957005e)) (q (w 0x6940f881eb078e 0xbe0f585130316 0x8ec00b82c9007a 0x68c07281df026e) (w 0x8c09b808902b2 0xde17b80170476 0x22ac200838302b1 0x264049820b114a))) (q (q (w 0xdc0468065017a 0xde11d801705ee 0x117c4e981d90681 0x1b8c28580bf17e6) (w 0x68c0c380d90466 0x5440da8195031e 0xb24003800b014a 0x8ec01180e5001e)) (q (w 0x11d41dd80348073 0x144c0f880850846 0x5c003800b014a 0x2c0178049008a) (w 0x3c00b80230592 0xdc01c823b01ca 0x274c074400b802e 0x12bc1e883f7099e)))) (q (q (q (w 0x6ac0b78a430a3a 0x3c46d8039000e 0x61c11d802301ca 0x5c00581590dc6) (w 0x5c01b81a7006e 0x1c2898176800f 0xd7c0db8b248017 0x22c435c8db0801f)) (q (w 0x6a2017c84f1156 0x1c00b800b034e 0xdd402b8198800f 0x1dc27c8c948017) (w 0x10f44ab820b0a56 0x3c4005403583de 0x10f44ab83c70cb2 0x41440080348017))) (q (q (w 0x7bc04c832d0666 0x2e20c89470016 0x160c24d843508a9 0x172c2e4855b0e06) (w 0x175c15885b70a7e 0x1c9c2f5871701b6 0x2754012894707aa 0x22ac45480358832)) (q (w 0xbf40058037901e 0x2e20c89d5004a 0x1cac1e181b700d1 0x1fa43f888dd055e) (w 0x56411d82cd0016 0x1c06f81bf0302 0x163c00b843d12ae 0x16dc2748cf28017)))))) (q (q (q (q (q (w 0x1dc24c84b90b6a 0x15ec38b8733097e 0x210c3fb884d0be6 0x56411d82cd109e) (w 0x1c9c17e80df037e 0x255c1ea87530e86 0x211c20c89d5087a 0x2e00b80070016)) (q (w 0x6fa012c26b0065 0xbc01280398476 0x2062012c43d11ea 0x142c2d7843d0e3a) (w 0x1d4c45588a51022 0x94454803907aa 0x2e00380170016 0xa6a012c1ef0a55))) (q (q (w 0xda017c43d12ae 0xf0c16682af004a 0xbf406f818102b2 0x1c0df823b0b1e) (w 0x5c005802d033e 0x77406881be806f 0x1c0058011006e 0x18c3ed4007802e)) (q (w 0x26ac1fe80468017 0xcdc43f8801097e 0x10f447a887903de 0x66404884810252) (w 0x1c0a583c70cb2 0x4a441f8037802e 0xe600b80070296 0x12fc1fe84e5004d)))) (q (q (q (w 0x23a42bd89ab068e 0x1fc40f787ef13d2 0x1f543f287e90fb6 0x1d0c3a988f50072) (w 0x5c1ea843d0e4e 0x27dc474402785fa 0x77c39588db0fde 0x8ec0b280e5004a)) (q (w 0xf61ea87430fd2 0x1f6c01e818b0339 0x1c00b80270072 0x2504393803e804f) (w 0x136419f40398db6 0xf1c4a085390b8a 0x73c0f7844507fe 0x2d3c3f28065047e))) (q (q (w 0x10644ea87f11362 0x1fac6d8857f0faa 0x1fa4013843d11ea 0x1f840668017006e) (w 0x1fc44d8843d0e3a 0x7bc01387eb088a 0x2c00b80370fd2 0x2e00b80070296)) (q (w 0xdd2013c6370761 0x1d201bc5cf021e 0x1334248817b026e 0xc9c01a403d9566) (w 0x220201fc3c1068a 0xf1c4a0803f0fb2 0x52c01e84d50bba 0x241407c80f10332))))) (q (q (q (q (w 0x157c1e483750d0a 0x2c01b80170b1e 0x18fc16681ba806f 0xf63f0863700b6) (w 0x2c2c7855f006e 0x5646f6865c806f 0xd2023c8810346 0x11c16683ab068a)) (q (w 0x20042c781970296 0xf543a983c70cb2 0x139402840359102 0x1e8c01a803f09aa) (w 0x163c2af80610d56 0x22041ea87431002 0x43c01a403f8132 0x2c2af803f0b9e))) (q (q (w 0x5c04c887f066e 0x157c01e4035806e 0xd601a800b0b1e 0xf2c231841f06a9) (w 0x174c2f785ed0c6a 0xacc158832b00d6 0x8ec23d802f053e 0x69c025817b1486)) (q (w 0x1a1407883c70db6 0x1ecc07c80170792 0x41445888a1116e 0x55a017c10b01fe) (w 0x1b6c32c82dd00ba 0x1a140788037878e 0xdd408581050792 0x5c1e386590332)))) (q (q (q (w 0x28c2e78375005e 0xf1c32c81990296 0x1f0c0d980d8805f 0x1874285816d0706) (w 0xcdc43f87a30ab6 0x52c01788811bea 0x19641ba819901fe 0xbe1ea8753078e)) (q (w 0x5b43e181b501b1 0x142c00b8c3b0296 0x18426f403d8706 0xf42408105088e) (w 0x200443a80950122 0xf543a983370c3a 0x220443f8df50ab6 0xd4005802f0132))) (q (q (w 0x106c0cd400b802e 0x1b6c31b85810c7e 0x68428587e1078e 0x1fc401a87eb13d2) (w 0x52406c402f8016 0x142c0a881b5006b 0x1f8431b8c4f0c7e 0xbc61d83c71282)) (q (w 0x1ed2005c0170016 0x1a44fd84c5006a 0x66c3de402f8316 0x313c28a841b0a16) (w 0xd637f86dd0b02 0xdc36d801f0d69 0x19340cc80c9078e 0x1fdc5e58035120a))))))))) (q (q (q (q (q (q (w 0x2e844278017107e 0x400587db002e 0x1424039815a8017 0x624354401f993a) (w 0x4c40f289af0b42 0x54416680d90666 0x67c0a481bb0272 0x43c08d802d0022)) (q (w 0x44c1e4869b005a 0x58c06840358016 0x69c0a48139092e 0x2c01a80110236) (w 0x52408d4035802e 0x40058035000e 0x1434263802e800f 0xfc42c283450a16))) (q (q (w 0x1d0c3a9804f0782 0x1f541e383d51282 0x1fc4000802d0fca 0x44c3f784dd13d2) (w 0x21e2003c00b000e 0x2e00b87e90886 0xf2433f801910f1 0x57a00cc017000e)) (q (w 0x173a017c0170132 0x5c23481cd00a6 0xd641f879d000e 0x5c01781030cfd) (w 0x196400a402f8002 0xdd424085490c96 0x3fc1ea83c709de 0x1e8c43f80c71102)))) (q (q (q (w 0x401a802f1002 0x1bcc66387d8802b 0x5600a87e107aa 0x263a017c16302fd) (w 0x14c407a853309f6 0x23c0b086830b42 0x5440dd81390292 0x540d58df3000e)) (q (w 0x63c1a183aa806b 0xb3404781330592 0x1c00b803501ae 0x40088103005a) (w 0x6ac6f982e102a2 0x61409d4015802a 0xeb4176859d0062 0x13244014031800e))) (q (q (w 0xd607c850b0d7e 0xde38788c50071 0x19242f280350d59 0x1c1768185002e) (w 0x660878018806b 0x44401cc4ff017d 0x6dc0a3835f077a 0x5c003811d002a)) (q (w 0x162434a403d8002 0x5ac166841b0296 0xd7c16585e30502 0x540a383150686) (w 0x30ec000811d14ee 0xeb43488c1d007a 0x1fd201fc017000e 0x3dc1b08385091a))))) (q (q (q (q (w 0x1c0d983bf028a 0x39409c4047802a 0x51c01f82cb17b2 0x307401e8b69008e) (w 0x13407e811d0d22 0xeb400180310866 0x1c0008015002e 0x4cc1dc8d828007)) (q (w 0x5540bf806d00ce 0x18640bc81af003e 0x10c57f81cb0282 0x69c003800105da) (w 0x7e00a81b7002e 0x1c0a081af0019 0x3c0a888d6801b 0x3407088db008a))) (q (q (w 0x1340a081af005e 0x6dc0008007024a 0x307405b400d802a 0x32740bf848f04fe) (w 0x6dc00b8007018a 0xb1c00a803b000a 0x27436b8026801f 0xb2409c8caa804f)) (q (w 0x123c0998097183a 0x6bc0628c9d001e 0x140db8007002e 0x9a007c0150076) (w 0xf241ea89050de6 0x34007814b01e6 0x69c000801f0b9e 0x1fba018c003002e)))) (q (q (q (w 0x1cbc28087e102ea 0x106c0a982cd091e 0x14ec2cb8a530476 0x10644a385af005a) (w 0xc4649842b0e32 0x69c006800f0292 0x1c00b85cf0066 0x574001801f0002)) (q (w 0x540db81910686 0x307401c80aa8067 0x6dc0eb82c70066 0x7c000800d0076) (w 0x5400b8003034e 0x32ac08781e88067 0x22c46d82c90316 0x196401980970362))) (q (q (w 0x524018802d078e 0x1401d800f0296 0x6dc00f85cf001a 0x69c0038001002a) (w 0x12ea007c0170006 0x2bfc0e581670a16 0x5400882ed0086 0x5c00181a70002)) (q (w 0xe003800f16d2 0x7e2e78b69022d 0x374407d80710b01 0x8d45ec83c70db6) (w 0x2da400185cf003e 0xe00b800f1876 0xec09083591535 0x6140268035003a)))))) (q (q (q (q (q (w 0x1c00882ed0082 0x3e00a81b70006 0x1c0b0805f02f9 0x51c209858a803b) (w 0x5c06e802b0472 0x32aa015c001002a 0x24164802b031e 0x6dc002803b0596)) (q (w 0x740064005802a 0x5ac0d78009800a 0xdc2b2401d800e 0x1fbc40681ef0af6) (w 0x5c3ed87e10fd2 0x3ca015c0010006 0xc2c7802b0032 0x66000800f0b9e))) (q (q (w 0x1a6c018c1fb09e1 0x54c16683c90756 0x5740c880e50686 0xb400a81b7002e) (w 0x942bb40338002 0x6c41e1823b055e 0x34165800501be 0x5240a1803303d6)) (q (w 0x6dc00b8007003a 0x3c2e78003002a 0x3e0008019005a 0x52c017801302fd) (w 0xf1c32c8941004e 0x151c02185cf01e6 0x400780070006 0x9c0a581af0012)))) (q (q (q (w 0xf1c07986591282 0xc2a380430b9e 0x4e000800f000e 0xbc64e847b0035) (w 0x151c02183c70dda 0x4001800f000e 0x151c02181af0012 0x400780070006)) (q (w 0xb34018832e8013 0x7740c8859f0686 0x540db8007002e 0x25c0d840198002) (w 0x5040068019000a 0xb41e4869b0012 0x173c00b81a70026 0x1c00185470086))) (q (q (w 0xcfa002c001001e 0x255c37980550a2a 0x1fa2004c6570ca2 0x28c3b987e105a6) (w 0x279a004cc3b0012 0x52c1ed857d0e22 0x14ec08c8a4309a6 0xa402681ef0242)) (q (w 0x1040c2800b006a 0x1c008805305da 0x5c0028c3b002a 0x21e2005c0010006) (w 0x52423d81c10202 0x24087811f02a2 0x5c0028b691876 0x1c6a004c0030002))))) (q (q (w 0x20fc423897707ca 0x30ec010802b0012 0x1400585cf0b1e 0x260018001002e) (w 0x3940ef82af0329 0x6ec09c84c1011e 0x240408bd91ba2 0x54003800b0b9e)) (q (w 0x2600b80051876 0x151c0218005003d 0x400480070006 0x4e411d8022800f) (w 0xc002800717b2 0x1002e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h55 h56 h59 h61 h79 h95 h96 h97 h103 h109 h112 h125 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569749 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3993 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,Z951,(R u34 Z1810 34),(R (R Z3013 u124 124) u126 126)⟩,⟨⟨Z293,(R (R Z4113 u103 103) u126 126),Z293,Z293⟩,(R u82 Z1109 82),Z2080,Z3540⟩,⟨Z519,(R u18 Z1293 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3765⟩,⟨Z717,(R (R Z1499 u95 95) u125 125),Z2656,(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4016 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z985 18),(R Z1877 u45 45),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4151 u126 126),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1156,(R u34 Z2131 34),Z3586⟩,⟨(R Z559 u79 79),Z1341,(R u63 (R u48 Z2390 48) 63),Z3809⟩,⟨Z778,(R u96 Z1538 96),Z2745,Z3926⟩⟩,⟨⟨⟨Z175,Z4039,Z175,Z175⟩,Z1032,(R u98 Z1938 98),Z3352⟩,⟨Z405,(R u96 Z1213 96),(R Z2193 u59 59),Z3639⟩,⟨Z613,(R (R Z1393 u95 95) u123 123),Z2512,Z3854⟩,⟨(R u18 (R u1 Z838 1) 18),(R u128 (R u96 Z1652 96) 128),(R u56 Z2871 56),Z3947⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4063 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1069,(R u48 Z2013 48),Z3491⟩,⟨(R u65 Z447 65),Z1262,Z2231,Z3703⟩,⟨(R u109 Z654 109),(R Z1444 u124 124),(R (R Z2615 u55 55) u59 59),Z3880⟩,⟨(R u82 Z914 82),Z1753,(R (R Z2959 u123 123) u125 125),(R (R Z3969 u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,Z962,(R u98 Z1828 98),Z3091⟩,⟨⟨Z302,Z4119,Z302,Z302⟩,(R u82 Z1120 82),Z2093,Z3546⟩,⟨Z528,Z1311,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3786⟩,⟨Z721,Z1508,Z2683,Z3912⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4022 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z999 82),(R u109 Z1898 109),Z3318⟩,⟨⟨Z361,(R Z4156 u124 124),Z361,Z361⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),Z3595⟩,⟨Z588,Z1349,(R u63 Z2402 63),Z3827⟩,⟨(R u48 Z786 48),(R u63 Z1568 63),(R Z2751 u125 125),Z3933⟩⟩,⟨⟨⟨Z186,Z4045,Z186,Z186⟩,Z1044,(R u98 Z1948 98),Z3424⟩,⟨(R u1 Z417 1),(R u96 Z1225 96),(R (R Z2217 u111 111) u123 123),Z3649⟩,⟨Z617,Z1404,(R Z2538 u97 97),Z3861⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1668 1) 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3954⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4088,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1074,(R u56 (R u48 Z2019 48) 56),Z3498⟩,⟨Z459,Z1268,Z2239,Z3719⟩,⟨Z671,Z1464,Z2623,Z3884⟩,⟨Z924,Z1768,Z2965,(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4006,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z967,(R u98 Z1838 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z314,Z4141,Z314,Z314⟩,Z1130,(R u109 Z2103 109),Z3566⟩,⟨Z536,(R u82 Z1323 82),(R u48 Z2343 48),Z3792⟩,⟨Z726,Z1520,Z2710,(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4028,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1009 82),(R u34 Z1910 34),Z3325⟩,⟨⟨Z391,(R Z4161 u126 126),Z391,Z391⟩,(R u56 Z1186 56),(R u98 Z2157 98),Z3603⟩,⟨Z595,(R Z1366 u59 59),(R u48 Z2453 48),Z3831⟩,⟨Z814,(R u63 Z1573 63),(R u56 Z2757 56),(R Z3938 u124 124)⟩⟩,⟨⟨⟨Z194,Z4051,Z194,Z194⟩,Z1052,Z1965,Z3460⟩,⟨(R u1 Z424 1),Z1239,(R (R Z2221 u111 111) u123 123),Z3670⟩,⟨Z621,(R Z1420 u32 32),(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨(R u82 Z901 82),(R u98 Z1736 98),Z2912,(R Z3959 u124 124)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4099 u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1083 18),(R u56 (R u48 Z2028 48) 56),Z3510⟩,⟨Z497,Z1277,Z2243,Z3756⟩,⟨Z695,(R Z1473 u61 61),(R Z2643 u119 119),Z3896⟩,⟨Z936,Z1782,Z2971,(R (R Z3980 u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4012,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z972 18),Z1850,Z3197⟩,⟨⟨Z320,Z4147,Z320,Z320⟩,(R Z1151 u55 55),(R u34 Z2119 34),Z3578⟩,⟨Z547,(R u82 Z1331 82),(R u109 Z2362 109),Z3803⟩,⟨Z748,(R u96 Z1528 96),(R (R Z2724 u55 55) u61 61),Z3921⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z4033 u126 126),(R Z163 u2 2),(R Z163 u2 2)⟩,Z1021,(R u34 Z1922 34),Z3335⟩,⟨Z401,(R u56 Z1201 56),(R u98 Z2163 98),Z3632⟩,⟨Z606,Z1381,(R (R u48 Z2460 48) u64 64),Z3837⟩,⟨(R (R Z825 u79 79) u112 112),(R u128 (R u96 Z1647 96) 128),Z2773,Z3942⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4058,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1059,(R Z1982 u55 55),Z3465⟩,⟨(R u65 Z440 65),Z1251,Z2226,Z3684⟩,⟨Z650,(R u96 Z1426 96),(R u98 (R u82 Z2583 82) 98),Z3876⟩,⟨(R u82 Z907 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2935 u59 59) u61 61),(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z281,(R Z4108 u103 103),Z281,Z281⟩,(R u18 Z1094 18),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3524⟩,⟨Z512,Z1286,(R (R Z2275 u112 112) u124 124),Z3761⟩,⟨Z711,Z1490,Z2647,Z3900⟩,⟨Z941,Z1799,Z2989,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3994 u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z952,(R u34 Z1811 34),(R (R Z3017 u124 124) u126 126)⟩,⟨⟨(R Z296 u66 66),Z4116,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1113 82),(R Z2086 u45 45),Z3542⟩,⟨Z522,(R u18 Z1299 18),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3773⟩,⟨Z718,Z1500,(R u56 Z2664 56),Z3907⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4017,(R u65 Z115 65),(R u65 Z115 65)⟩,Z995,(R u109 Z1886 109),(R u63 Z3246 63)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4152 u126 126),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1167,(R u34 Z2134 34),Z3587⟩,⟨(R Z560 u79 79),Z1342,(R u63 (R u48 Z2392 48) 63),Z3813⟩,⟨Z779,(R u96 Z1540 96),(R (R Z2747 u119 119) u125 125),(R Z3928 u103 103)⟩⟩,⟨⟨⟨Z176,Z4042,Z176,Z176⟩,Z1037,(R u98 Z1942 98),Z3385⟩,⟨Z406,Z1214,(R Z2195 u59 59),Z3641⟩,⟨Z614,Z1394,Z2513,Z3858⟩,⟨(R u18 (R u1 Z840 1) 18),(R u96 (R Z1653 u95 95) 96),(R u56 Z2872 56),(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4064 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1070,(R u56 Z2014 56),Z3493⟩,⟨(R u65 Z449 65),Z1264,Z2233,Z3704⟩,⟨(R u109 Z663 109),Z1447,(R (R Z2616 u55 55) u59 59),Z3881⟩,⟨(R u82 (R Z916 u66 66) 82),Z1754,(R (R Z2960 u123 123) u125 125),(R Z3970 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4003,(R u65 Z28 65),(R u65 Z28 65)⟩,Z963,(R u98 Z1829 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z308,Z4121,Z308,Z308⟩,(R u82 Z1121 82),Z2094,Z3547⟩,⟨Z529,(R u82 Z1316 82),Z2329,Z3787⟩,⟨Z722,Z1509,(R (R Z2694 u120 120) u124 124),Z3913⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4023,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1000 82),(R (R Z1901 u97 97) u103 103),Z3319⟩,⟨⟨Z377,(R Z4157 u126 126),Z377,Z377⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),Z3596⟩,⟨Z590,Z1355,(R u48 Z2446 48),Z3828⟩,⟨(R u48 Z790 48),(R u63 Z1569 63),(R (R Z2752 u119 119) u125 125),Z3934⟩⟩,⟨⟨⟨Z187,Z4047,Z187,Z187⟩,Z1046,(R u98 Z1949 98),Z3432⟩,⟨(R u1 Z420 1),(R Z1231 u120 120),(R Z2218 u111 111),Z3651⟩,⟨Z618,Z1410,(R Z2539 u97 97),Z3862⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1669 1) 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3955⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4091,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1076,(R u48 Z2020 48),Z3500⟩,⟨Z486,Z1271,(R u48 Z2240 48),Z3721⟩,⟨Z680,(R Z1469 u61 61),Z2636,Z3885⟩,⟨Z926,Z1770,Z2966,(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4007,Z88,Z88⟩,Z969,(R u98 Z1839 98),Z3194⟩,⟨⟨Z315,Z4142,Z315,Z315⟩,Z1134,Z2106,Z3572⟩,⟨Z541,(R u82 Z1325 82),(R u48 Z2344 48),Z3799⟩,⟨Z729,(R Z1521 u32 32),Z2719,Z3918⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4029,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1010 82),(R u34 Z1911 34),Z3327⟩,⟨⟨Z395,(R Z4165 u124 124),Z395,Z395⟩,(R u56 Z1189 56),(R u98 Z2158 98),Z3609⟩,⟨Z599,(R Z1367 u59 59),(R (R u48 Z2456 48) u64 64),Z3832⟩,⟨(R u96 Z815 96),(R Z1574 u32 32),Z2762,(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4053 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1053,Z1971,Z3462⟩,⟨(R u1 Z426 1),Z1242,(R (R Z2222 u111 111) u123 123),Z3680⟩,⟨Z630,(R u96 Z1421 96),(R u34 (R u18 Z2560 18) 34),Z3873⟩,⟨(R u82 Z902 82),(R u98 Z1737 98),Z2920,(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4103 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1087 18),(R u56 (R u48 Z2031 48) 56),Z3517⟩,⟨Z498,Z1280,Z2253,Z3758⟩,⟨Z702,Z1478,(R Z2644 u123 123),(R Z3897 u79 79)⟩,⟨Z937,Z1792,Z2972,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4013 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z974 18),Z1852,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z323,Z4148,Z323,Z323⟩,(R Z1153 u55 55),(R u34 Z2122 34),Z3579⟩,⟨Z548,(R u82 Z1332 82),(R u109 Z2364 109),Z3805⟩,⟨Z749,(R u96 Z1529 96),(R (R Z2726 u55 55) u61 61),Z3922⟩⟩,⟨⟨⟨Z172,Z4034,Z172,Z172⟩,Z1023,(R u98 Z1932 98),Z3337⟩,⟨Z402,(R Z1203 u32 32),Z2170,Z3633⟩,⟨Z607,(R (R Z1389 u95 95) u123 123),Z2488,Z3839⟩,⟨Z830,(R u128 (R u96 Z1648 96) 128),Z2778,Z3943⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4059,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1063,(R Z1983 u55 55),Z3467⟩,⟨(R u65 Z441 65),Z1254,(R u48 Z2228 48),Z3686⟩,⟨(R u109 Z651 109),Z1428,(R u98 (R u82 Z2586 82) 98),Z3877⟩,⟨(R u82 Z909 82),Z1746,(R (R Z2938 u59 59) u61 61),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z282,(R Z4109 u103 103),Z282,Z282⟩,(R u82 Z1103 82),Z2064,Z3525⟩,⟨Z513,Z1287,(R u109 Z2307 109),Z3762⟩,⟨Z714,(R (R Z1495 u95 95) u125 125),(R u56 Z2652 56),Z3901⟩,⟨Z948,(R u34 Z1800 34),Z2990,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3995,(R u65 Z24 65),(R u65 Z24 65)⟩,Z960,(R u98 Z1826 98),Z3085⟩,⟨⟨(R Z298 u66 66),Z4117,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1115 82),(R Z2089 u45 45),Z3543⟩,⟨Z524,(R u18 Z1303 18),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3774⟩,⟨Z719,Z1506,(R u56 Z2665 56),Z3910⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4018,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z997 82),(R u109 Z1887 109),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4153,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R Z1176 u95 95),(R u34 Z2137 34),Z3589⟩,⟨(R Z564 u79 79),Z1343,(R u63 Z2399 63),Z3823⟩,⟨(R u48 Z781 48),(R Z1551 u126 126),(R (R Z2748 u119 119) u125 125),Z3929⟩⟩,⟨⟨⟨Z184,Z4043,Z184,Z184⟩,Z1038,(R u98 Z1943 98),Z3397⟩,⟨(R u1 Z408 1),(R u96 Z1216 96),(R Z2196 u59 59),Z3642⟩,⟨Z615,Z1398,Z2525,Z3859⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1663 1) 34),(R u56 Z2878 56),Z3950⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4079 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1071,(R u48 Z2016 48),Z3495⟩,⟨(R u65 Z450 65),Z1265,(R u48 Z2235 48),Z3706⟩,⟨(R u109 Z664 109),Z1453,(R (R Z2619 u55 55) u59 59),Z3882⟩,⟨Z917,Z1763,(R (R Z2961 u123 123) u125 125),(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4004,(R u65 Z29 65),(R u65 Z29 65)⟩,Z964,(R u98 Z1836 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z309,(R Z4122 u124 124),Z309,Z309⟩,Z1126,(R u109 Z2096 109),Z3553⟩,⟨Z530,(R u82 Z1319 82),(R u48 Z2341 48),Z3789⟩,⟨Z723,Z1510,(R (R Z2699 u120 120) u124 124),Z3915⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4026,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1007 82),Z1905,Z3321⟩,⟨⟨Z382,Z4159,Z382,Z382⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2152 98),Z3601⟩,⟨Z593,(R Z1363 u59 59),(R u48 Z2448 48),Z3829⟩,⟨(R u48 Z792 48),(R u63 Z1571 63),Z2753,Z3935⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4048 u124 124),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1048,(R u98 Z1950 98),Z3445⟩,⟨(R u1 Z421 1),Z1235,(R (R Z2219 u111 111) u123 123),Z3661⟩,⟨Z619,Z1414,Z2541,Z3863⟩,⟨(R u18 Z894 18),(R u34 (R Z1729 u2 2) 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3956⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4093,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1077 18),(R u56 Z2021 56),Z3505⟩,⟨Z489,Z1273,(R u48 Z2241 48),Z3722⟩,⟨Z681,(R Z1470 u61 61),(R (R Z2641 u119 119) u123 123),Z3886⟩,⟨Z934,Z1780,Z2968,(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4008,(R u1 Z89 1),(R u1 Z89 1)⟩,Z970,(R u98 Z1840 98),Z3195⟩,⟨⟨Z317,Z4143,Z317,Z317⟩,Z1135,(R u109 Z2109 109),Z3575⟩,⟨Z542,(R u82 Z1328 82),(R u48 Z2345 48),Z3800⟩,⟨Z735,(R Z1526 u32 32),(R (R Z2721 u55 55) u61 61),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4031,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1011 82),(R u34 Z1916 34),Z3328⟩,⟨⟨Z399,(R Z4166 u126 126),Z399,Z399⟩,(R u56 Z1192 56),(R u98 Z2160 98),Z3613⟩,⟨Z601,Z1369,(R (R u48 Z2458 48) u64 64),Z3833⟩,⟨(R u96 Z817 96),(R u128 (R u96 Z1645 96) 128),(R u56 Z2767 56),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4054,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1057,(R Z1979 u55 55),Z3463⟩,⟨(R u65 Z434 65),Z1247,Z2223,Z3682⟩,⟨Z632,Z1423,(R u34 (R u18 Z2561 18) 34),Z3874⟩,⟨(R u82 Z903 82),(R u98 Z1739 98),(R (R Z2933 u59 59) u61 61),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z244,(R Z4106 u103 103),Z244,Z244⟩,(R u18 Z1089 18),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3519⟩,⟨(R Z509 u66 66),Z1282,Z2258,Z3759⟩,⟨Z703,Z1479,(R (R Z2645 u119 119) u123 123),Z3898⟩,⟨Z938,(R (R Z1794 u97 97) u103 103),Z2977,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4014 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z981 18),Z1855,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z329,(R Z4149 u124 124),Z329,Z329⟩,(R Z1154 u55 55),(R u34 Z2125 34),Z3582⟩,⟨Z554,(R u82 Z1334 82),(R (R Z2381 u112 112) u126 126),Z3806⟩,⟨Z750,Z1532,Z2732,Z3923⟩⟩,⟨⟨⟨Z173,Z4036,Z173,Z173⟩,Z1025,(R u98 Z1936 98),Z3339⟩,⟨Z403,(R u96 Z1210 96),Z2179,Z3635⟩,⟨Z611,(R (R Z1390 u95 95) u123 123),Z2499,Z3840⟩,⟨(R u18 (R u1 Z833 1) 18),(R u128 (R u96 Z1650 96) 128),Z2789,Z3944⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4060,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1064,(R Z1984 u55 55),Z3488⟩,⟨(R u65 Z443 65),Z1256,(R u48 Z2229 48),Z3688⟩,⟨Z652,(R u96 Z1432 96),(R u98 (R u82 Z2587 82) 98),Z3878⟩,⟨(R u82 Z910 82),Z1751,Z2947,(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z287,(R Z4111 u103 103),Z287,Z287⟩,(R u82 Z1107 82),Z2067,Z3536⟩,⟨Z517,Z1288,(R u109 Z2309 109),Z3763⟩,⟨Z715,(R (R Z1496 u95 95) u125 125),(R u56 Z2653 56),Z3902⟩,⟨Z949,(R u34 Z1801 34),Z3001,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,(R u98 Z1827 98),Z3086⟩,⟨⟨Z300,Z4118,Z300,Z300⟩,(R u82 Z1119 82),(R u109 Z2091 109),Z3545⟩,⟨Z525,(R u18 Z1306 18),(R (R u109 Z2327 109) u125 125),Z3784⟩,⟨Z720,Z1507,Z2671,Z3911⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z998 82),Z1888,Z3317⟩,⟨⟨Z353,Z4155,Z353,Z353⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),Z3591⟩,⟨Z565,Z1344,(R u63 Z2401 63),Z3826⟩,⟨(R u48 Z784 48),(R u63 Z1566 63),(R (R Z2750 u119 119) u125 125),Z3932⟩⟩,⟨⟨⟨Z185,Z4044,Z185,Z185⟩,Z1043,(R u98 Z1944 98),Z3399⟩,⟨(R u1 Z411 1),(R u96 Z1222 96),Z2211,Z3644⟩,⟨Z616,Z1403,(R Z2537 u97 97),Z3860⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1666 1) 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3953⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4081,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1072,(R u56 Z2017 56),Z3496⟩,⟨(R u65 Z452 65),Z1267,(R u48 Z2236 48),Z3716⟩,⟨(R Z665 u79 79),Z1455,(R (R Z2620 u55 55) u59 59),Z3883⟩,⟨Z922,Z1764,(R (R Z2964 u123 123) u125 125),(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4005,(R u65 Z31 65),(R u65 Z31 65)⟩,Z966,(R u98 Z1837 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z310,(R Z4123 u126 126),Z310,Z310⟩,Z1129,(R u109 Z2102 109),Z3560⟩,⟨Z531,(R u82 Z1322 82),(R u48 Z2342 48),Z3791⟩,⟨Z725,Z1519,Z2700,(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4027,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1008 82),(R u34 Z1906 34),Z3323⟩,⟨⟨Z389,(R Z4160 u124 124),Z389,Z389⟩,Z1182,(R u98 Z2154 98),Z3602⟩,⟨Z594,(R Z1364 u59 59),(R u48 Z2450 48),Z3830⟩,⟨(R u48 Z795 48),(R u63 Z1572 63),(R u56 Z2755 56),Z3937⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4049 u126 126),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1051,Z1959,Z3456⟩,⟨(R u1 Z423 1),Z1236,(R Z2220 u123 123),Z3665⟩,⟨Z620,(R Z1415 u32 32),(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1735 98),(R (R u56 Z2885 56) u64 64),Z3958⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4097,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1081 18),(R u56 (R u48 Z2025 48) 56),Z3506⟩,⟨Z491,Z1274,(R u48 Z2242 48),Z3749⟩,⟨Z694,(R Z1471 u61 61),(R (R Z2642 u119 119) u123 123),Z3895⟩,⟨Z935,Z1781,Z2969,(R (R Z3979 u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4011,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z971 18),(R u98 Z1841 98),Z3196⟩,⟨⟨Z318,Z4144,Z318,Z318⟩,Z1141,(R Z2114 u97 97),Z3577⟩,⟨Z546,(R u82 Z1329 82),(R Z2354 u45 45),Z3801⟩,⟨Z747,(R u96 Z1527 96),(R (R Z2722 u55 55) u61 61),Z3920⟩⟩,⟨⟨⟨Z139,(R Z4032 u124 124),Z139,Z139⟩,(R u82 Z1012 82),(R u34 Z1918 34),Z3333⟩,⟨⟨Z400,(R (R Z4167 u124 124) u126 126),Z400,Z400⟩,(R u56 Z1198 56),(R u98 Z2161 98),Z3620⟩,⟨Z605,Z1370,(R (R u48 Z2459 48) u64 64),Z3835⟩,⟨(R u96 Z820 96),(R u96 Z1646 96),(R u56 Z2768 56),Z3941⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4057,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1058,Z1980,Z3464⟩,⟨(R u65 Z437 65),Z1248,(R u48 Z2224 48),Z3683⟩,⟨(R Z643 u45 45),(R u96 Z1425 96),(R u98 (R u82 Z2577 82) 98),Z3875⟩,⟨(R u82 Z906 82),(R u98 Z1740 98),(R (R Z2934 u59 59) u61 61),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z275,(R Z4107 u103 103),Z275,Z275⟩,(R u18 Z1093 18),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3521⟩,⟨(R Z510 u66 66),Z1285,(R (R Z2270 u112 112) u124 124),Z3760⟩,⟨Z705,Z1481,(R (R Z2646 u119 119) u123 123),Z3899⟩,⟨Z940,(R (R Z1795 u97 97) u103 103),Z2978,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4015 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z983 18),Z1868,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z332,(R Z4150 u124 124),Z332,Z332⟩,(R Z1155 u55 55),(R u34 Z2128 34),Z3585⟩,⟨Z558,Z1337,(R u63 (R u48 Z2388 48) 63),Z3808⟩,⟨Z777,Z1534,Z2736,Z3924⟩⟩,⟨⟨⟨Z174,(R Z4038 u103 103),Z174,Z174⟩,Z1027,(R u98 Z1937 98),Z3341⟩,⟨Z404,Z1211,(R Z2191 u59 59),Z3637⟩,⟨Z612,(R (R Z1392 u95 95) u123 123),Z2511,Z3848⟩,⟨(R u18 (R u1 Z836 1) 18),(R u128 (R u96 Z1651 96) 128),(R (R Z2805 u120 120) u126 126),Z3945⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4062,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1065,Z2011,Z3489⟩,⟨(R u65 Z446 65),Z1260,(R u48 Z2230 48),Z3697⟩,⟨(R u109 Z653 109),(R u96 Z1437 96),Z2594,Z3879⟩,⟨(R u82 Z912 82),Z1752,Z2958,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z288,(R (R Z4112 u103 103) u124 124),Z288,Z288⟩,(R u82 Z1108 82),Z2074,Z3539⟩,⟨Z518,(R u18 Z1290 18),(R u109 Z2320 109),Z3764⟩,⟨Z716,(R (R Z1497 u95 95) u125 125),(R u56 Z2654 56),Z3904⟩,⟨Z950,(R u34 Z1802 34),(R (R Z3012 u124 124) u126 126),Z3991⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
