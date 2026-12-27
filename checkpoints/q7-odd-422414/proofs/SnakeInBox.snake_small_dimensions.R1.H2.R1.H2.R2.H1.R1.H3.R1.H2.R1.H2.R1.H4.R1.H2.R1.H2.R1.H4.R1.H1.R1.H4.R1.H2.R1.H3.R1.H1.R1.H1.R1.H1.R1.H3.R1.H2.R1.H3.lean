import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1865465 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (lf 10847144904496058220550) (lf 14564270217) (lf 8121032745)) (node (node (lf 17043571204103) (lf 136349911810076) (lf 17043571204103) (lf 17043571204103)) (lf 792729753094504590) (lf 123709085573325) (lf 2007157)) (node (node (lf 100615582834823) (lf 12214640694) (lf 100615582834823) (lf 100615582834823)) (lf 66524279136281) (lf 53332287348761) (lf 3514795)) (node (node (lf 121508719730843) (lf 133055940280416) (lf 121508719730843) (lf 121508719730843)) (lf 483383) (lf 139103053766861) (lf 3408207))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (lf 7046897705) (lf 129207314800843) (lf 15906726059)) (node (node (lf 26940249612303) (lf 15704342558) (lf 26940249612303) (lf 26940249612303)) (lf 1466419) (lf 63227757748243) (lf 139104933028021)) (node (node (lf 84628054252200188107210772) (lf 128655343566906) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288703129) (lf 136903762043081) (lf 3490077)) (node (node (lf 18144022470681) (lf 138554169589866) (lf 18144022470681) (lf 18144022470681)) (lf 106115221553312) (lf 1843297) (lf 3440987))) (node (node (node (lf 1812045835) (lf 138548129792016) (lf 1812045835) (lf 1812045835)) (lf 102815948431499) (lf 13758980237) (lf 139104127393965)) (node (node (lf 1204243) (lf 15033720928) (lf 1204243) (lf 1204243)) (lf 4094107701) (lf 7852466261) (lf 136904835801273)) (node (node (lf 17044376608779) (lf 14630469699) (lf 17044376608779) (lf 17044376608779)) (lf 846779546229620890) (lf 1558296054712647754) (lf 3162411)) (node (lf 35736342700049) (lf 56630687948871) (lf 106993846205060452603936802) (lf 3408231))) (node (node (node (lf 7453250302387237781643) (lf 136349643374616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12684992683) (lf 14027448519) (lf 202317387923504)) (node (node (lf 99516339658901) (lf 14631157850) (lf 99516339658901) (lf 99516339658901)) (lf 3691405335) (lf 1540279456911474758) (lf 139104664395965)) (node (node (lf 981886983818403978) (lf 126458199326806) (lf 981886983818403978) (lf 981886983818403978)) (lf 103916399665309) (lf 53332555816989) (lf 3473729)) (node (lf 1368227) (lf 1035945575462789254) (lf 1612345848116297798) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 50033081294923) (lf 136904835915945)) (node (node (lf 96216999387275) (lf 1425438) (lf 96216999387275) (lf 96216999387275)) (lf 4362477609) (lf 123709085524113) (lf 68727329415253)) (node (node (lf 118209782145159) (lf 133053121708086) (lf 118209782145159) (lf 118209782145159)) (lf 66524816023577) (lf 53332287332377) (lf 3293453)) (node (node (lf 121508719730829) (lf 15704342629) (lf 121508719730829) (lf 121508719730829)) (lf 4362575921) (lf 123709890928797) (lf 3539279))) (node (node (node (lf 11208417415) (lf 100065222246416) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 1053955576194228362) (lf 1062978719843958954)) (node (node (lf 44533509398537) (lf 1425443) (lf 44533509398537) (lf 44533509398537)) (lf 133602945179827) (lf 120410953392339) (lf 9150688575524852891828)) (node (node (lf 88520954929289) (lf 12885450816) (lf 88520954929289) (lf 88520954929289)) (lf 136902151184537) (lf 123709622493337) (lf 3440927)) (node (lf 18144022437905) (lf 811075) (lf 1585320401054597152) (lf 3318163))) (node (node (node (lf 5033385995) (lf 11678187544) (lf 5033385995) (lf 5033385995)) (lf 129205167022219) (lf 15906611405) (lf 1135037413527748780)) (node (node (lf 10134659219) (lf 15704809578) (lf 10134659219) (lf 10134659219)) (lf 12416622771) (lf 14832804051) (lf 1121530463204868280)) (node (node (lf 50031738724379) (lf 16912449603) (lf 50031738724379) (lf 50031738724379)) (lf 102816283967642) (lf 121510733439179) (lf 3211569)) (node (lf 106113677893785) (lf 98530627489893313900199942) (lf 1089997568963535010) (lf 3211625))) (node (node (node (lf 42334217707533) (lf 11678220316) (lf 42334217707533) (lf 42334217707533)) (lf 15906250925) (lf 1712209) (lf 1666395641519816754)) (node (node (lf 17044108140563) (lf 15436464230) (lf 17044108140563) (lf 17044108140563)) (lf 101717107859607) (lf 119311441748119) (lf 139104597278908)) (node (node (lf 51131384602653) (lf 138552827412566) (lf 51131384602653) (lf 51131384602653)) (lf 139100906021021) (lf 68725987057749) (lf 3195205)) (node (lf 10773348927599370633250) (lf 5973352521) (lf 128108608643271) (lf 3506545)))) (node (node (node (node (lf 89070240874630) (lf 3391869) (lf 89070240874630) (lf 89070240874630)) (lf 6715398561535624495238) (lf 58829979639883) (lf 1117020815994978472)) (node (node (lf 113811198697607) (lf 548894) (lf 113811198697607) (lf 113811198697607)) (lf 106114751783085) (lf 1008921229187940496) (lf 112434528969722038816768052)) (node (node (lf 48929945346069) (lf 12482797626) (lf 48929945346069) (lf 48929945346069)) (lf 101717107974297) (lf 66526963769369) (lf 3490065)) (node (node (lf 8117414155484147122316) (lf 16912449637) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557171377) (lf 139103053717661) (lf 3359063))) (node (node (node (lf 13745036271623) (lf 117657408552976) (lf 13745036271623) (lf 13745036271623)) (lf 12416524425) (lf 6241755211) (lf 7315742765)) (node (node (lf 82209907429036952849072136) (lf 12482723875) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 133602945163411) (lf 120410953375891) (lf 66528306077785)) (node (node (lf 119309428072601) (lf 123158187999296) (lf 119309428072601) (lf 119309428072601)) (lf 9150449853405299277976) (lf 136904298930329) (lf 3195173)) (node (lf 53328528793617) (lf 1876169) (lf 123709890896033) (lf 3473761))) (node (node (node (lf 11476770955) (lf 113259898847256) (lf 11476770955) (lf 11476770955)) (lf 3288703019) (lf 1695823) (lf 1892559)) (node (node (lf 12013723795) (lf 16912449571) (lf 12013723795) (lf 12013723795)) (lf 12685090997) (lf 16443449557) (lf 68727329235005)) (node (node (lf 102814874558603) (lf 15369617486) (lf 102814874558603) (lf 102814874558603)) (lf 68723839311901) (lf 120960977617098) (lf 3522869)) (node (lf 123705863905425) (lf 127008023060679) (lf 893029) (lf 3391851))) (node (node (node (lf 112711552835723) (lf 113260167282716) (lf 112711552835723) (lf 112711552835723)) (lf 8707709976289488486540) (lf 6510223439) (lf 134706483716275)) (node (node (lf 47830836387863) (lf 16912859260) (lf 47830836387863) (lf 47830836387863)) (lf 101167352135830) (lf 972895731106496662) (lf 3187075)) (node (node (lf 85837127663781805736280084) (lf 126458467762266) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139101174472877) (lf 68725718556701) (lf 3375433)) (node (lf 1417385) (lf 14027399367) (lf 15504007335) (lf 3424627)))) (node (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (lf 3288670247) (lf 99740291233316286277107722) (lf 1630362445917274154)) (node (node (lf 927837190414786694) (lf 15033171998) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751783057) (lf 63228026200147) (lf 136905641320629)) (node (node (lf 48932092846101) (lf 123157785346106) (lf 48932092846101) (lf 48932092846101)) (lf 136902151184567) (lf 119311441764505) (lf 3490073)) (node (node (lf 2080595983) (lf 136354877866086) (lf 2080595983) (lf 2080595983)) (lf 869298094524989600) (lf 9298167940976811344028) (lf 3490135))) (node (node (node (lf 900812294115631238) (lf 126453501706256) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400875) (lf 100344827939109294114947084) (lf 110016824868412175078228012)) (node (node (lf 114910844559497) (lf 13825761358) (lf 114910844559497) (lf 114910844559497)) (lf 8929061900174174208146) (lf 1089988771796639890) (lf 1693419987324829752)) (node (node (lf 7969822190145161576584) (lf 128655746220096) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399648939) (lf 9150593986187708924056) (lf 3326245)) (node (lf 53328528777241) (lf 125358554317000) (lf 123709823778976) (lf 3162467))) (node (node (node (lf 13624270987) (lf 15369175064) (lf 13624270987) (lf 13624270987)) (lf 7315267629) (lf 1504246261309030414) (lf 7315726385)) (node (node (lf 14161436819) (lf 12886327360) (lf 14161436819) (lf 14161436819)) (lf 16443154581) (lf 16443416725) (lf 1711436585662906428)) (node (node (lf 120409073868939) (lf 136353267253326) (lf 120409073868939) (lf 120409073868939)) (lf 106115557187765) (lf 990912328639266970) (lf 3244349)) (node (lf 319523) (lf 118211393151111) (lf 1941733) (lf 3539307))) (node (node (node (lf 918828892453732493) (lf 15369207836) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879702671) (lf 5436448785) (lf 134156727894194)) (node (node (lf 47830836371475) (lf 113261912113206) (lf 47830836371475) (lf 47830836371475)) (lf 31339772813337) (lf 1777753) (lf 3326211)) (node (node (lf 103914654638235) (lf 138553095848026) (lf 103914654638235) (lf 103914654638235)) (lf 9298023808193998979228) (lf 139103322218715) (lf 3342667)) (node (lf 1876149) (lf 14564335817) (lf 7047274569) (lf 3309941))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3449251) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100617059377319) (lf 15638012041) (lf 7047028777)) (node (node (lf 43431850270727) (lf 138548935098396) (lf 43431850270727) (lf 43431850270727)) (lf 1450033) (lf 123709085573321) (lf 68727597867123)) (node (node (lf 118207768879239) (lf 15369420854) (lf 118207768879239) (lf 118207768879239)) (lf 66524816023605) (lf 48934106505241) (lf 3547567)) (node (node (lf 103914654638221) (lf 136354475212896) (lf 103914654638221) (lf 103914654638221)) (lf 483359) (lf 121510733389981) (lf 3440975))) (node (node (node (lf 10134610055) (lf 9663922192) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 120410416439435) (lf 15772442827)) (node (node (lf 26939175837705) (lf 16241279006) (lf 26939175837705) (lf 26939175837705)) (lf 92484965266054652776169490) (lf 63228026183699) (lf 136905641074869)) (node (node (lf 84628054252200188107210760) (lf 133053390143546) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136902151184565) (lf 119311441666201) (lf 3522845)) (node (node (lf 18144022470673) (lf 136355683172466) (lf 18144022470673) (lf 18144022470673)) (lf 581699) (lf 1585320401323098192) (lf 3473755))) (node (node (node (lf 2885787659) (lf 85772107743256) (lf 2885787659) (lf 2885787659)) (lf 129205167038635) (lf 14832771277) (lf 1135037413930598604)) (node (node (lf 1812127763) (lf 1876131) (lf 1812127763) (lf 1812127763)) (lf 7852204085) (lf 7852499029) (lf 136905574121688)) (node (node (lf 50029859676187) (lf 15704342595) (lf 50029859676187) (lf 50029859676187)) (lf 103366643826858) (lf 1558296054712647706) (lf 3309867)) (node (lf 53328528744465) (lf 47834057990151) (lf 106994141352965631956762658) (lf 3424615))) (node (node (node (lf 15944059559947) (lf 138548666662936) (lf 15944059559947) (lf 15944059559947)) (lf 15906218155) (lf 14027448463) (lf 202317119488048)) (node (node (lf 954862087250813074) (lf 15033811040) (lf 954862087250813074) (lf 954862087250813074)) (lf 11437233557518980268054) (lf 1540279456911474710) (lf 139104127525053)) (node (node (lf 1286173) (lf 128657222615126) (lf 1286173) (lf 1286173)) (lf 139100906021045) (lf 51133398294557) (lf 3522881)) (node (lf 1400995) (lf 1646665) (lf 1612345848116297766) (lf 3441009)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (lf 100617059360903) (lf 58829174317131) (lf 136904835670185)) (node (node (lf 96216999387271) (lf 12214255646) (lf 96216999387271) (lf 96216999387271)) (lf 3288670225) (lf 941365585509941392) (lf 68727329415221)) (node (node (lf 819738705199775878) (lf 136351656640566) (lf 819738705199775878) (lf 819738705199775878)) (lf 66524279021593) (lf 66526426865689) (lf 3211535)) (node (node (lf 6936696433977169445004) (lf 15705350250) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362543153) (lf 139103322218701) (lf 3162451))) (node (node (node (lf 13355901063) (lf 102264245534736) (lf 13355901063) (lf 13355901063)) (lf 12416589993) (lf 1053962173263995018) (lf 1941613)) (node (node (lf 82208726765350394861289480) (lf 1425571) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 133603213615283) (lf 133605092925651) (lf 9298262528114529304756)) (node (node (lf 101715631349911) (lf 113262583201856) (lf 101715631349911) (lf 101715631349911)) (lf 136901614182553) (lf 136903762026649) (lf 3473695)) (node (lf 35736342749209) (lf 11953940565911115726914) (lf 12986944727638820388896) (lf 3375457))) (node (node (node (lf 5033517067) (lf 100065759117336) (lf 5033517067) (lf 5033517067)) (lf 8633859947400709554314) (lf 14832738445) (lf 1925351)) (node (node (lf 10403094675) (lf 16241279011) (lf 10403094675) (lf 10403094675)) (lf 12685058227) (lf 16443416787) (lf 136904768684216)) (node (node (lf 85232590957989897410068490) (lf 117661569302606) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1548349) (lf 121510733439131) (lf 3162419)) (node (lf 106113677893777) (lf 98531217821732469624815622) (lf 1089999767986790562) (lf 3309929))) (node (node (node (lf 9887797121270329483274) (lf 100066027552796) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12684992653) (lf 5436465229) (lf 1666395641519685682)) (node (node (lf 47830433718291) (lf 15704899690) (lf 47830433718291) (lf 47830433718291)) (lf 100617327796375) (lf 119311441649815) (lf 139104060407996)) (node (node (lf 51131384569877) (lf 123159932829786) (lf 51131384569877) (lf 51131384569877)) (lf 106115557138589) (lf 53332555767837) (lf 3293509)) (node (lf 1384611) (lf 7047159881) (lf 15638257863) (lf 3539313)))) (node (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 50033081278475) (lf 1925227)) (node (node (lf 783705509597364358) (lf 13825064990) (lf 783705509597364358) (lf 783705509597364358)) (lf 97318524526737) (lf 1728595) (lf 112434676543674628493180980)) (node (node (lf 31338296188951) (lf 113262180548666) (lf 31338296188951) (lf 31338296188951)) (lf 136901614297269) (lf 66526426767385) (lf 3522833)) (node (node (lf 8117414157133615890572) (lf 16913309820) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557171361) (lf 139103053652125) (lf 3408215))) (node (node (node (lf 22541666230281) (lf 119856431841296) (lf 22541666230281) (lf 22541666230281)) (lf 15637881001) (lf 6241787981) (lf 8389501005)) (node (node (lf 82209907429036952849055752) (lf 12483584058) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 133603213598867) (lf 133605092909203) (lf 1693419988130267224)) (node (node (lf 119309428007049) (lf 12885729344) (lf 119309428007049) (lf 119309428007049)) (lf 1531963) (lf 136903761928345) (lf 3227941)) (node (lf 53330676293663) (lf 1745101) (lf 123709622460577) (lf 3490145))) (node (node (node (lf 13624254603) (lf 117657945423896) (lf 13624254603) (lf 13624254603)) (lf 4094009387) (lf 44535523139655) (lf 1892527)) (node (node (lf 14161207443) (lf 16912769148) (lf 14161207443) (lf 14161207443)) (lf 16443187381) (lf 14564368533) (lf 68726792364093)) (node (node (lf 120407060603019) (lf 126457662455886) (lf 120407060603019) (lf 120407060603019)) (lf 68723570810909) (lf 990912328639266970) (lf 3522871)) (node (lf 123708011454617) (lf 118210990497927) (lf 958565) (lf 3441003))) (node (node (node (lf 774704907479523466) (lf 117658213859356) (lf 774704907479523466) (lf 774704907479523466)) (lf 97318524510375) (lf 53331750412305) (lf 134706483585203)) (node (node (lf 30238247673863) (lf 102266795671606) (lf 30238247673863) (lf 30238247673863)) (lf 101167352037526) (lf 118761685926038) (lf 3195139)) (node (node (lf 85837127663781805736280076) (lf 128657491050586) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139101174472861) (lf 68725718491165) (lf 3457353)) (node (lf 1482921) (lf 14564270279) (lf 1044962122311188646) (lf 3473779)))) (node (node (node (node (lf 79187223900077411688054791) (lf 3539325) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3825541159) (lf 120410416455883) (lf 1630361895557480490)) (node (node (lf 1187857) (lf 827422) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 63227623530515) (lf 139104664576213)) (node (node (lf 48932092846089) (lf 12483076154) (lf 48932092846089) (lf 48932092846089)) (lf 101717107875993) (lf 123709622509769) (lf 3522841)) (node (node (lf 2080563215) (lf 138553901154406) (lf 2080563215) (lf 2080563215)) (lf 106115490054320) (lf 9298167940976811278492) (lf 3539287))) (node (node (node (lf 900812294652502150) (lf 128652524994576) (lf 900812294652502150) (lf 900812294652502150)) (lf 10994520700901422022666) (lf 14027432139) (lf 139104127639757)) (node (node (lf 7674638247921714299016) (lf 14362632278) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 1089990970819895442) (lf 136905641238745)) (node (node (lf 7969822190145161560200) (lf 133053792796736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399648923) (lf 1794139) (lf 3162407)) (node (lf 35736342732817) (lf 1630279) (lf 123709555343520) (lf 3309923))) (node (node (node (lf 11476885643) (lf 126454038577176) (lf 11476885643) (lf 11476885643)) (lf 4094009357) (lf 1504245711217672206) (lf 7047094321)) (node (node (lf 15944596496403) (lf 1425475) (lf 15944596496403) (lf 15944596496403)) (lf 1499191) (lf 9003002018649834406036) (lf 1711436585126035516)) (node (node (lf 837755303000948874) (lf 138552290541646) (lf 837755303000948874) (lf 837755303000948874)) (lf 106115557187757) (lf 120410617757850) (lf 3277117)) (node (lf 352291) (lf 127008023044231) (lf 2007269) (lf 3178861))) (node (node (node (lf 1171471) (lf 126454307012636) (lf 1171471) (lf 1171471)) (lf 11745452199) (lf 6510223433) (lf 134156727763122)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558553) (lf 53332287348821) (lf 3350935)) (node (node (lf 121506840682651) (lf 15369764960) (lf 121506840682651) (lf 121506840682651)) (lf 532539) (lf 123709890977949) (lf 3457357)) (node (lf 1026919682631073954) (lf 15638077641) (lf 7047274537) (lf 3252619))))) (node (node (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (lf 96218610196615) (lf 8560262142083443769480) (lf 108807751456828358694338600)) (node (node (lf 43432789811215) (lf 286750) (lf 43432789811215) (lf 43432789811215)) (lf 4362477613) (lf 123709085573265) (lf 66528306159701)) (node (node (lf 118209782161559) (lf 126456051843126) (lf 118209782161559) (lf 118209782161559)) (lf 66524279119897) (lf 66526426882073) (lf 3383707)) (node (node (lf 121508719763613) (lf 138553498501216) (lf 121508719763613) (lf 121508719763613)) (lf 450591) (lf 139103053766813) (lf 3457359))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 11208351879) (lf 11208351879)) (lf 12416524455) (lf 129207314768011) (lf 15772442795)) (node (node (lf 44531361882121) (lf 16643981342) (lf 44531361882121) (lf 44531361882121)) (lf 102816619602099) (lf 102158438002440724053245970) (lf 139104664330421)) (node (node (lf 84628054252200188107194376) (lf 136351925076026) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115288604825) (lf 136903762043033) (lf 3359007)) (node (node (lf 35736342749213) (lf 138554706460786) (lf 35736342749213) (lf 35736342749213)) (lf 614467) (lf 1585320401323098144) (lf 3490139))) (node (node (node (lf 1812062219) (lf 10200793112) (lf 1812062219) (lf 1812062219)) (lf 102816082649227) (lf 15906513101) (lf 1135037413930598572)) (node (node (lf 5570224147) (lf 15436374118) (lf 5570224147) (lf 5570224147)) (lf 7852236853) (lf 102762974726248130400632852) (lf 136905574121656)) (node (node (lf 50029725442067) (lf 16241279043) (lf 50029725442067) (lf 50029725442067)) (lf 103366643826842) (lf 1558296054712582170) (lf 3326251)) (node (lf 53330676293657) (lf 56630151012359) (lf 106994141370980030466244642) (lf 3457383))) (node (node (node (lf 24740957921293) (lf 10469228572) (lf 24740957921293) (lf 24740957921293)) (lf 12685025453) (lf 13893198023) (lf 1990771)) (node (node (lf 954862087519248530) (lf 1425509) (lf 954862087519248530) (lf 954862087519248530)) (lf 101717107957927) (lf 1540279456911376406) (lf 139104597410012)) (node (node (lf 15944730714125) (lf 133055269191766) (lf 15944730714125) (lf 15944730714125)) (lf 103916399599773) (lf 51133398229021) (lf 3547567)) (node (lf 1466531) (lf 7047028807) (lf 1612345848116068390) (lf 3457393)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (lf 127005875364007) (lf 58829979623499) (lf 1117020816129425608)) (node (node (lf 113811198713999) (lf 12482723870) (lf 113811198713999) (lf 113811198713999)) (lf 4362477585) (lf 1008921229322190992) (lf 68727597867093)) (node (node (lf 963853893275631750) (lf 138550679928886) (lf 963853893275631750) (lf 963853893275631750)) (lf 94298575369917379513745432) (lf 66526963769417) (lf 3375377)) (node (node (lf 8117414157133615939732) (lf 16242221170) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362477601) (lf 123709890863261) (lf 3342675))) (node (node (node (lf 13356032135) (lf 105562780467216) (lf 13356032135) (lf 13356032135)) (lf 11879653513) (lf 1679437) (lf 8389501035)) (node (node (lf 82209907356971112272592904) (lf 12214255651) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 102816619585683) (lf 133605361361107) (lf 9298276040562678857908)) (node (node (lf 119307817394327) (lf 117660629778496) (lf 119307817394327) (lf 119307817394327)) (lf 7084382990303170461848) (lf 136904298930377) (lf 3522847)) (node (lf 53328528793625) (lf 1679561) (lf 123709890961617) (lf 3408225))) (node (node (node (lf 9597722763) (lf 102264782405656) (lf 9597722763) (lf 9597722763)) (lf 8633913990596238000266) (lf 15906480269) (lf 1925327)) (node (node (lf 12013707411) (lf 16241680498) (lf 12013707411) (lf 12013707411)) (lf 12148170901) (lf 14295916693) (lf 1121530463204868280)) (node (node (lf 102814874558611) (lf 119860592590926) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311931) (lf 121510733373595) (lf 3309875)) (node (lf 123708011454621) (lf 118211393167559) (lf 827491) (lf 3342697))) (node (node (node (lf 86321394720907) (lf 102265050841116) (lf 86321394720907) (lf 86321394720907)) (lf 15906349229) (lf 5436465225) (lf 1666395090623021106)) (node (node (lf 17044108140551) (lf 16241770610) (lf 17044108140551) (lf 17044108140551)) (lf 828762948696850582) (lf 118211661586583) (lf 1139544861982818492)) (node (node (lf 51131384569869) (lf 14630559834) (lf 51131384569869) (lf 51131384569869)) (lf 139101174472885) (lf 68725987057741) (lf 3342661)) (node (lf 1417379) (lf 7047028745) (lf 15638257831) (lf 3359091)))) (node (node (node (node (lf 1543626759) (lf 3441021) (lf 1543626759) (lf 1543626759)) (lf 8486322021408760414342) (lf 58829174300683) (lf 1630362445917470794)) (node (node (lf 927820697673220230) (lf 14362001438) (lf 927820697673220230) (lf 927820697673220230)) (lf 106114751783081) (lf 50033618231379) (lf 139104933028083)) (node (node (lf 48929945346057) (lf 117660227125306) (lf 48929945346057) (lf 48929945346057)) (lf 106115288719529) (lf 123709622509781) (lf 3424537)) (node (node (lf 2214846491) (lf 128658296356966) (lf 2214846491) (lf 2214846491)) (lf 106115557105825) (lf 9298167940976811344076) (lf 3424599))) (node (node (node (lf 40133852274697) (lf 123154966773776) (lf 40133852274697) (lf 40133852274697)) (lf 15637749897) (lf 5436448781) (lf 8389500973)) (node (node (lf 88520417992845) (lf 12885426211) (lf 88520417992845) (lf 88520417992845)) (lf 6863008549520194945170) (lf 133605361344659) (lf 1693419988130267192)) (node (node (lf 7969822190145161576596) (lf 15369502784) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33539064487979) (lf 8265118743802991411352) (lf 3260709)) (node (lf 18143888220177) (lf 1876173) (lf 123709823844560) (lf 3514795))) (node (node (node (lf 10403045515) (lf 119856968712216) (lf 10403045515) (lf 10403045515)) (lf 3020251149) (lf 1504246261309063238) (lf 1695919)) (node (node (lf 12013756563) (lf 12215238710) (lf 12013756563) (lf 12013756563)) (lf 12685058197) (lf 16443482325) (lf 1711436585663037532)) (node (node (lf 120409073885339) (lf 128656685744206) (lf 120409073885339) (lf 120409073885339)) (lf 68723570745373) (lf 120960977617050) (lf 3211577)) (node (lf 123708011454609) (lf 127007083520135) (lf 1876195) (lf 3457387))) (node (node (node (lf 918820095555379338) (lf 119857237147676) (lf 918820095555379338) (lf 918820095555379338)) (lf 11879702699) (lf 5436465169) (lf 133605898215603)) (node (node (lf 47830433718279) (lf 105565330604086) (lf 47830433718279) (lf 47830433718279)) (lf 100617260679318) (lf 118761685827734) (lf 3260675)) (node (node (lf 85837127663781805736230924) (lf 133055537627226) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9298023808194401697964) (lf 123709890978005) (lf 3162443)) (node (lf 1876137) (lf 15638012103) (lf 1908841) (lf 3506547)))) (node (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (lf 3825606697) (lf 129207314784459) (lf 15906726115)) (node (node (lf 26939175854093) (lf 1875998) (lf 26939175854093) (lf 26939175854093)) (lf 106114751733905) (lf 63228026216531) (lf 139104664576181)) (node (node (lf 84626873552489231146975240) (lf 15369453626) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136901614297257) (lf 136904298930391) (lf 3244315)) (node (node (lf 10551681742394114621454) (lf 133056611369066) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 106115490054304) (lf 9298154428528259072156) (lf 3359067))) (node (node (node (lf 900812294652559497) (lf 133050571571216) (lf 900812294652559497) (lf 900812294652559497)) (lf 102816082665643) (lf 14832738507) (lf 139104127639725)) (node (node (lf 7674638256168252850316) (lf 14630469667) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094074931) (lf 5973385299) (lf 136905641238713)) (node (node (lf 1269787) (lf 136352327729216) (lf 1269787) (lf 1269787)) (lf 103916399583387) (lf 51133398278219) (lf 3211559)) (node (lf 53328528777233) (lf 47834058006599) (lf 1859683) (lf 3342691))) (node (node (node (lf 13624369291) (lf 128653061865496) (lf 13624369291) (lf 13624369291)) (lf 90673421238059478307651596) (lf 114912858300615) (lf 202317388120144)) (node (node (lf 29139004497941) (lf 13825851470) (lf 29139004497941) (lf 29139004497941)) (lf 3825655859) (lf 1761367) (lf 139104664527069)) (node (node (lf 981870491076804746) (lf 123159664394326) (lf 981870491076804746) (lf 981870491076804746)) (lf 106115557187741) (lf 1810525) (lf 3309885)) (node (lf 417827) (lf 963883583378350214) (lf 1892455) (lf 3285391))) (node (node (node (lf 17043571204107) (lf 128653330300956) (lf 17043571204107) (lf 17043571204107)) (lf 11745452175) (lf 5436416017) (lf 1099011914909499570)) (node (node (lf 100615582834835) (lf 119858981978166) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023607) (lf 53332287348809) (lf 3449251)) (node (node (lf 121506572230805) (lf 126458870415456) (lf 121506572230805) (lf 121506572230805)) (lf 532535) (lf 139103053766869) (lf 3490125)) (node (lf 1368103) (lf 14027399305) (lf 66527500755017) (lf 3375481))))) (node (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 1663051) (lf 136904835915977)) (node (node (lf 9961593097067773902854) (lf 1335326) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 3288702993) (lf 123709085556881) (lf 66528306159669)) (node (node (lf 118209782145171) (lf 128655075131446) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023593) (lf 66526963769429) (lf 3408135)) (node (node (lf 121508719730837) (lf 15436914790) (lf 121508719730837) (lf 121508719730837)) (lf 1581121) (lf 139103322218709) (lf 3490127))) (node (node (node (lf 13355835527) (lf 11678122000) (lf 13355835527) (lf 13355835527)) (lf 11342766217) (lf 981897982156300426) (lf 15772246187)) (node (node (lf 44533509398541) (lf 16912449566) (lf 44533509398541) (lf 44533509398541)) (lf 100617462112403) (lf 102158438020455122562727954) (lf 9298276040563618513076)) (node (node (lf 101715094462613) (lf 138550948364346) (lf 101715094462613) (lf 101715094462613)) (lf 136902151184553) (lf 136904298930389) (lf 3408159)) (node (node (lf 53328528793629) (lf 138555109113976) (lf 53328528793629) (lf 53328528793629)) (lf 680003) (lf 1585320401323032608) (lf 3539291))) (node (node (node (lf 5033287691) (lf 10939990040) (lf 5033287691) (lf 5033287691)) (lf 129205167055019) (lf 14027432077) (lf 1067481769849749676)) (node (node (lf 5570256915) (lf 15704342563) (lf 5570256915) (lf 5570256915)) (lf 93091568025198314593337364) (lf 14564368595) (lf 136905573990584)) (node (node (lf 50029725442059) (lf 16643981379) (lf 50029725442059) (lf 50029725442059)) (lf 103366643761306) (lf 1558295504352788506) (lf 3522861)) (node (lf 53330676293649) (lf 56630687883271) (lf 1053968771944571042) (lf 3506535))) (node (node (node (lf 42333143965709) (lf 10940022812) (lf 42333143965709) (lf 42333143965709)) (lf 11879686285) (lf 936862535504150670) (lf 1666395641519816786)) (node (node (lf 1237015) (lf 1876142) (lf 1237015) (lf 1237015)) (lf 101717107957911) (lf 1540278906820018198) (lf 139104597409980)) (node (node (lf 51131384569883) (lf 136353804124246) (lf 51131384569883) (lf 51131384569883)) (lf 139100906021037) (lf 68725718605853) (lf 3178821)) (node (lf 1859747) (lf 4899528713) (lf 1612345298024710182) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (lf 127005875298439) (lf 58829040082955) (lf 1049465172316979368)) (node (node (lf 113811198697611) (lf 12885426206) (lf 113811198697611) (lf 113811198697611)) (lf 11215908654132547092496) (lf 1008921229322158224) (lf 68727597867061)) (node (node (lf 1253401) (lf 105565599039546) (lf 1253401) (lf 1253401)) (lf 106115288719541) (lf 53332287234073) (lf 3457297)) (node (node (lf 8117414157133615939724) (lf 16644874360) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11806208974138999439392) (lf 139103322218653) (lf 3391829))) (node (node (node (lf 7305658333200028598407) (lf 113259361976336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637815465) (lf 5436448843) (lf 7315742797)) (node (node (lf 82209907429036952849072140) (lf 12215148598) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 133603213631667) (lf 133605361377491) (lf 2039929)) (node (node (lf 119307817394325) (lf 119859653066816) (lf 119307817394325) (lf 119307817394325)) (lf 9150418326558640242840) (lf 123709622395033) (lf 3178789)) (node (lf 35736342749201) (lf 1745097) (lf 123709890961569) (lf 3440993))) (node (node (node (lf 10403029131) (lf 105563317338136) (lf 10403029131) (lf 10403029131)) (lf 1417261) (lf 8707854109071898132620) (lf 1925295)) (node (node (lf 10403111059) (lf 16644333688) (lf 10403111059) (lf 10403111059)) (lf 16443154611) (lf 14832836821) (lf 2072701)) (node (node (lf 120407060603027) (lf 123159127523406) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860061) (lf 120410684874907) (lf 3391797)) (node (lf 106113677861009) (lf 113812943986823) (lf 860261) (lf 3359083))) (node (node (node (lf 95117487743115) (lf 105563585773596) (lf 95117487743115) (lf 95117487743115)) (lf 15906218125) (lf 44535523123217) (lf 134706483716307)) (node (node (lf 30238650343447) (lf 16644423800) (lf 30238650343447) (lf 30238650343447)) (lf 101167352135846) (lf 118761685926086) (lf 3162371)) (node (node (lf 85835946946058649289785356) (lf 15369715802) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 106115557073053) (lf 68725987057693) (lf 3211591)) (node (lf 1482915) (lf 99135754527527676485877768) (lf 15504007367) (lf 3391859)))) (node (node (node (node (lf 4764852231) (lf 3473789) (lf 4764852231) (lf 4764852231)) (lf 1384489) (lf 99739700883462732043010058) (lf 1630362445917470762)) (node (node (lf 927837190414786698) (lf 14630469662) (lf 927837190414786698) (lf 927837190414786698)) (lf 97318524493969) (lf 63227757764691) (lf 136905641320661)) (node (node (lf 48929945329673) (lf 119859250413626) (lf 48929945329673) (lf 48929945329673)) (lf 106115288719513) (lf 136903762043093) (lf 3473689)) (node (node (lf 2080595991) (lf 133056342933606) (lf 2080595991) (lf 2080595991)) (lf 106115288670369) (lf 8265136760400524181660) (lf 3473751))) (node (node (node (lf 900803498022609030) (lf 15369109520) (lf 900803498022609030) (lf 900803498022609030)) (lf 8560118009301034123400) (lf 7315496973) (lf 7315497005)) (node (node (lf 114910844559501) (lf 12886237248) (lf 114910844559501) (lf 114910844559501)) (lf 8929043885775664726162) (lf 981902380739747986) (lf 1693419988130136120)) (node (node (lf 7969822186296669536392) (lf 126456722931776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584825526706189451290) (lf 9150562459341049888920) (lf 3309861)) (node (lf 35736342732825) (lf 1876181) (lf 123709823844512) (lf 3539297))) (node (node (node (lf 11476787339) (lf 123155503644696) (lf 11476787339) (lf 11476787339)) (lf 4094042157) (lf 1504246261309063182) (lf 128658297176238)) (node (node (lf 14161240211) (lf 12483674170) (lf 14161240211) (lf 14161240211)) (lf 16443220149) (lf 14832803989) (lf 1711436585663037500)) (node (node (lf 120409073868947) (lf 133054732320846) (lf 120409073868947) (lf 120409073868947)) (lf 95507501207548606221221916) (lf 120960977551514) (lf 3522875)) (node (lf 1008894837687255184) (lf 127008023109831) (lf 1908965) (lf 3506539))) (node (node (node (lf 918828891648401546) (lf 123155772080156) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879702695) (lf 6510223437) (lf 134156727894226)) (node (node (lf 47832447000599) (lf 12214362166) (lf 47832447000599) (lf 47832447000599)) (lf 1515577) (lf 118211594469526) (lf 3293443)) (node (node (lf 88521223397517) (lf 136354072559706) (lf 88521223397517) (lf 88521223397517)) (lf 9298010295745849426076) (lf 123709890977997) (lf 3293515)) (node (lf 1482925) (lf 13490512009) (lf 8121032807) (lf 3539315)))) (node (node (node (node (lf 10134560903) (lf 83572547584016) (lf 10134560903) (lf 10134560903)) (lf 7046832169) (lf 120410282221707) (lf 15906726091)) (node (node (lf 26939175854089) (lf 15435874334) (lf 26939175854089) (lf 26939175854089)) (lf 797232803100295312) (lf 50033618214931) (lf 139104933028053)) (node (node (lf 84628054144109948558278664) (lf 126456320278586) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 136901614297241) (lf 123709622509721) (lf 3277083)) (node (node (lf 1318945) (lf 136355146301546) (lf 1318945) (lf 1318945)) (lf 106115489988768) (lf 9298167940976408625308) (lf 3391835))) (node (node (node (lf 1138699) (lf 136349106503696) (lf 1138699) (lf 1138699)) (lf 96218878664843) (lf 15906480331) (lf 130307900154029)) (node (node (lf 7674638256168252833928) (lf 14631067738) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7852171315) (lf 7852433491) (lf 136905641107641)) (node (node (lf 17044376608787) (lf 138551351017536) (lf 17044376608787) (lf 17044376608787)) (lf 102816351084699) (lf 50033349713947) (lf 3309863)) (node (lf 53330676293661) (lf 56630151028807) (lf 63229100089443) (lf 3359079))) (node (node (node (lf 13624500363) (lf 133051108442136) (lf 13624500363) (lf 13624500363)) (lf 11879686315) (lf 14027448523) (lf 202317388120112)) (node (node (lf 46731190542357) (lf 14362722390) (lf 46731190542357) (lf 46731190542357)) (lf 3825655847) (lf 48934106587207) (lf 139104664527037)) (node (node (lf 981886983818403986) (lf 15369683030) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472891) (lf 68725987057755) (lf 3350935)) (node (lf 811043) (lf 1035941177416278150) (lf 57731273482311) (lf 3375473))) (node (node (node (lf 43431850270731) (lf 133051376877596) (lf 43431850270731) (lf 43431850270731)) (lf 11745419407) (lf 6510223377) (lf 133605831098546)) (node (node (lf 118207768879251) (lf 123157516910646) (lf 118207768879251) (lf 118207768879251)) (lf 31339772715033) (lf 66526963769431) (lf 3482023)) (node (node (lf 121506572230797) (lf 128657893703776) (lf 121506572230797) (lf 121506572230797)) (lf 532511) (lf 121510733455517) (lf 3359055)) (node (lf 10846928731713944436742) (lf 15638143177) (lf 8121032777) (lf 3408249))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23624d4c4af09dd 0x26b641389ab851a 0xee24d7c47108a9 0x26b433149b187f2) (w 0x26ce40e87be935b 0x26d64be85f71305 0x24a4dbc37f1149 0x1c0c3b1405780ae)) (q (w 0x1f0c40187288ec7 0x26ee40188009373 0x26f640088030fc5 0x2352291c5230771) (w 0x200c3d749bf86fa 0x16a44e1c8011383 0x1aca4e3c6b7138b 0x20743fe49c98bee))) (q (q (w 0x1bf440086b69397 0x273e4d987fc939b 0x27462fb89c90bc2 0x7a43b587a90e6d) (w 0x1bfc3e249d38756 0x275e11282f093ab 0x26c24ecc4210aa1 0x20743ef49db8876)) (q (w 0x277e22783b893bb 0x1c42396c7030e59 0x27863f487118f6a 0x278e080820b05e5) (w 0x279623f81c30b51 0x279e47a8385111d 0x26b24f4c10309e9 0x6bc41a49ad8bee)))) (q (q (q (w 0xdec46b41af8366 0x794159801093d7 0x1d2e405874a93db 0x13d24f7c2d30d59) (w 0x1efa4f8c3f107f2 0x27d632e89f393ba 0x27de31685f70bca 0x27e635c89bd0cbd)) (q (w 0xad24fdc62d0bee 0x98c37349fd8592 0x15e449f49ff84c2 0x276a500c92f1262) (w 0x15542db85b9098e 0xd744934a038aae 0xc840fd4a05927e 0xdcc1b4890e940f))) (q (q (w 0x204c3d64a05940a 0x282e2d38a099022 0x203a506c8bb0021 0xdcc4534a0f8e0a) (w 0x1ed43d94a11911e 0x1e163f387849427 0x263c19485310d99 0x1e1a50ac5d70bb6)) (q (w 0xe0444647878f6a 0x53c0a98010942f 0x5340a88010829f 0x286e40e879c9433) (w 0x53c48b4a1d8f56 0x22fc008414f9166 0x5540a68151117f 0x286c407414f829e))))) (q (q (q (q (w 0x28864698010943f 0x4245bc8b70021 0x22cc00848c19182 0xe8413283769167) (w 0x161c1dc4a23873a 0x9a41cf4a258b16 0x281a513c3710dd6 0x14642914a07864a)) (q (w 0x584005815e8a33 0x24ac32a88d882bf 0x148e24083b882c3 0x1e52461c8c30021) (w 0x28ae3948a299006 0x20743c84a2d89ca 0x1394518c7fd145f 0x1c964ee87249467))) (q (q (w 0x28d61bd8383111d 0x4251bca2b09cd 0x28a43c14a39915e 0x28f622c84e51477) (w 0xdc451fc291073d 0x290e2c083b89483 0x23fc47d84ff1215 0x291e51787aa948b)) (q (w 0x7ea524c8131021 0x1ecc2d34a4b8452 0xa540fd47018e02 0x22bc46a8a4d86b2) (w 0x293e13288f31206 0x257c45d8a4d11bd 0x281a526c265122a 0xd6c1af899311a6)))) (q (q (q (w 0x294e14881fa94a3 0x29564c988d311e2 0x240c457835b140d 0x28b40ce48af91e6) (w 0x295414a88f0945b 0x257c45d81fa94ab 0x257e3b383aa9177 0x295e0f181e50685)) (q (w 0x29662ec85db0dcd 0x7ea503ca57140e 0x281c469c99311a6 0x1ce2503c321064a) (w 0x139237dc1e90df6 0xdf444547398f22 0x296e34a86c694af 0xd0a529c29514a5))) (q (q (w 0x29761ad839b04be 0x1b2c2ed86991495 0x19e2525c1e10d8e 0xd7c1a24a5f8bb6) (w 0x238c12288c094c3 0x7840f282f494c7 0x299e50485aa94cb 0x1dfa534c6950cf1)) (q (w 0x20743bf4a6b941e 0x1164537c7ab14db 0x1e7e409879e94e3 0x1e143954a738f26) (w 0x1e5a53bc45914eb 0x29e627285e513aa 0x1b2c16b822f03f5 0xbba53dc2650d8e)))))) (q (q (q (q (q (w 0x29ec53ec1e103ca 0xe843578531142a 0x285618b81d3073a 0xb5426b818701c9) (w 0x29ee16582ee830f 0x29fe53e8a5304ee 0x1820c3c0c9030d 0xe0c46b4a8182be)) (q (w 0x200c3c14a839112 0x2a1e51d8458950b 0x2a2644a8a3d1125 0x29f41068a7b14a5) (w 0x21a41a888f094a7 0x22241bf88d894fb 0x2a362fb85e49517 0x27cc3314a8f913e))) (q (q (w 0x2a3e44f85f7151e 0x42548c8ab0021 0x5f40724a6594ca 0x24aa065c0cb09ae) (w 0x420bec92d147a 0x16fc45048b99172 0xb340724a939146 0x2a3e54788a4952b)) (q (w 0x2a5e43b814312d5 0x2a662ea85db0ced 0xd0a54dc1e10425 0x2a7e1ac8a9d854a) (w 0x2a862eb85db0d89 0x3f4551c2ad05e1 0x2a9e37f87e4954b 0x2aa646f84ff11dd)))) (q (q (q (w 0x21dc4c2856712d5 0x2ab640e87ce9557 0x26f435c4aaf8ffa 0x7c40fb832e9563) (w 0x101c249855a9567 0x2ade40187f0956b 0x1f3a55cc15503ad 0x20743f647cf93ba)) (q (w 0x156c21e84289577 0x2aec3ef4abd8aaa 0x283e50787ec957f 0x1ff435c4ac18db2) (w 0x19843e786189587 0x1b6437e88148f9f 0xb441a246fd9002 0x29243ff4ac58592))) (q (q (w 0x2b2640586ee958f 0x2b2e0f480030e5e 0x1fba566c6831149 0x2aec3fe4acf9026) (w 0x19a2569c66915a3 0x1f0256ac7050fda 0x229a3f7c7ef1026 0x1bbc0014acd959a)) (q (w 0x273440a46ef8de2 0x273652487e08de3 0x218256bc6810dad 0x1d5a17dc2fb05fa) (w 0x17542e442fd8e06 0x15bc36a45c983ce 0x16ac4e186b88e07 0x1d5e2fb86b88b57))))) (q (q (q (q (w 0x1d824eec9dd0efd 0x1a0437246ff8dfe 0x1bfe37f87e48ec3 0x1aa2521c57d1485) (w 0x18ac3b04ad989a2 0x152c1a347618cce 0x2b7634086e895b7 0x1aa256fc7e70fa9)) (q (w 0x2b8637586e505ae 0x1b9a3e8c8130fa1 0x12e2571c62b0d02 0x27c0914ae58996) (w 0x1fc440187d295cf 0x2ba626a86ea8fe3 0x1e2e3b3880b0f15 0x16ae23f85f70b55))) (q (q (w 0x1d9c3bac80b0ee9 0x1ba2575c3ab082e 0xfd411b4aed86be 0x18b436d4aef87ee) (w 0x2bce51787de95e3 0xf7a57ac3011279 0x13dc2798af787e6 0x2bee257855a95f3)) (q (w 0x1f0a57ec62d0cc1 0x275c54d4aff9006 0x2c062bb83b893af 0x2c0e28a85750b69) (w 0x2c16014802d09ed 0x1542583c4cf0771 0xb427a4b098b5e 0x272e4e5877e9617)))) (q (q (q (w 0x2c3628a851b0771 0x23d2587c6550851 0x2c4617b830105e6 0xee2589c3d909ed) (w 0xa8417a4b158a5a 0x2c660f88330962f 0x19aa58dc43d0aa9 0x199a58ec6b715a2)) (q (w 0x1aaa3f6c7050fda 0x2c7e36186cb05a6 0x243a590c8130f25 0x141435b4b23868a) (w 0x2c9e1308280964b 0x24f2560cac10cd5 0x1d8430a4b298d8e 0x17d434086c28ec3))) (q (q (w 0x2cb6164832c9657 0x1b0c36382330c1d 0x2cc611786ca965f 0xbd2241c4830a45) (w 0x211c008452393ae 0x2cce23084ee908f 0xb441cf4b358b76 0x7dc14f8b378742)) (q (w 0x1f8c3314b3983e6 0x1c1440786da9677 0xc56487668e0b 0xd401887678756) (w 0x48409180df01b6 0x193c2e34ac9836a 0xb5c3564b3d8ca6 0x7ac0084b3f8dc2))))))) (q (q (q (q (q (q (w 0x2d0615782f483d7 0x2d0e2dd84430b6d 0x2d161d683b30a6e 0xee426886470dc9) (w 0x16e44ed85b6968f 0x2d2e15783489693 0x7cc187821305dd 0x2d3e1ad8346969b)) (q (w 0x2d461d082650739 0x2d4e2dc83f90b6d 0x1b6a5aac4d10dc9 0x17542e34b578ace) (w 0xf761f983dc8b8f 0x16662cc83b30b35 0x1fa22cdc47f0b51 0x8940fd4b598f6a))) (q (q (w 0xbc417a82d10486 0x2d6e15783450692 0x19da4f4c51913d1 0x12b42aa8b5d89aa) (w 0x2d862bc86e896bf 0x2d8e30585210d85 0x2d9636182330d8d 0x2d9e08381090021)) (q (w 0x19fa58dcb1b0ab5 0x121c2dc4b69855e 0xc2c0914b6b83aa 0x104c3b34b6d8066) (w 0x1742144b6f8812 0x1aa25b8c5550aa2 0x1e725b9c2cf0ce6 0x1852382c5410e0a)))) (q (q (q (w 0x291c2d4479d8c5a 0x7241ce4b7589ca 0x127c24a876696ef 0x14bc29483b8892b) (w 0x2c562938b1496f3 0x2dee20881430a89 0x1f563ea87e70f45 0x2df616782d70685)) (q (w 0x17dc28889c50d71 0x2f400e803a938b 0x28742d2401d817e 0x2d643d940bf8a86) (w 0x2dfe157867896b3 0x2e062fc847b0cb9 0x16a45c1ca6f08a9 0x236419381fa970b))) (q (q (w 0x1e544e085a4970f 0x2e26238865c9383 0x16925c5c2491695 0x88c54d4b8d8a22) (w 0x1eec2e285e0971f 0x1ce640e87389723 0x21223b6c76d0755 0xbdc089819f026a)) (q (w 0x1e4c35b85a509ca 0x204440987ff0f5a 0x1364478855f0daa 0x44e34084d10d36) (w 0x39c4088b2109c9 0x23c42af81130daa 0x2a0a089c6810d36 0x11a42da4b2196d2))))) (q (q (q (q (w 0x17844e786b89727 0x27d42f04b958bee 0x2e6630e8676972f 0x1e624f9c9f30bc1) (w 0xe144444b9b8f6a 0x122a5cfc8d5173b 0x7462da85b703a2 0x19725d0c1d31515)) (q (w 0x17dc4e48ba3937a 0xd7c46b4ba591d2 0x23544df88d90702 0x1d4e3b28752974f) (w 0x13ca5d4c1431111 0x23725d5c4ef0056 0x19c45904bad8c9a 0x2c8430e867e9643))) (q (q (w 0xf0446e4b219732 0x2c865908b9e9733 0x1e5a5d7c4711749 0x168a5d8c4e50fce) (w 0x23625d9c65d16b2 0xbdc1d04bb5937e 0x2ee60e9839c976f 0x2eee40088030f41)) (q (w 0xd2c1a7834311ad 0x26bc4ee865c977b 0x13e43654bbf88e2 0x11c432e85a30bea) (w 0x2364193864d11ba 0xf7c2774bc1937e 0x2f44134bc39756 0x1ec050819f0506)))) (q (q (q (w 0x2f618e86ca8143 0x1b1416489bf170d 0x2cbc27c8bb30bea 0x2eca4dfc8e71156) (w 0xc7436284f90bea 0x14745974b87965e 0x2f1e28e85b4978b 0x2e7c5e4c2af1505)) (q (w 0x2f360148a9a9797 0x1f125e7c2ef05e2 0x39c2f384f91762 0xbbc17881fd1496) (w 0x2ec634c81fb063a 0xbbc17881f31799 0x2f462fa8b96979b 0x2f024dfc673137d))) (q (q (w 0x204440987ad0fc2 0x1a0434c86d503f6 0x19e25e0c8e71156 0x11c45e0861d137e) (w 0x2c84315864d11ba 0xaa45c381fa937f 0x13e42d14b878ce6 0x204c1778a4b0f5a)) (q (w 0x1b540fd8811063a 0x2e1c33c86810d32 0x187432688dd08e2 0x2c8431588e71156) (w 0x2e1e50e85a69023 0x23c42af8811137d 0x2cba408c63b0c7e 0xee426389bf8996)))))) (q (q (q (q (q (w 0x204659088e71022 0x150c2d381951111 0x1f943f387a30f62 0x193446e84710cba) (w 0x18ac31d88f10abe 0x23bc2fb8b210926 0x65647488e31022 0xf0432e8af309c1)) (q (w 0x2aa43f2cbad08e2 0x6541dc84ab11be 0x239c40888ef0bee 0x23a459084930c56) (w 0x28422c419591c6 0x1f7c3c185a90cc2 0x1e5440e88030f56 0x28623884e10f22))) (q (q (w 0x1eec36585c517a1 0x1dac0fd87a90656 0x2cbc42483ab0d32 0x13e427e850109f6) (w 0x237423883c10142 0x22ac45488db0c9a 0x184c33288e711ca 0x23a459084930c56)) (q (w 0x111421684af11be 0x12b41dc844d0c7e 0x239c590819511c2 0x17dc3f240a191c6) (w 0x237c05088ef1552 0x238c0ca88e1095e 0x23a459084930c56 0x112422285b48143)))) (q (q (q (w 0x1474195c3b9032b 0x2d2c541444d8956 0x14ec25b8b9f01ae 0x19e45de8ad689f7) (w 0x2a0c0aa82af10d2 0x13ec4708557173e 0x13843c8881d101e 0x111447885b509f2)) (q (w 0x18ac1d9863b0892 0x187c30e88df0926 0x2c544df44fb8c42 0x2e6427d44fd8772) (w 0x113427e88df0c9a 0x23a44738b210142 0x1ab45be8a82889b 0x2f2c33c44fb91ce))) (q (q (w 0x13ee1d984fb0c7f 0x113431d861d0c42 0x18760ea8a8a889b 0x16d42db87958916) (w 0x1324408c64d0fcb 0x239c22683b9098e 0x2352050c0a11642 0x22ac541838516b6)) (q (w 0x2a0a226c88911ce 0x17824dfca8b06be 0x28a42714ad78bee 0xbba590c7af15e7) (w 0x34c1784b5b862a 0x1a6415486789733 0x19744e686d49783 0x2f4e0cf85a897a3))))) (q (q (q (q (w 0x2825eac2d70689 0x2f2c33f40a18c96 0x13dc5e4810a97af 0xd2c1a18a8297b3) (w 0x2f6433d86810db2 0x168c3d987b51032 0x2f245d34bd98abe 0x23c434a867b0dce)) (q (w 0x189405083df17b2 0x2f0c29284f917ae 0x2f2632688dd08e2 0xc645a089eb11b1) (w 0x2e7c5ecc10905e6 0x2e7a5e4cbc9160a 0x1c1ef84f7020e 0x1b925e4c64d1792))) (q (q (w 0x5645b34bdb8d2a 0x2f761ef84f71506 0x23545ee8b0517b1 0x2c6c32688ab173a) (w 0x239c1dc8bc911c2 0x2f663268bc29793 0x2f265e488e30a3a 0x22225eec6bf05e1)) (q (w 0x29745d84bdf834e 0xabc18c85bd0cf6 0x2ec65418a8b16d2 0x1bdc2fc87a91721) (w 0x127c00a8003092a 0x116427084e50826 0x1f1c3bf8791135e 0x1ecc3d587b5103a)))) (q (q (q (w 0x104e23883c10b46 0x1b2c24ac2290c1d 0x23a44558bb0893f 0x23741e088e711be) (w 0x23a45e488df0c9a 0x1a0436a47b3973e 0x139452385a29723 0x13dc08285389763)) (q (w 0x11fc4134bc989de 0x1dae3b583aa97c3 0x1ab25f1c3091091 0x2f9633b867f059e) (w 0x189433d8a9f0d59 0x2a2c1c288d5055e 0x239c5f288891506 0x2cea5f3c7b30d9e))) (q (q (w 0x200431c880304b2 0x202c3598baf0fb6 0x171433b87b90d02 0x239445488db0b7a) (w 0x23a42fb86130cca 0x1574372463988e2 0x1a0440e87ab0b46 0x17dc2f089d10f7e)) (q (w 0x2e7a3edc47111d2 0x18e43ed83bb1792 0x193446e8bc309f2 0xee421680a111c6) (w 0x23c43d988ef11ce 0x26fc37549d197ce 0x2844e88b3b944a 0x27465f388f111ce)))))))) (q (q (q (q (q (q (q (w 0x23741e086390fb5 0x23a40508aa90c9a 0x23c446f88ef085a 0x18e459d88e28c73) (w 0x2845f388f113a2 0x18e63d988e70772 0x2f0a3d9c9c30d65 0x29bc2d347db8a3a)) (q (w 0xeaa4e8c08508ae 0x29c42d4478b8f16 0x2cee28b8bd894e3 0x102440e877f135d) (w 0x157c2d184130f56 0x13e42678bdb11e2 0x237459783c108e2 0x239445488db0c9a))) (q (q (w 0x284309866511ce 0x1e92204c69711d2 0x102446f477f8f6a 0x2c54597440991c6) (w 0xecc4738b3b0812 0x1542204c6390d2e 0x188e3118b2f099e 0x238259dc1590ab5)) (q (w 0x19dc47384090c46 0x104a204c6390d2e 0xf04089855f0c66 0x237c554864d11ba) (w 0x239445488db17b2 0x102447786130cca 0x1a6c47884d111d2 0x272c4e441138c72)))) (q (q (q (w 0x237c55483c1135e 0x101c21088dd1786 0x23bc08988e10aa2 0x134434088e90812) (w 0x1aca089c63909aa 0x17dc28280f11466 0x237442488890782 0x2f6446f864d03a2)) (q (w 0x23bc1d9811311c6 0x134434088e90812 0x235a089c63909aa 0x19ea0e8c8d50702) (w 0x44e08984099796 0x1f0a210cad711d1 0x21422c4623950a 0x1f0e1a5839a8c73))) (q (q (w 0x1b924d7c43b0b71 0xf0422a4a33944a 0xf5e1eb84ee950b 0x1f92089c64b0225) (w 0x19341d984c70992 0x35c2264baf8226 0x2a0a5e4c4b701a6 0x12cc2c6815d0692)) (q (w 0x2ebc1dc85771792 0x44c33a862511ce 0x2f9e0fe85e297b3 0xe4c3da82ef0f8e) (w 0x150c545810b0f4a 0x2a0c1a18349027a 0x13d43d2c0051742 0xc541784be98b76))))) (q (q (q (q (w 0xd6c1ac88d503f6 0x2a0c54583850686 0x2fae47388ab1112 0xf7c5f48bed89d2) (w 0x2f242598bd9000a 0x1574221857711c2 0x19d42de864d0926 0x23a42fb81130c4a)) (q (w 0x2f664738baf0772 0xd0c1a4817902b9 0x2faa5f4c5b71506 0x44c27486250cea) (w 0x2f242598bd917d2 0x44c33a8625175e 0xd2450c886897d3 0x22ac3d28a830ace))) (q (q (w 0x17dc2db84f5000a 0x286617888d48f4b 0x141ef8bed0f49 0x23845e484b317d2) (w 0x19d42de864d0926 0x19bc51988f10c4a 0x2ebc47480a10226 0x26b233acbd911ce)) (q (w 0x2124234848703a6 0x13e428285b50b6e 0x1f9c3ef879709c2 0x10843df87c5103a) (w 0x19d425788df0782 0x124c5d783b917b2 0x16f432688dd11d2 0x2a2a33ac8e70226)))) (q (q (q (w 0x1e965ce88d50632 0x1f1c2f085f50d8a 0xf0427087990f6a 0x2cbc5e284f911be) (w 0x16f4337867511de 0x23a4089849311ce 0x18fa33ac64d11ba 0x19d408987998996)) (q (w 0xbd411282128f7f 0x3645cf821385e2 0x1efc25b800701a6 0x13823dfc1131156) (w 0x1b3c27d47c59462 0x151c09e834889f7 0x200440187a11506 0x28cc34086731392))) (q (q (w 0x23bc27c84fb11e2 0x10f421d8bc70b6a 0x124c0508629080e 0xee4470867511d2) (w 0x239c08987bf0956 0x11345b38b9e89f7 0x22ac541824902ba 0xee427d858d0966)) (q (w 0x239c08987bf0956 0x5745b3844c975f 0x2a2c1c281cd11aa 0x2a0c12488ab1112) (w 0x2f261dd845896cf 0xbd25eccb670b6d 0x2e9c0fd8213040e 0x2ce41cf86ad04c2)))))) (q (q (q (q (q (w 0x121c33189ad0506 0x239c45585b908d2 0x2d9c47488ef0bee 0x272440088030fc6) (w 0x23a4340851d11de 0x2f642748bd909f2 0x13ec5d78bcb0cf2 0x1efc25584b30772)) (q (w 0x84e33a811311ce 0x139a27dc33f1505 0x22240788085150e 0x121c5d088271092) (w 0x15dc2da85b708d2 0xbc401482ee8f7f 0x1ff44e488ef0d7e 0x13e42708791103a))) (q (q (w 0xf045ce88d50f7e 0x4427d86790d02 0x15dc314855700b6 0x12d446f83b9083a) (w 0x22ac10984af095a 0x44c24980a111ce 0x19d432688dd11d2 0x84e18c86c68143)) (q (w 0x171a27dc0cd1529 0x79415c45c783ce 0x8460f082108573 0x1aaa33ac5db0d51) (w 0x79c2e546a98bb6 0xade0f282b68b97 0x92a126c1e30499 0x78410a424b83c6)))) (q (q (q (w 0x1a9e2ed86a6842b 0x27ba15ac1e50569 0x176c35646ab8bb6 0x191e2ec86468d5b) (w 0x183a306c5d70c19 0x175c308460f8bae 0x19262ec86488c23 0x1912321c5d90c85)) (q (w 0x7944fe46458bb2 0x1efe2ed8ad88f23 0x2dca400c1e71679 0x135459f481d8bb6) (w 0x27be1c38a8a9157 0xf2a349c5d30d25 0xe9420c43cb8746 0x105e1d284168833))) (q (q (w 0x1a42302c5cf0c09 0x77415146918ba6 0x7fe0ec81fe83bb 0x1292151c3a7094d) (w 0x76c11d44a5874e 0x7660ec82008477 0x170a100c3a30791 0x77c2e043c983be)) (q (w 0x77e0ef85c4894f 0x281a2e0c317115d 0xe4452945c394a2 0x22be1848b108b8b) (w 0x2dba4fec1ef1699 0x1bdc00143a5874a 0x1be637c80028def 0xa379c6f30005))))) (q (q (q (q (w 0x1c1c00d40038dea 0x1bd639781e88037 0x7a2383c73103d1 0x1cd40f4472f8e66) (w 0x7a639b81e88e63 0xb1a12ec74704b9 0x1d4416347338e9e 0xeae3b483aa858f)) (q (w 0xfba39ac77307dd 0x1dec21c43ef8ee2 0x10e63be84388e6f 0x1cca262c78f0989) (w 0x204c26247339026 0x1c564018714898b 0x1cd2387c7e70e1d 0x1f9c39b47358fce))) (q (q (w 0x1c663da87188e6f 0x10e2390c7b50e41 0x1d9438944398f6a 0x1c6e3b2871a8e27) (w 0x972391c7650e45 0x1d94163425d8eca 0x1d1e40587b8858f 0x1d0239dc80b0e75)) (q (w 0x203437947419016 0x1c1e40687068de7 0x1cba1d5c80d0755 0x1f74001472f8ff6) (w 0x1cc63ee87308007 0x1dda384c7a90e11 0x1ea437b474f8f52 0x1d463d4876a8def)))) (q (q (q (w 0x1be23a2c75f0e89 0x78400846f98ebe 0x7be0f7801083c3 0x420f3c1e70021) (w 0x79400841e383c6 0x7b60f6801083cb 0x423afc8870021 0x23340084765918a)) (q (w 0x1dae43380108ed3 0x423b8c8cf0021 0x209400847739192 0x2600481fa8023) (w 0x7ea006c00d03f5 0xea41e4400f801e 0xf261d484a683f7 0x7ea0efc3a903bd))) (q (q (w 0x17341e441fb8b9a 0x77e2e681de8753 0x20021e4c5d50b95 0x132c40e44a78baa) (w 0x17362ed88aa8b97 0x29fa3bbc4450c8d 0x1f144e4477b8722 0x1e3e34c800e8efb)) (q (w 0x2122050c64b0141 0x18b45d285051742 0x2a123d4c46911d6 0x1ea446f47b58822) (w 0x13bc2308bc28f73 0x16dc47888ef0f72 0x1a6c34b84d50b6a 0x171c33b868109a2))))))) (q (q (q (q (q (q (w 0x2842e387990142 0x1e023ccc8e70772 0xc6446a47b98f3e 0x1f761c088d90f8b) (w 0x1f9e2b381cd10d1 0x18fa3fdc0d90cf1 0x79231fc0a10b8e 0x12da400c00d0012)) (q (w 0x274a3fdc6770ff6 0x171c5eb43e987d2 0x195a405c0a11007 0x2b1c4e4480d8902) (w 0x207631686d49027 0x7dc412c05b0495 0x173435683450686 0x34c2914867944a))) (q (q (w 0x2ea44344523800e 0xd1402d815c910f 0x203c36c834b177a 0x148c44385431436) (w 0x1634512886911e2 0x2a0c5cf85b50aba 0x124c34088e111ce 0x18fc405880d0ce6)) (q (w 0x2a0a443c0a10f32 0xd12455c8e710ce 0xe4c0e6800502ba 0xb4c11283311536) (w 0x14dc27482f105ea 0x2a0c5cf8ba10a46 0x92a455c8ab0b72 0xd24462c34504c2)))) (q (q (q (w 0x233600580d71193 0x22ac28e84b71506 0xecc050880d110e 0x18fc40586730f32) (w 0x1d3637b874c8c7f 0xbbc17880290219 0x2e7c5d085370d7e 0x19e440685b90b6a)) (q (w 0xecc05085c71796 0x12d425787990aee 0x28c4271463f8c7e 0xd7c5b047998d6e) (w 0x28431f88029017 0x200e57688f08c7f 0x2d72406ca3b08b5 0x132c33f48878992))) (q (q (w 0x233425b48ab8cf2 0x233e5e58a830cfe 0x2372503c65111b9 0x13542044a3b87ae) (w 0x289c5a344098992 0x19ec26887e494a3 0xee420484511796 0x1f9c4d54a5391ce)) (q (w 0x1f7c40786610daa 0x18fc5298a068fcf 0x26ac26387e49357 0x102647383b90812) (w 0x26ae374826d0c8d 0x102631f86510811 0x1b6c529ca1f0a89 0x29fe1a785670292))))) (q (q (q (q (w 0x2a1630085ff13a5 0x16f45bd87d50f39 0x2a1e2b38b7a8fab 0x14ec44487d5119d) (w 0x115a3eac8eb0822 0x209c3c28475010a 0x2a2c5bd81d50f46 0x15742c688691112)) (q (w 0x2dea467c4111686 0x21a43c085670f3e 0x2a2c04281cd08ae 0x11a424388271112) (w 0x237420888cf0b6a 0xe3a467cb430ca2 0x233c47546ff8dfe 0x233e204863f0142))) (q (q (w 0x1e7254ac0d3096d 0x219c56f86790b7a 0x1f545bd851d0f46 0x104447388891796) (w 0x235c2ae80a111d6 0xecc2c6886914fe 0x104431688cf0812 0x23ac31f865111ba)) (q (w 0xd741a147d58142 0x2a1c30c88690472 0x115c3c0879f0fa2 0x2dac4138475010a) (w 0x22245e58a831516 0x23743ea84110c5a 0x102431f88eb0ca2 0x273436b47d58142)))) (q (q (q (w 0x2a42467c66110cf 0x340078ad98012 0x2cf6249867a9623 0xd141a186411049) (w 0x2f2c4df858b0dd6 0x23c40508b3f9506 0x2bca3eac4090faa 0x67442487290a0a)) (q (w 0x83c5a080e70202 0x2a4443481a3010a 0x4f40ac81551112 0x209c5cf88ef1506) (w 0x155c32888dd16d6 0x12bc46f84b50926 0x2a425a3c5770aa2 0xabc0ac82ef041e))) (q (q (w 0x12d45a383191506 0x2e7c21d85510aae 0x1f4430a4b4d8aee 0x115c5f287810b7a) (w 0x2d1c29b8407095e 0x16d423a83b311ce 0x237444480851742 0x18b45b588270ca2)) (q (w 0x2d342dc8b3f11e2 0x15dc4f788d911d6 0x432050c63f0142 0x83c10486790f1e) (w 0x297417882ef0be2 0x2f2c0508319178e 0x2d342dc8a831742 0x239c4f788d9173e)))))) (q (q (q (q (q (w 0x1baa050c5770c7e 0x124c271463f86be 0x41c0848a908f1f 0x2d1e11182ee967f) (w 0x2d3609e84930aa9 0x231615788c51695 0x10243ea80a111c1 0x102625984f68143)) (q (w 0x4ea1edc3db09ed 0x19aa05cc3a10172 0x28bc55d84e705c2 0xc5c35a88d50ffa) (w 0x141442480b905ee 0x237424583c10efa 0x283c36a40b98bee 0x1a0c2df862d0cce))) (q (q (w 0x23a432680b885c3 0x1a0c24e82e111d6 0x2cd45e140b991d2 0x133c2ae80b911be) (w 0x161c47884c909ae 0x239c1dc857511c2 0x2e62d880a111da 0x26ec331838b0d69)) (q (w 0x1b6440b8815154e 0x157405c88d914fa 0x28447686830b12 0x239c1dc858711e2) (w 0x2e647485f708d2 0x1b6226bc9cd0cb9 0xc5c42447d59492 0x20c1e28458966b)))) (q (q (q (w 0x128e25183a496bb 0x23ba5b3c7b90a81 0x2eec4e440b98172 0x2dae24e85050a86) (w 0x1b545b7ca490f81 0x23ac2df862d0842 0x2f0c27783bb0c9a 0x21240a18b6b11be)) (q (w 0x133c2ae81d31112 0x23842c488690992 0x28447686830aea 0x239c1dc858711e2) (w 0x2f8c35a442191d2 0x1b6440a89bb1742 0x16ec21088d914fa 0x1a0c2c484cf0aba))) (q (q (w 0x161c47880a111da 0x23a42fb88e70772 0x2dae50f85428843 0x29ce2a18a7309c5) (w 0x2dce24e850501e2 0x2e647780b90841 0x104436a8a1f0a81 0x194447588dd0c5a)) (q (w 0x29ac22a44218c96 0x2e9e31684110daa 0xeec5d3864b11d5 0x237c1eb84ef11ba) (w 0x15745d3c421093a 0x1324267846911e2 0x23bc341857511c2 0x161c47880a111da))))) (q (q (q (q (w 0x2ea605c88e70772 0x127423a8a3b11bd 0x7542108ba7104e 0x23c434185bb1516) (w 0x28447688ef0aba 0x238426484cf1752 0x239c1dc85870aea 0x1f5439340b98172)) (q (w 0x1e6607b87988fab 0xee426a84cf165d 0x1c1251dc0b911ce 0x2374382c62d0822) (w 0x29f4325865111d6 0x17ac2774a7d91b2 0xc645cf45eb91be 0x23c424e8a7d174f))) (q (q (w 0x28ec36386c30bd6 0x13242c384cf0aba 0x15d4470858909aa 0x28447688e70772) (w 0x1dfc3e340b98172 0x10441e085e10a82 0x1f161c287c48bd7 0x239c19183271621)) (q (w 0x235c4f587dc9477 0x27ae3b1838e8fbb 0x29f632e89dd08a9 0xd740c780b7073d) (w 0x2ea60e68a8a816f 0xc3c115829b15b1 0xe741cf8151029a 0xe141ae80b711aa)))) (q (q (q (w 0x2a0c44488e71516 0x204605c8810816f 0x1ba4169822b1621 0x26fc513839d073e) (w 0x672513c8e71516 0x132c3744a2b9456 0x1f9605c87e495b3 0x16da5d7c60113a5)) (q (w 0xbdc1cd4bbb8172 0x1ae44df8283177b 0x2a9c3fe88f10cc6 0x2dcc3cb8a2f0ace) (w 0x2224078814309c6 0x21a45d088490a0a 0x2ac25ebc49d1752 0x2f5c46c89ad0612))) (q (q (w 0x121432888e90bee 0x28447685050f2a 0x1e562348ba11092 0x1ba2170c56705c1) (w 0x21a417088f1137e 0x132c4f788d9039a 0x118447484ef0926 0x1e5446f87e50ca2)) (q (w 0xee405088ed0b6a 0x151a170c0b911ce 0x194447447958f3e 0x23ac1708bba8fcb) (w 0x1972170c81111de 0x2a9c37288118c56 0x1384341879711e2 0x1df62fb83c10efa))))))))) (q (q (q (q (q (q (q (q (w 0x108634185670841 0x23c421080b710d1 0x1df4474864b14a2 0x134427c88dd0916) (w 0x11a424e88e70772 0x1a0c3168ba4816f 0x19444758a5111e2 0x16e423480b70c9a)) (q (w 0x13e405c80a111da 0x239c1dc851511be 0x2de17088ef1516 0x200a210c3010f31) (w 0x22240a18b730ace 0x1bf637e86b68efb 0x192c4dd875711d1 0x2a0c3be8a8a8f33))) (q (q (w 0x212405b8ba910d2 0x145429484d111be 0x2e447383b905c2 0x2de05088ed11de) (w 0x23aa170c7510f95 0x2b7c3cb45298b7e 0xf042df84e10c2a 0x13ba3bec49d0822)) (q (w 0x1196254855108ca 0x1ea23e5c45f0aa1 0x1ea6341864d0ca2 0x1ea447889bf16c1) (w 0x119446f87cb0996 0x16dc30e85b50916 0x239c1dc80a111da 0x272c22a44658172)))) (q (q (q (w 0x23a23d4c3c11392 0x23745b887a90c96 0x117c3d4c551080e 0x1f2e23485510d06) (w 0x16e43e58a2711e1 0x237c27c80a111da 0xee423284c70a2a 0x1ea23e5c0b911ce)) (q (w 0x1e723d4c8dd08ea 0x1a0c2df89c9155e 0x276447587e51007 0x23bc47686830f52) (w 0x23c23d4c551080e 0x187441387a91016 0x27bc46c87cb1506 0x145426384d111be))) (q (q (w 0xee4050846509f2 0x238447780b911ce 0x21451640b7816e 0x33c54844658782) (w 0x1f2e23485b88f53 0x274a3f2c6311595 0xa7a405c6350c66 0x23661d0839d04ca)) (q (w 0x2eea4d6c62d0cb9 0x239c1dc80b70a4e 0x27be24585b49397 0xee429380b90c9a) (w 0x2dc4e5861d11ce 0x28b629389ee944f 0x294630e88e70772 0x237c3f3849d0fd9))))) (q (q (q (q (w 0x2cbc27785bf0d02 0x118431688e909fa 0x29442da84690ca2 0x149c05c80a111da) (w 0x209c05b88e70772 0x23ac47089cb0c3a 0x26ac3724461944e 0x118447887e78d3e)) (q (w 0x239c1dc80b9144e 0x13f42a84461816e 0x16d4516865108be 0x149c05c861d08c2) (w 0x272c47383b9016e 0x2e634086c6816f 0x150a230c3c10bc1 0x1fb60a184fd8ace))) (q (q (w 0x19d2291c0d90a45 0x2adc3d049ab85ae 0x289e18b8b769397 0x2a2c54188d506ba) (w 0xd745414a2d870a 0x2abe01384f694a3 0x26ae37289ab0dd5 0x1292558c8e71621)) (q (w 0x10442a044a58f16 0x164c1dc478b8926 0x133c5aa4ba58b22 0x87435a49ab9356) (w 0x13ba5aac6010cc6 0x12ea5d4c3bb0926 0x2eee27a84ef01a6 0x1a4a5ebc3211561)))) (q (q (q (w 0x19da349c6b90586 0x1aca34dc69b0956 0x1a7433c46938d26 0x11c00a86f897b3) (w 0xa8c3c6845908aa 0x5627084e5018a 0x239c1dc84ad0225 0xa8e1b5800c818b)) (q (w 0x116422a80470831 0xf6e08483da8833 0x1f32256c3bb09e9 0xf44277478d8df6) (w 0x1b6450485a48f9b 0x2076341881c97c7 0x2fa60ac84250aad 0xd1a5f5c4fb026d))) (q (q (w 0x2c842d24bed86be 0x1ab43558bcc9643 0x2fbe0aa8344979b 0x1baa5f8c3d309e9) (w 0x5441a34bf38676 0x12e25fbc24917eb 0x13825fcc55701ae 0x3644664bfb8782)) (q (w 0x2ff61e084e4919b 0x192c5ffc62d11d5 0x4e40c3813a9803 0x90c1a34187873a) (w 0x18cc32e4c0386b6 0xfc45dd4c0588d6 0x101c2ab4c07875e 0x302e21485569813)))))) (q (q (q (q (q (w 0x2dc425c800b01ae 0x303e15782ee981b 0x4e409d80c901c9 0x39653a84568193) (w 0xee209cc56f0b4d 0x257a2bfc5830afe 0x18122c1c4190eea 0xc641cd42e185c2)) (q (w 0x257e50486da8eeb 0x30462b7834f0b4e 0x155c24984070ec1 0xb2415c47618aaa) (w 0x1b1a609c2f505e6 0x11c42d34c1589f2 0x128407c84e6982f 0x148428b83b881f3))) (q (q (w 0x14cc29583b89833 0x306e26a8b1e8a57 0x26c626784431361 0x154260ec6a90d8d) (w 0xba41084bf997f2 0x13d42f98029044a 0x1a8418986c48423 0x308637b873e983f)) (q (w 0x308e31e83670dd5 0x309635083630dd1 0xd0c1a380d5056d 0x30a632585c8984f) (w 0x30ae1d783fb163d 0x30b637a87410475 0xbd2617c5c90c51 0x30ce0838c31855a)))) (q (q (q (w 0x2cae36a8b2b0cb9 0x1aa261ac3130d8d 0x182405e4c3785ae 0xebc1d980b69873) (w 0x30f60f986a89877 0x1043b34c3f8c1e 0x128e24c84a28083 0x1512620c2ad1521)) (q (w 0x2fea621c5a5143a 0x2f7433c4bfb893a 0x311650d854097bb 0xd0a61ac6991869) (w 0x19fa623c2af0486 0x18b45d944b5896a 0x2d642d34bb388e2 0x112421f85509893))) (q (q (w 0x31362c08bda9897 0x313e2578c4b1831 0x1062628c2af0689 0x77c3dd874f08e2) (w 0x1e5c3c289d50bc2 0x192c47483c109c2 0x44c0628493085a 0x31647086650c26)) (q (w 0x313220cc4711359 0x165a3a7cc19189e 0x1a545ed86e706d2 0x204655388108f77) (w 0x2f3a4d6c35b0735 0xfec2da4bdb855e 0x313e117860e989b 0x2fe2629c6810d89))))) (q (q (q (q (w 0x1c1c3a44c558836 0x2ffe3268bfe98af 0x31661d7869f165d 0x276262dc63d0dcd) (w 0xee24ecc4d50996 0x6f42d347e78fce 0x2d643304c5d88fe 0xebc1e68bba98bf)) (q (w 0x318e34186d898c3 0x13da4e1c9c30b49 0xeac3b74c658926 0x319e1d785968edf) (w 0xa1614282890df5 0xe72634c3bb0bc1 0x1fe43484c6b8632 0x10f458346918ea2))) (q (q (w 0xb14260869098db 0x12cc08384f28983 0x1b6c26086d48d23 0x31be17384f48983) (w 0xad2638c2e70cf9 0x29245c84c738596 0x31d615983489723 0x1fe25ebc29b17ad)) (q (w 0x2d642d447f98ea2 0x131c25d4c778cba 0x1ece3d985a898f3 0x1fd263dc47b0bfe) (w 0xecc3234c7d9736 0x32065ac866298ff 0x138a641c47f0b36 0x2f5c4244c85893a)))) (q (q (q (w 0x321e24e84e097af 0x2fe2644c9ed0689 0x322e58a851d0aee 0x323625783cd09dd) (w 0x1b1a647c2a105dd 0x2d9c3da4c918d42 0x1a743744b678822 0x325606c84b89927)) (q (w 0x1b2a240c4811629 0x9a43734c97864e 0x23542f682ee9933 0xd6416588d70702) (w 0x8bc132860f1562 0x1b041ff83a1073a 0x3276141839a9937 0x116439a809f051d))) (q (q (w 0x202c38383bf0e92 0x236c47286890d16 0x197433182591152 0x4f42264735954e) (w 0x237c24984e9017e 0x1cd447684130226 0x236c472855f0db2 0x29b41ff83871152)) (q (w 0x30143d68a490f56 0x1ec4553841911d6 0x17d427c819f0b52 0x12bc46f441388e2) (w 0x1cd44768113018a 0x2944434856f0db2 0xd2c10b841311c2 0x192c1cd88e90c1e))))))) (q (q (q (q (q (q (w 0x106433188eb0506 0x1eb45368aa71492 0x11c42d487ab0f62 0xffc2fa84f9070e) (w 0x1692062c19f0d82 0x21a4089c56f12be 0x18b41cd834b14a2 0x193430788eb045e)) (q (w 0x2372209c19f0ca2 0x23c464d8413018a 0x1b041ff84f911c6 0x104e1ac8ab0818b) (w 0x2f2c476444d935a 0x292460086da8d83 0x21a42b785a50f5a 0xe6c0cf834b14a2))) (q (q (w 0x184411782330742 0x13e447188f10c1a 0x30ba062c0c507fe 0x97c22b864b080e) (w 0x209c14f8889010a 0x37c26242338396 0x1a0415d880b0932 0x145c42486c50d52)) (q (w 0x23945fd88df0a4a 0x13e447888a911b6 0x13a450c449991da 0x1aa42a882cf173a) (w 0x306428b841d0d8a 0x125c2c144c591ce 0x131446f83c109c2 0x17ec2fc849911c2)))) (q (q (q (w 0x236c472864b11d2 0x18b4475863309f2 0x23c42b788ed11e2 0x1344354449988e2) (w 0x7cc270c6c5098b 0x1eb424c88690466 0x198c3d58a2f14da 0x198431688eb0c56)) (q (w 0x67c2d487b1154e 0xe6c14184f9073a 0x2972119c8f108e2 0x235224cca831796) (w 0x22245e5838505de 0x149655882230a2f 0x1b1424cc6990932 0x8ce1cd88dd0466))) (q (q (w 0x72c14f81f709c1 0x1b522c1c39d0736 0x1934475862d18a6 0x15bc2d287ad1492) (w 0x13e4478858310d2 0x1982306c39d033e 0x166c3d88aa717fe 0x183414e882708fe)) (q (w 0xe6c14184f911e2 0x166a306c39d033e 0x2ac2308c47f18be 0x1844413829d0536) (w 0x1a6432688eb0c5a 0x13e4478860d0d8a 0xe740cf839b0506 0x235459f82f08c1b))))) (q (q (q (q (w 0x222454183850492 0xa7c16781cf0a6a 0x18a412f86c51562 0x192c1d6843d0b92) (w 0xe741cd85830b3e 0x12642678c3d099e 0x18ac31688eb0d8a 0x16a43d88aa70cc2)) (q (w 0x183446e823308e2 0xe6c1ce8283033e 0x31427c88e311e2 0x292462986d88467) (w 0x160e16b86c48933 0x1eb22cfc6a90d89 0x21a42b785a50932 0xd2c478819f14a2))) (q (q (w 0x23a42fc880a8933 0x1b64325868b0d12 0x2a9c52488eb0cc6 0x18443d887ad0c5a) (w 0x21a42b781bd0b4a 0x2a0c413835d08fe 0x9945588217053a 0x23b424c83a10506)) (q (w 0x23c445488db11ca 0x12662c1834b09f2 0x21a4306c56f17c5 0x1cd61a5819f14a2) (w 0x257e2b781bd17c5 0x1cd41d082650a49 0x160c24c86c50d02 0x13e447188f10466)))) (q (q (q (w 0x16a2062cba7018a 0x23a423885f71902 0x13e4326864b11ba 0xd544e94233833e) (w 0x11ec300868d0933 0x197c36a86db08ee 0x1eb45538a490cc2 0x15bc15d85a50f62)) (q (w 0x72c14d88691562 0x23943088827053a 0x67c14188a911b6 0x18b411988ea88ef) (w 0xe6c1ce828308ee 0x149647784f911c6 0x160e2b78a5110d1 0x198c3f48a130b46))) (q (q (w 0x237447484710bee 0xa0c27c864d0c96 0x281c4744a198742 0x19842fb8471173b) (w 0x1b6c40b8aa70cbe 0x18b452888690ade 0xe841418a1911d6 0x77c2f04a198696)) (q (w 0x202c37d83bf0f7a 0x237447486b9043a 0x8cc326864b0cb2 0x13e445488db11ca) (w 0x77e31688eb0c6a 0x26cc52489bb0db6 0x16943d587ad0f5e 0x1a0c347868d0ade)))))) (q (q (q (q (q (w 0x67c528873510d2 0x238c292834b1432 0x1b62119c8ef09f2 0x202c3ad856906ae) (w 0x1adc5aa83050e62 0x1ebc5538a491376 0x166c1c187b10f5a 0x209c424888908fe)) (q (w 0x23940b181cb0392 0x18d41c388a911b6 0x14960cf868318f6 0x19a424d82dd03b9) (w 0x1ef43a583a90cce 0xb7640586fb0dea 0x1adc1a9834f0c02 0x26ec36c86b31392))) (q (q (w 0x1eb43d78abb1492 0x21a42b785a50f56 0x23943418c7b0a4a 0x18b40cf88a911b6) (w 0x88c14f43a98c6a 0x7f42de85e28937 0x2f2c28b85258cf2 0x2ac414d88268ad3)) (q (w 0x2354424830f13ca 0x22241158385145a 0x28661cf84f90e97 0x13e450c87990f5d) (w 0x11c4503479985ee 0x18b43d88aa70cc2 0x1d2c50cc9fb11d2 0xbdc27c879911d6)))) (q (q (q (w 0x16923ccc39f0506 0x201c516ca1317be 0x2d5617b84f90d72 0x6f40dc8bd7104d) (w 0x192c4758a190b4a 0x15bc5aa85f711d2 0xa0c115879910d2 0x1e6617b84f9073e)) (q (w 0x2ac41c0831511a9 0xb441ae836f11ae 0x2f5e34186fc91af 0x20625aac56f16a9) (w 0x23ac31686db145a 0x2d542fb88e90c96 0xd2c46b88690ade 0x185a3ccc4f90f32))) (q (q (w 0xd0c47581fb0472 0x1bd45e5864b0e8e 0x1a3412788ed03be 0x2ac430086830d1e) (w 0xc3c18a86b90d6e 0x23a44d98aad1376 0x27143d587af11aa 0x2a0c23f859b070a)) (q (w 0x23940e588271112 0x67c17b84f91152 0x1e6409888490726 0x185c207823a83bf) (w 0x1db40fd879d081f 0x1bd437d87470e82 0x1b6c4758355069e 0x1a34474880b0c96))))) (q (q (q (q (w 0x18042ff86830d1e 0x26ec35c86b70bee 0x1eb43d78aad1492 0x21a42b785a50f56) (w 0x23943cc819f03be 0xbdc27c88a911b6 0x1b6c32c86b883bf 0xd5c2b686da8e8f)) (q (w 0x1bec405875b0eda 0x1a3c346824f0e62 0x1adc55886010bfe 0x26ec18783150d72) (w 0x1eb43d788d51492 0x22242cd8383070a 0x23940b181cb104e 0xbdc1c388a911b6))) (q (q (w 0x77c1194731833e 0x238c47880c511de 0x1a3c346880a818b 0x1de220807683bf) (w 0xd3c30085ff05b9 0x1acc4e4835506a6 0x1b6440e86d50d6e 0x29243d58abb0d06)) (q (w 0x8ce3d789bb0f5a 0xb7634183a90da9 0x1d6e300830b0d71 0x1cdc325840f11d5) (w 0x2352207c28f00ce 0x1cde1c281ad166a 0x23bc341851711d9 0x2ac411782230d9a)))) (q (q (q (w 0xe841328a8306b2 0x198a3ccc681073a 0x1b6223dc47b0bfe 0xd2c3d68a490f32) (w 0xd645414799873a 0x11fc413829d1562 0xe8413287990b46 0x1b1c4774799873a)) (q (w 0x198c36c86b10d02 0x1ec43d68aa71492 0x69c413847f0b4e 0xd745588869053a) (w 0xa0c4448a8306b2 0x1e641a583a104ca 0x23aa3ccc39d0b06 0x18b423888d7975a))) (q (q (w 0x17d4516c65f0cc6 0x16943d88aa70d96 0x1ea259ac283033e 0xd1417880290492) (w 0x2f2c28b88eb0686 0xb7423b88ed0c5a 0xe1446a8b3511de 0x1eb452488891506)) (q (w 0x1e641cd819f0b4a 0x1ea647888e3018a 0x17fc104856911d1 0x235410b81df0a2e) (w 0x22245418385089a 0x1a0445488db11ca 0x2cd60a485428ad3 0x23bc16e856911d9)))))))) (q (q (q (q (q (q (q (w 0x1cd436d86810d8e 0x29243d4834b072a 0x16943d587ad1366 0x238c0628799033e) (w 0x2a9c51642dd91e2 0x194454d45698f62 0x237c17882ef0212 0x21245588501054a)) (q (w 0x237441381cf0536 0x15a42d3847108fe 0x235436585f5045e 0x67c4448a83070a) (w 0xd4c36c45698506 0x1804358880b0e6b 0x2a9c52486630cc2 0x11fc2d387b10f5a))) (q (q (w 0x2ddc0e78869104e 0x141c28685111092 0xe6c141856911de 0x67c45488db11ca) (w 0x2e605c86d88a0f 0xa8432685290cd1 0x8a428b82ef11da 0x30e4365868111d2)) (q (w 0xe1422688d516ca 0x11c446e88891506 0x206455d8a130b4e 0xd2c0cf80b9101e) (w 0x1b6a05cc507072a 0x1eb452486d903be 0x11fc22685a7042e 0x21240e788271506)))) (q (q (q (w 0x2e4477850d0a22 0xb74283834b072a 0x67c45488db11ca 0x23c447180c50f32) (w 0x14441d484768173 0xa7c11786cb11de 0xd1c5e5825f11da 0x2a0c1cd8155068a)) (q (w 0x72c0e48a511092 0x157c2b788e110d2 0x238c47887990172 0x77c30840b9818a) (w 0x1d6c23d86b7104e 0x212455389bb0536 0xc5c3d887af1562 0x1cdc46a85a5061e))) (q (q (w 0x22a446d88e5070a 0x316115828305ee 0x23a43258a1911d5 0x1ebc4dd86b90bee) (w 0x23bc062888885bb 0x28ea062c39f174e 0x1d1a1d4c7dd06b6 0x1ebc16e8a491376)) (q (w 0x1cdc444444d8f5a 0xea4477844d0b4a 0x31617b80c50696 0x1e9447782dd0e95) (w 0x160c434839f0506 0x31617b80c50ade 0x21241d4c317173d 0x3145d388ef0a22))))) (q (q (q (q (w 0x1d040fd840e818b 0x23a43de876d0e92 0x1a3437d87070dea 0x19642fb85ff0cb6) (w 0xd4c35c86b7043e 0x26ec12b834f0466 0x1ebc16e8869155a 0x113439887ab0f62)) (q (w 0x22a446d88e50b4a 0x67c17b838711e2 0x2e40628ba711de 0x23ba0fdc8f111c6) (w 0x1cc416ec8890f8a 0x3140fd856f10d2 0x31647888e30172 0x2124062851105b9))) (q (q (w 0x2e647180b90752 0x31601480d303c1 0x13d20fdc245068d 0xc2448542dd8a3e) (w 0x11361238348881f 0x13d223bca6d08b1 0x78a23dca6d1792 0x1804405450780b6)) (q (w 0x18cc330450d8bfe 0x16342c483b88a2f 0x3c0068a388a53 0x5541a345699206) (w 0x19662b080be8b07 0x19da2b4c0090ad1 0x2c0232dc4d1098e 0x131c54a4731899e)))) (q (q (q (w 0x1d065178ac28e6f 0x1d1e1e0880d17f5 0x115a3a5c2ab0685 0x1fe4349479994de) (w 0x29b43da80148d27 0x240c2b44015945e 0x1ae44e785e48ad3 0x1ea64dd89c88f4b)) (q (w 0x12d651c89ed0969 0x1ef615586990cf1 0x1f161ad83590ad1 0x1f761a380d50685) (w 0x15a23fcc4751051 0xf2406c321064a 0x219201ec1330462 0x8c2334133837a))) (q (q (w 0x15524e7c3d91626 0x2b3c3b04a199486 0x299c57847618fa2 0x306c3614a2d88fe) (w 0x2c7c61f8b2e9477 0x29be55f865c94cf 0x19a254ac7ef0ccd 0x2b443334ac38fde)) (q (w 0x133c2aa4ad19392 0xb2c1bc4b018772 0xbac1a44b1384ca 0x2e9e63c84f496ab) (w 0xad25e4c0d103c9 0x2f7e33f8677059e 0x19fa5f1c4af0cfd 0x2ffe2578677059e)))))) (q (q (q (q (q (w 0x13dc37483d31485 0x19b433484930d02 0xad433f4c018b7e 0x7a260dc4af17fe) (w 0x27345784c2f850e 0x2c6c1f98b00987b 0x2c0261fc4f709e6 0x8341794b019636)) (q (w 0xd241ac82b698a7 0xc3c15c4c5f868e 0xee263cc2f505e6 0x11242cb4c7b87a2) (w 0xcec64dc6e90dce 0x219c32f4c9f8cf2 0x1b2c36385f50d02 0x328e550898e9943))) (q (q (w 0x8061d1876f0401 0x13d2615cc2b14cd 0xcb2652c3ff07ea 0x1b1c5b282d10726) (w 0x30de3708c36994f 0x2ad630d8ab50cd9 0x13dc279802715ed 0x155c224862895ef)) (q (w 0x14e42794ca9883a 0x32b634a86769957 0x2cec25c84c90aad 0x32c62ae8556995f) (w 0x1b5a659c2690c8d 0x2b6450c4ac7958e 0x207250cc3af0afa 0x7f458b46f18de2)))) (q (q (q (w 0x2c5e31686d695b3 0x120c24084d50d8d 0x18c0328aca8903 0x51406d81709597) (w 0x32de34a8b7e996b 0xb2c31483390569 0x18ec37286e7087a 0x152419c86289973)) (q (w 0x2b6a65dc6e50dce 0xcec2ab4adb8dc6 0x187c3108adb0dd2 0x1fec36287911976) (w 0x32e41dc8c1907fe 0x1a5433c867701b2 0x147c1964adb8cb6 0x32ec1af87fb0f76))) (q (q (w 0x176465182b50dce 0x196c56d81f903ea 0x19dc06c8cb90d5e 0x1b9a15ac6950cf2) (w 0x175c400863d06ce 0x2d9436187910592 0x19dc06c82b50d8e 0x116215ac6950cf2)) (q (w 0x11c4417432d8782 0x1fee23a86628f23 0x16a256dc47118ed 0x20b23ccc4710f32) (w 0x31de498888f0362 0x32e620e85770aad 0x2efa65dc2430c51 0x227c44988990782))))) (q (q (q (q (w 0x5ec2ce4bbf912a 0x115a65ec5b50b76 0xfec3644cbf88e2 0x2e1c2a246c987f2) (w 0x28544924b878ac2 0x2134479890f1232 0x330e1bf81609983 0x331611d86f70e85)) (q (w 0x8ec03587090e85 0x243b440438086 0x18fa035c98d001a 0x1d0e31587098aba) (w 0x331e14a82910011 0x332614a82911001 0x28fa665c2610499 0x170447f880d03a6))) (q (q (w 0x170618b83850706 0x22ca406c89d001d 0x28fe48e800d0012 0x227400680090ebd) (w 0x15a41c2880d901a 0xc941908317199b 0x285e50b888a999f 0xc5c0e84cd18b82)) (q (w 0xa04329821483a3 0x15143dc845699a7 0x2484208847519ab 0x33440e84cd78c9e) (w 0xe7c2d0831706b6 0x2fa0e8cccf03a6 0x327c4534ccf89fe 0x10642e584af0956)))) (q (q (q (w 0x1ec444a8aa709e6 0x11c42d585a709fe 0x327e45285f71132 0x1bac2e5864116e1) (w 0x15bc44b88a70dd2 0xadc64f855d0ac2 0xd0c4508893113e 0x195432984a70fba)) (q (w 0x219441183470c9e 0x2dc264fc23d1132 0x172c3208cd18caa 0x243437486eb1846) (w 0x15742b0856f11fa 0x1eaa66cc23d0686 0x16ac2d38a4508f6 0x21466c84711216))) (q (q (w 0x195432988f9120a 0x17044358829070a 0x7240988c9f070a 0xe7c0cf812b039e) (w 0xc5c17b8ccd06b6 0x74419283290642 0x7461ad8ab08263 0x23ca098c1310751)) (q (w 0x28fa1d4c3850706 0xea450b447b801e 0x4c618b81310753 0x331c006800f0ebd) (w 0xa442b48385113a 0x4c41928321062e 0x159c375890c8263 0x4c45cf43218aba))))))) (q (q (q (q (q (q (w 0x9140f14131862e 0x279c1bf8a568ad3 0x152c26484ba8b83 0x28fe4ee845693cf) (w 0x11d42088a4595fa 0x1b9c26a867494af 0x10445298af0993f 0x336656986b494a7)) (q (w 0xabc4518a93159a 0x1ad266dc8a50542 0x19e44514cdd958e 0xd2c66e8681159a) (w 0x229c3168cdb0686 0x337e45285f71142 0x22c5cb84751045 0x15444a875f0782))) (q (q (w 0x9a44f3828115ee 0x224c37386e90c56 0x1a0466c4ce1913e 0x228c5498ce119c7) (w 0xa8415782e705ca 0xd9c1a187dd068e 0x129c44f85f719be 0x8f432786550ca6)) (q (w 0xbdc44688a5101a 0xc7c1888a8b146a 0x338609885c10636 0xa8417a81051259) (w 0x178433481fd0782 0x22da672c5bf0bc6 0x8f412280d70012 0x2da41578343068a)))) (q (q (q (w 0x58449c8ce51276 0x339649a864f094e 0x24673c00f116d 0x33a649a823d048a) (w 0x1ff44d98abb19c9 0x24da672c5f70d6a 0x33966728ceb8ca6 0xc6c18f893d05ee)) (q (w 0x28d44878a8b0622 0x4c4670837f0b82 0x33be3298a8a99db 0x24b423a83c1172d) (w 0x22c01389e9105a 0x22dc31586410b7e 0x193c02a86e71272 0x17dc64c82811986))) (q (q (w 0x33b43408cef126e 0xabc17288011276 0x24d41a187dd068e 0xc6c674831f127a) (w 0x243c54585c10622 0x4c451a8ce106fe 0x240068ce69987 0xd9c6614ce7926a)) (q (w 0xdfc6738a35121e 0x1704188831b19c2 0x1a0c6724cc38262 0xbdc1a182af1276) (w 0x243c674831f127a 0xc4418d8a8b146a 0x4c4661893f0b82 0x337218dcce106fe))))) (q (q (q (q (w 0x1aaa672c62d0bee 0x24e2676c6791156 0x2dfc49d4cf18c9e 0x24dc67286810d06) (w 0x193c32984a71272 0x330c49f831b0696 0x33841bf890f127a 0x28d454585c1063e)) (q (w 0x294a098c13105ee 0x272c2a2431b8abe 0x270c35b431f8cd2 0x330e1a989d29387) (w 0x2c8e16482d11645 0x338649b83c11259 0x308a679c2d10685 0x308e1b3863d193e))) (q (q (w 0x333a64fc9b30bc5 0xd9c6134ccf893a 0x2ba6574867499eb 0x1b9c67bc4490c8d) (w 0x27fe4ff8cf98dd2 0x248267dc68319c9 0x192c1e44cfd8c9e 0x193c4834cff8be6)) (q (w 0x33ce1648cf29a03 0xa02681c65511f1 0x1a9a682c22b044a 0x15844414ae995d2) (w 0x31243314d078abe 0xf6e1ed8af69893 0x34262cd87910b51 0x342e42681b910d9)))) (q (q (q (w 0x2be2686c4a70cf1 0x11cc5384d0f8caa 0x344623f89c494e3 0x148401e4d138386) (w 0x277a01ec4f5005e 0x194c68749df891e 0x21b268ac0d71a1f 0x30ba68bc9190ac2)) (q (w 0x17fc57e8c2f8ea2 0x2aec55a475b8eb6 0x1fc43364ab5955a 0x155420384930c36) (w 0x1eac2d3855d0aae 0x29f23f8c5bf156a 0x82c17a4a7d8c5a 0xc8c1938008956b))) (q (q (w 0x346e15b83449a33 0xeb41d984bb1955 0x346e5628d1a9957 0x347618a830f0019) (w 0x33b410786250b8d 0x347e1578b410686 0x341c43a856f12f1 0x2104341883c9a0f)) (q (w 0x348e34189749a43 0x2c7624984f91639 0x34963d08ab70cd5 0x23bc476856717ad) (w 0x1672693c86911e2 0x29ca694c5b71686 0x3212695c567093a 0x16fc48249c19382)))))) (q (q (w 0x116453683ee9a5b 0xfbe23780350bfa 0x198a0e8c35903a1 0x29b43f4845907ca) (w 0xd4058870d0e22 0x19442e3446f88ea 0xe722fec64d0cfe 0x9d4679470d86b2)) (q (w 0x34c61ac839d1a5f 0x1ba4373824719ed 0x34ce1698cf319ef 0x293e1ce8a4f0741) (w 0x69ac84b0262 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,4605259070036403376382635194481843891018940450),(13,125730867955240634914242567),(14,515043509127709532471063355532),(30,5050852365374812762992500056113287),(32,16617053857906804222867419894030376966),(33,2804166332174380957709),(43,783720353071489158),(53,8929034874177625145458),(59,914325292021031050),(80,133605763907758),(91,123708749971630),(92,138553499066542),(94,1121523865061089449),(95,29319845736440270149648410),(98,116009685147786),(100,534854176828936409132123234440),(101,121508115734677),(114,1292577078822649870),(124,12618090908207934595091),(137,37782916796574629366071325),(152,1515673),(153,702614870398582801),(156,12987070831176628568093),(167,707150362641645626),(175,119859250954395),(176,12885540928),(190,4340945744509329376183600873127950),(195,66801121396443998319747208),(202,130307229155533),(215,1008885485730537503),(232,869298644482113704),(236,1324114368224616454),(238,11289668611578937106450),(239,2535600817311067929355453626384418),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,14905419600110310195234),(245,92918531571846),(246,95117554827398),(247,99515601338502),(253,846779546028163211),(255,1324087979945549830),(256,247614002861602096447494873094),(264,574474002033400409435051335854),(265,1121530462130938039),(266,1035927981128999046),(281,58654720914826119164822621346211315741),(285,1342104577746755594),(293,1053937981860438154),(294,1053944578930204810),(302,130870204740245898366631948),(322,15089887047994768236578),(337,68915893012521213693763723),(346,9335174031210683580598),(347,1089971177462849682),(348,1089973376486105234),(355,130870499888155476302905364),(366,1013428126947156118),(368,2434149150677748508063339809095720),(381,1116976274834137143),(382,3547451),(397,37782879903088132489707546),(399,287236849347498364010905354266),(400,71333560152741101678542877),(405,8744783635362923315400),(406,12322888959833724805134),(466,2028466290842674116885172300431366),(468,1523894),(469,14499591248083033849922),(484,16242262243),(485,12027736550504451858438),(491,1040450275608510671),(493,64987511364639414771900551),(494,977398780709625990),(500,16617155289764583561958767352223170594),(503,2454426604289227855520991960768526),(516,1094492920239800467),(519,9150404751430072582169),(521,7121294495597475496104),(523,12175256455500821782538),(524,13577366647034503503951),(528,36574286084332234618626073),(540,129661279064764051601571852),(550,1058448728716075162),(560,13208337187768711700559),(562,2089306092920087586909012038434833),(567,23878978378214063772672014),(571,1860030631871299598),(573,8412553066109837049914),(576,75264044999739703901675704),(577,1026944424327389391),(586,1049465172316979367),(588,170157800514327138535910292746713447022621),(589,797232803100287120),(591,75264118800224048238756007),(593,2332724719933924086383570313297926),(594,2312442308819152052944432278290450),(595,1859759),(598,118761685434439),(602,601707171482019217629267410998),(608,517249969341432039186687935647780430217282),(610,1135041812513890484),(619,209464213700688),(624,76171514204269013099806900),(637,116560246309013),(638,12765709898993713258522),(643,94018647244934),(646,2535600814893068716180202670424098),(651,1657393387718418480),(652,1026940026482163865),(657,1035943925054292115),(658,108207863961089858591326311),(660,1026944424931295389),(661,1121521666105114777),(692,842269349062525062),(703,1026942225773822109),(705,986391685037899933),(716,1135030266232520860),(717,1585320401054203921),(719,76171514204269012764262580),(725,299612622925999833074477826065),(736,1573046),(737,7121285487298574753916),(738,69823878667341090608521391),(739,15705358563),(740,16242229475),(741,136355885244595),(742,136355885326525),(757,2170475350252355925755882562535503),(766,133604757332146),(770,13282196222757367775272),(774,37783211944479808718897181),(775,128108541313192),(776,3984933617466851196945),(782,123706736386193),(785,2941263),(796,12322785372643577290769),(799,1139540462862344379),(801,138554371817676),(802,138554371817644),(803,130307833036972),(804,138554371571884),(812,29319808829438021958082586),(813,133605831155925),(826,1117027414004367540),(840,1094493471136735379),(841,511805285337479959051515661745160391819330),(845,1139544311555875029),(851,1135043461982863540),(852,1135041812513849524),(853,1135043461982617785),(854,1135043461982617780),(864,12013912178),(868,1121530461661241528),(887,14351864145614343323654),(888,309521584107551009145126322232),(889,14499438098204019736582),(890,14315123789751604543522),(891,14942159955973048975366),(892,15089733908562725388294),(893,15089887040847405711394),(894,37783396497491139636985912),(895,13613989893362535497760),(896,1932097572630560800),(897,14020088509751603503133),(898,37782879880570134554337340),(899,14499591230488700059682),(900,1139540461050355805),(902,869297544769216672),(903,3481873),(904,3514641),(905,3547409),(906,3449113),(908,3514649),(909,3547417),(912,3514653),(913,3547421),(914,3023135),(918,3547423),(919,14647165183078376472610),(920,8412728729038447386824),(921,126034796609696959604080660),(922,14020088509750529400861),(923,981904030141407383),(924,1860035030454681622),(925,3186983),(928,1544801199621603384),(929,1139516821147066461),(930,3350827),(931,284757342233196325944452268046),(933,1094478076094881962),(934,11326598117525976858630),(935,76473745663674071132086487),(936,14942313105852063088706),(937,3547447),(939,1693419987257720888),(941,18883777947026448914560463122817510076636925864499931043274769),(943,80273610948638),(944,1032518465439651539981880352866),(945,3547457),(946,1035908187906162790),(947,2028448957264014187361744988487686),(948,1089951383434608754),(949,702641815480746012),(950,15052993570294320398402),(951,12064621030353373036610),(952,1116972981198831736),(953,1053922586415644778),(954,1121502422705299632),(955,130307833077932),(957,8412584596255769239727),(958,284758853980834210783664201807),(959,3514715),(962,3481935),(963,3514703),(965,12766097217358431739983),(966,13318999609771288756258),(967,1540347076943732758),(968,927820694585745424),(970,1878051077896093722),(972,3579064710502537232398),(974,1630371791766306890),(975,3416411),(978,36573843430029008950460454),(980,1896081971361931352),(985,36574286156395326617550880),(986,100949254004974105169363023),(988,2842959),(989,5132066197314388150353245138157755),(990,1121529913046163637),(991,1117027414004408500),(993,106115221553213),(994,7121294495598012334134),(997,123709823385681),(998,1040450275608510665),(999,3984978649066823352362),(1000,3416427),(1002,1292601820317450300),(1005,75264118786712700272099528),(1006,103366643761299),(1010,18112901908005026548790976257208696838),(1011,76473745623141674552754376),(1014,12765709898993713274909),(1015,3039591),(1016,36390740160449585979765333040937910304),(1020,819734302455095350),(1021,1657381842778980369),(1024,8412526043962317013138),(1025,37783396492995787353686090),(1029,2535571101611267883558907536539682),(1030,98967590600734),(1032,233662126555216),(1033,1715937986267111512),(1038,14020088512500852416604),(1042,1053937981860438171),(1059,684627416971264024),(1075,1661896989761962044),(1091,133605831188693),(1109,133605831123122),(1111,7084297404314104045593),(1113,837749804301860922),(1115,864771402066083904),(1116,927821796849270862),(1117,963869287847886934),(1119,981864992377716826),(1120,1008886590141939808),(1121,125903880405126),(1122,73450877460088965743984778),(1124,8633918497494601515146),(1126,1053958323832209555),(1127,4612208495363159982128),(1129,1135006073687965820),(1131,11677810766),(1132,7121271970452110311568),(1199,37783211944479808718872593),(1236,1094495120471548102),(1237,9335169527061367455961),(1238,869297544769175725),(1239,1013430876196397216),(1240,125359158403281),(1241,3383655),(1242,1117019166458323040),(1243,16643981377),(1244,2941215),(1245,3449209),(1246,3088753),(1247,16980091054),(1248,284755528881373903497283764246),(1249,36574286124867380446691360),(1250,36573806509514864780902425),(1251,36574286124865180886564896),(1252,1693419988130259032),(1253,3039579),(1254,3121521),(1255,7933045821979957477511),(1256,240188175867049786649616834577),(1257,2028448957264014187371642338213922),(1258,3481959),(1259,69519986937908557633470598),(1260,1103511116020621519),(1261,1026940026280878283),(1262,3023183),(1263,39216850819708287173795475851165433996),(1264,3023121),(1265,828762948495417479),(1266,1585320401054146577),(1267,1089992620019769490),(1268,8412683683694915035271),(1269,15975173134797358104608),(1270,1094477525801844870),(1271,68010194893606106181468304),(1272,118211527385238),(1273,1661885444017373254),(1274,197369585795152),(1275,37783396456964789767815206),(1276,4464598511777978187824),(1277,37783396456964790304571440),(1278,69520355895311878990446726),(1279,1139544861848338603),(1280,8154325639884241059904),(1281,8412728728488691105946),(1282,851266649557827642),(1283,15503573070),(1284,3121505),(1285,1715924790516776992),(1286,963850593868234838),(1287,3121523),(1288,851266649557827614),(1289,3514721),(1290,1121520015226888345),(1291,12483739678),(1292,9335079442422892560538),(1293,3383643),(1294,2892123),(1295,3121499),(1296,1134987379708313724),(1297,76169447916704787734986908),(1298,1139536065151606984),(1299,869298094457725081),(1300,3449175),(1301,12654610566797003505678),(1302,309517352166102489903113961489),(1303,3383639),(1304,3088727),(1305,9335151509363786260680),(1306,1572923),(1307,1292580927314640918),(1308,819735405792378934),(1309,76171514204269013838307544),(1310,26599578125322072902254606),(1311,1661872248267030542),(1312,1139516820342284448),(1313,1139536064883155144),(1314,37782879826520341418999822),(1315,2892119),(1316,3416445),(1317,9187573042176412975271),(1318,7896075762191498395706),(1319,7121271974849619116086),(1320,106115557081245),(1321,37782879880570134352855066),(1322,1135013221050491004),(1323,37782879876059935574990862),(1324,16980418748),(1325,1139547611231617208),(1326,869297544769192109),(1327,133606032556210),(1328,1139516821147631770),(1329,8264983612170240573536),(1330,824241204979908742),(1331,623997044361362754163825082568),(1332,1139547611231699122),(1333,3121487),(1334,3383631),(1335,203966655561808),(1336,29319698108434585984573454),(1337,27808651554922487624187926),(1338,2744607),(1339,1292577078822617102),(1340,31435871735624143372337174),(1341,851281496925184166),(1342,37782879934607282567462982),(1343,4612172457219889520669),(1344,539802914745270831757384581259),(1345,1523886),(1346,2454431559676346936835317847916578),(1347,104576695564619044209549341),(1348,529900599740840194487313678350),(1349,1573038),(1350,1612355193964904486),(1351,74961886678707371543674910),(1352,95667310641286),(1353,1089999759597133854),(1354,1616856045618741330),(1355,8265123215508995563547),(1356,16309330130),(1357,1035923583082487942),(1358,846779546565255338),(1359,869297544702107818),(1360,16711983288),(1361,842274297670189203),(1362,842274297670213779),(1363,3481969),(1364,1117010367009792089),(1365,9298167939323382202461),(1366,3383659),(1367,968389378673074311),(1368,98967724851368),(1369,1116994424628682904),(1370,824256600088952967),(1371,3449203),(1372,67707926414585169974591632),(1373,3383667),(1374,8634062630277010899082),(1375,3039601),(1376,37783212025546802511446066),(1377,1616856045618741298),(1378,102816753819802),(1379,1697925786780926012),(1380,3122240455364105195389349438561857214248787978),(1381,16616688715103144019930474951534026758),(1382,1135043453391888414),(1383,3416435),(1384,36574286205938221724663890),(1385,1697920838911410226),(1386,1860050425496748082),(1387,1612355193965133894),(1388,100615380688935),(1389,3984965147614729855008),(1390,139102986403957),(1391,3481963),(1392,76473708765686722736128212),(1393,139100838338669),(1394,1103514963975757970),(1395,5679292583396151345286578035630095),(1396,9150688575525389566132),(1397,2028463814962558657141726528421898),(1398,1139544860908855483),(1399,7416487435123968778406),(1400,1711436585058926652),(1401,1896063827473743894),(1402,9150449786876590481433),(1403,8486470663288824971407),(1404,8486470663288824971398),(1405,1094495120404332698),(1406,1657393389530382384),(1407,3449191),(1408,8412701705241055789210),(1409,1013430327111753936),(1410,118211594215559),(1411,1026942225639637192),(1412,8302021240798798495905),(1413,972895728220422279),(1414,1026944424662982860),(1415,1053954476615262346),(1416,1026919682765324456),(1417,9298023808193931911324),(1418,1121521666642092236),(1419,1711436585663029308),(1420,9150449853405299318936),(1421,120410617782426),(1422,65592010785092072462811186),(1423,76171514204269013838266580),(1424,29319845722928921511723030),(1425,7084382989751668965434),(1426,13872496542762007986201),(1427,6973661989615506342030),(1428,9002983991055238496320),(1429,940945660219744949761001357392),(1430,7084382990303103352984),(1431,9187577553475574890696),(1432,1121515066820534441),(1433,972895731106586831),(1434,12765561280206010277917),(1435,106115020226720),(1436,869294245563072656),(1437,986403780672577675),(1438,134156727500883),(1439,968374536876777610),(1440,1094477526070509718),(1441,123709555318944),(1442,9150598488137598763160),(1443,828762948696940713),(1444,8412728728488221696160),(1445,1094477526070542490),(1446,120960976576539),(1447,869297544030929050),(1448,106115221528736),(1449,123709823721632),(1450,6899906535768877908119),(1451,14020088505352415838237),(1452,3023201),(1453,869295345343209638),(1454,12322888955985366491143),(1455,1094498968963555482),(1456,1139544861244612796),(1457,1121530462063894697),(1458,136905573990569),(1459,264950301641537240492568870991),(1460,1094498968359362743),(1461,1715922041670615066),(1462,693282995252667918627511648273),(1463,3121511),(1464,8634067138824709456076),(1465,299616249518986732073845473305),(1466,29319698144468883111936022),(1467,869298094524833945),(1468,1026944424662892697),(1469,104576031414278396255133725),(1470,134702725243050),(1471,1099011914909311159),(1472,1657384043413250121),(1473,1589814654229102662),(1474,29319698112943136233275424),(1475,29319808793404826892607514),(1476,1657384043480358991),(1477,8966176068551893532811),(1478,12987052816778924392473),(1479,1035925232752582790),(1480,1878135743177392220),(1481,123709823844433),(1482,4464575990481306566712),(1483,3984965150913935835206),(1484,950360688727310483),(1485,3514711),(1486,11677777998),(1487,1491118),(1488,123706736386201),(1489,207265190445136),(1490,1139536064882999453),(1491,73148055835491134084399250),(1492,118761684885575),(1493,118761685926023),(1494,15772008526),(1495,20106703336868634106581953105015177250),(1496,29319845722928921377816598),(1497,37782879934616629288829007),(1498,12886393006),(1499,106114684551225),(1500,1013416031648415897),(1501,8929206035155875692742),(1502,106115489988665),(1503,569520125813307610138914930718),(1504,1121529913046130869),(1505,8486475169637500305608),(1506,75264635318071910108684488),(1507,1121520017039089872),(1508,98416425255046),(1509,16308920494),(1510,623996742240588306150480822446),(1511,8486331036855090659496),(1512,4612208495364770857040),(1513,1585355586030731344),(1514,1103484725191131290),(1515,37783396492987540009615416),(1516,1139544311555596466),(1517,73450729886136926427529384),(1518,75264598406563314047271062),(1519,8966135548799832473746),(1520,95667176087633),(1521,1094498968963571890),(1522,76171477315282266889027794),(1523,1612380482799722594),(1524,1058466873409495179),(1525,534854176828931903333271257224),(1526,1139516821147566234),(1527,986391685037965469),(1528,972895730502123655),(1529,9335115471767922434203),(1530,846779545692643467),(1531,1058449279075721355),(1532,8929215044004330766538),(1533,103367400792108542938767439),(1534,12618036865563303206934),(1535,1094498968963571893),(1536,4125982265370929530853476849990690563553026098),(1537,1058452027854921882),(1538,1657393389329047629),(1539,8929206035155875668169),(1540,120960977158219),(1541,70730278001249820706291850),(1542,599233709292125307270466224332),(1543,1094477526137757862),(1544,37782916796570231252451357),(1545,8929061901822569136274),(1546,136905573728345),(1547,1585320401323024416),(1548,1121521666105204940),(1549,73450582456316567458594962),(1550,76171514204260216671240372),(1551,1139547610493149365),(1552,10883876259756947619846),(1553,76473708765686170228523181),(1554,1139547609687875765),(1555,8929070911221921120426),(1556,16242270435),(1557,623997044361362754163825082577),(1558,247605539200120032794440384522),(1559,16617053857906804222948496783427518481),(1560,842273746773524627),(1561,968376736504135827),(1562,1121529912375042229),(1563,1103514964445528253),(1564,1121523315305275561),(1565,15101239470),(1566,1661896989157851196),(1567,8412701704141543784598),(1568,6899906540717149864070),(1569,29319845736440269612777498),(1570,1860037229746470986),(1571,8966176069101918019757),(1572,3837359667078345654304),(1573,130306826453197),(1574,1049462423001170121),(1575,128108541313201),(1576,1094478076094898330),(1577,1040432681274695830),(1578,73148129640483477639520461),(1579,11252964273515818975266),(1580,9335174024063388156117),(1581,1139544861915447469),(1582,1585320401322614801),(1583,73147133372170714242826386),(1584,8929206035155875651785),(1585,14020088512500852293692),(1586,118210788769875),(1587,8265136760399987286172),(1588,1612398074985767010),(1589,1121502422705299616),(1590,1026942225639629000),(1591,7969961822626478743731),(1592,73753441132041179422449815),(1593,851282596369686674),(1594,1094477525197996179),(1595,1008911879311458337),(1596,73147133367667664102801554),(1597,8523422700980582056135),(1598,3039575),(1599,130307833110700),(1600,194070782279728),(1601,3837359664877174784017),(1602,12618090910408166268950),(1603,12618090910408166268998),(1604,8965964399367460831366),(1605,616567287988934789903635087562),(1606,8966104026902922125513),(1607,101167352037427),(1608,1139547609419415733),(1609,1139544311153000629),(1610,1089988771796639923),(1611,1121523865061171369),(1612,1139544858761240749),(1613,76473561110659443088392348),(1614,106115490054193),(1615,1860043827621675046),(1616,75263602093181566812913712),(1617,15369437304),(1618,128107534688406),(1619,75264635255000071962632344),(1620,8670987648569556943002),(1621,5030636812392518036413970671386770),(1622,1139547611231699154),(1623,599229175598864247485581377675),(1624,120410080493661),(1625,130307833036977),(1626,703177750965524787600633831443),(1627,9335174031210079281335),(1628,1058469622188712090),(1629,8707921672961711890605),(1630,623989789920938291659305222299),(1631,1504255607157899278),(1632,56219478263038699408637976),(1633,170157800514327138535910292742315400511517),(1634,163425616233561760373040824326),(1635,8412584591307564245127),(1636,68915892971992665942253714),(1637,1053946229137170570),(1638,100067639132328),(1639,299616249703458678613349761050),(1640,8634067138824709439663),(1641,55012618834602977764950150),(1642,27808651518889292021841934),(1643,3772961493101612096324547733757966),(1644,36574286205938771480215602),(1645,41875712484219018030674546376369963038),(1646,37783396497499936803749944),(1647,41875712484230805205007792282892959774),(1648,8486466149785069477952),(1649,74051171081433012991623218),(1650,37783396497499386980827192),(1651,864790096045736000),(1652,58035339234529919429312576),(1653,105564861153344),(1654,9298276039463032791218),(1655,1892544),(1656,105564861186112),(1657,102816753819818),(1658,76473487157030168680571050),(1659,76473560948512811589664939),(1660,1139544861848338604),(1661,37783396492995787353456696),(1662,102266326302778),(1663,1089998668676251814),(1664,100067303047222),(1665,100067302817846),(1666,833262149740863630),(1667,1135026963334570077),(1668,12987435648586110140448),(1669,6862891440531216744481),(1670,134156727500975),(1671,968389380350853254),(1672,36573806509501669030699025),(1673,4464575989929402900497),(1674,7932888166852115718278),(1675,8264979100320718872634),(1676,9187505475537685807239),(1677,73146948904731627220058258),(1678,8412584594056745943179),(1679,5111781311828886855086341870502023),(1680,9298248963432396005392),(1681,8929205985121787617370),(1682,1562812850090164274),(1683,5111781311526138751685348838309944),(1684,76170628652458287555674268),(1685,309519769796362775326603034646),(1686,8486321992267675230262),(1687,842274847292006575),(1688,7121285485099887222944),(1689,76471494908671857383563436),(1690,7121262955548891332632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1865465,get4 s1865465 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1865465 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34de09883a10b81 0xa54148870d1019 0x2e7c42281311a6e 0xe1469a4d378b82) (w 0x34d619985c11a6e 0x1d7a535ca6b08ad 0x16ea69bca39070a 0x1a0459e4d3989f2)) (q (w 0x104423a87ce967b 0x23f41be892e8f9f 0xeb41d7859c86fb 0x2aae6838aaa8b3b) (w 0x341e44c838511fd 0xe8269dc39f0b81 0x27b46764d3d864e 0x241a69fc00b000e))) (q (q (w 0x34fc327890919f6 0xbdc32984a7120a 0xe14486890b0742 0x34f41af834b173e) (w 0x34ec1ad8359199a 0x33944504cfb8b82 0x194c327889f1a83 0xc0445388a3159a)) (q (w 0x34fa6a1c88b114a 0x34d45cf8d43094e 0x333469e835f0696 0x170469d835b06b2) (w 0x33ee2e083a119f6 0xa4414a8d311999 0x2e7c2e08cfb1a63 0x17041998a4e99f7)))) (q (q (q (w 0x34bc5cf4d3b870a 0x13e42ae86f09a5f 0x1bc634185bb0b72 0xd641cf8d2f1a75) (w 0x143435c4d2f8b82 0x1ebc52489bb0db6 0x1694346868f0f5a 0x23dc288856f1386)) (q (w 0x23f2286c901115a 0x240c2ae85671406 0x1ae42348d389a77 0x205455389bb0cba) (w 0xcec69d8af1102e 0x1a0434189091a1a 0x241c67285f70c5a 0xbdc329864f120a))) (q (q (w 0x242c1ae886b0696 0x17041cf87c51a7a 0x242c28688ff173e 0x1f144358d3d0342) (w 0xbdc1cf834b06ba 0x293c1c285c11a6a 0x14361c285c10666 0x1434486835f073d)) (q (w 0x3332286c3850b82 0x143414887c5852a 0x14362e08b9f1a5e 0x293e28881c30c21) (w 0x34be5cf8d310b81 0x34c62798bab0215 0x28b444f864b1141 0x6d4288856f1a22))))) (q (q (q (q (w 0x159c5018896836b 0x1972516c89d0aba 0x18b423a8a2d187a 0x228444985f70676) (w 0x193c32a889f19da 0x6d444c8653094e 0x229445382f70696 0x22c044875e836b)) (q (w 0x33b419c8d05145b 0x350c0da8823094e 0xd6440688651a7a 0xd2c1ad835d06be) (w 0x1434697839f0742 0x2e7c69a85c119f6 0x14360458280836b 0x1e72102c297040a))) (q (q (w 0x12241dc4c3d8fa2 0xffc24a4487890e 0x127a67dc6c50d8e 0x33ec35484d1075e) (w 0xb0421983e8893f 0x1b5432e8257043a 0x202a1f4c65f0dae 0x10ce18583050a26)) (q (w 0x123624683ad091d 0x197a247c6531111 0x19c42e44d118bee 0x160e1b485828ce3) (w 0x56a697c35f0735 0xd8c3734d3580ba 0xc9c6974d398d42 0x34fe27788949a77)))) (q (q (q (w 0x227a6a1c411112d 0x29243c94d459526 0x352632788889a8f 0x228c24e8b671142) (w 0x11a42b38893113e 0x299c26587db112a 0x1b3c1fd889d0d76 0x2f4431688a10c9a)) (q (w 0x17d434084690ace 0xcd41aa8cc496cf 0x1b5c1e3804b0942 0x185430b86670cd2) (w 0x2ab455d8a49112a 0xeec3ef87e109de 0x2a4c3168b970cba 0x2d9c44b89d91142))) (q (q (w 0x1a042348891110a 0x229c26586bb0bea 0x120c34b88a30d3e 0x155219ac89f113a) (w 0x14f45e843c782aa 0x2a4c31686150cce 0x225c32688a31142 0x1f7c5568abb078e)) (q (w 0xa341bd8663111a 0xcd443281cd111e 0x1a7c34b84cb114e 0x120c24085b71046) (w 0x1a04234889d090a 0x227c35d86bd0bea 0x1ed431185e0866b 0x12061e088a11526)))))) (q (q (q (q (q (w 0xf7a242ca950bc1 0x132c25d8bbb000e 0x352424044a18fb6 0x14ec23484a1112a) (w 0x227c35d83fb0bea 0x1f9a19ac3351126 0x5544464481944a 0xd361a8834d10ca)) (q (w 0x1baa210c5050841 0x181c1dc44a18aba 0x188e3298b9e8a7b 0x224c3f3c6551111) (w 0x16e40ea882308ea 0x4924ecc55d08d2 0x1bec17b876d006a 0x2a56141828b0736))) (q (q (w 0xd44e9c03313a5 0xd541a98a950166 0x15cc2b8816b02da 0x75443288451046) (w 0x22140cf81cd03a6 0x2d9e1a5889b1122 0x5a438989d90165 0x197a4ecc03302da)) (q (w 0x194444f42218442 0x224c32f85fb1a97 0x1c5c38780b308ea 0x27643f58221024a) (w 0x5ac0b486d30066 0x4c41ce422182da 0x1fa4330470f83a6 0x11f401a80b30e22)))) (q (q (q (w 0x211411086fb0eda 0x5b41aa83530e1e 0x22142b981690ae2 0xd2c27c889b1122) (w 0x1b2c45240b38da6 0x1b620b4c4f909fe 0x26b2110c56f1416 0xc64177470f8632)) (q (w 0x2766328860e8e2f 0x4d2505caa911c5 0x141442641358262 0x14144254aa9924a) (w 0x7fc2f14d4d9216 0x354619983a89a9f 0x354e1d082e90501 0x2a3c40681fd14f5))) (q (q (w 0xe8414182650b8a 0x354a2e2c89d073a 0xa44083875f047e 0x224047848a94f7) (w 0x13cc08381ed14f6 0xeec2e2830f101a 0x141444a84ef1756 0x13542648213114a)) (q (w 0xe0c44e88450772 0x11a42db8b431aa2 0x35022e2c4f90b76 0x172445186290d06) (w 0x167427789a90a92 0x9841368895114e 0x2034282836f06e2 0xc64187834b114a))))) (q (q (q (q (w 0x13e41d0839f05ee 0x1dec1ce426d913e 0xa44406830f14f7 0x194c1d8884504da) (w 0xec618c86ca84db 0x16dc2e283f104d9 0x35441c184f90b76 0xb5c132880c84db)) (q (w 0xc64363839d0742 0x13fc28288568b8b 0x218428089829a83 0x14444294d419a82) (w 0x14444224d5392ba 0x9b42e288a51132 0x9b66a8838309f2 0xa542e2c3150741))) (q (q (w 0x28d46a8826d1aab 0x19cc06c82b884db 0xfec24a4d57859e 0xfec3074d598b6a) (w 0xebc1d9848a9ab7 0x28ec58f85b51abb 0x35046a989669abf 0x358623a84549aa7)) (q (w 0x20346b1c2cf05dd 0xe6c14a829104ee 0x144445283190426 0x57c0e681791132) (w 0xe0c19984f9108a 0x57e51a826d1aa2 0x5e62798d5705e1 0x12546ad84030175)))) (q (q (q (w 0xa6414086530406 0x16c027805503ae 0x424083875f02a6 0xec410985db02f2) (w 0x140445288950632 0x211444c84f90a22 0x35963168bd0809f 0x224c450855d08ea)) (q (w 0x19543278551114e 0x1d7c15c805d0d2a 0x82c06a82cf1aae 0x359e34082f305e2) (w 0x33c086800502b5 0x84c1d885f51ace 0x225428288a50632 0xee26b3c84509f2))) (q (q (w 0x152c2bb84ef07ea 0xa02581c5b51606 0x356c6b4c203052a 0x16c02a8b030ca6) (w 0x5e408481070ebe 0x227418c82130762 0x1f7c5668ad49ad7 0x198c4518a9316c2)) (q (w 0x17dc1508bff059e 0x224c177880d08ea 0xa0c1cb83950522 0x193c14085c70caa) (w 0x227c45281d51046 0x178a6b6cd690ca6 0x1f7c4d489b31526 0x18b44fb865d0776))))))) (q (q (q (q (q (q (w 0x27d24fbc5f71142 0x2a4c57085e30c56 0x15e42a884af0952 0x11d42fb89f7114e) (w 0x7f432a864f1126 0x154329889f1ada 0x208c44e805b00ba 0x13ca4fac8a503aa)) (q (w 0x27d40ad810701ae 0x7344118d671ad6 0x13e40af804f03aa 0x9b46a883830666) (w 0x41c3af404f946a 0x57e2798bab02b7 0x1d7c105810918f1 0x57e0af84af0962))) (q (q (w 0x27dc2da8579114d 0x224c1ef847507e2 0x83444f86550c9e 0x15e43b049f583fa) (w 0x27dc2f188a70f82 0x228454984750bee 0x227c32a864f1126 0x12bc45181fd041a)) (q (w 0x16414882808ec3 0x155c21f864700be 0x27de327857915c2 0x199c63cca0f0dad) (w 0x229c566834f0c5a 0x193c4508a9313ee 0x124c1c188a3113a 0x359e329889e93ef)))) (q (q (q (w 0x12bc254876113ee 0xccc1c1815f114a 0x15dc20f85528ec3 0x17c02c8d6c883f) (w 0x1d8427789f50ab6 0x208c432815f000a 0x225444c81d5039a 0x13e445285050a22)) (q (w 0x28d41368d510666 0x1d861c18845009e 0x154c22e86530fb5 0xfd41dc85750b6a) (w 0x107e1d884ef083e 0x30dc22ec2770735 0x355c177820d1ab2 0x57c20f84af0952))) (q (q (w 0xec41098319113a 0x34c105810c82bf 0x355c17882ef083f 0x27d632a88928aa7) (w 0x35824fbc5e50782 0x156c44984070782 0x27dc3e387870caa 0xe0c0fe820d113e)) (q (w 0x1954327842893ef 0x4342ad8b1b000a 0x27dc17982ef01a2 0x208c0af88950aa6) (w 0xc641c1833303aa 0x27de1d885f50426 0x356627783f51785 0x35863f989d50bc5))))) (q (q (q (q (w 0x2a4c177866703fa 0x124c2578d571146 0x193c329889f1ab2 0x22542fa86810caa) (w 0xec44fb88990a02 0x21143b083190426 0x35441c1833309f2 0x13e0278a3504da)) (q (w 0x178a3b0cb6f0bc5 0x9fc17949f78f82 0xe54593837696df 0x2c9c664839a964f) (w 0xbac16782b90d2a 0x117616b845c9ad7 0x35b614883710735 0xb3c34a82b9001e))) (q (q (w 0x208c23f8c489adf 0x31261cd82830532 0x29a4453855f1ac9 0x355c26584710976) (w 0x224c6ac88a1020e 0x193c32984a702f2 0xec434085f50caa 0x229444a83190426)) (q (w 0x13e444c85110a02 0x22820bcc897108a 0x1954327889314a6 0xd3e2b3834f1acb) (w 0x35c61c188650292 0xbcc17780d10571 0x80c6b6880c9ae7 0x229c34a86a11ae6)))) (q (q (q (w 0x225c27c82131ae2 0x35440278179039a 0xe0c1368a350666 0x35cc101880c9ae3) (w 0x35de13b82ee9aeb 0x35d416b82cf0736 0x35e66b683830666 0x355c2778aef1785)) (q (w 0x194c101829505de 0x35e434e880d0caa 0x2bbe6b683830666 0x115c11c807b0501) (w 0x1e8c17e8785066e 0x104424985470f4e 0x224c450867708ea 0x193c25382a10696))) (q (q (w 0xa54177839b0caa 0xccc4068d750406 0x343217ecd6d0706 0x191c37643378552) (w 0x1bb22c3c3b30b0e 0x1fea3d3c5b50eee 0x224c2fb8a9313e6 0x28941e883cd113e)) (q (w 0x161c5dd83bb0f4e 0xcdc3278283113a 0x2bbc17e836d0736 0xe0c45288971ada) (w 0xd3e1a788a6866f 0x22942828895066e 0x208c42284f91ae2 0x734432814903aa)))))) (q (q (q (q (q (w 0x9b41998d5102f2 0x13c1c18897146a 0x21940a4834e879b 0x13c0bc8897039a) (w 0xe0c6a8826d146a 0x2ea42a3434f8666 0x161e5368a1b08aa 0x1ff432e8ae30d69)) (q (w 0x10442fb85870fbe 0x224c450889f08ea 0xd3c32a864f0ca6 0xe4c4528505112a) (w 0x5241e682f70632 0x7540e6882310ca 0x13c422889702f2 0xccc27c826d146a))) (q (q (w 0xccc5418d510706 0xe41fe85ba809f 0xb5409a813b0202 0xa541488299101a) (w 0x4c40e9839d0742 0x13fc1d888a482f3 0x41401c88950806 0xb5409a813b0202)) (q (w 0xa541488299101a 0x2264098839d0742 0x225209dc4f902f2 0xec445284ff09ea) (w 0x5e444c840307ee 0x2a0c09d812909f2 0xccc50b837b111e 0xe2136c04f0706)))) (q (q (q (w 0x9b417982030416 0x4ec0e781310252 0x13c1bd888f1506 0x4a61c18333142e) (w 0x229427f84f31129 0x13ec26684d90426 0x9b627c82f1026e 0x20346b68221114d)) (q (w 0x886340834b05ae 0x15bc40686a1114d 0x8841cd8c490522 0xe6c34a83768443) (w 0x7cc0f882951aea 0x17d4109847f0442 0x225427f8169114a 0x2194094826d020a))) (q (q (w 0x67c0e781c91046 0x13e40bc88990276 0x223c50b804f0262 0xccc541837b0706) (w 0x219423f8138809f 0x67c0e781c91046 0x4e608288948253 0x4ee1b7836b1019)) (q (w 0x5a619383231019 0x12746428c7d0cd9 0x17dc4058cdc82f3 0x9b61c288a08443) (w 0x1b2a16ac3291771 0x2dd21a7c4ef07ea 0x9145e443cd8782 0x2aaa1fec345068e))))) (q (q (q (q (w 0xb8226cc55d0aaa 0xb862e783a3077a 0xe8e194835d0739 0x6bc41181c71131) (w 0x71e243829e835f 0x1cda243c2690eed 0x135461b44fb89d2 0x1cde06b89e68b0f)) (q (w 0x1252029c05300ed 0x6bc63b40778bae 0xe8e0e483a2835f 0x10a24ac00f1001) (w 0x42455a404384aa 0x1dde1fc8c0684ab 0xd3a3d3c1f71845 0x2a645f2434f8a42))) (q (q (w 0xe9e1d384a49003 0x3312252c3b718b1 0xedc50c49e783b6 0x27ce5508cfa876f) (w 0x33421edc02307b5 0xf041704a178c9e 0x202e2e8880a85c3 0xfba0efc5d103bd)) (q (w 0x149c64543ef877e 0x25c00280988a4f 0x2662908c60812f 0x23e21f7c51307dd) (w 0x194c32a890517fa 0x774024874c8ba3 0x150406180f5057e 0x321433686670a86)))) (q (q (q (w 0x1ab20eec5bf093a 0x26b215fc35f06b2 0x1534215474d9566 0x247423d442b80ba) (w 0x22ac356867888f7 0x28660118aae8d5b 0x2abe1d4820b1825 0xf0455ac6531209)) (q (w 0x2bbe665828095c7 0x11625d4c49d0cb1 0x1fe2041c0830786 0x284c2d243c38532) (w 0x7fa3fcc8070ade 0xdb41cd4bb98032 0xc3c1cd4be5861e 0x301e58a821297fb))) (q (q (w 0x2ac253fc41114fd 0x2a6a611c315061e 0x13d261bc2b9000e 0x8c1794c4987be) (w 0xbbc106807698b3 0xb5c16586c50d92 0x31865248af08d93 0x8344f94c778f5a)) (q (w 0x331610489f29917 0x225c36b841114d5 0x355c453855b0c5a 0xe0c19986810d2a) (w 0x332e274810c94d7 0x29ac1098677025a 0x15402c882308ea 0x224c15c875f0112)))))))) (q (q (q (q (q (q (q (w 0x316406882cb1142 0x129c13f82f305de 0xe0c199864f0caa 0x1ec1a58d510632) (w 0x19da535c3331506 0x93415c80051996 0xa0406882cb04c2 0x84c645812d05de)) (q (w 0x332e18c83a10eea 0x6141a7864513bd 0x1a5434b81cd0396 0x355c130805100be) (w 0xbbc1408d731ad6 0x1abc18c8ca30742 0x277e083877505ae 0x18b45f18a7f112d))) (q (q (w 0x21946b688a7093e 0x80c175813b101a 0x41c084875f13be 0x228432986af1946) (w 0xb5c1c186551126 0x2a0c32784a71996 0xccc18c83a114d6 0x154a4efcd510eea)) (q (w 0x2a4c1d8867f025a 0xbac2f285e70bea 0x2a0c6a8831903fa 0x13943cb89d50666) (w 0x13c1c1889501ce 0x35ac58b8a108aa7 0x29242a982ef01a2 0x22541e084e50f26)))) (q (q (q (w 0x39c665868113be 0x1abc651837b009e 0x227c2538a6b0696 0x224c32788a10ca6) (w 0xe0c1998a830caa 0x35443ba83190742 0x225c2038b088aa7 0x17d43da84550762)) (q (w 0x26cc41185e508ea 0x226440781d514da 0x18b430683c10dae 0x343c43288a7112a) (w 0x355c340813b1ade 0x7f464582030416 0x224c2a982f305e2 0x193c32a889f1142))) (q (q (w 0xd2c0cf8a830ca6 0xc643ba83a11946 0x1abc02783830666 0x322c17945539aa2) (w 0x154e2a98a3493bf 0xf042fb874109c9 0xf3623883cc8e83 0x73c0e98d091131)) (q (w 0x9841268005021a 0xbbc1cd87ab01a2 0x1d0427282f7145e 0x13c19988950782) (w 0x154c4528a351aa2 0x39c0cf83831126 0x2b6c3168a1094d7 0x28460cf889903ae))))) (q (q (q (q (w 0x16cc58686df089d 0x52419b82fd0b5e 0x28440e68865164e 0xdec02783331046) (w 0x224c32788a1113a 0x154c45285f70caa 0xbbc1658653113e 0x225c51a839b1aa2)) (q (w 0x5245c342fd8706 0x72c44c886508e2 0x225c20882fd03aa 0xe6c16582b915f6) (w 0x28d46a8833305de 0xe0c449864f1142 0x17c68e819f0caa 0x1d7c02d823f00a2))) (q (q (w 0x29ac08281070212 0x193c51a8d510502 0x194c44f889d0caa 0x204440242fd8706) (w 0xe4c35c880d04e2 0x13c17b8315061e 0xe0c4528a351aa2 0x26ec34943378aa6)) (q (w 0x1e0c2b285630ace 0x10440a4845719aa 0x2bec0e6889710ca 0xb2c15c8a110cca) (w 0xfbc19b82ef0736 0x134044882308ea 0x21143af805500b2 0x13c1998105020e)))) (q (q (q (w 0x224451a8d5106f6 0x224c32788a11136 0x154c45285f70caa 0x1ec1c18653113e) (w 0xcde17e802304fa 0x11d444c81d51045 0xa3c331481188e2 0x1ec43838aa70e92)) (q (w 0x16a418583050c62 0x226442289c515b6 0x13c41181d5039e 0x17dc44d888506f6) (w 0x1d261c18811033e 0x43c38387550619 0x1ae4508828b0586 0x26ec45386e70ff6))) (q (q (w 0x18c43168681154e 0x1ecc3d887af0c56 0x13c44c8d0915b6 0x226c442838106f6) (w 0x26c0cf83831126 0xdee011810c861b 0xbbc17e833701a2 0xc340e98d5105e6)) (q (w 0x17dc44988110e92 0x193c4508653113e 0x19542a98383114a 0x5242a242fd946a) (w 0x15742bc88970822 0x18ac31688a70dd6 0x201450d8aa70cba 0xbdc1c986b90ffa)))))) (q (q (q (q (q (w 0xc340e6886505fa 0x28d402788110e92 0x1954449864f1142 0x227c2a988a50bee) (w 0x1f2a17ec3830ca6 0x197444c830d8aba 0x229c316841915e2 0x20141b88a49154e)) (q (w 0xd2c35c880d0ffe 0xe7c59b82f7062a 0x224c2fb82fd0742 0x1954452889f1142) (w 0x13c1c186530c9e 0xbf651a85531aa2 0x13d4135851b0039 0x11d444c8823073e))) (q (q (w 0x228200ec46908e2 0x1d2631683378c9e 0xe7c1b88755914e 0xf0444a801d0cba) (w 0x17941dd8805154e 0x17dc0fe87fd1366 0x83444f8553114a 0xc3c406813105d2)) (q (w 0x354417e8203146a 0x13c35c89f50706 0x227c2a988a50bee 0xe0c6a882fd041a) (w 0x28d45db8a350742 0x266c2fb89a6803b 0x21145de89c48f97 0x4ec0e681c91132)))) (q (q (q (w 0x154c452819f0406 0x354417e820d113e 0xe0c51a801d1022 0x29ae1b6880c9423) (w 0x77c4538d6d0736 0x1ae41df821d05ee 0x2a9c4dd8a8d0cc6 0x1eac3d887af1366)) (q (w 0x13c2d487b315b6 0x22440cf820303fa 0x154c45285f7110a 0x354417e820d113e) (w 0xe0c51a801d1022 0x20346b68754843b 0x80c178839b0596 0x8fc038827094ff))) (q (q (w 0x1c61878393101a 0x1c43d28b0d0959 0x13c3158a7f05ee 0x227400e820303fa) (w 0x227c2a988a50bee 0x28d41c182fd041a 0x2d5c44b40719aa2 0xae46b684af114e)) (q (w 0xe6c1a582cb101a 0x26ec35c82f705e2 0x19743f087e31492 0x13c1998af900e2) (w 0x22942fb820b0406 0xbf4106889f0aa6 0x2844432801d1022 0x87444c8d51146a))))) (q (q (q (q (w 0x1c600583831126 0x19e415cc64f1525 0x178c4e485bd0d02 0x1f7c3f189b31376) (w 0x22942fb81fd009e 0xe0c106889f0aa6 0x12b617e8d5105d6 0xebc1d984c913dd)) (q (w 0x1d546b68a6a93df 0xba41cd84ad0cba 0x22942fb820300e2 0xbf4106889f0aa6) (w 0x224c00e88111aa2 0xe92038ca350706 0x286c2a38b350ac6 0x1e943fe83bf078a))) (q (q (w 0x225c17b81490d72 0x124c06c84b105e2 0x1d7c060810715f2 0x82c0fe804f00e2) (w 0x22942fb889b110a 0xbf4106889f0aa6 0x224c50888651aa2 0x11c37b40718706)) (q (w 0x1e1c0f4845508b2 0x1f1c07580f5060a 0x29e43d282870516 0x22541e08a8f151a) (w 0x754422882300e2 0x204410e889903a6 0x7f451a804f1126 0x226c4428891003a)))) (q (q (q (w 0x227c2a988a50bee 0xe0c6a882fd041a 0x197c23c8c2e803b 0x272434681df0cba) (w 0x11e2fb87df0ffa 0x7fa00ec6550039 0x7454140718e7a 0x1e34302401d8666)) (q (w 0x3ae1998a828183 0x318a07acacb02e9 0x158462141499026 0xbf6365893c843b) (w 0xe96048808f0ebd 0xa64411847513e9 0x3ac00e8383146a 0x12c62fb88a4895b))) (q (q (w 0xbc22a9c65501d5 0x2a3a3aac6c5059e 0xbc40fe82cf13e6 0x314c256828305e6) (w 0xa54148880d061e 0x3ac51a8383003a 0x4ec1ce478d9aa2 0x16a42b0819f10ca)) (q (w 0x2034187804f0b46 0x7407582950522 0x1e9651a8d510706 0x1e32409c3c11acd) (w 0x204c4fac4e501ce 0xe0c3d287ab145e 0x284625680eb009e 0x1e32535cbd30739))))))) (q (q (q (q (q (q (w 0xc3c629889f0782 0x3ac14a8291101a 0x28d46a88383003a 0x4040a9875e8f1b) (w 0x4ec070818d01fa 0x70c2ae8865108a 0x2dd45d8819f037a 0xa644118d51009e)) (q (w 0x28d414a8291101a 0x39c1c1801d01d6 0x284444b878d1026 0x3861c180eb095a) (w 0x1b1409dc2cf1aed 0x194c44f85f7114a 0x1ec455386630bea 0x13c082884513ca))) (q (q (w 0xa6441184ad0506 0xa54148880d061e 0x28d41c1801d01d6 0x1b14452418d9aa2) (w 0x32a23c6c5f50bee 0x219409a851902a6 0x67c0de8845112e 0x16a44f287a51526)) (q (w 0x1fa44d98a130bc6 0x1d7c3c686630fbe 0x7f410582730b92 0xaa416782a7059a) (w 0x314c17882f3113e 0x22742568283009e 0x203418782991046 0x7407582950522)))) (q (q (q (w 0x6346a88a350706 0x3861c180e1112a 0x1e3209ac65301d5 0xc3c09a889f0276) (w 0x3ac14a8291101a 0x28d41c18d51003a 0xae415482ee8277 0xc3c2f285e103fa)) (q (w 0x3ac14a8291101a 0x28d46a88383003a 0xa9e1548d7682a7 0x3544148880d061e) (w 0x740758a35052a 0x18dc21c45e58706 0xeac25180690aca 0x1cf4432866d0e0e))) (q (q (w 0xbbc0ff81cd0542 0x7f410d839d112e 0x2b342f1836d16c2 0x179445182b90d0a) (w 0x1ae43408153077e 0xe0402788a51392 0xaec44d88851122 0xa54148880d061e)) (q (w 0x1fa407088991aa2 0x1f8c4dd8abb1366 0x198c3ef8a6d16ba 0xa6441182830276) (w 0x224c075801d146a 0x1a625683830aa6 0xfd45dd873702bd 0x30d430786a3069e))))) (q (q (q (q (w 0x2f1c28e83b10426 0xf044fa4153861e 0x17740348153112a 0x20346a8804f0666) (w 0x3ac51a82950522 0x154c44980e11132 0x198c3ef8a2f0706 0x12b400e82830276)) (q (w 0x1a61c180eb1ace 0xdb41ce85b10dd1 0xaa429282ee81c3 0x1a040708acd1146) (w 0x1f8c4d989bb0d66 0x227c2fb86630fbe 0x12b4141804f026a 0xa54148880d061e))) (q (q (w 0x28d46a8801d01d6 0x3861c188a500d2 0xc3c256804f14d5 0x354414a8291101a) (w 0x7451a83831132 0x1954246404f81d6 0x7451a829901c2 0x14d2070c0eb00d2)) (q (w 0xfe40968899031a 0x356c35183b10b66 0xbc4177820d1916 0x38403486c9073a) (w 0xa54148880d061e 0x35441c1801d01d6 0x2d640274135946a 0x84c2fa85b30cc6)))) (q (q (q (w 0xe7409a82cf0d8a 0x12b414180e10d92 0xa54148880d061e 0x35441c1801d01d6) (w 0x268a00ec069146a 0x1d92027c9970bee 0xa44663800d001e 0x24dc1878069852a)) (q (w 0x3c3b840e1930e 0x3ae4c78009001a 0x8ac148830f0632 0x4ee57e893e826b) (w 0x18420a9c44b00f1 0x10442a3415f8c5a 0x25943418968831b 0xd3e208861a8573))) (q (q (w 0x13ca1c0c5111385 0x104407243ab8996 0x100c01d40e5833a 0x112e06783448873) (w 0x7dc54f88250689 0x50c66744a386b2 0x14962bc863e895b 0xbc22a9c5110225)) (q (w 0x2cfc17945e5820a 0x13fc09c88448c6f 0x228c566860d0a22 0x229c45288651132) (w 0x1a8e36083428273 0x572364cb7311bd 0xd141a188cd0482 0x1e961578cec8e7b)))))) (q (q (q (q (q (w 0x1cf6157873d0cf5 0x209635682090b8d 0x270a4b2c2af181e 0x312a4fac5110ade) (w 0x1ad2508c195163a 0x23742fb84751746 0x190c325864d11d2 0x1ada51ac62b1422)) (q (w 0x205427989bb09f2 0x159c5b986d511be 0xb9c51a88e10976 0xd0c3ee813d0542) (w 0x30ec44488f1169e 0x7344348a8306b6 0x18ac33281d5104e 0x28d65cf8c2304c6))) (q (q (w 0x11d4208808519a9 0x194432588dd11d6 0x101c65d88ea94d7 0x286c5248545103a) (w 0x17dc35a87fd0ffe 0x50c53585c911d2 0x2a0c44486650ace 0x172420e862894ff)) (q (w 0x9c40ac864b00ea 0x10761ad82431806 0xeec46e84750c71 0x237c47482110ca2) (w 0x13e428285f50bee 0x29b44dd86b70d6a 0x2eba31cc80f102a 0x2a3635b86b50a26)))) (q (q (q (w 0x2b405781151529 0x2b623a8085033a 0x49432f83ed13a5 0x120c2da84f9152a) (w 0x1c6c55380ad11ba 0x2024402872d0e26 0x5ac0b68167151a 0x15742b8857306a6)) (q (w 0x18b431c86d50dae 0x238420e88eb0792 0x23c43328a3514fe 0x239445488e71112) (w 0xd6c1278c3b11b6 0xe5c5418b9f1846 0x75441381cd10d2 0x141457987d2822b))) (q (q (w 0x18b407388df0c2e 0x23ac5488d1f095e 0x90c12085bd0e7a 0x33b424980d70472) (w 0x1b0433d83450686 0x73408a812591da 0x1abc61d86ab11e2 0x2a0c5cf8c2306b6)) (q (w 0x1bc42348afc822b 0x18a42a68b4887db 0x30ec47383ed11d6 0x10762c68b0c87db) (w 0x21a446f819309e6 0xfb44708a7f093a 0x19ac33484930b7a 0xa8417386c101c6))))) (q (q (q (q (w 0x239c5a783430fba 0xa0c187810f1876 0x209c134826704be 0x2a0c1ad839f0536) (w 0x1ff455d8b9f1846 0xd0a0c9c805154e 0x2d0c05b89f105ce 0x13e428288df0b76)) (q (w 0xe7c12f81930d6e 0x2a0c611835b022a 0x13ba08acb9f11e2 0x25c1f880610a92) (w 0x2dc31b833b0672 0x237c177848300f2 0x16ec5a185b71a52 0x239c54184f90a0a))) (q (q (w 0x18da0c9cb9f1876 0x16dc501853702b2 0x349c2ae88e116a6 0x303c476819317ae) (w 0xd745588223053a 0xe741a5826506b2 0x23c45cf8a830742 0x43c3578c3b11ce)) (q (w 0x81c62082f084cf 0x6721f6c637167e 0x3c4564807d0282 0x23ac5f483ed11be) (w 0x159c2b9862d11c2 0x1bf436b8ab10aba 0x2394454834b06b2 0x202438d872d11b6)))) (q (q (q (w 0x1f635b87ff1492 0x202c36a816b0dad 0x48424b83e701ba 0x3c427284e30246) (w 0x2b2423c851687cf 0x18dc179803f01ce 0x303c47683e711be 0xa0c14f82170446)) (q (w 0x2394454807d0736 0x202438d882711b6 0x1ffc52487fd145e 0x1f635b8805154e) (w 0x15c42b983531509 0xf9e36a86d70cbe 0x237447485f70ff5 0x23ac24bc64d0c96))) (q (q (w 0x26b414183e70c5a 0x2924553807d049e 0x2a0c35b87ff100a 0x23944548889173e) (w 0x2e7203ec82711b6 0x2bf432f84750bee 0x125e24b88eb0c5a 0xc41e580670edd)) (q (w 0x2140588459015e 0x23a432888dd08ea 0x29b44dd86b50bee 0x1fac3ef87e30e26) (w 0x236c4728889092e 0x17cc1fb80368797 0x18b466e85f5046e 0x303c32588eb0792))))))))) (q (q (q (q (q (q (q (q (w 0x238201bc34b0412 0x1b641a4856702b2 0x9243998a490542 0x1ad447580dd0ffe) (w 0x23a42fb8ce50442 0x2ac41f68005006e 0xe6c4d6834b06b2 0x237c1e582830516)) (q (w 0x1f428285130a16 0x7340ea8869104e 0x22a44788a8304ce 0x43c5cf88db11ca) (w 0x26bc5fc4037822a 0x2f5c693855d11c2 0x23b427c851f16f2 0x88c1168c0f0192))) (q (q (w 0x9941ac835d1562 0x2e841d0839d0696 0x1abc61d88e70262 0xe7c14d8c2280fb) (w 0x209c434835d073a 0xdc0cf81a90342 0x2e7c541807d1092 0x67201bc88911e2)) (q (w 0x2143fd807d8e4a 0x237c078865111ba 0x17d41d6851d0c1e 0x1aa43628c070426) (w 0x29745a782af027a 0x28544248c3b11ce 0xe740cf81f103ee 0x209c08ac31906b6)))) (q (q (q (w 0x886141825f0536 0x88c1178c0f0b3d 0x7541ce426783e6 0x99c558829f06b2) (w 0x88618c8c3b0442 0x2c6c47081431a55 0xcec07384b90797 0xbbc17988df055a)) (q (w 0x84c11484f90a3a 0x1aa447686c5180e 0xd6418c8c3b11ce 0x292a24bca5110d2) (w 0x125c60780a10a5a 0x1dd438783591562 0x672110c3190442 0x21409e85e31372))) (q (q (w 0x23a446e8b8b0bee 0x16f432680c501ce 0x19ec17881fd0412 0xabc60786ad12ca) (w 0x23bc4448b9f1506 0x32d40408aca8a2f 0x1cb4391819d02e6 0x23842b386d91036)) (q (w 0x4f40678a9102b2 0x39c46d88e51152 0x16fc3b086d68103 0xf0453c451f8c5a) (w 0xfb446f85498a0a 0x39c04083490492 0x18a2040c21705e2 0x167e2128cb90c92))))) (q (q (q (q (w 0x50c2b38af90d91 0x2a442cf88e10976 0xab419d833905d6 0x30ec32688dd0102) (w 0x23ac10485c9040e 0x23b40fe85f70a3e 0x2a0c10488e90696 0x23bc5cf888911e2)) (q (w 0x672040c827033e 0x23840a185670faa 0x92419d80e70b3e 0xd2c1f682ef05e6) (w 0xf0439c804687db 0xfb446f850501e2 0x193446e808507de 0x23bc46d88e51152))) (q (q (w 0x802023c217033e 0x11d423e85050a16 0x19744e48019085e 0x2a9c4dd85e10c2a) (w 0x205c40a89b3155a 0x16fc28f86d7101e 0x17dc02388eb0c5a 0x2e7c54188e90b92)) (q (w 0x23bc472888911e2 0x17ca023c8ed0696 0x116432e83bb0bea 0x203c40b8a6d154e) (w 0x11d404282018dae 0x23ac1e488dd0c5a 0x11c1f6c64b0ca2 0x212418285170102)))) (q (q (q (w 0x74c4348ab1104e 0xd6415f819f03aa 0x26b41d0834b14a2 0xdc17b8c3b0736) (w 0x23c4444822111de 0x209a023ca83173e 0x88c14e8c0f07da 0xd2c13283591562)) (q (w 0x2065cf88891506 0xeec57e89dd08b1 0x23742f98475010a 0x192c32888eb0792) (w 0x2a0c111822f181e 0xafe5cf82831112 0x11d4042807d15f9 0x194447588dd00fb))) (q (q (w 0x222417980e70c96 0x29aa1f6c13d173e 0x2a440ac88e10ace 0x1f7409e83ed041e) (w 0x2e7c4448a83169e 0x209c0e68869033e 0xa7c12f839d03aa 0xe740ea8827057e)) (q (w 0x198a040c2830102 0x292455386d9061a 0xafe4e487ff100a 0xd2c1ae80c909f2) (w 0x17dc61d8ba1073a 0xd740c982be8193 0x17dc141834b072a 0xbdc023808111d2)))))) (q (q (q (q (q (w 0x222411088ef006e 0x64e5418b9f11e2 0x197c331847d1015 0x144c24c86d6857f) (w 0x29244dd89c90866 0x15cc15f87e10fc6 0xafe18285f70ae2 0x1b544e4850b0865)) (q (w 0x1f843f18a491376 0x1fec31688d687db 0xafe15f83ed0cbe 0x64c1ce81cd10d2) (w 0x88c11680c91092 0x22a40f981f1042e 0x17dc14188db11ca 0x11c040809b11d2))) (q (q (w 0x884477803705ee 0x23c45418b9f1112 0x212418582be8193 0x23640e681d310d2) (w 0x236c47288a90192 0x20447485f70506 0x23bc01b82f7008e 0x2e7c47888890442)) (q (w 0x303a040c09b1506 0xe72064cbdb0446 0x75414e829b0826 0xbdc0238081104e) (w 0x2a0c11088ef006e 0xde44488f1173e 0xa6c5588c230e19 0xd6c6114047853a)))) (q (q (q (w 0x11c040c3a1073e 0x1a0c351404783aa 0x308c1c888ef04be 0x1a0c47641938632) (w 0x88c1338c0f11de 0x206040819311b2 0x99c14f825f0229 0xa0c413868311de)) (q (w 0x30ec0238081072e 0xd1402d80c4822b 0x303c33d82f10686 0xe5408a88ed0d82) (w 0x11c0408681072e 0x331428b41159876 0x64e5cf8a83181e 0x23b424b868311dd))) (q (q (w 0x26b41ac8ab10326 0x67c41386810736 0x45461d80470102 0x2e7c4788889006e) (w 0x1a0c09241159506 0xc64611839311de 0x7340e98849022a 0xdc34080470102)) (q (w 0x2a0c5cf88f11876 0xc6425387a4806f 0x26343418992808f 0x1a0c0354081931e) (w 0x3400787711442 0x279a08ac0810012 0x185c0748125882a 0x1e1456f819d08ae))))) (q (q (q (q (w 0x743fb87f30e5a 0xf0453b819c8327 0x124c57b896701e2 0x16fc23a81930cda) (w 0x256409e82a10c5a 0x8c1a18999133e 0x193c32a8b4f00f6 0x4c10582810ca6)) (q (w 0x8f41ad8291049e 0x1d41384193928e 0x8f45a740758c86 0xa0417283428443) (w 0x218215fc05504cf 0x1a0c0c9c83f0326 0xe4618c8131159a 0x3a420584150ecd))) (q (q (w 0x1cb4536819d08ae 0x11d432e87eb0fbe 0x217c34683ef0c5a 0x265c41e899d12ae) (w 0x251446589a3009e 0x25400983911146 0x4c4329864f0caa 0x8f4133807b0ba6)) (q (w 0xc5408a829106b6 0x7540cf830f0632 0x88415f813d073e 0x454148835b047a) (w 0xc3c18c8315008e 0x27840584391806e 0x7a414580330ff6 0x1d41f7842d0ea2)))) (q (q (q (w 0x194c32787cb1336 0x1a1c32a895b08ea 0x269443188410d0a 0xe444d388d11292) (w 0x88415f826700f6 0xe7c0cf81cd03aa 0x93c148835b047a 0xc3c09885d3022a)) (q (w 0xdc02383150632 0x1ad42df8ad28067 0x26943e5899b1342 0x2c742a84391934e) (w 0x9c422384410b6a 0x22921f6c5771422 0x7540cf83ed0326 0xd0c1508291073e))) (q (q (w 0x2e8a0c9c35b047a 0x255c35a862d08ea 0x268c027883d133a 0x1d415083910326) (w 0x574329864f0686 0x4c417b8095000e 0x99c01980470632 0x73411e8221057e)) (q (w 0xdc148839f03aa 0x64e01b865506b6 0x1dcc1a1834b19c9 0x28843b8876503c6) (w 0x2424a800d001e 0x3400781e68443 0x19721f6c5d50012 0x104e2f0879d08a6))))))) (q (q (q (q (q (q (w 0x20144d98aad154e 0x16fc2fb86b50ffa 0x26344c989870c5a 0x8844c58951131e) (w 0x64c329864f0caa 0xc6418a80470066 0xce01b82f7061e 0x7f413b87c30a3d)) (q (w 0x275456f8412808f 0xa8433487f3154e 0x26342df804705de 0x17dc3168b7f022a) (w 0x264c4c3898b12a2 0x194c0fc85db131e 0x11e25386550c9e 0x7820c9c2a50929))) (q (q (w 0x104e0068221801e 0xa4217c27b153e 0x11c0c982f105de 0x10ce14889ac808f) (w 0x322c13d8b7d0825 0x64c17882ef0052 0x11e21980471542 0x3564209c4cb0d51)) (q (w 0x111e28e8d5f0d8e 0x2bc42df8a0f0cd9 0x268c4d38999133e 0x20f423a895688a7) (w 0x2f4455d866b092f 0x126636c862d101e 0x67432e813f0fc9 0x1fcc1e2872d154e)))) (q (q (q (w 0xc1423a84850fee 0x256c1c885bf0cda 0x269444188631082 0x229c46889491322) (w 0x19aa1c8c4530932 0x2b044ce4517941e 0xe444cd459f9342 0x135a1c8c59f0932)) (q (w 0x255c0ef8af108ea 0x1a0c4a288cb133a 0x4fc317876683bf 0x1e140ce865d16ba) (w 0x1fdc3f9872d154e 0x1a142df84750cda 0x220c4ad899b1342 0x229c4688949134a))) (q (q (w 0xe442e98d2103be 0x145c40e439188a6 0x1f2c02789950d06 0xf8c22983910bee) (w 0x155c2ae85770772 0x13a427689ef1776 0x21ea1c8c0e70926 0x227c4b8895316f6)) (q (w 0x50c0ce44538b7e 0x1266450887d12e6 0x2f42229c4530cd1 0x13c41e895708ea) (w 0x2aec24c862d08a6 0x206c407872d1436 0xfbc0ef44538db2 0x265c41e895710be))))) (q (q (q (q (w 0x294a0efc9a3009e 0x256444089770286 0x77c5668683133e 0x159c4bb41df88a6) (w 0x1cfc5dc44539102 0x18b43a8851f172e 0xfbc2fb85bf08ea 0x25044b6894d12e6)) (q (w 0x15cc419885512e2 0x126634185670ae2 0x11d43168a6f0cd1 0x208443e85f70b7e) (w 0x1a0c24c887b10e2 0x21fc2b389748933 0x77e0ef84530932 0x12660a1847501c9))) (q (q (w 0x21044ad89a112f2 0x156c0ef88a71106 0xfc02c84470722 0x1ec0118095021a) (w 0xa8415680e71ad2 0x74c1a5833b0672 0xbcc0cf81cd03aa 0xe841cd8c0f05de)) (q (w 0x7d410b82950406 0x193c32a804703e6 0xcc16d80370ca6 0x5cc391881a806f) (w 0x11e1aa806515e2 0xd6454f82730735 0x9b6136890683bf 0x17dc3348abf0cbd)))) (q (q (q (w 0x94c61643918b7e 0x1cbc3ac835684a7 0x1b5c00e83e7088f 0x197c3008abb101e) (w 0x21aa26bc7f3154e 0x225a276c865070a 0x33342af82cf17de 0x284c14a85a70d8e)) (q (w 0x13e40b487e90736 0x11fc30888a50cc2 0x2e7c4228823149e 0x341c0e481cb033e) (w 0xea40da85c1039a 0x2bc0428d028b3f 0x11fc33087eb0e26 0x341c2cf83851052))) (q (q (w 0x96c27681cb039a 0x93c12b863506aa 0xea40da819f173e 0xada12bc34b0b82) (w 0x36425783570576 0x5541e3875d068a 0x15b447d88fd0ea2 0x143c284855d0abe)) (q (w 0x744f285a70a02 0x23dc1a581b5033e 0x30212dc47f1202 0x19ac40e83e30d16) (w 0x124c2ae857f0fe2 0x2bec2ad85571212 0x2bf432e84070516 0xa84483862d0c32)))))) (q (q (q (q (q (w 0xd1c1a28239048e 0x22b40da819f02aa 0x30623f89031202 0x1b5414582c5088d) (w 0xaee00e862d15fa 0x30447e855f1a02 0x2404456834b173e 0x1eac55d8aad08fe)) (q (w 0x1eb452487b1154e 0x20a40e4884b04b6 0x6d40e68d070396 0x17041c3825709da) (w 0x3c42e842c58752 0xb1447d850106af 0x212c12d87ab145e 0xe1c5cf888b1052))) (q (q (w 0x341c0e481cb04ae 0x6d42e084ed039a 0xaec19b425b8752 0x1ec43d68aa71492) (w 0x67c1c38b9f0b4e 0x11fc44d888504ae 0x72c12d83851046 0x6d427681cd1a0e)) (q (w 0x285a15dc5c10752 0x33407183b3099a 0x14e0298191059a 0xd1c1a2823d0aae) (w 0x15742af889702aa 0x341c12d83850576 0x13b40e581c9039a 0xea40da8b9f0b82)))) (q (q (q (w 0xe1447e40cd8696 0x2b4681425b912e 0x2404414884b0577 0xb161c288f7115a) (w 0xe6c19384211149 0x12bc6648ccd112a 0x211444588a30556 0x2adc33582c5113a)) (q (w 0x1f4c39687130e36 0x124c06c86190fb2 0x8e411e82a1080e 0xd1c1a285570aaa) (w 0x74c0ea819f173e 0xb161d481b50b82 0x1c6c59784f916cd 0x1d43cd83ad0e26))) (q (q (w 0x11d41e0816909ce 0x3dc2108893114a 0x225444f839b0caa 0x12bc33986531992) (w 0x58c5cf86cf0556 0x211444e815702b2 0x17040ea882303a6 0xb1419f84931116)) (q (w 0x159c12d81b504da 0x1b44369856f1a0e 0x15c40b5816d02ce 0x3341a9855d0ae6) (w 0xcde1d4834b04ae 0x2294210c5f50d99 0xa0c26b865f0166 0xb3c3f9839b154e))))) (q (q (q (q (w 0x228c15b866b19e6 0xe1c150833f066e 0x1b4c13682c502ae 0x5ac0b681670da2) (w 0xd4c2ae85730ae2 0x159c12d834b04ae 0x208c44d88851122 0x3342b78d0703aa)) (q (w 0x124c2e083a9036a 0x7a42898750866f 0x2a9c1f3828b152a 0x1ffc402871b1492) (w 0x34644528a8d1012 0x95c1a5819f05ee 0x5ac2b8857306a6 0x224444e86d30da2))) (q (q (w 0x74c422889b110a 0x15bc68381d51046 0x17041d481b5019a 0xf9c13a839a87cf) (w 0x2e7c19b8343047a 0x5640ab8d370b82 0x15bc683826d058a 0x5b40b386d10da6)) (q (w 0x15742b9857102d6 0xea41a5825706a6 0xcde066856704b6 0xa0c33080b31725) (w 0xf9c556839b0fbe 0x2e7c11c823d0c32 0x208c369855d0696 0x3342b78d0703aa)))) (q (q (q (w 0x111e2e083a9036a 0x136c21d84830851 0x2cc16782cd0b6a 0x22742ae82831992) (w 0x10fc22082708167 0x2cc1cd8a1707ce 0x154420384470686 0x7545cf8823066e)) (q (w 0x5640ab8d370b82 0x341c0da826d058a 0x59c36886d30ade 0x15cc2b8816b02da) (w 0xd2c12b83530aba 0x3342b3825b0752 0x1aac1388d188167 0x19dc1d9843f0882))) (q (q (w 0x67219bc54f0852 0x23ec07883c1146e 0xcdc2a88493095e 0x241447c82b7010a) (w 0x194c32a84a719e6 0x5640da819f0736 0xd0c1c2890302ae 0x197c2938420866f)) (q (w 0x1fcc26b8aa71216 0x23dc2a884930cd6 0x24244818901115a 0x16fc328890487cf) (w 0x2b7c056879d11f2 0x1fcc39687130e36 0x240445688f70fee 0x16fc55a40ad870a)))))))) (q (w 0xf9c20380ad0cd2 0x332415582cf1212 0xa8419b8283072e 0x67c1c386cf0686) (w 0x754414815704da 0x240c0da81d31096 0xad870a 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,4605259070036403376382635194481843891018940450),(13,125730867955240634914242567),(14,59),(25,9298172429181195329719),(27,1135030814109032631),(30,5050852365374812762992500056113287),(32,16617053857906804222867419894030376966),(33,342305460403175437),(35,309517351981423349195126030353),(39,1117025763930816617),(41,299484874624605129021738358188797099966608),(43,783720353071489158),(52,69521647212432485109850214),(53,8929034874177625145458),(56,1765440743427858438),(58,41875428456208466523339295935941443722),(59,128108541313191),(62,2535566143502921843324469391835153),(64,1135043461781430389),(65,12322816898391328563207),(75,113261375783055),(76,9187568539678377894089),(80,133605763907758),(86,29096824585272321806527028099190725290840575220190184755996425177127020786166780028682252),(89,8633895950353969946654),(91,123708749971630),(92,138553499066542),(94,1121523865061089449),(95,29319845736440270149648410),(96,19084657644379352453679459430247731454170429573216874120183825),(98,116009685147786),(100,73450729886136926427553966),(101,121508115734677),(102,100063947235356),(112,69520060747404500412448832),(114,2170443156859309796560849382588430),(117,1116991675178483832),(122,212523165492169373320940722182550256189169956884193286),(124,12618090908207934595091),(137,37782916796574629366071325),(138,76171477310752275358351477),(146,2170413444786730174670787164913670),(148,106392593294463480296644638),(152,1515673),(153,702614870398582801),(154,7121276479000144109688),(156,41875712504037241222968509138829836318),(157,111230473428308991383437360),(164,309521584107551006946103066684),(167,707150362641645626),(169,995390086119030925),(173,7932924193449306013726),(175,37782879903086481141661713),(176,12885540928),(180,1121502422503882782),(188,34760233285634986286137366),(190,4340945744509329376183600873127950),(195,66801121396443998319747208),(198,12765628834200420999194),(201,8412557571359201657000),(202,130307229155533),(215,123158188392481),(218,12550848672),(227,564568667813847565138505597096),(232,869298644482113704),(236,1324114368224616454),(238,2268352339660451890939053325606752926706107784534572679193),(239,58337570707452373950128295),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,14905419600110310195234),(245,92918531571846),(246,95117554827398),(247,99515601338502),(253,846779546028163211),(255,1324087979945549830),(256,38386042613893747362353507218743590926),(258,788223404620783751),(264,574474002033400409435051335854),(265,1121530462130938039),(266,1035927981128999046),(270,29319808829433623911571482),(272,68915413320611904489603206),(281,58654720914826119164822621346211315741),(285,1342104577746755594),(293,1053937981860438154),(294,1053944578930204810),(297,247606446115881701447854997514),(298,968374537145409671),(299,100063947235373),(301,14631223386),(302,130870204740245898366631948),(307,465521978879489530049099808910),(310,15704965226),(322,15089887047994768236578),(337,68915893012521213693763723),(339,8965946382771740352687),(346,9335174031210683580598),(347,1089971177462849682),(348,9298249001915302977622),(349,4341169616146522758528747354041265066745057000349288107828676248867563496326836658188),(351,3813556050980778230162225634697355),(354,11300131883664417621555343109096066076938615546688305103011852),(355,130870499888155476302905364),(362,1121520015226929305),(366,1013428126947156118),(368,297137346941367964621597106216),(381,1116976274834137143),(382,8560262133286209257536),(390,123705796304977),(397,37782879903088132489707546),(399,287236849347498364010905354266),(400,71333560152741101678542877),(405,8744783635362923315400),(406,12322888959833724805134),(410,5050926655077125077272603241701406),(422,8080372030950865346590),(423,13355924648408021327914),(427,846805999452749364056381710361),(445,963853893275631759),(446,119859653820506),(448,36574286124867378299011097),(456,299616552599068435315392135216),(465,1121502422637977753),(466,932341339932188702),(467,282280555275775397087943393298),(468,1523894),(469,1103500670391722134),(472,1121523865061171383),(475,1139531116543705242),(481,58337386208482034704834614),(483,990912328639144093),(484,16242262243),(485,285871253210500892129143391648808586944534),(486,31133418919791602167971862),(491,1040450275608510671),(493,7933045820878834753671),(494,977398780709625990),(500,4237642504136466479389822913818292476390613026),(502,124806650757288),(503,36573806428446221117038606),(510,6936818041062713122950),(516,1094492920239800467),(519,9150404751430072582169),(521,1135041812513841332),(523,12175256455500821782538),(524,13577366647034503503951),(526,8412728729038313152669),(527,64685316699636716562219159),(533,1053963822531436699),(535,4624867291011779376985480034050182),(537,869297544769167533),(540,1049431082355728518),(549,846779546229465235),(550,1058448728716075162),(553,9150566931049000927325),(558,9039773892012980691111),(560,13208337187768711700559),(562,2089306092920087586909012038434833),(567,23878978378214063772672014),(571,1860030631871299598),(573,837768498281513018),(576,76473745623141674888298696),(577,1026944424327389391),(578,35063091988392191936053318),(579,130307833077937),(582,123159329751184),(583,1892382),(586,1026919683100868776),(587,1089984369185931345),(588,2170443156555344343209563983585294),(589,797232803100287120),(591,623997044361362754161677336743),(592,139104060145757),(593,70729281732942006387622062),(594,1139547610359202005),(595,1859759),(598,2454456317570733495200561242562589),(600,136346489118750),(602,601707171482019217629267410998),(608,517249969341432039186687935647780430217282),(610,1135041812513890484),(620,9298167934925336166493),(624,76171514204269013099806900),(630,12215091228),(637,119861331779735),(638,12765709898993713258522),(643,94018647244934),(646,6494042137350181625991),(651,1715935237420761138),(652,1026940026482163865),(655,309520072913346972265690398758),(657,1035943925054292115),(658,9335115474518849102011),(659,75264561522086766345658570),(660,1026944424931295389),(661,1121521666105114777),(670,9187528014429429596364),(676,299612925378793142669138927638),(681,309521583812322013329930559513),(692,842269349062525062),(705,1139531114798727325),(707,134706416558269),(716,1135030266232520860),(717,1585320401054203921),(718,1135028616763613340),(719,465520467242482544213827649566),(725,299612622925999833074477826065),(736,1573046),(737,7121285487298574753916),(738,869295345208991904),(739,15705358563),(741,136355885244595),(742,136355885326525),(754,968375087236792473),(757,2170475350252355925755882562535503),(766,133604757332146),(770,13282196222757367775272),(774,37783211944479808718897181),(775,128108541313192),(776,3984933617466851196945),(782,123706736386193),(785,1892534),(799,1139540462862344379),(801,138554371817676),(802,138554371817644),(803,130307833036972),(812,29319808829438021958082586),(813,133605831155925),(824,134705611301043),(826,1117027414004367540),(840,1094493471136735379),(841,511805285337479959051515661745160391819330),(845,1139544311555875029),(851,1135043461982863540),(852,1135041812513849524),(854,9298276039463032750258),(887,14351864145614343323654),(889,14499438098204019736582),(890,14315123789751604543522),(891,14942159955973048975366),(892,15089733908562725388294),(893,15089887040847405711394),(895,13613989893362535497760),(896,1932097572630560800),(897,14020088509751603503133),(898,37782879880570134554337340),(899,14499591230488700059682),(900,1139540461050355805),(902,869297544769216672),(903,9187347846252058771629),(904,3514641),(905,3547409),(906,3449113),(907,1121502422369714342),(908,3514649),(909,3547417),(912,3514653),(913,3547421),(918,3547423),(919,14647165183078376472610),(920,8412728729038447386824),(921,126034796609696959604080660),(922,14020088509750529400861),(923,133055739748507),(925,3186983),(928,36573806468986317968965654),(929,1139516821147066461),(930,3350827),(931,284757342233196325944452268046),(932,96215656931358),(933,1094478076094881962),(934,74960522101592658407694488),(935,76473745663674071132086487),(936,14942313105852063088706),(937,3547447),(938,9187523484988258820246),(939,1693419987257720888),(941,18883777947026448914560463122817510076636925864499931043274769),(943,80273610948638),(945,3547457),(946,1035908187906162790),(947,2028448957264014187361744988487686),(948,1089951383434608754),(949,702641815480746012),(950,15052993570294320398402),(952,1116972981198831736),(953,1053922586415644778),(954,1121502422705299632),(955,1089990971021205705),(957,8412584596255769239727),(958,284758853980834210783664201807),(959,3514715),(962,3481935),(963,3514703),(965,12766097217358431739983),(966,1098979471195430942),(967,1540347076943732758),(968,927820694585745424),(970,1878051077896093722),(972,3579064710502537232398),(974,1630371791766306890),(975,3416411),(978,76171477315281164759933111),(979,9335169527061300076717),(980,1896081971361931352),(985,36574286156395326617550880),(986,100949254004974105169363023),(988,2842959),(989,5132066197314388150353245138157755),(990,1121529913046163637),(991,1117027414004408500),(993,106115221553213),(994,7121262966551994556588),(997,1135043460975263849),(998,1040450275608510665),(999,32644945142697761582694417),(1000,3416427),(1005,75264118786712700272099528),(1006,103366643761299),(1011,1695774),(1014,12765709898993713274909),(1015,3039591),(1020,13909408034862643019805),(1021,1657381842778980369),(1024,9298276039463033012434),(1025,37783396492995787353686090),(1029,309517956149306867213540851746),(1030,98967590600734),(1032,869283244205006878),(1033,788177768847826974),(1038,14020088512500852416604),(1042,5111781311830583937523975525310631),(1059,684627416971264024),(1075,1661896989761962044),(1091,133605831188693),(1109,133605831123122),(1111,7084297404314104045593),(1113,837749804301860922),(1115,864771402066083904),(1116,927821796849270862),(1117,963869287847886934),(1119,981864992377716826),(1120,1008886590141939808),(1121,125903880405126),(1122,73450877460088965743984778),(1124,8633918497494601515146),(1126,1053958323832209555),(1127,4612208495363159982128),(1129,1135006073687965820),(1132,7121271970452110311568),(1199,37783211944479808718872593),(1202,5111781311830583955540573393682601),(1236,1094495120471548102),(1237,9335169527061367455961),(1238,869297544769175725),(1240,125359158403281),(1241,3383655),(1242,1117019166458323040),(1243,16643981377),(1245,3449209),(1246,3088753),(1247,16980091054),(1248,284755528881373903497283764246),(1249,36574286124867380446691360),(1250,36573806509514864780902425),(1251,36574286124865180886564896),(1252,1693419988130259032),(1253,3039579),(1254,3121521),(1255,7933045821979957477511),(1256,240188175867049786649616834577),(1258,3481959),(1259,69519986937908557633470598),(1260,128106997809320),(1261,1026940026280878283),(1263,9187577528183787217046),(1265,828762948495417479),(1266,1585320401054146577),(1267,19949416044135956002979846),(1268,8412683683694915035271),(1269,15975173134797358104608),(1270,1094477525801844870),(1272,118211527385238),(1273,1121530463070388391),(1274,309521584107469916310260129817),(1275,1873554626503786534),(1276,4464598511777978187824),(1277,37783396456964790304571440),(1278,69520355895311878990446726),(1279,1139544861848338603),(1280,8154325639884241059904),(1282,851266649557827642),(1283,15503573070),(1284,3121505),(1285,1117015867252916313),(1286,963850593868234838),(1287,3121523),(1289,3514721),(1290,1121520015226888345),(1291,990912328639283375),(1292,118211594018951),(1293,3383643),(1294,2892123),(1295,3121499),(1296,1134987379708313724),(1297,76169447916704787734986908),(1298,1139536065151606984),(1299,869298094457725081),(1300,3449175),(1301,12654610566797003505678),(1302,788210208870621214),(1303,3383639),(1304,3088727),(1305,9335151509363786260680),(1308,819735405792378934),(1309,76171514204269013838307544),(1310,26599578125322072902254606),(1311,1661872248267030542),(1312,1139516820342284448),(1313,1139536064883155144),(1314,37782879826520341418999822),(1315,2892119),(1316,3416445),(1317,9187573042176412975271),(1318,7896075762191498395706),(1319,4464598507927002882065),(1321,37782879880570134352855066),(1322,1135013221050491004),(1323,37782879876059935574990862),(1324,16980418748),(1325,1139547611231617208),(1326,869297544769192109),(1327,133606032556210),(1328,1139516821147631770),(1329,8264983612170240573536),(1330,824241204979908742),(1331,623997044361362754163825082568),(1332,1139547611231699122),(1334,3383631),(1336,29319698108434585984573454),(1337,27808651554922487624187926),(1338,2744607),(1341,68915892990009263474991264),(1342,37782879934607282567462982),(1344,539802914745270831757384581259),(1345,1523886),(1347,104576695564619044209549341),(1348,529900599740840194487313678350),(1349,1573038),(1350,4192704813265181272663575258454498074553499673),(1352,95667310641286),(1353,1089999759597133854),(1355,8265123215508995563547),(1356,16309330130),(1357,1035923583082487942),(1358,846779546565255338),(1359,869297544702107818),(1360,16711983288),(1361,842274297670189203),(1362,842274297670213779),(1363,3481969),(1364,9150422813659485626426),(1365,1135030266030686301),(1366,3383659),(1367,8929061897423448850567),(1368,98967724851368),(1369,1116994424628682904),(1370,100067303014454),(1371,3449203),(1372,67707926414585169974591632),(1373,3383667),(1374,8634062630277010899082),(1377,1616856045618741298),(1378,102816753819802),(1379,1697925786780926012),(1380,3122240455364105195389349438561857214248787978),(1381,16616688715103144019930474951534026758),(1382,1135043453391888414),(1383,3416435),(1384,36574286205938221724663890),(1386,1860050425496748082),(1387,1612355193965133894),(1388,100615380688935),(1389,3984965147614729855008),(1390,139102986403957),(1391,3481963),(1392,76473708765686722736128212),(1393,6715403020599124615222),(1394,1103514963975757970),(1395,5679292583396151345286578035630095),(1396,9150688575525389566132),(1397,2028463814962558657141726528421898),(1398,1139544860908855483),(1399,579413066993516285054074077322),(1400,1711436585058926652),(1402,9150449786876590481433),(1403,8486470663288824971407),(1404,8486470663288824971398),(1405,1094495120404332698),(1406,1657393389530382384),(1407,3449191),(1408,8412701705241055789210),(1409,576948975380726482215328415899),(1410,118211594215559),(1411,1026942225639637192),(1413,972895728220422279),(1414,1026944424662982860),(1415,1053954476615262346),(1416,1026919682765324456),(1417,9298023808193931911324),(1418,1121521666642092236),(1419,1711436585663029308),(1420,9150449853405299318936),(1421,120410617782426),(1423,76171514204269013838266580),(1424,29319845722928921511723030),(1425,7084382989751668965434),(1426,13872496542762007986201),(1428,9002983991055238496320),(1429,940945660219744949761001357392),(1430,7084382990303103352984),(1431,9187577553475574890696),(1432,1121515066820534441),(1433,972895731106586831),(1435,106115020226720),(1436,869294245563072656),(1437,986403780672577675),(1438,133602609111123),(1440,1094477526070509718),(1441,123709555318944),(1442,9150598488137598763160),(1443,828762948696940713),(1445,1094477526070542490),(1446,120960976576539),(1447,869297544030929050),(1448,106115221528736),(1449,123709823721632),(1450,6899906535768877908119),(1452,3023201),(1453,869295345343209638),(1454,12322888955985366491143),(1455,1094498968963555482),(1456,1139544861244612796),(1457,1121530462063894697),(1458,136905573990569),(1460,1094498968359362743),(1461,1715922041670615066),(1462,693282995252667918627511648273),(1463,828762948495392911),(1464,8634067138824709456076),(1467,869298094524833945),(1469,104576031414278396255133725),(1470,134702725243050),(1471,1099011914909311159),(1472,1657384043413250121),(1473,1589814654229102662),(1474,29319698112943136233275424),(1476,1657384043480358991),(1477,8966176068551893532811),(1478,12987052816778924392473),(1479,1035925232752582790),(1480,1878135743177392220),(1482,4464575990481306566712),(1484,950360688727310483),(1485,3514711),(1487,1491118),(1488,123706736386201),(1490,1139536064882999453),(1491,73148055835491134084399250),(1492,284755528844466903997535723546),(1493,118761685926023),(1494,15772008526),(1497,37782879934616629288829007),(1498,12886393006),(1501,8929206035155875692742),(1503,569520125813307610138914930718),(1504,1121529913046130869),(1505,8486475169637500305608),(1506,75264635318071910108684488),(1507,1121520017039089872),(1508,98416425255046),(1509,16308920494),(1510,623996742240588306150480822446),(1511,8486331036855090659496),(1512,4612208495364770857040),(1514,1103484725191131290),(1516,1139544311555596466),(1517,73450729886136926427529384),(1518,75264598406563314047271062),(1519,8966135548799832473746),(1520,95667176087633),(1521,1094498968963571890),(1522,1139516820879220912),(1523,1612380482799722594),(1525,534854176828931903333271257224),(1526,1139516821147566234),(1527,986391685037965469),(1528,972895730502123655),(1529,9335115471767922434203),(1530,846779545692643467),(1531,1058449279075721355),(1532,8929215044004330766538),(1533,103367400792108542938767439),(1534,869298094457921712),(1535,1094498968963571893),(1536,4125982265370929530853476849990690563553026098),(1537,1058452027854921882),(1538,1657393389329047629),(1539,75264635309063060177035447),(1540,120960977158219),(1541,70730278001249820706291850),(1542,599233709292125307270466224332),(1543,1094477526137757862),(1544,37782916796570231252451357),(1545,8929061901822569136274),(1546,136905573728345),(1547,1585320401323024416),(1548,1121521666105204940),(1549,73450582456316567458594962),(1550,76171514204260216671240372),(1551,1139547610493149365),(1552,10883876259756947619846),(1553,869296445190422700),(1554,1139547609687875765),(1555,8929070911221921120426),(1556,16242270435),(1557,623997044361362754163825082577),(1558,247605539200120032794440384522),(1560,842273746773524627),(1561,968376736504135827),(1563,599232499111751435999570624679),(1564,1121523315305275561),(1565,15101239470),(1566,1878069771271684170),(1567,8412701704141543784598),(1570,1860037229746470986),(1571,8966176069101918019757),(1572,69521204589668203077222534),(1573,130306826453197),(1574,1049462423001170121),(1575,128108541313201),(1576,1094478076094898330),(1577,1040432681274695830),(1578,73148129640483477639520461),(1579,11252964273515818975266),(1580,828762947891355783),(1581,1139544861915447469),(1582,1585320401322614801),(1583,73147133372170714242826386),(1584,1878069771271635004),(1585,14020088512500852293692),(1586,118210788769875),(1587,8265136760399987286172),(1588,1612398074985767010),(1589,1121502422705299616),(1590,1026942225639629000),(1591,7969961822626478743731),(1592,73753441132041179422449815),(1593,851282596369686674),(1594,1094477525197996179),(1595,1589839395119923260),(1596,1670904189016703036),(1597,8523422700980582056135),(1598,3039575),(1599,130307833110700),(1600,194070782279728),(1601,3837359664877174784017),(1602,12618090910408166268950),(1603,12618090910408166268998),(1604,8965964399367460831366),(1605,9187577528183787217063),(1606,8966104026902922125513),(1607,101167352037427),(1608,1139547609419415733),(1609,1139544311153000629),(1610,1089988771796639923),(1611,1121523865061171369),(1612,1139544858761240749),(1613,76473561110659443088392348),(1614,106115490054193),(1615,1860043827621675046),(1616,75263602093181566812913712),(1617,15369437304),(1618,128107534688406),(1619,75264635255000071962632344),(1621,5030636812392518036413970671386770),(1622,1139547611231699154),(1623,599229175598864247485581377675),(1624,120410080493661),(1625,130307833036977),(1626,703177750965524787600633831443),(1627,9335174031210079281335),(1630,623989789920938291659305222299),(1631,1504255607157899278),(1632,56219478263038699408637976),(1633,170157800514327138535910292742315400511517),(1635,8412584591307564245127),(1636,68915892971992665942253714),(1638,100067639132328),(1639,299616249703458678613349761050),(1641,55012618834602977764950150),(1642,27808651518889292021841934),(1643,3772961493101612096324547733757966),(1644,36574286205938771480215602),(1645,41875712484219018030674546376369963038),(1646,37783396497499936803749944),(1647,41875712484230805205007792282892959774),(1648,8486466149785069477952),(1649,74051171081433012991623218),(1650,37783396497499386980827192),(1651,864790096045736000),(1652,58035339234529919429312576),(1653,105564861153344),(1654,9298276039463032791218),(1655,1892544),(1656,105564861186112),(1657,102816753819818),(1658,76473487157030168680571050),(1659,76473560948512811589664939),(1660,1139544861848338604),(1662,102266326302778),(1663,1089998668676251814),(1664,100067303047222),(1665,100067302817846),(1666,833262149740863630),(1667,15033876576),(1669,6862891440531216744481),(1670,134156727500975),(1672,1657391190574424112),(1673,4464575989929402900497),(1674,7932888166852115718278),(1675,8264979100320718872634),(1676,9187505475537685807239),(1677,73146948904731627220058258),(1680,9298248963432396005392),(1681,8929205985121787617370),(1682,1562812850090164274),(1684,76170628652458287555674268),(1686,8486321992267675230262),(1687,1139516821147680944),(1688,7969961829223346929810),(1689,76471494908671857383563436),(1690,914332989407846546),(1691,100065357152390),(1692,1139547610761617589),(1693,9335174003719671251113),(1694,1121502421899878560),(1695,972892981521203230),(1696,1117015863091470423),(1697,981843547941068830),(1698,1089999768119959582),(1699,3121495),(1700,1925150),(1701,13892370462),(1702,9150404799260976144438),(1703,886453928013460644045013712902),(1705,1117015867252736089),(1706,869295345141883040),(1708,8597218685024632193230),(1709,128108541386920),(1710,117112015798416),(1711,5111783787408357469091297985413264),(1712,1670892643272114214),(1713,1103483076057931942),(1714,52895116708539651305226266),(1715,11744886814),(1718,1139516820946280621),(1721,8929061902373466046630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1865465 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cb4389871b0575 0x34644858a8d1012 0x8f413a839b05ee 0x20a44258903015a) (w 0xe1447b88ad1202 0x5640ab8d370166 0xd2c0cf8b9f058a 0x15cc2ae835304ae)) (q (w 0x59c0b6816b0ae2 0x74c0ea86d30da2 0x9b42b3825b0b82 0x15bc68383a9036a) (w 0x2b65cf864f019a 0x2ce48486831215 0x2cc1c28acd1145 0x59e3278b9e8167))) (q (q (w 0x224a0b5c3c311f1 0x2e7c0b583851022 0x5ae2e083a9036a 0x2ca0b6c655173d) (w 0xa541cd40b38d9e 0x1740ae42bb864e 0x224a162c7dd068e 0x23ea19bc8f9070a)) (q (w 0x292459543c39a9a 0xf9e3cb8793154e 0xe5c0b4823d00e9 0x108626a8a6680eb) (w 0x1af432e816b0735 0x34c20b5c5c10bea 0x8f41a187dd0ce6 0x5ac6af8699199a)))) (q (q (q (w 0x18b436a8817154e 0x1b3c28e864f04da 0x6d40e981d5015a 0x2e7c1a582bb0752) (w 0x5ae2ed86810b82 0x204423a83851051 0x10a62e083a9036a 0x23ec04280f10339)) (q (w 0x11061c288291096 0x139420584bd0ea1 0xf042fc845509ce 0x764327826d0b9e) (w 0x20c07b873b05c6 0x222c44a81e90dea 0x224444288451046 0x19842e7821f0882))) (q (q (w 0x29b45178aa717a2 0x203c40b872d0ea6 0x95c0cf86d51036 0x74c05680cd06a6) (w 0xbdc0da81d50852 0x2d3c09e8291135a 0x8f41a182a10b82 0xea41a58b9f199a)) (q (w 0x18b4327826c8107 0x14b4311860e83b3 0x2e7c15d86c70d8a 0x2a4c23042e38b82) (w 0xb8a223c895113e 0x1f8452486d50d02 0x2b41cd82830cc2 0x10a45cf834b03b2))))) (q (q (q (q (w 0x17041d481b503aa 0xef42608ac888c3 0x115c22c84150816 0x3c452487150f0a) (w 0x1c9c394872b010a 0x22b4414884b11f6 0xef61c2844111ee 0x13e43308ae708b1)) (q (w 0xf9c38d8aa70f0a 0x124c273879b0f2e 0x129c44f86770782 0x222c44a80f70ca6) (w 0x19941de88451046 0xd0c3ee813d056e 0x8f45a785d30d02 0xbdc1918ccd0106))) (q (q (w 0x2b4066819f08c2 0xaec35781d903a6 0x2e7c1a5864f04da 0xea40da81d50852) (w 0x2c0c65e40838b82 0xebc1fd823d169e 0x175c3078ccd075a 0x1b1c36186530646)) (q (w 0xcdc041851d02d6 0xd2c15d83a90d9e 0x309a041c5c1173e 0x2e7c1d48ccd047a) (w 0x2e7c32a808282d7 0x227c1c289048107 0xf9e2fb86b4877b 0x3dc230c5050e81)))) (q (q (q (w 0x222c45288950602 0xf0c1ab44c1908a 0xe144258b9f11f6 0xea40da85c103a6) (w 0x2dec257825a86af 0x129c13683370cee 0x286c1ab864f0caa 0x17dc32e87df145e)) (q (w 0xd5e1c2890b173e 0x96c3ef84111889 0x13042fb84af0cba 0x19dc1ab8493114a) (w 0x193c25383bd04da 0xcdc21481d30ca6 0x6d40ea8b9f0caa 0x1a0405985c10752))) (q (q (w 0x20c0ec80ad019a 0xe144524357973e 0x194c1de85f71216 0xcdc214835717a2) (w 0x7540ec80830caa 0x17041d481b5173e 0x18b46804083815a 0x133664e866086af)) (q (w 0x2e7c0eb813106ae 0x11c406681630696 0x67c60b87b1154e 0x170405683a9036a) (w 0x135e1c280831a0e 0x198410f8c57051d 0xd5c26dc4711712 0x22b448084d70136)))))) (q (q (q (q (q (w 0x95c1c38b9f070a 0x1ec455380cd06a6 0xea40da819f182e 0x20c68385c1015a) (w 0x2e7c3a484da86af 0x3341a98257070e 0x67c60b87b1154e 0x170405683a9036a)) (q (w 0x226c44280831a0e 0x1d245cf425786ae 0x75c09884cd06ae 0x1ec455382570136) (w 0x6d40cf8471182e 0x58c1a585c10752 0x20c68380ad019a 0x2b632a83368107))) (q (q (w 0x2e7a041cb9f0106 0x75468340cd83b2 0x115c65f81d98852 0x95e2e083a9036a) (w 0xea40da847103b1 0xe1448441d98b82 0xd5e1368a930b7e 0x144427c8ca11215)) (q (w 0xe14414884b0c22 0x7240e6859f1a0e 0xa0c0668083033e 0x2e7c14883970532) (w 0x17041d481b5072a 0x135e54983bc8853 0x198400b825113cd 0x2a9c12b84550c32)))) (q (q (q (w 0x51c0a28a6d155a 0x2bc4529880f102e 0x334041801d0ace 0x5b419b841103b2) (w 0x96a00bc16704da 0x341c09e81550636 0x6d41ae81cd068e 0x9b404185c10752)) (q (w 0x5160b6833702ce 0x36c06e80131595 0x5640b981711a6e 0x67c3ee8347027a) (w 0x2b2a0a3c3a9036a 0x5cc0b880db01ba 0x114024825684a3 0x52c001871e808b))) (q (q (w 0x1b2c27c811e8007 0x30c06d81750146 0x229412880450006 0x194c1de85f716ba) (w 0x208c42281470726 0x17d468381d503a6 0x198432e8c17043e 0x1c8c5368aa71426)) (q (w 0x203c40b88190e36 0x2e7c00e8af11036 0x17041d481b5033e 0x59c13680cd0106) (w 0x22140b6833703b2 0x13b400b825b1136 0x29f2022c891028a 0x12bc3c688950782))))) (q (q (q (q (w 0x194c62f83bd0ce6 0x15541c9840701b2 0x2e7c1a383490aae 0x9b42e083a9036a) (w 0x5b419b81d902ce 0x1142ae801704b6 0x366448814509da 0x59c2238bc70165)) (q (w 0x1142b78d070aba 0x1f7c4d9814509da 0x19743f08a490dae 0x20c0b6833703b2) (w 0x12bc33b421f819a 0x22541e080148637 0x1a0410f86650636 0x1f7c3f08a490dae))) (q (q (w 0x9b406680830cba 0x22140b6833703b2 0x1142b8801704b6 0x171c448814509da) (w 0x47a00ac1670bba 0x1be433080db013e 0x1e5c03f871b154e 0xb842728a890f36)) (q (w 0x1db45e3889501ee 0x17dc2fc85fb114a 0x764066819f002a 0x226c442816d066e) (w 0x15c42b9855d1116 0x74c42281d51046 0x13b4022856f1a0e 0x6d42e08891028a)))) (q (q (q (w 0x16d427c8d670752 0x15742b78d07173e 0x56469b8013008a 0x5c12d80d902ae) (w 0xea4448814509da 0x1b2c1c98074802b 0x1d644e83b907f6 0x124c36b8d4709cd)) (q (w 0x10ec59785510d02 0x13041e08075075a 0x225407b8653077a 0x3340418b9f0d9e) (w 0x222c44e833702ce 0x5642ae81d3108a 0x16cc00b825b01b2 0x341c0ea80151aba))) (q (q (w 0x51427680450ade 0x5b41d481b51122 0x12bc5d540758b82 0x17dc1808cdc80ff) (w 0x33404180b3114a 0xef4615809f9116 0x22745cf86cf0ca6 0x16cc6ae807500fe)) (q (w 0x55c0ac8d37002a 0x5c12d816d01b2 0x341c0e9884503aa 0x51427680450ade) (w 0xea40da85c11122 0x11045a684e6802b 0x1e243c1872d1452 0x3c4414808508b2))))))) (q (q (q (q (q (q (w 0x2b8c1c2884b11f6 0x7640cf8b9f11f6 0x7540e9801704b6 0xcdc2e083a9036a) (w 0x514276855d02da 0x11600a838511ee 0x1d60a0813f0df1 0x177c20a823b0c2d)) (q (w 0x198432e8257050e 0x1cac3e88aa70f0a 0x3660ec801d0e4e 0x105448488031215) (w 0x1be425784f90a3a 0x39c07484f709ea 0x1d1403a80d9033a 0xeec1df83c50eda))) (q (q (w 0x59c13680cd033e 0x74c4258901115a 0x6d40ea8829010a 0x15cc0b683370752) (w 0x11432983bd0ae2 0x514276801704b6 0x541c288f70b82 0x14746af40d9973e)) (q (w 0x17d42fb831b1216 0x1f7c36b865d0d02 0x11643c08a6d1492 0x33404186cf01b2) (w 0x20a4042890303b2 0xcdc1d481b503aa 0x194c2e383bd02da 0x13b400b825b008a)))) (q (q (q (w 0xe1447b85c1028a 0x1160b38b9f002a 0x23ec485851d0d95 0x194c1de83c10bee) (w 0xa2c2fa81470726 0x2a9c22c86610cba 0x203c40b872314da 0x2140228af11036)) (q (w 0x7540e988291096 0x17041d481b5173e 0x59c13680cd0106 0x22b40b6833703b2) (w 0x13b400b825b1202 0x541c288f7028a 0x15bc63b8c16802b 0x51427680151a0e))) (q (q (w 0x59c136816d066e 0x20c1d481b5033e 0x5e60b80ac802b 0x67c57888191426) (w 0x91c1368083036a 0x1165cf83a9002a 0x203c5568c090c31 0x1b1c1648ccc81b3)) (q (w 0x13e4288890b16ca 0x1564078878e823f 0x1864060840711f6 0x28bc5568abb154e) (w 0x18443d587b1050e 0x1b5c340811f0b52 0x212c1a2847f01b2 0x72c0e481551052))))) (q (q (q (q (w 0x157c276825b06ba 0x67c022855d0ade 0x33404185c1036a 0x91c136823d0472) (w 0x222c5cf83a9002a 0x1a3c358875a808b 0xa0c1cd8d191216 0x22b447b86610cba)) (q (w 0x2b2060c9031202 0x7544148b9f08ea 0x6d42e080451a0e 0x177c55a40d98752) (w 0x67208fc8fb09ce 0x96a0a0c173013a 0x124c0a081430ab6 0x2e7c47d80f1023e))) (q (q (w 0x734276888b033e 0x74c42581d51052 0x47e1d481b50b82 0x195412d8411066d) (w 0x194c1de835715f6 0x101c1368b9f023e 0x185c30c86610cba 0x1c8c5178aad154e)) (q (w 0x206c40788170e5a 0x8e4066808315e2 0x2e7c00a824704da 0x3641d480451a0e) (w 0x2cc28e8b1e823f 0x240c36784af0952 0x20c40786d70aaa 0x2ab43ef865d0bea)))) (q (q (q (w 0x15742ab84070c32 0x13b408f856704b6 0x6d40228d07039a 0x54123826d0472) (w 0x3640668b9f0752 0x1b0c1e140b38b82 0x23ec07884e309f2 0x1b5c2fa86810166)) (q (w 0x28a43ef880f0cba 0x124c30c87d3155a 0x96c2ab8555080e 0x20c08f855d0ace) (w 0x91c1368239019a 0x13b44458b9f002a 0x341c0e9884b039a 0xea40da85c1008a))) (q (q (w 0x34641e140b381b2 0x9d41de839b08ca 0x34dc32a83370ca6 0x8f4122819f02ae) (w 0x7544148903173e 0x54059833d027a 0x74c42580f109ba 0x6d42e080451a0e)) (q (w 0x198208fc88b0752 0x1cb43918aa70282 0x506578881b102e 0x3c408f825b0642) (w 0x9b40668083033e 0x2e7c123823d0c8a 0x734276888b0d9e 0x74c42581d51052)))))) (q (q (q (q (q (w 0x6d42e080451a0e 0x2cc19e813d01b2 0x1b5a08fc0150752 0x26ec3ef880f0182) (w 0xd5c30b87d3155a 0x96c0ab8be31a6e 0x20c2b985670ae2 0x8f41228239019a)) (q (w 0x20a40e684ed04da 0x6d40e9884b03aa 0xef419f833d01b2 0x47c47d86530b8e) (w 0x2cc2e080451a0e 0x2e7c1d48015048e 0x94414586608183 0x205c0768723154e))) (q (q (w 0x30457881411036 0x212c06c80b3027a 0x7540e984ed1052 0x24040228d07039a) (w 0x67c44588f7115a 0x33404185c1036a 0xea400a824704da 0x3cc1284045973e)) (q (w 0x7340e984ed108a 0x67c2e085a71a0e 0x221444883a9036a 0x135a059c3851136) (w 0x3dc44a865317c6 0x74c2ab8845067e 0x15bc2b38d0704b6 0x5412381b50b82)))) (q (q (q (w 0x1141c28b9f0752 0x155a060c55d0b7a 0x157c12d80d982aa 0x30427681cd1a0e) (w 0x101c14580b30aba 0x284c30b86190cc2 0x20643918aad154e 0x6d440d880f102e)) (q (w 0x8e406680830b82 0xea400a824704da 0xd12059c045173e 0x96c0aa855700a6) (w 0x7240e68d070abe 0x8f40da85c106ba 0x15741d48b9f002a 0x5a465382e280a7))) (q (q (w 0x171c18d809f0a3a 0x3dc44a8653077a 0x341c12d81d3108a 0x14c276856f0ace) (w 0x6d457886d70d02 0x8f406680830b82 0xea400a824704da 0x14e0228385173e)) (q (w 0x2cc060c8110159 0x17040da809b00a6 0x1141c28b9f0752 0x206c39181708167) (w 0x15bc0898af10222 0x73c68384ed108a 0x2cc41181d50396 0x20c2e081b5033e))))) (q (q (q (q (w 0x54123826d019a 0x1141c28b9f0752 0x169c21a80408167 0x20643918a1302ea) (w 0x143c28481111036 0x15bc08980f315e2 0x73c68384ed108a 0x6d40cf81d50396)) (q (w 0x9b406680830b82 0x2e7c1d48015048e 0xe1444d88851122 0x10605980c3008a) (w 0x1044076c16d066d 0x7407980030223 0xe1406188851122 0x2ab430c8049008a))) (q (q (w 0x8e40208053101e 0x54123826d019a 0x2ce0598b9f0752 0x6d40e981291a0d) (w 0x1141c285c10752 0x30c05988448187 0x10402988191426 0x3282020c045070a)) (q (w 0x229437a851d050e 0xbdc17c830105fe 0x20c2718ac9112a 0x226c4428891019a) (w 0x208c5cd87190082 0x43c0eb8045070a 0x14e1d481b502c6 0xbe417f811901e9)))) (q (q (q (w 0x2b2c143825c8167 0x28c33040f38dea 0x1c6408e8175014a 0xa2c07940a38e42) (w 0x59406e81170156 0x14fc02980b30146 0x10444d81b5033e 0x2a9c40d87210e22)) (q (w 0x10343778823102e 0x2ab430c8411010e 0x8e40418af1101e 0x54123826d019a) (w 0x1bcc3858b9f0752 0x1141c288851122 0x1db4301865e80a7 0x5c412880df0516))) (q (q (w 0x6d40cf840d00a6 0x205c55387211136 0x2bc44078aad0c32 0x9b406682390106) (w 0x2e7c1d48015048e 0x224444286f91046 0x2bf2029c045070a 0x19c145841703b2)) (q (w 0x14c001817304a2 0x67c00e86f90ef2 0x226c4428891036a 0x186440b8aa70e42) (w 0x20c578880f155a 0x91c13680cd0472 0x208c5cf83a9002a 0x1162001c045070a)))))))) (q (q (q (q (q (q (q (w 0x197404e86050bbe 0x105c1f181d90cc2 0x15dc3e487790772 0x155c38386fb0aea) (w 0x19c17c830105fe 0x28c12d813d00ca 0x36c65a817102ea 0x221444e819f0006)) (q (w 0x1e1c39080411136 0x101c30b8817154e 0x2bc44078aad0c32 0x9b406682390106) (w 0x208c5cf8015048e 0x43c0eb8045070a 0xe1d481b502c6 0x126024806302e5))) (q (q (w 0xfac00d82df1591 0x7a432e875107ca 0x292414580a7013a 0x19c0188817154e) (w 0x14e0608afc8037 0x11c06f80dd0036 0x2214448817302e2 0x2a9c38c80411136)) (q (w 0x18640248003102e 0x1704578880f155a 0x91c13680cd0472 0x20c3908b9f002a) (w 0x208c1d481b5033e 0x52a00dc045070a 0xbfc397871d0222 0x59403280a305f2)))) (q (q (q (w 0x226c442826d003a 0x67c3908049070a 0x11e00083a9036a 0x11f432e85f91a95) (w 0x104420683370ea2 0x1cbc0f4871d0296 0x224400e828b050e 0x374029889b110a)) (q (w 0x6c023817501be 0x208c02480030002 0x1141c281b5033e 0x205c55387210082) (w 0x2bc44078aad0c32 0x33411c85c10106 0xea400a824704da 0x5c6834001973e))) (q (q (w 0x6d40cf8b9f03aa 0x169a001c5c10752 0x734683801788fe 0xc411800109da) (w 0xea42e081b5033e 0xe6a000c045070a 0x166c28888a502d2 0x73421488231a0e)) (q (w 0x6d40cf835d0396 0x2e7c00a823d0b82 0xe02283850752 0x6e1cd82831941) (w 0xcf42ab843b161d 0x33404181690036 0x5411e8247048a 0xea40228385173e))))) (q (q (q (q (w 0xc6a00dc5c10b6a 0x171c672809f0d02 0xc0444a8653077a 0x13e400d88a50a0a) (w 0x54123826d0106 0xea40228385173e 0xa1c4fd8d66808f 0x37401a875103d2)) (q (w 0xc045b681210246 0x91c13681b5033e 0x22445cf83a9002a 0x1141c2889b110a) (w 0x1f7c26640358082 0x2c0455681d9067a 0x106c2498619066e 0x225422784e3080e))) (q (q (w 0x16cc28e8b150a5a 0xd445281690036 0x7544118073008e 0x159c2b88d0704b6) (w 0x42ae856f0ae6 0x3340da87191736 0x191413682450472 0xea400a8247047a)) (q (w 0x227436785c1173e 0x13b40208045070a 0x5a417140018006 0xe145cf823d0b82) (w 0xea42ab833d008a 0x17dc1de401b802a 0x229418086b90ca6 0x341c12d80470036)))) (q (q (q (w 0x15742b785670d02 0x186457886d7080e 0x440387d71032 0x334041800309da) (w 0x54123826d0472 0x1141c28b9f0752 0x6c01a88a48003 0x208c2b3825b008e)) (q (w 0x6d40e681d509da 0x1edc38d8045070a 0x2ab430c8431080e 0x1a042ae82390f56) (w 0x2bc406686d70986 0x9b400087ad1492 0x2e7c1d48015048e 0x13b2001c5c10106))) (q (q (w 0x157c2b7825b01b2 0x101c2ae80031a0e 0x2ab4524861915e2 0x20c00087ab0f5a) (w 0x91c1368239019a 0x65cf83a9002a 0x13b43d6856f18c1 0x74c0e480c31a0e)) (q (w 0x1141c28001108a 0x20c00a824704da 0xea42e08b9f036a 0xd6414e880c8003) (w 0xe1ce83a106b6 0x67c0df8823111e 0x74446860d12be 0x6f40018822802b)))))) (q (q (q (q (q (w 0xe0df888f033e 0x1d7a00dc4251675 0x2bf201acaa513c6 0xd940c94041939a) (w 0xd02022c349068e 0x18a2023c361054a 0xa740c940499852 0xabc1a140538536)) (q (w 0x1960a6834080c7 0xa4178406786ba 0xbc2039c2af181e 0x20e01482070326) (w 0x1d7a043cb5915f9 0x2cec44b409d8416 0x13a420384110ebe 0x2ab422386150212))) (q (q (w 0x184c00e888d1366 0x11b4142876c813f 0x28e602865d0cbe 0x20340c9831305dd) (w 0xd344f540a5913a 0x295c57e88970fd6 0x13ac08640a788ea 0x1b1c63784468157)) (q (w 0xd0c3ef864f1366 0xa4c03188230ff6 0x224c11e828304ca 0x194c00e888d0caa) (w 0x11d451688228167 0xf043e3878708b2 0xb9c6528895088e 0x17d400e888d055a)))) (q (q (q (w 0x1d7a060c07b113e 0xd2401180cf00aa 0x2dfc06080c385ea 0xa0432784a70d8e) (w 0x183c1ff83f50166 0x8f432a86531126 0x7444685f51112 0x30c44640b383e2)) (q (w 0x1bfc57e40c1803a 0x11d414681c1114e 0xd1c411834b06ce 0x223411e80550112) (w 0x319433640c3803a 0x1f7c4d98abb088e 0x208c23a828d0cc6 0x30c3af80270116))) (q (q (w 0x30415082ad05ce 0x4c44518a93108a 0x22845bf888f05ee 0x193c253870f0d8a) (w 0x224c11e889f0502 0x30e00e888d0caa 0x2f1442289e51131 0x111c09884f90a42)) (q (w 0x26cc50986c50d86 0x1fec3ef87e90c9e 0x99414980631046 0x2cc44e80c30506) (w 0x223432a8893047a 0xd346a140c3803a 0x1a0437388a70f3a 0x2ab455d838f0cd2))))) (q (q (q (q (w 0x3363f587df0ec6 0x169c44b85791131 0x22543c28a130f6a 0x19a427987f30fea) (w 0x157439b86810d7e 0x2bf445386eb0dce 0xb9c42281c1019a 0x7dc17b81310662)) (q (w 0xa842e0888f03e2 0x33623a88a30b7e 0x2264296858b0901 0x13e43fa8a130b46) (w 0x157434086cb0cd2 0x17dc37586e7114a 0x2bf433188a70bea 0x36645085bf113a))) (q (q (w 0x1b9c56680b30d89 0x1f7c55d86690d02 0x16fc23a80cd01b2 0x228444f88930542) (w 0x194c32a8343068e 0x208c13482830c9e 0x170403188a30526 0x2234132823d0522)) (q (w 0x2a2c13b80df803a 0xf041ed889481e7 0x1ec02a84590ebe 0x12c42f140f588a2) (w 0xa0413381fd13e6 0x19b4340849301ea 0x1f7454982a10cd2 0x17743278343068e)))) (q (q (q (w 0x7444680631146 0x29b44d98abb01e6 0x2a2c11e85c108ea 0x22079c01d111a) (w 0x3643af831d019a 0xd1c3ee82a100aa 0x227413e827f0182 0x17d460f86610c56)) (q (w 0x2bf44538cb71146 0x129c2e0864f1142 0x198c2fb88a51516 0x223423a888f051a) (w 0x12f41f440cd803a 0x203c35986b50cce 0x2ab44dd8ab70fbe 0x2a4c2fb86170fa6))) (q (q (w 0x18b444d88851122 0x29206cc8a31142 0x29600e888d063a 0x222207acae90dcd) (w 0x17c432b4111847a 0x23342fe82f50cfe 0x22642bc815d019e 0xabc462817b0702)) (q (w 0x18fc07a8681033e 0x90413189ff073e 0x211417b823d04be 0xc64452830f0262) (w 0x45e00e888d06b6 0x4662e587370dd1 0x13cc27b83f3160d 0x57415f8888823b))))))) (q (q (q (q (q (q (w 0x2d3c0bd87dd16c2 0x3d4134839f0dd2 0xc3c406835b00c6 0x47e18c801d111a) (w 0x227c1dc83d50be5 0x1ae43af85f50bee 0x225c4dd81590afa 0x22642d28ccf0f5e)) (q (w 0x47444a8505023e 0x211417b889d0dd2 0x228c3ee88a50262 0xb9c172813d0792) (w 0x9a41cf819f0c82 0x2d3c1a1811901ea 0x20341ad811700c6 0xc6400e888d061e))) (q (q (w 0x16d43f38d5c823f 0x1efc1c0889903aa 0x47c34086750dba 0x3d4134839f033e) (w 0x211417b811700c6 0xd6c18c88a50262 0x74446830f101a 0x90c03187a6822f)) (q (w 0x19445b8411f86b6 0x12745498897113e 0x1ff455d866b0cd2 0x13cc44a85050d6e) (w 0x1efc15082e70232 0x18c5a783431146 0x1ba432082630d02 0x47c08b855d0c7e)))) (q (q (q (w 0x2294098884505ee 0xc3c406835b0632 0x227a08bc01d111a 0xf2466f811f891e) (w 0x22341ad806305ee 0x4446a48319003a 0x2234187880d022e 0x2b3406c4111803a)) (q (w 0x29467688a51146 0x8e411e827b0326 0x1b3c00e888d113a 0x194c44f84a70c9e) (w 0x2262052c1111516 0x204c2d48895161a 0x102c57e8455071a 0x13e43b6842d08d6))) (q (q (w 0x17e42fd86c30df6 0x284c3ef80a30bea 0x185c3eb8aad0f0e 0x228c54986890d16) (w 0x224444e868116fe 0x2a2c447889b110a 0x223466f88a10c5a 0x28e17b86cf003a)) (q (w 0x1b5c150834b0685 0x2ab455b880f0cd2 0x3662df86170fa6 0x5643af820b0a19) (w 0xa342088823112e 0x1d8c556838f0c32 0x219440d880f036e 0xd9413280d70dae))))) (q (q (q (q (w 0x18c5a58b690696 0x223405180d91146 0x4c442282f7003a 0x194c44f84a7111e) (w 0x228431686551126 0x28e1278a8b0c9e 0x225a060c0c10501 0x82c3af815909fa)) (q (w 0x21944078a1b0182 0x4f424980d70dae 0x2da41a5836504ca 0x223415780631696) (w 0x228431684a7003a 0x4f40b740d98c9e 0x30b4021834901ba 0xa34025840b0542))) (q (q (w 0xe3c30a86690512 0x1d8c3918aad1576 0x219440d880f036e 0x22141a583650dae) (w 0xbdc00e888d1136 0x93c3168131108a 0x33404588228087 0x1fcc15f8aa70ebe)) (q (w 0xb9433480df0502 0xd0c1a387dd0542 0x3644518a930086 0x2284447801d111a) (w 0x224c329889f0c9e 0x10e0518a8b0caa 0x208c0e0828d014d 0xafc03d875f0116)))) (q (q (q (w 0x1f7417280df0502 0x744468343068e 0x223c098884505ee 0x1954449864f1142) (w 0x10b458a40a39516 0x1bec089876d1132 0x1b0c2fc85fb09f2 0x227417280b30186)) (q (w 0x2a2c44d88851122 0x6dc127862d113e 0x29e4478131108a 0x1d7a061c56714a5) (w 0x30c44b815902ae 0xd24060813d0416 0xd941328865014e 0x1a2434580a30696))) (q (q (w 0x10c3408b7f1146 0x2946798cdf101a 0x1954450889f1126 0x223432784a70ca6) (w 0x44454582f7003a 0x141464240438d9e 0x2961b3880c8147 0x3cc3ef40a785a2)) (q (w 0x1d7c0458823019a 0x227c06f8267057e 0x8f43298893068e 0xab417281930caa) (w 0x29c0888a8b113a 0x744468043114e 0x203416989fe819b 0x3341a1823d048e)))))) (q (q (q (q (q (w 0x2a2c02188a7014e 0x10e00e888d0222 0x954053c4611129 0xbd406780e70ebe) (w 0xbdc00e888d068a 0x22941128131108a 0x224c329889f063a 0x10c18a8a8b0caa)) (q (w 0x2a4c67189fe819b 0xa841578cdb1146 0x744468245019a 0x227c2fb864f05ee) (w 0x2a2c18e88a50ca6 0x2b72066c043062a 0xa843238cd90892 0xd0c07a88a31526))) (q (q (w 0x22340668cdf00c6 0x7c40f982f7003a 0x227c2fb84a70c9e 0x2a2c18e88a50ca6) (w 0x16d2066c043062a 0x104457b8bbf0a6e 0x10fc2ab88970976 0x1b8c1d683b3088a)) (q (w 0x224c450862b0c8e 0x446452889f0bee 0x45e28283c11729 0x15e45098c171131) (w 0x132433684bb0fea 0x45c44a8af70926 0x1a0408886e50aba 0x228c54981b719b2)))) (q (q (q (w 0xab4173833b10ca 0xa041b482a1055e 0x744468cdf0182 0x7c4098884505ee) (w 0x193c447822b044a 0x17dc32a8893094e 0xc744528653113e 0x33402183151516)) (q (w 0x29c12a815a8183 0x91419c82f501ce 0x227c44980cd0182 0x2a2c45286530caa) (w 0x10c1128315063a 0x211417b801d111a 0x130405640438262 0x29e0218b9f0262))) (q (q (w 0x2e7c11e81691ace 0x7444680430b82 0x221c2a584b6815b 0x1a5425386e90cee) (w 0x29c1de40c1865e 0xadc06083270ca6 0x33cc1a383430fba 0xe4c5cf8131015a)) (q (w 0x445385c1036a 0x29e00e888d0086 0x341c374858f02b9 0x28644e28673095e) (w 0xef419b8d3703b2 0xadc329865500aa 0xd1c1a187dd0502 0x67c5cf82f719e6))))) (q (q (q (q (w 0x17040da8393072e 0x341c2d78d30815b 0x3060cf855d0702 0x26ec35b84f91755) (w 0x96c20886190fa6 0x10fc57d89cf066e 0x18fc3158647088a 0xbdc68d8d370182)) (q (w 0x22840538131108a 0x44538cf90d02 0x10c2e081b50726 0x19d2060c01d111a) (w 0x33667c80f518fe 0xcfc2e582b30181 0x33e41228239114a 0x229c0988ab3048e))) (q (q (w 0x2e7c0da83930002 0x7444680430b82 0x144423f89c68183 0x7344118d070223) (w 0x4c442282f70396 0x10c0da819f0b82 0x2f8a094c01d111a 0x5065cf815d094e)) (q (w 0x50400380cf1a29 0x4a412280c1068a 0x2b41238cf90d02 0x4c45598845014e) (w 0x6d41c98001114e 0x7444685c1173e 0x332060c043114a 0x33e4060812985a6)))) (q (q (q (w 0x229455980ad048e 0xe4c5cf8131108a 0x170400e888d036a 0x29c0218001114e) (w 0x1540bd815c815b 0x1f7414086e90636 0x8f45a78695094e 0xc9c191816902d6)) (q (w 0xe4c1cb8b9f015a 0x445385c1036a 0x29c00e888d0086 0x5ec002815c815b) (w 0x1f74374831b042a 0x2d3c34a84a70ca6 0xc8c0b4816b047a 0x17040da8393173e))) (q (q (w 0x22340218001114e 0x2b411280a7003a 0x2acc699832e814f 0x229c0568225014e) (w 0x2e7c0da80010726 0x223409880430b82 0x9d46974043803a 0x17040218001114e)) (q (w 0x29e5cf801d111a 0x33e2056c54d0589 0x29c5be80c18c9e 0xa546b68ccd06be) (w 0x223400088a71a5e 0x2e7c2e08043003a 0x1a7c26786c6814f 0xeec26f8d3e8283))))))))) (q (q (q (q (q (q (q (w 0x284c2f085430b4a 0x1fcc3fa89d50efe 0x227c4518a930cd2 0x18c36585f5091e) (w 0x10c00182a1014e 0x19a20a2c01d111a 0x224c55d86511a8a 0x8742d284110f56)) (q (w 0x124450814509f2 0x112400186e70d02 0xee443280ad112e 0x228c44e8ba51486) (w 0x157409e83430542 0x22341a380630e6e 0x10c0538141003a 0x1eac5498ad4828b))) (q (q (w 0xc05685a50092 0x228c1a3804302c6 0xd0c15080a700c6 0x51e2ae801d111a) (w 0x127444781c5017d 0x16140bd8897073a 0x1a0436e814710ca 0x14cc3628895108a)) (q (w 0x10c27c83ff0a42 0x4f405380631146 0x157400e888d068e 0x82c06f40bf828a) (w 0x1d7c1ce82711516 0x22340a8817b02fe 0x37e0538043003a 0x14044228101026d)))) (q (q (q (w 0x5643af84ef112a 0x37c4328597028e 0x100c34086dd0326 0x1b2c363860b07ea) (w 0x1f7444e889f017e 0xa9406580630e6e 0x7444683470686 0x168402180a70282)) (q (w 0x75a05fc145075a 0x1dd40bd80cb80a6 0x14cc3298a8b073a 0x51405f86070d96) (w 0x29c021889d0b42 0x7444683470686 0x2a4c208831e817f 0x119c02488931142))) (q (q (w 0xfd434086dd113e 0x1b2c36383fb0c0e 0xb140ae852d00aa 0x15e4512858f112e) (w 0x22742ae80bf1132 0x29c03188a30086 0xd1c09e83430542 0x2fe00e888d0fba)) (q (w 0x1a7c3758c4d0655 0x224a06fc6cb0dd2 0x2a2c55386551712 0x8bc3348d2f0fe6) (w 0x190431d81931526 0x10c00e888d113a 0x18ac15088a3014e 0x2a9c5c441458bea))))) (q (q (q (q (w 0x19a432a87f31126 0x18f43878a931516 0xee4305819304d2 0x17d406f8899028a) (w 0x228c021889d0d96 0xd0c15080a700c6 0x18ac374869f0d02 0x7444680bf0dd6)) (q (w 0x285c54540df913e 0xe740658774828b 0x2b945d48897028a 0xeb42908533112a) (w 0x228c3ee8343113a 0xd1c09e80a700c6 0x168427c80bf0dd2 0x223443280430006))) (q (q (w 0x15ac57540cb803a 0x169402584710ac2 0x2e0430a86170b52 0x1fd45538adf1426) (w 0x228454986690fe6 0x32c1dc842d0c76 0x226c448889d0006 0xd0c15088a30086)) (q (w 0x18ac374869f0d02 0x18c44f80bf0dd6 0x219400e888d014e 0x119a001c0df09f2) (w 0x1402a889307c2 0x228444b815d0efa 0x18ec22288950a4e 0x2c5428e852d087e)))) (q (q (q (w 0x37c27c80031132 0x18c4518347113a 0x1bac31587dd014e 0x227c00e888d017e) (w 0x224c1e084e68007 0x22542338b9b093a 0x8c084802b0fea 0x2a4c179866901ce)) (q (w 0x190431d84450106 0x74446889d087e 0x32e45180a70086 0x1b2a012c02518b1) (w 0x119a06fc3fb07f2 0x3cc4114145879e 0x9bc3ef870f0176 0x64c44c8b8904d2))) (q (q (w 0x17d43058403189a 0x37c012862b0d96 0x5443af80cb0772 0xc2c18897068e) (w 0xa843758681113e 0x1f7444e80630686 0x223405f86e90d3e 0x3ce02180a7003a)) (q (w 0x12745fd8c7d0cd5 0x3cc27c8c19112a 0x1d7c06588a3113a 0x225c3ee834702a2) (w 0x1a0444f80030b06 0xa8405f86eb0dd2 0x7444680630686 0x34942a340f3814e)))))) (q (q (q (q (q (w 0x51444a8407093a 0x37c07988930132 0x1d7c06583b9004a 0xc2c18151112e) (w 0x228c021889d113e 0xd0c15080a700c6 0x1bac3ee8347027a 0x2fc374869f0d02)) (q (w 0xe247801d111a 0x2fe0018653137d 0x113c44b83350919 0x16402680890aae) (w 0xa0432a80230ebe 0x8bc36f86e10772 0x1b2c36384a50c16 0x34419d8c0f113a))) (q (q (w 0x26fc10182ef05e6 0xc1b18367101a 0x10c053801d111a 0x147444c404d817e) (w 0x26cc50984470b36 0x6ec3fd87df0fd2 0x1d7c0448823051a 0x195432780231126)) (q (w 0x223c2fa822f0502 0x303c1b4886506be 0x80c17782f301a2 0xd8c1b3880d137e) (w 0x29c00e888d0006 0x13427c80bf0086 0x226428e88948197 0x284c22c859b1026)))) (q (q (q (w 0x19a43f987f50f0a 0x208c54984750376 0x228c03d80890c9e 0x14c408640f389f2) (w 0x166c44c81458a3a 0x19a40dd87f51426 0x193c14b8a931046 0x223c3af80f30502)) (q (w 0x228c1b4886506be 0xa8417980d1181e 0x20344df820305de 0x74446836306ce) (w 0x13427c80bf113e 0x10c06586c50d02 0x225a079c003014e 0x2b9454981790aaa))) (q (q (w 0x228c084864f112a 0x39c00e888d181e 0xbbc15082f301a2 0x224a0a3c043014e) (w 0x1b840a3865501e6 0x13427c80cb0d8a 0xbbc19d80bf113e 0xd9c4df880d0406)) (q (w 0x74446800306c6 0x1382001c0a70086 0x223460782ef054a 0xc0538043003a) (w 0x1d5415784c4809b 0x14c4362810d05e2 0xa9435440bf8a3a 0x36440640cb855e))))) (q (q (q (q (w 0xc34088a7098a 0x80c3628b7d014e 0x10c053804d1112 0x27ca026c01d111a) (w 0x313c14040f3841e 0x9407988890ca6 0xffc35d80a70086 0x27c3ef40f3809a)) (q (w 0x208c31684750cba 0x193c04488a11526 0x227c307822f0502 0x10c60783ff0bea) (w 0x27e00e888d014e 0x2cc04f86091019 0xc45386551126 0x3cc3af804d0d76))) (q (q (w 0x10c17782a505e6 0x222400e888d014e 0x11e0a88046813f 0x222435d80431915) (w 0x13604f80a7009a 0x1aa204fcac30bc5 0x2df41d7880d01b2 0x1b2c363860f0d02)) (q (w 0x10c00e888d0ca6 0x13400188a7014e 0x1fcc4ea84468167 0x2a4c26586691ab2) (w 0x224c2fa86810d52 0x193c36586c7113e 0x228c15086530caa 0x7cc1018c0f05de)))) (q (q (q (w 0x10c00e888d0166 0x22240268003014e 0x127c104880c8007 0x223444e835b06b2) (w 0x1360538043003a 0xbc4059c0cf0691 0x223400182ad01b3 0xe0538043003a)) (q (w 0x3ce2b38b6b18c5 0x29645383630149 0x29c156804301b1 0x3ca06cc01d111a) (w 0x27454540f3893a 0x74446835d02a2 0x159c6b2409d814e 0x274432813d0696))) (q (q (w 0xa43af8159112e 0x22341a480d905e2 0x29c1778889003a 0x222410180a50086) (w 0x10c00e888d05de 0x224411409d814e 0x296141828d0502 0x208c3fd8475147d)) (q (w 0x30b20a3c07b0112 0x186c30a83030c62 0x1f7c3b18aad071e 0x208c0dd87fb0fd6) (w 0x22140a38281052e 0x85c00188a51136 0x7432a8893007e 0x51e0538203014a))))))) (q (q (q (q (q (q (w 0xa5c03c85810aad 0x211203cc28100c2 0xe3c2238309020a 0x1fac3ef87631366) (w 0x22441181bb0ff6 0x101c208889700f2 0x193c4508a93028e 0x219432a8893014a)) (q (w 0x744468bed111e 0x227c2fb80a70406 0x45a03cc003114a 0x225418488931526) (w 0x42442286550c9e 0x227c03c875f006a 0x223c06c8003114a 0xbcc00e888d17da))) (q (q (w 0x194c05382030086 0x22741b483670326 0xcec05382af0696 0xd600e888d013a) (w 0xbcc1d0819f0271 0x22741bc8cc9006e 0xd2c06c80030086 0x223405382a5055e)) (q (w 0x1244504037803a 0x11d4467862b0c5a 0x29402c80891046 0x1e606c83a51126) (w 0x1e4052c0250ebd 0xdc1ae8079911e 0x229c1a5804303e2 0xabc4518035159a)))) (q (q (q (w 0x2234053809d0006 0x1e201bc0d9003a 0x227401b819306b6 0x229c1a580d90086) (w 0xabc4518035159a 0x2234053809d0006 0x18b41c84037803a 0x227c14188a100f3)) (q (w 0xdc32982810c9e 0x2b3445382a1114a 0x27415788a3006a 0xc00e888d014e) (w 0x27542fb85e2806f 0x193c54986690fe6 0xdc0fe820d113e 0xc4528035159a))) (q (q (w 0x27415788a30542 0x222400e888d014e 0xde2fb851e806b 0xd644068209113e) (w 0x29c00e888d06b6 0x27634181fd0696 0x12c201bc683006d 0xd454e41178006)) (q (w 0x4e600e888d014e 0x7444680350685 0x33413480f4828f 0x56e66488888297) (w 0x10c1cd80d9113a 0x4e60a38139006a 0x193c5454163911e 0x64383807082cb))))) (q (q (q (q (w 0xe442f18ad70c62 0xe2c181830713aa 0x2a4c3348cd90fe6 0x58c1c381651142) (w 0x221408b81470542 0xc45282db1136 0x29c01a80631146 0x292038c01d111a)) (q (w 0x296053804300aa 0x17aa038c071023d 0x56444a8897093a 0x82c175875f15f2) (w 0x46444982810aba 0x1954052814b0dd2 0x17dc152868101b2 0x59454988a1114a))) (q (q (w 0x2a2c329889f0686 0x1c456683470272 0xc05380631146 0xe01a801d111a) (w 0xbc401480cf0ebd 0x223402d833f05de 0xc0538043003a 0x13404e88a4806b)) (q (w 0x2262038c8a71146 0x1a0427c80bf002a 0x1c44b286791496 0x1d7c12488a10b8e) (w 0x229c1a582f10052 0x8241ae8865137e 0x2a2c1ac880d0452 0x22341a2826104f6)))) (q (q (q (w 0xbbc0018035003a 0x152200ac043014e 0x13435388a50f1a 0x18943268b691126) (w 0x34c1258845112a 0x540058aa5020e 0xd644068209113e 0x39c1308a8b137e)) (q (w 0xbc41a281fd04f6 0x10c00e888d05de 0x5601a8003014e 0xe6c12f80530935) (w 0x13619c827b1516 0xce4152815b0735 0x22340018015055a 0x10c053889d003a))) (q (q (w 0x101c2ad889680e3 0x139c30d8493093a 0x1f1c3e08b9b0fa2 0x8dc1e085f50bc2) (w 0x42400f8a93112a 0x64c450889f1126 0x9d4329865507fa 0x1c4545823d048e)) (q (w 0x228c02682f301ce 0xd400a82af0672 0x10c00e888d113a 0xe0018239014e) (w 0x64a00ac10705e1 0xd617882f30412 0x1b62021c3390735 0xec2026c543167a)))))) (q (q (q (q (w 0x1314365407189c2 0xc9c304809d8d8a 0x16dc1168186814b 0xe8205fc1d30742) (w 0x19a206cc32503a6 0xc741f6411798f2 0x1884125411f8626 0xd1209cc2630ca6)) (q (w 0x2f545bf414786c6 0x16c02f8afa82b7 0x34007884682c7 0x5a642c800910b2) (w 0x3c00680090ee5 0x8f43ee416d9316 0x3c00481e282df 0xc541f686ac82e3))) (q (q (w 0x2445c41738632 0x5d64a8800f001a 0x25aa0bcc6950d89 0xd0a0bfc94f0822) (w 0xd7c373418786be 0x6f64e5866c8377 0x3be07d80ef10a5 0x3400780091181)) (q (w 0x2234078891481f7 0x3c447d41bf909a 0x20d2077c0ef1096 0x3ea0e0c1a9035a) (w 0x243b240fb92f6 0x81e4c3800d001e 0x1aa10ac36d0739 0x12bc61f406b801e)))) (q (q (w 0xfd41ff89a8843f 0xfc41fc89a8845b 0x7942118d58846f 0x26a433d85e901a2) (w 0x31b426a888700fe 0x87c57d822d0772 0x8ee25785551636 0x78a121c2ab17b1)) (q (w 0x325a07fc0ff0206 0xdfc00142518c12 0x176c2eb86c284af 0xf04208899484bb) (w 0x18a13ec45908ae 0x13fc35b0482 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491069),(1,30),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,968375087236792467),(11,1585320401322639377),(13,1058466323049701515),(14,59),(18,101167351849095),(25,9298172429181195329719),(26,69823878640316744065187990),(27,37783396492995787353456678),(30,5050852365374812762992500056113287),(32,1715940184686198832),(33,7121285486749288890539),(34,68915671624569631903293594),(35,6899906541816393212043),(36,1090000867967975594),(38,7708172377343631389729685710012442),(39,1117025763930816617),(41,68915893003520062491336849),(43,783720353071489158),(49,1094478076094898346),(50,6936818042713054355603),(51,7121285483450149871763),(52,69521647212432485109850214),(53,8929251051358054056050),(56,623997044361371742119478616244),(57,1094477526137757831),(58,123615100178952994481725446),(59,128108541313191),(60,309521584107551009145864208432),(62,2535566143502921843324469391835153),(63,1094495120471548039),(64,1135043461781430389),(65,68915671629080378624761991),(67,1589839395119824944),(75,113261375783055),(76,9187568539678377894089),(78,9298280542513306992820),(79,35063091988392191935791142),(80,133605763907758),(81,103367622207080622914215958),(82,76171514204268461733347497),(83,1490974),(85,8006783227888810475654),(86,66800641758581733673107611),(89,842270998262898835),(91,123708749971630),(92,138553499066542),(94,1121523865061089449),(95,8302007716804031750297),(96,1139544858761224364),(97,37782879876059936380395546),(98,116009685147786),(100,73450729886136926427553966),(101,9298262511619103187123),(102,76473708765685620539818156),(108,1013416030842986649),(111,136903225057464),(112,69520060747404500412448832),(114,2170443156859309796560849382588430),(117,1116991675178483832),(118,1491022),(119,963870386016215063),(121,309521584070549423609386082330),(122,9335169527061367193780),(124,12618090908207934595091),(125,1008905284121591904),(127,968367938397724810),(136,36574286124847585479041041),(137,37782916796574629366071325),(138,76171477310752275358351477),(139,37783212025555599678210098),(140,76473708765672976156090523),(142,8412710711340798935190),(143,1121521114201645228),(146,2170413444786730174670787164913670),(148,626472622319213121990771024044),(152,1515673),(153,702614870398582801),(154,7121276479000144109688),(156,130307631440010),(157,111230473428308991383437360),(160,1139547609755197624),(162,9187491977930661314694),(163,1139513522210095258),(164,309521584107551006946103066684),(165,76473708765685620539818161),(167,707150362641645626),(169,995390086119030925),(173,73450582312183786861117594),(175,37782879903086481141661713),(176,12885540928),(177,1094495120404078731),(178,1925312),(179,1925302),(180,810742502202212376),(181,1089974476131958952),(182,1053941280395296874),(183,846779546028318867),(184,8412526040113959207050),(185,623995229164649726271867469996),(186,927840490828922958),(188,1139547611231748280),(190,4340945744509329376183600873127950),(191,8265123242997524987979),(195,1139516821147631786),(198,12765628834200420999194),(201,8412557571359201657000),(202,130307229155533),(215,123158188392481),(218,12550848672),(221,1139544861982597307),(222,1562812299193499698),(223,963872585039691799),(224,1008885483583037465),(227,564568667813847565138505597096),(232,869298644482113704),(236,12214476879),(238,2268352339660451890939053325606752926706107784534572679193),(239,58337570707452373950128295),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,14905419600110310195234),(245,92918531571846),(246,95117554827398),(247,99515601338502),(253,846779546028163211),(255,1324087979945549830),(256,38386042613893747362353507218743590926),(258,788223404620783751),(259,1035926881885814886),(264,574474002033400409435051335854),(265,1121530462130938039),(266,1139516820946329760),(270,29319808829433623911571482),(271,8966144560948835467414),(272,68915413320611904489603206),(278,1094502817254269129),(281,58654720914826119164822621346211315741),(283,1094495120404390089),(285,8966167083895043580058),(289,1139544311555645621),(293,1053937981860438154),(294,1053944578930204810),(296,1121523315305357481),(297,247606446115881701447854997514),(298,968374537145409671),(299,65),(301,14631223386),(302,16711983320),(307,465521978879489530049099808910),(310,15704965226),(318,827014676888993628745944915982),(319,8965986917367544127627),(337,68915893012521213693763723),(339,8965946382771740352687),(346,9335174031210683580598),(347,1089971177462849682),(348,9298249001915302977622),(349,1121502422705234089),(355,130870499888155476302905364),(362,1121520015226929305),(366,1013428126947156118),(381,1116976274834137143),(382,8560262133286209257536),(390,123705796304977),(397,1099011914909573335),(406,12322888959833724805134),(411,13825917006),(423,13355924648408021327914),(445,963853893275631759),(446,119859653820506),(448,36574286124867378299011097),(456,299616552599068435315392135216),(465,1121502422637977753),(467,282280555275775397087943393298),(468,1523894),(469,1103500670391722134),(472,1121523865061171383),(475,1139531116543705242),(478,15436529766),(483,990912328639144093),(484,16242262243),(485,285871253210500892129143391648808586944534),(486,31133418919791602167971862),(491,1040450275608510671),(494,977398780709625990),(499,1693419988130259000),(502,124806650757288),(503,36573806428446221117038606),(510,6936818041062713122950),(516,1094492920239800467),(519,9150404751430072582169),(521,1135041812513841332),(524,13577366647034503503951),(526,8412728729038313152669),(527,64685316699636716562219159),(528,5111783788315420777692592915284168),(533,1053963822531436699),(535,4624867291011779376985480034050182),(537,869297544769167533),(540,1049431082355728518),(549,846779546229465235),(550,1058448728716075162),(553,9150566931049000927325),(558,9039773892012980691111),(560,36573806464478318751326230),(562,2089306092920087586909012038434833),(567,23878978378214063772672014),(571,1860030631871299598),(573,837768498281513018),(577,1026944424327389391),(578,35063091988392191936053318),(579,130307833077937),(582,123159329751184),(586,1026919683100868776),(587,1089984369185931345),(588,2170443156555344343209563983585294),(591,623997044361362754161677336743),(592,139104060145757),(593,70729281732942006387622062),(595,1859759),(598,2454456317570733495200561242562589),(602,601707171482019217629267410998),(610,1135041812513890484),(620,9298167934925336166493),(637,119861331779735),(643,94018647244934),(651,1715935237420761138),(652,1026940026482163865),(657,1035943925054292115),(658,9335115474518849102011),(659,75264561522086766345658570),(660,1026944424931295389),(661,1121521666105114777),(670,9187528014429429596364),(681,309521583812322013329930559513),(692,842269349062525062),(705,1139531114798727325),(707,134706416558269),(716,1135030266232520860),(717,1585320401054203921),(718,1135028616763613340),(725,299612622925999833074477826065),(736,1573046),(737,7121285487298574753916),(738,869295345208991904),(739,15705358563),(742,136355885326525),(754,968375087236792473),(774,37783211944479808718897181),(775,128108541313192),(776,3984933617466851196945),(782,123706736386193),(785,1892534),(799,1139540462862344379),(801,138554371817676),(802,138554371817644),(803,130307833036972),(812,29319808829438021958082586),(813,133605831155925),(824,134705611301043),(826,1117027414004367540),(840,1094493471136735379),(841,511805285337479959051515661745160391819330),(845,1139544311555875029),(854,9298276039463032750258),(891,14942159955973048975366),(893,15089887040847405711394),(896,1932097572630560800),(897,14020088509751603503133),(898,37782879880570134554337340),(900,1139540461050355805),(902,869297544769216672),(903,9187347846252058771629),(905,3547409),(907,1121502422369714342),(909,3547417),(918,3547423),(920,8412728729038447386824),(921,126034796609696959604080660),(922,14020088509750529400861),(928,36573806468986317968965654),(929,1139516821147066461),(931,284757342233196325944452268046),(933,1094478076094881962),(934,74960522101592658407694488),(935,76473745663674071132086487),(936,14942313105852063088706),(939,1693419987257720888),(946,1035908187906162790),(947,2028448957264014187361744988487686),(948,1089951383434608754),(949,702641815480746012),(950,15052993570294320398402),(952,1116972981198831736),(953,1053922586415644778),(954,1121502422705299632),(955,1089990971021205705),(957,8412584596255769239727),(962,3481935),(965,12766097217358431739983),(968,927820694585745424),(970,1878051077896093722),(972,3579064710502537232398),(974,1630371791766306890),(975,3416411),(978,76171477315281164759933111),(980,1896081971361931352),(985,36574286156395326617550880),(988,2842959),(989,5132066197314388150353245138157755),(990,1121529913046163637),(991,1117027414004408500),(993,106115221553213),(994,7121262966551994556588),(997,1135043460975263849),(998,1040450275608510665),(999,32644945142697761582694417),(1000,3416427),(1005,75264118786712700272099528),(1006,103366643761299),(1014,12765709898993713274909),(1015,3039591),(1020,13909408034862643019805),(1021,1657381842778980369),(1024,9298276039463033012434),(1025,37783396492995787353686090),(1029,309517956149306867213540851746),(1038,14020088512500852416604),(1042,5111781311830583937523975525310631),(1059,684627416971264024),(1075,1661896989761962044),(1091,133605831188693),(1109,133605831123122),(1111,7084297404314104045593),(1113,837749804301860922),(1115,864771402066083904),(1116,927821796849270862),(1117,963869287847886934),(1119,981864992377716826),(1120,1008886590141939808),(1121,125903880405126),(1122,73450877460088965743984778),(1124,8633918497494601515146),(1127,4612208495363159982128),(1129,1135006073687965820),(1132,7121271970452110311568),(1199,37783211944479808718872593),(1202,5111781311830583955540573393682601),(1236,1094495120471548102),(1237,9335169527061367455961),(1238,869297544769175725),(1240,125359158403281),(1241,3383655),(1242,1117019166458323040),(1243,16643981377),(1245,3449209),(1246,3088753),(1248,284755528881373903497283764246),(1249,36574286124867380446691360),(1250,36573806509514864780902425),(1251,36574286124865180886564896),(1252,1693419988130259032),(1253,3039579),(1256,240188175867049786649616834577),(1258,3481959),(1259,69519986937908557633470598),(1260,128106997809320),(1261,1026940026280878283),(1263,9187577528183787217046),(1266,1585320401054146577),(1268,8412683683694915035271),(1270,1094477525801844870),(1272,118211527385238),(1273,1121530463070388391),(1274,309521584107469916310260129817),(1275,1873554626503786534),(1276,4464598511777978187824),(1277,37783396456964790304571440),(1278,69520355895311878990446726),(1279,1139544861848338603),(1280,8154325639884241059904),(1282,851266649557827642),(1283,15503573070),(1284,3121505),(1285,1117015867252916313),(1286,963850593868234838),(1287,3121523),(1289,3514721),(1290,1121520015226888345),(1291,990912328639283375),(1292,118211594018951),(1293,3383643),(1294,2892123),(1295,3121499),(1296,1134987379708313724),(1297,76169447916704787734986908),(1298,1139536065151606984),(1299,869298094457725081),(1300,3449175),(1301,12654610566797003505678),(1303,3383639),(1304,3088727),(1305,9335151509363786260680),(1308,819735405792378934),(1309,76171514204269013838307544),(1310,26599578125322072902254606),(1312,1139516820342284448),(1313,1139536064883155144),(1314,37782879826520341418999822),(1315,2892119),(1316,3416445),(1318,7896075762191498395706),(1319,4464598507927002882065),(1322,1135013221050491004),(1323,37782879876059935574990862),(1324,16980418748),(1325,1139547611231617208),(1326,869297544769192109),(1327,133606032556210),(1328,1139516821147631770),(1329,8264983612170240573536),(1330,824241204979908742),(1331,623997044361362754163825082568),(1332,1139547611231699122),(1334,3383631),(1336,29319698108434585984573454),(1337,27808651554922487624187926),(1338,2744607),(1341,68915892990009263474991264),(1344,539802914745270831757384581259),(1345,1523886),(1347,104576695564619044209549341),(1349,1573038),(1352,95667310641286),(1355,8265123215508995563547),(1356,16309330130),(1357,1035923583082487942),(1359,869297544702107818),(1360,16711983288),(1361,842274297670189203),(1362,842274297670213779),(1363,3481969),(1364,9150422813659485626426),(1365,1135030266030686301),(1366,3383659),(1367,8929061897423448850567),(1368,98967724851368),(1369,1116994424628682904),(1370,100067303014454),(1372,67707926414585169974591632),(1373,3383667),(1374,8634062630277010899082),(1378,102816753819802),(1379,1697925786780926012),(1381,16616688715103144019930474951534026758),(1383,3416435),(1384,36574286205938221724663890),(1387,1612355193965133894),(1388,100615380688935),(1389,3984965147614729855008),(1391,3481963),(1392,76473708765686722736128212),(1394,1103514963975757970),(1396,9150688575525389566132),(1398,1139544860908855483),(1399,579413066993516285054074077322),(1400,1711436585058926652),(1402,9150449786876590481433),(1403,8486470663288824971407),(1404,8486470663288824971398),(1405,1094495120404332698),(1407,3449191),(1410,118211594215559),(1413,972895728220422279),(1414,1026944424662982860),(1416,1026919682765324456),(1417,9298023808193931911324),(1418,1121521666642092236),(1419,1711436585663029308),(1420,9150449853405299318936),(1421,120410617782426),(1424,29319845722928921511723030),(1425,7084382989751668965434),(1426,13872496542762007986201),(1428,9002983991055238496320),(1430,7084382990303103352984),(1431,9187577553475574890696),(1432,1121515066820534441),(1433,972895731106586831),(1435,106115020226720),(1436,869294245563072656),(1437,986403780672577675),(1440,1094477526070509718),(1441,123709555318944),(1442,9150598488137598763160),(1443,828762948696940713),(1445,1094477526070542490),(1447,869297544030929050),(1448,106115221528736),(1449,123709823721632),(1450,6899906535768877908119),(1453,869295345343209638),(1454,12322888955985366491143),(1455,1094498968963555482),(1456,1139544861244612796),(1457,1121530462063894697),(1458,136905573990569),(1460,1094498968359362743),(1462,693282995252667918627511648273),(1463,828762948495392911),(1464,8634067138824709456076),(1467,869298094524833945),(1469,104576031414278396255133725),(1470,134702725243050),(1471,1099011914909311159),(1473,1589814654229102662),(1474,29319698112943136233275424),(1477,8966176068551893532811),(1478,12987052816778924392473),(1479,1035925232752582790),(1480,1878135743177392220),(1484,950360688727310483),(1487,1491118),(1488,123706736386201),(1490,1139536064882999453),(1491,73148055835491134084399250),(1492,284755528844466903997535723546),(1494,15772008526),(1497,37782879934616629288829007),(1498,12886393006),(1501,8929206035155875692742),(1504,1121529913046130869),(1505,8486475169637500305608),(1506,75264635318071910108684488),(1507,1121520017039089872),(1508,98416425255046),(1509,16308920494),(1510,623996742240588306150480822446),(1511,8486331036855090659496),(1512,4612208495364770857040),(1516,1139544311555596466),(1517,73450729886136926427529384),(1518,75264598406563314047271062),(1519,8966135548799832473746),(1520,95667176087633),(1521,1094498968963571890),(1522,1139516820879220912),(1523,1612380482799722594),(1525,534854176828931903333271257224),(1526,1139516821147566234),(1527,986391685037965469),(1528,972895730502123655),(1529,9335115471767922434203),(1530,846779545692643467),(1531,1058449279075721355),(1532,8929215044004330766538),(1534,869298094457921712),(1535,1094498968963571893),(1536,4125982265370929530853476849990690563553026098),(1537,1058452027854921882),(1539,75264635309063060177035447),(1541,70730278001249820706291850),(1542,599233709292125307270466224332),(1543,1094477526137757862),(1544,37782916796570231252451357),(1545,8929061901822569136274),(1546,136905573728345),(1547,1585320401323024416),(1548,1121521666105204940),(1549,73450582456316567458594962),(1550,76171514204260216671240372),(1551,1139547610493149365),(1552,10883876259756947619846),(1553,869296445190422700),(1554,1139547609687875765),(1555,8929070911221921120426),(1558,247605539200120032794440384522),(1560,842273746773524627),(1561,968376736504135827),(1563,599232499111751435999570624679),(1564,1121523315305275561),(1565,15101239470),(1566,1878069771271684170),(1571,8966176069101918019757),(1572,69521204589668203077222534),(1573,130306826453197),(1575,128108541313201),(1576,1094478076094898330),(1577,1040432681274695830),(1578,73148129640483477639520461),(1579,11252964273515818975266),(1581,1139544861915447469),(1582,1585320401322614801),(1585,14020088512500852293692),(1587,8265136760399987286172),(1588,1612398074985767010),(1589,1121502422705299616),(1592,73753441132041179422449815),(1593,851282596369686674),(1594,1094477525197996179),(1597,8523422700980582056135),(1600,194070782279728),(1601,3837359664877174784017),(1602,12618090910408166268950),(1603,12618090910408166268998),(1604,8965964399367460831366),(1605,9187577528183787217063),(1606,8966104026902922125513),(1607,101167352037427),(1608,1139547609419415733),(1609,1139544311153000629),(1610,1089988771796639923),(1612,1139544858761240749),(1613,76473561110659443088392348),(1615,1860043827621675046),(1617,15369437304),(1618,128107534688406),(1621,5030636812392518036413970671386770),(1622,1139547611231699154),(1623,599229175598864247485581377675),(1624,120410080493661),(1625,130307833036977),(1627,9335174031210079281335),(1631,1504255607157899278),(1632,56219478263038699408637976),(1633,170157800514327138535910292742315400511517),(1635,8412584591307564245127),(1636,68915892971992665942253714),(1638,100067639132328),(1641,55012618834602977764950150),(1642,27808651518889292021841934),(1643,3772961493101612096324547733757966),(1644,36574286205938771480215602),(1646,37783396497499936803749944),(1648,8486466149785069477952),(1650,37783396497499386980827192),(1651,864790096045736000),(1652,58035339234529919429312576),(1653,105564861153344),(1655,1892544),(1656,105564861186112),(1657,102816753819818),(1658,76473487157030168680571050),(1659,76473560948512811589664939),(1660,1139544861848338604),(1662,102266326302778),(1663,1089998668676251814),(1665,100067302817846),(1666,833262149740863630),(1667,15033876576),(1669,6862891440531216744481),(1670,134156727500975),(1672,1657391190574424112),(1673,4464575989929402900497),(1674,7932888166852115718278),(1675,8264979100320718872634),(1680,9298248963432396005392),(1681,8929205985121787617370),(1684,76170628652458287555674268),(1686,8486321992267675230262),(1687,1139516821147680944),(1688,7969961829223346929810),(1690,914332989407846546),(1692,1139547610761617589),(1693,9335174003719671251113),(1694,1121502421899878560),(1696,1117015863091470423),(1702,9150404799260976144438),(1703,886453928013460644045013712902),(1705,1117015867252736089),(1706,869295345141883040),(1709,128108541386920),(1710,117112015798416),(1712,1670892643272114214),(1713,1103483076057931942),(1718,1139516820946280621),(1721,8929061902373466046630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1865465 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ca142c2af0cf5 0x1894125428981a2 0x7dc58c428d894e 0xb161238582857f) (w 0x19fa164c14d0689 0x44a16fc2b11732 0x14c436342e18372 0xbe600e891485c7)) (q (w 0xbfe33f88ab096d 0x136524879f0099 0xc061d9857718a9 0xc0e34c83230d8d) (w 0x2712183c6950dd1 0x2c542dd430988e2 0x16ec2c68b14863f 0x3bc44a43218b72))) (q (q (w 0x27cc167849e8657 0x5e41ff8c4e866b 0xffc5d2434d94b6 0xd5e52d8179060e) (w 0x1a8430783ff0d8d 0xaa45ec438b983e 0xb2c16882ee871b 0xe3e1df85e08597)) (q (w 0x2dc21d2c2031ae5 0x187c5fc43bf8996 0x1a0c44143c38d3e 0x8f40c943c590fe) (w 0xf561228bf4879f 0xde21edc1510089 0xf861a2834904c2 0x1a0c24e851718c5)))) (q (q (q (w 0xf8e15082af1302 0x24321f2c47f0f21 0x29e00080a7070a 0x14d21f4c5870d8d) (w 0x1b1c36284cf07fe 0xbec207884a87d7 0xbec57a884e87e3 0x3bc07b884485f7)) (q (w 0x340b840f789ba 0x3c006815c82e3 0x100e64f87aa87eb 0xbba035c98d00d5) (w 0x320460b440f83c2 0x157c419441588e2 0x8246b944179082 0x174c2e786b28837))) (q (q (w 0x14003815c8847 0x340c98146884b 0x10b616784948853 0x1792207c1e5081d) (w 0xb22188c3110552 0x32c36342c9855a 0x10d631689548863 0x34004800f0ed5)) (q (w 0x26842af89728877 0x111e1b38ce68883 0xd2222ac6990d89 0x97c0b8446b82b2) (w 0x12061af80cc88db 0x123e48f83e71249 0x126e0d381b11041 0x12960fb836d19f1))))) (q (q (q (q (w 0x12a60828beb0bc9 0x12c60f981f7053d 0x4ce24d81331045 0x213a0d1c1a310ed) (w 0x211224dc1b3035a 0x22fa0d9c1b3038a 0x716007800d0012 0x1306428851112b1)) (q (w 0x24920e2c96f0389 0x5c40c344c38a22 0x133652c81930997 0x135e4318511134d) (w 0x2202261c4c31099 0x34f226dc9a70ade 0x1c226fc29d0396 0x7cc111822f181e))) (q (q (w 0x11c426044e1862a 0x2112260c5a50b4e 0x207a271c1b10386 0x138e2718823035a) (w 0x21c44a68ba912ad 0x8cc4ba44ed9296 0x25dc43a8979117a 0x344c4a942339282)) (q (w 0x13f64288959105e 0x10d64ad84350db5 0x25a44b382b90db1 0x143665184948a13) (w 0x31d45b486251189 0x4340058523019e 0x303c03982f10412 0xd6c623450f855e)))) (q (q (q (w 0x147e0298bce8a2f 0xf1c1a283b71929 0x2be21dbc1550b0a 0xf1e17984f7005a) (w 0x5ca290c4eb0be5 0x14e2296c30f092a 0x20945ad45318766 0xc3c0b9453383e6)) (q (w 0x14de2f885c682e7 0xbc45a083190f4a 0x4240f3453f855e 0xdbc1514543820e) (w 0x152600e89248547 0x128a20dc1f30835 0x32ac32144a3854a 0xebc1ff8c1c8a9f))) (q (q (w 0x2f3c15280710c1e 0x27244c3456b8632 0xa940758193022a 0x5ec2a584248adb) (w 0x3400482208aeb 0x15fe64c8cf88443 0x1a5452d84fb0ced 0x162e1b88c5a8b0b)) (q (w 0x13cc27b83f30a71 0x247c689882a8b2f 0x88c1cd459f924a 0xefa2d1c2ef179e) (w 0x1ba437586750c82 0x18f4574858a877f 0x345c48b45b386e2 0x1efc1d586748b6f)))))) (q (q (q (q (q (w 0xc5403981e28757 0xe345b481710a46 0x296432b85170c4a 0x18c157834500b6) (w 0x15d40f1452386be 0x1ba22bac63f073e 0x147a2e4c3ab023a 0x88c0c9451f853a)) (q (w 0x296469782f105e6 0x35c2ba45cb86be 0x2da41a2825f04c6 0xd7c157827f00c6) (w 0x173e134829e8aeb 0xa8e0e482a30731 0xe6625882d70ee9 0x1746550849f1ae5))) (q (q (w 0x12a22e9c02d1535 0x13cc17984ab044e 0x30dc6b94227820a 0x1a0c58b44a9979e) (w 0x17760e7883e8957 0x303c25185f10d59 0x20722f0c64b055e 0x1da43b587730ade)) (q (w 0x21e421d45eb9442 0x1a0c27f895e8877 0x265c43d883912c2 0x4b42e545f99336) (w 0xc5c1af839d0762 0x17f623f88208bf7 0x14b22cfc59f1099 0x14b6461831503da)))) (q (q (q (w 0x2494436868313e9 0x7442689271246 0xe02301c01d1a16 0x18160b480eb022a) (w 0x10e2215c43d0855 0x175c11d4235846a 0x3de16d80f68477 0x16ca034c98700d1)) (q (w 0x344225443983ee 0x2960f980a48897 0x56a05fc325017d 0x1c557415b854a) (w 0x16ce0ed8c2c864b 0x27d20edc1db04a5 0x70c08841b98372 0x1c618c80708223))) (q (q (w 0xd1a0e1c369076d 0x2a8424f40ad815a 0xede00e8cd684a7 0xcd224fc1f312c9) (w 0x25b411943359542 0x108e21186928467 0x2a0a0eec01d03b9 0xc3c0ef4325864a)) (q (w 0x175e02c8cae83bf 0x18664d6825f169d 0x45421d862d0e05 0x302a30dc16d11a6) (w 0x2af425c84c90766 0x28640138ba68c6b 0x4452787708c6f 0x98c0b84639908e))))) (q (q (q (q (w 0x132e24a84ca8c93 0x320a33ac6111055 0x7423d46898bee 0x286c55d81dc8d17) (w 0x16dc5c687ab145e 0x22c4492884d122e 0x2454488891f1246 0x16846a9801d1242)) (q (w 0xdb42588bfc83bb 0x16de12f824a8963 0x8522e2c29d0b89 0x5fc3a34215861e) (w 0x199a0bfc94f12d6 0x26ec64386b30bbe 0x203c40a8a2f1576 0x143c5ed45df893a))) (q (q (w 0x192c157851702e6 0x2fb413184808a1f 0x2dc2240c35f01ea 0x6542da855108be) (w 0x55c5b087bf15ca 0x12041af80f50af2 0x14dc17a445f8946 0x15e40ae80cf0aea)) (q (w 0x16c12582630c7e 0xd7c1578063068a 0x15441588d348a6f 0x18fa349c67f0aaa) (w 0xc062bc83011966 0x2072351c30f0e19 0x2aa448a40418082 0x1aa65538d108d4f)))) (q (q (q (w 0x1aae48b856710d9 0xd0c3ee815103c9 0xab403346b1969e 0x1ade18a868a80cf) (w 0x1aee1b5836f01d5 0x1af61ad835901d5 0x1afe1ad835900d5 0x1cc42dc89db17f1)) (q (w 0x3c0f087168d83 0x13842868009001a 0xc6455086af06b2 0x8bc038400f84ca) (w 0x64c0c344e183e6 0x3d40a5863d0c92 0x97c0b9463d94b2 0xcb2364c2af00c6))) (q (q (w 0x178406446cd88ea 0xabc1ad81728da7 0xe7c12f84cc8dbf 0x1b8e10a835f00c6) (w 0xe4401585f311d1 0x2e8415682a1021a 0x1a0c31682ef05e6 0x2a0c05c88ef11d6)) (q (w 0x2954111822f11da 0xc540f98283052a 0x17e44cc46ef8792 0x292421a8509065a) (w 0x169c3d587ad14da 0xf8c4b5432d87ca 0xcb44c1898512ba 0x73c04a85d71556))))))) (q (q (q (q (q (q (w 0xa0403d8025021a 0xd7419c833b0caa 0x35cc17782f3055a 0x7cc0cf80b90406) (w 0xc54377839b0696 0xf8e6478116865b 0x1a0c31685bf03fa 0x23c44748435806e)) (q (w 0x142647688ef11d6 0x34414080250219 0x80c17782f30672 0x3640e683770a12) (w 0xd2c0f881f3065a 0xcb618a86ef0736 0x2af451780a311c1 0x212436b8005101e))) (q (q (w 0x1a0c316810d0972 0x23c446f8c3b1742 0x23b405c88ef11d6 0xcec06880e70ca6) (w 0x106c17782f30ca2 0xe6c1a5832d0412 0x2722196c3150dde 0x25f22fccd11137a)) (q (w 0x25744c0897f02fe 0x1bbe56389c882ff 0x3ca378c1431455 0x1fec5d640f38286) (w 0x17dc4e48805154e 0x192c42488e90a0a 0x237c41386831742 0xa7447680b911de)))) (q (q (q (w 0x7cc141829514aa 0x193c05c46f3865a 0x21a407988e08deb 0x11da079c8ed11e2) (w 0x1ff41e0808508ea 0x141432686b311ba 0x212444486830bee 0x23c446f882711d2)) (q (w 0x75432788ed11de 0x1bcc19686f501b2 0x246206cc32d0c96 0x181407d41dd83ba) (w 0x11de15681e4865b 0x772302c2f70659 0x13fc2ef41dd803a 0x45403581c50c36))) (q (q (w 0x25ec14880691176 0x7161488193054a 0x7141a1827305dd 0x5c23f8086838b) (w 0x260c4d3899f107e 0x24542568922810f 0x71448c886d122e 0x2aac043801d0006)) (q (w 0xe5c0cf82830532 0x12b613a8342838b 0x16943d789bb0ada 0x1e44c345df9aa6) (w 0x64c0408993131a 0x110425680798542 0x17e2040c2830bbe 0x25f4220c62d0d06))))) (q (q (q (q (w 0x177e4c2898112fe 0x2061418d530102 0x19d4490862d124d 0x177c040801d0ceb) (w 0x20fa040cd530506 0x260c4d3899f02be 0x7140e48d530102 0x67c14182910532)) (q (w 0xae4536827c8103 0x270c23887ab0466 0x4f40bf84ed0b4a 0x22c0f682ad0682) (w 0x99c03d808d0112 0x2aac17b819f047a 0x354c0cf82db03ba 0x25dc07889c082bf))) (q (q (w 0x260c4b388a510c2 0x75c302815f1346 0xc5c6a9819f1556 0x266c341899682bf) (w 0x7164e18d210b56 0x44608a811102d1 0x1ae43e58683009d 0x11fc3d789c71376)) (q (w 0x13e0e284170b36 0x1a0c24e85bf15a1 0x26044bf897d12d6 0x13e027898512ba) (w 0x1274078855f1641 0x269c452886112ee 0x13c4d1898312ce 0xc5c6a9815f0396)))) (q (q (q (w 0x2045fe839b05ee 0x13e05c80d9033e 0x1e60c980791315 0x7433a8155068a) (w 0x67c6a985df03ae 0x20614c82910506 0x9140ab81010bd5 0x77c54f834505da)) (q (w 0x29244dd861b0ada 0xe6c14887ad0f5e 0x166c420415f96ee 0x16942d485fd0ade) (w 0xa64141867502be 0x2f420afcb770736 0x18b42fb856f08fe 0x258c4b088731062))) (q (q (w 0x57c27f82b912d2 0x57e5bb839b0532 0x55c531810105d9 0x64c1a2834303be) (w 0x57c4bd80fb1232 0x7405c839b0522 0x13c06c819f0102 0x3502040c0b90736)) (q (w 0x18b426d86110392 0x269c4cf883f010e 0xa64040898312ce 0x2e40cf839b0506) (w 0x44441b81708103 0x167c0aa8347047a 0xbdc0eb8087803a 0x5a40dc843a82bf)))))) (q (q (q (q (q (w 0x7b20dcc11511a6 0x5bc13380890116 0xbdc30181b9047a 0x57c0e58317061e) (w 0x57e18b8397061e 0x2464150823d0685 0x26d42df801d19b2 0x26044bf897d0d06)) (q (w 0xbdc0af80fb130a 0x22c0eb415f861e 0xd1c0ac815503da 0x71611e816f04ce) (w 0xc5c0af80eb0a92 0x13c040830f072e 0x2e432980b901b2 0x20ac3448918809f))) (q (q (w 0x2462040c01d123e 0x2040afc91509fe 0x193c02741dd803a 0xa0c354404f8172) (w 0x14144e4839b100a 0x212434180330c5a 0x23ac47888df11d2 0xbb20f6c8ed11de)) (q (w 0x9cc122815d019e 0x12b2119c343068a 0xe6c219828300f2 0x74c06c81ed0066) (w 0x64c25642b9809e 0xcc4c7839b0866 0x74c06c81ed0572 0x141422041ed809e)))) (q (q (q (w 0x24544938923123e 0xae600e8921109a 0x1d0420bc6551225 0x245448f81bf1552) (w 0xa0c1cd82f7003a 0x7b454185490572 0x23720f6c04f03a6 0x300c09e864d08ca)) (q (w 0x23a4424829f01e2 0x212428288df104e 0xc1cd864f11be 0xae632788ef0066) (w 0x13941e0864d1225 0x1a0c4e487fd145e 0x248c48f81bf0a0a 0x24944268915124e))) (q (q (w 0x12b63278a828883 0x3640cf81ed0572 0x7b602781d503a6 0x2d3c46e813d00f9) (w 0x209c14f825f0ca2 0x3c414188eb11e2 0x2a0c44480330736 0x192c32988df1092)) (q (w 0x13c0e981d503da 0x44a027c0d9033e 0x13fc306407d8c5a 0x10ec45d811511a6) (w 0xd741ac835b01f6 0x13fc03e41ed8696 0x2454493891910da 0x67c03ec01d1242))))) (q (q (q (q (w 0xdac1b7868a8573 0xd2c0cf81ed0572 0x31742ee8d4083db 0x1b6c40c8a130226) (w 0x260c0cf84db1102 0x267c31686bb134e 0xd2c0f68967134e 0x13c06c80b90c9e)) (q (w 0x26ec4e482068227 0x18b428286d7102a 0x22ec08a88d302d2 0xd2c1ac835b02da) (w 0x2aa434186ee83db 0x249c491891f0c5a 0x7415cc921122a 0x1522276c34b03da))) (q (q (w 0x2ac2276c4ed0d7a 0x15b61ac835b0c9e 0x13b42b6801d0881 0x7460e88a828883) (w 0x44c0e984410ca6 0x2462027c0d9009e 0x213206cc01d0c06 0x249c48c886d05c2)) (q (w 0x159c1e24113803a 0x1b5c69186db0dae 0x11060dc80fa878b 0xe7417b830f026a) (w 0x1af2276c291052a 0x13b42b6c64f03da 0x6e407544ed852a 0xd6c17b831501f6)))) (q (q (q (w 0x13b459b839f0742 0x205427f87a889db 0x186c075811500d2 0xd643278a4d01f6) (w 0xe841ce8433052a 0xccc05c84ed062e 0x193c4fd816c89db 0xa440708d5314aa)) (q (w 0xc3c11581350506 0xe741cf8a2705ee 0xe1c32984ed06ba 0x1a2a276c0b9009e) (w 0x166e1488295061e 0x4cc41a81a31131 0xa64329854903ba 0xc5c06c41338506))) (q (q (w 0x36609983a105ee 0xe74099c36b0d15 0xa4414a80d90b36 0xe841b786b68347) (w 0x3640d18b37073e 0x36602780b909da 0x29241ce834b18c5 0x27242ae87ff0066)) (q (w 0x2dc341850516a6 0x23c446f88e91092 0x3645a288ed11de 0x14144fd41a3809e) (w 0x5b452a81691176 0xbdc187813501c2 0xa0c1c3839d0c9e 0xa542b68291052a)))))))) (q (q (q (q (q (q (q (w 0x209a0d1c04f0346 0x2d4423a8b110b8a 0x128c019804111ba 0x2dc5a9855d0ca2) (w 0x23b447388ef11e2 0x68c325865311d6 0xa0c06c804f168a 0x222436080f2816f)) (q (w 0x30ec0e880bf0a5e 0xd2c06c88e711de 0x2fe0278317073a 0x5b431688671a21) (w 0xd2c14180690c9e 0x1a61328359052a 0xa5435e81150ca6 0xd645268a55017e))) (q (q (w 0x2dc18b839d04ca 0xe7205bc333009e 0x13c05b835d0066 0x193c0f640b781b2) (w 0xc5461180eb0ca6 0xe7c1d0835b062e 0x2de02780b7166e 0xddc05fc1f90ef5)) (q (w 0x2a0c2cd839d0522 0xe74099804f016e 0x2a0c14882950b36 0xae206cc04f016e) (w 0x15241a5801d0c9e 0xc5c1cf80b71506 0x194c02780d90742 0x2f3a027c0b71506)))) (q (q (q (w 0x143c019849f0bc2 0xe7a05bc2af1742 0xe8206cc39d0d92 0x2dc06c86df0da6) (w 0x77c60740b78172 0x129c3d280d98d5a 0x20205bc2af016e 0xa9c23d40818532)) (q (w 0xa4414a8397003a 0x3ce02780b71506 0x72c35c87f910d9 0x246448f859f0bee) (w 0x4ce492819f124e 0x19720d1cd53003a 0x48c4fd862d0152 0x193438d8aa71242))) (q (q (w 0x1ae44898809100a 0x20ac55485f70e82 0x249c48f884d037e 0x2a600e8925122a) (w 0x48e48f8383113d 0xc5c0d181d50151 0x67c05b839b05ee 0x105a079c04f01e6)) (q (w 0x18b448c81a395b6 0x77600e8921124e 0x28bc27283c1082d 0x11e4346876c83db) (w 0x1ff432e89c908fa 0x93c37d81ed0fbe 0x18b445889111236 0x7b62fb864f1242))))) (q (q (q (q (w 0xb2c178841f0cf9 0x7b41bb82d70552 0x2a441583050616 0x7740e681d5037e) (w 0x247c42686a70bee 0x744928915124e 0x2a0c32785c7033e 0x3cc1c9804f016e)) (q (w 0x77623e87508153 0x74c00e807d1249 0x3cc1a580a90392 0x13c05b8a830c9e) (w 0x2dc5418653033e 0x18b40d1407d809e 0xe82054c64f1242 0x1972079c91d14f6))) (q (q (w 0x2a9c1a58af1061a 0x1ffc402839f1492 0x18b44fd86b90506 0xbdc07941ed8bee) (w 0x1a9c493892503da 0x7448f864f1242 0x2a40d6800281e7 0x247c2fb80f31232)) (q (w 0x249c492807d1506 0x2dc00e86a7109a 0x2dc5418653009e 0x2fc1ce40a9809e) (w 0xa4434583170742 0x2a418b83a1052a 0x13c05b8a8300fa 0x26cc5f382ee809f)))) (q (q (q (w 0x197c1c887df0542 0x17dc34185bf0c5a 0x12c16081da80fb 0x185c36b86b50436) (w 0x29244dd85e30c2a 0x1f843f189b3155a 0x16fc341865f0fbe 0x23b447585f70c5a)) (q (w 0x239447788f111d2 0x2de19980a98506 0x26044c284ab12fd 0x3ce3e18508817f) (w 0x2de05b80b90066 0x2c435a811b0d65 0x1fac3f187131376 0x52208dc4750ff6))) (q (q (w 0x52634185710a16 0x202c3a8857317a1 0x39c0ce41db83d2 0xa845ae82f100ea) (w 0x1db439682c714da 0x1ad431988090ffa 0x76c18280dd19ba 0xa2c1cd834b0292)) (q (w 0xfbc08d8283050e 0x21a44138475010a 0x23940cf81cd03aa 0x1a0c2fb88db1152) (w 0x209c042811a80eb 0x74443485c50342 0xe841ce828306ba 0x17dc05c888900ea)))))) (q (q (q (q (q (w 0xcc47888ed0d06 0x23bc42488e911ba 0x1d605b864d0172 0xabc2e384a30d59) (w 0x17dc02689f6816f 0x23bc47888e90ace 0x4f40ac886911c2 0x2e2c0a8834b0b7a)) (q (w 0x7840fe839b0d5a 0x303c369801513fa 0x2dc28b817300e6 0x1360278075055e) (w 0x2a7c1a1807901d5 0xe5414a828304ea 0x18b42a940758866 0x1dcc5108847016f))) (q (q (w 0xa0410280890ed6 0xab403c83390406 0x2dc21d41738696 0x80c0b688d302d2) (w 0x2de1a5817305de 0x2fc31686a9102d 0x2dc4be898512fe 0x144417040b78696)) (q (w 0x1dcc42380bf8c5a 0x81414080890ed6 0x2fc21d41738406 0x5ca05fc16d02d2) (w 0x80c17782ad0672 0x315a05fc34b017e 0x9643d9828f0d0e 0x234c56d8471042e)))) (q (q (q (w 0x264426b87cb12b6 0xe1c05f89a511a2 0x26e04d835d06b2 0x16fc316820307c5) (w 0x26144bf80fb0d06 0x2dc04d898112fa 0x26e1ae83590696 0x136c5788a090981)) (q (w 0x26c4c189a7133e 0xe6c1a5835d03ae 0x134219865500ea 0x1d4026409b833e) (w 0x2bc465883c480eb 0x11d441c40b78c5a 0x2a9c3308d1112a6 0x2fe31680b7102e))) (q (q (w 0x20ec34185f70235 0x26744ca885d12aa 0x9404a8059017e 0xce4101828100f6) (w 0x1e61a5833b00f2 0x103c01b89870019 0x7f4101816d00d6 0x2fe12a801505de)) (q (w 0x125c34185bf022d 0x45e31685f70cba 0x19ac4b884931675 0x254c43d8683150e) (w 0x2aec5538117132e 0x2dc40788171436 0x1ad439987fe816f 0xa2c0ed830501ba))))) (q (q (q (q (w 0xfbc0a48475050e 0x21f441d86830bee 0x26244ca885d12aa 0x2dc4ce88c71286) (w 0x42403d809500b2 0x37600182f30502 0x1ac0c98037130d 0x3740fe820302da)) (q (w 0xa8419d833900f2 0x1e61a58655017e 0x2bc5ae813f1595 0x1cb43898a6d033a) (w 0x46c3f587df0d0e 0x2fe04284750cc6 0x353a06ec14301c9 0x2d7409f86f70e7e))) (q (q (w 0x1cb43c289d5033a 0x124c33687f70fe6 0x16406e89791676 0xa0401f8475010a) (w 0x39c0848bc912b6 0xbcc32a82a10672 0x16fc10b820305de 0x1f2c441884111a6)) (q (w 0x23444a489a11336 0xc16d8079134a 0x19b45078af080f3 0x2cec2ab84930aba) (w 0x21402c80dd12ee 0x2f244ac828108ea 0xcec19c80e70212 0xbbc17986550542)))) (q (q (q (w 0x20fc44085bf0406 0x269c4cc86bd133e 0xd2c1ac80791346 0x7540e680750736) (w 0xc027819f0136 0x1a203ac04d0866 0xa5452a86bd022a 0x1d41ce83a106b2)) (q (w 0x27ea034c04d0866 0x5b40b480fb0a22 0xa44070813514aa 0xc3c17b83870506) (w 0x21c4194075862a 0x6e4088855f0396 0x1e60cf80fb065a 0x554173854f04e1))) (q (q (w 0x19c5a7834302ee 0x19e11e839f03ae 0xf7c29c81c51775 0x9c432183ad0766) (w 0x19c04680b50116 0xe7c03c823d04ce 0x1d418a830f05ee 0xd7422040798066)) (q (w 0x2344ad408786b6 0x8f4033847104ce 0x266c43188d3138a 0xe7c03c819f130a) (w 0xc5418782f7010e 0x2dea03cc03300ea 0x22044ac84c1143a 0x72c046845312ee))))))) (q (q (q (q (q (q (w 0x8f403381c504ce 0x267c07581ad073e 0x260c4d388610d7a 0xc54019807500f2) (w 0x13c0018069061e 0xabc06c4067809a 0x193c2e380670f4a 0xabc054404d809a)) (q (w 0x179415780f30666 0x19e027804d062e 0x261c2fb85bf013d 0x5b403581150326) (w 0x19c219820301d6 0xbcc0fe82a50542 0xc5c2f282af020a 0x2e2033c04f009a))) (q (q (w 0x88c54d802d05ba 0xb618b810505e6 0xb41d081d30171 0x13418b80670c9e) (w 0xa54345402d809e 0x1f448f404d8522 0x7449389231242 0xb42a4802d0506)) (q (w 0x248421a891e80cf 0x1a61a5801d1246 0x1522035c01d124d 0xb41cd806b00d2) (w 0x134541406780ce 0x16ca034c30f005a 0x3444025c2190096 0x2a9c2f186150c2e)))) (q (q (q (w 0x201415e89b3155a 0x93c2478cd90ffa 0x17dc31685bf19ca 0x248448f847b0d06) (w 0x7449389231236 0xc5418782f7005a 0x19e016854900ce 0x73448c84c30345)) (q (w 0x1d60cf81f106ee 0x213408985111231 0xc6c3554079803a 0x1f636b86db0d02) (w 0x2a9c32e8475082d 0x754415807d102e 0x1d423d836f00f2 0x1341d0839b0696))) (q (q (w 0x18b42fb80670b8e 0x2a0c00e89271242 0x1fb203ac04f005a 0x19f440784931436) (w 0xdac16b886d00fa 0xc13b839b0696 0xaa45ff82ef122e 0x18b403385c700ea)) (q (w 0x2a0c00e89271242 0x1c0203ac04f005a 0x246440c856f08fe 0xd2c436807d1056) (w 0xa8c0cf81cf03a6 0x80c0f283a10736 0xbcc158804d0416 0x1d408285e50622))))) (q (q (q (q (w 0x249c490862d1506 0x171c027801d123a 0xb40918067005a 0x20e4527897c809b) (w 0x7240e581cd10b6 0x1a6034804c80eb 0x1e648c84c30265 0x1fb42498c7109e5)) (q (w 0x1ad4340831b122e 0x1f7c3f18a1b1376 0xbdc4fd8d1109f2 0x1b52043c62d0bee) (w 0x772046c68d0ae2 0x10342a2409b88f2 0xc6c3b689170286 0x1ae434086d10a26))) (q (q (w 0x1f8c50d89bb0d6a 0x1bec04d865d0fbe 0x246c316835303d2 0x21c14588b11222) (w 0x21b4046807d111a 0x1e40ea81cd1056 0x213431685f705ee 0xc3c23d824f062e)) (q (w 0xdbc03e4079862a 0x13c03c839f0696 0x18b403480670b8e 0x13418a830f08f6) (w 0x26c0f44067805a 0x16ec0ea882b0516 0x1a3c27c85111232 0x1ad435c84690d1a)))) (q (q (q (w 0x2a9c4dd865f0cba 0x93c0338817102a 0x2444458847b109a 0xc3c17b802d1236) (w 0x17dc0268315062e 0x2482026c01d0c5a 0x1ac016804d003a 0x15240168123005a)) (q (w 0xb601684ad005a 0xe92026c48b0b75 0xa441cd406783e6 0x101c030406986de) (w 0x15cc1aa8cc280d7 0x11bc02088cf0ae2 0x10623a86830c5a 0xa0c1cd834b0401))) (q (q (w 0x18b410b82090082 0x10203cc4750d06 0xe6c141811b0c02 0x209c042807903a2) (w 0x75434188491112 0x22a446d88dd1742 0x2e443488ed11ca 0xf24328819f11d6)) (q (w 0x106478802d0c96 0x104019c0330171 0x106541802d0ca6 0x10203cc3150835) (w 0x2a0a020c02d0ca6 0x9fc296407d8ca6 0x42408386ad07da 0x14fc29984a30bc2)))))) (q (q (q (q (q (w 0x21e32582af0ca6 0x2a0a046c4af0aa1 0xb40208087810e 0x1060168653009e) (w 0xf442758b430099 0x82411780350be6 0xe8413288d903ea 0x2e40e8829d073a)) (q (w 0xf2432883a1073a 0x104027802d0c96 0x10654180331506 0x244c48b81a101b9) (w 0x1364368921109a 0xb402780870081 0x2e2020c02d0ca6 0xcc1ce404f839a))) (q (q (w 0xce020835d009e 0x2a0a020c7cd0771 0x23bc01686530066 0x19a016c02d0ca6) (w 0x12c30b4033862a 0x26cc55685e30c2a 0x1ae44fc86870ffa 0x2124150850519b2)) (q (w 0x192417b8317030e 0x7c412789ad0c56 0x33407a814b0b7e 0x296419984a311d6) (w 0x17dc47688e506be 0xf34471404b91de 0x2fa027c8df1416 0x2124413829f042e)))) (q (q (q (w 0x7340e981d510d2 0x172c0738003009e 0x23940cf864d11ba 0x17dc47688db1152) (w 0x308c1cd828311de 0xd7c46f804b0872 0x1722025c8e9005a 0x19240c382e70232)) (q (w 0x52c0f889ad0c82 0x128c24080cd01ea 0x2302027c35f14b2 0x19e0eb8bf70c72) (w 0x21a441385f7017d 0x23b442488dd1112 0x239445488db11d2 0xa7c0e6821711de))) (q (q (w 0x12c407a862b00ce 0x41408481070a3e 0xa0c1cb85cb01ce 0x10e40cf835f14b2) (w 0xb4025804f0c9a 0x2ff418a84cc80cf 0x13c21c80671a5e 0x12e016835f0096)) (q (w 0x1a8c1ce83150c79 0xb41af804b073e 0x171c2ba824a8097 0x148c1a2805b0c9a) (w 0xd7c02582af00c6 0x9d454f404b805a 0x2562033c35f0296 0x267c4bb883f0f9e))))) (q (q (q (q (w 0x1d44cc40878bf2 0x1bac3158655010e 0x354c0eb81c302f6 0x15fc34082990506) (w 0x13fc344407586be 0x298c3b287710022 0x67c03a8101141a 0x91411c82990506)) (q (w 0x77c17680cf153e 0x64c0a58147072e 0x296402582950522 0x1baa008c02d06be) (w 0xc042bc8c0d1896 0x2b9400881cd0466 0x77c35282ed019e 0x52c2bf8193028e))) (q (q (w 0x29641cb8291052a 0x46016804b06be 0x230445c85f715b5 0x25da03ac7650ee2) (w 0x271c536896704fa 0x1ba42d486810f56 0x5fc0bd84fd07ca 0x1d404581c503ae)) (q (w 0x5bc17b819f1aa6 0xefa03ac05500f6 0x1d40e6815d0af2 0x5bc13380550caa) (w 0x1334240862b0c92 0x2ff418b831501ea 0xd7c52c80111a5e 0x2bda008c04b005a)))) (q (q (q (w 0x61c13382e70232 0xc5407a84810c92 0x19540338d2f17fa 0x19e327835f14b2) (w 0x441cf86a30295 0x12c327835f00ce 0x2d6c2664011805a 0x171c5ec827b047a)) (q (w 0x4432782af00c6 0x46016835f0096 0x2f3a025c5790d25 0x12bc0254067968e) (w 0x176424a86788097 0x1d62c586e707da 0x33e2043c0111505 0x26e1cd82771ac6))) (q (q (w 0x28a04fc47b06da 0x29c441540a38de2 0xf340df819b039e 0x247c48c89130782) (w 0x67c00e8003122a 0x740af89248153 0x21451e40a98152 0x6fc41583c108ea)) (q (w 0x74001891f1226 0x2a40ea81d305f2 0x2d600880870caa 0x74c05a801d0d4d) (w 0x21c00886550152 0x29046aa868a8153 0xb405480b5842a 0x202054c0870022))))))))) (q (q (q (q (q (q (q (q (w 0x11c420b40818506 0x11ec6b682f7138a 0x2134492891f1232 0x2fc18b8d6c817f) (w 0x24940408be508f6 0x44019802d003a 0xc3c04d4081810e 0x20204dc1f706da)) (q (w 0x15743c54081833e 0xc6c3728677122e 0x18ac3d586811436 0x11c456d85a90f66) (w 0x248448c89130bee 0x171c00e8925123e 0x193c0cf80810caa 0xb400880a9010e))) (q (q (w 0xb40438011016a 0x7f46b0866c8103 0x13cc17982a10926 0x17dc08283170bca) (w 0x247c490884d0b7e 0x13e4288801d1246 0x21c054864f0102 0x7448c40bf8022)) (q (w 0x2fe00880bf01b3 0xeec3368ad90bcd 0x38627984f50926 0x2fe00880bf0a91) (w 0x7241138d6d08f5 0x144400e884d062e 0x152406c802d09f2 0x171c00880bf071a)))) (q (q (q (w 0xb404380a90c9e 0x21c00880b50102 0xfc6104081805a 0x48445981ff01b6) (w 0x39c084810716da 0x2b5c2f180e10032 0x1ff438d89b31576 0x17dc16d86b91012)) (q (w 0x27a00cc8b11222 0xcc00c82f71ada 0x193c49089230b7e 0xdc432086ec8033) (w 0x2c3404d847b0f7e 0x21b441580190b5e 0x7340cf891d109a 0x193c01981d503a6))) (q (q (w 0x204091801d005a 0x152400880870152 0x26ec21140198022 0x115c2b285630f06) (w 0x21420883ef076e 0x245c489814308ea 0x2134446886d1056 0x17dc32a89111242)) (q (w 0x152433286cf003a 0x4400c804b0246 0x21c054864f0b8e 0x7540e981cd005a) (w 0x1ddc2da40198102 0xc9427a855d07be 0x1340a180e7076e 0x244c042886d122e))))) (q (q (q (q (w 0xdc41df409b911a 0x121c0ca8be50c8e 0x15e42da8d5d15c2 0x20ac48e864f0136) (w 0x244c23a81cd03a6 0x2a400c84f90caa 0x754415802d010e 0x26e00e80110102)) (q (w 0x1e0407483a70f29 0xedc22b804d0aca 0x50c208808508ea 0x245c489850b0a26) (w 0x2134446886d1056 0x7432a891b1242 0x12c2a4864f09ba 0x75400c809b0cca))) (q (q (w 0x171c00881cd03a6 0xb404380a90c9e 0x21c00880b50102 0x102c5c24011805a) (w 0x17cc37d876d0776 0x18042ff86870d0a 0x2b6c4e382e50bea 0x23b417b818708e2)) (q (w 0x23ac50588e311ba 0x23bc47288a911b6 0x18ac697824f04c6 0x13c07a814b019a) (w 0x192c251835f0792 0x66008802d0ca2 0x23bc47183811091 0x1a042ae82f7062e)))) (q (q (q (w 0x92c4ff863f14ba 0x18c1a2805b0272 0x192c1af8019055e 0x2a0c0cf802d0022) (w 0x52c18a86e28033 0x8541af839f073a 0x192c00c804b9506 0x28a00cc02d0022)) (q (w 0x209c47080f1010a 0x23b443488491112 0x237c22f88ef11ba 0x192c29b8651009e) (w 0x7340cf802d0022 0x2a0c00c81d503a6 0xb4008864b0096 0x52008c0110ca6))) (q (q (w 0x8f40b84015855a 0x19ec26885968033 0x12cc34882b1020e 0x126c0d9888e8097) (w 0x13e0088a8a809b 0x582040c3650681 0x26e0788087879a 0x1ab4607827b16f9)) (q (w 0xabc2538d0d0f4a 0x171c0ad86ac813f 0x2d02051c2af1716 0x582054c2af13ae) (w 0x18b402680b595b6 0x24fc49c85110bee 0xc1bf884f126e 0x2fe008804f0c9e)))))) (q (q (q (q (q (w 0x2d206dc09f1515 0x24fc49c85f70c5a 0x2a2c3278257126e 0x1b403540b58022) (w 0x9140a880891006 0x24ec45b893910de 0xdfc0d38937127e 0x2a943278003035e)) (q (w 0x2a2c05a81310b42 0x1212035c0bf0022 0x1a0c2df83bb0926 0x41427a84f30bee) (w 0x24dc49f893b1272 0x193c001837f125a 0x1ac27c84ff1516 0x2992035c0bf0022))) (q (q (w 0x1e94207406d820a 0x36c03540b583ce 0x95c487406b8022 0x1ac06dc01d017f) (w 0xe3c3b6406b8022 0xb0c34286fb1366 0x1ecc31786310f56 0x11c456d85a9138a)) (q (w 0x195449c892b0b7e 0xd9c0c9864f042e 0x24d449483fd0692 0x9142fb88b51266) (w 0x24e4208816081c3 0x21bc497864f043a 0x38409e815102b2 0x21e043892c81c3)))) (q (q (q (w 0x39c07088b7020e 0x22bc184892a81c3 0x10a2072c2030caa 0x31a2074c34706ce) (w 0x16fc3d584f71366 0x24e45c6892d0926 0x193c2b08ba90cb2 0x5440ac886f125e)) (q (w 0x91407280e9027a 0x33ca072c5f7126a 0xbc4101833104f6 0x39445b82ad1862) (w 0x44026884f01c2 0xd240a38ce881c3 0x24bc5d4886e81cb 0x39409e8157029a))) (q (q (w 0x44070893681cb 0x39c082808681c3 0x16fc2014087926e 0x193c2b089390b4a) (w 0x5440ac886f125e 0x24d40fe820301d2 0x392075c2f3048a 0x54176892d0406)) (q (w 0x21c07588b7055a 0x22da072c131126e 0x3ae1b483d50592 0x24dc2fb80e501c1) (w 0xd9c08c40e18022 0x80c674800d01d2 0xbcc55282a503ca 0x414279813105e2))))) (q (q (q (q (w 0x13fc288892d109e 0xa006c93509f2 0x3407080e5834e 0x4449d80eb10de) (w 0x80c6828c0e801b 0xd9c0ac805507ea 0x914031834906c6 0x26c49640e1855e)) (q (w 0xc07088b70096 0x24dc49a85a1109e 0xbc204dc25701d6 0x95c04d8131010e) (w 0x4c42f24087855e 0x13fc288892d109e 0x26c07280868137 0x3ac006886f055e))) (q (q (w 0x1ac008804f04ae 0x3600e8011017e 0x13e07482410851 0xd1c1a282ad03c5) (w 0x1b6036884680d7 0x21e12382ad0691 0x7ac0f7810f0661 0x24aa036c06d081e)) (q (w 0x26e49c892f031a 0x3400889b71279 0xebc2638c48801b 0x32ba05fcaf90976) (w 0x1aa02fc05f0016 0x17c1a340e183f6 0xfdc09b405f80d6 0x28c05a406b87e6)))) (q (q (q (w 0x2d6670892a8147 0x19fa036c06d1419 0x1ca06ac0d501ae 0x1c31b40e58f4a) (w 0xeb431d8a3281d3 0x3ce122834881d7 0xec438b859d00ed 0x182c05e40f5839a)) (q (w 0x41e34b8bc481f7 0x43e15884b30cfd 0x1b2a088c61f0c8d 0x150c204411385d2) (w 0x26aa08ac3c903ce 0x45e28e8b0d088a 0x34c207bc0f70655 0x108459741198256))) (q (q (w 0x4861a88af08237 0x19e2091cc7b1351 0x4ce3638b65165a 0x21b44908121124d) (w 0x4d612481e28243 0x13d209cc2fb11e9 0x2262013c0270046 0x4fe27188570382)) (q (w 0x21bc42781a1111d 0x5260d58842828f 0x21b40908a1f150d 0x16520a5c9271242) (w 0x1020adc3ad075e 0x12242dd40419532 0x7e42ea86ac82bf 0x97429e86c282d3))))))) (q (q (q (q (q (q (w 0x2cba0b7c5890b1a 0x17a433b417384ba 0x73419041778d86 0x2f14361859d07f6) (w 0x2cc469e417f84ba 0x5dc277418d864e 0x68626484d502ef 0x68e36586530421)) (q (w 0x1e720a4c1a50291 0xf4c4f441a58822 0x6be1d68c66835b 0x57a0d9c10917e1) (w 0x146c512415f83aa 0x2dfc1578bcc8373 0x20042de81a4837f 0x1c144078493155a))) (q (q (w 0x21b448783510242 0x4864898921124e 0x16640e0c6530141 0x6dc43241c38b3a) (w 0x51e0a38149108a 0x171c2e0809f037d 0x157400e81210386 0x13bc2f78bc28243)) (q (w 0x48426488870a2a 0x2a2090c5990b3a 0x2820a4cb411616 0x166409081b78c9e) (w 0x27c1be41218b3a 0x245c2cc859d0142 0x29a04fc121003a 0x223204fc09f005a)))) (q (q (q (w 0x486489890f0296 0xa04307811319a5 0xd0c1bc826503e2 0xf7c02a805b09ea) (w 0x4841f0842502ba 0x19cc34c80a10a3a 0x1f6c259851d02e6 0x44e12b892e8143)) (q (w 0x742ae81c30142 0x2862cc809f0b3a 0x147412e81a1020d 0x19cc07a80a6820f) (w 0x2840e081730fb6 0x14742ce81071a52 0x16640db8599013e 0x8f424a409f8b3a))) (q (q (w 0x11cc4e840a18556 0x41e1448d3081eb 0xd12090c3d51911 0x2d02050c3470142) (w 0x78a0a5c20f0212 0x18c628805b029a 0x6de27d8bdc8343 0x6963d18adf0349)) (q (w 0x68a0e0c14d03cd 0x19bc294860707a2 0x14740b7804104ba 0xd0a020c5890b1a) (w 0x4844f6814d03c6 0x5440e0412187aa 0x5be00588c8829b 0xabc08f820905dd))))) (q (q (q (q (w 0xabc0db8b688347 0x194c0da8a82836f 0x2e20e0c1cd0022 0x33bc0e081c38ca6) (w 0x440da41c1813e 0x6c407a41c5839a 0x70402081c281eb 0x16ea0d8c09f19de)) (q (w 0x11a448781cd083a 0x106432e83891232 0x15043d18aa71a22 0x104431687050bee) (w 0x24844938925123e 0x7062ae891d1226 0x70409080e50b81 0x171c44388010926))) (q (q (w 0x70e00e809f0362 0x6142e68b7f0369 0x70c54541db8b8e 0x200424981c103b6) (w 0x740d885c7110e 0x39405341c3813e 0x3961ae85c70242 0x70c07281bf014d)) (q (w 0x124c04f801d0382 0x6c42e388871002 0x44e0e2811281cb 0x2f443408b7f04b5) (w 0x17dc089896b08e2 0x25cc4bb89710c5a 0x3944a68979122e 0x171c04f801d0aba)))) (q (q (q (w 0x6146aa40e58362 0x2a0c034847b0576 0x36c1d483191782 0x15a45a541138b8e) (w 0x43c0d086570302 0x14a42e085c70366 0x394089851d04ba 0x70604f81b1003a)) (q (w 0xe7c32b8cc70241 0x9740e0835d039a 0x27c08987bd0a3a 0x6c42e380e5003a) (w 0x6042b483488383 0x2a2c15782550342 0x39408985c1021e 0x6c42e3801d013e))) (q (q (w 0x7160bd839e8387 0x48415d8cc70142 0xed40e180b906ba 0x44c3de81c10b2a) (w 0x171c443809f003a 0x193c050c0e50362 0x2ed2089ca8301cb 0x3fc358412181ca)) (q (w 0xcbc4f881c7035a 0xe742dd8b390456 0x7340af839f17ee 0x1074294812106ba) (w 0x162407281130142 0x394473809f0b1a 0x6cc0a680a281ff 0x6fc20e85290d22)))))) (q (q (q (q (q (w 0x3fc157864b02d2 0x44c050809f0b12 0x133c5e140a381ca 0x189435640ff8992) (w 0x5361a2834906c2 0x18a0afc0e5173d 0x6fc0a686250302 0x192c0ad809f01fe)) (q (w 0xa1207fc2af0142 0x57a0a6c4c909aa 0x44c07280a301fe 0x18a433883428147) (w 0x71c213826904be 0x2fdc1cf832102fe 0x4841ae81cd031a 0x1624050811301ca))) (q (q (w 0x97404f80410b1a 0x78a020c0a30a3a 0x6840c08b4b1716 0x10434881b30226) (w 0x27c28e825d0a52 0x5ca020c0a30142 0x18a2072cbc30cde 0x3943488109026a)) (q (w 0x6045a540e58292 0x3940db862500c6 0x10f4224815b013e 0x57c0a685950c9e) (w 0x28405180410c96 0x41c33f40418226 0x91421281e2813f 0x12cc3398187068a)))) (q (q (q (w 0x15fc3a640a186be 0x27a051c35f19f2 0x6e404fc0a30142 0x286253835f14b2) (w 0x2840d78539013d 0x17041d484a70d36 0x1f1204fcb9f0082 0x129c6978d6d0486)) (q (w 0x27a050cb9f0262 0x1042e080a102ce 0x104407a409f8752 0x91c48388290143) (w 0xc6838bed070a 0x72c12d8b9f066e 0x6d404f858f02f6 0xea4020855d0b82))) (q (q (w 0x396115834c813f 0x2894212810b1949 0x5cc264817681eb 0x1f7407a81af1936) (w 0xc8c194864917da 0x306452d86c316ca 0xd7c0dd8a590892 0x27c34a83a90b82)) (q (w 0x5440c540f58082 0x6b4093812b03ca 0x29a409982b3194a 0xd5c67c85c704de) (w 0x296460c86c30c0e 0x2ed207fc69506d2 0x164c07f82b5094e 0x3fe1b48a59174a))))) (q (q (q (q (w 0x19242bf81c517d9 0x2d8c07f832300ea 0x1eec52c8ba506ae 0x164c2c8858f06d2) (w 0xea404f869501ea 0x6cc28340758082 0x28940dc8c5100c6 0x43c5bf85db0b9a)) (q (w 0x27c2538a8a813f 0x27e06d80750082 0x16e628805b00c5 0x2dfc12a85cd00da) (w 0x137467785c70cae 0x1b603a80db055e 0x43c08a85ef15f1 0x2c02584b301fa))) (q (q (w 0x1d404f806d000e 0xd9c623404b82ca 0x1d4008804a80db 0xd9c0d183ec8097) (w 0x52c0f3805b06c6 0x1a5414284b3196e 0x296c27d82f080b7 0x16c2e3806d023e)) (q (w 0x1a5465b82af050a 0x161432785c680b7 0xc6454189df0ca6 0x12c34a805b01b6) (w 0x222a020c04100ea 0x2d92025c0ef01ee 0xfa42da405b8d2e 0xd7c1918c2680db)))) (q (q (q (w 0x296400c40759a5e 0xd7c69d80750646 0x358c36340199a5e 0xd7c00740758626) (w 0x30e41ee85f2813f 0xc741e740db8c12 0x9541798c130502 0x3be00381090416)) (q (w 0x9140ac8b550501 0x3de652860e81eb 0x112032c2ad00c9 0x2c08640fd82aa) (w 0xec400840ff800a 0xb3409780e2820f 0x1440c8818f09a6 0x5440058347068a))) (q (q (w 0xee200803a80a3 0x122016ca150059 0x1ee422d40ad815a 0x11440cb819b0136) (w 0x116c0cc809a81c7 0x1e5c3c987850f3e 0x26e22880e309ce 0xf043098411111e)) (q (w 0x1b3449b40e38a76 0x1d040b0410b8ca6 0x4c442780f105ee 0x1704189893d111e) (w 0x6a4232410f926e 0xa4c1a3882d027a 0x339c674828104ca 0x5843a0893d063a)))))))) (q (q (q (q (q (w 0x2a2c00e890f021e 0x3c449b82f70b82 0x43e4478131109e 0x2140ce8a750d99) (w 0xd1c416813d0352 0x58414082650526 0xc4c18e8ce719d2 0x3c40878505127a)) (q (w 0x2a2c447801d121e 0x24dc098884f0b82 0x44e00e8b22821f 0x80c0898ce90691) (w 0x82c0f08015055a 0x7448785c11516 0x170410581e11a2a 0x2aec33641139516))) (q (q (w 0x47e3d585bf022b 0x3382059c2ad0165 0x33a407e41218ca6 0x24e4208809a824f) (w 0x14ec44781210c9e 0x303c49d892d093a 0x243c2e08a8b0406 0x1954545409b803a)) (q (w 0x4be3f78ad68257 0x18d204dc09b02c1 0x2af2099c2ad067e 0xbba09ac15701a6) (w 0x303c122812b0266 0x243c2e08a8b0406 0x52604d892f003a 0x5f427c850505f9)))) (q (q (q (w 0x213c0428475045e 0x8c080882d0502 0x24b4101888f040a 0x1704095892b0242) (w 0xbf20a5c0e71516 0x5f457f84f915ae 0x21408584750f06 0xa5c49b882d0b7e)) (q (w 0x175c1408653045e 0x2cc0a588b702b2 0x303c49d888f01ce 0x26c497892d0406) (w 0x48449c801d121e 0x17040a4812b1256 0x2a2c10182f31516 0x26e545864f0b82))) (q (q (w 0xc406384bf0ecd 0x19b43348661086e 0x1f7c0ce80af0162 0x29b43968713159e) (w 0xc60d487890f02 0x384030818902a5 0x104449781590aae 0x11bc0188457080e)) (q (w 0x20b404284750352 0x24cc1418279052e 0x7c44478929116a 0x91432a892b007e) (w 0x16fc2e0801d121e 0xc65458653126e 0x344078c631401 0x19b43638abb127a))))) (q (q (q (q (w 0x15742c3849309d2 0x16fc49785571676 0xd2c02c8653126e 0xc4140805501c2) (w 0x213c0b28939048a 0x39c00a88b7020a 0x303c49d82ef0542 0xbcc084801d121e)) (q (w 0x170404d8a8b0406 0x1e0461e8a04807f 0x104406e845710de 0x20b423a81a9007e) (w 0x1ec02a808901c2 0x24dc2df80310502 0x24ac0b289390ca6 0x22dc42782450caa))) (q (q (w 0xa840738109020a 0x26c00a82ef05e6 0x243c1018c0f1276 0x1704545888f003a) (w 0xd2c0a180c28063 0x114070893f10de 0x17044478935009e 0x744878245000a)) (q (w 0xd8c223403f9516 0xd2c061893f0137 0x1262057c01d121e 0xa04149882d010a) (w 0x2bc1a182eb0326 0x1540a8886f028e 0x223c49a803f027a 0x7448782450b82)))) (q (q (q (w 0x2ca201fc0e71516 0x2cec05b858709d2 0xa0402c80890aae 0x24fc589834b0ca6) (w 0xd2402780e105d6 0xfc497815901fa 0x17044478935020a 0x91400284510062)) (q (w 0x2be545801d121e 0x13c2eb8b1301e9 0x56402f80fd0692 0x17e122800b000a) (w 0x2c624e80e319d5 0x2bc496805f125e 0x243c01885c1126a 0x17e49d8a8b003a))) (w 0x11c0a8808119cd 0x23c01d121e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491069),(1,30),(4,1026919682631073927),(6,1117019163707097185),(7,76171513983568989845381297),(8,16644579511),(10,968376736571383955),(11,1585320401322639377),(12,626472924439766858985140256943),(13,1058466323049701515),(14,59),(18,101167351849095),(19,118761685377159),(22,1135030814108999833),(24,105565465681984),(25,8929093428670369226921),(26,69823878640316744065187990),(27,37783396492995787353456678),(29,977373488317800582),(30,5050852365374812762992500056113287),(31,3894638637699073297295585460215872),(32,1094496220117393614),(33,7121285486749288890539),(34,68915671624569631903293594),(35,475424290009639989392773832768),(36,1090000867967975594),(37,117659959230487),(38,105563317608481),(39,76472970648196653763477643),(40,8117544776917985763467),(41,68915893003520062491336849),(43,783720353071489158),(45,1121529912375287977),(47,4908818548674949073663175774699570),(49,1094478076094898346),(50,6936818045461833425043),(51,8486331036855090684078),(52,869295894897729693),(53,7416487435122425118868),(54,75264561508571018922795192),(56,76171514204269011489185972),(57,1094477526137757831),(58,1121515066753458342),(59,128108541313191),(60,8929264569304701395113),(62,1892538),(63,1094495120471548039),(65,68915671629080378624761991),(67,8670811988390866796691),(70,1094495670428688586),(75,113261375783055),(76,9187568539678377894089),(77,9334917296341887811648),(78,9298280542513306992820),(79,9187347847351838892209),(80,32342344757422828875407377),(81,626472622282283582506277453976),(82,9298280542513239957673),(83,2064566),(84,73450729886136376067539078),(85,8006783227888810475654),(86,599234314308446429700265689244),(88,475421869833427237734600794176),(89,842273747041968275),(90,8486466157489234174016),(92,138553499066542),(94,1121523865061089449),(95,599232500292500697545736077446),(96,1139544858761224364),(97,37782879876059936380395546),(98,116009685147786),(100,73450729886136926427553966),(101,9298262511619103187123),(102,76473708765685620539818156),(106,133605830647955),(108,15033909344),(109,5050891987919620723782104919621766),(110,2170443156859309796560849583915022),(111,136903225057464),(112,6936818045462168944774),(113,475401317651699871476204822592),(114,9335174031210347634857),(116,8929206034601757237383),(117,9335151508814030446797),(118,1491022),(119,5050919223204984701856975389048967),(121,842270998598467723),(123,1049465171444301974),(124,12618090908207934595091),(125,1121515067961434281),(126,68916852234211894783967389),(127,117657945956491),(131,127557845917879),(133,827001981138727808233929580558),(135,69520319010822682072244288),(136,130305819762860),(137,7932964734642850709568),(138,1860049874599952434),(139,626470808303217832652583919825),(140,534855084482554342030001234066),(141,623997044361362754164160659656),(142,8412710711340798935190),(143,13023919288826876018738),(145,601708682971479263127449272524),(146,2170413444786730174670787164913670),(147,37887440202998801213553430270368260160),(148,626472622319213121990771024044),(149,1695936),(151,1670901989120950342),(152,1515673),(153,40213893498623381985466142412925919370),(154,70730241049204429214081162),(156,9150449851754151936057),(157,111230473428308991383437360),(159,123155504037921),(160,1139547609755197624),(162,9187491977930661314694),(163,105563586494497),(167,707150362641645626),(176,12885540928),(177,1094495120404078731),(181,1089974476131958952),(182,1053941280395296874),(183,8633918497494601515155),(184,1026919682631098536),(186,927840490828922958),(188,1139547611231748280),(195,1139516821147631786),(198,1121515067424448672),(201,8412557571359201657000),(202,130307229155533),(210,12802603395938299633743),(215,1008927827197239452),(218,12550848672),(221,1139544861982597307),(222,1562812299193499698),(232,106115557081256),(236,12214476879),(239,7121285486199667286183),(240,91819019944070),(241,94018043199622),(242,98416089710726),(259,1035926881885814886),(265,1121530462130938039),(271,8966144560948835467414),(272,1026919682631073959),(278,1094502817254269129),(282,128103306305670),(283,1094495120404390089),(285,1094502817254269082),(293,1053937981860438154),(294,1053944578930204810),(296,1121523315305357481),(297,76171514204267911373553831),(299,65),(301,14631223386),(302,16711983320),(310,15704965226),(326,124806113878154),(347,1089971177462849682),(349,1121502422705234089),(351,1116998273120706712),(354,9335110967618539217053),(357,103916131229862),(362,1121520015226929305),(367,1094498966614499475),(369,1121530462734844057),(383,8966135553199758000274),(385,1121529912375124149),(387,1139547611231649980),(397,1099011914909573335),(399,9187505493131415617696),(410,76171514204267911373545639),(422,9335174031210347692209),(423,13355924648408021327914),(445,963853893275631759),(453,76473745605103084304244904),(460,75264672044902129350328464),(465,1121502422637977753),(468,1523894),(469,9150688575523980214422),(472,1121523865061171383),(478,15436529766),(481,5132066197919072479645585781776598),(483,69521167673662056447795350),(484,16242262243),(485,285871253210500892129143391648808586944534),(491,1040450275608510671),(493,68915671624569631903293579),(498,113259362132049),(499,1693419988130259000),(501,75264635291046463315312792),(502,124806650757288),(504,1116992773347090489),(519,828762946549137542),(521,1135041812513841332),(522,3837359667078278545440),(523,102266326073402),(524,13577366647034503503951),(530,119857237680263),(533,128657693171867),(534,1103507265045233832),(535,4624867291011779376985480034050182),(536,623997043402050974995499638963),(537,869297544769167533),(549,103366643605651),(550,1058448728716075162),(554,1121529913448792245),(558,9039773892012980691111),(560,36573806464478318751326230),(565,986391134678106251),(566,1026919682966642856),(571,842273747645841542),(577,1026944424327389391),(582,123159329751184),(586,1026919683100868776),(589,864774697848676383),(592,139104060145757),(593,8633945524040772264110),(594,1139544861848379573),(595,1859759),(596,599232499111769452597506064552),(602,601707171482019217629267410998),(610,1135041812513890484),(613,76472970675220451356410024),(620,9298167934925336166493),(623,1121502421430018193),(624,76171514204247570341306537),(646,6789212565475876470904),(652,1026940026482163865),(656,70126220951343373172916375),(658,9335115474518849102011),(659,75264561522086766345658570),(661,1121521666105114777),(664,9150593986187239162008),(693,5111783787408283524468123253457064),(705,1139531114798727325),(706,76473745663672971553079447),(721,69520355917831526730317998),(731,1053939631262097546),(736,1573046),(737,7121285487298574753916),(739,15705358563),(741,76471679376112044857458838),(742,136355885326525),(743,1067450430144184464),(744,623997044361362731071933178036),(745,1035937327380496551),(747,599229175598796675348692066443),(764,4464634542775027302448),(765,626472924070831977511016300697),(775,128108541313192),(780,869297544769151130),(782,123706736386193),(785,1892534),(799,1139540462862344379),(802,138554371817644),(803,130307833036972),(804,1067478468093370536),(813,133605831155925),(862,9150454359204419666040),(863,8929093430319905046642),(870,12322888959833657188366),(900,1139540461050355805),(903,9187347846252058771629),(907,1121502422369714342),(918,3547423),(922,14020088509750529400861),(928,36573806468986317968965654),(929,1139516821147066461),(933,1094478076094881962),(935,76473745663674071132086487),(939,1693419987257720888),(949,702641815480746012),(953,1053922586415644778),(954,1121502422705299632),(972,3579064710502537232398),(974,1630371791766306890),(985,36574286156395326617550880),(991,1117027414004408500),(1000,3416427),(1006,103366643761299),(1014,12765709898993713274909),(1021,1657381842778980369),(1024,9298276039463033012434),(1029,309517956149306867213540851746),(1091,133605831188693),(1113,837749804301860922),(1115,864771402066083904),(1116,927821796849270862),(1120,1008886590141939808),(1129,1135006073687965820),(1236,1094495120471548102),(1238,869297544769175725),(1240,125359158403281),(1241,3383655),(1245,3449209),(1249,36574286124867380446691360),(1252,1693419988130259032),(1253,3039579),(1260,128106997809320),(1261,1026940026280878283),(1266,1585320401054146577),(1273,1121530463070388391),(1279,1139544861848338603),(1282,851266649557827642),(1283,15503573070),(1289,3514721),(1290,1121520015226888345),(1291,990912328639283375),(1292,118211594018951),(1293,3383643),(1296,1134987379708313724),(1297,76169447916704787734986908),(1298,1139536065151606984),(1300,3449175),(1304,3088727),(1308,819735405792378934),(1309,76171514204269013838307544),(1313,1139536064883155144),(1314,37782879826520341418999822),(1315,2892119),(1316,3416445),(1323,37782879876059935574990862),(1324,16980418748),(1325,1139547611231617208),(1326,869297544769192109),(1327,133606032556210),(1328,1139516821147631770),(1331,623997044361362754163825082568),(1334,3383631),(1337,27808651554922487624187926),(1338,2744607),(1344,539802914745270831757384581259),(1345,1523886),(1347,104576695564619044209549341),(1349,1573038),(1352,95667310641286),(1355,8265123215508995563547),(1359,869297544702107818),(1360,16711983288),(1361,842274297670189203),(1363,3481969),(1366,3383659),(1368,98967724851368),(1369,1116994424628682904),(1370,100067303014454),(1372,67707926414585169974591632),(1373,3383667),(1374,8634062630277010899082),(1378,102816753819802),(1383,3416435),(1387,1612355193965133894),(1389,3984965147614729855008),(1391,3481963),(1394,1103514963975757970),(1398,1139544860908855483),(1399,579413066993516285054074077322),(1405,1094495120404332698),(1410,118211594215559),(1414,1026944424662982860),(1417,9298023808193931911324),(1418,1121521666642092236),(1421,120410617782426),(1426,13872496542762007986201),(1433,972895731106586831),(1445,1094477526070542490),(1447,869297544030929050),(1455,1094498968963555482),(1460,1094498968359362743),(1463,828762948495392911),(1469,104576031414278396255133725),(1470,134702725243050),(1473,1589814654229102662),(1474,29319698112943136233275424),(1479,1035925232752582790),(1480,1878135743177392220),(1487,1491118),(1497,37782879934616629288829007),(1507,1121520017039089872),(1508,98416425255046),(1509,16308920494),(1512,4612208495364770857040),(1519,8966135548799832473746),(1520,95667176087633),(1521,1094498968963571890),(1522,1139516820879220912),(1526,1139516821147566234),(1527,986391685037965469),(1529,9335115471767922434203),(1531,1058449279075721355),(1535,1094498968963571893),(1536,4125982265370929530853476849990690563553026098),(1539,75264635309063060177035447),(1543,1094477526137757862),(1544,37782916796570231252451357),(1546,136905573728345),(1548,1121521666105204940),(1549,73450582456316567458594962),(1554,1139547609687875765),(1555,8929070911221921120426),(1561,968376736504135827),(1564,1121523315305275561),(1565,15101239470),(1573,130306826453197),(1576,1094478076094898330),(1577,1040432681274695830),(1589,1121502422705299616),(1593,851282596369686674),(1602,12618090910408166268950),(1605,9187577528183787217063),(1606,8966104026902922125513),(1608,1139547609419415733),(1609,1139544311153000629),(1617,15369437304),(1622,1139547611231699154),(1623,599229175598864247485581377675),(1631,1504255607157899278),(1632,56219478263038699408637976),(1635,8412584591307564245127),(1636,68915892971992665942253714),(1638,100067639132328),(1642,27808651518889292021841934),(1644,36574286205938771480215602),(1651,864790096045736000),(1652,58035339234529919429312576),(1653,105564861153344),(1656,105564861186112),(1657,102816753819818),(1658,76473487157030168680571050),(1659,76473560948512811589664939),(1660,1139544861848338604),(1662,102266326302778),(1663,1089998668676251814),(1665,100067302817846),(1666,833262149740863630),(1686,8486321992267675230262),(1687,1139516821147680944),(1692,1139547610761617589),(1693,9335174003719671251113),(1702,9150404799260976144438),(1706,869295345141883040),(1709,128108541386920),(1710,117112015798416),(1718,1139516820946280621),(1721,8929061902373466046630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1865465 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xd0a040c1a5150d 0x26e00e890f0136 0x24fc040846b125d 0xa84023886f0136) (w 0xc42e0888f00be 0x2a2c00e890f048a 0x11c2df8cea808f 0x2a2c678893b1516)) (q (w 0x12741e3892c808f 0x272c2a3405f8926 0x16fc208805f0cda 0x564497864f1272) (w 0x314c49b8451027a 0x24ec02382f10542 0x1704545801d121e 0x17c0de8a86815f))) (q (q (w 0x24dc2df8451111e 0x17e2e08a8b18a6 0x64c1358b6f00c1 0x914178800501c2) (w 0x243c01889350b82 0x1e72030ca8b003a 0x1fcc56f8061080e 0x193c49c85bf127e)) (q (w 0x243c0188935009e 0x2a2c6298937003a 0xa02030c93b0b82 0xf1c49e85d71916) (w 0x19a424986810d06 0x17c49780610cda 0x2c4c32789390b7e 0x114070893f10de)))) (q (q (q (w 0x1422880af009e 0xa8462989370016 0x91449d804705e2 0xc449a85c11516) (w 0xbfa023c01d121e 0x184c01f85c7020a 0xd240ac892f0016 0x2a2c12285c1055e)) (q (w 0x834678801d121e 0x11c1578c0f05e2 0x1704545801d121e 0x21c2e340478062) (w 0x83406280cf16d2 0x17e0398c0f116e 0x24e4030c49d01c5 0x24dc00a864f125a))) (q (q (w 0x243c105820d116e 0x11c2e08a8b003a 0x42445b40739276 0x5600e890f002a) (w 0x2a2c32780b11271 0x17c00a892d1276 0x1704545801d121e 0xbc42e040af808e)) (q (w 0x18449640b1815e 0xabc03982f280c3 0x7448780af0162 0xbcc2e040738b82) (w 0x82c55188b6815f 0x744878047015e 0x4d2057c5c11516 0x672043c157010e))))) (q (q (q (q (w 0x21408580b194ea 0xa4c1a3882d027a 0x3f4140814704ca 0x223c49a81930266) (w 0x193c080892d01ce 0x21c45b820b0046 0x243c54585c108a2 0x22dc10582ef003a)) (q (w 0x2bc02f8015010e 0x11440238073125e 0x1704545801d121e 0x305453940158062) (w 0x5600a81608063 0xcc2023c27b1515 0x7448786af19e6 0x19202fc0150262))) (q (q (w 0x195405a406586ca 0x1fb43d08a2909ce 0x213c49680f11516 0x1ce44780150262) (w 0x127449d84a70cfd 0x55c06b892f00e6 0x339c032886f0692 0x24fc02f893d0626)) (q (w 0x78449680470136 0x82c10682030226 0x2a2c00e890f05ea 0x1ca023c0150b82) (w 0x24ec545849d0ca6 0x7448785c1055e 0x49202fc86f09ba 0x28a430a861701f2)))) (q (q (q (w 0x1e0c2df862d0fa2 0x193c08589390f02 0x24d418e8009049e 0x2a2c447801d1252) (w 0x4e00980150b82 0x1a0c2728a311649 0xbdc009893d0a0a 0xabc49d82a50027)) (q (w 0x3c400e890f0b82 0x223c00a8131109e 0x3c417b846080cb 0x54098888f109e) (w 0x42c09e80b080e7 0x246748367068e 0x24fc039893d063a 0x24ac05a882d00ca))) (q (q (w 0x43c03d80910116 0x2a2c49a8653126e 0xab40f282e5054a 0x7448785c1008e) (w 0x223c42780f109ba 0x19600a8131028e 0x24ac24e80e319e1 0x213c078801280e7)) (q (w 0x4e44780150262 0x24fc16281330b05 0x20b4039892f0026 0x244045892b016a) (w 0x2a2c49b810f00f6 0x79400a82e5054a 0x1704157893b055a 0x19426e801d121e)))))) (q (q (q (q (q (w 0x4e54580470ca6 0x19600a82f70ead 0x1ff2048c935024d 0x24e403285bf022a) (w 0xc74032c64f127a 0x286427c84930122 0x24ec150802701d2 0xab40f28653126e)) (q (w 0x5402382af054a 0x744878a8b0b82 0x4ba057c013125a 0xbc49e866d0776) (w 0x2af4118831d0926 0x195415081550122 0x2bc32789390b7e 0xab40f28653126e))) (q (q (w 0x2a2c00a82a505ca 0x170402382af1276 0x24fa017c01d121e 0x336419c89ff0d06) (w 0xeac19885f71a0a 0x24b415082f7127a 0x193c49c85bf0026 0x4c41528653126e)) (q (w 0xabc49d8a8b002a 0x7448785c1008e 0x3354250893e8163 0x4f4042847514ae) (w 0x9a41498045105a 0x24674828304ca 0x1044058831d01de 0x58449c802f125e)))) (q (q (q (w 0x223c49a80af0c9e 0x5415282af1516 0x170402382ad03ca 0x4c496801d121e) (w 0x1f7c600813a805f 0x11643c08a6d159e 0x109404284750776 0xa4c1a3882d007a)) (q (w 0x24674828304ca 0x58449c831d01de 0xa84447864f0162 0x79432989371276) (w 0xabc15282e5055a 0x2a2c2e08015008e 0x24b449a801d121e 0x2792004c02f0026))) (q (q (w 0x193c4988939023e 0x4c44278a8b0a3a 0x194017c4f9002a 0x286427c882d0926) (w 0x24b400480270116 0x24ec32989370026 0xa8415782ad03ca 0x2a2c00e890f008e)) (q (w 0x15ec1bc40098b82 0x155c56280e10af2 0x24bc05f80608027 0x24dc00689310026) (w 0x170400e890f0ca6 0x16402a800b000a 0x24545808f1256 0x24ec00a8131057e))))) (q (q (q (q (w 0x28ea006ca8b19e2 0x155c07b8493005e 0x20449785d70ab6 0x194c49c89370b7e) (w 0x114150886f0c9e 0x164005888f0692 0x224416808f1256 0xc74027893f1276)) (q (w 0x2a2c1228b4b001a 0x15449a85c1002a 0x3600e890f0012 0x3841728b130501) (w 0x564048804f0692 0x341400285c1126a 0x241228cf3001a 0x7448780151516))) (q (q (w 0x24fc02f892c8027 0x13c1a48045017e 0x2c00289351696 0x3468285c10ca6) (w 0x243c0048245002a 0x24bc5458655003a 0x43c49640278026 0x5415782e5017e)) (q (w 0x34329800b000a 0x7448780090b82 0xbe0098a8b0caa 0xd0c49f834b0185) (w 0x544437802f0136 0x4c4978027027a 0x540068d0502c2 0x744878009048a)))) (q (q (q (w 0x265458cf11516 0x2cc1a48055116d 0x24173801d121e 0x43a006c0150b82) (w 0xba409884dd06f6 0x194c00a85c10012 0x3468240139516 0x22dc4978245007e)) (q (w 0x4c496810917c6 0x744878b6901a6 0x170400482e70262 0x24e40b084a7002a) (w 0x24ba013ca8b0c9e 0x340ac8d05007e 0x42445b82450692 0x4c400e890f1866))) (q (q (w 0x170400482e705d2 0x193c49c8161002a 0x21c497400d9516 0x24b407f80730026) (w 0x24dc013893b001a 0x4c400486550ca6 0x243c54585c1002a 0x82406d4009803a)) (q (w 0x119c326842a801b 0x296a00ac5b10027 0x1062013c5850e9e 0x17d42d287b1154e) (w 0xbe36386c509f2 0x309a01ec43d084d 0xfc409c403f99e6 0x2612b8008808b))))))) (q (q (q (q (q (q (w 0x1152023c0fb0771 0x196c02d405f8646 0x1ba434f848280b7 0x1d0c33040618b6a) (w 0x225200bc47f002e 0x12da032c8fb070a 0x1ce264854b01ae 0x20600e81b511e5)) (q (w 0x21e48587571209 0x14042d48a471909 0x28942d784048117 0xc64008408f8b62) (w 0x3142e38b688123 0x9141238c0f041a 0x2be24d89308137 0xc64635800f0741))) (q (q (w 0x2c61ff860e801f 0xada05ac3850005 0xd142db824b0e1e 0x148400640b7868e) (w 0xd4128822f0412 0x16dc12f846d000a 0x187c372400d8632 0x7246078376817f)) (q (w 0xc5c4698d550406 0x8d46ad80ba8187 0x113c60c8046818b 0x16c246810d00b2) (w 0x195401180950c8a 0x614140864f094e 0x33240618183039a 0xdd46b984df1aaa)))) (q (q (q (w 0x80c17980d106ee 0x46a023caa1092a 0x32bc2ab855b09d2 0x182c0cf80dd12f2) (w 0x28140388d551106 0x210423a837f127e 0x2f24453808900b2 0x344073807b0046)) (q (w 0x268419d82af0666 0xa0432a895b0c9e 0x11c157809d045e 0x2a8424a820305e6) (w 0x1474171810c808f 0x1dcc5d988c080b7 0x13a404484d91172 0x4b402d810d03ae))) (q (q (w 0x13140048d5506ba 0x8c32785f509f2 0x1c604e822905e6 0x67454b83e50b4d) (w 0x206c40c872d1426 0x16d400184d90db2 0x1ec04486551aba 0x1642ac835d0696)) (q (w 0x25c2318bc680b3 0x8c0e981d5021a 0x164023407b8172 0xce419d8bc900f6) (w 0xe6c08d8a670826 0x8bc305819f1a5e 0xabc0f88c39031a 0x8c07382a5055a))))) (q (q (q (q (w 0x1a041d882e71542 0xb5405c40598426 0x104c2b583d7021a 0x24c04b805517da) (w 0x10cc1ad825f00a6 0x84c02c8495135a 0x8c15282ad055e 0x2d3a02cc2e71542)) (q (w 0x97c029809300aa 0xa9424a89ad0866 0x1ee1738aa10046 0x18242fd80ab19fd) (w 0x2fb204ac1f1014a 0x14c02b809300aa 0x16c05c40559a76 0x2a841528055098a))) (q (q (w 0x8c02c807b05ce 0x1c202ac2af055a 0xce419d80470caa 0x15414a82bb1a5e) (w 0x16403d81f1012a 0xb9c15282ad055e 0x24011c02305d6 0xebc1ff8430808f)) (q (w 0xa94157809d0c1e 0x31ac0298ab880ab 0xabc1af8d2f016e 0xe8202bc2a5055a) (w 0x6ac057405980a6 0x16402688571132 0x173a026c19f027e 0x2f840454059845e)))) (q (q (q (w 0x2e469788e100a6 0x155c57280be80e3 0x189c2ad407b8aaa 0xfac37084b9068e) (w 0x12203dc07b0282 0x22e1f586dd0a9a 0x22c37583c30dd1 0x15c03d833b067e)) (q (w 0xa0202bc2ad055e 0x193c66486550266 0x1ee15282ad055e 0x2a8403d80570171) (w 0x404173802505d6 0x15e00484770212 0x10e66480430501 0x2124476807111bd))) (q (q (w 0x2a84026804311c6 0xab415780570012 0x9417580e7054a 0x11dc084810105ce) (w 0x1bac117808e809b 0x2fb405b862108da 0x32c2b3803080af 0x12740a1805711e2)) (q (w 0x7c07388e102ba 0x23b461d80030056 0x21a408488df055e 0x10c04f8c6b039a) (w 0x11dc012804d1542 0xab415282e705d6 0x11d40428a44803f 0x149c46e88eb080e)))))) (q (q (q (q (q (w 0x15436386510c96 0xabc47884e10196 0x209c1418c3b0006 0x442018caa100a6) (w 0x1bac2a8843f04d2 0x27c00f80310af2 0x2a840218c3b0972 0xb9c1758025009a)) (q (w 0x11dc08482af054a 0x13e41e5401f855a 0xd743638c0710d2 0xe6c47880cb0676) (w 0x237c25c801f1a5e 0xabc0018c3b11da 0x2a84021810901ce 0xbac23b8025009a))) (q (q (w 0x2415682a505ce 0x3064295810c803f 0xab402180088063 0xb9c55082eb054a) (w 0x30ec05c4047808e 0x374434404d8196 0x209c0a8808508ea 0x34029819f17da)) (q (w 0xa941af8d2f18d6 0xb9c550801f01ce 0xf24545888911ba 0x1b1a02bc8eb055e) (w 0xb9c05c804d0a3a 0x5645f6404d9516 0xf2402b800d11c2 0x34bc55082a5055e)))) (q (q (q (w 0x7c002810d009a 0xb9c0238a8b055a 0x164365400d8c96 0x75c02e851d0092) (w 0xd7c1248bf717da 0x14c00686571a5e 0x1341af8d2f18d6 0xabc08680471516)) (q (w 0x2a8400f8005055a 0x173c384400d85ce 0x1b2c2fa822f082a 0x31ac1418053025a) (w 0x22241af8d2f034e 0x238c05c886911ba 0x8c50a83a30086 0x2a8417582a5055a))) (q (q (w 0x36004800d05ce 0x2b2023c59300a1 0x16c363404d8492 0x104c599810c80a3) (w 0x1440a28a1500da 0x10c00680050172 0xbac00f8aa10046 0xa9417382af055a)) (q (w 0x8bc328805480af 0xabc04e80570736 0x15e15282e7001a 0x4b40d789d90d95) (w 0x173c0ac81d70dd6 0x2a84027846d07b6 0x13e1af839d1a5e 0x17ec018804703ad))))) (q (q (q (q (w 0x13c0f8822f0762 0xe746978aa1000a 0x15e404c403186be 0x2854030810d144a) (w 0x34bc0298031028a 0x8c021805706be 0xbac15282ad055e 0x2a84006801f000a)) (q (w 0x36006812b05ce 0xc7417980350669 0x3415282af092a 0x88c0728d72803f) (w 0x89456281708047 0x31ac1af800e8063 0xd658a86ca801f 0x80c21981df02e9))) (q (q (w 0x22021c00911ba 0x14740834047953e 0xb407f82290022 0x2405c8a911562) (w 0xd6c32a802d8052 0x61c06780470686 0xbac17480430012 0x5ba021c2eb0692)) (q (w 0xbac46e802d0c9a 0x10c1ad833d06be 0x1af2016c00906b2 0x81c35f816d006e) (w 0x113404d825311a6 0xd64016820d0406 0xd2c1af833d06b6 0xba417581fd0012)))) (q (q (q (w 0x281c5c7402d8086 0x10c016839b04e6 0xa6004802905d2 0xb600487170021) (w 0xde004800d0021 0xa601b80290059 0xa4541801d082d 0xa468188d48053)) (q (w 0x64a014c003070a 0xbcc17884330406 0x19544a88091005b 0xde00480ed0052) (w 0x10e004801101d9 0x4c22180df0921 0x2e3c2e9863f004a 0x1864111805304d2))) (q (q (w 0x2e469785cb0ca2 0xc6417882f311ce 0x18fc01280148027 0x2d3c2b58b8f0ba6) (w 0x26b40f8800f0ca2 0x26b42e7846d0632 0x7a00ac31903e2 0x4c30e80150b96)) (q (w 0xbcc1788bcb054a 0x239c0218319001e 0x3b4014803711ba 0x105c54140138012) (w 0x31aa009c01d0026 0x1dd200ac1cd06e6 0x1292014c3710536 0xffc03b40378d42)))))))) (q (q (q (q (q (q (q (w 0xaa4181805f0e2e 0xc3c165839c8087 0x128c3258066808f 0x13e5f282a5061e) (w 0x168c06484e100a9 0x10ba029c3190eea 0x3417782030416 0xc645508433005a)) (q (w 0x3600682f2805b 0x112a02ac3190e2e 0x297a02bc0b304c2 0x2d2c130803107da) (w 0xc61688225055e 0x34c02b828d16d1 0x314202bc00b0166 0xabc17882f50062))) (q (q (w 0x129c2f880a88063 0x15c17a803101aa 0x33d2003c2af000e 0x34177403183ee) (w 0x15e2ec8648801b 0x4a02cc36917dd 0xed4075405b83b2 0x17e3a0801280bb)) (q (w 0x132030c25d14cd 0xc4c1c5404d97ee 0x1b62d6811680cf 0x1092038c5cd0cf5) (w 0x56407940778af2 0x22e1b68c9280f7 0x23e1af8a590995 0x8a048cd551505)))) (q (q (q (w 0x8e0f980110632 0xc64304817900f1 0x88417740798022 0xc643578ca30a1a) (w 0x1e401140938022 0x93414086568047 0x301c002802500ba 0x35cc068869500a2)) (q (w 0x4c228871705e6 0x1e418c86af1946 0x1dd41b88be50126 0x194c03340518022) (w 0xffc013853480bb 0x5e432d82f3025a 0xcc10185c714b6 0x35b4327809300f2))) (q (q (w 0x4418c86af1946 0x440f9805c804f 0xb5c64581d080bb 0xe841328093008e) (w 0x2440088c6b0632 0x1dd2048c011001e 0x10c0f8822f06ee 0x35741fd80610c1e)) (q (w 0xc64365801308a2 0x1cd440540618022 0x1fec32e855d0516 0x18434085f50b6a) (w 0x140c25e82130d96 0x1f7c27384e509f2 0x1e0c5368a491452 0x3c41e086cd0f02))))) (q (q (q (q (w 0x73443689270632 0xe1c2d082db1982 0x244445880110d5e 0x20ac0428475123e) (w 0xc00981d5003a 0x18b467e40958122 0x17d45e3855d17a2 0x84c36580610d02)) (q (w 0x11d404a89150a3a 0x7454189271056 0x7340ea80110632 0x18603e80130122) (w 0xe640658a5d0125 0x82436283b109a2 0x4418c800d041a 0x1dd41ac809280fb))) (q (q (w 0x1f204ac0110e1e 0x3404881d50bda 0x1f6008831900c2 0x184008802d00a5) (w 0x1c0a2402d80fa 0x94c11480bd05e2 0xd6404a8083003e 0x1f4016839506b6)) (q (w 0x328c0488061001a 0x1e00883190d5e 0x14404982031505 0x1dd45f28d2f06e2) (w 0x7e00880070632 0x19c0498d6d0951 0x4418c834d0046 0x2e3c03b86ea805b)))) (q (q (q (w 0x11b46b6826917da 0x27cc11186a10126 0x7c016800d06be 0x5418c86af1946) (w 0x1b2a00ac011000e 0x173c37585af0bda 0xd7c111820d03aa 0x4418c800d001e)) (q (w 0x2a0c007c015000e 0x35b402e8092803f 0x3c011801f005b 0x3e00380110632) (w 0x34bc1b880790125 0x54007877517ca 0x1e0088319000e 0x4418c8d2f1505))) (q (q (w 0xe845f28d2f004e 0x3e00380110632 0x8c00883190059 0x238200aca83001e) (w 0x209c47588890142 0xa4009815911c6 0x9a431f864b0aba 0x13c2368bed0126)) (q (w 0x1abc651800704ee 0x3c18c800d0446 0x83c54880150022 0x9dc027846d0fba) (w 0x3411186af1946 0xd7c00780110632 0x153401e401f802a 0x7c32b8049009a)))))) (q (q (q (q (q (w 0x2fb403182690c7e 0x9dc027846d0126 0x54006835f0446 0x328c0098451001e) (w 0x3e00883190d5e 0x5600780070171 0x2c4362401f8c9e 0x174401982cf00ea)) (q (w 0x54329800f0632 0x8e00880550e2e 0x7c6638aef0ee9 0xc643578ca3004a) (w 0x194c011804300aa 0x3442078011002a 0x4418c871705e6 0x4418c82de803f))) (q (q (w 0x11c43168c108047 0x28843b988b30ed6 0x288c0cf80231182 0x10c04980690866) (w 0x3c00883190026 0x171c00f820b0406 0x8e00a80070ca6 0x8c129845d13e5)) (q (w 0x3c00f80150ca6 0x5432780110632 0x8e00380d8803f 0x245c2af80a119f9) (w 0x3c49380070172 0x1062012c88d0026 0x29b436587df0bea 0x4c3cc8cbf09f2)))) (q (q (q (w 0x21b2013c0110632 0x15742b78557029e 0x2e443d640298a76 0x101c01485a7005e) (w 0x193c490862d004e 0x20ac4468085004a 0xf9405c801d124e 0xc6400984510046)) (q (w 0x1400780070022 0x77c0494023803e 0x3400a84330406 0x8e00883190046) (w 0x5410182990129 0x8c0088319001a 0x14d40468a80801b 0x2ec1fc89b113b6))) (q (q (w 0x1bc06283b10076 0x1744049869704f6 0x328c4f9820305ae 0x1400780070d5e) (w 0x1dd400f8089001a 0xa641d081cf0396 0x9601180110632 0xb2c140823f06ed)) (q (w 0x1dd41d081cb004a 0x4418c82990112 0x34011801f001e 0x3600780070172) (w 0x160028277171d 0x1c5c0238cc90171 0x340cf83a1000a 0x4418c86af1946))))) (q (q (q (q (w 0x7c005800f000e 0x143298014800b 0xea457680a6800b 0x29a003c009000a) (w 0xea2005c009000a 0x3e004800d800a 0x191a008c005173d 0x1b3c0054015832a)) (q (w 0x8e6968906803f 0xd1a012c3590e95 0x15545ef831b0b9a 0x31cc0384027895e) (w 0x1405a89088053 0xbe5f1802d8012 0x5e3ef87ab002d 0x242a019c12919f1))) (q (q (w 0xef41c28d4d00be 0xc002804b00ca 0x1a5436785c305ee 0x193c1af839b19f2) (w 0x1cc656403b8ca6 0x4c4559403d860e 0xec11e8b4f007a 0xd7c1cd8005094e)) (q (w 0x9434e8cf68077 0xec14a8291011e 0xd7c060402586be 0xec13a8b7c8077) (w 0xca01dc295011e 0xe6c00c803f048e 0x941af80050076 0x6411e80308033)))) (q (q (q (w 0x660088005004a 0x4dc03580210071 0x176c216402189e2 0xc660c8c90804b) (w 0x2d400480051215 0x6431d80308073 0xc8c0fc80371a72 0xde257802c8063)) (q (w 0xb201dc67b0059 0x2bec016403d8566 0x11e33287be8087 0xb2024cb5f0059) (w 0x221c016404b9002 0x13e4d4802c809b 0xb2028c65b0059 0x306c0164053991a))) (q (q (w 0x1765ff802c80ab 0xb202fc4b50059 0xc6c016406180fe 0x196332816a80c7) (w 0xb2033c6650199 0x8ec016406982c6 0x1be11b802c80d7 0xb2038c21f0059)) (q (w 0xc1c0164073845a 0x1b6332806c80eb 0xb203bc0d50059 0x23401640418082) (w 0x1f6091802c80f3 0x309a01fc665007d 0x32b4016407f8cca 0x216045802c8107))))))) (q (q (q (q (q (q (w 0xb2014c0290059 0x19940194027804e 0x7e00f890c805b 0xb2019c4711709) (w 0xd7c697864f1566 0x2e7c00481d70532 0x22600581b50b5e 0xc045cb7b120d)) (q (w 0x2e7c2c0864f11fa 0x240c00580890a32 0x1eac50d801310d6 0x15742d788ff0b4a) (w 0x2260da819f09f2 0x2e7c001864f0115 0x160447e855d0026 0x1eac50d89031832))) (q (q (w 0x15742d788ff0b4a 0xe040819f09f2 0xc00cc0190011 0xe00e88f310d6) (w 0x241af82bb00c9 0xc61288d500cb 0xe00f801d11e6 0x23cc00cc019014d)) (q (w 0x17e455a408b803a 0x18ac1698d2f0506 0x1c31f8681008e 0x22446a80a70012) (w 0x23cc001890b0116 0x1fa001c4f9003a 0x18fc61282bb00ae 0xeb4298404786be)))) (q (q (q (w 0x3e00c800e80af 0x1b42dc81cd0011 0x2434481800f0b1e 0x202000c0030002) (w 0x141de4019833e 0x16f4340806280db 0xeec4828ad71392 0x1fe481804f00fa)) (q (w 0x6ec37380d10051 0x2b6c340862b0076 0x23e402285f71392 0x193428c8905010e) (w 0xdc08e807f0c96 0x26cc481857d0b02 0x16943d789bb0f56 0xa648580190aba))) (q (q (w 0xbc03b80d100e1 0x1a42db403b80aa 0x11469783471992 0x12c47f89c305ee) (w 0x3064586890b0b9a 0x17400c84f90a32 0xbc01e80630d02 0x171c02489030076)) (q (w 0xdc2aa855d1636 0x11c45c185a6808b 0x46418f40558032 0x23fc2bc804b006a) (w 0x14c1dd88f900aa 0x101c0378045009e 0x10c58d83b90aba 0xdc03580490aaa))))) (q (q (q (q (w 0x171c01d802f007a 0x2fcc58d40359206 0x2c3402585771896 0x14401780370a3a) (w 0x15c50b8b9e8087 0x40c02780430106 0xec2aa815900be 0x2c01b84f71206)) (q (w 0x28e400d8034808b 0x2c6c60c806100fa 0xbc01e803700e2 0x241200dc9030076) (w 0x242c4dd85f31392 0x20c3d7807307a6 0x23fc00585a51486 0x18458284f90086))) (q (q (w 0xdc00c815900be 0x18c34089030076 0xa401a40498aba 0x2c1401584f90be6) (w 0x240c038806b00c2 0x6c025857911fe 0x9a014c037009a 0x6c0148a3900d2)) (q (w 0x240c01d802f007a 0x23fa00dc049009a 0x13e402188f90066 0xeec02f806107b2) (w 0x1554022840702b2 0x6401d801b00f2 0x235200dc0371206 0x28a00dc01b094e)))) (q (q (q (w 0x17dc32787b30d02 0x2e7c004805b0a32 0x242c3118905001e 0x23fc481801909f2) (w 0x6600e88f30002 0x7c00c8c19001d 0x72402b40199206 0x2c0048593008e)) (q (w 0xc00e808111e6 0x646a80190002 0xe0048005001d 0x40c33384930041) (w 0x55c0f181d71576 0x1ec02c801705b2 0x20a46668a61030e 0xa6414a8681004a))) (q (q (w 0x35b46978cf90506 0x8c00081b5033e 0x1405a835f0c9e 0x1684008800b0ca6) (w 0xb41698064802f 0x1401f823d19f2 0x149200cc00b06be 0x35b400b88ff002a)) (q (w 0x2d4000864f0032 0x3400880050016 0x2c01880648003 0x145cf8005001a) (w 0x1f7c556834e802b 0xa0c5be86630472 0x10cc697806719f2 0x17dc00c826d0046)))))) (q (q (q (w 0xd7c009806d0c9e 0x96c02d80b50016 0x4401c8001000a 0x443298015001a) (w 0x35b4098832e8003 0xa006c00503e2 0x26ec1f340018002 0x197469787e305ee)) (q (w 0xe466685f7052a 0x214340862b001a 0x1b4003863f00ea 0xd7c00d86530082) (w 0x2c05a800f00b6 0x4002801308a2 0x141d48005173e 0x12))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h23 h31 h56 h59 h61 h79 h95 h97 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1865465 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z940 u23 23),(R u98 Z1840 98),(R u56 Z2665 56)⟩,⟨⟨Z305,Z3959,Z305,Z305⟩,(R Z1176 u95 95),Z2039,Z2965⟩,⟨⟨Z546,Z4042,Z546,Z546⟩,Z1404,Z2230,Z3337⟩,⟨⟨Z707,Z4138,Z707,Z707⟩,(R u63 (R u31 Z1566 31) 63),Z2363,Z3682⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3896,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z985 18),Z1892,(R u119 Z2730 119)⟩,⟨⟨Z361,(R Z3976 u79 79),Z361,Z361⟩,Z1235,Z2080,Z3004⟩,⟨⟨Z588,Z4060,Z588,Z588⟩,Z1432,Z2257,Z3456⟩,⟨⟨Z778,Z4161,Z778,Z778⟩,(R (R Z1657 u95 95) u128 128),Z2435,Z3737⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3917,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1057,(R u98 Z1938 98),Z2799⟩,⟨⟨Z406,Z4000,Z406,Z406⟩,(R u18 Z1299 18),(R u34 Z2131 34),Z3117⟩,⟨⟨Z620,Z4083,Z620,Z620⟩,(R Z1494 u95 95),(R (R Z2297 u47 47) u61 61),Z3517⟩,⟨Z794,Z1763,Z2511,Z3786⟩⟩,⟨⟨⟨Z244,Z3938,Z244,Z244⟩,(R u82 Z1107 82),(R u119 Z1990 119),(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨Z497,(R Z4024 u23 23),Z497,Z497⟩,(R u31 Z1353 31),(R (R Z2191 u47 47) u59 59),Z3222⟩,⟨⟨(R Z668 u79 79),Z4118,(R Z668 u79 79),(R Z668 u79 79)⟩,Z1532,Z2333,Z3617⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1796 u97 97),(R (R Z2615 u55 55) u59 59),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,Z1854,Z2682⟩,⟨⟨Z329,(R (R Z3963 u23 23) u79 79),Z329,Z329⟩,(R u56 Z1200 56),Z2055,Z2971⟩,⟨⟨Z558,Z4047,Z558,Z558⟩,Z1413,Z2236,Z3378⟩,⟨⟨Z717,Z4143,Z717,Z717⟩,(R u31 Z1608 31),Z2368,Z3688⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3901,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),(R Z1901 u97 97),(R Z2751 u125 125)⟩,⟨⟨Z372,(R Z3981 u23 23),Z372,Z372⟩,Z1265,Z2091,Z3015⟩,⟨⟨Z596,Z4065,Z596,Z596⟩,Z1439,Z2262,Z3463⟩,⟨Z782,(R u34 (R u1 Z1669 1) 34),(R (R Z2460 u47 47) u64 64),Z3756⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3922 u23 23),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1069,(R u98 Z1948 98),(R Z2805 u120 120)⟩,⟨⟨(R u65 Z434 65),Z4008,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1316 82),(R u98 Z2148 98),(R Z3121 u123 123)⟩,⟨⟨Z628,Z4101,Z628,Z628⟩,(R (R Z1499 u95 95) u125 125),Z2307,Z3546⟩,⟨Z815,Z1768,(R Z2538 u97 97),Z3794⟩⟩,⟨⟨⟨Z263,(R Z3943 u23 23),Z263,Z263⟩,(R u82 Z1115 82),Z2011,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z513,(R Z4028 u23 23),Z513,Z513⟩,Z1375,Z2200,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z687,Z4123,Z687,Z687⟩,Z1536,Z2341,Z3633⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1810 34),Z2623,Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3874,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z964,Z1866,(R Z2699 u120 120)⟩,⟨⟨Z345,(R Z3967 u79 79),Z345,Z345⟩,Z1210,(R Z2063 u120 120),Z2989⟩,⟨⟨Z569,Z4051,Z569,Z569⟩,Z1423,Z2242,Z3397⟩,⟨⟨Z722,Z4151,Z722,Z722⟩,Z1643,Z2374,Z3716⟩⟩,⟨⟨⟨Z146,Z3907,Z146,Z146⟩,(R u82 Z1010 82),(R u34 Z1910 34),(R u56 Z2757 56)⟩,⟨⟨Z378,Z3985,Z378,Z378⟩,Z1277,Z2103,Z3085⟩,⟨⟨Z610,Z4070,Z610,Z610⟩,Z1446,Z2268,Z3489⟩,⟨Z786,(R u98 Z1737 98),Z2476,Z3761⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3928,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1077 18),Z1958,(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨(R u65 Z446 65),Z4015,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1325 82),(R u98 Z2157 98),Z3196⟩,⟨⟨Z652,Z4107,Z652,Z652⟩,Z1516,(R (R Z2323 u111 111) u125 125),Z3570⟩,⟨Z821,Z1780,(R u34 (R u18 Z2560 18) 34),Z3803⟩⟩,⟨⟨⟨Z283,Z3949,Z283,Z283⟩,Z1126,(R u56 Z2019 56),Z2947⟩,⟨⟨Z519,(R Z4033 u23 23),Z519,Z519⟩,(R (R Z1390 u95 95) u123 123),(R Z2218 u111 111),Z3318⟩,⟨⟨Z694,Z4127,Z694,Z694⟩,Z1541,Z2348,Z3652⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),(R u119 Z2633 119),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z971 18),Z1877,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R Z351 u79 79),(R Z3972 u79 79),(R Z351 u79 79),(R Z351 u79 79)⟩,Z1216,Z2070,Z2995⟩,⟨⟨Z581,Z4056,Z581,Z581⟩,Z1427,Z2253,Z3437⟩,⟨⟨(R u31 Z738 31),Z4156,(R u31 Z738 31),(R u31 Z738 31)⟩,(R Z1653 u95 95),Z2378,Z3722⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3912,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1023,Z1929,Z2778⟩,⟨⟨Z398,Z3994,Z398,Z398⟩,Z1286,(R Z2114 u97 97),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z616,Z4074,Z616,Z616⟩,Z1478,Z2275,Z3496⟩,⟨Z790,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2485 u111 111) u128 128),Z3765⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3933,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1089 18),(R (R Z1983 u47 47) u55 55),(R u56 Z2872 56)⟩,⟨⟨(R u65 Z452 65),(R Z4019 u23 23),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1334 82),(R u98 Z2163 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z664,Z4112,Z664,Z664⟩,Z1527,(R Z2327 u125 125),Z3601⟩,⟨(R u18 (R u1 Z833 1) 18),Z1790,(R u98 (R u82 Z2586 82) 98),Z3809⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3954,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u119 Z1165 119),(R u56 Z2027 56),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z525,Z4038,Z525,Z525⟩,Z1397,Z2223,Z3327⟩,⟨⟨Z700,Z4132,Z700,Z700⟩,Z1552,Z2358,Z3670⟩,⟨(R u82 Z914 82),(R u98 Z1836 98),(R u56 Z2653 56),Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3861,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z948,(R u98 Z1841 98),(R u56 Z2666 56)⟩,⟨⟨Z307,Z3960,Z307,Z307⟩,Z1182,Z2042,Z2966⟩,⟨⟨Z547,Z4043,Z547,Z547⟩,Z1407,Z2232,Z3339⟩,⟨⟨Z711,Z4139,Z711,Z711⟩,(R u63 (R u31 Z1569 31) 63),Z2364,Z3683⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3897 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),Z1893,(R u119 Z2738 119)⟩,⟨⟨Z365,(R Z3978 u79 79),Z365,Z365⟩,Z1256,Z2083,Z3007⟩,⟨⟨Z590,Z4062,Z590,Z590⟩,Z1433,Z2258,Z3458⟩,⟨⟨Z779,Z4165,Z779,Z779⟩,(R u34 (R u1 Z1663 1) 34),(R (R Z2456 u47 47) u64 64),Z3738⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3918,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1058,(R u98 Z1942 98),(R Z2800 u120 120)⟩,⟨⟨(R u1 Z417 1),Z4004,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1303 18),(R u34 Z2134 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z622,Z4093,Z622,Z622⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2299 u47 47) u61 61),Z3524⟩,⟨Z795,Z1764,Z2512,Z3787⟩⟩,⟨⟨⟨Z249,Z3939,Z249,Z249⟩,(R u82 Z1109 82),(R u119 Z1994 119),(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨(R Z509 u66 66),(R Z4025 u23 23),(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1365 u59 59),(R (R Z2193 u47 47) u59 59),Z3223⟩,⟨⟨Z671,Z4119,Z671,Z671⟩,Z1533,Z2336,Z3619⟩,⟨(R u82 (R u65 Z862 65) 82),Z1799,(R (R Z2616 u55 55) u59 59),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,Z960,Z1855,Z2693⟩,⟨⟨Z332,(R Z3964 u79 79),Z332,Z332⟩,(R u56 Z1201 56),(R Z2060 u120 120),Z2972⟩,⟨⟨(R Z559 u79 79),Z4048,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1414,Z2239,Z3384⟩,⟨⟨Z718,Z4144,Z718,Z718⟩,(R u31 Z1611 31),Z2369,Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3902,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1007 82),(R Z1903 u97 97),Z2753⟩,⟨⟨Z374,(R Z3982 u23 23),Z374,Z374⟩,Z1268,Z2093,Z3016⟩,⟨⟨Z597,Z4067,Z597,Z597⟩,Z1440,Z2265,Z3464⟩,⟨Z783,(R u34 (R Z1729 u2 2) 34),(R Z2461 u64 64),Z3758⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3923,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1072,(R u98 Z1949 98),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨(R u65 Z437 65),Z4011,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1319 82),(R u98 Z2151 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z644,Z4103,Z644,Z644⟩,Z1500,Z2309,Z3553⟩,⟨Z817,Z1770,(R Z2539 u97 97),Z3799⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3944,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1119 82),(R u56 Z2014 56),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z516,(R Z4029 u23 23),Z516,Z516⟩,Z1381,Z2205,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z690,Z4124,Z690,Z690⟩,Z1538,Z2342,Z3639⟩,⟨(R u82 Z901 82),(R u34 Z1813 34),(R u119 Z2626 119),Z3832⟩⟩⟩,⟨⟨⟨⟨Z88,Z3875,Z88,Z88⟩,Z966,Z1867,Z2700⟩,⟨⟨(R Z347 u79 79),(R Z3969 u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,Z1211,Z2064,Z2990⟩,⟨⟨Z571,Z4053,Z571,Z571⟩,Z1424,Z2243,Z3399⟩,⟨⟨Z723,Z4152,Z723,Z723⟩,Z1644,Z2375,Z3718⟩⟩,⟨⟨⟨Z158,Z3908,Z158,Z158⟩,(R u82 Z1011 82),(R u34 Z1916 34),(R u56 Z2767 56)⟩,⟨⟨Z379,Z3986,Z379,Z379⟩,Z1280,Z2106,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z611,Z4071,Z611,Z611⟩,Z1447,Z2269,Z3491⟩,⟨Z787,(R u98 Z1739 98),Z2479,Z3762⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3929,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1081 18),Z1959,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨(R u65 Z447 65),Z4016,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1329 82),(R u98 Z2158 98),Z3197⟩,⟨⟨Z653,Z4108,Z653,Z653⟩,Z1519,(R Z2324 u111 111),Z3579⟩,⟨Z822,Z1781,(R u34 (R u18 Z2561 18) 34),Z3805⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3950,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1156,Z2020,Z2948⟩,⟨⟨Z520,Z4034,Z520,Z520⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2219 u111 111) u123 123),Z3319⟩,⟨⟨Z695,Z4128,Z695,Z695⟩,Z1542,Z2349,Z3656⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),(R Z2644 u123 123),Z3839⟩⟩⟩,⟨⟨⟨⟨Z113,Z3879,Z113,Z113⟩,(R u18 Z972 18),Z1880,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z353,(R Z3973 u79 79),Z353,Z353⟩,Z1222,Z2074,Z2997⟩,⟨⟨Z585,Z4057,Z585,Z585⟩,Z1428,Z2254,Z3439⟩,⟨⟨(R u31 Z741 31),Z4157,(R u31 Z741 31),(R u31 Z741 31)⟩,(R (R Z1654 u95 95) u128 128),Z2379,Z3724⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3913,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1044 u23 23),(R u98 Z1932 98),Z2787⟩,⟨⟨Z402,Z3996,Z402,Z402⟩,Z1288,(R Z2115 u97 97),Z3111⟩,⟨⟨Z617,Z4076,Z617,Z617⟩,Z1479,Z2276,Z3498⟩,⟨Z791,Z1746,(R (R Z2486 u111 111) u128 128),Z3773⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3934,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1093 18),(R (R Z1984 u47 47) u55 55),(R u56 Z2878 56)⟩,⟨⟨Z460,(R Z4020 u23 23),Z460,Z460⟩,Z1341,Z2166,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z665 u79 79),Z4113,(R Z665 u79 79),(R Z665 u79 79)⟩,Z1528,(R (R Z2328 u111 111) u125 125),Z3602⟩,⟨(R u18 (R u1 Z836 1) 18),Z1792,(R u98 (R u82 Z2587 82) 98),Z3810⟩⟩,⟨⟨⟨Z300,Z3955,Z300,Z300⟩,(R u119 Z1168 119),(R u56 Z2028 56),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z531,Z4039,Z531,Z531⟩,Z1400,Z2224,Z3328⟩,⟨⟨Z701,Z4134,Z701,Z701⟩,(R u63 (R u31 Z1557 31) 63),Z2359,Z3675⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1837 98),(R u56 Z2654 56),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,Z949,Z1850,Z2671⟩,⟨⟨Z309,(R Z3961 u79 79),Z309,Z309⟩,(R u56 Z1197 56),Z2046,Z2968⟩,⟨⟨Z548,Z4044,Z548,Z548⟩,Z1410,Z2233,Z3341⟩,⟨⟨Z713,Z4140,Z713,Z713⟩,(R u63 (R u31 Z1572 31) 63),Z2365,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3899,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z998 82),Z1898,(R u119 Z2739 119)⟩,⟨⟨Z366,(R Z3979 u79 79),Z366,Z366⟩,Z1262,Z2088,Z3010⟩,⟨⟨Z591,Z4063,Z591,Z591⟩,Z1437,Z2259,Z3460⟩,⟨⟨Z780,Z4166,Z780,Z780⟩,(R u34 (R u1 Z1666 1) 34),(R (R Z2458 u47 47) u64 64),Z3739⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3919 u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1063,(R u98 Z1943 98),(R Z2801 u120 120)⟩,⟨⟨(R u1 Z421 1),Z4006,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1306 18),Z2140,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z625,Z4097,Z625,Z625⟩,(R (R Z1496 u95 95) u125 125),(R (R Z2300 u47 47) u61 61),Z3525⟩,⟨Z796,Z1765,Z2513,Z3789⟩⟩,⟨⟨⟨Z261,(R Z3940 u79 79),Z261,Z261⟩,(R u82 Z1113 82),(R u119 Z1996 119),Z2912⟩,⟨⟨(R Z510 u66 66),(R Z4026 u23 23),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1369,(R (R Z2195 u47 47) u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z676,Z4121,Z676,Z676⟩,Z1534,Z2338,Z3620⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),(R (R Z2619 u55 55) u59 59),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,Z961,Z1860,(R Z2694 u120 120)⟩,⟨⟨Z336,(R Z3965 u79 79),Z336,Z336⟩,(R u56 Z1202 56),(R Z2061 u120 120),Z2977⟩,⟨⟨(R Z560 u79 79),Z4049,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1415,Z2240,Z3392⟩,⟨⟨Z720,Z4148,Z720,Z720⟩,(R u31 Z1614 31),Z2370,Z3706⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3903,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1008 82),Z1905,(R u56 Z2755 56)⟩,⟨⟨Z375,Z3983,Z375,Z375⟩,Z1273,Z2096,Z3017⟩,⟨⟨Z598,Z4068,Z598,Z598⟩,Z1441,Z2266,Z3467⟩,⟨Z784,(R u98 Z1735 98),Z2472,Z3759⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3924,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1074,(R u98 Z1950 98),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨(R u65 Z440 65),Z4012,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1322 82),(R u98 Z2152 98),(R Z3123 u128 128)⟩,⟨⟨Z650,Z4104,Z650,Z650⟩,Z1504,Z2311,Z3560⟩,⟨Z819,Z1777,(R u34 (R u18 Z2551 18) 34),Z3800⟩⟩,⟨⟨⟨Z275,Z3945,Z275,Z275⟩,(R u82 Z1120 82),(R u56 Z2017 56),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z517,(R Z4031 u23 23),Z517,Z517⟩,(R Z1388 u95 95),Z2211,(R Z3229 u128 128)⟩,⟨⟨Z691,Z4125,Z691,Z691⟩,Z1539,Z2343,Z3641⟩,⟨(R u82 Z902 82),(R u34 Z1815 34),(R u119 Z2627 119),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3876,(R u1 Z99 1),(R u1 Z99 1)⟩,Z967,Z1868,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R Z348 u79 79),(R Z3970 u79 79),(R Z348 u79 79),(R Z348 u79 79)⟩,Z1213,Z2065,Z2992⟩,⟨⟨Z574,Z4054,Z574,Z574⟩,Z1425,Z2250,Z3434⟩,⟨⟨(R u31 Z727 31),Z4153,(R u31 Z727 31),(R u31 Z727 31)⟩,Z1646,Z2376,Z3719⟩⟩,⟨⟨⟨Z159,Z3909,Z159,Z159⟩,(R u82 Z1012 82),(R u34 Z1918 34),(R u56 Z2768 56)⟩,⟨⟨Z381,Z3987,Z381,Z381⟩,Z1282,Z2109,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z614,Z4072,Z614,Z614⟩,Z1452,Z2271,Z3493⟩,⟨Z788,(R u98 Z1740 98),(R (R Z2482 u111 111) u128 128),Z3763⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3930,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1082 18),(R (R Z1979 u47 47) u55 55),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨(R u65 Z449 65),(R Z4017 u23 23),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1331 82),(R u98 Z2160 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z654,Z4109,Z654,Z654⟩,Z1520,(R (R Z2325 u111 111) u125 125),Z3582⟩,⟨Z823,Z1782,(R u98 (R u82 Z2577 82) 98),Z3806⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3951,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u119 Z1159 119),(R u56 Z2021 56),Z2958⟩,⟨⟨Z521,Z4035,Z521,Z521⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2221 u111 111) u123 123),Z3323⟩,⟨⟨Z697,Z4130,Z697,Z697⟩,Z1548,Z2356,Z3661⟩,⟨(R u82 Z909 82),(R u98 Z1828 98),Z2647,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z981 18),Z1886,(R u119 Z2727 119)⟩,⟨⟨Z356,(R Z3974 u79 79),Z356,Z356⟩,Z1225,Z2076,Z2998⟩,⟨⟨Z586,Z4058,Z586,Z586⟩,Z1429,Z2255,Z3445⟩,⟨⟨(R Z746 u47 47),Z4159,(R Z746 u47 47),(R Z746 u47 47)⟩,(R (R Z1655 u95 95) u128 128),Z2380,Z3733⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3915,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1051,(R u98 Z1936 98),Z2788⟩,⟨⟨Z403,Z3997,Z403,Z403⟩,(R u18 Z1293 18),(R u34 Z2119 34),Z3112⟩,⟨⟨Z618,Z4077,Z618,Z618⟩,Z1481,Z2281,Z3500⟩,⟨Z792,Z1751,Z2488,Z3774⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3935,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1100,Z1985,(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨Z471,(R Z4022 u23 23),Z471,Z471⟩,(R u31 Z1342 31),Z2170,Z3220⟩,⟨⟨(R Z666 u79 79),Z4115,(R Z666 u79 79),(R Z666 u79 79)⟩,Z1529,Z2329,Z3603⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1794 u97 97),Z2594,Z3823⟩⟩,⟨⟨⟨Z302,Z3956,Z302,Z302⟩,(R u119 Z1171 119),(R u56 Z2030 56),(R Z2962 u123 123)⟩,⟨⟨Z541,Z4040,Z541,Z541⟩,Z1401,Z2228,Z3333⟩,⟨⟨Z704,Z4135,Z704,Z704⟩,(R u63 (R u31 Z1560 31) 63),Z2361,Z3677⟩,⟨Z917,(R u98 Z1838 98),Z2655,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,Z1852,Z2681⟩,⟨⟨(R Z326 u23 23),(R Z3962 u79 79),(R Z326 u23 23),(R Z326 u23 23)⟩,(R u56 Z1198 56),Z2052,Z2969⟩,⟨⟨Z554,Z4045,Z554,Z554⟩,Z1412,Z2235,Z3342⟩,⟨⟨Z716,Z4142,Z716,Z716⟩,Z1606,Z2367,Z3686⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3900 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z999 82),(R Z1900 u97 97),(R u119 Z2742 119)⟩,⟨⟨Z369,(R Z3980 u79 79),Z369,Z369⟩,Z1264,Z2089,Z3013⟩,⟨⟨Z594,Z4064,Z594,Z594⟩,Z1438,Z2261,Z3462⟩,⟨⟨Z781,Z4167,Z781,Z781⟩,(R u34 (R u1 Z1668 1) 34),(R (R Z2459 u47 47) u64 64),Z3741⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3921,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1064,(R u98 Z1944 98),(R Z2802 u120 120)⟩,⟨⟨(R u1 Z424 1),Z4007,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1311,(R u98 Z2145 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z627,Z4099,Z627,Z627⟩,(R (R Z1497 u95 95) u125 125),(R (R Z2302 u47 47) u61 61),Z3534⟩,⟨Z797,Z1766,(R Z2537 u97 97),Z3791⟩⟩,⟨⟨⟨Z262,Z3942,Z262,Z262⟩,(R u82 Z1114 82),(R Z2006 u111 111),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z512,(R Z4027 u23 23),Z512,Z512⟩,Z1370,(R (R Z2196 u47 47) u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z681,Z4122,Z681,Z681⟩,Z1535,Z2339,Z3632⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1803 34),(R (R Z2620 u55 55) u59 59),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,Z963,Z1862,(R Z2696 u120 120)⟩,⟨⟨Z342,(R Z3966 u79 79),Z342,Z342⟩,(R Z1203 u23 23),(R Z2062 u120 120),Z2978⟩,⟨⟨Z565,Z4050,Z565,Z565⟩,Z1421,Z2241,Z3395⟩,⟨⟨Z721,Z4150,Z721,Z721⟩,(R Z1632 u64 64),Z2371,Z3708⟩⟩,⟨⟨⟨Z139,Z3906,Z139,Z139⟩,(R u82 Z1009 82),(R u34 Z1906 34),(R u56 Z2756 56)⟩,⟨⟨Z377,Z3984,Z377,Z377⟩,Z1274,Z2102,Z3071⟩,⟨⟨Z604,Z4069,Z604,Z604⟩,Z1444,Z2267,Z3488⟩,⟨Z785,(R u98 Z1736 98),Z2474,Z3760⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3925,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1076,Z1955,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨(R u65 Z443 65),Z4014,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1323 82),(R u98 Z2154 98),Z3177⟩,⟨⟨Z651,Z4105,Z651,Z651⟩,Z1510,Z2320,Z3564⟩,⟨Z820,Z1779,(R u34 (R u18 Z2557 18) 34),Z3801⟩⟩,⟨⟨⟨Z276,Z3946,Z276,Z276⟩,(R u82 Z1121 82),Z2018,Z2946⟩,⟨⟨Z518,(R Z4032 u23 23),Z518,Z518⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2217 u111 111) u123 123),Z3317⟩,⟨⟨Z692,Z4126,Z692,Z692⟩,Z1540,Z2345,Z3644⟩,⟨(R u82 Z903 82),Z1824,(R u119 Z2632 119),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3877,(R u1 Z101 1),(R u1 Z101 1)⟩,Z970,Z1874,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R Z350 u79 79),(R Z3971 u79 79),(R Z350 u79 79),(R Z350 u79 79)⟩,Z1214,Z2067,Z2994⟩,⟨⟨Z580,Z4055,Z580,Z580⟩,Z1426,Z2252,Z3436⟩,⟨⟨(R u31 Z736 31),Z4155,(R u31 Z736 31),(R u31 Z736 31)⟩,Z1649,Z2377,Z3721⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3911,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1021,(R u34 Z1924 34),(R u56 Z2769 56)⟩,⟨⟨Z395,Z3988,Z395,Z395⟩,Z1285,(R Z2112 u97 97),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z615,Z4073,Z615,Z615⟩,(R Z1472 u61 61),Z2273,Z3495⟩,⟨Z789,(R u98 Z1742 98),(R (R Z2484 u111 111) u128 128),Z3764⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3931,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1087 18),(R (R Z1982 u47 47) u55 55),(R (R u119 Z2855 119) u120 120)⟩,⟨⟨(R u65 Z450 65),(R Z4018 u23 23),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1332 82),(R u98 Z2161 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z663,Z4111,Z663,Z663⟩,Z1521,(R (R Z2326 u111 111) u125 125),Z3596⟩,⟨(R Z825 u79 79),Z1789,(R u98 (R u82 Z2583 82) 98),Z3808⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3952,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u119 Z1162 119),(R u56 Z2025 56),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z522,Z4036,Z522,Z522⟩,Z1394,(R (R Z2222 u111 111) u123 123),Z3325⟩,⟨⟨Z699,Z4131,Z699,Z699⟩,Z1551,Z2357,Z3668⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),(R u56 Z2652 56),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3895,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z983 18),Z1887,(R u119 Z2729 119)⟩,⟨⟨Z359,(R Z3975 u79 79),Z359,Z359⟩,(R Z1231 u120 120),Z2077,Z3003⟩,⟨⟨Z587,Z4059,Z587,Z587⟩,Z1430,Z2256,Z3446⟩,⟨⟨Z777,Z4160,Z777,Z777⟩,(R (R Z1656 u95 95) u128 128),Z2381,Z3735⟩⟩,⟨⟨⟨Z194,Z3916,Z194,Z194⟩,Z1052,(R u98 Z1937 98),Z2789⟩,⟨⟨Z405,Z3998,Z405,Z405⟩,(R u18 Z1297 18),(R u34 Z2125 34),Z3113⟩,⟨⟨Z619,Z4078,Z619,Z619⟩,Z1490,Z2294,Z3505⟩,⟨Z793,Z1752,Z2499,Z3784⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3937,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1103 82),(R u119 Z1987 119),(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨Z472,(R Z4023 u23 23),Z472,Z472⟩,(R u31 Z1346 31),Z2172,Z3221⟩,⟨⟨(R Z667 u79 79),Z4117,(R Z667 u79 79),(R Z667 u79 79)⟩,Z1530,Z2332,Z3613⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1795 u97 97),Z2597,Z3826⟩⟩,⟨⟨⟨Z304,Z3958,Z304,Z304⟩,(R u119 Z1174 119),(R u56 Z2031 56),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z542,Z4041,Z542,Z542⟩,Z1402,Z2229,Z3335⟩,⟨⟨Z706,Z4136,Z706,Z706⟩,(R u63 (R u31 Z1563 31) 63),Z2362,Z3680⟩,⟨(R Z938 u23 23),(R u98 Z1839 98),(R u56 Z2664 56),Z3859⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
